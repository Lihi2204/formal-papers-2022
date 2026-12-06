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
public import Papers.arxiv_2204_04613.Basic

/-!
# Genuine-Carrier Discrepancy Witnesses and Threshold Sharpness (`arXiv:2204.04613v2`)

This module records self-contained counterexamples and sharp threshold characterizations on the
canonical shared carriers (`moebiusExpSum`, `maxMoebiusExpSum`, `zhangExponent`,
`zhangMaxThreshold`, `GeneralizedQuasiRiemannHypothesis`, `GeneralizedRiemannHypothesis`,
`DirichletCharacter.zeroDensitySumFrom`, and `DirichletCharacter.zeroDensitySum`), all proved
under standard Lean axioms, accompanying Wei Zhang's *On an exponential sum related to the Möbius
function* (`arXiv:2204.04613v2`, `main.tex`):

1. **Upper threshold on the zero-free abscissa $a$ in Section 2 ($a \in [1/2, 3/4]$ vs. $a_*$)**:
   - In `arXiv:2204.04613v2`, Theorem 1.1 explicitly restricts $a \in [1/2, 4/7]$, where
     $4/7 < a_* = (7 - \sqrt{33}) / 2 \approx 0.6277$. However, Section 2 (`main.tex`) states its
     final displayed majorant inequality for $a \in [1/2, 3/4]$. That Section 2 majorant
     inequality fails at $a = 3/4 \in [1/2, 3/4]$, where $q = x^{3/4}$ yields
     $x^{1/2 + \varepsilon} q^{1/2} = x^{7/8 + \varepsilon}$ while $g(3/4) = 33/40 < 7/8$
     (`not_exists_sec2_ingham_sum_le_zhangExponent_at_three_quarters`).
   - Complementing `ingham_exponent_le_zhangExponent` (which establishes the Ingham zero-density
     exponent bound for $1/2 \le a \le a_* = (7 - \sqrt{33}) / 2$), for every $a \in (a_*, 2)$
     there exists $\sigma \in [1/2, a)$ with $\sigma < a$ at which the Ingham exponent strictly
     exceeds $g(a)$ (`exists_sigma_ingham_exponent_gt_zhangExponent_of_gt_threshold`).
   - For completeness, `not_exists_maxMoebiusExpSum_le_zhangExponent_unrestricted` records an
     unconditional witness at $a = 3/2$ (where `GeneralizedQuasiRiemannHypothesis (3 / 2)` holds
     and $4 - 2a = 1 > 0$, yet $g(3/2) = -15/4 < 0$, contradicting
     $1 \le \max_{\alpha \in [0, 1]} |S(x, \alpha)|$), illustrating why an upper bound on $a$ is
     necessary.
2. **Necessity of the `+` sign in the zero-density integrand (Lemma 2.1) and low-height zeros**:
   - Evaluating $S(2, 1/2) = -2$ (`moebiusExpSum_two_half`, `norm_moebiusExpSum_two_half`), we
     show unconditionally on genuine carriers (`DirichletCharacter.zeroDensitySumFrom` with lower
     ordinate $10$ as in `main.tex`, over the nonempty compact height interval
     $[1, \max(1, (x / d)^3)]$) that the `+` sign between
     $T \varphi(q / d) (x / d)^{\theta + \varepsilon}$ and
     $(x / d)^{\sigma + \varepsilon} \sum_{\chi \bmod q/d} N(\sigma, T, \chi)$ in Lemma 2.1 of
     `arXiv:2204.04613v2` is essential: replacing it by a product makes the bound false under all
     hypotheses of Lemma 2.1 (`not_exists_ms_product_integrand_bound_band`), and likewise for the
     full zero-density sum `DirichletCharacter.zeroDensitySum` under
     `GeneralizedRiemannHypothesis` (`not_exists_ms_product_integrand_bound_of_grh`).
   - Note also that `main.tex` defines $N(\sigma, T, \chi)$ with the low-height cutoff
     $10 \le |\gamma| \le T$, whereas the stepped-contour proof in `SteppedContour.lean` and
     `MaierSankaranarayanan.lean` uses `zeroDensitySum` ($0 \le |\gamma| \le T$).

## Main declarations

- `Papers.«arxiv-2204.04613».not_exists_maxMoebiusExpSum_le_zhangExponent_unrestricted`:
  unconditional witness ($a = 3/2$, $4 - 2a = 1 > 0$) refuting the unrestricted-$a$ bound for
  `maxMoebiusExpSum`.
- `Papers.«arxiv-2204.04613».not_exists_sec2_ingham_sum_le_zhangExponent_at_three_quarters`:
  critical-strip witness ($a = 3/4 \in (1/2, 1)$) refuting the displayed three-term majorant bound
  against `zhangExponent`.
- `Papers.«arxiv-2204.04613».exists_sigma_ingham_exponent_gt_zhangExponent_of_gt_threshold`:
  sharpness of `zhangMaxThreshold` for the Ingham zero-density exponent on $[1/2, a]$.
- `Papers.«arxiv-2204.04613».moebiusExpSum_two_half`,
  `Papers.«arxiv-2204.04613».norm_moebiusExpSum_two_half`:
  exact evaluation $S(2, 1/2) = -2$ and $|S(2, 1/2)| = 2$.
- `Papers.«arxiv-2204.04613».nonempty_ms_product_band_image`,
  `Papers.«arxiv-2204.04613».bddAbove_ms_product_band_image`,
  `Papers.«arxiv-2204.04613».nonempty_ms_product_image`,
  `Papers.«arxiv-2204.04613».bddAbove_ms_product_image`:
  explicit `Set.Nonempty` and `BddAbove` witnesses for the clamped height-supremum sets on
  `[1, max 1 (y ^ 3)]`.
- `Papers.«arxiv-2204.04613».not_exists_ms_product_integrand_bound_band`,
  `Papers.«arxiv-2204.04613».not_exists_ms_product_integrand_bound_of_grh`:
  counterexamples to the product-integrand reading of the Maier–Sankaranarayanan zero-density
  inequality.

## Source correspondence

- `main.tex` (`arXiv:2204.04613v2`):
  - Section 1, Theorem 1.1 and Section 2 ($a \in [1/2, 3/4]$):
    `not_exists_maxMoebiusExpSum_le_zhangExponent_unrestricted`,
    `not_exists_sec2_ingham_sum_le_zhangExponent_at_three_quarters`,
    `exists_sigma_ingham_exponent_gt_zhangExponent_of_gt_threshold`.
  - Section 2, Lemma 2.1:
    `moebiusExpSum_two_half`, `norm_moebiusExpSum_two_half`,
    `not_exists_ms_product_integrand_bound_band`,
    `not_exists_ms_product_integrand_bound_of_grh`.
-/

public section

open Complex Real Set Finset MeasureTheory

namespace Papers.arxiv_2204_04613

/-! ### Part 1: Upper threshold on $a$ and sharpness of `zhangMaxThreshold` -/

/-- Unconditional witness showing that without an upper bound on $a$, the conditional bound
$\max_{\alpha \in [0, 1]} |S(x, \alpha)| \le C x^{g(a) + \varepsilon}$ fails even where the
denominator $4 - 2a$ of $g(a)$ is strictly positive ($a = 3/2$, $4 - 2a = 1 > 0$,
$g(3/2) = -15/4$). -/
theorem not_exists_maxMoebiusExpSum_le_zhangExponent_unrestricted :
    ∃ a : ℝ, 0 < 4 - 2 * a ∧ GeneralizedQuasiRiemannHypothesis a ∧
      ∃ ε : ℝ, 0 < ε ∧ ¬ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
        maxMoebiusExpSum x ≤ C * x ^ (zhangExponent a + ε) := by
  refine ⟨3 / 2, by norm_num, generalizedQuasiRiemannHypothesis_of_one_le (by norm_num),
    1, by norm_num, ?_⟩
  rintro ⟨C, hC, hbd⟩
  have hzg : zhangExponent (3 / 2) + 1 = -(11 / 4 : ℝ) := by
    rw [zhangExponent_def]; norm_num
  set x : ℝ := C + 2
  have hx1 : 1 ≤ x := by dsimp only [x]; linarith
  have hx_pos : 0 < x := by linarith
  have h1_le : 1 ≤ maxMoebiusExpSum x := one_le_maxMoebiusExpSum hx1
  have hux : maxMoebiusExpSum x ≤ C * x ^ (-(11 / 4 : ℝ)) := by
    simpa only [hzg] using hbd x hx1
  have hrpow : x ^ (-(11 / 4 : ℝ)) ≤ x⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hCx : C * x ^ (-(11 / 4 : ℝ)) < 1 := by
    calc C * x ^ (-(11 / 4 : ℝ))
        ≤ C * x⁻¹ := mul_le_mul_of_nonneg_left hrpow hC.le
      _ = C / (C + 2) := by dsimp only [x]; rw [div_eq_mul_inv]
      _ < 1 := (div_lt_one hx_pos).mpr (by linarith)
  linarith

/-- Inside the open critical strip $1/2 < a < 1$, at $a = 3/4$ there exists $\varepsilon > 0$ for
which no constant $C > 0$ bounds the three-term Ingham zero-density majorant by
$C x^{g(a) + \varepsilon}$ across all $x \ge 1$ and integers $q \ge 1$ in $[x^{1 - a}, x^a]$. -/
theorem not_exists_sec2_ingham_sum_le_zhangExponent_at_three_quarters :
    let a : ℝ := 3 / 4
    1 / 2 < a ∧ a < 1 ∧
      ∃ ε : ℝ, 0 < ε ∧ ¬ ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (q : ℕ),
        1 ≤ x → 1 ≤ q → x ^ (1 - a) ≤ (q : ℝ) → (q : ℝ) ≤ x ^ a →
          x ^ (1 / 2 + ε) * (q : ℝ) ^ (1 / 2 : ℝ) +
            x ^ (1 + ε) * (q : ℝ) ^ (-(1 / 2 : ℝ)) +
            (q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (a + ε) *
              (q : ℝ) ^ (3 * (1 - a) / (2 - a)) ≤
            C * x ^ (zhangExponent a + ε) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, 1 / 40, by norm_num, ?_⟩
  rintro ⟨C, hC, hbd⟩
  generalize hm_def : ⌈C⌉₊ + 2 = m
  have hm1 : 1 ≤ m := by omega
  have hm_r1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans_le hm_r1
  have hm_gt_C : C < (m : ℝ) := by
    have hle : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
    have hm_cast : ((⌈C⌉₊ + 2 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hm_def
    push_cast at hm_cast; linarith
  set x : ℝ := (m : ℝ) ^ (40 : ℕ)
  set q : ℕ := m ^ 30
  have hx1 : 1 ≤ x := one_le_pow₀ hm_r1
  have hq1 : 1 ≤ q := Nat.one_le_pow 30 m hm1
  have hq_cast : (q : ℝ) = (m : ℝ) ^ (30 : ℕ) := by dsimp only [q]; push_cast; rfl
  have hx_pow : ∀ (e : ℝ) (k : ℕ), 40 * e = (k : ℝ) → x ^ e = (m : ℝ) ^ k := by
    intro e k hek
    dsimp only [x]
    rw [← Real.rpow_natCast (m : ℝ) 40, ← Real.rpow_mul hm_pos.le, Nat.cast_ofNat, hek,
      Real.rpow_natCast]
  have hq_half : (q : ℝ) ^ (1 / 2 : ℝ) = (m : ℝ) ^ (15 : ℕ) := by
    rw [hq_cast, ← Real.rpow_natCast (m : ℝ) 30, ← Real.rpow_mul hm_pos.le, Nat.cast_ofNat,
      show (30 : ℝ) * (1 / 2 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hx_1a : x ^ (1 - (3 / 4 : ℝ)) ≤ (q : ℝ) := by
    rw [hx_pow _ 10 (by norm_num), hq_cast]
    exact pow_le_pow_right₀ hm_r1 (by omega)
  have hx_a : (q : ℝ) ≤ x ^ (3 / 4 : ℝ) := by
    rw [hx_pow _ 30 (by norm_num), hq_cast]
  have hspec := hbd x q hx1 hq1 hx_1a hx_a
  have hzg : zhangExponent (3 / 4) + 1 / 40 = 34 / 40 := by
    rw [zhangExponent_def]; norm_num
  have hrhs : C * x ^ (zhangExponent (3 / 4) + 1 / 40) = C * (m : ℝ) ^ (34 : ℕ) := by
    rw [hzg, hx_pow _ 34 (by norm_num)]
  have hterm1 : x ^ ((1 / 2 : ℝ) + 1 / 40) * (q : ℝ) ^ (1 / 2 : ℝ) = (m : ℝ) ^ (36 : ℕ) := by
    rw [hx_pow _ 21 (by norm_num), hq_half]; ring
  have hterm23_nn : 0 ≤ x ^ ((1 : ℝ) + 1 / 40) * (q : ℝ) ^ (-(1 / 2 : ℝ)) +
      (q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ ((3 / 4 : ℝ) + 1 / 40) *
        (q : ℝ) ^ (3 * (1 - (3 / 4 : ℝ)) / (2 - (3 / 4 : ℝ))) := by positivity
  have hle36 : (m : ℝ) ^ (36 : ℕ) ≤ C * (m : ℝ) ^ (34 : ℕ) := by
    rw [hrhs, add_assoc, hterm1] at hspec
    linarith
  have hm34_pos : 0 < (m : ℝ) ^ (34 : ℕ) := pow_pos hm_pos 34
  have hm2_gt_C : C < (m : ℝ) ^ (2 : ℕ) := by nlinarith
  have hgt : C * (m : ℝ) ^ (34 : ℕ) < (m : ℝ) ^ (36 : ℕ) := by
    calc C * (m : ℝ) ^ (34 : ℕ)
        < (m : ℝ) ^ (2 : ℕ) * (m : ℝ) ^ (34 : ℕ) :=
          mul_lt_mul_of_pos_right hm2_gt_C hm34_pos
      _ = (m : ℝ) ^ (36 : ℕ) := by ring
  linarith

/-- **Sharpness of `zhangMaxThreshold` for the Ingham zero-density exponent**: for every $a$ with
`zhangMaxThreshold < a` and $a < 2$, there exists $\sigma \in [1/2, a]$ with $\sigma < a$ such that
$g(a) < \sigma + a\left(\frac{3(1 - \sigma)}{2 - \sigma} - \frac{1}{2}\right)$. -/
theorem exists_sigma_ingham_exponent_gt_zhangExponent_of_gt_threshold {a : ℝ}
    (ha_lo : zhangMaxThreshold < a) (ha_hi : a < 2) :
    ∃ σ ∈ Set.Icc (1 / 2 : ℝ) a, σ < a ∧
      zhangExponent a < σ + a * (3 * (1 - σ) / (2 - σ) - 1 / 2) := by
  have ha_half : 1 / 2 < a :=
    (by norm_num : (1 / 2 : ℝ) < 4 / 7).trans (four_sevenths_lt_zhangMaxThreshold.trans ha_lo)
  have h2a : 0 < 2 - a := by linarith
  have hquad : 0 < 3 * a - (2 - a) ^ 2 := by
    have h7a_pos : 0 < 7 - 2 * a := by linarith
    have h7a_lt : 7 - 2 * a < Real.sqrt 33 := by
      rw [zhangMaxThreshold_def] at ha_lo; linarith
    have hsq : (7 - 2 * a) ^ 2 < (Real.sqrt 33) ^ 2 :=
      pow_lt_pow_left₀ h7a_lt h7a_pos.le (by omega)
    rw [Real.sq_sqrt (by norm_num)] at hsq
    nlinarith
  set δ : ℝ := min ((a - 1 / 2) / 2) ((3 * a - (2 - a) ^ 2) / (2 * (2 - a)))
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hquad (by linarith))
  have hδ_le1 : δ ≤ (a - 1 / 2) / 2 := min_le_left _ _
  have hδ_le2 : δ ≤ (3 * a - (2 - a) ^ 2) / (2 * (2 - a)) := min_le_right _ _
  set σ : ℝ := a - δ
  have hσ_lo : 1 / 2 ≤ σ := by dsimp only [σ]; linarith
  have hσ_lt : σ < a := by dsimp only [σ]; linarith
  have h2σ : 0 < 2 - σ := by linarith
  refine ⟨σ, ⟨hσ_lo, hσ_lt.le⟩, hσ_lt, ?_⟩
  rw [zhangExponent_def]
  have hdiff : σ + a * (3 * (1 - σ) / (2 - σ) - 1 / 2) -
      (8 * a - 7 * a ^ 2) / (4 - 2 * a) =
      (a - σ) * (3 * a - (2 - a) * (2 - σ)) / ((2 - a) * (2 - σ)) := by
    rw [show (4 - 2 * a : ℝ) = 2 * (2 - a) by ring]
    field_simp
    ring
  have hmul_le : 2 * (2 - a) * δ ≤ 3 * a - (2 - a) ^ 2 := by
    have h2 : 0 < 2 * (2 - a) := by linarith
    exact (le_div_iff₀' h2).mp hδ_le2
  have hfac_pos : 0 < 3 * a - (2 - a) * (2 - σ) := by
    have hlin : (2 - a) * (2 - σ) = (2 - a) ^ 2 + (2 - a) * δ := by dsimp only [σ]; ring
    nlinarith
  have hquot_pos : 0 < (a - σ) * (3 * a - (2 - a) * (2 - σ)) / ((2 - a) * (2 - σ)) :=
    div_pos (mul_pos (by dsimp only [σ]; linarith) hfac_pos) (mul_pos h2a h2σ)
  linarith

/-! ### Part 2: Counterexamples to the product-integrand zero-density bound -/

/-- Exact evaluation $S(2, 1/2) = -2$ of `moebiusExpSum` at $x = 2$ and $\alpha = 1/2$. -/
theorem moebiusExpSum_two_half : moebiusExpSum 2 (1 / 2) = -2 := by
  rw [moebiusExpSum_def, show (⌊(2 : ℝ)⌋₊ : ℕ) = 2 by norm_num,
    show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  have hμ1 : ArithmeticFunction.moebius 1 = 1 := ArithmeticFunction.moebius_apply_one
  have hμ2 : ArithmeticFunction.moebius 2 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have he1 : CircleMethod.stdExp ((1 / 2 : ℝ) * (1 : ℕ)) = -1 := by
    rw [CircleMethod.stdExp_def,
      show 2 * (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ) * (1 : ℕ) : ℝ) : ℂ) =
        Real.pi * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
  have he2 : CircleMethod.stdExp ((1 / 2 : ℝ) * (2 : ℕ)) = 1 := by
    rw [show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, CircleMethod.stdExp_one]
  rw [hμ1, hμ2, he1, he2]
  norm_num

/-- At $x = 2$ and $\alpha = 1/2$, the Möbius exponential sum has norm $|S(2, 1/2)| = 2$. -/
theorem norm_moebiusExpSum_two_half : ‖moebiusExpSum 2 (1 / 2)‖ = 2 := by
  rw [moebiusExpSum_two_half]; norm_num

/-- For every $q, l \ge 1$ and real parameters $\theta, \varepsilon, y$, the clamped height-supremum
image set on `[1, max 1 (y ^ 3)]` for the ordinate-truncated product integrand is nonempty. -/
theorem nonempty_ms_product_band_image (q l : ℕ) [NeZero l] (θ ε y : ℝ) :
    ((fun T : ℝ ↦ T⁻¹ * ((q : ℝ) * T) ^ ε *
      ∫ σ in (1 / 2 : ℝ)..1,
        (T * (l.totient : ℝ) * y ^ (θ + ε) *
          (y ^ (σ + ε) * DirichletCharacter.zeroDensitySumFrom l σ 10 T))) ''
      Set.Icc (1 : ℝ) (max 1 (y ^ 3))).Nonempty :=
  (Set.nonempty_Icc.mpr (le_max_left 1 (y ^ 3))).image _

/-- For every $q \in \mathbb{N}$, $l \ge 1$, $\varepsilon \ge 0$, and $y > 0$, the clamped
height-supremum image set on `[1, max 1 (y ^ 3)]` for the ordinate-truncated product integrand is
bounded above. -/
theorem bddAbove_ms_product_band_image (q l : ℕ) [NeZero l]
    (θ : ℝ) {ε y : ℝ} (hε : 0 ≤ ε) (hy : 0 < y) :
    BddAbove ((fun T : ℝ ↦ T⁻¹ * ((q : ℝ) * T) ^ ε *
      ∫ σ in (1 / 2 : ℝ)..1,
        (T * (l.totient : ℝ) * y ^ (θ + ε) *
          (y ^ (σ + ε) * DirichletCharacter.zeroDensitySumFrom l σ 10 T))) ''
      Set.Icc (1 : ℝ) (max 1 (y ^ 3))) := by
  set M_T : ℝ := max 1 (y ^ 3)
  set Y_max : ℝ := max (y ^ ((1 / 2 : ℝ) + ε)) (y ^ (1 + ε))
  set Z_max : ℝ := DirichletCharacter.zeroDensitySum l (1 / 2) M_T
  set C_int : ℝ := M_T * (l.totient : ℝ) * y ^ (θ + ε) * (Y_max * Z_max)
  refine ⟨((q : ℝ) * M_T) ^ ε * (C_int * volume.real (Set.Ioc (1 / 2 : ℝ) 1)), ?_⟩
  rintro _ ⟨T, ⟨hT1, hTM⟩, rfl⟩
  have hY_nn : 0 ≤ Y_max := le_trans (Real.rpow_nonneg hy.le _) (le_max_left _ _)
  have hZ_nn : 0 ≤ Z_max := DirichletCharacter.zeroDensitySum_nonneg l (1 / 2) M_T
  have hC_nn : 0 ≤ C_int := by
    have : 1 ≤ M_T := le_max_left _ _
    dsimp only [C_int]; positivity
  have hint_le : (∫ σ in (1 / 2 : ℝ)..1,
      (T * (l.totient : ℝ) * y ^ (θ + ε) *
        (y ^ (σ + ε) * DirichletCharacter.zeroDensitySumFrom l σ 10 T))) ≤
      C_int * volume.real (Set.Ioc (1 / 2 : ℝ) 1) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    refine (Real.le_norm_self _).trans
      (MeasureTheory.norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun σ hσ ↦ ?_)
    have hyσ : y ^ (σ + ε) ≤ Y_max := by
      rcases le_or_gt 1 y with hy1 | hy1
      · exact (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith [hσ.2])).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hy hy1.le (by linarith [hσ.1])).trans
          (le_max_left _ _)
    have hZσ : DirichletCharacter.zeroDensitySumFrom l σ 10 T ≤ Z_max :=
      (DirichletCharacter.zeroDensitySumFrom_le_zeroDensitySum l σ 10 T).trans
        ((DirichletCharacter.zeroDensitySum_anti_sigma l hσ.1.le).trans
          (DirichletCharacter.zeroDensitySum_mono_T l hTM))
    have hnn : 0 ≤ T * (l.totient : ℝ) * y ^ (θ + ε) *
        (y ^ (σ + ε) * DirichletCharacter.zeroDensitySumFrom l σ 10 T) :=
      mul_nonneg (by positivity)
        (mul_nonneg (Real.rpow_nonneg hy.le _)
          (DirichletCharacter.zeroDensitySumFrom_nonneg l σ 10 T))
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul (by gcongr)
      (mul_le_mul hyσ hZσ (DirichletCharacter.zeroDensitySumFrom_nonneg l σ 10 T) hY_nn)
      (mul_nonneg (Real.rpow_nonneg hy.le _)
        (DirichletCharacter.zeroDensitySumFrom_nonneg l σ 10 T))
      (by have : 1 ≤ M_T := le_max_left _ _; positivity)
  have hTinv : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT1
  have hqT : ((q : ℝ) * T) ^ ε ≤ ((q : ℝ) * M_T) ^ ε :=
    Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hTM (by positivity)) hε
  by_cases hint_nn : 0 ≤ ∫ σ in (1 / 2 : ℝ)..1,
      (T * (l.totient : ℝ) * y ^ (θ + ε) *
        (y ^ (σ + ε) * DirichletCharacter.zeroDensitySumFrom l σ 10 T))
  · calc T⁻¹ * ((q : ℝ) * T) ^ ε *
          ∫ σ in (1 / 2 : ℝ)..1,
            (T * (l.totient : ℝ) * y ^ (θ + ε) *
              (y ^ (σ + ε) * DirichletCharacter.zeroDensitySumFrom l σ 10 T))
        ≤ 1 * ((q : ℝ) * M_T) ^ ε * (C_int * volume.real (Set.Ioc (1 / 2 : ℝ) 1)) :=
          mul_le_mul (mul_le_mul hTinv hqT (by positivity) zero_le_one)
            hint_le hint_nn (by positivity)
      _ = ((q : ℝ) * M_T) ^ ε * (C_int * volume.real (Set.Ioc (1 / 2 : ℝ) 1)) := by ring
  · push Not at hint_nn
    have hneg : T⁻¹ * ((q : ℝ) * T) ^ ε *
        (∫ σ in (1 / 2 : ℝ)..1,
          (T * (l.totient : ℝ) * y ^ (θ + ε) *
            (y ^ (σ + ε) * DirichletCharacter.zeroDensitySumFrom l σ 10 T))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hint_nn.le
    exact hneg.trans (by
      have : 1 ≤ M_T := le_max_left _ _
      positivity)

/-- For every $q, l \ge 1$ and real parameters $\theta, \varepsilon, y$, the clamped height-supremum
image set on `[1, max 1 (y ^ 3)]` for the full zero-density product integrand is nonempty. -/
theorem nonempty_ms_product_image (q l : ℕ) [NeZero l] (θ ε y : ℝ) :
    ((fun T : ℝ ↦ T⁻¹ * ((q : ℝ) * T) ^ ε *
      ∫ σ in (1 / 2 : ℝ)..1,
        (T * (l.totient : ℝ) * y ^ (θ + ε) *
          (y ^ (σ + ε) * DirichletCharacter.zeroDensitySum l σ T))) ''
      Set.Icc (1 : ℝ) (max 1 (y ^ 3))).Nonempty :=
  (Set.nonempty_Icc.mpr (le_max_left 1 (y ^ 3))).image _

/-- For every $q \in \mathbb{N}$, $l \ge 1$, $\varepsilon \ge 0$, and $y > 0$, the clamped
height-supremum image set on `[1, max 1 (y ^ 3)]` for the full zero-density product integrand is
bounded above. -/
theorem bddAbove_ms_product_image (q l : ℕ) [NeZero l]
    (θ : ℝ) {ε y : ℝ} (hε : 0 ≤ ε) (hy : 0 < y) :
    BddAbove ((fun T : ℝ ↦ T⁻¹ * ((q : ℝ) * T) ^ ε *
      ∫ σ in (1 / 2 : ℝ)..1,
        (T * (l.totient : ℝ) * y ^ (θ + ε) *
          (y ^ (σ + ε) * DirichletCharacter.zeroDensitySum l σ T))) ''
      Set.Icc (1 : ℝ) (max 1 (y ^ 3))) := by
  set M_T : ℝ := max 1 (y ^ 3)
  set Y_max : ℝ := max (y ^ ((1 / 2 : ℝ) + ε)) (y ^ (1 + ε))
  set Z_max : ℝ := DirichletCharacter.zeroDensitySum l (1 / 2) M_T
  set C_int : ℝ := M_T * (l.totient : ℝ) * y ^ (θ + ε) * (Y_max * Z_max)
  refine ⟨((q : ℝ) * M_T) ^ ε * (C_int * volume.real (Set.Ioc (1 / 2 : ℝ) 1)), ?_⟩
  rintro _ ⟨T, ⟨hT1, hTM⟩, rfl⟩
  have hY_nn : 0 ≤ Y_max := le_trans (Real.rpow_nonneg hy.le _) (le_max_left _ _)
  have hZ_nn : 0 ≤ Z_max := DirichletCharacter.zeroDensitySum_nonneg l (1 / 2) M_T
  have hC_nn : 0 ≤ C_int := by
    have : 1 ≤ M_T := le_max_left _ _
    dsimp only [C_int]; positivity
  have hint_le : (∫ σ in (1 / 2 : ℝ)..1,
      (T * (l.totient : ℝ) * y ^ (θ + ε) *
        (y ^ (σ + ε) * DirichletCharacter.zeroDensitySum l σ T))) ≤
      C_int * volume.real (Set.Ioc (1 / 2 : ℝ) 1) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    refine (Real.le_norm_self _).trans
      (MeasureTheory.norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun σ hσ ↦ ?_)
    have hyσ : y ^ (σ + ε) ≤ Y_max := by
      rcases le_or_gt 1 y with hy1 | hy1
      · exact (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith [hσ.2])).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hy hy1.le (by linarith [hσ.1])).trans
          (le_max_left _ _)
    have hZσ : DirichletCharacter.zeroDensitySum l σ T ≤ Z_max :=
      (DirichletCharacter.zeroDensitySum_anti_sigma l hσ.1.le).trans
        (DirichletCharacter.zeroDensitySum_mono_T l hTM)
    have hnn : 0 ≤ T * (l.totient : ℝ) * y ^ (θ + ε) *
        (y ^ (σ + ε) * DirichletCharacter.zeroDensitySum l σ T) :=
      mul_nonneg (by positivity)
        (mul_nonneg (Real.rpow_nonneg hy.le _)
          (DirichletCharacter.zeroDensitySum_nonneg l σ T))
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul (by gcongr)
      (mul_le_mul hyσ hZσ (DirichletCharacter.zeroDensitySum_nonneg l σ T) hY_nn)
      (mul_nonneg (Real.rpow_nonneg hy.le _)
        (DirichletCharacter.zeroDensitySum_nonneg l σ T))
      (by have : 1 ≤ M_T := le_max_left _ _; positivity)
  have hTinv : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT1
  have hqT : ((q : ℝ) * T) ^ ε ≤ ((q : ℝ) * M_T) ^ ε :=
    Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hTM (by positivity)) hε
  by_cases hint_nn : 0 ≤ ∫ σ in (1 / 2 : ℝ)..1,
      (T * (l.totient : ℝ) * y ^ (θ + ε) *
        (y ^ (σ + ε) * DirichletCharacter.zeroDensitySum l σ T))
  · calc T⁻¹ * ((q : ℝ) * T) ^ ε *
          ∫ σ in (1 / 2 : ℝ)..1,
            (T * (l.totient : ℝ) * y ^ (θ + ε) *
              (y ^ (σ + ε) * DirichletCharacter.zeroDensitySum l σ T))
        ≤ 1 * ((q : ℝ) * M_T) ^ ε * (C_int * volume.real (Set.Ioc (1 / 2 : ℝ) 1)) :=
          mul_le_mul (mul_le_mul hTinv hqT (by positivity) zero_le_one)
            hint_le hint_nn (by positivity)
      _ = ((q : ℝ) * M_T) ^ ε * (C_int * volume.real (Set.Ioc (1 / 2 : ℝ) 1)) := by ring
  · push Not at hint_nn
    have hneg : T⁻¹ * ((q : ℝ) * T) ^ ε *
        (∫ σ in (1 / 2 : ℝ)..1,
          (T * (l.totient : ℝ) * y ^ (θ + ε) *
            (y ^ (σ + ε) * DirichletCharacter.zeroDensitySum l σ T))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hint_nn.le
    exact hneg.trans (by
      have : 1 ≤ M_T := le_max_left _ _
      positivity)

private lemma zeroDensitySumFrom_eq_zero_of_lt (l : ℕ) [NeZero l] (σ : ℝ) {T₀ T : ℝ}
    (hT : T < T₀) :
    DirichletCharacter.zeroDensitySumFrom l σ T₀ T = 0 := by
  rw [DirichletCharacter.zeroDensitySumFrom_def]
  refine Finset.sum_eq_zero fun χ _ ↦ ?_
  have hemp : DirichletCharacter.zeroDensityFinsetFrom χ σ T₀ T = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun ρ hρ ↦ ?_
    rcases (DirichletCharacter.mem_zeroDensityFinsetFrom.mp hρ).2.2.2.2 with ⟨hlo, hhi⟩
    linarith
  simp [DirichletCharacter.zeroDensityCountFrom_def, hemp]

private lemma sSup_image_eq_zero_of_forall_eq_zero {S : Set ℝ} (hS : S.Nonempty)
    {f : ℝ → ℝ} (hf : ∀ T ∈ S, f T = 0) :
    sSup (f '' S) = 0 := by
  have himg : f '' S = {(0 : ℝ)} := by
    calc f '' S = (fun _ : ℝ ↦ (0 : ℝ)) '' S := Set.image_congr hf
      _ = {(0 : ℝ)} := hS.image_const 0
  rw [himg, csSup_singleton]

private lemma not_two_le_mul_rpow_neg_half_two_five_quarters {C : ℝ} (hC : 0 < C)
    (h : ∀ (q : ℕ) [NeZero q],
      (2 : ℝ) ≤ C * ((q : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 : ℝ) + 1 / 4))) :
    False := by
  set m : ℕ := 4 * ⌈C⌉₊ + 4
  have hm_pos : 0 < m := by dsimp only [m]; omega
  set q : ℕ := m ^ 2
  have hq_ne : NeZero q := ⟨pow_ne_zero 2 hm_pos.ne'⟩
  have hspec := @h q hq_ne
  have hm_r_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hq_pow : (q : ℝ) ^ (-(1 / 2 : ℝ)) = (m : ℝ)⁻¹ := by
    dsimp only [q]
    rw [Nat.cast_pow, ← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul hm_r_pos.le, Nat.cast_ofNat,
      show (2 : ℝ) * (-(1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  have h2_pow : (2 : ℝ) ^ ((1 : ℝ) + 1 / 4) ≤ 4 := by
    calc (2 : ℝ) ^ ((1 : ℝ) + 1 / 4)
        ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      _ = 4 := by norm_num
  have h4C_lt_m : 4 * C < (m : ℝ) := by
    have hceil : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
    dsimp only [m]; push_cast; linarith
  have hrhs_lt : C * ((q : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 : ℝ) + 1 / 4)) < 1 := by
    rw [hq_pow]
    calc C * ((m : ℝ)⁻¹ * (2 : ℝ) ^ ((1 : ℝ) + 1 / 4))
        ≤ C * ((m : ℝ)⁻¹ * 4) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h2_pow (inv_nonneg.mpr hm_r_pos.le)) hC.le
      _ = 4 * C / (m : ℝ) := by ring
      _ < 1 := (div_lt_one hm_r_pos).mpr h4C_lt_m
  linarith

/-- **Unconditional counterexample to the product-integrand zero-density bound** (with ordinate
cutoff $10$): for $\delta = 1/8 > 0$, $\theta = 3/4 \in [1/2 + \delta, 1 - \delta]$, and
$\varepsilon = 1/4 > 0$, no constant $C > 0$ satisfies the Maier–Sankaranarayanan inequality when
the `+` sign inside the $\sigma$-integral is replaced by multiplication, over the nonempty compact
height interval $[1, \max(1, (x / d)^3)]$. -/
theorem not_exists_ms_product_integrand_bound_band :
    let δ : ℝ := 1 / 8
    let θ : ℝ := 3 / 4
    let ε : ℝ := 1 / 4
    0 < δ ∧ 1 / 2 + δ ≤ θ ∧ θ ≤ 1 - δ ∧ 0 < ε ∧
      ¬ ∃ C : ℝ, 0 < C ∧ ∀ (x α : ℝ) (q : ℕ) [NeZero q] (r : ℤ),
        1 ≤ x → Nat.Coprime r.natAbs q →
          ‖moebiusExpSum x α‖ ≤
            C * ((q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 + ε) +
              ∑ d ∈ q.divisors.attach,
                ((q / d.1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (Nat.totient (q / d.1) : ℝ)⁻¹ *
                  (1 + x * |α - (r : ℝ) / q|) *
                  sSup ((fun T : ℝ ↦ T⁻¹ * ((q : ℝ) * T) ^ ε *
                    ∫ σ in (1 / 2 : ℝ)..1,
                      (T * (Nat.totient (q / d.1) : ℝ) * (x / (d.1 : ℝ)) ^ (θ + ε) *
                        ((x / (d.1 : ℝ)) ^ (σ + ε) *
                          DirichletCharacter.zeroDensitySumFrom (q / d.1) σ 10 T))) ''
                    Set.Icc (1 : ℝ) (max 1 ((x / (d.1 : ℝ)) ^ 3)))) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨C, hC, hbd⟩
  refine not_two_le_mul_rpow_neg_half_two_five_quarters hC fun q _ ↦ ?_
  have hcop : Nat.Coprime (1 : ℤ).natAbs q := Nat.coprime_one_left q
  have hspec := hbd 2 (1 / 2) q 1 (by norm_num) hcop
  rw [norm_moebiusExpSum_two_half] at hspec
  have hsum_zero : ∑ d ∈ q.divisors.attach,
      ((q / d.1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (Nat.totient (q / d.1) : ℝ)⁻¹ *
        (1 + (2 : ℝ) * |(1 / 2 : ℝ) - ((1 : ℤ) : ℝ) / q|) *
        sSup ((fun T : ℝ ↦ T⁻¹ * ((q : ℝ) * T) ^ (1 / 4 : ℝ) *
          ∫ σ in (1 / 2 : ℝ)..1,
            (T * (Nat.totient (q / d.1) : ℝ) * ((2 : ℝ) / (d.1 : ℝ)) ^ ((3 / 4 : ℝ) + 1 / 4) *
              (((2 : ℝ) / (d.1 : ℝ)) ^ (σ + 1 / 4) *
                DirichletCharacter.zeroDensitySumFrom (q / d.1) σ 10 T))) ''
          Set.Icc (1 : ℝ) (max 1 (((2 : ℝ) / (d.1 : ℝ)) ^ 3))) = 0 := by
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    have hd1 : (1 : ℝ) ≤ (d.1 : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_mem_divisors d.2)
    have hdiv_le : (2 : ℝ) / (d.1 : ℝ) ≤ 2 := div_le_self (by norm_num) hd1
    have hdiv_nn : 0 ≤ (2 : ℝ) / (d.1 : ℝ) := by positivity
    have hmax_lt10 : max (1 : ℝ) (((2 : ℝ) / (d.1 : ℝ)) ^ 3) < 10 := by
      have hpow : ((2 : ℝ) / (d.1 : ℝ)) ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ hdiv_nn hdiv_le 3
      exact max_lt (by norm_num) (by linarith [show (2 : ℝ) ^ 3 = 8 by norm_num])
    have hS_ne : (Set.Icc (1 : ℝ) (max 1 (((2 : ℝ) / (d.1 : ℝ)) ^ 3))).Nonempty :=
      Set.nonempty_Icc.mpr (le_max_left _ _)
    have hsup0 : sSup ((fun T : ℝ ↦ T⁻¹ * ((q : ℝ) * T) ^ (1 / 4 : ℝ) *
        ∫ σ in (1 / 2 : ℝ)..1,
          (T * (Nat.totient (q / d.1) : ℝ) * ((2 : ℝ) / (d.1 : ℝ)) ^ ((3 / 4 : ℝ) + 1 / 4) *
            (((2 : ℝ) / (d.1 : ℝ)) ^ (σ + 1 / 4) *
              DirichletCharacter.zeroDensitySumFrom (q / d.1) σ 10 T))) ''
        Set.Icc (1 : ℝ) (max 1 (((2 : ℝ) / (d.1 : ℝ)) ^ 3))) = 0 := by
      refine sSup_image_eq_zero_of_forall_eq_zero hS_ne fun T hT ↦ ?_
      have hT_lt10 : T < 10 := hT.2.trans_lt hmax_lt10
      have hint0 : (∫ σ in (1 / 2 : ℝ)..1,
          (T * (Nat.totient (q / d.1) : ℝ) * ((2 : ℝ) / (d.1 : ℝ)) ^ ((3 / 4 : ℝ) + 1 / 4) *
            (((2 : ℝ) / (d.1 : ℝ)) ^ (σ + 1 / 4) *
              DirichletCharacter.zeroDensitySumFrom (q / d.1) σ 10 T))) = 0 := by
        simp [zeroDensitySumFrom_eq_zero_of_lt (q / d.1) _ hT_lt10]
      rw [hint0, mul_zero]
    rw [hsup0, mul_zero]
  simpa only [hsum_zero, add_zero] using hspec

/-- **Conditional counterexample to the product-integrand zero-density bound** (for the full
character-summed zero count `zeroDensitySum` under `GeneralizedRiemannHypothesis`): for
$\delta = 1/8 > 0$, $\theta = 3/4 \in [1/2 + \delta, 1 - \delta]$, and $\varepsilon = 1/4 > 0$,
no constant $C > 0$ satisfies the Maier–Sankaranarayanan inequality when the `+` sign inside the
$\sigma$-integral is replaced by multiplication, over the nonempty compact height interval
$[1, \max(1, (x / d)^3)]$. -/
theorem not_exists_ms_product_integrand_bound_of_grh
    (hGRH : GeneralizedRiemannHypothesis) :
    let δ : ℝ := 1 / 8
    let θ : ℝ := 3 / 4
    let ε : ℝ := 1 / 4
    0 < δ ∧ 1 / 2 + δ ≤ θ ∧ θ ≤ 1 - δ ∧ 0 < ε ∧
      ¬ ∃ C : ℝ, 0 < C ∧ ∀ (x α : ℝ) (q : ℕ) [NeZero q] (r : ℤ),
        1 ≤ x → Nat.Coprime r.natAbs q →
          ‖moebiusExpSum x α‖ ≤
            C * ((q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 + ε) +
              ∑ d ∈ q.divisors.attach,
                ((q / d.1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (Nat.totient (q / d.1) : ℝ)⁻¹ *
                  (1 + x * |α - (r : ℝ) / q|) *
                  sSup ((fun T : ℝ ↦ T⁻¹ * ((q : ℝ) * T) ^ ε *
                    ∫ σ in (1 / 2 : ℝ)..1,
                      (T * (Nat.totient (q / d.1) : ℝ) * (x / (d.1 : ℝ)) ^ (θ + ε) *
                        ((x / (d.1 : ℝ)) ^ (σ + ε) *
                          DirichletCharacter.zeroDensitySum (q / d.1) σ T))) ''
                    Set.Icc (1 : ℝ) (max 1 ((x / (d.1 : ℝ)) ^ 3)))) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hQ : GeneralizedQuasiRiemannHypothesis (1 / 2) :=
    generalizedQuasiRiemannHypothesis_half_iff.mpr hGRH
  rintro ⟨C, hC, hbd⟩
  refine not_two_le_mul_rpow_neg_half_two_five_quarters hC fun q _ ↦ ?_
  have hcop : Nat.Coprime (1 : ℤ).natAbs q := Nat.coprime_one_left q
  have hspec := hbd 2 (1 / 2) q 1 (by norm_num) hcop
  rw [norm_moebiusExpSum_two_half] at hspec
  have hsum_zero : ∑ d ∈ q.divisors.attach,
      ((q / d.1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (Nat.totient (q / d.1) : ℝ)⁻¹ *
        (1 + (2 : ℝ) * |(1 / 2 : ℝ) - ((1 : ℤ) : ℝ) / q|) *
        sSup ((fun T : ℝ ↦ T⁻¹ * ((q : ℝ) * T) ^ (1 / 4 : ℝ) *
          ∫ σ in (1 / 2 : ℝ)..1,
            (T * (Nat.totient (q / d.1) : ℝ) * ((2 : ℝ) / (d.1 : ℝ)) ^ ((3 / 4 : ℝ) + 1 / 4) *
              (((2 : ℝ) / (d.1 : ℝ)) ^ (σ + 1 / 4) *
                DirichletCharacter.zeroDensitySum (q / d.1) σ T))) ''
          Set.Icc (1 : ℝ) (max 1 (((2 : ℝ) / (d.1 : ℝ)) ^ 3))) = 0 := by
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    have hS_ne : (Set.Icc (1 : ℝ) (max 1 (((2 : ℝ) / (d.1 : ℝ)) ^ 3))).Nonempty :=
      Set.nonempty_Icc.mpr (le_max_left _ _)
    have hsup0 : sSup ((fun T : ℝ ↦ T⁻¹ * ((q : ℝ) * T) ^ (1 / 4 : ℝ) *
        ∫ σ in (1 / 2 : ℝ)..1,
          (T * (Nat.totient (q / d.1) : ℝ) * ((2 : ℝ) / (d.1 : ℝ)) ^ ((3 / 4 : ℝ) + 1 / 4) *
            (((2 : ℝ) / (d.1 : ℝ)) ^ (σ + 1 / 4) *
              DirichletCharacter.zeroDensitySum (q / d.1) σ T))) ''
        Set.Icc (1 : ℝ) (max 1 (((2 : ℝ) / (d.1 : ℝ)) ^ 3))) = 0 := by
      refine sSup_image_eq_zero_of_forall_eq_zero hS_ne fun T _ ↦ ?_
      have hint0 : (∫ σ in (1 / 2 : ℝ)..1,
          (T * (Nat.totient (q / d.1) : ℝ) * ((2 : ℝ) / (d.1 : ℝ)) ^ ((3 / 4 : ℝ) + 1 / 4) *
            (((2 : ℝ) / (d.1 : ℝ)) ^ (σ + 1 / 4) *
              DirichletCharacter.zeroDensitySum (q / d.1) σ T))) = 0 := by
        rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun σ hσ ↦ ?_
        rw [DirichletCharacter.zeroDensitySum_eq_zero_of_generalizedQuasiRiemannHypothesis
          (q / d.1) hQ hσ.1 T, mul_zero, mul_zero]
      rw [hint0, mul_zero]
    rw [hsup0, mul_zero]
  simpa only [hsum_zero, add_zero] using hspec

end Papers.arxiv_2204_04613
