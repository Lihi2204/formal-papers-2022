module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Zhang, "On fractional sums of the
   divisor functions", arXiv:2207.00923, https://arxiv.org/abs/2207.00923, DOI:
   https://doi.org/10.1142/S1793042123500665. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2207_00923/README.md.
-/

public import PaperLib.NumberTheory.ExponentialSum.Monomial.JetExponentPair
public import PaperLib.NumberTheory.ExponentialSum.Monomial.TrilinearMonomialSum
public import PaperLib.NumberTheory.ExponentialSum.Monomial.VaalerSawtooth

/-!
# Section 2 Auxiliary Lemmas (Lemmas 2.1, 2.2, and 2.3)

This module formalizes the three auxiliary lemmas stated at the start of Section 2 of Wei Zhang,
*On fractional sums of the divisor functions*, `arXiv:2207.00923v1` (lines 204--246), all under
standard Lean axioms:

1. **Lemma 2.1 (`\label{LWY}`, lines 204--223)**: the Liu--Wu--Yang trilinear monomial exponential
   sum bound for $S_\delta(H, M, N)$ (`trilinearSum`, `lemma_LWY`, `lemma_LWY_of_one_le`).
2. **Lemma 2.2 (`\label{z3}`, lines 225--236)**: Vaaler's trigonometric polynomial approximation to
   the sawtooth function $\psi(x) = x - \lfloor x \rfloor - 1/2$, together with a concrete
   counterexample (`not_norm_vaalerSawtoothUnsigned_sub_sawtooth_le`) refuting the literal unsigned
   formula in `main.tex:228` and the sharp repaired statement (`lemma_z3_vaaler_approx`) with the
   standard leading minus sign from Graham--Kolesnik Theorem A.6 / Vaaler Theorem 18.
3. **Lemma 2.3 (`\label{z2}`, lines 240--246)**: the one-dimensional exponent-pair bound on a
   dyadic interval $(X, 2X]$ (`lemma_z2`, `lemma_z2_finiteJet`).

## Main declarations

- `Papers.arxiv_2207_00923.trilinearSum`, `Papers.arxiv_2207_00923.trilinearSum_def`,
  `Papers.arxiv_2207_00923.lemma_LWY`, `Papers.arxiv_2207_00923.lemma_LWY_of_one_le`:
  Lemma 2.1.
- `Papers.arxiv_2207_00923.vaalerSawtoothUnsigned`,
  `Papers.arxiv_2207_00923.vaalerSawtoothUnsigned_def`,
  `Papers.arxiv_2207_00923.not_norm_vaalerSawtoothUnsigned_sub_sawtooth_le`: counterexample to the
  missing minus sign in Lemma 2.2 (`main.tex:228`).
- `Papers.arxiv_2207_00923.lemma_z3_weight_formula`,
  `Papers.arxiv_2207_00923.lemma_z3_sawtooth_formula`,
  `Papers.arxiv_2207_00923.lemma_z3_error_formula`,
  `Papers.arxiv_2207_00923.lemma_z3_error_nonneg`,
  `Papers.arxiv_2207_00923.lemma_z3_vaaler_approx`: repaired Lemma 2.2.
- `Papers.arxiv_2207_00923.lemma_z2`, `Papers.arxiv_2207_00923.lemma_z2_finiteJet`:
  Lemma 2.3.

## Source correspondence

`main.tex` (`arXiv:2207.00923v1`), Section 2 (lines 204--246):
- Lemma 2.1 (`\label{LWY}`, lines 204--223): `trilinearSum`, `lemma_LWY`, `lemma_LWY_of_one_le`.
- Lemma 2.2 (`\label{z3}`, lines 225--236): `vaalerSawtoothUnsigned`,
  `not_norm_vaalerSawtoothUnsigned_sub_sawtooth_le`, `lemma_z3_weight_formula`,
  `lemma_z3_sawtooth_formula`, `lemma_z3_error_formula`, `lemma_z3_error_nonneg`,
  `lemma_z3_vaaler_approx`.
- Lemma 2.3 (`\label{z2}`, lines 240--246): `lemma_z2`, `lemma_z2_finiteJet`.

## Formalization Notes

In Lemma 2.2 (`\label{z3}`, `main.tex:228`), the definition of
$\psi^*(x)$ omits the leading minus sign from Graham--Kolesnik Theorem A.6 / Vaaler Theorem 18
(whereas `\label{c1}` at `main.tex:287-289` fixes the sawtooth sign convention
$\psi(x) = x - \lfloor x \rfloor - 1/2$). At $H = 1$ and $x = 1/4$, the unsigned sum gives
$|\psi^*_{\mathrm{unsigned}}(1/4) - \psi(1/4)| = (2\pi)^{-1} + 1/4 > 1/4 = \delta(1/4)$
(`not_norm_vaalerSawtoothUnsigned_sub_sawtooth_le`). Restoring the minus sign
(`CircleMethod.vaalerSawtooth`) recovers the inequality for all $H \ge 1$ and $x \in \mathbb{R}$
(`lemma_z3_vaaler_approx`) without affecting any downstream proof. See
`Papers/arxiv_2207_00923/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2207_00923

/-! ### 1. Lemma 2.1: Trilinear Monomial Exponential Sum Bound -/

section Lemma21

/-- The denominator-perturbed trilinear monomial exponential sum $S_\delta(H, M, N)$ from
Lemma 2.1 (`\label{LWY}`, `main.tex:207-210`):
$$S_\delta(H, M, N) := \sum_{H < h \le 2H} \sum_{M < m \le 2M} \sum_{N < n \le 2N}
  a(h, n)\, b(m)\, e\!\left(X \frac{M^\beta N^\gamma}{H^\alpha}
    \frac{h^\alpha}{m^\beta n^\gamma + \delta}\right).$$ -/
noncomputable def trilinearSum (α β γ X H M N δ : ℝ)
    (a : ℕ → ℕ → ℂ) (b : ℕ → ℂ) : ℂ :=
  CircleMethod.trilinearMonomialSum α β γ X H M N δ a b

/-- Definitional unfolding of `trilinearSum`. -/
theorem trilinearSum_def (α β γ X H M N δ : ℝ) (a : ℕ → ℕ → ℂ) (b : ℕ → ℂ) :
    trilinearSum α β γ X H M N δ a b =
      ∑ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊,
        ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
          ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
            a h n * b m *
              CircleMethod.stdExp (X * (M ^ β * N ^ γ / H ^ α) *
                ((h : ℝ) ^ α / ((m : ℝ) ^ β * (n : ℝ) ^ γ + δ))) :=
  CircleMethod.trilinearMonomialSum_def α β γ X H M N δ a b

/-- **Lemma 2.1 (`\label{LWY}`, `main.tex:204-223`)** for arbitrarily small
$\varepsilon \in (0, 1/2]$ and all $X > 0$: for any $\alpha, \beta, \gamma > 0$ and any
finite-jet exponent pair $(\kappa, \lambda)$,
$$\|S_\delta(H, M, N)\| \le C \left(
  \bigl(X^\kappa H^{2+\kappa} M^{1+\kappa+\lambda} N^{2+\kappa}\bigr)^{1/(2+2\kappa)} +
  H M^{1/2} N + H^{1/2} M N^{1/2} + X^{-1/2} H M N\right) X^\varepsilon$$
uniformly for $X > 0$, $H, M, N \ge 1$, $H \le N^{\gamma - 1} M^\beta$,
$|\delta| \le 1/\varepsilon$, and complex coefficients $|a(h, n)| \le 1$, $|b(m)| \le 1$. -/
theorem lemma_LWY {α β γ κ lam ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hpair : CircleMethod.IsFiniteJetExponentPair κ lam)
    (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X H M N δ : ℝ} {a : ℕ → ℕ → ℂ} {b : ℕ → ℂ},
        0 < X → 1 ≤ H → 1 ≤ M → 1 ≤ N →
        H ≤ N ^ (γ - 1) * M ^ β → |δ| ≤ ε⁻¹ →
        (∀ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖a h n‖ ≤ 1) →
        (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖b m‖ ≤ 1) →
        ‖trilinearSum α β γ X H M N δ a b‖ ≤
          C * ((X ^ κ * H ^ (2 + κ) * M ^ (1 + κ + lam) * N ^ (2 + κ)) ^ ((2 + 2 * κ)⁻¹) +
            H * M ^ ((1 : ℝ) / 2) * N +
            H ^ ((1 : ℝ) / 2) * M * N ^ ((1 : ℝ) / 2) +
            X ^ (-(1 : ℝ) / 2) * H * M * N) * X ^ ε :=
  CircleMethod.exists_norm_trilinearMonomialSum_le_of_le_half hα hβ hγ hpair hε hε_half

/-- **Lemma 2.1 (`\label{LWY}`, `main.tex:204-223`)** for arbitrary $\varepsilon > 0$ and $X \ge 1$.
-/
theorem lemma_LWY_of_one_le {α β γ κ lam ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hpair : CircleMethod.IsFiniteJetExponentPair κ lam)
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X H M N δ : ℝ} {a : ℕ → ℕ → ℂ} {b : ℕ → ℂ},
        1 ≤ X → 1 ≤ H → 1 ≤ M → 1 ≤ N →
        H ≤ N ^ (γ - 1) * M ^ β → |δ| ≤ ε⁻¹ →
        (∀ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖a h n‖ ≤ 1) →
        (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖b m‖ ≤ 1) →
        ‖trilinearSum α β γ X H M N δ a b‖ ≤
          C * ((X ^ κ * H ^ (2 + κ) * M ^ (1 + κ + lam) * N ^ (2 + κ)) ^ ((2 + 2 * κ)⁻¹) +
            H * M ^ ((1 : ℝ) / 2) * N +
            H ^ ((1 : ℝ) / 2) * M * N ^ ((1 : ℝ) / 2) +
            X ^ (-(1 : ℝ) / 2) * H * M * N) * X ^ ε :=
  CircleMethod.exists_norm_trilinearMonomialSum_le hα hβ hγ hpair hε

end Lemma21

/-! ### 2. Lemma 2.2: Vaaler's Sawtooth Approximation & Sign Note -/

section Lemma22

/-- The literal unsigned trigonometric polynomial written in Lemma 2.2 (`main.tex:228`):
$$\psi^*_{\mathrm{unsigned}}(H, x) :=
  \sum_{1 \le |h| \le H} (2\pi i h)^{-1} W\!\left(\frac{h}{H + 1}\right) e(h x),$$
which omits the leading minus sign of Vaaler's Theorem 18 / Graham--Kolesnik Theorem A.6. -/
noncomputable def vaalerSawtoothUnsigned (H : ℕ) (x : ℝ) : ℂ :=
  ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0,
    (2 * (Real.pi : ℂ) * Complex.I * (h : ℂ))⁻¹ *
      (CircleMethod.vaalerWeight ((h : ℝ) / ((H : ℝ) + 1)) : ℂ) *
      CircleMethod.stdExp ((h : ℝ) * x)

/-- Definitional unfolding of `vaalerSawtoothUnsigned`. -/
theorem vaalerSawtoothUnsigned_def (H : ℕ) (x : ℝ) :
    vaalerSawtoothUnsigned H x =
      ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0,
        (2 * (Real.pi : ℂ) * Complex.I * (h : ℂ))⁻¹ *
          (CircleMethod.vaalerWeight ((h : ℝ) / ((H : ℝ) + 1)) : ℂ) *
          CircleMethod.stdExp ((h : ℝ) * x) := by
  rfl

/-- **Counterexample to the missing minus sign in Lemma 2.2 (`main.tex:228`)**: at $H = 1$ and
$x = 1/4$, the unsigned sum `vaalerSawtoothUnsigned 1 (1 / 4)` equals $(2\pi)^{-1} > 0$, whereas
$\psi(1/4) = -1/4$ and $\delta(1/4) = 1/4$, so
$\|\psi^*_{\mathrm{unsigned}}(1, 1/4) - \psi(1/4)\| = (2\pi)^{-1} + 1/4 > 1/4 = \delta(1/4)$.
See `Papers/arxiv_2207_00923/README.md` (`## Formalization Notes`). -/
theorem not_norm_vaalerSawtoothUnsigned_sub_sawtooth_le :
    ¬ (∀ H : ℕ, 1 ≤ H → ∀ x : ℝ,
      ‖vaalerSawtoothUnsigned H x - (CircleMethod.sawtooth x : ℂ)‖ ≤
        CircleMethod.vaalerError H x) := by
  intro hall
  have h1 := hall 1 le_rfl (1 / 4 : ℝ)
  have hset : (Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)).erase 0 = {(-1 : ℤ), (1 : ℤ)} := by
    decide
  have hW_half : CircleMethod.vaalerWeight ((1 : ℝ) / 2) = 1 / 2 := by
    rw [CircleMethod.vaalerWeight_eq_cot_of_ne_zero (by norm_num)]
    have hcot : Real.cot (Real.pi * ((1 : ℝ) / 2)) = 0 := by
      rw [Real.cot_eq_cos_div_sin, show Real.pi * ((1 : ℝ) / 2) = Real.pi / 2 by ring,
        Real.cos_pi_div_two, zero_div]
    rw [hcot]; norm_num
  have hW_neg_half : CircleMethod.vaalerWeight (-(1 : ℝ) / 2) = 1 / 2 := by
    rw [CircleMethod.vaalerWeight_eq_cot_of_ne_zero (by norm_num)]
    have hcot : Real.cot (Real.pi * (-(1 : ℝ) / 2)) = 0 := by
      rw [Real.cot_eq_cos_div_sin, show Real.pi * (-(1 : ℝ) / 2) = -(Real.pi / 2) by ring,
        Real.cos_neg, Real.cos_pi_div_two, zero_div]
    rw [hcot]; norm_num
  have hexp_pos : CircleMethod.stdExp ((1 : ℝ) / 4) = Complex.I := by
    rw [CircleMethod.stdExp_def]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((1 / 4 : ℝ) : ℂ) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hexp_neg : CircleMethod.stdExp (-(1 : ℝ) / 4) = -Complex.I := by
    rw [CircleMethod.stdExp_def]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((-1 / 4 : ℝ) : ℂ) =
        ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have huns : vaalerSawtoothUnsigned 1 (1 / 4 : ℝ) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
    rw [vaalerSawtoothUnsigned_def, hset, Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1)]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    norm_num [show (-(1 : ℝ)) / ((1 : ℝ) + 1) = -(1 : ℝ) / 2 by ring,
      show (1 : ℝ) / ((1 : ℝ) + 1) = (1 : ℝ) / 2 by ring,
      hW_neg_half, hW_half, hexp_neg, hexp_pos]
    rw [show -(1 / 4 : ℝ) = -(1 : ℝ) / 4 by ring, hexp_neg]
    field_simp [hpi, hI]
    norm_num [Complex.I_sq]
  have hsaw : CircleMethod.sawtooth (1 / 4 : ℝ) = -(1 / 4 : ℝ) := by
    rw [CircleMethod.sawtooth_of_mem_Ico ⟨by norm_num, by norm_num⟩]; norm_num
  have herr : CircleMethod.vaalerError 1 (1 / 4 : ℝ) = 1 / 4 := by
    have hsin : Real.sin (Real.pi * (1 / 4 : ℝ)) ≠ 0 := by
      rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four]
      positivity
    rw [CircleMethod.vaalerError_eq_sin_sq hsin]
    rw [show Real.pi * (((1 : ℕ) : ℝ) + 1) * (1 / 4 : ℝ) = Real.pi / 2 by push_cast; ring,
      show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring,
      Real.sin_pi_div_two, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [huns, hsaw, herr, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
  have hpi_pos : 0 < (2 * Real.pi)⁻¹ := by positivity
  rw [abs_of_nonneg (by linarith)] at h1
  linarith

/-- **Lemma 2.2 (`\label{z3}`, `main.tex:226-227`)**: cotangent formula for Vaaler's weight
$W(t) = \pi t (1 - |t|) \cot(\pi t) + |t|$ on $t \ne 0$ (in particular $0 < |t| < 1$). -/
theorem lemma_z3_weight_formula {t : ℝ} (ht0 : 0 < |t|) :
    CircleMethod.vaalerWeight t = Real.pi * t * (1 - |t|) * Real.cot (Real.pi * t) + |t| :=
  CircleMethod.vaalerWeight_eq_cot_of_ne_zero (abs_pos.mp ht0)

/-- **Lemma 2.2 (`\label{z3}`, repaired `main.tex:228`)**: Fourier expansion of Vaaler's sawtooth
approximant $\psi^*_H(x) = -\sum_{1 \le |h| \le H} (2\pi i h)^{-1} W(h/(H+1)) e(h x)$ (with the
leading minus sign restored). -/
theorem lemma_z3_sawtooth_formula (H : ℕ) (x : ℝ) :
    (CircleMethod.vaalerSawtooth H x : ℂ) =
      -∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0,
        (2 * (Real.pi : ℂ) * Complex.I * (h : ℂ))⁻¹ *
          (CircleMethod.vaalerWeight ((h : ℝ) / ((H : ℝ) + 1)) : ℂ) *
          CircleMethod.stdExp ((h : ℝ) * x) :=
  CircleMethod.vaalerSawtooth_coe_eq_neg_sum H x

/-- **Lemma 2.2 (`\label{z3}`, `main.tex:230-232`)**: Fourier expansion of Vaaler's Fejér majorant
$\delta_H(x) = \frac{1}{2H + 2} \sum_{|h| \le H} (1 - |h|/(H+1)) e(h x)$. -/
theorem lemma_z3_error_formula (H : ℕ) (x : ℝ) :
    (CircleMethod.vaalerError H x : ℂ) =
      (2 * ((H : ℂ) + 1))⁻¹ *
        ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          ((1 - |(h : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) * CircleMethod.stdExp ((h : ℝ) * x) :=
  CircleMethod.vaalerError_coe_eq_sum H x

/-- **Lemma 2.2 (`\label{z3}`, `main.tex:233`)**: nonnegativity $\delta_H(x) \ge 0$. -/
theorem lemma_z3_error_nonneg (H : ℕ) (x : ℝ) : 0 ≤ CircleMethod.vaalerError H x :=
  CircleMethod.vaalerError_nonneg H x

/-- **Lemma 2.2 (`\label{z3}`, repaired `main.tex:234-235`)**: Vaaler's pointwise approximation
inequality $|\psi^*_H(x) - \psi(x)| \le \delta_H(x)$ for all $H \in \mathbb{N}$ and
$x \in \mathbb{R}$. -/
theorem lemma_z3_vaaler_approx (H : ℕ) (x : ℝ) :
    |CircleMethod.vaalerSawtooth H x - CircleMethod.sawtooth x| ≤
      CircleMethod.vaalerError H x :=
  CircleMethod.abs_vaalerSawtooth_sub_sawtooth_le H x

end Lemma22

/-! ### 3. Lemma 2.3: One-Dimensional Exponent-Pair Bound -/

section Lemma23

/-- **Lemma 2.3 (`\label{z2}`, `main.tex:240-246`)**: for any Graham--Kolesnik exponent pair
$(\kappa, \lambda)$ and monomial exponent $s > 0$, there exist $\varepsilon \in (0, 1/2)$ and
$C > 0$ such that for all $X \ge 1$, $Y > 0$, and every phase $g$ satisfying the $s$-monomial
derivative condition on $[X, 2X]$ with scale $Y$,
$$\Bigl\|\sum_{X < n \le 2X} e(g(n))\Bigr\| \le C\bigl(Y^\kappa X^\lambda + Y^{-1}\bigr).$$ -/
theorem lemma_z2 {κ lam s : ℝ}
    (hpair : CircleMethod.IsExponentPair κ lam) (hs : 0 < s) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (X Y : ℝ) (g : ℝ → ℝ),
        1 ≤ X → 0 < Y →
        CircleMethod.HasMonomialSmoothScale g X X s Y ε →
        ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, CircleMethod.stdExp (g n)‖ ≤
          C * (Y ^ κ * X ^ lam + Y⁻¹) := by
  obtain ⟨_, _, _, _, hspec⟩ := CircleMethod.isExponentPair_iff.mp hpair
  obtain ⟨ε, hε0, hε1, C, hC, hbd⟩ := hspec s hs
  refine ⟨ε, hε0, hε1, C, hC, fun X Y g hX hY hg ↦ ?_⟩
  simpa [two_mul] using hbd X X Y g hX hX le_rfl hY hg

/-- **Lemma 2.3 (`\label{z2}`, finite-jet form)**: for any finite-jet exponent pair
$(\kappa, \lambda)$ and monomial exponent $s > 0$, there exist a finite jet order
$P \in \mathbb{N}$, $\varepsilon \in (0, 1/2)$, and $C > 0$ such that for all $X \ge 1$,
$Y > 0$, and every phase $g$ satisfying `CircleMethod.HasMonomialSmoothScaleUpTo P g X X s Y ε`,
$$\Bigl\|\sum_{X < n \le 2X} e(g(n))\Bigr\| \le C\bigl(Y^\kappa X^\lambda + Y^{-1}\bigr).$$ -/
theorem lemma_z2_finiteJet {κ lam s : ℝ}
    (hpair : CircleMethod.IsFiniteJetExponentPair κ lam) (hs : 0 < s) :
    ∃ P : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (X Y : ℝ) (g : ℝ → ℝ),
        1 ≤ X → 0 < Y →
        CircleMethod.HasMonomialSmoothScaleUpTo P g X X s Y ε →
        ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, CircleMethod.stdExp (g n)‖ ≤
          C * (Y ^ κ * X ^ lam + Y⁻¹) := by
  obtain ⟨_, _, _, _, hspec⟩ := CircleMethod.isFiniteJetExponentPair_iff.mp hpair
  obtain ⟨P, ε, hε0, hε1, C, hC, hbd⟩ := hspec s hs
  refine ⟨P, ε, hε0, hε1, C, hC, fun X Y g hX hY hg ↦ ?_⟩
  simpa [two_mul] using hbd X X Y g hX hX le_rfl hY hg

end Lemma23

end Papers.arxiv_2207_00923
