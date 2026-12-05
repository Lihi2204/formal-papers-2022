module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "On the Dotsenko-Fateev
   complex twin of the Selberg integral and its extensions", arXiv:2212.09112 (arXiv:2212.09112v1),
   https://arxiv.org/abs/2212.09112, DOI: https://doi.org/10.1007/s11139-023-00804-3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09112.DotsenkoFateevAnalytic
public import Papers.arxiv_2212_09112.TheoremTwo

/-!
# Evaluation of the Extended Dotsenko–Fateev–Aomoto and Classical Complex Selberg Integrals

Completes the evaluation of the extended Dotsenko–Fateev–Aomoto Corollary (`\label{eq:dfa}`,
Remark a), Section 2.6) and the classical complex Selberg integral from
Yu. A. Neretin, *On the Dotsenko-Fateev complex twin of the Selberg integral and its extensions*
(`arXiv:2212.09112v1`):

1. **Narrow-domain specialization ($m = n$, $\lfloor \theta \rfloor > 0$)**:
   - `dotsenkoFateevIntegral_eq_of_trapezoidConv` derives Eq. on
     `IsNeretinTrapezoidConv n n` directly from Theorem 2 (`neretinTrapezoidIntegral_eq`),
     canceling the sign `(-1) ^ (ν.diff * (n * (n - 1) / 2))` common to both
     `neretinTrapezoidIntegral_self` and `neretinTrapezoidRHS_self`.
2. **Full Forrester–Warnaar domain (`\label{eq:ds-convergence-1}`–`\label{eq:ds-convergence-3}`)**:
   - `dotsenkoFateevIntegral_eq_of_two_le` and `dotsenkoFateevIntegral_eq` remove the auxiliary
     positivity hypothesis $\lfloor \theta \rfloor > 0$ via analytic continuation along the
     preconnected shift domain `exists_preconnected_open_dfShift_domain` (Remark a)).
3. **Classical Dotsenko–Fateev twin of the Selberg integral**:
   - `dotsenkoFateevClassicalIntegral_eq_rhs`,
     `dotsenkoFateevClassicalIntegral_eq_sin_mul_selbergClassicalRHS_sq`, and
     `dotsenkoFateevClassicalIntegral_eq_sin_mul_selbergClassicalRHS_sq_of_two_le` evaluate
     $S_n^{\mathbb{C}}$ in terms of `selbergClassicalRHS` and sine
     reflection factors across all `1 ≤ n`.
4. **Non-vacuity, negative-$\lfloor \theta \rfloor$, and discrepancy witnesses**:
   - `dotsenkoFateevIntegral_two_nonzeroSpin_witness` (including inequality with
     `dotsenkoFateevPaperRHS`), `dotsenkoFateevIntegral_two_negFloor_nonzeroSpin_witness`
     ($\lfloor \theta \rfloor = -1 / 8 < 0$), and
     `dotsenkoFateevClassicalIntegral_gamma_typo_witness`.

## Main declarations

- `Papers.arxiv_2212_09112.dotsenkoFateevIntegral_eq_of_trapezoidConv`
- `Papers.arxiv_2212_09112.dotsenkoFateevIntegral_eq_of_two_le`,
  `Papers.arxiv_2212_09112.dotsenkoFateevIntegral_eq`,
  `Papers.arxiv_2212_09112.dotsenkoFateevIntegral_ne_zero`
- `Papers.arxiv_2212_09112.dotsenkoFateevClassicalIntegral_eq_rhs`,
  `dotsenkoFateevClassicalIntegral_eq_sin_mul_selbergClassicalRHS_sq`,
  `dotsenkoFateevClassicalIntegral_eq_sin_mul_selbergClassicalRHS_sq_of_two_le`
- `Papers.arxiv_2212_09112.dotsenkoFateevIntegral_two_nonzeroSpin_witness`,
  `Papers.arxiv_2212_09112.dotsenkoFateevIntegral_two_negFloor_nonzeroSpin_witness`,
  `Papers.arxiv_2212_09112.dotsenkoFateevClassicalIntegral_gamma_typo_witness`

## Source correspondence

- Yu. A. Neretin, *On the Dotsenko-Fateev complex twin of the Selberg integral and its
  extensions*, `arXiv:2212.09112v1`: `\label{eq:selberg}`,
  `\label{eq:ds-convergence-1}`–`\label{eq:ds-convergence-3}`, Corollary,
  Remark a), and Section 2.6.

## Formalization Notes

- In `arXiv:2212.09112v1`, Eq. retains `(-1) ^ (θ * n * (n - 1) / 2)` on the
  right-hand side, whereas uniting `(z_β - z_α)^(θ - 1/2)` with `(z_p - z_q)^1` at `m = n`
  produces the same sign on the left-hand side (`neretinTrapezoidIntegrand_self`), so the true
  identity has no `(-1)` prefactor (`dotsenkoFateevIntegral_two_nonzeroSpin_witness`).
- In `arXiv:2212.09112v1`, Eq. (line 428) prints `\sin\pi(\sigma + (j - 1)\gamma)`
  in place of `\sin\pi(\sigma + (j - 1)\theta)`
  (`dotsenkoFateevClassicalIntegral_gamma_typo_witness`).
-/

public section

namespace Papers.arxiv_2212_09112

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal Real

/-! ### 1. Narrow-domain derivation from Theorem 2 (`m = n`) -/

private lemma gammaC_zero_eq_zero : gammaC 0 = 0 := by
  have hnot : ¬ ((∃ m : ℕ, (0 : FieldExponent).fst = -(m : ℂ)) ∧
      (∃ n : ℕ, 1 - (0 : FieldExponent).snd = -(n : ℂ))) := by
    rintro ⟨_, n, hn⟩
    have hre := congrArg Complex.re hn
    simp only [FieldExponent.zero_snd, sub_zero, one_re, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [gammaC_eq_fst_div hnot]
  simp [Gamma_zero]

/-- Narrow-domain Corollary (`\label{eq:dfa}`, Section 2.6): setting `m = n` in Theorem 2
(`neretinTrapezoidIntegral_eq`) and canceling `(-1) ^ (ν.diff * (n * (n - 1) / 2))` yields
`dotsenkoFateevIntegral = dotsenkoFateevRHS`. -/
theorem dotsenkoFateevIntegral_eq_of_trapezoidConv {n : ℕ}
    {σ τ : Fin (n + 1 - n) → FieldExponent} {ν : FieldExponent}
    {θ : (j : Fin (n - n)) → Fin (n + j.1) → FieldExponent}
    (hconv : IsNeretinTrapezoidConv n n σ τ ν θ) :
    dotsenkoFateevIntegral n (σ ⟨0, by have := hconv.1.1; omega⟩)
        (τ ⟨0, by have := hconv.1.1; omega⟩) ν =
      dotsenkoFateevRHS n (σ ⟨0, by have := hconv.1.1; omega⟩)
        (τ ⟨0, by have := hconv.1.1; omega⟩) ν := by
  have hn : 1 ≤ n := hconv.1.1
  have hν0 : 0 < ν.floor := hconv.2.1
  have hνn : (n • ν).floor < 1 := hconv.2.2.1
  have hν1 : ν.floor < 1 := by
    rw [FieldExponent.floor_nsmul] at hνn
    have h1le : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [le_mul_of_one_le_left hν0.le h1le]
  have hgν : gammaC ν ≠ 0 := gammaC_ne_zero_of_floor_mem_Ioo hν0 hν1
  have heq := neretinTrapezoidIntegral_eq hconv
  rw [neretinTrapezoidIntegral_self hn, neretinTrapezoidRHS_self hn σ τ hgν θ,
    dotsenkoFateevPaperRHS_def] at heq
  have hsign : (-1 : ℂ) ^ (ν.diff * (n * (n - 1) / 2 : ℕ)) ≠ 0 :=
    zpow_ne_zero _ (by norm_num)
  exact mul_left_cancel₀ hsign heq

/-! ### 2. Full Forrester–Warnaar analytic continuation (`\label{eq:dfa}`, Remark a)) -/

/-- Extended Dotsenko–Fateev–Aomoto integral evaluation (`\label{eq:dfa}`, Remark a)) for `2 ≤ n`
across the full Forrester–Warnaar convergence domain `IsDotsenkoFateevConv n σ τ θ` away from the
removable ratio totalization at `θ = 0`. -/
theorem dotsenkoFateevIntegral_eq_of_two_le {n : ℕ} {σ τ θ : FieldExponent}
    (hn : 2 ≤ n) (hconv : IsDotsenkoFateevConv n σ τ θ) (hθ : θ ≠ 0) :
    dotsenkoFateevIntegral n σ τ θ = dotsenkoFateevRHS n σ τ θ := by
  let dσ : ℝ := (1 / 8 : ℝ) - σ.floor
  let dτ : ℝ := (1 / 8 : ℝ) - τ.floor
  let dθ : ℝ := 1 / (4 * (n : ℝ)) - θ.floor
  obtain ⟨Ω, r, _, hconn, hr_pos, h0_mem, hball_sub, hΩ_conv, hball_pos⟩ :=
    exists_preconnected_open_dfShift_domain hn hconv hθ
  let F : ℂ → ℂ := fun s ↦
    dotsenkoFateevIntegral n (dfShiftExp σ dσ s) (dfShiftExp τ dτ s) (dfShiftExp θ dθ s)
  let G : ℂ → ℂ := fun s ↦
    dotsenkoFateevRHS n (dfShiftExp σ dσ s) (dfShiftExp τ dτ s) (dfShiftExp θ dθ s)
  have hF : AnalyticOnNhd ℂ F Ω := fun s hs ↦
    analyticAt_dotsenkoFateevIntegral_dfShiftExp (hΩ_conv s hs).1
  have hG : AnalyticOnNhd ℂ G Ω := fun s hs ↦
    analyticAt_dotsenkoFateevRHS_dfShiftExp hn (hΩ_conv s hs).1 (hΩ_conv s hs).2
  have hev : F =ᶠ[𝓝 (1 : ℂ)] G := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) hr_pos] with s hs
    have hs_conv := (hΩ_conv s (hball_sub hs)).1
    have hs_pos := hball_pos s hs
    have htrap := isNeretinTrapezoidConv_self_of_dotsenkoFateev_pos hn hs_conv hs_pos
    exact dotsenkoFateevIntegral_eq_of_trapezoidConv htrap
  have h1_mem : (1 : ℂ) ∈ Ω := hball_sub (Metric.mem_ball_self hr_pos)
  have heq0 : F 0 = G 0 := hF.eqOn_of_preconnected_of_eventuallyEq hG hconn h1_mem hev h0_mem
  simpa [F, G] using heq0

/-- Unified extended Dotsenko–Fateev–Aomoto Corollary (`\label{eq:dfa}`, Remark a)) for all
`n ≥ 1` on `IsDotsenkoFateevConv n σ τ θ` whenever `gammaC θ ≠ 0`. -/
theorem dotsenkoFateevIntegral_eq {n : ℕ} {σ τ θ : FieldExponent}
    (hconv : IsDotsenkoFateevConv n σ τ θ) (hθ : gammaC θ ≠ 0) :
    dotsenkoFateevIntegral n σ τ θ = dotsenkoFateevRHS n σ τ θ := by
  have hn : 1 ≤ n := hconv.1
  rcases eq_or_lt_of_le hn with rfl | hn2
  · obtain ⟨_, hσ, hτ, _, _, _, hστ, _⟩ := hconv
    simp only [Nat.sub_self, zero_smul, add_zero] at hστ
    rw [dotsenkoFateevIntegral_one, dotsenkoFateevRHS_one σ τ θ hθ,
      betaC_eq_gammaC_mul_gammaC_div hσ hτ hστ]
  · have hθ_ne : θ ≠ 0 := fun h0 ↦ hθ (h0 ▸ gammaC_zero_eq_zero)
    exact dotsenkoFateevIntegral_eq_of_two_le hn2 hconv hθ_ne

/-- Nonvanishing of `dotsenkoFateevIntegral n σ τ θ` across `IsDotsenkoFateevConv` for `2 ≤ n` and
`θ ≠ 0`. -/
theorem dotsenkoFateevIntegral_ne_zero {n : ℕ} {σ τ θ : FieldExponent}
    (hn : 2 ≤ n) (hconv : IsDotsenkoFateevConv n σ τ θ) (hθ : θ ≠ 0) :
    dotsenkoFateevIntegral n σ τ θ ≠ 0 := by
  rw [dotsenkoFateevIntegral_eq_of_two_le hn hconv hθ]
  exact dotsenkoFateevRHS_ne_zero_of_dotsenkoFateevConv hn hconv hθ

/-! ### 3. Classical complex Selberg / Dotsenko–Fateev formula -/

/-- Evaluation of the classical complex-parameter Dotsenko–Fateev integral $S_n^{\mathbb{C}}$ in
terms of `dotsenkoFateevRHS` on the Forrester–Warnaar domain (`\label{eq:ds-convergence-1}`–
`\label{eq:ds-convergence-3}`). -/
theorem dotsenkoFateevClassicalIntegral_eq_rhs {n : ℕ} {σ τ θ : ℂ}
    (hn : 1 ≤ n) (hσ : 0 < σ.re) (hτ : 0 < τ.re) (hθ_re : -(1 / (n : ℝ)) < θ.re)
    (hσθ : 0 < σ.re + (n - 1 : ℝ) * θ.re) (hτθ : 0 < τ.re + (n - 1 : ℝ) * θ.re)
    (hστθ₁ : σ.re + τ.re + (n - 1 : ℝ) * θ.re < 1)
    (hστθ₂ : σ.re + τ.re + 2 * (n - 1 : ℝ) * θ.re < 1)
    (hθ : gammaC (FieldExponent.ofComplex θ) ≠ 0) :
    dotsenkoFateevClassicalIntegral n σ τ θ =
      dotsenkoFateevRHS n (FieldExponent.ofComplex σ) (FieldExponent.ofComplex τ)
        (FieldExponent.ofComplex θ) := by
  have hconv : IsDotsenkoFateevConv n (FieldExponent.ofComplex σ) (FieldExponent.ofComplex τ)
      (FieldExponent.ofComplex θ) :=
    (isDotsenkoFateevConv_ofComplex_iff n σ τ θ).mpr
      ⟨hn, hσ, hτ, hθ_re, hσθ, hτθ, hστθ₁, hστθ₂⟩
  rw [dotsenkoFateevClassicalIntegral_eq, dotsenkoFateevIntegral_eq hconv hθ]

/-- Classical Dotsenko–Fateev identity for all `1 ≤ n`: on the
Forrester–Warnaar domain (`\label{eq:ds-convergence-1}`–`\label{eq:ds-convergence-3}`) whenever
`sin (π * θ) ≠ 0`, $S_n^{\mathbb{C}}(\sigma, \tau; \theta)$ equals the sine-reflection product
times `selbergClassicalRHS n σ τ θ ^ 2 / n!`. -/
theorem dotsenkoFateevClassicalIntegral_eq_sin_mul_selbergClassicalRHS_sq
    {n : ℕ} {σ τ θ : ℂ} (hn : 1 ≤ n)
    (hσ : 0 < σ.re) (hτ : 0 < τ.re) (hθ_re : -(1 / (n : ℝ)) < θ.re)
    (hσθ : 0 < σ.re + (n - 1 : ℝ) * θ.re) (hτθ : 0 < τ.re + (n - 1 : ℝ) * θ.re)
    (hστθ₁ : σ.re + τ.re + (n - 1 : ℝ) * θ.re < 1)
    (hστθ₂ : σ.re + τ.re + 2 * (n - 1 : ℝ) * θ.re < 1)
    (hsin : sin ((π : ℂ) * θ) ≠ 0) :
    dotsenkoFateevClassicalIntegral n σ τ θ =
      (1 / (n.factorial : ℂ)) *
        (∏ j : Fin n,
          (sin ((π : ℂ) * (σ + (j.1 : ℂ) * θ)) * sin ((π : ℂ) * (τ + (j.1 : ℂ) * θ)) *
              sin ((π : ℂ) * (((j.1 + 1 : ℕ) : ℂ) * θ))) /
            (sin ((π : ℂ) * (σ + τ + ((n + j.1 - 1 : ℕ) : ℂ) * θ)) * sin ((π : ℂ) * θ))) *
        selbergClassicalRHS n σ τ θ ^ 2 := by
  have hconv : IsDotsenkoFateevConv n (FieldExponent.ofComplex σ) (FieldExponent.ofComplex τ)
      (FieldExponent.ofComplex θ) :=
    (isDotsenkoFateevConv_ofComplex_iff n σ τ θ).mpr
      ⟨hn, hσ, hτ, hθ_re, hσθ, hτθ, hστθ₁, hστθ₂⟩
  rw [dotsenkoFateevClassicalIntegral_eq_rhs hn hσ hτ hθ_re hσθ hτθ hστθ₁ hστθ₂
        (gammaC_ofComplex_ne_zero_of_sin_ne_zero hsin),
    dotsenkoFateevRHS_ofComplex_eq_sin_mul_selbergClassicalRHS_sq_of_conv hconv hsin]

/-- For `2 ≤ n` on the Forrester–Warnaar domain, `-1 < θ.re < 1 / 2` forces every integer zero of
`sin (π * θ)` other than `θ = 0` outside the convergence strip, so `θ ≠ 0` alone suffices for the
classical Dotsenko–Fateev identity. -/
theorem dotsenkoFateevClassicalIntegral_eq_sin_mul_selbergClassicalRHS_sq_of_two_le
    {n : ℕ} {σ τ θ : ℂ} (hn : 2 ≤ n)
    (hσ : 0 < σ.re) (hτ : 0 < τ.re) (hθ_re : -(1 / (n : ℝ)) < θ.re)
    (hσθ : 0 < σ.re + (n - 1 : ℝ) * θ.re) (hτθ : 0 < τ.re + (n - 1 : ℝ) * θ.re)
    (hστθ₁ : σ.re + τ.re + (n - 1 : ℝ) * θ.re < 1)
    (hστθ₂ : σ.re + τ.re + 2 * (n - 1 : ℝ) * θ.re < 1)
    (hθ : θ ≠ 0) :
    dotsenkoFateevClassicalIntegral n σ τ θ =
      (1 / (n.factorial : ℂ)) *
        (∏ j : Fin n,
          (sin ((π : ℂ) * (σ + (j.1 : ℂ) * θ)) * sin ((π : ℂ) * (τ + (j.1 : ℂ) * θ)) *
              sin ((π : ℂ) * (((j.1 + 1 : ℕ) : ℂ) * θ))) /
            (sin ((π : ℂ) * (σ + τ + ((n + j.1 - 1 : ℕ) : ℂ) * θ)) * sin ((π : ℂ) * θ))) *
        selbergClassicalRHS n σ τ θ ^ 2 := by
  have hconv : IsDotsenkoFateevConv n (FieldExponent.ofComplex σ) (FieldExponent.ofComplex τ)
      (FieldExponent.ofComplex θ) :=
    (isDotsenkoFateevConv_ofComplex_iff n σ τ θ).mpr
      ⟨by omega, hσ, hτ, hθ_re, hσθ, hτθ, hστθ₁, hστθ₂⟩
  have hθ_exp : FieldExponent.ofComplex θ ≠ 0 := fun hc ↦
    hθ (by simpa using congrArg FieldExponent.fst hc)
  rw [dotsenkoFateevClassicalIntegral_eq,
    dotsenkoFateevIntegral_eq_of_two_le hn hconv hθ_exp,
    dotsenkoFateevRHS_ofComplex_eq_sin_mul_selbergClassicalRHS_sq_of_two_le hn hconv hθ]

/-! ### 4. Concrete non-vacuity, negative-$\lfloor \theta \rfloor$, and discrepancy witnesses -/

/-- Non-vacuity and sign-discrepancy witness for Corollary at `n = 2` and
`σ = τ = θ = ⟨5 / 8, 1⟩`: `dotsenkoFateevIntegral` converges, equals `dotsenkoFateevRHS`, is
nonzero, and differs from the printed `dotsenkoFateevPaperRHS` by `-1`. -/
theorem dotsenkoFateevIntegral_two_nonzeroSpin_witness :
    let e : FieldExponent := ⟨5 / 8, 1⟩
    Integrable (dotsenkoFateevIntegrand 2 e e e) volume ∧
      dotsenkoFateevIntegral 2 e e e = dotsenkoFateevRHS 2 e e e ∧
      dotsenkoFateevIntegral 2 e e e ≠ 0 ∧
      dotsenkoFateevIntegral 2 e e e ≠ dotsenkoFateevPaperRHS 2 e e e := by
  intro e
  have hconv : IsDotsenkoFateevConv 2 e e e := isDotsenkoFateevConv_nonzeroSpin_witness
  have he_ne : e ≠ 0 := fun hc ↦ by
    have := congrArg FieldExponent.diff hc; norm_num [e] at this
  have heq := dotsenkoFateevIntegral_eq_of_two_le (by omega) hconv he_ne
  refine ⟨integrable_dotsenkoFateevIntegrand hconv, heq,
    dotsenkoFateevIntegral_ne_zero (by omega) hconv he_ne, ?_⟩
  rw [heq]
  exact dotsenkoFateevPaperRHS_ne_dotsenkoFateevRHS_witness.symm

/-- Analytic-continuation witness (Remark a)) in the negative-floor Forrester–Warnaar region
(`n = 2`, `σ = τ = ⟨7 / 8, 1⟩` with `floor = 3 / 8`, and `θ = ⟨3 / 8, 1⟩` with
`θ.floor = -1 / 8 < 0`): Theorem 2's hypothesis `0 < θ.floor` fails, yet
`IsDotsenkoFateevConv 2 σ τ θ` holds and `dotsenkoFateevIntegral = dotsenkoFateevRHS ≠ 0`. -/
theorem dotsenkoFateevIntegral_two_negFloor_nonzeroSpin_witness :
    let σ : FieldExponent := ⟨7 / 8, 1⟩
    let θ : FieldExponent := ⟨3 / 8, 1⟩
    θ.floor < 0 ∧
      IsDotsenkoFateevConv 2 σ σ θ ∧
      Integrable (dotsenkoFateevIntegrand 2 σ σ θ) volume ∧
      dotsenkoFateevIntegral 2 σ σ θ = dotsenkoFateevRHS 2 σ σ θ ∧
      dotsenkoFateevIntegral 2 σ σ θ ≠ 0 := by
  intro σ θ
  have hσ_fl : σ.floor = 3 / 8 := by rw [FieldExponent.floor_eq_fst_sub]; norm_num [σ]
  have hθ_fl : θ.floor = -1 / 8 := by rw [FieldExponent.floor_eq_fst_sub]; norm_num [θ]
  have hconv : IsDotsenkoFateevConv 2 σ σ θ := by
    refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [FieldExponent.floor_add, FieldExponent.floor_nsmul, hσ_fl, hθ_fl] <;> norm_num
  have hθ_ne : θ ≠ 0 := fun hc ↦ by
    have := congrArg FieldExponent.diff hc; norm_num [θ] at this
  exact ⟨by linarith, hconv, integrable_dotsenkoFateevIntegrand hconv,
    dotsenkoFateevIntegral_eq_of_two_le (by omega) hconv hθ_ne,
    dotsenkoFateevIntegral_ne_zero (by omega) hconv hθ_ne⟩

/-- Discrepancy witness for the typographic slip `\sin\pi(\sigma + (j - 1)\gamma)` in
`arXiv:2212.09112v1`, Eq. (`\label{eq:df}`, line 428): at `n = 2`, `σ = τ = 1 / 4`, `θ = 1 / 8`,
and `γ = 0`, `dotsenkoFateevClassicalIntegral 2 (1 / 4) (1 / 4) (1 / 8)` is strictly unequal to
the printed formula with `γ` in place of `θ` in the first sine factor. -/
theorem dotsenkoFateevClassicalIntegral_gamma_typo_witness :
    dotsenkoFateevClassicalIntegral 2 (1 / 4) (1 / 4) (1 / 8) ≠
      (1 / ((2 : ℕ).factorial : ℂ)) *
        (∏ j : Fin 2,
          (sin ((π : ℂ) * ((1 / 4 : ℂ) + (j.1 : ℂ) * (0 : ℂ))) *
              sin ((π : ℂ) * ((1 / 4 : ℂ) + (j.1 : ℂ) * (1 / 8 : ℂ))) *
              sin ((π : ℂ) * (((j.1 + 1 : ℕ) : ℂ) * (1 / 8 : ℂ)))) /
            (sin ((π : ℂ) * ((1 / 4 : ℂ) + (1 / 4 : ℂ) +
                ((2 + j.1 - 1 : ℕ) : ℂ) * (1 / 8 : ℂ))) *
              sin ((π : ℂ) * (1 / 8 : ℂ)))) *
        selbergClassicalRHS 2 (1 / 4) (1 / 4) (1 / 8) ^ 2 := by
  have heval := dotsenkoFateevClassicalIntegral_eq_sin_mul_selbergClassicalRHS_sq_of_two_le
    (n := 2) (σ := 1 / 4) (τ := 1 / 4) (θ := 1 / 8)
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [heval]
  intro h
  have hsel_ne : selbergClassicalRHS 2 (1 / 4) (1 / 4) (1 / 8) ^ 2 ≠ 0 := by
    rw [selbergClassicalRHS_def]
    refine pow_ne_zero 2 (mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_))
    refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) (mul_ne_zero ?_ ?_) <;>
      refine Gamma_ne_zero_of_re_pos ?_ <;> fin_cases k <;> norm_num
  have hsin_pos : ∀ {r : ℝ}, 0 < r → r < 1 → sin ((π : ℂ) * (r : ℂ)) ≠ 0 := fun {r} hr0 hr1 ↦ by
    rw [← ofReal_mul, ← ofReal_sin]
    exact ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos hr0) (mul_lt_of_lt_one_right Real.pi_pos hr1)).ne'
  have hsin_diff : sin ((π : ℂ) * (3 / 8 : ℂ)) ≠ sin ((π : ℂ) * (1 / 4 : ℂ)) := by
    have hlt : Real.sin (π * (1 / 4 : ℝ)) < Real.sin (π * (3 / 8 : ℝ)) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    intro hc
    have h1 : sin ((π : ℂ) * (3 / 8 : ℂ)) = ((Real.sin (π * (3 / 8 : ℝ)) : ℝ) : ℂ) := by
      rw [show (3 / 8 : ℂ) = ((3 / 8 : ℝ) : ℂ) by norm_num, ← ofReal_mul, ← ofReal_sin]
    have h2 : sin ((π : ℂ) * (1 / 4 : ℂ)) = ((Real.sin (π * (1 / 4 : ℝ)) : ℝ) : ℂ) := by
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, ← ofReal_mul, ← ofReal_sin]
    linarith [ofReal_injective (h1.symm.trans (hc.trans h2))]
  have hprod := mul_right_cancel₀ hsel_ne h
  have hprod' := mul_left_cancel₀ (by norm_num : (1 / ((2 : ℕ).factorial : ℂ)) ≠ 0) hprod
  rw [Fin.prod_univ_two, Fin.prod_univ_two] at hprod'
  have hs14 : sin ((π : ℂ) * (1 / 4 : ℂ)) ≠ 0 := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num]
    exact hsin_pos (by norm_num) (by norm_num)
  have hs18 : sin ((π : ℂ) * (1 / 8 : ℂ)) ≠ 0 := by
    rw [show (1 / 8 : ℂ) = ((1 / 8 : ℝ) : ℂ) by norm_num]
    exact hsin_pos (by norm_num) (by norm_num)
  have hs38 : sin ((π : ℂ) * (3 / 8 : ℂ)) ≠ 0 := by
    rw [show (3 / 8 : ℂ) = ((3 / 8 : ℝ) : ℂ) by norm_num]
    exact hsin_pos (by norm_num) (by norm_num)
  have hs58 : sin ((π : ℂ) * (5 / 8 : ℂ)) ≠ 0 := by
    rw [show (5 / 8 : ℂ) = ((5 / 8 : ℝ) : ℂ) by norm_num]
    exact hsin_pos (by norm_num) (by norm_num)
  have hs34 : sin ((π : ℂ) * (3 / 4 : ℂ)) ≠ 0 := by
    rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num]
    exact hsin_pos (by norm_num) (by norm_num)
  have hc0 : (1 / 4 : ℂ) + (0 : ℂ) * (1 / 8 : ℂ) = 1 / 4 := by norm_num
  have hc0' : (1 / 4 : ℂ) + (0 : ℂ) * (0 : ℂ) = 1 / 4 := by norm_num
  have hc1 : (((0 + 1 : ℕ) : ℂ) * (1 / 8 : ℂ)) = 1 / 8 := by norm_num
  have hc2 : (1 / 4 : ℂ) + 1 / 4 + 1 / 8 = 5 / 8 := by norm_num
  have hc3 : (1 / 4 : ℂ) + (1 : ℂ) * (1 / 8 : ℂ) = 3 / 8 := by norm_num
  have hc3' : (1 / 4 : ℂ) + (1 : ℂ) * (0 : ℂ) = 1 / 4 := by norm_num
  have hc4 : (((1 + 1 : ℕ) : ℂ) * (1 / 8 : ℂ)) = 1 / 4 := by norm_num
  have hc5 : (1 / 4 : ℂ) + 1 / 4 + 1 / 4 = 3 / 4 := by norm_num
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at hprod'
  rw [hc0, hc0', hc1, hc2, hc3, hc3', hc4, hc5] at hprod'
  have hf0 : sin ((π : ℂ) * (1 / 4 : ℂ)) * sin ((π : ℂ) * (1 / 4 : ℂ)) *
      sin ((π : ℂ) * (1 / 8 : ℂ)) /
      (sin ((π : ℂ) * (5 / 8 : ℂ)) * sin ((π : ℂ) * (1 / 8 : ℂ))) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero hs14 hs14) hs18) (mul_ne_zero hs58 hs18)
  have hf1 := mul_left_cancel₀ hf0 hprod'
  have hnum := (div_left_inj₀ (mul_ne_zero hs34 hs18)).mp hf1
  rw [mul_assoc, mul_assoc] at hnum
  exact hsin_diff (mul_right_cancel₀ (mul_ne_zero hs38 hs14) hnum)

end Papers.arxiv_2212_09112
