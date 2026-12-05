module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Tamás Erdélyi, "On the oscillation of the modulus of the Rudin-Shapiro polynomials around the
   middle of their ranges", arXiv:2210.04385v3, https://arxiv.org/abs/2210.04385. Original paper
   copyright (c) 2022 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.Analysis.Polynomial.ErdosTuran.TrigZero
public import Papers.arxiv_2210_04385.RudinShapiro

/-!
# Trigonometric Zero-Count Lemmas (`arXiv:2210.04385v3`)

Formalization of the trigonometric zero-count estimates from Tamás Erdélyi's paper *On the
oscillation of the modulus of the Rudin-Shapiro polynomials around the middle of their ranges*
(`arXiv:2210.04385v3`):

1. **Extremal cosine trigonometric polynomial bound**: multiplicity-counted and distinct zero bounds
   on closed intervals `[α, β] ⊆ [0, 2π]` with Soundararajan constant `8 / π`.
2. **Rudin–Shapiro zero-count upper bound (`1 ≤ k`)**: upper bound on the number of zeros (both
   counted with analytic multiplicity and distinct) of `R_k^P(t) - 2 ^ k` and `R_k^Q(t) - 2 ^ k`
   in `[α, β] ⊆ [0, 2π]`.
3. **Quarter-shifted Rudin–Shapiro zero-count upper bound (`3 ≤ k`)**: upper bound on the number of
   zeros (both with multiplicity and distinct) of `R_{k-2}^P(t) - 2 ^ k / 4` and
   `R_{k-2}^Q(t) - 2 ^ k / 4` in `[α, β] ⊆ [0, 2π]`.

## Main declarations

- `Papers.«arxiv-2210.04385».trigPoly_zeroCount_sub_le`,
  `Papers.«arxiv-2210.04385».trigPoly_ncard_zeroSet_sub_le`
- `Papers.«arxiv-2210.04385».rudinShapiroModSqP_sub_isExtremalCosTrigPoly`,
  `Papers.«arxiv-2210.04385».rudinShapiroModSqQ_sub_isExtremalCosTrigPoly`
- `Papers.«arxiv-2210.04385».rudinShapiroModSqP_sub_finite_zeroSet`,
  `Papers.«arxiv-2210.04385».rudinShapiroModSqQ_sub_finite_zeroSet`
- `Papers.«arxiv-2210.04385».rudinShapiroModSqP_sub_trigZeroCount_le`,
  `Papers.«arxiv-2210.04385».rudinShapiroModSqQ_sub_trigZeroCount_le`,
  `Papers.«arxiv-2210.04385».rudinShapiroModSqP_sub_ncard_le`,
  `Papers.«arxiv-2210.04385».rudinShapiroModSqQ_sub_ncard_le`
- `Papers.«arxiv-2210.04385».rudinShapiroModSqP_sub_quarter_finite_zeroSet`,
  `Papers.«arxiv-2210.04385».rudinShapiroModSqQ_sub_quarter_finite_zeroSet`,
  `Papers.«arxiv-2210.04385».rudinShapiroModSqP_sub_quarter_trigZeroCount_le`,
  `Papers.«arxiv-2210.04385».rudinShapiroModSqQ_sub_quarter_trigZeroCount_le`,
  `Papers.«arxiv-2210.04385».rudinShapiroModSqP_sub_quarter_ncard_le`,
  `Papers.«arxiv-2210.04385».rudinShapiroModSqQ_sub_quarter_ncard_le`

## Source correspondence

- `RS25.tex`:
  - Section 3 (`(3.1)` and Lemma 3.2):
    `Papers.«arxiv-2210.04385».trigPoly_zeroCount_sub_le`,
    `Papers.«arxiv-2210.04385».trigPoly_ncard_zeroSet_sub_le`.
  - Section 3 (Lemma 3.3, repaired with `1 ≤ k`):
    `Papers.«arxiv-2210.04385».rudinShapiroModSqP_sub_trigZeroCount_le`,
    `Papers.«arxiv-2210.04385».rudinShapiroModSqQ_sub_trigZeroCount_le`,
    `Papers.«arxiv-2210.04385».rudinShapiroModSqP_sub_ncard_le`,
    `Papers.«arxiv-2210.04385».rudinShapiroModSqQ_sub_ncard_le`.
  - Section 3 (Lemma 3.4, repaired with `3 ≤ k`):
    `Papers.«arxiv-2210.04385».rudinShapiroModSqP_sub_quarter_trigZeroCount_le`,
    `Papers.«arxiv-2210.04385».rudinShapiroModSqQ_sub_quarter_trigZeroCount_le`,
    `Papers.«arxiv-2210.04385».rudinShapiroModSqP_sub_quarter_ncard_le`,
    `Papers.«arxiv-2210.04385».rudinShapiroModSqQ_sub_quarter_ncard_le`.
-/

@[expose] public section

noncomputable section

open scoped Real

namespace Papers.arxiv_2210_04385

/-- Multiplicity-counted zero upper bound on `[α, β] ⊆ [0, 2π]` for an extremal cosine
trigonometric polynomial of order `m`. -/
theorem trigPoly_zeroCount_sub_le {m : ℕ} {T : ℝ → ℂ} (hT : Real.IsExtremalCosTrigPoly m T)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2 * Real.pi) :
    (Real.trigZeroCount T α β : ℝ) - (m : ℝ) * (β - α) / Real.pi ≤
      (8 / Real.pi) * Real.sqrt (2 * (m : ℝ) * Real.log (Real.trigMaxNorm T)) :=
  Real.trigZeroCount_sub_le_soundararajan hT hα hαβ hβ

/-- Distinct-zero upper bound on `[α, β] ⊆ [0, 2π]` for an extremal cosine trigonometric
polynomial of order `m`. -/
theorem trigPoly_ncard_zeroSet_sub_le {m : ℕ} {T : ℝ → ℂ} (hT : Real.IsExtremalCosTrigPoly m T)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2 * Real.pi) :
    ({θ ∈ Set.Icc α β | T θ = 0}.ncard : ℝ) - (m : ℝ) * (β - α) / Real.pi ≤
      (8 / Real.pi) * Real.sqrt (2 * (m : ℝ) * Real.log (Real.trigMaxNorm T)) := by
  have hle : ({θ ∈ Set.Icc α β | T θ = 0}.ncard : ℝ) ≤ Real.trigZeroCount T α β := by
    exact_mod_cast hT.ncard_le_trigZeroCount α β
  linarith [trigPoly_zeroCount_sub_le hT hα hαβ hβ]

/-- For `1 ≤ k`, `t ↦ R_k^P(t) - 2 ^ k` (viewed in `ℂ`) is an extremal cosine trigonometric
polynomial of order `2 ^ k - 1`. -/
theorem rudinShapiroModSqP_sub_isExtremalCosTrigPoly {k : ℕ} (hk : 1 ≤ k) :
    Real.IsExtremalCosTrigPoly (2 ^ k - 1)
      (fun t : ℝ ↦ (rudinShapiroModSqP k t - (2 ^ k : ℝ) : ℂ)) := by
  obtain ⟨σ, a, hσ, heq⟩ := exists_trigPoly_rudinShapiroModSqP_sub hk
  refine (Real.isExtremalCosTrigPoly_def _ _).mpr ⟨σ, a, hσ, fun θ ↦ ?_⟩
  have hθ := congrFun heq θ
  simpa using hθ

/-- For `1 ≤ k`, `t ↦ R_k^Q(t) - 2 ^ k` (viewed in `ℂ`) is an extremal cosine trigonometric
polynomial of order `2 ^ k - 1`. -/
theorem rudinShapiroModSqQ_sub_isExtremalCosTrigPoly {k : ℕ} (hk : 1 ≤ k) :
    Real.IsExtremalCosTrigPoly (2 ^ k - 1)
      (fun t : ℝ ↦ (rudinShapiroModSqQ k t - (2 ^ k : ℝ) : ℂ)) := by
  obtain ⟨σ, a, hσ, heq⟩ := exists_trigPoly_rudinShapiroModSqQ_sub hk
  refine (Real.isExtremalCosTrigPoly_def _ _).mpr ⟨σ, a, hσ, fun θ ↦ ?_⟩
  have hθ := congrFun heq θ
  simpa using hθ

private lemma zeroSet_ofReal_eq {f : ℝ → ℝ} (c α β : ℝ) :
    {θ ∈ Set.Icc α β | (f θ - c : ℂ) = 0} = {t ∈ Set.Icc α β | f t - c = 0} := by
  ext t
  simp [← Complex.ofReal_sub, Complex.ofReal_eq_zero]

private lemma finite_zeroSet_ofReal_sub {f : ℝ → ℝ} {c : ℝ} {m : ℕ}
    (hf : Real.IsExtremalCosTrigPoly m (fun t : ℝ ↦ (f t - c : ℂ))) (α β : ℝ) :
    {t ∈ Set.Icc α β | f t - c = 0}.Finite := by
  rw [← zeroSet_ofReal_eq]
  exact hf.finite_zeroSet α β

private lemma ncard_le_trigZeroCount_ofReal {f : ℝ → ℝ} {c : ℝ} {m : ℕ}
    (hf : Real.IsExtremalCosTrigPoly m (fun t : ℝ ↦ (f t - c : ℂ))) (α β : ℝ) :
    ({t ∈ Set.Icc α β | f t - c = 0}.ncard : ℝ) ≤
      Real.trigZeroCount (fun t : ℝ ↦ (f t - c : ℂ)) α β := by
  rw [← zeroSet_ofReal_eq]
  exact_mod_cast hf.ncard_le_trigZeroCount α β

/-- For `1 ≤ k` and any closed interval `[α, β]`, `R_k^P(t) - 2 ^ k` has finitely many zeros. -/
theorem rudinShapiroModSqP_sub_finite_zeroSet {k : ℕ} (hk : 1 ≤ k) (α β : ℝ) :
    {t ∈ Set.Icc α β | rudinShapiroModSqP k t - (2 ^ k : ℝ) = 0}.Finite :=
  finite_zeroSet_ofReal_sub (rudinShapiroModSqP_sub_isExtremalCosTrigPoly hk) α β

/-- For `1 ≤ k` and any closed interval `[α, β]`, `R_k^Q(t) - 2 ^ k` has finitely many zeros. -/
theorem rudinShapiroModSqQ_sub_finite_zeroSet {k : ℕ} (hk : 1 ≤ k) (α β : ℝ) :
    {t ∈ Set.Icc α β | rudinShapiroModSqQ k t - (2 ^ k : ℝ) = 0}.Finite :=
  finite_zeroSet_ofReal_sub (rudinShapiroModSqQ_sub_isExtremalCosTrigPoly hk) α β

private lemma trigZeroCount_sub_two_pow_le {k : ℕ} {f : ℝ → ℝ}
    (hf_trig : Real.IsExtremalCosTrigPoly (2 ^ k - 1) (fun t : ℝ ↦ (f t - (2 ^ k : ℝ) : ℂ)))
    (hf_bnd : ∀ t : ℝ, |f t - (2 ^ k : ℝ)| ≤ (2 ^ k : ℝ))
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2 * Real.pi) :
    (Real.trigZeroCount (fun t : ℝ ↦ (f t - (2 ^ k : ℝ) : ℂ)) α β : ℝ) -
        (2 ^ k : ℝ) * (β - α) / Real.pi ≤
      (8 / Real.pi) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) := by
  have h1_le : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hm_le : ((2 ^ k - 1 : ℕ) : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast Nat.sub_le (2 ^ k) 1
  have hnorm_le : Real.trigMaxNorm (fun t : ℝ ↦ (f t - (2 ^ k : ℝ) : ℂ)) ≤ (2 ^ k : ℝ) := by
    rw [Real.trigMaxNorm_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    dsimp only
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hf_bnd t
  have h2_le : 2 ≤ Real.trigMaxNorm (fun t : ℝ ↦ (f t - (2 ^ k : ℝ) : ℂ)) :=
    Real.two_le_trigMaxNorm hf_trig
  have hlog_le :
      Real.log (Real.trigMaxNorm (fun t : ℝ ↦ (f t - (2 ^ k : ℝ) : ℂ))) ≤
        Real.log (2 ^ k : ℝ) :=
    Real.log_le_log (by linarith) hnorm_le
  have hlog_nonneg : 0 ≤ Real.log (2 ^ k : ℝ) :=
    Real.log_nonneg (by exact_mod_cast h1_le)
  have hlin : ((2 ^ k - 1 : ℕ) : ℝ) * (β - α) / Real.pi ≤ (2 ^ k : ℝ) * (β - α) / Real.pi := by
    gcongr
  have hsqrt :
      Real.sqrt (2 * ((2 ^ k - 1 : ℕ) : ℝ) *
          Real.log (Real.trigMaxNorm (fun t : ℝ ↦ (f t - (2 ^ k : ℝ) : ℂ)))) ≤
        Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) := by
    refine Real.sqrt_le_sqrt ?_
    have hlogH_nonneg :
        0 ≤ Real.log (Real.trigMaxNorm (fun t : ℝ ↦ (f t - (2 ^ k : ℝ) : ℂ))) :=
      Real.log_nonneg (by linarith)
    calc
      2 * ((2 ^ k - 1 : ℕ) : ℝ) *
          Real.log (Real.trigMaxNorm (fun t : ℝ ↦ (f t - (2 ^ k : ℝ) : ℂ)))
        ≤ 2 * (2 ^ k : ℝ) *
            Real.log (Real.trigMaxNorm (fun t : ℝ ↦ (f t - (2 ^ k : ℝ) : ℂ))) := by
          gcongr
      _ ≤ 2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ) := by
          gcongr
  have htrig := trigPoly_zeroCount_sub_le hf_trig hα hαβ hβ
  have hmul :
      (8 / Real.pi) * Real.sqrt (2 * ((2 ^ k - 1 : ℕ) : ℝ) *
          Real.log (Real.trigMaxNorm (fun t : ℝ ↦ (f t - (2 ^ k : ℝ) : ℂ)))) ≤
        (8 / Real.pi) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) := by
    gcongr
  linarith

/-- Multiplicity-counted zero upper bound for `R_k^P(t) - 2 ^ k` on `[α, β] ⊆ [0, 2π]`
when `1 ≤ k`. -/
theorem rudinShapiroModSqP_sub_trigZeroCount_le {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2 * Real.pi) :
    (Real.trigZeroCount
          (fun t : ℝ ↦ (rudinShapiroModSqP k t - (2 ^ k : ℝ) : ℂ)) α β : ℝ) -
        (2 ^ k : ℝ) * (β - α) / Real.pi ≤
      (8 / Real.pi) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) :=
  trigZeroCount_sub_two_pow_le (rudinShapiroModSqP_sub_isExtremalCosTrigPoly hk)
    (abs_rudinShapiroModSqP_sub_le k) hα hαβ hβ

/-- Multiplicity-counted zero upper bound for `R_k^Q(t) - 2 ^ k` on `[α, β] ⊆ [0, 2π]`
when `1 ≤ k`. -/
theorem rudinShapiroModSqQ_sub_trigZeroCount_le {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2 * Real.pi) :
    (Real.trigZeroCount
          (fun t : ℝ ↦ (rudinShapiroModSqQ k t - (2 ^ k : ℝ) : ℂ)) α β : ℝ) -
        (2 ^ k : ℝ) * (β - α) / Real.pi ≤
      (8 / Real.pi) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) :=
  trigZeroCount_sub_two_pow_le (rudinShapiroModSqQ_sub_isExtremalCosTrigPoly hk)
    (abs_rudinShapiroModSqQ_sub_le k) hα hαβ hβ

/-- Distinct-zero upper bound for `R_k^P(t) - 2 ^ k` on `[α, β] ⊆ [0, 2π]` when `1 ≤ k`. -/
theorem rudinShapiroModSqP_sub_ncard_le {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2 * Real.pi) :
    ({t ∈ Set.Icc α β | rudinShapiroModSqP k t - (2 ^ k : ℝ) = 0}.ncard : ℝ) -
        (2 ^ k : ℝ) * (β - α) / Real.pi ≤
      (8 / Real.pi) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) := by
  have hle := ncard_le_trigZeroCount_ofReal (rudinShapiroModSqP_sub_isExtremalCosTrigPoly hk) α β
  linarith [rudinShapiroModSqP_sub_trigZeroCount_le hk hα hαβ hβ]

/-- Distinct-zero upper bound for `R_k^Q(t) - 2 ^ k` on `[α, β] ⊆ [0, 2π]` when `1 ≤ k`. -/
theorem rudinShapiroModSqQ_sub_ncard_le {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2 * Real.pi) :
    ({t ∈ Set.Icc α β | rudinShapiroModSqQ k t - (2 ^ k : ℝ) = 0}.ncard : ℝ) -
        (2 ^ k : ℝ) * (β - α) / Real.pi ≤
      (8 / Real.pi) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) := by
  have hle := ncard_le_trigZeroCount_ofReal (rudinShapiroModSqQ_sub_isExtremalCosTrigPoly hk) α β
  linarith [rudinShapiroModSqQ_sub_trigZeroCount_le hk hα hαβ hβ]

private lemma two_pow_sub_two_eq_div_four {k : ℕ} (hk : 3 ≤ k) :
    ((2 ^ (k - 2) : ℕ) : ℝ) = (2 ^ k : ℝ) / 4 := by
  have hk2 : k = (k - 2) + 2 := by omega
  conv_rhs => rw [hk2, pow_add]
  push_cast
  ring

private lemma ofReal_fun_sub_two_pow_sub_two_eq {k : ℕ} (hk : 3 ≤ k) (f : ℝ → ℝ) :
    (fun t : ℝ ↦ (f t - (2 ^ (k - 2) : ℝ) : ℂ)) =
      fun t : ℝ ↦ (f t - (2 ^ k : ℝ) / 4 : ℂ) := by
  ext t
  have h2pow : (2 ^ (k - 2) : ℝ) = (2 ^ k : ℝ) / 4 := by
    simpa using two_pow_sub_two_eq_div_four hk
  have hreal : f t - (2 ^ (k - 2) : ℝ) = f t - (2 ^ k : ℝ) / 4 := by rw [h2pow]
  have hC := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
  simpa [Complex.ofReal_sub, Complex.ofReal_div] using hC

private lemma quarter_trigZeroCount_le_of_step {k : ℕ} (hk : 3 ≤ k) {f : ℝ → ℝ}
    (hstep : ∀ {α β : ℝ}, 0 ≤ α → α ≤ β → β ≤ 2 * Real.pi →
      (Real.trigZeroCount (fun t : ℝ ↦ (f t - (2 ^ (k - 2) : ℝ) : ℂ)) α β : ℝ) -
          (2 ^ (k - 2) : ℝ) * (β - α) / Real.pi ≤
        (8 / Real.pi) * Real.sqrt (2 * (2 ^ (k - 2) : ℝ) * Real.log (2 ^ (k - 2) : ℝ)))
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2 * Real.pi) :
    (Real.trigZeroCount (fun t : ℝ ↦ (f t - (2 ^ k : ℝ) / 4 : ℂ)) α β : ℝ) -
        (2 ^ k : ℝ) * (β - α) / (4 * Real.pi) ≤
      (4 / Real.pi) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) := by
  have h2pow : (2 ^ (k - 2) : ℝ) = (2 ^ k : ℝ) / 4 := by
    simpa using two_pow_sub_two_eq_div_four hk
  have hbase := hstep hα hαβ hβ
  rw [ofReal_fun_sub_two_pow_sub_two_eq hk f] at hbase
  have h1_le : (1 : ℝ) ≤ (2 ^ (k - 2) : ℝ) := by exact_mod_cast Nat.one_le_two_pow (n := k - 2)
  have h2_le : (2 ^ (k - 2) : ℝ) ≤ (2 ^ k : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega : k - 2 ≤ k)
  have hlog_le : Real.log (2 ^ (k - 2) : ℝ) ≤ Real.log (2 ^ k : ℝ) :=
    Real.log_le_log (by linarith) h2_le
  have hlog_nonneg : 0 ≤ Real.log (2 ^ k : ℝ) :=
    Real.log_nonneg (h1_le.trans h2_le)
  have hsqrt_le :
      Real.sqrt (2 * (2 ^ (k - 2) : ℝ) * Real.log (2 ^ (k - 2) : ℝ)) ≤
        (1 / 2 : ℝ) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) := by
    have hprod :
        2 * (2 ^ (k - 2) : ℝ) * Real.log (2 ^ (k - 2) : ℝ) ≤
          (1 / 2 : ℝ) ^ 2 * (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) := by
      have hnonneg2 : 0 ≤ 2 * (2 ^ (k - 2) : ℝ) := by positivity
      calc
        2 * (2 ^ (k - 2) : ℝ) * Real.log (2 ^ (k - 2) : ℝ)
          ≤ 2 * (2 ^ (k - 2) : ℝ) * Real.log (2 ^ k : ℝ) := by gcongr
        _ = (1 / 2 : ℝ) ^ 2 * (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) := by
            rw [h2pow]; ring
    calc
      Real.sqrt (2 * (2 ^ (k - 2) : ℝ) * Real.log (2 ^ (k - 2) : ℝ))
        ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2 * (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ))) :=
          Real.sqrt_le_sqrt hprod
      _ = (1 / 2 : ℝ) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  have hterm :
      (8 / Real.pi) * Real.sqrt (2 * (2 ^ (k - 2) : ℝ) * Real.log (2 ^ (k - 2) : ℝ)) ≤
        (4 / Real.pi) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) := by
    have hpi : 0 ≤ 8 / Real.pi := by positivity
    calc
      (8 / Real.pi) * Real.sqrt (2 * (2 ^ (k - 2) : ℝ) * Real.log (2 ^ (k - 2) : ℝ))
        ≤ (8 / Real.pi) * ((1 / 2 : ℝ) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ))) :=
          mul_le_mul_of_nonneg_left hsqrt_le hpi
      _ = (4 / Real.pi) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) := by ring
  have halg : (2 ^ (k - 2) : ℝ) * (β - α) / Real.pi =
      (2 ^ k : ℝ) * (β - α) / (4 * Real.pi) := by
    rw [h2pow]
    ring
  linarith

/-- For `3 ≤ k` and any `[α, β]`, `R_{k-2}^P(t) - 2 ^ k / 4` has finitely many zeros. -/
theorem rudinShapiroModSqP_sub_quarter_finite_zeroSet {k : ℕ} (hk : 3 ≤ k) (α β : ℝ) :
    {t ∈ Set.Icc α β | rudinShapiroModSqP (k - 2) t - (2 ^ k : ℝ) / 4 = 0}.Finite := by
  have hk2 : 1 ≤ k - 2 := by omega
  have h2pow : (2 ^ k : ℝ) / 4 = (2 ^ (k - 2) : ℝ) := by
    simpa using (two_pow_sub_two_eq_div_four hk).symm
  rw [h2pow]
  exact rudinShapiroModSqP_sub_finite_zeroSet hk2 α β

/-- For `3 ≤ k` and any `[α, β]`, `R_{k-2}^Q(t) - 2 ^ k / 4` has finitely many zeros. -/
theorem rudinShapiroModSqQ_sub_quarter_finite_zeroSet {k : ℕ} (hk : 3 ≤ k) (α β : ℝ) :
    {t ∈ Set.Icc α β | rudinShapiroModSqQ (k - 2) t - (2 ^ k : ℝ) / 4 = 0}.Finite := by
  have hk2 : 1 ≤ k - 2 := by omega
  have h2pow : (2 ^ k : ℝ) / 4 = (2 ^ (k - 2) : ℝ) := by
    simpa using (two_pow_sub_two_eq_div_four hk).symm
  rw [h2pow]
  exact rudinShapiroModSqQ_sub_finite_zeroSet hk2 α β

/-- Multiplicity-counted zero upper bound for `R_{k-2}^P(t) - 2 ^ k / 4` on `[α, β] ⊆ [0, 2π]`
when `3 ≤ k`. -/
theorem rudinShapiroModSqP_sub_quarter_trigZeroCount_le {k : ℕ} (hk : 3 ≤ k) {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2 * Real.pi) :
    (Real.trigZeroCount
          (fun t : ℝ ↦ (rudinShapiroModSqP (k - 2) t - (2 ^ k : ℝ) / 4 : ℂ)) α β : ℝ) -
        (2 ^ k : ℝ) * (β - α) / (4 * Real.pi) ≤
      (4 / Real.pi) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) :=
  quarter_trigZeroCount_le_of_step hk
    (fun h0 hle h2 ↦ rudinShapiroModSqP_sub_trigZeroCount_le (by omega) h0 hle h2) hα hαβ hβ

/-- Multiplicity-counted zero upper bound for `R_{k-2}^Q(t) - 2 ^ k / 4` on `[α, β] ⊆ [0, 2π]`
when `3 ≤ k`. -/
theorem rudinShapiroModSqQ_sub_quarter_trigZeroCount_le {k : ℕ} (hk : 3 ≤ k) {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2 * Real.pi) :
    (Real.trigZeroCount
          (fun t : ℝ ↦ (rudinShapiroModSqQ (k - 2) t - (2 ^ k : ℝ) / 4 : ℂ)) α β : ℝ) -
        (2 ^ k : ℝ) * (β - α) / (4 * Real.pi) ≤
      (4 / Real.pi) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) :=
  quarter_trigZeroCount_le_of_step hk
    (fun h0 hle h2 ↦ rudinShapiroModSqQ_sub_trigZeroCount_le (by omega) h0 hle h2) hα hαβ hβ

/-- Distinct-zero upper bound for `R_{k-2}^P(t) - 2 ^ k / 4` on `[α, β] ⊆ [0, 2π]`
when `3 ≤ k`. -/
theorem rudinShapiroModSqP_sub_quarter_ncard_le {k : ℕ} (hk : 3 ≤ k) {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2 * Real.pi) :
    ({t ∈ Set.Icc α β | rudinShapiroModSqP (k - 2) t - (2 ^ k : ℝ) / 4 = 0}.ncard : ℝ) -
        (2 ^ k : ℝ) * (β - α) / (4 * Real.pi) ≤
      (4 / Real.pi) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) := by
  have h2pow : (2 ^ k : ℝ) / 4 = (2 ^ (k - 2) : ℝ) := by
    simpa using (two_pow_sub_two_eq_div_four hk).symm
  have hle :
      ({t ∈ Set.Icc α β | rudinShapiroModSqP (k - 2) t - (2 ^ k : ℝ) / 4 = 0}.ncard : ℝ) ≤
        Real.trigZeroCount
          (fun t : ℝ ↦ (rudinShapiroModSqP (k - 2) t - (2 ^ k : ℝ) / 4 : ℂ)) α β := by
    rw [← ofReal_fun_sub_two_pow_sub_two_eq hk (rudinShapiroModSqP (k - 2)), h2pow]
    exact ncard_le_trigZeroCount_ofReal
      (rudinShapiroModSqP_sub_isExtremalCosTrigPoly (k := k - 2) (by omega)) α β
  linarith [rudinShapiroModSqP_sub_quarter_trigZeroCount_le hk hα hαβ hβ]

/-- Distinct-zero upper bound for `R_{k-2}^Q(t) - 2 ^ k / 4` on `[α, β] ⊆ [0, 2π]`
when `3 ≤ k`. -/
theorem rudinShapiroModSqQ_sub_quarter_ncard_le {k : ℕ} (hk : 3 ≤ k) {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2 * Real.pi) :
    ({t ∈ Set.Icc α β | rudinShapiroModSqQ (k - 2) t - (2 ^ k : ℝ) / 4 = 0}.ncard : ℝ) -
        (2 ^ k : ℝ) * (β - α) / (4 * Real.pi) ≤
      (4 / Real.pi) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) := by
  have h2pow : (2 ^ k : ℝ) / 4 = (2 ^ (k - 2) : ℝ) := by
    simpa using (two_pow_sub_two_eq_div_four hk).symm
  have hle :
      ({t ∈ Set.Icc α β | rudinShapiroModSqQ (k - 2) t - (2 ^ k : ℝ) / 4 = 0}.ncard : ℝ) ≤
        Real.trigZeroCount
          (fun t : ℝ ↦ (rudinShapiroModSqQ (k - 2) t - (2 ^ k : ℝ) / 4 : ℂ)) α β := by
    rw [← ofReal_fun_sub_two_pow_sub_two_eq hk (rudinShapiroModSqQ (k - 2)), h2pow]
    exact ncard_le_trigZeroCount_ofReal
      (rudinShapiroModSqQ_sub_isExtremalCosTrigPoly (k := k - 2) (by omega)) α β
  linarith [rudinShapiroModSqQ_sub_quarter_trigZeroCount_le hk hα hαβ hβ]

end Papers.arxiv_2210_04385

end
