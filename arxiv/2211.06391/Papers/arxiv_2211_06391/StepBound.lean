module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Jarman, Yotam Yaniv, Deanna
   Needell, "Online Signal Recovery via Heavy Ball Kaczmarz", arXiv:2211.06391 (v1),
   https://arxiv.org/abs/2211.06391. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06391.Defs

/-!
# Pointwise Squared-Error Decomposition for Online Heavy Ball Kaczmarz

Formalizes the deterministic algebraic decomposition and upper bound for the single-step squared
`L²` error `‖x_{t+1} - x*‖²` of `OHBK(β)` on noiseless linear measurements `y_t = ⟪φ_t, x*⟫`
(Section 4, lines 160–233 of `arXiv:2211.06391v1`), together with a uniform deterministic growth
bound ensuring integrability of `‖x_t - x*‖²` at every iteration `t`.

## Main declarations

- `Papers.arxiv_2211_06391.norm_sq_ohbkStep_sub_eq_add`: exact three-term expansion of
  `‖ohbkStep β φ ⟪φ, xStar⟫ x xPrev - xStar‖²`.
- `Papers.arxiv_2211_06391.norm_sq_sub_proj_eq`: Kaczmarz projection identity for the first term.
- `Papers.arxiv_2211_06391.momentum_diff_norm_sq_le`: quadratic bound for the second term
  `β² ‖x - xPrev‖²`.
- `Papers.arxiv_2211_06391.cross_term_le`: inner-product bound for the third cross term when
  `0 ≤ β`.
- `Papers.arxiv_2211_06391.norm_sq_ohbkStep_sub_le`: combined single-step squared-error
  inequality in terms of `‖x - xStar‖²`, `‖xPrev - xStar‖²`, and normalized squared projections.
- `Papers.arxiv_2211_06391.exists_uniform_norm_sq_bound`: deterministic uniform upper bound on
  `‖ohbkNoiselessIter β x₀ xStar φ t - xStar‖²` independent of the measurement sequence `φ`.

## Source correspondence

Corresponds to `asilomarPaper.tex` (`arXiv:2211.06391v1`):
- `\label{eq:breakup}` (lines 165–170): `norm_sq_ohbkStep_sub_eq_add`.
- First, second, and third term bounds (lines 172–206): `norm_sq_sub_proj_eq`,
  `momentum_diff_norm_sq_le`, `cross_term_le`.
- Combined single-step inequality (lines 208–233): `norm_sq_ohbkStep_sub_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_06391

open scoped InnerProductSpace RealInnerProductSpace

/-- **Three-term decomposition**: expands the single-step squared error
`‖x_{t+1} - x*‖²` for `y = ⟪φ, x*⟫` into the Kaczmarz projection term, the squared momentum
difference term, and the cross inner product. -/
theorem norm_sq_ohbkStep_sub_eq_add {n : ℕ} (β : ℝ)
    (φ x xPrev xStar : EuclideanSpace ℝ (Fin n)) :
    ‖ohbkStep β φ ⟪φ, xStar⟫_ℝ x xPrev - xStar‖ ^ 2 =
      ‖x - xStar - ((⟪φ, x⟫_ℝ - ⟪φ, xStar⟫_ℝ) / ‖φ‖ ^ 2) • φ‖ ^ 2 +
        β ^ 2 * ‖x - xPrev‖ ^ 2 +
        2 * β * ⟪x - xStar - ((⟪φ, x⟫_ℝ - ⟪φ, xStar⟫_ℝ) / ‖φ‖ ^ 2) • φ, x - xPrev⟫_ℝ := by
  have hsplit : ohbkStep β φ ⟪φ, xStar⟫_ℝ x xPrev - xStar =
      (x - xStar - ((⟪φ, x⟫_ℝ - ⟪φ, xStar⟫_ℝ) / ‖φ‖ ^ 2) • φ) + β • (x - xPrev) := by
    rw [ohbkStep_def]
    abel
  rw [hsplit, norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right]
  have hsq : (|β| * ‖x - xPrev‖) ^ 2 = β ^ 2 * ‖x - xPrev‖ ^ 2 := by
    rw [mul_pow, sq_abs]
  rw [hsq]
  ring

/-- **First-term Kaczmarz projection identity**: for any `φ, x, xStar : EuclideanSpace ℝ (Fin n)`,
`‖x - x* - ((⟪φ, x⟫ - ⟪φ, x*⟫) / ‖φ‖²) φ‖² = ‖x - x*‖² - ⟪φ, x - x*⟫² / ‖φ‖²`. -/
theorem norm_sq_sub_proj_eq {n : ℕ} (φ x xStar : EuclideanSpace ℝ (Fin n)) :
    ‖x - xStar - ((⟪φ, x⟫_ℝ - ⟪φ, xStar⟫_ℝ) / ‖φ‖ ^ 2) • φ‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - ⟪φ, x - xStar⟫_ℝ ^ 2 / ‖φ‖ ^ 2 := by
  have hdiff : ⟪φ, x⟫_ℝ - ⟪φ, xStar⟫_ℝ = ⟪φ, x - xStar⟫_ℝ := (inner_sub_right φ x xStar).symm
  rw [hdiff]
  by_cases hφ : φ = 0
  · simp [hφ]
  · have hnorm_ne : ‖φ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hφ)
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right]
    have hsq : (|⟪φ, x - xStar⟫_ℝ / ‖φ‖ ^ 2| * ‖φ‖) ^ 2 =
        ⟪φ, x - xStar⟫_ℝ ^ 2 / ‖φ‖ ^ 2 := by
      rw [mul_pow, sq_abs]
      field_simp [hnorm_ne]
    rw [hsq, real_inner_comm (x - xStar) φ]
    field_simp [hnorm_ne]
    ring

private lemma norm_sub_sq_le_two_mul {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 := norm_add_sq_real u v
  have h2 := norm_sub_sq_real u v
  have h0 : 0 ≤ ‖u + v‖ ^ 2 := sq_nonneg _
  linarith

/-- **Second-term momentum difference bound**:
`β² ‖x - xPrev‖² ≤ 2 β² ‖x - x*‖² + 2 β² ‖xPrev - x*‖²`. -/
theorem momentum_diff_norm_sq_le {n : ℕ} (β : ℝ) (x xPrev xStar : EuclideanSpace ℝ (Fin n)) :
    β ^ 2 * ‖x - xPrev‖ ^ 2 ≤ 2 * β ^ 2 * ‖x - xStar‖ ^ 2 + 2 * β ^ 2 * ‖xPrev - xStar‖ ^ 2 := by
  have hsub : x - xPrev = (x - xStar) - (xPrev - xStar) :=
    (sub_sub_sub_cancel_right x xPrev xStar).symm
  rw [hsub]
  have hle := norm_sub_sq_le_two_mul (x - xStar) (xPrev - xStar)
  have hβ2 : 0 ≤ β ^ 2 := sq_nonneg β
  nlinarith

/-- **Third-term cross inner-product bound**: for `0 ≤ β`, bounds
`2 β ⟪x - x* - ((⟪φ, x⟫ - ⟪φ, x*⟫) / ‖φ‖²) φ, x - xPrev⟫` above in terms of squared norms and
normalized squared projections. -/
theorem cross_term_le {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (φ x xPrev xStar : EuclideanSpace ℝ (Fin n)) :
    2 * β * ⟪x - xStar - ((⟪φ, x⟫_ℝ - ⟪φ, xStar⟫_ℝ) / ‖φ‖ ^ 2) • φ, x - xPrev⟫_ℝ ≤
      β * ‖x - xStar‖ ^ 2 + β * ‖x - xPrev‖ ^ 2 - β * ‖xPrev - xStar‖ ^ 2 -
        β * (⟪φ, x - xStar⟫_ℝ ^ 2 / ‖φ‖ ^ 2) + β * (⟪φ, xPrev - xStar⟫_ℝ ^ 2 / ‖φ‖ ^ 2) := by
  set e := x - xStar
  set ePrev := xPrev - xStar
  have he_diff : x - xPrev = e - ePrev := (sub_sub_sub_cancel_right x xPrev xStar).symm
  have hφ_diff : ⟪φ, x⟫_ℝ - ⟪φ, xStar⟫_ℝ = ⟪φ, e⟫_ℝ := (inner_sub_right φ x xStar).symm
  rw [he_diff, hφ_diff]
  set c := ⟪φ, e⟫_ℝ / ‖φ‖ ^ 2
  have hlin : ⟪e - c • φ, e - ePrev⟫_ℝ =
      ⟪e, e - ePrev⟫_ℝ + c * (⟪φ, ePrev⟫_ℝ - ⟪φ, e⟫_ℝ) := by
    rw [inner_sub_left, inner_smul_left, inner_sub_right (x := φ)]
    simp only [RCLike.conj_to_real]
    ring
  have hfirst : 2 * ⟪e, e - ePrev⟫_ℝ = ‖e‖ ^ 2 + ‖e - ePrev‖ ^ 2 - ‖ePrev‖ ^ 2 := by
    have hns := norm_sub_sq_real e ePrev
    have hin : ⟪e, e - ePrev⟫_ℝ = ‖e‖ ^ 2 - ⟪e, ePrev⟫_ℝ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith
  have hsecond : 2 * (c * (⟪φ, ePrev⟫_ℝ - ⟪φ, e⟫_ℝ)) ≤
      -(⟪φ, e⟫_ℝ ^ 2 / ‖φ‖ ^ 2) + ⟪φ, ePrev⟫_ℝ ^ 2 / ‖φ‖ ^ 2 := by
    have hamgm : 2 * ⟪φ, e⟫_ℝ * ⟪φ, ePrev⟫_ℝ ≤ ⟪φ, e⟫_ℝ ^ 2 + ⟪φ, ePrev⟫_ℝ ^ 2 :=
      two_mul_le_add_sq ⟪φ, e⟫_ℝ ⟪φ, ePrev⟫_ℝ
    have hdiv : (2 * ⟪φ, e⟫_ℝ * ⟪φ, ePrev⟫_ℝ) / ‖φ‖ ^ 2 ≤
        (⟪φ, e⟫_ℝ ^ 2 + ⟪φ, ePrev⟫_ℝ ^ 2) / ‖φ‖ ^ 2 :=
      div_le_div_of_nonneg_right hamgm (sq_nonneg _)
    have hrewrite : 2 * (c * (⟪φ, ePrev⟫_ℝ - ⟪φ, e⟫_ℝ)) =
        (2 * ⟪φ, e⟫_ℝ * ⟪φ, ePrev⟫_ℝ) / ‖φ‖ ^ 2 - 2 * (⟪φ, e⟫_ℝ ^ 2 / ‖φ‖ ^ 2) := by
      simp only [c]
      ring
    have hsplit_div : (⟪φ, e⟫_ℝ ^ 2 + ⟪φ, ePrev⟫_ℝ ^ 2) / ‖φ‖ ^ 2 =
        ⟪φ, e⟫_ℝ ^ 2 / ‖φ‖ ^ 2 + ⟪φ, ePrev⟫_ℝ ^ 2 / ‖φ‖ ^ 2 :=
      add_div _ _ _
    linarith
  have hcomb : 2 * ⟪e - c • φ, e - ePrev⟫_ℝ ≤
      ‖e‖ ^ 2 + ‖e - ePrev‖ ^ 2 - ‖ePrev‖ ^ 2 -
        ⟪φ, e⟫_ℝ ^ 2 / ‖φ‖ ^ 2 + ⟪φ, ePrev⟫_ℝ ^ 2 / ‖φ‖ ^ 2 := by
    linarith
  calc
    2 * β * ⟪e - c • φ, e - ePrev⟫_ℝ = β * (2 * ⟪e - c • φ, e - ePrev⟫_ℝ) := by ring
    _ ≤ β * (‖e‖ ^ 2 + ‖e - ePrev‖ ^ 2 - ‖ePrev‖ ^ 2 -
          ⟪φ, e⟫_ℝ ^ 2 / ‖φ‖ ^ 2 + ⟪φ, ePrev⟫_ℝ ^ 2 / ‖φ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcomb hβ
    _ = β * ‖e‖ ^ 2 + β * ‖e - ePrev‖ ^ 2 - β * ‖ePrev‖ ^ 2 -
          β * (⟪φ, e⟫_ℝ ^ 2 / ‖φ‖ ^ 2) + β * (⟪φ, ePrev⟫_ℝ ^ 2 / ‖φ‖ ^ 2) := by ring

/-- **Combined single-step squared-error inequality**: for `0 ≤ β`,
`‖ohbkStep β φ ⟪φ, x*⟫ x xPrev - x*‖²` is bounded above by the weighted combination of
`‖x - x*‖²`, `‖xPrev - x*‖²`, and the normalized squared projections along `φ`. -/
theorem norm_sq_ohbkStep_sub_le {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (φ x xPrev xStar : EuclideanSpace ℝ (Fin n)) :
    ‖ohbkStep β φ ⟪φ, xStar⟫_ℝ x xPrev - xStar‖ ^ 2 ≤
      (1 + 2 * β ^ 2 + 3 * β) * ‖x - xStar‖ ^ 2 +
        (2 * β ^ 2 + β) * ‖xPrev - xStar‖ ^ 2 -
        (β + 1) * (⟪φ, x - xStar⟫_ℝ ^ 2 / ‖φ‖ ^ 2) +
        β * (⟪φ, xPrev - xStar⟫_ℝ ^ 2 / ‖φ‖ ^ 2) := by
  have h1 := norm_sq_ohbkStep_sub_eq_add β φ x xPrev xStar
  have h2 := norm_sq_sub_proj_eq φ x xStar
  have h3 := momentum_diff_norm_sq_le β x xPrev xStar
  have h4 := cross_term_le hβ φ x xPrev xStar
  have hsub : x - xPrev = (x - xStar) - (xPrev - xStar) :=
    (sub_sub_sub_cancel_right x xPrev xStar).symm
  have h5 : β * ‖x - xPrev‖ ^ 2 ≤
      2 * β * ‖x - xStar‖ ^ 2 + 2 * β * ‖xPrev - xStar‖ ^ 2 := by
    rw [hsub]
    have hle := norm_sub_sq_le_two_mul (x - xStar) (xPrev - xStar)
    nlinarith
  linarith

private lemma inner_sq_div_norm_sq_le {n : ℕ} (φ u : EuclideanSpace ℝ (Fin n)) :
    ⟪φ, u⟫_ℝ ^ 2 / ‖φ‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  by_cases hφ : φ = 0
  · simp [hφ]
  · have hφ_pos : 0 < ‖φ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hφ)
    rw [div_le_iff₀ hφ_pos]
    have hcs : |⟪φ, u⟫_ℝ| ≤ ‖φ‖ * ‖u‖ := abs_real_inner_le_norm φ u
    have hsq : ⟪φ, u⟫_ℝ ^ 2 ≤ (‖φ‖ * ‖u‖) ^ 2 := by
      calc
        ⟪φ, u⟫_ℝ ^ 2 = |⟪φ, u⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ (‖φ‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    linarith [show (‖φ‖ * ‖u‖) ^ 2 = ‖u‖ ^ 2 * ‖φ‖ ^ 2 by ring]

/-- Deterministic uniform growth bound: for `0 ≤ β` and every iteration `t : ℕ`, there exists a
constant `C ≥ 0` independent of the measurement sequence `φ` such that
`‖ohbkNoiselessIter β x₀ xStar φ t - xStar‖² ≤ C * ‖x₀ - xStar‖²`. -/
theorem exists_uniform_norm_sq_bound {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (x₀ xStar : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : ℕ → EuclideanSpace ℝ (Fin n),
      ‖ohbkNoiselessIter β x₀ xStar φ t - xStar‖ ^ 2 ≤ C * ‖x₀ - xStar‖ ^ 2 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | k
    · exact ⟨1, zero_le_one, fun φ ↦ by simp⟩
    · exact ⟨1, zero_le_one, fun φ ↦ by simp⟩
    · obtain ⟨C₁, hC₁, hih1⟩ := ih (k + 1) (by omega)
      obtain ⟨C₀, hC₀, hih0⟩ := ih k (by omega)
      set A₁ := 1 + 2 * β ^ 2 + 3 * β
      set A₂ := 2 * β ^ 2 + 2 * β
      refine ⟨A₁ * C₁ + A₂ * C₀, by positivity, fun φ ↦ ?_⟩
      rw [ohbkNoiselessIter_succ_succ]
      set x₁ := ohbkNoiselessIter β x₀ xStar φ (k + 1)
      set xPrev := ohbkNoiselessIter β x₀ xStar φ k
      have hstep := norm_sq_ohbkStep_sub_le hβ (φ (k + 1)) x₁ xPrev xStar
      have hproj1 : 0 ≤ (β + 1) * (⟪φ (k + 1), x₁ - xStar⟫_ℝ ^ 2 / ‖φ (k + 1)‖ ^ 2) := by
        positivity
      have hproj0 : ⟪φ (k + 1), xPrev - xStar⟫_ℝ ^ 2 / ‖φ (k + 1)‖ ^ 2 ≤ ‖xPrev - xStar‖ ^ 2 :=
        inner_sq_div_norm_sq_le (φ (k + 1)) (xPrev - xStar)
      have hb1 := hih1 φ
      have hb0 := hih0 φ
      have hA₁ : 0 ≤ A₁ := by positivity
      have hA₂ : 0 ≤ A₂ := by positivity
      calc
        ‖ohbkStep β (φ (k + 1)) ⟪φ (k + 1), xStar⟫_ℝ x₁ xPrev - xStar‖ ^ 2 ≤
            A₁ * ‖x₁ - xStar‖ ^ 2 + A₂ * ‖xPrev - xStar‖ ^ 2 := by
          dsimp only [A₁, A₂]
          nlinarith
        _ ≤ A₁ * (C₁ * ‖x₀ - xStar‖ ^ 2) + A₂ * (C₀ * ‖x₀ - xStar‖ ^ 2) := by gcongr
        _ = (A₁ * C₁ + A₂ * C₀) * ‖x₀ - xStar‖ ^ 2 := by ring

end Papers.arxiv_2211_06391
