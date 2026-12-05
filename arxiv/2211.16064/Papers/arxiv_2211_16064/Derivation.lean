module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Delabays, Andrey Y. Lokhov, Melvyn
   Tyloo, Marc Vuffray, "Locating the source of forced oscillations in transmission power
   grids", arXiv:2211.16064 (v1), https://arxiv.org/abs/2211.16064, DOI:
   https://doi.org/10.1103/PRXEnergy.2.023009. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16064.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Analytical Derivation of the SALO and SALO-Relaxed Objectives

Formalizes the exact phase-marginalization and discrete Fourier transform identities from
*Methods* (`eq:L_naive`, `eq:L0_smart`, `eq:L1_smart`) and *Supplementary Information* S3
(`app:derivation`, `eq:likelihood_app_term1`–`eq:SALO_relaxed_app`) of `arXiv:2211.16064v1`.

## Main declarations

- `Papers.arxiv_2211_16064.sum_cos_sq_discrete_eq_half`: Discrete mean square of a shifted
  cosine at non-half-integer frequencies equals $1/2$ (`eq:likelihood_app_term2`).
- `Papers.arxiv_2211_16064.sum_cos_sq_discrete_nyquist`: Specialization of the discrete mean
  square identity to the Nyquist frequency range $0 < k < N/2$.
- `Papers.arxiv_2211_16064.dynamics_residual_mean_sq_eq_trace`: Trace expansion of the mean
  squared linear dynamics residual (`eq:likelihood_app_term1`).
- `Papers.arxiv_2211_16064.dft_cross_term_eq`: Identification of the sinusoidal forcing cross
  term with the real part of the phase-rotated discrete Fourier residual
  (`eq:likelihood_app_term3`).
- `Papers.arxiv_2211_16064.saloRadicand_eq_normSq`,
  `Papers.arxiv_2211_16064.saloRadicand_nonneg`: Equivalence of the SALO quadratic form
  radicand with the squared complex modulus $|[\widetilde{\Delta}(k)]_l - [A\widetilde{X}(k)]_l|^2$.
- `Papers.arxiv_2211_16064.naiveNegLogLikelihood_ge_saloObjective`,
  `Papers.arxiv_2211_16064.exists_phase_naiveNegLogLikelihood_eq_saloObjective`: Exact global
  minimization over the phase $\phi$ yielding $L_{\mathrm{SALO}}$ (`eq:L0_smart`, `eq:SALO_app`).
- `Papers.arxiv_2211_16064.saloObjective_ge_optimal_amplitude`: Closed-form optimal forcing
  amplitude $\gamma^* = \frac{2}{\sqrt{N}} \sqrt{\mathrm{saloRadicand}}$ minimizing
  $L_{\mathrm{SALO}}$ over $\gamma \in \mathbb{R}$.
- `Papers.arxiv_2211_16064.saloRelaxedObjective_single_eq_saloObjective`: Exact equivalence of
  $L_{\mathrm{SALOr}}$ on one-hot amplitude vectors with $L_{\mathrm{SALO}}$ (`eq:SALO_app_equiv`).
- `Papers.arxiv_2211_16064.errata_unscaled_saloRelaxed_counterexample`: Concrete counterexample
  showing the missing factor of $2$ in the published relaxed radical (`eq:L1_smart`,
  `eq:SALO_relaxed_app`).

## Source correspondence

- `final-arxiv.tex`, Methods (`eq:L_naive`, `eq:L0_smart`, `eq:L1_smart`)
- `final-arxiv.tex`, Appendix S3 (`app:derivation`, `eq:likelihood_app_term1`–`eq:SALO_relaxed_app`)
-/

public section

namespace Papers.arxiv_2211_16064

open scoped BigOperators Matrix

section PhaseOrthogonality

private lemma root_of_unity_twice_ne_one {N : ℕ} (hN : 0 < N) {k : ℤ}
    (hk : ¬((N : ℤ) ∣ 2 * k)) :
    Complex.exp (4 * Real.pi * Complex.I * ((k : ℝ) / (N : ℝ))) ≠ 1 := by
  intro h1
  rw [Complex.exp_eq_one_iff] at h1
  rcases h1 with ⟨m, hm⟩
  have hcast : ((4 * Real.pi * ((k : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I =
      (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    calc ((4 * Real.pi * ((k : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I
        = 4 * Real.pi * Complex.I * ((k : ℝ) / (N : ℝ)) := by push_cast; ring
      _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
      _ = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hreal : 4 * Real.pi * ((k : ℝ) / (N : ℝ)) = (m : ℝ) * (2 * Real.pi) := by
    simpa using congrArg Complex.im hcast
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hintR : ((2 * k : ℤ) : ℝ) = ((m * (N : ℤ) : ℤ) : ℝ) := by
    push_cast
    field_simp [hN0, hpi0] at hreal
    linarith
  exact hk ⟨m, by linarith [Int.cast_injective hintR]⟩

private lemma sum_root_of_unity_twice_eq_zero {N : ℕ} (hN : 0 < N) {k : ℤ}
    (hk : ¬((N : ℤ) ∣ 2 * k)) :
    ∑ j : Fin N,
      Complex.exp (4 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ)) * (j.val : ℝ))) = 0 := by
  let ζ : ℂ := Complex.exp (4 * Real.pi * Complex.I * ((k : ℝ) / (N : ℝ)))
  have hζN : ζ ^ N = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    have harg : (N : ℂ) * (4 * Real.pi * Complex.I * ((k : ℝ) / (N : ℝ))) =
        ((2 * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      calc (N : ℂ) * (4 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (N : ℂ)))
          = 4 * (Real.pi : ℂ) * Complex.I * ((N : ℂ) * ((k : ℂ) / (N : ℂ))) := by ring
        _ = 4 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by rw [mul_div_cancel₀ _ hN0]
        _ = (2 * (k : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I (2 * k)
  have hgeom : (∑ j ∈ Finset.range N, ζ ^ j) * (1 - ζ) = 0 := by
    rw [geom_sum_mul_neg, hζN, sub_self]
  have hsum_range : ∑ j ∈ Finset.range N, ζ ^ j = 0 :=
    (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (root_of_unity_twice_ne_one hN hk).symm)
  rw [← Fin.sum_univ_eq_sum_range] at hsum_range
  convert hsum_range using 2 with j
  dsimp only [ζ]
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

/-- Discrete mean square of a shifted cosine at frequency bin $k$ equals $1/2$ whenever $N$ does
not divide $2k$ (`eq:likelihood_app_term2`). -/
theorem sum_cos_sq_discrete_eq_half {N : ℕ} (hN : 0 < N) {k : ℤ} (hk : ¬((N : ℤ) ∣ 2 * k))
    (φ : ℝ) :
    (N : ℝ)⁻¹ * ∑ j : Fin N,
      (Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ)) * (j.val : ℝ) + φ))).re ^ 2 =
      1 / 2 := by
  have hcos : ∀ j : Fin N,
      (Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ)) * (j.val : ℝ) + φ))).re ^ 2 =
        1 / 2 + (Complex.exp (4 * Real.pi * Complex.I * φ) *
          Complex.exp (4 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ)) * (j.val : ℝ)))).re / 2 := by
    intro j
    set θ : ℝ := 2 * Real.pi * (((k : ℝ) / (N : ℝ)) * (j.val : ℝ) + φ)
    have h1 : (Complex.exp (2 * Real.pi * Complex.I *
        (((k : ℝ) / (N : ℝ)) * (j.val : ℝ) + φ))).re = Real.cos θ := by
      have : 2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ)) * (j.val : ℝ) + φ) =
          (θ : ℂ) * Complex.I := by dsimp only [θ]; push_cast; ring
      rw [this, Complex.exp_ofReal_mul_I_re]
    have h2 : (Complex.exp (4 * Real.pi * Complex.I * φ) *
        Complex.exp (4 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ)) * (j.val : ℝ)))).re =
          Real.cos (2 * θ) := by
      rw [← Complex.exp_add]
      have : 4 * Real.pi * Complex.I * φ +
          4 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ)) * (j.val : ℝ)) =
          ((2 * θ : ℝ) : ℂ) * Complex.I := by dsimp only [θ]; push_cast; ring
      rw [this, Complex.exp_ofReal_mul_I_re]
    rw [h1, h2, Real.cos_sq]
  rw [Finset.sum_congr rfl fun j _ ↦ hcos j, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, ← Complex.re_sum,
    ← Finset.mul_sum, sum_root_of_unity_twice_eq_zero hN hk, mul_zero, Complex.zero_re,
    zero_div, add_zero]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  field_simp [hN0]

/-- Discrete mean square of a shifted cosine equals $1/2$ across the Nyquist frequency range
$0 < k < N/2$ (`eq:likelihood_app_term2`). -/
theorem sum_cos_sq_discrete_nyquist {N : ℕ} {k : ℤ} (hk0 : 0 < k) (hkN : 2 * k < N) (φ : ℝ) :
    (N : ℝ)⁻¹ * ∑ j : Fin N,
      (Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ)) * (j.val : ℝ) + φ))).re ^ 2 =
      1 / 2 := by
  have hN : 0 < N := by omega
  have hk : ¬((N : ℤ) ∣ 2 * k) := by
    rintro ⟨m, hm⟩
    have hm_pos : 0 < m := by nlinarith
    nlinarith
  exact sum_cos_sq_discrete_eq_half hN hk φ

end PhaseOrthogonality

section TraceAndDFTIdentities

private lemma sum_fin_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    ∑ a : α, ∑ b : β, f a b = ∑ b : β, ∑ a : α, f a b :=
  Finset.sum_comm

/-- Trace expansion of the mean squared linear dynamics residual
$\frac{1}{N} \sum_{j=0}^{N-1} \|\Delta_{t_j} - A X_{t_j}\|^2 = \frac{1}{N} \sum_{j=0}^{N-1}
\|\Delta_{t_j}\|^2 + \mathrm{Tr}(A^\top A \Sigma_0) - 2 \mathrm{Tr}(A \Sigma_1)$
(`eq:likelihood_app_term1`). -/
theorem dynamics_residual_mean_sq_eq_trace {N d : ℕ}
    (X Δ : Fin N → EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ) :
    (N : ℝ)⁻¹ * ∑ j : Fin N, ‖Δ j - WithLp.toLp 2 (A *ᵥ (X j).ofLp)‖ ^ 2 =
      (N : ℝ)⁻¹ * ∑ j : Fin N, ‖Δ j‖ ^ 2 +
        Matrix.trace (Aᵀ * A * empCovXX X) - 2 * Matrix.trace (A * empCovXDelta X Δ) := by
  have hpoint : ∀ j : Fin N,
      ‖Δ j - WithLp.toLp 2 (A *ᵥ (X j).ofLp)‖ ^ 2 =
        ‖Δ j‖ ^ 2 - 2 * (∑ i : Fin d, ∑ a : Fin d, A i a * (X j a * Δ j i)) +
          ∑ i : Fin d, ∑ b : Fin d, ∑ c : Fin d, A i b * A i c * (X j c * X j b) := by
    intro j
    rw [norm_sub_sq_real, PiLp.inner_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hinner : ∑ i : Fin d, inner ℝ (Δ j i) (WithLp.toLp 2 (A *ᵥ (X j).ofLp) i) =
        ∑ i : Fin d, ∑ a : Fin d, A i a * (X j a * Δ j i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    have hnorm : ∑ i : Fin d, ‖WithLp.toLp 2 (A *ᵥ (X j).ofLp) i‖ ^ 2 =
        ∑ i : Fin d, ∑ b : Fin d, ∑ c : Fin d, A i b * A i c * (X j c * X j b) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, sq]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      rw [sum_fin_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    simp only [hinner, hnorm]
  have hsum_all : ∑ j : Fin N, ‖Δ j - WithLp.toLp 2 (A *ᵥ (X j).ofLp)‖ ^ 2 =
      ∑ j : Fin N, ‖Δ j‖ ^ 2 -
        2 * ∑ j : Fin N, ∑ i : Fin d, ∑ a : Fin d, A i a * (X j a * Δ j i) +
        ∑ j : Fin N, ∑ i : Fin d, ∑ b : Fin d, ∑ c : Fin d, A i b * A i c * (X j c * X j b) := by
    simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have htrXX : Matrix.trace (Aᵀ * A * empCovXX X) =
      (N : ℝ)⁻¹ * ∑ j : Fin N,
        ∑ i : Fin d, ∑ b : Fin d, ∑ c : Fin d, A i b * A i c * (X j c * X j b) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, empCovXX_apply,
      Finset.sum_mul, Finset.mul_sum]
    have hstep2 : ∀ b : Fin d,
        (∑ c : Fin d, ∑ j : Fin N, ∑ i : Fin d, A i b * A i c * ((N : ℝ)⁻¹ * (X j c * X j b))) =
          ∑ j : Fin N, ∑ c : Fin d, ∑ i : Fin d, A i b * A i c * ((N : ℝ)⁻¹ * (X j c * X j b)) :=
      fun b ↦ sum_fin_comm _
    trans ∑ b : Fin d, ∑ j : Fin N, ∑ c : Fin d, ∑ i : Fin d,
      A i b * A i c * ((N : ℝ)⁻¹ * (X j c * X j b))
    · exact Finset.sum_congr rfl fun b _ ↦ hstep2 b
    rw [sum_fin_comm (fun b j ↦
      ∑ c : Fin d, ∑ i : Fin d, A i b * A i c * ((N : ℝ)⁻¹ * (X j c * X j b)))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_fin_comm (fun b c ↦ ∑ i : Fin d, A i b * A i c * ((N : ℝ)⁻¹ * (X j c * X j b)))]
    have hstep3 : ∀ c : Fin d,
        (∑ b : Fin d, ∑ i : Fin d, A i b * A i c * ((N : ℝ)⁻¹ * (X j c * X j b))) =
          ∑ i : Fin d, ∑ b : Fin d, A i b * A i c * ((N : ℝ)⁻¹ * (X j c * X j b)) :=
      fun c ↦ sum_fin_comm _
    trans ∑ c : Fin d, ∑ i : Fin d, ∑ b : Fin d, A i b * A i c * ((N : ℝ)⁻¹ * (X j c * X j b))
    · exact Finset.sum_congr rfl fun c _ ↦ hstep3 c
    rw [sum_fin_comm (fun c i ↦ ∑ b : Fin d, A i b * A i c * ((N : ℝ)⁻¹ * (X j c * X j b)))]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ by ring
  have htrXD : Matrix.trace (A * empCovXDelta X Δ) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, ∑ i : Fin d, ∑ a : Fin d, A i a * (X j a * Δ j i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, empCovXDelta_apply, Finset.mul_sum]
    have hstep : ∀ i : Fin d,
        (∑ a : Fin d, ∑ j : Fin N, A i a * ((N : ℝ)⁻¹ * (X j a * Δ j i))) =
          ∑ j : Fin N, ∑ a : Fin d, A i a * ((N : ℝ)⁻¹ * (X j a * Δ j i)) :=
      fun i ↦ sum_fin_comm _
    trans ∑ i : Fin d, ∑ j : Fin N, ∑ a : Fin d, A i a * ((N : ℝ)⁻¹ * (X j a * Δ j i))
    · exact Finset.sum_congr rfl fun i _ ↦ hstep i
    rw [sum_fin_comm (fun i j ↦ ∑ a : Fin d, A i a * ((N : ℝ)⁻¹ * (X j a * Δ j i)))]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hsum_all, htrXX, htrXD]
  ring

/-- Identification of the sinusoidal forcing cross term with the real part of the phase-rotated
discrete Fourier residual (`eq:likelihood_app_term3`). -/
theorem dft_cross_term_eq {N d : ℕ}
    (X Δ : Fin N → EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ)
    (γ : ℝ) (l : Fin d) (k : ℤ) (φ : ℝ) :
    (N : ℝ)⁻¹ * ∑ j : Fin N,
      (-2 * γ * (Δ j l - (A *ᵥ (X j).ofLp) l) *
        (Complex.exp (2 * Real.pi * Complex.I *
          (((k : ℝ) / (N : ℝ)) * (j.val : ℝ) + φ))).re) =
      -(2 * γ / Real.sqrt N) *
        ((dftPoint Δ k l - ∑ a : Fin d, A l a * dftPoint X k a) *
          Complex.exp (2 * Real.pi * Complex.I * φ)).re := by
  have hdft_sub : (dftPoint Δ k l - ∑ a : Fin d, A l a * dftPoint X k a) *
      Complex.exp (2 * Real.pi * Complex.I * φ) =
      ((Real.sqrt N : ℂ))⁻¹ * ∑ j : Fin N,
        ((Δ j l - (A *ᵥ (X j).ofLp) l : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ)) * (j.val : ℝ) + φ)) := by
    rw [dftPoint_def]
    simp_rw [dftPoint_def, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ)) * (j.val : ℝ))) *
        Complex.exp (2 * Real.pi * Complex.I * φ) =
        Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ)) * (j.val : ℝ) + φ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hfact : ∀ i : Fin d,
        (A l i : ℂ) * ((Real.sqrt N : ℂ)⁻¹ *
            (Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ)) * (j.val : ℝ))) *
              (X j i : ℂ))) * Complex.exp (2 * Real.pi * Complex.I * φ) =
          ((Real.sqrt N : ℂ)⁻¹ *
            (Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ)) * (j.val : ℝ))) *
              Complex.exp (2 * Real.pi * Complex.I * φ))) *
            ((A l i : ℂ) * (X j i : ℂ)) := fun i ↦ by ring
    simp only [Matrix.mulVec, dotProduct]
    push_cast
    calc (((Real.sqrt N : ℂ))⁻¹ *
            (Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ)) * (j.val : ℝ))) *
              (Δ j l : ℂ)) -
          ∑ a : Fin d, (A l a : ℂ) * ((Real.sqrt N : ℂ)⁻¹ *
            (Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ)) * (j.val : ℝ))) *
              (X j a : ℂ)))) * Complex.exp (2 * Real.pi * Complex.I * φ)
        = ((Real.sqrt N : ℂ))⁻¹ * ((Δ j l : ℂ) - ∑ a : Fin d, (A l a : ℂ) * (X j a : ℂ)) *
            (Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ)) * (j.val : ℝ))) *
              Complex.exp (2 * Real.pi * Complex.I * φ)) := by
          rw [sub_mul, Finset.sum_mul, Finset.sum_congr rfl fun i _ ↦ hfact i, ← Finset.mul_sum]
          ring
      _ = ((Real.sqrt N : ℂ))⁻¹ *
            (((Δ j l : ℂ) - ∑ a : Fin d, (A l a : ℂ) * (X j a : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ)) * (j.val : ℝ) + φ))) := by
          rw [hexp]; ring
  rw [hdft_sub, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
  simp_rw [Complex.re_ofReal_mul]
  have hsum_eq : ∀ j : Fin N,
      -2 * γ * (Δ j l - (A *ᵥ (X j).ofLp) l) *
          (Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / (N : ℝ)) * (j.val : ℝ) + φ))).re =
        (-2 * γ) * ((Δ j l - (A *ᵥ (X j).ofLp) l) *
          (Complex.exp (2 * Real.pi * Complex.I *
            (((k : ℝ) / (N : ℝ)) * (j.val : ℝ) + φ))).re) := fun j ↦ by ring
  rw [Finset.sum_congr rfl fun j _ ↦ hsum_eq j, ← Finset.mul_sum]
  have hsqrt : (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ = (N : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N)]
  rw [← hsqrt]
  ring

/-- Equivalence of the SALO quadratic form radicand
$\mathrm{Tr}(A_{l,\cdot}^\top A_{l,\cdot} F(k)) - 2 f_l(k) A_{l,\cdot}^\top + g_l(k)$ with the
squared complex modulus $|[\widetilde{\Delta}(k)]_l - [A\widetilde{X}(k)]_l|^2$
(`eq:SALO_app`). -/
theorem saloRadicand_eq_normSq {N d : ℕ} (X Δ : Fin N → EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (l : Fin d) (k : ℤ) :
    saloRadicand X Δ A l k =
      Complex.normSq (dftPoint Δ k l - ∑ a : Fin d, A l a * dftPoint X k a) := by
  rw [saloRadicand_def, dftResidualPower_def]
  simp_rw [dftCrossRow_def]
  rw [Complex.normSq_sub]
  have htr : Matrix.trace ((rowMatrix A l)ᵀ * rowMatrix A l * dftCovMatrix X k) =
      Complex.normSq (∑ a : Fin d, (A l a : ℂ) * dftPoint X k a) := by
    rw [← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      rowMatrix_apply, dftCovMatrix_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    rw [map_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.star_def]
    have hmul : ((A l b : ℂ) * dftPoint X k b) * ((A l c : ℂ) * star (dftPoint X k c)) =
        ((A l b * A l c : ℝ) : ℂ) * (dftPoint X k b * star (dftPoint X k c)) := by
      push_cast; ring
    have hsymm : (dftPoint X k c * star (dftPoint X k b)).re =
        (dftPoint X k b * star (dftPoint X k c)).re := by
      simp [Complex.mul_re]; ring
    rw [hmul, Complex.re_ofReal_mul, hsymm]
  have hcross : ∑ a : Fin d, (dftPoint Δ k l * star (dftPoint X k a)).re * A l a =
      (dftPoint Δ k l * (starRingEnd ℂ) (∑ a : Fin d, (A l a : ℂ) * dftPoint X k a)).re := by
    rw [map_sum, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, mul_comm]
    have hmul : ((A l a : ℂ) * (dftPoint Δ k l * star (dftPoint X k a))) =
        dftPoint Δ k l * ((A l a : ℂ) * star (dftPoint X k a)) := by ring
    rw [← Complex.re_ofReal_mul, hmul]
  rw [htr, hcross]
  ring

/-- Nonnegativity of the SALO radicand for arbitrary data trajectories and system matrices. -/
theorem saloRadicand_nonneg {N d : ℕ} (X Δ : Fin N → EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (l : Fin d) (k : ℤ) :
    0 ≤ saloRadicand X Δ A l k := by
  rw [saloRadicand_eq_normSq]
  exact Complex.normSq_nonneg _

end TraceAndDFTIdentities

section PhaseMarginalizationAndRelaxation

private lemma naiveNegLogLikelihood_expanded {N d : ℕ} (hN : 0 < N)
    (X Δ : Fin N → EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ)
    (γ : ℝ) (l : Fin d) {k : ℤ} (hk : ¬((N : ℤ) ∣ 2 * k)) (φ : ℝ) :
    naiveNegLogLikelihood X Δ A γ l k φ =
      (N : ℝ)⁻¹ * ∑ j : Fin N, ‖Δ j‖ ^ 2 +
        (Matrix.trace (Aᵀ * A * empCovXX X) - 2 * Matrix.trace (A * empCovXDelta X Δ) +
          (1 / 2 : ℝ) * γ ^ 2 -
          (2 * γ / Real.sqrt N) *
            ((dftPoint Δ k l - ∑ a : Fin d, A l a * dftPoint X k a) *
              Complex.exp (2 * Real.pi * Complex.I * φ)).re) := by
  rw [naiveNegLogLikelihood_def]
  have hsingle_sq : ∀ y : ℝ, ‖EuclideanSpace.single l y‖ ^ 2 = y ^ 2 := by
    intro y
    rw [EuclideanSpace.norm_sq_eq]
    simp only [PiLp.ofLp_single]
    rw [Finset.sum_eq_single l]
    · simp [Real.norm_eq_abs, sq_abs]
    · intro i _ hil
      simp [hil]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  have hpoint : ∀ j : Fin N,
      ‖Δ j - WithLp.toLp 2 (A *ᵥ (X j).ofLp) -
          EuclideanSpace.single l
            (γ * (Complex.exp (2 * Real.pi * Complex.I *
              (((k : ℝ) / (N : ℝ)) * (j.val : ℝ) + φ))).re)‖ ^ 2 =
        ‖Δ j - WithLp.toLp 2 (A *ᵥ (X j).ofLp)‖ ^ 2 +
          γ ^ 2 * (Complex.exp (2 * Real.pi * Complex.I *
            (((k : ℝ) / (N : ℝ)) * (j.val : ℝ) + φ))).re ^ 2 +
          (-2 * γ * (Δ j l - (A *ᵥ (X j).ofLp) l) *
            (Complex.exp (2 * Real.pi * Complex.I *
              (((k : ℝ) / (N : ℝ)) * (j.val : ℝ) + φ))).re) := by
    intro j
    rw [norm_sub_sq_real, EuclideanSpace.inner_single_right, hsingle_sq]
    simp only [PiLp.sub_apply, conj_trivial]
    ring
  have hsum_all : (N : ℝ)⁻¹ * ∑ j : Fin N,
      ‖Δ j - WithLp.toLp 2 (A *ᵥ (X j).ofLp) -
          EuclideanSpace.single l
            (γ * (Complex.exp (2 * Real.pi * Complex.I *
              (((k : ℝ) / (N : ℝ)) * (j.val : ℝ) + φ))).re)‖ ^ 2 =
      (N : ℝ)⁻¹ * ∑ j : Fin N, ‖Δ j - WithLp.toLp 2 (A *ᵥ (X j).ofLp)‖ ^ 2 +
        γ ^ 2 * ((N : ℝ)⁻¹ * ∑ j : Fin N,
          (Complex.exp (2 * Real.pi * Complex.I *
            (((k : ℝ) / (N : ℝ)) * (j.val : ℝ) + φ))).re ^ 2) +
        (N : ℝ)⁻¹ * ∑ j : Fin N,
          (-2 * γ * (Δ j l - (A *ᵥ (X j).ofLp) l) *
            (Complex.exp (2 * Real.pi * Complex.I *
              (((k : ℝ) / (N : ℝ)) * (j.val : ℝ) + φ))).re) := by
    rw [Finset.sum_congr rfl fun j _ ↦ hpoint j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  rw [hsum_all, dynamics_residual_mean_sq_eq_trace, sum_cos_sq_discrete_eq_half hN hk φ,
    dft_cross_term_eq]
  ring

/-- Lower bound on the naive negative log-likelihood by the phase-marginalized SALO objective
for all $\gamma \ge 0$ and $\phi \in \mathbb{R}$ (`eq:L0_smart`, `eq:SALO_app`). -/
theorem naiveNegLogLikelihood_ge_saloObjective {N d : ℕ} (hN : 0 < N)
    (X Δ : Fin N → EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (l : Fin d) {k : ℤ} (hk : ¬((N : ℤ) ∣ 2 * k)) (φ : ℝ) :
    (N : ℝ)⁻¹ * ∑ j : Fin N, ‖Δ j‖ ^ 2 + saloObjective X Δ A γ l k ≤
      naiveNegLogLikelihood X Δ A γ l k φ := by
  rw [naiveNegLogLikelihood_expanded hN X Δ A γ l hk φ, saloObjective_def, saloRadicand_eq_normSq]
  set w : ℂ := dftPoint Δ k l - ∑ a : Fin d, A l a * dftPoint X k a
  have hre_le : (w * Complex.exp (2 * Real.pi * Complex.I * φ)).re ≤
      Real.sqrt (Complex.normSq w) := by
    calc (w * Complex.exp (2 * Real.pi * Complex.I * φ)).re
        ≤ ‖w * Complex.exp (2 * Real.pi * Complex.I * φ)‖ := Complex.re_le_norm _
      _ = ‖w‖ * ‖Complex.exp (((2 * Real.pi * φ : ℝ) : ℂ) * Complex.I)‖ := by
          rw [norm_mul]; congr 3; push_cast; ring
      _ = ‖w‖ := by rw [Complex.norm_exp_ofReal_mul_I, mul_one]
      _ = Real.sqrt (Complex.normSq w) := Complex.norm_def w
  have hcoeff : 0 ≤ 2 * γ / Real.sqrt N := by positivity
  linarith [mul_le_mul_of_nonneg_left hre_le hcoeff]

/-- Existence of a stationary phase $\phi \in \mathbb{R}$ attaining the SALO partial negative
log-likelihood value (`eq:L0_smart`, `eq:SALO_app`). -/
theorem exists_phase_naiveNegLogLikelihood_eq_saloObjective {N d : ℕ} (hN : 0 < N)
    (X Δ : Fin N → EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ)
    (γ : ℝ) (l : Fin d) {k : ℤ} (hk : ¬((N : ℤ) ∣ 2 * k)) :
    ∃ φ : ℝ, naiveNegLogLikelihood X Δ A γ l k φ =
      (N : ℝ)⁻¹ * ∑ j : Fin N, ‖Δ j‖ ^ 2 + saloObjective X Δ A γ l k := by
  set w : ℂ := dftPoint Δ k l - ∑ a : Fin d, A l a * dftPoint X k a
  have hw_def : dftPoint Δ k l - ∑ a : Fin d, A l a * dftPoint X k a = w := rfl
  by_cases hw : w = 0
  · refine ⟨0, ?_⟩
    rw [naiveNegLogLikelihood_expanded hN X Δ A γ l hk 0, saloObjective_def,
      saloRadicand_eq_normSq, hw_def]
    simp [hw]
  · set u : ℂ := star w / (‖w‖ : ℂ)
    refine ⟨u.arg / (2 * Real.pi), ?_⟩
    rw [naiveNegLogLikelihood_expanded hN X Δ A γ l hk, saloObjective_def,
      saloRadicand_eq_normSq, hw_def]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have harg : 2 * Real.pi * Complex.I * ((u.arg / (2 * Real.pi) : ℝ) : ℂ) =
        (u.arg : ℂ) * Complex.I := by
      push_cast; field_simp [hpi]
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
        div_self (norm_ne_zero_iff.mpr hw)]
    have hexp_u : Complex.exp ((u.arg : ℂ) * Complex.I) = u := by
      have h := Complex.norm_mul_exp_arg_mul_I u
      rw [hu_norm, Complex.ofReal_one, one_mul] at h
      exact h
    have hprod : (w * u).re = Real.sqrt (Complex.normSq w) := by
      dsimp only [u]
      rw [Complex.star_def, mul_div_assoc', Complex.mul_conj, ← Complex.ofReal_div,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq, sq,
        mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hw), Complex.norm_def,
        Real.mul_self_sqrt (Complex.normSq_nonneg w)]
    rw [harg, hexp_u, hprod]

/-- Exact global minimum characterization: for $\gamma \ge 0$ and $N \nmid 2k$,
$\frac{1}{N} \sum_{j=0}^{N-1} \|\Delta_{t_j}\|^2 + L_{\mathrm{SALO}}(A, \gamma, l, k)$ is the
greatest lower bound of $L(A, \gamma, l, k, \phi)$ over all $\phi \in \mathbb{R}$. -/
theorem isGLB_naiveNegLogLikelihood_phase {N d : ℕ} (hN : 0 < N)
    (X Δ : Fin N → EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (l : Fin d) {k : ℤ} (hk : ¬((N : ℤ) ∣ 2 * k)) :
    IsGLB (Set.range (naiveNegLogLikelihood X Δ A γ l k))
      ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖Δ j‖ ^ 2 + saloObjective X Δ A γ l k) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨φ, rfl⟩
    exact naiveNegLogLikelihood_ge_saloObjective hN X Δ A hγ l hk φ
  · intro b hb
    rcases exists_phase_naiveNegLogLikelihood_eq_saloObjective hN X Δ A γ l hk with ⟨φ, hφ⟩
    exact hφ ▸ hb ⟨φ, rfl⟩

/-- Closed-form global minimization of $L_{\mathrm{SALO}}$ over the forcing amplitude
$\gamma \in \mathbb{R}$, attained at
$\gamma^* = \frac{2}{\sqrt{N}} \sqrt{\mathrm{saloRadicand}(X, \Delta, A, l, k)}$. -/
theorem saloObjective_ge_optimal_amplitude {N d : ℕ}
    (X Δ : Fin N → EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ)
    (γ : ℝ) (l : Fin d) (k : ℤ) :
    saloObjective X Δ A ((2 / Real.sqrt N) * Real.sqrt (saloRadicand X Δ A l k)) l k ≤
      saloObjective X Δ A γ l k := by
  rw [saloObjective_def, saloObjective_def]
  set R : ℝ := Real.sqrt (saloRadicand X Δ A l k)
  have hsq : 0 ≤ (1 / 2 : ℝ) * (γ - (2 / Real.sqrt N) * R) ^ 2 := by positivity
  linarith [show (1 / 2 : ℝ) * γ ^ 2 - (2 * γ / Real.sqrt N) * R -
      ((1 / 2 : ℝ) * ((2 / Real.sqrt N) * R) ^ 2 -
        (2 * ((2 / Real.sqrt N) * R) / Real.sqrt N) * R) =
      (1 / 2 : ℝ) * (γ - (2 / Real.sqrt N) * R) ^ 2 by ring]

/-- Equivalence of the spatially relaxed SALO objective on a one-hot amplitude vector
$\bm{\gamma} = \gamma \bm{e}_l$ with the single-source SALO objective (`eq:SALO_app_equiv`). -/
theorem saloRelaxedObjective_single_eq_saloObjective {N d : ℕ} [DecidableEq (Fin d)]
    (X Δ : Fin N → EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ)
    (γ : ℝ) (l : Fin d) (k : ℤ) :
    saloRelaxedObjective X Δ A (Pi.single l γ) k = saloObjective X Δ A γ l k := by
  rw [saloRelaxedObjective_def, saloObjective_def]
  let g : Fin d → ℝ := Pi.single l γ
  have hsum : ∑ i : Fin d, ((g i) ^ 2 / 2 -
      (2 * g i / Real.sqrt N) * Real.sqrt (saloRadicand X Δ A i k)) =
      (1 / 2 : ℝ) * γ ^ 2 - (2 * γ / Real.sqrt N) * Real.sqrt (saloRadicand X Δ A l k) := by
    rw [Finset.sum_eq_single l]
    · simp only [g, Pi.single_eq_same]; ring
    · intro i _ hil
      simp [g, hil]
    · intro hl
      exact absurd (Finset.mem_univ l) hl
  rw [hsum]
  ring

/-- Concrete counterexample showing that the literal relaxed expression in `eq:L1_smart` and
`eq:SALO_relaxed_app` (omitting the factor of $2$ in the linear cross-term) disagrees with
$L_{\mathrm{SALO}}$ on a one-hot amplitude vector $\bm{\gamma} = \gamma \bm{e}_l$. -/
theorem errata_unscaled_saloRelaxed_counterexample :
    let X : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    let Δ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    saloRelaxedUnscaledPaper X Δ A (Pi.single 0 1) 0 ≠ saloObjective X Δ A 1 0 0 := by
  intro X Δ A
  dsimp only [X, Δ]
  rw [saloRelaxedUnscaledPaper_def, saloObjective_def, saloRadicand_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.single_eq_same,
    Nat.cast_one, Real.sqrt_one, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply, rowMatrix_apply, dftCovMatrix_apply, dftCrossRow_def,
    dftResidualPower_def, dftPoint_def, empCovXX_apply, empCovXDelta_apply,
    inv_one, one_mul, mul_one, Matrix.cons_val_zero, Complex.ofReal_one]
  norm_num

end PhaseMarginalizationAndRelaxation

end Papers.arxiv_2211_16064
