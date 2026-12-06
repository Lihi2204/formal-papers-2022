module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, Wenmeng
   Zhang, "Smooth linearization of nonautonomous dynamics under polynomial behaviour",
   arXiv:2210.04804, https://arxiv.org/abs/2210.04804. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04804.ContinuousLinearization
public import Papers.arxiv_2210_04804.DiscreteLinearization
public import Papers.arxiv_2210_04804.ExamplesLinear

/-!
# Nonlinear Linearization Examples, Intended-Domain Instantiations, and Counterexamples

Completes the formalization of Example 1 (`\label{example: main theo discrete}`, `main.tex:951-974`)
and Example 2 (`main.tex:1542-1568`) of Backes, Dragičević, and Zhang (`arXiv:2210.04804v1`) by
instantiating Theorems 1–6 on concrete planar nonautonomous polynomial systems, proving the
continuous-time exponential-dichotomy comparison of Example 2, and establishing compiling
counterexamples witnessing that the local `α₁`-Hölder bounds of Theorems 2, 4, and 6 require the
standard metric ceiling `α₁ ≤ 1`.

## Main declarations

* `Papers.arxiv_2210_04804.exampleDyadic_c1_linearization`,
  `Papers.arxiv_2210_04804.exampleDyadic_holder_diff_linearization`: intended-domain
  instantiations of Theorems 1 and 2 on the dyadic block sequence of Example 1.
* `Papers.arxiv_2210_04804.exampleDiscrete_c1_linearization`,
  `Papers.arxiv_2210_04804.exampleDiscrete_holder_diff_linearization`: Example 1 nonlinear
  instantiations of Theorems 3 and 4 (`main.tex:971-974`).
* `Papers.arxiv_2210_04804.exampleCont_c1_linearization`,
  `Papers.arxiv_2210_04804.exampleCont_holder_diff_linearization`: Example 2 nonlinear
  instantiations of Theorems 5 and 6 (`main.tex:1565-1568`).
* `Papers.arxiv_2210_04804.HasContNonunifStrongExpDichotomyWith`,
  `Papers.arxiv_2210_04804.not_hasContNonunifStrongExpDichotomyWith_lt_exampleContGen`,
  `Papers.arxiv_2210_04804.hasContNonunifStrongExpDichotomyWith_ge_exampleContGen`: continuous
  exponential-dichotomy comparison for Example 2 (`main.tex:1567-1568`).
* `Papers.arxiv_2210_04804.counterexample_theorem2_alpha1_gt_one`,
  `Papers.arxiv_2210_04804.counterexample_theorem4_alpha1_gt_one`,
  `Papers.arxiv_2210_04804.counterexample_theorem6_alpha1_gt_one`: compiling counterexamples at
  `α₁ = 3 / 2 ∈ (1, 2)` when `α₁ ≤ 1` is omitted in Theorems 2, 4, and 6.

## Formalization Notes

* Theorems 2 (`\label{t1}`, `main.tex:662-690`), 4 (`\label{theo: diff+holder linearization}`,
  `main.tex:980-995`), and 6 (`\label{theo: diff+holder linearization continuous}`,
  `main.tex:1572-1588`) state `0 < α₁ < min((ln a_{k+1} - ln b_k) / ln b_r,
  (ln a_{k+1} - ln b_k) / ln(a_1⁻¹))` without recording `α₁ ≤ 1` (present as `α₁ ∈ (0, 1]` in the
  cited lemma `[DZZ20, Lemma 4]`). In Examples 1 and 2 (`a_1 = b_1 = 1/2`, `a_2 = b_2 = 2`), the
  formula upper bound equals `2`, so `α₁ = 3/2` satisfies the stated strict inequality while no
  local homeomorphism on `ℝ²` can be `(3/2)`-Hölder on a positive-radius closed ball
  (`counterexample_theorem2_alpha1_gt_one`, `counterexample_theorem4_alpha1_gt_one`,
  `counterexample_theorem6_alpha1_gt_one`).
* In Examples 1 (`main.tex:973`) and 2 (`main.tex:1567-1568`), non-existence of a nonuniform strong
  exponential dichotomy holds under the standard Barreira–Pesin condition `ε < λ` (omitted in
  Definition 2 `\label{ED-1}`, `main.tex:195-214`), whereas unconstrained `ε ≥ λ` admits the
  degenerate witness `P = 0, K = a = λ = 1, ε = 2`.
-/

public section

namespace Papers.arxiv_2210_04804

open Dynamics Filter Set Topology

/-! ### 1. Intended-domain instantiations of Theorems 1–6 (Examples 1 & 2) -/

section IntendedDomainExamples

private lemma dyadicSpectrum_lyapunov_exampleDiscreteOp :
    natExpDichotomySpectrum
        (dyadicNormSeq (polyLyapunovNormSeq hasNonunifStrongPolyDichotomyWith_exampleDiscreteOp))
        (dyadicBlockOp exampleDiscreteOp) =
      ⋃ i : Fin 2, Icc (exampleBandEndpoint i) (exampleBandEndpoint i) := by
  have hlyap := polyLyapunovNormSeq_spec hasNonunifStrongPolyDichotomyWith_exampleDiscreteOp
  have hhab : ∀ i : Fin 2, 0 < exampleBandEndpoint i ∧
      exampleBandEndpoint i ≤ exampleBandEndpoint i := by
    intro i; fin_cases i <;> norm_num [exampleBandEndpoint_def]
  exact (polyDichotomySpectrum_eq_iUnion_iff_dyadic hlyap.2.2.2.hasPNatPolyGrowth hhab).mp
    (polyDichotomySpectrum_lyapunov_exampleDiscreteOp.trans iUnion_log_exampleBandEndpoint.symm)

private lemma dyadicSpectrum_ambient_exampleDiscreteOp :
    natExpDichotomySpectrum
        (dyadicNormSeq (fun _ ↦ ModuleNorm.ambient ℝ ExamplePlane))
        (dyadicBlockOp exampleDiscreteOp) =
      ⋃ i : Fin 2, Icc (exampleBandEndpoint i) (exampleBandEndpoint i) := by
  have hhab : ∀ i : Fin 2, 0 < exampleBandEndpoint i ∧
      exampleBandEndpoint i ≤ exampleBandEndpoint i := by
    intro i; fin_cases i <;> norm_num [exampleBandEndpoint_def]
  exact (polyDichotomySpectrum_eq_iUnion_iff_dyadic
    hasStrongPolyDichotomy_ambient_exampleDiscreteOp.hasPNatPolyGrowth hhab).mp
    (polyDichotomySpectrum_ambient_exampleDiscreteOp.trans iUnion_log_exampleBandEndpoint.symm)

/-- Intended-domain instantiation of Theorem 1 on the dyadic block sequence of
Example 1 with nontrivial Gaussian-bump perturbations. -/
theorem exampleDyadic_c1_linearization :
    let S := dyadicNormSeq (polyLyapunovNormSeq hasNonunifStrongPolyDichotomyWith_exampleDiscreteOp)
    let B := dyadicBlockOp exampleDiscreteOp
    ∃ η₀ > 0, ∀ {η : ℝ}, 0 < η → η ≤ min η₀ 1 →
      ∃ (h : ℕ → ContDiffDiffeomorph ℝ 1 ExamplePlane ExamplePlane) (M ρ : ℝ),
        0 < M ∧ 0 < ρ ∧
        (∀ n : ℕ, h n 0 = 0 ∧ (h n).symm 0 = 0) ∧
        (∀ (n : ℕ) (v : ExamplePlane),
          h (n + 1) (B n v + exampleDiscretePerturbation (η / 8) 1 v) = B n (h n v)) ∧
        (∀ (n : ℕ) (v z : ExamplePlane), S n v ≤ ρ →
          S n (fderiv ℝ (h n) v z) ≤ M * S n z ∧
          S n (fderiv ℝ (h n).symm v z) ≤ M * S n z) := by
  intro S B
  have hlyap := polyLyapunovNormSeq_spec hasNonunifStrongPolyDichotomyWith_exampleDiscreteOp
  have hdich : HasNatStrongExpDichotomy S B := hlyap.2.2.2.hasNatStrongExpDichotomy_dyadic
  obtain ⟨η₀, hη₀, hlin⟩ := exists_nat_c1_linearization_euclidean S B hdich
    isSpectralBandFamily_exampleBandEndpoint hasSpectralBandGap_exampleBandEndpoint
    hasNarrowSpectralBands_exampleBandEndpoint dyadicSpectrum_lyapunov_exampleDiscreteOp
    (by norm_num : (0 : ℝ) < 8)
  refine ⟨η₀, hη₀, fun {η} hη hη_le ↦ ?_⟩
  have hη1 : η ≤ 1 := hη_le.trans (min_le_right _ _)
  have hη0' : η ≤ η₀ := hη_le.trans (min_le_left _ _)
  have hpert_disc := isPolyC11Perturbation_exampleDiscretePerturbation (c := η / 8)
    (by linarith) (by linarith)
  rcases isPolyC11Perturbation_iff.mp hpert_disc with ⟨_, _, hc1, hzero, hbd1, hbd2⟩
  have hSn (n : ℕ) (x : ExamplePlane) : ‖x‖ ≤ S n x ∧ S n x ≤ 4 * ‖x‖ := by
    have hb := hlyap.1 (dyadicPNat n) x
    have hS_eq : S n x =
        polyLyapunovNormSeq hasNonunifStrongPolyDichotomyWith_exampleDiscreteOp (dyadicPNat n) x :=
      dyadicNormSeq_apply _ n x
    rw [hS_eq]
    exact ⟨hb.1, hb.2.trans_eq (by rw [mul_zero, Real.rpow_zero]; ring)⟩
  have hf_nat : IsNatC11Perturbation S η 8
      (fun _ ↦ exampleDiscretePerturbation (η / 8) 1) := by
    rw [isNatC11Perturbation_iff]
    refine ⟨hη, by norm_num, fun _ ↦ hc1 1, fun _ ↦ hzero 1, fun n x v ↦ ?_, fun n x y v ↦ ?_⟩
    · have hv1 := hbd1 1 x
      rw [PNat.val_ofNat, Nat.cast_one, mul_zero, add_zero, Real.rpow_one] at hv1
      have hv1' : ‖fderiv ℝ (exampleDiscretePerturbation (η / 8) 1) x‖ ≤ η / 16 :=
        hv1.trans_eq (by ring)
      calc S (n + 1) (fderiv ℝ (exampleDiscretePerturbation (η / 8) 1) x v)
          ≤ 4 * ‖fderiv ℝ (exampleDiscretePerturbation (η / 8) 1) x v‖ := (hSn (n + 1) _).2
        _ ≤ 4 * (‖fderiv ℝ (exampleDiscretePerturbation (η / 8) 1) x‖ * ‖v‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ 4 * ((η / 16) * S n v) := by
            gcongr
            exact (hSn n v).1
        _ ≤ η * S n v := by nlinarith [(S n).apply_nonneg v]
    · have hv2 := hbd2 1 x y
      rw [PNat.val_ofNat, Nat.cast_one, mul_zero, add_zero, Real.rpow_one] at hv2
      have hv2' : ‖fderiv ℝ (exampleDiscretePerturbation (η / 8) 1) x -
          fderiv ℝ (exampleDiscretePerturbation (η / 8) 1) y‖ ≤ 1 * ‖x - y‖ :=
        hv2.trans_eq (by ring)
      calc S (n + 1) ((fderiv ℝ (exampleDiscretePerturbation (η / 8) 1) x -
            fderiv ℝ (exampleDiscretePerturbation (η / 8) 1) y) v)
          ≤ 4 * ‖(fderiv ℝ (exampleDiscretePerturbation (η / 8) 1) x -
              fderiv ℝ (exampleDiscretePerturbation (η / 8) 1) y) v‖ := (hSn (n + 1) _).2
        _ ≤ 4 * (‖fderiv ℝ (exampleDiscretePerturbation (η / 8) 1) x -
              fderiv ℝ (exampleDiscretePerturbation (η / 8) 1) y‖ * ‖v‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ 4 * ((1 * ‖x - y‖) * ‖v‖) := by gcongr
        _ ≤ 8 * S n (x - y) * S n v := by
            have h1 := (hSn n (x - y)).1
            have h2 := (hSn n v).1
            nlinarith [norm_nonneg (x - y), norm_nonneg v]
  exact hlin hf_nat hη0'

/-- Intended-domain instantiation of Theorem 2 at `α₁ = 1` on the dyadic block
sequence of Example 1. -/
theorem exampleDyadic_holder_diff_linearization :
    let B := dyadicBlockOp exampleDiscreteOp
    ∃ η₀ > 0, ∀ {η : ℝ}, 0 < η → η ≤ min η₀ 1 →
      ∃ (h : ℕ → (ExamplePlane ≃ₜ ExamplePlane)) (L_hol ϱ ρ : ℝ),
        0 < L_hol ∧ 0 < ϱ ∧ ϱ < 1 ∧ 0 < ρ ∧
        (∀ (n : ℕ) (v : ExamplePlane),
          h (n + 1) (B n v + exampleDiscretePerturbation η 1 v) = B n (h n v)) ∧
        (∀ (n : ℕ) (x y : ExamplePlane), ‖x‖ ≤ ρ → ‖y‖ ≤ ρ →
          ‖h n x - h n y‖ ≤ L_hol * ‖x - y‖ ∧
          ‖(h n).symm x - (h n).symm y‖ ≤ L_hol * ‖x - y‖) := by
  intro B
  let S : ℕ → ModuleNorm ℝ ExamplePlane :=
    dyadicNormSeq (fun _ ↦ ModuleNorm.ambient ℝ ExamplePlane)
  have hdich : HasNatStrongExpDichotomy S B :=
    hasStrongPolyDichotomy_ambient_exampleDiscreteOp.hasNatStrongExpDichotomy_dyadic
  have hα_lt : (1 : ℝ) < spectralHolderBound 2 1 (by omega) (by omega)
      exampleBandEndpoint exampleBandEndpoint := by
    rw [spectralHolderBound_exampleBandEndpoint]; norm_num
  obtain ⟨η₀, hη₀, hlin⟩ := exists_nat_holder_diff_linearization_euclidean S B hdich
    (by omega) (by omega) isSpectralBandFamily_exampleBandEndpoint
    hasNarrowSpectralBands_exampleBandEndpoint dyadicSpectrum_ambient_exampleDiscreteOp
    zero_lt_one le_rfl hα_lt (by norm_num : (0 : ℝ) < 2)
  refine ⟨η₀, hη₀, fun {η} hη hη_le ↦ ?_⟩
  have hη1 : η ≤ 1 := hη_le.trans (min_le_right _ _)
  have hη0' : η ≤ η₀ := hη_le.trans (min_le_left _ _)
  have hpert := isPolyC11Perturbation_exampleDiscretePerturbation hη hη1
  rcases isPolyC11Perturbation_iff.mp hpert with ⟨_, _, hc1, hzero, hbd1, hbd2⟩
  have hf_nat : IsNatC11Perturbation S η 2 (fun _ ↦ exampleDiscretePerturbation η 1) := by
    rw [isNatC11Perturbation_iff]
    refine ⟨hη, by norm_num, fun _ ↦ hc1 1, fun _ ↦ hzero 1, fun n x v ↦ ?_, fun n x y v ↦ ?_⟩
    · have hv1 := hbd1 1 x
      rw [PNat.val_ofNat, Nat.cast_one, mul_zero, add_zero, Real.rpow_one] at hv1
      have hv1' : ‖fderiv ℝ (exampleDiscretePerturbation η 1) x‖ ≤ η := hv1.trans (by linarith)
      simpa [S] using (ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right hv1' (norm_nonneg v))
    · have hv2 := hbd2 1 x y
      rw [PNat.val_ofNat, Nat.cast_one, mul_zero, add_zero, Real.rpow_one] at hv2
      have hv2' : ‖fderiv ℝ (exampleDiscretePerturbation η 1) x -
          fderiv ℝ (exampleDiscretePerturbation η 1) y‖ ≤ 2 * ‖x - y‖ :=
        hv2.trans (by linarith [norm_nonneg (x - y)])
      simpa [S, mul_assoc] using (ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right hv2' (norm_nonneg v))
  obtain ⟨h, L_hol, ϱ, ρ, _, _, hL_hol, hϱ_pos, hϱ_lt, hρ, _, _, _, _, _, hconj, _, _, hhol⟩ :=
    hlin hf_nat hη0'
  refine ⟨h, L_hol, ϱ, ρ, hL_hol, hϱ_pos, hϱ_lt, hρ, hconj, fun n x y hx hy ↦ ?_⟩
  simpa [S] using hhol n x y (by simpa [S] using hx) (by simpa [S] using hy)

/-- Example 1 (`\label{example: main theo discrete}`, `main.tex:971-974`): Theorem 3 applies to
`exampleDiscreteOp` and `exampleDiscretePerturbation c` for sufficiently small `c > 0`. -/
theorem exampleDiscrete_c1_linearization :
    ∃ c₀ > 0, ∀ {c : ℝ}, 0 < c → c ≤ c₀ →
      ∃ (ψ : ℕ+ → ContDiffDiffeomorph ℝ 1 ExamplePlane ExamplePlane) (M_tilde ρ_tilde : ℝ),
        0 < M_tilde ∧ 0 < ρ_tilde ∧
        (∀ (n : ℕ+) (x : ExamplePlane),
          ψ (n + 1) (exampleDiscreteOp n x + exampleDiscretePerturbation c n x) =
            exampleDiscreteOp n (ψ n x)) ∧
        (∀ n : ℕ+, ψ n 0 = 0 ∧ (ψ n).symm 0 = 0) ∧
        (∀ (n : ℕ+) (x : ExamplePlane), ‖x‖ ≤ ρ_tilde →
          ‖fderiv ℝ (ψ n) x‖ ≤ M_tilde ∧ ‖fderiv ℝ (ψ n).symm x‖ ≤ M_tilde) := by
  have hspec : polyDichotomySpectrum
      (polyLyapunovNormSeq hasNonunifStrongPolyDichotomyWith_exampleDiscreteOp)
      exampleDiscreteOp =
      ⋃ i : Fin 2, Icc (Real.log (exampleBandEndpoint i) / Real.log 2)
        (Real.log (exampleBandEndpoint i) / Real.log 2) :=
    polyDichotomySpectrum_lyapunov_exampleDiscreteOp.trans iUnion_log_exampleBandEndpoint.symm
  obtain ⟨c₁, hc₁_pos, hlin⟩ := exists_poly_c1_linearization_euclidean
    hasNonunifStrongPolyDichotomyWith_exampleDiscreteOp isSpectralBandFamily_exampleBandEndpoint
    hasSpectralBandGap_exampleBandEndpoint hasNarrowSpectralBands_exampleBandEndpoint
    hspec (by norm_num : (0 : ℝ) < 2)
  refine ⟨min c₁ 1, lt_min hc₁_pos zero_lt_one, fun {c} hc hc_le ↦ ?_⟩
  obtain ⟨ψ, M_tilde, ρ_tilde, hM, hρ, hconj, h0, hbd⟩ := hlin
    (isPolyC11Perturbation_exampleDiscretePerturbation hc (hc_le.trans (min_le_right _ _)))
    (hc_le.trans (min_le_left _ _))
  refine ⟨ψ, M_tilde, ρ_tilde, hM, hρ, hconj, h0, fun n x hx ↦ ?_⟩
  simpa using hbd n x (by simpa using hx)

/-- Example 1 instantiation of Theorem 4 at `α₁ = 1`. -/
theorem exampleDiscrete_holder_diff_linearization :
    ∃ c₀ > 0, ∀ {c : ℝ}, 0 < c → c ≤ c₀ →
      ∃ (ψ : ℕ+ → (ExamplePlane ≃ₜ ExamplePlane)) (L' ϱ ρ' : ℝ),
        0 < L' ∧ 0 < ϱ ∧ ϱ < 1 ∧ 0 < ρ' ∧
        (∀ (n : ℕ+) (x : ExamplePlane),
          ψ (n + 1) (exampleDiscreteOp n x + exampleDiscretePerturbation c n x) =
            exampleDiscreteOp n (ψ n x)) ∧
        (∀ n : ℕ+, ((fun x ↦ ψ n x - x) =o[𝓝 0] (fun x ↦ ‖x‖ ^ (1 + ϱ))) ∧
          ((fun x ↦ (ψ n).symm x - x) =o[𝓝 0] (fun x ↦ ‖x‖ ^ (1 + ϱ)))) ∧
        (∀ (n : ℕ+) (x y : ExamplePlane), ‖x‖ ≤ ρ' → ‖y‖ ≤ ρ' →
          ‖ψ n x - ψ n y‖ ≤ L' * ‖x - y‖ ∧ ‖(ψ n).symm x - (ψ n).symm y‖ ≤ L' * ‖x - y‖) := by
  have hspec : polyDichotomySpectrum
      (polyLyapunovNormSeq hasNonunifStrongPolyDichotomyWith_exampleDiscreteOp)
      exampleDiscreteOp =
      ⋃ i : Fin 2, Icc (Real.log (exampleBandEndpoint i) / Real.log 2)
        (Real.log (exampleBandEndpoint i) / Real.log 2) :=
    polyDichotomySpectrum_lyapunov_exampleDiscreteOp.trans iUnion_log_exampleBandEndpoint.symm
  have hα_lt : (1 : ℝ) < spectralHolderBound 2 1 (by omega) (by omega)
      exampleBandEndpoint exampleBandEndpoint := by
    rw [spectralHolderBound_exampleBandEndpoint]; norm_num
  obtain ⟨c₁, hc₁_pos, hlin⟩ := exists_poly_holder_diff_linearization_euclidean
    hasNonunifStrongPolyDichotomyWith_exampleDiscreteOp (by omega) (by omega)
    isSpectralBandFamily_exampleBandEndpoint hasNarrowSpectralBands_exampleBandEndpoint
    hspec zero_lt_one le_rfl hα_lt (by norm_num : (0 : ℝ) < 2)
  refine ⟨min c₁ 1, lt_min hc₁_pos zero_lt_one, fun {c} hc hc_le ↦ ?_⟩
  obtain ⟨ψ, L', ϱ, ρ', hL', hϱ_pos, hϱ_lt, hρ', hconj, _, ho, _, hhol⟩ := hlin
    (isPolyC11Perturbation_exampleDiscretePerturbation hc (hc_le.trans (min_le_right _ _)))
    (hc_le.trans (min_le_left _ _))
  refine ⟨ψ, L', ϱ, ρ', hL', hϱ_pos, hϱ_lt, hρ', hconj, ho, fun n x y hx hy ↦ ?_⟩
  simpa using hhol n x y (by simpa using hx) (by simpa using hy)

/-- Example 2 (`main.tex:1565-1568`): Theorem 5 applies to `exampleContGen` and
`exampleContPerturbation η` for sufficiently small `η > 0`. -/
theorem exampleCont_c1_linearization :
    ∃ η₀ > 0, ∀ {η : ℝ}, 0 < η → η ≤ η₀ →
      ∃ (H G : ℝ → ExamplePlane → ExamplePlane) (R ζ : ℝ), 0 < R ∧ 0 < ζ ∧
        ContDiffOn ℝ 1 (Function.uncurry H) (Ici (1 : ℝ) ×ˢ (univ : Set ExamplePlane)) ∧
        ContDiffOn ℝ 1 (Function.uncurry G) (Ici (1 : ℝ) ×ˢ (univ : Set ExamplePlane)) ∧
        (∀ x : ℝ → ExamplePlane,
          IsSemilinearODESolOnIciOne exampleContGen (exampleContPerturbation η) x →
          IsLinearODESolOnIciOne exampleContGen (fun t ↦ H t (x t))) ∧
        (∀ x : ℝ → ExamplePlane,
          IsLinearODESolOnIciOne exampleContGen x →
          IsSemilinearODESolOnIciOne exampleContGen (exampleContPerturbation η)
            (fun t ↦ G t (x t))) ∧
        (∀ t : ℝ, 1 ≤ t → ∀ x : ExamplePlane, H t (G t x) = x ∧ G t (H t x) = x) ∧
        (∀ t : ℝ, 1 ≤ t → ∀ x : ExamplePlane, ‖x‖ ≤ ζ →
          ‖fderiv ℝ (H t) x‖ ≤ R ∧ ‖fderiv ℝ (G t) x‖ ≤ R) := by
  have hspec : contPolyDichotomySpectrum
      (contLyapunovNormFamily continuousOn_exampleContGen
        hasContNonunifStrongPolyDichotomyWith_exampleContGen)
      exampleContGen =
      ⋃ i : Fin 2, Icc (Real.log (exampleBandEndpoint i) / Real.log 2)
        (Real.log (exampleBandEndpoint i) / Real.log 2) :=
    contPolyDichotomySpectrum_lyapunov_exampleContGen.trans iUnion_log_exampleBandEndpoint.symm
  obtain ⟨η₁, hη₁_pos, hlin⟩ := exists_cont_poly_c1_linearization_euclidean
    continuousOn_exampleContGen hasContNonunifStrongPolyDichotomyWith_exampleContGen
    isSpectralBandFamily_exampleBandEndpoint hasSpectralBandGap_exampleBandEndpoint
    hasNarrowSpectralBands_exampleBandEndpoint hspec (by norm_num : (0 : ℝ) < 2)
  refine ⟨min η₁ 1, lt_min hη₁_pos zero_lt_one, fun {η} hη hη_le ↦ ?_⟩
  obtain ⟨H, G, R, ζ, hR, hζ, hcH, hcG, hsolH, hsolG, hinv, _, hbd⟩ := hlin
    (isContPolyC11Perturbation_exampleContPerturbation hη (hη_le.trans (min_le_right _ _)))
    (hη_le.trans (min_le_left _ _))
  refine ⟨H, G, R, ζ, hR, hζ, hcH, hcG, hsolH, hsolG, hinv, fun t ht x hx ↦ ?_⟩
  simpa using hbd t ht x (by simpa using hx)

/-- Example 2 instantiation of Theorem 6
at `α₁ = 1`. -/
theorem exampleCont_holder_diff_linearization :
    ∃ η₀ > 0, ∀ {η : ℝ}, 0 < η → η ≤ η₀ →
      ∃ (H G : ℝ → ExamplePlane → ExamplePlane) (R_tilde ϱ ζ_tilde : ℝ),
        0 < R_tilde ∧ 0 < ϱ ∧ ϱ < 1 ∧ 0 < ζ_tilde ∧
        ContinuousOn (Function.uncurry H) (Ici (1 : ℝ) ×ˢ (univ : Set ExamplePlane)) ∧
        ContinuousOn (Function.uncurry G) (Ici (1 : ℝ) ×ˢ (univ : Set ExamplePlane)) ∧
        (∀ x : ℝ → ExamplePlane,
          IsSemilinearODESolOnIciOne exampleContGen (exampleContPerturbation η) x →
          IsLinearODESolOnIciOne exampleContGen (fun t ↦ H t (x t))) ∧
        (∀ x : ℝ → ExamplePlane,
          IsLinearODESolOnIciOne exampleContGen x →
          IsSemilinearODESolOnIciOne exampleContGen (exampleContPerturbation η)
            (fun t ↦ G t (x t))) ∧
        (∀ t : ℝ, 1 ≤ t → ∀ x : ExamplePlane, H t (G t x) = x ∧ G t (H t x) = x) ∧
        (∀ t : ℝ, 1 ≤ t →
          ((fun x ↦ H t x - x) =o[𝓝 0] (fun x ↦ ‖x‖ ^ (1 + ϱ))) ∧
          ((fun x ↦ G t x - x) =o[𝓝 0] (fun x ↦ ‖x‖ ^ (1 + ϱ)))) ∧
        (∀ t : ℝ, 1 ≤ t → ∀ x y : ExamplePlane, ‖x‖ ≤ ζ_tilde → ‖y‖ ≤ ζ_tilde →
          ‖H t x - H t y‖ ≤ R_tilde * ‖x - y‖ ∧ ‖G t x - G t y‖ ≤ R_tilde * ‖x - y‖) := by
  have hspec : contPolyDichotomySpectrum
      (contLyapunovNormFamily continuousOn_exampleContGen
        hasContNonunifStrongPolyDichotomyWith_exampleContGen)
      exampleContGen =
      ⋃ i : Fin 2, Icc (Real.log (exampleBandEndpoint i) / Real.log 2)
        (Real.log (exampleBandEndpoint i) / Real.log 2) :=
    contPolyDichotomySpectrum_lyapunov_exampleContGen.trans iUnion_log_exampleBandEndpoint.symm
  have hα_lt : (1 : ℝ) < spectralHolderBound 2 1 (by omega) (by omega)
      exampleBandEndpoint exampleBandEndpoint := by
    rw [spectralHolderBound_exampleBandEndpoint]; norm_num
  obtain ⟨η₁, hη₁_pos, hlin⟩ := exists_cont_poly_holder_diff_linearization_euclidean
    continuousOn_exampleContGen hasContNonunifStrongPolyDichotomyWith_exampleContGen
    (by omega) (by omega) isSpectralBandFamily_exampleBandEndpoint
    hasNarrowSpectralBands_exampleBandEndpoint hspec zero_lt_one le_rfl hα_lt
    (by norm_num : (0 : ℝ) < 2)
  refine ⟨min η₁ 1, lt_min hη₁_pos zero_lt_one, fun {η} hη hη_le ↦ ?_⟩
  obtain ⟨H, G, R_tilde, ϱ, ζ_tilde, hR, hϱ_pos, hϱ_lt, hζ, hcH, hcG,
    hsolH, hsolG, hinv, _, ho, _, hhol⟩ := hlin
    (isContPolyC11Perturbation_exampleContPerturbation hη (hη_le.trans (min_le_right _ _)))
    (hη_le.trans (min_le_left _ _))
  refine ⟨H, G, R_tilde, ϱ, ζ_tilde, hR, hϱ_pos, hϱ_lt, hζ, hcH, hcG,
    hsolH, hsolG, hinv, ho, fun t ht x y hx hy ↦ ?_⟩
  simpa using hhol t ht x y (by simpa using hx) (by simpa using hy)

end IntendedDomainExamples

/-! ### 2. Continuous exponential dichotomy comparison for Example 2 (`main.tex:1567-1568`) -/

section ContinuousExpDichotomyComparison

/-- Continuous-time nonuniform strong exponential dichotomy on `[1, ∞)` (`main.tex:1567-1568`). -/
def HasContNonunifStrongExpDichotomyWith {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A P : ℝ → (X →L[ℝ] X)) (K a lam ε : ℝ) : Prop :=
  0 < K ∧ 0 < lam ∧ lam ≤ a ∧ 0 ≤ ε ∧
    (∀ t : ℝ, 1 ≤ t → IsIdempotentElem (P t)) ∧
    (∀ t s : ℝ, 1 ≤ s → s ≤ t →
      (P t).comp (contLinearEvol A t s) = (contLinearEvol A t s).comp (P s)) ∧
    (∀ t s : ℝ, 1 ≤ s → s ≤ t →
      ‖(contLinearEvol A t s).comp (P s)‖ ≤ K * Real.exp (-lam * (t - s) + ε * s) ∧
      ‖(contLinearEvol A s t).comp (ContinuousLinearMap.id ℝ X - P t)‖ ≤
        K * Real.exp (-lam * (t - s) + ε * t)) ∧
    (∀ t s : ℝ, 1 ≤ s → s ≤ t →
      ‖contLinearEvol A t s‖ ≤ K * Real.exp (a * (t - s) + ε * s) ∧
      ‖contLinearEvol A s t‖ ≤ K * Real.exp (a * (t - s) + ε * t))

lemma hasContNonunifStrongExpDichotomyWith_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A P : ℝ → (X →L[ℝ] X)) (K a lam ε : ℝ) :
    HasContNonunifStrongExpDichotomyWith A P K a lam ε =
      (0 < K ∧ 0 < lam ∧ lam ≤ a ∧ 0 ≤ ε ∧
        (∀ t : ℝ, 1 ≤ t → IsIdempotentElem (P t)) ∧
        (∀ t s : ℝ, 1 ≤ s → s ≤ t →
          (P t).comp (contLinearEvol A t s) = (contLinearEvol A t s).comp (P s)) ∧
        (∀ t s : ℝ, 1 ≤ s → s ≤ t →
          ‖(contLinearEvol A t s).comp (P s)‖ ≤ K * Real.exp (-lam * (t - s) + ε * s) ∧
          ‖(contLinearEvol A s t).comp (ContinuousLinearMap.id ℝ X - P t)‖ ≤
            K * Real.exp (-lam * (t - s) + ε * t)) ∧
        (∀ t s : ℝ, 1 ≤ s → s ≤ t →
          ‖contLinearEvol A t s‖ ≤ K * Real.exp (a * (t - s) + ε * s) ∧
          ‖contLinearEvol A s t‖ ≤ K * Real.exp (a * (t - s) + ε * t))) := by rfl

@[simp] lemma hasContNonunifStrongExpDichotomyWith_iff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {A P : ℝ → (X →L[ℝ] X)} {K a lam ε : ℝ} :
    HasContNonunifStrongExpDichotomyWith A P K a lam ε ↔
      0 < K ∧ 0 < lam ∧ lam ≤ a ∧ 0 ≤ ε ∧
        (∀ t : ℝ, 1 ≤ t → IsIdempotentElem (P t)) ∧
        (∀ t s : ℝ, 1 ≤ s → s ≤ t →
          (P t).comp (contLinearEvol A t s) = (contLinearEvol A t s).comp (P s)) ∧
        (∀ t s : ℝ, 1 ≤ s → s ≤ t →
          ‖(contLinearEvol A t s).comp (P s)‖ ≤ K * Real.exp (-lam * (t - s) + ε * s) ∧
          ‖(contLinearEvol A s t).comp (ContinuousLinearMap.id ℝ X - P t)‖ ≤
            K * Real.exp (-lam * (t - s) + ε * t)) ∧
        (∀ t s : ℝ, 1 ≤ s → s ≤ t →
          ‖contLinearEvol A t s‖ ≤ K * Real.exp (a * (t - s) + ε * s) ∧
          ‖contLinearEvol A s t‖ ≤ K * Real.exp (a * (t - s) + ε * t)) := by rfl

private def succPNat (k : ℕ) : ℕ+ := ⟨k + 1, k.succ_pos⟩

/-- Under `ε < lam`, Example 2 (`exampleContGen`) admits no continuous-time nonuniform strong
exponential dichotomy on `[1, ∞)` (`main.tex:1567-1568`), proved by time-one reduction to
Example 1. -/
theorem not_hasContNonunifStrongExpDichotomyWith_lt_exampleContGen
    (P : ℝ → (ExamplePlane →L[ℝ] ExamplePlane)) (K a lam ε : ℝ) (hε : ε < lam) :
    ¬ HasContNonunifStrongExpDichotomyWith exampleContGen P K a lam ε := by
  intro hcont
  rcases hasContNonunifStrongExpDichotomyWith_iff.mp hcont with
    ⟨hK, hlam, hle, hε0, hIdem, hComm, hd, hbg⟩
  refine not_hasNonunifStrongExpDichotomyOnWith_lt_exampleDiscreteOp
    (fun n ↦ P ((n : ℝ) + 1)) (K * Real.exp ε) a lam ε hε ?_
  have hevol (m n : ℤ) (hm : 0 ≤ m) (hn : 0 ≤ n) :
      (intCocycle exampleDiscreteOpInt m n : ExamplePlane →L[ℝ] ExamplePlane) =
        contLinearEvol exampleContGen ((m : ℝ) + 1) ((n : ℝ) + 1) := by
    lift m to ℕ using hm; lift n to ℕ using hn
    have h0 : ∀ k : ℕ, intCocycle exampleDiscreteOpInt (k : ℤ) 0 =
        pnatCocycle exampleDiscreteOp (succPNat k) 1 := by
      intro k; induction k with
      | zero => exact (intCocycle_self _ 0).trans (pnatCocycle_self _ 1).symm
      | succ k ih =>
        refine ContinuousLinearEquiv.ext (funext fun z ↦ ?_)
        rw [Nat.cast_succ, intCocycle_add_one_left, ih,
          show succPNat (k + 1) = succPNat k + 1 from Subtype.ext rfl,
          show exampleDiscreteOpInt (k : ℤ) = exampleDiscreteOp (succPNat k) by
            simp [exampleDiscreteOpInt_def, succPNat], ← pnatCocycle_add_one_left]
    have hc (k : ℕ) : ((succPNat k : ℕ+) : ℝ) = ((k : ℤ) : ℝ) + 1 := by
      change ((k + 1 : ℕ) : ℝ) = _; push_cast; rfl
    ext z
    have hz : intCocycle exampleDiscreteOpInt (m : ℤ) (n : ℤ) z =
        pnatCocycle exampleDiscreteOp (succPNat m) (succPNat n) z := by
      rw [← intCocycle_comp_apply exampleDiscreteOpInt (m : ℤ) 0 (n : ℤ),
        ← intCocycle_symm exampleDiscreteOpInt (n : ℤ) 0, h0 m, h0 n, pnatCocycle_symm,
        pnatCocycle_comp_apply]
    rw [ContinuousLinearEquiv.coe_coe, hz, ← contTimeOneOp_exampleContGen,
      pnatCocycle_contTimeOneOp, hc m, hc n]
  rw [hasNonunifStrongExpDichotomyOnWith_iff]
  refine ⟨by positivity, hlam, hle, hε0,
    fun n hn ↦ hIdem ((n : ℝ) + 1) (by have hn' : (0 : ℝ) ≤ n := Int.cast_nonneg hn; linarith),
    fun n hn _ ↦ ?_, fun m hm n hn hnm ↦ ?_, fun m hm n hn hnm ↦ ?_⟩
  · have hn0 : 0 ≤ n := hn
    have hn0' : (0 : ℝ) ≤ n := Int.cast_nonneg hn
    have h1 := hComm (((n + 1 : ℤ) : ℝ) + 1) ((n : ℝ) + 1) (by linarith) (by push_cast; linarith)
    have heq : (exampleDiscreteOpInt n : ExamplePlane →L[ℝ] ExamplePlane) =
        contLinearEvol exampleContGen (((n + 1 : ℤ) : ℝ) + 1) ((n : ℝ) + 1) := by
      simpa [intCocycle_add_one_self] using hevol (n + 1) n (by omega) hn0
    rw [heq, h1.symm]
  · have hm0 : (0 : ℝ) ≤ m := Int.cast_nonneg hm
    have hn0 : (0 : ℝ) ≤ n := Int.cast_nonneg hn
    have hm1 : 1 ≤ (m : ℝ) + 1 := by linarith
    have hn1 : 1 ≤ (n : ℝ) + 1 := by linarith
    have hmn1 : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by linarith [Int.cast_le (R := ℝ).mpr hnm]
    rw [hevol m n hm hn, hevol n m hn hm, abs_of_nonneg hn0, abs_of_nonneg hm0]
    obtain ⟨hd1, hd2⟩ := hd ((m : ℝ) + 1) ((n : ℝ) + 1) hn1 hmn1
    refine ⟨hd1.trans_eq ?_, hd2.trans_eq ?_⟩ <;>
      (rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  · have hm0 : (0 : ℝ) ≤ m := Int.cast_nonneg hm
    have hn0 : (0 : ℝ) ≤ n := Int.cast_nonneg hn
    have hm1 : 1 ≤ (m : ℝ) + 1 := by linarith
    have hn1 : 1 ≤ (n : ℝ) + 1 := by linarith
    have hmn1 : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by linarith [Int.cast_le (R := ℝ).mpr hnm]
    rw [hevol m n hm hn, hevol n m hn hm, abs_of_nonneg hn0, abs_of_nonneg hm0]
    obtain ⟨hb1, hb2⟩ := hbg ((m : ℝ) + 1) ((n : ℝ) + 1) hn1 hmn1
    refine ⟨hb1.trans_eq ?_, hb2.trans_eq ?_⟩ <;>
      (rw [mul_assoc, ← Real.exp_add]; congr 2; ring)

/-- When `ε ≥ lam` is permitted (`P = 0, K = a = lam = 1, ε = 2`), `exampleContGen` satisfies
`HasContNonunifStrongExpDichotomyWith`. -/
theorem hasContNonunifStrongExpDichotomyWith_ge_exampleContGen :
    HasContNonunifStrongExpDichotomyWith exampleContGen (fun _ ↦ 0) 1 1 1 2 := by
  have hop {t s : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) :
      ‖contLinearEvol exampleContGen t s‖ ≤ t / s ∧
      ‖contLinearEvol exampleContGen s t‖ ≤ t / s := by
    have hbd := (hasContNonunifStrongPolyDichotomyWith_iff.mp
      hasContNonunifStrongPolyDichotomyWith_exampleContGen).2.2.2.2.2.2.2 t s hs hst
    simpa [Real.rpow_one, Real.rpow_zero] using hbd
  rw [hasContNonunifStrongExpDichotomyWith_iff]
  refine ⟨zero_lt_one, zero_lt_one, le_rfl, by norm_num, fun _ _ ↦ mul_zero _,
    fun _ _ _ _ ↦ by ext x; simp,
    fun t s hs hst ↦ ⟨by rw [ContinuousLinearMap.comp_zero, norm_zero]; positivity, ?_⟩,
    fun t s hs hst ↦ ?_⟩
  · rw [sub_zero, ContinuousLinearMap.comp_id, one_mul]
    exact ((hop hs hst).2.trans (div_le_self (by linarith) hs)).trans
      (((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp t)).trans
        (Real.exp_le_exp.mpr (by linarith)))
  · have hdiv : t / s ≤ Real.exp (t - s) :=
      ((div_le_iff₀ (by linarith)).mpr (by nlinarith) : t / s ≤ (t - s) + 1).trans
        (Real.add_one_le_exp _)
    simpa only [one_mul] using ⟨(hop hs hst).1.trans
        (hdiv.trans (Real.exp_le_exp.mpr (by linarith))),
      (hop hs hst).2.trans (hdiv.trans (Real.exp_le_exp.mpr (by linarith)))⟩

end ContinuousExpDichotomyComparison

/-! ### 3. Compiling counterexamples at `α₁ = 3 / 2 > 1` for Theorems 2, 4, and 6 -/

section AlphaOneGtOneCounterexamples

/-- Counterexample to the unconstrained `α₁` range of Theorem 2 (`\label{t1}`, `main.tex:662-690`):
on `ℝ²`, `B := dyadicBlockOp exampleDiscreteOp` with Euclidean norms satisfies all hypotheses of
Theorem 2 and `0 < 3 / 2 < spectralHolderBound = 2`, yet no sequence of homeomorphisms `h_n` can be
locally `(3 / 2)`-Hölder on any closed ball of positive radius `ρ`. -/
theorem counterexample_theorem2_alpha1_gt_one :
    let S : ℕ → ModuleNorm ℝ ExamplePlane :=
      dyadicNormSeq (fun _ ↦ ModuleNorm.ambient ℝ ExamplePlane)
    let B := dyadicBlockOp exampleDiscreteOp
    HasNatStrongExpDichotomy S B ∧
      IsSpectralBandFamily 2 1 exampleBandEndpoint exampleBandEndpoint ∧
      HasNarrowSpectralBands 2 1 exampleBandEndpoint exampleBandEndpoint ∧
      natExpDichotomySpectrum S B =
        (⋃ i : Fin 2, Icc (exampleBandEndpoint i) (exampleBandEndpoint i)) ∧
      (0 : ℝ) < 3 / 2 ∧
      (3 / 2 : ℝ) < spectralHolderBound 2 1 (by omega) (by omega)
        exampleBandEndpoint exampleBandEndpoint ∧
      (∀ η : ℝ, 0 < η → η ≤ 1 →
        IsNatC11Perturbation S η 2 (fun _ ↦ exampleDiscretePerturbation η 1)) ∧
      ¬ ∃ (h : ℕ → (ExamplePlane ≃ₜ ExamplePlane)) (L_hol ρ : ℝ),
        0 < L_hol ∧ 0 < ρ ∧
        ∀ (n : ℕ) (x y : ExamplePlane), S n x ≤ ρ → S n y ≤ ρ →
          S n (h n x - h n y) ≤ L_hol * (S n (x - y)) ^ (3 / 2 : ℝ) := by
  refine ⟨hasStrongPolyDichotomy_ambient_exampleDiscreteOp.hasNatStrongExpDichotomy_dyadic,
    isSpectralBandFamily_exampleBandEndpoint, hasNarrowSpectralBands_exampleBandEndpoint,
    dyadicSpectrum_ambient_exampleDiscreteOp, by norm_num,
    by rw [spectralHolderBound_exampleBandEndpoint]; norm_num, fun η hη hη1 ↦ ?_, ?_⟩
  · have hpert := isPolyC11Perturbation_exampleDiscretePerturbation hη hη1
    rcases isPolyC11Perturbation_iff.mp hpert with ⟨_, _, hc1, hzero, hbd1, hbd2⟩
    rw [isNatC11Perturbation_iff]
    refine ⟨hη, by norm_num, fun _ ↦ hc1 1, fun _ ↦ hzero 1, fun n x v ↦ ?_, fun n x y v ↦ ?_⟩
    · have hv1 := hbd1 1 x
      rw [PNat.val_ofNat, Nat.cast_one, mul_zero, add_zero, Real.rpow_one] at hv1
      have hv1' : ‖fderiv ℝ (exampleDiscretePerturbation η 1) x‖ ≤ η := hv1.trans (by linarith)
      simpa using (ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right hv1' (norm_nonneg v))
    · have hv2 := hbd2 1 x y
      rw [PNat.val_ofNat, Nat.cast_one, mul_zero, add_zero, Real.rpow_one] at hv2
      have hv2' : ‖fderiv ℝ (exampleDiscretePerturbation η 1) x -
          fderiv ℝ (exampleDiscretePerturbation η 1) y‖ ≤ 2 * ‖x - y‖ :=
        hv2.trans (by linarith [norm_nonneg (x - y)])
      simpa [mul_assoc] using (ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right hv2' (norm_nonneg v))
  · rintro ⟨h, L_hol, ρ, _, hρ, hhol⟩
    refine PaperLib.Dynamics.not_exists_injective_closedBall_holder_of_one_lt
      (Y := ExamplePlane) (L := L_hol) hρ
      (by norm_num : (1 : ℝ) < 3 / 2) ⟨h 0, (h 0).injective, fun x y hx hy ↦ ?_⟩
    have hx' : dyadicNormSeq (fun _ ↦ ModuleNorm.ambient ℝ ExamplePlane) 0 x ≤ ρ := by
      simpa using hx
    have hy' : dyadicNormSeq (fun _ ↦ ModuleNorm.ambient ℝ ExamplePlane) 0 y ≤ ρ := by
      simpa using hy
    simpa using hhol 0 x y hx' hy'

/-- Counterexample to the unconstrained `α₁` range of Theorem 4
(`\label{theo: diff+holder linearization}`, `main.tex:980-995`) on Example 1 at `α₁ = 3 / 2`. -/
theorem counterexample_theorem4_alpha1_gt_one :
    HasNonunifStrongPolyDichotomyWith exampleDiscreteOp (fun _ ↦ exampleProj) 1 1 1 0 ∧
      IsSpectralBandFamily 2 1 exampleBandEndpoint exampleBandEndpoint ∧
      HasNarrowSpectralBands 2 1 exampleBandEndpoint exampleBandEndpoint ∧
      polyDichotomySpectrum
        (polyLyapunovNormSeq hasNonunifStrongPolyDichotomyWith_exampleDiscreteOp)
        exampleDiscreteOp =
        (⋃ i : Fin 2, Icc (Real.log (exampleBandEndpoint i) / Real.log 2)
          (Real.log (exampleBandEndpoint i) / Real.log 2)) ∧
      (0 : ℝ) < 3 / 2 ∧
      (3 / 2 : ℝ) < spectralHolderBound 2 1 (by omega) (by omega)
        exampleBandEndpoint exampleBandEndpoint ∧
      (∀ c : ℝ, 0 < c → c ≤ 1 → IsPolyC11Perturbation 0 c 2 (exampleDiscretePerturbation c)) ∧
      ¬ ∃ (ψ : ℕ+ → (ExamplePlane ≃ₜ ExamplePlane)) (L' ρ' : ℝ),
        0 < L' ∧ 0 < ρ' ∧
        ∀ (n : ℕ+) (x y : ExamplePlane),
          ‖x‖ ≤ ρ' / (n : ℝ) ^ (2 * (0 : ℝ)) → ‖y‖ ≤ ρ' / (n : ℝ) ^ (2 * (0 : ℝ)) →
          ‖ψ n x - ψ n y‖ ≤ L' * (n : ℝ) ^ (2 * (0 : ℝ) * (3 / 2)) * ‖x - y‖ ^ (3 / 2 : ℝ) := by
  refine ⟨hasNonunifStrongPolyDichotomyWith_exampleDiscreteOp,
    isSpectralBandFamily_exampleBandEndpoint, hasNarrowSpectralBands_exampleBandEndpoint,
    polyDichotomySpectrum_lyapunov_exampleDiscreteOp.trans iUnion_log_exampleBandEndpoint.symm,
    by norm_num, by rw [spectralHolderBound_exampleBandEndpoint]; norm_num,
    fun _ hc hc1 ↦ isPolyC11Perturbation_exampleDiscretePerturbation hc hc1, ?_⟩
  rintro ⟨ψ, L', ρ', _, hρ', hhol⟩
  exact PaperLib.Dynamics.not_exists_injective_closedBall_holder_of_one_lt
    (Y := ExamplePlane) (L := L') hρ'
    (by norm_num : (1 : ℝ) < 3 / 2)
    ⟨ψ 1, (ψ 1).injective, fun x y hx hy ↦ by
      simpa using hhol 1 x y (by simpa using hx) (by simpa using hy)⟩

/-- Counterexample to the unconstrained `α₁` range of Theorem 6
(`\label{theo: diff+holder linearization continuous}`, `main.tex:1572-1588`) on Example 2 at
`α₁ = 3 / 2`. -/
theorem counterexample_theorem6_alpha1_gt_one :
    ContinuousOn exampleContGen (Ici 1) ∧
      HasContNonunifStrongPolyDichotomyWith exampleContGen (fun _ ↦ exampleProj) 1 1 1 0 ∧
      IsSpectralBandFamily 2 1 exampleBandEndpoint exampleBandEndpoint ∧
      HasNarrowSpectralBands 2 1 exampleBandEndpoint exampleBandEndpoint ∧
      contPolyDichotomySpectrum
        (contLyapunovNormFamily continuousOn_exampleContGen
          hasContNonunifStrongPolyDichotomyWith_exampleContGen)
        exampleContGen =
        (⋃ i : Fin 2, Icc (Real.log (exampleBandEndpoint i) / Real.log 2)
          (Real.log (exampleBandEndpoint i) / Real.log 2)) ∧
      (0 : ℝ) < 3 / 2 ∧
      (3 / 2 : ℝ) < spectralHolderBound 2 1 (by omega) (by omega)
        exampleBandEndpoint exampleBandEndpoint ∧
      (∀ η : ℝ, 0 < η → η ≤ 1 → IsContPolyC11Perturbation 0 η 2 (exampleContPerturbation η)) ∧
      ¬ ∃ (H G : ℝ → ExamplePlane → ExamplePlane) (R_tilde ζ_tilde : ℝ),
        0 < R_tilde ∧ 0 < ζ_tilde ∧
        (∀ t : ℝ, 1 ≤ t → ∀ x : ExamplePlane, H t (G t x) = x ∧ G t (H t x) = x) ∧
        (∀ t : ℝ, 1 ≤ t → ∀ x y : ExamplePlane,
          ‖x‖ ≤ ζ_tilde / t ^ (3 * (0 : ℝ)) → ‖y‖ ≤ ζ_tilde / t ^ (3 * (0 : ℝ)) →
          ‖H t x - H t y‖ ≤ R_tilde * t ^ ((0 : ℝ) * (1 + 3 * (3 / 2))) *
            ‖x - y‖ ^ (3 / 2 : ℝ)) := by
  refine ⟨continuousOn_exampleContGen, hasContNonunifStrongPolyDichotomyWith_exampleContGen,
    isSpectralBandFamily_exampleBandEndpoint, hasNarrowSpectralBands_exampleBandEndpoint,
    contPolyDichotomySpectrum_lyapunov_exampleContGen.trans iUnion_log_exampleBandEndpoint.symm,
    by norm_num, by rw [spectralHolderBound_exampleBandEndpoint]; norm_num,
    fun _ hη hη1 ↦ isContPolyC11Perturbation_exampleContPerturbation hη hη1, ?_⟩
  rintro ⟨H, G, R_tilde, ζ_tilde, _, hζ, hinv, hhol⟩
  have hinj : Function.Injective (H 1) :=
    Function.LeftInverse.injective fun x ↦ (hinv 1 le_rfl x).2
  exact PaperLib.Dynamics.not_exists_injective_closedBall_holder_of_one_lt
    (Y := ExamplePlane) (L := R_tilde) hζ
    (by norm_num : (1 : ℝ) < 3 / 2)
    ⟨H 1, hinj, fun x y hx hy ↦ by
      simpa using hhol 1 le_rfl x y (by simpa using hx) (by simpa using hy)⟩

end AlphaOneGtOneCounterexamples

end Papers.arxiv_2210_04804
