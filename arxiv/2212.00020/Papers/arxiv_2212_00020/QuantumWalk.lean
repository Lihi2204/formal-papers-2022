module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Wang, "Abstract Model of Continuous-Time
   Quantum Walk Based on Bernoulli Functionals and Perfect State Transfer", arXiv:2212.00020
   (v1), https://arxiv.org/abs/2212.00020. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00020.LaplacianSpectrum
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Continuous-Time Quantum Walk and Time-Average Distribution

This module formalizes the continuous-time quantum walk (CTQW) governed by the discrete
Laplacian `\Delta_L` on the `2^{L+1}`-dimensional Hilbert space `\mathfrak{h}_L`, its unitary
evolution `U_L(t) = \mathrm{e}^{\mathrm{i} t \Delta_L}`, node probability distributions,
`\pi`-periodicity, vacuum-start concentration at `t = \pi / 2`, the time-average probability
distribution `\overline{P}`, its symmetry, boundary double-factorial values, and its infinite-time
Cesàro limit from Subsection 3.2 and Section 4 of Ce Wang's *Abstract Model of Continuous-Time
Quantum Walk Based on Bernoulli Functionals and Perfect State Transfer* (`arXiv:2212.00020v1`).

## Main declarations

- `inner_zVecL_hatWalshVec`, `inner_hatWalshVec_zVecL`: inner products between the canonical
  Walsh basis `\{Z_\sigma\}` and the dual Walsh basis `\{\widehat{Z}^{(L)}_\tau\}`.
- `ctqwUnitary`, `ctqwUnitary_def`, `ctqwUnitary_zero`, `ctqwUnitary_add`,
  `ctqwUnitary_hatWalshVec`, `ctqwUnitary_eq_sum_dirac`: the unitary evolution group
  `U_L(t) = \mathrm{e}^{\mathrm{i} t \Delta_L}` and its spectral Dirac expansion.
- `ctqwState`, `ctqwState_def`, `norm_ctqwState`, `ctqwProb`, `ctqwProb_def`, `ctqwProb_nonneg`,
  `sum_ctqwProb_eq_norm_sq`, `sum_ctqwProb_eq_one`, `continuous_ctqwProb`: the CTQW state
  trajectory `\xi_t = U_L(t)\xi_0` and node probability distribution `P_t(\sigma)`.
- `ctqwUnitary_pi`, `ctqwUnitary_add_pi`, `ctqwState_add_pi`, `ctqwProb_add_pi`: `\pi`-periodicity
  of the CTQW unitary group, state trajectory, and node probabilities.
- `ctqwProb_vacuum`, `ctqwProb_vacuum_half_pi`: explicit probability formula for the vacuum initial
  state `Z_\emptyset` and concentration `P_{\pi/2}(\sigma) = \delta_{\sigma, \mathbb{N}_L}`.
- `timeAvgProb`, `timeAvgProb_def`, `timeAvgProb_nonneg`, `sum_timeAvgProb_eq_one`, `SigmaOne`,
  `SigmaOne_def`, `mem_SigmaOne_iff`, `timeAvgProb_vacuum`: the time-average probability
  distribution `\overline{P}(\sigma) = \frac{1}{\pi}\int_0^\pi P_t(\sigma)\,dt` and its closed
  combinatorial sum over `\Sigma_1`.
- `AreSymmetricNodes`, `areSymmetricNodes_def`, `areSymmetricNodes_iff`, `IsSymmetricNodeFun`,
  `isSymmetricNodeFun_def`, `timeAvgProb_vacuum_symm`, `isSymmetricNodeFun_timeAvgProb_vacuum`:
  complementarity symmetry `\overline{P}(\sigma) = \overline{P}(\mathbb{N}_L \setminus \sigma)`.
- `card_SigmaOne`, `timeAvgProb_vacuum_empty`, `timeAvgProb_vacuum_natPrefix`: Vandermonde count
  `\#(\Sigma_1) = \binom{2L+2}{L+1}` and boundary values
  `\overline{P}(\emptyset) = \overline{P}(\mathbb{N}_L) = (2L+1)!! / (2L+2)!!`.
- `tendsto_cesaro_ctqwProb`: convergence of the symmetric Cesàro time average
  `\frac{1}{2T}\int_{-T}^T P_t(\sigma)\,dt` to `\overline{P}(\sigma)` as `T \to +\infty`.

## Source correspondence

- `arXiv:2212.00020v1`, Subsection 3.2, Proposition 3.6 (`prop-3-6`, `eq-3-9`):
  `inner_zVecL_hatWalshVec`, `inner_hatWalshVec_zVecL`.
- `arXiv:2212.00020v1`, Subsection 3.2, Definition 3.1 (`def-3-1`, `eq-3-10`, `eq-3-11`) and
  Equation `(3.14)` (`unitary-diagonal`): `ctqwUnitary`, `ctqwUnitary_hatWalshVec`,
  `ctqwUnitary_eq_sum_dirac`, `ctqwState`, `norm_ctqwState`, `ctqwProb`, `sum_ctqwProb_eq_one`,
  `continuous_ctqwProb`.
- `arXiv:2212.00020v1`, Subsection 3.2, Theorem 3.7 (`thr-periodicity`, `eq-periodicity`):
  `ctqwUnitary_pi`, `ctqwUnitary_add_pi`, `ctqwState_add_pi`, `ctqwProb_add_pi`.
- `arXiv:2212.00020v1`, Subsection 3.2, Theorem 3.8 (`thr-3-8`, `eq-3-13`):
  `ctqwProb_vacuum`, `ctqwProb_vacuum_half_pi`.
- `arXiv:2212.00020v1`, Subsection 3.2, Equation `(3.15)` (`eq-time-average distribution`) and
  Theorem 3.9 (`thr-3-9`, `eq-3-17`): `timeAvgProb`, `SigmaOne`, `timeAvgProb_vacuum`.
- `arXiv:2212.00020v1`, Subsection 3.2, Theorem 3.10 (`thr-3-10`):
  `AreSymmetricNodes`, `areSymmetricNodes_iff`, `IsSymmetricNodeFun`, `timeAvgProb_vacuum_symm`,
  `isSymmetricNodeFun_timeAvgProb_vacuum`.
- `arXiv:2212.00020v1`, Subsection 3.2, Proposition 3.11 (`prop-3-11`, `eq-3-19`, `eq-3-20`):
  `card_SigmaOne`, `timeAvgProb_vacuum_empty`, `timeAvgProb_vacuum_natPrefix`.
- `arXiv:2212.00020v1`, Section 4, Equation `(4.2)`: `tendsto_cesaro_ctqwProb`.

## Formalization Notes

None in Subsection 3.2 or Section 4.
-/

@[expose] public section

namespace Papers.arxiv_2212_00020

/-! ### Canonical and Dual Walsh Basis Inner Products -/

/-- Inner product between a canonical Walsh basis vector `Z_\sigma` and a dual Walsh basis vector
`\widehat{Z}^{(L)}_\tau` in `\mathfrak{h}_L`. -/
theorem inner_zVecL_hatWalshVec (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    {σ : Gamma} (hσ : σ ∈ GammaL L) (τ : Gamma) :
    inner ℂ (zVecL θ hθ L σ) (hatWalshVec θ hθ L τ) =
      (((Real.sqrt ((2 : ℝ) ^ (L + 1)) : ℝ) : ℂ)⁻¹) * (-1 : ℂ) ^ (σ \ τ).card := by
  rw [hatWalshVec_def, inner_smul_right, inner_sum]
  simp_rw [inner_smul_right]
  congr 1
  rw [Finset.sum_eq_single_of_mem σ hσ]
  · rw [inner_zVecL θ hθ hσ hσ, ite_eq_left rfl, mul_one]
  · intro γ hγ hne
    rw [inner_zVecL θ hθ hσ hγ, ite_eq_right hne.symm, mul_zero]

/-- Inner product between a dual Walsh basis vector `\widehat{Z}^{(L)}_\tau` and a canonical
Walsh basis vector `Z_\sigma` in `\mathfrak{h}_L`. -/
theorem inner_hatWalshVec_zVecL (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    {σ : Gamma} (hσ : σ ∈ GammaL L) (τ : Gamma) :
    inner ℂ (hatWalshVec θ hθ L τ) (zVecL θ hθ L σ) =
      (((Real.sqrt ((2 : ℝ) ^ (L + 1)) : ℝ) : ℂ)⁻¹) * (-1 : ℂ) ^ (σ \ τ).card := by
  rw [← inner_conj_symm, inner_zVecL_hatWalshVec θ hθ L hσ τ, map_mul, map_inv₀,
    Complex.conj_ofReal, map_pow, map_neg, map_one]

/-! ### CTQW Evolution Group, State Trajectory, and Node Probabilities -/

/-- The unitary time-evolution operator `U_L(t) = \mathrm{e}^{\mathrm{i} t \Delta_L}` on
`\mathfrak{h}_L`. -/
noncomputable def ctqwUnitary (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) (t : ℝ) :
    ↥(bernoulliSubspace θ hθ L) →L[ℂ] ↥(bernoulliSubspace θ hθ L) :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • laplacianL θ hθ L)

theorem ctqwUnitary_def (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) (t : ℝ) :
    ctqwUnitary θ hθ L t = NormedSpace.exp ((Complex.I * (t : ℂ)) • laplacianL θ hθ L) := rfl

/-- At `t = 0`, the CTQW evolution operator is the identity operator on `\mathfrak{h}_L`. -/
@[simp]
theorem ctqwUnitary_zero (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) :
    ctqwUnitary θ hθ L 0 = 1 := by
  simp [ctqwUnitary_def]

/-- Group law `U_L(s + t) = U_L(s) U_L(t)` for the CTQW time-evolution operators. -/
theorem ctqwUnitary_add (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) (s t : ℝ) :
    ctqwUnitary θ hθ L (s + t) = ctqwUnitary θ hθ L s * ctqwUnitary θ hθ L t := by
  rw [ctqwUnitary_def, ctqwUnitary_def, ctqwUnitary_def]
  have hmul : Complex.I * ((s + t : ℝ) : ℂ) =
      Complex.I * (s : ℂ) + Complex.I * (t : ℂ) := by
    push_cast
    ring
  rw [hmul, NormedSpace.exp_add_smul]

/-- Eigenvalue action of `U_L(t)` on `\widehat{Z}^{(L)}_\sigma`:
`U_L(t)\widehat{Z}^{(L)}_\sigma =`
`\mathrm{e}^{2\mathrm{i}(L+1-\#(\sigma))t}\widehat{Z}^{(L)}_\sigma`. -/
theorem ctqwUnitary_hatWalshVec (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) (t : ℝ)
    {σ : Gamma} (hσ : σ ∈ GammaL L) :
    ctqwUnitary θ hθ L t (hatWalshVec θ hθ L σ) =
      Complex.exp (2 * Complex.I * ((L + 1 - σ.card : ℕ) : ℂ) * (t : ℂ)) •
        hatWalshVec θ hθ L σ := by
  have heig :
      ((Complex.I * (t : ℂ)) • laplacianL θ hθ L) (hatWalshVec θ hθ L σ) =
        (2 * Complex.I * ((L + 1 - σ.card : ℕ) : ℂ) * (t : ℂ)) •
          hatWalshVec θ hθ L σ := by
    rw [smul_apply, laplacianL_hatWalshVec θ hθ L hσ, smul_smul]
    congr 1
    push_cast
    ring
  rw [ctqwUnitary_def, ContinuousLinearMap.exp_apply_of_apply_eq_smul _ heig,
    Complex.exp_eq_exp_ℂ]

private lemma sum_inner_hatWalshVec (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (ξ : ↥(bernoulliSubspace θ hθ L)) :
    (∑ σ : GammaL L, inner ℂ (hatWalshVec θ hθ L σ.1) ξ • hatWalshVec θ hθ L σ.1) = ξ := by
  have h := (hatWalshBasis θ hθ L).sum_repr ξ
  simp only [hatWalshBasis_apply] at h
  have hcoeff : ∀ σ : GammaL L,
      ((hatWalshBasis θ hθ L).repr ξ).ofLp σ = inner ℂ (hatWalshVec θ hθ L σ.1) ξ := by
    intro σ
    rw [← hatWalshBasis_apply θ hθ L σ, ← (hatWalshBasis θ hθ L).repr_apply_apply ξ σ]
  simp_rw [hcoeff] at h
  exact h

private lemma one_eq_sum_dirac_hatWalsh (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) :
    (1 : ↥(bernoulliSubspace θ hθ L) →L[ℂ] ↥(bernoulliSubspace θ hθ L)) =
      ∑ σ : GammaL L,
        (innerSL ℂ (hatWalshVec θ hθ L σ.1)).smulRight (hatWalshVec θ hθ L σ.1) := by
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  conv_lhs => rw [one_apply_eq_self, ← sum_inner_hatWalshVec θ hθ L ξ]
  rw [sum_apply]
  rfl

private lemma dirac_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v w x : E) :
    ((innerSL ℂ v).smulRight w) x = inner ℂ v x • w :=
  rfl

/-- Diagonal Dirac representation of `U_L(t)`:
`\mathrm{e}^{\mathrm{i} t \Delta_L} = \sum_{\gamma \in \Gamma_L}`
`\mathrm{e}^{2\mathrm{i}(L+1-\#(\gamma))t}`
`|\widehat{Z}^{(L)}_\gamma\rangle\langle\widehat{Z}^{(L)}_\gamma|`. -/
theorem ctqwUnitary_eq_sum_dirac (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) (t : ℝ) :
    ctqwUnitary θ hθ L t =
      ∑ γ : GammaL L,
        Complex.exp (2 * Complex.I * ((L + 1 - γ.1.card : ℕ) : ℂ) * (t : ℂ)) •
          ((innerSL ℂ (hatWalshVec θ hθ L γ.1)).smulRight (hatWalshVec θ hθ L γ.1)) := by
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  conv_lhs => rw [← sum_inner_hatWalshVec θ hθ L ξ]
  simp only [map_sum, map_smul, sum_apply, smul_apply, dirac_apply]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [ctqwUnitary_hatWalshVec θ hθ L t γ.2, smul_smul, smul_smul, mul_comm]

/-- The CTQW state trajectory `\xi_t = \mathrm{e}^{\mathrm{i} t \Delta_L} \xi_0` in
`\mathfrak{h}_L`. -/
noncomputable def ctqwState (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (ξ₀ : ↥(bernoulliSubspace θ hθ L)) (t : ℝ) : ↥(bernoulliSubspace θ hθ L) :=
  ctqwUnitary θ hθ L t ξ₀

theorem ctqwState_def (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (ξ₀ : ↥(bernoulliSubspace θ hθ L)) (t : ℝ) :
    ctqwState θ hθ L ξ₀ t = ctqwUnitary θ hθ L t ξ₀ := rfl

private lemma norm_exp_two_I_nat_mul (k : ℕ) (t : ℝ) :
    ‖Complex.exp (2 * Complex.I * (k : ℂ) * (t : ℂ))‖ = 1 := by
  have hexp :
      2 * Complex.I * (k : ℂ) * (t : ℂ) = (((2 * (k : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I]

/-- The CTQW evolution preserves the Hilbert space norm: `\|\xi_t\| = \|\xi_0\|`. -/
theorem norm_ctqwState (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (ξ₀ : ↥(bernoulliSubspace θ hθ L)) (t : ℝ) :
    ‖ctqwState θ hθ L ξ₀ t‖ = ‖ξ₀‖ := by
  have hsq : ‖ctqwState θ hθ L ξ₀ t‖ ^ 2 = ‖ξ₀‖ ^ 2 := by
    have hstate :
        ctqwState θ hθ L ξ₀ t =
          ∑ γ : GammaL L,
            (Complex.exp (2 * Complex.I * ((L + 1 - γ.1.card : ℕ) : ℂ) * (t : ℂ)) *
              inner ℂ (hatWalshVec θ hθ L γ.1) ξ₀) • hatWalshVec θ hθ L γ.1 := by
      rw [ctqwState_def, ctqwUnitary_eq_sum_dirac, sum_apply]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [smul_apply, dirac_apply, smul_smul]
    have hnorm_sum :
        ∀ c : GammaL L → ℂ,
          ‖∑ γ : GammaL L, c γ • hatWalshVec θ hθ L γ.1‖ ^ 2 =
            ∑ γ : GammaL L, ‖c γ‖ ^ 2 := by
      intro c
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right]
      have hdiag :
          (∑ x : GammaL L, ∑ y : GammaL L,
            starRingEnd ℂ (c x) *
              (c y * inner ℂ (hatWalshVec θ hθ L x.1) (hatWalshVec θ hθ L y.1))) =
            ∑ x : GammaL L, starRingEnd ℂ (c x) * c x := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
        · rw [inner_hatWalshVec θ hθ L x.2 x.2, ite_eq_left rfl, mul_one]
        · intro y _ hyx
          have hne : (x : Gamma) ≠ (y : Gamma) := fun h ↦ hyx (Subtype.ext h.symm)
          rw [inner_hatWalshVec θ hθ L x.2 y.2, ite_eq_right hne, mul_zero, mul_zero]
      rw [hdiag, map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Complex.conj_mul', RCLike.re_to_complex, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hstate, hnorm_sum]
    have hparseval := (hatWalshBasis θ hθ L).sum_sq_norm_inner_right ξ₀
    simp only [hatWalshBasis_apply] at hparseval
    rw [← hparseval]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [norm_mul, norm_exp_two_I_nat_mul, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The probability `P_t(\sigma) = |\langle Z_\sigma, \xi_t\rangle|^2` of finding the walker at
node `\sigma` at time `t`. -/
noncomputable def ctqwProb (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (ξ₀ : ↥(bernoulliSubspace θ hθ L)) (t : ℝ) (σ : Gamma) : ℝ :=
  ‖inner ℂ (zVecL θ hθ L σ) (ctqwState θ hθ L ξ₀ t)‖ ^ 2

theorem ctqwProb_def (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (ξ₀ : ↥(bernoulliSubspace θ hθ L)) (t : ℝ) (σ : Gamma) :
    ctqwProb θ hθ L ξ₀ t σ = ‖inner ℂ (zVecL θ hθ L σ) (ctqwState θ hθ L ξ₀ t)‖ ^ 2 := rfl

/-- Every node probability `P_t(\sigma)` is nonnegative. -/
theorem ctqwProb_nonneg (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (ξ₀ : ↥(bernoulliSubspace θ hθ L)) (t : ℝ) (σ : Gamma) :
    0 ≤ ctqwProb θ hθ L ξ₀ t σ :=
  sq_nonneg _

/-- The total probability across `\Gamma_L` at any time `t` equals `\|\xi_0\|^2`. -/
theorem sum_ctqwProb_eq_norm_sq (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (ξ₀ : ↥(bernoulliSubspace θ hθ L)) (t : ℝ) :
    ∑ σ ∈ GammaL L, ctqwProb θ hθ L ξ₀ t σ = ‖ξ₀‖ ^ 2 := by
  have hparseval := (canonicalBasisL θ hθ L).sum_sq_norm_inner_right (ctqwState θ hθ L ξ₀ t)
  simp only [canonicalBasisL_apply] at hparseval
  rw [← Finset.sum_coe_sort (GammaL L) (fun σ ↦ ctqwProb θ hθ L ξ₀ t σ)]
  simp_rw [ctqwProb_def]
  rw [hparseval, norm_ctqwState]

/-- For a unit initial state `\|\xi_0\| = 1`, the node probabilities `P_t(\sigma)` sum to `1` over
`\Gamma_L`. -/
theorem sum_ctqwProb_eq_one (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    {ξ₀ : ↥(bernoulliSubspace θ hθ L)} (hξ₀ : ‖ξ₀‖ = 1) (t : ℝ) :
    ∑ σ ∈ GammaL L, ctqwProb θ hθ L ξ₀ t σ = 1 := by
  rw [sum_ctqwProb_eq_norm_sq, hξ₀, one_pow]

/-- For each node `\sigma`, the probability trajectory `t \mapsto P_t(\sigma)` is continuous on
`\mathbb{R}`. -/
theorem continuous_ctqwProb (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (ξ₀ : ↥(bernoulliSubspace θ hθ L)) (σ : Gamma) :
    Continuous (fun t : ℝ ↦ ctqwProb θ hθ L ξ₀ t σ) := by
  have hstate :
      (fun t : ℝ ↦ ctqwState θ hθ L ξ₀ t) =
        fun t : ℝ ↦ ∑ γ : GammaL L,
          (Complex.exp (2 * Complex.I * ((L + 1 - γ.1.card : ℕ) : ℂ) * (t : ℂ)) *
            inner ℂ (hatWalshVec θ hθ L γ.1) ξ₀) • hatWalshVec θ hθ L γ.1 := by
    ext1 t
    rw [ctqwState_def, ctqwUnitary_eq_sum_dirac, sum_apply]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [smul_apply, dirac_apply, smul_smul]
  simp_rw [ctqwProb_def, hstate]
  fun_prop

/-! ### `\pi`-Periodicity of the CTQW -/

/-- At `t = \pi`, the CTQW evolution operator returns to the identity:
`\mathrm{e}^{\mathrm{i}\pi \Delta_L} = I`. -/
@[simp]
theorem ctqwUnitary_pi (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) :
    ctqwUnitary θ hθ L Real.pi = 1 := by
  rw [ctqwUnitary_eq_sum_dirac, one_eq_sum_dirac_hatWalsh]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hexp :
      2 * Complex.I * ((L + 1 - γ.1.card : ℕ) : ℂ) * (Real.pi : ℂ) =
        ((L + 1 - γ.1.card : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    ring
  rw [hexp, Complex.exp_nat_mul_two_pi_mul_I, one_smul]

/-- The CTQW unitary group is `\pi`-periodic: `U_L(t + \pi) = U_L(t)`. -/
@[simp]
theorem ctqwUnitary_add_pi (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) (t : ℝ) :
    ctqwUnitary θ hθ L (t + Real.pi) = ctqwUnitary θ hθ L t := by
  rw [ctqwUnitary_add, ctqwUnitary_pi, mul_one]

/-- Every CTQW trajectory is `\pi`-periodic: `\xi_{t + \pi} = \xi_t`. -/
@[simp]
theorem ctqwState_add_pi (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (ξ₀ : ↥(bernoulliSubspace θ hθ L)) (t : ℝ) :
    ctqwState θ hθ L ξ₀ (t + Real.pi) = ctqwState θ hθ L ξ₀ t := by
  rw [ctqwState_def, ctqwUnitary_add_pi, ← ctqwState_def]

/-- Every node probability function is `\pi`-periodic: `P_{t + \pi}(\sigma) = P_t(\sigma)`. -/
@[simp]
theorem ctqwProb_add_pi (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (ξ₀ : ↥(bernoulliSubspace θ hθ L)) (t : ℝ) (σ : Gamma) :
    ctqwProb θ hθ L ξ₀ (t + Real.pi) σ = ctqwProb θ hθ L ξ₀ t σ := by
  rw [ctqwProb_def, ctqwState_add_pi, ← ctqwProb_def]

/-! ### Vacuum-Start Probability Distribution and `t = \pi / 2` Concentration -/

/-- Explicit probability formula for the CTQW starting from the vacuum basis state `Z_\emptyset`:
`P_t(\sigma) = \frac{1}{4^{L+1}}`
`\left|\sum_{\gamma \in \Gamma_L} (-1)^{\#(\sigma \setminus \gamma)}`
`\mathrm{e}^{2\mathrm{i}(L+1-\#(\gamma))t}\right|^2`. -/
theorem ctqwProb_vacuum (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) (t : ℝ)
    {σ : Gamma} (hσ : σ ∈ GammaL L) :
    ctqwProb θ hθ L (zVecL θ hθ L ∅) t σ =
      (1 / (4 : ℝ) ^ (L + 1)) *
        ‖∑ γ ∈ GammaL L,
          ((-1 : ℂ) ^ (σ \ γ).card) *
            Complex.exp (2 * Complex.I * ((L + 1 - γ.card : ℕ) : ℂ) * (t : ℂ))‖ ^ 2 := by
  set r : ℂ := ((Real.sqrt ((2 : ℝ) ^ (L + 1)) : ℝ) : ℂ)
  have hinn :
      inner ℂ (zVecL θ hθ L σ) (ctqwState θ hθ L (zVecL θ hθ L ∅) t) =
        (r⁻¹ * r⁻¹) *
          ∑ γ ∈ GammaL L,
            ((-1 : ℂ) ^ (σ \ γ).card) *
              Complex.exp (2 * Complex.I * ((L + 1 - γ.card : ℕ) : ℂ) * (t : ℂ)) := by
    rw [ctqwState_def, ctqwUnitary_eq_sum_dirac, sum_apply, inner_sum]
    simp_rw [smul_apply, dirac_apply, inner_smul_right]
    rw [← Finset.sum_coe_sort (GammaL L), Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [inner_hatWalshVec_zVecL θ hθ L (empty_mem_GammaL L) γ.1,
      inner_zVecL_hatWalshVec θ hθ L hσ γ.1]
    simp only [Finset.empty_sdiff, Finset.card_empty, pow_zero, mul_one]
    ring
  have hnorm_pref : ‖r⁻¹ * r⁻¹‖ ^ 2 = 1 / (4 : ℝ) ^ (L + 1) := by
    have hr_norm : ‖r‖ = Real.sqrt ((2 : ℝ) ^ (L + 1)) := by
      simp [r, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [norm_mul, norm_inv, hr_norm, mul_pow, inv_pow, Real.sq_sqrt (by positivity),
      ← mul_inv, ← mul_pow]
    norm_num
  rw [ctqwProb_def, hinn, norm_mul, mul_pow, hnorm_pref]

/-- At `t = \pi / 2`, the vacuum-start CTQW concentrates completely on the full prefix node
`\mathbb{N}_L`: `P_{\pi/2}(\sigma) = 1` for `\sigma = \mathbb{N}_L` and `0` for
`\sigma \in \Gamma_L \setminus \{\mathbb{N}_L\}`. -/
theorem ctqwProb_vacuum_half_pi (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    {σ : Gamma} (hσ : σ ∈ GammaL L) :
    ctqwProb θ hθ L (zVecL θ hθ L ∅) (Real.pi / 2) σ = if σ = natPrefix L then 1 else 0 := by
  have htop :
      ctqwProb θ hθ L (zVecL θ hθ L ∅) (Real.pi / 2) (natPrefix L) = 1 := by
    rw [ctqwProb_vacuum θ hθ L (Real.pi / 2) (natPrefix_mem_GammaL L)]
    have hsum :
        (∑ γ ∈ GammaL L,
          ((-1 : ℂ) ^ (natPrefix L \ γ).card) *
            Complex.exp
              (2 * Complex.I * ((L + 1 - γ.card : ℕ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ))) =
          ((2 ^ (L + 1) : ℕ) : ℂ) := by
      have hterm : ∀ γ ∈ GammaL L,
          ((-1 : ℂ) ^ (natPrefix L \ γ).card) *
            Complex.exp
              (2 * Complex.I * ((L + 1 - γ.card : ℕ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) = 1 := by
        intro γ hγ
        have hsub : γ ⊆ natPrefix L := (mem_GammaL_iff L γ).mp hγ
        have hcard : (natPrefix L \ γ).card = L + 1 - γ.card := by
          rw [Finset.card_sdiff_of_subset hsub, card_natPrefix]
        have hexp :
            2 * Complex.I * ((L + 1 - γ.card : ℕ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) =
              ((L + 1 - γ.card : ℕ) : ℂ) * (Real.pi * Complex.I) := by
          push_cast
          ring
        rw [hcard, hexp, Complex.exp_nat_mul, Complex.exp_pi_mul_I, ← mul_pow]
        norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_GammaL, nsmul_eq_mul, mul_one]
    rw [hsum]
    have hnorm : ‖((2 ^ (L + 1) : ℕ) : ℂ)‖ ^ 2 = (4 : ℝ) ^ (L + 1) := by
      have hcast : (((2 ^ (L + 1) : ℕ) : ℝ) : ℂ) = ((2 ^ (L + 1) : ℕ) : ℂ) := rfl
      rw [← hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      push_cast
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hnorm, one_div_mul_cancel (by positivity)]
  by_cases h : σ = natPrefix L
  · subst h
    rw [ite_eq_left rfl, htop]
  · rw [ite_eq_right h]
    have hnorm0 : ‖zVecL θ hθ L ∅‖ = 1 := by
      have h1 := (canonicalBasisL θ hθ L).orthonormal.norm_eq_one ⟨∅, empty_mem_GammaL L⟩
      simpa only [canonicalBasisL_apply] using h1
    have htot := sum_ctqwProb_eq_one θ hθ L hnorm0 (Real.pi / 2)
    rw [← Finset.add_sum_erase (GammaL L) _ (natPrefix_mem_GammaL L), htop,
      add_eq_left] at htot
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun τ _ ↦
      ctqwProb_nonneg θ hθ L (zVecL θ hθ L ∅) (Real.pi / 2) τ).mp htot
    exact hzero σ (Finset.mem_erase.mpr ⟨h, hσ⟩)

/-! ### Time-Average Probability Distribution and Combinatorial Formula -/

/-- The time-average probability distribution
`\overline{P}(\sigma) = \frac{1}{\pi}\int_0^\pi P_t(\sigma)\,dt` of the CTQW. -/
noncomputable def timeAvgProb (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (ξ₀ : ↥(bernoulliSubspace θ hθ L)) (σ : Gamma) : ℝ :=
  (Real.pi)⁻¹ * ∫ t in (0 : ℝ)..Real.pi, ctqwProb θ hθ L ξ₀ t σ

theorem timeAvgProb_def (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (ξ₀ : ↥(bernoulliSubspace θ hθ L)) (σ : Gamma) :
    timeAvgProb θ hθ L ξ₀ σ =
      (Real.pi)⁻¹ * ∫ t in (0 : ℝ)..Real.pi, ctqwProb θ hθ L ξ₀ t σ := rfl

/-- Every time-average node probability `\overline{P}(\sigma)` is nonnegative. -/
theorem timeAvgProb_nonneg (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (ξ₀ : ↥(bernoulliSubspace θ hθ L)) (σ : Gamma) :
    0 ≤ timeAvgProb θ hθ L ξ₀ σ := by
  rw [timeAvgProb_def]
  refine mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) ?_
  exact intervalIntegral.integral_nonneg Real.pi_pos.le fun t _ ↦
    ctqwProb_nonneg θ hθ L ξ₀ t σ

/-- For a unit initial state `\|\xi_0\| = 1`, the time-average probabilities `\overline{P}(\sigma)`
sum to `1` over `\Gamma_L`. -/
theorem sum_timeAvgProb_eq_one (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    {ξ₀ : ↥(bernoulliSubspace θ hθ L)} (hξ₀ : ‖ξ₀‖ = 1) :
    ∑ σ ∈ GammaL L, timeAvgProb θ hθ L ξ₀ σ = 1 := by
  simp_rw [timeAvgProb_def, ← Finset.mul_sum]
  rw [← intervalIntegral.integral_finsetSum fun σ _ ↦
    (continuous_ctqwProb θ hθ L ξ₀ σ).intervalIntegrable 0 Real.pi]
  simp_rw [sum_ctqwProb_eq_one θ hθ L hξ₀]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
    inv_mul_cancel₀ Real.pi_ne_zero]

/-- The equal-cardinality pair set
`\Sigma_1 = \{(\gamma_1, \gamma_2) \in \Gamma_L \times \Gamma_L \mid`
`\#(\gamma_1) = \#(\gamma_2)\}`. -/
def SigmaOne (L : ℕ) : Finset (Gamma × Gamma) :=
  (GammaL L ×ˢ GammaL L).filter (fun p ↦ p.1.card = p.2.card)

theorem SigmaOne_def (L : ℕ) :
    SigmaOne L = (GammaL L ×ˢ GammaL L).filter (fun p ↦ p.1.card = p.2.card) := rfl

@[simp]
theorem mem_SigmaOne_iff (L : ℕ) (p : Gamma × Gamma) :
    p ∈ SigmaOne L ↔ p.1 ∈ GammaL L ∧ p.2 ∈ GammaL L ∧ p.1.card = p.2.card := by
  simp [SigmaOne, and_assoc]

private lemma intervalIntegral_cexp_two_I_int_mul (m : ℤ) :
    (∫ t in (0 : ℝ)..Real.pi, Complex.exp (2 * Complex.I * (m : ℂ) * (t : ℂ))) =
      if m = 0 then (Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [ite_eq_right hm]
    set a : ℂ := 2 * Complex.I * (m : ℂ)
    have ha : a ≠ 0 := by
      have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
      exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hmC
    have hderiv : ∀ t : ℝ,
        HasDerivAt (fun x : ℝ ↦ Complex.exp (a * (x : ℂ)) / a)
          (Complex.exp (a * (t : ℂ))) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ ↦ a * (x : ℂ)) (a * 1) t :=
        ((hasDerivAt_id t).ofReal_comp).const_mul a
      have h2 := h1.cexp.div_const a
      simpa [mul_div_cancel_right₀ _ ha] using h2
    have hcont : Continuous (fun x : ℝ ↦ Complex.exp (a * (x : ℂ))) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hcont.intervalIntegrable 0 Real.pi)]
    have hexp_pi : Complex.exp (a * (Real.pi : ℂ)) = 1 := by
      have harg : a * (Real.pi : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [a]
        ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hexp_pi]

/-- Explicit closed-form formula for the vacuum-start time-average probability distribution:
`\overline{P}(\sigma) = \frac{1}{4^{L+1}}`
`\sum_{(\gamma_1, \gamma_2) \in \Sigma_1}`
`(-1)^{\#(\sigma \setminus \gamma_1) + \#(\sigma \setminus \gamma_2)}`. -/
theorem timeAvgProb_vacuum (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    {σ : Gamma} (hσ : σ ∈ GammaL L) :
    timeAvgProb θ hθ L (zVecL θ hθ L ∅) σ =
      (1 / (4 : ℝ) ^ (L + 1)) *
        ∑ p ∈ SigmaOne L, (-1 : ℝ) ^ ((σ \ p.1).card + (σ \ p.2).card) := by
  let term : (Gamma × Gamma) → ℝ → ℂ := fun p t ↦
    ((-1 : ℂ) ^ ((σ \ p.1).card + (σ \ p.2).card)) *
      Complex.exp (2 * Complex.I * (((p.1.card : ℤ) - (p.2.card : ℤ) : ℤ) : ℂ) * (t : ℂ))
  have hnorm_sq : ∀ t : ℝ,
      ((‖∑ γ ∈ GammaL L,
          ((-1 : ℂ) ^ (σ \ γ).card) *
            Complex.exp (2 * Complex.I * ((L + 1 - γ.card : ℕ) : ℂ) * (t : ℂ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ GammaL L ×ˢ GammaL L, term p t := by
    intro t
    set S : ℂ := ∑ γ ∈ GammaL L,
      ((-1 : ℂ) ^ (σ \ γ).card) *
        Complex.exp (2 * Complex.I * ((L + 1 - γ.card : ℕ) : ℂ) * (t : ℂ))
    have hsq : ((‖S‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ S * S := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    rw [hsq]
    have hconj :
        starRingEnd ℂ S =
          ∑ γ₁ ∈ GammaL L,
            ((-1 : ℂ) ^ (σ \ γ₁).card) *
              Complex.exp (-2 * Complex.I * ((L + 1 - γ₁.card : ℕ) : ℂ) * (t : ℂ)) := by
      simp only [S, map_sum, map_mul, map_pow, map_neg, map_one, ← Complex.exp_conj]
      refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
      congr 2
      simp only [map_ofNat, Complex.conj_I, map_natCast, Complex.conj_ofReal]
      ring
    rw [hconj, Finset.sum_mul]
    dsimp only [S]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have h1 : p.1.card ≤ L + 1 := by
      rw [← card_natPrefix L]
      exact Finset.card_le_card ((mem_GammaL_iff L p.1).mp hp1)
    have h2 : p.2.card ≤ L + 1 := by
      rw [← card_natPrefix L]
      exact Finset.card_le_card ((mem_GammaL_iff L p.2).mp hp2)
    have hexp_mul :
        Complex.exp (-2 * Complex.I * ((L + 1 - p.1.card : ℕ) : ℂ) * (t : ℂ)) *
          Complex.exp (2 * Complex.I * ((L + 1 - p.2.card : ℕ) : ℂ) * (t : ℂ)) =
          Complex.exp (2 * Complex.I * (((p.1.card : ℤ) - (p.2.card : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      rw [Nat.cast_sub h1, Nat.cast_sub h2]
      push_cast
      ring
    calc
      (((-1 : ℂ) ^ (σ \ p.1).card) *
          Complex.exp (-2 * Complex.I * ((L + 1 - p.1.card : ℕ) : ℂ) * (t : ℂ))) *
        (((-1 : ℂ) ^ (σ \ p.2).card) *
          Complex.exp (2 * Complex.I * ((L + 1 - p.2.card : ℕ) : ℂ) * (t : ℂ)))
        = ((-1 : ℂ) ^ (σ \ p.1).card * (-1 : ℂ) ^ (σ \ p.2).card) *
            (Complex.exp (-2 * Complex.I * ((L + 1 - p.1.card : ℕ) : ℂ) * (t : ℂ)) *
              Complex.exp (2 * Complex.I * ((L + 1 - p.2.card : ℕ) : ℂ) * (t : ℂ))) := by ring
      _ = term p t := by
          rw [← pow_add, hexp_mul]
  have hintC :
      (∫ t in (0 : ℝ)..Real.pi, ∑ p ∈ GammaL L ×ˢ GammaL L, term p t) =
        (Real.pi : ℂ) * ∑ p ∈ SigmaOne L, (-1 : ℂ) ^ ((σ \ p.1).card + (σ \ p.2).card) := by
    have hint_term : ∀ p ∈ GammaL L ×ˢ GammaL L,
        IntervalIntegrable (term p) MeasureTheory.volume 0 Real.pi := by
      intro p _
      have hc : Continuous (term p) := by
        simp only [term]
        fun_prop
      exact hc.intervalIntegrable 0 Real.pi
    rw [intervalIntegral.integral_finsetSum hint_term]
    have hsplit :
        (∑ p ∈ GammaL L ×ˢ GammaL L, ∫ t in (0 : ℝ)..Real.pi, term p t) =
          ∑ p ∈ GammaL L ×ˢ GammaL L,
            if p.1.card = p.2.card then
              (Real.pi : ℂ) * (-1 : ℂ) ^ ((σ \ p.1).card + (σ \ p.2).card)
            else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [term, intervalIntegral.integral_const_mul, intervalIntegral_cexp_two_I_int_mul]
      split_ifs with hsub heq heq
      · rw [mul_comm]
      · exact False.elim (heq (Int.ofNat.inj (sub_eq_zero.mp hsub)))
      · exact False.elim (hsub (sub_eq_zero.mpr (congrArg Int.ofNat heq)))
      · rw [mul_zero]
    rw [hsplit, ← Finset.sum_filter, ← SigmaOne_def, Finset.mul_sum]
  have hintR :
      (∫ t in (0 : ℝ)..Real.pi,
        ‖∑ γ ∈ GammaL L,
          ((-1 : ℂ) ^ (σ \ γ).card) *
            Complex.exp (2 * Complex.I * ((L + 1 - γ.card : ℕ) : ℂ) * (t : ℂ))‖ ^ 2) =
        Real.pi * ∑ p ∈ SigmaOne L, (-1 : ℝ) ^ ((σ \ p.1).card + (σ \ p.2).card) := by
    have hint_sum :
        IntervalIntegrable (fun t : ℝ ↦ ∑ p ∈ GammaL L ×ˢ GammaL L, term p t)
          MeasureTheory.volume 0 Real.pi := by
      have hc : Continuous (fun t : ℝ ↦ ∑ p ∈ GammaL L ×ˢ GammaL L, term p t) := by
        simp only [term]
        fun_prop
      exact hc.intervalIntegrable 0 Real.pi
    have hre :
        (fun t : ℝ ↦
          ‖∑ γ ∈ GammaL L,
            ((-1 : ℂ) ^ (σ \ γ).card) *
              Complex.exp (2 * Complex.I * ((L + 1 - γ.card : ℕ) : ℂ) * (t : ℂ))‖ ^ 2) =
          fun t : ℝ ↦ RCLike.re (∑ p ∈ GammaL L ×ˢ GammaL L, term p t) := by
      ext1 t
      rw [← hnorm_sq t]
      exact (Complex.ofReal_re _).symm
    rw [hre, intervalIntegral.intervalIntegral_re hint_sum, hintC]
    rw [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [timeAvgProb_def]
  simp_rw [ctqwProb_vacuum θ hθ L _ hσ]
  rw [intervalIntegral.integral_const_mul, hintR]
  have hpi : (Real.pi)⁻¹ * ((1 / (4 : ℝ) ^ (L + 1)) * (Real.pi *
      ∑ p ∈ SigmaOne L, (-1 : ℝ) ^ ((σ \ p.1).card + (σ \ p.2).card))) =
      (1 / (4 : ℝ) ^ (L + 1)) *
        ∑ p ∈ SigmaOne L, (-1 : ℝ) ^ ((σ \ p.1).card + (σ \ p.2).card) := by
    field_simp [Real.pi_ne_zero]
  exact hpi

/-! ### Complementarity Symmetry of `\overline{P}` -/

/-- Two nodes `\sigma, \tau \in \Gamma_L` are symmetric with respect to `\mathbb{N}_L` when they
are disjoint and their union is `\mathbb{N}_L`. -/
def AreSymmetricNodes (L : ℕ) (σ τ : Gamma) : Prop :=
  Disjoint σ τ ∧ σ ∪ τ = natPrefix L

theorem areSymmetricNodes_def (L : ℕ) (σ τ : Gamma) :
    AreSymmetricNodes L σ τ ↔ Disjoint σ τ ∧ σ ∪ τ = natPrefix L := Iff.rfl

/-- For `\sigma \in \Gamma_L`, `\tau` is symmetric to `\sigma` if and only if
`\tau = \mathbb{N}_L \setminus \sigma`. -/
theorem areSymmetricNodes_iff {L : ℕ} {σ : Gamma} (hσ : σ ∈ GammaL L) (τ : Gamma) :
    AreSymmetricNodes L σ τ ↔ τ = natPrefix L \ σ := by
  rw [areSymmetricNodes_def]
  have hsub : σ ⊆ natPrefix L := (mem_GammaL_iff L σ).mp hσ
  constructor
  · rintro ⟨hdisj, hunion⟩
    rw [← hunion, Finset.union_sdiff_cancel_left hdisj]
  · rintro rfl
    exact ⟨disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub⟩

/-- A real-valued node function `Q` on `\Gamma_L` is symmetric if
`Q(\sigma) = Q(\mathbb{N}_L \setminus \sigma)` for all `\sigma \in \Gamma_L`. -/
def IsSymmetricNodeFun (L : ℕ) (Q : Gamma → ℝ) : Prop :=
  ∀ σ ∈ GammaL L, Q σ = Q (natPrefix L \ σ)

theorem isSymmetricNodeFun_def (L : ℕ) (Q : Gamma → ℝ) :
    IsSymmetricNodeFun L Q ↔ ∀ σ ∈ GammaL L, Q σ = Q (natPrefix L \ σ) := Iff.rfl

private lemma card_natPrefix_sdiff_sdiff {L : ℕ} {σ γ : Gamma}
    (hσ : σ ∈ GammaL L) (hγ : γ ∈ GammaL L) :
    ((natPrefix L \ σ) \ γ).card = L + 1 - ((σ \ γ).card + γ.card) := by
  have hunion_sub : σ ∪ γ ⊆ natPrefix L :=
    Finset.union_subset ((mem_GammaL_iff L σ).mp hσ) ((mem_GammaL_iff L γ).mp hγ)
  have hunion_eq : σ ∪ γ = (σ \ γ) ∪ γ := Finset.sdiff_union_self_eq_union.symm
  have hunion_card : (σ ∪ γ).card = (σ \ γ).card + γ.card := by
    rw [hunion_eq, Finset.card_union_of_disjoint disjoint_sdiff_self_left]
  have hsdiff : (natPrefix L \ σ) \ γ = natPrefix L \ (σ ∪ γ) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [hsdiff, Finset.card_sdiff_of_subset hunion_sub, card_natPrefix, hunion_card]

/-- Complementarity symmetry of the vacuum-start time-average distribution:
`\overline{P}(\sigma) = \overline{P}(\mathbb{N}_L \setminus \sigma)` for `\sigma \in \Gamma_L`. -/
theorem timeAvgProb_vacuum_symm (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    {σ : Gamma} (hσ : σ ∈ GammaL L) :
    timeAvgProb θ hθ L (zVecL θ hθ L ∅) σ =
      timeAvgProb θ hθ L (zVecL θ hθ L ∅) (natPrefix L \ σ) := by
  have hσc : natPrefix L \ σ ∈ GammaL L := sdiff_mem_GammaL (natPrefix_mem_GammaL L)
  rw [timeAvgProb_vacuum θ hθ L hσ, timeAvgProb_vacuum θ hθ L hσc]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rcases (mem_SigmaOne_iff L p).mp hp with ⟨hp1, hp2, hcard⟩
  have hb1 := card_natPrefix_sdiff_sdiff hσ hp1
  have hb2 := card_natPrefix_sdiff_sdiff hσ hp2
  have hle1 : (σ \ p.1).card + p.1.card ≤ L + 1 := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
      Finset.sdiff_union_self_eq_union, ← card_natPrefix L]
    exact Finset.card_le_card
      (Finset.union_subset ((mem_GammaL_iff L σ).mp hσ) ((mem_GammaL_iff L p.1).mp hp1))
  have hle2 : (σ \ p.2).card + p.2.card ≤ L + 1 := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
      Finset.sdiff_union_self_eq_union, ← card_natPrefix L]
    exact Finset.card_le_card
      (Finset.union_subset ((mem_GammaL_iff L σ).mp hσ) ((mem_GammaL_iff L p.2).mp hp2))
  have hsum_even :
      ((natPrefix L \ σ) \ p.1).card + ((natPrefix L \ σ) \ p.2).card +
        ((σ \ p.1).card + (σ \ p.2).card) = 2 * (L + 1 - p.1.card) := by
    omega
  symm
  calc
    (-1 : ℝ) ^ (((natPrefix L \ σ) \ p.1).card + ((natPrefix L \ σ) \ p.2).card)
      = (-1 : ℝ) ^ (((natPrefix L \ σ) \ p.1).card + ((natPrefix L \ σ) \ p.2).card) *
          (((-1 : ℝ) * (-1 : ℝ)) ^ ((σ \ p.1).card + (σ \ p.2).card)) := by
          norm_num
    _ = (-1 : ℝ) ^ (((natPrefix L \ σ) \ p.1).card + ((natPrefix L \ σ) \ p.2).card +
          ((σ \ p.1).card + (σ \ p.2).card)) *
          (-1 : ℝ) ^ ((σ \ p.1).card + (σ \ p.2).card) := by
          rw [mul_pow, ← mul_assoc, ← pow_add]
    _ = (-1 : ℝ) ^ ((σ \ p.1).card + (σ \ p.2).card) := by
          rw [hsum_even, pow_mul]
          norm_num

/-- The vacuum-start time-average probability distribution `\overline{P}` is a symmetric node
function on `\Gamma_L`. -/
theorem isSymmetricNodeFun_timeAvgProb_vacuum (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    (L : ℕ) :
    IsSymmetricNodeFun L (timeAvgProb θ hθ L (zVecL θ hθ L ∅)) :=
  fun _ hσ ↦ timeAvgProb_vacuum_symm θ hθ L hσ

/-! ### Cardinality of `\Sigma_1` and Boundary Values -/

/-- Cardinality of `\Sigma_1`: `\#(\Sigma_1) = \binom{2L + 2}{L + 1}`. -/
theorem card_SigmaOne (L : ℕ) : (SigmaOne L).card = Nat.choose (2 * L + 2) (L + 1) := by
  have hmaps : ∀ p ∈ SigmaOne L, p.1.card ∈ Finset.range (L + 2) := by
    intro p hp
    rcases (mem_SigmaOne_iff L p).mp hp with ⟨hp1, _, _⟩
    rw [Finset.mem_range]
    have hle : p.1.card ≤ L + 1 := by
      rw [← card_natPrefix L]
      exact Finset.card_le_card ((mem_GammaL_iff L p.1).mp hp1)
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ k : ℕ,
      ((SigmaOne L).filter (fun p ↦ p.1.card = k)).card = (Nat.choose (L + 1) k) ^ 2 := by
    intro k
    have hset :
        (SigmaOne L).filter (fun p ↦ p.1.card = k) =
          (natPrefix L).powersetCard k ×ˢ (natPrefix L).powersetCard k := by
      ext p
      simp only [Finset.mem_filter, mem_SigmaOne_iff, mem_GammaL_iff, Finset.mem_product,
        Finset.mem_powersetCard]
      refine ⟨fun ⟨⟨h1, h2, h12⟩, hk⟩ ↦ ⟨⟨h1, hk⟩, h2, h12.symm.trans hk⟩, ?_⟩
      rintro ⟨⟨h1, hk1⟩, ⟨h2, hk2⟩⟩
      exact ⟨⟨h1, h2, hk1.trans hk2.symm⟩, hk1⟩
    rw [hset, Finset.card_product, Finset.card_powersetCard, card_natPrefix, sq]
  simp_rw [hfiber]
  rw [show L + 2 = (L + 1) + 1 from rfl, Nat.sum_range_choose_sq (L + 1)]
  ring_nf

private lemma choose_two_mul_succ_mul_doubleFactorial (L : ℕ) :
    Nat.choose (2 * L + 2) (L + 1) * Nat.doubleFactorial (2 * L + 2) =
      4 ^ (L + 1) * Nat.doubleFactorial (2 * L + 1) := by
  have hpos : 0 < Nat.factorial (L + 1) := Nat.factorial_pos (L + 1)
  refine Nat.mul_right_cancel hpos ?_
  have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (L + 1) (L + 1))
  rw [show (L + 1) + (L + 1) = 2 * L + 2 from by ring,
    show 2 * L + 2 - (L + 1) = L + 1 from by omega] at hchoose
  have hfac : Nat.factorial (2 * L + 2) =
      Nat.doubleFactorial (2 * L + 2) * Nat.doubleFactorial (2 * L + 1) := by
    simpa [show (2 * L + 1) + 1 = 2 * L + 2 from rfl] using
      Nat.factorial_eq_mul_doubleFactorial (2 * L + 1)
  have hdf : Nat.doubleFactorial (2 * L + 2) = 2 ^ (L + 1) * Nat.factorial (L + 1) := by
    simpa [show 2 * (L + 1) = 2 * L + 2 from by ring] using
      Nat.doubleFactorial_two_mul (L + 1)
  calc
    (Nat.choose (2 * L + 2) (L + 1) * Nat.doubleFactorial (2 * L + 2)) * Nat.factorial (L + 1)
      = 2 ^ (L + 1) *
          (Nat.choose (2 * L + 2) (L + 1) * Nat.factorial (L + 1) * Nat.factorial (L + 1)) := by
          rw [hdf]
          ring
    _ = 2 ^ (L + 1) * Nat.factorial (2 * L + 2) := by rw [hchoose]
    _ = 2 ^ (L + 1) * (Nat.doubleFactorial (2 * L + 2) * Nat.doubleFactorial (2 * L + 1)) := by
          rw [hfac]
    _ = (2 ^ (L + 1) * 2 ^ (L + 1) * Nat.doubleFactorial (2 * L + 1)) *
          Nat.factorial (L + 1) := by
          rw [hdf]
          ring
    _ = (4 ^ (L + 1) * Nat.doubleFactorial (2 * L + 1)) * Nat.factorial (L + 1) := by
          rw [← mul_pow]
          norm_num

/-- Vacuum-start time-average probability at the vacuum node `\emptyset`:
`\overline{P}(\emptyset) = \frac{(2L + 1)!!}{(2L + 2)!!}`. -/
theorem timeAvgProb_vacuum_empty (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) :
    timeAvgProb θ hθ L (zVecL θ hθ L ∅) ∅ =
      (Nat.doubleFactorial (2 * L + 1) : ℝ) / (Nat.doubleFactorial (2 * L + 2) : ℝ) := by
  rw [timeAvgProb_vacuum θ hθ L (empty_mem_GammaL L)]
  simp only [Finset.empty_sdiff, Finset.card_empty, add_zero, pow_zero, Finset.sum_const,
    nsmul_eq_mul, mul_one, card_SigmaOne]
  have hid :
      ((Nat.choose (2 * L + 2) (L + 1) : ℕ) : ℝ) * ((Nat.doubleFactorial (2 * L + 2) : ℕ) : ℝ) =
        (4 : ℝ) ^ (L + 1) * ((Nat.doubleFactorial (2 * L + 1) : ℕ) : ℝ) := by
    exact_mod_cast choose_two_mul_succ_mul_doubleFactorial L
  have h4 : (4 : ℝ) ^ (L + 1) ≠ 0 := by positivity
  have hdf : ((Nat.doubleFactorial (2 * L + 2) : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  exact hid

/-- Vacuum-start time-average probability at the full prefix node `\mathbb{N}_L`:
`\overline{P}(\mathbb{N}_L) = \frac{(2L + 1)!!}{(2L + 2)!!}`. -/
theorem timeAvgProb_vacuum_natPrefix (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) :
    timeAvgProb θ hθ L (zVecL θ hθ L ∅) (natPrefix L) =
      (Nat.doubleFactorial (2 * L + 1) : ℝ) / (Nat.doubleFactorial (2 * L + 2) : ℝ) := by
  have hsymm := timeAvgProb_vacuum_symm θ hθ L (empty_mem_GammaL L)
  rw [Finset.sdiff_empty] at hsymm
  exact hsymm.symm.trans (timeAvgProb_vacuum_empty θ hθ L)

/-! ### Infinite-Time Cesàro Average -/

/-- The symmetric Cesàro time average `\frac{1}{2T}\int_{-T}^T P_t(\sigma)\,dt` converges to
`\overline{P}(\sigma)` as `T \to +\infty`. -/
theorem tendsto_cesaro_ctqwProb (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ)
    (ξ₀ : ↥(bernoulliSubspace θ hθ L)) (σ : Gamma) :
    Filter.Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (-T)..T, ctqwProb θ hθ L ξ₀ t σ)
      Filter.atTop (nhds (timeAvgProb θ hθ L ξ₀ σ)) := by
  let g : ℝ → ℝ := fun t ↦ ctqwProb θ hθ L ξ₀ t σ
  have hg : Function.Periodic g Real.pi := fun t ↦ ctqwProb_add_pi θ hθ L ξ₀ t σ
  have hcont : Continuous g := continuous_ctqwProb θ hθ L ξ₀ σ
  have hint : IntervalIntegrable g MeasureTheory.volume 0 Real.pi :=
    hcont.intervalIntegrable 0 Real.pi
  let m : ℝ := sInf ((fun t ↦ ∫ x in (0 : ℝ)..t, g x) '' Set.Icc 0 Real.pi)
  let M : ℝ := sSup ((fun t ↦ ∫ x in (0 : ℝ)..t, g x) '' Set.Icc 0 Real.pi)
  let I : ℝ := ∫ x in (0 : ℝ)..Real.pi, g x
  have hsplit : ∀ T : ℝ,
      (∫ t in (-T)..T, g t) = (∫ t in (0 : ℝ)..T, g t) - ∫ t in (0 : ℝ)..(-T), g t := by
    intro T
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (-T) 0)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 T)
    rw [← hadj, intervalIntegral.integral_symm 0 (-T)]
    ring
  have hlower_int : ∀ T : ℝ,
      (m - M) + ((⌊T / Real.pi⌋ : ℝ) - (⌊-T / Real.pi⌋ : ℝ)) * I ≤ ∫ t in (-T)..T, g t := by
    intro T
    rw [hsplit T]
    have h1 := hg.sInf_add_zsmul_le_integral_of_pos hint Real.pi_pos T
    have h2 := hg.integral_le_sSup_add_zsmul_of_pos hint Real.pi_pos (-T)
    simp only [zsmul_eq_mul] at h1 h2
    linarith
  have hupper_int : ∀ T : ℝ,
      (∫ t in (-T)..T, g t) ≤ (M - m) + ((⌊T / Real.pi⌋ : ℝ) - (⌊-T / Real.pi⌋ : ℝ)) * I := by
    intro T
    rw [hsplit T]
    have h1 := hg.integral_le_sSup_add_zsmul_of_pos hint Real.pi_pos T
    have h2 := hg.sInf_add_zsmul_le_integral_of_pos hint Real.pi_pos (-T)
    simp only [zsmul_eq_mul] at h1 h2
    linarith
  have hinv_tendsto : Filter.Tendsto (fun T : ℝ ↦ (2 * T)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) Filter.tendsto_id)
  have hfloor_tendsto :
      Filter.Tendsto
        (fun T : ℝ ↦ (2 * T)⁻¹ * ((⌊T / Real.pi⌋ : ℝ) - (⌊-T / Real.pi⌋ : ℝ)))
        Filter.atTop (nhds (Real.pi)⁻¹) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using (tendsto_const_nhds (x := (Real.pi)⁻¹)).sub hinv_tendsto)
      (by simpa only [add_zero] using (tendsto_const_nhds (x := (Real.pi)⁻¹)).add hinv_tendsto)
      ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
      have h2T : 0 < 2 * T := by positivity
      have hf1 : T / Real.pi - 1 < (⌊T / Real.pi⌋ : ℝ) := Int.sub_one_lt_floor _
      have hf2 : (⌊-T / Real.pi⌋ : ℝ) ≤ -(T / Real.pi) := by
        rw [← neg_div]
        exact Int.floor_le _
      have hdiff : 2 * (T / Real.pi) - 1 ≤ (⌊T / Real.pi⌋ : ℝ) - (⌊-T / Real.pi⌋ : ℝ) := by
        linarith
      calc
        (Real.pi)⁻¹ - (2 * T)⁻¹
          = (2 * T)⁻¹ * (2 * (T / Real.pi) - 1) := by
              field_simp [hT.ne', Real.pi_ne_zero]
        _ ≤ (2 * T)⁻¹ * ((⌊T / Real.pi⌋ : ℝ) - (⌊-T / Real.pi⌋ : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr h2T.le)
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
      have h2T : 0 < 2 * T := by positivity
      have hf1 : (⌊T / Real.pi⌋ : ℝ) ≤ T / Real.pi := Int.floor_le _
      have hf2 : -(T / Real.pi) - 1 < (⌊-T / Real.pi⌋ : ℝ) := by
        rw [← neg_div]
        exact Int.sub_one_lt_floor _
      have hdiff : (⌊T / Real.pi⌋ : ℝ) - (⌊-T / Real.pi⌋ : ℝ) ≤ 2 * (T / Real.pi) + 1 := by
        linarith
      calc
        (2 * T)⁻¹ * ((⌊T / Real.pi⌋ : ℝ) - (⌊-T / Real.pi⌋ : ℝ))
          ≤ (2 * T)⁻¹ * (2 * (T / Real.pi) + 1) :=
              mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr h2T.le)
        _ = (Real.pi)⁻¹ + (2 * T)⁻¹ := by
              field_simp [hT.ne', Real.pi_ne_zero]
  let L_fn : ℝ → ℝ := fun T ↦
    (2 * T)⁻¹ * (m - M) + ((2 * T)⁻¹ * ((⌊T / Real.pi⌋ : ℝ) - (⌊-T / Real.pi⌋ : ℝ))) * I
  let U_fn : ℝ → ℝ := fun T ↦
    (2 * T)⁻¹ * (M - m) + ((2 * T)⁻¹ * ((⌊T / Real.pi⌋ : ℝ) - (⌊-T / Real.pi⌋ : ℝ))) * I
  have hL_tendsto : Filter.Tendsto L_fn Filter.atTop (nhds (timeAvgProb θ hθ L ξ₀ σ)) := by
    rw [timeAvgProb_def]
    simpa [L_fn, I] using (hinv_tendsto.mul_const (m - M)).add (hfloor_tendsto.mul_const I)
  have hU_tendsto : Filter.Tendsto U_fn Filter.atTop (nhds (timeAvgProb θ hθ L ξ₀ σ)) := by
    rw [timeAvgProb_def]
    simpa [U_fn, I] using (hinv_tendsto.mul_const (M - m)).add (hfloor_tendsto.mul_const I)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_tendsto hU_tendsto ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    have h2T : 0 < 2 * T := by positivity
    have hle := mul_le_mul_of_nonneg_left (hlower_int T) (inv_nonneg.mpr h2T.le)
    simpa [L_fn, mul_add, mul_assoc] using hle
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    have h2T : 0 < 2 * T := by positivity
    have hle := mul_le_mul_of_nonneg_left (hupper_int T) (inv_nonneg.mpr h2T.le)
    simpa [U_fn, mul_add, mul_assoc] using hle

end Papers.arxiv_2212_00020
