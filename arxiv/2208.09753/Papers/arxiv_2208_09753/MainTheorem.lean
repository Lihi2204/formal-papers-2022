module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Senbao Jiang, Xiaofan Li, "A Modified Trapezoidal Rule for a Class of Weakly Singular Integrals
in n Dimensions", arXiv:2208.09753 (v1), https://arxiv.org/abs/2208.09753. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2208_09753.QuadratureRule

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Main Convergence and Accuracy Theorems for the Modified Trapezoidal Rule

This module proves the convergence of the step-dependent right-hand side vector `rhsVec` and
correction weights `weightsAtStep` towards `limitWeights`, the optimal `O(h^(2p - κ + 2 + δ))`
quadrature accuracy theorem for compactly supported `C^N` and Schwartz test functions, and the
asymptotic Taylor expansion of `rhsVec`.

## Main declarations

* Weight convergence and right-hand side bounds:
  - `exists_rhsVec_sub_limitRhsVec_bound`
  - `tendsto_rhsVec`
  - `tendsto_diagMatrixG`
  - `tendsto_diagMatrixG_inv`
  - `mainTheorem_weights_convergence`
  - `isBigO_weightsAtStep_sub_limitWeights`
  - `tendsto_weightsAtStep`
* Main accuracy theorems for the modified trapezoidal rule:
  - `mainTheorem_quadrature_compact`
  - `mainTheorem_quadrature_schwartz`
  - `mainTheorem_compact`
  - `mainTheorem_schwartz`
  - `mainTheorem`
* Asymptotic Taylor expansion of `c(h)`:
  - `rhsVec_taylor_expansion`
  - `rhsVec_taylor_expansion_even_kappa`

## Source correspondence

Corresponds to Section 3 (`theorem:MainTheorem`, `AccuracyofCorrectedTrapezRule`, `Conv_of_c(h)`,
`Conv_omega(h)`, `E1Est`, `E2Est`, `E3Est`, `corollary:Taylor for C`, lines `177`–`183` and
`397`–`488`) of Senbao Jiang and Xiaofan Li, *A Modified Trapezoidal Rule for a Class of Weakly
Singular Integrals in $n$ Dimensions* (`arXiv:2208.09753v1`).

## Formalization notes

* Line 179 states `|\omega(h) - \bar{\omega}|_2 = O(h^{2p-\kappa+2})` as `h \to 0^+`, and line 406
  writes `diag(g(\xi_1 h), ...)))` with an extra closing parenthesis.
* In the proof of `\label{theorem:MainTheorem}` (lines 458–461), the estimate of `E_3` compares
  the limiting weights `\bar{\omega}` against `\omega(h)` for small `h > 0` and writes `|\beta h|`
  with an equality sign `=` in place of `≤`. We establish the unconditional quadrature bound for all
  `h > 0` (without requiring `h < h_0` or an external test function `g`) by comparing directly
  against the smooth compactly supported cutoff `1 - radialCutoff n`.
* In `\label{corollary:Taylor for C}` (lines 469–488), the source writes an exact finite equality
  `c(h) = \mathfrak{C} + h^{2p-\kappa+2} \sum_{j=0}^k A_j h^{2j}` without an `O(\cdot)` remainder
  term; moreover, for odd `\kappa`, parity vanishing kills all odd powers of `h`, so the subleading
  powers are even integers `2m \ge 2p - \kappa + 3` (`2 * ((2p - \kappa + 3)/2 + j)` in
  `rhsVec_taylor_expansion`), matching `h^{2p-\kappa+2+2j}` when `\kappa` is even
  (`rhsVec_taylor_expansion_even_kappa`).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_09753

open Filter Matrix MeasureTheory Metric Set Topology
open scoped Asymptotics BigOperators Real SchwartzMap

section WeightConvergence

/-- Uniform `O(h^(2p - κ + 2))` convergence bound for `rhsVec s p g h` towards `limitRhsVec s p`
for `0 < h ≤ 1`. -/
theorem exists_rhsVec_sub_limitRhsVec_bound {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (hg0 : g 0 = 1)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ 2 * p - s.κ + 1 →
      multiPartialDeriv α g 0 = 0) :
    ∃ C > 0, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ ξ : nonnegGrid n s.κ p,
      |rhsVec s p g h ξ - limitRhsVec s p ξ| ≤ C * h ^ (2 * p - s.κ + 2) := by
  have hsingle : ∀ ξ : nonnegGrid n s.κ p, ∃ Cξ > 0, ∀ h : ℝ, 0 < h →
      |rhsVec s p g h ξ - limitRhsVec s p ξ| ≤ Cξ * h ^ (2 * p - s.κ + 2) := fun ξ ↦ by
    obtain ⟨Cξ, hCξpos, hCξ⟩ := corollary_good_function_schwartz (p := 2 * p - s.κ + 1) g s
      hg_vanish (shiftedExponent s.κ ξ.1)
    refine ⟨Cξ, hCξpos, fun h hh ↦ ?_⟩
    have hpow_pos : 0 < h ^ (2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ) :=
      Real.rpow_pos_of_pos hh _
    have hexp_eq : ((∑ i : Fin n, shiftedExponent s.κ ξ.1 i : ℕ) : ℝ) + s.δ =
        2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ := by
      rw [← l1Norm_def, cast_l1Norm_shiftedExponent ξ.2 s.hκ]
    have h1 := hCξ h hh; rw [hg0, one_mul, hexp_eq] at h1
    have hdiv : |rhsVec s p g h ξ - limitRhsVec s p ξ| =
          (h ^ (2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ))⁻¹ *
            |(∫ x, g x * s x * monomial (shiftedExponent s.κ ξ.1) x) -
              puncturedTrapezoidal h (fun x ↦ g x * s x * monomial (shiftedExponent s.κ ξ.1) x) -
              h ^ (2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ) *
                quadratureConst s (shiftedExponent s.κ ξ.1)| := by
      rw [rhsVec_apply, limitRhsVec_apply, ← abs_of_pos (inv_pos.2 hpow_pos), ← abs_mul]
      congr 1; field_simp [hpow_pos.ne']
    have hpow_split :
        h ^ ((2 * p - s.κ + 1 : ℕ) + 1 + s.δ + (∑ i : Fin n, shiftedExponent s.κ ξ.1 i : ℕ)) =
          h ^ (2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ) * h ^ (2 * p - s.κ + 2) := by
      rw [← Real.rpow_natCast h (2 * p - s.κ + 2), ← Real.rpow_add hh]
      congr 1; push_cast at hexp_eq ⊢; linarith
    rw [hdiv]
    calc (h ^ (2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ))⁻¹ * _
        ≤ (h ^ (2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ))⁻¹ *
            (Cξ * h ^ ((2 * p - s.κ + 1 : ℕ) + 1 + s.δ +
              (∑ i : Fin n, shiftedExponent s.κ ξ.1 i : ℕ))) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hpow_pos.le)
      _ = Cξ * h ^ (2 * p - s.κ + 2) := by rw [hpow_split]; field_simp [hpow_pos.ne']
  choose Cfn hCfn_pos hCfn using hsingle
  refine ⟨(∑ ξ : nonnegGrid n s.κ p, Cfn ξ) + 1,
    by linarith [Finset.sum_nonneg (fun ξ (_ : ξ ∈ Finset.univ) ↦ (hCfn_pos ξ).le)],
    fun h hh _ ξ ↦ ?_⟩
  exact (hCfn ξ h hh).trans (mul_le_mul_of_nonneg_right
    (by linarith [Finset.single_le_sum (fun η _ ↦ (hCfn_pos η).le) (Finset.mem_univ ξ)])
    (pow_nonneg hh.le _))

private lemma tendsto_const_mul_pow_nhdsGT {C : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (fun h : ℝ ↦ C * h ^ k) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hlim : Filter.Tendsto (fun h : ℝ ↦ C * h ^ k) (nhds (0 : ℝ)) (nhds 0) := by
    have hc : Continuous (fun h : ℝ ↦ C * h ^ k) := continuous_const.mul (continuous_pow k)
    simpa [zero_pow (by omega : k ≠ 0)] using hc.continuousAt (x := (0 : ℝ)) |>.tendsto
  exact hlim.mono_left nhdsWithin_le_nhds

/-- Convergence `c(h) → limitRhsVec s p` as `h → 0⁺`. -/
theorem tendsto_rhsVec {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (hg0 : g 0 = 1)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ 2 * p - s.κ + 1 →
      multiPartialDeriv α g 0 = 0) :
    Filter.Tendsto (rhsVec s p g) (nhdsWithin 0 (Set.Ioi 0)) (nhds (limitRhsVec s p)) := by
  obtain ⟨C, _, hC⟩ := exists_rhsVec_sub_limitRhsVec_bound s p g hg0 hg_vanish
  rw [tendsto_pi_nhds]; intro ξ; rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_mul_pow_nhdsGT (C := C) (k := 2 * p - s.κ + 2) (by omega))
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
  simpa [Real.norm_eq_abs] using hC h hh.1 hh.2.le ξ

private lemma exists_diagMatrixG_sub_one_bound {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (hg0 : g 0 = 1)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ 2 * p - s.κ + 1 →
      multiPartialDeriv α g 0 = 0) :
    ∃ C_G > 0, ∀ h : ℝ, 0 < h → ∀ η : nonnegGrid n s.κ p,
      |1 - g (h • natVec η.1)| ≤ C_G * h ^ (2 * p - s.κ + 2) := by
  let p' : ℕ := 2 * p - s.κ + 1
  have hp' : p' + 1 = 2 * p - s.κ + 2 := by omega
  obtain ⟨M, _, hM⟩ :=
    (HasPolyDecayDeriv.of_schwartz (p' + 1) g).exists_uniform_bound_iteratedFDeriv le_rfl
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨(∑ η : nonnegGrid n s.κ p, M * ‖natVec η.1‖ ^ (p' + 1)) + 1, by positivity,
    fun h hh η ↦ ?_⟩
  have h1 := abs_sub_zero_le_of_vanish (g.smooth (p' + 1)) hg_vanish hM (h • natVec η.1)
  rw [hg0, abs_sub_comm, norm_smul, Real.norm_of_nonneg hh.le, mul_pow] at h1
  have hsingle := Finset.single_le_sum
    (f := fun ζ : nonnegGrid n s.κ p ↦ M * ‖natVec ζ.1‖ ^ (p' + 1))
    (fun ζ _ ↦ by positivity) (Finset.mem_univ η)
  rw [← hp']
  calc |1 - g (h • natVec η.1)|
      ≤ (M * ‖natVec η.1‖ ^ (p' + 1)) * h ^ (p' + 1) := by linarith
    _ ≤ ((∑ ζ : nonnegGrid n s.κ p, M * ‖natVec ζ.1‖ ^ (p' + 1)) + 1) * h ^ (p' + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hh.le _)

/-- Convergence `G(h) → 1` as `h → 0⁺` for any Schwartz function `g` with `g(0) = 1`
(Section 2.2, third existence claim; Eq. (406)). -/
theorem tendsto_diagMatrixG {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (hg0 : g 0 = 1) :
    Filter.Tendsto (diagMatrixG n s.κ p g) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hcont : Continuous fun h : ℝ ↦ diagMatrixG n s.κ p g h := by
    simp_rw [diagMatrixG_def]
    refine Continuous.matrix_diagonal (continuous_pi fun η ↦ ?_)
    exact g.continuous.comp (continuous_id.smul continuous_const)
  have h0 : diagMatrixG n s.κ p g 0 = 1 := by
    simp [diagMatrixG_def, hg0, Matrix.diagonal_one]
  have hlim : Filter.Tendsto (diagMatrixG n s.κ p g) (nhds 0) (nhds 1) := by
    have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto
    rwa [h0] at ht
  exact hlim.mono_left nhdsWithin_le_nhds

/-- Convergence `G(h)⁻¹ → 1` as `h → 0⁺` for any Schwartz function `g` with `g(0) = 1`
(Eq. (408)). -/
theorem tendsto_diagMatrixG_inv {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (hg0 : g 0 = 1) :
    Filter.Tendsto (fun h ↦ (diagMatrixG n s.κ p g h)⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hG : Filter.Tendsto (diagMatrixG n s.κ p g) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    tendsto_diagMatrixG s p g hg0
  have hdet : ContinuousAt (Ring.inverse : ℝ → ℝ)
      (1 : Matrix (nonnegGrid n s.κ p) (nonnegGrid n s.κ p) ℝ).det := by
    rw [Matrix.det_one, show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ one_ne_zero
  have hinv : ContinuousAt Inv.inv (1 : Matrix (nonnegGrid n s.κ p) (nonnegGrid n s.κ p) ℝ) :=
    continuousAt_matrix_inv 1 hdet
  have hone : (1 : Matrix (nonnegGrid n s.κ p) (nonnegGrid n s.κ p) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_left_inv (one_mul 1)
  have hlim : Filter.Tendsto (Inv.inv :
      Matrix (nonnegGrid n s.κ p) (nonnegGrid n s.κ p) ℝ →
        Matrix (nonnegGrid n s.κ p) (nonnegGrid n s.κ p) ℝ) (nhds 1) (nhds 1) := by
    have ht := hinv.tendsto
    rwa [hone] at ht
  exact hlim.comp hG

private lemma norm_toLp_le_of_coord_le {ι : Type*} [Fintype ι] (v : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ i, |v i| ≤ B) :
    ‖WithLp.toLp 2 v‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * B := by
  rw [PiLp.norm_eq_of_L2]
  have hsum : ∑ i : ι, ‖WithLp.toLp 2 v i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * B ^ 2 := by
    calc ∑ i : ι, ‖WithLp.toLp 2 v i‖ ^ 2
        ≤ ∑ _i : ι, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
      _ = (Fintype.card ι : ℝ) * B ^ 2 := by simp
  calc Real.sqrt (∑ i : ι, ‖WithLp.toLp 2 v i‖ ^ 2)
      ≤ Real.sqrt ((Fintype.card ι : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (Fintype.card ι : ℝ) * B := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB]

private lemma weightsAtStep_diff_norm_le {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) {C_rhs C_G h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hC_rhs : ∀ ξ : nonnegGrid n s.κ p,
      |rhsVec s p g h ξ - limitRhsVec s p ξ| ≤ C_rhs * h ^ (2 * p - s.κ + 2))
    (hC_G : ∀ η : nonnegGrid n s.κ p, |1 - g (h • natVec η.1)| ≤ C_G * h ^ (2 * p - s.κ + 2))
    (hg_ge : ∀ η : nonnegGrid n s.κ p, 1 / 2 ≤ g (h • natVec η.1))
    (hC_rhs0 : 0 ≤ C_rhs) (hC_G0 : 0 ≤ C_G) :
    let K := coeffMatrix n s.κ p
    let MK : ℝ := ∑ ξ : nonnegGrid n s.κ p, ∑ η : nonnegGrid n s.κ p, |K⁻¹ ξ η|
    let Mc : ℝ := C_rhs + ∑ η : nonnegGrid n s.κ p, |limitRhsVec s p η|
    let C_pt : ℝ := 2 * C_G * (MK * Mc) + MK * C_rhs
    ‖WithLp.toLp 2 (weightsAtStep s p g h - limitWeights s p)‖ ≤
      Real.sqrt (Fintype.card (nonnegGrid n s.κ p) : ℝ) * C_pt * h ^ (2 * p - s.κ + 2) := by
  intro K MK Mc C_pt; let G := diagMatrixG n s.κ p g h
  have hG_det : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).1 (by
    change IsUnit (diagMatrixG n s.κ p g h)
    rw [diagMatrixG_def, Matrix.isUnit_diagonal, Pi.isUnit_iff]
    exact fun η ↦ (by linarith [hg_ge η] : g (h • natVec η.1) ≠ 0).isUnit)
  have hdiff_eq : weightsAtStep s p g h - limitWeights s p =
      G⁻¹ *ᵥ ((1 - G) *ᵥ (K⁻¹ *ᵥ rhsVec s p g h)) + K⁻¹ *ᵥ (rhsVec s p g h - limitRhsVec s p) := by
    have h1 : G⁻¹ *ᵥ ((1 - G) *ᵥ (K⁻¹ *ᵥ rhsVec s p g h)) =
        G⁻¹ *ᵥ (K⁻¹ *ᵥ rhsVec s p g h) - K⁻¹ *ᵥ rhsVec s p g h := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
        Matrix.mulVec_mulVec (K⁻¹ *ᵥ rhsVec s p g h) G⁻¹ G,
        Matrix.nonsing_inv_mul _ hG_det, Matrix.one_mulVec]
    rw [h1, Matrix.mulVec_sub, weightsAtStep_def, limitWeights_def]
    change G⁻¹ *ᵥ (K⁻¹ *ᵥ rhsVec s p g h) - K⁻¹ *ᵥ limitRhsVec s p = _; abel
  have hG_inv : G⁻¹ = Matrix.diagonal fun η ↦ (g (h • natVec η.1))⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    change diagMatrixG n s.κ p g h * Matrix.diagonal (fun η ↦ (g (h • natVec η.1))⁻¹) = 1
    rw [diagMatrixG_def, Matrix.diagonal_mul_diagonal]
    ext ξ η; by_cases hξη : ξ = η
    · subst hξη; simp [mul_inv_cancel₀ (by linarith [hg_ge ξ] : g (h • natVec ξ.1) ≠ 0)]
    · simp [hξη]
  have hMK0 : 0 ≤ MK := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hMc0 : 0 ≤ Mc := by
    linarith [Finset.sum_nonneg (fun η (_ : η ∈ Finset.univ) ↦ abs_nonneg (limitRhsVec s p η))]
  have hrow : ∀ η : nonnegGrid n s.κ p, ∑ ζ : nonnegGrid n s.κ p, |K⁻¹ η ζ| ≤ MK := fun η ↦
    Finset.single_le_sum (f := fun ξ : nonnegGrid n s.κ p ↦ ∑ ζ, |K⁻¹ ξ ζ|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ η)
  have hc_bd : ∀ η : nonnegGrid n s.κ p, |rhsVec s p g h η| ≤ Mc := fun η ↦ by
    have hpow1 : h ^ (2 * p - s.κ + 2) ≤ 1 := pow_le_one₀ hh.le hh1
    have h2 : |limitRhsVec s p η| ≤ ∑ ζ : nonnegGrid n s.κ p, |limitRhsVec s p ζ| :=
      Finset.single_le_sum (f := fun ζ : nonnegGrid n s.κ p ↦ |limitRhsVec s p ζ|)
        (fun ζ _ ↦ abs_nonneg _) (Finset.mem_univ η)
    have htri := abs_add_le (rhsVec s p g h η - limitRhsVec s p η) (limitRhsVec s p η)
    rw [sub_add_cancel] at htri; nlinarith [hC_rhs η]
  have hKc_bd : ∀ η : nonnegGrid n s.κ p, |(K⁻¹ *ᵥ rhsVec s p g h) η| ≤ MK * Mc := fun η ↦ by
    rw [Matrix.mulVec, dotProduct]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ ζ, |K⁻¹ η ζ * rhsVec s p g h ζ|
        ≤ ∑ ζ, |K⁻¹ η ζ| * Mc := Finset.sum_le_sum fun ζ _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hc_bd ζ) (abs_nonneg _)
      _ = (∑ ζ, |K⁻¹ η ζ|) * Mc := (Finset.sum_mul _ _ _).symm
      _ ≤ MK * Mc := mul_le_mul_of_nonneg_right (hrow η) hMc0
  have hcoord : ∀ η : nonnegGrid n s.κ p,
      |(weightsAtStep s p g h - limitWeights s p) η| ≤ C_pt * h ^ (2 * p - s.κ + 2) := fun η ↦ by
    rw [hdiff_eq, Pi.add_apply]
    have ht1 : |(G⁻¹ *ᵥ ((1 - G) *ᵥ (K⁻¹ *ᵥ rhsVec s p g h))) η| ≤
        2 * C_G * (MK * Mc) * h ^ (2 * p - s.κ + 2) := by
      rw [hG_inv, Matrix.mulVec_diagonal, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      change |(g (h • natVec η.1))⁻¹ * ((K⁻¹ *ᵥ rhsVec s p g h) η -
          (diagMatrixG n s.κ p g h *ᵥ (K⁻¹ *ᵥ rhsVec s p g h)) η)| ≤ _
      rw [diagMatrixG_def, Matrix.mulVec_diagonal, ← one_sub_mul, abs_mul, abs_mul]
      have hgpos : 0 < g (h • natVec η.1) := by linarith [hg_ge η]
      have hinv_le : |(g (h • natVec η.1))⁻¹| ≤ 2 := by
        rw [abs_of_pos (inv_pos.2 hgpos), inv_le_iff_one_le_mul₀ hgpos]; linarith [hg_ge η]
      calc |(g (h • natVec η.1))⁻¹| * (|1 - g (h • natVec η.1)| * |(K⁻¹ *ᵥ rhsVec s p g h) η|)
          ≤ 2 * (C_G * h ^ (2 * p - s.κ + 2) * (MK * Mc)) := by gcongr; exacts [hC_G η, hKc_bd η]
        _ = 2 * C_G * (MK * Mc) * h ^ (2 * p - s.κ + 2) := by ring
    have ht2 : |(K⁻¹ *ᵥ (rhsVec s p g h - limitRhsVec s p)) η| ≤
        MK * C_rhs * h ^ (2 * p - s.κ + 2) := by
      rw [Matrix.mulVec, dotProduct]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ ζ, |K⁻¹ η ζ * (rhsVec s p g h - limitRhsVec s p) ζ|
          ≤ ∑ ζ, |K⁻¹ η ζ| * (C_rhs * h ^ (2 * p - s.κ + 2)) := Finset.sum_le_sum fun ζ _ ↦ by
            rw [abs_mul, Pi.sub_apply]
            exact mul_le_mul_of_nonneg_left (hC_rhs ζ) (abs_nonneg _)
        _ = (∑ ζ, |K⁻¹ η ζ|) * (C_rhs * h ^ (2 * p - s.κ + 2)) := (Finset.sum_mul _ _ _).symm
        _ ≤ MK * (C_rhs * h ^ (2 * p - s.κ + 2)) :=
            mul_le_mul_of_nonneg_right (hrow η) (by positivity)
        _ = MK * C_rhs * h ^ (2 * p - s.κ + 2) := by ring
    exact (abs_add_le _ _).trans (by simp only [C_pt]; linarith)
  simpa [mul_assoc] using norm_toLp_le_of_coord_le (weightsAtStep s p g h - limitWeights s p)
    (mul_nonneg (by positivity : 0 ≤ C_pt) (pow_nonneg hh.le _)) hcoord

private lemma weightsAtStep_convergence_aux {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (hg0 : g 0 = 1)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ 2 * p - s.κ + 1 →
      multiPartialDeriv α g 0 = 0) :
    ∃ h₀ > 0, ∃ C > 0, ∀ h : ℝ, 0 < h → h < h₀ →
      IsUnit (coeffMatrix n s.κ p * diagMatrixG n s.κ p g h) ∧
      (∀ w, (coeffMatrix n s.κ p * diagMatrixG n s.κ p g h) *ᵥ w = rhsVec s p g h ↔
        w = weightsAtStep s p g h) ∧
      ‖WithLp.toLp 2 (weightsAtStep s p g h - limitWeights s p)‖ ≤ C * h ^ (2 * p - s.κ + 2) := by
  obtain ⟨C_rhs, hC_rhs_pos, hC_rhs⟩ := exists_rhsVec_sub_limitRhsVec_bound s p g hg0 hg_vanish
  obtain ⟨C_G, hC_G_pos, hC_G⟩ := exists_diagMatrixG_sub_one_bound s p g hg0 hg_vanish
  let h₀ : ℝ := min 1 (1 / (2 * C_G)); let K := coeffMatrix n s.κ p
  have hK_unit : IsUnit K := isUnit_coeffMatrix n s.κ p s.hκ
  have hK_det : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).1 hK_unit
  let MK : ℝ := ∑ ξ : nonnegGrid n s.κ p, ∑ η : nonnegGrid n s.κ p, |K⁻¹ ξ η|
  let Mc : ℝ := C_rhs + ∑ η : nonnegGrid n s.κ p, |limitRhsVec s p η|
  let C_pt : ℝ := 2 * C_G * (MK * Mc) + MK * C_rhs
  let C : ℝ := Real.sqrt (Fintype.card (nonnegGrid n s.κ p) : ℝ) * C_pt + 1
  have hMK0 : 0 ≤ MK := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hMc0 : 0 ≤ Mc := by
    linarith [Finset.sum_nonneg (fun η (_ : η ∈ Finset.univ) ↦ abs_nonneg (limitRhsVec s p η))]
  have hC_pt0 : 0 ≤ C_pt := by positivity
  refine ⟨h₀, lt_min zero_lt_one (by positivity), C, by positivity, fun h hh hhh₀ ↦ ?_⟩
  have hh1 : h ≤ 1 := le_of_lt (lt_of_lt_of_le hhh₀ (min_le_left _ _))
  have hpow_le : h ^ (2 * p - s.κ + 2) ≤ h :=
    (pow_le_pow_of_le_one hh.le hh1 (by omega)).trans_eq (pow_one h)
  have hg_ge : ∀ η : nonnegGrid n s.κ p, 1 / 2 ≤ g (h • natVec η.1) := fun η ↦ by
    have hlt : h < 1 / (2 * C_G) := lt_of_lt_of_le hhh₀ (min_le_right _ _)
    have hclose : |1 - g (h • natVec η.1)| ≤ 1 / 2 := by
      calc |1 - g (h • natVec η.1)| ≤ C_G * h ^ (2 * p - s.κ + 2) := hC_G h hh η
        _ ≤ C_G * h := mul_le_mul_of_nonneg_left hpow_le hC_G_pos.le
        _ ≤ C_G * (1 / (2 * C_G)) := mul_le_mul_of_nonneg_left hlt.le hC_G_pos.le
        _ = 1 / 2 := by field_simp [hC_G_pos.ne']
    linarith [(abs_le.1 hclose).2]
  let G := diagMatrixG n s.κ p g h
  have hG_unit : IsUnit G := by
    change IsUnit (diagMatrixG n s.κ p g h)
    rw [diagMatrixG_def, Matrix.isUnit_diagonal, Pi.isUnit_iff]
    exact fun η ↦ (by linarith [hg_ge η] : g (h • natVec η.1) ≠ 0).isUnit
  have hG_det : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).1 hG_unit
  refine ⟨hK_unit.mul hG_unit, fun w ↦ ⟨fun hw ↦ ?_, ?_⟩, ?_⟩
  · rw [weightsAtStep_def, Matrix.mulVec_mulVec (rhsVec s p g h) G⁻¹ K⁻¹, ← hw,
      Matrix.mulVec_mulVec w (G⁻¹ * K⁻¹) (K * G), Matrix.mul_assoc G⁻¹ K⁻¹ (K * G),
      ← Matrix.mul_assoc K⁻¹ K G, Matrix.nonsing_inv_mul _ hK_det, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ hG_det, Matrix.one_mulVec]
  · rintro rfl
    rw [weightsAtStep_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc K G _,
      Matrix.mul_nonsing_inv _ hG_det, Matrix.mul_one, Matrix.mul_nonsing_inv _ hK_det,
      Matrix.one_mulVec]
  · exact (weightsAtStep_diff_norm_le s p g hh hh1 (hC_rhs h hh hh1) (hC_G h hh)
      hg_ge hC_rhs_pos.le hC_G_pos.le).trans
      (mul_le_mul_of_nonneg_right (by simp only [C]; linarith) (pow_nonneg hh.le _))

/-- Invertibility of `K G(h)`, unique solvability `ω = weightsAtStep s p g h` of both the matrix
system `(K G(h)) ω = c(h)` and the monomial exactness system, and the `O(h^(2p - κ + 2))` weight
error estimate for small `h > 0`. -/
theorem mainTheorem_weights_convergence {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (hκp : s.κ ≤ 2 * p) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ))
    (hg_symm : IsRadiallySymmetric g) (hg0 : g 0 = 1)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ 2 * p - s.κ + 1 →
      multiPartialDeriv α g 0 = 0) :
    ∃ h₀ > 0, ∃ C > 0, ∀ h : ℝ, 0 < h → h < h₀ →
      IsUnit (coeffMatrix n s.κ p * diagMatrixG n s.κ p g h) ∧
      (∀ w, (coeffMatrix n s.κ p * diagMatrixG n s.κ p g h) *ᵥ w = rhsVec s p g h ↔
        w = weightsAtStep s p g h) ∧
      (∀ w, (∀ ξ : nonnegGrid n s.κ p,
          ∫ x, g x * s x * monomial (shiftedExponent s.κ ξ.1) x =
            modifiedTrapezoidal s p w h (fun x ↦ g x * monomial (shiftedExponent s.κ ξ.1) x)) ↔
        w = weightsAtStep s p g h) ∧
      ‖WithLp.toLp 2 (weightsAtStep s p g h - limitWeights s p)‖ ≤
        C * h ^ (2 * (p : ℝ) - (s.κ : ℝ) + 2) := by
  obtain ⟨h₀, hh₀, C, hCpos, hC⟩ := weightsAtStep_convergence_aux s p g hg0 hg_vanish
  have hexp : 2 * (p : ℝ) - (s.κ : ℝ) + 2 = ((2 * p - s.κ + 2 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hκp]; push_cast; ring
  refine ⟨h₀, hh₀, C, hCpos, fun h hh hhh₀ ↦ ?_⟩
  obtain ⟨hunit, huniq, hbd⟩ := hC h hh hhh₀
  refine ⟨hunit, huniq, fun w ↦ (matrixLinearSystem_iff_exact_monomials s p hg_symm hh w).symm.trans
    (huniq w), ?_⟩
  rwa [hexp, Real.rpow_natCast]

/-- Asymptotic big-O rate `‖ω(h) - ω̄‖₂ = O(h^(2p - κ + 2))` as `h → 0⁺`. -/
theorem isBigO_weightsAtStep_sub_limitWeights {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (hκp : s.κ ≤ 2 * p) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (hg0 : g 0 = 1)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ 2 * p - s.κ + 1 →
      multiPartialDeriv α g 0 = 0) :
    (fun h ↦ WithLp.toLp 2 (weightsAtStep s p g h - limitWeights s p))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ (2 * (p : ℝ) - (s.κ : ℝ) + 2)) := by
  obtain ⟨h₀, hh₀, C, _, hC⟩ := weightsAtStep_convergence_aux s p g hg0 hg_vanish
  have hexp : 2 * (p : ℝ) - (s.κ : ℝ) + 2 = ((2 * p - s.κ + 2 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hκp]; push_cast; ring
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hh₀] with h hh
  rw [hexp, Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hh.1.le _)]
  exact (hC h hh.1 hh.2).2.2

/-- Convergence `ω(h) → ω̄` as `h → 0⁺`. -/
theorem tendsto_weightsAtStep {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (hg0 : g 0 = 1)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ 2 * p - s.κ + 1 →
      multiPartialDeriv α g 0 = 0) :
    Filter.Tendsto (weightsAtStep s p g) (nhdsWithin 0 (Set.Ioi 0)) (nhds (limitWeights s p)) := by
  obtain ⟨h₀, hh₀, C, _, hC⟩ := weightsAtStep_convergence_aux s p g hg0 hg_vanish
  rw [tendsto_pi_nhds]; intro η; rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_mul_pow_nhdsGT (C := C) (k := 2 * p - s.κ + 2) (by omega))
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Ioo_mem_nhdsGT hh₀] with h hh
  exact (PiLp.norm_apply_le (WithLp.toLp 2 (weightsAtStep s p g h - limitWeights s p)) η).trans
    (hC h hh.1 hh.2).2.2

end WeightConvergence

section QuadratureAccuracy

private lemma exists_E3_term_eq_zero_of_parity {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (α : Fin n → ℕ)
    (hpar : ∃ j : Fin n, (j.val < s.κ ∧ Even (α j)) ∨ (s.κ ≤ j.val ∧ Odd (α j))) (h : ℝ) :
    modifiedTrapezoidal s p (limitWeights s p) h
        (fun x ↦ (1 - radialCutoff n x) * monomial α x) -
      ∫ x, (1 - radialCutoff n x) * s x * monomial α x = 0 := by
  let g₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ 1 - radialCutoff n x
  have hint0 := integral_mul_kernel_monomial_eq_zero_of_parity s
    (isRadiallySymmetric_one_sub_radialCutoff n) α hpar
  have hpt0 : puncturedTrapezoidal h (fun x ↦ (g₀ x * monomial α x) * s x) = 0 := by
    rw [show (fun x ↦ (g₀ x * monomial α x) * s x) = fun x ↦ g₀ x * s x * monomial α x from
      funext fun _ ↦ by ring]
    exact puncturedTrapezoidal_mul_kernel_monomial_eq_zero_of_parity s
      (isRadiallySymmetric_one_sub_radialCutoff n) α h hpar
  have hcorr0 : correctionTerm s p (limitWeights s p) h (fun x ↦ g₀ x * monomial α x) = 0 := by
    rw [correctionTerm_def]
    have hterm : ∀ η : nonnegGrid n s.κ p,
        limitWeights s p η * ∑ β ∈ signOrbit η.1,
          oddParitySign s.κ β *
            (g₀ (h • EuclideanSpace.intPoint β) * monomial α (h • EuclideanSpace.intPoint β)) =
          0 := fun η ↦ by
      have hsum : ∑ β ∈ signOrbit η.1,
          oddParitySign s.κ β *
            (g₀ (h • EuclideanSpace.intPoint β) * monomial α (h • EuclideanSpace.intPoint β)) =
          g₀ (h • natVec η.1) *
            ∑ β ∈ signOrbit η.1,
              oddParitySign s.κ β * monomial α (h • EuclideanSpace.intPoint β) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β hβ ↦ ?_
        have hsym := apply_smul_intPoint_eq_natVec_of_mem_signOrbit
          (isRadiallySymmetric_one_sub_radialCutoff n) hβ h
        rw [show g₀ (h • EuclideanSpace.intPoint β) = g₀ (h • natVec η.1) from hsym]; ring
      rw [hsum, sum_signOrbit_oddParitySign_monomial_eq_zero_of_parity α η h hpar,
        mul_zero, mul_zero]
    simp [hterm]
  rw [modifiedTrapezoidal_def]
  change puncturedTrapezoidal h (fun x ↦ (g₀ x * monomial α x) * s x) +
    correctionTerm s p (limitWeights s p) h (fun x ↦ g₀ x * monomial α x) -
    ∫ x, g₀ x * s x * monomial α x = 0
  rw [hpt0, hcorr0, add_zero, hint0, sub_zero]

private lemma exists_E3_term_bound {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (hκp : s.κ ≤ 2 * p) (α : nonnegGrid n 0 (2 * p - s.κ + 1)) :
    ∃ C > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      |modifiedTrapezoidal s p (limitWeights s p) h
            (fun x ↦ (1 - radialCutoff n x) * monomial α.1 x) -
          ∫ x, (1 - radialCutoff n x) * s x * monomial α.1 x| ≤
        C * h ^ (((2 * p - s.κ + 2 : ℕ) : ℝ) + s.δ) := by
  let g₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ 1 - radialCutoff n x
  by_cases hpar : ∃ j : Fin n, (j.val < s.κ ∧ Even (α.1 j)) ∨ (s.κ ≤ j.val ∧ Odd (α.1 j))
  · exact ⟨1, zero_lt_one, fun h hh _ ↦ by
      rw [exists_E3_term_eq_zero_of_parity s p α.1 hpar h, abs_zero]; positivity⟩
  · push Not at hpar
    obtain ⟨ξ, hξ, _⟩ := exists_nonnegGrid_shiftedExponent_of_parity s hκp α.1
      (mem_nonnegGrid.mp α.2).1
      (fun j hj ↦ (hpar j).1 hj)
      (fun j hj ↦ (hpar j).2 hj)
    let p' : ℕ := 2 * p - s.κ + 1
    let N₀ : ℕ := Nat.floor (max ((p' : ℝ) + 1 + s.δ + (∑ i : Fin n, α.1 i : ℕ)) (n : ℝ)) + 1
    have hN₀ : max ((p' : ℝ) + 1 + s.δ + (∑ i : Fin n, α.1 i : ℕ)) (n : ℝ) < N₀ := by
      simp only [N₀, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
    have hp'N₀ : p' + 1 ≤ N₀ := by
      have hsum_nn : (0 : ℝ) ≤ (∑ i : Fin n, α.1 i : ℕ) := Nat.cast_nonneg _
      have h1 : ((p' + 1 : ℕ) : ℝ) < N₀ := by
        push_cast; linarith [s.hδ_pos, lt_of_le_of_lt (le_max_left _ _) hN₀]
      exact_mod_cast h1.le
    obtain ⟨C₁, hC₁_pos, hC₁⟩ := secondMainTheorem_compact (N := N₀) (p := p')
      ((contDiff_one_sub_radialCutoff n).of_le (by simp))
      (hasCompactSupport_one_sub_radialCutoff n) s α.1 hN₀
      (fun γ h1 _ ↦ multiPartialDeriv_one_sub_radialCutoff_eq_zero γ h1)
    obtain ⟨M₀, _, hM₀⟩ :=
      (HasPolyDecayDeriv.of_contDiff_hasCompactSupport
        ((contDiff_one_sub_radialCutoff n).of_le (by simp))
        (hasCompactSupport_one_sub_radialCutoff n)).exists_uniform_bound_iteratedFDeriv hp'N₀
    let C₂ : ℝ := ∑ η : nonnegGrid n s.κ p,
      |coeffMatrix n s.κ p ξ η * limitWeights s p η| * (M₀ * ‖natVec η.1‖ ^ (p' + 1))
    have hM0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
    have hC₂_nn : 0 ≤ C₂ := Finset.sum_nonneg fun η _ ↦ by positivity
    refine ⟨C₁ + C₂ + 1, by positivity, fun h hh hh1 ↦ ?_⟩
    have hg₀_zero : g₀ 0 = 1 := by simp [g₀, radialCutoff_zero]
    have hcorr_split :
        correctionTerm s p (limitWeights s p) h (fun x ↦ g₀ x * monomial α.1 x) =
          h ^ ((∑ i : Fin n, α.1 i : ℕ) + s.δ) * quadratureConst s α.1 +
            h ^ ((∑ i : Fin n, α.1 i : ℕ) + s.δ) *
              ∑ η : nonnegGrid n s.κ p,
                coeffMatrix n s.κ p ξ η * (g₀ (h • natVec η.1) - g₀ 0) * limitWeights s p η := by
      rw [← hξ, correctionTerm_shiftedExponent_eq s p (isRadiallySymmetric_one_sub_radialCutoff n)
        hh (limitWeights s p) ξ]
      have hexp : 2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ =
          ((∑ i : Fin n, shiftedExponent s.κ ξ.1 i : ℕ) : ℝ) + s.δ := by
        rw [← l1Norm_def, cast_l1Norm_shiftedExponent ξ.2 s.hκ]
      rw [hexp, show (∑ η : nonnegGrid n s.κ p,
          coeffMatrix n s.κ p ξ η * g₀ (h • natVec η.1) * limitWeights s p η) =
          (coeffMatrix n s.κ p *ᵥ limitWeights s p) ξ + ∑ η : nonnegGrid n s.κ p,
            coeffMatrix n s.κ p ξ η * (g₀ (h • natVec η.1) - g₀ 0) * limitWeights s p η from by
          rw [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun η _ ↦ by rw [hg₀_zero]; ring,
        coeffMatrix_mulVec_limitWeights, limitRhsVec_apply, mul_add]
    have hpow_mono : h ^ ((p' : ℝ) + 1 + s.δ + (∑ i : Fin n, α.1 i : ℕ)) ≤
        h ^ (((2 * p - s.κ + 2 : ℕ) : ℝ) + s.δ) := by
      refine Real.rpow_le_rpow_of_exponent_ge hh hh1 ?_
      have hp'cast : (p' : ℝ) + 1 = ((2 * p - s.κ + 2 : ℕ) : ℝ) :=
        by exact_mod_cast (show p' + 1 = 2 * p - s.κ + 2 by omega)
      linarith [Nat.cast_nonneg (α := ℝ) (∑ i : Fin n, α.1 i)]
    have hterm1 :
        |-((∫ x, g₀ x * s x * monomial α.1 x) -
            puncturedTrapezoidal h (fun x ↦ g₀ x * s x * monomial α.1 x) -
            g₀ 0 * h ^ ((∑ i : Fin n, α.1 i : ℕ) + s.δ) * quadratureConst s α.1)| ≤
          C₁ * h ^ (((2 * p - s.κ + 2 : ℕ) : ℝ) + s.δ) := by
      rw [abs_neg]; exact (hC₁ h hh).trans (mul_le_mul_of_nonneg_left hpow_mono hC₁_pos.le)
    have hterm2 :
        |h ^ ((∑ i : Fin n, α.1 i : ℕ) + s.δ) *
            ∑ η : nonnegGrid n s.κ p,
              coeffMatrix n s.κ p ξ η * (g₀ (h • natVec η.1) - g₀ 0) * limitWeights s p η| ≤
          C₂ * h ^ (((2 * p - s.κ + 2 : ℕ) : ℝ) + s.δ) := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hh.le _)]
      have hsum_le :
          |∑ η : nonnegGrid n s.κ p,
              coeffMatrix n s.κ p ξ η * (g₀ (h • natVec η.1) - g₀ 0) * limitWeights s p η| ≤
            C₂ * h ^ (p' + 1) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun η _ ↦ ?_
        have htay := abs_sub_zero_le_of_vanish ((contDiff_one_sub_radialCutoff n).of_le (by simp))
          (fun γ h1 _ ↦ multiPartialDeriv_one_sub_radialCutoff_eq_zero γ h1) hM₀ (h • natVec η.1)
        rw [norm_smul, Real.norm_of_nonneg hh.le, mul_pow] at htay
        rw [show coeffMatrix n s.κ p ξ η * (g₀ (h • natVec η.1) - g₀ 0) * limitWeights s p η =
          (coeffMatrix n s.κ p ξ η * limitWeights s p η) * (g₀ (h • natVec η.1) - g₀ 0) by ring,
          abs_mul]
        calc _ ≤ |coeffMatrix n s.κ p ξ η * limitWeights s p η| *
                (M₀ * (h ^ (p' + 1) * ‖natVec η.1‖ ^ (p' + 1))) :=
              mul_le_mul_of_nonneg_left htay (abs_nonneg _)
          _ = _ := by ring
      calc h ^ ((∑ i : Fin n, α.1 i : ℕ) + s.δ) * _ ≤ h ^ ((∑ i : Fin n, α.1 i : ℕ) + s.δ) *
              (C₂ * h ^ (p' + 1)) := mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hh.le _)
        _ = C₂ * h ^ ((p' : ℝ) + 1 + s.δ + (∑ i : Fin n, α.1 i : ℕ)) := by
            rw [← Real.rpow_natCast h (p' + 1), mul_left_comm, ← Real.rpow_add hh]
            congr 2; push_cast; ring
        _ ≤ C₂ * h ^ (((2 * p - s.κ + 2 : ℕ) : ℝ) + s.δ) :=
            mul_le_mul_of_nonneg_left hpow_mono hC₂_nn
    have hdiff_eq :
        modifiedTrapezoidal s p (limitWeights s p) h (fun x ↦ g₀ x * monomial α.1 x) -
            ∫ x, g₀ x * s x * monomial α.1 x =
          -((∫ x, g₀ x * s x * monomial α.1 x) -
              puncturedTrapezoidal h (fun x ↦ g₀ x * s x * monomial α.1 x) -
              g₀ 0 * h ^ ((∑ i : Fin n, α.1 i : ℕ) + s.δ) * quadratureConst s α.1) +
            h ^ ((∑ i : Fin n, α.1 i : ℕ) + s.δ) *
              ∑ η : nonnegGrid n s.κ p,
                coeffMatrix n s.κ p ξ η * (g₀ (h • natVec η.1) - g₀ 0) * limitWeights s p η := by
      have hpt0 : puncturedTrapezoidal h (fun x ↦ g₀ x * monomial α.1 x * s x) =
          puncturedTrapezoidal h (fun x ↦ g₀ x * s x * monomial α.1 x) :=
        by congr 1; funext x; ring
      rw [modifiedTrapezoidal_def, hpt0, hcorr_split, hg₀_zero, one_mul]; ring
    change |modifiedTrapezoidal s p (limitWeights s p) h (fun x ↦ g₀ x * monomial α.1 x) -
        ∫ x, g₀ x * s x * monomial α.1 x| ≤ _
    rw [hdiff_eq]
    exact (abs_add_le _ _).trans (by
      calc _ ≤ (C₁ + C₂) * h ^ (((2 * p - s.κ + 2 : ℕ) : ℝ) + s.δ) := by linarith
        _ ≤ (C₁ + C₂ + 1) * h ^ (((2 * p - s.κ + 2 : ℕ) : ℝ) + s.δ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hh.le _))

private lemma quadrature_E1_bound {n N : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : HasPolyDecayDeriv N ψ)
    (hpN : (2 * p - s.κ + 1) + 1 ≤ N)
    (hψ_vanish : ∀ α : Fin n → ℕ, ∑ i : Fin n, α i ≤ 2 * p - s.κ + 1 →
      multiPartialDeriv α ψ 0 = 0) :
    ∃ C₁ ≥ 0, ∀ h : ℝ, 0 < h →
      |correctionTerm s p (limitWeights s p) h ψ| ≤
        C₁ * h ^ (((2 * p - s.κ + 2 : ℕ) : ℝ) + s.δ) := by
  let p' : ℕ := 2 * p - s.κ + 1
  obtain ⟨Mψ, _, hMψ⟩ := hψ.exists_uniform_bound_iteratedFDeriv hpN
  have hM0 : 0 ≤ Mψ := (norm_nonneg _).trans (hMψ 0)
  have hψ0 : ψ 0 = 0 := by simpa using hψ_vanish 0 (by simp)
  let C₁ : ℝ := ∑ η : nonnegGrid n s.κ p,
    |limitWeights s p η| * ∑ β ∈ signOrbit η.1, Mψ * ‖EuclideanSpace.intPoint β‖ ^ (p' + 1)
  refine ⟨C₁, Finset.sum_nonneg fun η _ ↦ mul_nonneg (abs_nonneg _)
    (Finset.sum_nonneg fun β _ ↦ by positivity), fun h hh ↦ ?_⟩
  rw [correctionTerm_def, abs_mul, abs_of_nonneg (Real.rpow_nonneg hh.le _)]
  have hsum_le :
      |∑ η : nonnegGrid n s.κ p, limitWeights s p η *
          ∑ β ∈ signOrbit η.1, oddParitySign s.κ β * ψ (h • EuclideanSpace.intPoint β)| ≤
        C₁ * h ^ (p' + 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun η _ ↦ ?_
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun β _ ↦ ?_
    have htay := abs_sub_zero_le_of_vanish (hψ.contDiff.of_le (by exact_mod_cast hpN))
      (fun γ _ hγ ↦ hψ_vanish γ hγ) hMψ (h • EuclideanSpace.intPoint β)
    rw [hψ0, sub_zero, norm_smul, Real.norm_of_nonneg hh.le, mul_pow] at htay
    rw [abs_mul]
    calc |oddParitySign s.κ β| * |ψ (h • EuclideanSpace.intPoint β)|
        ≤ 1 * (Mψ * (h ^ (p' + 1) * ‖EuclideanSpace.intPoint β‖ ^ (p' + 1))) :=
          mul_le_mul (abs_oddParitySign_le_one s.κ β) htay (abs_nonneg _) zero_le_one
      _ = Mψ * ‖EuclideanSpace.intPoint β‖ ^ (p' + 1) * h ^ (p' + 1) := by ring
  have hp'c : ((p' + 1 : ℕ) : ℝ) = ((2 * p - s.κ + 2 : ℕ) : ℝ) := by
    exact_mod_cast (show p' + 1 = 2 * p - s.κ + 2 by omega)
  calc h ^ s.δ * _ ≤ h ^ s.δ * (C₁ * h ^ (p' + 1)) :=
        mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hh.le _)
    _ = C₁ * h ^ (((2 * p - s.κ + 2 : ℕ) : ℝ) + s.δ) := by
        rw [← Real.rpow_natCast h (p' + 1), mul_left_comm, ← Real.rpow_add hh, hp'c, add_comm]

private lemma quadrature_E3_bound {n N : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (hκp : s.κ ≤ 2 * p) (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    let phiTilde : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ taylorPoly (2 * p - s.κ + 1) φ x * (1 - radialCutoff n x)
    ∃ C₃ ≥ 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      HasPolyDecayDeriv N (fun x ↦ 1 - radialCutoff n x) →
      |modifiedTrapezoidal s p (limitWeights s p) h phiTilde - ∫ x, phiTilde x * s x| ≤
        C₃ * h ^ (((2 * p - s.κ + 2 : ℕ) : ℝ) + s.δ) := by
  intro phiTilde
  let g₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ 1 - radialCutoff n x
  let p' : ℕ := 2 * p - s.κ + 1
  choose Cα hCα_pos hCα using fun α : nonnegGrid n 0 p' ↦ exists_E3_term_bound s p hκp α
  let C₃ : ℝ := ∑ α : nonnegGrid n 0 p', |taylorCoeff φ α.1| * Cα α
  refine ⟨C₃, Finset.sum_nonneg fun α _ ↦ mul_nonneg (abs_nonneg _) (hCα_pos α).le,
    fun h hh hh1 hg₀_dec ↦ ?_⟩
  have hint_eq : ∫ x, phiTilde x * s x =
      ∑ α : nonnegGrid n 0 p', taylorCoeff φ α.1 * ∫ x, g₀ x * s x * monomial α.1 x := by
    have heq : (fun x ↦ phiTilde x * s x) =
        fun x ↦ ∑ α : nonnegGrid n 0 p', taylorCoeff φ α.1 * (g₀ x * s x * monomial α.1 x) := by
      funext x; simp only [phiTilde, g₀, taylorPoly_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun α _ ↦ by ring
    rw [heq, integral_finsetSum _ fun α _ ↦
      (hg₀_dec.integrable_mul_kernel_monomial s α.1).const_mul _]
    exact Finset.sum_congr rfl fun α _ ↦ integral_const_mul _ _
  have hpt_eq : puncturedTrapezoidal h (fun x ↦ phiTilde x * s x) =
      ∑ α : nonnegGrid n 0 p',
        taylorCoeff φ α.1 * puncturedTrapezoidal h (fun x ↦ (g₀ x * monomial α.1 x) * s x) := by
    have heq : (fun β : {β : Fin n → ℤ // β ≠ 0} ↦
          phiTilde (h • EuclideanSpace.intPoint β.1) * s (h • EuclideanSpace.intPoint β.1)) =
        fun β ↦ ∑ α : nonnegGrid n 0 p', taylorCoeff φ α.1 *
          ((g₀ (h • EuclideanSpace.intPoint β.1) * monomial α.1 (h • EuclideanSpace.intPoint β.1)) *
            s (h • EuclideanSpace.intPoint β.1)) := by
      funext β; simp only [phiTilde, g₀, taylorPoly_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun α _ ↦ by ring
    have hsum_α : ∀ α ∈ (Finset.univ : Finset (nonnegGrid n 0 p')),
        Summable fun β : {β : Fin n → ℤ // β ≠ 0} ↦ taylorCoeff φ α.1 *
          ((g₀ (h • EuclideanSpace.intPoint β.1) * monomial α.1 (h • EuclideanSpace.intPoint β.1)) *
            s (h • EuclideanSpace.intPoint β.1)) :=
      fun α _ ↦ ((hg₀_dec.summable_puncturedTrapezoidal s α.1 hh).mul_left
        (taylorCoeff φ α.1)).congr fun β ↦ by
        change taylorCoeff φ α.1 *
          (g₀ (h • EuclideanSpace.intPoint β.1) * s (h • EuclideanSpace.intPoint β.1) *
            monomial α.1 (h • EuclideanSpace.intPoint β.1)) = _; ring
    rw [puncturedTrapezoidal_def, heq, Summable.tsum_finsetSum hsum_α, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [puncturedTrapezoidal_def, tsum_mul_left]; ring
  have hcorr_eq : correctionTerm s p (limitWeights s p) h phiTilde =
      ∑ α : nonnegGrid n 0 p',
        taylorCoeff φ α.1 *
          correctionTerm s p (limitWeights s p) h (fun x ↦ g₀ x * monomial α.1 x) := by
    simp only [correctionTerm_def, phiTilde, g₀, taylorPoly_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  rw [modifiedTrapezoidal_def, hpt_eq, hcorr_eq, hint_eq, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun α _ ↦ ?_
  have heq :
      taylorCoeff φ α.1 * puncturedTrapezoidal h (fun x ↦ g₀ x * monomial α.1 x * s x) +
          taylorCoeff φ α.1 *
            correctionTerm s p (limitWeights s p) h (fun x ↦ g₀ x * monomial α.1 x) -
          taylorCoeff φ α.1 * ∫ x, g₀ x * s x * monomial α.1 x =
        taylorCoeff φ α.1 * (modifiedTrapezoidal s p (limitWeights s p) h
          (fun x ↦ g₀ x * monomial α.1 x) - ∫ x, g₀ x * s x * monomial α.1 x) := by
    rw [modifiedTrapezoidal_def]; ring
  rw [heq, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hCα α h hh hh1) (abs_nonneg _)

private lemma quadrature_ge1_bound {n N : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : HasPolyDecayDeriv N φ) :
    ∃ C_ge1 > 0, ∀ h : ℝ, 1 ≤ h →
      |modifiedTrapezoidal s p (limitWeights s p) h φ - ∫ x, φ x * s x| ≤
        C_ge1 * h ^ (((2 * p - s.κ + 2 : ℕ) : ℝ) + s.δ) := by
  obtain ⟨Cbig, hCbig_pos, hCbig⟩ := hφ.exists_bound_puncturedTrapezoidal_ge_one s 0
  obtain ⟨B₀, hB₀_pos, hB₀⟩ := hφ.decay 0 0 (Nat.zero_le N)
  let C_corr : ℝ := ∑ η : nonnegGrid n s.κ p, |limitWeights s p η| * ∑ _β ∈ signOrbit η.1, B₀
  have hC_corr_nn : 0 ≤ C_corr := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ hB₀_pos.le)
  let C_ge1 : ℝ := Cbig + C_corr + |∫ x, φ x * s x| + 1
  refine ⟨C_ge1, by positivity, fun h hh1 ↦ ?_⟩
  have hh : 0 < h := lt_of_lt_of_le zero_lt_one hh1
  have hT : |puncturedTrapezoidal h (fun x ↦ φ x * s x)| ≤ Cbig := by
    simpa [monomial_zero] using hCbig h hh1
  have hcorr : |correctionTerm s p (limitWeights s p) h φ| ≤ C_corr * h ^ s.δ := by
    rw [correctionTerm_def, abs_mul, abs_of_nonneg (Real.rpow_nonneg hh.le _), mul_comm]
    refine mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun η _ ↦ ?_)) (Real.rpow_nonneg hh.le _)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun β _ ↦ ?_)) (abs_nonneg _)
    have hφx : |φ (h • EuclideanSpace.intPoint β)| ≤ B₀ := by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hB₀ (h • EuclideanSpace.intPoint β)
    rw [abs_mul]
    exact (mul_le_mul (abs_oddParitySign_le_one s.κ β) hφx (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hpow_ge1 : (1 : ℝ) ≤ h ^ (((2 * p - s.κ + 2 : ℕ) : ℝ) + s.δ) :=
    Real.one_le_rpow hh1 (add_nonneg (Nat.cast_nonneg _) s.hδ_pos.le)
  have hpow_mono : h ^ s.δ ≤ h ^ (((2 * p - s.κ + 2 : ℕ) : ℝ) + s.δ) :=
    Real.rpow_le_rpow_of_exponent_le hh1 (by linarith [Nat.cast_nonneg (α := ℝ) (2 * p - s.κ + 2)])
  have htri : |modifiedTrapezoidal s p (limitWeights s p) h φ - ∫ x, φ x * s x| ≤
      Cbig + C_corr * h ^ s.δ + |∫ x, φ x * s x| := by
    rw [modifiedTrapezoidal_def]
    have h1 := abs_sub (puncturedTrapezoidal h (fun x ↦ φ x * s x) +
      correctionTerm s p (limitWeights s p) h φ) (∫ x, φ x * s x)
    have h2 := abs_add_le (puncturedTrapezoidal h (fun x ↦ φ x * s x))
      (correctionTerm s p (limitWeights s p) h φ)
    linarith
  have h1 : Cbig + |∫ x, φ x * s x| ≤
      (Cbig + |∫ x, φ x * s x|) * h ^ (((2 * p - s.κ + 2 : ℕ) : ℝ) + s.δ) :=
    le_mul_of_one_le_right (by positivity) hpow_ge1
  have h2 : C_corr * h ^ s.δ ≤ C_corr * h ^ (((2 * p - s.κ + 2 : ℕ) : ℝ) + s.δ) :=
    mul_le_mul_of_nonneg_left hpow_mono hC_corr_nn
  exact htri.trans (by simp only [C_ge1]; nlinarith)

private lemma mainTheorem_quadrature_of_hasPolyDecayDeriv {n N : ℕ} (s : WeaklySingularKernel n)
    (p : ℕ) (hκp : s.κ ≤ 2 * p) {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : HasPolyDecayDeriv N φ)
    (hN : max (((2 * p - s.κ + 2 : ℕ) : ℝ) + s.δ) (n : ℝ) < N) :
    ∃ C > 0, ∀ h : ℝ, 0 < h →
      |modifiedTrapezoidal s p (limitWeights s p) h φ -
          ∫ x in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))), φ x * s x| ≤
        C * h ^ (((2 * p - s.κ + 2 : ℕ) : ℝ) + s.δ) := by
  let p' : ℕ := 2 * p - s.κ + 1
  have hp'N : p' + 1 ≤ N := by
    have hlt1 : ((2 * p - s.κ + 2 : ℕ) : ℝ) < ((2 * p - s.κ + 2 : ℕ) : ℝ) + s.δ := by
      linarith [s.hδ_pos]
    have hnat : 2 * p - s.κ + 2 < N := by
      exact_mod_cast lt_trans hlt1 (lt_of_le_of_lt (le_max_left _ _) hN)
    omega
  let phiTilde : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ taylorPoly p' φ x * (1 - radialCutoff n x)
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ φ x - phiTilde x
  obtain ⟨hphiTilde, hψ, hψ_vanish⟩ := taylorPoly_approx_properties p' hp'N hφ
  obtain ⟨C₁, hC₁_nn, hE₁⟩ := quadrature_E1_bound s p hψ hp'N hψ_vanish
  have hp'cast : (p' : ℝ) + 1 = ((2 * p - s.κ + 2 : ℕ) : ℝ) := by
    exact_mod_cast (show p' + 1 = 2 * p - s.κ + 2 by omega)
  have hN' : max ((p' : ℝ) + 1 + s.δ + (∑ i : Fin n, (0 : Fin n → ℕ) i : ℕ)) (n : ℝ) < N := by
    simpa [hp'cast] using hN
  obtain ⟨C₂, hC₂_pos, hE₂_raw⟩ :=
    hψ.secondMainTheorem s 0 hN' (fun γ _ hγ ↦ hψ_vanish γ hγ)
  have hψ0 : ψ 0 = 0 := by simpa [ψ, phiTilde] using hψ_vanish 0 (by simp)
  obtain ⟨C₃, hC₃_nn, hE₃⟩ := quadrature_E3_bound (N := N) s p hκp φ
  obtain ⟨C_ge1, hC_ge1_pos, hge1⟩ := quadrature_ge1_bound s p hφ
  refine ⟨max (C₁ + C₂ + C₃) C_ge1, by positivity, fun h hh ↦ ?_⟩
  rw [setIntegral_compl_zero_mul_kernel]
  by_cases hh1 : h ≤ 1
  · have hg₀_dec : HasPolyDecayDeriv N (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 - radialCutoff n x) :=
      HasPolyDecayDeriv.of_contDiff_hasCompactSupport
        ((contDiff_one_sub_radialCutoff n).of_le (by simp))
        (hasCompactSupport_one_sub_radialCutoff n)
    have hint_split : ∫ x, φ x * s x = (∫ x, ψ x * s x) + (∫ x, phiTilde x * s x) := by
      have hi1 : Integrable (fun x ↦ ψ x * s x) volume := by
        simpa [ψ, phiTilde, monomial_zero] using hψ.integrable_mul_kernel_monomial s 0
      have hi2 : Integrable (fun x ↦ phiTilde x * s x) volume := by
        simpa [phiTilde, monomial_zero] using hphiTilde.integrable_mul_kernel_monomial s 0
      rw [← integral_add hi1 hi2]; congr 1; funext x; simp only [ψ]; ring
    have hpt_split : puncturedTrapezoidal h (fun x ↦ φ x * s x) =
        puncturedTrapezoidal h (fun x ↦ ψ x * s x) +
          puncturedTrapezoidal h (fun x ↦ phiTilde x * s x) := by
      have hs1 : Summable fun β : {β : Fin n → ℤ // β ≠ 0} ↦
          ψ (h • EuclideanSpace.intPoint β.1) * s (h • EuclideanSpace.intPoint β.1) := by
        simpa [ψ, phiTilde, monomial_zero] using hψ.summable_puncturedTrapezoidal s 0 hh
      have hs2 : Summable fun β : {β : Fin n → ℤ // β ≠ 0} ↦
          phiTilde (h • EuclideanSpace.intPoint β.1) * s (h • EuclideanSpace.intPoint β.1) := by
        simpa [phiTilde, monomial_zero] using hphiTilde.summable_puncturedTrapezoidal s 0 hh
      rw [puncturedTrapezoidal_def, puncturedTrapezoidal_def, puncturedTrapezoidal_def,
        ← mul_add, ← hs1.tsum_add hs2]
      congr 2; funext β; simp only [ψ]; ring
    have hcorr_split : correctionTerm s p (limitWeights s p) h φ =
        correctionTerm s p (limitWeights s p) h ψ +
          correctionTerm s p (limitWeights s p) h phiTilde := by
      rw [correctionTerm_def, correctionTerm_def, correctionTerm_def, ← mul_add,
        ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun β _ ↦ by simp only [ψ]; ring
    have htotal : modifiedTrapezoidal s p (limitWeights s p) h φ - ∫ x, φ x * s x =
        correctionTerm s p (limitWeights s p) h ψ +
          (puncturedTrapezoidal h (fun x ↦ ψ x * s x) - ∫ x, ψ x * s x) +
          (modifiedTrapezoidal s p (limitWeights s p) h phiTilde - ∫ x, phiTilde x * s x) := by
      rw [modifiedTrapezoidal_def, modifiedTrapezoidal_def, hpt_split, hcorr_split, hint_split]
      ring
    have h2 : |puncturedTrapezoidal h (fun x ↦ ψ x * s x) - ∫ x, ψ x * s x| ≤
        C₂ * h ^ (((2 * p - s.κ + 2 : ℕ) : ℝ) + s.δ) := by
      have hraw := hE₂_raw h hh
      have hψeq0 : φ 0 - taylorPoly p' φ 0 * (1 - radialCutoff n 0) = ψ 0 := rfl
      rw [hψeq0, hψ0, zero_mul, zero_mul, sub_zero, abs_sub_comm] at hraw
      simp_rw [monomial_zero, mul_one, Pi.zero_apply, Finset.sum_const_zero, Nat.cast_zero,
        add_zero] at hraw
      rw [hp'cast] at hraw
      exact hraw
    rw [htotal]
    have htri1 := abs_add_le
      (correctionTerm s p (limitWeights s p) h ψ +
        (puncturedTrapezoidal h (fun x ↦ ψ x * s x) - ∫ x, ψ x * s x))
      (modifiedTrapezoidal s p (limitWeights s p) h phiTilde - ∫ x, phiTilde x * s x)
    have htri2 := abs_add_le
      (correctionTerm s p (limitWeights s p) h ψ)
      (puncturedTrapezoidal h (fun x ↦ ψ x * s x) - ∫ x, ψ x * s x)
    have h1 := hE₁ h hh; have h3 := hE₃ h hh hh1 hg₀_dec
    have hpow_nn : 0 ≤ h ^ (((2 * p - s.κ + 2 : ℕ) : ℝ) + s.δ) := Real.rpow_nonneg hh.le _
    exact (htri1.trans (by linarith)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_nn)
  · exact (hge1 h (le_of_not_ge hh1)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hh.le _))

/-- Quadrature error bound `|Q_h^p[φ · s] - ∫_{ℝⁿ \ {0}} φ s| ≤ C h^(2p - κ + 2 + δ)` for
compactly supported `C^N` test functions `φ` with `N > max (2p - κ + 2 + δ) n`, holding for all
`h > 0`. -/
theorem mainTheorem_quadrature_compact {n N : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (hκp : s.κ ≤ 2 * p) {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_cd : ContDiff ℝ N φ)
    (hφ_supp : HasCompactSupport φ)
    (hN : max (2 * (p : ℝ) - (s.κ : ℝ) + 2 + s.δ) (n : ℝ) < N) :
    ∃ C > 0, ∀ h : ℝ, 0 < h →
      |modifiedTrapezoidal s p (limitWeights s p) h φ -
          ∫ x in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))), φ x * s x| ≤
        C * h ^ (2 * (p : ℝ) - (s.κ : ℝ) + 2 + s.δ) := by
  have hexp : ((2 * p - s.κ + 2 : ℕ) : ℝ) = 2 * (p : ℝ) - (s.κ : ℝ) + 2 := by
    rw [Nat.cast_add, Nat.cast_sub hκp]; push_cast; ring
  have hN' : max (((2 * p - s.κ + 2 : ℕ) : ℝ) + s.δ) (n : ℝ) < N := by rwa [hexp]
  obtain ⟨C, hCpos, hC⟩ := mainTheorem_quadrature_of_hasPolyDecayDeriv s p hκp
    (HasPolyDecayDeriv.of_contDiff_hasCompactSupport hφ_cd hφ_supp) hN'
  exact ⟨C, hCpos, fun h hh ↦ by simpa [hexp] using hC h hh⟩

/-- Quadrature error bound `|Q_h^p[φ · s] - ∫_{ℝⁿ \ {0}} φ s| ≤ C h^(2p - κ + 2 + δ)` for
Schwartz test functions `φ`, holding for all `h > 0`. -/
theorem mainTheorem_quadrature_schwartz {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    (hκp : s.κ ≤ 2 * p) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    ∃ C > 0, ∀ h : ℝ, 0 < h →
      |modifiedTrapezoidal s p (limitWeights s p) h φ -
          ∫ x in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))), φ x * s x| ≤
        C * h ^ (2 * (p : ℝ) - (s.κ : ℝ) + 2 + s.δ) := by
  have hexp : ((2 * p - s.κ + 2 : ℕ) : ℝ) = 2 * (p : ℝ) - (s.κ : ℝ) + 2 := by
    rw [Nat.cast_add, Nat.cast_sub hκp]; push_cast; ring
  let N : ℕ := Nat.floor (max (((2 * p - s.κ + 2 : ℕ) : ℝ) + s.δ) (n : ℝ)) + 1
  have hN : max (((2 * p - s.κ + 2 : ℕ) : ℝ) + s.δ) (n : ℝ) < N := by
    simp only [N, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
  obtain ⟨C, hCpos, hC⟩ :=
    mainTheorem_quadrature_of_hasPolyDecayDeriv s p hκp (HasPolyDecayDeriv.of_schwartz N φ) hN
  exact ⟨C, hCpos, fun h hh ↦ by simpa [hexp] using hC h hh⟩

private lemma eventually_exact_monomials_iff_weightsAtStep {n : ℕ} (s : WeaklySingularKernel n)
    (p : ℕ) (hκp : s.κ ≤ 2 * p) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ))
    (hg_symm : IsRadiallySymmetric g) (hg0 : g 0 = 1)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ 2 * p - s.κ + 1 →
      multiPartialDeriv α g 0 = 0) :
    ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ w : nonnegGrid n s.κ p → ℝ,
      (∀ ξ : nonnegGrid n s.κ p,
          ∫ x, g x * s x * monomial (shiftedExponent s.κ ξ.1) x =
            modifiedTrapezoidal s p w h (fun x ↦ g x * monomial (shiftedExponent s.κ ξ.1) x)) ↔
        w = weightsAtStep s p g h := by
  obtain ⟨h₀, hh₀, _, _, hC⟩ := mainTheorem_weights_convergence s p hκp g hg_symm hg0 hg_vanish
  filter_upwards [Ioo_mem_nhdsGT hh₀] with h hh
  exact (hC h hh.1 hh.2).2.2.1

/-- Main convergence and accuracy theorem for the modified trapezoidal rule on compactly supported
`C^N` functions `φ` with `N > max (2p - κ + 2 + δ) n`. -/
theorem mainTheorem_compact {n N : ℕ} (s : WeaklySingularKernel n) (p : ℕ) (hκp : s.κ ≤ 2 * p)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_cd : ContDiff ℝ N φ)
    (hφ_supp : HasCompactSupport φ)
    (hN : max (2 * (p : ℝ) - (s.κ : ℝ) + 2 + s.δ) (n : ℝ) < N)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (hg_symm : IsRadiallySymmetric g) (hg0 : g 0 = 1)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ 2 * p - s.κ + 1 →
      multiPartialDeriv α g 0 = 0) :
    (∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ w : nonnegGrid n s.κ p → ℝ,
        (∀ ξ : nonnegGrid n s.κ p,
            ∫ x, g x * s x * monomial (shiftedExponent s.κ ξ.1) x =
              modifiedTrapezoidal s p w h (fun x ↦ g x * monomial (shiftedExponent s.κ ξ.1) x)) ↔
          w = weightsAtStep s p g h) ∧
      (fun h ↦ WithLp.toLp 2 (weightsAtStep s p g h - limitWeights s p))
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ (2 * (p : ℝ) - (s.κ : ℝ) + 2)) ∧
      ∃ C > 0, ∀ h : ℝ, 0 < h →
        |modifiedTrapezoidal s p (limitWeights s p) h φ -
            ∫ x in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))), φ x * s x| ≤
          C * h ^ (2 * (p : ℝ) - (s.κ : ℝ) + 2 + s.δ) :=
  ⟨eventually_exact_monomials_iff_weightsAtStep s p hκp g hg_symm hg0 hg_vanish,
    isBigO_weightsAtStep_sub_limitWeights s p hκp g hg0 hg_vanish,
    mainTheorem_quadrature_compact s p hκp hφ_cd hφ_supp hN⟩

/-- Main convergence and accuracy theorem for the modified trapezoidal rule on Schwartz
functions `φ`. -/
theorem mainTheorem_schwartz {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ) (hκp : s.κ ≤ 2 * p)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (hg_symm : IsRadiallySymmetric g) (hg0 : g 0 = 1)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ 2 * p - s.κ + 1 →
      multiPartialDeriv α g 0 = 0) :
    (∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ w : nonnegGrid n s.κ p → ℝ,
        (∀ ξ : nonnegGrid n s.κ p,
            ∫ x, g x * s x * monomial (shiftedExponent s.κ ξ.1) x =
              modifiedTrapezoidal s p w h (fun x ↦ g x * monomial (shiftedExponent s.κ ξ.1) x)) ↔
          w = weightsAtStep s p g h) ∧
      (fun h ↦ WithLp.toLp 2 (weightsAtStep s p g h - limitWeights s p))
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ (2 * (p : ℝ) - (s.κ : ℝ) + 2)) ∧
      ∃ C > 0, ∀ h : ℝ, 0 < h →
        |modifiedTrapezoidal s p (limitWeights s p) h φ -
            ∫ x in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))), φ x * s x| ≤
          C * h ^ (2 * (p : ℝ) - (s.κ : ℝ) + 2 + s.δ) :=
  ⟨eventually_exact_monomials_iff_weightsAtStep s p hκp g hg_symm hg0 hg_vanish,
    isBigO_weightsAtStep_sub_limitWeights s p hκp g hg0 hg_vanish,
    mainTheorem_quadrature_schwartz s p hκp φ⟩

/-- Unified main convergence and accuracy theorem for the modified trapezoidal rule covering both
compactly supported `C^N` functions (`N > max (2p - κ + 2 + δ) n`) and Schwartz functions. -/
theorem mainTheorem {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ) (hκp : s.κ ≤ 2 * p)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : (∃ N : ℕ, max (2 * (p : ℝ) - (s.κ : ℝ) + 2 + s.δ) (n : ℝ) < N ∧
        ContDiff ℝ N φ ∧ HasCompactSupport φ) ∨
      (∃ φ' : 𝓢(EuclideanSpace ℝ (Fin n), ℝ), (φ' : EuclideanSpace ℝ (Fin n) → ℝ) = φ))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (hg_symm : IsRadiallySymmetric g) (hg0 : g 0 = 1)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ 2 * p - s.κ + 1 →
      multiPartialDeriv α g 0 = 0) :
    (∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ w : nonnegGrid n s.κ p → ℝ,
        (∀ ξ : nonnegGrid n s.κ p,
            ∫ x, g x * s x * monomial (shiftedExponent s.κ ξ.1) x =
              modifiedTrapezoidal s p w h (fun x ↦ g x * monomial (shiftedExponent s.κ ξ.1) x)) ↔
          w = weightsAtStep s p g h) ∧
      (fun h ↦ WithLp.toLp 2 (weightsAtStep s p g h - limitWeights s p))
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ (2 * (p : ℝ) - (s.κ : ℝ) + 2)) ∧
      ∃ C > 0, ∀ h : ℝ, 0 < h →
        |modifiedTrapezoidal s p (limitWeights s p) h φ -
            ∫ x in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))), φ x * s x| ≤
          C * h ^ (2 * (p : ℝ) - (s.κ : ℝ) + 2 + s.δ) := by
  refine ⟨eventually_exact_monomials_iff_weightsAtStep s p hκp g hg_symm hg0 hg_vanish,
    isBigO_weightsAtStep_sub_limitWeights s p hκp g hg0 hg_vanish, ?_⟩
  rcases hφ with ⟨N, hN, hφ_cd, hφ_supp⟩ | ⟨φ', rfl⟩
  · exact mainTheorem_quadrature_compact s p hκp hφ_cd hφ_supp hN
  · exact mainTheorem_quadrature_schwartz s p hκp φ'

end QuadratureAccuracy

section TaylorExpansionRhs

private lemma rhsVec_sub_taylor_bound {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {M N : ℕ} (hf : HasPolyDecayDeriv N f)
    (hf0 : f 0 = 0) (hf_vanish : ∀ γ : Fin n → ℕ, ∑ i, γ i ≤ M → multiPartialDeriv γ f 0 = 0)
    (hN : max ((M : ℝ) + 1 + s.δ + (2 * p - s.κ : ℕ)) (n : ℝ) < N) :
    ∃ C > 0, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ ξ : nonnegGrid n s.κ p,
      |rhsVec s p f h ξ| ≤ C * h ^ (M + 1) := by
  have hsingle : ∀ ξ : nonnegGrid n s.κ p, ∃ Cξ > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      |rhsVec s p f h ξ| ≤ Cξ * h ^ (M + 1) := fun ξ ↦ by
    have hl1 : ∑ i : Fin n, shiftedExponent s.κ ξ.1 i ≤ 2 * p - s.κ := by
      have := (l1Norm_shiftedExponent ξ.2 s.hκ).2; have := (mem_nonnegGrid.mp ξ.2).1
      rw [← l1Norm_def]; omega
    have hNξ : max ((M : ℝ) + 1 + s.δ + (∑ i : Fin n, shiftedExponent s.κ ξ.1 i : ℕ)) (n : ℝ) < N :=
      lt_of_le_of_lt (max_le_max_right _ (by gcongr)) hN
    obtain ⟨Cξ, hCξ_pos, hCξ⟩ :=
      hf.secondMainTheorem s (shiftedExponent s.κ ξ.1) hNξ (fun γ _ hγ ↦ hf_vanish γ hγ)
    refine ⟨Cξ, hCξ_pos, fun h hh _ ↦ ?_⟩
    have h1 := hCξ h hh; rw [hf0, zero_mul, zero_mul, sub_zero] at h1
    have hpow_pos : 0 < h ^ (2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ) :=
      Real.rpow_pos_of_pos hh _
    have hexp : 2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ =
        ((∑ i : Fin n, shiftedExponent s.κ ξ.1 i : ℕ) : ℝ) + s.δ := by
      rw [← l1Norm_def, cast_l1Norm_shiftedExponent ξ.2 s.hκ]
    have hsplit : h ^ ((M : ℝ) + 1 + s.δ + (∑ i : Fin n, shiftedExponent s.κ ξ.1 i : ℕ)) =
        h ^ (2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ) * h ^ (M + 1) := by
      rw [← Real.rpow_natCast h (M + 1), ← Real.rpow_add hh, hexp]; congr 1; push_cast; ring
    rw [rhsVec_apply, abs_mul, abs_one_div, abs_of_pos hpow_pos, one_div]
    calc (h ^ (2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ))⁻¹ * _
        ≤ (h ^ (2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ))⁻¹ *
            (Cξ * h ^ ((M : ℝ) + 1 + s.δ + (∑ i : Fin n, shiftedExponent s.κ ξ.1 i : ℕ))) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hpow_pos.le)
      _ = Cξ * h ^ (M + 1) := by rw [hsplit]; field_simp [hpow_pos.ne']
  choose Cfn hCfn_pos hCfn using hsingle
  refine ⟨(∑ ξ : nonnegGrid n s.κ p, Cfn ξ) + 1,
    by linarith [Finset.sum_nonneg (fun ξ (_ : ξ ∈ Finset.univ) ↦ (hCfn_pos ξ).le)],
    fun h hh hh1 ξ ↦ (hCfn ξ h hh hh1).trans (mul_le_mul_of_nonneg_right
      (by linarith [Finset.single_le_sum (fun η _ ↦ (hCfn_pos η).le) (Finset.mem_univ ξ)])
      (pow_nonneg hh.le _))⟩

private lemma rhsVec_monomial_cutoff_taylor_bound {n : ℕ} (s : WeaklySingularKernel n) (p : ℕ)
    {M N : ℕ} (β : Fin n → ℕ) (hβM : ∑ i : Fin n, β i ≤ M)
    (hN : max ((M : ℝ) + 1 + s.δ + (2 * p - s.κ + M : ℕ)) (n : ℝ) < N) :
    ∃ C > 0, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ ξ : nonnegGrid n s.κ p,
      |rhsVec s p (fun x ↦ (1 - radialCutoff n x) * monomial β x) h ξ -
          quadratureConst s (shiftedExponent s.κ ξ.1 + β) * h ^ (∑ i : Fin n, β i)| ≤
        C * h ^ (M + 1) := by
  let g₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ 1 - radialCutoff n x
  have hsingle : ∀ ξ : nonnegGrid n s.κ p, ∃ Cξ > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      |rhsVec s p (fun x ↦ g₀ x * monomial β x) h ξ -
          quadratureConst s (shiftedExponent s.κ ξ.1 + β) * h ^ (∑ i : Fin n, β i)| ≤
        Cξ * h ^ (M + 1) := fun ξ ↦ by
    have hl1 : ∑ i : Fin n, (shiftedExponent s.κ ξ.1 + β) i ≤ 2 * p - s.κ + M := by
      have := (l1Norm_shiftedExponent ξ.2 s.hκ).2; have := (mem_nonnegGrid.mp ξ.2).1
      simp only [Pi.add_apply, Finset.sum_add_distrib]; rw [← l1Norm_def]; omega
    have hNξ : max ((M : ℝ) + 1 + s.δ +
        (∑ i : Fin n, (shiftedExponent s.κ ξ.1 + β) i : ℕ)) (n : ℝ) < N :=
      lt_of_le_of_lt (max_le_max_right _ (by gcongr)) hN
    obtain ⟨Cξ, hCξ_pos, hCξ⟩ := secondMainTheorem_compact (N := N) (p := M)
      ((contDiff_one_sub_radialCutoff n).of_le (by simp))
      (hasCompactSupport_one_sub_radialCutoff n) s (shiftedExponent s.κ ξ.1 + β) hNξ
      (fun γ h1 _ ↦ multiPartialDeriv_one_sub_radialCutoff_eq_zero γ h1)
    refine ⟨Cξ, hCξ_pos, fun h hh hh1 ↦ ?_⟩
    have h1 := hCξ h hh; have hg₀0 : (1 : ℝ) - radialCutoff n 0 = 1 := by simp [radialCutoff_zero]
    have hmon_mul : ∀ x : EuclideanSpace ℝ (Fin n),
        (g₀ x * monomial β x) * s x * monomial (shiftedExponent s.κ ξ.1) x =
          g₀ x * s x * monomial (shiftedExponent s.κ ξ.1 + β) x := fun x ↦ by
      simp only [monomial_def, Pi.add_apply, pow_add, Finset.prod_mul_distrib]; ring
    have hpow_pos : 0 < h ^ (2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ) :=
      Real.rpow_pos_of_pos hh _
    have hexp : 2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ =
        ((∑ i : Fin n, shiftedExponent s.κ ξ.1 i : ℕ) : ℝ) + s.δ := by
      rw [← l1Norm_def, cast_l1Norm_shiftedExponent ξ.2 s.hκ]
    have hexp_sum : ((∑ i : Fin n, (shiftedExponent s.κ ξ.1 + β) i : ℕ) : ℝ) + s.δ =
        2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ + (∑ i : Fin n, β i : ℕ) := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, Nat.cast_add]; linarith [hexp]
    have hsplit : h ^ ((M : ℝ) + 1 + s.δ + (∑ i : Fin n, (shiftedExponent s.κ ξ.1 + β) i : ℕ)) =
        h ^ (2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ) * h ^ (M + 1 + ∑ i : Fin n, β i) := by
      rw [← Real.rpow_natCast h (M + 1 + ∑ i : Fin n, β i), ← Real.rpow_add hh]
      congr 1; push_cast at hexp_sum ⊢; linarith
    have hrhs : rhsVec s p (fun x ↦ g₀ x * monomial β x) h ξ -
          quadratureConst s (shiftedExponent s.κ ξ.1 + β) * h ^ (∑ i : Fin n, β i) =
        (h ^ (2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ))⁻¹ *
          ((∫ x, g₀ x * s x * monomial (shiftedExponent s.κ ξ.1 + β) x) -
            puncturedTrapezoidal h (fun x ↦ g₀ x * s x * monomial (shiftedExponent s.κ ξ.1 + β) x) -
            (1 - radialCutoff n 0) *
              h ^ ((∑ i : Fin n, (shiftedExponent s.κ ξ.1 + β) i : ℕ) + s.δ) *
              quadratureConst s (shiftedExponent s.κ ξ.1 + β)) := by
      rw [rhsVec_apply, hg₀0, one_mul, hexp_sum,
        Real.rpow_add hh (2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ) (∑ i : Fin n, β i : ℕ),
        Real.rpow_natCast]
      simp_rw [hmon_mul]; field_simp [hpow_pos.ne']
    rw [hrhs, abs_mul, abs_of_pos (inv_pos.2 hpow_pos)]
    calc (h ^ (2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ))⁻¹ * _
        ≤ (h ^ (2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ))⁻¹ *
            (Cξ * h ^ ((M : ℝ) + 1 + s.δ +
              (∑ i : Fin n, (shiftedExponent s.κ ξ.1 + β) i : ℕ))) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hpow_pos.le)
      _ = Cξ * h ^ (M + 1 + ∑ i : Fin n, β i) := by rw [hsplit]; field_simp [hpow_pos.ne']
      _ ≤ Cξ * h ^ (M + 1) := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hh.le hh1 (by omega)) hCξ_pos.le
  choose Cfn hCfn_pos hCfn using hsingle
  refine ⟨(∑ ξ : nonnegGrid n s.κ p, Cfn ξ) + 1,
    by linarith [Finset.sum_nonneg (fun ξ (_ : ξ ∈ Finset.univ) ↦ (hCfn_pos ξ).le)],
    fun h hh hh1 ξ ↦ (hCfn ξ h hh hh1).trans (mul_le_mul_of_nonneg_right
      (by linarith [Finset.single_le_sum (fun η _ ↦ (hCfn_pos η).le) (Finset.mem_univ ξ)])
      (pow_nonneg hh.le _))⟩

private lemma rhsVec_taylor_split {n : ℕ} (s : WeaklySingularKernel n) (p M N : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (hg₀_dec : HasPolyDecayDeriv N (fun x ↦ 1 - radialCutoff n x))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : HasPolyDecayDeriv N ψ)
    (hψ_eq : ψ = fun x ↦ g x - taylorPoly M g x * (1 - radialCutoff n x))
    {h : ℝ} (hh : 0 < h) (ξ : nonnegGrid n s.κ p) :
    rhsVec s p g h ξ = rhsVec s p ψ h ξ + ∑ β : nonnegGrid n 0 M,
      taylorCoeff g β.1 * rhsVec s p (fun x ↦ (1 - radialCutoff n x) * monomial β.1 x) h ξ := by
  let g₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ 1 - radialCutoff n x
  have heq_fn : (fun x ↦ g x * s x * monomial (shiftedExponent s.κ ξ.1) x) =
      fun x ↦ ψ x * s x * monomial (shiftedExponent s.κ ξ.1) x +
        ∑ β : nonnegGrid n 0 M, taylorCoeff g β.1 *
          ((g₀ x * monomial β.1 x) * s x * monomial (shiftedExponent s.κ ξ.1) x) := by
    funext x
    have hprod : taylorPoly M g x * g₀ x * (s x * monomial (shiftedExponent s.κ ξ.1) x) =
        ∑ β : nonnegGrid n 0 M, taylorCoeff g β.1 *
          (g₀ x * monomial β.1 x * s x * monomial (shiftedExponent s.κ ξ.1) x) := by
      rw [taylorPoly_apply, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun β _ ↦ by ring
    have hsub : g x * s x * monomial (shiftedExponent s.κ ξ.1) x =
        (g x - taylorPoly M g x * g₀ x) * s x * monomial (shiftedExponent s.κ ξ.1) x +
          taylorPoly M g x * g₀ x * (s x * monomial (shiftedExponent s.κ ξ.1) x) := by ring
    rw [hsub, hprod]; simp [hψ_eq, g₀]
  have hiψ := hψ.integrable_mul_kernel_monomial s (shiftedExponent s.κ ξ.1)
  have hiβ : ∀ β ∈ (Finset.univ : Finset (nonnegGrid n 0 M)),
      Integrable (fun x ↦ taylorCoeff g β.1 *
        ((g₀ x * monomial β.1 x) * s x * monomial (shiftedExponent s.κ ξ.1) x)) volume :=
    fun β _ ↦ ((hg₀_dec.integrable_mul_kernel_monomial s
      (shiftedExponent s.κ ξ.1 + β.1)).const_mul (taylorCoeff g β.1)).congr (.of_forall fun x ↦ by
        simp only [monomial_def, Pi.add_apply, pow_add, Finset.prod_mul_distrib]; ring)
  have hint_g : ∫ x, g x * s x * monomial (shiftedExponent s.κ ξ.1) x =
      (∫ x, ψ x * s x * monomial (shiftedExponent s.κ ξ.1) x) +
        ∑ β : nonnegGrid n 0 M, taylorCoeff g β.1 *
          ∫ x, (g₀ x * monomial β.1 x) * s x * monomial (shiftedExponent s.κ ξ.1) x := by
    have hint1 : ∫ x, g x * s x * monomial (shiftedExponent s.κ ξ.1) x =
        ∫ x, (ψ x * s x * monomial (shiftedExponent s.κ ξ.1) x +
          (∑ β : nonnegGrid n 0 M, fun y ↦ taylorCoeff g β.1 *
            ((g₀ y * monomial β.1 y) * s y * monomial (shiftedExponent s.κ ξ.1) y)) x) := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simpa [Finset.sum_apply] using congrFun heq_fn x
    rw [hint1, integral_add hiψ (integrable_finsetSum' _ hiβ)]
    simp only [Finset.sum_apply]; rw [integral_finsetSum _ hiβ]
    congr 1; exact Finset.sum_congr rfl fun β _ ↦ integral_const_mul _ _
  have hsψ := hψ.summable_puncturedTrapezoidal s (shiftedExponent s.κ ξ.1) hh
  have hsβ : ∀ β ∈ (Finset.univ : Finset (nonnegGrid n 0 M)),
      Summable fun γ : {γ : Fin n → ℤ // γ ≠ 0} ↦ taylorCoeff g β.1 *
        ((g₀ (h • EuclideanSpace.intPoint γ.1) * monomial β.1 (h • EuclideanSpace.intPoint γ.1)) *
          s (h • EuclideanSpace.intPoint γ.1) *
            monomial (shiftedExponent s.κ ξ.1) (h • EuclideanSpace.intPoint γ.1)) :=
    fun β _ ↦ ((hg₀_dec.summable_puncturedTrapezoidal s (shiftedExponent s.κ ξ.1 + β.1) hh).mul_left
      (taylorCoeff g β.1)).congr fun γ ↦ by
        simp only [monomial_def, Pi.add_apply, pow_add, Finset.prod_mul_distrib]; ring
  have hpt_g : puncturedTrapezoidal h (fun x ↦ g x * s x * monomial (shiftedExponent s.κ ξ.1) x) =
      puncturedTrapezoidal h (fun x ↦ ψ x * s x * monomial (shiftedExponent s.κ ξ.1) x) +
        ∑ β : nonnegGrid n 0 M, taylorCoeff g β.1 * puncturedTrapezoidal h
          (fun x ↦ (g₀ x * monomial β.1 x) * s x * monomial (shiftedExponent s.κ ξ.1) x) := by
    have hcongr_pt : (∑' γ : {γ : Fin n → ℤ // γ ≠ 0},
          g (h • EuclideanSpace.intPoint γ.1) * s (h • EuclideanSpace.intPoint γ.1) *
            monomial (shiftedExponent s.κ ξ.1) (h • EuclideanSpace.intPoint γ.1)) =
        ∑' γ : {γ : Fin n → ℤ // γ ≠ 0},
          (ψ (h • EuclideanSpace.intPoint γ.1) * s (h • EuclideanSpace.intPoint γ.1) *
              monomial (shiftedExponent s.κ ξ.1) (h • EuclideanSpace.intPoint γ.1) +
            ∑ β : nonnegGrid n 0 M, taylorCoeff g β.1 *
              ((g₀ (h • EuclideanSpace.intPoint γ.1) *
                  monomial β.1 (h • EuclideanSpace.intPoint γ.1)) *
                s (h • EuclideanSpace.intPoint γ.1) *
                  monomial (shiftedExponent s.κ ξ.1) (h • EuclideanSpace.intPoint γ.1))) :=
      tsum_congr fun γ ↦ congrFun heq_fn (h • EuclideanSpace.intPoint γ.1)
    rw [puncturedTrapezoidal_def, puncturedTrapezoidal_def, hcongr_pt,
      Summable.tsum_add hsψ (summable_sum hsβ), Summable.tsum_finsetSum hsβ,
      mul_add, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [puncturedTrapezoidal_def, tsum_mul_left]; ring
  rw [rhsVec_apply, hint_g, hpt_g, rhsVec_apply]
  have hsum_rhs : ∑ β : nonnegGrid n 0 M,
      taylorCoeff g β.1 * rhsVec s p (fun x ↦ g₀ x * monomial β.1 x) h ξ =
      (1 / h ^ (2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ)) *
          (∑ β : nonnegGrid n 0 M, taylorCoeff g β.1 *
            ∫ x, g₀ x * monomial β.1 x * s x * monomial (shiftedExponent s.κ ξ.1) x) -
        (1 / h ^ (2 * (l1Norm ξ.1 : ℝ) - (s.κ : ℝ) + s.δ)) *
          (∑ β : nonnegGrid n 0 M, taylorCoeff g β.1 *
            puncturedTrapezoidal h
              (fun x ↦ g₀ x * monomial β.1 x * s x * monomial (shiftedExponent s.κ ξ.1) x)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [rhsVec_apply]; ring
  rw [hsum_rhs]; ring

private lemma rhsVec_taylor_poly_eq {n : ℕ} (s : WeaklySingularKernel n) (p k : ℕ)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (hg0 : g 0 = 1)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ 2 * p - s.κ + 1 →
      multiPartialDeriv α g 0 = 0)
    (h : ℝ) (ξ : nonnegGrid n s.κ p) :
    let m₀ : ℕ := (2 * p - s.κ + 3) / 2
    let M : ℕ := 2 * (m₀ + k) + 1
    let A : ℕ → nonnegGrid n s.κ p → ℝ := fun j ξ ↦ ∑ β : nonnegGrid n 0 M,
      if ∑ i : Fin n, β.1 i = 2 * (m₀ + j) then
        taylorCoeff g β.1 * quadratureConst s (shiftedExponent s.κ ξ.1 + β.1) else 0
    limitRhsVec s p ξ + ∑ j ∈ Finset.range (k + 1), A j ξ * h ^ (2 * (m₀ + j)) =
      ∑ β : nonnegGrid n 0 M, taylorCoeff g β.1 *
        (quadratureConst s (shiftedExponent s.κ ξ.1 + β.1) * h ^ (∑ i : Fin n, β.1 i)) := by
  intro m₀ M A
  have hzero_mem : (0 : Fin n → ℕ) ∈ nonnegGrid n 0 M :=
    mem_nonnegGrid.mpr ⟨by simp [l1Norm_def], fun _ h0 ↦ absurd h0 (Nat.not_lt_zero _)⟩
  have hterm_eq : ∀ β : nonnegGrid n 0 M,
      taylorCoeff g β.1 *
          (quadratureConst s (shiftedExponent s.κ ξ.1 + β.1) * h ^ (∑ i : Fin n, β.1 i)) =
        (if β.1 = 0 then limitRhsVec s p ξ else 0) + ∑ j ∈ Finset.range (k + 1),
          if ∑ i : Fin n, β.1 i = 2 * (m₀ + j) then
            taylorCoeff g β.1 *
              quadratureConst s (shiftedExponent s.κ ξ.1 + β.1) * h ^ (2 * (m₀ + j))
          else 0 := fun β ↦ by
    by_cases hβ0 : β.1 = 0
    · simp [hβ0, hg0, limitRhsVec_apply, show ∀ j, ¬(0 = 2 * (m₀ + j)) from fun j ↦ by omega]
    · have hβ_ge1 : 1 ≤ ∑ i : Fin n, β.1 i := by
        by_contra hlt; apply hβ0; ext i
        exact Finset.sum_eq_zero_iff.1 (by omega : ∑ j, β.1 j = 0) i (Finset.mem_univ i)
      by_cases hsmall : ∑ i : Fin n, β.1 i ≤ 2 * p - s.κ + 1
      · have htc0 : taylorCoeff g β.1 = 0 := by
          rw [taylorCoeff_def, hg_vanish β.1 hβ_ge1 hsmall, mul_zero]
        simp [hβ0, htc0]
      · by_cases hall_even : ∀ i : Fin n, Even (β.1 i)
        · obtain ⟨m, hm⟩ : Even (∑ i : Fin n, β.1 i) := Finset.sum_induction (fun i ↦ β.1 i) Even
            (fun _ _ ↦ Even.add) (Even.zero) fun i _ ↦ hall_even i
          have hdeg : ∑ i : Fin n, β.1 i ≤ M := by
            rw [← l1Norm_def]; exact (mem_nonnegGrid.mp β.2).1
          rw [ite_eq_right hβ0, zero_add, Finset.sum_eq_single (m - m₀)]
          · simp [show ∑ i : Fin n, β.1 i = 2 * (m₀ + (m - m₀)) by omega]; ring
          · intro j _ hne; exact ite_eq_right fun heq ↦ hne (by omega)
          · intro hnot; exact absurd (Finset.mem_range.2 (by omega)) hnot
        · push Not at hall_even; obtain ⟨i₀, hi₀⟩ := hall_even
          have hodd_i₀ : Odd (β.1 i₀) := hi₀
          have hpar : ∃ j : Fin n, (j.val < s.κ ∧ Even ((shiftedExponent s.κ ξ.1 + β.1) j)) ∨
              (s.κ ≤ j.val ∧ Odd ((shiftedExponent s.κ ξ.1 + β.1) j)) := by
            refine ⟨i₀, ?_⟩
            by_cases hik : i₀.val < s.κ
            · left; refine ⟨hik, ?_⟩
              have hpos := (mem_nonnegGrid.mp ξ.2).2 i₀ hik
              simp only [Pi.add_apply, shiftedExponent_apply, hik, ↓reduceIte]
              obtain ⟨r, hr⟩ := hodd_i₀; exact ⟨ξ.1 i₀ + r, by omega⟩
            · right; refine ⟨not_lt.1 hik, ?_⟩
              simp only [Pi.add_apply, shiftedExponent_apply, hik, ↓reduceIte]
              obtain ⟨r, hr⟩ := hodd_i₀; exact ⟨ξ.1 i₀ + r, by omega⟩
          simp [hβ0, quadratureConst_eq_zero_of_parity s (shiftedExponent s.κ ξ.1 + β.1) hpar]
  have hsplit_sum :
      (∑ β : nonnegGrid n 0 M, taylorCoeff g β.1 *
          (quadratureConst s (shiftedExponent s.κ ξ.1 + β.1) * h ^ (∑ i : Fin n, β.1 i))) =
        limitRhsVec s p ξ + ∑ j ∈ Finset.range (k + 1), ∑ β : nonnegGrid n 0 M,
          if ∑ i : Fin n, β.1 i = 2 * (m₀ + j) then
            taylorCoeff g β.1 *
              quadratureConst s (shiftedExponent s.κ ξ.1 + β.1) * h ^ (2 * (m₀ + j))
          else 0 := by
    rw [Finset.sum_congr rfl fun β _ ↦ hterm_eq β, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1; rw [Finset.sum_eq_single ⟨0, hzero_mem⟩]
    · simp
    · intro β _ hne; exact ite_eq_right fun h ↦ hne (Subtype.ext h)
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hsplit_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [A, Finset.sum_mul]; exact Finset.sum_congr rfl fun β _ ↦ by split_ifs <;> ring

/-- Asymptotic Taylor expansion of `rhsVec s p g h` in even powers of `h` starting at
`2 * ((2 * p - s.κ + 3) / 2) ≥ 2p - κ + 2` (which is `2 * p - s.κ + 2` when `s.κ` is even and
`2 * p - s.κ + 3` when `s.κ` is odd), up to order `O(h^(2 * ((2 * p - s.κ + 3) / 2 + k + 1)))`. -/
theorem rhsVec_taylor_expansion {n : ℕ} (s : WeaklySingularKernel n) (p k : ℕ)
    (hκp : s.κ ≤ 2 * p) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (hg0 : g 0 = 1)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ 2 * p - s.κ + 1 →
      multiPartialDeriv α g 0 = 0) :
    let m₀ : ℕ := (2 * p - s.κ + 3) / 2
    2 * (p : ℝ) - (s.κ : ℝ) + 2 ≤ (2 * m₀ : ℝ) ∧
    ∃ A : ℕ → nonnegGrid n s.κ p → ℝ, ∃ C > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ ξ : nonnegGrid n s.κ p,
        |rhsVec s p g h ξ - (limitRhsVec s p ξ +
            ∑ j ∈ Finset.range (k + 1), A j ξ * h ^ (2 * (m₀ + j)))| ≤
          C * h ^ (2 * (m₀ + k + 1)) := by
  intro m₀
  have hm₀_nat : 2 * p - s.κ + 2 ≤ 2 * m₀ := by simp only [m₀]; omega
  have hm₀_real : 2 * (p : ℝ) - (s.κ : ℝ) + 2 ≤ (2 * m₀ : ℝ) := by
    have h1 : ((2 * p - s.κ + 2 : ℕ) : ℝ) ≤ ((2 * m₀ : ℕ) : ℝ) := by exact_mod_cast hm₀_nat
    rw [Nat.cast_add, Nat.cast_sub hκp] at h1; push_cast at h1 ⊢; linarith
  refine ⟨hm₀_real, ?_⟩
  let M : ℕ := 2 * (m₀ + k) + 1
  let g₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ 1 - radialCutoff n x
  let N : ℕ := Nat.floor (max ((M : ℝ) + 1 + s.δ + (2 * p - s.κ + M : ℕ)) (n : ℝ)) + 1
  have hN : max ((M : ℝ) + 1 + s.δ + (2 * p - s.κ + M : ℕ)) (n : ℝ) < N := by
    simp only [N, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
  have hMN : M + 1 ≤ N := by
    have hlt1 : ((M + 1 : ℕ) : ℝ) < (M : ℝ) + 1 + s.δ + (2 * p - s.κ + M : ℕ) := by
      push_cast; linarith [s.hδ_pos, Nat.cast_nonneg (α := ℝ) (2 * p - s.κ + M)]
    exact_mod_cast (lt_trans hlt1 (lt_of_le_of_lt (le_max_left _ _) hN)).le
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ g x - taylorPoly M g x * g₀ x
  obtain ⟨_, hψ, hψ_vanish⟩ :=
    taylorPoly_approx_properties M hMN (HasPolyDecayDeriv.of_schwartz N g)
  have hψ0 : ψ 0 = 0 := by
    have hz : multiPartialDeriv 0 ψ 0 = 0 := hψ_vanish 0 (by simp)
    simpa only [multiPartialDeriv_zero] using hz
  obtain ⟨Cψ, hCψ_pos, hCψ⟩ := rhsVec_sub_taylor_bound s p hψ hψ0 hψ_vanish
    (lt_of_le_of_lt (max_le_max_right _ (by gcongr; omega)) hN)
  choose Cβ hCβ_pos hCβ using fun β : nonnegGrid n 0 M ↦ rhsVec_monomial_cutoff_taylor_bound s p β.1
    (by rw [← l1Norm_def]; exact (mem_nonnegGrid.mp β.2).1) hN
  let A : ℕ → nonnegGrid n s.κ p → ℝ := fun j ξ ↦ ∑ β : nonnegGrid n 0 M,
    if ∑ i : Fin n, β.1 i = 2 * (m₀ + j) then
      taylorCoeff g β.1 * quadratureConst s (shiftedExponent s.κ ξ.1 + β.1) else 0
  refine ⟨A, Cψ + (∑ β : nonnegGrid n 0 M, |taylorCoeff g β.1| * Cβ β) + 1, by
    linarith [Finset.sum_nonneg (fun β (_ : β ∈ Finset.univ) ↦
      mul_nonneg (abs_nonneg (taylorCoeff g β.1)) (hCβ_pos β).le)], fun h hh hh1 ξ ↦ ?_⟩
  have hg₀_dec : HasPolyDecayDeriv N g₀ := HasPolyDecayDeriv.of_contDiff_hasCompactSupport
    ((contDiff_one_sub_radialCutoff n).of_le (by simp)) (hasCompactSupport_one_sub_radialCutoff n)
  rw [rhsVec_taylor_split s p M N g hg₀_dec hψ rfl hh ξ,
    rhsVec_taylor_poly_eq s p k g hg0 hg_vanish h ξ, add_sub_assoc, ← Finset.sum_sub_distrib]
  have h1 := hCψ h hh hh1 ξ
  have h2 : |∑ β : nonnegGrid n 0 M, (taylorCoeff g β.1 *
          rhsVec s p (fun x ↦ g₀ x * monomial β.1 x) h ξ - taylorCoeff g β.1 *
          (quadratureConst s (shiftedExponent s.κ ξ.1 + β.1) * h ^ (∑ i : Fin n, β.1 i)))| ≤
      (∑ β : nonnegGrid n 0 M, |taylorCoeff g β.1| * Cβ β) * h ^ (M + 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun β _ ↦ ?_
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hCβ β h hh hh1 ξ) (abs_nonneg _)
  rw [show 2 * (m₀ + k + 1) = M + 1 by simp [M]; omega]
  exact (abs_add_le _ _).trans (by have hpow_nn : 0 ≤ h ^ (M + 1) := pow_nonneg hh.le _; nlinarith)

/-- Specialization of `rhsVec_taylor_expansion` when `s.κ` is even, matching the paper's
powers `h ^ (2 * p - s.κ + 2 + 2 * j)` up to remainder `O(h ^ (2 * p - s.κ + 2 * k + 4))`. -/
theorem rhsVec_taylor_expansion_even_kappa {n : ℕ} (s : WeaklySingularKernel n) (p k : ℕ)
    (hκp : s.κ ≤ 2 * p) (hκ_even : Even s.κ) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ))
    (hg0 : g 0 = 1)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ 2 * p - s.κ + 1 →
      multiPartialDeriv α g 0 = 0) :
    ∃ A : ℕ → nonnegGrid n s.κ p → ℝ, ∃ C > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ ξ : nonnegGrid n s.κ p,
        |rhsVec s p g h ξ - (limitRhsVec s p ξ +
            h ^ (2 * p - s.κ + 2) * ∑ j ∈ Finset.range (k + 1), A j ξ * h ^ (2 * j))| ≤
          C * h ^ (2 * p - s.κ + 2 * k + 4) := by
  obtain ⟨_, A, C, hCpos, hC⟩ := rhsVec_taylor_expansion s p k hκp g hg0 hg_vanish
  obtain ⟨r, hr⟩ := hκ_even
  refine ⟨A, C, hCpos, fun h hh hh1 ξ ↦ ?_⟩
  have h1 := hC h hh hh1 ξ
  have hpow_eq : ∀ j : ℕ, A j ξ * h ^ (2 * ((2 * p - s.κ + 3) / 2 + j)) =
      h ^ (2 * p - s.κ + 2) * (A j ξ * h ^ (2 * j)) := fun j ↦ by
    rw [mul_left_comm, ← pow_add]; congr 2; omega
  have hrem_eq : h ^ (2 * ((2 * p - s.κ + 3) / 2 + k + 1)) =
      h ^ (2 * p - s.κ + 2 * k + 4) := by congr 1; omega
  rw [hrem_eq] at h1
  simpa only [hpow_eq, ← Finset.mul_sum] using h1

end TaylorExpansionRhs

end Papers.arxiv_2208_09753

end
