module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilfred Salmon, Sergii Strelchuk, David R. M.
   Arvidsson-Shukur, "Only Classical Parameterised States have Optimal Measurements under Least
   Squares Loss", arXiv:2205.14142, https://arxiv.org/abs/2205.14142, DOI:
   https://doi.org/10.22331/q-2023-05-11-998. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2205_14142.BayesianConditions
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Full-Rank Commutativity (Lemmas B.3 and B.4)

This module formalizes the two-point Bayesian perturbation argument of Lemma B.3
(`lem:full_rank_case`) and the simultaneous-diagonalisability commutativity theorem of
Lemma B.4 (`lem:solutions_commute`) of `arXiv:2205.14142`.

## Main definitions

* `twoPointPrior`: Bernoulli prior `p • δ_{θ₁} + (1 - p) • δ_{θ₂}` on `ℝ`.

## Main results

* `exists_simultaneouslyDiag_anticommutator_of_posDef` (Lemma B.3 / `lem:full_rank_case`).
* `commute_of_simultaneouslyDiag_anticommutator` (Lemma B.4 / `lem:solutions_commute`).
-/

public section

namespace Papers.arxiv_2205_14142

open Matrix Finset MeasureTheory Filter Cslib.Quantum
open scoped ComplexOrder Topology RealInnerProductSpace

/-! ### Core asymptotic commutativity lemma & Lemma B.3 (`lem:full_rank_case`) -/

/-- Core perturbation argument of Lemma B.3: given positive definite `A, B` and a pairwise-commuting
family of Hermitian matrices `Λ(p)` solving `{Λ(p), p A + (1 - p) B} = 2 (p θ₁ A + (1 - p) θ₂ B)`
for all `p ∈ (0, 1)` with `θ₁ ≠ θ₂`, the unique Hermitian solutions `Γ, Γ'` to `{Γ, B} = A` and
`{Γ', A} = B` commute and are simultaneously unitarily diagonalisable. -/
theorem exists_simultaneouslyDiag_anticommutator_of_family {κ : Type*}
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {A B : Matrix κ κ ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {θ₁ θ₂ : ℝ} (hne : θ₁ ≠ θ₂)
    (Λ : ℝ → Matrix κ κ ℂ)
    (hcomm : ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ q ∈ Set.Ioo (0 : ℝ) 1, Commute (Λ p) (Λ q))
    (heq : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      anticommutator (Λ p) (p • A + (1 - p) • B) =
        (2 : ℂ) • ((p * θ₁) • A + ((1 - p) * θ₂) • B)) :
    ∃ Γ Γ' : Matrix κ κ ℂ, Γ.IsHermitian ∧ Γ'.IsHermitian ∧
      AreSimultaneouslyDiag Γ Γ' ∧ anticommutator Γ B = A ∧ anticommutator Γ' A = B := by
  have hhalfA : (((2 : ℝ)⁻¹ : ℂ) • A).IsHermitian :=
    hA.isHermitian.smul (by simp [IsSelfAdjoint])
  have hhalfB : (((2 : ℝ)⁻¹ : ℂ) • B).IsHermitian :=
    hB.isHermitian.smul (by simp [IsSelfAdjoint])
  obtain ⟨Γ, ⟨hΓ_H, hΓ_eq2⟩, _⟩ := existsUnique_hermitian_anticommutator_eq hB hhalfA
  obtain ⟨Γ', ⟨hΓ'_H, hΓ'_eq2⟩, _⟩ := existsUnique_hermitian_anticommutator_eq hA hhalfB
  have hΓ_eq : anticommutator Γ B = A := by
    rw [hΓ_eq2, smul_smul]; norm_num
  have hΓ'_eq : anticommutator Γ' A = B := by
    rw [hΓ'_eq2, smul_smul]; norm_num
  -- Lower bound on eigenvalues of `p A + (1 - p) B`
  obtain ⟨iA, _, hiA⟩ :=
    Finset.exists_min_image Finset.univ hA.isHermitian.eigenvalues Finset.univ_nonempty
  obtain ⟨iB, _, hiB⟩ :=
    Finset.exists_min_image Finset.univ hB.isHermitian.eigenvalues Finset.univ_nonempty
  let lam : ℝ := min (hA.isHermitian.eigenvalues iA) (hB.isHermitian.eigenvalues iB)
  have hlam_pos : 0 < lam := lt_min (hA.eigenvalues_pos iA) (hB.eigenvalues_pos iB)
  have hquad_lb : ∀ (M : Matrix κ κ ℂ) (hM : M.PosDef) (l : ℝ),
      (∀ i, l ≤ hM.isHermitian.eigenvalues i) →
      ∀ v : κ → ℂ, l * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (M *ᵥ v)).re := by
    intro M hM l hl v
    have hHM := hM.isHermitian
    let U : Matrix κ κ ℂ := hHM.eigenvectorUnitary
    have hU : U ∈ unitaryGroup κ ℂ := hHM.eigenvectorUnitary.prop
    have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
    have hUU' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
    let w : κ → ℂ := Uᴴ *ᵥ v
    have hspec : M = U * diagonal (fun i => (hHM.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
        using hHM.spectral_theorem
    have h1 : (star v ⬝ᵥ (M *ᵥ v)).re = ∑ i, hHM.eigenvalues i * ‖w i‖ ^ 2 := by
      have hu : star v ⬝ᵥ (M *ᵥ v) =
          star w ⬝ᵥ (diagonal (fun i => (hHM.eigenvalues i : ℂ)) *ᵥ w) := by
        conv_lhs => rw [hspec]
        calc
          star v ⬝ᵥ ((U * diagonal (fun i => (hHM.eigenvalues i : ℂ)) * Uᴴ) *ᵥ v)
              = star v ⬝ᵥ (U *ᵥ (diagonal (fun i => (hHM.eigenvalues i : ℂ)) *ᵥ w)) := by
                  simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = (star v ᵥ* U) ⬝ᵥ (diagonal (fun i => (hHM.eigenvalues i : ℂ)) *ᵥ w) := by
                rw [Matrix.dotProduct_mulVec]
          _ = star w ⬝ᵥ (diagonal (fun i => (hHM.eigenvalues i : ℂ)) *ᵥ w) := by
                rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [hu, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mulVec_diagonal, Pi.star_apply]
      rw [← mul_assoc, mul_comm (star (w i)), mul_assoc, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h2 : (star v ⬝ᵥ v).re = ∑ i, ‖w i‖ ^ 2 := by
      have hu : star v ⬝ᵥ v = star w ⬝ᵥ w := by
        have hvw : v = U *ᵥ w := by
          rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
        conv_lhs => rw [hvw]
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hUU',
          Matrix.one_mulVec]
      rw [hu, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [h1, h2, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hl i) (sq_nonneg _)
  have hmix_eig : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      ∃ hpd : (p • A + (1 - p) • B).PosDef,
        ∀ k, lam ≤ hpd.isHermitian.eigenvalues k := by
    intro p hp
    have hpd : (p • A + (1 - p) • B).PosDef :=
      (hA.smul hp.1).add (hB.smul (sub_pos.mpr hp.2))
    refine ⟨hpd, fun k => ?_⟩
    let v : κ → ℂ := (hpd.isHermitian.eigenvectorBasis k).ofLp
    have hv1 : (star v ⬝ᵥ v).re = 1 := by
      have hn : ‖hpd.isHermitian.eigenvectorBasis k‖ = 1 :=
        hpd.isHermitian.eigenvectorBasis.orthonormal.1 k
      rw [EuclideanSpace.norm_eq,
        Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one,
        one_pow] at hn
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re, v]
      exact hn
    have hev : (star v ⬝ᵥ ((p • A + (1 - p) • B) *ᵥ v)).re = hpd.isHermitian.eigenvalues k := by
      have hmv : (p • A + (1 - p) • B) *ᵥ v = (hpd.isHermitian.eigenvalues k : ℂ) • v := by
        simpa [v] using hpd.isHermitian.mulVec_eigenvectorBasis k
      rw [hmv, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, hv1, mul_one]
    have hlin : (star v ⬝ᵥ ((p • A + (1 - p) • B) *ᵥ v)).re =
        p * (star v ⬝ᵥ (A *ᵥ v)).re + (1 - p) * (star v ⬝ᵥ (B *ᵥ v)).re := by
      have hsm (c : ℝ) (M : Matrix κ κ ℂ) : (c • M) *ᵥ v = (c : ℂ) • (M *ᵥ v) := by
        ext i; simp [mulVec, dotProduct, Finset.mul_sum, Complex.real_smul, mul_assoc]
      rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, hsm, hsm,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have hA_lb : lam ≤ (star v ⬝ᵥ (A *ᵥ v)).re := by
      have := hquad_lb A hA lam (fun i => (min_le_left _ _).trans (hiA i (Finset.mem_univ i))) v
      rwa [hv1, mul_one] at this
    have hB_lb : lam ≤ (star v ⬝ᵥ (B *ᵥ v)).re := by
      have := hquad_lb B hB lam (fun i => (min_le_right _ _).trans (hiB i (Finset.mem_univ i))) v
      rwa [hv1, mul_one] at this
    rw [← hev, hlin]
    nlinarith [hp.1, sub_pos.mpr hp.2]
  -- Asymptotic convergence `X_p → Γ` as `p → 0⁺`
  have htend_gen : ∀ (X₀ M₁ M₂ : Matrix κ κ ℂ) (t₁ t₂ : ℝ) (f : ℝ → Matrix κ κ ℂ),
      t₁ ≠ t₂ → M₁.PosDef → M₂.PosDef →
      (∀ p ∈ Set.Ioo (0 : ℝ) 1,
        ∃ hpd : (p • M₁ + (1 - p) • M₂).PosDef,
          ∀ k, lam ≤ hpd.isHermitian.eigenvalues k) →
      anticommutator X₀ M₂ = M₁ →
      (∀ p ∈ Set.Ioo (0 : ℝ) 1,
        anticommutator (f p) (p • M₁ + (1 - p) • M₂) =
          (2 : ℂ) • ((p * t₁) • M₁ + ((1 - p) * t₂) • M₂)) →
      ∀ i j, Tendsto (fun n : ℕ =>
          let p : ℝ := ((n : ℝ) + 2)⁻¹
          (((2 * p * (t₁ - t₂))⁻¹ : ℝ) : ℂ) * (f p i j - (t₂ : ℂ) * (1 : Matrix κ κ ℂ) i j))
        atTop (𝓝 (X₀ i j)) := by
    intro X₀ M₁ M₂ t₁ t₂ f htne _ _ hmix hX₀ hf i j
    set C : Matrix κ κ ℂ := anticommutator X₀ (M₁ - M₂)
    set K : ℝ := lam⁻¹ * |t₂ - t₁| * Real.sqrt (∑ r, ∑ c, ‖C r c‖ ^ 2) / (2 * |t₁ - t₂|)
    have hbound : ∀ n : ℕ,
        let p : ℝ := ((n : ℝ) + 2)⁻¹
        ‖(((2 * p * (t₁ - t₂))⁻¹ : ℝ) : ℂ) * (f p i j - (t₂ : ℂ) * (1 : Matrix κ κ ℂ) i j) -
          X₀ i j‖ ≤ p * (lam⁻¹ * Real.sqrt (∑ r, ∑ c, ‖C r c‖ ^ 2) / 2) := by
      intro n
      dsimp only
      set p : ℝ := ((n : ℝ) + 2)⁻¹
      have hp_pos : 0 < p := inv_pos.mpr (by positivity)
      have hp_lt1 : p < 1 := by
        rw [inv_lt_one_iff₀]; right; linarith
      have hp_mem : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp_pos, hp_lt1⟩
      let R : Matrix κ κ ℂ := f p - (t₂ : ℂ) • 1 - ((2 * p * (t₁ - t₂) : ℝ) : ℂ) • X₀
      have hR_anti : anticommutator R (p • M₁ + (1 - p) • M₂) =
          (2 : ℂ) • (((p ^ 2 * (t₂ - t₁) : ℝ) : ℂ) • C) := by
        have hsmC (c : ℝ) (M : Matrix κ κ ℂ) : c • M = (c : ℂ) • M := by
          ext a b; simp [Complex.real_smul]
        have h1 := hf p hp_mem
        have h2 : anticommutator ((t₂ : ℂ) • (1 : Matrix κ κ ℂ)) (p • M₁ + (1 - p) • M₂) =
            (2 : ℂ) • ((p * t₂) • M₁ + ((1 - p) * t₂) • M₂) := by
          simp only [anticommutator_eq_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
            Matrix.mul_one, hsmC, smul_add, smul_smul, Complex.ofReal_mul]
          module
        have h3 : anticommutator (((2 * p * (t₁ - t₂) : ℝ) : ℂ) • X₀) (p • M₁ + (1 - p) • M₂) =
            (2 : ℂ) • (((p * (t₁ - t₂) : ℝ) : ℂ) •
              ((p : ℂ) • anticommutator X₀ M₁ + ((1 - p : ℝ) : ℂ) • M₁)) := by
          simp only [anticommutator_eq_add, Matrix.smul_mul, Matrix.mul_smul, hsmC, Matrix.mul_add,
            Matrix.add_mul, ← hX₀]
          push_cast
          module
        have hR_exp : anticommutator R (p • M₁ + (1 - p) • M₂) =
            anticommutator (f p) (p • M₁ + (1 - p) • M₂) -
              anticommutator ((t₂ : ℂ) • 1) (p • M₁ + (1 - p) • M₂) -
              anticommutator (((2 * p * (t₁ - t₂) : ℝ) : ℂ) • X₀) (p • M₁ + (1 - p) • M₂) := by
          simp only [R, anticommutator_eq_add, Matrix.sub_mul, Matrix.mul_sub]
          abel
        rw [hR_exp, h1, h2, h3]
        simp only [C, anticommutator_eq_add, Matrix.mul_sub, Matrix.sub_mul, hsmC, smul_add,
          smul_sub,
          smul_smul]
        have hX0' : X₀ * M₂ + M₂ * X₀ = M₁ := hX₀
        push_cast
        have hrhs : (2 * ((p : ℂ) ^ 2 * ((t₂ : ℂ) - (t₁ : ℂ)))) • (X₀ * M₁) -
              (2 * ((p : ℂ) ^ 2 * ((t₂ : ℂ) - (t₁ : ℂ)))) • (X₀ * M₂) +
              ((2 * ((p : ℂ) ^ 2 * ((t₂ : ℂ) - (t₁ : ℂ)))) • (M₁ * X₀) -
                (2 * ((p : ℂ) ^ 2 * ((t₂ : ℂ) - (t₁ : ℂ)))) • (M₂ * X₀)) =
            (2 * ((p : ℂ) ^ 2 * ((t₂ : ℂ) - (t₁ : ℂ)))) • (X₀ * M₁) +
              (2 * ((p : ℂ) ^ 2 * ((t₂ : ℂ) - (t₁ : ℂ)))) • (M₁ * X₀) -
              (2 * ((p : ℂ) ^ 2 * ((t₂ : ℂ) - (t₁ : ℂ)))) • M₁ := by
          rw [← hX0']; module
        rw [hrhs]
        module
      obtain ⟨hpd, heig⟩ := hmix p hp_mem
      have hFrob := sum_norm_sq_le_of_anticommutator_eq hpd hlam_pos heig hR_anti
      have hent_sq : ‖R i j‖ ^ 2 ≤ ∑ r, ∑ c, ‖R r c‖ ^ 2 := by
        have h1 : ‖R i j‖ ^ 2 ≤ ∑ c, ‖R i c‖ ^ 2 :=
          Finset.single_le_sum (f := fun c => ‖R i c‖ ^ 2) (fun c _ => sq_nonneg _)
            (Finset.mem_univ j)
        exact h1.trans (Finset.single_le_sum (f := fun r => ∑ c, ‖R r c‖ ^ 2)
          (fun r _ => Finset.sum_nonneg fun c _ => sq_nonneg _) (Finset.mem_univ i))
      have hS_sq : ∑ r, ∑ c, ‖(((p ^ 2 * (t₂ - t₁) : ℝ) : ℂ) • C) r c‖ ^ 2 =
          (p ^ 2 * |t₂ - t₁|) ^ 2 * ∑ r, ∑ c, ‖C r c‖ ^ 2 := by
        simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, ← Finset.mul_sum]
        congr 1
        rw [abs_of_nonneg (sq_nonneg p)]
      have hR_norm_sq : ‖R i j‖ ^ 2 ≤
          (lam⁻¹ * (p ^ 2 * |t₂ - t₁|) * Real.sqrt (∑ r, ∑ c, ‖C r c‖ ^ 2)) ^ 2 := by
        rw [hS_sq] at hFrob
        have hC_nn : 0 ≤ ∑ r, ∑ c, ‖C r c‖ ^ 2 :=
          Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun c _ => sq_nonneg _
        have hsq : (lam⁻¹ * (p ^ 2 * |t₂ - t₁|) * Real.sqrt (∑ r, ∑ c, ‖C r c‖ ^ 2)) ^ 2 =
            lam⁻¹ ^ 2 * ((p ^ 2 * |t₂ - t₁|) ^ 2 * ∑ r, ∑ c, ‖C r c‖ ^ 2) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hC_nn]; ring
        rw [hsq]
        exact hent_sq.trans hFrob
      have hR_norm :
          ‖R i j‖ ≤ lam⁻¹ * (p ^ 2 * |t₂ - t₁|) * Real.sqrt (∑ r, ∑ c, ‖C r c‖ ^ 2) := by
        have hnn : 0 ≤ lam⁻¹ * (p ^ 2 * |t₂ - t₁|) * Real.sqrt (∑ r, ∑ c, ‖C r c‖ ^ 2) := by
          positivity
        nlinarith [norm_nonneg (R i j), hR_norm_sq]
      have hdiff_eq : (((2 * p * (t₁ - t₂))⁻¹ : ℝ) : ℂ) *
            (f p i j - (t₂ : ℂ) * (1 : Matrix κ κ ℂ) i j) - X₀ i j =
          (((2 * p * (t₁ - t₂))⁻¹ : ℝ) : ℂ) * R i j := by
        simp only [R, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
        have htneC : (t₁ : ℂ) - (t₂ : ℂ) ≠ 0 :=
          sub_ne_zero.mpr (Complex.ofReal_injective.ne htne)
        push_cast
        field_simp [hpC, htneC]
      rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_mul, abs_mul,
        abs_of_pos two_pos, abs_of_pos hp_pos]
      have habs_symm : |t₂ - t₁| = |t₁ - t₂| := abs_sub_comm t₂ t₁
      have habs_pos : 0 < |t₁ - t₂| := abs_pos.mpr (sub_ne_zero.mpr htne)
      calc
        (2 * p * |t₁ - t₂|)⁻¹ * ‖R i j‖
            ≤ (2 * p * |t₁ - t₂|)⁻¹ *
                (lam⁻¹ * (p ^ 2 * |t₂ - t₁|) * Real.sqrt (∑ r, ∑ c, ‖C r c‖ ^ 2)) :=
                  mul_le_mul_of_nonneg_left hR_norm (by positivity)
        _ = p * (lam⁻¹ * Real.sqrt (∑ r, ∑ c, ‖C r c‖ ^ 2) / 2) := by
              rw [habs_symm]
              field_simp [hp_pos.ne', habs_pos.ne']
    have htend0 : Tendsto (fun n : ℕ =>
        ((n : ℝ) + 2)⁻¹ * (lam⁻¹ * Real.sqrt (∑ r, ∑ c, ‖C r c‖ ^ 2) / 2)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using hinv.mul_const (lam⁻¹ * Real.sqrt (∑ r, ∑ c, ‖C r c‖ ^ 2) / 2)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend0) ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    rw [dist_eq_norm]
    exact (hbound n).trans_lt h1
  -- Apply to `p_n → 0` for `Γ`, and to `q_n = 1 - p_n → 1` for `Γ'`
  have htendΓ := htend_gen Γ A B θ₁ θ₂ Λ hne hA hB hmix_eig hΓ_eq heq
  have hmix_swap : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      ∃ hpd : (p • B + (1 - p) • A).PosDef,
        ∀ k, lam ≤ hpd.isHermitian.eigenvalues k := by
    intro p hp
    have h1p : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, by linarith [hp.1]⟩
    have heq_m : p • B + (1 - p) • A = (1 - p) • A + (1 - (1 - p)) • B := by
      rw [sub_sub_cancel, add_comm]
    rw [heq_m]
    exact hmix_eig (1 - p) h1p
  have heq_swap : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      anticommutator (Λ (1 - p)) (p • B + (1 - p) • A) =
        (2 : ℂ) • ((p * θ₂) • B + ((1 - p) * θ₁) • A) := by
    intro p hp
    have h1p : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, by linarith [hp.1]⟩
    have h := heq (1 - p) h1p
    rw [sub_sub_cancel] at h
    rw [add_comm (p • B), add_comm ((p * θ₂) • B)]
    exact h
  have htendΓ' := htend_gen Γ' B A θ₂ θ₁ (fun p => Λ (1 - p)) hne.symm hB hA hmix_swap hΓ'_eq
    heq_swap
  -- Show `Γ` and `Γ'` commute by passing to the limit
  have hcommΓ : Commute Γ Γ' := by
    rw [Commute, SemiconjBy]
    ext i j
    let X : ℕ → Matrix κ κ ℂ := fun n =>
      let p : ℝ := ((n : ℝ) + 2)⁻¹
      (((2 * p * (θ₁ - θ₂))⁻¹ : ℝ) : ℂ) • (Λ p - (θ₂ : ℂ) • 1)
    let Y : ℕ → Matrix κ κ ℂ := fun n =>
      let p : ℝ := ((n : ℝ) + 2)⁻¹
      (((2 * p * (θ₂ - θ₁))⁻¹ : ℝ) : ℂ) • (Λ (1 - p) - (θ₁ : ℂ) • 1)
    have hXY_comm : ∀ n : ℕ, (X n * Y n) i j = (Y n * X n) i j := fun n => by
      have hp : ((n : ℝ) + 2)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨inv_pos.mpr (by positivity), by rw [inv_lt_one_iff₀]; right; linarith⟩
      have h1p : 1 - ((n : ℝ) + 2)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨sub_pos.mpr hp.2, by linarith [hp.1]⟩
      have hc : Λ ((n : ℝ) + 2)⁻¹ * Λ (1 - ((n : ℝ) + 2)⁻¹) =
          Λ (1 - ((n : ℝ) + 2)⁻¹) * Λ ((n : ℝ) + 2)⁻¹ := (hcomm _ hp _ h1p).eq
      have hmat : X n * Y n = Y n * X n := by
        dsimp only [X, Y]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul]
        rw [hc]
        module
      exact congrFun (congrFun hmat i) j
    have ht1 : Tendsto (fun n => (X n * Y n) i j) atTop (𝓝 ((Γ * Γ') i j)) := by
      simp only [Matrix.mul_apply]
      induction (Finset.univ : Finset κ) using Finset.induction_on with
      | empty => simp
      | insert k s hk ih =>
          simp only [Finset.sum_insert hk]
          exact ((htendΓ i k).mul (htendΓ' k j)).add ih
    have ht2 : Tendsto (fun n => (Y n * X n) i j) atTop (𝓝 ((Γ' * Γ) i j)) := by
      simp only [Matrix.mul_apply]
      induction (Finset.univ : Finset κ) using Finset.induction_on with
      | empty => simp
      | insert k s hk ih =>
          simp only [Finset.sum_insert hk]
          exact ((htendΓ' i k).mul (htendΓ k j)).add ih
    have ht2' : Tendsto (fun n => (X n * Y n) i j) atTop (𝓝 ((Γ' * Γ) i j)) :=
      ht2.congr fun n => (hXY_comm n).symm
    exact tendsto_nhds_unique ht1 ht2'
  exact ⟨Γ, Γ', hΓ_H, hΓ'_H, areSimultaneouslyDiag_of_commute hΓ_H hΓ'_H hcommΓ, hΓ_eq, hΓ'_eq⟩

/-- Two-point prior `p δ_{θ₁} + (1 - p) δ_{θ₂}` on `ℝ`. -/
@[expose] noncomputable def twoPointPrior (θ₁ θ₂ p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac θ₁ + ENNReal.ofReal (1 - p) • Measure.dirac θ₂

theorem isProbabilityMeasure_twoPointPrior (θ₁ θ₂ : ℝ) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (twoPointPrior θ₁ θ₂ p) := by
  refine ⟨?_⟩
  simp only [twoPointPrior, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add hp.1.le (sub_pos.mpr hp.2).le]
  norm_num

theorem twoPointPrior_compl_eq_zero {Θ : Set ℝ} {θ₁ θ₂ p : ℝ}
    (h1 : θ₁ ∈ Θ) (h2 : θ₂ ∈ Θ) :
    twoPointPrior θ₁ θ₂ p Θᶜ = 0 := by
  have h1' : θ₁ ∉ Θᶜ := not_not.mpr h1
  have h2' : θ₂ ∉ Θᶜ := not_not.mpr h2
  simp [twoPointPrior, Measure.dirac_apply, h1', h2']

theorem integral_twoPointPrior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (θ₁ θ₂ : ℝ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (f : ℝ → E) :
    ∫ θ, f θ ∂(twoPointPrior θ₁ θ₂ p) = p • f θ₁ + (1 - p) • f θ₂ := by
  have hi1 : Integrable f (ENNReal.ofReal p • Measure.dirac θ₁) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi2 : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac θ₂) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [twoPointPrior, integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp.1.le,
    ENNReal.toReal_ofReal (sub_pos.mpr hp.2).le]

theorem avgState_twoPointPrior {ι : Type*} (ρ : ℝ → Matrix ι ι ℂ) (θ₁ θ₂ : ℝ)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    avgState ρ (twoPointPrior θ₁ θ₂ p) = p • ρ θ₁ + (1 - p) • ρ θ₂ := by
  ext i j
  simp only [avgState_apply, integral_twoPointPrior θ₁ θ₂ hp, Matrix.add_apply,
    Matrix.smul_apply]

theorem avgWeightedState_twoPointPrior {ι : Type*} (ρ : ℝ → Matrix ι ι ℂ) (θ₁ θ₂ : ℝ)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    avgWeightedState ρ (twoPointPrior θ₁ θ₂ p) = (p * θ₁) • ρ θ₁ + ((1 - p) * θ₂) • ρ θ₂ := by
  ext i j
  simp only [avgWeightedState_apply, integral_twoPointPrior θ₁ θ₂ hp, Matrix.add_apply,
    Matrix.smul_apply, Complex.real_smul]
  push_cast
  ring

theorem integrable_twoPointPrior {E : Type*} [NormedAddCommGroup E]
    (θ₁ θ₂ : ℝ) {p : ℝ} (f : ℝ → E) :
    Integrable f (twoPointPrior θ₁ θ₂ p) :=
  ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- **Lemma B.3 (`lem:full_rank_case`)**: for a single-parameter state `ρ` on a convex `Θ ⊆ ℝ`
admitting an optimal measurement `M` under least-squares loss, if `ρ(θ₁)` and `ρ(θ₂)` have full
rank (`PosDef`) for distinct `θ₁, θ₂ ∈ Θ`, then there exist simultaneously diagonalisable Hermitian
matrices `Γ, Γ'` satisfying `{Γ, ρ(θ₂)} = ρ(θ₁)` and `{Γ', ρ(θ₁)} = ρ(θ₂)`. -/
theorem exists_simultaneouslyDiag_anticommutator_of_posDef {A ι : Type*}
    [Fintype A] [Fintype ι] [DecidableEq ι]
    {ρ : ℝ → Matrix ι ι ℂ} {Θ : Set ℝ}
    (hΘ : Convex ℝ Θ) (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ))
    {M : POVM A ι} (hM : IsOptimalMeasurement ρ Θ leastSquaresLoss M)
    {θ₁ θ₂ : ℝ} (h1 : θ₁ ∈ Θ) (h2 : θ₂ ∈ Θ) (hne : θ₁ ≠ θ₂)
    (hfull₁ : (ρ θ₁).PosDef) (hfull₂ : (ρ θ₂).PosDef) :
    ∃ Γ Γ' : Matrix ι ι ℂ, Γ.IsHermitian ∧ Γ'.IsHermitian ∧
      AreSimultaneouslyDiag Γ Γ' ∧
      anticommutator Γ (ρ θ₂) = ρ θ₁ ∧ anticommutator Γ' (ρ θ₁) = ρ θ₂ := by
  have : Nonempty ι := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h0 : (ρ θ₁).trace = 0 := by simp [Matrix.trace]
    have h1' := (hρ θ₁ h1).trace_eq_one
    rw [h0] at h1'
    exact zero_ne_one h1'
  -- For each `p ∈ (0, 1)`, pick a Bayes estimator `est p` for `M` under `twoPointPrior θ₁ θ₂ p`.
  have hbayes_M : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      ∃ est : A → ℝ,
        (∀ a, opLambda M est * M.effect a = (est a : ℂ) • M.effect a) ∧
        anticommutator (opLambda M est) (p • ρ θ₁ + (1 - p) • ρ θ₂) =
          (2 : ℂ) • ((p * θ₁) • ρ θ₁ + ((1 - p) * θ₂) • ρ θ₂) := by
    intro p hp
    let μ := twoPointPrior θ₁ θ₂ p
    have : IsProbabilityMeasure μ := isProbabilityMeasure_twoPointPrior θ₁ θ₂ hp
    have hμΘ : μ Θᶜ = 0 := twoPointPrior_compl_eq_zero h1 h2
    have havg : (avgState ρ μ).PosDef := by
      rw [avgState_twoPointPrior ρ θ₁ θ₂ hp]
      exact (hfull₁.smul hp.1).add (hfull₂.smul (sub_pos.mpr hp.2))
    have hmeas : ∀ i j, AEStronglyMeasurable (fun θ => ρ θ i j) μ := fun i j =>
      (integrable_twoPointPrior θ₁ θ₂ _).aestronglyMeasurable
    have hθ2 : Integrable (fun θ : ℝ => θ ^ 2) μ := integrable_twoPointPrior θ₁ θ₂ _
    -- A Bayes measurement exists (eigenbasis of the unique Lyapunov solution)
    obtain ⟨Λstar, ⟨hΛstar_H, hΛstar_eq⟩, _⟩ :=
      existsUnique_hermitian_anticommutator_eq havg (avgWeightedState_isHermitian hμΘ hρ)
    have hstar_bayes : IsBayesMeasurement ρ Θ leastSquaresLoss μ
        (basisPOVM hΛstar_H.eigenvectorBasis) := by
      rw [isBayesMeasurement_iff_spectral_and_anticommutator hΘ hμΘ hρ hmeas hθ2 havg]
      refine ⟨Λstar, hΛstar_H, hΛstar_eq, hΛstar_H.eigenvalues, fun k => ?_⟩
      ext i j
      have hmv : Λstar *ᵥ (hΛstar_H.eigenvectorBasis k).ofLp =
          (hΛstar_H.eigenvalues k : ℂ) • (hΛstar_H.eigenvectorBasis k).ofLp :=
        hΛstar_H.mulVec_eigenvectorBasis k
      simp only [basisPOVM_effect, Matrix.mul_apply, pureState_apply, Matrix.smul_apply,
        smul_eq_mul]
      have hsum : ∑ x, Λstar i x * ((hΛstar_H.eigenvectorBasis k).ofLp x *
          star ((hΛstar_H.eigenvectorBasis k).ofLp j)) =
          (Λstar *ᵥ (hΛstar_H.eigenvectorBasis k).ofLp) i *
            star ((hΛstar_H.eigenvectorBasis k).ofLp j) := by
        simp only [mulVec, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hsum, hmv, Pi.smul_apply, smul_eq_mul, mul_assoc]
    obtain ⟨estStar, hpairStar⟩ := hstar_bayes
    have hM_bayes : IsBayesMeasurement ρ Θ leastSquaresLoss μ M :=
      optimalMeasurement_isBayes hμΘ hM hpairStar
        (fun est _ => integrable_twoPointPrior θ₁ θ₂ _)
        (integrable_twoPointPrior θ₁ θ₂ _)
    obtain ⟨est, hpair⟩ := hM_bayes
    obtain ⟨_, heig, hanti⟩ :=
      (isBayesPair_iff_spectral_and_anticommutator hΘ hμΘ hρ hmeas hθ2 havg M est).mp hpair
    rw [avgState_twoPointPrior ρ θ₁ θ₂ hp, avgWeightedState_twoPointPrior ρ θ₁ θ₂ hp] at hanti
    exact ⟨est, heig, hanti⟩
  classical
  let estFam : ℝ → A → ℝ := fun p =>
    if hp : p ∈ Set.Ioo (0 : ℝ) 1 then (hbayes_M p hp).choose else fun _ => 0
  let Λ : ℝ → Matrix ι ι ℂ := fun p => opLambda M (estFam p)
  have hcomm : ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ q ∈ Set.Ioo (0 : ℝ) 1, Commute (Λ p) (Λ q) := by
    intro p hp q hq
    have hp_eig : ∀ a, Λ p * M.effect a = (estFam p a : ℂ) • M.effect a := by
      dsimp only [Λ, estFam]
      rw [dite_eq_left hp]
      exact (hbayes_M p hp).choose_spec.1
    have hq_eig : ∀ a, Λ q * M.effect a = (estFam q a : ℂ) • M.effect a := by
      dsimp only [Λ, estFam]
      rw [dite_eq_left hq]
      exact (hbayes_M q hq).choose_spec.1
    rw [Commute, SemiconjBy]
    calc
      Λ p * Λ q = ∑ a, Λ p * ((estFam q a : ℂ) • M.effect a) := by
            rw [← Finset.mul_sum]; rfl
      _ = ∑ a, ((estFam q a : ℂ) * (estFam p a : ℂ)) • M.effect a := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Matrix.mul_smul, hp_eig a, smul_smul]
      _ = ∑ a, ((estFam p a : ℂ) * (estFam q a : ℂ)) • M.effect a := by
            refine Finset.sum_congr rfl fun a _ => by rw [mul_comm]
      _ = ∑ a, Λ q * ((estFam p a : ℂ) • M.effect a) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Matrix.mul_smul, hq_eig a, smul_smul]
      _ = Λ q * Λ p := by rw [← Finset.mul_sum]; rfl
  have heq : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      anticommutator (Λ p) (p • ρ θ₁ + (1 - p) • ρ θ₂) =
        (2 : ℂ) • ((p * θ₁) • ρ θ₁ + ((1 - p) * θ₂) • ρ θ₂) := by
    intro p hp
    dsimp only [Λ, estFam]
    rw [dite_eq_left hp]
    exact (hbayes_M p hp).choose_spec.2
  exact exists_simultaneouslyDiag_anticommutator_of_family hfull₁ hfull₂ hne Λ hcomm heq

/-! ### Lemma B.4 (`lem:solutions_commute`) -/

/-- **Lemma B.4 (`lem:solutions_commute`)**: if `A, B` are positive definite and `Γ, Γ'` are
simultaneously unitarily diagonalisable Hermitian matrices satisfying `{Γ, A} = B` and
`{Γ', B} = A`, then `A` and `B` commute. -/
theorem commute_of_simultaneouslyDiag_anticommutator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B Γ Γ' : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (hdiag : AreSimultaneouslyDiag Γ Γ')
    (h1 : anticommutator Γ A = B) (h2 : anticommutator Γ' B = A) :
    Commute A B := by
  obtain ⟨U, hU, lam, mu, hΓ, hΓ'⟩ := hdiag
  have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
  have hUU' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  let A' : Matrix ι ι ℂ := Uᴴ * A * U
  let B' : Matrix ι ι ℂ := Uᴴ * B * U
  have hU_inj : Function.Injective U.mulVec := by
    intro x y hxy
    have := congrArg (Uᴴ *ᵥ ·) hxy
    simpa [Matrix.mulVec_mulVec, hUU'] using this
  have hA' : A'.PosDef := hA.conjTranspose_mul_mul_same hU_inj
  have hB' : B'.PosDef := hB.conjTranspose_mul_mul_same hU_inj
  have h1' : anticommutator (diagonal (fun i => (lam i : ℂ))) A' = B' := by
    rw [← hΓ]
    simp only [anticommutator_eq_add, A', B', Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hUU, Matrix.one_mul, ← Matrix.mul_assoc U Uᴴ, hUU,
      Matrix.one_mul, ← Matrix.mul_add, ← Matrix.mul_assoc Γ A, ← Matrix.mul_assoc A Γ,
      ← Matrix.add_mul]
    change Uᴴ * (anticommutator Γ A * U) = Uᴴ * (B * U)
    rw [h1]
  have h2' : anticommutator (diagonal (fun i => (mu i : ℂ))) B' = A' := by
    rw [← hΓ']
    simp only [anticommutator_eq_add, A', B', Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hUU, Matrix.one_mul, ← Matrix.mul_assoc U Uᴴ, hUU,
      Matrix.one_mul, ← Matrix.mul_add, ← Matrix.mul_assoc Γ' B, ← Matrix.mul_assoc B Γ',
      ← Matrix.add_mul]
    change Uᴴ * (anticommutator Γ' B * U) = Uᴴ * (A * U)
    rw [h2]
  have hcomp1 : ∀ i j, ((lam i + lam j : ℝ) : ℂ) * A' i j = B' i j := fun i j => by
    have hij := congrFun (congrFun h1' i) j
    simp only [anticommutator_eq_add, Matrix.add_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal] at hij
    push_cast; linear_combination hij
  have hcomp2 : ∀ i j, ((mu i + mu j : ℝ) : ℂ) * B' i j = A' i j := fun i j => by
    have hij := congrFun (congrFun h2' i) j
    simp only [anticommutator_eq_add, Matrix.add_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal] at hij
    push_cast; linear_combination hij
  have hAdiag_pos : ∀ i, 0 < (A' i i).re ∧ A' i i = ((A' i i).re : ℂ) := fun i => by
    have hne0 : (Pi.single i (1 : ℂ) : ι → ℂ) ≠ 0 := fun h =>
      (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h i)
    have hpos := hA'.dotProduct_mulVec_pos hne0
    have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ (A' *ᵥ Pi.single i 1) = A' i i := by
      simp [dotProduct, mulVec, Pi.single_apply]
    rw [hval, Complex.pos_iff] at hpos
    exact ⟨hpos.1, Complex.ext rfl hpos.2.symm⟩
  have hBdiag_pos : ∀ i, 0 < (B' i i).re ∧ B' i i = ((B' i i).re : ℂ) := fun i => by
    have hne0 : (Pi.single i (1 : ℂ) : ι → ℂ) ≠ 0 := fun h =>
      (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h i)
    have hpos := hB'.dotProduct_mulVec_pos hne0
    have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ (B' *ᵥ Pi.single i 1) = B' i i := by
      simp [dotProduct, mulVec, Pi.single_apply]
    rw [hval, Complex.pos_iff] at hpos
    exact ⟨hpos.1, Complex.ext rfl hpos.2.symm⟩
  let r : ι → ℝ := fun i => (B' i i).re / (A' i i).re
  have hr_pos : ∀ i, 0 < r i := fun i => div_pos (hBdiag_pos i).1 (hAdiag_pos i).1
  have hlam : ∀ i, lam i = r i / 2 := fun i => by
    have h := hcomp1 i i
    rw [(hAdiag_pos i).2, (hBdiag_pos i).2, ← Complex.ofReal_mul] at h
    have hR := Complex.ofReal_injective h
    have ha_ne : (A' i i).re ≠ 0 := (hAdiag_pos i).1.ne'
    dsimp only [r]
    field_simp [ha_ne]
    linarith
  have hmu : ∀ i, mu i = (2 * r i)⁻¹ := fun i => by
    have h := hcomp2 i i
    rw [(hAdiag_pos i).2, (hBdiag_pos i).2, ← Complex.ofReal_mul] at h
    have hR := Complex.ofReal_injective h
    have hb_ne : (B' i i).re ≠ 0 := (hBdiag_pos i).1.ne'
    have ha_ne : (A' i i).re ≠ 0 := (hAdiag_pos i).1.ne'
    dsimp only [r]
    field_simp [ha_ne, hb_ne]
    linarith
  have hB_eq_r : ∀ i j, B' i j = (r i : ℂ) * A' i j ∧ B' i j = (r j : ℂ) * A' i j := by
    intro i j
    by_cases h0 : A' i j = 0
    · have hB0 : B' i j = 0 := by rw [← hcomp1 i j, h0, mul_zero]
      simp [h0, hB0]
    · have hprod : (((lam i + lam j) * (mu i + mu j) : ℝ) : ℂ) * A' i j = A' i j := by
        have hc := hcomp2 i j
        rw [← hcomp1 i j, ← mul_assoc, ← Complex.ofReal_mul, mul_comm (mu i + mu j)] at hc
        exact hc
      have h1_C : (((lam i + lam j) * (mu i + mu j) : ℝ) : ℂ) = 1 :=
        mul_right_cancel₀ h0 (by simpa using hprod)
      have h1_R : (lam i + lam j) * (mu i + mu j) = 1 := Complex.ofReal_injective h1_C
      rw [hlam i, hlam j, hmu i, hmu j] at h1_R
      have hri := (hr_pos i).ne'
      have hrj := (hr_pos j).ne'
      have hsq0 : (r i - r j) ^ 2 = 0 := by
        field_simp [hri, hrj] at h1_R
        nlinarith
      have hrij : r i = r j := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have hsum : lam i + lam j = r i := by rw [hlam i, hlam j, hrij]; ring
      constructor
      · rw [← hcomp1 i j, hsum]
      · rw [← hcomp1 i j, hsum, hrij]
  have hcomm' : A' * B' = B' * A' := by
    ext i k
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hB_eq_r j k).1, (hB_eq_r i j).2]
    ring
  rw [Commute, SemiconjBy]
  have hArec : A = U * A' * Uᴴ := by
    calc A = (U * Uᴴ) * A * (U * Uᴴ) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
      _ = U * A' * Uᴴ := by simp only [A', Matrix.mul_assoc]
  have hBrec : B = U * B' * Uᴴ := by
    calc B = (U * Uᴴ) * B * (U * Uᴴ) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
      _ = U * B' * Uᴴ := by simp only [B', Matrix.mul_assoc]
  rw [hArec, hBrec]
  calc
    U * A' * Uᴴ * (U * B' * Uᴴ)
        = U * (A' * (Uᴴ * U) * B') * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (A' * B') * Uᴴ := by rw [hUU', Matrix.mul_one]
    _ = U * (B' * A') * Uᴴ := by rw [hcomm']
    _ = U * (B' * (Uᴴ * U) * A') * Uᴴ := by rw [hUU', Matrix.mul_one]
    _ = U * B' * Uᴴ * (U * A' * Uᴴ) := by simp only [Matrix.mul_assoc]


end Papers.arxiv_2205_14142
