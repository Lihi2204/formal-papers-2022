module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryuji Takagi, Hiroyasu Tajima, Mile Gu,
   "Universal Sampling Lower Bounds for Quantum Error Mitigation", arXiv:2208.09178,
   https://arxiv.org/abs/2208.09178, DOI: https://doi.org/10.1103/PhysRevLett.131.210602.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09178.QuantumTools
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Katsube–Tajima–Sagawa Observable-Fluctuation Bound (Appendix C)

This module proves:

* `Papers.arxiv_2208_09178.abs_expVal_sub_le_purifiedDistance_mul_stdDev`: the
  Katsube–Tajima–Sagawa observable-fluctuation inequality (Appendix C, `main.tex:672`).
* `Papers.arxiv_2208_09178.trailingProcess_abs_mean_sub_le_purifiedDistance`: specialization to
  arbitrary (possibly continuous-outcome) trailing quantum processes (`main.tex:683`).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_09178

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Katsube–Tajima–Sagawa Inequality (Appendix C, eqs. (672) and (683)) -/

/-- Standard deviation `σ_O(ρ) = √(Tr(O² ρ) - Tr(O ρ)²)` of a Hermitian observable `O` in state
`ρ`. -/
@[expose] def observableStdDev (O ρ : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (expVal (O * O) ρ - expVal O ρ ^ 2)

/-- **Katsube–Tajima–Sagawa inequality** (Appendix C, eq. (672)):
for any Hermitian observable `O` and density matrices `η, τ`,
`|Tr[O(η - τ)]| ≤ D_F(η, τ) * (σ_O(η) + σ_O(τ) + |Tr[O(η - τ)]|)`. -/
theorem abs_expVal_sub_le_purifiedDistance_mul_stdDev
    {O η τ : Matrix ι ι ℂ} (hO : O.IsHermitian)
    (hη : IsDensityMatrix η) (hτ : IsDensityMatrix τ) :
    |expVal O η - expVal O τ| ≤
      purifiedDistance η τ *
        (observableStdDev O η + observableStdDev O τ + |expVal O η - expVal O τ|) := by
  let ψ₀ := canonicalPurif η
  let φ := canonicalPurif τ
  obtain ⟨U, hU, hinner⟩ := exists_localUnitary_inner_eq_rootFidelity ψ₀ φ
  let ψ : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ ψ₀.ofLp)
  set r : ℝ := rootFidelity η τ
  have hr0 : 0 ≤ r := rootFidelity_nonneg η τ
  have hψ_red : Cslib.Quantum.partialTraceRight (pureState ψ) = η := by
    have hpt := partialTraceRight_pureState_eq_coefficients ψ
    rw [hpt]
    simp only [ψ, ψ₀, coefficients_one_kronecker, coefficients_canonicalPurif]
    have hUT : Uᵀ * Uᵀᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (transpose_mem_unitaryGroup_iff.mpr hU)
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUT, Matrix.one_mul]
    have hH : (CFC.sqrt η)ᴴ = CFC.sqrt η :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg η)).isHermitian.eq
    rw [hH]
    exact CFC.sqrt_mul_sqrt_self η hη.posSemidef.nonneg
  have hφ_red : Cslib.Quantum.partialTraceRight (pureState φ) = τ :=
    partialTraceRight_canonicalPurif hτ.posSemidef
  have hψ_norm : ‖ψ‖ = 1 := by
    have htr := trace_pureState ψ
    rw [← Cslib.Quantum.trace_partialTraceRight, hψ_red, hη.trace_eq_one] at htr
    have hsqc : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) := htr.symm
    have hsq : ‖ψ‖ ^ 2 = 1 := by exact_mod_cast hsqc
    nlinarith [norm_nonneg ψ]
  have hφ_norm : ‖φ‖ = 1 := norm_canonicalPurif hτ
  have hψφ : inner ℂ ψ φ = (r : ℂ) := by
    rw [hinner, partialTraceRight_canonicalPurif hη.posSemidef, hφ_red]
  have hφψ : inner ℂ φ ψ = (r : ℂ) := by
    rw [← inner_conj_symm, hψφ, Complex.conj_ofReal]
  set μ : ℝ := (expVal O η + expVal O τ) / 2
  set B : Matrix ι ι ℂ := O - (μ : ℂ) • (1 : Matrix ι ι ℂ)
  have hB : B.IsHermitian := by
    unfold Matrix.IsHermitian
    simp only [B, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hO.eq,
      Complex.star_def, Complex.conj_ofReal]
  let A : Matrix (ι × ι) (ι × ι) ℂ := B ⊗ₖ (1 : Matrix ι ι ℂ)
  have hA : A.IsHermitian := by
    unfold Matrix.IsHermitian
    simp [A, conjTranspose_kronecker, hB.eq]
  have hexp_pt : ∀ (X : Matrix ι ι ℂ) (v : EuclideanSpace ℂ (ι × ι)),
      inner ℂ v (WithLp.toLp 2 ((X ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ v.ofLp)) =
        (X * Cslib.Quantum.partialTraceRight (pureState v)).trace := by
    intro X v
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Cslib.Quantum.partialTraceRight_apply, pureState_apply, Pi.star_apply]
    rw [Fintype.sum_prod_type]
    have hlhs : ∀ i k,
        (∑ x : ι × ι, (X i x.1 * if k = x.2 then 1 else 0) * v.ofLp x) =
          ∑ j : ι, X i j * v.ofLp (j, k) := by
      intro i k
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hl; simp [Ne.symm hl]
      · intro h; exact absurd (Finset.mem_univ k) h
    simp_rw [hlhs, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  let Aψ : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 (A *ᵥ ψ.ofLp)
  let Aφ : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 (A *ᵥ φ.ofLp)
  have hd₁_norm : ‖ψ - (r : ℂ) • φ‖ = purifiedDistance η τ := by
    have hsq : ‖ψ - (r : ℂ) • φ‖ ^ 2 = 1 - r ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), hψ_norm, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hr0, hφ_norm, inner_smul_right, hψφ]
      simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      ring
    rw [purifiedDistance_eq_sqrt, fidelity_eq_sq_rootFidelity,
      ← Real.sqrt_sq (norm_nonneg (ψ - (r : ℂ) • φ)), hsq]
  have hd₂_norm : ‖φ - (r : ℂ) • ψ‖ = purifiedDistance η τ := by
    have hsq : ‖φ - (r : ℂ) • ψ‖ ^ 2 = 1 - r ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), hφ_norm, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hr0, hψ_norm, inner_smul_right, hφψ]
      simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      ring
    rw [purifiedDistance_eq_sqrt, fidelity_eq_sq_rootFidelity,
      ← Real.sqrt_sq (norm_nonneg (φ - (r : ℂ) • ψ)), hsq]
  have hA_symm : ∀ u v : EuclideanSpace ℂ (ι × ι),
      inner ℂ (WithLp.toLp 2 (A *ᵥ u.ofLp)) v = inner ℂ u (WithLp.toLp 2 (A *ᵥ v.ofLp)) := by
    intro u v
    simp only [EuclideanSpace.inner_eq_star_dotProduct]
    change v.ofLp ⬝ᵥ star (A *ᵥ u.ofLp) = (A *ᵥ v.ofLp) ⬝ᵥ star u.ofLp
    rw [dotProduct_comm v.ofLp, dotProduct_comm (A *ᵥ v.ofLp), Matrix.star_mulVec,
      Matrix.dotProduct_mulVec, hA.eq]
  have halg : (inner ℂ ψ Aψ).re - (inner ℂ φ Aφ).re =
      (inner ℂ Aψ (ψ - (r : ℂ) • φ)).re - (inner ℂ (φ - (r : ℂ) • ψ) Aφ).re := by
    rw [inner_sub_right, inner_smul_right, inner_sub_left, inner_smul_left]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_ofReal, zero_mul, sub_zero]
    have h1 : (inner ℂ Aψ ψ).re = (inner ℂ ψ Aψ).re := by rw [hA_symm ψ ψ]
    have h2 : (inner ℂ Aψ φ).re = (inner ℂ ψ Aφ).re := by rw [hA_symm ψ φ]
    rw [h1, h2]
    ring
  have hcs : |(inner ℂ ψ Aψ).re - (inner ℂ φ Aφ).re| ≤
      purifiedDistance η τ * (‖Aψ‖ + ‖Aφ‖) := by
    rw [halg]
    have h1 : |(inner ℂ Aψ (ψ - (r : ℂ) • φ)).re| ≤ ‖Aψ‖ * ‖ψ - (r : ℂ) • φ‖ :=
      (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    have h2 : |(inner ℂ (φ - (r : ℂ) • ψ) Aφ).re| ≤ ‖φ - (r : ℂ) • ψ‖ * ‖Aφ‖ :=
      (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    have htri := abs_sub (inner ℂ Aψ (ψ - (r : ℂ) • φ)).re (inner ℂ (φ - (r : ℂ) • ψ) Aφ).re
    rw [hd₁_norm] at h1
    rw [hd₂_norm] at h2
    linarith
  have hdiff : (inner ℂ ψ Aψ).re - (inner ℂ φ Aφ).re = expVal O η - expVal O τ := by
    rw [hexp_pt B ψ, hexp_pt B φ, hψ_red, hφ_red]
    simp only [B, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul,
      hη.trace_eq_one, hτ.trace_eq_one, smul_eq_mul, mul_one, Complex.sub_re,
      Complex.ofReal_re, expVal_eq_trace_re]
    ring
  have hnorm_bound : ∀ (v : EuclideanSpace ℂ (ι × ι)) (ρ : Matrix ι ι ℂ),
      Cslib.Quantum.partialTraceRight (pureState v) = ρ → IsDensityMatrix ρ →
      ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ observableStdDev O ρ + |expVal O ρ - μ| := by
    intro v ρ hv_red hρ
    have hsq : ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 =
        (expVal (O * O) ρ - expVal O ρ ^ 2) + (expVal O ρ - μ) ^ 2 := by
      have h1 : (‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 : ℝ) =
          (inner ℂ (WithLp.toLp 2 (A *ᵥ v.ofLp)) (WithLp.toLp 2 (A *ᵥ v.ofLp))).re := by
        simp [← Complex.ofReal_pow]
      rw [h1, hA_symm v (WithLp.toLp 2 (A *ᵥ v.ofLp))]
      have hA2 : WithLp.toLp 2 (A *ᵥ (WithLp.toLp 2 (A *ᵥ v.ofLp)).ofLp) =
          WithLp.toLp 2 (((B * B) ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ v.ofLp) := by
        ext p
        change (A *ᵥ (A *ᵥ v.ofLp)) p = (((B * B) ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ v.ofLp) p
        rw [Matrix.mulVec_mulVec]
        have hAA : A * A = (B * B) ⊗ₖ (1 : Matrix ι ι ℂ) := by
          simp only [A, ← mul_kronecker_mul, Matrix.mul_one]
        rw [hAA]
      rw [hA2, hexp_pt (B * B) v, hv_red]
      have hBB : B * B = O * O - ((2 * μ : ℝ) : ℂ) • O +
          ((μ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
        simp only [B, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one]
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul]
        push_cast
        ring
      rw [hBB, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
        trace_add, trace_sub, trace_smul, trace_smul, hρ.trace_eq_one]
      simp only [Complex.add_re, Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_one, expVal_eq_trace_re]
      ring
    have hvar_nonneg : 0 ≤ expVal (O * O) ρ - expVal O ρ ^ 2 := by
      let C : Matrix ι ι ℂ := O - (expVal O ρ : ℂ) • (1 : Matrix ι ι ℂ)
      have hC : C.IsHermitian := by
        unfold Matrix.IsHermitian
        simp only [C, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hO.eq,
          Complex.star_def, Complex.conj_ofReal]
      have hge0 : 0 ≤ (C * ρ * Cᴴ).trace.re :=
        (Complex.nonneg_iff.mp (hρ.posSemidef.mul_mul_conjTranspose_same C).trace_nonneg).1
      have heq : (C * ρ * Cᴴ).trace.re = expVal (O * O) ρ - expVal O ρ ^ 2 := by
        rw [Matrix.trace_mul_cycle, hC.eq]
        have hCC : C * C = O * O - ((2 * expVal O ρ : ℝ) : ℂ) • O +
            ((expVal O ρ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
          simp only [C, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one]
          ext i j
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul]
          push_cast
          ring
        rw [hCC, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
          trace_add, trace_sub, trace_smul, trace_smul, hρ.trace_eq_one]
        simp only [Complex.add_re, Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_one, expVal_eq_trace_re]
        ring
      linarith
    have hrhs_nonneg : 0 ≤ observableStdDev O ρ + |expVal O ρ - μ| :=
      add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
    have hsq_le : ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 ≤
        (observableStdDev O ρ + |expVal O ρ - μ|) ^ 2 := by
      rw [hsq]
      unfold observableStdDev
      rw [add_sq, Real.sq_sqrt hvar_nonneg, sq_abs]
      nlinarith [Real.sqrt_nonneg (expVal (O * O) ρ - expVal O ρ ^ 2), abs_nonneg (expVal O ρ - μ)]
    nlinarith [norm_nonneg (WithLp.toLp 2 (A *ᵥ v.ofLp))]
  have hAψ := hnorm_bound ψ η hψ_red hη
  have hAφ := hnorm_bound φ τ hφ_red hτ
  have hμ1 : |expVal O η - μ| = |expVal O η - expVal O τ| / 2 := by
    have : expVal O η - μ = (expVal O η - expVal O τ) / 2 := by simp [μ]; ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hμ2 : |expVal O τ - μ| = |expVal O η - expVal O τ| / 2 := by
    have : expVal O τ - μ = -(expVal O η - expVal O τ) / 2 := by simp [μ]; ring
    rw [this, neg_div, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hdiff] at hcs
  have hDF0 : 0 ≤ purifiedDistance η τ := purifiedDistance_nonneg η τ
  have hsum_le : ‖Aψ‖ + ‖Aφ‖ ≤
      observableStdDev O η + observableStdDev O τ + |expVal O η - expVal O τ| := by
    linarith [hAψ, hAφ, hμ1, hμ2]
  exact hcs.trans (mul_le_mul_of_nonneg_left hsum_le hDF0)

/-- Finite-POVM Katsube–Tajima–Sagawa fluctuation bound (`main.tex:683`). -/
private theorem finitePOVM_abs_mean_sub_le_purifiedDistance {N K : ℕ}
    (M : POVM (Fin K) (Fin N → ι)) (readout : Fin K → ℝ)
    {τ₁ τ₂ : Matrix (Fin N → ι) (Fin N → ι) ℂ}
    (hτ₁ : IsDensityMatrix τ₁) (hτ₂ : IsDensityMatrix τ₂) :
    |(TrailingProcess.ofFinitePOVM M readout).mean τ₁ -
        (TrailingProcess.ofFinitePOVM M readout).mean τ₂| ≤
      purifiedDistance τ₁ τ₂ *
        ((TrailingProcess.ofFinitePOVM M readout).stdDev τ₁ +
          (TrailingProcess.ofFinitePOVM M readout).stdDev τ₂ +
          |(TrailingProcess.ofFinitePOVM M readout).mean τ₁ -
            (TrailingProcess.ofFinitePOVM M readout).mean τ₂|) := by
  let P := TrailingProcess.ofFinitePOVM M readout
  let e : Fin K × (Fin N → ι) ≃ Fin (K * Fintype.card (Fin N → ι)) :=
    (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin (Fin N → ι))).trans finProdFinEquiv
  let Φ : QuantumChannel (Fin N → ι) (Fin K) :=
    { numKraus := K * Fintype.card (Fin N → ι)
      kraus := fun j =>
        let p := e.symm j
        Matrix.of fun k x => if k = p.1 then CFC.sqrt (M.effect p.1) p.2 x else 0
      trace_preserving := by
        rw [← e.sum_comp]
        simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
        ext x y
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.of_apply]
        have hinner : ∀ k : Fin K,
            (∑ i : Fin N → ι, ∑ r : Fin K,
                star (if r = k then CFC.sqrt (M.effect k) i x else 0) *
                  (if r = k then CFC.sqrt (M.effect k) i y else 0)) =
              M.effect k x y := by
          intro k
          have h1 : ∀ i : Fin N → ι,
              (∑ r : Fin K,
                  star (if r = k then CFC.sqrt (M.effect k) i x else 0) *
                    (if r = k then CFC.sqrt (M.effect k) i y else 0)) =
                (CFC.sqrt (M.effect k))ᴴ x i * CFC.sqrt (M.effect k) i y := by
            intro i
            rw [Finset.sum_eq_single k]
            · simp [Matrix.conjTranspose_apply]
            · intro r _ hr; simp [hr]
            · intro h; exact absurd (Finset.mem_univ k) h
          simp_rw [h1]
          have hmul : ∑ i : Fin N → ι,
              (CFC.sqrt (M.effect k))ᴴ x i * CFC.sqrt (M.effect k) i y =
              ((CFC.sqrt (M.effect k))ᴴ * CFC.sqrt (M.effect k)) x y := rfl
          rw [hmul]
          have hH : (CFC.sqrt (M.effect k))ᴴ = CFC.sqrt (M.effect k) :=
            (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
          rw [hH, CFC.sqrt_mul_sqrt_self _ (M.posSemidef k).nonneg]
        simp_rw [hinner]
        have hsum : ∑ k : Fin K, M.effect k x y = (∑ k : Fin K, M.effect k) x y := by simp
        rw [hsum, M.sum_effect] }
  have hΦ_apply : ∀ τ : Matrix (Fin N → ι) (Fin N → ι) ℂ, τ.PosSemidef →
      Φ.apply τ = diagonal fun k : Fin K => (M.densityProb τ k : ℂ) := by
    intro τ hτ
    rw [QuantumChannel.apply_eq_sum]
    simp only [Φ]
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    ext k l
    by_cases hkl : k = l
    · subst hkl
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.diagonal_apply, ↓reduceIte]
      rw [Finset.sum_eq_single k]
      · have hH : (CFC.sqrt (M.effect k))ᴴ = CFC.sqrt (M.effect k) :=
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
        have heq : (M.effect k * τ).trace =
            (CFC.sqrt (M.effect k) * τ * (CFC.sqrt (M.effect k))ᴴ).trace := by
          rw [Matrix.trace_mul_cycle, hH, CFC.sqrt_mul_sqrt_self _ (M.posSemidef k).nonneg]
        have hprob : (M.densityProb τ k : ℂ) = (M.effect k * τ).trace := by
          have hpsd : (CFC.sqrt (M.effect k) * τ * (CFC.sqrt (M.effect k))ᴴ).PosSemidef :=
            hτ.mul_mul_conjTranspose_same _
          have htr_re : ((M.effect k * τ).trace.re : ℂ) = (M.effect k * τ).trace := by
            rw [heq]
            have hnn := hpsd.trace_nonneg
            exact Complex.ext (Complex.ofReal_re _)
              (by rw [Complex.ofReal_im]; exact (Complex.nonneg_iff.mp hnn).2)
          rw [← htr_re]
          rfl
        rw [hprob, heq]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          ↓reduceIte]
      · intro r _ hr
        simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ k) h
    · simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.diagonal_apply, hkl, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun i _ =>
        Finset.sum_eq_zero fun x _ => ?_
      by_cases hlr : l = r
      · subst hlr
        simp [hkl]
      · simp [hlr]
  let O : Matrix (Fin K) (Fin K) ℂ := diagonal fun k => (readout k : ℂ)
  have hO : O.IsHermitian := Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext k; simp)
  have h1 := Φ.apply_isDensityMatrix hτ₁
  have h2 := Φ.apply_isDensityMatrix hτ₂
  have hkts := abs_expVal_sub_le_purifiedDistance_mul_stdDev hO h1 h2
  have hexp_eq : ∀ τ : Matrix (Fin N → ι) (Fin N → ι) ℂ, τ.PosSemidef →
      expVal O (Φ.apply τ) = P.mean τ := by
    intro τ hτ
    rw [hΦ_apply τ hτ, expVal_eq_trace_re, TrailingProcess.mean_ofFinitePOVM M readout hτ]
    unfold O
    rw [diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  have hstd_eq : ∀ τ : Matrix (Fin N → ι) (Fin N → ι) ℂ, IsDensityMatrix τ →
      observableStdDev O (Φ.apply τ) = P.stdDev τ := by
    intro τ hτ
    unfold observableStdDev
    rw [TrailingProcess.stdDev_eq_sqrt_variance,
      TrailingProcess.variance_ofFinitePOVM M readout hτ.posSemidef]
    congr 1
    rw [hexp_eq τ hτ.posSemidef, hΦ_apply τ hτ.posSemidef, expVal_eq_trace_re]
    unfold O
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
    have h2nd : (∑ k : Fin K,
        (((readout k : ℂ) * (readout k : ℂ)) * (M.densityProb τ k : ℂ)).re) =
        ∑ k, M.densityProb τ k * readout k ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    rw [h2nd]
    have hsum1 : ∑ k : Fin K, M.densityProb τ k = 1 := by
      rw [M.sum_densityProb, hτ.trace_eq_one, Complex.one_re]
    have hvar : ∑ k, M.densityProb τ k * (readout k - P.mean τ) ^ 2 =
        (∑ k, M.densityProb τ k * readout k ^ 2) - P.mean τ ^ 2 := by
      have hexp : ∀ k, M.densityProb τ k * (readout k - P.mean τ) ^ 2 =
          M.densityProb τ k * readout k ^ 2 - 2 * P.mean τ * (M.densityProb τ k * readout k) +
            P.mean τ ^ 2 * M.densityProb τ k := fun k => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsum1, ← TrailingProcess.mean_ofFinitePOVM M readout hτ.posSemidef]
      ring
    linarith
  rw [hexp_eq τ₁ hτ₁.posSemidef, hexp_eq τ₂ hτ₂.posSemidef,
    hstd_eq τ₁ hτ₁, hstd_eq τ₂ hτ₂] at hkts
  have hdp := purifiedDistance_apply_le Φ hτ₁.posSemidef hτ₂.posSemidef
  have hnn : 0 ≤ P.stdDev τ₁ + P.stdDev τ₂ + |P.mean τ₁ - P.mean τ₂| :=
    add_nonneg (add_nonneg (P.stdDev_nonneg _) (P.stdDev_nonneg _)) (abs_nonneg _)
  exact hkts.trans (mul_le_mul_of_nonneg_right hdp hnn)

/-- Specialization of Katsube–Tajima–Sagawa (Appendix C, `main.tex:683`) to any general
(possibly continuous-outcome) `TrailingProcess` with finite second moments:
`|⟨Ê(τ₁)⟩ - ⟨Ê(τ₂)⟩| ≤ D_F(τ₁, τ₂) * (σ(Ê(τ₁)) + σ(Ê(τ₂)) + |⟨Ê(τ₁)⟩ - ⟨Ê(τ₂)⟩|)`. -/
theorem trailingProcess_abs_mean_sub_le_purifiedDistance {N : ℕ}
    (P : TrailingProcess ι N) {τ₁ τ₂ : Matrix (Fin N → ι) (Fin N → ι) ℂ}
    (hτ₁ : IsDensityMatrix τ₁) (hτ₂ : IsDensityMatrix τ₂)
    (hint₁ : MeasureTheory.Integrable (fun a : ℝ => a ^ 2) (P.probMeasure τ₁))
    (hint₂ : MeasureTheory.Integrable (fun a : ℝ => a ^ 2) (P.probMeasure τ₂)) :
    |P.mean τ₁ - P.mean τ₂| ≤
      purifiedDistance τ₁ τ₂ *
        (P.stdDev τ₁ + P.stdDev τ₂ + |P.mean τ₁ - P.mean τ₂|) := by
  let _ : MeasureTheory.IsProbabilityMeasure (P.probMeasure τ₁) :=
    P.isProbabilityMeasure_probMeasure hτ₁
  let _ : MeasureTheory.IsProbabilityMeasure (P.probMeasure τ₂) :=
    P.isProbabilityMeasure_probMeasure hτ₂
  -- Dyadic partition of `[-n, n)` into `2 * (n * 2^n)` bins plus the complement tail.
  let M_cnt (n : ℕ) : ℕ := n * 2 ^ n
  let B (n : ℕ) (j : Fin (2 * M_cnt n + 1)) : Set ℝ :=
    if j.1 < 2 * M_cnt n then
      let k : ℤ := (j.1 : ℤ) - (M_cnt n : ℤ)
      Set.Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n)
    else
      (Set.Ico (-(n : ℝ)) (n : ℝ))ᶜ
  let r (n : ℕ) (j : Fin (2 * M_cnt n + 1)) : ℝ :=
    if j.1 < M_cnt n then
      let k : ℤ := (j.1 : ℤ) - (M_cnt n : ℤ)
      ((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n
    else if j.1 < 2 * M_cnt n then
      let k : ℤ := (j.1 : ℤ) - (M_cnt n : ℤ)
      (k : ℝ) / (2 : ℝ) ^ n
    else 0
  let s (n : ℕ) (a : ℝ) : ℝ :=
    ∑ j : Fin (2 * M_cnt n + 1), (B n j).indicator (fun _ => r n j) a
  have hB_meas : ∀ n j, MeasurableSet (B n j) := fun n j => by
    dsimp [B]; split_ifs
    · exact measurableSet_Ico
    · exact measurableSet_Ico.compl
  have hB_sub : ∀ n (j : Fin (2 * M_cnt n + 1)), j.1 < 2 * M_cnt n →
      B n j ⊆ Set.Ico (-(n : ℝ)) (n : ℝ) := by
    intro n j hj a ha
    dsimp [B] at ha; simp only [hj, ↓reduceIte] at ha
    have hk_lo : -((M_cnt n : ℕ) : ℝ) ≤ ((j.1 : ℤ) - (M_cnt n : ℤ) : ℤ) := by
      have : -(M_cnt n : ℤ) ≤ (j.1 : ℤ) - (M_cnt n : ℤ) := by omega
      exact_mod_cast this
    have hk_hi : (((j.1 : ℤ) - (M_cnt n : ℤ) + 1 : ℤ) : ℝ) ≤ ((M_cnt n : ℕ) : ℝ) := by
      have : (j.1 : ℤ) - (M_cnt n : ℤ) + 1 ≤ (M_cnt n : ℤ) := by omega
      exact_mod_cast this
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hM_eq : ((M_cnt n : ℕ) : ℝ) = (n : ℝ) * (2 : ℝ) ^ n := by
      dsimp [M_cnt]; push_cast; ring
    have hlo : -(n : ℝ) ≤ (((j.1 : ℤ) - (M_cnt n : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ n := by
      rw [le_div_iff₀ h2pos]; push_cast at hk_lo ⊢; linarith
    have hhi : (((j.1 : ℤ) - (M_cnt n : ℤ) + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n ≤ (n : ℝ) := by
      rw [div_le_iff₀ h2pos]; push_cast at hk_hi ⊢; linarith
    exact ⟨hlo.trans ha.1, ha.2.trans_le hhi⟩
  have hB_disj : ∀ n, Pairwise (Function.onFun Disjoint (B n)) := fun n j₁ j₂ hne => by
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro a ha₁ ha₂
    by_cases h1 : j₁.1 < 2 * M_cnt n <;> by_cases h2 : j₂.1 < 2 * M_cnt n
    · dsimp [B] at ha₁ ha₂; simp only [h1, ↓reduceIte] at ha₁; simp only [h2, ↓reduceIte] at ha₂
      have hj_ne : j₁.1 ≠ j₂.1 := fun h => hne (Fin.ext h)
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      rcases lt_or_gt_of_ne hj_ne with hlt | hlt
      · have hle : (((j₁.1 : ℤ) - (M_cnt n : ℤ) + 1 : ℤ) : ℝ) ≤
            (((j₂.1 : ℤ) - (M_cnt n : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast (by omega :
            (j₁.1 : ℤ) - (M_cnt n : ℤ) + 1 ≤ (j₂.1 : ℤ) - (M_cnt n : ℤ))
        have hdiv := div_le_div_of_nonneg_right hle h2pos.le
        linarith [ha₁.2, ha₂.1]
      · have hle : (((j₂.1 : ℤ) - (M_cnt n : ℤ) + 1 : ℤ) : ℝ) ≤
            (((j₁.1 : ℤ) - (M_cnt n : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast (by omega :
            (j₂.1 : ℤ) - (M_cnt n : ℤ) + 1 ≤ (j₁.1 : ℤ) - (M_cnt n : ℤ))
        have hdiv := div_le_div_of_nonneg_right hle h2pos.le
        linarith [ha₂.2, ha₁.1]
    · have ha1' := hB_sub n j₁ h1 ha₁
      dsimp [B] at ha₂; simp only [h2, ↓reduceIte] at ha₂
      exact ha₂ ha1'
    · have ha2' := hB_sub n j₂ h2 ha₂
      dsimp [B] at ha₁; simp only [h1, ↓reduceIte] at ha₁
      exact ha₁ ha2'
    · have hj1 : j₁.1 = 2 * M_cnt n := by omega
      have hj2 : j₂.1 = 2 * M_cnt n := by omega
      exact hne (Fin.ext (hj1.trans hj2.symm))
  have hB_univ : ∀ n, (⋃ j : Fin (2 * M_cnt n + 1), B n j) = Set.univ := fun n => by
    ext a
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases ha : a ∈ Set.Ico (-(n : ℝ)) (n : ℝ)
    · have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      let k : ℤ := ⌊a * (2 : ℝ) ^ n⌋
      have hk_lo : -((M_cnt n : ℕ) : ℤ) ≤ k := by
        refine Int.le_floor.mpr ?_
        dsimp [M_cnt]; push_cast
        have := mul_le_mul_of_nonneg_right ha.1 h2pos.le
        linarith
      have hk_hi : k < ((M_cnt n : ℕ) : ℤ) := by
        refine Int.floor_lt.mpr ?_
        dsimp [M_cnt]; push_cast
        have := mul_lt_mul_of_pos_right ha.2 h2pos
        linarith
      let m : ℕ := (k + (M_cnt n : ℤ)).toNat
      have hm_lt : m < 2 * M_cnt n := by omega
      let j : Fin (2 * M_cnt n + 1) := ⟨m, by omega⟩
      refine ⟨j, ?_⟩
      dsimp [B, j]; simp only [hm_lt, ↓reduceIte]
      have hkj : (j.1 : ℤ) - (M_cnt n : ℤ) = k := by dsimp [j, m]; omega
      rw [hkj]
      refine ⟨?_, ?_⟩
      · rw [div_le_iff₀ h2pos]; exact Int.floor_le _
      · rw [lt_div_iff₀ h2pos]; push_cast; exact Int.lt_floor_add_one _
    · refine ⟨Fin.last (2 * M_cnt n), ?_⟩
      dsimp [B]; simp [ha]
  have hs_abs_le : ∀ n a, |s n a| ≤ |a| := fun n a => by
    have ha_mem : ∃ j, a ∈ B n j :=
      Set.mem_iUnion.mp ((Set.ext_iff.mp (hB_univ n) a).mpr trivial)
    obtain ⟨j₀, hj₀⟩ := ha_mem
    have hs_eq : s n a = r n j₀ := by
      dsimp [s]
      rw [Finset.sum_eq_single j₀]
      · simp [hj₀]
      · intro j _ hj_ne
        have hnot : a ∉ B n j := fun hj =>
          (Set.disjoint_left.mp (hB_disj n hj_ne)) hj hj₀
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hs_eq]
    by_cases h1 : j₀.1 < M_cnt n
    · have hlt : j₀.1 < 2 * M_cnt n := by omega
      dsimp [r, B] at hj₀ ⊢
      simp only [h1, hlt, ↓reduceIte] at hj₀ ⊢
      have hk1 : (((j₀.1 : ℤ) - (M_cnt n : ℤ) + 1 : ℤ) : ℝ) ≤ 0 := by
        exact_mod_cast (by omega : (j₀.1 : ℤ) - (M_cnt n : ℤ) + 1 ≤ 0)
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hr_le0 : (((j₀.1 : ℤ) - (M_cnt n : ℤ) + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hk1 h2pos.le
      rw [abs_of_nonpos hr_le0]
      have ha_neg : a < 0 := lt_of_lt_of_le hj₀.2 hr_le0
      rw [abs_of_neg ha_neg]
      linarith [hj₀.2]
    · by_cases h2 : j₀.1 < 2 * M_cnt n
      · dsimp [r, B] at hj₀ ⊢
        simp only [h1, h2, ↓reduceIte] at hj₀ ⊢
        have hk0 : (0 : ℝ) ≤ (((j₀.1 : ℤ) - (M_cnt n : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast (by omega : 0 ≤ (j₀.1 : ℤ) - (M_cnt n : ℤ))
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hr_nn : 0 ≤ (((j₀.1 : ℤ) - (M_cnt n : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ n :=
          div_nonneg hk0 h2pos.le
        rw [abs_of_nonneg hr_nn]
        have ha_nn : 0 ≤ a := hr_nn.trans hj₀.1
        rw [abs_of_nonneg ha_nn]
        exact hj₀.1
      · dsimp [r]
        simp only [h1, h2, ↓reduceIte, abs_zero]
        exact abs_nonneg a
  have hs_tendsto : ∀ a : ℝ, Filter.Tendsto (fun n => s n a) Filter.atTop (nhds a) := by
    intro a
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt |a|
    have hdiff_le : ∀ n ≥ N₀, |s n a - a| ≤ (1 / 2 : ℝ) ^ n := fun n hn => by
      have ha_ico : a ∈ Set.Ico (-(n : ℝ)) (n : ℝ) := by
        have hNle : |a| < (n : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hn)
        have h := abs_lt.mp hNle
        exact ⟨h.1.le, h.2⟩
      have ha_mem : ∃ j, a ∈ B n j :=
        Set.mem_iUnion.mp ((Set.ext_iff.mp (hB_univ n) a).mpr trivial)
      obtain ⟨j₀, hj₀⟩ := ha_mem
      have hj₀_lt : j₀.1 < 2 * M_cnt n := by
        by_contra hge
        dsimp [B] at hj₀; simp only [hge, ↓reduceIte] at hj₀
        exact hj₀ ha_ico
      have hs_eq : s n a = r n j₀ := by
        dsimp [s]
        rw [Finset.sum_eq_single j₀]
        · simp [hj₀]
        · intro j _ hj_ne
          have hnot : a ∉ B n j := fun hj =>
            (Set.disjoint_left.mp (hB_disj n hj_ne)) hj hj₀
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [hs_eq]
      dsimp [B] at hj₀; simp only [hj₀_lt, ↓reduceIte] at hj₀
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hstep : (((j₀.1 : ℤ) - (M_cnt n : ℤ) + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n -
          (((j₀.1 : ℤ) - (M_cnt n : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by
        push_cast; rw [_root_.one_div_pow]; ring
      dsimp [r]
      split_ifs with h1
      · rw [abs_le]; constructor <;> linarith [hj₀.1, hj₀.2]
      · rw [abs_le]; constructor <;> linarith [hj₀.1, hj₀.2]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    simpa [Real.norm_eq_abs] using hdiff_le n hn
  -- Relate `P_n := ofFinitePOVM (P.toFinitePOVM (B n) ...)` moments to `∫ s n` and `∫ (s n)^2`.
  let P_n (n : ℕ) : TrailingProcess ι N :=
    TrailingProcess.ofFinitePOVM
      (P.toFinitePOVM (B n) (hB_meas n) (hB_disj n) (hB_univ n)) (r n)
  have hmean_eq : ∀ n (τ : Matrix (Fin N → ι) (Fin N → ι) ℂ), IsDensityMatrix τ →
      (P_n n).mean τ = ∫ a : ℝ, s n a ∂(P.probMeasure τ) := by
    intro n τ hτ
    let _ : MeasureTheory.IsProbabilityMeasure (P.probMeasure τ) :=
      P.isProbabilityMeasure_probMeasure hτ
    rw [TrailingProcess.mean_ofFinitePOVM _ _ hτ.posSemidef]
    have hs_ind : ∀ a, s n a = ∑ j : Fin (2 * M_cnt n + 1),
        (B n j).indicator (fun _ => r n j) a := fun _ => rfl
    simp_rw [hs_ind]
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun j _ =>
      (MeasureTheory.integrable_const (r n j)).indicator (hB_meas n j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_indicator (hB_meas n j), MeasureTheory.setIntegral_const,
      smul_eq_mul, P.probMeasure_real hτ.posSemidef (hB_meas n j),
      TrailingProcess.densityProb_toFinitePOVM]
  have h2nd_eq : ∀ n (τ : Matrix (Fin N → ι) (Fin N → ι) ℂ), IsDensityMatrix τ →
      ∑ j : Fin (2 * M_cnt n + 1),
          (P.toFinitePOVM (B n) (hB_meas n) (hB_disj n) (hB_univ n)).densityProb τ j *
            (r n j) ^ 2 =
        ∫ a : ℝ, (s n a) ^ 2 ∂(P.probMeasure τ) := by
    intro n τ hτ
    let _ : MeasureTheory.IsProbabilityMeasure (P.probMeasure τ) :=
      P.isProbabilityMeasure_probMeasure hτ
    have hs2_ind : ∀ a, (s n a) ^ 2 = ∑ j : Fin (2 * M_cnt n + 1),
        (B n j).indicator (fun _ => (r n j) ^ 2) a := fun a => by
      have ha_mem : ∃ j₀, a ∈ B n j₀ :=
        Set.mem_iUnion.mp ((Set.ext_iff.mp (hB_univ n) a).mpr trivial)
      obtain ⟨j₀, hj₀⟩ := ha_mem
      have hL : s n a = r n j₀ := by
        dsimp [s]; rw [Finset.sum_eq_single j₀]
        · simp [hj₀]
        · intro j _ hj_ne
          have hnot : a ∉ B n j := fun hj =>
            (Set.disjoint_left.mp (hB_disj n hj_ne)) hj hj₀
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [hL, Finset.sum_eq_single j₀]
      · simp [hj₀]
      · intro j _ hj_ne
        have hnot : a ∉ B n j := fun hj =>
          (Set.disjoint_left.mp (hB_disj n hj_ne)) hj hj₀
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    simp_rw [hs2_ind]
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun j _ =>
      (MeasureTheory.integrable_const ((r n j) ^ 2)).indicator (hB_meas n j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_indicator (hB_meas n j), MeasureTheory.setIntegral_const,
      smul_eq_mul, P.probMeasure_real hτ.posSemidef (hB_meas n j),
      TrailingProcess.densityProb_toFinitePOVM]
  have hvar_eq : ∀ n (τ : Matrix (Fin N → ι) (Fin N → ι) ℂ), IsDensityMatrix τ →
      (P_n n).variance τ =
        (∫ a : ℝ, (s n a) ^ 2 ∂(P.probMeasure τ)) - ((P_n n).mean τ) ^ 2 := by
    intro n τ hτ
    rw [TrailingProcess.variance_ofFinitePOVM _ _ hτ.posSemidef, ← h2nd_eq n τ hτ]
    let M_n := P.toFinitePOVM (B n) (hB_meas n) (hB_disj n) (hB_univ n)
    have hsum1 : ∑ j : Fin (2 * M_cnt n + 1), M_n.densityProb τ j = 1 := by
      rw [M_n.sum_densityProb, hτ.trace_eq_one, Complex.one_re]
    have hm : (P_n n).mean τ = ∑ j, M_n.densityProb τ j * r n j :=
      TrailingProcess.mean_ofFinitePOVM M_n (r n) hτ.posSemidef
    have hexp : ∀ j, M_n.densityProb τ j * (r n j - (P_n n).mean τ) ^ 2 =
        M_n.densityProb τ j * r n j ^ 2 -
          (2 * (P_n n).mean τ) * (M_n.densityProb τ j * r n j) +
          (P_n n).mean τ ^ 2 * M_n.densityProb τ j := fun j => by ring
    change ∑ j, M_n.densityProb τ j * (r n j - (P_n n).mean τ) ^ 2 =
      ∑ j, M_n.densityProb τ j * r n j ^ 2 - (P_n n).mean τ ^ 2
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hsum1, ← hm]
    ring
  have hP_var_eq : ∀ (τ : Matrix (Fin N → ι) (Fin N → ι) ℂ), IsDensityMatrix τ →
      MeasureTheory.Integrable (fun a : ℝ => a ^ 2) (P.probMeasure τ) →
      P.variance τ = (∫ a : ℝ, a ^ 2 ∂(P.probMeasure τ)) - (P.mean τ) ^ 2 := by
    intro τ hτ hint
    let _ : MeasureTheory.IsProbabilityMeasure (P.probMeasure τ) :=
      P.isProbabilityMeasure_probMeasure hτ
    have hint1 : MeasureTheory.Integrable (fun a : ℝ => a) (P.probMeasure τ) :=
      MeasureTheory.Integrable.mono' ((MeasureTheory.integrable_const (1 : ℝ)).add hint)
        measurable_id.aestronglyMeasurable
        (Filter.Eventually.of_forall fun a => by
          simp only [Real.norm_eq_abs, Pi.add_apply]
          nlinarith [sq_nonneg (|a| - 1 / 2), sq_abs a])
    have hconst : MeasureTheory.Integrable (fun _ : ℝ => (P.mean τ) ^ 2) (P.probMeasure τ) :=
      MeasureTheory.integrable_const _
    have hlin : MeasureTheory.Integrable (fun a : ℝ => 2 * P.mean τ * a) (P.probMeasure τ) :=
      hint1.const_mul (2 * P.mean τ)
    have hsub_int : MeasureTheory.Integrable (fun a : ℝ => a ^ 2 - 2 * P.mean τ * a)
        (P.probMeasure τ) := hint.sub hlin
    have hexp : (fun a : ℝ => (a - P.mean τ) ^ 2) =
        fun a : ℝ => a ^ 2 - 2 * P.mean τ * a + (P.mean τ) ^ 2 := by
      ext a; ring
    rw [TrailingProcess.variance_eq_integral, hexp,
      MeasureTheory.integral_add hsub_int hconst,
      MeasureTheory.integral_sub hint hlin,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const,
      MeasureTheory.probReal_univ, smul_eq_mul, one_mul,
      ← TrailingProcess.mean_eq_integral]
    ring
  have hs_meas : ∀ n, Measurable (s n) := fun n =>
    Finset.measurable_sum _ fun j _ => measurable_const.indicator (hB_meas n j)
  have hmean_tendsto : ∀ (τ : Matrix (Fin N → ι) (Fin N → ι) ℂ), IsDensityMatrix τ →
      MeasureTheory.Integrable (fun a : ℝ => a ^ 2) (P.probMeasure τ) →
      Filter.Tendsto (fun n => (P_n n).mean τ) Filter.atTop (nhds (P.mean τ)) := by
    intro τ hτ hint
    let _ : MeasureTheory.IsProbabilityMeasure (P.probMeasure τ) :=
      P.isProbabilityMeasure_probMeasure hτ
    have hbound : MeasureTheory.Integrable (fun a : ℝ => 1 + a ^ 2) (P.probMeasure τ) :=
      (MeasureTheory.integrable_const (1 : ℝ)).add hint
    have ht : Filter.Tendsto (fun n => ∫ a : ℝ, s n a ∂(P.probMeasure τ))
        Filter.atTop (nhds (∫ a : ℝ, a ∂(P.probMeasure τ))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun a : ℝ => 1 + a ^ 2)
        (fun n => (hs_meas n).aestronglyMeasurable)
        hbound (fun n => Filter.Eventually.of_forall fun a => ?_)
        (Filter.Eventually.of_forall hs_tendsto)
      rw [Real.norm_eq_abs]
      exact (hs_abs_le n a).trans (by nlinarith [sq_nonneg (|a| - 1 / 2), sq_abs a])
    refine ht.congr' (Filter.Eventually.of_forall fun n => (hmean_eq n τ hτ).symm)
  have hstd_tendsto : ∀ (τ : Matrix (Fin N → ι) (Fin N → ι) ℂ), IsDensityMatrix τ →
      MeasureTheory.Integrable (fun a : ℝ => a ^ 2) (P.probMeasure τ) →
      Filter.Tendsto (fun n => (P_n n).stdDev τ) Filter.atTop (nhds (P.stdDev τ)) := by
    intro τ hτ hint
    let _ : MeasureTheory.IsProbabilityMeasure (P.probMeasure τ) :=
      P.isProbabilityMeasure_probMeasure hτ
    have ht2 : Filter.Tendsto (fun n => ∫ a : ℝ, (s n a) ^ 2 ∂(P.probMeasure τ))
        Filter.atTop (nhds (∫ a : ℝ, a ^ 2 ∂(P.probMeasure τ))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun a : ℝ => a ^ 2)
        (fun n => ((hs_meas n).pow_const 2).aestronglyMeasurable)
        hint (fun n => Filter.Eventually.of_forall fun a => ?_)
        (Filter.Eventually.of_forall fun a => (hs_tendsto a).pow 2)
      rw [Real.norm_eq_abs, abs_sq, ← sq_abs (s n a), ← sq_abs a]
      nlinarith [hs_abs_le n a, abs_nonneg (s n a), abs_nonneg a]
    have hvar_t : Filter.Tendsto (fun n => (P_n n).variance τ)
        Filter.atTop (nhds (P.variance τ)) := by
      have hsub := ht2.sub ((hmean_tendsto τ hτ hint).pow 2)
      rw [← hP_var_eq τ hτ hint] at hsub
      exact hsub.congr' (Filter.Eventually.of_forall fun n => (hvar_eq n τ hτ).symm)
    simpa [TrailingProcess.stdDev_eq_sqrt_variance, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hvar_t
  have hL : Filter.Tendsto (fun n => |(P_n n).mean τ₁ - (P_n n).mean τ₂|) Filter.atTop
      (nhds |P.mean τ₁ - P.mean τ₂|) :=
    ((hmean_tendsto τ₁ hτ₁ hint₁).sub (hmean_tendsto τ₂ hτ₂ hint₂)).abs
  have hR : Filter.Tendsto (fun n => purifiedDistance τ₁ τ₂ *
      ((P_n n).stdDev τ₁ + (P_n n).stdDev τ₂ + |(P_n n).mean τ₁ - (P_n n).mean τ₂|))
      Filter.atTop
      (nhds (purifiedDistance τ₁ τ₂ * (P.stdDev τ₁ + P.stdDev τ₂ + |P.mean τ₁ - P.mean τ₂|))) :=
    tendsto_const_nhds.mul
      (((hstd_tendsto τ₁ hτ₁ hint₁).add (hstd_tendsto τ₂ hτ₂ hint₂)).add hL)
  refine le_of_tendsto_of_tendsto' hL hR fun n => ?_
  exact finitePOVM_abs_mean_sub_le_purifiedDistance
    (P.toFinitePOVM (B n) (hB_meas n) (hB_disj n) (hB_univ n)) (r n) hτ₁ hτ₂

end Papers.arxiv_2208_09178

end
