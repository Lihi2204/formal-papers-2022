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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Katsube–Tajima–Sagawa Fluctuation Bound and Appendix D Continuity Bounds

This module proves:

* `Papers.arxiv_2208_09178.abs_expVal_sub_le_purifiedDistance_mul_stdDev`: the
  Katsube–Tajima–Sagawa observable-fluctuation inequality (Appendix C, eq. (672)).
* `Papers.arxiv_2208_09178.trailingProcess_abs_mean_sub_le_purifiedDistance`: specialization to
  arbitrary trailing quantum processes (eq. (683)).
* `Papers.arxiv_2208_09178.logb_inv_fidelity_le_relativeEntropyBitsReal`: eq. (861),
  `log₂(1 / F(τ, η)) ≤ S(τ ‖ η)`.
* `Papers.arxiv_2208_09178.relativeEntropyBitsReal_le_four_mul_traceDistance_sq_div_minEig`:
  eq. (869), `S(τ ‖ η) ≤ 4 D_tr(τ, η)² / λ_min(η)`.
* `Papers.arxiv_2208_09178.relativeEntropyBitsReal_le_winter`: eq. (874), logarithmic-in-`λ_min`
  relative-entropy continuity bound for `0 < D_tr(τ, η) ≤ 1/2`.
* `Papers.arxiv_2208_09178.posSemidef_sub_minEig_localDepolarizing` and
  `Papers.arxiv_2208_09178.posSemidef_sub_minEig_uniformLocalDepolarizing`: eqs. (883) and (889),
  `𝒟_γ^{⊗ M}(σ) ≥ (γ / 2)^M I`.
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

/-- Specialization of Katsube–Tajima–Sagawa (Appendix C, eq. (683)) to any `TrailingProcess`:
`|⟨Ê(τ₁)⟩ - ⟨Ê(τ₂)⟩| ≤ D_F(τ₁, τ₂) * (σ(Ê(τ₁)) + σ(Ê(τ₂)) + |⟨Ê(τ₁)⟩ - ⟨Ê(τ₂)⟩|)`. -/
theorem trailingProcess_abs_mean_sub_le_purifiedDistance {N : ℕ}
    (P : TrailingProcess ι N) {τ₁ τ₂ : Matrix (Fin N → ι) (Fin N → ι) ℂ}
    (hτ₁ : IsDensityMatrix τ₁) (hτ₂ : IsDensityMatrix τ₂) :
    |P.mean τ₁ - P.mean τ₂| ≤
      purifiedDistance τ₁ τ₂ *
        (P.stdDev τ₁ + P.stdDev τ₂ + |P.mean τ₁ - P.mean τ₂|) := by
  let e : Fin P.numOutcomes × (Fin N → ι) ≃ Fin (P.numOutcomes * Fintype.card (Fin N → ι)) :=
    (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin (Fin N → ι))).trans finProdFinEquiv
  let Φ : QuantumChannel (Fin N → ι) (Fin P.numOutcomes) :=
    { numKraus := P.numOutcomes * Fintype.card (Fin N → ι)
      kraus := fun j =>
        let p := e.symm j
        Matrix.of fun k x => if k = p.1 then CFC.sqrt (P.povm.effect p.1) p.2 x else 0
      trace_preserving := by
        rw [← e.sum_comp]
        simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
        ext x y
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.of_apply]
        have hinner : ∀ k : Fin P.numOutcomes,
            (∑ i : Fin N → ι, ∑ r : Fin P.numOutcomes,
                star (if r = k then CFC.sqrt (P.povm.effect k) i x else 0) *
                  (if r = k then CFC.sqrt (P.povm.effect k) i y else 0)) =
              P.povm.effect k x y := by
          intro k
          have h1 : ∀ i : Fin N → ι,
              (∑ r : Fin P.numOutcomes,
                  star (if r = k then CFC.sqrt (P.povm.effect k) i x else 0) *
                    (if r = k then CFC.sqrt (P.povm.effect k) i y else 0)) =
                (CFC.sqrt (P.povm.effect k))ᴴ x i * CFC.sqrt (P.povm.effect k) i y := by
            intro i
            rw [Finset.sum_eq_single k]
            · simp [Matrix.conjTranspose_apply]
            · intro r _ hr; simp [hr]
            · intro h; exact absurd (Finset.mem_univ k) h
          simp_rw [h1]
          have hmul : ∑ i : Fin N → ι,
              (CFC.sqrt (P.povm.effect k))ᴴ x i * CFC.sqrt (P.povm.effect k) i y =
              ((CFC.sqrt (P.povm.effect k))ᴴ * CFC.sqrt (P.povm.effect k)) x y := rfl
          rw [hmul]
          have hH : (CFC.sqrt (P.povm.effect k))ᴴ = CFC.sqrt (P.povm.effect k) :=
            (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
          rw [hH, CFC.sqrt_mul_sqrt_self _ (P.povm.posSemidef k).nonneg]
        simp_rw [hinner]
        have hsum : ∑ k : Fin P.numOutcomes, P.povm.effect k x y =
            (∑ k : Fin P.numOutcomes, P.povm.effect k) x y := by simp
        rw [hsum, P.povm.sum_effect] }
  have hΦ_apply : ∀ τ : Matrix (Fin N → ι) (Fin N → ι) ℂ, τ.PosSemidef →
      Φ.apply τ = diagonal fun k : Fin P.numOutcomes => (P.prob τ k : ℂ) := by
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
      · have hH : (CFC.sqrt (P.povm.effect k))ᴴ = CFC.sqrt (P.povm.effect k) :=
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
        have heq : (P.povm.effect k * τ).trace =
            (CFC.sqrt (P.povm.effect k) * τ * (CFC.sqrt (P.povm.effect k))ᴴ).trace := by
          rw [Matrix.trace_mul_cycle, hH, CFC.sqrt_mul_sqrt_self _ (P.povm.posSemidef k).nonneg]
        have hprob : (P.prob τ k : ℂ) = (P.povm.effect k * τ).trace := by
          have hpsd : (CFC.sqrt (P.povm.effect k) * τ * (CFC.sqrt (P.povm.effect k))ᴴ).PosSemidef :=
            hτ.mul_mul_conjTranspose_same _
          have htr_re : ((P.povm.effect k * τ).trace.re : ℂ) = (P.povm.effect k * τ).trace := by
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
  let O : Matrix (Fin P.numOutcomes) (Fin P.numOutcomes) ℂ :=
    diagonal fun k => (P.readout k : ℂ)
  have hO : O.IsHermitian := Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext k; simp)
  have h1 := Φ.apply_isDensityMatrix hτ₁
  have h2 := Φ.apply_isDensityMatrix hτ₂
  have hkts := abs_expVal_sub_le_purifiedDistance_mul_stdDev hO h1 h2
  have hexp_eq : ∀ τ : Matrix (Fin N → ι) (Fin N → ι) ℂ, τ.PosSemidef →
      expVal O (Φ.apply τ) = P.mean τ := by
    intro τ hτ
    rw [hΦ_apply τ hτ, expVal_eq_trace_re, TrailingProcess.mean_eq_sum]
    unfold O
    rw [diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  have hstd_eq : ∀ τ : Matrix (Fin N → ι) (Fin N → ι) ℂ, IsDensityMatrix τ →
      observableStdDev O (Φ.apply τ) = P.stdDev τ := by
    intro τ hτ
    unfold observableStdDev
    rw [TrailingProcess.stdDev_eq_sqrt_variance, TrailingProcess.variance_eq_sum]
    congr 1
    rw [hexp_eq τ hτ.posSemidef, hΦ_apply τ hτ.posSemidef, expVal_eq_trace_re]
    unfold O
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
    have h2nd : (∑ k : Fin P.numOutcomes,
        (((P.readout k : ℂ) * (P.readout k : ℂ)) * (P.prob τ k : ℂ)).re) =
        ∑ k, P.prob τ k * P.readout k ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    rw [h2nd]
    have hvar : ∑ k, P.prob τ k * (P.readout k - P.mean τ) ^ 2 =
        (∑ k, P.prob τ k * P.readout k ^ 2) - P.mean τ ^ 2 := by
      have hexp : ∀ k, P.prob τ k * (P.readout k - P.mean τ) ^ 2 =
          P.prob τ k * P.readout k ^ 2 - 2 * P.mean τ * (P.prob τ k * P.readout k) +
            P.mean τ ^ 2 * P.prob τ k := fun k => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [P.sum_prob hτ, ← TrailingProcess.mean_eq_sum]
      ring
    linarith
  rw [hexp_eq τ₁ hτ₁.posSemidef, hexp_eq τ₂ hτ₂.posSemidef,
    hstd_eq τ₁ hτ₁, hstd_eq τ₂ hτ₂] at hkts
  have hdp := purifiedDistance_apply_le Φ hτ₁.posSemidef hτ₂.posSemidef
  have hnn : 0 ≤ P.stdDev τ₁ + P.stdDev τ₂ + |P.mean τ₁ - P.mean τ₂| :=
    add_nonneg (add_nonneg (P.stdDev_nonneg _) (P.stdDev_nonneg _)) (abs_nonneg _)
  exact hkts.trans (mul_le_mul_of_nonneg_right hdp hnn)

/-! ### Appendix D Continuity Bounds (eqs. (861), (869), (874)) -/

/-- **Appendix D eq. (861)** (Hayashi 2016):
`log₂(1 / F(τ, η)) ≤ S_bits(τ ‖ η)` for density matrices with `SupportLE τ η`. -/
theorem logb_inv_fidelity_le_relativeEntropyBitsReal {τ η : Matrix ι ι ℂ}
    (hτ : IsDensityMatrix τ) (hη : IsDensityMatrix η) (hs : SupportLE τ η) :
    Real.logb 2 (1 / fidelity τ η) ≤ relativeEntropyBitsReal τ η := by
  have hexp := exp_neg_half_relativeEntropyReal_le_rootFidelity hτ hη hs
  have hsq : Real.exp (-relativeEntropyReal τ η) ≤ fidelity τ η := by
    rw [fidelity_eq_sq_rootFidelity]
    have h2 : Real.exp (-relativeEntropyReal τ η / 2) ^ 2 ≤ rootFidelity τ η ^ 2 := by
      nlinarith [Real.exp_pos (-relativeEntropyReal τ η / 2), rootFidelity_nonneg τ η]
    rw [← Real.exp_nat_mul] at h2
    have heq : (2 : ℕ) * (-relativeEntropyReal τ η / 2) = -relativeEntropyReal τ η := by ring
    rwa [heq] at h2
  have hlog := Real.log_le_log (Real.exp_pos _) hsq
  rw [Real.log_exp] at hlog
  rw [Real.logb, relativeEntropyBitsReal_eq_div_log_two, one_div, Real.log_inv]
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt log_two_pos)

omit [Fintype ι] in
/-- Helper: if `(η - lamMin • 1).PosSemidef` with `0 < lamMin`, then every eigenvalue of `η` is at
least `lamMin` and `η.PosDef`. -/
theorem posDef_of_minEig_lower {η : Matrix ι ι ℂ} {lamMin : ℝ}
    (hlam : 0 < lamMin) (hge : (η - (lamMin : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef) :
    η.PosDef := by
  have hη : η = (η - (lamMin : ℂ) • (1 : Matrix ι ι ℂ)) + (lamMin : ℂ) • (1 : Matrix ι ι ℂ) := by
    abel
  have h1 : ((lamMin : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
    have hsmul : (lamMin : ℂ) • (1 : Matrix ι ι ℂ) = lamMin • (1 : Matrix ι ι ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [hsmul]
    exact Matrix.PosDef.one.smul hlam
  rw [hη]
  exact ⟨hge.1.add h1.1, fun x hx => by
    have hsum : (x.sum fun i xi => x.sum fun j xj =>
          star xi * ((η - (lamMin : ℂ) • (1 : Matrix ι ι ℂ)) +
            (lamMin : ℂ) • (1 : Matrix ι ι ℂ)) i j * xj) =
        (x.sum fun i xi => x.sum fun j xj =>
          star xi * (η - (lamMin : ℂ) • (1 : Matrix ι ι ℂ)) i j * xj) +
        (x.sum fun i xi => x.sum fun j xj =>
          star xi * ((lamMin : ℂ) • (1 : Matrix ι ι ℂ)) i j * xj) := by
      simp only [Matrix.add_apply, mul_add, add_mul, Finsupp.sum_add]
    rw [hsum]
    exact add_pos_of_nonneg_of_pos (hge.2 x) (h1.2 hx)⟩

theorem eigenvalues_ge_of_minEig_lower {η : Matrix ι ι ℂ} {lamMin : ℝ}
    (hη : η.IsHermitian) (hge : (η - (lamMin : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef) (j : ι) :
    lamMin ≤ hη.eigenvalues j := by
  let v := (hη.eigenvectorBasis j).ofLp
  have hv1 : star v ⬝ᵥ v = 1 := by
    have hnorm : ‖hη.eigenvectorBasis j‖ = 1 := hη.eigenvectorBasis.orthonormal.1 j
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hη.eigenvectorBasis j)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, hnorm] at h
    simpa [v] using h
  have hv_eig : η *ᵥ v = (hη.eigenvalues j : ℂ) • v := by
    have := hη.mulVec_eigenvectorBasis j
    simpa [v, Complex.real_smul] using this
  have hnn := hge.dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv_eig, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, hv1, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hnn
  have hre := (Complex.nonneg_iff.mp hnn).1
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  linarith

/-- **Appendix D eq. (869)** (Audenaert–Eisert 2005):
for density matrices `τ, η` with `η ≥ lamMin • 1` (`lamMin > 0`),
`S_bits(τ ‖ η) ≤ 4 D_tr(τ, η)² / lamMin`. -/
theorem relativeEntropyBitsReal_le_four_mul_traceDistance_sq_div_minEig
    {τ η : Matrix ι ι ℂ} {lamMin : ℝ}
    (hτ : IsDensityMatrix τ) (hη : IsDensityMatrix η) (hlam : 0 < lamMin)
    (hge : (η - (lamMin : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef) :
    relativeEntropyBitsReal τ η ≤ 4 * traceDistance τ η ^ 2 / lamMin := by
  have hHτ := hτ.posSemidef.isHermitian
  have hHη := hη.posSemidef.isHermitian
  let Uτ : Matrix ι ι ℂ := (hHτ.eigenvectorUnitary : Matrix ι ι ℂ)
  let Uη : Matrix ι ι ℂ := (hHη.eigenvectorUnitary : Matrix ι ι ℂ)
  let W : Matrix ι ι ℂ := Uτᴴ * Uη
  let a := hHτ.eigenvalues
  let b := hHη.eigenvalues
  have ha0 : ∀ i, 0 ≤ a i := fun i => hτ.posSemidef.eigenvalues_nonneg i
  have hb_ge : ∀ j, lamMin ≤ b j := eigenvalues_ge_of_minEig_lower hHη hge
  have hb_pos : ∀ j, 0 < b j := fun j => lt_of_lt_of_le hlam (hb_ge j)
  -- Row and column sums of `|W_{ij}|^2` equal 1
  have hrow : ∀ i, ∑ j, Complex.normSq (W i j) = 1 :=
    sum_eigenbasis_overlap_row hHτ hHη
  have hcol : ∀ j, ∑ i, Complex.normSq (W i j) = 1 := by
    intro j
    have hW_col : (Wᴴ * W) j j = 1 := by
      have hWW : Wᴴ * W = 1 := by
        simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        have hUτ : Uτ * Uτᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hHτ.eigenvectorUnitary.2
        have hUη : Uηᴴ * Uη = 1 := Unitary.coe_star_mul_self hHη.eigenvectorUnitary
        rw [← Matrix.mul_assoc Uτ, hUτ, Matrix.one_mul, hUη]
      rw [hWW, Matrix.one_apply_eq]
    have hsum : (Wᴴ * W) j j = ∑ i, (Complex.normSq (W i j) : ℂ) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    rw [hsum] at hW_col
    have := congrArg Complex.re hW_col
    simpa using this
  have ha_sum : ∑ i, a i = 1 := by
    have hUU : Uτᴴ * Uτ = 1 := Unitary.coe_star_mul_self hHτ.eigenvectorUnitary
    have hspec : τ = Uτ * diagonal (fun i => (a i : ℂ)) * Uτᴴ := by
      simpa [Uτ, a, Unitary.conjStarAlgAut_apply, Function.comp_def,
        Matrix.star_eq_conjTranspose] using hHτ.spectral_theorem
    have htr : τ.trace = ∑ i, (a i : ℂ) := by
      conv_lhs => rw [hspec]
      rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, trace_diagonal]
    rw [hτ.trace_eq_one] at htr
    have := congrArg Complex.re htr.symm
    simpa using this
  have hb_sum : ∑ j, b j = 1 := by
    have hUU : Uηᴴ * Uη = 1 := Unitary.coe_star_mul_self hHη.eigenvectorUnitary
    have hspec : η = Uη * diagonal (fun j => (b j : ℂ)) * Uηᴴ := by
      simpa [Uη, b, Unitary.conjStarAlgAut_apply, Function.comp_def,
        Matrix.star_eq_conjTranspose] using hHη.spectral_theorem
    have htr : η.trace = ∑ j, (b j : ℂ) := by
      conv_lhs => rw [hspec]
      rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, trace_diagonal]
    rw [hη.trace_eq_one] at htr
    have := congrArg Complex.re htr.symm
    simpa using this
  -- Pointwise log bound: `a * (log a - log b) - (a - b) ≤ (a - b)^2 / b` for `a ≥ 0, b > 0`
  have hpt : ∀ x y : ℝ, 0 ≤ x → 0 < y →
      x * Real.log x - x * Real.log y - (x - y) ≤ (x - y) ^ 2 / y := by
    intro x y hx hy
    by_cases hx0 : x = 0
    · subst hx0
      simp only [zero_mul, sub_zero, zero_sub, neg_sq]
      have h1 : (0 : ℝ) ≤ y := le_of_lt hy
      have h2 : y ^ 2 / y = y := by field_simp
      linarith
    · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hlog : Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hxpos hy)
      rw [Real.log_div (ne_of_gt hxpos) (ne_of_gt hy)] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hx
      have hring : x * (x / y - 1) - (x - y) = (x - y) ^ 2 / y := by
        field_simp
      linarith
  -- Step 1: `relativeEntropyReal τ η ≤ (1 / lamMin) * ∑_{i,j} (a_i - b_j)^2 * |W_{ij}|^2`
  have hrel_le_frob : relativeEntropyReal τ η ≤
      (∑ i, ∑ j, (a i - b j) ^ 2 * Complex.normSq (W i j)) / lamMin := by
    rw [relativeEntropyReal_eq_sum_eigenbasis hHτ hHη]
    have hzero : ∑ i, ∑ j, (a i - b j) * Complex.normSq (W i j) = 0 := by
      have h1 : ∑ i, ∑ j, a i * Complex.normSq (W i j) = 1 := by
        calc
          ∑ i, ∑ j, a i * Complex.normSq (W i j)
            = ∑ i, a i * ∑ j, Complex.normSq (W i j) := by
              refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ i, a i := by simp [hrow]
          _ = 1 := ha_sum
      have h2 : ∑ i, ∑ j, b j * Complex.normSq (W i j) = 1 := by
        rw [Finset.sum_comm]
        calc
          ∑ j, ∑ i, b j * Complex.normSq (W i j)
            = ∑ j, b j * ∑ i, Complex.normSq (W i j) := by
              refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ j, b j := by simp [hcol]
          _ = 1 := hb_sum
      have hsub : ∀ i j, (a i - b j) * Complex.normSq (W i j) =
          a i * Complex.normSq (W i j) - b j * Complex.normSq (W i j) := fun i j => by ring
      simp_rw [hsub, Finset.sum_sub_distrib]
      linarith
    have hsum_le :
        ∑ i, ∑ j, (a i * Real.log (a i) - a i * Real.log (b j) - (a i - b j)) *
            Complex.normSq (W i j) ≤
          ∑ i, ∑ j, ((a i - b j) ^ 2 / lamMin) * Complex.normSq (W i j) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
      have h1 := hpt (a i) (b j) (ha0 i) (hb_pos j)
      have h2 : (a i - b j) ^ 2 / b j ≤ (a i - b j) ^ 2 / lamMin :=
        div_le_div_of_nonneg_left (sq_nonneg _) hlam (hb_ge j)
      exact h1.trans h2
    have hlhs_eq :
        ∑ i, ∑ j, (a i * Real.log (a i) - a i * Real.log (b j) - (a i - b j)) *
            Complex.normSq (W i j) =
          ∑ i, ∑ j, (a i * Real.log (a i) - a i * Real.log (b j)) *
            Complex.normSq (W i j) := by
      have hsplit : ∀ i j,
          (a i * Real.log (a i) - a i * Real.log (b j) - (a i - b j)) * Complex.normSq (W i j) =
            (a i * Real.log (a i) - a i * Real.log (b j)) * Complex.normSq (W i j) -
              (a i - b j) * Complex.normSq (W i j) := fun i j => by ring
      simp_rw [hsplit, Finset.sum_sub_distrib]
      linarith
    have hrhs_eq :
        ∑ i, ∑ j, ((a i - b j) ^ 2 / lamMin) * Complex.normSq (W i j) =
          (∑ i, ∑ j, (a i - b j) ^ 2 * Complex.normSq (W i j)) / lamMin := by
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hlhs_eq, hrhs_eq] at hsum_le
    exact hsum_le
  -- Step 2: `∑_{i,j} (a_i - b_j)^2 * |W_{ij}|^2 = ((τ - η) * (τ - η)).trace.re`
  have hfrob_eq : ∑ i, ∑ j, (a i - b j) ^ 2 * Complex.normSq (W i j) =
      ((τ - η) * (τ - η)).trace.re := by
    have hspecτ : τ = Uτ * diagonal (fun i => (a i : ℂ)) * Uτᴴ := by
      simpa [Uτ, a, Unitary.conjStarAlgAut_apply, Function.comp_def,
        Matrix.star_eq_conjTranspose] using hHτ.spectral_theorem
    have hspecη : η = Uη * diagonal (fun j => (b j : ℂ)) * Uηᴴ := by
      simpa [Uη, b, Unitary.conjStarAlgAut_apply, Function.comp_def,
        Matrix.star_eq_conjTranspose] using hHη.spectral_theorem
    have hτ2 : (τ * τ).trace.re = ∑ i, a i ^ 2 := by
      have hUU : Uτᴴ * Uτ = 1 := Unitary.coe_star_mul_self hHτ.eigenvectorUnitary
      have h2 : τ * τ = Uτ * diagonal (fun i => ((a i ^ 2 : ℝ) : ℂ)) * Uτᴴ := by
        conv_lhs => rw [hspecτ]
        have hmid : (Uτ * diagonal (fun i => (a i : ℂ)) * Uτᴴ) *
            (Uτ * diagonal (fun i => (a i : ℂ)) * Uτᴴ) =
            Uτ * (diagonal (fun i => (a i : ℂ)) * ((Uτᴴ * Uτ) *
              diagonal (fun i => (a i : ℂ)))) * Uτᴴ := by simp only [Matrix.mul_assoc]
        rw [hmid, hUU, Matrix.one_mul, diagonal_mul_diagonal]
        congr 3; funext i; push_cast; ring
      rw [h2, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, trace_diagonal, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => (Complex.ofReal_re _)
    have hη2 : (η * η).trace.re = ∑ j, b j ^ 2 := by
      have hUU : Uηᴴ * Uη = 1 := Unitary.coe_star_mul_self hHη.eigenvectorUnitary
      have h2 : η * η = Uη * diagonal (fun j => ((b j ^ 2 : ℝ) : ℂ)) * Uηᴴ := by
        conv_lhs => rw [hspecη]
        have hmid : (Uη * diagonal (fun j => (b j : ℂ)) * Uηᴴ) *
            (Uη * diagonal (fun j => (b j : ℂ)) * Uηᴴ) =
            Uη * (diagonal (fun j => (b j : ℂ)) * ((Uηᴴ * Uη) *
              diagonal (fun j => (b j : ℂ)))) * Uηᴴ := by simp only [Matrix.mul_assoc]
        rw [hmid, hUU, Matrix.one_mul, diagonal_mul_diagonal]
        congr 3; funext j; push_cast; ring
      rw [h2, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, trace_diagonal, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => (Complex.ofReal_re _)
    have hτη : (τ * η).trace.re = ∑ i, ∑ j, a i * b j * Complex.normSq (W i j) := by
      have hmul : (τ * η).trace =
          (diagonal (fun i => (a i : ℂ)) * W * diagonal (fun j => (b j : ℂ)) * Wᴴ).trace := by
        conv_lhs => rw [hspecτ, hspecη]
        have hW : Uηᴴ * Uτ = Wᴴ := by simp [W, conjTranspose_mul, conjTranspose_conjTranspose]
        calc
          (Uτ * diagonal (fun i => (a i : ℂ)) * Uτᴴ *
              (Uη * diagonal (fun j => (b j : ℂ)) * Uηᴴ)).trace
            = (Uτ * (diagonal (fun i => (a i : ℂ)) * (Uτᴴ * Uη) *
                diagonal (fun j => (b j : ℂ)) * Uηᴴ)).trace := by
              simp only [Matrix.mul_assoc]
          _ = ((diagonal (fun i => (a i : ℂ)) * (Uτᴴ * Uη) *
                diagonal (fun j => (b j : ℂ)) * Uηᴴ) * Uτ).trace :=
              Matrix.trace_mul_comm _ _
          _ = (diagonal (fun i => (a i : ℂ)) * W * diagonal (fun j => (b j : ℂ)) * Wᴴ).trace := by
              rw [Matrix.mul_assoc (diagonal (fun i => (a i : ℂ)) * (Uτᴴ * Uη) *
                diagonal (fun j => (b j : ℂ))), hW]
      rw [hmul]
      have hentry : ∀ i j,
          (diagonal (fun i => (a i : ℂ)) * W * diagonal (fun j => (b j : ℂ))) i j =
            (a i : ℂ) * W i j * (b j : ℂ) := fun i j => by
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        hentry, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hmul_c : (a i : ℂ) * W i j * (b j : ℂ) * star (W i j) =
          ((a i * b j * Complex.normSq (W i j) : ℝ) : ℂ) := by
        have hns : W i j * star (W i j) = (Complex.normSq (W i j) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj]
        calc
          (a i : ℂ) * W i j * (b j : ℂ) * star (W i j)
            = (a i : ℂ) * (b j : ℂ) * (W i j * star (W i j)) := by ring
          _ = (a i : ℂ) * (b j : ℂ) * (Complex.normSq (W i j) : ℂ) := by rw [hns]
          _ = ((a i * b j * Complex.normSq (W i j) : ℝ) : ℂ) := by push_cast; ring
      rw [hmul_c, Complex.ofReal_re]
    have hητ : (η * τ).trace.re = (τ * η).trace.re := by rw [Matrix.trace_mul_comm]
    have hexp : ((τ - η) * (τ - η)).trace.re =
        (τ * τ).trace.re - 2 * (τ * η).trace.re + (η * η).trace.re := by
      have h1 : (τ - η) * (τ - η) = τ * τ - τ * η - η * τ + η * η := by
        simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
      rw [h1, trace_add, trace_sub, trace_sub]
      simp only [Complex.add_re, Complex.sub_re, hητ]
      ring
    rw [hexp, hτ2, hη2, hτη]
    have hexp_sum : ∑ i, ∑ j, (a i - b j) ^ 2 * Complex.normSq (W i j) =
        (∑ i, ∑ j, a i ^ 2 * Complex.normSq (W i j)) -
          2 * (∑ i, ∑ j, a i * b j * Complex.normSq (W i j)) +
          (∑ i, ∑ j, b j ^ 2 * Complex.normSq (W i j)) := by
      have hterm : ∀ i j, (a i - b j) ^ 2 * Complex.normSq (W i j) =
          a i ^ 2 * Complex.normSq (W i j) - 2 * (a i * b j * Complex.normSq (W i j)) +
            b j ^ 2 * Complex.normSq (W i j) := fun i j => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ i, ∑ j, a i ^ 2 * Complex.normSq (W i j) = ∑ i, a i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, hrow i, mul_one]
    have h2 : ∑ i, ∑ j, b j ^ 2 * Complex.normSq (W i j) = ∑ j, b j ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, hcol j, mul_one]
    rw [hexp_sum, h1, h2]
  -- Step 3: `((τ - η) * (τ - η)).trace.re ≤ 2 * traceDistance τ η ^ 2`
  have hfrob_le_tr : ((τ - η) * (τ - η)).trace.re ≤ 2 * traceDistance τ η ^ 2 := by
    set Δ := τ - η
    have hΔH : Δ.IsHermitian := hHτ.sub hHη
    set U : Matrix ι ι ℂ := (hΔH.eigenvectorUnitary : Matrix ι ι ℂ)
    have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hΔH.eigenvectorUnitary
    have hspec : Δ = U * diagonal (fun i => (hΔH.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def,
        Matrix.star_eq_conjTranspose] using hΔH.spectral_theorem
    have htr0 : ∑ i, hΔH.eigenvalues i = 0 := by
      have hΔtr : Δ.trace = 0 := by simp [Δ, hτ.trace_eq_one, hη.trace_eq_one]
      have htr_eq : Δ.trace = ∑ i, (hΔH.eigenvalues i : ℂ) := by
        conv_lhs => rw [hspec]
        rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, trace_diagonal]
      rw [htr_eq] at hΔtr
      have := congrArg Complex.re hΔtr
      simpa using this
    have hsum_sq : ∑ i, hΔH.eigenvalues i ^ 2 = (Δ * Δ).trace.re := by
      have hΔ2 : Δ * Δ = U * diagonal (fun i => ((hΔH.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
        conv_lhs => rw [hspec]
        have hmid : (U * diagonal (fun i => (hΔH.eigenvalues i : ℂ)) * Uᴴ) *
            (U * diagonal (fun i => (hΔH.eigenvalues i : ℂ)) * Uᴴ) =
            U * (diagonal (fun i => (hΔH.eigenvalues i : ℂ)) * ((Uᴴ * U) *
              diagonal (fun i => (hΔH.eigenvalues i : ℂ)))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
        rw [hmid, hUU, Matrix.one_mul, diagonal_mul_diagonal]
        congr 3; funext i; push_cast; ring
      rw [hΔ2, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, trace_diagonal, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => (Complex.ofReal_re _).symm
    set Spos := Finset.univ.filter fun i => 0 ≤ hΔH.eigenvalues i
    set Sneg := Finset.univ.filter fun i => ¬ (0 ≤ hΔH.eigenvalues i)
    set P := ∑ i ∈ Spos, hΔH.eigenvalues i
    set Q := ∑ i ∈ Sneg, (-hΔH.eigenvalues i)
    have hPQ : P = Q := by
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i => 0 ≤ hΔH.eigenvalues i) (fun i => hΔH.eigenvalues i)).symm
      rw [htr0] at hpart
      have hneg : ∑ i ∈ Sneg, hΔH.eigenvalues i = -Q := by simp [Q, Finset.sum_neg_distrib]
      linarith
    have hT : traceDistance τ η = P := by
      unfold traceDistance
      rw [hΔH.traceNorm_eq_sum_abs_eigenvalues]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 ≤ hΔH.eigenvalues i)]
      have h1 : ∑ i ∈ Spos, |hΔH.eigenvalues i| = P :=
        Finset.sum_congr rfl fun i hi => abs_of_nonneg (Finset.mem_filter.mp hi).2
      have h2 : ∑ i ∈ Sneg, |hΔH.eigenvalues i| = Q :=
        Finset.sum_congr rfl fun i hi => abs_of_neg (not_le.mp (Finset.mem_filter.mp hi).2)
      rw [h1, h2, hPQ]; ring
    have hsq_le : ∑ i, hΔH.eigenvalues i ^ 2 ≤ P ^ 2 + Q ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 ≤ hΔH.eigenvalues i)]
      have h1 : ∑ i ∈ Spos, hΔH.eigenvalues i ^ 2 ≤ P ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun i hi => (Finset.mem_filter.mp hi).2
      have h2 : ∑ i ∈ Sneg, hΔH.eigenvalues i ^ 2 ≤ Q ^ 2 := by
        have heq : ∑ i ∈ Sneg, hΔH.eigenvalues i ^ 2 = ∑ i ∈ Sneg, (-hΔH.eigenvalues i) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [heq]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun i hi => by
          have := (Finset.mem_filter.mp hi).2; linarith
      linarith
    rw [← hsum_sq, hT]
    rw [← hPQ] at hsq_le
    linarith
  -- Step 4: divide by `Real.log 2 > 1/2` so `2 / ln 2 < 4`
  have hnats : relativeEntropyReal τ η ≤ 2 * traceDistance τ η ^ 2 / lamMin := by
    rw [hfrob_eq] at hrel_le_frob
    exact hrel_le_frob.trans (div_le_div_of_nonneg_right hfrob_le_tr (le_of_lt hlam))
  rw [relativeEntropyBitsReal_eq_div_log_two]
  have hlog_pos : 0 < Real.log 2 := log_two_pos
  have hlog_half : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
  have hnn : 0 ≤ traceDistance τ η ^ 2 / lamMin := div_nonneg (sq_nonneg _) (le_of_lt hlam)
  calc
    relativeEntropyReal τ η / Real.log 2
      ≤ (2 * traceDistance τ η ^ 2 / lamMin) / Real.log 2 :=
        div_le_div_of_nonneg_right hnats (le_of_lt hlog_pos)
    _ = (2 / Real.log 2) * (traceDistance τ η ^ 2 / lamMin) := by ring
    _ ≤ 4 * (traceDistance τ η ^ 2 / lamMin) := by
        refine mul_le_mul_of_nonneg_right ?_ hnn
        rw [div_le_iff₀ hlog_pos]
        linarith
    _ = 4 * traceDistance τ η ^ 2 / lamMin := by ring

/-- **Appendix D eq. (874)** (Audenaert–Eisert 2005 / Winter 2016 continuity bound): for density
matrices `τ, η` on `ℂ^ι` with `0 < D_tr(τ, η) ≤ 1/2` and `η ≥ lamMin • 1` (`lamMin > 0`),
`S_bits(τ ‖ η) ≤ (2 / ln 2) * D_tr(τ, η) *`
`  [log₂ |ι| + log₂(2 / D_tr(τ, η)) + (1/2) log₂(1 / lamMin)]`. -/
theorem relativeEntropyBitsReal_le_winter [Nonempty ι]
    {τ η : Matrix ι ι ℂ} {lamMin : ℝ}
    (hτ : IsDensityMatrix τ) (hη : IsDensityMatrix η)
    (hlam : 0 < lamMin) (hge : (η - (lamMin : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef)
    (hTpos : 0 < traceDistance τ η) (hTle : traceDistance τ η ≤ 1 / 2) :
    relativeEntropyBitsReal τ η ≤
      (2 / Real.log 2) * traceDistance τ η *
        (Real.logb 2 (Fintype.card ι) + Real.logb 2 (2 / traceDistance τ η) +
          (1 / 2) * Real.logb 2 (1 / lamMin)) := by
  set T : ℝ := traceDistance τ η
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  have hlog2_lt : Real.log 2 < 1 := log_two_lt_one
  -- Spectral decomposition of `Δ = τ - η = Δ₊ - Δ₋` with `Δ₊, Δ₋ ≥ 0` and `Tr(Δ₊) = Tr(Δ₋) = T`
  set Δ := τ - η
  have hΔH : Δ.IsHermitian := hτ.posSemidef.isHermitian.sub hη.posSemidef.isHermitian
  set U : Matrix ι ι ℂ := (hΔH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hΔH.eigenvectorUnitary
  have hspec : Δ = U * diagonal (fun i => (hΔH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose] using hΔH.spectral_theorem
  let Δpos : Matrix ι ι ℂ :=
    U * diagonal (fun i => ((max (hΔH.eigenvalues i) 0 : ℝ) : ℂ)) * Uᴴ
  let Δneg : Matrix ι ι ℂ :=
    U * diagonal (fun i => ((max (-hΔH.eigenvalues i) 0 : ℝ) : ℂ)) * Uᴴ
  have hΔpos_psd : Δpos.PosSemidef := by
    refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
    exact Matrix.posSemidef_diagonal_iff.mpr fun i =>
      Complex.nonneg_iff.mpr ⟨le_max_right _ _, rfl⟩
  have hΔneg_psd : Δneg.PosSemidef := by
    refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
    exact Matrix.posSemidef_diagonal_iff.mpr fun i =>
      Complex.nonneg_iff.mpr ⟨le_max_right _ _, rfl⟩
  have hΔ_eq : Δ = Δpos - Δneg := by
    rw [hspec]
    dsimp only [Δpos, Δneg]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]
      rw [← Complex.ofReal_sub]
      congr 1
      have := max_zero_sub_max_neg_zero_eq_self (hΔH.eigenvalues i)
      -- `max x 0 - max (-x) 0 = x`
      rcases le_total 0 (hΔH.eigenvalues i) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · simp [Matrix.diagonal_apply_ne _ hij]
  have htr_pos_neg : Δpos.trace.re - Δneg.trace.re = 0 := by
    have h0 : Δ.trace = 0 := by simp [Δ, hτ.trace_eq_one, hη.trace_eq_one]
    rw [hΔ_eq, trace_sub] at h0
    have := congrArg Complex.re h0
    simpa using this
  have htr_sum : Δpos.trace.re + Δneg.trace.re = 2 * T := by
    have htr_p : Δpos.trace.re = ∑ i, max (hΔH.eigenvalues i) 0 := by
      dsimp only [Δpos]
      rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, trace_diagonal, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
    have htr_n : Δneg.trace.re = ∑ i, max (-hΔH.eigenvalues i) 0 := by
      dsimp only [Δneg]
      rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, trace_diagonal, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
    rw [htr_p, htr_n, ← Finset.sum_add_distrib]
    have habs : ∀ i, max (hΔH.eigenvalues i) 0 + max (-hΔH.eigenvalues i) 0 =
        |hΔH.eigenvalues i| := fun i => by
      rcases le_total 0 (hΔH.eigenvalues i) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
      · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]
    simp_rw [habs]
    have hTdef : T = (1 / 2 : ℝ) * ∑ i, |hΔH.eigenvalues i| := by
      unfold T traceDistance
      rw [hΔH.traceNorm_eq_sum_abs_eigenvalues]
      ring
    linarith
  have htr_Δpos : Δpos.trace.re = T := by linarith
  have htr_Δneg : Δneg.trace.re = T := by linarith
  have htr_Δpos_c : Δpos.trace = (T : ℂ) := by
    have hnn := hΔpos_psd.trace_nonneg
    exact Complex.ext (by rw [Complex.ofReal_re]; exact htr_Δpos)
      (by rw [Complex.ofReal_im]; exact (Complex.nonneg_iff.mp hnn).2.symm)
  have htr_Δneg_c : Δneg.trace = (T : ℂ) := by
    have hnn := hΔneg_psd.trace_nonneg
    exact Complex.ext (by rw [Complex.ofReal_re]; exact htr_Δneg)
      (by rw [Complex.ofReal_im]; exact (Complex.nonneg_iff.mp hnn).2.symm)
  -- Part 1 (Winter 2016): `S(η) - S(τ) ≤ T ln d + (1+T)ln(1+T) - T ln T`
  have hvn_diff : η.vonNeumannEntropy - τ.vonNeumannEntropy ≤
      T * Real.log (Fintype.card ι) + ((1 + T) * Real.log (1 + T) - T * Real.log T) := by
    let ρpos : Matrix ι ι ℂ := T⁻¹ • Δpos
    let ρneg : Matrix ι ι ℂ := T⁻¹ • Δneg
    have hρpos_psd : ρpos.PosSemidef := hΔpos_psd.smul (inv_nonneg.mpr (le_of_lt hTpos))
    have hρneg_psd : ρneg.PosSemidef := hΔneg_psd.smul (inv_nonneg.mpr (le_of_lt hTpos))
    have hρneg_tr : ρneg.trace = 1 := by
      have hsmul : ρneg = ((T⁻¹ : ℝ) : ℂ) • Δneg := by
        ext i j; simp [ρneg, Complex.real_smul]
      rw [hsmul, trace_smul, htr_Δneg_c, smul_eq_mul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (ne_of_gt hTpos), Complex.ofReal_one]
    have h1T_pos : 0 < 1 + T := by linarith
    set p : ℝ := 1 / (1 + T)
    set q : ℝ := T / (1 + T)
    have hp0 : 0 ≤ p := div_nonneg (by norm_num) (le_of_lt h1T_pos)
    have hq0 : 0 ≤ q := div_nonneg (le_of_lt hTpos) (le_of_lt h1T_pos)
    have hpq : p + q = 1 := by
      simp only [p, q]
      field_simp
    -- The two convex decompositions of `ω = p • η + q • ρpos = p • τ + q • ρneg`
    let ω : Matrix ι ι ℂ := p • η + q • ρpos
    have hω_eq : ω = p • τ + q • ρneg := by
      have hq_smul : ∀ M : Matrix ι ι ℂ, q • (T⁻¹ • M) = p • M := fun M => by
        rw [smul_smul]
        congr 1
        simp only [p, q]
        field_simp
      dsimp only [ω, ρpos, ρneg]
      rw [hq_smul Δpos, hq_smul Δneg, ← smul_add, ← smul_add]
      congr 1
      have hadd : η + Δpos = τ + Δneg := by
        have : τ - η = Δpos - Δneg := hΔ_eq
        exact eq_of_sub_eq_zero (by
          rw [show η + Δpos - (τ + Δneg) = (Δpos - Δneg) - (τ - η) by abel, ← this, sub_self])
      exact hadd
    -- Lower bound on `ω.vonNeumannEntropy` by concavity
    have hlow : p * η.vonNeumannEntropy ≤ ω.vonNeumannEntropy := by
      have hconc := Matrix.sum_mul_vonNeumannEntropy_le (s := (Finset.univ : Finset (Fin 2)))
        (p := ![p, q]) (ρ := ![η, ρpos])
        (fun i _ => by fin_cases i <;> assumption)
        (by simp [Fin.sum_univ_two, hpq])
        (fun i _ => by fin_cases i <;> first | exact hη.posSemidef | exact hρpos_psd)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hconc
      have hρpos_tr : ρpos.trace.re ≤ 1 := by
        have hsmul : ρpos = ((T⁻¹ : ℝ) : ℂ) • Δpos := by
          ext i j; simp [ρpos, Complex.real_smul]
        rw [hsmul, trace_smul, htr_Δpos_c, smul_eq_mul, ← Complex.ofReal_mul,
          inv_mul_cancel₀ (ne_of_gt hTpos), Complex.ofReal_one, Complex.one_re]
      have hnn : 0 ≤ ρpos.vonNeumannEntropy := hρpos_psd.vonNeumannEntropy_nonneg hρpos_tr
      have hqnn : 0 ≤ q * ρpos.vonNeumannEntropy := mul_nonneg hq0 hnn
      linarith
    -- Upper bound on `ω.vonNeumannEntropy` by `vonNeumannEntropy_sum_smul_le`
    have hhigh : ω.vonNeumannEntropy ≤
        p * τ.vonNeumannEntropy + q * Real.log (Fintype.card ι) +
          (Real.negMulLog p + Real.negMulLog q) := by
      rw [hω_eq]
      have hup := Matrix.vonNeumannEntropy_sum_smul_le (s := (Finset.univ : Finset (Fin 2)))
        (p := ![p, q]) (ρ := ![τ, ρneg])
        (fun i _ => by fin_cases i <;> assumption)
        (fun i _ => by fin_cases i <;> first | exact hτ.posSemidef | exact hρneg_psd)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        hτ.trace_eq_one, hρneg_tr, RCLike.re_to_complex, Complex.one_re, mul_one] at hup
      have hle_card : ρneg.vonNeumannEntropy ≤ Real.log (Fintype.card ι) :=
        hρneg_psd.vonNeumannEntropy_le_log_card hρneg_tr
      have hq_le : q * ρneg.vonNeumannEntropy ≤ q * Real.log (Fintype.card ι) :=
        mul_le_mul_of_nonneg_left hle_card hq0
      linarith
    -- Multiply `hlow.trans hhigh` by `1 + T`
    have hcomb := hlow.trans hhigh
    have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt h1T_pos)
    have h1 : (1 + T) * p = 1 := by simp only [p]; field_simp
    have h2 : (1 + T) * q = T := by simp only [q]; field_simp
    have hbin : (1 + T) * (Real.negMulLog p + Real.negMulLog q) =
        (1 + T) * Real.log (1 + T) - T * Real.log T := by
      unfold Real.negMulLog
      simp only [p, q]
      rw [Real.log_div (by norm_num) (ne_of_gt h1T_pos), Real.log_one, zero_sub,
        Real.log_div (ne_of_gt hTpos) (ne_of_gt h1T_pos)]
      field_simp
      ring
    have h3 : (1 + T) * (p * η.vonNeumannEntropy) = η.vonNeumannEntropy := by
      rw [← mul_assoc, h1, one_mul]
    have h4 : (1 + T) * (p * τ.vonNeumannEntropy + q * Real.log (Fintype.card ι) +
        (Real.negMulLog p + Real.negMulLog q)) =
        τ.vonNeumannEntropy + T * Real.log (Fintype.card ι) +
          ((1 + T) * Real.log (1 + T) - T * Real.log T) := by
      rw [mul_add, mul_add, ← mul_assoc, h1, one_mul, ← mul_assoc, h2, hbin]
    linarith
  -- Part 2: `-((τ - η) * cfc Real.log η).trace.re ≤ T * Real.log (1 / lamMin)`
  have hlogη_bound : -((τ - η) * cfc Real.log η).trace.re ≤ T * Real.log (1 / lamMin) := by
    have hlam_le1 : lamMin ≤ 1 := by
      have hHη := hη.posSemidef.isHermitian
      obtain ⟨j₀⟩ : Nonempty ι := inferInstance
      have hge0 := eigenvalues_ge_of_minEig_lower hHη hge j₀
      -- Every eigenvalue of a density matrix is ≤ 1
      have hle1 : hHη.eigenvalues j₀ ≤ 1 := by
        have hsum1 : ∑ j, hHη.eigenvalues j = 1 := by
          let Uη : Matrix ι ι ℂ := (hHη.eigenvectorUnitary : Matrix ι ι ℂ)
          have hUU : Uηᴴ * Uη = 1 := Unitary.coe_star_mul_self hHη.eigenvectorUnitary
          have hspecη : η = Uη * diagonal (fun j => (hHη.eigenvalues j : ℂ)) * Uηᴴ := by
            simpa [Uη, Unitary.conjStarAlgAut_apply, Function.comp_def,
              Matrix.star_eq_conjTranspose] using hHη.spectral_theorem
          have htr : η.trace = ∑ j, (hHη.eigenvalues j : ℂ) := by
            conv_lhs => rw [hspecη]
            rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, trace_diagonal]
          rw [hη.trace_eq_one] at htr
          have := congrArg Complex.re htr.symm
          simpa using this
        have hle := Finset.single_le_sum (f := fun j => hHη.eigenvalues j)
          (fun j _ => hη.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ j₀)
        linarith
      exact hge0.trans hle1
    have hHη := hη.posSemidef.isHermitian
    -- Show `0 ≤ -cfc Real.log η` and `-cfc Real.log η ≤ Real.log (1 / lamMin) • 1`
    let Hlog : Matrix ι ι ℂ := -cfc Real.log η
    have hHlog_psd : Hlog.PosSemidef := by
      let Uη : Matrix ι ι ℂ := (hHη.eigenvectorUnitary : Matrix ι ι ℂ)
      have hspecη : η = Uη * diagonal (fun j => (hHη.eigenvalues j : ℂ)) * Uηᴴ := by
        simpa [Uη, Unitary.conjStarAlgAut_apply, Function.comp_def,
          Matrix.star_eq_conjTranspose] using hHη.spectral_theorem
      have hcfc_η : cfc Real.log η =
          Uη * diagonal (fun j => (Real.log (hHη.eigenvalues j) : ℂ)) * Uηᴴ := by
        have hD : (diagonal fun j => (hHη.eigenvalues j : ℂ)).IsHermitian :=
          Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext j; simp)
        -- Use `hHη.cfc_eq` directly!
        have h := hHη.cfc_eq Real.log
        rw [h]
        unfold Matrix.IsHermitian.cfc
        simp [Uη, Unitary.conjStarAlgAut_apply, Function.comp_def,
          Matrix.star_eq_conjTranspose]
      have hHlog_eq : Hlog =
          Uη * diagonal (fun j => ((-Real.log (hHη.eigenvalues j) : ℝ) : ℂ)) * Uηᴴ := by
        dsimp only [Hlog]
        rw [hcfc_η]
        ext i j
        simp [Matrix.mul_apply, Matrix.diagonal_apply, Finset.sum_neg_distrib]
      rw [hHlog_eq]
      refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ Uη
      refine Matrix.posSemidef_diagonal_iff.mpr fun j => Complex.nonneg_iff.mpr ⟨?_, rfl⟩
      have hj_pos : 0 < hHη.eigenvalues j :=
        lt_of_lt_of_le hlam (eigenvalues_ge_of_minEig_lower hHη hge j)
      have hj_le1 : hHη.eigenvalues j ≤ 1 := by
        have hUU : Uηᴴ * Uη = 1 := Unitary.coe_star_mul_self hHη.eigenvectorUnitary
        have hsum1 : ∑ k, hHη.eigenvalues k = 1 := by
          have htr : η.trace = ∑ k, (hHη.eigenvalues k : ℂ) := by
            conv_lhs => rw [hspecη]
            rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, trace_diagonal]
          rw [hη.trace_eq_one] at htr
          have := congrArg Complex.re htr.symm
          simpa using this
        have hle := Finset.single_le_sum (f := fun k => hHη.eigenvalues k)
          (fun k _ => hη.posSemidef.eigenvalues_nonneg k) (Finset.mem_univ j)
        linarith
      simp only [Complex.ofReal_re]
      linarith [Real.log_nonpos (le_of_lt hj_pos) hj_le1]
    have hHlog_upper : ((Real.log (1 / lamMin) : ℂ) • (1 : Matrix ι ι ℂ) - Hlog).PosSemidef := by
      let Uη : Matrix ι ι ℂ := (hHη.eigenvectorUnitary : Matrix ι ι ℂ)
      have hUη : Uη * Uηᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hHη.eigenvectorUnitary.2
      have hcfc_η : cfc Real.log η =
          Uη * diagonal (fun j => (Real.log (hHη.eigenvalues j) : ℂ)) * Uηᴴ := by
        rw [hHη.cfc_eq Real.log]
        unfold Matrix.IsHermitian.cfc
        simp [Uη, Unitary.conjStarAlgAut_apply, Function.comp_def,
          Matrix.star_eq_conjTranspose]
      have hdiff_eq : (Real.log (1 / lamMin) : ℂ) • (1 : Matrix ι ι ℂ) - Hlog =
          Uη * diagonal (fun j =>
            ((Real.log (1 / lamMin) + Real.log (hHη.eigenvalues j) : ℝ) : ℂ)) * Uηᴴ := by
        dsimp only [Hlog]
        rw [sub_neg_eq_add, hcfc_η]
        have h1 : (Real.log (1 / lamMin) : ℂ) • (1 : Matrix ι ι ℂ) =
            Uη * diagonal (fun _ : ι => (Real.log (1 / lamMin) : ℂ)) * Uηᴴ := by
          have hdiag1 : diagonal (fun _ : ι => (Real.log (1 / lamMin) : ℂ)) =
              (Real.log (1 / lamMin) : ℂ) • (1 : Matrix ι ι ℂ) := by
            ext i j; by_cases h : i = j <;> simp [h]
          rw [hdiag1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUη]
        rw [h1, ← Matrix.add_mul, ← Matrix.mul_add]
        congr 2
        ext i j
        by_cases hij : i = j
        · subst hij; simp [Complex.ofReal_add]
        · simp [Matrix.diagonal_apply_ne _ hij]
      rw [hdiff_eq]
      refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ Uη
      refine Matrix.posSemidef_diagonal_iff.mpr fun j => Complex.nonneg_iff.mpr ⟨?_, rfl⟩
      have hj_ge := eigenvalues_ge_of_minEig_lower hHη hge j
      rw [one_div, Real.log_inv]
      simp only [Complex.ofReal_re]
      linarith [Real.log_le_log hlam hj_ge]
    -- Trace of product of two PSD matrices is ≥ 0
    have htr_psd_mul : ∀ A B : Matrix ι ι ℂ, A.PosSemidef → B.PosSemidef →
        0 ≤ (A * B).trace.re := by
      intro A B hA hB
      have hH : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
      have heq : (A * B).trace = (CFC.sqrt A * B * (CFC.sqrt A)ᴴ).trace := by
        rw [Matrix.trace_mul_cycle, hH, CFC.sqrt_mul_sqrt_self A hA.nonneg]
      rw [heq]
      exact (Complex.nonneg_iff.mp (hB.mul_mul_conjTranspose_same (CFC.sqrt A)).trace_nonneg).1
    have hstep1 : -((τ - η) * cfc Real.log η).trace.re =
        (Δpos * Hlog).trace.re - (Δneg * Hlog).trace.re := by
      change -(Δ * cfc Real.log η).trace.re = _
      rw [hΔ_eq]
      have hneg : -( (Δpos - Δneg) * cfc Real.log η ).trace =
          (Δpos * Hlog).trace - (Δneg * Hlog).trace := by
        dsimp only [Hlog]
        simp only [Matrix.sub_mul, Matrix.mul_neg, trace_sub, trace_neg]
        ring
      rw [← Complex.neg_re, hneg, Complex.sub_re]
    have hstep2 : 0 ≤ (Δneg * Hlog).trace.re := htr_psd_mul Δneg Hlog hΔneg_psd hHlog_psd
    have hstep3 : (Δpos * Hlog).trace.re ≤ T * Real.log (1 / lamMin) := by
      have hnn := htr_psd_mul Δpos _ hΔpos_psd hHlog_upper
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul,
        Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, htr_Δpos] at hnn
      linarith
    linarith
  -- Combine Parts 1 & 2 into `relativeEntropyReal τ η` and divide by `Real.log 2`
  have hrel_split : relativeEntropyReal τ η =
      (η.vonNeumannEntropy - τ.vonNeumannEntropy) + (-((τ - η) * cfc Real.log η).trace.re) := by
    unfold relativeEntropyReal
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re,
      hτ.posSemidef.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
      hη.posSemidef.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]
    simp only [Matrix.sub_mul, trace_sub, Complex.sub_re, RCLike.re_to_complex]
    ring
  -- Elementary scalar bound: `(1 + T) * ln(1 + T) - T * ln T ≤ 2 * T * ln(2 / T)` for `0 < T ≤ 1/2`
  have hbin_le : (1 + T) * Real.log (1 + T) - T * Real.log T ≤ 2 * T * Real.log (2 / T) := by
    have hlog1T : Real.log (1 + T) ≤ T := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + T)
      linarith
    have h1 : (1 + T) * Real.log (1 + T) ≤ (1 + T) * T :=
      mul_le_mul_of_nonneg_left hlog1T (by linarith)
    have h2 : (1 + T) * T ≤ (3 / 2 : ℝ) * T := by nlinarith
    have h3 : Real.log (2 / T) = Real.log 2 - Real.log T :=
      Real.log_div (by norm_num) (ne_of_gt hTpos)
    have h4 : Real.log 2 ≤ -Real.log T := by
      have := Real.log_le_log hTpos hTle
      rw [one_div, Real.log_inv] at this
      linarith
    have h3log2 : (3 / 2 : ℝ) ≤ 3 * Real.log 2 := by linarith [half_lt_log_two]
    rw [h3]
    nlinarith
  have hnats : relativeEntropyReal τ η ≤
      T * Real.log (Fintype.card ι) + 2 * T * Real.log (2 / T) + T * Real.log (1 / lamMin) := by
    linarith [hrel_split, hvn_diff, hlogη_bound, hbin_le]
  -- Compare each of the 3 terms in bits against `(2 / ln 2) * T * [...]`
  have hcard_ge1 : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := ι))
  have hlogd_nn : 0 ≤ Real.logb 2 (Fintype.card ι) :=
    Real.logb_nonneg (by norm_num) hcard_ge1
  have hlog2T_nn : 0 ≤ Real.logb 2 (2 / T) := by
    refine Real.logb_nonneg (by norm_num) ?_
    rw [le_div_iff₀ hTpos]
    linarith
  have hlam_le1 : lamMin ≤ 1 := by
    have hHη := hη.posSemidef.isHermitian
    obtain ⟨j₀⟩ : Nonempty ι := inferInstance
    have hge0 := eigenvalues_ge_of_minEig_lower hHη hge j₀
    have hle1 : hHη.eigenvalues j₀ ≤ 1 := by
      let Uη : Matrix ι ι ℂ := (hHη.eigenvectorUnitary : Matrix ι ι ℂ)
      have hUU : Uηᴴ * Uη = 1 := Unitary.coe_star_mul_self hHη.eigenvectorUnitary
      have hspecη : η = Uη * diagonal (fun j => (hHη.eigenvalues j : ℂ)) * Uηᴴ := by
        simpa [Uη, Unitary.conjStarAlgAut_apply, Function.comp_def,
          Matrix.star_eq_conjTranspose] using hHη.spectral_theorem
      have hsum1 : ∑ j, hHη.eigenvalues j = 1 := by
        have htr : η.trace = ∑ j, (hHη.eigenvalues j : ℂ) := by
          conv_lhs => rw [hspecη]
          rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, trace_diagonal]
        rw [hη.trace_eq_one] at htr
        have := congrArg Complex.re htr.symm
        simpa using this
      have hle := Finset.single_le_sum (f := fun j => hHη.eigenvalues j)
        (fun j _ => hη.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ j₀)
      linarith
    exact hge0.trans hle1
  have hlogLam_nn : 0 ≤ Real.logb 2 (1 / lamMin) := by
    refine Real.logb_nonneg (by norm_num) ?_
    rw [le_div_iff₀ hlam]
    linarith
  have hinv_ge1 : (1 : ℝ) ≤ 1 / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    linarith
  have h2inv_ge1 : (1 : ℝ) ≤ 2 / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    linarith
  have hbits : relativeEntropyBitsReal τ η ≤
      T * Real.logb 2 (Fintype.card ι) + 2 * T * Real.logb 2 (2 / T) +
        T * Real.logb 2 (1 / lamMin) := by
    rw [relativeEntropyBitsReal_eq_div_log_two, Real.logb, Real.logb, Real.logb]
    have hdiv := div_le_div_of_nonneg_right hnats (le_of_lt hlog2_pos)
    calc
      relativeEntropyReal τ η / Real.log 2
        ≤ (T * Real.log (Fintype.card ι) + 2 * T * Real.log (2 / T) +
            T * Real.log (1 / lamMin)) / Real.log 2 := hdiv
      _ = T * (Real.log (Fintype.card ι) / Real.log 2) +
          2 * T * (Real.log (2 / T) / Real.log 2) +
          T * (Real.log (1 / lamMin) / Real.log 2) := by ring
  have hterm1 : T * Real.logb 2 (Fintype.card ι) ≤
      (2 / Real.log 2) * T * Real.logb 2 (Fintype.card ι) := by
    nlinarith [mul_nonneg (le_of_lt hTpos) hlogd_nn]
  have hterm2 : 2 * T * Real.logb 2 (2 / T) ≤
      (2 / Real.log 2) * T * Real.logb 2 (2 / T) := by
    have h2le : (2 : ℝ) ≤ 2 / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]; linarith
    nlinarith [mul_nonneg (le_of_lt hTpos) hlog2T_nn]
  have hterm3 : T * Real.logb 2 (1 / lamMin) ≤
      (2 / Real.log 2) * T * ((1 / 2) * Real.logb 2 (1 / lamMin)) := by
    have hcoef : (2 / Real.log 2) * T * ((1 / 2) * Real.logb 2 (1 / lamMin)) =
        (1 / Real.log 2) * (T * Real.logb 2 (1 / lamMin)) := by ring
    rw [hcoef]
    nlinarith [mul_nonneg (le_of_lt hTpos) hlogLam_nn]
  linarith

/-! ### Minimum Eigenvalue Lower Bound for Local Depolarizing Channels (eqs. (883) and (889)) -/

/-- Composition of the first `k` single-qubit completely depolarizing channels `Φ_0, …, Φ_{k-1}`
on an `M`-qubit system (`k ≤ M`). -/
private def prefixCompleteDepolarizing (M : ℕ) (k : ℕ) (hk : k ≤ M) :
    QuantumChannel (Fin M → Bool) (Fin M → Bool) :=
  QuantumChannel.compChain fun j : Fin k =>
    singleQubitCompleteDepolarizing M ⟨j.1, lt_of_lt_of_le j.2 hk⟩

/-- Composition of the first `k` single-qubit depolarizing channels `𝒟_{γ 0}, …, 𝒟_{γ (k-1)}`
on an `M`-qubit system (`k ≤ M`). -/
private def prefixDepolarizing (M : ℕ) (k : ℕ) (hk : k ≤ M) (γ : Fin M → ℝ)
    (hγ0 : ∀ m, 0 ≤ γ m) (hγ1 : ∀ m, γ m ≤ 1) :
    QuantumChannel (Fin M → Bool) (Fin M → Bool) :=
  QuantumChannel.compChain fun j : Fin k =>
    singleQubitDepolarizing M ⟨j.1, lt_of_lt_of_le j.2 hk⟩
      (γ ⟨j.1, lt_of_lt_of_le j.2 hk⟩)
      (hγ0 ⟨j.1, lt_of_lt_of_le j.2 hk⟩)
      (hγ1 ⟨j.1, lt_of_lt_of_le j.2 hk⟩)

private theorem pauliString_mul_disjoint {M : ℕ} {a₁ b₁ a₂ b₂ : Fin M → Bool}
    (hdisj : ∀ i, b₁ i = true → a₂ i = false) :
    pauliString a₁ b₁ * pauliString a₂ b₂ = pauliString (a₁ + a₂) (b₁ + b₂) := by
  have hdot : a₂ ⬝ᵥ b₁ = false := by
    unfold dotProduct
    have hzero : ∀ i : Fin M, a₂ i * b₁ i = false := fun i => by
      cases hb : b₁ i
      · cases a₂ i <;> rfl
      · have ha := hdisj i hb
        rw [ha]; rfl
    simp_rw [hzero]
    exact Finset.sum_const_zero
  unfold pauliString
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (pauliZPow b₁), pauliZPow_mul_pauliXPow, hdot]
  have hsign : (Cslib.BitString.signVal false : ℂ) = 1 := by simp [Cslib.BitString.signVal]
  rw [hsign, one_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc (pauliXPow a₁), pauliXPow_mul,
    Matrix.mul_assoc, pauliZPow_mul]

private theorem apply_prefixCompleteDepolarizing_eq (M : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ M) (ρ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ),
      (prefixCompleteDepolarizing M k hk).apply ρ =
        ((4 : ℂ)⁻¹ ^ k) • ∑ a : Fin k → Bool, ∑ b : Fin k → Bool,
          let a' : Fin M → Bool := fun m => if h : m.1 < k then a ⟨m.1, h⟩ else false
          let b' : Fin M → Bool := fun m => if h : m.1 < k then b ⟨m.1, h⟩ else false
          pauliString a' b' * ρ * (pauliString a' b')ᴴ
  | 0, hk, ρ => by
    have h0 : prefixCompleteDepolarizing M 0 hk = QuantumChannel.id := by
      unfold prefixCompleteDepolarizing
      exact QuantumChannel.compChain_zero _
    rw [h0, QuantumChannel.apply_id]
    have hsum : (∑ a : Fin 0 → Bool, ∑ b : Fin 0 → Bool,
        pauliString (fun m : Fin M => if h : m.1 < 0 then a ⟨m.1, h⟩ else false)
          (fun m : Fin M => if h : m.1 < 0 then b ⟨m.1, h⟩ else false) * ρ *
          (pauliString (fun m : Fin M => if h : m.1 < 0 then a ⟨m.1, h⟩ else false)
            (fun m : Fin M => if h : m.1 < 0 then b ⟨m.1, h⟩ else false))ᴴ) = ρ := by
      have hzero : ∀ f : Fin 0 → Bool,
          (fun m : Fin M => if h : m.1 < 0 then f ⟨m.1, h⟩ else false) = 0 := fun _ => by
        funext m
        simp only [Nat.not_lt_zero, ↓reduceDIte]
        rfl
      rw [Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton, hzero,
        pauliString, pauliXPow_zero, pauliZPow_zero, Matrix.mul_one, Matrix.one_mul,
        conjTranspose_one, Matrix.mul_one]
    rw [pow_zero, one_smul]
    exact hsum.symm
  | k + 1, hk, ρ => by
    have hk' : k ≤ M := Nat.le_of_succ_le hk
    have hstep : (prefixCompleteDepolarizing M (k + 1) hk).apply ρ =
        (singleQubitCompleteDepolarizing M ⟨k, hk⟩).apply
          ((prefixCompleteDepolarizing M k hk').apply ρ) := by
      unfold prefixCompleteDepolarizing
      rw [QuantumChannel.apply_compChain_succ]
      rfl
    rw [hstep, apply_prefixCompleteDepolarizing_eq M k hk' ρ,
      QuantumChannel.apply_smul, QuantumChannel.apply_sum]
    simp_rw [QuantumChannel.apply_sum, apply_singleQubitCompleteDepolarizing_eq_sum]
    simp_rw [← Finset.smul_sum]
    rw [smul_smul, pow_succ]
    congr 1
    let e : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun f => (fun j => f j.castSucc, f (Fin.last k))
        left_inv := fun ⟨g, x⟩ => by
          ext j
          · simp [Fin.snoc_castSucc]
          · simp [Fin.snoc_last]
        right_inv := fun f => by
          funext i
          cases i using Fin.lastCases with
          | last => simp [Fin.snoc_last]
          | cast j => simp [Fin.snoc_castSucc] }
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    have hsplit_b : ∀ a0 : Bool,
        (∑ b : Fin (k + 1) → Bool,
          pauliString (fun m : Fin M => if h : m.1 < k + 1 then e (a, a0) ⟨m.1, h⟩ else false)
            (fun m : Fin M => if h : m.1 < k + 1 then b ⟨m.1, h⟩ else false) * ρ *
            (pauliString (fun m : Fin M => if h : m.1 < k + 1 then e (a, a0) ⟨m.1, h⟩ else false)
              (fun m : Fin M => if h : m.1 < k + 1 then b ⟨m.1, h⟩ else false))ᴴ) =
        ∑ b : Fin k → Bool, ∑ b0 : Bool,
          pauliString (Pi.single ⟨k, hk⟩ a0) (Pi.single ⟨k, hk⟩ b0) *
            (pauliString (fun m : Fin M => if h : m.1 < k then a ⟨m.1, h⟩ else false)
              (fun m : Fin M => if h : m.1 < k then b ⟨m.1, h⟩ else false) * ρ *
              (pauliString (fun m : Fin M => if h : m.1 < k then a ⟨m.1, h⟩ else false)
                (fun m : Fin M => if h : m.1 < k then b ⟨m.1, h⟩ else false))ᴴ) *
            (pauliString (Pi.single ⟨k, hk⟩ a0) (Pi.single ⟨k, hk⟩ b0))ᴴ := by
      intro a0
      rw [← e.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b0 _ => ?_
      have hsnoc_add : ∀ (g : Fin k → Bool) (x : Bool),
          (fun m : Fin M => if h : m.1 < k + 1 then e (g, x) ⟨m.1, h⟩ else false) =
          Pi.single ⟨k, hk⟩ x +
            (fun m : Fin M => if h : m.1 < k then g ⟨m.1, h⟩ else false) := by
        intro g x
        ext m
        simp only [Pi.add_apply, Pi.single_apply, e, Equiv.coe_fn_mk]
        by_cases hmk : m.1 < k
        · have hne : m ≠ ⟨k, hk⟩ := fun h => by subst h; exact lt_irrefl _ hmk
          have hlt : m.1 < k + 1 := Nat.lt_succ_of_lt hmk
          simp only [hlt, hmk, hne, ↓reduceDIte, ↓reduceIte]
          have hcast : (⟨m.1, hlt⟩ : Fin (k + 1)) = (⟨m.1, hmk⟩ : Fin k).castSucc := rfl
          rw [hcast, Fin.snoc_castSucc]
          cases g ⟨m.1, hmk⟩ <;> rfl
        · by_cases heq : m.1 = k
          · have hm : m = ⟨k, hk⟩ := Fin.ext heq
            subst hm
            simp only [Nat.lt_succ_self, lt_irrefl, ↓reduceDIte, ↓reduceIte]
            have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
            rw [hlast, Fin.snoc_last]
            cases x <;> rfl
          · have hne : m ≠ ⟨k, hk⟩ := fun h => heq (congrArg Fin.val h)
            have hlt : ¬ (m.1 < k + 1) := by omega
            simp only [hlt, hmk, hne, ↓reduceDIte, ↓reduceIte]
            rfl
      have ha_add := hsnoc_add a a0
      have hb_add := hsnoc_add b b0
      have hdisj : ∀ m : Fin M, (Pi.single ⟨k, hk⟩ b0 : Fin M → Bool) m = true →
          (if h : m.1 < k then a ⟨m.1, h⟩ else false) = false := by
        intro m hm
        by_cases hmk : m.1 < k
        · have hne : m ≠ ⟨k, hk⟩ := fun h => by subst h; exact lt_irrefl _ hmk
          simp [hne] at hm
        · simp [hmk]
      have hpmul := pauliString_mul_disjoint (a₁ := Pi.single ⟨k, hk⟩ a0)
        (b₂ := fun m : Fin M => if h : m.1 < k then b ⟨m.1, h⟩ else false) hdisj
      rw [← ha_add, ← hb_add] at hpmul
      rw [← hpmul, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    simp_rw [hsplit_b]

private theorem apply_completeLocalDepolarizing_eq_maximallyMixed (M : ℕ)
    (ρ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) :
    (prefixCompleteDepolarizing M M le_rfl).apply ρ =
      (ρ.trace) • maximallyMixed (Fin M → Bool) := by
  rw [apply_prefixCompleteDepolarizing_eq M M le_rfl ρ]
  have hclean : ∀ f : Fin M → Bool,
      (fun m : Fin M => if h : m.1 < M then f ⟨m.1, h⟩ else false) = f := fun f => by
    ext m; simp [m.2]
  simp_rw [hclean]
  rw [sum_pauliTwirl, smul_smul, maximallyMixed_eq_smul_one, smul_smul]
  congr 1
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have h4 : ((4 : ℂ)⁻¹) ^ M = ((2 : ℂ)⁻¹) ^ M * ((2 : ℂ)⁻¹) ^ M := by
    rw [← mul_pow]; congr 1; norm_num
  rw [h4]
  have h2 : ((2 : ℂ)⁻¹) ^ M * (2 : ℂ) ^ M = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  calc
    ((2 : ℂ)⁻¹) ^ M * ((2 : ℂ)⁻¹) ^ M * ((2 : ℂ) ^ M * ρ.trace)
      = ((2 : ℂ)⁻¹) ^ M * (((2 : ℂ)⁻¹) ^ M * (2 : ℂ) ^ M) * ρ.trace := by ring
    _ = ((2 : ℂ)⁻¹) ^ M * 1 * ρ.trace := by rw [h2]
    _ = ρ.trace * ((2 : ℂ) ^ M)⁻¹ := by rw [inv_pow]; ring

private theorem posSemidef_prefixDepolarizing_sub (M : ℕ) (γ : Fin M → ℝ)
    (hγ0 : ∀ m, 0 ≤ γ m) (hγ1 : ∀ m, γ m ≤ 1) :
    ∀ (k : ℕ) (hk : k ≤ M) {σ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ}, σ.PosSemidef →
      ((prefixDepolarizing M k hk γ hγ0 hγ1).apply σ -
        (((∏ j : Fin k, γ ⟨j.1, lt_of_lt_of_le j.2 hk⟩ : ℝ) : ℂ) •
          (prefixCompleteDepolarizing M k hk).apply σ)).PosSemidef
  | 0, hk, σ, _ => by
    have h1 : prefixDepolarizing M 0 hk γ hγ0 hγ1 = QuantumChannel.id := by
      unfold prefixDepolarizing; exact QuantumChannel.compChain_zero _
    have h2 : prefixCompleteDepolarizing M 0 hk = QuantumChannel.id := by
      unfold prefixCompleteDepolarizing; exact QuantumChannel.compChain_zero _
    rw [h1, h2, QuantumChannel.apply_id]
    simp [Matrix.PosSemidef.zero]
  | k + 1, hk, σ, hσ => by
    have hk' : k ≤ M := Nat.le_of_succ_le hk
    have hih := posSemidef_prefixDepolarizing_sub M γ hγ0 hγ1 k hk' hσ
    set m : Fin M := ⟨k, hk⟩
    set A := (prefixDepolarizing M k hk' γ hγ0 hγ1).apply σ
    set B := (prefixCompleteDepolarizing M k hk').apply σ
    set c : ℝ := ∏ j : Fin k, γ ⟨j.1, lt_of_lt_of_le j.2 hk'⟩
    have hA_psd : A.PosSemidef := (prefixDepolarizing M k hk' γ hγ0 hγ1).apply_posSemidef hσ
    have hstep1 : (prefixDepolarizing M (k + 1) hk γ hγ0 hγ1).apply σ =
        ((1 - γ m : ℝ) : ℂ) • A + (γ m : ℂ) • (singleQubitCompleteDepolarizing M m).apply A := by
      unfold prefixDepolarizing
      rw [QuantumChannel.apply_compChain_succ]
      exact apply_singleQubitDepolarizing M m (γ m) (hγ0 m) (hγ1 m) A
    have hstep2 : (prefixCompleteDepolarizing M (k + 1) hk).apply σ =
        (singleQubitCompleteDepolarizing M m).apply B := by
      unfold prefixCompleteDepolarizing
      rw [QuantumChannel.apply_compChain_succ]
      rfl
    have hprod : ∏ j : Fin (k + 1), γ ⟨j.1, lt_of_lt_of_le j.2 hk⟩ = c * γ m := by
      rw [Fin.prod_univ_castSucc]
      rfl
    rw [hstep1, hstep2, hprod]
    have hdecomp :
        ((1 - γ m : ℝ) : ℂ) • A + (γ m : ℂ) • (singleQubitCompleteDepolarizing M m).apply A -
          ((c * γ m : ℝ) : ℂ) • (singleQubitCompleteDepolarizing M m).apply B =
        ((1 - γ m : ℝ) : ℂ) • A +
          (γ m : ℂ) • (singleQubitCompleteDepolarizing M m).apply (A - (c : ℂ) • B) := by
      rw [QuantumChannel.apply_sub, QuantumChannel.apply_smul, smul_sub, smul_smul]
      have hmul : (γ m : ℂ) * (c : ℂ) = ((c * γ m : ℝ) : ℂ) := by push_cast; ring
      rw [hmul]
      abel
    rw [hdecomp]
    have hp1 : (((1 - γ m : ℝ) : ℂ) • A).PosSemidef := by
      have hsm : ((1 - γ m : ℝ) : ℂ) • A = (1 - γ m) • A := by
        ext i j; simp [Complex.real_smul]
      rw [hsm]
      exact hA_psd.smul (sub_nonneg.mpr (hγ1 m))
    have hp2 :
        ((γ m : ℂ) • (singleQubitCompleteDepolarizing M m).apply (A - (c : ℂ) • B)).PosSemidef := by
      have hsm : (γ m : ℂ) • (singleQubitCompleteDepolarizing M m).apply (A - (c : ℂ) • B) =
          (γ m) • (singleQubitCompleteDepolarizing M m).apply (A - (c : ℂ) • B) := by
        ext i j; simp [Complex.real_smul]
      rw [hsm]
      exact ((singleQubitCompleteDepolarizing M m).apply_posSemidef hih).smul (hγ0 m)
    exact hp1.add hp2

/-- **Appendix D eq. (883)** (heterogeneous version):
`⨂_{m=1}^M 𝒟_{γ_m}(σ) ≥ (∏_m (γ_m / 2)) • 1` for every `M`-qubit density matrix `σ`. -/
theorem posSemidef_sub_minEig_localDepolarizing (M : ℕ) (γ : Fin M → ℝ)
    (hγ0 : ∀ m, 0 ≤ γ m) (hγ1 : ∀ m, γ m ≤ 1)
    {σ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ} (hσ : IsDensityMatrix σ) :
    ((localDepolarizing M γ hγ0 hγ1).apply σ -
      (((∏ m : Fin M, (γ m / 2) : ℝ) : ℂ) •
        (1 : Matrix (Fin M → Bool) (Fin M → Bool) ℂ))).PosSemidef := by
  have h := posSemidef_prefixDepolarizing_sub M γ hγ0 hγ1 M le_rfl hσ.posSemidef
  rw [apply_completeLocalDepolarizing_eq_maximallyMixed M σ, hσ.trace_eq_one, one_smul] at h
  have heq1 : prefixDepolarizing M M le_rfl γ hγ0 hγ1 = localDepolarizing M γ hγ0 hγ1 := rfl
  rw [heq1] at h
  have heq2 : ((∏ j : Fin M, γ j : ℝ) : ℂ) • maximallyMixed (Fin M → Bool) =
      (((∏ m : Fin M, (γ m / 2) : ℝ) : ℂ) •
        (1 : Matrix (Fin M → Bool) (Fin M → Bool) ℂ)) := by
    rw [maximallyMixed_eq_smul_one, smul_smul]
    congr 1
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    have hprod : ∏ m : Fin M, (γ m / 2) = (∏ m : Fin M, γ m) / (2 : ℝ) ^ M := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod]
    push_cast
    rw [div_eq_mul_inv]
  rw [← heq2]
  exact h

/-- **Appendix D eq. (883)** (uniform version):
`𝒟_γ^{⊗ M}(σ) ≥ (γ / 2)^M • 1` for every `M`-qubit density matrix `σ`. -/
theorem posSemidef_sub_minEig_uniformLocalDepolarizing (M : ℕ) (γ : ℝ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {σ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ} (hσ : IsDensityMatrix σ) :
    ((uniformLocalDepolarizing M γ hγ0 hγ1).apply σ -
      ((((γ / 2) ^ M : ℝ) : ℂ) •
        (1 : Matrix (Fin M → Bool) (Fin M → Bool) ℂ))).PosSemidef := by
  have h := posSemidef_sub_minEig_localDepolarizing M (fun _ => γ) (fun _ => hγ0) (fun _ => hγ1) hσ
  have hpow : (∏ _m : Fin M, (γ / 2)) = (γ / 2) ^ M := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rwa [hpow] at h

/-- **Appendix D eq. (889)** helper: any unital CPTP channel preserves minimum-eigenvalue lower
bounds `η ≥ c • 1`. -/
theorem posSemidef_sub_minEig_of_isUnital {Φ : QuantumChannel ι ι} (hΦ : Φ.IsUnital)
    {η : Matrix ι ι ℂ} {c : ℝ} (hge : (η - (c : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef) :
    (Φ.apply η - (c : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
  have heq : Φ.apply η - (c : ℂ) • (1 : Matrix ι ι ℂ) =
      Φ.apply (η - (c : ℂ) • (1 : Matrix ι ι ℂ)) := by
    rw [Φ.apply_sub, Φ.apply_smul, hΦ]
  rw [heq]
  exact Φ.apply_posSemidef hge

end Papers.arxiv_2208_09178

end
