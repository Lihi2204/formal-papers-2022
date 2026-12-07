module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Achleitner, Anton Arnold, Volker
   Mehrmann, "Hypocoercivity and hypocontractivity concepts for linear dynamical systems",
   arXiv:2204.13033 (v3), https://arxiv.org/abs/2204.13033, DOI:
   https://doi.org/10.13001/ela.2023.7531. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13033.KalmanDefiniteness
public import TauCeti.Analysis.Matrix.Sqrt

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Polar Decomposition, Hypocontractivity Characterizations, and Power-Norm Bounds

Matrix-algebraic hypocontractivity characterizations, two-sided complex and real polar
decompositions, polar Kalman/Gramian/PBH criteria, and unscaled/scaled transient power-norm
bounds from Section 3 of `arXiv:2204.13033v3` (`AAM-2022-HCIndex_rev.tex`), proved under standard
Lean axioms:

1. **Hypocontractivity, Kalman/PBH equivalences, and transient power decay**: upper singular-value
   bound on eigenvalues (`norm_le_maxSingularValue_of_mem_spectrum`), unit-modulus eigenvector
   characterization in `ker (1 - Adᴴ * Ad)` (`prop_semi_hypocontractive`), six-way Kalman/Gramian/
   PBH equivalence (`lem_mdhc_equivalence`), contractive power characterizations, and exact
   semi-contractive power-norm plateau and strict drop (`ds_a_semi_contractive_power_bounds`).
2. **Polar decomposition and polar hypocontractivity**: two-sided complex and real polar
   decompositions with square-root factor uniqueness and nonsingular unitary/orthogonal uniqueness
   (`prop_polar_decomposition_complex`, `prop_polar_decomposition_real`), singular-value and
   spectral invariance across polar factors, unit-circle eigenvector characterization in
   `ker (1 - Qd)` (`prop_semi_hypocontractive_uq`), and polar Kalman/Gramian/PBH equivalences
   (`lem_mdhc_equivalence_hu`, `posDef_kalmanGramianSum_polar_iff`,
   `sInf_polar_kalman_eq_hypocontractivityIndex`).
3. **Scaled hypocontractivity index and general power-norm bounds**: positivity of
   `scaledHypocontractivityIndex`, polar eigenvector criterion (`lem_ma_scale`), and exact scaled
   power-norm plateau and strict drop (`scaledHypocontractivityIndex_eq_iff_power_bounds`,
   `ds_a_power_bounds`).

## Main declarations

- Unscaled semi-contractive hypocontractivity and power bounds:
  `norm_le_maxSingularValue_of_mem_spectrum`, `prop_semi_hypocontractive`, `lem_mdhc_equivalence`,
  `isContractive_iff_hypocontractivityIndex_eq_zero`,
  `isContractive_pow_hypocontractivityIndex_succ`,
  `isHypocontractive_and_index_le_of_isContractive_pow`, `ds_a_semi_contractive_power_bounds`.
- Polar decomposition and polar Kalman/PBH equivalences:
  `prop_polar_decomposition_complex`, `prop_polar_decomposition_real`,
  `singularValues_polar_factors`, `maxSingularValue_polar_factors`, `spectrum_polar_factors_eq`,
  `isSemiContractive_iff_spectrum_real_polar_subset_Icc`,
  `isSemiContractive_iff_spectrum_complex_polar_mem_Icc`, `prop_semi_hypocontractive_uq`,
  `lem_mdhc_equivalence_hu`, `posDef_kalmanGramianSum_polar_iff`,
  `sInf_polar_kalman_eq_hypocontractivityIndex`.
- Scaled hypocontractivity index and general power-norm bounds:
  `scaledHypocontractivityIndex_pos`, `lem_ma_scale`,
  `scaledHypocontractivityIndex_eq_iff_power_bounds`, `ds_a_power_bounds`.

## Source correspondence

- `arXiv:2204.13033v3`, `\label{DS:A:semi-contractive:power-bounds}`:
  `norm_le_maxSingularValue_of_mem_spectrum`, `prop_semi_hypocontractive`, `lem_mdhc_equivalence`,
  `ds_a_semi_contractive_power_bounds`.
- `\label{ssec:DS:PD}`, `\eqref{PD:A}`, `\label{lem:mDHC:Equivalence:HU}`:
  `prop_polar_decomposition_complex`, `prop_polar_decomposition_real`,
  `prop_semi_hypocontractive_uq`, `lem_mdhc_equivalence_hu`, `posDef_kalmanGramianSum_polar_iff`,
  `sInf_polar_kalman_eq_hypocontractivityIndex`.
- `\label{subsec:SDHC}`, `\label{DS:A:power-bounds}`:
  `scaledHypocontractivityIndex_pos`, `lem_ma_scale`,
  `scaledHypocontractivityIndex_eq_iff_power_bounds`, `ds_a_power_bounds`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2204_13033

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder MatrixOrder

/-! ### 1. Hypocontractivity, Kalman/PBH Equivalences, and Transient Power Decay -/

section HypocontractivityAndPowerBounds
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every eigenvalue of `Ad` has modulus bounded above by `maxSingularValue Ad`. -/
theorem norm_le_maxSingularValue_of_mem_spectrum {Ad : Matrix n n ℂ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ Ad) : ‖μ‖ ≤ maxSingularValue Ad := by
  obtain ⟨v, hv, hAv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  rw [maxSingularValue_eq_l2_opNorm]
  exact norm_le_l2_opNorm_of_mem_numericalRange (mem_numericalRange_of_mulVec_eq_smul hAv hv)

/-- For semi-contractive `Ad`, `Ad` has an eigenvalue of modulus `1` iff some eigenvector of `Ad`
lies in `ker (1 - Adᴴ * Ad)`. -/
theorem prop_semi_hypocontractive {Ad : Matrix n n ℂ} (hAd : IsSemiContractive Ad) :
    (∃ μ ∈ spectrum ℂ Ad, ‖μ‖ = 1) ↔
      ∃ (μ : ℂ) (v : n → ℂ), v ≠ 0 ∧ Ad *ᵥ v = μ • v ∧ (1 - Adᴴ * Ad) *ᵥ v = 0 := by
  have hD : (1 - Adᴴ * Ad).PosSemidef :=
    isSemiContractive_iff_posSemidef_one_sub_conjTranspose_mul_self.mp hAd
  have hker {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0) (hAv : Ad *ᵥ v = μ • v) :
      (1 - Adᴴ * Ad) *ᵥ v = 0 ↔ ‖μ‖ = 1 := by
    rw [← hD.dotProduct_mulVec_zero_iff]
    have hquad : star v ⬝ᵥ ((1 - Adᴴ * Ad) *ᵥ v) =
        ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ v) := by
      rw [sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_conjTranspose, star_star, hAv, star_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow]
      push_cast; ring
    have hv_dot : star v ⬝ᵥ v ≠ 0 := mt dotProduct_star_self_eq_zero.mp hv
    rw [hquad, mul_eq_zero, or_iff_left hv_dot, Complex.ofReal_eq_zero, sub_eq_zero, eq_comm]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg μ], fun h ↦ by rw [h, one_pow]⟩
  simp_rw [mem_spectrum_iff_exists_mulVec_eq_smul]
  exact ⟨fun ⟨μ, ⟨v, hv, hAv⟩, h1⟩ ↦ ⟨μ, v, hv, hAv, (hker hv hAv).mpr h1⟩,
    fun ⟨μ, v, hv, hAv, hk⟩ ↦ ⟨μ, ⟨v, hv, hAv⟩, (hker hv hAv).mp hk⟩⟩

private lemma isHypocontractive_iff_not_exists_norm_eq_one {Ad : Matrix n n ℂ}
    (hAd : IsSemiContractive Ad) :
    IsHypocontractive Ad ↔ ¬ ∃ μ ∈ spectrum ℂ Ad, ‖μ‖ = 1 := by
  rw [isHypocontractive_iff]
  refine ⟨fun h ⟨μ, hμ, h1⟩ ↦ (h μ hμ).ne h1, fun hno μ hμ ↦ ?_⟩
  have hle : ‖μ‖ ≤ 1 :=
    (norm_le_maxSingularValue_of_mem_spectrum hμ).trans (isSemiContractive_iff.mp hAd)
  exact lt_of_le_of_ne hle fun h1 ↦ hno ⟨μ, hμ, h1⟩

/-- Control-theoretic Kalman / Gramian / PBH equivalences for semi-contractive `Ad`, together with
equality of the minimal Kalman rank horizon and `hypocontractivityIndex Ad`. -/
theorem lem_mdhc_equivalence {Ad : Matrix n n ℂ} (hAd : IsSemiContractive Ad) :
    List.TFAE
      [IsHypocontractive Ad,
       ∃ m : ℕ, (kalmanBlockMatrix Adᴴ (1 - Adᴴ * Ad) m).rank = Fintype.card n,
       ∃ m : ℕ, (hypocontractivityGram Ad m).PosDef,
       ¬ ∃ (lam : ℂ) (v : n → ℂ), v ≠ 0 ∧ Ad *ᵥ v = lam • v ∧ (1 - Adᴴ * Ad) *ᵥ v = 0,
       ∀ lam : ℂ, (pbhBlockMatrix Adᴴ (1 - Adᴴ * Ad) lam).rank = Fintype.card n,
       ∀ lam ∈ spectrum ℂ Adᴴ, (pbhBlockMatrix Adᴴ (1 - Adᴴ * Ad) lam).rank = Fintype.card n] ∧
      sInf {m : ℕ | (kalmanBlockMatrix Adᴴ (1 - Adᴴ * Ad) m).rank = Fintype.card n} =
        hypocontractivityIndex Ad := by
  have hD : (1 - Adᴴ * Ad).PosSemidef :=
    isSemiContractive_iff_posSemidef_one_sub_conjTranspose_mul_self.mp hAd
  have htfae := kalman_gramian_pbh_tfae (C := Adᴴ) hD
  simp only [conjTranspose_conjTranspose, ← hypocontractivityGram_eq_kalmanGramianSum] at htfae
  have hdef := (lem_definiteness (C := Adᴴ) hD).2
  simp only [← hypocontractivityGram_eq_kalmanGramianSum, ← hypocontractivityIndex_def] at hdef
  refine ⟨?_, hdef⟩
  tfae_have 1 ↔ 4 :=
    (isHypocontractive_iff_not_exists_norm_eq_one hAd).trans (prop_semi_hypocontractive hAd).not
  tfae_have 2 ↔ 4 := htfae.out 1 3
  tfae_have 3 ↔ 4 := htfae.out 2 3
  tfae_have 4 ↔ 5 := htfae.out 3 4
  tfae_have 5 ↔ 6 := htfae.out 4 5
  tfae_finish

/-- For semi-contractive hypocontractive `Ad`, `Ad` is contractive iff
`hypocontractivityIndex Ad = 0`. -/
theorem isContractive_iff_hypocontractivityIndex_eq_zero {Ad : Matrix n n ℂ}
    (hAd : IsSemiContractive Ad) (hHC : IsHypocontractive Ad) :
    IsContractive Ad ↔ hypocontractivityIndex Ad = 0 := by
  have hex : ∃ m : ℕ, (hypocontractivityGram Ad m).PosDef :=
    ((lem_mdhc_equivalence hAd).1.out 1 3).mp hHC
  rw [hypocontractivityIndex_eq_iff hex, hypocontractivityGram_zero,
    isContractive_iff_posDef_one_sub_conjTranspose_mul_self]
  exact ⟨fun h ↦ ⟨h, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩, fun ⟨h, _⟩ ↦ h⟩

/-- For semi-contractive hypocontractive `Ad`, `Ad ^ (hypocontractivityIndex Ad + 1)` is
contractive. -/
theorem isContractive_pow_hypocontractivityIndex_succ {Ad : Matrix n n ℂ}
    (hAd : IsSemiContractive Ad) (hHC : IsHypocontractive Ad) :
    IsContractive (Ad ^ (hypocontractivityIndex Ad + 1)) := by
  have hex : ∃ m : ℕ, (hypocontractivityGram Ad m).PosDef :=
    ((lem_mdhc_equivalence hAd).1.out 1 3).mp hHC
  exact posDef_hypocontractivityGram_iff_isContractive_pow.mp
    (hypocontractivityGram_hypocontractivityIndex_posDef hex)

/-- Conversely, if `Ad` is semi-contractive and `Ad ^ m` is contractive for `m ≥ 1`, then `Ad` is
hypocontractive with `hypocontractivityIndex Ad ≤ m - 1`. -/
theorem isHypocontractive_and_index_le_of_isContractive_pow {Ad : Matrix n n ℂ}
    (hAd : IsSemiContractive Ad) {m : ℕ} (hm : 1 ≤ m) (hpow : IsContractive (Ad ^ m)) :
    IsHypocontractive Ad ∧ hypocontractivityIndex Ad ≤ m - 1 := by
  have hgram : (hypocontractivityGram Ad (m - 1)).PosDef := by
    rw [posDef_hypocontractivityGram_iff_isContractive_pow, Nat.sub_add_cancel hm]; exact hpow
  have hiff : (∃ k : ℕ, (hypocontractivityGram Ad k).PosDef) ↔ IsHypocontractive Ad :=
    (lem_mdhc_equivalence hAd).1.out 3 1
  exact ⟨hiff.mp ⟨m - 1, hgram⟩, hypocontractivityIndex_le hgram⟩

/-- Transient power-norm plateau and strict drop characterization of `hypocontractivityIndex Ad`:
for semi-contractive hypocontractive `Ad` and any `m : ℕ`, `hypocontractivityIndex Ad = m` iff
`‖Ad ^ j‖ = 1` for all `j ∈ {1, ..., m}` and `‖Ad ^ (m + 1)‖ < 1`. -/
theorem ds_a_semi_contractive_power_bounds {Ad : Matrix n n ℂ} (hAd : IsSemiContractive Ad)
    (hHC : IsHypocontractive Ad) (m : ℕ) :
    hypocontractivityIndex Ad = m ↔
      (∀ j ∈ Finset.Icc 1 m, ‖Ad ^ j‖ = 1) ∧ ‖Ad ^ (m + 1)‖ < 1 := by
  have hex : ∃ k : ℕ, (hypocontractivityGram Ad k).PosDef :=
    ((lem_mdhc_equivalence hAd).1.out 1 3).mp hHC
  have hnorm1 : ‖Ad‖ ≤ 1 := isSemiContractive_iff_l2_opNorm_le_one.mp hAd
  have hpow_le (j : ℕ) (hj : 1 ≤ j) : ‖Ad ^ j‖ ≤ 1 :=
    (norm_pow_le' Ad hj).trans (pow_le_one₀ (norm_nonneg Ad) hnorm1)
  rw [hypocontractivityIndex_eq_iff hex]
  simp_rw [posDef_hypocontractivityGram_iff_isContractive_pow, isContractive_iff_l2_opNorm_lt_one]
  refine ⟨fun ⟨hm, hlt⟩ ↦ ⟨fun j hj ↦ ?_, hm⟩, fun ⟨heq1, hm⟩ ↦ ⟨hm, fun k hk ↦ ?_⟩⟩
  · obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
    have hnot : ¬ ‖Ad ^ j‖ < 1 := by
      have hk := hlt (j - 1) (by omega)
      rwa [Nat.sub_add_cancel hj1] at hk
    exact le_antisymm (hpow_le j hj1) (not_lt.mp hnot)
  · rw [heq1 (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩)]; exact lt_irrefl 1

end HypocontractivityAndPowerBounds

/-! ### 2. Polar Decomposition and Polar Hypocontractivity Characterizations -/

section PolarDecompositionGeneric
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma exists_polar_decomposition_rclike (A : Matrix n n 𝕜) :
    ∃ (Pd Qd : Matrix n n 𝕜) (Ud : unitaryGroup n 𝕜),
      Pd.PosSemidef ∧ Qd.PosSemidef ∧
        A = Pd * (Ud : Matrix n n 𝕜) ∧ A = (Ud : Matrix n n 𝕜) * Qd := by
  let b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n) := EuclideanSpace.basisFun n 𝕜
  let σ : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let e : OrthonormalBasis (Fin (Fintype.card n)) 𝕜 (EuclideanSpace 𝕜 n) := b.reindex σ.symm
  obtain ⟨U_op, V_op, hA_op⟩ :=
    A.toEuclideanLin.exists_linearIsometryEquiv_eq_comp_toLin_diagonal_comp e
  obtain ⟨W, hW⟩ := UnitaryGroup.toLinearIsometryEquiv_surjective U_op
  obtain ⟨V, hV⟩ := UnitaryGroup.toLinearIsometryEquiv_surjective V_op
  let d : n → 𝕜 := fun j ↦ ((A.toEuclideanLin.singularValues (σ.symm j) : ℝ) : 𝕜)
  let D : Matrix n n 𝕜 := diagonal d
  have hD_psd : D.PosSemidef := PosSemidef.diagonal fun j ↦ by
    simpa [d] using A.toEuclideanLin.singularValues_nonneg (σ.symm j)
  have hD_lin : D.toEuclideanLin =
      Matrix.toLin e.toBasis e.toBasis
        (diagonal fun i ↦ ((A.toEuclideanLin.singularValues i : ℝ) : 𝕜)) := by
    refine e.toBasis.ext fun i ↦ ?_
    rw [OrthonormalBasis.coe_toBasis, toLin_diagonal_apply_self]
    have hei : e i = EuclideanSpace.single (σ i) 1 := by
      simp [e, b, OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_apply]
    rw [hei]
    apply WithLp.ofLp_injective 2
    ext k
    simp [D, d, toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single, mulVec_single,
      Algebra.smul_def]
  have hA_mat : A = (W : Matrix n n 𝕜) * D * (V : Matrix n n 𝕜) := by
    apply toEuclideanLin.injective
    refine LinearMap.ext fun x ↦ ?_
    apply WithLp.ofLp_injective 2
    have hx := congrArg WithLp.ofLp (LinearMap.congr_fun hA_op x)
    rw [← hD_lin, ← hW, ← hV] at hx
    simpa [toEuclideanLin, toLpLin_apply, mulVec_mulVec, Matrix.mul_assoc] using hx
  refine ⟨(W : Matrix n n 𝕜) * D * (W : Matrix n n 𝕜)ᴴ,
    (V : Matrix n n 𝕜)ᴴ * D * (V : Matrix n n 𝕜), W * V,
    hD_psd.mul_mul_conjTranspose_same _, hD_psd.conjTranspose_mul_mul_same _, ?_, ?_⟩
  · calc A = (W : Matrix n n 𝕜) * D * 1 * (V : Matrix n n 𝕜) := by rw [Matrix.mul_one, hA_mat]
      _ = (W : Matrix n n 𝕜) * D * ((W : Matrix n n 𝕜)ᴴ * (W : Matrix n n 𝕜)) *
          (V : Matrix n n 𝕜) := by rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp W.2]
      _ = ((W : Matrix n n 𝕜) * D * (W : Matrix n n 𝕜)ᴴ) * ((W * V : unitaryGroup n 𝕜) :
          Matrix n n 𝕜) := by simp only [Submonoid.coe_mul, Matrix.mul_assoc]
  · calc A = (W : Matrix n n 𝕜) * (1 * D * (V : Matrix n n 𝕜)) := by
          rw [Matrix.one_mul, ← Matrix.mul_assoc, hA_mat]
      _ = (W : Matrix n n 𝕜) * (((V : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ) * D *
          (V : Matrix n n 𝕜)) := by rw [← star_eq_conjTranspose, mem_unitaryGroup_iff.mp V.2]
      _ = ((W * V : unitaryGroup n 𝕜) : Matrix n n 𝕜) *
          ((V : Matrix n n 𝕜)ᴴ * D * (V : Matrix n n 𝕜)) := by
          simp only [Submonoid.coe_mul, Matrix.mul_assoc]

private lemma eq_sqrt_conjTranspose_mul_self_of_polar_rclike {A Qd Ud : Matrix n n 𝕜}
    (hQd : Qd.PosSemidef) (hUd : Ud ∈ unitaryGroup n 𝕜) (hUQ : A = Ud * Qd) :
    Qd = CFC.sqrt (Aᴴ * A) ∧ Qd ^ 2 = Aᴴ * A := by
  have hsq : Aᴴ * A = Qd * Qd := by
    calc Aᴴ * A = (Qdᴴ * Udᴴ) * (Ud * Qd) := by rw [hUQ, conjTranspose_mul]
      _ = Qd * (Udᴴ * Ud) * Qd := by rw [hQd.isHermitian.eq]; simp only [Matrix.mul_assoc]
      _ = Qd * Qd := by
          rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hUd, Matrix.mul_one]
  exact ⟨(CFC.sqrt_unique hsq.symm hQd.nonneg).symm, by rw [sq, hsq]⟩

private lemma eq_sqrt_mul_conjTranspose_self_of_polar_rclike {A Pd Ud : Matrix n n 𝕜}
    (hPd : Pd.PosSemidef) (hUd : Ud ∈ unitaryGroup n 𝕜) (hPU : A = Pd * Ud) :
    Pd = CFC.sqrt (A * Aᴴ) ∧ Pd ^ 2 = A * Aᴴ := by
  have hsq : A * Aᴴ = Pd * Pd := by
    calc A * Aᴴ = (Pd * Ud) * (Udᴴ * Pdᴴ) := by rw [hPU, conjTranspose_mul]
      _ = Pd * (Ud * Udᴴ) * Pd := by rw [hPd.isHermitian.eq]; simp only [Matrix.mul_assoc]
      _ = Pd * Pd := by
          rw [← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hUd, Matrix.mul_one]
  exact ⟨(CFC.sqrt_unique hsq.symm hPd.nonneg).symm, by rw [sq, hsq]⟩

private lemma polar_factors_unique_rclike {A Pd Qd Ud : Matrix n n 𝕜}
    (hPd : Pd.PosSemidef) (hQd : Qd.PosSemidef) (hUd : Ud ∈ unitaryGroup n 𝕜)
    (hPU : A = Pd * Ud) (hUQ : A = Ud * Qd) :
    Pd = CFC.sqrt (A * Aᴴ) ∧ Qd = CFC.sqrt (Aᴴ * A) ∧
      (IsUnit A → Ud = Pd⁻¹ * A ∧ Ud = A * Qd⁻¹) := by
  refine ⟨(eq_sqrt_mul_conjTranspose_self_of_polar_rclike hPd hUd hPU).1,
    (eq_sqrt_conjTranspose_mul_self_of_polar_rclike hQd hUd hUQ).1, fun hA ↦ ?_⟩
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hdetP : IsUnit Pd.det :=
    isUnit_of_mul_isUnit_left (by rwa [← det_mul, ← hPU])
  have hdetQ : IsUnit Qd.det :=
    isUnit_of_mul_isUnit_right (by rwa [← det_mul, ← hUQ])
  refine ⟨?_, ?_⟩
  · calc Ud = 1 * Ud := (Matrix.one_mul Ud).symm
      _ = (Pd⁻¹ * Pd) * Ud := by rw [nonsing_inv_mul Pd hdetP]
      _ = Pd⁻¹ * A := by rw [Matrix.mul_assoc, ← hPU]
  · calc Ud = Ud * 1 := (Matrix.mul_one Ud).symm
      _ = Ud * (Qd * Qd⁻¹) := by rw [mul_nonsing_inv Qd hdetQ]
      _ = A * Qd⁻¹ := by rw [← Matrix.mul_assoc, ← hUQ]

end PolarDecompositionGeneric

section PolarDecompositionAndApplications
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Two-sided complex polar decomposition: existence of positive-semidefinite `Pd, Qd` and unitary
`Ud` with `Ad = Pd * Ud = Ud * Qd`, uniqueness of `Pd = (Ad * Adᴴ)^{1/2}` and
`Qd = (Adᴴ * Ad)^{1/2}`, and uniqueness of `Ud = Pd⁻¹ * Ad = Ad * Qd⁻¹` when `Ad` is
nonsingular. -/
theorem prop_polar_decomposition_complex (Ad : Matrix n n ℂ) :
    (∃ (Pd Qd : Matrix n n ℂ) (Ud : unitaryGroup n ℂ),
      Pd.PosSemidef ∧ Qd.PosSemidef ∧
        Ad = Pd * (Ud : Matrix n n ℂ) ∧ Ad = (Ud : Matrix n n ℂ) * Qd) ∧
    (∀ (Pd Qd : Matrix n n ℂ) (Ud : unitaryGroup n ℂ),
      Pd.PosSemidef → Qd.PosSemidef →
        Ad = Pd * (Ud : Matrix n n ℂ) → Ad = (Ud : Matrix n n ℂ) * Qd →
          Pd = CFC.sqrt (Ad * Adᴴ) ∧ Qd = CFC.sqrt (Adᴴ * Ad) ∧
            (IsUnit Ad → (Ud : Matrix n n ℂ) = Pd⁻¹ * Ad ∧
              (Ud : Matrix n n ℂ) = Ad * Qd⁻¹)) :=
  ⟨exists_polar_decomposition_rclike Ad,
    fun _ _ Ud hPd hQd hPU hUQ ↦ polar_factors_unique_rclike hPd hQd Ud.2 hPU hUQ⟩

/-- Two-sided real polar decomposition: existence of real positive-semidefinite `Pd, Qd` and
orthogonal `Ud` with `Ad = Pd * Ud = Ud * Qd`, uniqueness of `Pd = (Ad * Adᵀ)^{1/2}` and
`Qd = (Adᵀ * Ad)^{1/2}`, and uniqueness of `Ud = Pd⁻¹ * Ad = Ad * Qd⁻¹` when `Ad` is
nonsingular. -/
theorem prop_polar_decomposition_real (Ad : Matrix n n ℝ) :
    (∃ (Pd Qd : Matrix n n ℝ) (Ud : orthogonalGroup n ℝ),
      Pd.PosSemidef ∧ Qd.PosSemidef ∧
        Ad = Pd * (Ud : Matrix n n ℝ) ∧ Ad = (Ud : Matrix n n ℝ) * Qd) ∧
    (∀ (Pd Qd : Matrix n n ℝ) (Ud : orthogonalGroup n ℝ),
      Pd.PosSemidef → Qd.PosSemidef →
        Ad = Pd * (Ud : Matrix n n ℝ) → Ad = (Ud : Matrix n n ℝ) * Qd →
          Pd = CFC.sqrt (Ad * Adᵀ) ∧ Qd = CFC.sqrt (Adᵀ * Ad) ∧
            (IsUnit Ad → (Ud : Matrix n n ℝ) = Pd⁻¹ * Ad ∧
              (Ud : Matrix n n ℝ) = Ad * Qd⁻¹)) := by
  refine ⟨exists_polar_decomposition_rclike Ad, fun Pd Qd Ud hPd hQd hPU hUQ ↦ ?_⟩
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    polar_factors_unique_rclike hPd hQd Ud.2 hPU hUQ

/-- In any polar decomposition `Ad = Pd * Ud = Ud * Qd` with unitary `Ud`, all singular values of
`Pd`, `Qd`, and `Ad` coincide. -/
theorem singularValues_polar_factors {Ad Pd Qd Ud : Matrix n n ℂ} (hUd : Ud ∈ unitaryGroup n ℂ)
    (hPU : Ad = Pd * Ud) (hUQ : Ad = Ud * Qd) :
    (Pd.toEuclideanLin).singularValues = (Ad.toEuclideanLin).singularValues ∧
      (Qd.toEuclideanLin).singularValues = (Ad.toEuclideanLin).singularValues := by
  let U_iso := UnitaryGroup.toLinearIsometryEquiv ⟨Ud, hUd⟩
  have hPU_lin : Ad.toEuclideanLin = Pd.toEuclideanLin ∘ₗ (U_iso : _ →ₗ[ℂ] _) := by
    ext x; simp [U_iso, hPU, toEuclideanLin, toLpLin_apply, mulVec_mulVec]
  have hUQ_lin : Ad.toEuclideanLin = (U_iso : _ →ₗ[ℂ] _) ∘ₗ Qd.toEuclideanLin := by
    ext x; simp [U_iso, hUQ, toEuclideanLin, toLpLin_apply, mulVec_mulVec]
  exact ⟨by rw [hPU_lin, LinearMap.singularValues_comp_linearIsometryEquiv],
    by rw [hUQ_lin, LinearMap.singularValues_linearIsometryEquiv_comp]⟩

/-- In any polar decomposition `Ad = Pd * Ud = Ud * Qd` with unitary `Ud`, the largest singular
values of `Pd`, `Qd`, and `Ad` coincide. -/
theorem maxSingularValue_polar_factors {Ad Pd Qd Ud : Matrix n n ℂ} (hUd : Ud ∈ unitaryGroup n ℂ)
    (hPU : Ad = Pd * Ud) (hUQ : Ad = Ud * Qd) :
    maxSingularValue Pd = maxSingularValue Ad ∧ maxSingularValue Qd = maxSingularValue Ad := by
  obtain ⟨hP, hQ⟩ := singularValues_polar_factors hUd hPU hUQ
  exact ⟨congrFun (congrArg DFunLike.coe hP) 0, congrFun (congrArg DFunLike.coe hQ) 0⟩

/-- In any two-sided polar relation `Ad = Pd * Ud = Ud * Qd` with unitary `Ud`, the real and
complex spectra of `Pd` and `Qd` coincide. -/
theorem spectrum_polar_factors_eq {Ad Pd Qd Ud : Matrix n n ℂ} (hUd : Ud ∈ unitaryGroup n ℂ)
    (hPU : Ad = Pd * Ud) (hUQ : Ad = Ud * Qd) :
    spectrum ℝ Pd = spectrum ℝ Qd ∧ spectrum ℂ Pd = spectrum ℂ Qd := by
  have hconj : Pd = Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) ⟨Ud, hUd⟩ Qd := by
    rw [Unitary.conjStarAlgAut_apply]
    calc Pd = Pd * (Ud * star Ud) := by rw [mem_unitaryGroup_iff.mp hUd, Matrix.mul_one]
      _ = (Pd * Ud) * star Ud := (Matrix.mul_assoc _ _ _).symm
      _ = Ud * Qd * star Ud := by rw [← hPU, hUQ]
  have hconjR : Pd = Unitary.conjStarAlgAut ℝ (Matrix n n ℂ) ⟨Ud, hUd⟩ Qd := hconj
  exact ⟨by rw [hconjR, AlgEquiv.spectrum_eq], by rw [hconj, AlgEquiv.spectrum_eq]⟩

/-- For `Ad = Ud * Qd` with unitary `Ud` and positive-semidefinite `Qd`, `Ad` is semi-contractive
iff `spectrum ℝ Qd ⊆ Set.Icc 0 1`. -/
theorem isSemiContractive_iff_spectrum_real_polar_subset_Icc {Ad Qd Ud : Matrix n n ℂ}
    (hQd : Qd.PosSemidef) (hUd : Ud ∈ unitaryGroup n ℂ) (hUQ : Ad = Ud * Qd) :
    IsSemiContractive Ad ↔ spectrum ℝ Qd ⊆ Set.Icc 0 1 := by
  have hnorm_eq : ‖Ad‖ = ‖Qd‖ := by
    rw [hUQ]
    exact CStarRing.norm_coe_unitary_mul ⟨Ud, hUd⟩ Qd
  rw [isSemiContractive_iff_l2_opNorm_le_one, hnorm_eq,
    hQd.isHermitian.spectrum_real_eq_range_eigenvalues]
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Set.range_eq_empty, Subsingleton.elim Qd 0]; simp
  · rw [hQd.l2_opNorm_eq_maxEigenvalue]
    refine ⟨fun hle x hx ↦ ?_, fun hsub ↦ ?_⟩
    · rcases hx with ⟨i, rfl⟩
      exact ⟨hQd.eigenvalues_nonneg i, (hQd.isHermitian.eigenvalues_le_maxEigenvalue i).trans hle⟩
    · obtain ⟨i, hi⟩ := hQd.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
      exact (hsub ⟨i, hi⟩).2

/-- Complex-spectrum counterpart: for `Ad = Ud * Qd` with unitary `Ud` and positive-semidefinite
`Qd`, `Ad` is semi-contractive iff every `μ ∈ spectrum ℂ Qd` is real and lies in `[0, 1]`. -/
theorem isSemiContractive_iff_spectrum_complex_polar_mem_Icc {Ad Qd Ud : Matrix n n ℂ}
    (hQd : Qd.PosSemidef) (hUd : Ud ∈ unitaryGroup n ℂ) (hUQ : Ad = Ud * Qd) :
    IsSemiContractive Ad ↔ ∀ μ ∈ spectrum ℂ Qd, μ.im = 0 ∧ μ.re ∈ Set.Icc 0 1 := by
  rw [isSemiContractive_iff_spectrum_real_polar_subset_Icc hQd hUd hUQ,
    hQd.isHermitian.spectrum_real_eq_range_eigenvalues,
    hQd.isHermitian.spectrum_eq_image_range]
  refine ⟨fun hsub μ hμ ↦ ?_, fun hall r hr ↦ ?_⟩
  · rcases hμ with ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨Complex.ofReal_im _, by simpa using hsub ⟨i, rfl⟩⟩
  · rcases hr with ⟨i, rfl⟩
    have hm : ((hQd.isHermitian.eigenvalues i : ℝ) : ℂ) ∈
        RCLike.ofReal '' Set.range hQd.isHermitian.eigenvalues := ⟨_, ⟨i, rfl⟩, rfl⟩
    simpa using (hall _ hm).2

private lemma one_sub_sq_mulVec_eq_zero_iff_of_posSemidef {Qd : Matrix n n ℂ}
    (hQd : Qd.PosSemidef) (v : n → ℂ) :
    (1 - Qd ^ 2) *ᵥ v = 0 ↔ (1 - Qd) *ᵥ v = 0 := by
  have hfac : 1 - Qd ^ 2 = (1 + Qd) * (1 - Qd) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, sq]
    abel
  have hunit : IsUnit (1 + Qd) := (PosDef.one.add_posSemidef hQd).isUnit
  rw [hfac, ← mulVec_mulVec]
  exact ⟨fun h ↦ mulVec_injective_of_isUnit hunit (by simpa using h),
    fun h ↦ by rw [h, mulVec_zero]⟩

private lemma mulVec_eq_self_of_one_sub_mulVec_eq_zero {Qd : Matrix n n ℂ} {v : n → ℂ}
    (h : (1 - Qd) *ᵥ v = 0) : Qd *ᵥ v = v := by
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at h
  exact h.symm

/-- Polar eigenvector characterization of unit-modulus eigenvalues: for semi-contractive `Ad` with
polar decomposition `Ad = Ud * Qd` (`Ud` unitary, `Qd = (Adᴴ * Ad)^{1/2}`), `Ad` has an eigenvalue
of modulus `1` iff some eigenvector of `Ud` lies in `ker (1 - Qd)`. -/
theorem prop_semi_hypocontractive_uq {Ad Ud Qd : Matrix n n ℂ} (hAd : IsSemiContractive Ad)
    (hUd : Ud ∈ unitaryGroup n ℂ) (hQd : Qd = CFC.sqrt (Adᴴ * Ad)) (hUQ : Ad = Ud * Qd) :
    (∃ μ ∈ spectrum ℂ Ad, ‖μ‖ = 1) ↔
      ∃ (μ : ℂ) (v : n → ℂ), v ≠ 0 ∧ Ud *ᵥ v = μ • v ∧ (1 - Qd) *ᵥ v = 0 := by
  have hQd_psd : Qd.PosSemidef := hQd ▸ Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hQd_sq : Qd ^ 2 = Adᴴ * Ad :=
    (eq_sqrt_conjTranspose_mul_self_of_polar_rclike hQd_psd hUd hUQ).2
  rw [prop_semi_hypocontractive hAd]
  refine ⟨fun ⟨μ, v, hv, hAv, hker⟩ ↦ ?_, fun ⟨μ, v, hv, hUv, hker⟩ ↦ ?_⟩
  · have hkerQ : (1 - Qd) *ᵥ v = 0 :=
      (one_sub_sq_mulVec_eq_zero_iff_of_posSemidef hQd_psd v).mp (hQd_sq.symm ▸ hker)
    have hQv : Qd *ᵥ v = v := mulVec_eq_self_of_one_sub_mulVec_eq_zero hkerQ
    have hUv : Ud *ᵥ v = μ • v := by
      calc Ud *ᵥ v = Ud *ᵥ (Qd *ᵥ v) := by rw [hQv]
        _ = Ad *ᵥ v := by rw [mulVec_mulVec, ← hUQ]
        _ = μ • v := hAv
    exact ⟨μ, v, hv, hUv, hkerQ⟩
  · have hQv : Qd *ᵥ v = v := mulVec_eq_self_of_one_sub_mulVec_eq_zero hker
    have hAv : Ad *ᵥ v = μ • v := by rw [hUQ, ← mulVec_mulVec, hQv, hUv]
    have hkerA : (1 - Adᴴ * Ad) *ᵥ v = 0 :=
      hQd_sq ▸ (one_sub_sq_mulVec_eq_zero_iff_of_posSemidef hQd_psd v).mpr hker
    exact ⟨μ, v, hv, hAv, hkerA⟩

private lemma isHypocontractive_iff_polar_uq {Ad Ud Qd : Matrix n n ℂ}
    (hAd : IsSemiContractive Ad) (hUd : Ud ∈ unitaryGroup n ℂ)
    (hQd : Qd = CFC.sqrt (Adᴴ * Ad)) (hUQ : Ad = Ud * Qd) :
    IsHypocontractive Ad ↔
      ¬ ∃ (μ : ℂ) (v : n → ℂ), v ≠ 0 ∧ Ud *ᵥ v = μ • v ∧ (1 - Qd) *ᵥ v = 0 :=
  (isHypocontractive_iff_not_exists_norm_eq_one hAd).trans
    (prop_semi_hypocontractive_uq hAd hUd hQd hUQ).not

/-- Polar Kalman / Gramian / PBH equivalences for `(Udᴴ, 1 - Qd ^ 2)` when `Ad` is semi-contractive
and `Qd ^ 2 = Adᴴ * Ad`, together with equality of the minimal horizons. -/
theorem lem_mdhc_equivalence_hu {Ad : Matrix n n ℂ} (hAd : IsSemiContractive Ad)
    (Ud : Matrix n n ℂ) {Qd : Matrix n n ℂ} (hQd_sq : Qd ^ 2 = Adᴴ * Ad) :
    List.TFAE
      [∃ m : ℕ, (kalmanBlockMatrix Udᴴ (1 - Qd ^ 2) m).rank = Fintype.card n,
       ∃ m : ℕ, (kalmanGramianSum Udᴴ (1 - Qd ^ 2) m).PosDef,
       ¬ ∃ (lam : ℂ) (v : n → ℂ), v ≠ 0 ∧ Ud *ᵥ v = lam • v ∧ (1 - Qd ^ 2) *ᵥ v = 0,
       ∀ lam : ℂ, (pbhBlockMatrix Udᴴ (1 - Qd ^ 2) lam).rank = Fintype.card n,
       ∀ lam ∈ spectrum ℂ Udᴴ, (pbhBlockMatrix Udᴴ (1 - Qd ^ 2) lam).rank = Fintype.card n] ∧
      sInf {m : ℕ | (kalmanBlockMatrix Udᴴ (1 - Qd ^ 2) m).rank = Fintype.card n} =
        sInf {m : ℕ | (kalmanGramianSum Udᴴ (1 - Qd ^ 2) m).PosDef} := by
  have hD : (1 - Qd ^ 2).PosSemidef :=
    hQd_sq ▸ isSemiContractive_iff_posSemidef_one_sub_conjTranspose_mul_self.mp hAd
  have htfae := kalman_gramian_pbh_tfae (C := Udᴴ) hD
  simp only [conjTranspose_conjTranspose] at htfae
  exact ⟨htfae, (lem_definiteness (C := Udᴴ) hD).2⟩

/-- Pointwise horizon equivalence between the polar Gramian `kalmanGramianSum Udᴴ (1 - Qd ^ 2) m`
and `hypocontractivityGram Ad m` for any polar decomposition `Ad = Ud * Qd` of a semi-contractive
matrix `Ad`. -/
theorem posDef_kalmanGramianSum_polar_iff {Ad Ud Qd : Matrix n n ℂ} (hAd : IsSemiContractive Ad)
    (hUd : Ud ∈ unitaryGroup n ℂ) (hQd : Qd.PosSemidef) (hUQ : Ad = Ud * Qd) (m : ℕ) :
    (kalmanGramianSum Udᴴ (1 - Qd ^ 2) m).PosDef ↔ (hypocontractivityGram Ad m).PosDef := by
  have hQd_sq : Qd ^ 2 = Adᴴ * Ad :=
    (eq_sqrt_conjTranspose_mul_self_of_polar_rclike hQd hUd hUQ).2
  have hD : (1 - Qd ^ 2).PosSemidef :=
    hQd_sq ▸ isSemiContractive_iff_posSemidef_one_sub_conjTranspose_mul_self.mp hAd
  rw [posDef_kalmanGramianSum_iff_forall_mulVec_eq_zero hD, conjTranspose_conjTranspose,
    posDef_hypocontractivityGram_iff_forall_pow hAd, ← hQd_sq]
  have hUA (w : n → ℂ) (hw : (1 - Qd ^ 2) *ᵥ w = 0) : Ad *ᵥ w = Ud *ᵥ w := by
    have hQw : Qd *ᵥ w = w := mulVec_eq_self_of_one_sub_mulVec_eq_zero
      ((one_sub_sq_mulVec_eq_zero_iff_of_posSemidef hQd w).mp hw)
    rw [hUQ, ← mulVec_mulVec, hQw]
  exact forall_congr' fun v ↦ imp_congr_left
    ⟨forall_le_mulVec_pow_imp_of_mulVec_eq hUA,
     forall_le_mulVec_pow_imp_of_mulVec_eq fun w hw ↦ (hUA w hw).symm⟩

/-- Equivalence of polar Kalman/Gramian conditions with `IsHypocontractive Ad` and coincidence of
both minimal polar horizons with `hypocontractivityIndex Ad`. -/
theorem sInf_polar_kalman_eq_hypocontractivityIndex {Ad Ud Qd : Matrix n n ℂ}
    (hAd : IsSemiContractive Ad) (hUd : Ud ∈ unitaryGroup n ℂ) (hQd : Qd.PosSemidef)
    (hUQ : Ad = Ud * Qd) :
    ((∃ m : ℕ, (kalmanGramianSum Udᴴ (1 - Qd ^ 2) m).PosDef) ↔ IsHypocontractive Ad) ∧
      sInf {m : ℕ | (kalmanBlockMatrix Udᴴ (1 - Qd ^ 2) m).rank = Fintype.card n} =
        hypocontractivityIndex Ad ∧
      sInf {m : ℕ | (kalmanGramianSum Udᴴ (1 - Qd ^ 2) m).PosDef} =
        hypocontractivityIndex Ad := by
  have hQd_sq : Qd ^ 2 = Adᴴ * Ad :=
    (eq_sqrt_conjTranspose_mul_self_of_polar_rclike hQd hUd hUQ).2
  have hset : {m : ℕ | (kalmanGramianSum Udᴴ (1 - Qd ^ 2) m).PosDef} =
      {m : ℕ | (hypocontractivityGram Ad m).PosDef} :=
    Set.ext (posDef_kalmanGramianSum_polar_iff hAd hUd hQd hUQ)
  have hsInf : sInf {m : ℕ | (kalmanGramianSum Udᴴ (1 - Qd ^ 2) m).PosDef} =
      hypocontractivityIndex Ad := congrArg sInf hset
  refine ⟨(exists_congr (posDef_kalmanGramianSum_polar_iff hAd hUd hQd hUQ)).trans
    ((lem_mdhc_equivalence hAd).1.out 3 1), ?_, hsInf⟩
  exact (lem_mdhc_equivalence_hu hAd Ud hQd_sq).2.trans hsInf

end PolarDecompositionAndApplications

/-! ### 3. Scaled Hypocontractivity Index and General Power-Norm Bounds -/

section ScaledHypocontractivity
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- When `Ad ≠ 0` and `scaledMatrix Ad` is hypocontractive,
`0 < scaledHypocontractivityIndex Ad`. -/
theorem scaledHypocontractivityIndex_pos {Ad : Matrix n n ℂ} (hAd : Ad ≠ 0)
    (hHC : IsHypocontractive (scaledMatrix Ad)) :
    0 < scaledHypocontractivityIndex Ad := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  rw [scaledHypocontractivityIndex_def] at h0
  have hcontr : IsContractive (scaledMatrix Ad) :=
    (isContractive_iff_hypocontractivityIndex_eq_zero
      (isSemiContractive_scaledMatrix Ad) hHC).mpr h0
  exact (isContractive_iff_l2_opNorm_lt_one.mp hcontr).ne (norm_scaledMatrix_eq_one hAd)

/-- Scaling properties of a nonzero matrix `Ad`: `scaledMatrix Ad` is semi-contractive, has positive
index whenever hypocontractive, and in any polar decomposition `Ad = Ud * Qd` with
`Qd = (Adᴴ * Ad)^{1/2}` is hypocontractive iff no eigenvector of `Qd` for eigenvalue
`maxSingularValue Ad` is also an eigenvector of `Ud`. -/
theorem lem_ma_scale {Ad : Matrix n n ℂ} (hAd : Ad ≠ 0) :
    IsSemiContractive (scaledMatrix Ad) ∧
      (IsHypocontractive (scaledMatrix Ad) → 0 < scaledHypocontractivityIndex Ad) ∧
      ∀ (Ud Qd : Matrix n n ℂ), Ud ∈ unitaryGroup n ℂ → Qd = CFC.sqrt (Adᴴ * Ad) →
        Ad = Ud * Qd →
          (IsHypocontractive (scaledMatrix Ad) ↔
            ¬ ∃ (μ : ℂ) (v : n → ℂ), v ≠ 0 ∧
              Qd *ᵥ v = (maxSingularValue Ad : ℂ) • v ∧ Ud *ᵥ v = μ • v) := by
  refine ⟨isSemiContractive_scaledMatrix Ad, scaledHypocontractivityIndex_pos hAd,
    fun Ud Qd hUd hQd hUQ ↦ ?_⟩
  let σ : ℝ := maxSingularValue Ad
  have hσ_pos : 0 < σ := by
    rw [show σ = maxSingularValue Ad from rfl, maxSingularValue_eq_l2_opNorm]
    exact norm_pos_iff.mpr hAd
  have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
  let Qt : Matrix n n ℂ := ((σ : ℂ)⁻¹) • Qd
  have hQd_psd : Qd.PosSemidef := hQd ▸ Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hQt_psd : Qt.PosSemidef := by
    have hreal : Qt = (σ⁻¹ : ℝ) • Qd := by
      dsimp only [Qt]
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), ← Complex.ofReal_inv]
      rfl
    rw [hreal]; exact hQd_psd.smul (inv_nonneg.mpr hσ_pos.le)
  have hUQ_t : scaledMatrix Ad = Ud * Qt := by
    simp only [scaledMatrix_def, Qt, σ, Matrix.mul_smul, hUQ]
  have hQt_sqrt : Qt = CFC.sqrt ((scaledMatrix Ad)ᴴ * scaledMatrix Ad) :=
    (eq_sqrt_conjTranspose_mul_self_of_polar_rclike hQt_psd hUd hUQ_t).1
  rw [isHypocontractive_iff_polar_uq (isSemiContractive_scaledMatrix Ad) hUd hQt_sqrt hUQ_t]
  refine not_congr <| exists_congr fun μ ↦ exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  have hQt_v : Qt *ᵥ v = ((σ : ℂ)⁻¹) • (Qd *ᵥ v) := smul_mulVec _ _ _
  have hker : (1 - Qt) *ᵥ v = 0 ↔ Qd *ᵥ v = (σ : ℂ) • v := by
    rw [sub_mulVec, one_mulVec, sub_eq_zero, eq_comm, hQt_v]
    exact ⟨fun h ↦ by simpa [smul_smul, mul_inv_cancel₀ hσ_ne] using congrArg ((σ : ℂ) • ·) h,
      fun h ↦ by rw [h, inv_smul_smul₀ hσ_ne]⟩
  rw [hker, and_comm]

/-- Exact characterization of `scaledHypocontractivityIndex Ad = m` for nonzero `Ad` with
hypocontractive `scaledMatrix Ad` via power-norm plateau and strict drop. -/
theorem scaledHypocontractivityIndex_eq_iff_power_bounds {Ad : Matrix n n ℂ} (hAd : Ad ≠ 0)
    (hHC : IsHypocontractive (scaledMatrix Ad)) (m : ℕ) :
    scaledHypocontractivityIndex Ad = m ↔
      (∀ j ∈ Finset.Icc 1 m, ‖Ad ^ j‖ = maxSingularValue Ad ^ j) ∧
        ‖Ad ^ (m + 1)‖ < maxSingularValue Ad ^ (m + 1) := by
  let σ : ℝ := maxSingularValue Ad
  have hσ_pos : 0 < σ := by
    rw [show σ = maxSingularValue Ad from rfl, maxSingularValue_eq_l2_opNorm]
    exact norm_pos_iff.mpr hAd
  have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
  have hAd_eq : Ad = (σ : ℂ) • scaledMatrix Ad := by
    rw [scaledMatrix_def, smul_inv_smul₀ hσ_ne]
  have hpow_norm (j : ℕ) : ‖Ad ^ j‖ = σ ^ j * ‖(scaledMatrix Ad) ^ j‖ := by
    conv_lhs => rw [hAd_eq]
    rw [smul_pow, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le]
  rw [scaledHypocontractivityIndex_def,
    ds_a_semi_contractive_power_bounds (isSemiContractive_scaledMatrix Ad) hHC m]
  refine and_congr (forall₂_congr fun j _ ↦ ?_) ?_
  · rw [hpow_norm j]
    exact ⟨fun h ↦ by rw [h, mul_one],
      fun h ↦ mul_left_cancel₀ (pow_pos hσ_pos j).ne' (by rw [h, mul_one])⟩
  · rw [hpow_norm (m + 1)]
    exact ⟨fun h ↦ by simpa using mul_lt_mul_of_pos_left h (pow_pos hσ_pos (m + 1)),
      fun h ↦ lt_of_mul_lt_mul_left (by simpa using h) (pow_nonneg hσ_pos.le (m + 1))⟩

/-- General power-norm plateau and strict drop at `scaledHypocontractivityIndex Ad` for nonzero `Ad`
with hypocontractive `scaledMatrix Ad`. -/
theorem ds_a_power_bounds {Ad : Matrix n n ℂ} (hAd : Ad ≠ 0)
    (hHC : IsHypocontractive (scaledMatrix Ad)) :
    (∀ j ∈ Finset.Icc 1 (scaledHypocontractivityIndex Ad),
      ‖Ad ^ j‖ = maxSingularValue Ad ^ j) ∧
      ‖Ad ^ (scaledHypocontractivityIndex Ad + 1)‖ <
        maxSingularValue Ad ^ (scaledHypocontractivityIndex Ad + 1) :=
  (scaledHypocontractivityIndex_eq_iff_power_bounds hAd hHC _).mp rfl

end ScaledHypocontractivity

end Papers.arxiv_2204_13033
