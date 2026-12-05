module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alar Leibak, Christian Porter, Cong Ling,
   "Unit Reducible Fields and Perfect Unary Forms", arXiv:2207.06385,
   https://arxiv.org/abs/2207.06385, DOI: https://doi.org/10.5802/jtnb.1267. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.Units.Regulator
public import Papers.arxiv_2207_06385.UnaryForms

import PaperLib.NumberTheory.GeometryOfNumbers.VoronoiCovering
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Papers.arxiv_2207_06385.GeneralFields
import Papers.arxiv_2207_06385.RealQuadratic
import TauCeti.InformationTheory.Coding.Elementary.Basic
import TauCeti.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.MeasureTheory.Measure.Lebesgue.SimplexVolume.Basic
import TauCeti.NumberTheory.NumberField.Discriminant.OfIntegralBasis
import TauCeti.NumberTheory.NumberField.Quadratic.Norm
import TauCeti.NumberTheory.NumberField.Units.Log.Covolume
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.Probability.Distributions.IrwinHall.Cdf

/-!
# Literal Section 3 Minkowski Non-Unit-Reducibility Criterion (`arXiv:2207.06385`)

Proves the exact literal Section 3 theorem in `arXiv:2207.06385` for every totally real number
field $K$ of degree $n = [K : \mathbb{Q}] \ge 2$:
$|\Delta_K| / (1 + \frac{1}{2}\exp(\frac{2}{\sqrt{n}} R_K^{1/(n-1)}))
\le (n\pi/4)^n / \Gamma(n/2 + 1)^2 \implies \neg\mathrm{IsUnitReducible}(K)$.

## Main declarations

- `Papers.arxiv_2207_06385.not_isUnitReducible_of_minkowski_bound`: the literal Section 3
  Minkowski non-unit-reducibility theorem for all totally real number fields of degree
  $n \ge 2$.

## Source correspondence

- `main.tex` (`arXiv:2207.06385`): Section 3, `main.tex:593-599`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Module NumberField InfinitePlace NumberField.Units Polynomial
open TauCeti (euclideanLogSpace euclideanLogCoordinates euclideanUnitLattice
  euclideanLogSpaceEquiv unitLogEmbedding mem_euclideanUnitLattice_iff mem_fullUnitLattice
  covolume_euclideanUnitLattice simplexVolume simplexVolume_def simplexVolume_nonneg
  simplexVolume_eq_cdf_irwinHallMeasure)
open TauCeti.NumberField.Units (logSpaceExtend logSpaceExtend_apply_w₀ logSpaceExtend_apply_val
  mult_abs_log_eq_index_mul_regulator)
open TauCeti.Probability (cdf_irwinHallMeasure_eq)
open scoped Matrix NumberField Pointwise RealInnerProductSpace

namespace Papers.arxiv_2207_06385

private abbrev LiteralMinkowskiBound (K : Type*) [Field K] [NumberField K] : Prop :=
  |(discr K : ℝ)| / (1 + (1 / 2 : ℝ) * Real.exp
    ((2 / Real.sqrt (finrank ℚ K)) * (regulator K) ^ ((1 : ℝ) / ((finrank ℚ K : ℝ) - 1)))) ≤
    (((finrank ℚ K : ℝ) * Real.pi / 4) ^ finrank ℚ K) /
      (Real.Gamma ((finrank ℚ K : ℝ) / 2 + 1)) ^ 2

section DegreeTwoLiteral

private theorem not_isUnitReducible_of_minkowski_bound_finrank_eq_two {K : Type*} [Field K]
    [NumberField K] [IsTotallyReal K] (hdeg : finrank ℚ K = 2)
    (hbound : LiteralMinkowskiBound K) : ¬ IsUnitReducible K := by
  intro hur; dsimp only [LiteralMinkowskiBound] at hbound
  rw [show (((finrank ℚ K : ℝ) * Real.pi / 4) ^ finrank ℚ K) /
        (Real.Gamma ((finrank ℚ K : ℝ) / 2 + 1)) ^ 2 = Real.pi ^ 2 / 4 by
      rw [hdeg]; norm_num [Real.Gamma_two]; ring,
    show (2 : ℝ) / Real.sqrt (finrank ℚ K) = Real.sqrt 2 by rw [hdeg]; norm_num,
    show (1 : ℝ) / ((finrank ℚ K : ℝ) - 1) = 1 by rw [hdeg]; norm_num, Real.rpow_one] at hbound
  let R := regulator K; let Δ := |(discr K : ℝ)|; have hR := regulator_pos K
  have hΔle := (div_le_iff₀ (by positivity :
    0 < 1 + (1 / 2 : ℝ) * Real.exp (Real.sqrt 2 * R))).mp hbound
  have hs2 : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  by_cases hR5 : Real.log 5 ≤ R
  · let x := Real.exp R
    have hx5 : 5 ≤ x := (Real.exp_log (by norm_num)).symm.trans_le (Real.exp_le_exp.mpr hR5)
    have hexp_le : Real.exp (Real.sqrt 2 * R) ≤ x ^ (3 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos R), Real.log_exp]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have h2pow : 2 * x ^ (3 / 2 : ℝ) < x ^ 2 - 2 := lt_of_pow_lt_pow_left₀ 2 (by nlinarith) <| by
      rw [mul_pow, ← Real.rpow_natCast (x ^ _) 2, ← Real.rpow_mul (Real.exp_pos R).le,
        show (3 / 2 : ℝ) * (2 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linarith [mul_nonneg (sq_nonneg x) (by nlinarith : 0 ≤ (x - 2) ^ 2 - 8),
        show (x ^ 2 - 2) ^ 2 - 4 * x ^ 3 = x ^ 2 * ((x - 2) ^ 2 - 8) + 4 by ring]
    have hcosh_gt : 1 + (1 / 2 : ℝ) * Real.exp (Real.sqrt 2 * R) < (Real.cosh R) ^ 2 := by
      rw [Real.cosh_eq, Real.exp_neg]; change _ < ((x + x⁻¹) / 2) ^ 2
      have : ((x + x⁻¹) / 2) ^ 2 = x ^ 2 / 4 + 1 / 2 + (x⁻¹) ^ 2 / 4 := by
        field_simp [(Real.exp_pos R).ne']; ring
      linarith [sq_pos_of_pos (inv_pos.mpr (Real.exp_pos R))]
    refine not_isUnitReducible_of_sqrt_discr_div_two_cosh_lt hdeg ?_ hur
    rw [div_lt_div_iff₀ (mul_pos two_pos (Real.cosh_pos R)) (by norm_num)]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_; rw [mul_pow, Real.sq_sqrt (abs_nonneg _),
      mul_pow]; nlinarith [mul_lt_mul_of_pos_left hcosh_gt (pow_pos Real.pi_pos 2)]
  · push Not at hR5; have hpi2 : Real.pi ^ 2 < 3.15 ^ 2 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
    have hexp_lt12 : Real.exp (Real.sqrt 2 * R) < 12 :=
      lt_of_pow_lt_pow_left₀ 2 (by norm_num) <| by
        have h32 : (2 : ℝ) * (Real.sqrt 2 * R) < 3 * Real.log 5 := by
          nlinarith [mul_lt_mul_of_pos_left hs2 (Real.log_pos (by norm_num : (1 : ℝ) < 5)),
            Real.sqrt_nonneg 2]
        rw [← Real.exp_nat_mul]; refine (Real.exp_lt_exp.mpr (by simpa using h32)).trans ?_
        rw [show (3 : ℝ) * Real.log 5 = ((3 : ℕ) : ℝ) * Real.log 5 by norm_num,
          Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_num
    have hΔ17 : |discr K| ≤ 17 := Int.lt_add_one_iff.mp <| Int.cast_lt (R := ℝ).mp <| by
      push_cast; nlinarith [Real.exp_pos (Real.sqrt 2 * R)]
    obtain ⟨θ, d, hmin, hgen, hsf⟩ := exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hdeg
    obtain ⟨σ₀⟩ := IsTotallyReal.nonempty_ringHom_real (K := K)
    have hsq (σ : K →+* ℝ) : σ (θ : K) ^ 2 = d := by
      simpa [map_pow, map_ratCast] using congrArg σ (coe_gen_sq_ratCast hmin)
    have hd : 0 < d := by have := (map_ne_zero σ₀).mpr (coe_gen_ne_zero hmin); exact_mod_cast
      (by rw [← hsq σ₀]; positivity : (0 : ℝ) < d)
    obtain ⟨σ₁, hθ⟩ : ∃ σ₁ : K →+* ℝ, 0 < σ₁ (θ : K) := by
      rcases lt_or_gt_of_ne ((map_ne_zero σ₀).mpr (coe_gen_ne_zero hmin)) with h | h
      · exact ⟨σ₀.comp (quadraticConj hmin hgen).toRingHom, by
          change 0 < σ₀ ((quadraticConj hmin hgen) (θ : K))
          rw [quadraticConj_gen, map_neg]; linarith⟩
      · exact ⟨σ₀, h⟩
    have hcase (p q : ℕ) (B C : ℝ) (v₀ : 𝓞 K) (a₁ a₂ : ℚ) (hq : 0 < q)
        (hv : (v₀ : K) = (a₁ : K) + (a₂ : K) * (θ : K))
        (hnp : a₁ ^ 2 - (d : ℚ) * a₂ ^ 2 = 1 ∨ a₁ ^ 2 - (d : ℚ) * a₂ ^ 2 = -1)
        (hv1 : 1 < (a₁ : ℝ) + a₂ * Real.sqrt d) (hvB : (a₁ : ℝ) + a₂ * Real.sqrt d ≤ B)
        (hsp : Real.sqrt 2 < (p : ℝ) / q) (hBC : B ^ p ≤ C ^ q) (hC : 0 ≤ C)
        (hfin : (3.15 : ℝ) ^ 2 / 4 * (1 + C / 2) < Δ) : False := by
      have hv_val : σ₁ (v₀ : K) = (a₁ : ℝ) + a₂ * Real.sqrt d := by
        rw [hv, map_add, map_mul, map_ratCast, map_ratCast, ← hsq σ₁, Real.sqrt_sq hθ.le]
      have hv_unit : IsUnit v₀ := by
        rw [isUnit_iff_norm, NumberField.RingOfIntegers.coe_norm, hv, norm_add_mul_gen hmin hgen]
        rcases hnp with h | h <;> simp [h]
      let w := InfinitePlace.mk (Complex.ofRealHom.comp σ₁)
      have hidx := mult_abs_log_eq_index_mul_regulator
        (rank_eq_one_of_finrank_eq_two_of_isReal hdeg (IsTotallyReal.isReal w)) hv_unit.unit w
      have hwv : w hv_unit.unit = σ₁ (v₀ : K) := by
        change ‖(Complex.ofRealHom.comp σ₁) ((hv_unit.unit : 𝓞 K) : K)‖ = _; rw [IsUnit.unit_spec]
        simp [Complex.norm_real, abs_of_pos (zero_lt_one.trans (hv_val ▸ hv1))]
      rw [(IsTotallyReal.isReal w).mult_eq_one, Nat.cast_one, one_mul, hwv,
        abs_of_pos (Real.log_pos (hv_val ▸ hv1))] at hidx
      have h1_idx : (1 : ℝ) ≤ ((Subgroup.closure {hv_unit.unit} ⊔ torsion K).index : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0, Nat.cast_zero, zero_mul] at hidx; exact (Real.log_pos (hv_val ▸ hv1)).ne' hidx
      have hBpos : 0 < B := zero_lt_one.trans_le (hv1.le.trans hvB)
      have h1 : Real.sqrt 2 * R < ((p : ℝ) / q) * Real.log B := (mul_lt_mul_of_pos_right hsp
        hR).trans_le (mul_le_mul_of_nonneg_left ((by nlinarith : R ≤ Real.log (σ₁ (v₀ : K))).trans
          (Real.log_le_log (by linarith) (hv_val ▸ hvB))) (by positivity))
      have h3 : B ^ ((p : ℝ) / q) ≤ C := by
        rwa [← Real.rpow_le_rpow_iff (Real.rpow_nonneg hBpos.le _) hC (Nat.cast_pos.mpr hq),
          ← Real.rpow_mul hBpos.le, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne'),
          Real.rpow_natCast, Real.rpow_natCast]
      have hexp_lt : Real.exp (Real.sqrt 2 * R) < C := (Real.exp_lt_exp.mpr h1).trans_le
        ((by rw [mul_comm, ← Real.rpow_def_of_pos hBpos] :
          Real.exp (((p : ℝ) / q) * Real.log B) = B ^ ((p : ℝ) / q)) ▸ h3)
      nlinarith [Real.exp_pos (Real.sqrt 2 * R)]
    have h4 (hd4 : d % 4 ≠ 1) : d ≤ 4 := by have hle : 4 * d ≤ 17 :=
      (abs_of_pos (by omega : 0 < 4 * d)).symm ▸
        (discr_eq_four_mul_of_mod_four_ne_one hmin hgen hsf hd4 ▸ hΔ17); omega
    have h17 (hd4 : d % 4 = 1) : d ≤ 17 :=
      (abs_of_pos hd).symm ▸ (discr_eq_of_squarefree_of_mod_four_eq_one hmin hgen hsf hd4 ▸ hΔ17)
    rcases (isTypeT1to4_iff d).mp ((isUnitReducible_iff_isTypeT1to4 hmin hgen hsf hd).mp hur) with
      ⟨_, ⟨t, rfl⟩, hd_eq⟩ | ⟨_, ⟨t, rfl⟩, _, hd_eq⟩ |
        ⟨_, ⟨p, rfl⟩, hd_eq⟩ | ⟨_, ⟨p, rfl⟩, _, hd_eq⟩
    · have hd4 : d % 4 ≠ 1 := by
        have : d = 4 * ((t : ℤ) ^ 2 + t) + 2 := by rw [hd_eq]; push_cast; ring
        omega
      obtain rfl : t = 0 := by by_contra! ht; exact absurd (h4 hd4) (by
        rw [hd_eq]; push_cast; nlinarith [(by omega : (1 : ℤ) ≤ t)])
      exact hcase 3 2 (5 / 2) 4 (1 + θ) 1 1 (by omega) (by simp)
        (Or.inr <| by rw [hd_eq]; norm_num) (by rw [hd_eq]; norm_num)
        (by rw [hd_eq]; norm_num; linarith) hs2 (by norm_num) (by norm_num) (by
          dsimp [Δ]; rw [discr_eq_four_mul_of_mod_four_ne_one hmin hgen hsf hd4, hd_eq]; norm_num)
    · have hd4 : d % 4 ≠ 1 := by
        have : d + 1 = 4 * (t : ℤ) ^ 2 := by rw [hd_eq]; push_cast; ring
        omega
      obtain rfl : t = 1 := by by_contra! ht; exact absurd (h4 hd4) (by
        rw [hd_eq]; push_cast; nlinarith [(by omega : (2 : ℤ) ≤ t)])
      exact hcase 3 2 (15 / 4) (15 / 2) (2 + θ) 2 1 (by omega) (by simp [map_ofNat])
        (Or.inl <| by rw [hd_eq]; norm_num)
        (by rw [hd_eq]; norm_num; linarith [Real.sqrt_nonneg 3])
        (by rw [hd_eq]; norm_num; linarith [(Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩ :
          Real.sqrt 3 ≤ 7 / 4)]) hs2 (by norm_num) (by norm_num) (by
          dsimp [Δ]; rw [discr_eq_four_mul_of_mod_four_ne_one hmin hgen hsf hd4, hd_eq]; norm_num)
    · have hd4 : d % 4 = 1 := by
        have : d = 4 * ((p : ℤ) ^ 2 + p + 1) + 1 := by rw [hd_eq]; push_cast; ring
        omega
      have hv_coe : ((p + halfGen hmin hd4 : 𝓞 K) : K) =
          (((p : ℚ) + 1 / 2 : ℚ) : K) + ((1 / 2 : ℚ) : K) * (θ : K) := by simp [coe_halfGen]; ring
      have hv_np : ((p : ℚ) + 1 / 2) ^ 2 - (d : ℚ) * (1 / 2) ^ 2 = -1 := by
        rw [show (d : ℚ) = (2 * (p : ℚ) + 1) ^ 2 + 4 by exact_mod_cast hd_eq]; ring
      have hdisc := discr_eq_of_squarefree_of_mod_four_eq_one hmin hgen hsf hd4
      rcases (by by_contra! h; exact absurd (h17 hd4) (by rw [hd_eq]; push_cast; nlinarith
          [(by omega : (2 : ℤ) ≤ p)]) : p = 0 ∨ p = 1) with rfl | rfl
      · exact hcase 17 12 (13 / 8) 2 _ _ _ (by omega) hv_coe (Or.inr hv_np) (by
          rw [hd_eq]; norm_num
          linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (2 : ℝ) ^ 2 < 5)]) (by
          rw [hd_eq]; norm_num; linarith [(Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩ :
            Real.sqrt 5 ≤ 9 / 4)]) ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)) (by norm_num)
          (by norm_num) (by dsimp [Δ]; rw [hdisc, hd_eq]; norm_num)
      · exact hcase 3 2 4 8 _ _ _ (by omega) hv_coe (Or.inr hv_np) (by
          rw [hd_eq]; norm_num; linarith [Real.sqrt_nonneg 13]) (by
          rw [hd_eq]; norm_num; linarith [(Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩ :
            Real.sqrt 13 ≤ 5)]) hs2 (by norm_num) (by norm_num) (by
          dsimp [Δ]; rw [hdisc, hd_eq]; norm_num)
    · have hd4 : d % 4 = 1 := by
        have : d = 4 * ((p : ℤ) ^ 2 + p - 1) + 1 := by rw [hd_eq]; push_cast; ring
        omega
      exact absurd (h17 hd4) (by rw [hd_eq]; push_cast; nlinarith [(by omega : (2 : ℤ) ≤ p)])

end DegreeTwoLiteral

section HigherDegreeCoveringAndVolume

private noncomputable def realPlaceEquiv (K : Type*) [Field K] [IsTotallyReal K] :
    (K →+* ℝ) ≃ InfinitePlace K where
  toFun σ := InfinitePlace.mk (Complex.ofRealHom.comp σ)
  invFun w := embedding_of_isReal (IsTotallyReal.isReal w)
  left_inv σ := by ext x; apply Complex.ofReal_injective; rw [embedding_of_isReal_apply,
    embedding_mk_eq_of_isReal (ComplexEmbedding.isReal_iff.mpr (by ext; simp))]; rfl
  right_inv w := by dsimp only; rw [show Complex.ofRealHom.comp (embedding_of_isReal
    (IsTotallyReal.isReal w)) = w.embedding from RingHom.ext fun x ↦ embedding_of_isReal_apply
      (IsTotallyReal.isReal w) x, mk_embedding]

private theorem exists_real_ringHom_approx {K : Type*} [Field K] [NumberField K]
    [IsTotallyReal K] (f : (K →+* ℝ) → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : K, ∀ σ : K →+* ℝ, |σ a - f σ| < δ := by
  classical
  let n := finrank ℚ K
  let bℤ : Basis (Fin n) ℤ (𝓞 K) := (RingOfIntegers.basis K).reindex (Fintype.equivOfCardEq
    (by rw [← finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, Fintype.card_fin]))
  let eσ : Fin n ≃ (K →+* ℝ) :=
    (Fintype.equivOfCardEq (card_ringHom_real.trans (Fintype.card_fin n).symm)).symm
  let E : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ eσ i ((bℤ j : 𝓞 K) : K)
  have hE_det_ne : E.det ≠ 0 := fun h0 ↦ by
    have hEtE : Eᵀ * E = ((Algebra.traceMatrix ℚ fun j ↦ algebraMap (𝓞 K) K (bℤ j)).map
        (algebraMap ℚ ℝ)) := by
      ext j k; simp only [Matrix.mul_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
        Algebra.traceForm_apply, E, Matrix.transpose_apply, Matrix.of_apply, eq_ratCast]
      rw [show ∑ i : Fin n, eσ i ((bℤ j : 𝓞 K) : K) * eσ i ((bℤ k : 𝓞 K) : K) =
          ∑ σ : K →+* ℝ, σ (((bℤ j : 𝓞 K) : K) * ((bℤ k : 𝓞 K) : K)) by
            rw [← eσ.sum_comp]; exact Finset.sum_congr rfl fun i _ ↦ (map_mul (eσ i) _ _).symm,
        ← unaryTrace_one_right, unaryTrace_eq_sum_real]; simp
    have hsq : E.det ^ 2 = discr K := by
      rw [sq]; nth_rw 1 [← Matrix.det_transpose E]; rw [← Matrix.det_mul, hEtE,
        ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← Algebra.discr_def,
        discr_eq_of_integralBasis bℤ]; simp
    rw [h0, zero_pow two_ne_zero] at hsq; exact (Int.cast_ne_zero.mpr (discr_ne_zero K)) hsq.symm
  let w := E⁻¹ *ᵥ (fun i ↦ f (eσ i))
  have hEw : E *ᵥ w = fun i ↦ f (eσ i) := by dsimp only [w]; rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv E (isUnit_iff_ne_zero.mpr hE_det_ne), Matrix.one_mulVec]
  let Mb := 1 + ∑ j : Fin n, ∑ i : Fin n, |E i j|
  have hq_ex (j : Fin n) : ∃ q : ℚ, |(q : ℝ) - w j| < δ / (2 * Mb) := by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show w j - δ / (2 * Mb) < w j + δ / (2 * Mb) by
      linarith [div_pos hδ (by positivity : 0 < 2 * Mb)])
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq_bd using hq_ex
  refine ⟨∑ j : Fin n, ((q j : ℚ) : K) * ((bℤ j : 𝓞 K) : K), fun σ ↦ ?_⟩
  let i := eσ.symm σ; have hi : eσ i = σ := eσ.apply_symm_apply σ
  rw [show σ (∑ j : Fin n, ((q j : ℚ) : K) * ((bℤ j : 𝓞 K) : K)) = ∑ j : Fin n, (q j : ℝ) * E i j
      from by rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [E, hi, map_mul],
    show f σ = ∑ j : Fin n, w j * E i j from by
      simpa [hi, Matrix.mulVec, dotProduct, mul_comm] using (congrFun hEw i).symm,
    ← Finset.sum_sub_distrib]
  have hsum_le : |∑ j : Fin n, ((q j : ℝ) * E i j - w j * E i j)| ≤
      (δ / (2 * Mb)) * ∑ j : Fin n, |E i j| := (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun j _ ↦ by
      rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (hq_bd j).le (abs_nonneg _)).trans_eq
      (Finset.mul_sum _ _ _).symm
  have hE_le : ∑ j : Fin n, |E i j| ≤ Mb := by
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ Finset.single_le_sum
      (f := fun i' ↦ |E i' j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    dsimp only [Mb]; linarith
  have hhalf : (δ / (2 * Mb)) * Mb = δ / 2 := by field_simp [(by positivity : (0 : ℝ) < Mb).ne']
  linarith [mul_le_mul_of_nonneg_left hE_le (by positivity : 0 ≤ δ / (2 * Mb))]

private noncomputable def expSumBall (K : Type*) [Field K] [NumberField K] (C : ℝ) :
    Set (euclideanLogSpace K) := {y | ∑ w : InfinitePlace K, Real.exp (2 * y.val w) ≤ C}

private theorem expSumBall_le_half_log (K : Type*) [Field K] [NumberField K] (M : ℝ)
    {y : euclideanLogSpace K} (hy : y ∈ expSumBall K M) (w : InfinitePlace K) :
    y.val w ≤ (1 / 2 : ℝ) * Real.log M := by
  have hexp := (Finset.single_le_sum (f := fun v : InfinitePlace K ↦ Real.exp (2 * y.val v))
    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ w)).trans hy
  linarith [Real.log_le_log (Real.exp_pos _) hexp, Real.log_exp (2 * y.val w)]

private theorem card_infinitePlace_eq {K : Type*} [Field K] [NumberField K] [IsTotallyReal K] :
    Fintype.card (InfinitePlace K) = finrank ℚ K := by
  have h2 := rank_add_nrComplexPlaces_add_one K
  rw [IsTotallyReal.nrComplexPlaces_eq_zero, add_zero] at h2
  have := Fintype.card_pos (α := InfinitePlace K)
  change Fintype.card (InfinitePlace K) - 1 + 1 = _ at h2; omega

private theorem expSumBall_covering {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
    (hur : IsUnitReducible K) {M : ℝ} (hM_pos : 0 < M)
    (hM_eq : M = (4 / Real.pi) * |(discr K : ℝ)| ^ ((1 : ℝ) / finrank ℚ K) *
      (Real.Gamma ((finrank ℚ K : ℝ) / 2 + 1)) ^ ((2 : ℝ) / finrank ℚ K))
    (y : euclideanLogSpace K) :
    ∃ l : euclideanUnitLattice K, y ∈ (l : euclideanLogSpace K) +ᵥ expSumBall K M := by
  classical
  let n := finrank ℚ K; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr finrank_pos
  have hsum0 (z : euclideanLogSpace K) : ∑ w : InfinitePlace K, z.val w = 0 := by
    simpa only [TauCeti.euclideanLogSpaceEquiv_apply] using (TauCeti.mem_singleParityCheckCode ℝ
      (InfinitePlace K)).mp (euclideanLogSpaceEquiv K z).2
  have happrox : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ l : euclideanUnitLattice K,
      y + (l : euclideanLogSpace K) ∈ expSumBall K (M + ε) := fun ε hε _ ↦ by
    let ρ := min (1 / 2 : ℝ) (ε / (4 * M + 2))
    have hρ_pos : 0 < ρ := lt_min (by norm_num) (by positivity)
    let f : (K →+* ℝ) → ℝ := fun σ ↦ Real.exp (2 * y.val (realPlaceEquiv K σ))
    obtain ⟨σ₀⟩ := IsTotallyReal.nonempty_ringHom_real (K := K)
    obtain ⟨a, ha_approx⟩ := exists_real_ringHom_approx f
      (mul_pos hρ_pos ((Finset.lt_inf'_iff ⟨σ₀, Finset.mem_univ _⟩).mpr fun _ _ ↦ Real.exp_pos _))
    have ha_bd (σ : K →+* ℝ) : (1 - ρ) * f σ < σ a ∧ σ a < (1 + ρ) * f σ := by
      have h3 := abs_lt.mp ((ha_approx σ).trans_le
        (mul_le_mul_of_nonneg_left (Finset.inf'_le f (Finset.mem_univ σ)) hρ_pos.le))
      exact ⟨by linarith, by linarith⟩
    have ha_tp : IsTotallyPositive a := isTotallyPositive_iff_forall_ringHom_real.mpr fun σ ↦
      lt_trans (mul_pos (by linarith [min_le_left (1 / 2 : ℝ) (ε / (4 * M + 2))])
        (Real.exp_pos _)) (ha_bd σ).1
    obtain ⟨u, hu_red⟩ := exists_unit_mul_sq_isReducedUnary ha_tp
    let b := a * ((u : 𝓞 K) : K) ^ 2
    have hb_tp : IsTotallyPositive b := ((isReducedUnary_iff b).mp hu_red).1
    obtain ⟨x, hx0, htr_x⟩ := exists_nonzero_unaryTrace_le_minkowski hb_tp
    have htr_le : ((Algebra.trace ℚ K b : ℚ) : ℝ) ≤
        M * ((Algebra.norm ℚ b : ℚ) : ℝ) ^ ((1 : ℝ) / n) := by
      have hle := Rat.cast_le (K := ℝ).mpr (unaryMin_le hb_tp hx0)
      rw [(isUnitReducible_iff_isReducedUnary.mp hur) b ((mem_reductionDomain_iff b).mpr hu_red)]
        at hle; exact hle.trans (htr_x.trans_eq (by rw [hM_eq]; ring))
    have hnorm_u : Algebra.norm ℚ (((u : 𝓞 K) : K) ^ 2) = 1 := by
      have hsq : ((Algebra.norm ℚ ((u : 𝓞 K) : K) : ℚ) : ℝ) ^ 2 = 1 := by
        rw [← Algebra.coe_norm_int]
        rcases Int.isUnit_iff.mp ((Units.isUnit u).map (Algebra.norm ℤ)) with h | h <;> simp [h]
      rw [map_pow]; exact Rat.cast_injective (α := ℝ) (by simpa using hsq)
    have hnorm_rpow : ((Algebra.norm ℚ b : ℚ) : ℝ) ^ ((1 : ℝ) / n) ≤ 1 + ρ := by
      have hpf : ∏ σ : K →+* ℝ, f σ = 1 := by
        dsimp only [f]; rw [← Real.exp_sum, (realPlaceEquiv K).sum_comp (fun w ↦ 2 * y.val w),
          ← Finset.mul_sum, hsum0 y, mul_zero, Real.exp_zero]
      have hna : ((Algebra.norm ℚ a : ℚ) : ℝ) ≤ (1 + ρ) ^ n := by
        rw [prod_ringHom_real_eq_norm]
        exact (Finset.prod_le_prod₀ (fun σ _ ↦ (ha_tp.pos_of_ringHom_real σ).le)
          fun σ _ ↦ (ha_bd σ).2.le).trans_eq (by rw [Finset.prod_mul_distrib, hpf, mul_one,
            Finset.prod_const, Finset.card_univ, card_ringHom_real])
      rw [show ((Algebra.norm ℚ b : ℚ) : ℝ) = ((Algebra.norm ℚ a : ℚ) : ℝ) by
        dsimp only [b]; rw [map_mul, hnorm_u, mul_one]]
      have h1 := Real.rpow_le_rpow
        (prod_ringHom_real_eq_norm a ▸ Finset.prod_pos (fun σ _ ↦ ha_tp.pos_of_ringHom_real σ)).le
        hna (one_div_pos.mpr hn_pos).le
      rwa [← Real.rpow_natCast (1 + ρ) n, ← Real.rpow_mul (by linarith),
        mul_one_div_cancel hn_pos.ne', Real.rpow_one] at h1
    let l_vec := (euclideanLogSpaceEquiv K).symm (unitLogEmbedding K (Additive.ofMul u))
    let l : euclideanUnitLattice K := ⟨l_vec, (mem_euclideanUnitLattice_iff K l_vec).mpr
      ((mem_fullUnitLattice K _).mpr ⟨Additive.ofMul u,
        (euclideanLogSpaceEquiv K).apply_symm_apply _ |>.symm⟩)⟩
    have hlv (σ : K →+* ℝ) : Real.exp (2 * l_vec.val (realPlaceEquiv K σ)) = (σ (u : K)) ^ 2 := by
      have hl : l_vec.val (realPlaceEquiv K σ) = Real.log |σ (u : K)| := by
        have heq :=
          (euclideanLogSpaceEquiv K).apply_symm_apply (unitLogEmbedding K (Additive.ofMul u))
        rw [← TauCeti.euclideanLogSpaceEquiv_apply, heq, TauCeti.unitLogEmbedding_apply,
          IsTotallyReal.mult_eq (realPlaceEquiv K σ), Nat.cast_one, one_mul]
        change Real.log ((realPlaceEquiv K σ) ((u : 𝓞 K) : K)) = _
        simp [realPlaceEquiv, InfinitePlace.apply, Complex.norm_real]
      rw [hl, two_mul, Real.exp_add, Real.exp_log (abs_pos.mpr ((map_ne_zero σ).mpr
        (RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero u)))), ← sq, sq_abs]
    have htr_ge : (1 - ρ) * ∑ w : InfinitePlace K, Real.exp (2 * (y + l_vec).val w) ≤
        ((Algebra.trace ℚ K b : ℚ) : ℝ) := by
      have h1 : ((Algebra.trace ℚ K b : ℚ) : ℝ) = ∑ σ : K →+* ℝ, σ a * (σ (u : K)) ^ 2 := by
        have h := unaryTrace_eq_sum_real b 1; simp only [unaryTrace_one_right] at h
        rw [h]; exact Finset.sum_congr rfl fun σ _ ↦ by simp [b, map_mul, map_pow]
      have h2 : ∑ w : InfinitePlace K, Real.exp (2 * (y + l_vec).val w) =
          ∑ σ : K →+* ℝ, f σ * (σ (u : K)) ^ 2 := by
        rw [← (realPlaceEquiv K).sum_comp]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
        change Real.exp (2 * (y.val _ + l_vec.val _)) = _; rw [mul_add, Real.exp_add, hlv σ]
      rw [h1, h2, Finset.mul_sum]; exact Finset.sum_le_sum fun σ _ ↦ by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (ha_bd σ).1.le (sq_nonneg _)
    have hnum := htr_ge.trans (htr_le.trans (mul_le_mul_of_nonneg_left hnorm_rpow hM_pos.le))
    have hprod : ρ * (2 * M + ε) ≤ ε :=
      (mul_le_mul_of_nonneg_left (by linarith : 2 * M + ε ≤ 4 * M + 2) hρ_pos.le).trans
        ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
          (div_mul_cancel₀ ε (by positivity)))
    exact ⟨l, le_of_mul_le_mul_left (hnum.trans (by linarith))
      (by linarith [min_le_left (1 / 2 : ℝ) (ε / (4 * M + 2))])⟩
  let L := euclideanUnitLattice K; let E := euclideanLogSpace K
  let S : Set L := {l | y + (l : E) ∈ expSumBall K (M + 1)}
  have hS_fin : S.Finite := by
    let L1 := (1 / 2 : ℝ) * Real.log (M + 1); let R := Real.sqrt n * ((n : ℝ) * L1)
    have hL1_pos : 0 < L1 := mul_pos (by norm_num) (Real.log_pos (by linarith))
    have hsub : S ⊆ ((↑) : L → E) ⁻¹' Metric.closedBall (-y) R := fun l hl ↦ by
      let z : E := y + (l : E)
      have hz_ub (w : InfinitePlace K) : z.val w ≤ L1 := expSumBall_le_half_log K (M + 1) hl w
      have hz_abs (w : InfinitePlace K) : |z.val w| ≤ (n : ℝ) * L1 := by
        have hrest := Finset.sum_le_sum fun v (_ : v ∈ ({w}ᶜ : Finset _)) ↦ hz_ub v
        rw [Finset.sum_const, Finset.card_compl, Finset.card_singleton, card_infinitePlace_eq,
          nsmul_eq_mul, Nat.cast_sub finrank_pos, Nat.cast_one] at hrest
        have hz0 := hsum0 z
        rw [← Finset.sum_compl_add_sum {w} z.val, Finset.sum_singleton, add_comm] at hz0
        exact abs_le.mpr ⟨by linarith [show 0 ≤ (1 : ℝ) * L1 by linarith], (hz_ub w).trans
          (le_mul_of_one_le_left hL1_pos.le (by exact_mod_cast finrank_pos (R := ℚ) (M := K)))⟩
      have hz_norm : ‖z‖ ≤ R := by
        change ‖(z : EuclideanSpace ℝ (InfinitePlace K))‖ ≤ R; rw [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        calc ∑ w : InfinitePlace K, ‖z.val w‖ ^ 2
            ≤ ∑ _ : InfinitePlace K, ((n : ℝ) * L1) ^ 2 := Finset.sum_le_sum fun w _ ↦ by
              rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hz_abs w) 2
          _ = R ^ 2 := by rw [Finset.sum_const, Finset.card_univ, card_infinitePlace_eq,
              nsmul_eq_mul, show R ^ 2 = Real.sqrt (n : ℝ) ^ 2 * ((n : ℝ) * L1) ^ 2 by
                dsimp only [R]; ring, Real.sq_sqrt (Nat.cast_nonneg n)]
      simpa [Metric.mem_closedBall, dist_eq_norm, z, sub_neg_eq_add, add_comm] using hz_norm
    have hclosed : IsClosed (L : Set E) := by
      rw [← Submodule.coe_toAddSubgroup]; refine AddSubgroup.isClosed_of_isDiscrete _ ?_
      rw [Submodule.coe_toAddSubgroup]
      exact SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance
    exact (tendsto_cofinite_cocompact_iff.mp (hclosed.tendsto_coe_cofinite_of_isDiscrete
      (SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance)) _
      (isCompact_closedBall (-y) R)).subset hsub
  obtain ⟨l₁, hl₁⟩ := happrox 1 zero_lt_one le_rfl
  let g : L → ℝ := fun l ↦ ∑ w : InfinitePlace K, Real.exp (2 * (y + (l : E)).val w)
  obtain ⟨l₀, _, hl₀_min⟩ :=
    Finset.exists_min_image hS_fin.toFinset g ⟨l₁, (Set.Finite.mem_toFinset hS_fin).mpr hl₁⟩
  have hl₀_le : g l₀ ≤ M := by
    by_contra! hgt; obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
    have h1k : 1 / ((k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    obtain ⟨lk, hlk⟩ := happrox (1 / ((k : ℝ) + 1)) (by positivity) h1k
    have hglk : g lk ≤ M + 1 / ((k : ℝ) + 1) := hlk
    linarith [hl₀_min lk ((Set.Finite.mem_toFinset hS_fin).mpr (hglk.trans (by linarith)))]
  exact ⟨-l₀, ⟨y + l₀, hl₀_le, by simp [vadd_eq_add]⟩⟩

private theorem regulator_le_volume_expSumBall {K : Type*} [Field K] [NumberField K]
    [IsTotallyReal K] [DecidableEq (InfinitePlace K)] (hur : IsUnitReducible K) {M : ℝ}
    (hM_pos : 0 < M)
    (hM_eq : M = (4 / Real.pi) * |(discr K : ℝ)| ^ ((1 : ℝ) / finrank ℚ K) *
      (Real.Gamma ((finrank ℚ K : ℝ) / 2 + 1)) ^ ((2 : ℝ) / finrank ℚ K)) :
    ENNReal.ofReal (regulator K) ≤
      volume ((euclideanLogCoordinates K).symm ⁻¹' expSumBall K M) := by
  let n := finrank ℚ K; let L := euclideanUnitLattice K; let E := euclideanLogSpace K
  have hvol_le : volume (ZLattice.voronoiCell L) ≤ volume (expSumBall K M) := by
    have : VAddInvariantMeasure (↥L) (↥E) volume :=
      ⟨fun c s _ ↦ measure_preimage_add volume (c : E) s⟩
    calc volume (ZLattice.voronoiCell L)
        ≤ volume (⋃ l : L, ZLattice.voronoiCell L ∩ ((l : E) +ᵥ expSumBall K M)) :=
            measure_mono fun y hy ↦ let ⟨l, hl⟩ := expSumBall_covering hur hM_pos hM_eq y
              Set.mem_iUnion.mpr ⟨l, hy, hl⟩
      _ ≤ ∑' l : L, volume (ZLattice.voronoiCell L ∩ ((l : E) +ᵥ expSumBall K M)) :=
            measure_iUnion_le _
      _ = ∑' l : L, volume (expSumBall K M ∩ (((-l : L) : E) +ᵥ ZLattice.voronoiCell L)) :=
            tsum_congr fun l ↦ by
              rw [(measure_preimage_add (volume : Measure E) (l : E) _).symm]; congr 1; ext z
              simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_vadd_set, vadd_eq_add]
              exact ⟨fun ⟨hV, u, hB, hw⟩ ↦ ⟨(by simpa using hw.symm : z = u) ▸ hB, (l : E) + z,
                  hV, by simp⟩,
                fun ⟨hB, w, hV, hw⟩ ↦ ⟨(by rw [← hw]; simp : (l : E) + z = w) ▸ hV, z, hB, rfl⟩⟩
      _ = volume (expSumBall K M) := ((Equiv.neg L).tsum_eq (fun l ↦ volume (expSumBall K M ∩
            ((l : E) +ᵥ ZLattice.voronoiCell L)))).trans
          ((ZLattice.isAddFundamentalDomain_voronoiCell L volume).measure_eq_tsum'
            (expSumBall K M)).symm
  have h2 := rank_add_nrComplexPlaces_add_one K
  rw [IsTotallyReal.nrComplexPlaces_eq_zero, add_zero] at h2
  have hcovol : volume (ZLattice.voronoiCell L) = ENNReal.ofReal (Real.sqrt n * regulator K) := by
    rw [← ENNReal.ofReal_toReal (ZLattice.isCompact_voronoiCell L).measure_lt_top.ne,
      ← measureReal_def, ZLattice.volume_voronoiCell_eq_covolume L, covolume_euclideanUnitLattice,
      show (NumberField.Units.rank K : ℝ) + 1 = (n : ℝ) by exact_mod_cast h2]
  let Phi := (euclideanLogCoordinates K).symm
  have hvol_B : volume (expSumBall K M) =
      ENNReal.ofReal (Real.sqrt n) * volume (Phi ⁻¹' expSumBall K M) := by
    have hexp_meas : MeasurableSet (expSumBall K M) := (isClosed_le (by fun_prop :
      Continuous fun y : E ↦ ∑ w : InfinitePlace K, Real.exp (2 * y.val w))
      continuous_const).measurableSet
    let b := (Pi.basisFun ℝ {w : InfinitePlace K // w ≠ dirichletUnitTheorem.w₀}).map
      Phi.toLinearEquiv
    have hdet : (Matrix.gram ℝ b).det = n := by
      have hg : Matrix.gram ℝ b = 1 + Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
        ext i j; rw [Matrix.gram_apply, Submodule.coe_inner, PiLp.inner_apply,
          Fintype.sum_eq_add_sum_subtype_ne _ dirichletUnitTheorem.w₀]
        have hbv (k) (w : InfinitePlace K) : (b k : EuclideanSpace ℝ (InfinitePlace K)).ofLp w =
            logSpaceExtend K (Pi.single k 1) w := by
          change (Phi (Pi.basisFun ℝ _ k)).val w = _; simp [Phi, Pi.basisFun_apply]
        simp only [RCLike.inner_apply, conj_trivial, Matrix.add_apply, Matrix.one_apply,
          Matrix.of_apply, eq_comm, add_comm, hbv, logSpaceExtend_apply_w₀,
          logSpaceExtend_apply_val, Pi.single_apply, neg_mul, mul_one, mul_ite, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]; ring
      let ι := {w : InfinitePlace K // w ≠ dirichletUnitTheorem.w₀}
      have hdet1 := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Unit)
        (fun _ : ι ↦ (1 : ℝ)) (fun _ ↦ 1)
      rw [show (Matrix.replicateCol Unit fun _ : ι ↦ (1 : ℝ)) *
          Matrix.replicateRow Unit (fun _ : ι ↦ (1 : ℝ)) = Matrix.of (fun _ _ ↦ (1 : ℝ)) by
            ext i j; simp [Matrix.mul_apply]] at hdet1
      rw [hg, hdet1]; simp only [dotProduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one]
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq (dirichletUnitTheorem.w₀ (K := K)),
        card_infinitePlace_eq]; exact_mod_cast (by omega : 1 + (n - 1) = n)
    have hmap : Measure.map Phi volume = b.addHaar := by
      rw [← Basis.addHaar_basisFun, Basis.map_addHaar]
    rw [Basis.volume_eq_smul_addHaar b, hdet, _root_.smul_apply, smul_eq_mul, ← hmap,
      Measure.map_apply Phi.continuous.measurable hexp_meas]
  rw [hcovol, hvol_B, ENNReal.ofReal_mul (Real.sqrt_nonneg n)] at hvol_le
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr finrank_pos))).ne' ENNReal.ofReal_ne_top).mp hvol_le

end HigherDegreeCoveringAndVolume

section SimplexVolumeBounds

private theorem volume_le_of_sub_div_mem {ι : Type*} [Fintype ι] {m : ℕ} (e : Fin m ≃ ι)
    (S : Set (ι → ℝ)) {A : Set (Fin m → ℝ)} {L B : ℝ} (hB : 0 < B)
    (hsub : ∀ y ∈ S, (fun i ↦ (L - y (e i)) / B) ∈ A) :
    volume S ≤ ENNReal.ofReal (B ^ m) * volume A := by
  let π := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e
  let T₁ : (Fin m → ℝ) → (Fin m → ℝ) := fun x ↦ (fun _ ↦ L) + x
  let T₂ : (Fin m → ℝ) → (Fin m → ℝ) := fun x ↦ (-B) • x
  have hT₂ : volume (T₂ ⁻¹' (T₁ ⁻¹' (π ⁻¹' S))) = ENNReal.ofReal ((B ^ m)⁻¹) * volume S := by
    rw [Measure.addHaar_preimage_smul volume (neg_ne_zero.mpr hB.ne'), finrank_fin_fun ℝ,
      abs_inv, abs_pow, abs_neg, abs_of_pos hB, measure_preimage_add volume (fun _ ↦ L) (π ⁻¹' S),
      (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e).measure_preimage_equiv S]
  have hle := hT₂ ▸ measure_mono (μ := volume) (show T₂ ⁻¹' (T₁ ⁻¹' (π ⁻¹' S)) ⊆ A from
    fun u hu ↦ by
      convert hsub (π (T₁ (T₂ u))) hu using 1; ext i
      rw [show π (T₁ (T₂ u)) (e i) = L - B * u i by
        simp [π, T₁, T₂, MeasurableEquiv.coe_piCongrLeft, sub_eq_add_neg]]
      field_simp [hB.ne']; ring)
  calc volume S = ENNReal.ofReal (B ^ m) * (ENNReal.ofReal ((B ^ m)⁻¹) * volume S) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hB.le m),
            mul_inv_cancel₀ (pow_pos hB m).ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (B ^ m) * volume A := mul_le_mul_of_nonneg_left hle (by positivity)

private theorem volume_simplex_set {m : ℕ} (t : ℝ) :
    volume (Set.Icc (0 : Fin m → ℝ) 1 ∩ {x | ∑ j, x j ≤ t}) =
      ENNReal.ofReal (simplexVolume m t) := by
  rw [simplexVolume_def, measureReal_def, ENNReal.ofReal_toReal (lt_of_le_of_lt
    (measure_mono Set.inter_subset_left) isCompact_Icc.measure_lt_top).ne]

private theorem logSpaceExtend_w₀_neg_sum {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (e : Fin m ≃ {w : InfinitePlace K // w ≠ dirichletUnitTheorem.w₀})
    (x : {w : InfinitePlace K // w ≠ dirichletUnitTheorem.w₀} → ℝ) :
    ((euclideanLogCoordinates K).symm x).val dirichletUnitTheorem.w₀ = -∑ i : Fin m, x (e i) := by
  simp only [TauCeti.euclideanLogCoordinates_symm_apply, logSpaceExtend_apply_w₀]
  congr 1; convert (Fintype.sum_equiv e (fun i ↦ x (e i)) x fun _ ↦ rfl).symm

private theorem volume_preimage_expSumBall_le_simplex {K : Type*} [Field K] [NumberField K]
    [IsTotallyReal K] [DecidableEq (InfinitePlace K)] (hn : 3 ≤ finrank ℚ K) {M L : ℝ}
    (hL_pos : 0 < L) (hL_ub : ∀ y ∈ expSumBall K M, ∀ w : InfinitePlace K, y.val w ≤ L) :
    volume ((euclideanLogCoordinates K).symm ⁻¹' expSumBall K M) ≤ ENNReal.ofReal
      (((finrank ℚ K : ℝ) * L) ^ (finrank ℚ K - 1) / ((finrank ℚ K - 1).factorial : ℝ)) := by
  let n := finrank ℚ K; let m := n - 1
  let e := (Fintype.equivFinOfCardEq (show Fintype.card
    {w : InfinitePlace K // w ≠ dirichletUnitTheorem.w₀} = n - 1 by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, card_infinitePlace_eq])).symm
  have hnL_pos : 0 < (n : ℝ) * L := mul_pos (Nat.cast_pos.mpr (by omega)) hL_pos
  have hle := volume_le_of_sub_div_mem e ((euclideanLogCoordinates K).symm ⁻¹' expSumBall K M)
    hnL_pos (A := Set.Icc (0 : Fin m → ℝ) 1 ∩ {x | ∑ j, x j ≤ 1}) fun x hx ↦ by
      have hu_nn (i : Fin m) : 0 ≤ (L - x (e i)) / ((n : ℝ) * L) := div_nonneg (sub_nonneg.mpr (by
        simpa [TauCeti.euclideanLogCoordinates_symm_apply, logSpaceExtend_apply_val] using
          hL_ub _ hx (e i).1)) hnL_pos.le
      have hu_sum : ∑ i : Fin m, (L - x (e i)) / ((n : ℝ) * L) ≤ 1 := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, show (m : ℝ) = (n : ℝ) - 1 by exact_mod_cast Nat.cast_sub (by omega),
          div_le_one hnL_pos]
        have hy0 := hL_ub _ hx dirichletUnitTheorem.w₀
        rw [logSpaceExtend_w₀_neg_sum e x] at hy0; linarith
      exact ⟨⟨hu_nn, fun i ↦ (Finset.single_le_sum (fun j _ ↦ hu_nn j) (Finset.mem_univ i)).trans
        hu_sum⟩, hu_sum⟩
  have hsimp : simplexVolume m 1 = 1 / (m.factorial : ℝ) := by
    rw [simplexVolume_eq_cdf_irwinHallMeasure, cdf_irwinHallMeasure_eq (by omega),
      Finset.sum_eq_single 0] <;> [simp; intro k _ hk0; intro h0]
    · rw [max_eq_right (sub_nonpos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hk0 : (1 : ℝ) ≤ k)),
        zero_pow (by omega : m ≠ 0), mul_zero]
    · exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h0
  rwa [volume_simplex_set, hsimp, ← ENNReal.ofReal_mul (pow_nonneg hnL_pos.le m), mul_one_div]
    at hle

private theorem volume_preimage_expSumBall_two_le {K : Type*} [Field K] [NumberField K]
    [IsTotallyReal K] [DecidableEq (InfinitePlace K)] (hdeg : finrank ℚ K = 3)
    {M rL rA : ℝ} (hr1 : 0 ≤ 2 * rL - rA) (hr2 : rL ≤ 2 * rA) (hr_pos : 0 < rL + rA)
    (h_ub : ∀ y ∈ expSumBall K M, ∀ w : InfinitePlace K, y.val w < rL ∧ -y.val w < rA) :
    volume ((euclideanLogCoordinates K).symm ⁻¹' expSumBall K M) ≤
      ENNReal.ofReal (-(3 / 2 : ℝ) * rL ^ 2 + 6 * rL * rA - (3 / 2 : ℝ) * rA ^ 2) := by
  let e : Fin 2 ≃ {w : InfinitePlace K // w ≠ dirichletUnitTheorem.w₀} :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, card_infinitePlace_eq, hdeg])).symm
  let B := rL + rA; let t₁ := (2 * rL - rA) / B; let t₂ := 3 * rL / B
  let S₁ : Set (Fin 2 → ℝ) := Set.Icc 0 1 ∩ {z | ∑ j, z j ≤ t₁}
  let S₂ : Set (Fin 2 → ℝ) := Set.Icc 0 1 ∩ {z | ∑ j, z j ≤ t₂}
  have hle := volume_le_of_sub_div_mem e ((euclideanLogCoordinates K).symm ⁻¹' expSumBall K M)
    hr_pos (A := S₂ \ S₁) fun x hx ↦ by
      have hu01 (i) : 0 ≤ (rL - x (e i)) / B ∧ (rL - x (e i)) / B ≤ 1 := by
        have hbi := h_ub _ hx (e i).1
        simp only [TauCeti.euclideanLogCoordinates_symm_apply, logSpaceExtend_apply_val] at hbi
        exact ⟨div_nonneg (by linarith) hr_pos.le, (div_le_one hr_pos).mpr (by linarith)⟩
      have hsum_eq : ∑ i, (rL - x (e i)) / (rL + rA) =
          (2 * rL + ((euclideanLogCoordinates K).symm x).val dirichletUnitTheorem.w₀) / B := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, Nat.cast_ofNat, logSpaceExtend_w₀_neg_sum e x]; ring
      have hw₀ := h_ub _ hx dirichletUnitTheorem.w₀
      refine ⟨⟨⟨fun i ↦ (hu01 i).1, fun i ↦ (hu01 i).2⟩, ?_⟩, fun h ↦ absurd h.2 ?_⟩
      · change ∑ j, (rL - x (e j)) / (rL + rA) ≤ t₂
        rw [hsum_eq]; exact div_le_div_of_nonneg_right (by linarith) hr_pos.le
      · change ¬ ∑ j, (rL - x (e j)) / (rL + rA) ≤ t₁
        rw [not_le, hsum_eq]; exact div_lt_div_of_pos_right (by linarith) hr_pos
  have hs1 : simplexVolume 2 t₁ = t₁ ^ 2 / 2 := by
    rw [simplexVolume_eq_cdf_irwinHallMeasure, cdf_irwinHallMeasure_eq (by norm_num)]
    have ht1_0 : 0 ≤ t₁ := div_nonneg hr1 hr_pos.le
    have ht1_1 : t₁ ≤ 1 := (div_le_one hr_pos).mpr (by linarith)
    simp [Finset.sum_range_succ, max_eq_left ht1_0, max_eq_right (sub_nonpos.mpr ht1_1),
      max_eq_right (by linarith : t₁ - 2 ≤ 0)]
  have hs2 : simplexVolume 2 t₂ = 1 - (2 - t₂) ^ 2 / 2 := by
    rw [simplexVolume_eq_cdf_irwinHallMeasure, cdf_irwinHallMeasure_eq (by norm_num)]
    have ht2_0 : 0 ≤ t₂ := div_nonneg (by linarith) hr_pos.le
    have ht2_1 : 1 ≤ t₂ := (one_le_div hr_pos).mpr (by linarith)
    have ht2_2 : t₂ ≤ 2 := (div_le_iff₀ hr_pos).mpr (by linarith)
    simp [Finset.sum_range_succ, max_eq_left ht2_0, max_eq_left (sub_nonneg.mpr ht2_1),
      max_eq_right (sub_nonpos.mpr ht2_2)]; ring
  have hS12 : S₁ ⊆ S₂ := fun z hz ↦
    ⟨hz.1, hz.2.trans (div_le_div_of_nonneg_right (by linarith) hr_pos.le)⟩
  rw [measure_sdiff hS12 (measurableSet_Icc.inter (measurableSet_le (Finset.measurable_sum _
      fun i _ ↦ measurable_pi_apply i) measurable_const)).nullMeasurableSet
      (lt_of_le_of_lt (measure_mono Set.inter_subset_left) isCompact_Icc.measure_lt_top).ne,
    volume_simplex_set, volume_simplex_set, ← ENNReal.ofReal_sub _ (simplexVolume_nonneg 2 t₁),
    ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le 2), hs1, hs2] at hle
  refine hle.trans_eq (congrArg ENNReal.ofReal ?_)
  dsimp [t₁, t₂, B]; field_simp [hr_pos.ne']; ring

end SimplexVolumeBounds

section HigherDegreeBounds

private def expLo5 (x : ℚ) : ℚ := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120
private def expHi5 (x : ℚ) : ℚ := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 100

private theorem expLo5_le_exp {x : ℚ} (hx : 0 ≤ x) : ((expLo5 x : ℚ) : ℝ) ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg (by exact_mod_cast hx : (0 : ℝ) ≤ x) 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num [expLo5] at h ⊢; linarith

private theorem exp_le_expHi5 {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ ((expHi5 x : ℚ) : ℝ) := by
  have h := Real.exp_bound' (by exact_mod_cast hx0 : (0 : ℝ) ≤ x) (by exact_mod_cast hx1)
    (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num [expHi5] at h ⊢; linarith

private theorem gamma_half_step (k : ℕ) : Real.Gamma (((k + 2 : ℕ) : ℝ) / 2 + 1) =
    ((k : ℝ) + 2) / 2 * Real.Gamma ((k : ℝ) / 2 + 1) := by
  rw [show ((k + 2 : ℕ) : ℝ) / 2 + 1 = ((k : ℝ) / 2 + 1) + 1 by push_cast; ring,
    Real.Gamma_add_one (by positivity)]; ring

private theorem gamma_three_halves_add_one :
    Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
  rw [show (3 : ℝ) / 2 + 1 = ((1 + 2 : ℕ) : ℝ) / 2 + 1 by norm_num, gamma_half_step 1,
    show ((1 : ℕ) : ℝ) / 2 + 1 = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring

private theorem gamma_five_halves_add_one :
    Real.Gamma (((5 : ℕ) : ℝ) / 2 + 1) = (15 / 8 : ℝ) * Real.sqrt Real.pi := by
  rw [show ((5 : ℕ) : ℝ) / 2 + 1 = ((3 + 2 : ℕ) : ℝ) / 2 + 1 by norm_num, gamma_half_step 3,
    show ((3 : ℕ) : ℝ) / 2 + 1 = (3 : ℝ) / 2 + 1 by norm_num, gamma_three_halves_add_one]; ring

private theorem M_div_n_pow_eq (n : ℕ) (hn : 0 < n) {Δ : ℝ} (hΔ : 0 < Δ) :
    let G := Real.Gamma ((n : ℝ) / 2 + 1)
    let M := (4 / Real.pi) * Δ ^ ((1 : ℝ) / n) * G ^ ((2 : ℝ) / n)
    (M / n) ^ n = (4 / Real.pi) ^ n * Δ * G ^ 2 / (n : ℝ) ^ n := by
  intro G M; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hG_pos : 0 < G := Real.Gamma_pos_of_pos (by positivity)
  rw [div_pow, mul_pow, mul_pow, ← Real.rpow_natCast (Δ ^ _) n, ← Real.rpow_mul hΔ.le,
    one_div_mul_cancel hn_pos.ne', Real.rpow_one, ← Real.rpow_natCast (G ^ _) n,
    ← Real.rpow_mul hG_pos.le, show (2 : ℝ) / n * n = 2 by field_simp [hn_pos.ne'], Real.rpow_two]

private theorem minkowski_bound_equiv {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
    (hn : 3 ≤ finrank ℚ K) (hbound : LiteralMinkowskiBound K) :
    let n := finrank ℚ K; let Δ := |(discr K : ℝ)|; let G := Real.Gamma ((n : ℝ) / 2 + 1)
    let M := (4 / Real.pi) * Δ ^ ((1 : ℝ) / n) * G ^ ((2 : ℝ) / n)
    0 < M ∧ (n : ℝ) ^ (2 * n) / (n.factorial : ℝ) ^ 2 ≤ Δ ∧ (M / n) ^ n ≤ 1 + (1 / 2 : ℝ) *
      Real.exp ((2 / Real.sqrt n) * (regulator K) ^ ((1 : ℝ) / ((n : ℝ) - 1))) := by
  intro n Δ G M; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hΔ_pos : 0 < Δ := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))
  have hG_pos : 0 < G := Real.Gamma_pos_of_pos (by positivity); have hdiscr := abs_discr_ge' K
  rw [IsTotallyReal.nrComplexPlaces_eq_zero, mul_zero, pow_zero, one_mul] at hdiscr
  refine ⟨by dsimp only [M]; positivity, by simpa [n, Δ] using hdiscr, ?_⟩
  have hΔ_le := (div_le_iff₀ (by positivity : 0 < 1 + (1 / 2 : ℝ) * Real.exp
    ((2 / Real.sqrt n) * (regulator K) ^ ((1 : ℝ) / ((n : ℝ) - 1))))).mp hbound
  have hMn_eq : (M / n) ^ n * (((n : ℝ) * Real.pi / 4) ^ n / G ^ 2) = Δ := by
    rw [M_div_n_pow_eq n (by omega) hΔ_pos]
    have h1 : (4 / Real.pi) ^ n * ((n : ℝ) * Real.pi / 4) ^ n = (n : ℝ) ^ n := by
      rw [← mul_pow]; congr 1; field_simp [Real.pi_pos.ne']
    rw [show ((4 / Real.pi) ^ n * Δ * G ^ 2 / (n : ℝ) ^ n) * (((n : ℝ) * Real.pi / 4) ^ n / G ^ 2)
        = Δ * ((4 / Real.pi) ^ n * ((n : ℝ) * Real.pi / 4) ^ n) / (n : ℝ) ^ n * (G ^ 2 / G ^ 2)
        by ring, h1, div_self (pow_pos hG_pos 2).ne', mul_one,
      mul_div_cancel_right₀ _ (pow_pos hn_pos n).ne']
  exact (mul_le_mul_iff_left₀ (by positivity : 0 < ((n : ℝ) * Real.pi / 4) ^ n / G ^ 2)).mp
    (hMn_eq.symm ▸ by linarith)

private theorem expSumBall_three_amgm {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
    (hdeg : finrank ℚ K = 3) {M : ℝ} {y : euclideanLogSpace K} (hy : y ∈ expSumBall K M)
    (w : InfinitePlace K) : Real.exp (2 * y.val w) + 2 * Real.exp (-y.val w) ≤ M := by
  classical
  have hsum_y : ∑ w : InfinitePlace K, y.val w = 0 := by
    simpa only [TauCeti.euclideanLogSpaceEquiv_apply] using (TauCeti.mem_singleParityCheckCode ℝ
      (InfinitePlace K)).mp (euclideanLogSpaceEquiv K y).2
  obtain ⟨w₁, w₂, hne, hset⟩ := Finset.card_eq_two.mp (show ({w}ᶜ : Finset (InfinitePlace K)).card
    = 2 by rw [Finset.card_compl, Finset.card_singleton, card_infinitePlace_eq, hdeg])
  rw [← Finset.sum_compl_add_sum {w} y.val, Finset.sum_singleton, hset, Finset.sum_pair hne,
    add_comm] at hsum_y
  have hy_le : Real.exp (2 * y.val w) + (Real.exp (2 * y.val w₁) + Real.exp (2 * y.val w₂)) ≤ M :=
    by rw [← Finset.sum_pair hne (f := fun v : InfinitePlace K ↦ Real.exp (2 * y.val v)), ← hset,
      add_comm, ← Finset.sum_singleton (f := fun v ↦ Real.exp (2 * y.val v)) w,
      Finset.sum_compl_add_sum]; exact hy
  have he (v : InfinitePlace K) : Real.exp (y.val v) ^ 2 = Real.exp (2 * y.val v) := by
    rw [sq, ← Real.exp_add, two_mul]
  have he12 : Real.exp (y.val w₁) * Real.exp (y.val w₂) = Real.exp (-y.val w) := by
    rw [← Real.exp_add, show y.val w₁ + y.val w₂ = -y.val w by linarith]
  linarith [sq_nonneg (Real.exp (y.val w₁) - Real.exp (y.val w₂)), he w₁, he w₂]

private def Check3DProp (m_lo m_hi rL rA rE : ℚ) : Prop :=
  0 ≤ m_lo ∧ 0 < rL ∧ rL ≤ 1 ∧ 0 ≤ rA ∧ rA ≤ 1 ∧ 0 < rE ∧ rE / 2 ≤ 1 ∧
  0 ≤ 2 * rL - rA ∧ rL ≤ 2 * rA ∧ m_hi < (expLo5 rL) ^ 2 + 2 / expHi5 rL ∧
  m_hi < 2 * expLo5 rA + 1 / (expHi5 rA) ^ 2 ∧
  0 ≤ -(3 / 2 : ℚ) * rL ^ 2 + 6 * rL * rA - (3 / 2 : ℚ) * rA ^ 2 ∧
  (4 / 3 : ℚ) * (-(3 / 2 : ℚ) * rL ^ 2 + 6 * rL * rA - (3 / 2 : ℚ) * rA ^ 2) < rE ^ 2 ∧
  1 + (1 / 2 : ℚ) * (expHi5 (rE / 2)) ^ 2 < (m_lo / 3) ^ 3

private theorem three_dim_interval_false {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
    [DecidableEq (InfinitePlace K)] (hdeg : finrank ℚ K = 3) {M : ℝ}
    (hreg_vol : ENNReal.ofReal (regulator K) ≤
      volume ((euclideanLogCoordinates K).symm ⁻¹' expSumBall K M))
    (hM_bound : (M / 3) ^ 3 ≤ 1 + (1 / 2 : ℝ) *
      Real.exp ((2 / Real.sqrt 3) * (regulator K) ^ ((1 : ℝ) / 2)))
    (m_lo m_hi rL rA rE : ℚ) (hm_lo : (m_lo : ℝ) ≤ M) (hm_hi : M ≤ m_hi)
    (hQ : Check3DProp m_lo m_hi rL rA rE) : False := by
  rcases hQ with ⟨_, hrL0, hrL1, hrA0, hrA1, hrE_pos, hrE_le, hr1, hr2, hcL, hcA, harea_nn,
    hE_sq, hfin⟩
  have hexpLo_nn {x : ℚ} (hx : 0 ≤ x) : (0 : ℝ) ≤ expLo5 x :=
    Rat.cast_nonneg.mpr (by dsimp [expLo5]; positivity)
  have hub : ∀ y ∈ expSumBall K M, ∀ w : InfinitePlace K,
      y.val w < (rL : ℝ) ∧ -y.val w < (rA : ℝ) := fun y hy w ↦ by
    have hamgm := (expSumBall_three_amgm hdeg hy w).trans hm_hi
    set u : ℝ := Real.exp (y.val w); have hu_pos : 0 < u := Real.exp_pos _
    have hu_sq : Real.exp (2 * y.val w) = u ^ 2 := by dsimp [u]; rw [← Real.exp_nat_mul]; simp
    have heq : u ^ 2 + 2 * u⁻¹ ≤ m_hi := by rwa [← hu_sq, ← Real.exp_neg]
    refine ⟨?_, ?_⟩
    · set a : ℝ := Real.exp rL; have ha1 : 1 ≤ a := Real.one_le_exp (by exact_mod_cast hrL0.le)
      have ha_bd : (m_hi : ℝ) < a ^ 2 + 2 * a⁻¹ := by
        have hq := Rat.cast_lt (K := ℝ).mpr hcL; push_cast at hq
        have h1 := pow_le_pow_left₀ (hexpLo_nn hrL0.le) (expLo5_le_exp hrL0.le) 2
        have h2 : 2 / (expHi5 rL : ℝ) ≤ 2 * a⁻¹ := div_eq_mul_inv (2 : ℝ) _ ▸
          mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) (exp_le_expHi5 hrL0.le hrL1))
            zero_le_two
        linarith
      rw [← Real.exp_lt_exp]; change u < a; by_contra! hle
      have hdiff : u * a * (u ^ 2 + 2 * u⁻¹ - (a ^ 2 + 2 * a⁻¹)) =
          (u - a) * (u * a * (u + a) - 2) := by
        field_simp [hu_pos.ne', (Real.exp_pos (rL : ℝ)).ne']; ring
      nlinarith [mul_pos hu_pos (Real.exp_pos (rL : ℝ)), mul_nonneg (by linarith : 0 ≤ u - a)
        (by nlinarith [show 1 ≤ u * a by nlinarith, show 2 ≤ u + a by linarith] :
          0 ≤ u * a * (u + a) - 2)]
    · set b : ℝ := Real.exp rA; set v : ℝ := u⁻¹; have hv_pos : 0 < v := inv_pos.mpr hu_pos
      have hb1 : 1 ≤ b := Real.one_le_exp (by exact_mod_cast hrA0)
      have hb_bd : (m_hi : ℝ) < 2 * b + (b ^ 2)⁻¹ := by
        have hlo := expLo5_le_exp hrA0; have hq := Rat.cast_lt (K := ℝ).mpr hcA; push_cast at hq
        have h1 : 1 / (expHi5 rA : ℝ) ^ 2 ≤ (b ^ 2)⁻¹ := one_div ((expHi5 rA : ℝ) ^ 2) ▸
          inv_anti₀ (pow_pos (Real.exp_pos _) 2) (pow_le_pow_left₀ (Real.exp_pos _).le
            (exp_le_expHi5 hrA0 hrA1) 2)
        linarith
      rw [← Real.exp_lt_exp, Real.exp_neg]; change v < b; by_contra! hle
      have heqv : 2 * v + (v ^ 2)⁻¹ ≤ m_hi := by rwa [show (v ^ 2)⁻¹ = u ^ 2 by simp [v], add_comm]
      have hdiff : v ^ 2 * b ^ 2 * (2 * v + (v ^ 2)⁻¹ - (2 * b + (b ^ 2)⁻¹)) =
          (v - b) * (2 * v ^ 2 * b ^ 2 - (v + b)) := by
        field_simp [hv_pos.ne', (Real.exp_pos (rA : ℝ)).ne']; ring
      have hvb : v + b ≤ 2 * v * b := by nlinarith [show 1 ≤ v by linarith]
      nlinarith [mul_pos (pow_pos hv_pos 2) (pow_pos (Real.exp_pos (rA : ℝ)) 2),
        mul_nonneg (by linarith : 0 ≤ v - b)
          (by nlinarith [show 1 ≤ v * b by nlinarith] : 0 ≤ 2 * v ^ 2 * b ^ 2 - (v + b))]
  have hreg_le : regulator K ≤
      ((-(3 / 2 : ℚ) * rL ^ 2 + 6 * rL * rA - (3 / 2 : ℚ) * rA ^ 2 : ℚ) : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr harea_nn)).mp <| by
      have h2 := hreg_vol.trans (volume_preimage_expSumBall_two_le hdeg (by exact_mod_cast hr1)
        (by exact_mod_cast hr2) (by exact_mod_cast (by linarith : (0 : ℚ) < rL + rA)) hub)
      push_cast at h2 ⊢; exact h2
  have harg_lt : (2 / Real.sqrt 3) * (regulator K) ^ ((1 : ℝ) / 2) < rE := by
    rw [← Real.sqrt_eq_rpow]; refine lt_of_pow_lt_pow_left₀ 2 (by exact_mod_cast hrE_pos.le) ?_
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (regulator_pos (K := K)).le]
    have h1 := Rat.cast_lt (K := ℝ).mpr hE_sq; push_cast at h1
    have h2 := mul_le_mul_of_nonneg_left hreg_le (by norm_num : (0 : ℝ) ≤ 4 / 3)
    push_cast at h2; linarith
  have hexp_lt : Real.exp ((2 / Real.sqrt 3) * (regulator K) ^ ((1 : ℝ) / 2)) <
      ((expHi5 (rE / 2) : ℚ) : ℝ) ^ 2 := by
    have h1 := Real.exp_lt_exp.mpr harg_lt
    have h2 : Real.exp (rE : ℝ) = Real.exp ((rE / 2 : ℚ) : ℝ) ^ 2 := by
      rw [sq, ← Real.exp_add]; push_cast; ring_nf
    linarith [pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_expHi5 (by linarith) hrE_le) 2]
  have hfinR := Rat.cast_lt (K := ℝ).mpr hfin; push_cast at hfinR
  linarith [pow_le_pow_left₀ (by exact_mod_cast (by positivity : (0 : ℚ) ≤ m_lo / 3))
    (by linarith : (m_lo : ℝ) / 3 ≤ M / 3) 3]

private theorem lt_rpow_of_pow_lt {x y : ℝ} {a b : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 < b)
    (h : y ^ b < x ^ a) : y < x ^ ((a : ℝ) / b) := by
  have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  rwa [← Real.rpow_lt_rpow_iff hy (Real.rpow_nonneg hx _) hbpos, ← Real.rpow_mul hx,
    div_mul_cancel₀ _ hbpos.ne', Real.rpow_natCast, Real.rpow_natCast]

private theorem not_isUnitReducible_finrank_eq_three {K : Type*} [Field K] [NumberField K]
    [IsTotallyReal K] (hdeg : finrank ℚ K = 3) (hbound : LiteralMinkowskiBound K) :
    ¬ IsUnitReducible K := by
  classical
  intro hur; obtain ⟨hM_pos, hdiscr, hM_bound⟩ := minkowski_bound_equiv (by omega) hbound
  set Δ := |(discr K : ℝ)|; set M := (4 / Real.pi) * Δ ^ ((1 : ℝ) / finrank ℚ K) *
    (Real.Gamma ((finrank ℚ K : ℝ) / 2 + 1)) ^ ((2 : ℝ) / finrank ℚ K)
  have hMn : (M / 3) ^ 3 ≤ 1 + (1 / 2 : ℝ) *
      Real.exp ((2 / Real.sqrt 3) * (regulator K) ^ ((1 : ℝ) / 2)) := by
    have h := hM_bound; rw [hdeg] at h; norm_num at h; exact h
  have hreg_vol := regulator_le_volume_expSumBall hur hM_pos rfl
  have hΔ21 : (21 : ℝ) ≤ Δ := by
    have h20 : (81 / 4 : ℝ) ≤ Δ := by rwa [hdeg,
      show ((3 : ℕ) : ℝ) ^ (2 * 3) / ((3 : ℕ).factorial : ℝ) ^ 2 = 81 / 4 by norm_num] at hdiscr
    have hZ : (21 : ℤ) ≤ |discr K| := by
      by_contra! hle; linarith [show |(discr K : ℝ)| ≤ 20 by exact_mod_cast (by omega : _)]
    dsimp only [Δ]; exact_mod_cast hZ
  have hM3 : M ^ 3 = 36 * Δ / Real.pi ^ 2 := by
    have hpow := M_div_n_pow_eq 3 (by omega) (by linarith : 0 < Δ)
    have hMeq : M = (4 / Real.pi) * Δ ^ ((1 : ℝ) / 3) * (Real.Gamma ((3 : ℝ) / 2 + 1)) ^
        ((2 : ℝ) / 3) := by dsimp only [M]; rw [hdeg]; simp only [Nat.cast_ofNat]
    rw [show M ^ 3 = 27 * (M / 3) ^ 3 by ring, hMeq]; simp only [Nat.cast_ofNat] at hpow
    rw [hpow, gamma_three_halves_add_one, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    field_simp [Real.pi_pos.ne']; ring
  have hM_lo : (4.246 : ℝ) < M := by
    have hpi : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith [Real.pi_pos, Real.pi_lt_d4]
    refine lt_of_pow_lt_pow_left₀ 3 hM_pos.le ?_
    rw [hM3, lt_div_iff₀ (pow_pos Real.pi_pos 2)]; nlinarith
  by_cases hM52 : (5.2 : ℝ) ≤ M
  · have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
    have hreg_le : regulator K ≤ (9 / 8 : ℝ) * (Real.log M) ^ 2 := by
      have h1 := hreg_vol.trans (volume_preimage_expSumBall_le_simplex (by omega)
        (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hlogM) (fun _ ↦ expSumBall_le_half_log K M))
      rw [hdeg] at h1
      exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1).trans_eq (by norm_num; ring)
    have harg_le : (2 / Real.sqrt 3) * (regulator K) ^ ((1 : ℝ) / 2) ≤ (5 / 4 : ℝ) * Real.log M :=
      by rw [← Real.sqrt_eq_rpow]; have hsr := Real.sqrt_le_sqrt hreg_le
         rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hlogM.le] at hsr
         have hc : (2 / Real.sqrt 3) * Real.sqrt (9 / 8 : ℝ) ≤ 5 / 4 := by
           have hsq : ((2 / Real.sqrt 3) * Real.sqrt (9 / 8 : ℝ)) ^ 2 < (5 / 4 : ℝ) ^ 2 := by
             rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
           nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3),
             Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 9 / 8)]
         exact (mul_le_mul_of_nonneg_left hsr (by positivity)).trans
           (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc hlogM.le)
    have hE_le : Real.exp ((2 / Real.sqrt 3) * (regulator K) ^ ((1 : ℝ) / 2)) ≤ M ^ ((5 : ℝ) / 4)
      := (Real.exp_le_exp.mpr harg_le).trans_eq (by rw [mul_comm, ← Real.rpow_def_of_pos hM_pos])
    have h54 := lt_rpow_of_pow_lt (a := 5) (b := 4) hM_pos.le (by norm_num : (0 : ℝ) ≤ 7.8)
      (by norm_num) (lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hM52 5))
    have h74 := lt_rpow_of_pow_lt (a := 7) (b := 4) hM_pos.le (by norm_num : (0 : ℝ) ≤ 17)
      (by norm_num) (lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hM52 7))
    have hprod : M ^ ((5 : ℝ) / 4) * M ^ ((7 : ℝ) / 4) = M ^ 3 := by
      rw [← Real.rpow_add hM_pos, show (5 : ℝ) / 4 + 7 / 4 = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hM3_gt : 27 + (27 / 2 : ℝ) * M ^ ((5 : ℝ) / 4) < M ^ 3 := by
      nlinarith [Real.rpow_pos_of_pos hM_pos ((5 : ℝ) / 4), hprod]
    linarith [show (M / 3) ^ 3 = M ^ 3 / 27 by ring]
  · push Not at hM52
    have hstep (a b rL rA rE : ℚ) (hlo : (a : ℝ) ≤ M) (hhi : M ≤ (b : ℝ))
        (hQ : Check3DProp a b rL rA rE) : False :=
      three_dim_interval_false hdeg hreg_vol hMn _ _ _ _ _ hlo hhi hQ
    rcases le_or_gt M (4.30 : ℝ) with h1 | h1
    · exact hstep (4246/1000) (43/10) (59/100) (71/100) (129/100) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num [Check3DProp, expLo5, expHi5])
    · rcases le_or_gt M (4.41 : ℝ) with h2 | h2
      · exact hstep (43/10) (441/100) (61/100) (37/50) (67/50) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num [Check3DProp, expLo5, expHi5])
      · rcases le_or_gt M (4.62 : ℝ) with h3 | h3
        · exact hstep (441/100) (462/100) (16/25) (4/5) (71/50) (by norm_num; linarith)
            (by norm_num; linarith) (by norm_num [Check3DProp, expLo5, expHi5])
        · exact hstep (462/100) (52/10) (73/100) (93/100) (163/100) (by norm_num; linarith)
            (by norm_num; linarith) (by norm_num [Check3DProp, expLo5, expHi5])

private theorem nat_pow_pred_le_factorial_sq :
    ∀ n : ℕ, 6 ≤ n → n ^ (n - 1) ≤ ((n - 1).factorial) ^ 2 := by
  intro n hn; induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hn with h6 | hm6
    · rw [show m = 5 by omega]; norm_num
    · have ih' := ih (by omega); have hm5 : 5 ≤ m := by omega
      simp only [Nat.succ_sub_one] at ih' ⊢
      have hexp1 : Real.exp 1 ≤ 3 := by
        have h2 := exp_le_expHi5 (x := 1) (by norm_num) (by norm_num)
        norm_num [expHi5] at h2; linarith
      have hpow_le : ((m + 1 : ℝ) / m) ^ (m - 1) ≤ 3 :=
        (pow_le_pow_left₀ (by positivity) (by
          rw [show (m + 1 : ℝ) / m = 1 / m + 1 by field_simp; ring]; exact Real.add_one_le_exp _)
          _).trans ((Real.exp_nat_mul _ _).symm ▸ (Real.exp_le_exp.mpr (by
            rw [mul_one_div, div_le_one (by positivity)]; exact_mod_cast Nat.sub_le m 1)).trans
            hexp1)
      have hstep : (m + 1) ^ m ≤ 3 * (m + 1) * m ^ (m - 1) := by exact_mod_cast (by
        rw [show ((m + 1 : ℝ)) ^ m = (m + 1 : ℝ) * (((m + 1 : ℝ) / m) ^ (m - 1) *
            (m : ℝ) ^ (m - 1)) by rw [← mul_pow, div_mul_cancel₀ _ (by positivity : (m : ℝ) ≠ 0),
              ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]]
        nlinarith [mul_le_mul_of_nonneg_right hpow_le (pow_nonneg (Nat.cast_nonneg (α := ℝ) m)
          (m - 1))] : ((m + 1 : ℝ)) ^ m ≤ 3 * (m + 1 : ℝ) * (m : ℝ) ^ (m - 1))
      calc (m + 1) ^ m ≤ 3 * (m + 1) * m ^ (m - 1) := hstep
        _ ≤ m ^ 2 * ((m - 1).factorial) ^ 2 := Nat.mul_le_mul (by nlinarith) ih'
        _ = (m.factorial) ^ 2 := by rw [← mul_pow, Nat.mul_factorial_pred (by omega)]

private theorem one_add_two_div_pow_ge :
    ∀ n : ℕ, 6 ≤ n → (4096 / 729 : ℝ) ≤ ((n + 2 : ℝ) / n) ^ n := by
  intro n hn; induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hn with h6 | hk6
    · rw [show k = 5 by omega]; norm_num
    · have ih' := ih (by omega); have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have ha : (-2 : ℝ) ≤ -2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
        rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]; nlinarith
      have heq1 : (1 : ℝ) + (-2 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
          ((k : ℝ) * ((k : ℝ) + 3)) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by field_simp; ring
      have heq2 : ((k + 3 : ℝ) / (k + 1)) ^ (k + 1) / ((k + 2 : ℝ) / k) ^ k =
          ((k + 3 : ℝ) / (k + 1)) * (((k : ℝ) * ((k : ℝ) + 3)) /
            (((k : ℝ) + 1) * ((k : ℝ) + 2))) ^ k := by
        rw [pow_succ', div_pow, div_pow, div_pow, mul_pow, mul_pow]
        field_simp [(by positivity : (k : ℝ) ≠ 0)]
      have h1_le : (1 : ℝ) ≤ ((k + 3 : ℝ) / (k + 1)) *
          (1 + (k : ℝ) * (-2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)))) := by
        rw [show ((k + 3 : ℝ) / (k + 1)) * (1 + (k : ℝ) * (-2 / (((k : ℝ) + 1) * ((k : ℝ) + 2))))
            = ((k : ℝ) ^ 3 + 4 * (k : ℝ) ^ 2 + 5 * (k : ℝ) + 6) / ((k : ℝ) ^ 3 + 4 * (k : ℝ) ^ 2 +
              5 * (k : ℝ) + 2) by field_simp; ring, one_le_div (by positivity)]; linarith
      have hdiv := h1_le.trans (mul_le_mul_of_nonneg_left
        (heq1 ▸ one_add_mul_le_pow ha k) (by positivity))
      rw [← heq2, one_le_div (by positivity)] at hdiv
      refine ih'.trans (hdiv.trans_eq ?_); push_cast; ring_nf

private theorem M_div_n_ge_for_ge_six (n : ℕ) (hn : 6 ≤ n) {Δ : ℝ}
    (hdiscr : (n : ℝ) ^ (2 * n) / (n.factorial : ℝ) ^ 2 ≤ Δ) :
    let G := Real.Gamma ((n : ℝ) / 2 + 1)
    let M := (4 / Real.pi) * Δ ^ ((1 : ℝ) / n) * G ^ ((2 : ℝ) / n)
    (3 / 2 : ℝ) ≤ M / n ∧ (n : ℝ) / 2 + 1 < (M / n) ^ (n - 1) := by
  intro G M; have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by positivity) hdiscr
  have hg : ∀ m : ℕ, 6 ≤ m → (3 / 2 : ℝ) ^ m ≤ (4 / Real.pi) ^ m * (m : ℝ) ^ m *
      Real.Gamma ((m : ℝ) / 2 + 1) ^ 2 / (m.factorial : ℝ) ^ 2 := by
    intro m; induction m using Nat.strong_induction_on with | ind m ih =>
    intro hm; rcases (by omega : m = 6 ∨ m = 7 ∨ 8 ≤ m) with rfl | rfl | hm8
    · have hG6 : Real.Gamma (((6 : ℕ) : ℝ) / 2 + 1) = 6 := by
        rw [show ((6 : ℕ) : ℝ) / 2 + 1 = ((3 : ℕ) : ℝ) + 1 by norm_num,
          Real.Gamma_nat_eq_factorial]; norm_num
      have hpi : (4 / 3.15 : ℝ) ^ 6 ≤ (4 / Real.pi) ^ 6 := pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left (by positivity) Real.pi_pos Real.pi_lt_d2.le) 6
      rw [hG6]; calc (3 / 2 : ℝ) ^ 6 ≤ (4 / 3.15 : ℝ) ^ 6 * (81 / 25 : ℝ) := by norm_num
        _ ≤ (4 / Real.pi) ^ 6 * (81 / 25 : ℝ) := by gcongr
        _ = _ := by norm_num [Nat.factorial]; ring
    · have hG7 : Real.Gamma (((7 : ℕ) : ℝ) / 2 + 1) = (105 / 16 : ℝ) * Real.sqrt Real.pi := by
        rw [show ((7 : ℕ) : ℝ) / 2 + 1 = ((5 + 2 : ℕ) : ℝ) / 2 + 1 by norm_num,
          gamma_half_step 5, gamma_five_halves_add_one]; ring
      have hpi : (1 / 3.15 : ℝ) ^ 6 ≤ (1 / Real.pi) ^ 6 := pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left zero_le_one Real.pi_pos Real.pi_lt_d2.le) 6
      have h7eq : (4 / Real.pi) ^ 7 * ((7 : ℕ) : ℝ) ^ 7 *
          ((105 / 16 : ℝ) * Real.sqrt Real.pi) ^ 2 / ((7 : ℕ).factorial : ℝ) ^ 2 =
          (1 / Real.pi) ^ 6 * (4 ^ 7 * 7 ^ 7 * (105 / 16 : ℝ) ^ 2 / (5040 : ℝ) ^ 2) := by
        rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; norm_num [Nat.factorial]
        field_simp [Real.pi_pos.ne']; ring
      rw [hG7, h7eq]; exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right hpi (by norm_num))
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩; have hk6 : 6 ≤ k := by omega
      have hfac : (((k + 2).factorial : ℝ)) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) :=
        by rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have hGne : Real.Gamma ((k : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hfne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
      have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrec : (4 / Real.pi) ^ (k + 2) * ((k + 2 : ℕ) : ℝ) ^ (k + 2) *
          Real.Gamma (((k + 2 : ℕ) : ℝ) / 2 + 1) ^ 2 / (((k + 2).factorial : ℝ)) ^ 2 =
          ((4 / Real.pi) ^ k * (k : ℝ) ^ k * Real.Gamma ((k : ℝ) / 2 + 1) ^ 2 /
            (k.factorial : ℝ) ^ 2) *
            ((4 / Real.pi ^ 2) * ((k + 2 : ℝ) / k) ^ k * ((k + 2 : ℝ) / (k + 1)) ^ 2) := by
        rw [gamma_half_step k, hfac, pow_add (4 / Real.pi), pow_add ((k + 2 : ℕ) : ℝ), div_pow,
          div_pow]; field_simp [Real.pi_pos.ne', hGne, hfne, hkne]
        rw [Nat.cast_add, Nat.cast_ofNat, show ((k : ℝ) + 2) ^ k = (k : ℝ) ^ k * (((k : ℝ) + 2) /
          (k : ℝ)) ^ k by rw [← mul_pow, mul_div_cancel₀ _ hkne]]; ring
      have hstep_ge : (3 / 2 : ℝ) ^ 2 ≤
          (4 / Real.pi ^ 2) * ((k + 2 : ℝ) / k) ^ k * ((k + 2 : ℝ) / (k + 1)) ^ 2 := by
        have hpi : (4 / 3.15 ^ 2 : ℝ) ≤ 4 / Real.pi ^ 2 := div_le_div_of_nonneg_left (by norm_num)
          (pow_pos Real.pi_pos 2) (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2)
        have hp1 := one_add_two_div_pow_ge k hk6
        have hp2 : (1 : ℝ) ≤ ((k + 2 : ℝ) / (k + 1)) ^ 2 :=
          one_le_pow₀ ((one_le_div (by positivity)).mpr (by linarith))
        calc (3 / 2 : ℝ) ^ 2 ≤ (4 / 3.15 ^ 2 : ℝ) * (4096 / 729 : ℝ) * 1 := by norm_num
          _ ≤ _ := by gcongr
      rw [hrec, pow_add]
      exact mul_le_mul (ih k (by omega) hk6) hstep_ge (by positivity) (by positivity)
  have hMn_lb : (3 / 2 : ℝ) ^ n ≤ (M / n) ^ n := by
    refine (hg n hn).trans ?_; rw [M_div_n_pow_eq n (by omega) hΔ_pos]
    have h1 := mul_le_mul_of_nonneg_right hdiscr (by positivity : 0 ≤ (4 / Real.pi) ^ n * G ^ 2)
    rw [show (n : ℝ) ^ (2 * n) = (n : ℝ) ^ n * (n : ℝ) ^ n by rw [← pow_add, two_mul]] at h1
    have hne : (n : ℝ) ^ n ≠ 0 := pow_ne_zero n (by positivity)
    calc (4 / Real.pi) ^ n * (n : ℝ) ^ n * G ^ 2 / (n.factorial : ℝ) ^ 2
        = ((n : ℝ) ^ n * (n : ℝ) ^ n / (n.factorial : ℝ) ^ 2) * ((4 / Real.pi) ^ n * G ^ 2) /
            (n : ℝ) ^ n := by field_simp
      _ ≤ Δ * ((4 / Real.pi) ^ n * G ^ 2) / (n : ℝ) ^ n := by gcongr
      _ = _ := by ring
  have hMn_ge : (3 / 2 : ℝ) ≤ M / n := le_of_pow_le_pow_left₀ (by omega) (by positivity) hMn_lb
  have hpow_gt : ∀ m : ℕ, 6 ≤ m → (m : ℝ) / 2 + 1 < (3 / 2 : ℝ) ^ (m - 1) := by
    intro m hm; induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hm with h6 | hk6
      · rw [show k = 5 by omega]; norm_num
      · have ih' := ih (by omega); rw [show k + 1 - 1 = k by omega]
        calc ((k + 1 : ℕ) : ℝ) / 2 + 1 = (k : ℝ) / 2 + 3 / 2 := by push_cast; ring
          _ ≤ (3 / 2 : ℝ) * ((k : ℝ) / 2 + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
          _ < (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ (k - 1) := by gcongr
          _ = (3 / 2 : ℝ) ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  exact ⟨hMn_ge, (hpow_gt n hn).trans_le (pow_le_pow_left₀ (by positivity) hMn_ge _)⟩

private theorem not_isUnitReducible_finrank_ge_four {K : Type*} [Field K] [NumberField K]
    [IsTotallyReal K] (hn4 : 4 ≤ finrank ℚ K) (hbound : LiteralMinkowskiBound K) :
    ¬ IsUnitReducible K := by
  classical
  intro hur; obtain ⟨hM_pos, hdiscr, hM_bound⟩ := minkowski_bound_equiv (by omega) hbound
  set n := finrank ℚ K; set m := n - 1; set Δ := |(discr K : ℝ)|
  set M := (4 / Real.pi) * Δ ^ ((1 : ℝ) / n) * (Real.Gamma ((n : ℝ) / 2 + 1)) ^ ((2 : ℝ) / n)
  have hmR_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm_eq : (m : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
  have hpi4 : Real.pi ^ 4 < 3.1416 ^ 4 :=
    pow_lt_pow_left₀ Real.pi_lt_d4 Real.pi_pos.le (by norm_num)
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by positivity) hdiscr
  have hpow_n := M_div_n_pow_eq n (by omega) hΔ_pos
  have hcases : (6 ≤ n ∧ (n : ℝ) / 2 + 1 < (M / n) ^ (n - 1) ∧ 1 ≤ M / n) ∨
      (n = 4 ∧ (147 / 100 : ℝ) ≤ M / 4) ∨ (n = 5 ∧ (3 / 2 : ℝ) ≤ M / 5) := by
    by_cases hn6 : 6 ≤ n
    · obtain ⟨h1, h2⟩ := M_div_n_ge_for_ge_six n hn6 hdiscr; exact Or.inl ⟨hn6, h2, by linarith⟩
    · rcases (by omega : n = 4 ∨ n = 5) with h4 | h5
      · refine Or.inr (Or.inl ⟨h4, le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_⟩)
        have hG : Real.Gamma (((4 : ℕ) : ℝ) / 2 + 1) = 2 := by
          rw [show ((4 : ℕ) : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num,
            Real.Gamma_nat_eq_factorial]; norm_num
        have hpow' : (M / 4) ^ 4 = (4 / Real.pi ^ 4) * Δ := by
          dsimp only [M]; rw [h4] at hpow_n ⊢; simp only [Nat.cast_ofNat] at hpow_n ⊢
          rw [hpow_n]; simp only [Nat.cast_ofNat] at hG; rw [hG]; field_simp [Real.pi_pos.ne']
          norm_num
        have hΔ4 : (1024 / 9 : ℝ) ≤ Δ := by rw [h4] at hdiscr; norm_num at hdiscr; exact hdiscr
        rw [hpow', div_mul_eq_mul_div, le_div_iff₀ (pow_pos Real.pi_pos 4)]
        have h1 : (147 / 100 : ℝ) ^ 4 * Real.pi ^ 4 < (147 / 100 : ℝ) ^ 4 * 3.1416 ^ 4 := by gcongr
        linarith [show (147 / 100 : ℝ) ^ 4 * 3.1416 ^ 4 < 4 * (1024 / 9 : ℝ) by norm_num]
      · refine Or.inr (Or.inr ⟨h5, le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity) ?_⟩)
        have hpow' : (M / 5) ^ 5 = (144 / (125 * Real.pi ^ 4)) * Δ := by
          dsimp only [M]; rw [h5] at hpow_n ⊢; simp only [Nat.cast_ofNat] at hpow_n ⊢
          rw [hpow_n]; have hG := gamma_five_halves_add_one; simp only [Nat.cast_ofNat] at hG
          rw [hG, mul_pow, Real.sq_sqrt Real.pi_pos.le]; field_simp [Real.pi_pos.ne']; norm_num
        have hΔ5 : (5 : ℝ) ^ 10 / 14400 ≤ Δ := by
          rw [h5] at hdiscr; norm_num at hdiscr ⊢; exact hdiscr
        rw [hpow', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have h1 : (3 / 2 : ℝ) ^ 5 * (125 * Real.pi ^ 4) < (3 / 2 : ℝ) ^ 5 * (125 * 3.1416 ^ 4) :=
          by gcongr
        linarith [show (3 / 2 : ℝ) ^ 5 * (125 * 3.1416 ^ 4) < 144 * ((5 : ℝ) ^ 10 / 14400) by
          norm_num]
  have hMn_ge1 : 1 ≤ M / n := by
    rcases hcases with ⟨_, _, h1⟩ | ⟨h4, h1⟩ | ⟨h5, h1⟩
    exacts [h1, by rw [h4]; linarith, by rw [h5]; linarith]
  have hlogM : 0 < Real.log M := Real.log_pos <| by
    have := (one_le_div hnR_pos).mp hMn_ge1; linarith [show (4 : ℝ) ≤ n by exact_mod_cast hn4]
  have hreg_le : regulator K ≤ ((n : ℝ) * ((1 / 2 : ℝ) * Real.log M)) ^ m / (m.factorial : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      ((regulator_le_volume_expSumBall hur hM_pos rfl).trans
        (volume_preimage_expSumBall_le_simplex (by omega)
          (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hlogM) (fun _ ↦ expSumBall_le_half_log K M)))
  have harg_le : (2 / Real.sqrt n) * (regulator K) ^ ((1 : ℝ) / ((n : ℝ) - 1)) ≤
      (Real.sqrt n / (m.factorial : ℝ) ^ ((1 : ℝ) / m)) * Real.log M := by
    have hrpow_le : (regulator K) ^ ((1 : ℝ) / m) ≤
        (n : ℝ) * ((1 / 2 : ℝ) * Real.log M) / (m.factorial : ℝ) ^ ((1 : ℝ) / m) := by
      have h1 := Real.rpow_le_rpow (regulator_pos (K := K)).le hreg_le (one_div_pos.mpr hmR_pos).le
      rwa [Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast ((n : ℝ) * ((1 / 2 : ℝ) * Real.log M)) m,
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hmR_pos.ne', Real.rpow_one] at h1
    rw [← hm_eq]
    refine (mul_le_mul_of_nonneg_left hrpow_le (by positivity : 0 ≤ 2 / Real.sqrt n)).trans_eq ?_
    have hnum : (2 / Real.sqrt n) * ((n : ℝ) * (1 / 2 : ℝ)) = Real.sqrt n := by
      nth_rw 2 [← Real.sq_sqrt hnR_pos.le]; field_simp [(Real.sqrt_pos.mpr hnR_pos).ne']
    rw [show (2 / Real.sqrt n) * ((n : ℝ) * ((1 / 2 : ℝ) * Real.log M) / (m.factorial : ℝ) ^
        ((1 : ℝ) / m)) = ((2 / Real.sqrt n) * ((n : ℝ) * (1 / 2 : ℝ))) * Real.log M /
          (m.factorial : ℝ) ^ ((1 : ℝ) / m) by ring, hnum]; ring
  have h45 : ∀ (k k1 p q : ℕ) (C A : ℝ), n = k → m = k1 → 0 < k1 → 0 < q → p ≤ k * q →
      (Real.sqrt k) ^ k1 < ((p : ℝ) / q) ^ k1 * (k1.factorial : ℝ) → (k : ℝ) ^ p < C ^ q →
      0 < C → A + (1 / 2 : ℝ) * C < (M / k) ^ (((k * q - p : ℕ) : ℝ) / q) →
      1 ≤ A * (M / k) ^ ((p : ℝ) / q) → False := by
    intro k k1 p q C A hk hk1 hk1_pos hq_pos hp_le hc_pow hn_pow hC hB_lt h1_le
    have hM_eq_k : M = (k : ℝ) * (M / k) := by
      have hk0 : (k : ℝ) ≠ 0 := by rw [← hk]; exact hnR_pos.ne'
      field_simp [hk0]
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
    have hm_pos : (0 : ℝ) < k1 := Nat.cast_pos.mpr hk1_pos
    have hc : Real.sqrt k / (k1.factorial : ℝ) ^ ((1 : ℝ) / k1) < (p : ℝ) / q := by
      refine lt_of_pow_lt_pow_left₀ k1 (by positivity) ?_
      rwa [div_pow, ← Real.rpow_natCast ((k1.factorial : ℝ) ^ ((1 : ℝ) / k1)) k1,
        ← Real.rpow_mul (by positivity), one_div_mul_cancel hm_pos.ne', Real.rpow_one,
        div_lt_iff₀ (by positivity)]
    have harg_k : (2 / Real.sqrt k) * (regulator K) ^ ((1 : ℝ) / ((k : ℝ) - 1)) ≤
        (Real.sqrt k / (k1.factorial : ℝ) ^ ((1 : ℝ) / k1)) * Real.log M := by
      simpa only [hk, hk1] using harg_le
    have hexp := (Real.exp_le_exp.mpr (harg_k.trans (mul_le_mul_of_nonneg_right hc.le
      hlogM.le))).trans_eq (by rw [mul_comm, ← Real.rpow_def_of_pos hM_pos])
    rw [hM_eq_k, Real.mul_rpow (Nat.cast_nonneg k) (by rw [← hk]; positivity)] at hexp
    have hC_lt : (k : ℝ) ^ ((p : ℝ) / q) < C := by
      rwa [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg (Nat.cast_nonneg k) _) hC.le hqR,
        ← Real.rpow_mul (Nat.cast_nonneg k), div_mul_cancel₀ _ hqR.ne', Real.rpow_natCast,
        Real.rpow_natCast]
    have hE_le : Real.exp ((2 / Real.sqrt k) * (regulator K) ^ ((1 : ℝ) / ((k : ℝ) - 1))) ≤
        C * (M / k) ^ ((p : ℝ) / q) :=
      hexp.trans (mul_le_mul_of_nonneg_right hC_lt.le (by positivity))
    have ht_pos : 0 < M / k := by rw [← hk]; positivity
    have hprod_t :
        (M / k) ^ (((k * q - p : ℕ) : ℝ) / q) * (M / k) ^ ((p : ℝ) / q) = (M / k) ^ k :=
      by rw [← Real.rpow_add ht_pos, show ((k * q - p : ℕ) : ℝ) / q + (p : ℝ) / q = k by
        rw [Nat.cast_sub hp_le, Nat.cast_mul]; field_simp [hqR.ne']; ring, Real.rpow_natCast]
    have hmul := mul_lt_mul_of_pos_right hB_lt (Real.rpow_pos_of_pos ht_pos ((p : ℝ) / q))
    rw [hprod_t] at hmul
    have hMb : (M / k) ^ k ≤ 1 + (1 / 2 : ℝ) *
        Real.exp ((2 / Real.sqrt k) * (regulator K) ^ ((1 : ℝ) / ((k : ℝ) - 1))) := by
      simpa only [hk] using hM_bound
    linarith
  rcases hcases with ⟨hn6, hMn_gt, _⟩ | ⟨h4, ht_ge⟩ | ⟨h5, ht_ge⟩
  · have hfac_ge : Real.sqrt n ≤ (m.factorial : ℝ) ^ ((1 : ℝ) / m) := by
      have hpow_le : (Real.sqrt n) ^ m ≤ (m.factorial : ℝ) :=
        le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <| by
          rw [← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt hnR_pos.le]
          exact_mod_cast nat_pow_pred_le_factorial_sq n hn6
      have h1 := Real.rpow_le_rpow (by positivity) hpow_le (one_div_pos.mpr hmR_pos).le
      rwa [← Real.rpow_natCast (Real.sqrt n) m, ← Real.rpow_mul (Real.sqrt_nonneg n),
        mul_one_div_cancel hmR_pos.ne', Real.rpow_one] at h1
    have hE_le : Real.exp ((2 / Real.sqrt n) * (regulator K) ^ ((1 : ℝ) / ((n : ℝ) - 1))) ≤ M :=
      (Real.exp_le_exp.mpr (harg_le.trans (mul_le_of_le_one_left hlogM.le
        ((div_le_one (Real.rpow_pos_of_pos (by positivity) _)).mpr hfac_ge)))).trans_eq
        (Real.exp_log hM_pos)
    have hMn_lt : 1 + (1 / 2 : ℝ) * M < (M / n) ^ n := by
      have hM_eq : (1 / 2 : ℝ) * M = ((n : ℝ) / 2) * (M / n) := by field_simp [hnR_pos.ne']
      have hlt := mul_lt_mul_of_pos_right hMn_gt (by positivity : 0 < M / n)
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)] at hlt
      linarith [show 1 + ((n : ℝ) / 2) * (M / n) ≤ ((n : ℝ) / 2 + 1) * (M / n) by nlinarith]
    linarith
  · have h32 := lt_rpow_of_pow_lt (a := 10) (b := 9) (by linarith) (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (by norm_num) (lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) ht_ge 10))
    have h26 := lt_rpow_of_pow_lt (a := 4 * 9 - 10) (b := 9) (by linarith)
      (by norm_num : (0 : ℝ) ≤ 181 / 60) (by norm_num)
      (lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) ht_ge _))
    exact h45 4 3 10 9 (47 / 10) (2 / 3) h4 (by omega) (by omega) (by omega) (by omega)
      (by simp only [Nat.cast_ofNat]
          rw [show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          norm_num [Nat.factorial])
      (by norm_num) (by norm_num) (by norm_num at h26 ⊢; exact h26) (by linarith)
  · have h11 := lt_rpow_of_pow_lt (a := 11) (b := 10) (by linarith) (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num) (lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) ht_ge 11))
    have h39 := lt_rpow_of_pow_lt (a := 5 * 10 - 11) (b := 10) (by linarith)
      (by norm_num : (0 : ℝ) ≤ 4) (by norm_num)
      (lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) ht_ge _))
    exact h45 5 4 11 10 6 1 h5 (by omega) (by omega) (by omega) (by omega)
      (by simp only [Nat.cast_ofNat]
          rw [show (Real.sqrt 5) ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
          norm_num [Nat.factorial]) (by norm_num) (by norm_num) (by norm_num at h39 ⊢; exact h39)
      (by linarith)

end HigherDegreeBounds

/-- **Literal Section 3 Minkowski non-unit-reducibility criterion**:
for any totally real number field `K` of degree `n = Module.finrank ℚ K ≥ 2`, if
`|discr K| / (1 + (1 / 2) * exp((2 / √n) * regulator K ^ (1 / (n - 1)))) ≤
(n * π / 4) ^ n / Γ(n / 2 + 1) ^ 2`, then `K` is not unit reducible. -/
theorem not_isUnitReducible_of_minkowski_bound {K : Type*} [Field K] [NumberField K]
    [IsTotallyReal K] (hn : 2 ≤ Module.finrank ℚ K)
    (hbound :
      |(NumberField.discr K : ℝ)| /
        (1 + (1 / 2 : ℝ) * Real.exp ((2 / Real.sqrt (Module.finrank ℚ K)) *
          (NumberField.Units.regulator K) ^ ((1 : ℝ) / ((Module.finrank ℚ K : ℝ) - 1)))) ≤
        (((Module.finrank ℚ K : ℝ) * Real.pi / 4) ^ Module.finrank ℚ K) /
          (Real.Gamma ((Module.finrank ℚ K : ℝ) / 2 + 1)) ^ 2) :
    ¬ IsUnitReducible K := by
  rcases eq_or_lt_of_le hn with h2 | hn3
  · exact not_isUnitReducible_of_minkowski_bound_finrank_eq_two h2.symm hbound
  · rcases eq_or_lt_of_le (show 3 ≤ Module.finrank ℚ K by omega) with h3 | hn4
    · exact not_isUnitReducible_finrank_eq_three h3.symm hbound
    · exact not_isUnitReducible_finrank_ge_four hn4 hbound

end Papers.arxiv_2207_06385
