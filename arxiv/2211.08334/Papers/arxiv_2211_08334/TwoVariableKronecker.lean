module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Sprung, "La matrice de logarithme
   en termes de chiffres $p$-adiques (The logarithm matrix in terms of $p$-adic digits)",
   arXiv:2211.08334, https://arxiv.org/abs/2211.08334. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08334.TwoVariableEval

import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import TauCeti.NumberTheory.Padics.Complex.Basic

/-!
# Two-Variable Bivariate $o(\log_p)$ Uniqueness and Kronecker Corollaries

This module completes the formalization of the Section 5 Remark of Florian Sprung's
`arXiv:2211.08334` (`distributions.tex:199-201`) for two-variable Kronecker products of
supersingular logarithm matrices:
- bivariate $o(\log_p)$ growth `IsTwoVarLittleOLogP` and verification on `twoVarLogMatrix`;
- uniqueness of bivariate $o(\log_p)$ power series from product-ball evaluations
  `eq_of_isTwoVarLittleOLogP_of_forall_twoVarEvalBall_eq` and matrix characterization
  `eq_twoVarLogDistributionMatrix_of_isTwoVarLittleOLogP_of_forall_twoVarEvalBall_eq`;
- two-variable Observation 1 (vanishing on consecutive nonzero digits), two-variable Observation 2
  (parity characterization at $a_{p,1} = a_{p,2} = 0$), and a concrete non-degenerate witness over
  $\mathbb{C}_p$.

## Main declarations

- `Papers.«arxiv-2211.08334».IsTwoVarLittleOLogP` and
  `Papers.«arxiv-2211.08334».isTwoVarLittleOLogP_twoVarLogMatrix`: bivariate $o(\log_p)$ growth
  order and verification on `twoVarLogMatrix`.
- `eq_of_isTwoVarLittleOLogP_of_forall_twoVarEvalBall_eq` and
  `eq_twoVarLogDistributionMatrix_of_isTwoVarLittleOLogP_of_forall_twoVarEvalBall_eq`:
  uniqueness and characterization from bivariate ball evaluations.
- `matrixTwoVarEvalBall_twoVarLogDistributionMatrix_eq_zero_of_consecutive_nonzero` and
  `matrixTwoVarEvalBall_twoVarLogDistributionMatrix_of_ap_zero_ne_zero_iff`:
  two-variable digit vanishing and parity characterization.
- `Papers.«arxiv-2211.08334».exists_twoVar_supersingular_witness_padicComplex`: non-vacuity
  witness over $\mathbb{C}_p$.

## Source correspondence

- Section 5 (`arXiv:2211.08334`, p. 4, `Remarque`): bivariate $o(\log_p)$ characterization and
  digit properties of the two-variable Kronecker logarithm matrix.
-/

public section

open Filter Polynomial Matrix
open scoped Topology ZeroAtInfty

namespace Papers.arxiv_2211_08334

open scoped Kronecker _root_.Papers.arxiv_2211_08334

/-! ### Bivariate $o(\log_p)$ growth and uniqueness -/

section TwoVarUniqueness

private noncomputable def pairEquivFinsupp : (ℕ × ℕ) ≃ (Fin 2 →₀ ℕ) where
  toFun m := Finsupp.single 0 m.1 + Finsupp.single 1 m.2
  invFun d := (d 0, d 1)
  left_inv m := by ext <;> simp
  right_inv d := by ext i; fin_cases i <;> simp

private lemma fin2_finsupp_prod (c : Fin 2 → ℝ) (d : Fin 2 →₀ ℕ) :
    d.prod (c · ^ ·) = c 0 ^ d 0 * c 1 ^ d 1 := by
  rw [Finsupp.prod_of_support_subset d (Finset.subset_univ d.support) _ fun _ _ ↦ pow_zero _,
    Fin.prod_univ_two]

private lemma mem_nthRoots_pow_eq_one {p : ℕ} [hp : Fact p.Prime] {L : Type*} [CommRing L]
    [IsDomain L] {n : ℕ} {ζ : L} (hζ : ζ ∈ nthRootsFinset (p ^ n) (1 : L)) :
    ζ ^ (p ^ n) = 1 :=
  (mem_nthRootsFinset (pow_pos hp.out.pos n) 1).mp hζ

private lemma mem_nthRoots_norm_sub_one_lt_amiceRadius {p : ℕ} [hp : Fact p.Prime] {L : Type*}
    [NontriviallyNormedField L] [IsUltrametricDist L] [NormedAlgebra ℚ_[p] L]
    {n : ℕ} {ζ : L} (hζ : ζ ∈ nthRootsFinset (p ^ n) (1 : L)) :
    ‖ζ - 1‖ < TauCeti.amiceRadius p n :=
  norm_sub_one_lt_amiceRadius_of_pow_eq_one (mem_nthRoots_pow_eq_one hζ)

private lemma mem_nthRoots_norm_sub_one_lt_one {p : ℕ} [hp : Fact p.Prime] {L : Type*}
    [NontriviallyNormedField L] [IsUltrametricDist L] [NormedAlgebra ℚ_[p] L]
    {n : ℕ} {ζ : L} (hζ : ζ ∈ nthRootsFinset (p ^ n) (1 : L)) : ‖ζ - 1‖ < 1 :=
  (mem_nthRoots_norm_sub_one_lt_amiceRadius hζ).trans (TauCeti.amiceRadius_lt_one n)

/-- Bivariate growth condition $o(\log_p)$ on an open-unit-bidisc power series $F(T_1, T_2)$. -/
def IsTwoVarLittleOLogP (p : ℕ) {K : Type*} [NormedField K] (F : MvPowerSeries (Fin 2) K) : Prop :=
  (∀ h₂ : ℕ, Tendsto (fun h₁ : ℕ ↦
      F.gaussNorm norm ![TauCeti.amiceRadius p h₁, TauCeti.amiceRadius p h₂] / (p : ℝ) ^ h₁)
      atTop (𝓝 0)) ∧
    (∀ h₁ : ℕ, Tendsto (fun h₂ : ℕ ↦
      F.gaussNorm norm ![TauCeti.amiceRadius p h₁, TauCeti.amiceRadius p h₂] / (p : ℝ) ^ h₂)
      atTop (𝓝 0))

/-- Unfolding lemma for `IsTwoVarLittleOLogP`. -/
theorem isTwoVarLittleOLogP_iff (p : ℕ) {K : Type*} [NormedField K] (F : MvPowerSeries (Fin 2) K) :
    IsTwoVarLittleOLogP p F ↔
      (∀ h₂ : ℕ, Tendsto (fun h₁ : ℕ ↦
          F.gaussNorm norm ![TauCeti.amiceRadius p h₁, TauCeti.amiceRadius p h₂] / (p : ℝ) ^ h₁)
          atTop (𝓝 0)) ∧
        (∀ h₁ : ℕ, Tendsto (fun h₂ : ℕ ↦
          F.gaussNorm norm ![TauCeti.amiceRadius p h₁, TauCeti.amiceRadius p h₂] / (p : ℝ) ^ h₂)
          atTop (𝓝 0)) := Iff.rfl

private lemma gaussNorm_toMvPowerSeries {K : Type*} [NormedField K] {f : PowerSeries K}
    (hf : f.OnOpenDisc 1) {r : Fin 2 → ℝ} (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) (i : Fin 2) :
    (f.toMvPowerSeries i).gaussNorm norm r = f.gaussNorm norm (r i) := by
  have hf_mv := ((onOpenBidisc_iff _).mp (onOpenBidisc_toMvPowerSeries hf i) (r 0) (r 1)
    (hr0 0) (hr1 0) (hr0 1) (hr1 1)).hasGaussNorm
  rw [show ![r 0, r 1] = r from by ext j; fin_cases j <;> rfl] at hf_mv
  have h1d := TauCeti.PowerSeries.hasGaussNorm_of_isRestricted
    (PowerSeries.onOpenDisc_iff.mp hf (r i) (hr0 i) (hr1 i))
  refine le_antisymm ?_ ?_
  · refine Real.iSup_le (fun d ↦ ?_) (PowerSeries.gaussNorm_nonneg norm _ _ norm_nonneg)
    classical
    rw [PowerSeries.coeff_toMvPowerSeries]
    split_ifs with hs
    · have hp' : d.prod (r · ^ ·) = r i ^ d i := by
        conv_lhs => rw [hs]; exact Finsupp.prod_single_index (pow_zero (r i))
      rw [hp']; exact PowerSeries.le_gaussNorm norm (r i) f h1d (d i)
    · simp [PowerSeries.gaussNorm_nonneg norm _ _ norm_nonneg]
  · rw [PowerSeries.gaussNorm_eq]
    refine Real.iSup_le (fun n ↦ ?_) (MvPowerSeries.gaussNorm_nonneg norm _ _ norm_nonneg)
    simpa [PowerSeries.coeff_toMvPowerSeries, Finsupp.prod_single_index (pow_zero (r i))] using
      MvPowerSeries.le_gaussNorm norm r (f.toMvPowerSeries i) hf_mv (Finsupp.single i n)

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K]

/-- In the supersingular case $\|a_{p,1}\|, \|a_{p,2}\| < 1$, every entry of `twoVarLogMatrix`
has bivariate growth order $o(\log_p)$. -/
theorem isTwoVarLittleOLogP_twoVarLogMatrix
    {a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ : K}
    (h₁ : IsHeckeRootPair a_p₁ ε₁ p α₁ β₁) (hε₁ : ‖ε₁‖ = 1) (ha₁ : ‖a_p₁‖ < 1)
    (h₂ : IsHeckeRootPair a_p₂ ε₂ p α₂ β₂) (hε₂ : ‖ε₂‖ = 1) (ha₂ : ‖a_p₂‖ < 1)
    (i j : Fin 2 × Fin 2) :
    IsTwoVarLittleOLogP p (twoVarLogMatrix a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p i j) := by
  rcases i with ⟨i₁, i₂⟩; rcases j with ⟨j₁, j₂⟩; rw [twoVarLogMatrix_apply]
  have hgn (k₁ k₂ : ℕ) :
      ((logMatrix a_p₁ ε₁ α₁ β₁ p i₁ j₁).toMvPowerSeries (0 : Fin 2) *
          (logMatrix a_p₂ ε₂ α₂ β₂ p i₂ j₂).toMvPowerSeries (1 : Fin 2)).gaussNorm norm
          ![TauCeti.amiceRadius p k₁, TauCeti.amiceRadius p k₂] =
        (logMatrix a_p₁ ε₁ α₁ β₁ p i₁ j₁).gaussNorm norm (TauCeti.amiceRadius p k₁) *
          (logMatrix a_p₂ ε₂ α₂ β₂ p i₂ j₂).gaussNorm norm (TauCeti.amiceRadius p k₂) := by
    let r : Fin 2 → ℝ := ![TauCeti.amiceRadius p k₁, TauCeti.amiceRadius p k₂]
    have hr0 : ∀ t, 0 < r t := fun t ↦ by fin_cases t <;> exact TauCeti.amiceRadius_pos _
    have hr1 : ∀ t, r t < 1 := fun t ↦ by fin_cases t <;> exact TauCeti.amiceRadius_lt_one _
    have hfact : ∀ t : Fin 2, Fact (0 < r t) := fun t ↦ ⟨hr0 t⟩
    rw [@MvPowerSeries.IsRestricted.gaussNorm_mul (Fin 2) K _ _ r hfact _ _ _
        ((onOpenBidisc_toMvPowerSeries (onOpenDisc_logMatrix _ _ _ _ p i₁ j₁) 0).isRestricted_amice
          k₁ k₂)
        ((onOpenBidisc_toMvPowerSeries (onOpenDisc_logMatrix _ _ _ _ p i₂ j₂) 1).isRestricted_amice
          k₁ k₂),
      gaussNorm_toMvPowerSeries (onOpenDisc_logMatrix _ _ _ _ p i₁ j₁) hr0 hr1 0,
      gaussNorm_toMvPowerSeries (onOpenDisc_logMatrix _ _ _ _ p i₂ j₂) hr0 hr1 1]
    simp [r]
  have ht₁ := tendsto_gaussNorm_logMatrix_div_prime_pow_supersingular h₁ hε₁ ha₁ i₁ j₁
  have ht₂ := tendsto_gaussNorm_logMatrix_div_prime_pow_supersingular h₂ hε₂ ha₂ i₂ j₂
  refine ⟨fun k₂ ↦ ?_, fun k₁ ↦ ?_⟩
  · have hm := ht₁.mul_const
      ((logMatrix a_p₂ ε₂ α₂ β₂ p i₂ j₂).gaussNorm norm (TauCeti.amiceRadius p k₂))
    rw [zero_mul] at hm; exact hm.congr fun k₁ ↦ by rw [hgn k₁ k₂, mul_div_right_comm]
  · have hm := ht₂.const_mul
      ((logMatrix a_p₁ ε₁ α₁ β₁ p i₁ j₁).gaussNorm norm (TauCeti.amiceRadius p k₁))
    rw [mul_zero] at hm; exact hm.congr fun k₂ ↦ by rw [hgn k₁ k₂, mul_div_assoc]

private noncomputable def sliceFst {L : Type*} [CommSemiring L] (F : MvPowerSeries (Fin 2) L)
    (m₂ : ℕ) : PowerSeries L :=
  PowerSeries.mk fun m₁ ↦ F.coeff (pairEquivFinsupp (m₁, m₂))

private lemma sliceFst_onOpenDisc {L : Type*} [NormedField L] {F : MvPowerSeries (Fin 2) L}
    (hF : OnOpenBidisc F) (m₂ : ℕ) : (sliceFst F m₂).OnOpenDisc 1 := by
  rw [PowerSeries.onOpenDisc_iff]; intro r₁ hr₁ hr₁'; rw [PowerSeries.isRestricted_iff]
  have hinj : Function.Injective fun m₁ : ℕ ↦ pairEquivFinsupp (m₁, m₂) := fun a b hab ↦
    congrArg Prod.fst (pairEquivFinsupp.injective hab)
  have hlim := (((onOpenBidisc_iff F).mp hF r₁ (1 / 2) hr₁ hr₁' (by norm_num) (by norm_num)).comp
    hinj.tendsto_cofinite).const_mul ((1 / 2 : ℝ) ^ m₂)⁻¹
  rw [mul_zero] at hlim
  refine hlim.congr fun m₁ ↦ ?_
  dsimp only [Function.comp_def]; rw [fin2_finsupp_prod, sliceFst, PowerSeries.coeff_mk]
  simp only [pairEquivFinsupp, Equiv.coe_fn_mk, Finsupp.add_apply, Finsupp.single_apply,
    Fin.isValue, one_ne_zero, ↓reduceIte, add_zero, zero_ne_one, zero_add,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [pow_ne_zero m₂ (by norm_num : (1 / 2 : ℝ) ≠ 0)]

private lemma sliceFst_gaussNorm_mul_pow_le {L : Type*} [NormedField L]
    {F : MvPowerSeries (Fin 2) L} (hF : OnOpenBidisc F) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₁' : r₁ < 1) (hr₂ : 0 < r₂) (hr₂' : r₂ < 1) (m₂ : ℕ) :
    (sliceFst F m₂).gaussNorm norm r₁ * r₂ ^ m₂ ≤ F.gaussNorm norm ![r₁, r₂] := by
  have hres := ((onOpenBidisc_iff F).mp hF r₁ r₂ hr₁ hr₁' hr₂ hr₂').hasGaussNorm
  rw [PowerSeries.gaussNorm_eq, Real.iSup_mul_of_nonneg (pow_nonneg hr₂.le _)]
  refine Real.iSup_le (fun m₁ ↦ ?_) (MvPowerSeries.gaussNorm_nonneg norm _ _ norm_nonneg)
  have hle := MvPowerSeries.le_gaussNorm norm ![r₁, r₂] F hres (pairEquivFinsupp (m₁, m₂))
  rw [fin2_finsupp_prod] at hle; simpa [sliceFst, pairEquivFinsupp, mul_assoc] using hle

private lemma hasSum_evalAt_sliceFst {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
    [CompleteSpace L] {F : MvPowerSeries (Fin 2) L} (hF : OnOpenBidisc F)
    {t₁ t₂ : L} (ht₁ : ‖t₁‖ < 1) (ht₂ : ‖t₂‖ < 1) :
    HasSum (fun m₂ : ℕ ↦ (sliceFst F m₂).evalAt t₁ * t₂ ^ m₂) (twoVarEvalAt F t₁ t₂) := by
  have hs_prod : HasSum (fun m : ℕ × ℕ ↦ F.coeff (pairEquivFinsupp m) • (t₁ ^ m.1 * t₂ ^ m.2))
      (twoVarEvalAt F t₁ t₂) :=
    (pairEquivFinsupp.hasSum_iff.mpr (hF.hasSum_twoVarEvalAt ht₁ ht₂)).congr_fun fun m ↦ by
      simp [pairEquivFinsupp]
  have hinner (m₂ : ℕ) : HasSum (fun m₁ ↦ F.coeff (pairEquivFinsupp (m₁, m₂)) •
      (t₁ ^ m₁ * t₂ ^ m₂)) ((sliceFst F m₂).evalAt t₁ * t₂ ^ m₂) :=
    ((sliceFst_onOpenDisc hF m₂).hasSum_evalAt ht₁).mul_right (t₂ ^ m₂) |>.congr_fun
      fun m₁ ↦ by simp [sliceFst, smul_eq_mul, mul_assoc]
  have heq : twoVarEvalAt F t₁ t₂ = ∑' m₂ : ℕ, (sliceFst F m₂).evalAt t₁ * t₂ ^ m₂ := by
    rw [← hs_prod.tsum_eq, ← (Equiv.prodComm ℕ ℕ).tsum_eq
      (fun m : ℕ × ℕ ↦ F.coeff (pairEquivFinsupp m) • (t₁ ^ m.1 * t₂ ^ m.2))]
    have hs_swap : Summable fun m : ℕ × ℕ ↦
        F.coeff (pairEquivFinsupp (Equiv.prodComm ℕ ℕ m)) •
          (t₁ ^ (Equiv.prodComm ℕ ℕ m).1 * t₂ ^ (Equiv.prodComm ℕ ℕ m).2) :=
      hs_prod.summable.comp_injective (Equiv.prodComm ℕ ℕ).injective
    rw [hs_swap.tsum_prod' fun m₂ ↦ (hinner m₂).summable]
    exact tsum_congr fun m₂ ↦ (hinner m₂).tsum_eq
  refine heq ▸ (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_).hasSum
  set r₁ : ℝ := max ‖t₁‖ (1 / 2); set r₂ : ℝ := (‖t₂‖ + 1) / 2
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_lt : r₁ < 1 := max_lt ht₁ (by norm_num)
  have hr₂_pos : 0 < r₂ := by have := norm_nonneg t₂; positivity
  have hr₂_lt : r₂ < 1 := by dsimp [r₂]; linarith
  have hlim : Tendsto (fun m₂ : ℕ ↦ F.gaussNorm norm ![r₁, r₂] * (‖t₂‖ / r₂) ^ m₂)
      cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one hr₂_pos).mpr (by dsimp [r₂]; linarith))).const_mul (F.gaussNorm norm ![r₁, r₂])
  refine squeeze_zero_norm (fun m₂ ↦ ?_) hlim
  have hgn := TauCeti.PowerSeries.hasGaussNorm_of_isRestricted
    (PowerSeries.onOpenDisc_iff.mp (sliceFst_onOpenDisc hF m₂) r₁ hr₁_pos hr₁_lt)
  refine (norm_mul_le _ _).trans <| (mul_le_mul (PowerSeries.norm_evalAt_le_gaussNorm hgn
    (le_max_left _ _)) (by rw [norm_pow, ← mul_div_cancel₀ ‖t₂‖ hr₂_pos.ne', mul_pow])
    (by positivity) (PowerSeries.gaussNorm_nonneg norm _ _ norm_nonneg)).trans_eq (by ring)
    |>.trans (mul_le_mul_of_nonneg_right
      (sliceFst_gaussNorm_mul_pow_le hF hr₁_pos hr₁_lt hr₂_pos hr₂_lt m₂) (by positivity))

private lemma sliceFst_fourier_sum_zero {E₁ : Type*} [NontriviallyNormedField E₁]
    [Algebra ℤ_[p] E₁] [IsBoundedSMul ℤ_[p] E₁] [IsUltrametricDist E₁] [CompleteSpace E₁]
    [NormedAlgebra ℚ_[p] E₁]
    {H : MvPowerSeries (Fin 2) E₁} (hH : OnOpenBidisc H) (hHo : IsTwoVarLittleOLogP p H)
    {n₁ : ℕ} {ζ₀₁ : E₁} (hζ₀₁ : IsPrimitiveRoot ζ₀₁ (p ^ n₁))
    (hH_ball : ∀ (n₂ : ℕ) (b₁' b₂' : ℤ_[p]), twoVarEvalBall H hH b₁' b₂' n₁ n₂ = 0)
    (b₁ : ℤ_[p]) (m₂ : ℕ) :
    ∑ ζ₁ ∈ Polynomial.nthRootsFinset (p ^ n₁) (1 : E₁),
      (ζ₁⁻¹) ^ (PadicInt.toZModPow n₁ b₁).val * (sliceFst H m₂).evalAt (ζ₁ - 1) = 0 := by
  let g₂ : PowerSeries E₁ := PowerSeries.mk fun m₂' ↦
    ∑ ζ₁ ∈ nthRootsFinset (p ^ n₁) (1 : E₁),
      (ζ₁⁻¹) ^ (PadicInt.toZModPow n₁ b₁).val * (sliceFst H m₂').evalAt (ζ₁ - 1)
  have hsum_le (h₂ m₂' : ℕ) : ‖g₂.coeff m₂'‖ * TauCeti.amiceRadius p h₂ ^ m₂' ≤
      H.gaussNorm norm ![TauCeti.amiceRadius p n₁, TauCeti.amiceRadius p h₂] := by
    have hr2 : 0 < TauCeti.amiceRadius p h₂ ^ m₂' :=
      pow_pos (TauCeti.amiceRadius_pos (p := p) h₂) _
    refine (le_div_iff₀ hr2).mp ?_
    rw [PowerSeries.coeff_mk]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (div_nonneg (MvPowerSeries.gaussNorm_nonneg norm _ _ norm_nonneg) hr2.le) fun ζ₁ hζ₁S ↦ ?_
    have hnorm : ‖ζ₁‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg ζ₁)
      (pow_pos hp.out.pos n₁).ne').mp (by rw [← norm_pow, mem_nthRoots_pow_eq_one hζ₁S, norm_one])
    have hr_s := TauCeti.PowerSeries.hasGaussNorm_of_isRestricted
      (PowerSeries.onOpenDisc_iff.mp (sliceFst_onOpenDisc hH m₂') _
        (TauCeti.amiceRadius_pos (p := p) n₁) (TauCeti.amiceRadius_lt_one (p := p) n₁))
    rw [norm_mul, norm_pow, norm_inv, hnorm, inv_one, one_pow, one_mul, le_div_iff₀ hr2]
    exact (mul_le_mul_of_nonneg_right (PowerSeries.norm_evalAt_le_gaussNorm hr_s
        (mem_nthRoots_norm_sub_one_lt_amiceRadius hζ₁S).le) hr2.le).trans
      (sliceFst_gaussNorm_mul_pow_le hH (TauCeti.amiceRadius_pos n₁) (TauCeti.amiceRadius_lt_one n₁)
        (TauCeti.amiceRadius_pos h₂) (TauCeti.amiceRadius_lt_one h₂) m₂')
  have hg₂_disc : g₂.OnOpenDisc 1 := by
    rw [PowerSeries.onOpenDisc_iff_forall_hasGaussNorm]; intro r hr hr1
    obtain ⟨h₂, hh₂⟩ :=
      ((TauCeti.tendsto_amiceRadius (p := p)).eventually (Ioi_mem_nhds hr1)).exists
    exact ⟨H.gaussNorm norm ![TauCeti.amiceRadius p n₁, TauCeti.amiceRadius p h₂], by
      rintro _ ⟨m₂', rfl⟩
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hh₂.le m₂')
        (norm_nonneg _)).trans (hsum_le h₂ m₂')⟩
  let ν := TauCeti.LocallyAnalyticDistribution.ofOnOpenDisc p hg₂_disc
  have hν_growth : IsLittleOLogP ν := by
    rw [isLittleOLogP_iff_tendsto_gaussNorm,
      TauCeti.LocallyAnalyticDistribution.amiceTransform_ofOnOpenDisc]
    refine squeeze_zero
      (fun h₂ ↦ div_nonneg (PowerSeries.gaussNorm_nonneg norm _ _ norm_nonneg) (by positivity))
      (fun h₂ ↦ div_le_div_of_nonneg_right (by
        rw [PowerSeries.gaussNorm_eq]
        exact Real.iSup_le (fun m₂' ↦ hsum_le h₂ m₂')
          (MvPowerSeries.gaussNorm_nonneg norm _ _ norm_nonneg))
        (by positivity)) (hHo.2 n₁)
  have hν_ball (n₂ : ℕ) (b₂ : ℤ_[p]) : evalBall ν b₂ n₂ = 0 := by
    let E₂ := CyclotomicField (p ^ n₂) E₁
    have hcharE₁ : CharZero E₁ := charZero_of_injective_ringHom (algebraMap ℚ_[p] E₁).injective
    have hfin₂ : FiniteDimensional E₁ E₂ := IsCyclotomicExtension.finiteDimensional {p ^ n₂} E₁ E₂
    let _ : NontriviallyNormedField E₂ := spectralNorm.nontriviallyNormedField E₁ E₂
    let _ : NormedAlgebra E₁ E₂ := spectralNorm.normedAlgebra E₁ E₂
    let _ : IsUltrametricDist E₂ := ⟨fun x y z ↦ by
      change spectralNorm E₁ E₂ (x - z) ≤
        max (spectralNorm E₁ E₂ (x - y)) (spectralNorm E₁ E₂ (y - z))
      rw [show x - z = (x - y) + (y - z) by ring]
      exact isNonarchimedean_spectralNorm _ _⟩
    let _ : CompleteSpace E₂ := spectralNorm.completeSpace E₁ E₂
    let _ : NormedAlgebra ℚ_[p] E₂ :=
      { (inferInstance : Algebra ℚ_[p] E₂) with
        norm_smul_le := fun r x ↦ by
          rw [← IsScalarTower.algebraMap_smul E₁ r x]
          exact (norm_smul_le (algebraMap ℚ_[p] E₁ r) x).trans_eq (by rw [norm_algebraMap']) }
    let _ : IsBoundedSMul ℤ_[p] E₂ := IsBoundedSMul.of_norm_smul_le fun r x ↦ by
      rw [← IsScalarTower.algebraMap_smul E₁ r x]
      refine (norm_smul_le (algebraMap ℤ_[p] E₁ r) x).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
      rw [Algebra.algebraMap_eq_smul_one]
      simpa using norm_smul_le r (1 : E₁)
    obtain ⟨ζ₀₂, hζ₀₂⟩ := @IsCyclotomicExtension.exists_isPrimitiveRoot {p ^ n₂} E₁ E₂ _ _ _ _
      (p ^ n₂) rfl (pow_pos hp.out.pos n₂).ne'
    let φ : E₁ →+* E₂ := algebraMap E₁ E₂
    let H₂ : MvPowerSeries (Fin 2) E₂ := H.map φ
    have hH₂ : OnOpenBidisc H₂ := hH.map
    have hpos₁ : 0 < p ^ n₁ := pow_pos hp.out.pos n₁
    classical
    have hcard₁ : (nthRootsFinset (p ^ n₁) (1 : E₁)).card = p ^ n₁ := by
      have hdeg := congrArg Polynomial.natDegree (Polynomial.X_pow_sub_one_eq_prod hpos₁ hζ₀₁)
      rw [← map_one Polynomial.C, Polynomial.natDegree_X_pow_sub_C,
        Polynomial.natDegree_prod_of_monic _ _ fun ζ _ ↦ Polynomial.monic_X_sub_C ζ] at hdeg
      simpa using hdeg.symm
    have hcard₂ : (nthRootsFinset (p ^ n₁) (1 : E₂)).card = p ^ n₁ := by
      have hdeg := congrArg Polynomial.natDegree
        (Polynomial.X_pow_sub_one_eq_prod hpos₁ (hζ₀₁.map_of_injective φ.injective))
      rw [← map_one Polynomial.C, Polynomial.natDegree_X_pow_sub_C,
        Polynomial.natDegree_prod_of_monic _ _ fun ζ _ ↦ Polynomial.monic_X_sub_C ζ] at hdeg
      simpa using hdeg.symm
    have himg : (nthRootsFinset (p ^ n₁) (1 : E₁)).image φ = nthRootsFinset (p ^ n₁) (1 : E₂) := by
      refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        rw [mem_nthRootsFinset hpos₁] at hx ⊢
        rw [← map_pow, hx, map_one]
      · rw [Finset.card_image_of_injective _ φ.injective, hcard₁, hcard₂]
    have hnormφ {ζ₁ : E₁} (hζ₁S : ζ₁ ∈ nthRootsFinset (p ^ n₁) (1 : E₁)) : ‖φ ζ₁ - 1‖ < 1 := by
      rw [← map_one φ, ← map_sub]
      change ‖algebraMap E₁ E₂ (ζ₁ - 1)‖ < 1
      rw [norm_algebraMap']
      exact mem_nthRoots_norm_sub_one_lt_one hζ₁S
    have heval_slice_map (m₂' : ℕ) {ζ₁ : E₁}
        (hζ₁S : ζ₁ ∈ nthRootsFinset (p ^ n₁) (1 : E₁)) :
        φ ((sliceFst H m₂').evalAt (ζ₁ - 1)) = (sliceFst H₂ m₂').evalAt (φ ζ₁ - 1) := by
      have hs₁ := ((sliceFst_onOpenDisc hH m₂').hasSum_evalAt
        (mem_nthRoots_norm_sub_one_lt_one hζ₁S)).map φ (continuous_algebraMap E₁ E₂)
      have hs₂ := (sliceFst_onOpenDisc hH₂ m₂').hasSum_evalAt (hnormφ hζ₁S)
      refine hs₁.unique (hs₂.congr_fun fun m₁ ↦ ?_)
      simp [smul_eq_mul, sliceFst, H₂, φ, MvPowerSeries.coeff_map]
    have hg₂_coeff (m₂' : ℕ) : (g₂.map φ).coeff m₂' =
        ∑ ζ₁ ∈ nthRootsFinset (p ^ n₁) (1 : E₁),
          ((φ ζ₁)⁻¹) ^ (PadicInt.toZModPow n₁ b₁).val * (sliceFst H₂ m₂').evalAt (φ ζ₁ - 1) := by
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, map_sum]
      refine Finset.sum_congr rfl fun ζ₁ hζ₁S ↦ ?_
      rw [map_mul, map_pow, map_inv₀, heval_slice_map m₂' hζ₁S]
    have hswap (ζ₂ : E₂) (hζ₂S : ζ₂ ∈ nthRootsFinset (p ^ n₂) (1 : E₂)) :
        (g₂.map φ).evalAt (ζ₂ - 1) = ∑ ζ₁ ∈ nthRootsFinset (p ^ n₁) (1 : E₁),
          ((φ ζ₁)⁻¹) ^ (PadicInt.toZModPow n₁ b₁).val * twoVarEvalAt H₂ (φ ζ₁ - 1) (ζ₂ - 1) :=
      ((onOpenDisc_map_algebraMap (L := E₂) hg₂_disc).hasSum_evalAt
        (mem_nthRoots_norm_sub_one_lt_one hζ₂S)).unique
        ((hasSum_sum fun ζ₁ hζ₁S ↦ (hasSum_evalAt_sliceFst hH₂ (hnormφ hζ₁S)
          (mem_nthRoots_norm_sub_one_lt_one hζ₂S)).const_smul
            (((φ ζ₁)⁻¹) ^ (PadicInt.toZModPow n₁ b₁).val)).congr_fun fun m₂' ↦ by
              simp only [smul_eq_mul]
              change (g₂.map φ).coeff m₂' * (ζ₂ - 1) ^ m₂' = _
              rw [hg₂_coeff m₂', Finset.sum_mul]
              exact Finset.sum_congr rfl fun ζ₁ _ ↦ by ring)
    have hsumE₂ : evalBall (extendDistribution E₂ ν) b₂ n₂ = 0 := by
      rw [evalBall_eq_inv_pow_mul_sum_evalAt_amiceTransform _ b₂ hζ₀₂,
        amiceTransform_extendDistribution,
        TauCeti.LocallyAnalyticDistribution.amiceTransform_ofOnOpenDisc]
      have hdbl :
          ∑ ζ₂ ∈ nthRootsFinset (p ^ n₂) (1 : E₂),
            (ζ₂⁻¹) ^ (PadicInt.toZModPow n₂ b₂).val * (g₂.map φ).evalAt (ζ₂ - 1) =
          ∑ ζ₁ ∈ nthRootsFinset (p ^ n₁) (1 : E₂),
            ∑ ζ₂ ∈ nthRootsFinset (p ^ n₂) (1 : E₂),
              (ζ₁⁻¹) ^ (PadicInt.toZModPow n₁ b₁).val *
                (ζ₂⁻¹) ^ (PadicInt.toZModPow n₂ b₂).val *
                twoVarEvalAt H₂ (ζ₁ - 1) (ζ₂ - 1) := by
        rw [Finset.sum_congr rfl fun ζ₂ hζ₂ ↦ by rw [hswap ζ₂ hζ₂, Finset.mul_sum],
          Finset.sum_comm, ← himg, Finset.sum_image (fun x _ y _ hxy ↦ φ.injective hxy)]
        refine Finset.sum_congr rfl fun ζ₁ _ ↦ Finset.sum_congr rfl fun ζ₂ _ ↦ by ring
      have hballE₂ : twoVarEvalBall H₂ hH₂ b₁ b₂ n₁ n₂ = 0 := by
        rw [twoVarEvalBall_map (K := E₁) (L := E₂) hH, hH_ball n₂ b₁ b₂, map_zero]
      have hinv := twoVarEvalBall_eq_inv_pow_mul_sum hH₂ b₁ b₂
        (hζ₀₁.map_of_injective φ.injective) hζ₀₂
      rw [hballE₂, eq_comm, mul_eq_zero] at hinv
      have hp0 : ((p : E₂) ^ (n₁ + n₂))⁻¹ ≠ 0 := by
        have : CharZero E₂ := charZero_of_injective_ringHom (algebraMap ℚ_[p] E₂).injective
        exact inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))
      rw [hdbl, hinv.resolve_left hp0, mul_zero]
    exact φ.injective (by rwa [← evalBall_extendDistribution (L := E₂) ν b₂ n₂, map_zero])
  have hz := congrArg TauCeti.LocallyAnalyticDistribution.amiceTransform
    (eq_zero_of_isLittleOLogP_of_forall_evalBall_eq_zero hν_growth hν_ball)
  rw [TauCeti.LocallyAnalyticDistribution.amiceTransform_ofOnOpenDisc, map_zero] at hz
  simpa [g₂] using congrArg (PowerSeries.coeff m₂) hz

omit [CompleteSpace K] [NormedAlgebra ℚ_[p] K] in
private lemma isTwoVarLittleOLogP_map_sub {L : Type*} [NontriviallyNormedField L]
    [NormedAlgebra K L] {F G : MvPowerSeries (Fin 2) K} (hF : OnOpenBidisc F)
    (hG : OnOpenBidisc G) (hFo : IsTwoVarLittleOLogP p F) (hGo : IsTwoVarLittleOLogP p G) :
    IsTwoVarLittleOLogP p ((F - G).map (algebraMap K L)) := by
  set H := (F - G).map (algebraMap K L)
  have hle (h₁ h₂ : ℕ) : H.gaussNorm norm ![TauCeti.amiceRadius p h₁, TauCeti.amiceRadius p h₂] ≤
      max (F.gaussNorm norm ![TauCeti.amiceRadius p h₁, TauCeti.amiceRadius p h₂])
        (G.gaussNorm norm ![TauCeti.amiceRadius p h₁, TauCeti.amiceRadius p h₂]) := by
    refine Real.iSup_le (fun d ↦ ?_)
      (le_max_of_le_left (MvPowerSeries.gaussNorm_nonneg norm _ _ norm_nonneg))
    have hsub : ‖H.coeff d‖ ≤ max ‖F.coeff d‖ ‖G.coeff d‖ := by
      have : H.coeff d = algebraMap K L (F.coeff d - G.coeff d) := by
        simp [H, MvPowerSeries.coeff_map]
      rw [this, norm_algebraMap']; exact norm_sub_le_max _ _
    have hdp : 0 ≤ d.prod (![TauCeti.amiceRadius p h₁, TauCeti.amiceRadius p h₂] · ^ ·) :=
      Finset.prod_nonneg fun i _ ↦ pow_nonneg
        (by fin_cases i <;> exact (TauCeti.amiceRadius_pos (p := p) _).le) _
    rcases le_max_iff.mp hsub with hc | hc
    · exact le_max_of_le_left ((mul_le_mul_of_nonneg_right hc hdp).trans
        (MvPowerSeries.le_gaussNorm norm _ F (hF.isRestricted_amice h₁ h₂).hasGaussNorm d))
    · exact le_max_of_le_right ((mul_le_mul_of_nonneg_right hc hdp).trans
        (MvPowerSeries.le_gaussNorm norm _ G (hG.isRestricted_amice h₁ h₂).hasGaussNorm d))
  refine ⟨fun h₂ ↦ squeeze_zero
    (fun h₁ ↦ div_nonneg (MvPowerSeries.gaussNorm_nonneg norm _ _ norm_nonneg) (by positivity))
    (fun h₁ ↦ ?_) (by simpa using (hFo.1 h₂).max (hGo.1 h₂)), fun h₁ ↦ squeeze_zero
    (fun h₂ ↦ div_nonneg (MvPowerSeries.gaussNorm_nonneg norm _ _ norm_nonneg) (by positivity))
    (fun h₂ ↦ ?_) (by simpa using (hFo.2 h₁).max (hGo.2 h₁))⟩ <;>
  · rcases le_max_iff.mp (hle _ _) with h | h
    · exact le_max_of_le_left (div_le_div_of_nonneg_right h (by positivity))
    · exact le_max_of_le_right (div_le_div_of_nonneg_right h (by positivity))

/-- **Bivariate $o(\log_p)$ uniqueness:** if $F, G$ converge on the open unit bidisc, have
growth order $o(\log_p)$, and satisfy `twoVarEvalBall F = twoVarEvalBall G` on all product balls
$(b_1 + p^{n_1}\mathbb{Z}_p) \times (b_2 + p^{n_2}\mathbb{Z}_p)$, then $F = G$. -/
theorem eq_of_isTwoVarLittleOLogP_of_forall_twoVarEvalBall_eq
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
    {F G : MvPowerSeries (Fin 2) K} (hF : OnOpenBidisc F) (hG : OnOpenBidisc G)
    (hFo : IsTwoVarLittleOLogP p F) (hGo : IsTwoVarLittleOLogP p G)
    (hball : ∀ (n₁ n₂ : ℕ) (b₁ b₂ : ℤ_[p]),
      twoVarEvalBall F hF b₁ b₂ n₁ n₂ = twoVarEvalBall G hG b₁ b₂ n₁ n₂) :
    F = G := by
  let H : MvPowerSeries (Fin 2) K := F - G
  have hH : OnOpenBidisc H := hF.sub hG
  have hHo : IsTwoVarLittleOLogP p H := by
    simpa [H] using isTwoVarLittleOLogP_map_sub (L := K) hF hG hFo hGo
  have hH_ball (n₁ n₂ : ℕ) (b₁ b₂ : ℤ_[p]) : twoVarEvalBall H hH b₁ b₂ n₁ n₂ = 0 := by
    change twoVarEvalBall (F - G) (hF.sub hG) b₁ b₂ n₁ n₂ = 0
    rw [twoVarEvalBall_sub hF hG, hball n₁ n₂ b₁ b₂, sub_self]
  have hH_zero (m₁ m₂ : ℕ) : H.coeff (pairEquivFinsupp (m₁, m₂)) = 0 := by
    let μ₁ := TauCeti.LocallyAnalyticDistribution.ofOnOpenDisc p (sliceFst_onOpenDisc hH m₂)
    have hμ₁_growth : IsLittleOLogP μ₁ := by
      rw [isLittleOLogP_iff_tendsto_gaussNorm,
        TauCeti.LocallyAnalyticDistribution.amiceTransform_ofOnOpenDisc]
      have h0_pos : 0 < TauCeti.amiceRadius p 0 ^ m₂ := pow_pos (TauCeti.amiceRadius_pos 0) _
      refine squeeze_zero
        (fun h₁ ↦ div_nonneg (PowerSeries.gaussNorm_nonneg norm _ _ norm_nonneg) (by positivity))
        (fun h₁ ↦ ?_) (by simpa using (hHo.1 0).const_mul (TauCeti.amiceRadius p 0 ^ m₂)⁻¹)
      have hgn := (le_mul_inv_iff₀ h0_pos).mpr (sliceFst_gaussNorm_mul_pow_le hH
        (TauCeti.amiceRadius_pos (p := p) h₁) (TauCeti.amiceRadius_lt_one (p := p) h₁)
        (TauCeti.amiceRadius_pos (p := p) 0) (TauCeti.amiceRadius_lt_one (p := p) 0) m₂)
      simpa only [mul_comm _ (TauCeti.amiceRadius p 0 ^ m₂)⁻¹, mul_div_assoc] using
        div_le_div_of_nonneg_right hgn (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ h₁)
    have hμ₁_ball (n₁ : ℕ) (b₁ : ℤ_[p]) : evalBall μ₁ b₁ n₁ = 0 := by
      let E₁ := CyclotomicField (p ^ n₁) K
      have hcharK : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ_[p] K).injective
      have hfin₁ : FiniteDimensional K E₁ := IsCyclotomicExtension.finiteDimensional {p ^ n₁} K E₁
      let _ : NontriviallyNormedField E₁ := spectralNorm.nontriviallyNormedField K E₁
      let _ : NormedAlgebra K E₁ := spectralNorm.normedAlgebra K E₁
      let _ : IsUltrametricDist E₁ := ⟨fun x y z ↦ by
        change spectralNorm K E₁ (x - z) ≤
          max (spectralNorm K E₁ (x - y)) (spectralNorm K E₁ (y - z))
        rw [show x - z = (x - y) + (y - z) by ring]
        exact isNonarchimedean_spectralNorm _ _⟩
      let _ : CompleteSpace E₁ := spectralNorm.completeSpace K E₁
      let _ : NormedAlgebra ℚ_[p] E₁ :=
        { (inferInstance : Algebra ℚ_[p] E₁) with
          norm_smul_le := fun r x ↦ by
            rw [← IsScalarTower.algebraMap_smul K r x]
            exact (norm_smul_le (algebraMap ℚ_[p] K r) x).trans_eq (by rw [norm_algebraMap']) }
      let _ : IsBoundedSMul ℤ_[p] E₁ := IsBoundedSMul.of_norm_smul_le fun r x ↦ by
        rw [← IsScalarTower.algebraMap_smul K r x]
        refine (norm_smul_le (algebraMap ℤ_[p] K r) x).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
        rw [Algebra.algebraMap_eq_smul_one]
        simpa using norm_smul_le r (1 : K)
      obtain ⟨ζ₀₁, hζ₀₁⟩ := @IsCyclotomicExtension.exists_isPrimitiveRoot {p ^ n₁} K E₁ _ _ _ _
        (p ^ n₁) rfl (pow_pos hp.out.pos n₁).ne'
      let H₁ : MvPowerSeries (Fin 2) E₁ := H.map (algebraMap K E₁)
      have hH₁ : OnOpenBidisc H₁ := hH.map
      have hH₁o : IsTwoVarLittleOLogP p H₁ := by
        simpa [H₁, H, map_sub] using isTwoVarLittleOLogP_map_sub (L := E₁) hF hG hFo hGo
      have hH₁_ball (n₂ : ℕ) (b₁' b₂' : ℤ_[p]) : twoVarEvalBall H₁ hH₁ b₁' b₂' n₁ n₂ = 0 := by
        rw [twoVarEvalBall_map (K := K) (L := E₁) hH, hH_ball, map_zero]
      have hsumE₁ : evalBall (extendDistribution E₁ μ₁) b₁ n₁ = 0 := by
        rw [evalBall_eq_inv_pow_mul_sum_evalAt_amiceTransform _ b₁ hζ₀₁,
          amiceTransform_extendDistribution,
          TauCeti.LocallyAnalyticDistribution.amiceTransform_ofOnOpenDisc]
        have hslice_eq : (sliceFst H m₂).map (algebraMap K E₁) = sliceFst H₁ m₂ := by
          ext m₁'; simp [sliceFst, H₁, MvPowerSeries.coeff_map]
        rw [hslice_eq, sliceFst_fourier_sum_zero hH₁ hH₁o hζ₀₁ hH₁_ball b₁ m₂, mul_zero]
      exact (algebraMap K E₁).injective
        (by rwa [← evalBall_extendDistribution (L := E₁) μ₁ b₁ n₁, map_zero])
    have hf₁ := congrArg TauCeti.LocallyAnalyticDistribution.amiceTransform
      (eq_zero_of_isLittleOLogP_of_forall_evalBall_eq_zero hμ₁_growth hμ₁_ball)
    rw [TauCeti.LocallyAnalyticDistribution.amiceTransform_ofOnOpenDisc, map_zero] at hf₁
    simpa [sliceFst] using congrArg (PowerSeries.coeff m₁) hf₁
  ext d
  have hcd := hH_zero (d 0) (d 1)
  rw [show pairEquivFinsupp (d 0, d 1) = d from pairEquivFinsupp.right_inv d] at hcd
  exact sub_eq_zero.mp hcd

/-- **Characterization of the two-variable Kronecker logarithm distribution matrix (supersingular
case):** any $4 \times 4$ matrix of open-unit-bidisc power series of growth order $o(\log_p)$ whose
product-ball evaluations match the Kronecker chromatic run-length formula equals
`twoVarLogDistributionMatrix`. -/
theorem eq_twoVarLogDistributionMatrix_of_isTwoVarLittleOLogP_of_forall_twoVarEvalBall_eq
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
    {a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ : K}
    (h₁ : IsHeckeRootPair a_p₁ ε₁ p α₁ β₁) (hε₁ : ‖ε₁‖ = 1) (ha₁ : ‖a_p₁‖ < 1)
    (h₂ : IsHeckeRootPair a_p₂ ε₂ p α₂ β₂) (hε₂ : ‖ε₂‖ = 1) (ha₂ : ‖a_p₂‖ < 1)
    {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (MvPowerSeries (Fin 2) K)}
    (hM_disc : ∀ i j, OnOpenBidisc (M i j))
    (hM_growth : ∀ i j, IsTwoVarLittleOLogP p (M i j))
    (hM_ball : ∀ (n₁ n₂ : ℕ) (b₁ b₂ : ℤ_[p]),
      matrixTwoVarEvalBall M hM_disc b₁ b₂ n₁ n₂ =
        (runLengthMatrixProduct a_p₁ ε₁ (zeroRunLengths (padicDigitsList b₁ n₁)) ⊗ₖ
            runLengthMatrixProduct a_p₂ ε₂ (zeroRunLengths (padicDigitsList b₂ n₂))) *
          (rootMatrix a_p₁ ε₁ α₁ β₁ p n₁ ⊗ₖ rootMatrix a_p₂ ε₂ α₂ β₂ p n₂)) :
    M = twoVarLogDistributionMatrix a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p := by
  refine Matrix.ext fun i j ↦ ?_
  have hdisc := onOpenBidisc_twoVarLogDistributionMatrix a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p i j
  have hlog : IsTwoVarLittleOLogP p
      (twoVarLogDistributionMatrix a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p i j) := by
    rw [twoVarLogDistributionMatrix_eq]
    exact isTwoVarLittleOLogP_twoVarLogMatrix h₁ hε₁ ha₁ h₂ hε₂ ha₂ i j
  refine eq_of_isTwoVarLittleOLogP_of_forall_twoVarEvalBall_eq (hM_disc i j) hdisc
    (hM_growth i j) hlog fun n₁ n₂ b₁ b₂ ↦ ?_
  have hL := congrFun (congrFun (hM_ball n₁ n₂ b₁ b₂) i) j
  have hR := congrFun (congrFun (matrixTwoVarEvalBall_twoVarLogDistributionMatrix h₁ hε₁ ha₁
    h₂ hε₂ ha₂ b₁ b₂ n₁ n₂) i) j
  simpa only [matrixTwoVarEvalBall_apply] using hL.trans hR.symm

end TwoVarUniqueness

/-! ### Two-variable Kronecker corollaries and $\mathbb{C}_p$ witness -/

section TwoVarCorollaries

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NontriviallyNormedField K]
  [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedAlgebra ℚ_[p] K]

/-- **Two-variable Observation 1:** if either $b_1$ or $b_2$ has two consecutive nonzero base-$p$
digits among its first $n_1$ (resp. $n_2$) digits, then `matrixTwoVarEvalBall` vanishes. -/
theorem matrixTwoVarEvalBall_twoVarLogDistributionMatrix_eq_zero_of_consecutive_nonzero
    {a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ : K}
    (h₁ : IsHeckeRootPair a_p₁ ε₁ p α₁ β₁) (hε₁ : ‖ε₁‖ = 1) (ha₁ : ‖a_p₁‖ < 1)
    (h₂ : IsHeckeRootPair a_p₂ ε₂ p α₂ β₂) (hε₂ : ‖ε₂‖ = 1) (ha₂ : ‖a_p₂‖ < 1)
    {b₁ b₂ : ℤ_[p]} {n₁ n₂ : ℕ}
    (hconsec : (∃ i, ∃ _ : i + 1 < n₁, padicDigit b₁ i ≠ 0 ∧ padicDigit b₁ (i + 1) ≠ 0) ∨
      (∃ i, ∃ _ : i + 1 < n₂, padicDigit b₂ i ≠ 0 ∧ padicDigit b₂ (i + 1) ≠ 0)) :
    matrixTwoVarEvalBall (twoVarLogDistributionMatrix a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p)
        (onOpenBidisc_twoVarLogDistributionMatrix a_p₁ ε₁ α₁ β₁ a_p₂ ε₂ α₂ β₂ p)
        b₁ b₂ n₁ n₂ = 0 := by
  rw [matrixTwoVarEvalBall_twoVarLogDist_eq_kronecker]
  rcases hconsec with hc₁ | hc₂
  · rw [matrixEvalBall_logDistributionMatrix_eq_zero_of_consecutive_nonzero h₁ hε₁ ha₁ hc₁,
      Matrix.zero_kronecker]
  · rw [matrixEvalBall_logDistributionMatrix_eq_zero_of_consecutive_nonzero h₂ hε₂ ha₂ hc₂,
      Matrix.kronecker_zero]

/-- **Two-variable Observation 2 (parity characterization at $a_{p,1} = a_{p,2} = 0$):**
non-vanishing holds iff each of $b_1$ (up to $n_1$) and $b_2$ (up to $n_2$) has all odd or all even
digits zero. -/
theorem matrixTwoVarEvalBall_twoVarLogDistributionMatrix_of_ap_zero_ne_zero_iff
    {ε₁ α₁ β₁ ε₂ α₂ β₂ : K}
    (h₁ : IsHeckeRootPair (0 : K) ε₁ p α₁ β₁) (hε₁ : ‖ε₁‖ = 1)
    (h₂ : IsHeckeRootPair (0 : K) ε₂ p α₂ β₂) (hε₂ : ‖ε₂‖ = 1) (b₁ b₂ : ℤ_[p]) (n₁ n₂ : ℕ) :
    matrixTwoVarEvalBall (twoVarLogDistributionMatrix (0 : K) ε₁ α₁ β₁ (0 : K) ε₂ α₂ β₂ p)
        (onOpenBidisc_twoVarLogDistributionMatrix (0 : K) ε₁ α₁ β₁ (0 : K) ε₂ α₂ β₂ p)
        b₁ b₂ n₁ n₂ ≠ 0 ↔
      (((∀ i < n₁, Odd i → padicDigit b₁ i = 0) ∨
          (∀ i < n₁, Even i → padicDigit b₁ i = 0)) ∧
        ((∀ i < n₂, Odd i → padicDigit b₂ i = 0) ∨
          (∀ i < n₂, Even i → padicDigit b₂ i = 0))) := by
  rw [matrixTwoVarEvalBall_twoVarLogDist_eq_kronecker,
    ← matrixEvalBall_logDistributionMatrix_of_ap_zero_ne_zero_iff h₁ hε₁ b₁ n₁,
    ← matrixEvalBall_logDistributionMatrix_of_ap_zero_ne_zero_iff h₂ hε₂ b₂ n₂]
  refine ⟨fun hk ↦ ⟨fun hz ↦ hk ?_, fun hz ↦ hk ?_⟩, fun ⟨hM₁, hM₂⟩ hz ↦ ?_⟩
  · rw [hz, Matrix.zero_kronecker]
  · rw [hz, Matrix.kronecker_zero]
  · obtain ⟨i₁, j₁, hij₁⟩ : ∃ i₁ j₁,
        matrixEvalBall (logDistributionMatrix (0 : K) ε₁ α₁ β₁ p) b₁ n₁ i₁ j₁ ≠ 0 := by
      by_contra h; push Not at h; exact hM₁ (Matrix.ext fun i j ↦ h i j)
    obtain ⟨i₂, j₂, hij₂⟩ : ∃ i₂ j₂,
        matrixEvalBall (logDistributionMatrix (0 : K) ε₂ α₂ β₂ p) b₂ n₂ i₂ j₂ ≠ 0 := by
      by_contra h; push Not at h; exact hM₂ (Matrix.ext fun i j ↦ h i j)
    have h0 := congrFun (congrFun hz (i₁, i₂)) (j₁, j₂)
    rw [Matrix.kronecker_apply, Matrix.zero_apply, mul_eq_zero] at h0; exact h0.elim hij₁ hij₂

omit K in
/-- Concrete non-degenerate two-variable supersingular witness over $\mathbb{C}_p$, instantiating
bivariate $o(\log_p)$ growth, Kronecker ball evaluation, characterization, and non-vanishing. -/
theorem exists_twoVar_supersingular_witness_padicComplex :
    ∃ α₁ β₁ α₂ β₂ : ℂ_[p],
      IsHeckeRootPair (0 : ℂ_[p]) 1 p α₁ β₁ ∧ IsHeckeRootPair (0 : ℂ_[p]) 1 p α₂ β₂ ∧
      (∀ i j, IsTwoVarLittleOLogP p
        (twoVarLogMatrix (0 : ℂ_[p]) 1 α₁ β₁ (0 : ℂ_[p]) 1 α₂ β₂ p i j)) ∧
      (∀ (n₁ n₂ : ℕ) (b₁ b₂ : ℤ_[p]),
        matrixTwoVarEvalBall
            (twoVarLogDistributionMatrix (0 : ℂ_[p]) 1 α₁ β₁ (0 : ℂ_[p]) 1 α₂ β₂ p)
            (onOpenBidisc_twoVarLogDistributionMatrix (0 : ℂ_[p]) 1 α₁ β₁ (0 : ℂ_[p]) 1 α₂ β₂ p)
            b₁ b₂ n₁ n₂ =
          (runLengthMatrixProduct (0 : ℂ_[p]) 1 (zeroRunLengths (padicDigitsList b₁ n₁)) ⊗ₖ
              runLengthMatrixProduct (0 : ℂ_[p]) 1 (zeroRunLengths (padicDigitsList b₂ n₂))) *
            (rootMatrix (0 : ℂ_[p]) 1 α₁ β₁ p n₁ ⊗ₖ
              rootMatrix (0 : ℂ_[p]) 1 α₂ β₂ p n₂)) ∧
      matrixTwoVarEvalBall
          (twoVarLogDistributionMatrix (0 : ℂ_[p]) 1 α₁ β₁ (0 : ℂ_[p]) 1 α₂ β₂ p)
          (onOpenBidisc_twoVarLogDistributionMatrix (0 : ℂ_[p]) 1 α₁ β₁ (0 : ℂ_[p]) 1 α₂ β₂ p)
          (1 : ℤ_[p]) (1 : ℤ_[p]) 1 1 ≠ 0 := by
  let Q : (ℂ_[p])[X] := Polynomial.X ^ 2 + Polynomial.C (p : ℂ_[p])
  have hdeg : Q.degree ≠ 0 := by
    have : Q.natDegree = 2 := Polynomial.natDegree_X_pow_add_C
    intro h0; have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le; omega
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root Q hdeg
  have hpair : IsHeckeRootPair (0 : ℂ_[p]) 1 p α (-α) := by
    rw [isHeckeRootPair_iff]
    refine ⟨add_neg_cancel α, ?_⟩
    have hroot : α ^ 2 + (p : ℂ_[p]) = 0 := by simpa [Q] using hα
    calc α * (-α) = -(α ^ 2) := by ring
      _ = (p : ℂ_[p]) := by linear_combination -hroot
      _ = 1 * (p : ℂ_[p]) := (one_mul _).symm
  refine ⟨α, -α, α, -α, hpair, hpair,
    fun i j ↦ isTwoVarLittleOLogP_twoVarLogMatrix hpair norm_one (by simp) hpair norm_one
      (by simp) i j,
    fun n₁ n₂ b₁ b₂ ↦ matrixTwoVarEvalBall_twoVarLogDistributionMatrix hpair norm_one
      (by simp) hpair norm_one (by simp) b₁ b₂ n₁ n₂, ?_⟩
  rw [matrixTwoVarEvalBall_twoVarLogDistributionMatrix_of_ap_zero_ne_zero_iff hpair norm_one
    hpair norm_one 1 1 1 1]
  refine ⟨Or.inl fun i hi hodd ↦ ?_, Or.inl fun i hi hodd ↦ ?_⟩ <;>
    · have : i = 0 := by omega
      subst this; exact absurd hodd Nat.not_odd_zero

end TwoVarCorollaries

end Papers.arxiv_2211_08334

end
