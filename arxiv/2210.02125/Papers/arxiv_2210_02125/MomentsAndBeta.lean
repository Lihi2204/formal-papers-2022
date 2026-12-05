module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Álvarez-Vizoso, Carlos Beltrán,
   Diego Cuevas, Ignacio Santamarıa, Vit Tucek, Gunnar Peters, "Statistical characterization of
   the chordal product determinant of Grassmannian codes", arXiv:2210.02125 (v1),
   https://arxiv.org/abs/2210.02125. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02125.GrassmannianIntegral
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Moments.CompactDeterminacy
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Moments, Beta-Product Distribution, and Optimal Random Codes (`arXiv:2210.02125v1`)

This module formalizes Theorem 1, the Beta moment
matching proof, and Corollary 1 from
Section 1.2 and Section 2 (`Gilbert.tex`) of:
* Javier Álvarez-Vizoso, Carlos Beltrán, Diego Cuevas, Ignacio Santamaría, Vít Tuček, and
  Gunnar Peters, *"Statistical characterization of the chordal product determinant of Grassmannian
  codes"*, `arXiv:2210.02125v1` (2022).

## Main Results

1. **Unitary invariance of the chordal product distribution**:
   `map_chordalProduct_right_eq_basePlane` and `map_chordalProduct_prod_eq_basePlane` prove that
   for any fixed $V_0 \in \mathbb{G}r(M, \mathbb{C}^T)$ and $W \sim \mu_{\mathrm{Gr}}$, as well as
   for an independent pair $(V, W) \sim \mu_{\mathrm{Gr}} \times \mu_{\mathrm{Gr}}$, the law of
   $\mathrm{chordalProduct}(V, W) = \det(I_M - X^H Y Y^H X)$ coincides with the law of
   $\mathrm{chordalProduct}(\mathrm{basePlane}, W)$.
2. **Theorem 1, Part 1**:
   `expected_chordalProduct_rpow` and `expected_chordalProduct_rpow_prod` prove that for $2M \le T$
   (`le_of_two_mul_le`) and any real $p > 2M - T - 1$,
   $$\mathbb{E}_{[X],[Y]\in\mathbb{G}r(M,\mathbb{C}^T)}
     \left[\det(I_M - X^H Y Y^H X)^p\right] =
     \prod_{j=0}^{M-1}
       \frac{\Gamma(T - j)\Gamma(T + p - j - M)}{\Gamma(T - j - M)\Gamma(T + p - j)}.$$
   For integer $p \in \mathbb{N}$, `chordalProductMomentFormula_nat_eq_factorial` establishes the
   paper's factorial ratio formula $D(T)/D(T+p)$ from Section 2 (`Gilbert.tex:285–290`).
3. **Theorem 1, Part 2**:
   `map_chordalProduct_grassmannianHaarProb_eq_betaProductMeasure` and
   `map_chordalProduct_prod_grassmannianHaarProb_eq_betaProductMeasure` prove that for $2M \le T$,
   the random variable $\det(I_M - X^H Y Y^H X)$ has the exact distribution `betaProductMeasure M T`
   of the product $\prod_{i=1}^M x_i$ of $M$ independent Beta random variables
   $x_i \sim \mathrm{Beta}(T - M - i + 1, M)$ (indexed as $j = i - 1 \in \{0, \dots, M-1\}$ with
   parameters $\alpha_j = T - M - j$ and $\beta_j = M$).
4. **Corollary 1 (, Section 1.2 & Section 2)**:
   `expected_chordalProductEnergy_iid` (`le_of_two_mul_add_le`),
   `exists_code_chordalProductEnergy_le`, and
   `exists_code_pepUnionBound_le` compute the exact expected chordal product energy of $K$ i.i.d.
   uniformly distributed codewords and deduce the existence of a Grassmannian code of size $K$
   satisfying the high-SNR PEP union bound.
-/

@[expose] public section

namespace Papers.arxiv_2210_02125

open MeasureTheory ProbabilityTheory Filter Complex Matrix Submodule Module TauCeti
open TauCeti.finiteGrassmannian TauCeti.Probability
open scoped Matrix MatrixOrder ComplexOrder ENNReal RealInnerProductSpace

noncomputable section

variable {M T : ℕ}

/-! ### 1. Unitary Invariance of the Law of the Chordal Product -/

/-- By left-unitary invariance of `chordalProduct` and `grassmannianHaarProb`, the distribution of
`chordalProduct V₀ W` for $W \sim \mu_{\mathrm{Gr}}$ is independent of the reference plane
$V_0 \in \mathbb{G}r(M, \mathbb{C}^T)$ and equals that for $V_0 = \mathrm{basePlane}$. -/
theorem map_chordalProduct_right_eq_basePlane (hM : M ≤ T)
    (V₀ : finiteGrassmannian ℂ M T) :
    (grassmannianHaarProb hM).map (fun W ↦ chordalProduct V₀ W) =
      (grassmannianHaarProb hM).map (fun W ↦ chordalProduct (basePlane ℂ hM) W) := by
  obtain ⟨g, rfl⟩ := unitaryGroup_smul_basePlane_surjective hM V₀
  have hmp := measurePreserving_unitary_smul_grassmannianHaarProb hM g
  have hmeas : Measurable fun W : finiteGrassmannian ℂ M T ↦
      chordalProduct (g • basePlane ℂ hM) W :=
    (continuous_chordalProduct.comp (continuous_const.prodMk continuous_id)).measurable
  have hsmul_meas : Measurable fun W : finiteGrassmannian ℂ M T ↦ g • W :=
    (continuous_const.smul continuous_id).measurable
  conv_lhs => rw [← hmp.map_eq]
  rw [Measure.map_map hmeas hsmul_meas]
  have hcomp : ((fun W ↦ chordalProduct (g • basePlane ℂ hM) W) ∘ fun W ↦ g • W) =
      fun W ↦ chordalProduct (basePlane ℂ hM) W :=
    funext fun W ↦ chordalProduct_unitary_smul g (basePlane ℂ hM) W
  rw [hcomp]

/-- The law of `chordalProduct V W` under two independent Haar-random subspaces
$(V, W) \sim \mu_{\mathrm{Gr}} \times \mu_{\mathrm{Gr}}$ coincides with the law of
`chordalProduct (basePlane ℂ hM) W` under $W \sim \mu_{\mathrm{Gr}}$. -/
theorem map_chordalProduct_prod_eq_basePlane (hM : M ≤ T) :
    ((grassmannianHaarProb hM).prod (grassmannianHaarProb hM)).map
        (fun p : finiteGrassmannian ℂ M T × finiteGrassmannian ℂ M T ↦
          chordalProduct p.1 p.2) =
      (grassmannianHaarProb hM).map (fun W ↦ chordalProduct (basePlane ℂ hM) W) := by
  let μ := grassmannianHaarProb hM
  have hmeas_prod : Measurable fun p : finiteGrassmannian ℂ M T × finiteGrassmannian ℂ M T ↦
      chordalProduct p.1 p.2 :=
    continuous_chordalProduct.measurable
  have hmeas_right : ∀ V : finiteGrassmannian ℂ M T,
      Measurable fun W ↦ chordalProduct V W := fun V ↦
    (continuous_chordalProduct.comp (continuous_const.prodMk continuous_id)).measurable
  ext s hs
  rw [Measure.map_apply hmeas_prod hs, Measure.prod_apply (hmeas_prod hs)]
  have hslice : ∀ V : finiteGrassmannian ℂ M T,
      μ (Prod.mk V ⁻¹' ((fun p : finiteGrassmannian ℂ M T × finiteGrassmannian ℂ M T ↦
        chordalProduct p.1 p.2) ⁻¹' s)) =
      (μ.map (fun W ↦ chordalProduct (basePlane ℂ hM) W)) s := fun V ↦ by
    change μ ((fun W ↦ chordalProduct V W) ⁻¹' s) = _
    rw [← Measure.map_apply (hmeas_right V) hs, map_chordalProduct_right_eq_basePlane hM V]
  rw [lintegral_congr hslice, lintegral_const, measure_univ, mul_one]

/-! ### 2. Closed-Form Moment Formula (Theorem 1 Part 1, ) -/

theorem le_of_two_mul_le {M T : ℕ} (h2M : 2 * M ≤ T) : M ≤ T := by omega

/-- The closed-form $p$-th moment formula for the chordal product determinant on
$\mathbb{G}r(M, \mathbb{C}^T)$:
$$\prod_{j=0}^{M-1} \frac{\Gamma(T - j)\Gamma(T + p - j - M)}{\Gamma(T - j - M)\Gamma(T + p - j)}.$$
-/
def chordalProductMomentFormula (M T : ℕ) (p : ℝ) : ℝ :=
  ∏ j ∈ Finset.range M,
    (Real.Gamma (T - j : ℕ) * Real.Gamma ((T - M - j : ℕ) + p)) /
      (Real.Gamma (T - M - j : ℕ) * Real.Gamma ((T - j : ℕ) + p))

theorem chordalProductMomentFormula_def (M T : ℕ) (p : ℝ) :
    chordalProductMomentFormula M T p =
      ∏ j ∈ Finset.range M,
        (Real.Gamma (T - j : ℕ) * Real.Gamma ((T - M - j : ℕ) + p)) /
          (Real.Gamma (T - M - j : ℕ) * Real.Gamma ((T - j : ℕ) + p)) := rfl

theorem chordalProductMomentFormula_pos {M T : ℕ} (h2M : 2 * M ≤ T)
    {p : ℝ} (hp : (2 * M : ℝ) - T - 1 < p) :
    0 < chordalProductMomentFormula M T p := by
  unfold chordalProductMomentFormula
  refine Finset.prod_pos fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hTj : (0 : ℝ) < (T - j : ℕ) := Nat.cast_pos.mpr (by omega)
  have hTMj : (0 : ℝ) < (T - M - j : ℕ) := Nat.cast_pos.mpr (by omega)
  have hTMjp : (0 : ℝ) < (T - M - j : ℕ) + p := by
    have hle : (T - 2 * M + 1 : ℝ) ≤ (T - M - j : ℕ) := by
      have hnat : T - 2 * M + 1 ≤ T - M - j := by omega
      have h1 : ((T - 2 * M + 1 : ℕ) : ℝ) = (T : ℝ) - 2 * M + 1 := by
        rw [Nat.cast_add, Nat.cast_sub h2M, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      linarith [(Nat.cast_le (α := ℝ)).mpr hnat]
    linarith
  have hTjp : (0 : ℝ) < (T - j : ℕ) + p := by
    have hle : ((T - M - j : ℕ) : ℝ) ≤ (T - j : ℕ) := Nat.cast_le.mpr (by omega)
    linarith
  exact div_pos
    (mul_pos (Real.Gamma_pos_of_pos hTj) (Real.Gamma_pos_of_pos hTMjp))
    (mul_pos (Real.Gamma_pos_of_pos hTMj) (Real.Gamma_pos_of_pos hTjp))

/-- For integer $p \in \mathbb{N}$ and $2M \le T$, `chordalProductMomentFormula M T p` simplifies to
the factorial quotient
$$\prod_{j=0}^{M-1} \frac{(T - 1 - j)! (T + p - M - 1 - j)!}{(T - M - 1 - j)! (T + p - 1 - j)!}.$$
-/
theorem chordalProductMomentFormula_nat_eq_factorial {M T : ℕ} (h2M : 2 * M ≤ T) (p : ℕ) :
    chordalProductMomentFormula M T (p : ℝ) =
      ∏ j ∈ Finset.range M,
        (((T - 1 - j).factorial : ℝ) * ((T + p - M - 1 - j).factorial : ℝ)) /
          (((T - M - 1 - j).factorial : ℝ) * ((T + p - 1 - j).factorial : ℝ)) := by
  unfold chordalProductMomentFormula
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have h1 : ((T - j : ℕ) : ℝ) = ((T - 1 - j : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : T - j = (T - 1 - j) + 1)
  have h2 : ((T - M - j : ℕ) : ℝ) + (p : ℝ) = ((T + p - M - 1 - j : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : (T - M - j) + p = (T + p - M - 1 - j) + 1)
  have h3 : ((T - M - j : ℕ) : ℝ) = ((T - M - 1 - j : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : T - M - j = (T - M - 1 - j) + 1)
  have h4 : ((T - j : ℕ) : ℝ) + (p : ℝ) = ((T + p - 1 - j : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : (T - j) + p = (T + p - 1 - j) + 1)
  rw [h2, h4, h1, h3, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]

/-- Lebesgue `ℝ≥0∞` integral formula for the $p$-th moment of `chordalProduct V₀ W`. -/
theorem lintegral_chordalProduct_rpow_eq {M T : ℕ} (h2M : 2 * M ≤ T)
    (V₀ : finiteGrassmannian ℂ M T) {p : ℝ} (hp : (2 * M : ℝ) - T - 1 < p) :
    ∫⁻ W : finiteGrassmannian ℂ M T,
        ENNReal.ofReal ((chordalProduct V₀ W) ^ p)
        ∂(grassmannianHaarProb (le_of_two_mul_le h2M)) =
      ENNReal.ofReal (chordalProductMomentFormula M T p) := by
  have hM : M ≤ T := le_of_two_mul_le h2M
  have hmeas_cp : ∀ V : finiteGrassmannian ℂ M T,
      Measurable fun W ↦ chordalProduct V W := fun V ↦
    (continuous_chordalProduct.comp (continuous_const.prodMk continuous_id)).measurable
  have hmeas_rpow : Measurable fun x : ℝ ↦ ENNReal.ofReal (x ^ p) :=
    (measurable_id.pow_const p).ennreal_ofReal
  rw [← lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ p)) hmeas_rpow (hmeas_cp V₀),
    map_chordalProduct_right_eq_basePlane hM V₀,
    lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ p)) hmeas_rpow (hmeas_cp (basePlane ℂ hM)),
    lintegral_grassmannianHaarProb_eq_affineChart hM
      (f := fun W ↦ ENNReal.ofReal ((chordalProduct (basePlane ℂ hM) W) ^ p))
      (hmeas_rpow.comp (hmeas_cp (basePlane ℂ hM)))]
  have hchart_eq : ∀ tildeA : Matrix (Fin (T - M)) (Fin M) ℂ,
      ENNReal.ofReal ((chordalProduct (basePlane ℂ hM) (affineChartGrassmannian hM tildeA)) ^ p) *
        ENNReal.ofReal (((1 + tildeAᴴ * tildeA).det.re) ^ (-(T : ℝ))) =
      ENNReal.ofReal
        ((((tildeAᴴ * tildeA).det.re) ^ p) *
          (((1 + tildeAᴴ * tildeA).det.re) ^ (-(T + p)))) := fun tildeA ↦ by
    have hA_nonneg : 0 ≤ (tildeAᴴ * tildeA).det.re := by
      rw [← gram_col_eq_conjTranspose_mul_self, ← exteriorPower.norm_ιMulti_sq_complex]
      positivity
    have hS_pos : 0 < (1 + tildeAᴴ * tildeA).det.re :=
      (Complex.pos_iff.mp (posDef_one_add_conjTranspose_mul_self tildeA).det_pos).1
    rw [chordalProduct_basePlane_affineChartGrassmannian hM tildeA,
      Real.div_rpow hA_nonneg hS_pos.le,
      div_eq_mul_inv, ← Real.rpow_neg hS_pos.le,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hA_nonneg p)
        (Real.rpow_nonneg hS_pos.le (-p))),
      mul_assoc, ← Real.rpow_add hS_pos]
    congr 3; ring
  simp_rw [hchart_eq, lintegral_det_div_det_one_add_rpow h2M hp]
  unfold chordalProductMomentFormula
  rw [ENNReal.ofReal_prod_of_nonneg]
  intro j hj
  rw [Finset.mem_range] at hj
  have hTj : (0 : ℝ) < (T - j : ℕ) := Nat.cast_pos.mpr (by omega)
  have hTMj : (0 : ℝ) < (T - M - j : ℕ) := Nat.cast_pos.mpr (by omega)
  have hTMjp : (0 : ℝ) < (T - M - j : ℕ) + p := by
    have hle : (T - 2 * M + 1 : ℝ) ≤ (T - M - j : ℕ) := by
      have hnat : T - 2 * M + 1 ≤ T - M - j := by omega
      have h1 : ((T - 2 * M + 1 : ℕ) : ℝ) = (T : ℝ) - 2 * M + 1 := by
        rw [Nat.cast_add, Nat.cast_sub h2M, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      linarith [(Nat.cast_le (α := ℝ)).mpr hnat]
    linarith
  have hTjp : (0 : ℝ) < (T - j : ℕ) + p := by
    have hle : ((T - M - j : ℕ) : ℝ) ≤ (T - j : ℕ) := Nat.cast_le.mpr (by omega)
    linarith
  exact (div_pos
    (mul_pos (Real.Gamma_pos_of_pos hTj) (Real.Gamma_pos_of_pos hTMjp))
    (mul_pos (Real.Gamma_pos_of_pos hTMj) (Real.Gamma_pos_of_pos hTjp))).le

/-- Integrability of `(chordalProduct V₀ W) ^ p` under $W \sim \mu_{\mathrm{Gr}}$ for
$2M \le T$ and $p > 2M - T - 1$. -/
theorem integrable_chordalProduct_rpow {M T : ℕ} (h2M : 2 * M ≤ T)
    (V₀ : finiteGrassmannian ℂ M T) {p : ℝ} (hp : (2 * M : ℝ) - T - 1 < p) :
    Integrable (fun W ↦ (chordalProduct V₀ W) ^ p)
      (grassmannianHaarProb (le_of_two_mul_le h2M)) := by
  have hmeas : Measurable fun W ↦ (chordalProduct V₀ W) ^ p :=
    ((continuous_chordalProduct.comp
      (continuous_const.prodMk continuous_id)).measurable).pow_const p
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun W ↦
    Real.rpow_nonneg (chordalProduct_nonneg V₀ W) p),
    lintegral_chordalProduct_rpow_eq h2M V₀ hp]
  exact ENNReal.ofReal_lt_top

/-- For $2M \le T$, any fixed reference subspace $V_0 \in \mathbb{G}r(M, \mathbb{C}^T)$, and any
real $p > 2M - T - 1$,
$$\mathbb{E}_{[Y]\in\mathbb{G}r(M,\mathbb{C}^T)}\left[\det(I_M - X_0^H Y Y^H X_0)^p\right] =
\prod_{j=0}^{M-1} \frac{\Gamma(T - j)\Gamma(T + p - j - M)}{\Gamma(T - j - M)\Gamma(T + p - j)}.$$
-/
theorem expected_chordalProduct_rpow {M T : ℕ} (h2M : 2 * M ≤ T)
    (V₀ : finiteGrassmannian ℂ M T) {p : ℝ} (hp : (2 * M : ℝ) - T - 1 < p) :
    ∫ W : finiteGrassmannian ℂ M T,
        (chordalProduct V₀ W) ^ p ∂(grassmannianHaarProb (le_of_two_mul_le h2M)) =
      chordalProductMomentFormula M T p := by
  have hint := integrable_chordalProduct_rpow h2M V₀ hp
  have hnn : 0 ≤ᵐ[grassmannianHaarProb (le_of_two_mul_le h2M)] fun W ↦ (chordalProduct V₀ W) ^ p :=
    Eventually.of_forall fun W ↦ Real.rpow_nonneg (chordalProduct_nonneg V₀ W) p
  have h1 := ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [lintegral_chordalProduct_rpow_eq h2M V₀ hp] at h1
  exact (ENNReal.toReal_ofReal (integral_nonneg fun W ↦
    Real.rpow_nonneg (chordalProduct_nonneg V₀ W) p)).symm.trans
    ((congrArg ENNReal.toReal h1).trans
      (ENNReal.toReal_ofReal (chordalProductMomentFormula_pos h2M hp).le))

/-- Integrability of `(chordalProduct q.1 q.2) ^ p` under the product Haar measure
$\mu_{\mathrm{Gr}} \times \mu_{\mathrm{Gr}}$ for $2M \le T$ and $p > 2M - T - 1$. -/
theorem integrable_chordalProduct_rpow_prod {M T : ℕ} (h2M : 2 * M ≤ T)
    {p : ℝ} (hp : (2 * M : ℝ) - T - 1 < p) :
    Integrable
      (fun q : finiteGrassmannian ℂ M T × finiteGrassmannian ℂ M T ↦ (chordalProduct q.1 q.2) ^ p)
      ((grassmannianHaarProb (le_of_two_mul_le h2M)).prod
        (grassmannianHaarProb (le_of_two_mul_le h2M))) := by
  have hcp_base_meas : Measurable fun W : finiteGrassmannian ℂ M T ↦
      chordalProduct (basePlane ℂ (le_of_two_mul_le h2M)) W :=
    (continuous_chordalProduct.comp (continuous_const.prodMk continuous_id)).measurable
  have hrpow_aemeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ p)
      ((grassmannianHaarProb (le_of_two_mul_le h2M)).map
        (fun W ↦ chordalProduct (basePlane ℂ (le_of_two_mul_le h2M)) W)) :=
    ((measurable_id.pow_const p).aestronglyMeasurable)
  have hint_map : Integrable (fun x : ℝ ↦ x ^ p)
      ((grassmannianHaarProb (le_of_two_mul_le h2M)).map
        (fun W ↦ chordalProduct (basePlane ℂ (le_of_two_mul_le h2M)) W)) :=
    (integrable_map_measure hrpow_aemeas hcp_base_meas.aemeasurable).mpr
      (integrable_chordalProduct_rpow h2M (basePlane ℂ (le_of_two_mul_le h2M)) hp)
  rw [← map_chordalProduct_prod_eq_basePlane (le_of_two_mul_le h2M)] at hint_map
  exact (integrable_map_measure ((measurable_id.pow_const p).aestronglyMeasurable)
    continuous_chordalProduct.measurable.aemeasurable).mp hint_map

/-- For $2M \le T$ and any real $p > 2M - T - 1$, under two independent uniformly distributed
Grassmannian subspaces $(V, W) \sim \mu_{\mathrm{Gr}} \times \mu_{\mathrm{Gr}}$,
$$\mathbb{E}_{[X],[Y]\in\mathbb{G}r(M,\mathbb{C}^T)}\left[\det(I_M - X^H Y Y^H X)^p\right] =
\prod_{j=0}^{M-1} \frac{\Gamma(T - j)\Gamma(T + p - j - M)}{\Gamma(T - j - M)\Gamma(T + p - j)}.$$
-/
theorem expected_chordalProduct_rpow_prod {M T : ℕ} (h2M : 2 * M ≤ T)
    {p : ℝ} (hp : (2 * M : ℝ) - T - 1 < p) :
    ∫ q : finiteGrassmannian ℂ M T × finiteGrassmannian ℂ M T,
        (chordalProduct q.1 q.2) ^ p
        ∂((grassmannianHaarProb (le_of_two_mul_le h2M)).prod
          (grassmannianHaarProb (le_of_two_mul_le h2M))) =
      chordalProductMomentFormula M T p := by
  have hcp_base_meas : Measurable fun W : finiteGrassmannian ℂ M T ↦
      chordalProduct (basePlane ℂ (le_of_two_mul_le h2M)) W :=
    (continuous_chordalProduct.comp (continuous_const.prodMk continuous_id)).measurable
  rw [← integral_map (f := fun x : ℝ ↦ x ^ p) continuous_chordalProduct.measurable.aemeasurable
      ((measurable_id.pow_const p).aestronglyMeasurable),
    map_chordalProduct_prod_eq_basePlane (le_of_two_mul_le h2M),
    integral_map (f := fun x : ℝ ↦ x ^ p) hcp_base_meas.aemeasurable
      ((measurable_id.pow_const p).aestronglyMeasurable),
    expected_chordalProduct_rpow h2M (basePlane ℂ (le_of_two_mul_le h2M)) hp]

/-! ### 3. Beta Distribution Moments and Theorem 1 Part 2 -/

/-- **Beta distribution real-power moment formula**:
for $\alpha, \beta > 0$ and $p > -\alpha$, if $x \sim \mathrm{Beta}(\alpha, \beta)$, then
$$\mathbb{E}[x^p] = \frac{\Gamma(\alpha + \beta)\Gamma(\alpha + p)}
{\Gamma(\alpha)\Gamma(\alpha + \beta + p)}.$$ -/
theorem integral_rpow_betaMeasure_eq {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : -α < p) :
    ∫ x, x ^ p ∂(ProbabilityTheory.betaMeasure α β) =
      (Real.Gamma (α + β) * Real.Gamma (α + p)) /
        (Real.Gamma α * Real.Gamma (α + β + p)) := by
  have hαp : 0 < α + p := by linarith
  have hβ0 : 0 < β + (0 : ℝ) := by simpa using hβ
  have h1 := integral_rpow_mul_one_sub_rpow_betaMeasure (q := p) (s := 0) hα hβ hαp hβ0
  simp only [Real.rpow_zero, mul_one, add_zero] at h1
  have hadd : α + p + β = α + β + p := by ring
  rw [h1, beta, beta, hadd]
  have hGα := (Real.Gamma_pos_of_pos hα).ne'
  have hGβ := (Real.Gamma_pos_of_pos hβ).ne'
  have hGαβ := (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne'
  have hGαp := (Real.Gamma_pos_of_pos hαp).ne'
  have hGαβp := (Real.Gamma_pos_of_pos (hadd ▸ add_pos hαp hβ)).ne'
  field_simp

/-- The distribution on $\mathbb{R}$ of the product $\prod_{i=1}^M x_i$ of $M$ independent Beta
random variables $x_i \sim \mathrm{Beta}(T - M - i + 1, M)$. -/
def betaProductMeasure (M T : ℕ) : Measure ℝ :=
  (Measure.pi fun j : Fin M ↦
    ProbabilityTheory.betaMeasure ((T - M - j.1 : ℕ) : ℝ) (M : ℝ)).map
    (fun x : Fin M → ℝ ↦ ∏ j : Fin M, x j)

theorem betaProductMeasure_def (M T : ℕ) :
    betaProductMeasure M T =
      (Measure.pi fun j : Fin M ↦
        ProbabilityTheory.betaMeasure ((T - M - j.1 : ℕ) : ℝ) (M : ℝ)).map
        (fun x : Fin M → ℝ ↦ ∏ j : Fin M, x j) := rfl

theorem isProbabilityMeasure_betaProductMeasure {M T : ℕ} (h2M : 2 * M ≤ T) :
    IsProbabilityMeasure (betaProductMeasure M T) := by
  have : ∀ j : Fin M,
      IsProbabilityMeasure (ProbabilityTheory.betaMeasure ((T - M - j.1 : ℕ) : ℝ) (M : ℝ)) :=
    fun j ↦ isProbabilityMeasureBeta
      (Nat.cast_pos.mpr (by have := j.2; omega))
      (Nat.cast_pos.mpr (by have := j.2; omega))
  unfold betaProductMeasure
  exact (Measure.isProbabilityMeasure_map_iff
    (Finset.measurable_prod Finset.univ fun j _ ↦ measurable_pi_apply j).aemeasurable).2
    inferInstance

/-- The $n$-th moment of `betaProductMeasure M T` for $n \in \mathbb{N}$ and $2M \le T$ equals
`chordalProductMomentFormula M T n`. -/
theorem integral_pow_betaProductMeasure {M T : ℕ} (h2M : 2 * M ≤ T) (n : ℕ) :
    ∫ y : ℝ, y ^ n ∂(betaProductMeasure M T) =
      chordalProductMomentFormula M T (n : ℝ) := by
  let μ_j : Fin M → Measure ℝ := fun j ↦
    ProbabilityTheory.betaMeasure ((T - M - j.1 : ℕ) : ℝ) (M : ℝ)
  have : ∀ j : Fin M, IsProbabilityMeasure (μ_j j) := fun j ↦
    isProbabilityMeasureBeta
      (Nat.cast_pos.mpr (by have := j.2; omega))
      (Nat.cast_pos.mpr (by have := j.2; omega))
  have hprod_meas : Measurable fun x : Fin M → ℝ ↦ ∏ j : Fin M, x j :=
    Finset.measurable_prod Finset.univ fun j _ ↦ measurable_pi_apply j
  unfold betaProductMeasure chordalProductMomentFormula
  rw [integral_map (f := fun y : ℝ ↦ y ^ n) hprod_meas.aemeasurable
    ((continuous_id.pow n).measurable.aestronglyMeasurable)]
  simp_rw [← Finset.prod_pow]
  rw [integral_fintype_prod_eq_prod (fun j (x : ℝ) ↦ x ^ n),
    ← Fin.prod_univ_eq_prod_range
      (fun j ↦ (Real.Gamma (T - j : ℕ) * Real.Gamma ((T - M - j : ℕ) + (n : ℝ))) /
        (Real.Gamma (T - M - j : ℕ) * Real.Gamma ((T - j : ℕ) + (n : ℝ)))) M]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hα : (0 : ℝ) < ((T - M - j.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := j.2; omega)
  have hβ : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by have := j.2; omega)
  rw [integral_pow_betaMeasure hα hβ n]
  have hsum : ((T - M - j.1 : ℕ) : ℝ) + (M : ℝ) = (T - j.1 : ℕ) := by
    exact_mod_cast (by have := j.2; omega : (T - M - j.1) + M = T - j.1)
  rw [hsum, mul_comm (Real.Gamma (((T - M - j.1 : ℕ) : ℝ) + (n : ℝ)))]

/-- For $2M \le T$ and any fixed reference plane $V_0 \in \mathbb{G}r(M, \mathbb{C}^T)$, under
$W \sim \mu_{\mathrm{Gr}}$, the chordal product determinant $\det(I_M - X_0^H Y Y^H X_0)$ is
distributed as the product $\prod_{i=1}^M x_i$ of $M$ independent Beta random variables
$x_i \sim \mathrm{Beta}(T - M - i + 1, M)$ (`betaProductMeasure M T`). -/
theorem map_chordalProduct_grassmannianHaarProb_eq_betaProductMeasure
    {M T : ℕ} (h2M : 2 * M ≤ T) (V₀ : finiteGrassmannian ℂ M T) :
    (grassmannianHaarProb (le_of_two_mul_le h2M)).map (fun W ↦ chordalProduct V₀ W) =
      betaProductMeasure M T := by
  let hM : M ≤ T := le_of_two_mul_le h2M
  let μ_cp := (grassmannianHaarProb hM).map (fun W ↦ chordalProduct V₀ W)
  have hcp_meas : Measurable fun W : finiteGrassmannian ℂ M T ↦ chordalProduct V₀ W :=
    (continuous_chordalProduct.comp (continuous_const.prodMk continuous_id)).measurable
  have : IsProbabilityMeasure μ_cp :=
    (Measure.isProbabilityMeasure_map_iff hcp_meas.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (betaProductMeasure M T) :=
    isProbabilityMeasure_betaProductMeasure h2M
  refine TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support
    (K := Set.Icc (0 : ℝ) 1) isCompact_Icc (μ := μ_cp) (ν := betaProductMeasure M T) ?_ ?_ ?_
  · rw [Measure.map_apply hcp_meas measurableSet_Icc.compl,
      measure_eq_zero_iff_ae_notMem]
    exact Eventually.of_forall fun W hW ↦ hW (chordalProduct_mem_Icc V₀ W)
  · let μ_j : Fin M → Measure ℝ := fun j ↦
      ProbabilityTheory.betaMeasure ((T - M - j.1 : ℕ) : ℝ) (M : ℝ)
    have : ∀ j : Fin M, IsProbabilityMeasure (μ_j j) := fun j ↦
      isProbabilityMeasureBeta
        (Nat.cast_pos.mpr (by have := j.2; omega))
        (Nat.cast_pos.mpr (by have := j.2; omega))
    have hprod_meas : Measurable fun x : Fin M → ℝ ↦ ∏ j : Fin M, x j :=
      Finset.measurable_prod Finset.univ fun j _ ↦ measurable_pi_apply j
    unfold betaProductMeasure
    rw [Measure.map_apply hprod_meas measurableSet_Icc.compl,
      measure_eq_zero_iff_ae_notMem]
    have hae_coord : ∀ j : Fin M, ∀ᵐ x : Fin M → ℝ ∂Measure.pi μ_j,
        x j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
      (measurePreserving_eval μ_j j).quasiMeasurePreserving.ae
        (ae_mem_Icc_betaMeasure ((T - M - j.1 : ℕ) : ℝ) (M : ℝ))
    have hae_all : ∀ᵐ x : Fin M → ℝ ∂Measure.pi μ_j,
        ∀ j : Fin M, x j ∈ Set.Icc (0 : ℝ) 1 :=
      ae_all_iff.mpr hae_coord
    filter_upwards [hae_all] with x hx hnot
    refine hnot ⟨Finset.prod_nonneg fun j _ ↦ (hx j).1, ?_⟩
    exact Finset.prod_le_one₀ (fun j _ ↦ (hx j).1) (fun j _ ↦ (hx j).2)
  · intro n
    dsimp only [μ_cp]
    rw [integral_map (f := fun y : ℝ ↦ y ^ n) hcp_meas.aemeasurable
        ((continuous_id.pow n).measurable.aestronglyMeasurable),
      integral_pow_betaProductMeasure h2M n]
    have hpow : (fun W : finiteGrassmannian ℂ M T ↦ (chordalProduct V₀ W) ^ n) =
        fun W ↦ (chordalProduct V₀ W) ^ (n : ℝ) :=
      funext fun W ↦ (Real.rpow_natCast _ n).symm
    have hn_cond : (2 * M : ℝ) - T - 1 < (n : ℝ) := by
      have h1 : (2 * M : ℝ) - T ≤ 0 := by
        have : (2 * M : ℝ) ≤ T := by exact_mod_cast h2M
        linarith
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [hpow, expected_chordalProduct_rpow h2M V₀ hn_cond]

/-- For $2M \le T$, under two independent uniformly distributed subspaces
$(V, W) \sim \mu_{\mathrm{Gr}} \times \mu_{\mathrm{Gr}}$, the chordal product determinant
$\det(I_M - X^H Y Y^H X)$ has distribution `betaProductMeasure M T`. -/
theorem map_chordalProduct_prod_grassmannianHaarProb_eq_betaProductMeasure
    {M T : ℕ} (h2M : 2 * M ≤ T) :
    ((grassmannianHaarProb (le_of_two_mul_le h2M)).prod
      (grassmannianHaarProb (le_of_two_mul_le h2M))).map
        (fun q : finiteGrassmannian ℂ M T × finiteGrassmannian ℂ M T ↦
          chordalProduct q.1 q.2) =
      betaProductMeasure M T := by
  let hM : M ≤ T := le_of_two_mul_le h2M
  rw [map_chordalProduct_prod_eq_basePlane hM,
    map_chordalProduct_grassmannianHaarProb_eq_betaProductMeasure h2M (basePlane ℂ hM)]

private noncomputable abbrev betaCoordMeasure (M T : ℕ) (j : Fin M) : Measure ℝ :=
  ProbabilityTheory.betaMeasure ((T - M - j.1 : ℕ) : ℝ) (M : ℝ)

private lemma isProbabilityMeasure_betaCoordMeasure {M T : ℕ} (h2M : 2 * M ≤ T) (j : Fin M) :
    IsProbabilityMeasure (betaCoordMeasure M T j) :=
  isProbabilityMeasureBeta
    (Nat.cast_pos.mpr (by have := j.2; omega))
    (Nat.cast_pos.mpr (by have := j.2; omega))

private lemma measurable_prod_fin (M : ℕ) :
    Measurable fun x : Fin M → ℝ ↦ ∏ j : Fin M, x j :=
  Finset.measurable_prod Finset.univ fun j _ ↦ measurable_pi_apply j

/-- Almost every sample of `betaProductMeasure M T` for $1 \le M$ and $2M \le T$ lies in $(0, 1)$.
-/
theorem ae_mem_Ioo_betaProductMeasure {M T : ℕ} (hM : 1 ≤ M) (h2M : 2 * M ≤ T) :
    ∀ᵐ y ∂(betaProductMeasure M T), y ∈ Set.Ioo (0 : ℝ) 1 := by
  have : ∀ j : Fin M, IsProbabilityMeasure (betaCoordMeasure M T j) :=
    isProbabilityMeasure_betaCoordMeasure h2M
  rw [betaProductMeasure_def]
  refine (ae_map_iff (p := fun y : ℝ ↦ y ∈ Set.Ioo (0 : ℝ) 1)
    (measurable_prod_fin M).aemeasurable measurableSet_Ioo).mpr ?_
  have hae_coord : ∀ j : Fin M, ∀ᵐ x : Fin M → ℝ ∂Measure.pi (betaCoordMeasure M T),
      x j ∈ Set.Ioo (0 : ℝ) 1 := fun j ↦
    (measurePreserving_eval (betaCoordMeasure M T) j).quasiMeasurePreserving.ae
      (ae_mem_Ioo_betaMeasure ((T - M - j.1 : ℕ) : ℝ) (M : ℝ))
  have hae_all : ∀ᵐ x : Fin M → ℝ ∂Measure.pi (betaCoordMeasure M T),
      ∀ j : Fin M, x j ∈ Set.Ioo (0 : ℝ) 1 :=
    ae_all_iff.mpr hae_coord
  filter_upwards [hae_all] with x hx
  let j₀ : Fin M := ⟨0, hM⟩
  refine ⟨Finset.prod_pos fun j _ ↦ (hx j).1, ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ x j) (Finset.mem_univ j₀)]
  have hrest_pos : 0 < ∏ j ∈ Finset.univ.erase j₀, x j :=
    Finset.prod_pos fun j _ ↦ (hx j).1
  have hrest_le : ∏ j ∈ Finset.univ.erase j₀, x j ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ (hx j).1.le) (fun j _ ↦ (hx j).2.le)
  calc x j₀ * ∏ j ∈ Finset.univ.erase j₀, x j
      < 1 * ∏ j ∈ Finset.univ.erase j₀, x j :=
        mul_lt_mul_of_pos_right (hx j₀).2 hrest_pos
    _ ≤ 1 := by linarith

/-- Almost every sample of `betaProductMeasure M T` for $2M \le T$ lies in $[0, 1]$. -/
theorem ae_mem_Icc_betaProductMeasure {M T : ℕ} (h2M : 2 * M ≤ T) :
    ∀ᵐ y ∂(betaProductMeasure M T), y ∈ Set.Icc (0 : ℝ) 1 := by
  have : ∀ j : Fin M, IsProbabilityMeasure (betaCoordMeasure M T j) :=
    isProbabilityMeasure_betaCoordMeasure h2M
  rw [betaProductMeasure_def]
  refine (ae_map_iff (p := fun y : ℝ ↦ y ∈ Set.Icc (0 : ℝ) 1)
    (measurable_prod_fin M).aemeasurable measurableSet_Icc).mpr ?_
  have hae_coord : ∀ j : Fin M, ∀ᵐ x : Fin M → ℝ ∂Measure.pi (betaCoordMeasure M T),
      x j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    (measurePreserving_eval (betaCoordMeasure M T) j).quasiMeasurePreserving.ae
      (ae_mem_Icc_betaMeasure ((T - M - j.1 : ℕ) : ℝ) (M : ℝ))
  have hae_all : ∀ᵐ x : Fin M → ℝ ∂Measure.pi (betaCoordMeasure M T),
      ∀ j : Fin M, x j ∈ Set.Icc (0 : ℝ) 1 :=
    ae_all_iff.mpr hae_coord
  filter_upwards [hae_all] with x hx
  exact ⟨Finset.prod_nonneg fun j _ ↦ (hx j).1,
    Finset.prod_le_one₀ (fun j _ ↦ (hx j).1) (fun j _ ↦ (hx j).2)⟩

/-- Under $1 \le M$ and $2M \le T$, for $K$ i.i.d. uniformly distributed subspaces
$X_1, \dots, X_K \in \mathbb{G}r(M, \mathbb{C}^T)$, almost every code is injective and has
strictly positive pairwise chordal products (equivalently, pairwise trivial intersections). -/
theorem ae_pairwise_pos_chordalProduct_iid {M T K : ℕ} (hM : 1 ≤ M) (h2M : 2 * M ≤ T) :
    ∀ᵐ X : Fin K → finiteGrassmannian ℂ M T
      ∂(Measure.pi fun _ : Fin K ↦ grassmannianHaarProb (le_of_two_mul_le h2M)),
      Function.Injective X ∧
        ∀ i j : Fin K, i ≠ j →
          Disjoint (X i).toEuclidean (X j).toEuclidean ∧ 0 < chordalProduct (X i) (X j) := by
  let μ := grassmannianHaarProb (le_of_two_mul_le h2M)
  let ν := Measure.pi fun _ : Fin K ↦ μ
  have hae_pair : ∀ p : Fin K × Fin K,
      ∀ᵐ X : Fin K → finiteGrassmannian ℂ M T ∂ν,
        p.1 ≠ p.2 → 0 < chordalProduct (X p.1) (X p.2) := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h ↦ (h hij).elim
    · have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin K ↦ μ) hij
      have hpush : ν.map (fun X ↦ chordalProduct (X i) (X j)) = betaProductMeasure M T := by
        have hcomp : (fun X : Fin K → finiteGrassmannian ℂ M T ↦
              chordalProduct (X i) (X j)) =
            (fun q : finiteGrassmannian ℂ M T × finiteGrassmannian ℂ M T ↦
              chordalProduct q.1 q.2) ∘ (fun X ↦ (X i, X j)) := rfl
        rw [hcomp, ← Measure.map_map continuous_chordalProduct.measurable hmp.measurable,
          hmp.map_eq, map_chordalProduct_prod_grassmannianHaarProb_eq_betaProductMeasure h2M]
      have hmeas : Measurable fun X : Fin K → finiteGrassmannian ℂ M T ↦
          chordalProduct (X i) (X j) :=
        continuous_chordalProduct.measurable.comp hmp.measurable
      have hae_pos : ∀ᵐ y ∂(betaProductMeasure M T), (0 : ℝ) < y :=
        (ae_mem_Ioo_betaProductMeasure hM h2M).mono fun _ hy ↦ hy.1
      rw [← hpush, ae_map_iff hmeas.aemeasurable measurableSet_Ioi] at hae_pos
      exact hae_pos.mono fun _ h _ ↦ h
  filter_upwards [ae_all_iff.mpr hae_pair] with X hX
  have hpos : ∀ i j : Fin K, i ≠ j → 0 < chordalProduct (X i) (X j) :=
    fun i j hij ↦ hX (i, j) hij
  refine ⟨?_, fun i j hij ↦ ⟨(chordalProduct_pos_iff (X i) (X j)).mp (hpos i j hij), hpos i j hij⟩⟩
  intro i j hXij
  by_contra hij
  have h0 : 0 < chordalProduct (X i) (X j) := hpos i j hij
  rw [hXij, chordalProduct_self_of_pos hM] at h0
  exact lt_irrefl 0 h0

/-! ### 4. Expected Chordal Product Energy and Corollary 1 -/

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero _ _ _
  | cons a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons _
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hrest : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons _
    rw [h1, Finset.sum_cons, integral_add (hf a (Finset.mem_cons_self a s)) hrest,
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

theorem le_of_two_mul_add_le {M T N : ℕ} (h2MN : 2 * M + N ≤ T) : M ≤ T := by omega

/-- For $2M + N \le T$ and distinct indices $i \ne j$ in `Fin K`, the function
`X ↦ (chordalProduct (X i) (X j)) ^ (-(N : ℝ))` is integrable with respect to the $K$-fold product
Haar measure and has expectation `chordalProductMomentFormula M T (-(N : ℝ))`. -/
theorem integral_chordalProduct_neg_nat_rpow_pair_iid {M T N K : ℕ} (h2MN : 2 * M + N ≤ T)
    {i j : Fin K} (hij : i ≠ j) :
    Integrable
        (fun X : Fin K → finiteGrassmannian ℂ M T ↦
          (chordalProduct (X i) (X j)) ^ (-(N : ℝ)))
        (Measure.pi fun _ : Fin K ↦ grassmannianHaarProb (le_of_two_mul_add_le h2MN)) ∧
      ∫ X : Fin K → finiteGrassmannian ℂ M T,
          (chordalProduct (X i) (X j)) ^ (-(N : ℝ))
          ∂(Measure.pi fun _ : Fin K ↦ grassmannianHaarProb (le_of_two_mul_add_le h2MN)) =
        chordalProductMomentFormula M T (-(N : ℝ)) := by
  have h2M : 2 * M ≤ T := by omega
  have hneg_N : (2 * M : ℝ) - T - 1 < -(N : ℝ) := by
    have : (2 * M + N : ℝ) ≤ (T : ℝ) := by exact_mod_cast h2MN
    linarith
  have hmp := TauCeti.measurePreserving_eval_pair
    (fun _ : Fin K ↦ grassmannianHaarProb (le_of_two_mul_le h2M)) hij
  let g : finiteGrassmannian ℂ M T × finiteGrassmannian ℂ M T → ℝ :=
    fun q ↦ (chordalProduct q.1 q.2) ^ (-(N : ℝ))
  have hg_meas : Measurable g :=
    (continuous_chordalProduct.measurable).pow_const (-(N : ℝ))
  have hg_int : Integrable g
      ((grassmannianHaarProb (le_of_two_mul_le h2M)).prod
        (grassmannianHaarProb (le_of_two_mul_le h2M))) :=
    integrable_chordalProduct_rpow_prod h2M hneg_N
  have hcomp_int : Integrable (fun X : Fin K → finiteGrassmannian ℂ M T ↦ g (X i, X j))
      (Measure.pi fun _ : Fin K ↦ grassmannianHaarProb (le_of_two_mul_le h2M)) := by
    rw [← hmp.map_eq] at hg_int
    exact (integrable_map_measure hg_meas.aestronglyMeasurable
      hmp.measurable.aemeasurable).mp hg_int
  refine ⟨hcomp_int, ?_⟩
  change ∫ X : Fin K → finiteGrassmannian ℂ M T, g (X i, X j)
      ∂(Measure.pi fun _ ↦ grassmannianHaarProb (le_of_two_mul_le h2M)) = _
  rw [← integral_map hmp.measurable.aemeasurable hg_meas.aestronglyMeasurable, hmp.map_eq]
  exact expected_chordalProduct_rpow_prod h2M hneg_N

/-- For $2M + N \le T$, the negative-integer moment `chordalProductMomentFormula M T (-(N : ℝ))`
equals the factorial product
$$\prod_{j=0}^{M-1} \frac{(T - 1 - j)! (T - N - M - 1 - j)!}{(T - M - 1 - j)! (T - N - 1 - j)!}.$$
-/
theorem chordalProductMomentFormula_neg_nat_eq_factorial {M T N : ℕ} (h2MN : 2 * M + N ≤ T) :
    chordalProductMomentFormula M T (-(N : ℝ)) =
      ∏ j ∈ Finset.range M,
        (((T - 1 - j).factorial : ℝ) * ((T - N - M - 1 - j).factorial : ℝ)) /
          (((T - M - 1 - j).factorial : ℝ) * ((T - N - 1 - j).factorial : ℝ)) := by
  unfold chordalProductMomentFormula
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have h1 : ((T - j : ℕ) : ℝ) = ((T - 1 - j : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : T - j = (T - 1 - j) + 1)
  have h2 : ((T - M - j : ℕ) : ℝ) + -(N : ℝ) = ((T - N - M - 1 - j : ℕ) : ℝ) + 1 := by
    have hnat : T - M - j = (T - N - M - 1 - j) + 1 + N := by omega
    calc ((T - M - j : ℕ) : ℝ) + -(N : ℝ)
        = (((T - N - M - 1 - j) + 1 + N : ℕ) : ℝ) - (N : ℝ) := by rw [hnat]; ring
      _ = ((T - N - M - 1 - j : ℕ) : ℝ) + 1 := by push_cast; ring
  have h3 : ((T - M - j : ℕ) : ℝ) = ((T - M - 1 - j : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : T - M - j = (T - M - 1 - j) + 1)
  have h4 : ((T - j : ℕ) : ℝ) + -(N : ℝ) = ((T - N - 1 - j : ℕ) : ℝ) + 1 := by
    have hnat : T - j = (T - N - 1 - j) + 1 + N := by omega
    calc ((T - j : ℕ) : ℝ) + -(N : ℝ)
        = (((T - N - 1 - j) + 1 + N : ℕ) : ℝ) - (N : ℝ) := by rw [hnat]; ring
      _ = ((T - N - 1 - j : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [h2, h4, h1, h3, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]

/-- For $2M + N \le T$, if $[X_1], \dots, [X_K] \in \mathbb{G}r(M, \mathbb{C}^T)$ are chosen
independently and uniformly at random, the expected value of `chordalProductEnergy N X` is
$$\mathbb{E}[\mathcal{E}(X_1, \dots, X_K)] =
K(K - 1) \prod_{j=0}^{M-1}
  \frac{(T - 1 - j)! (T - N - M - 1 - j)!}{(T - M - 1 - j)! (T - N - 1 - j)!}.$$ -/
theorem expected_chordalProductEnergy_iid {M T N K : ℕ} (h2MN : 2 * M + N ≤ T) :
    ∫ X : Fin K → finiteGrassmannian ℂ M T,
        chordalProductEnergy N X
        ∂(Measure.pi fun _ : Fin K ↦ grassmannianHaarProb (le_of_two_mul_add_le h2MN)) =
      (K : ℝ) * ((K - 1 : ℕ) : ℝ) *
        ∏ j ∈ Finset.range M,
          (((T - 1 - j).factorial : ℝ) * ((T - N - M - 1 - j).factorial : ℝ)) /
            (((T - M - 1 - j).factorial : ℝ) * ((T - N - 1 - j).factorial : ℝ)) := by
  rw [← chordalProductMomentFormula_neg_nat_eq_factorial h2MN]
  simp_rw [chordalProductEnergy_def]
  rw [integral_finset_sum_fun Finset.univ fun i _ ↦
    integrable_finset_sum_fun (Finset.univ.erase i) fun j hj ↦
      (integral_chordalProduct_neg_nat_rpow_pair_iid h2MN (Finset.ne_of_mem_erase hj).symm).1]
  have hinner : ∀ i : Fin K,
      (∫ X : Fin K → finiteGrassmannian ℂ M T,
        ∑ j ∈ Finset.univ.erase i, (chordalProduct (X i) (X j)) ^ (-(N : ℝ))
        ∂(Measure.pi fun _ : Fin K ↦ grassmannianHaarProb (le_of_two_mul_add_le h2MN))) =
      ((K - 1 : ℕ) : ℝ) * chordalProductMomentFormula M T (-(N : ℝ)) := fun i ↦ by
    rw [integral_finset_sum_fun (Finset.univ.erase i) fun j hj ↦
      (integral_chordalProduct_neg_nat_rpow_pair_iid h2MN (Finset.ne_of_mem_erase hj).symm).1]
    have hterm : ∀ j ∈ Finset.univ.erase i,
        (∫ X : Fin K → finiteGrassmannian ℂ M T,
          (chordalProduct (X i) (X j)) ^ (-(N : ℝ))
          ∂(Measure.pi fun _ : Fin K ↦ grassmannianHaarProb (le_of_two_mul_add_le h2MN))) =
        chordalProductMomentFormula M T (-(N : ℝ)) := fun j hj ↦
      (integral_chordalProduct_neg_nat_rpow_pair_iid h2MN (Finset.ne_of_mem_erase hj).symm).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private lemma exists_and_le_integral_of_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {P : α → Prop} {f : α → ℝ}
    (hf : Integrable f μ) (hP : ∀ᵐ x ∂μ, P x) :
    ∃ x : α, P x ∧ f x ≤ ∫ y, f y ∂μ := by
  by_contra! h
  have hlt : ∀ᵐ x ∂μ, 0 < f x - ∫ y, f y ∂μ := by
    filter_upwards [hP] with x hx
    exact sub_pos.mpr (h x hx)
  have hnn : 0 ≤ᵐ[μ] fun x ↦ f x - ∫ y, f y ∂μ := hlt.mono fun _ hx ↦ hx.le
  have hint_sub : Integrable (fun x ↦ f x - ∫ y, f y ∂μ) μ := hf.sub (integrable_const _)
  have hint_zero : (∫ x, (f x - ∫ y, f y ∂μ) ∂μ) = 0 := by
    rw [integral_sub hf (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self]
  have hae_zero : (fun x ↦ f x - ∫ y, f y ∂μ) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hint_sub).mp hint_zero
  obtain ⟨x, hx1, hx2⟩ := (hlt.and hae_zero).exists
  exact hx1.ne' hx2

/-- **Existence of a pairwise-disjoint Grassmannian code achieving the expected chordal product
energy bound**: for $1 \le M$, $2M + N \le T$, and any $K \in \mathbb{N}$, there exists an
injective codebook $X : \mathrm{Fin}\,K \to \mathbb{G}r(M, \mathbb{C}^T)$ whose codewords have
pairwise trivial intersections ($\det(I_M - X_i^H X_j X_j^H X_i) > 0$ for $i \ne j$) and whose
chordal product energy satisfies
$$\mathcal{E}(X_1, \dots, X_K) \le
K(K - 1) \prod_{j=0}^{M-1}
  \frac{(T - 1 - j)! (T - N - M - 1 - j)!}{(T - M - 1 - j)! (T - N - 1 - j)!}.$$ -/
theorem exists_code_chordalProductEnergy_le {M T N : ℕ} (hM : 1 ≤ M)
    (h2MN : 2 * M + N ≤ T) (K : ℕ) :
    ∃ X : Fin K → finiteGrassmannian ℂ M T,
      Function.Injective X ∧
      (∀ i j : Fin K, i ≠ j →
        Disjoint (X i).toEuclidean (X j).toEuclidean ∧ 0 < chordalProduct (X i) (X j)) ∧
      chordalProductEnergy N X ≤
        (K : ℝ) * ((K - 1 : ℕ) : ℝ) *
          ∏ j ∈ Finset.range M,
            (((T - 1 - j).factorial : ℝ) * ((T - N - M - 1 - j).factorial : ℝ)) /
              (((T - M - 1 - j).factorial : ℝ) * ((T - N - 1 - j).factorial : ℝ)) := by
  have h2M : 2 * M ≤ T := by omega
  have hint : Integrable (chordalProductEnergy N : (Fin K → finiteGrassmannian ℂ M T) → ℝ)
      (Measure.pi fun _ : Fin K ↦ grassmannianHaarProb (le_of_two_mul_add_le h2MN)) :=
    integrable_finset_sum_fun Finset.univ fun i _ ↦
      integrable_finset_sum_fun (Finset.univ.erase i) fun j hj ↦
        (integral_chordalProduct_neg_nat_rpow_pair_iid h2MN (Finset.ne_of_mem_erase hj).symm).1
  have hae := ae_pairwise_pos_chordalProduct_iid (K := K) hM h2M
  obtain ⟨X, ⟨hinj, hdisj⟩, hX⟩ := exists_and_le_integral_of_ae hint hae
  rw [expected_chordalProductEnergy_iid h2MN] at hX
  exact ⟨X, hinj, hdisj, hX⟩

/-- For $1 \le M$, $2M + N \le T$, $K \ge 1$, and $\rho > 0$, there exists an injective
Grassmannian code $X = \{[X_1], \dots, [X_K]\} \subseteq \mathbb{G}r(M, \mathbb{C}^T)$ of size $K$
whose distinct codewords have trivial intersections ($\det(I_M - X_i^H X_j X_j^H X_i) > 0$) and
whose high-SNR pairwise error probability union bound `pepUnionBound T M N ρ X` satisfies
$$\mathrm{UnionBound}(X) \le
C (K - 1) \rho^{-NM}
\prod_{j=0}^{M-1} \frac{(T - 1 - j)!(T - N - M - 1 - j)!}{(T - M - 1 - j)!(T - N - 1 - j)!},$$
where $C = \mathrm{pepHighSnrConst}(T, M, N) =
\frac{1}{2} \left(\frac{4M}{T}\right)^{NM} \frac{(2NM - 1)!!}{(2NM)!!}$. -/
theorem exists_code_pepUnionBound_le {M T N K : ℕ} (hM : 1 ≤ M) (h2MN : 2 * M + N ≤ T)
    (hK : 0 < K) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ X : Fin K → finiteGrassmannian ℂ M T,
      Function.Injective X ∧
      (∀ i j : Fin K, i ≠ j →
        Disjoint (X i).toEuclidean (X j).toEuclidean ∧ 0 < chordalProduct (X i) (X j)) ∧
      pepUnionBound T M N ρ X ≤
        pepHighSnrConst T M N * ((K - 1 : ℕ) : ℝ) * ρ ^ (-(N * M : ℝ)) *
          ∏ j ∈ Finset.range M,
            (((T - 1 - j).factorial : ℝ) * ((T - N - M - 1 - j).factorial : ℝ)) /
              (((T - M - 1 - j).factorial : ℝ) * ((T - N - 1 - j).factorial : ℝ)) := by
  obtain ⟨X, hinj, hdisj, hX⟩ := exists_code_chordalProductEnergy_le hM h2MN K
  refine ⟨X, hinj, hdisj, ?_⟩
  rw [pepUnionBound_eq_mul_chordalProductEnergy]
  have hconst_nonneg : 0 ≤ (pepHighSnrConst T M N / (K : ℝ)) * ρ ^ (-(N * M : ℝ)) := by
    rw [pepHighSnrConst_def]
    have : 0 ≤ 4 * (M : ℝ) / (T : ℝ) := by positivity
    have h1 : 0 ≤ (1 / 2 : ℝ) * (4 * (M : ℝ) / (T : ℝ)) ^ (N * M) *
        (((2 * N * M - 1).doubleFactorial : ℝ) / ((2 * N * M).doubleFactorial : ℝ)) := by
      positivity
    exact mul_nonneg (div_nonneg h1 (Nat.cast_nonneg K)) (Real.rpow_nonneg hρ.le _)
  have hmul := mul_le_mul_of_nonneg_left hX hconst_nonneg
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  refine hmul.trans_eq ?_
  field_simp

end

end Papers.arxiv_2210_02125
