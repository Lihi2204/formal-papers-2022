module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jing-Mei Qiu, "A conservative low
   rank tensor method for the Vlasov dynamics", arXiv:2201.10397,
   https://arxiv.org/abs/2201.10397, DOI: https://doi.org/10.1137/22m1473960. Original paper
   copyright (c) 2022 Wei Guo, Jing-Mei Qiu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.Weno
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj
public import Papers.arxiv_2201_10397.ContinuousBalance
public import Papers.arxiv_2201_10397.ContinuousWeightedL2
public import Papers.arxiv_2201_10397.Discrete1D1V
public import Papers.arxiv_2201_10397.DiscreteFluxOps
public import Papers.arxiv_2201_10397.DiscreteProjection1D1V
public import Papers.arxiv_2201_10397.VelocitySBP

/-!
# Source Note Witnesses and Nonlinear WENO3 SBP Failure for arXiv:2201.10397

Formalizes compiling, non-vacuous counterexamples witnessing every source note identified in
Guo--Qiu (`algorithm.tex`, numbered as in
`Papers/arxiv_2201_10397/README.md` `## Formalization Notes`), together with the Remark 3.5
nonlinear WENO3 velocity summation-by-parts failure:

1. **Source Note 1 (`\label{eq:ener}`)**: pointwise $\partial_t e + \partial_x Q \neq 0$ even for
   an exact smooth Vlasov--Poisson solution satisfying $\partial_x(\partial_t E + J) = 0$.
2. **Source Note 2 (`\label{prop: f_decomp}`)**: $f \in L^2_w(\mathbb{R})$ does not imply
   $\tilde{f} = f / w \in L^2_w(\mathbb{R})$ (constant function $f \equiv 1$).
3. **Source Note 3 (`\label{eq: inner_prod_d}` vs `\label{eq: rescale}`, `\label{eq: mM}`)**:
   absorbing $h_v$ into $w_j = w(v_j) h_v$ inside an unweighted sum breaks rescaling duality
   and macroscopic moment reconstruction whenever $h_v \neq 1$.
4. **Source Note 4 (`\label{prop: f_decomp_d}`, `\label{eq: mM}`)**: omitting odd-moment symmetry
   ($\langle 1, v \rangle_{\mathbf{w}} = 0$, $\langle v^2, v \rangle_{\mathbf{w}} = 0$) or
   non-degeneracy ($0 < \|V_3\|_{\mathbf{w}}^2$) causes momentum/kinetic-energy mismatch or
   basis collapse.
5. **Remark 3.5 (`\label{eq:sbp}`)**: nonlinear conservative WENO3 velocity flux differencing
   preserves boundary-vanishing mass yet violates velocity summation by parts.

## Main declarations

* Source Note 1 (`eq:ener`): `erratum_energy_eq_solution_nonzero`.
* Source Note 2 (`prop: f_decomp`): `erratum_prop_f_decomp_constant_not_memLp_rescale`.
* Source Note 3 (`eq: inner_prod_d`, `eq: rescale`, `eq: mM`):
  `erratum_discrete_weight_hv_mismatch`.
* Source Note 4 (`prop: f_decomp_d`, `eq: mM`):
  `erratum_discF1_asymmetric_momentum_mismatch`, `erratum_discF1_skew_kappa_mismatch`,
  `erratum_discF1_two_point_v3_degenerate`.
* Remark 3.5 (`eq:sbp`): `weno3UpwindPosFlux`, `weno3UpwindPosOp`,
  `weno3UpwindPosOp_violates_sbp`.

## Source correspondence

* `algorithm.tex`:
  * Section 2 (`\label{eq:ener}`): `erratum_energy_eq_solution_nonzero`.
  * Section 3.2 (`\label{prop: f_decomp}`): `erratum_prop_f_decomp_constant_not_memLp_rescale`.
  * Section 3.3 (`\label{eq: inner_prod_d}`, `\label{eq: rescale}`, `\label{eq: mM}`):
    `erratum_discrete_weight_hv_mismatch`.
  * Section 3.3 (`\label{prop: f_decomp_d}`, `\label{eq: mM}`):
    `erratum_discF1_asymmetric_momentum_mismatch`, `erratum_discF1_skew_kappa_mismatch`,
    `erratum_discF1_two_point_v3_degenerate`.
  * Section 3.3 (Remark 3.5, `\label{eq:sbp}`): `weno3UpwindPosFlux`, `weno3UpwindPosOp`,
    `weno3UpwindPosOp_violates_sbp`.

## Source Notes

See `Papers/arxiv_2201_10397/README.md` (`## Formalization Notes`) and module headers of
`ContinuousBalance.lean`, `ContinuousProjection.lean`, and `Discrete1D1V.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2201_10397

open MeasureTheory Polynomial
open scoped BigOperators Matrix RealInnerProductSpace Topology

/-! ### 1. Source Note 2 (`prop: f_decomp`): $f \in L^2_w$ Does Not Imply $f / w \in L^2_w$ -/

section SourceNote2

/-- **Source Note 2 (`\label{prop: f_decomp}`)**: the constant function $f(x, v) = 1$ lies in
$L^2_{w_{1/2}}(\mathbb{R})$, yet its rescaling $\tilde{f} = f / w_{1/2}$ fails to lie in
$L^2_{w_{1/2}}(\mathbb{R})$ (indeed, $f$ is not even $dv$-integrable). -/
theorem erratum_prop_f_decomp_constant_not_memLp_rescale :
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    MemLp (f 0) 2 (gaussianWeightedMeasure (1 / 2)) ∧
      ¬ MemLp (contWeightedRescale stdGaussianWeight (f 0)) 2
        (gaussianWeightedMeasure (1 / 2)) := by
  intro f
  have hfin : IsFiniteMeasure (gaussianWeightedMeasure (1 / 2)) := by
    refine ⟨?_⟩
    rw [gaussianWeightedMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint := integrable_poly_mul_gaussianWeight (a := 1 / 2) (by norm_num) 1
    simp only [eval_one, one_mul] at hint
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun v ↦ (gaussianWeight_pos (1 / 2) v).le)]
    exact ENNReal.ofReal_lt_top
  refine ⟨memLp_const (1 : ℝ), fun hmem ↦ ?_⟩
  have hmem' :
      MemLp (contWeightedRescale (gaussianWeight (1 / 2)) (f 0)) 2
        (gaussianWeightedMeasure (1 / 2)) := by
    simpa only [stdGaussianWeight_def] using hmem
  have hint_one : Integrable (fun _ : ℝ ↦ (1 : ℝ)) volume := by
    have hint := integrable_poly_mul_of_memLp_rescale (a := 1 / 2) (by norm_num) hmem' 1
    simpa only [eval_one, one_mul, f] using hint
  have hlt := (integrable_const_iff.mp hint_one).resolve_left one_ne_zero
  have hlt_top := hlt.measure_univ_lt_top
  rw [Real.volume_univ] at hlt_top
  exact lt_irrefl ⊤ hlt_top

end SourceNote2

/-! ### 2. Source Note 3 (`eq: inner_prod_d` vs `eq: rescale`, `eq: mM`): $h_v$ Scaling Mismatch -/

section SourceNote3

/-- **Source Note 3 (`\label{eq: inner_prod_d}` vs `\label{eq: rescale}`, `\label{eq: mM}`)**:
absorbing $h_v = 2$ into $w_{\mathrm{wrong}, j} = w_0(v_j) h_v$ while defining
$\langle \cdot, \cdot \rangle_{\mathbf{w}}$ without an external $h_v$ factor violates rescaling
duality, breaks mixed $w_0$ vs $w_{\mathrm{wrong}}$ lifting, and causes the rank-3 formula
`\label{eq:f1}`--`\label{eq: mM}` to fail to preserve `discRho 2`, whereas consistent
`discWeightedInner 2 w₀` and `discF1 2 w₀ v f` preserve `discRho 2`. -/
theorem erratum_discrete_weight_hv_mismatch :
    let v : Fin 3 → ℝ := ![-1, 0, 1]
    let w₀ : Fin 3 → ℝ := 1
    let hv : ℝ := 2
    let w_wrong : Fin 3 → ℝ := fun j ↦ w₀ j * hv
    let f : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 1, 1]]
    let m1 : Fin 1 → ℝ := fun i ↦ discRho hv f i / discWeightedInner 1 w_wrong discV1 discV1
    let m2 : Fin 1 → ℝ :=
      fun i ↦ discJ hv v f i / discWeightedInner 1 w_wrong (discV2 v) (discV2 v)
    let m3 : Fin 1 → ℝ := fun i ↦
      (2 * discKappa hv v f i - discOrthoConst 1 w_wrong v * discRho hv f i) /
        discWeightedInner 1 w_wrong (discV3 1 w_wrong v) (discV3 1 w_wrong v)
    let f1_paper : Matrix (Fin 1) (Fin 3) ℝ :=
      lowRankMat (fun _ : Fin 3 ↦ (1 : ℝ)) ![m1, m2, m3]
        ![fun j ↦ w_wrong j * discV1 j, fun j ↦ w_wrong j * discV2 v j,
          fun j ↦ w_wrong j * discV3 1 w_wrong v j]
    (∑ j : Fin 3, (1 / w_wrong j) * 1 * w_wrong j) ≠ discInner hv (1 : Fin 3 → ℝ) 1 ∧
      discWeightedInner 1 w_wrong (fun j ↦ (1 : ℝ) / w_wrong j) 1 ≠
        discInner hv (1 : Fin 3 → ℝ) 1 ∧
      discWeightedInner 1 w_wrong (discProjP3 1 w_wrong v (discRescale w_wrong f 0)) 1 ≠
        discRho hv f 0 ∧
      discInner hv (fun j ↦ w₀ j * discProjP3 1 w_wrong v (fun k ↦ (1 : ℝ) / w_wrong k) j) 1 ≠
        discInner hv (1 : Fin 3 → ℝ) 1 ∧
      discInner hv (fun j ↦ w_wrong j * discProjP3 1 w_wrong v (fun k ↦ (1 : ℝ) / w₀ k) j) 1 ≠
        discInner hv (1 : Fin 3 → ℝ) 1 ∧
      discRho hv f1_paper ≠ discRho hv f ∧
      discWeightedInner hv w₀ (fun j ↦ (1 : ℝ) / w₀ j) 1 = discInner hv (1 : Fin 3 → ℝ) 1 ∧
      discRho hv (discF1 hv w₀ v f) = discRho hv f := by
  intro v w₀ hv w_wrong f m1 m2 m3 f1_paper
  have hsum_ne :
      (∑ j : Fin 3, (1 / w_wrong j) * 1 * w_wrong j) ≠ discInner hv (1 : Fin 3 → ℝ) 1 := by
    rw [discInner_eq_sum]
    simp [w_wrong, w₀, hv]
  have hwi_ne : discWeightedInner 1 w_wrong (fun j ↦ (1 : ℝ) / w_wrong j) 1 ≠
      discInner hv (1 : Fin 3 → ℝ) 1 := by
    rw [discWeightedInner_eq_sum, discInner_eq_sum]
    simp [w_wrong, w₀, hv]
  have hproj_ne :
      discWeightedInner 1 w_wrong (discProjP3 1 w_wrong v (discRescale w_wrong f 0)) 1 ≠
        discRho hv f 0 := by
    simp only [discRho_apply, discInner_eq_sum, discWeightedInner_eq_sum, discProjP3_apply,
      discProjP2_apply, discProjP1_apply, discRescale_apply, discV3_apply, discOrthoConst_def,
      Fin.sum_univ_three, v, w_wrong, w₀, hv, f]
    norm_num
  have hmix1_ne :
      discInner hv (fun j ↦ w₀ j * discProjP3 1 w_wrong v (fun k ↦ (1 : ℝ) / w_wrong k) j) 1 ≠
        discInner hv (1 : Fin 3 → ℝ) 1 := by
    simp only [discInner_eq_sum, discProjP3_apply, discProjP2_apply, discProjP1_apply,
      discWeightedInner_eq_sum, discV3_apply, discOrthoConst_def, Fin.sum_univ_three,
      v, w_wrong, w₀, hv]
    norm_num
  have hmix2_ne :
      discInner hv (fun j ↦ w_wrong j * discProjP3 1 w_wrong v (fun k ↦ (1 : ℝ) / w₀ k) j) 1 ≠
        discInner hv (1 : Fin 3 → ℝ) 1 := by
    simp only [discInner_eq_sum, discProjP3_apply, discProjP2_apply, discProjP1_apply,
      discWeightedInner_eq_sum, discV3_apply, discOrthoConst_def, Fin.sum_univ_three,
      v, w_wrong, w₀, hv]
    norm_num
  have hf1_ne : discRho hv f1_paper ≠ discRho hv f := by
    intro h
    have h0 := congrFun h 0
    simp only [discRho_apply, discInner_eq_sum, f1_paper, lowRankMat_apply, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, m1, m2, m3, discJ_apply,
      discKappa_apply, discV3_apply, discOrthoConst_def, discWeightedInner_eq_sum, v, w_wrong,
      w₀, hv, f] at h0
    norm_num at h0
  have hok1 :
      discWeightedInner hv w₀ (fun j ↦ (1 : ℝ) / w₀ j) 1 = discInner hv (1 : Fin 3 → ℝ) 1 :=
    discWeightedInner_div_left hv (fun _ ↦ one_ne_zero) 1 1
  have hok2 : discRho hv (discF1 hv w₀ v f) = discRho hv f := by
    have h11 : discWeightedInner hv w₀ 1 1 ≠ 0 := by
      rw [discWeightedInner_eq_sum]; simp [w₀, hv]
    have hv22 : discWeightedInner hv w₀ v v ≠ 0 := by
      rw [discWeightedInner_eq_sum]; simp [Fin.sum_univ_three, w₀, hv, v]
    have hc : discOrthoConst hv w₀ v = 2 / 3 := by
      rw [discOrthoConst_def, discWeightedInner_eq_sum, discWeightedInner_eq_sum]
      simp [Fin.sum_univ_three, w₀, hv, v]; norm_num
    have hv33 : discWeightedInner hv w₀ (discV3 hv w₀ v) (discV3 hv w₀ v) ≠ 0 := by
      rw [discWeightedInner_eq_sum]; simp [Fin.sum_univ_three, discV3_apply, hc, w₀, hv, v]
      norm_num
    have h1v : discWeightedInner hv w₀ 1 v = 0 := by
      rw [discWeightedInner_eq_sum]; simp [Fin.sum_univ_three, w₀, hv, v]
    have hv2v : discWeightedInner hv w₀ (v ^ 2) v = 0 := by
      rw [discWeightedInner_eq_sum]; simp [Fin.sum_univ_three, w₀, hv, v]
    exact (discF1_discF2_moments_eq (fun _ ↦ one_ne_zero) h11 hv22 hv33 h1v hv2v f).1
  exact ⟨hsum_ne, hwi_ne, hproj_ne, hmix1_ne, hmix2_ne, hf1_ne, hok1, hok2⟩

end SourceNote3

/-! ### 3. Source Note 4 (`prop: f_decomp_d`, `eq: mM`): Symmetry and Non-Degeneracy Failures -/

section SourceNote4

/-- **Source Note 4a (`\label{prop: f_decomp_d}`)**: dropping the odd-moment condition
$\langle 1, v \rangle_{\mathbf{w}} = 0$ on the asymmetric 3-point grid `v = ![-1, 0, 2]` leaves
all positivity conditions satisfied (`0 < hv`, `∀ j, 0 < w j`, `0 < ∑ w v^2`, `0 < ‖V₃‖_w^2`),
yet `discF1` fails to preserve discrete momentum `discJ`. -/
theorem erratum_discF1_asymmetric_momentum_mismatch :
    let v : Fin 3 → ℝ := ![-1, 0, 2]
    let w : Fin 3 → ℝ := 1
    let hv : ℝ := 1
    let f : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 1, 1]]
    0 < hv ∧ (∀ j, 0 < w j) ∧ 0 < ∑ j : Fin 3, w j * (v j) ^ 2 ∧
      0 < discWeightedInner 1 w (discV3 1 w v) (discV3 1 w v) ∧
      discWeightedInner 1 w 1 v ≠ 0 ∧ discJ 1 v (discF1 1 w v f) ≠ discJ 1 v f := by
  intro v w hv f
  have hsum : 0 < ∑ j : Fin 3, w j * (v j) ^ 2 := by
    simp [Fin.sum_univ_three, w, v]; norm_num
  have hc : discOrthoConst 1 w v = 5 / 3 := by
    rw [discOrthoConst_def, discWeightedInner_eq_sum, discWeightedInner_eq_sum]
    simp [Fin.sum_univ_three, w, v]; norm_num
  have hv3 : 0 < discWeightedInner 1 w (discV3 1 w v) (discV3 1 w v) := by
    rw [discWeightedInner_eq_sum]
    simp [Fin.sum_univ_three, discV3_apply, hc, w, v]; norm_num
  have h1v : discWeightedInner 1 w 1 v ≠ 0 := by
    rw [discWeightedInner_eq_sum]
    simp [Fin.sum_univ_three, w, v]; norm_num
  have hJ : discJ 1 v (discF1 1 w v f) ≠ discJ 1 v f := by
    intro h
    have h0 := congrFun h 0
    simp only [discJ_apply, discInner_eq_sum, discF1_apply, discProjP3_apply, discProjP2_apply,
      discProjP1_apply, discRescale_apply, discWeightedInner_eq_sum, discV3_apply, hc,
      Fin.sum_univ_three, v, w, f] at h0
    norm_num at h0
  exact ⟨one_pos, fun _ ↦ one_pos, hsum, hv3, h1v, hJ⟩

/-- **Source Note 4b (`\label{prop: f_decomp_d}`)**: even when
$\langle 1, v \rangle_{\mathbf{w}} = 0$ and all positivity conditions (`0 < hv`, `∀ j, 0 < w j`,
`0 < ∑ w v^2`, `0 < ‖V₃‖_w^2`) hold on `v = ![-3, 1, 2]`, dropping the cubic odd-moment condition
$\langle v^2, v \rangle_{\mathbf{w}} = 0$ breaks orthogonality between `discV2` and `discV3` and
causes `discF1` to fail both `discJ` and `discKappa`. -/
theorem erratum_discF1_skew_kappa_mismatch :
    let v : Fin 3 → ℝ := ![-3, 1, 2]
    let w : Fin 3 → ℝ := 1
    let hv : ℝ := 1
    let f : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 0, 0]]
    0 < hv ∧ (∀ j, 0 < w j) ∧ 0 < ∑ j : Fin 3, w j * (v j) ^ 2 ∧
      0 < discWeightedInner 1 w (discV3 1 w v) (discV3 1 w v) ∧
      discWeightedInner 1 w 1 v = 0 ∧ discWeightedInner 1 w (v ^ 2) v ≠ 0 ∧
      discJ 1 v (discF1 1 w v f) ≠ discJ 1 v f ∧
      discKappa 1 v (discF1 1 w v f) ≠ discKappa 1 v f := by
  intro v w hv f
  have hsum : 0 < ∑ j : Fin 3, w j * (v j) ^ 2 := by
    simp [Fin.sum_univ_three, w, v]; norm_num
  have hc : discOrthoConst 1 w v = 14 / 3 := by
    rw [discOrthoConst_def, discWeightedInner_eq_sum, discWeightedInner_eq_sum]
    simp [Fin.sum_univ_three, w, v]; norm_num
  have hv3 : 0 < discWeightedInner 1 w (discV3 1 w v) (discV3 1 w v) := by
    rw [discWeightedInner_eq_sum]
    simp [Fin.sum_univ_three, discV3_apply, hc, w, v]; norm_num
  have h1v : discWeightedInner 1 w 1 v = 0 := by
    rw [discWeightedInner_eq_sum]
    simp [Fin.sum_univ_three, w, v]; norm_num
  have hv2v : discWeightedInner 1 w (v ^ 2) v ≠ 0 := by
    rw [discWeightedInner_eq_sum]
    simp [Fin.sum_univ_three, w, v]; norm_num
  have hJ : discJ 1 v (discF1 1 w v f) ≠ discJ 1 v f := by
    intro h
    have h0 := congrFun h 0
    simp only [discJ_apply, discInner_eq_sum, discF1_apply, discProjP3_apply, discProjP2_apply,
      discProjP1_apply, discRescale_apply, discWeightedInner_eq_sum, discV3_apply, hc,
      Fin.sum_univ_three, v, w, f] at h0
    norm_num at h0
  have hK : discKappa 1 v (discF1 1 w v f) ≠ discKappa 1 v f := by
    intro h
    have h0 := congrFun h 0
    simp only [discKappa_apply, discInner_eq_sum, discF1_apply, discProjP3_apply, discProjP2_apply,
      discProjP1_apply, discRescale_apply, discWeightedInner_eq_sum, discV3_apply, hc,
      Fin.sum_univ_three, v, w, f] at h0
    norm_num at h0
  exact ⟨one_pos, fun _ ↦ one_pos, hsum, hv3, h1v, hv2v, hJ, hK⟩

/-- **Source Note 4c (`\label{prop: f_decomp_d}`, `\label{eq: mM}`)**: on the symmetric 2-point
grid `v = ![-1, 1]` with `w = 1`, `hv = 1`, all positivity and odd-moment symmetry assumptions
hold (`0 < hv`, `∀ j, 0 < w j`, `0 < ∑ w v^2`, `⟨1, v⟩_w = 0`, `⟨v^2, v⟩_w = 0`), yet the
quadratic basis vector `discV3 1 w v` vanishes identically, `‖discV3‖_w^2 = 0` (making
`discMacroM3` divide by zero), and `discOrthoBasisMat 1 w v` fails to be $Q$-orthonormal. -/
theorem erratum_discF1_two_point_v3_degenerate :
    let v : Fin 2 → ℝ := ![-1, 1]
    let w : Fin 2 → ℝ := 1
    let hv : ℝ := 1
    0 < hv ∧ (∀ j, 0 < w j) ∧ 0 < ∑ j : Fin 2, w j * (v j) ^ 2 ∧
      discWeightedInner 1 w 1 v = 0 ∧ discWeightedInner 1 w (v ^ 2) v = 0 ∧
      discV3 1 w v = 0 ∧ discWeightedInner 1 w (discV3 1 w v) (discV3 1 w v) = 0 ∧
      ¬ Matrix.IsQOrthonormal ((1 : ℝ) • Matrix.diagonal w) (discOrthoBasisMat 1 w v) := by
  intro v w hv
  have hsum : 0 < ∑ j : Fin 2, w j * (v j) ^ 2 := by
    simp [Fin.sum_univ_two, w, v]
  have h1v : discWeightedInner 1 w 1 v = 0 := by
    rw [discWeightedInner_eq_sum]; simp [Fin.sum_univ_two, w, v]
  have hv2v : discWeightedInner 1 w (v ^ 2) v = 0 := by
    rw [discWeightedInner_eq_sum]; simp [Fin.sum_univ_two, w, v]
  have hc : discOrthoConst 1 w v = 1 := by
    rw [discOrthoConst_def, discWeightedInner_eq_sum, discWeightedInner_eq_sum]
    simp [Fin.sum_univ_two, w, v]
  have hv3_zero : discV3 1 w v = 0 := by
    ext j; fin_cases j <;> simp [discV3_apply, hc, v]
  have hv3_norm : discWeightedInner 1 w (discV3 1 w v) (discV3 1 w v) = 0 := by
    rw [hv3_zero, discWeightedInner_zero_left]
  have hnot_orth :
      ¬ Matrix.IsQOrthonormal ((1 : ℝ) • Matrix.diagonal w) (discOrthoBasisMat 1 w v) := by
    intro horth
    rw [Matrix.isQOrthonormal_def] at horth
    have h22 := congrFun₂ horth 2 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.one_apply_eq, smul_eq_mul, discOrthoBasisMat_apply, discBasisVec_def,
      Matrix.cons_val_two, hv3_zero] at h22
    norm_num at h22
  exact ⟨one_pos, fun _ ↦ one_pos, hsum, h1v, hv2v, hv3_zero, hv3_norm, hnot_orth⟩

end SourceNote4

/-! ### 4. Source Note 1 (`eq:ener`): Pointwise $\partial_t e + \partial_x Q \neq 0$ -/

section SourceNote1

private lemma hasDerivAt_driftingMaxwellian_t (t v : ℝ) :
    HasDerivAt (fun τ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((v - τ) ^ 2 / 2)))
      ((v - t) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((v - t) ^ 2 / 2)))) t := by
  have hsub : HasDerivAt (fun τ ↦ v - τ) (-1) t := by
    convert (hasDerivAt_const t v).sub (hasDerivAt_id' t) using 1
    norm_num
  have hsq : HasDerivAt (fun τ ↦ -((v - τ) ^ 2 / 2)) (v - t) t := by
    have hpow := ((hsub.pow 2).div_const 2).neg
    convert hpow using 1; ring
  convert (hsq.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1; ring

private lemma hasDerivAt_driftingMaxwellian_v (t v : ℝ) :
    HasDerivAt (fun u ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((u - t) ^ 2 / 2)))
      (-(v - t) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((v - t) ^ 2 / 2)))) v := by
  have hsub : HasDerivAt (fun u ↦ u - t) 1 v := by
    convert (hasDerivAt_id' v).sub (hasDerivAt_const v t) using 1
    norm_num
  have hsq : HasDerivAt (fun u ↦ -((u - t) ^ 2 / 2)) (-(v - t)) v := by
    have hpow := ((hsub.pow 2).div_const 2).neg
    convert hpow using 1; ring
  convert (hsq.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1; ring

/-- **Source Note 1 (`\label{eq:ener}`)**: the drifting Maxwellian
$f(t, x, v) = (2\pi)^{-1/2} \exp(-(v - t)^2 / 2)$ with $\phi(t, x) = -x$, $E(t, x) = 1$, and
$\rho_0 = 1$ satisfies every hypothesis of `cont_energy_balance_1d` and
`cont_ampere_compat_of_poisson_1d` (exact 1D1V Vlasov PDE, Poisson equation, mass balance, and
Ampere compatibility $\partial_x(\partial_t E + J) = 0$) at $(t_0, x_0) = (1, 0)$, yet
$\partial_t e + \partial_x Q = 1 \neq 0$. -/
theorem erratum_energy_eq_solution_nonzero :
    let f : ℝ → ℝ → ℝ → ℝ :=
      fun t _ v ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((v - t) ^ 2 / 2))
    let φ : ℝ → ℝ → ℝ := fun _ x ↦ -x
    let E : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let ρ₀ : ℝ := 1
    (∀ t x v,
      deriv (fun τ ↦ f τ x v) t + v * deriv (fun y ↦ f t y v) x +
        E t x * deriv (fun u ↦ f t x u) v = 0) ∧
      (∀ t x, E t x = -deriv (φ t) x) ∧
      (∀ t x, -(deriv (deriv (φ t)) x) = contMassDensity1D (f t) x - ρ₀) ∧
      (deriv (fun t ↦ contMassDensity1D (f t) 0) 1 +
        deriv (fun x ↦ contCurrentDensity1D (f 1) x) 0 = 0) ∧
      deriv (fun x ↦ deriv (fun t ↦ E t x) 1 + contCurrentDensity1D (f 1) x) 0 = 0 ∧
      deriv (fun t ↦ contEnergy1D (f t) (E t) 0) 1 +
        deriv (fun x ↦ contHeatFlux1D (f 1) x) 0 = 1 ∧
      deriv (fun t ↦ contEnergy1D (f t) (E t) 0) 1 +
        deriv (fun x ↦ contHeatFlux1D (f 1) x) 0 ≠ 0 := by
  intro f φ E ρ₀
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := hsqrt_pos.ne'
  obtain ⟨h00, h11, _, _, h01, _, _⟩ := contWeightedMoments_std
  simp only [contWeightedNormSq_def, contWeightedInner_def, stdGaussianWeight_apply, one_mul,
    id_eq] at h00 h11 h01
  let g : ℝ → ℝ := fun u ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2))
  have hf_shift : ∀ t x v, f t x v = g (v - t) := fun _ _ _ ↦ rfl
  have hg_int0 : ∫ u, g u = 1 := by
    rw [show (fun u ↦ g u) = fun u ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)) from
      rfl, integral_const_mul, h00, inv_mul_cancel₀ hsqrt_ne]
  have hg_int1 : ∫ u, u * g u = 0 := by
    have heq : (fun u ↦ u * g u) =
        fun u ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (u * Real.exp (-(u ^ 2 / 2))) := by
      ext u; dsimp [g]; ring
    rw [heq, integral_const_mul, h01, mul_zero]
  have hg_int2 : ∫ u, u ^ 2 * g u = 1 := by
    have heq : (fun u ↦ u ^ 2 * g u) =
        fun u ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (u * u * Real.exp (-(u ^ 2 / 2))) := by
      ext u; dsimp [g]; ring
    rw [heq, integral_const_mul, h11, inv_mul_cancel₀ hsqrt_ne]
  have hg_poly : ∀ q : ℝ[X], Integrable (fun u ↦ q.eval u * g u) := fun q ↦ by
    have heq : (fun u ↦ q.eval u * g u) =
        fun u ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (q.eval u * gaussianWeight (1 / 2) u) := by
      ext u; dsimp [g]; rw [← stdGaussianWeight_apply, stdGaussianWeight_def]; ring
    rw [heq]
    exact (integrable_poly_mul_gaussianWeight (a := 1 / 2) (by norm_num) q).const_mul _
  have hrho : ∀ t x, contMassDensity1D (f t) x = 1 := fun t x ↦ by
    rw [contMassDensity1D_def]
    simp_rw [hf_shift]
    rw [integral_sub_right_eq_self g t, hg_int0]
  have hJ : ∀ t x, contCurrentDensity1D (f t) x = t := fun t x ↦ by
    rw [contCurrentDensity1D_def]
    have heq : (fun v ↦ v * f t x v) = fun v ↦ ((v - t) + t) * g (v - t) := by
      ext v; rw [hf_shift t x v]; ring
    rw [heq, integral_sub_right_eq_self (fun u ↦ (u + t) * g u) t]
    have hsplit : (fun u ↦ (u + t) * g u) = fun u ↦ u * g u + t * g u := by ext u; ring
    have hi1 : Integrable (fun u ↦ u * g u) := by
      simpa only [eval_X] using hg_poly X
    have hi0 : Integrable (fun u ↦ t * g u) := by
      simpa only [eval_C] using hg_poly (C t)
    rw [hsplit, integral_add hi1 hi0, integral_const_mul, hg_int1, hg_int0]; ring
  have hvlasov_all : ∀ t x v,
      deriv (fun τ ↦ f τ x v) t + v * deriv (fun y ↦ f t y v) x +
        E t x * deriv (fun u ↦ f t x u) v = 0 := fun t x v ↦ by
    have hdt := (hasDerivAt_driftingMaxwellian_t t v).deriv
    have hdx : deriv (fun _ : ℝ ↦ f t 0 v) x = 0 := deriv_const x _
    have hdv := (hasDerivAt_driftingMaxwellian_v t v).deriv
    change deriv (fun τ ↦ f τ x v) t + v * deriv (fun _ ↦ f t 0 v) x +
      E t x * deriv (fun u ↦ f t x u) v = 0
    rw [hdt, hdx, hdv]; dsimp [E]; ring
  have hE_phi : ∀ t x, E t x = -deriv (φ t) x := fun t x ↦ by
    have hd : HasDerivAt (φ t) (-1) x := by convert (hasDerivAt_id' x).neg using 1
    rw [hd.deriv]; norm_num [E]
  have hpois : ∀ t x, -(deriv (deriv (φ t)) x) = contMassDensity1D (f t) x - ρ₀ := fun t x ↦ by
    have hd : deriv (φ t) = fun _ ↦ (-1 : ℝ) := funext fun y ↦ by
      have h1 : HasDerivAt (φ t) (-1) y := by convert (hasDerivAt_id' y).neg using 1
      exact h1.deriv
    rw [hd, deriv_const, neg_zero, hrho t x]; norm_num [ρ₀]
  let f_t : ℝ → ℝ → ℝ → ℝ := fun t x v ↦ (v - t) * f t x v
  let f_x : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
  let f_v : ℝ → ℝ := fun v ↦ -(v - 1) * f 1 0 v
  let C_B : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 2
  let B_t : ℝ → ℝ := fun v ↦ C_B * (3 + v ^ 2) * gaussianWeight (1 / 4) v
  let B_x : ℝ → ℝ := fun _ ↦ 0
  have hs_t : Set.Ioo (0 : ℝ) 2 ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hf_t_hd : ∀ t ∈ Set.Ioo (0 : ℝ) 2, ∀ v, HasDerivAt (fun τ ↦ f τ 0 v) (f_t t 0 v) t :=
    fun t _ v ↦ hasDerivAt_driftingMaxwellian_t t v
  have hf_x_hd : ∀ x ∈ (Set.univ : Set ℝ), ∀ v, HasDerivAt (fun y ↦ f 1 y v) (f_x 1 x v) x :=
    fun x _ v ↦ by simpa only [f_x] using hasDerivAt_const x (f 1 0 v)
  have hf_v_hd : ∀ v, HasDerivAt (fun u ↦ f 1 0 u) (f_v v) v :=
    fun v ↦ hasDerivAt_driftingMaxwellian_v 1 v
  have hvlasov_10 : ∀ v, f_t 1 0 v + v * f_x 1 0 v + E 1 0 * f_v v = 0 := fun v ↦ by
    simp only [f_t, f_x, f_v, E]; ring
  have hm_t : ∀ᶠ t in 𝓝 (1 : ℝ), AEStronglyMeasurable (fun v ↦ f t 0 v) volume :=
    Filter.Eventually.of_forall fun t ↦
      (by fun_prop : Continuous fun v ↦ f t 0 v).aestronglyMeasurable
  have hm_x : ∀ᶠ x in 𝓝 (0 : ℝ), AEStronglyMeasurable (fun v ↦ f 1 x v) volume :=
    Filter.Eventually.of_forall fun x ↦
      (by fun_prop : Continuous fun v ↦ f 1 x v).aestronglyMeasurable
  have hshift_poly : ∀ (q : ℝ[X]), Integrable (fun v ↦ q.eval (v - 1) * f 1 0 v) := fun q ↦ by
    have heq : (fun v ↦ q.eval (v - 1) * f 1 0 v) = fun v ↦ q.eval (v - 1) * g (v - 1) := rfl
    rw [heq]
    exact (hg_poly q).comp_sub_right 1
  have hf_int : Integrable (fun v ↦ f 1 0 v) := by
    simpa only [eval_one, one_mul] using hshift_poly 1
  have hvf_int : Integrable (fun v ↦ v * f 1 0 v) := by
    refine (hshift_poly (X + 1)).congr (ae_of_all _ fun v ↦ ?_)
    dsimp only; simp only [eval_add, eval_X, eval_one, sub_add_cancel]
  have hv2f_int : Integrable (fun v ↦ v ^ 2 * f 1 0 v) := by
    have hq := hshift_poly ((X + 1) ^ 2)
    simpa only [eval_pow, eval_add, eval_X, eval_one, sub_add_cancel] using hq
  have hv3f_int : Integrable (fun v ↦ v * v ^ 2 * f 1 0 v) := by
    have hq := hshift_poly ((X + 1) ^ 3)
    refine hq.congr (ae_of_all _ fun v ↦ ?_)
    dsimp only; simp only [eval_pow, eval_add, eval_X, eval_one, sub_add_cancel]; ring
  have hfv_int : Integrable f_v := by
    have hq := hshift_poly (-X)
    refine hq.congr (ae_of_all _ fun v ↦ ?_)
    dsimp only [f_v]; simp only [eval_neg, eval_X]
  have hv2fv_int : Integrable (fun v ↦ v ^ 2 * f_v v) := by
    have hq := hshift_poly (-X * (X + 1) ^ 2)
    refine hq.congr (ae_of_all _ fun v ↦ ?_)
    dsimp only [f_v]; simp only [eval_mul, eval_neg, eval_X, eval_pow, eval_add, eval_one,
      sub_add_cancel]; ring
  have hBt_bound : ∀ v, ∀ t ∈ Set.Ioo (0 : ℝ) 2, |f_t t 0 v| ≤ B_t v := fun v t ht ↦ by
    have hpos_f : 0 < f t 0 v := mul_pos (inv_pos.mpr hsqrt_pos) (Real.exp_pos _)
    have habs_ft : |f_t t 0 v| = |v - t| * f t 0 v := by
      dsimp [f_t]; rw [abs_mul, abs_of_pos hpos_f]
    have hvt_abs : |v - t| ≤ 3 + v ^ 2 := by
      have ht_abs : |t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hv_sq : |v| ≤ 1 + v ^ 2 := by
        rcases abs_cases v with ⟨h1, _⟩ | ⟨h1, _⟩ <;> nlinarith
      calc |v - t| ≤ |v| + |t| := abs_sub v t
        _ ≤ (1 + v ^ 2) + 2 := add_le_add hv_sq ht_abs
        _ = 3 + v ^ 2 := by ring
    have hexp_le : Real.exp (-((v - t) ^ 2 / 2)) ≤ Real.exp 2 * gaussianWeight (1 / 4) v := by
      rw [gaussianWeight_def, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have ht_sq : t ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
      have hquad : 0 ≤ (v - 2 * t) ^ 2 := sq_nonneg _
      linarith
    rw [habs_ft]
    calc |v - t| * f t 0 v
        = |v - t| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((v - t) ^ 2 / 2))) := rfl
      _ ≤ (3 + v ^ 2) * ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp 2 * gaussianWeight (1 / 4) v)) :=
          mul_le_mul hvt_abs (mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr hsqrt_pos.le))
            hpos_f.le (by positivity)
      _ = B_t v := by dsimp [B_t, C_B]; ring
  have hBt_int0 : Integrable B_t := by
    have heq : B_t = fun v ↦ C_B * ((C (3 : ℝ) + X ^ 2).eval v * gaussianWeight (1 / 4) v) := by
      ext v; simp [B_t, mul_assoc]
    rw [heq]
    exact (integrable_poly_mul_gaussianWeight (a := 1 / 4) (by norm_num)
      (C (3 : ℝ) + X ^ 2)).const_mul _
  have hBt_int2 : Integrable (fun v ↦ |v ^ 2| * B_t v) := by
    have heq : (fun v ↦ |v ^ 2| * B_t v) =
        fun v ↦ C_B * ((C (3 : ℝ) * X ^ 2 + X ^ 4).eval v * gaussianWeight (1 / 4) v) := by
      ext v
      simp only [abs_of_nonneg (sq_nonneg v), B_t, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      ring
    rw [heq]
    exact (integrable_poly_mul_gaussianWeight (a := 1 / 4) (by norm_num)
      (C (3 : ℝ) * X ^ 2 + X ^ 4)).const_mul _
  have hBx_bound : ∀ v, ∀ x ∈ (Set.univ : Set ℝ), |f_x 1 x v| ≤ B_x v := fun v x _ ↦ by
    simp [f_x, B_x]
  have hBx_int1 : Integrable (fun v ↦ |v| * B_x v) :=
    (integrable_zero ℝ ℝ volume).congr (ae_of_all _ fun _ ↦ by simp [B_x])
  have hBx_int3 : Integrable (fun v ↦ |v * v ^ 2| * B_x v) :=
    (integrable_zero ℝ ℝ volume).congr (ae_of_all _ fun _ ↦ by simp [B_x])
  obtain ⟨hρ_diff, hJ_diff, hmass⟩ := cont_mass_balance_1d hs_t Filter.univ_mem hf_t_hd hf_x_hd
    hf_v_hd hvlasov_10 hm_t hm_x hf_int hvf_int hfv_int hBt_int0 hBt_bound hBx_int1 hBx_bound
  have hφ_smooth : ContDiffAt ℝ 3 (Function.uncurry φ) (1, 0) :=
    (contDiff_snd (E := ℝ) (F := ℝ) (𝕜 := ℝ)).neg.contDiffAt
  have hamp := cont_ampere_compat_of_poisson_1d hφ_smooth
    (Filter.Eventually.of_forall fun p ↦ hE_phi p.1 p.2)
    (Filter.Eventually.of_forall fun p ↦ hpois p.1 p.2) hρ_diff hJ_diff hmass
  obtain ⟨_, _, hener⟩ := cont_energy_balance_1d hs_t Filter.univ_mem hf_t_hd hf_x_hd hf_v_hd
    (differentiableAt_const (1 : ℝ)) hvlasov_10 hm_t hm_x hvf_int hv2f_int hv3f_int hv2fv_int
    hBt_int2 hBt_bound hBx_int3 hBx_bound
  have hener_val : deriv (fun t ↦ contEnergy1D (f t) (E t) 0) 1 +
      deriv (fun x ↦ contHeatFlux1D (f 1) x) 0 = 1 := by
    rw [hener]
    have hEt : deriv (fun _ : ℝ ↦ (1 : ℝ)) 1 = 0 := deriv_const 1 _
    change E 1 0 * (deriv (fun _ : ℝ ↦ (1 : ℝ)) 1 + contCurrentDensity1D (f 1) 0) = 1
    rw [hEt, hJ 1 0]; norm_num [E]
  exact ⟨hvlasov_all, hE_phi, hpois, hmass, hamp.2, hener_val,
    by rw [hener_val]; exact one_ne_zero⟩

end SourceNote1

/-! ### 5. Remark 3.5: Nonlinear WENO3 Velocity Operator Violates `HasVelSBP` -/

section Weno3SBPFailure

/-- Nonlinear third-order positive-wind WENO3 interface flux on `Fin (N + 1)` using
`NumericalAnalysis.weno3ReconPos` on the 3-point stencil `(k - 2, k - 1, k)` with zero-padded
boundary evaluation `zeroPadEval`. -/
noncomputable def weno3UpwindPosFlux {N : ℕ} (ε : ℝ) (u : Fin N → ℝ) (k : Fin (N + 1)) : ℝ :=
  NumericalAnalysis.weno3ReconPos ε
    (zeroPadEval u ((k.1 : ℤ) - 2))
    (zeroPadEval u ((k.1 : ℤ) - 1))
    (zeroPadEval u (k.1 : ℤ))

theorem weno3UpwindPosFlux_def {N : ℕ} (ε : ℝ) (u : Fin N → ℝ) :
    weno3UpwindPosFlux ε u = fun k ↦ NumericalAnalysis.weno3ReconPos ε
      (zeroPadEval u ((k.1 : ℤ) - 2))
      (zeroPadEval u ((k.1 : ℤ) - 1))
      (zeroPadEval u (k.1 : ℤ)) := rfl

@[simp, grind =] theorem weno3UpwindPosFlux_apply {N : ℕ} (ε : ℝ) (u : Fin N → ℝ)
    (k : Fin (N + 1)) :
    weno3UpwindPosFlux ε u k = NumericalAnalysis.weno3ReconPos ε
      (zeroPadEval u ((k.1 : ℤ) - 2))
      (zeroPadEval u ((k.1 : ℤ) - 1))
      (zeroPadEval u (k.1 : ℤ)) := rfl

/-- Nonlinear positive-wind WENO3 velocity difference operator `intervalFluxDiff hv
(weno3UpwindPosFlux ε)`. -/
noncomputable def weno3UpwindPosOp {N : ℕ} (hv ε : ℝ) (u : Fin N → ℝ) : Fin N → ℝ :=
  intervalFluxDiff hv (weno3UpwindPosFlux ε) u

theorem weno3UpwindPosOp_def {N : ℕ} (hv ε : ℝ) :
    weno3UpwindPosOp (N := N) hv ε = intervalFluxDiff hv (weno3UpwindPosFlux ε) := rfl

@[simp, grind =] theorem weno3UpwindPosOp_apply {N : ℕ} (hv ε : ℝ) (u : Fin N → ℝ) (j : Fin N) :
    weno3UpwindPosOp hv ε u j =
      (weno3UpwindPosFlux ε u j.succ - weno3UpwindPosFlux ε u j.castSucc) / hv := rfl

/-- **Remark 3.5 (`\label{eq:sbp}`)**: on `Fin 7` with uniform velocity grid `v j = j - 3`, the
unit bump `u = ![0, 0, 0, 1, 0, 0, 0]` vanishes on the width-3 collar and satisfies exact
boundary-flux annihilation and mass conservation under `weno3UpwindPosOp 1 (1 / 100)`, yet fails
velocity summation by parts `1 * (weno3UpwindPosOp 1 (1 / 100) u ⬝ᵥ v) ≠ -(1 * (u ⬝ᵥ 1))`. -/
theorem weno3UpwindPosOp_violates_sbp :
    let v : Fin 7 → ℝ := fun j ↦ (j.1 : ℝ) - 3
    let u : Fin 7 → ℝ := ![0, 0, 0, 1, 0, 0, 0]
    VanishesOnCollar 3 u ∧
      weno3UpwindPosFlux (1 / 100) u 0 = 0 ∧
      weno3UpwindPosFlux (1 / 100) u (Fin.last 7) = 0 ∧
      1 * dotProduct (weno3UpwindPosOp 1 (1 / 100) u) 1 = 0 ∧
      1 * dotProduct (weno3UpwindPosOp 1 (1 / 100) u) v ≠ -(1 * dotProduct u 1) := by
  intro v u
  have hu_col : VanishesOnCollar 3 u := fun j hj ↦ by fin_cases j <;> simp_all [u]
  have hf0 : weno3UpwindPosFlux (1 / 100) u 0 = 0 := by
    rw [weno3UpwindPosFlux_apply]
    simp only [Fin.val_zero, Nat.cast_zero, zero_sub]
    rw [zeroPadEval_of_not_mem u (by omega), zeroPadEval_of_not_mem u (by omega),
      zeroPadEval_of_mem u (by omega) (by omega)]
    have hu0 : u ⟨(0 : ℤ).toNat, by omega⟩ = 0 := rfl
    rw [hu0, NumericalAnalysis.weno3ReconPos_const (by norm_num)]
  have hf7 : weno3UpwindPosFlux (1 / 100) u (Fin.last 7) = 0 := by
    rw [weno3UpwindPosFlux_apply]
    simp only [Fin.val_last, Nat.cast_ofNat]
    rw [zeroPadEval_of_mem u (by omega) (by omega), zeroPadEval_of_mem u (by omega) (by omega),
      zeroPadEval_of_not_mem u (by omega)]
    have hu5 : u ⟨(7 - 2 : ℤ).toNat, by omega⟩ = 0 := rfl
    have hu6 : u ⟨(7 - 1 : ℤ).toNat, by omega⟩ = 0 := rfl
    rw [hu5, hu6, NumericalAnalysis.weno3ReconPos_const (by norm_num)]
  have hmass : 1 * dotProduct (weno3UpwindPosOp 1 (1 / 100) u) 1 = 0 := by
    rw [weno3UpwindPosOp_def, dotProduct_intervalFluxDiff_one one_ne_zero, hf7, hf0, sub_zero]
  have hv_unif : ∀ k : Fin (7 - 1), v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩ = 1 :=
    fun k ↦ by simp only [v]; push_cast; ring
  have hsbp :=
    sum_intervalFluxDiff_mul_eq_sbp one_ne_zero (weno3UpwindPosFlux (1 / 100)) u v hv_unif
  have hdot_lhs : 1 * dotProduct (weno3UpwindPosOp 1 (1 / 100) u) v =
      ∑ j : Fin 7, 1 * intervalFluxDiff 1 (weno3UpwindPosFlux (1 / 100)) u j * v j := by
    rw [weno3UpwindPosOp_def, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hu_dot : -(1 * dotProduct u 1) = -1 := by
    simp only [dotProduct, Pi.one_apply, mul_one, one_mul, Fin.sum_univ_succ, Fin.sum_univ_zero, u]
    norm_num
  have hf1 : weno3UpwindPosFlux (1 / 100) u ⟨1, by omega⟩ = 0 := by
    rw [weno3UpwindPosFlux_apply]
    simp only [Nat.cast_one]
    rw [zeroPadEval_of_not_mem u (by omega), zeroPadEval_of_mem u (by omega) (by omega),
      zeroPadEval_of_mem u (by omega) (by omega)]
    have hu0 : u ⟨(1 - 1 : ℤ).toNat, by omega⟩ = 0 := rfl
    have hu1 : u ⟨(1 : ℤ).toNat, by omega⟩ = 0 := rfl
    rw [hu0, hu1, NumericalAnalysis.weno3ReconPos_const (by norm_num)]
  have hf2 : weno3UpwindPosFlux (1 / 100) u ⟨2, by omega⟩ = 0 := by
    rw [weno3UpwindPosFlux_apply]
    simp only [Nat.cast_ofNat]
    rw [zeroPadEval_of_mem u (by omega) (by omega), zeroPadEval_of_mem u (by omega) (by omega),
      zeroPadEval_of_mem u (by omega) (by omega)]
    have hu0 : u ⟨(2 - 2 : ℤ).toNat, by omega⟩ = 0 := rfl
    have hu1 : u ⟨(2 - 1 : ℤ).toNat, by omega⟩ = 0 := rfl
    have hu2 : u ⟨(2 : ℤ).toNat, by omega⟩ = 0 := rfl
    rw [hu0, hu1, hu2, NumericalAnalysis.weno3ReconPos_const (by norm_num)]
  have hf3 : weno3UpwindPosFlux (1 / 100) u ⟨3, by omega⟩ = 1 / 10203 := by
    rw [weno3UpwindPosFlux_apply]
    simp only [Nat.cast_ofNat]
    rw [zeroPadEval_of_mem u (by omega) (by omega), zeroPadEval_of_mem u (by omega) (by omega),
      zeroPadEval_of_mem u (by omega) (by omega)]
    have hu1 : u ⟨(3 - 2 : ℤ).toNat, by omega⟩ = 0 := rfl
    have hu2 : u ⟨(3 - 1 : ℤ).toNat, by omega⟩ = 0 := rfl
    have hu3 : u ⟨(3 : ℤ).toNat, by omega⟩ = 1 := rfl
    rw [hu1, hu2, hu3, NumericalAnalysis.weno3ReconPos_def, NumericalAnalysis.weno3Weight0_def,
      NumericalAnalysis.weno3Weight1_def, NumericalAnalysis.weno3Alpha0_def,
      NumericalAnalysis.weno3Alpha1_def, NumericalAnalysis.weno3Beta0_def,
      NumericalAnalysis.weno3Beta1_def]
    norm_num
  have hf4 : weno3UpwindPosFlux (1 / 100) u ⟨4, by omega⟩ = 5 / 6 := by
    rw [weno3UpwindPosFlux_apply]
    simp only [Nat.cast_ofNat]
    rw [zeroPadEval_of_mem u (by omega) (by omega), zeroPadEval_of_mem u (by omega) (by omega),
      zeroPadEval_of_mem u (by omega) (by omega)]
    have hu2 : u ⟨(4 - 2 : ℤ).toNat, by omega⟩ = 0 := rfl
    have hu3 : u ⟨(4 - 1 : ℤ).toNat, by omega⟩ = 1 := rfl
    have hu4 : u ⟨(4 : ℤ).toNat, by omega⟩ = 0 := rfl
    rw [hu2, hu3, hu4, NumericalAnalysis.weno3ReconPos_def, NumericalAnalysis.weno3Weight0_def,
      NumericalAnalysis.weno3Weight1_def, NumericalAnalysis.weno3Alpha0_def,
      NumericalAnalysis.weno3Alpha1_def, NumericalAnalysis.weno3Beta0_def,
      NumericalAnalysis.weno3Beta1_def]
    norm_num
  have hf5 : weno3UpwindPosFlux (1 / 100) u ⟨5, by omega⟩ = -(1 / 40806) := by
    rw [weno3UpwindPosFlux_apply]
    simp only [Nat.cast_ofNat]
    rw [zeroPadEval_of_mem u (by omega) (by omega), zeroPadEval_of_mem u (by omega) (by omega),
      zeroPadEval_of_mem u (by omega) (by omega)]
    have hu3 : u ⟨(5 - 2 : ℤ).toNat, by omega⟩ = 1 := rfl
    have hu4 : u ⟨(5 - 1 : ℤ).toNat, by omega⟩ = 0 := rfl
    have hu5 : u ⟨(5 : ℤ).toNat, by omega⟩ = 0 := rfl
    rw [hu3, hu4, hu5, NumericalAnalysis.weno3ReconPos_def, NumericalAnalysis.weno3Weight0_def,
      NumericalAnalysis.weno3Weight1_def, NumericalAnalysis.weno3Alpha0_def,
      NumericalAnalysis.weno3Alpha1_def, NumericalAnalysis.weno3Beta0_def,
      NumericalAnalysis.weno3Beta1_def]
    norm_num
  have hf6 : weno3UpwindPosFlux (1 / 100) u ⟨6, by omega⟩ = 0 := by
    rw [weno3UpwindPosFlux_apply]
    simp only [Nat.cast_ofNat]
    rw [zeroPadEval_of_mem u (by omega) (by omega), zeroPadEval_of_mem u (by omega) (by omega),
      zeroPadEval_of_mem u (by omega) (by omega)]
    have hu4 : u ⟨(6 - 2 : ℤ).toNat, by omega⟩ = 0 := rfl
    have hu5 : u ⟨(6 - 1 : ℤ).toNat, by omega⟩ = 0 := rfl
    have hu6 : u ⟨(6 : ℤ).toNat, by omega⟩ = 0 := rfl
    rw [hu4, hu5, hu6, NumericalAnalysis.weno3ReconPos_const (by norm_num)]
  have hsbp_ne : 1 * dotProduct (weno3UpwindPosOp 1 (1 / 100) u) v ≠ -(1 * dotProduct u 1) := by
    rw [hdot_lhs, hsbp, hf7, hf0, zero_mul, zero_mul, sub_zero, zero_sub, one_mul,
      Fin.sum_univ_six, hu_dot]
    change -(weno3UpwindPosFlux (1 / 100) u ⟨1, by omega⟩ +
      weno3UpwindPosFlux (1 / 100) u ⟨2, by omega⟩ +
      weno3UpwindPosFlux (1 / 100) u ⟨3, by omega⟩ +
      weno3UpwindPosFlux (1 / 100) u ⟨4, by omega⟩ +
      weno3UpwindPosFlux (1 / 100) u ⟨5, by omega⟩ +
      weno3UpwindPosFlux (1 / 100) u ⟨6, by omega⟩) ≠ -1
    rw [hf1, hf2, hf3, hf4, hf5, hf6]
    norm_num
  exact ⟨hu_col, hf0, hf7, hmass, hsbp_ne⟩

end Weno3SBPFailure

end Papers.arxiv_2201_10397
