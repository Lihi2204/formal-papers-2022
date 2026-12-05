module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Zhao, Eric Chung, "Constraint energy
   minimizing generalized multiscale finite element method for convection diffusion equation",
   arXiv:2203.16035, https://arxiv.org/abs/2203.16035. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16035.BasisDecay
public import Papers.arxiv_2203_16035.ExponentialDecay

/-!
# Global Multiscale Basis Error Summation (Lemma 4.4)

This module formalizes Lemma 4.4 of Lina Zhao and Eric Chung,
"Constraint energy minimizing generalized multiscale finite element method for convection
diffusion equation" (`arXiv:2203.16035`), establishing the overlap-controlled summation bound
on multiscale basis truncation errors `‖∑_i e_i‖_a²`.

## Main declarations

* `Papers.arxiv_2203_16035.LocalSpectralSystem.basisErrorSum`: global multiscale basis
  truncation residual `∑_{i, j} c_{ij} (ψ_j^{(i)} - ψ_{j,ms}^{(i)})`.
* `LocalSpectralSystem.energyNorm_basisErrorSum_sq_le`: Lemma 4.4 bounding `‖∑_i e_i‖_a²` by
  `4 D (1 + Λ⁻¹) C_ov (k + 1)² ∑_i ‖e_i‖_a²`.

## Source correspondence

* `paper2.tex`:
  * Section 4, Lemma 4.4:
    `LocalSpectralSystem.basisErrorSum`,
    `LocalSpectralSystem.energyNorm_basisErrorSum_sq_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_16035

open MeasureTheory Set TopologicalSpace
open scoped Distributions Gradient InnerProductSpace Matrix

namespace LocalSpectralSystem

variable {P : ConvectionDiffusionPDE} {G : CoarseMeshHierarchy P} (S : LocalSpectralSystem P G)

/-- Global multiscale basis truncation residual
`∑_{i=1}^N ∑_{j=1}^{l_i} c_{ij} (ψ_j^{(i)} - ψ_{j,ms}^{(i)})` (Lemma 4.4). -/
def basisErrorSum (k : ℕ) (c : (i : Fin G.numCoarse) → Fin (S.numModes i) → ℝ) : H10 P.Omega :=
  ∑ i : Fin G.numCoarse, ∑ j : Fin (S.numModes i),
    c i j • (S.globalMultiscaleBasis i j - S.localMultiscaleBasis i j k)

theorem basisErrorSum_def (k : ℕ) (c : (i : Fin G.numCoarse) → Fin (S.numModes i) → ℝ) :
    S.basisErrorSum k c =
      ∑ i : Fin G.numCoarse, ∑ j : Fin (S.numModes i),
        c i j • (S.globalMultiscaleBasis i j - S.localMultiscaleBasis i j k) := by rfl

private theorem localBlockError_mem_auxKernel (k : ℕ)
    (c : (i : Fin G.numCoarse) → Fin (S.numModes i) → ℝ) (i : Fin G.numCoarse) :
    (∑ j : Fin (S.numModes i),
      c i j • (S.globalMultiscaleBasis i j - S.localMultiscaleBasis i j k)) ∈ S.auxKernel := by
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  exact S.sub_mem_auxKernel_of_isPhiOrthogonal
    (S.isGlobalMultiscaleBasis_iff.mp (S.globalMultiscaleBasis_spec i j)).1
    (S.isLocalMultiscaleBasis_iff.mp (S.localMultiscaleBasis_spec i j k)).2.1

private theorem diffBilin_finsetSum_left {ι : Type*} (s : Finset ι)
    (e : ι → H10 P.Omega) (v : H10 P.Omega) :
    P.diffBilin (∑ i ∈ s, e i) v = ∑ i ∈ s, P.diffBilin (e i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact P.diffBilin_zero_left v
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, P.diffBilin_add_left, ih, Finset.sum_insert ha]

private theorem diffBilin_finsetSum_smul_left {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) (g : ι → H10 P.Omega) (v : H10 P.Omega) :
    P.diffBilin (∑ j ∈ s, f j • g j) v = ∑ j ∈ s, f j * P.diffBilin (g j) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact P.diffBilin_zero_left v
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, P.diffBilin_add_left, P.diffBilin_smul_left, ih,
      Finset.sum_insert ha]

private theorem diffBilin_eq_zero_of_oversample_disjoint
    (S : LocalSpectralSystem P G)
    {i : Fin G.numCoarse} {k : ℕ} {u v : H10 P.Omega}
    (hu : u ∈ P.zeroTraceSubmodule (G.oversample i k))
    (hv : ∀ m ∈ G.oversampleCells i k, ∀ᵐ x ∂volume.restrict (G.cell m),
      TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) x = 0) :
    P.diffBilin u v = 0 := by
  rw [S.diffBilin_eq_sum_localABilin]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [S.localABilin_def]
  by_cases hm : m ∈ G.oversampleCells i k
  · have hgv0 := TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero (G.hcell_le m) (hv m hm)
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hgv0] with x hx
    simp [hx]
  · have hu0 := value_ae_eq_zero_on_cell_of_mem_zeroTraceSubmodule_oversample (G := G) hu hm
    have hgu0 := TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero (G.hcell_le m) hu0
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hgu0] with x hx
    simp [hx]

private theorem diffBilin_localBlockError_eq_zero (k : ℕ)
    (c : (i : Fin G.numCoarse) → Fin (S.numModes i) → ℝ) (i : Fin G.numCoarse)
    {v : H10 P.Omega}
    (hv_inner : ∀ m ∈ G.oversampleCells i k, ∀ᵐ x ∂volume.restrict (G.cell m),
      TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) x = 0)
    (hv_ker : v ∈ S.auxKernel) :
    P.diffBilin
      (∑ j : Fin (S.numModes i),
        c i j • (S.globalMultiscaleBasis i j - S.localMultiscaleBasis i j k)) v = 0 := by
  rw [diffBilin_finsetSum_smul_left]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h1 : P.diffBilin (S.globalMultiscaleBasis i j) v = 0 :=
    S.diffBilin_eq_zero_of_isGlobalMultiscaleBasis (S.globalMultiscaleBasis_spec i j) hv_ker
  have h2 : P.diffBilin (S.localMultiscaleBasis i j k) v = 0 :=
    diffBilin_eq_zero_of_oversample_disjoint S
      ((S.isLocalMultiscaleBasis_iff.mp (S.localMultiscaleBasis_spec i j k)).1) hv_inner
  rw [P.diffBilin_sub_left, h1, h2, sub_self, mul_zero]

private theorem norm_add_sq_le_two_mul_add_two_mul {E : Type*} [SeminormedAddCommGroup E]
    (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 := sq_nonneg (‖a‖ - ‖b‖)
  linarith

private theorem value_h10_sub_conv (u v : H10 P.Omega) :
    TauCeti.W1p.value ((u - v : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) =
      TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2) -
        TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) := by
  rw [Submodule.coe_sub]
  simpa only [← TauCeti.W1p.valueL_apply] using
    map_sub (TauCeti.W1p.valueL (mu := volume) (Omega := P.Omega) (p := 2))
      (u : TauCeti.W1p volume P.Omega 2) (v : TauCeti.W1p volume P.Omega 2)

private theorem localProj_mem_auxKernel_zero {w : H10 P.Omega} (hw : w ∈ S.auxKernel)
    (m : Fin G.numCoarse) :
    S.localProj m (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2)) = 0 := by
  rw [S.localProj_def]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have h0 : S.localSBilin m (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))
      (S.eigenfunL2 m t) = 0 :=
    S.localSBilin_eigenfun_eq_zero_of_mem_auxKernel hw m t
  rw [h0, zero_div, zero_smul]

private theorem res_localProj_eq {w χ_w : H10 P.Omega} (hw : w ∈ S.auxKernel)
    (m : Fin G.numCoarse) :
    S.localProj m (TauCeti.W1p.value ((w - χ_w : H10 P.Omega) : TauCeti.W1p volume P.Omega 2)) =
      -S.localProj m (TauCeti.W1p.value (χ_w : TauCeti.W1p volume P.Omega 2)) := by
  have hsub :
      S.localProj m (TauCeti.W1p.value ((w - χ_w : H10 P.Omega) : TauCeti.W1p volume P.Omega 2)) =
        S.localProj m (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2)) -
          S.localProj m (TauCeti.W1p.value (χ_w : TauCeti.W1p volume P.Omega 2)) := by
    rw [value_h10_sub_conv]
    simp only [S.localProj_def, S.localSBilin_sub_left, sub_div, sub_smul, Finset.sum_sub_distrib]
  rw [hsub, localProj_mem_auxKernel_zero S hw m, zero_sub]

private theorem res_value_ae_zero_inner (i : Fin G.numCoarse) (k : ℕ) (w : H10 P.Omega)
    {m : Fin G.numCoarse} (hm : m ∈ G.oversampleCells i k) :
    ∀ᵐ x ∂volume.restrict (G.cell m),
      TauCeti.W1p.value ((w - G.cutoffMul i (k + 1) k (Nat.lt_succ_self k) w : H10 P.Omega) :
        TauCeti.W1p volume P.Omega 2) x = 0 := by
  have hk1 : k < k + 1 := Nat.lt_succ_self k
  let χ_w : H10 P.Omega := G.cutoffMul i (k + 1) k hk1 w
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
      (Lp.coeFn_sub (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))
        (TauCeti.W1p.value (χ_w : TauCeti.W1p volume P.Omega 2))),
    ae_restrict_of_ae_restrict_of_subset (G.hcell_le m) (G.value_cutoffMul_ae i (k + 1) k hk1 w),
    ae_restrict_mem (G.cell m).isOpen.measurableSet] with x hsub hcut hxm
  have hxin : x ∈ (G.oversample i k : Set Domain2D) := (G.hoversample_union i k).2 m hm hxm
  rw [Submodule.coe_sub, ← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply,
    TauCeti.W1p.valueL_apply, hsub, Pi.sub_apply]
  change TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x -
    TauCeti.W1p.value (χ_w : TauCeti.W1p volume P.Omega 2) x = 0
  have hcut' : TauCeti.W1p.value (χ_w : TauCeti.W1p volume P.Omega 2) x =
      G.cutoff i (k + 1) k hk1 x * TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x := hcut
  rw [hcut', G.hcutoff_one i (k + 1) k hk1 x hxin, one_mul, sub_self]

private theorem res_localProj_inner_zero (i : Fin G.numCoarse) (k : ℕ) (w : H10 P.Omega)
    {m : Fin G.numCoarse} (hm : m ∈ G.oversampleCells i k) :
    S.localProj m (TauCeti.W1p.value
      ((w - G.cutoffMul i (k + 1) k (Nat.lt_succ_self k) w : H10 P.Omega) :
        TauCeti.W1p volume P.Omega 2)) = 0 := by
  have hz : ∀ᵐ x ∂volume.restrict (G.cell m),
      (TauCeti.W1p.value
        ((w - G.cutoffMul i (k + 1) k (Nat.lt_succ_self k) w : H10 P.Omega) :
          TauCeti.W1p volume P.Omega 2) : Domain2D → ℝ) x =
        (0 : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) x := by
    filter_upwards [res_value_ae_zero_inner (P := P) (G := G) i k w hm,
      ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
        (Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))] with x hx h0
    rw [hx, h0, Pi.zero_apply]
  rw [S.localProj_eq_of_ae_eq_cell m _ _ hz, S.localProj_zero]

private theorem globalProj_sub_conv
    (u v : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.globalProj (u - v) = S.globalProj u - S.globalProj v := by
  have h1 : u - v = u + (-1 : ℝ) • v := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h1, S.globalProj_add, S.globalProj_smul, neg_one_smul, ← sub_eq_add_neg]

private theorem test_sub_mem_oversample_auxKernel (i : Fin G.numCoarse) (k : ℕ)
    (w χ_w z_i : H10 P.Omega) (hχ : χ_w = G.cutoffMul i (k + 1) k (Nat.lt_succ_self k) w)
    (hz_proj : S.globalProj (TauCeti.W1p.value (z_i : TauCeti.W1p volume P.Omega 2)) =
      S.globalProj (TauCeti.W1p.value
        ((w - χ_w : H10 P.Omega) : TauCeti.W1p volume P.Omega 2)))
    (hz_zero : ∀ m : Fin G.numCoarse,
      S.localProj m (TauCeti.W1p.value
        ((w - χ_w : H10 P.Omega) : TauCeti.W1p volume P.Omega 2)) = 0 →
      ∀ᵐ x ∂volume.restrict (G.cell m),
        TauCeti.W1p.value (z_i : TauCeti.W1p volume P.Omega 2) x = 0) :
    (∀ m ∈ G.oversampleCells i k, ∀ᵐ x ∂volume.restrict (G.cell m),
      TauCeti.W1p.value ((w - (χ_w + z_i) : H10 P.Omega) :
        TauCeti.W1p volume P.Omega 2) x = 0) ∧
      w - (χ_w + z_i) ∈ S.auxKernel := by
  have hid : w - (χ_w + z_i) = (w - χ_w) - z_i := by abel
  refine ⟨?_, ?_⟩
  · intro m hm
    rw [hid]
    have hsub_ae := ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
      (TauCeti.W1p.value_sub_ae ((w - χ_w : H10 P.Omega) : TauCeti.W1p volume P.Omega 2)
        (z_i : TauCeti.W1p volume P.Omega 2))
    have hr0 : ∀ᵐ x ∂volume.restrict (G.cell m),
        TauCeti.W1p.value ((w - χ_w : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) x = 0 := by
      rw [hχ]; exact res_value_ae_zero_inner (P := P) (G := G) i k w hm
    have hz0 : ∀ᵐ x ∂volume.restrict (G.cell m),
        TauCeti.W1p.value (z_i : TauCeti.W1p volume P.Omega 2) x = 0 := by
      apply hz_zero m
      rw [hχ]; exact res_localProj_inner_zero S i k w hm
    filter_upwards [hsub_ae, hr0, hz0] with x hsub hrx hzx
    rw [Submodule.coe_sub, hsub, Pi.sub_apply, hrx, hzx, sub_self]
  · rw [hid]
    refine S.mem_auxKernel_iff.mpr ?_
    rw [value_h10_sub_conv, globalProj_sub_conv, hz_proj, sub_self]

private theorem integrable_kappa_dot_grad_cell (m : Fin G.numCoarse) (u : H10 P.Omega) :
    Integrable (fun x ↦ P.kappa x *
        (TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x ⬝ᵥ
          TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x))
      (volume.restrict (G.cell m)) := by
  have h1 := TauCeti.PDE.integrable_energyIntegrand_jetField P.memLp_diffIntegrand
    (u : TauCeti.W1p volume P.Omega 2) (u : TauCeti.W1p volume P.Omega 2)
  refine (h1.mono_measure (Measure.restrict_mono_set volume (G.hcell_le m))).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
    ConvectionDiffusionPDE.diffMatrix_apply, TauCeti.PDE.matrixBilinearForm_apply,
    TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    inner_zero_left, zero_mul, add_zero]
  ring

private lemma chi_pointwise_integrand_le
    {kappa val c H b0 bnorm cGrad : ℝ}
    {gchi gw gradc : Domain2D}
    (hgchi : gchi = c • gw + val • gradc)
    (hk_nonneg : 0 ≤ kappa) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hcut_g : ‖gradc‖ ≤ cGrad * H⁻¹) (hH_pos : 0 < H)
    (hb0_pos : 0 < b0) (hb1 : b0 ≤ bnorm) :
    kappa * ‖gchi‖ ^ 2 ≤
      2 * (kappa * ‖gw‖ ^ 2) +
        2 * (cGrad ^ 2 * b0 ^ (-2 : ℝ)) *
          (H ^ (-2 : ℝ) * kappa * bnorm ^ 2 * val * val) := by
  rw [hgchi]
  have hnorm_split := norm_add_sq_le_two_mul_add_two_mul (c • gw) (val • gradc)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs] at hnorm_split
  have hc_sq : c ^ 2 ≤ 1 := by nlinarith
  have hg_sq : ‖gradc‖ ^ 2 ≤ cGrad ^ 2 * H ^ (-2 : ℝ) := by
    have h1 : ‖gradc‖ ^ 2 ≤ (cGrad * H⁻¹) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcut_g 2
    have h2 : H⁻¹ ^ 2 = H ^ (-2 : ℝ) := by
      rw [inv_pow, Real.rpow_neg hH_pos.le, Real.rpow_two]
    calc
      ‖gradc‖ ^ 2 ≤ (cGrad * H⁻¹) ^ 2 := h1
      _ = cGrad ^ 2 * H⁻¹ ^ 2 := by ring
      _ = cGrad ^ 2 * H ^ (-2 : ℝ) := by rw [h2]
  have hbeta_sq : 1 ≤ b0 ^ (-2 : ℝ) * bnorm ^ 2 := by
    have hb_pow : b0 ^ 2 ≤ bnorm ^ 2 := pow_le_pow_left₀ hb0_pos.le hb1 2
    have hpow2 : b0 ^ (-2 : ℝ) = (b0 ^ 2)⁻¹ := by
      rw [Real.rpow_neg hb0_pos.le, Real.rpow_two]
    rw [hpow2, ← div_eq_inv_mul, one_le_div (sq_pos_of_pos hb0_pos)]
    exact hb_pow
  have hterm1 : c ^ 2 * ‖gw‖ ^ 2 ≤ ‖gw‖ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hc_sq
  have hH_nonneg : 0 ≤ H ^ (-2 : ℝ) := Real.rpow_nonneg hH_pos.le _
  have hc_nonneg : 0 ≤ cGrad ^ 2 := sq_nonneg _
  have hterm2 : val ^ 2 * ‖gradc‖ ^ 2 ≤
      (cGrad ^ 2 * b0 ^ (-2 : ℝ)) * (H ^ (-2 : ℝ) * bnorm ^ 2 * val ^ 2) := by
    have h1 : val ^ 2 * ‖gradc‖ ^ 2 ≤ val ^ 2 * (cGrad ^ 2 * H ^ (-2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hg_sq (sq_nonneg _)
    calc
      val ^ 2 * ‖gradc‖ ^ 2 ≤ val ^ 2 * (cGrad ^ 2 * H ^ (-2 : ℝ)) := h1
      _ = (cGrad ^ 2 * H ^ (-2 : ℝ) * val ^ 2) * 1 := by ring
      _ ≤ (cGrad ^ 2 * H ^ (-2 : ℝ) * val ^ 2) * (b0 ^ (-2 : ℝ) * bnorm ^ 2) :=
          mul_le_mul_of_nonneg_left hbeta_sq (by positivity)
      _ = (cGrad ^ 2 * b0 ^ (-2 : ℝ)) * (H ^ (-2 : ℝ) * bnorm ^ 2 * val ^ 2) := by ring
  have hinner : 2 * (c ^ 2 * ‖gw‖ ^ 2) + 2 * (val ^ 2 * ‖gradc‖ ^ 2) ≤
      2 * ‖gw‖ ^ 2 + 2 * ((cGrad ^ 2 * b0 ^ (-2 : ℝ)) *
        (H ^ (-2 : ℝ) * bnorm ^ 2 * val ^ 2)) :=
    add_le_add (mul_le_mul_of_nonneg_left hterm1 zero_le_two)
      (mul_le_mul_of_nonneg_left hterm2 zero_le_two)
  calc
    kappa * ‖c • gw + val • gradc‖ ^ 2 ≤
        kappa * (2 * (c ^ 2 * ‖gw‖ ^ 2) + 2 * (val ^ 2 * ‖gradc‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hnorm_split hk_nonneg
    _ ≤ kappa * (2 * ‖gw‖ ^ 2 + 2 * ((cGrad ^ 2 * b0 ^ (-2 : ℝ)) *
          (H ^ (-2 : ℝ) * bnorm ^ 2 * val ^ 2))) :=
        mul_le_mul_of_nonneg_left hinner hk_nonneg
    _ = 2 * (kappa * ‖gw‖ ^ 2) +
        2 * (cGrad ^ 2 * b0 ^ (-2 : ℝ)) * (H ^ (-2 : ℝ) * kappa * bnorm ^ 2 * val * val) := by
      ring

private lemma dot_self_eq_norm_sq (v : Domain2D) : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  rfl

private theorem chi_localABilin_cell_le (i : Fin G.numCoarse) (k : ℕ) (w χ_w : H10 P.Omega)
    (hχ : χ_w = G.cutoffMul i (k + 1) k (Nat.lt_succ_self k) w) (m : Fin G.numCoarse) :
    S.localABilin m (χ_w : TauCeti.W1p volume P.Omega 2) (χ_w : TauCeti.W1p volume P.Omega 2) ≤
      if m ∈ G.oversampleCells i (k + 1) then
        2 * S.localABilin m (w : TauCeti.W1p volume P.Omega 2)
            (w : TauCeti.W1p volume P.Omega 2) +
          2 * (G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
            S.localSBilin m (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))
              (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))
      else 0 := by
  have hk1 : k < k + 1 := Nat.lt_succ_self k
  by_cases hm : m ∈ G.oversampleCells i (k + 1)
  · simp only [hm, ↓reduceIte, S.localABilin_def, S.localSBilin_def]
    have hgrad_ae : ∀ᵐ x ∂volume.restrict (G.cell m),
        TauCeti.W1p.gradient (χ_w : TauCeti.W1p volume P.Omega 2) x =
          G.cutoff i (k + 1) k hk1 x •
            TauCeti.W1p.gradient (w : TauCeti.W1p volume P.Omega 2) x +
          TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x •
            _root_.gradient (G.cutoff i (k + 1) k hk1) x := by
      rw [hχ]
      exact ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
        (G.gradient_cutoffMul_ae i (k + 1) k hk1 w)
    have hint1 := integrable_kappa_dot_grad_cell (P := P) (G := G) m χ_w
    have hintw := integrable_kappa_dot_grad_cell (P := P) (G := G) m w
    have hints := LocalSpectralSystem.integrable_localSBilin (P := P) (G := G) m
      (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))
      (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))
    have hint2 : Integrable (fun x ↦
        2 * (P.kappa x * (TauCeti.W1p.gradient (w : TauCeti.W1p volume P.Omega 2) x ⬝ᵥ
          TauCeti.W1p.gradient (w : TauCeti.W1p volume P.Omega 2) x)) +
        2 * (G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
          (G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
            TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x *
            TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x))
        (volume.restrict (G.cell m)) :=
      (hintw.const_mul 2).add (hints.const_mul _)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hintw.const_mul 2)
      (hints.const_mul _)]
    refine integral_mono_ae hint1 hint2 ?_
    filter_upwards [ae_restrict_mem (G.cell m).isOpen.measurableSet, hgrad_ae] with x hxm hgx
    have hk := P.hkappa_bounds x (G.hcell_le m hxm)
    have hb := P.hbeta_bounds x (G.hcell_le m hxm)
    have hcut_b := G.hcutoff_bounds i (k + 1) k hk1 x
    have hcut_g := G.hcutoff_grad i (k + 1) k hk1 x (G.hcell_le m hxm)
    rw [dot_self_eq_norm_sq, dot_self_eq_norm_sq]
    exact chi_pointwise_integrand_le hgx (le_trans P.kappa0_pos.le hk.1)
      hcut_b.1 hcut_b.2 hcut_g G.hmeshSize P.beta0_pos hb.1
  · simp only [hm, ↓reduceIte]
    have hval0 : ∀ᵐ x ∂volume.restrict (G.cell m),
        TauCeti.W1p.value (χ_w : TauCeti.W1p volume P.Omega 2) x = 0 := by
      rw [hχ]
      exact value_ae_eq_zero_on_cell_of_mem_zeroTraceSubmodule_oversample (G := G)
        (G.cutoffMul_mem_zeroTraceSubmodule i (k + 1) k hk1 w) hm
    have hg0 := TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero (G.hcell_le m) hval0
    rw [S.localABilin_def]
    have heq0 : (∫ x in G.cell m, P.kappa x *
        (TauCeti.W1p.gradient (χ_w : TauCeti.W1p volume P.Omega 2) x ⬝ᵥ
          TauCeti.W1p.gradient (χ_w : TauCeti.W1p volume P.Omega 2) x)) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hg0] with x hx
      simp [hx]
    exact le_of_eq heq0

private lemma chi_energy_alg {eChi suppE suppS cB2 gInv D : ℝ}
    (h1 : eChi ≤ 2 * suppE + 2 * cB2 * suppS)
    (hspec : suppS ≤ gInv * suppE)
    (hD : 4 * (1 + cB2) ≤ D)
    (hcB : 0 ≤ cB2) (hg : 0 ≤ gInv) (hE : 0 ≤ suppE) :
    2 * eChi ≤ D * (1 + gInv) * suppE := by
  have h2 : eChi ≤ 2 * suppE + 2 * cB2 * (gInv * suppE) := by
    nlinarith [mul_le_mul_of_nonneg_left hspec (mul_nonneg zero_le_two hcB)]
  have h3 : 2 * eChi ≤ 4 * (1 + cB2) * (1 + gInv) * suppE := by
    have hnonneg : 0 ≤ cB2 * suppE := mul_nonneg hcB hE
    nlinarith
  have h4 : 4 * (1 + cB2) * (1 + gInv) * suppE ≤ D * (1 + gInv) * suppE :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (by linarith)) hE
  exact h3.trans h4

private lemma sum_ite_two_add_mul {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (c : ℝ) (a b : α → ℝ) :
    (∑ m : α, if m ∈ s then 2 * a m + 2 * c * b m else 0) =
      2 * (∑ m ∈ s, a m) + 2 * c * (∑ m ∈ s, b m) := by
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]

private theorem chi_energyNorm_sq_le (i : Fin G.numCoarse) (k : ℕ)
    {w : H10 P.Omega} (hw : w ∈ S.auxKernel) (χ_w : H10 P.Omega)
    (hχ : χ_w = G.cutoffMul i (k + 1) k (Nat.lt_succ_self k) w) :
    2 * P.energyNorm χ_w ^ 2 ≤
      S.rightInverseConst * (1 + S.spectralGap⁻¹) *
        ∑ m ∈ G.oversampleCells i (k + 1),
          S.localABilin m (w : TauCeti.W1p volume P.Omega 2)
            (w : TauCeti.W1p volume P.Omega 2) := by
  let supp := G.oversampleCells i (k + 1)
  let suppEnergy := ∑ m ∈ supp,
    S.localABilin m (w : TauCeti.W1p volume P.Omega 2) (w : TauCeti.W1p volume P.Omega 2)
  have hspec : (∑ m ∈ supp, S.localSBilin m (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))
      (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))) ≤ S.spectralGap⁻¹ * suppEnergy := by
    simpa only [suppEnergy, S.localABilin_eq_localEnergyNorm_sq] using
      S.sum_cell_sNorm_sq_le_inv_spectralGap hw supp
  have h1 : P.energyNorm χ_w ^ 2 ≤
      2 * suppEnergy +
        2 * (G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
          ∑ m ∈ supp, S.localSBilin m (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))
            (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2)) := by
    rw [P.energyNorm_sq, S.diffBilin_eq_sum_localABilin]
    have hsum1 :
        (∑ m : Fin G.numCoarse,
          S.localABilin m (χ_w : TauCeti.W1p volume P.Omega 2)
            (χ_w : TauCeti.W1p volume P.Omega 2)) ≤
        ∑ m : Fin G.numCoarse,
          if m ∈ supp then
            2 * S.localABilin m (w : TauCeti.W1p volume P.Omega 2)
                (w : TauCeti.W1p volume P.Omega 2) +
              2 * (G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
                S.localSBilin m (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))
                  (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))
          else 0 :=
      Finset.sum_le_sum fun m _ ↦ chi_localABilin_cell_le S i k w χ_w hχ m
    exact hsum1.trans_eq (sum_ite_two_add_mul supp _
      (fun m ↦ S.localABilin m (w : TauCeti.W1p volume P.Omega 2)
        (w : TauCeti.W1p volume P.Omega 2))
      (fun m ↦ S.localSBilin m (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))
        (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))))
  have hcB : 0 ≤ G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ) := by
    have : 0 ≤ P.beta0 ^ (-2 : ℝ) := Real.rpow_nonneg P.beta0_pos.le _
    positivity
  have hD : 4 * (1 + G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) ≤ S.rightInverseConst :=
    S.four_mul_cutoff_le_rightInverseConst
  exact chi_energy_alg h1 hspec hD hcB (inv_nonneg.mpr S.hspectralGap_pos.le)
    (Finset.sum_nonneg fun m _ ↦ S.localABilin_self_nonneg m w)

private theorem localSBilin_add_right_conv (m : Fin G.numCoarse)
    (u v w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSBilin m u (v + w) = S.localSBilin m u v + S.localSBilin m u w := by
  rw [S.localSBilin_comm, S.localSBilin_add_left, S.localSBilin_comm m v u,
    S.localSBilin_comm m w u]

private theorem localSBilin_smul_right_conv (m : Fin G.numCoarse) (c : ℝ)
    (u v : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSBilin m u (c • v) = c * S.localSBilin m u v := by
  rw [S.localSBilin_comm, S.localSBilin_smul_left, S.localSBilin_comm m v u]

private theorem localSBilin_zero_right_conv (m : Fin G.numCoarse)
    (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSBilin m u 0 = 0 := by
  rw [S.localSBilin_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
    (Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))] with x hx
  rw [hx, Pi.zero_apply, mul_zero]

private theorem map_finset_sum_localSBilin_conv {ι : Type*} (m : Fin G.numCoarse)
    (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))
    (s : Finset ι) (f : ι → Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSBilin m u (∑ x ∈ s, f x) = ∑ x ∈ s, S.localSBilin m u (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [localSBilin_zero_right_conv]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, localSBilin_add_right_conv, ih, Finset.sum_insert ha]

private theorem localSBilin_localProj_le_self_conv (m : Fin G.numCoarse)
    (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSBilin m (S.localProj m u) (S.localProj m u) ≤ S.localSBilin m u u := by
  have horth_ej : ∀ j : Fin (S.numModes m),
      S.localSBilin m (u - S.localProj m u) (S.eigenfunL2 m j) = 0 := by
    intro j
    rw [S.localSBilin_sub_left, sub_eq_zero, S.localSBilin_comm m (S.localProj m u) _,
      S.localProj_def, map_finset_sum_localSBilin_conv, Finset.sum_eq_single j]
    · rw [localSBilin_smul_right_conv]
      have hpos : 0 < S.localSBilin m (S.eigenfunL2 m j) (S.eigenfunL2 m j) := by
        rw [S.localSBilin_eigenfunL2_eigenfunL2]
        simpa only [sq, mul_assoc] using S.heigenfun_norm_pos m j
      rw [div_mul_cancel₀ _ hpos.ne']
    · intro t _ htj
      rw [localSBilin_smul_right_conv]
      have horth : S.localSBilin m (S.eigenfunL2 m j) (S.eigenfunL2 m t) = 0 := by
        rw [S.localSBilin_eigenfunL2_eigenfunL2]
        simpa only [mul_assoc] using S.heigenfun_orth m htj.symm
      rw [horth, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  have horth_proj : S.localSBilin m (u - S.localProj m u) (S.localProj m u) = 0 := by
    conv_lhs => rhs; rw [S.localProj_def]
    rw [map_finset_sum_localSBilin_conv]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [localSBilin_smul_right_conv, horth_ej t, mul_zero]
  have hnonneg : 0 ≤ S.localSBilin m (u - S.localProj m u) (u - S.localProj m u) :=
    S.localSBilin_self_nonneg m _
  have hexp : S.localSBilin m (u - S.localProj m u) (u - S.localProj m u) =
      S.localSBilin m u u -
        2 * S.localSBilin m (u - S.localProj m u) (S.localProj m u) -
        S.localSBilin m (S.localProj m u) (S.localProj m u) := by
    rw [S.localSBilin_sub_left, S.localSBilin_comm m u (u - S.localProj m u),
      S.localSBilin_sub_left, S.localSBilin_comm m (S.localProj m u) (u - S.localProj m u),
      S.localSBilin_sub_left, S.localSBilin_comm m (S.localProj m u) u]
    ring
  linarith only [hnonneg, hexp, horth_proj]

private theorem localSBilin_localProj_le_self (i : Fin G.numCoarse) (k : ℕ) (w χ_w : H10 P.Omega)
    (hχ : χ_w = G.cutoffMul i (k + 1) k (Nat.lt_succ_self k) w) (m : Fin G.numCoarse) :
    S.localSBilin m (S.localProj m (TauCeti.W1p.value (χ_w : TauCeti.W1p volume P.Omega 2)))
        (S.localProj m (TauCeti.W1p.value (χ_w : TauCeti.W1p volume P.Omega 2))) ≤
      S.localSBilin m (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))
        (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2)) := by
  have h1 :=
    localSBilin_localProj_le_self_conv S m (TauCeti.W1p.value (χ_w : TauCeti.W1p volume P.Omega 2))
  have hχ_le_w : S.localSBilin m (TauCeti.W1p.value (χ_w : TauCeti.W1p volume P.Omega 2))
      (TauCeti.W1p.value (χ_w : TauCeti.W1p volume P.Omega 2)) ≤
      S.localSBilin m (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))
        (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2)) := by
    rw [S.localSBilin_def, S.localSBilin_def]
    refine integral_mono_ae (LocalSpectralSystem.integrable_localSBilin (P := P) (G := G) m _ _)
      (LocalSpectralSystem.integrable_localSBilin (P := P) (G := G) m _ _) ?_
    have hval := ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
      (G.value_cutoffMul_ae i (k + 1) k (Nat.lt_succ_self k) w)
    rw [← hχ] at hval
    filter_upwards [ae_restrict_mem (G.cell m).isOpen.measurableSet, hval] with x hxm hcut
    have hk := P.hkappa_bounds x (G.hcell_le m hxm)
    have hk_nonneg : 0 ≤ P.kappa x := le_trans P.kappa0_pos.le hk.1
    have hH_nonneg : 0 ≤ G.meshSize ^ (-2 : ℝ) := Real.rpow_nonneg G.hmeshSize.le _
    have hcb := G.hcutoff_bounds i (k + 1) k (Nat.lt_succ_self k) x
    have hsq_le : G.cutoff i (k + 1) k (Nat.lt_succ_self k) x ^ 2 ≤ 1 := by
      nlinarith [hcb.1, hcb.2]
    rw [hcut]
    calc
      G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
          (G.cutoff i (k + 1) k (Nat.lt_succ_self k) x *
            TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x) *
          (G.cutoff i (k + 1) k (Nat.lt_succ_self k) x *
            TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x) =
          (G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
            TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x ^ 2) *
            G.cutoff i (k + 1) k (Nat.lt_succ_self k) x ^ 2 := by ring
      _ ≤ (G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
            TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
            TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x *
            TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x := by ring
  exact h1.trans hχ_le_w

private theorem lp_finset_sum_ae_conv {ι : Type*} (s : Finset ι)
    (f : ι → Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    ∀ᵐ x ∂volume.restrict (P.Omega : Set Domain2D),
      ((∑ r ∈ s, f r : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) : Domain2D → ℝ) x =
        ∑ r ∈ s, (f r : Domain2D → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D))] with x hx
    rw [Finset.sum_empty, hx, Pi.zero_apply, Finset.sum_empty]
  | @insert a t ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ r ∈ t, f r), ih] with x hadd hih
    rw [Finset.sum_insert ha, hadd, Pi.add_apply, hih, Finset.sum_insert ha]

private theorem localProj_value_ae_eq_zero_outside_cell_conv
    (r : Fin G.numCoarse) (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    ∀ᵐ x ∂volume.restrict P.Omega,
      x ∉ (G.cell r : Set Domain2D) → (S.localProj r u : Domain2D → ℝ) x = 0 := by
  rw [S.localProj_def]
  have hsum_ae := lp_finset_sum_ae_conv (P := P) (Finset.univ : Finset (Fin (S.numModes r)))
    (fun s ↦ (S.localSBilin r u (S.eigenfunL2 r s) /
      S.localSBilin r (S.eigenfunL2 r s) (S.eigenfunL2 r s)) • S.eigenfunL2 r s)
  have hall_s : ∀ᵐ x ∂volume.restrict P.Omega,
      ∀ s ∈ (Finset.univ : Finset (Fin (S.numModes r))),
        x ∉ (G.cell r : Set Domain2D) →
          (((S.localSBilin r u (S.eigenfunL2 r s) /
            S.localSBilin r (S.eigenfunL2 r s) (S.eigenfunL2 r s)) • S.eigenfunL2 r s :
            Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) : Domain2D → ℝ) x = 0 := by
    rw [Filter.eventually_all_finset]
    intro s _
    filter_upwards [Lp.coeFn_smul
        (S.localSBilin r u (S.eigenfunL2 r s) /
          S.localSBilin r (S.eigenfunL2 r s) (S.eigenfunL2 r s))
        (S.eigenfunL2 r s),
      S.eigenfunL2_ae_eq_zero_of_notMem r s] with x hsmul hsupp hxnot
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hsupp hxnot, mul_zero]
  filter_upwards [hsum_ae, hall_s] with x hxs halls hxnot
  rw [hxs]
  exact Finset.sum_eq_zero fun s hs ↦ halls s hs hxnot

private theorem localSBilin_globalProj_eq_localProj_conv
    (m : Fin G.numCoarse) (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSBilin m (S.globalProj u) (S.globalProj u) =
      S.localSBilin m (S.localProj m u) (S.localProj m u) := by
  have hproj_m : ∀ᵐ x ∂volume.restrict (G.cell m),
      (S.globalProj u : Domain2D → ℝ) x = (S.localProj m u : Domain2D → ℝ) x := by
    rw [S.globalProj_def]
    have hsum_ae := ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
      (lp_finset_sum_ae_conv (P := P) (Finset.univ : Finset (Fin G.numCoarse))
        fun r ↦ S.localProj r u)
    have hoth : ∀ᵐ x ∂volume.restrict (G.cell m),
        ∀ r ∈ (Finset.univ : Finset (Fin G.numCoarse)), r ≠ m →
          (S.localProj r u : Domain2D → ℝ) x = 0 := by
      rw [Filter.eventually_all_finset]
      intro r _
      refine Filter.eventually_imp_distrib_left.mpr fun hrm ↦ ?_
      filter_upwards [ae_restrict_mem (G.cell m).isOpen.measurableSet,
        ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
          (localProj_value_ae_eq_zero_outside_cell_conv S r u)] with x hxm hx0
      exact hx0 (Set.disjoint_left.mp (G.hcell_disjoint hrm.symm) hxm)
    filter_upwards [hsum_ae, hoth] with x hxs hxo
    rw [hxs, Finset.sum_eq_single m]
    · intro r hr hrm; exact hxo r hr hrm
    · intro hm; exact absurd (Finset.mem_univ m) hm
  rw [S.localSBilin_def, S.localSBilin_def]
  refine integral_congr_ae ?_
  filter_upwards [hproj_m] with x hx
  rw [hx]

private theorem localSBilin_neg_neg_conv (m : Fin G.numCoarse)
    (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSBilin m (-u) (-u) = S.localSBilin m u u := by
  rw [S.localSBilin_def, S.localSBilin_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
    (Lp.coeFn_neg u)] with x hx
  rw [hx, Pi.neg_apply]
  ring

private theorem res_cell_localSBilin (i : Fin G.numCoarse) (k : ℕ)
    {w : H10 P.Omega} (hw : w ∈ S.auxKernel) (χ_w res_w : H10 P.Omega)
    (hχ : χ_w = G.cutoffMul i (k + 1) k (Nat.lt_succ_self k) w)
    (hres : res_w = w - χ_w) (m : Fin G.numCoarse) :
    S.localSBilin m (S.globalProj (TauCeti.W1p.value (res_w : TauCeti.W1p volume P.Omega 2)))
        (S.globalProj (TauCeti.W1p.value (res_w : TauCeti.W1p volume P.Omega 2))) =
      if m ∈ G.oversampleCells i (k + 1) then
        S.localSBilin m (S.localProj m (TauCeti.W1p.value (χ_w : TauCeti.W1p volume P.Omega 2)))
          (S.localProj m (TauCeti.W1p.value (χ_w : TauCeti.W1p volume P.Omega 2)))
      else 0 := by
  rw [localSBilin_globalProj_eq_localProj_conv, hres, res_localProj_eq S hw m]
  by_cases hm : m ∈ G.oversampleCells i (k + 1)
  · simp only [hm, ↓reduceIte, localSBilin_neg_neg_conv]
  · simp only [hm, ↓reduceIte]
    have hz0 : S.localProj m (TauCeti.W1p.value (χ_w : TauCeti.W1p volume P.Omega 2)) = 0 := by
      rw [hχ]; exact S.localProj_cutoffMul_eq_zero_of_notMem_outer (Nat.lt_succ_self k) w hm
    rw [hz0, neg_zero, localSBilin_zero_right_conv]

private lemma sum_ite_mem_eq_sum {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (f : α → ℝ) :
    (∑ m : α, if m ∈ s then f m else 0) = ∑ m ∈ s, f m := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

private theorem res_sNorm_sq_le (i : Fin G.numCoarse) (k : ℕ)
    {w : H10 P.Omega} (hw : w ∈ S.auxKernel) (χ_w res_w : H10 P.Omega)
    (hχ : χ_w = G.cutoffMul i (k + 1) k (Nat.lt_succ_self k) w)
    (hres : res_w = w - χ_w) :
    S.sNorm (S.globalProj (TauCeti.W1p.value (res_w : TauCeti.W1p volume P.Omega 2))) ^ 2 ≤
      S.spectralGap⁻¹ *
        ∑ m ∈ G.oversampleCells i (k + 1),
          S.localABilin m (w : TauCeti.W1p volume P.Omega 2)
            (w : TauCeti.W1p volume P.Omega 2) := by
  let supp := G.oversampleCells i (k + 1)
  rw [S.sNorm_sq, S.globalSBilin_def]
  have hsum_eq :
      (∑ m : Fin G.numCoarse,
        S.localSBilin m (S.globalProj (TauCeti.W1p.value (res_w : TauCeti.W1p volume P.Omega 2)))
          (S.globalProj (TauCeti.W1p.value (res_w : TauCeti.W1p volume P.Omega 2)))) =
      ∑ m ∈ supp,
        S.localSBilin m (S.localProj m (TauCeti.W1p.value (χ_w : TauCeti.W1p volume P.Omega 2)))
          (S.localProj m (TauCeti.W1p.value (χ_w : TauCeti.W1p volume P.Omega 2))) := by
    have h1 : (∑ m : Fin G.numCoarse,
        S.localSBilin m (S.globalProj (TauCeti.W1p.value (res_w : TauCeti.W1p volume P.Omega 2)))
          (S.globalProj (TauCeti.W1p.value (res_w : TauCeti.W1p volume P.Omega 2)))) =
        ∑ m : Fin G.numCoarse,
          if m ∈ supp then
            S.localSBilin m
              (S.localProj m (TauCeti.W1p.value (χ_w : TauCeti.W1p volume P.Omega 2)))
              (S.localProj m (TauCeti.W1p.value (χ_w : TauCeti.W1p volume P.Omega 2)))
          else 0 :=
      Finset.sum_congr rfl fun m _ ↦ res_cell_localSBilin S i k hw χ_w res_w hχ hres m
    rw [h1, sum_ite_mem_eq_sum]
  rw [hsum_eq]
  have hspec := S.sum_cell_sNorm_sq_le_inv_spectralGap hw supp
  have hspec' : (∑ m ∈ supp, S.localSBilin m (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))
      (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))) ≤ S.spectralGap⁻¹ *
      ∑ m ∈ supp, S.localABilin m (w : TauCeti.W1p volume P.Omega 2)
        (w : TauCeti.W1p volume P.Omega 2) := by
    simpa only [S.localABilin_eq_localEnergyNorm_sq] using hspec
  exact (Finset.sum_le_sum fun m _ ↦
    localSBilin_localProj_le_self S i k w χ_w hχ m).trans hspec'

private lemma psi_test_alg {nt nχ nz D gInv suppE sres : ℝ}
    (hsq : nt ^ 2 ≤ 2 * nχ ^ 2 + 2 * nz ^ 2)
    (hχ : 2 * nχ ^ 2 ≤ D * (1 + gInv) * suppE)
    (hz : nz ^ 2 ≤ D * sres)
    (hsres : sres ≤ gInv * suppE)
    (hD : 0 ≤ D) (hE : 0 ≤ suppE) :
    nt ^ 2 ≤ 4 * D * (1 + gInv) * suppE := by
  have hz1 : 2 * nz ^ 2 ≤ 2 * (D * (gInv * suppE)) :=
    mul_le_mul_of_nonneg_left (hz.trans (mul_le_mul_of_nonneg_left hsres hD)) zero_le_two
  have hDE : 0 ≤ D * suppE := mul_nonneg hD hE
  nlinarith only [hsq, hχ, hz1, hDE]

private theorem lemma_psi_local_test_exists (i : Fin G.numCoarse) (k : ℕ)
    {w : H10 P.Omega} (hw : w ∈ S.auxKernel) :
    ∃ test_i : H10 P.Omega,
      (∀ m ∈ G.oversampleCells i k, ∀ᵐ x ∂volume.restrict (G.cell m),
        TauCeti.W1p.value ((w - test_i : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) x = 0) ∧
      w - test_i ∈ S.auxKernel ∧
      P.energyNorm test_i ^ 2 ≤
        4 * S.rightInverseConst * (1 + S.spectralGap⁻¹) *
          ∑ m ∈ G.oversampleCells i (k + 1),
            S.localABilin m (w : TauCeti.W1p volume P.Omega 2)
              (w : TauCeti.W1p volume P.Omega 2) := by
  let χ_w : H10 P.Omega := G.cutoffMul i (k + 1) k (Nat.lt_succ_self k) w
  let res_w : H10 P.Omega := w - χ_w
  choose z_i hz_proj hz_energy hz_zero using
    S.exists_rightInverse_globalProj (TauCeti.W1p.value (res_w : TauCeti.W1p volume P.Omega 2))
  have hmem := test_sub_mem_oversample_auxKernel S i k w χ_w z_i rfl hz_proj hz_zero
  refine ⟨χ_w + z_i, hmem.1, hmem.2, ?_⟩
  have htri : P.energyNorm (χ_w + z_i) ≤ P.energyNorm χ_w + P.energyNorm z_i :=
    P.energyNorm_add_le _ _
  have hsq : P.energyNorm (χ_w + z_i) ^ 2 ≤
      2 * P.energyNorm χ_w ^ 2 + 2 * P.energyNorm z_i ^ 2 := by
    have h2 : P.energyNorm (χ_w + z_i) ^ 2 ≤ (P.energyNorm χ_w + P.energyNorm z_i) ^ 2 :=
      pow_le_pow_left₀ (P.energyNorm_nonneg _) htri 2
    have h3 := sq_nonneg (P.energyNorm χ_w - P.energyNorm z_i)
    linarith only [h2, h3]
  exact psi_test_alg hsq (chi_energyNorm_sq_le S i k hw χ_w rfl) hz_energy
    (res_sNorm_sq_le S i k hw χ_w res_w rfl rfl) S.rightInverseConst_pos.le
    (Finset.sum_nonneg fun m _ ↦ S.localABilin_self_nonneg m w)

private lemma sum_oversampleCells_eq (k : ℕ) (f : Fin G.numCoarse → ℝ) :
    (∑ i : Fin G.numCoarse, ∑ m ∈ G.oversampleCells i (k + 1), f m) =
      ∑ m : Fin G.numCoarse,
        ((Finset.univ.filter fun i : Fin G.numCoarse ↦
            m ∈ G.oversampleCells i (k + 1)).card : ℝ) * f m := by
  have h1 : ∀ i : Fin G.numCoarse,
      (∑ m ∈ G.oversampleCells i (k + 1), f m) =
        ∑ m : Fin G.numCoarse, if m ∈ G.oversampleCells i (k + 1) then f m else 0 :=
    fun i ↦ by rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private theorem sum_oversampleCells_localABilin_le (k : ℕ) (w : H10 P.Omega) :
    (∑ i : Fin G.numCoarse, ∑ m ∈ G.oversampleCells i (k + 1),
      S.localABilin m (w : TauCeti.W1p volume P.Omega 2) (w : TauCeti.W1p volume P.Omega 2)) ≤
    G.overlapConst * ((k : ℝ) + 1) ^ 2 * P.energyNorm w ^ 2 := by
  rw [sum_oversampleCells_eq (G := G) k
    (fun m ↦ S.localABilin m (w : TauCeti.W1p volume P.Omega 2)
      (w : TauCeti.W1p volume P.Omega 2))]
  rw [P.energyNorm_sq, S.diffBilin_eq_sum_localABilin, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (G.hoverlap_card k m) (S.localABilin_self_nonneg m w)

private lemma psi_final_alg {nw se st C : ℝ}
    (hnw : 0 ≤ nw) (hC : 0 ≤ C) (hse : 0 ≤ se) (hst : 0 ≤ st)
    (hprod : nw ^ 2 ≤ Real.sqrt se * Real.sqrt st)
    (htest : st ≤ C * nw ^ 2) :
    nw ^ 2 ≤ C * se := by
  by_cases hw0 : nw = 0
  · rw [hw0, sq, zero_mul]; exact mul_nonneg hC hse
  · have hw_pos : 0 < nw := lt_of_le_of_ne hnw (Ne.symm hw0)
    have h4 : (nw ^ 2) ^ 2 ≤ se * (C * nw ^ 2) := by
      calc
        (nw ^ 2) ^ 2 ≤ (Real.sqrt se * Real.sqrt st) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hprod 2
        _ = se * st := by rw [mul_pow, Real.sq_sqrt hse, Real.sq_sqrt hst]
        _ ≤ se * (C * nw ^ 2) := mul_le_mul_of_nonneg_left htest hse
    have hw2_pos : 0 < nw ^ 2 := sq_pos_of_pos hw_pos
    refine le_of_mul_le_mul_right ?_ hw2_pos
    calc
      nw ^ 2 * nw ^ 2 = (nw ^ 2) ^ 2 := by ring
      _ ≤ se * (C * nw ^ 2) := h4
      _ = (C * se) * nw ^ 2 := by ring

/-- **Lemma 4.4**: overlap-controlled summation bound for multiscale
basis truncation errors `e_i = ∑_j c_{ij} (ψ_j^{(i)} - ψ_{j,ms}^{(i)})`. -/
theorem energyNorm_basisErrorSum_sq_le (k : ℕ)
    (c : (i : Fin G.numCoarse) → Fin (S.numModes i) → ℝ) :
    P.energyNorm (S.basisErrorSum k c) ^ 2 ≤
      4 * S.rightInverseConst * (1 + S.spectralGap⁻¹) * G.overlapConst * ((k : ℝ) + 1) ^ 2 *
        ∑ i : Fin G.numCoarse,
          P.energyNorm
            (∑ j : Fin (S.numModes i),
              c i j • (S.globalMultiscaleBasis i j - S.localMultiscaleBasis i j k)) ^ 2 := by
  let e (i : Fin G.numCoarse) : H10 P.Omega :=
    ∑ j : Fin (S.numModes i),
      c i j • (S.globalMultiscaleBasis i j - S.localMultiscaleBasis i j k)
  let w : H10 P.Omega := S.basisErrorSum k c
  have hw_eq : w = ∑ i : Fin G.numCoarse, e i := rfl
  have hw_ker : w ∈ S.auxKernel := by
    rw [hw_eq]
    exact Submodule.sum_mem _ fun i _ ↦ localBlockError_mem_auxKernel S k c i
  obtain ⟨test, htest⟩ :=
    Classical.axiomOfChoice (fun i ↦ lemma_psi_local_test_exists S i k hw_ker)
  have hv_inner := fun i ↦ (htest i).1
  have hv_ker := fun i ↦ (htest i).2.1
  have htest_energy := fun i ↦ (htest i).2.2
  have hdiff_id : P.energyNorm w ^ 2 = ∑ i : Fin G.numCoarse, P.diffBilin (e i) (test i) := by
    rw [P.energyNorm_sq]
    have hrew : P.diffBilin w w = P.diffBilin (∑ i : Fin G.numCoarse, e i) w :=
      congrArg (fun x ↦ P.diffBilin x w) hw_eq
    rw [hrew, diffBilin_finsetSum_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have horth : P.diffBilin (e i) (w - test i) = 0 :=
      diffBilin_localBlockError_eq_zero S k c i (hv_inner i) (hv_ker i)
    have hsub : P.diffBilin (e i) (w - test i) =
        P.diffBilin (e i) w - P.diffBilin (e i) (test i) :=
      P.diffBilin_sub_right (e i) w (test i)
    linarith only [horth, hsub]
  have hsum_le : P.energyNorm w ^ 2 ≤
      Real.sqrt (∑ i : Fin G.numCoarse, P.energyNorm (e i) ^ 2) *
      Real.sqrt (∑ i : Fin G.numCoarse, P.energyNorm (test i) ^ 2) := by
    have h1 : P.energyNorm w ^ 2 ≤
        ∑ i : Fin G.numCoarse, P.energyNorm (e i) * P.energyNorm (test i) := by
      rw [hdiff_id]
      exact Finset.sum_le_sum fun i _ ↦
        (le_abs_self _).trans (P.abs_diffBilin_le_energyNorm (e i) (test i))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin G.numCoarse))
      (fun i ↦ P.energyNorm (e i)) (fun i ↦ P.energyNorm (test i))
    have hsq : (∑ i : Fin G.numCoarse, P.energyNorm (e i) * P.energyNorm (test i)) ^ 2 ≤
        (Real.sqrt (∑ i : Fin G.numCoarse, P.energyNorm (e i) ^ 2) *
          Real.sqrt (∑ i : Fin G.numCoarse, P.energyNorm (test i) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact hcs
    have hprod_le : (∑ i : Fin G.numCoarse, P.energyNorm (e i) * P.energyNorm (test i)) ≤
        Real.sqrt (∑ i : Fin G.numCoarse, P.energyNorm (e i) ^ 2) *
          Real.sqrt (∑ i : Fin G.numCoarse, P.energyNorm (test i) ^ 2) := by
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (P.energyNorm_nonneg _) (P.energyNorm_nonneg _)),
        ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      exact Real.sqrt_le_sqrt hsq
    exact h1.trans hprod_le
  have hover_sum := sum_oversampleCells_localABilin_le S k w
  let C_ψ : ℝ :=
    4 * S.rightInverseConst * (1 + S.spectralGap⁻¹) * G.overlapConst * ((k : ℝ) + 1) ^ 2
  have hC_nonneg : 0 ≤ C_ψ := by
    dsimp only [C_ψ]
    have := S.rightInverseConst_pos.le
    have : 0 ≤ S.spectralGap⁻¹ := inv_nonneg.mpr S.hspectralGap_pos.le
    have := G.hoverlap_pos.le
    positivity
  have htest_sum : (∑ i : Fin G.numCoarse, P.energyNorm (test i) ^ 2) ≤
      C_ψ * P.energyNorm w ^ 2 := by
    have hpre_nonneg : 0 ≤ 4 * S.rightInverseConst * (1 + S.spectralGap⁻¹) := by
      have := S.rightInverseConst_pos.le
      have : 0 ≤ S.spectralGap⁻¹ := inv_nonneg.mpr S.hspectralGap_pos.le
      positivity
    calc
      (∑ i : Fin G.numCoarse, P.energyNorm (test i) ^ 2) ≤
          ∑ i : Fin G.numCoarse,
            (4 * S.rightInverseConst * (1 + S.spectralGap⁻¹) *
              ∑ m ∈ G.oversampleCells i (k + 1),
                S.localABilin m (w : TauCeti.W1p volume P.Omega 2)
                  (w : TauCeti.W1p volume P.Omega 2)) :=
        Finset.sum_le_sum fun i _ ↦ htest_energy i
      _ = 4 * S.rightInverseConst * (1 + S.spectralGap⁻¹) *
            ∑ i : Fin G.numCoarse, ∑ m ∈ G.oversampleCells i (k + 1),
              S.localABilin m (w : TauCeti.W1p volume P.Omega 2)
                (w : TauCeti.W1p volume P.Omega 2) := by
          rw [← Finset.mul_sum]
      _ ≤ 4 * S.rightInverseConst * (1 + S.spectralGap⁻¹) *
            (G.overlapConst * ((k : ℝ) + 1) ^ 2 * P.energyNorm w ^ 2) :=
          mul_le_mul_of_nonneg_left hover_sum hpre_nonneg
      _ = C_ψ * P.energyNorm w ^ 2 := by dsimp only [C_ψ]; ring
  exact psi_final_alg (P.energyNorm_nonneg w) hC_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_le htest_sum

end LocalSpectralSystem

end Papers.arxiv_2203_16035
