module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Samuel, "Born-Oppenheimer and the
   Geometry of Ray Space", arXiv:2208.03001 (v1), https://arxiv.org/abs/2208.03001v1, DOI:
   https://doi.org/10.1088/1751-8121/aca63b. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03001.Defs
import Papers.arxiv_2208_03001.CubeTrap
import Papers.arxiv_2208_03001.CubeTrapHoloJets
import Papers.arxiv_2208_03001.CubeTrapMin
import Papers.arxiv_2208_03001.GeomElectricField
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# 12-Wire Cube Trap: Spherical Topology of Local Equipotentials (Section 7)

Formalization of the spherical-topology equipotential claim (`mainclean.tex:558-560`) for the
12-wire geometric atom cube trap of Joseph Samuel,
*Born-Oppenheimer and the Geometry of Ray Space: an application to cold atoms*
(`arXiv:2208.03001v1`):

Around the strict 3D local minimum `p₀ = (-1 / 4, 0, 0)` established in
`Papers.arxiv_2208_03001.cubeTrap_strictLocalMin`, the effective potential
`V(x) = V_dyn(x) + V_geom(x)` is `C²` smooth with vanishing gradient and strictly positive
definite Hessian (`B₂ u u ≥ 1` on `S²`). Consequently, every sufficiently small local equipotential
level set `{x ∈ Metric.closedBall p₀ r | V x = V p₀ + ε}` lies strictly inside `Metric.ball p₀ r`
and is explicitly homeomorphic (`≃ₜ`) to the unit 2-sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`.

## Main declarations

* `Papers.arxiv_2208_03001.cubeTrap_equipotentials_homeomorph_sphere`: explicit topological
  homeomorphism `≃ₜ S²` for every sufficiently small equipotential level set around `p₀`.

## Source correspondence

Corresponds to Section 7 (`mainclean.tex:558-560`) of `arXiv:2208.03001v1`.
-/

public section

namespace Papers.arxiv_2208_03001

open Complex InnerProductSpace Asymptotics Filter
open scoped Topology

section CubeTrapEquipotentials

private lemma fourWireTransverse_contDiffAt_cube {p : EuclideanSpace ℝ (Fin 2)}
    (hp0 : |p 0| < 1) (hp1 : |p 1| < 1) :
    ContDiffAt ℝ (3 : ℕ)
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ fourWireTransverse 1 1 (q 0) (q 1)) p := by
  have hden : (e2ToComplex p) ^ 4 + 4 * (1 : ℂ) ^ 4 ≠ 0 := by
    rw [e2ToComplex_apply]
    exact fourWire_square_den_ne_zero (by simpa using hp0) (by simpa using hp1)
  have hcont : Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦
      (e2ToComplex q) ^ 4 + 4 * (1 : ℂ) ^ 4 :=
    ((e2ToComplex.continuous.pow 4).add continuous_const)
  have heq : (fun q : EuclideanSpace ℝ (Fin 2) ↦ fourWireTransverse 1 1 (q 0) (q 1)) =ᶠ[𝓝 p]
      fun q ↦ (Complex.reCLM (fourWireHolo 1 1 (e2ToComplex q))) •
          EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (-(Complex.imCLM (fourWireHolo 1 1 (e2ToComplex q)))) •
          EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    filter_upwards [hcont.continuousAt.eventually_ne hden] with q hq
    rw [e2ToComplex_apply] at hq
    have hcomp := fourWireTransverse_complex_eq 1 1 hq
    rw [← e2ToComplex_apply q] at hcomp
    ext k; fin_cases k
    · have hre := congrArg Complex.re hcomp
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_self, sub_zero] at hre
      simp [hre, EuclideanSpace.basisFun_apply]
    · have him := congrArg Complex.im hcomp
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, one_mul, zero_mul, zero_add, zero_sub] at him
      simp [EuclideanSpace.basisFun_apply]
      rw [e2ToComplex_apply] at him; linarith
  have hholo : ContDiffAt ℝ (3 : ℕ)
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ fourWireHolo 1 1 (e2ToComplex q)) p :=
    ((analyticAt_fourWireHolo 1 1 hden).contDiffAt (n := (3 : ℕ))).restrict_scalars ℝ |>.comp p
      e2ToComplex.contDiff.contDiffAt
  have hre : ContDiffAt ℝ (3 : ℕ)
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ Complex.reCLM (fourWireHolo 1 1 (e2ToComplex q))) p :=
    Complex.reCLM.contDiff.contDiffAt.comp p hholo
  have him : ContDiffAt ℝ (3 : ℕ)
      (fun q : EuclideanSpace ℝ (Fin 2) ↦
        -(Complex.imCLM (fourWireHolo 1 1 (e2ToComplex q)))) p :=
    (Complex.imCLM.contDiff.contDiffAt.comp p hholo).neg
  exact ((hre.smul contDiffAt_const).add (him.smul contDiffAt_const)).congr_of_eventuallyEq heq

private lemma cubeTrapField_contDiffAt_cube (B₀ : EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ k : Fin 3, |x k| < 1) :
    ContDiffAt ℝ (3 : ℕ) (cubeTrapField 1 1 B₀) x := by
  have heq : cubeTrapField 1 1 B₀ = fun y ↦ B₀ + (fourWireLift3 1 1 y +
      cycleCoordsLIE.symm (fourWireLift3 1 1 (cycleCoordsLIE y)) +
      cycleCoordsLIE (fourWireLift3 1 1 (cycleCoordsLIE.symm y))) := by
    ext y k; rw [cubeTrapField_eq_decomp]
  have hfw : ∀ y : EuclideanSpace ℝ (Fin 3), (∀ k : Fin 3, |y k| < 1) →
      ContDiffAt ℝ (3 : ℕ) (fourWireLift3 1 1) y := by
    intro y hy
    have h1 : ContDiffAt ℝ (3 : ℕ)
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ fourWireTransverse 1 1 (q 0) (q 1))
        (proj01CLM y) :=
      fourWireTransverse_contDiffAt_cube (by simpa using hy 0) (by simpa using hy 1)
    have hfn : fourWireLift3 1 1 = lift2To3CLM ∘
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ fourWireTransverse 1 1 (q 0) (q 1)) ∘
        proj01CLM := funext (fourWireLift3_def 1 1)
    rw [hfn]
    exact lift2To3CLM.contDiff.contDiffAt.comp y (h1.comp y proj01CLM.contDiff.contDiffAt)
  have hcyc : ∀ k : Fin 3, |(cycleCoordsLIE x) k| < 1 := fun k ↦ by
    fin_cases k
    · simpa [cycleCoordsLIE_apply] using hx 1
    · simpa [cycleCoordsLIE_apply] using hx 2
    · simpa [cycleCoordsLIE_apply] using hx 0
  have hcycs : ∀ k : Fin 3, |(cycleCoordsLIE.symm x) k| < 1 := fun k ↦ by
    fin_cases k
    · simpa [cycleCoordsLIE_symm_apply] using hx 2
    · simpa [cycleCoordsLIE_symm_apply] using hx 0
    · simpa [cycleCoordsLIE_symm_apply] using hx 1
  rw [heq]
  exact contDiffAt_const.add (((hfw x hx).add
    (cycleCoordsLIE.symm.toContinuousLinearMap.contDiff.contDiffAt.comp x
      ((hfw _ hcyc).comp x cycleCoordsLIE.toContinuousLinearMap.contDiff.contDiffAt))).add
    (cycleCoordsLIE.toContinuousLinearMap.contDiff.contDiffAt.comp x
      ((hfw _ hcycs).comp x cycleCoordsLIE.symm.toContinuousLinearMap.contDiff.contDiffAt)))

private lemma cubeTrapV_contDiffAt_cube (μ : ℝ) (B₀ : EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ k : Fin 3, |x k| < 1)
    (hBx : cubeTrapField 1 1 B₀ x ≠ 0) :
    ContDiffAt ℝ (2 : ℕ)
      (fun y ↦ dynPotential μ (cubeTrapField 1 1 B₀) y +
        geomScalarPotentialBloch 1 (cubeTrapField 1 1 B₀) y) x := by
  let B := cubeTrapField 1 1 B₀
  have hB_cd : ContDiffAt ℝ (3 : ℕ) B x := cubeTrapField_contDiffAt_cube B₀ hx
  have hdyn : ContDiffAt ℝ (2 : ℕ) (dynPotential μ B) x := by
    have heq : dynPotential μ B = fun y ↦ -μ * ‖B y‖ := by ext y; rw [dynPotential_def]
    rw [heq]
    exact contDiffAt_const.mul ((hB_cd.of_le (by norm_num)).norm ℝ hBx)
  have hcube_open : IsOpen {y : EuclideanSpace ℝ (Fin 3) | ∀ k : Fin 3, |y k| < 1} := by
    have : {y : EuclideanSpace ℝ (Fin 3) | ∀ k : Fin 3, |y k| < 1} =
        ⋂ k : Fin 3, {y : EuclideanSpace ℝ (Fin 3) | |y k| < 1} := by
      ext y; simp
    rw [this]
    refine isOpen_iInter_of_finite fun k ↦ ?_
    exact isOpen_lt
      (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) k).continuous) continuous_const
  have hB_nz_nhds : ∀ᶠ y in 𝓝 x, B y ≠ 0 := (hB_cd.continuousAt).eventually_ne hBx
  have hvg_eq : geomScalarPotentialBloch 1 B =ᶠ[𝓝 x]
      fun y ↦ (1 / 4 : ℝ) *
        (∑ i : Fin 3, (‖partialDeriv i B y‖ ^ 2 * ‖B y‖ ^ 2 -
          ⟪B y, partialDeriv i B y⟫_ℝ ^ 2)) / (‖B y‖ ^ 4) := by
    filter_upwards [hcube_open.mem_nhds hx, hB_nz_nhds] with y hy hBy
    have hdiff := (cubeTrapField_partialDerivs 1 1 B₀ (fun k ↦ by simpa using hy k)).1
    change DifferentiableAt ℝ B y at hdiff
    rw [geomScalarPotentialBloch_def]
    simp_rw [norm_sq_partialDeriv_unitVec hdiff hBy]
    rw [← Finset.sum_div]
    ring
  have hfd_cd : ContDiffAt ℝ (2 : ℕ) (fderiv ℝ B) x :=
    (hB_cd.fderiv_right (m := (2 : ℕ)) (by norm_num))
  have hpd_cd (i : Fin 3) : ContDiffAt ℝ (2 : ℕ) (partialDeriv i B) x := by
    have heq : partialDeriv i B = fun y ↦
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace.basisFun (Fin 3) ℝ i)) (fderiv ℝ B y) := by
      ext y; rw [partialDeriv_def]; rfl
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.basisFun (Fin 3) ℝ i)).contDiff.contDiffAt.comp x hfd_cd
  have hB_cd2 : ContDiffAt ℝ (2 : ℕ) B x := hB_cd.of_le (by norm_num)
  have hnum_cd : ContDiffAt ℝ (2 : ℕ)
      (fun y ↦ (1 / 4 : ℝ) * ∑ i : Fin 3,
        (‖partialDeriv i B y‖ ^ 2 * ‖B y‖ ^ 2 -
          ⟪B y, partialDeriv i B y⟫_ℝ ^ 2)) x := by
    refine contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦ ?_)
    exact (((hpd_cd i).norm_sq ℝ).mul (hB_cd2.norm_sq ℝ)).sub
      ((hB_cd2.inner ℝ (hpd_cd i)).pow 2)
  have hden_cd : ContDiffAt ℝ (2 : ℕ) (fun y ↦ ‖B y‖ ^ 4) x := by
    have heq : (fun y ↦ ‖B y‖ ^ 4) = fun y ↦ (‖B y‖ ^ 2) ^ 2 := by ext y; ring
    rw [heq]; exact ((hB_cd2.norm_sq ℝ).pow 2)
  have hden_ne : ‖B x‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr hBx)
  have hvg : ContDiffAt ℝ (2 : ℕ) (geomScalarPotentialBloch 1 B) x :=
    (hnum_cd.div hden_cd hden_ne).congr_of_eventuallyEq hvg_eq
  exact hdyn.add hvg

/-- **Section 7 12-Wire Cube Trap Spherical-Topology Equipotentials (`mainclean.tex:558-560`)**:
Around the strict local minimum `p₀ = (-1 / 4, 0, 0)` of `V(x) = V_dyn(x) + V_geom(x)`, there
exists a radius `r > 0` inside the open cube `(-1, 1)³` on which `B` is nonvanishing and `V` is
smooth, such that for every energy level `0 < ε < (1 / 2) r²`, the local equipotential level set
`{x ∈ Metric.closedBall p₀ r | V x = V p₀ + ε}` coincides with
`{x ∈ Metric.ball p₀ r | V x = V p₀ + ε}` and is homeomorphic (`≃ₜ`) to the unit 2-sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem cubeTrap_equipotentials_homeomorph_sphere :
    (let B₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 3967 / 8200]
    let μ : ℝ := 39773910638845119107743744 / 4996602104840552444443775
    let p₀ : EuclideanSpace ℝ (Fin 3) := !₂[-(1 / 4 : ℝ), 0, 0]
    let B := cubeTrapField 1 1 B₀
    let V : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x ↦ dynPotential μ B x + geomScalarPotentialBloch 1 B x
    ∃ r : ℝ, 0 < r ∧
      (∀ x ∈ Metric.closedBall p₀ r, (∀ k : Fin 3, |x k| < 1) ∧ B x ≠ 0) ∧
      ∀ ε : ℝ, 0 < ε → ε < (1 / 2 : ℝ) * r ^ 2 →
        ({x : EuclideanSpace ℝ (Fin 3) | x ∈ Metric.ball p₀ r ∧ V x = V p₀ + ε} =
          {x : EuclideanSpace ℝ (Fin 3) | x ∈ Metric.closedBall p₀ r ∧ V x = V p₀ + ε}) ∧
        Nonempty ({x : EuclideanSpace ℝ (Fin 3) //
            x ∈ Metric.closedBall p₀ r ∧ V x = V p₀ + ε} ≃ₜ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  intro B₀ μ p₀ B V
  obtain ⟨_, hcube0, hB0_ne, hB_nhds, hV_quad, _, _⟩ := cubeTrap_strictLocalMin
  have hV_cd : ContDiffAt ℝ (2 : ℕ) V p₀ := cubeTrapV_contDiffAt_cube μ B₀ hcube0 hB0_ne
  rcases contDiffAt_succ_iff_hasFDerivAt.mp hV_cd with ⟨f', ⟨u, hu, hfu⟩, hf'⟩
  have hfd_eq : f' =ᶠ[𝓝 p₀] fderiv ℝ V :=
    Filter.eventually_of_mem hu fun y hy ↦ (hfu y hy).fderiv.symm
  let L₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fderiv ℝ V p₀
  let B₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fderiv ℝ (fderiv ℝ V) p₀
  have hB₂_der : HasFDerivAt (fderiv ℝ V) B₂ p₀ := by
    have hf'_der : HasFDerivAt f' (fderiv ℝ f' p₀) p₀ :=
      (hf'.differentiableAt (by simp)).hasFDerivAt
    have hcongr := hf'_der.congr_of_eventuallyEq hfd_eq.symm
    change HasFDerivAt (fderiv ℝ V) B₂ p₀
    rw [show B₂ = fderiv ℝ f' p₀ from hcongr.fderiv]
    exact hcongr
  have hB₂_symm : ∀ a b : EuclideanSpace ℝ (Fin 3), B₂ a b = B₂ b a := fun a b ↦
    hV_cd.isSymmSndFDerivAt (by simp) a b
  have hV_taylor : (fun d : EuclideanSpace ℝ (Fin 3) ↦
      V (p₀ + d) - V p₀ - L₁ d - (1 / 2 : ℝ) * B₂ d d) =o[𝓝 0] fun d ↦ ‖d‖ ^ 2 := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have ht_add' : Tendsto (fun d : EuclideanSpace ℝ (Fin 3) ↦ p₀ + d) (𝓝 0) (𝓝 p₀) := by
      simpa [add_zero] using (tendsto_const_nhds (x := p₀)).add
        (tendsto_id : Tendsto id (𝓝 (0 : EuclideanSpace ℝ (Fin 3))) (𝓝 0))
    have h_o : (fun d : EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ V (p₀ + d) - L₁ - B₂ d) =o[𝓝 0]
        fun d ↦ ‖d‖ := by
      have hf'd := hB₂_der.isLittleO.norm_right.comp_tendsto ht_add'
      simpa [Function.comp_def, L₁, B₂] using hf'd
    have h_diff_nhds : ∀ᶠ y in 𝓝 p₀, DifferentiableAt ℝ V y :=
      Filter.eventually_of_mem hu fun y hy ↦ (hfu y hy).differentiableAt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp
      ((h_o.bound hc).and (ht_add'.eventually h_diff_nhds))
    refine Metric.eventually_nhds_iff_ball.mpr ⟨δ, hδ_pos, fun d hd ↦ ?_⟩
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦
      V (p₀ + y) - V p₀ - L₁ y - (1 / 2 : ℝ) * B₂ y y
    have hseg : ∀ y ∈ segment ℝ (0 : EuclideanSpace ℝ (Fin 3)) d,
        y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ := by
      intro y hy
      rw [Metric.mem_ball, dist_zero_right] at hd ⊢
      rcases hy with ⟨a, b, ha, hb, hab, rfl⟩
      simp only [smul_zero, zero_add]
      calc ‖b • d‖ = |b| * ‖d‖ := norm_smul b d
        _ = b * ‖d‖ := by rw [abs_of_nonneg hb]
        _ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg d)
        _ < δ := by linarith
    have hφ_der : ∀ y ∈ segment ℝ (0 : EuclideanSpace ℝ (Fin 3)) d,
        HasFDerivAt φ (fderiv ℝ V (p₀ + y) - L₁ - B₂ y) y := by
      intro y hy
      have hVy : DifferentiableAt ℝ V (p₀ + y) := (hδ y (hseg y hy)).2
      have hV_comp : HasFDerivAt (fun z ↦ V (p₀ + z)) (fderiv ℝ V (p₀ + y)) y := by
        have htr : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ p₀ + z)
            (ContinuousLinearMap.id ℝ _) y :=
          (hasFDerivAt_id y).const_add p₀
        exact hVy.hasFDerivAt.comp y htr
      have hquad : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * B₂ z z) (B₂ y) y := by
        have hbil : HasFDerivAt (fun z ↦ B₂ z z) (B₂ y + B₂.flip y) y :=
          B₂.hasFDerivAt_of_bilinear (hasFDerivAt_id y) (hasFDerivAt_id y)
        have heq_clm : ((1 / 2 : ℝ) • (B₂ y + B₂.flip y)) = B₂ y := by
          ext v
          simp [ContinuousLinearMap.flip_apply, hB₂_symm y v]
          ring
        convert (hbil.const_mul (1 / 2 : ℝ)) using 1
        exact heq_clm.symm
      convert ((hV_comp.sub (hasFDerivAt_const _ y)).sub L₁.hasFDerivAt).sub hquad using 1
      ext v; simp
    have hmv :=
      (convex_segment (0 : EuclideanSpace ℝ (Fin 3)) d).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy ↦ (hφ_der y hy).differentiableAt)
      (fun y hy ↦ by
        rw [(hφ_der y hy).fderiv]
        have hb1 := (hδ y (hseg y hy)).1
        rw [Real.norm_of_nonneg (norm_nonneg y)] at hb1
        have hyn : ‖y‖ ≤ ‖d‖ := by
          rcases hy with ⟨a, b, ha, hb, hab, rfl⟩
          simp only [smul_zero, zero_add]
          calc ‖b • d‖ = b * ‖d‖ := by rw [norm_smul, Real.norm_of_nonneg hb]
            _ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg d)
            _ = ‖d‖ := one_mul _
        exact hb1.trans (mul_le_mul_of_nonneg_left hyn hc.le))
      (left_mem_segment ℝ 0 d) (right_mem_segment ℝ 0 d)
    have hφ0 : φ 0 = 0 := by simp [φ]
    rw [hφ0, sub_zero, sub_zero] at hmv
    simpa [φ, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), mul_assoc, sq] using hmv
  have ht_add : Tendsto (fun d : EuclideanSpace ℝ (Fin 3) ↦ p₀ + d) (𝓝 0) (𝓝 p₀) := by
    simpa [add_zero] using (tendsto_const_nhds (x := p₀)).add
      (tendsto_id : Tendsto id (𝓝 (0 : EuclideanSpace ℝ (Fin 3))) (𝓝 0))
  have hL₁_zero : L₁ = 0 := by
    have h_ray_ge : ∀ w : EuclideanSpace ℝ (Fin 3), 0 ≤ L₁ w := by
      intro w
      by_contra hlt
      push Not at hlt
      have hquad_d := ht_add.eventually (hV_quad.mono fun x hx ↦ hx.1)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp
        (hquad_d.and (hV_taylor.bound one_pos))
      let M : ℝ := ‖w‖ ^ 2 / 2 + |B₂ w w| / 2 + 1
      have hM_pos : 0 < M := by positivity
      let t : ℝ := min (δ / (2 * (‖w‖ + 1))) (-L₁ w / (2 * M))
      have ht_pos : 0 < t := lt_min (div_pos hδ_pos (by positivity))
        (div_pos (neg_pos.mpr hlt) (by positivity))
      have htw_ball : t • w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
        have ht1 : t ≤ δ / (2 * (‖w‖ + 1)) := min_le_left _ _
        calc t * ‖w‖ ≤ (δ / (2 * (‖w‖ + 1))) * ‖w‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg w)
          _ < δ := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith [norm_nonneg w]
      have h1 := (hδ (t • w) htw_ball).1
      have h2 := (hδ (t • w) htw_ball).2
      rw [show p₀ + t • w - !₂[-(1 / 4 : ℝ), 0, 0] = t • w by simp [p₀]] at h1
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at h1 h2
      rw [mul_pow, Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg ‖w‖)), one_mul] at h2
      have habs := (abs_le.mp (by simpa [Real.norm_eq_abs] using h2)).2
      have hineq : t * L₁ w ≥ -t ^ 2 * (‖w‖ ^ 2 / 2 + |B₂ w w| / 2) := by
        have hle_abs : B₂ w w ≤ |B₂ w w| := le_abs_self _
        nlinarith [sq_nonneg t]
      have hle_M : t * (‖w‖ ^ 2 / 2 + |B₂ w w| / 2) ≤ t * M :=
        mul_le_mul_of_nonneg_left (by dsimp only [M]; linarith) ht_pos.le
      have hcancel : -L₁ w ≤ t * M := by
        nlinarith [ht_pos]
      have ht2 : t ≤ -L₁ w / (2 * M) := min_le_right _ _
      have hcontr : -L₁ w ≤ -L₁ w / 2 := by
        calc -L₁ w ≤ t * M := hcancel
          _ ≤ (-L₁ w / (2 * M)) * M := mul_le_mul_of_nonneg_right ht2 hM_pos.le
          _ = -L₁ w / 2 := by field_simp [hM_pos.ne']
      linarith
    ext w
    simp only [zero_apply]
    exact le_antisymm
      (by have hneg := h_ray_ge (-w); rw [map_neg] at hneg; linarith)
      (h_ray_ge w)
  have hB₂_pos : ∀ w : EuclideanSpace ℝ (Fin 3), ‖w‖ = 1 → 1 ≤ B₂ w w := by
    intro w hw
    by_contra hlt
    push Not at hlt
    let c : ℝ := (1 - B₂ w w) / 4
    have hc : 0 < c := by dsimp only [c]; linarith
    have hquad_d := ht_add.eventually (hV_quad.mono fun x hx ↦ hx.1)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp
      (hquad_d.and (hV_taylor.bound hc))
    let t : ℝ := δ / 2
    have ht_pos : 0 < t := by positivity
    have htw_ball : t • w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le, hw, mul_one]
      dsimp only [t]; linarith
    have h1 := (hδ (t • w) htw_ball).1
    have h2 := (hδ (t • w) htw_ball).2
    rw [show p₀ + t • w - !₂[-(1 / 4 : ℝ), 0, 0] = t • w by simp [p₀]] at h1
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hw, mul_one] at h1 h2
    rw [Real.norm_of_nonneg (sq_nonneg t)] at h2
    have habs := (abs_le.mp (by simpa [Real.norm_eq_abs] using h2)).2
    rw [hL₁_zero] at habs
    simp only [zero_apply, mul_zero, sub_zero] at habs
    have hcombined : (1 / 2 : ℝ) * t ^ 2 ≤ (1 / 2 : ℝ) * (t ^ 2 * B₂ w w) + c * t ^ 2 := by
      linarith
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    have hdiv : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * B₂ w w + c := by nlinarith
    dsimp only [c] at hdiv; linarith
  have h_o_fderiv : (fun d : EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ V (p₀ + d) - B₂ d) =o[𝓝 0]
      fun d ↦ ‖d‖ := by
    have hf'd := hB₂_der.isLittleO.norm_right.comp_tendsto ht_add
    simpa [Function.comp_def, show fderiv ℝ V p₀ = L₁ from rfl, hL₁_zero] using hf'd
  have hcube_open : IsOpen {y : EuclideanSpace ℝ (Fin 3) | ∀ k : Fin 3, |y k| < 1} := by
    have : {y : EuclideanSpace ℝ (Fin 3) | ∀ k : Fin 3, |y k| < 1} =
        ⋂ k : Fin 3, {y : EuclideanSpace ℝ (Fin 3) | |y k| < 1} := by
      ext y; simp
    rw [this]
    refine isOpen_iInter_of_finite fun k ↦ ?_
    exact isOpen_lt
      (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) k).continuous) continuous_const
  have h_diff_nhds : ∀ᶠ x in 𝓝 p₀, DifferentiableAt ℝ V x :=
    Filter.eventually_of_mem hu fun y hy ↦ (hfu y hy).differentiableAt
  have h_all_nhds : ∀ᶠ d in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)),
      ((∀ k : Fin 3, |(p₀ + d) k| < 1) ∧ B (p₀ + d) ≠ 0) ∧
      ((1 / 2 : ℝ) * ‖d‖ ^ 2 ≤ V (p₀ + d) - V p₀ ∧
        V (p₀ + d) - V p₀ ≤ 10 * ‖d‖ ^ 2) ∧
      DifferentiableAt ℝ V (p₀ + d) ∧
      ‖fderiv ℝ V (p₀ + d) - B₂ d‖ ≤ (1 / 2 : ℝ) * ‖d‖ := by
    have hcube_ev : ∀ᶠ y in 𝓝 p₀, ∀ k : Fin 3, |y k| < 1 := hcube_open.mem_nhds hcube0
    have h1 := ht_add.eventually (hcube_ev.and hB_nhds)
    have h2 := ht_add.eventually hV_quad
    have h3 := ht_add.eventually h_diff_nhds
    have h4 := h_o_fderiv.bound (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [h1, h2, h3, h4] with d hd1 hd2 hd3 hd4
    refine ⟨hd1, ?_, hd3, ?_⟩
    · simpa [p₀, add_sub_cancel_left] using hd2
    · simpa [Real.norm_of_nonneg (norm_nonneg d)] using hd4
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff_ball.mp h_all_nhds
  let r : ℝ := ρ / 2
  have hr_pos : 0 < r := by positivity
  have hr_ball : ∀ d : EuclideanSpace ℝ (Fin 3), ‖d‖ ≤ r →
      d ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) ρ := fun d hd ↦ by
    rw [Metric.mem_ball, dist_zero_right]; dsimp only [r] at hd; linarith
  have h_closedBall : ∀ x ∈ Metric.closedBall p₀ r,
      ((∀ k : Fin 3, |x k| < 1) ∧ B x ≠ 0) ∧
      ((1 / 2 : ℝ) * ‖x - p₀‖ ^ 2 ≤ V x - V p₀ ∧
        V x - V p₀ ≤ 10 * ‖x - p₀‖ ^ 2) ∧
      DifferentiableAt ℝ V x ∧
      ‖fderiv ℝ V x - B₂ (x - p₀)‖ ≤ (1 / 2 : ℝ) * ‖x - p₀‖ := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have h := hρ (x - p₀) (hr_ball (x - p₀) hx)
    rwa [add_sub_cancel] at h
  refine ⟨r, hr_pos, fun x hx ↦ (h_closedBall x hx).1, fun ε hε_pos hε_lt ↦ ?_⟩
  have hset_eq :
      {x : EuclideanSpace ℝ (Fin 3) | x ∈ Metric.ball p₀ r ∧ V x = V p₀ + ε} =
      {x : EuclideanSpace ℝ (Fin 3) | x ∈ Metric.closedBall p₀ r ∧ V x = V p₀ + ε} := by
    ext x
    constructor
    · rintro ⟨hx, hVx⟩
      exact ⟨Metric.ball_subset_closedBall hx, hVx⟩
    · rintro ⟨hx, hVx⟩
      refine ⟨?_, hVx⟩
      have hquad := (h_closedBall x hx).2.1.1
      rw [hVx, add_sub_cancel_left] at hquad
      have hnsq : ‖x - p₀‖ ^ 2 < r ^ 2 := by nlinarith
      have hn : ‖x - p₀‖ < r := by nlinarith [norm_nonneg (x - p₀), hr_pos]
      rwa [Metric.mem_ball, dist_eq_norm]
  refine ⟨hset_eq, ?_⟩
  have h_ray_mono (w : EuclideanSpace ℝ (Fin 3)) (hw : ‖w‖ = 1) :
      StrictMonoOn (fun t : ℝ ↦ V (p₀ + t • w)) (Set.Icc 0 r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 r) ?_ ?_
    · refine ContinuousOn.comp (t := Metric.closedBall p₀ r)
        (f := fun t ↦ p₀ + t • w) (g := V) ?_ ?_ ?_
      · intro x hx
        exact (h_closedBall x hx).2.2.1.continuousAt.continuousWithinAt
      · exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      · intro t ht
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hw, mul_one,
          Real.norm_of_nonneg ht.1]
        exact ht.2
    · intro t ht
      rw [interior_Icc] at ht
      have hx_cb : p₀ + t • w ∈ Metric.closedBall p₀ r := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hw, mul_one,
          Real.norm_of_nonneg ht.1.le]
        exact ht.2.le
      have hVx := (h_closedBall (p₀ + t • w) hx_cb).2.2.1
      have h_line : HasDerivAt (fun s : ℝ ↦ p₀ + s • w) w t :=
        (((hasDerivAt_id t).smul_const w).const_add p₀).congr_deriv (one_smul ℝ w)
      have h_comp : HasDerivAt (fun s : ℝ ↦ V (p₀ + s • w))
          (fderiv ℝ V (p₀ + t • w) w) t := by
        simpa [Function.comp_def] using (hVx.hasFDerivAt.comp t h_line.hasFDerivAt).hasDerivAt
      rw [h_comp.deriv]
      have herr := (h_closedBall (p₀ + t • w) hx_cb).2.2.2
      rw [add_sub_cancel_left, norm_smul, hw, mul_one, Real.norm_of_nonneg ht.1.le] at herr
      have hle_op : |(fderiv ℝ V (p₀ + t • w) - B₂ (t • w)) w| ≤ (1 / 2 : ℝ) * t := by
        calc |(fderiv ℝ V (p₀ + t • w) - B₂ (t • w)) w|
            = ‖(fderiv ℝ V (p₀ + t • w) - B₂ (t • w)) w‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ V (p₀ + t • w) - B₂ (t • w)‖ * ‖w‖ :=
            ContinuousLinearMap.le_opNorm _ w
          _ ≤ ((1 / 2 : ℝ) * t) * 1 := by rw [hw]; exact mul_le_mul_of_nonneg_right herr zero_le_one
          _ = (1 / 2 : ℝ) * t := mul_one _
      have hB2_w := hB₂_pos w hw
      have hB2_t : B₂ (t • w) w = t * B₂ w w := by simp [map_smul, smul_eq_mul]
      have hsub_val : (fderiv ℝ V (p₀ + t • w) - B₂ (t • w)) w =
          fderiv ℝ V (p₀ + t • w) w - t * B₂ w w := by
        rw [sub_apply, hB2_t]
      have habs_low := (abs_le.mp hle_op).1
      rw [hsub_val] at habs_low
      nlinarith [ht.1]
  let LSet : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x : EuclideanSpace ℝ (Fin 3) | x ∈ Metric.closedBall p₀ r ∧ V x = V p₀ + ε}
  have hL_compact : IsCompact LSet := by
    have hV_cont : ContinuousOn V (Metric.closedBall p₀ r) := fun x hx ↦
      (h_closedBall x hx).2.2.1.continuousAt.continuousWithinAt
    have hL_closed : IsClosed LSet := by
      have : LSet = Metric.closedBall p₀ r ∩ V ⁻¹' {V p₀ + ε} := rfl
      rw [this]
      exact hV_cont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_singleton
    exact (isCompact_closedBall p₀ r).of_isClosed_subset hL_closed
      (fun _ hx ↦ hx.1)
  have : CompactSpace LSet := isCompact_iff_compactSpace.mp hL_compact
  let ψFun : LSet → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x ↦
    ⟨(‖x.1 - p₀‖⁻¹) • (x.1 - p₀), by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
      have hne : x.1 ≠ p₀ := by
        intro heq
        have hVx := x.2.2
        rw [heq] at hVx
        linarith
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))⟩
  have hψ_cont : Continuous ψFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.smul
      (Continuous.inv₀ (continuous_norm.comp (continuous_subtype_val.sub continuous_const)) ?_)
      (continuous_subtype_val.sub continuous_const)
    intro x
    have hne : x.1 ≠ p₀ := by
      intro heq
      have hVx := x.2.2
      rw [heq] at hVx
      linarith
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hψ_bij : Function.Bijective ψFun := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have h1 : ψFun x = ψFun y := hxy
      have hdir : (‖x.1 - p₀‖⁻¹) • (x.1 - p₀) = (‖y.1 - p₀‖⁻¹) • (y.1 - p₀) :=
        congrArg Subtype.val h1
      let w : EuclideanSpace ℝ (Fin 3) := (‖x.1 - p₀‖⁻¹) • (x.1 - p₀)
      have hw : ‖w‖ = 1 := by
        have h := (ψFun x).2
        rwa [Metric.mem_sphere, dist_zero_right] at h
      have hx_norm : x.1 = p₀ + ‖x.1 - p₀‖ • w := by
        have hne : ‖x.1 - p₀‖ ≠ 0 := by
          intro h0
          have hVx := x.2.2
          rw [sub_eq_zero.mp (norm_eq_zero.mp h0)] at hVx
          linarith
        simp only [w, smul_smul, mul_inv_cancel₀ hne, one_smul, add_sub_cancel]
      have hy_norm : y.1 = p₀ + ‖y.1 - p₀‖ • w := by
        have hne : ‖y.1 - p₀‖ ≠ 0 := by
          intro h0
          have hVy := y.2.2
          rw [sub_eq_zero.mp (norm_eq_zero.mp h0)] at hVy
          linarith
        dsimp only [w]
        rw [hdir]
        simp only [smul_smul, mul_inv_cancel₀ hne, one_smul, add_sub_cancel]
      have hx_mem : ‖x.1 - p₀‖ ∈ Set.Icc 0 r :=
        ⟨norm_nonneg _, by simpa [Metric.mem_closedBall, dist_eq_norm] using x.2.1⟩
      have hy_mem : ‖y.1 - p₀‖ ∈ Set.Icc 0 r :=
        ⟨norm_nonneg _, by simpa [Metric.mem_closedBall, dist_eq_norm] using y.2.1⟩
      have hVg : V (p₀ + ‖x.1 - p₀‖ • w) = V (p₀ + ‖y.1 - p₀‖ • w) := by
        rw [← hx_norm, ← hy_norm, x.2.2, y.2.2]
      have h_norm_eq : ‖x.1 - p₀‖ = ‖y.1 - p₀‖ :=
        (h_ray_mono w hw).injOn hx_mem hy_mem hVg
      ext1
      rw [hx_norm, hy_norm, h_norm_eq]
    · intro u
      have hu : ‖u.1‖ = 1 := by
        have h := u.2; rwa [Metric.mem_sphere, dist_zero_right] at h
      let g : ℝ → ℝ := fun t ↦ V (p₀ + t • u.1)
      have hg_cont : ContinuousOn g (Set.Icc 0 r) := by
        refine ContinuousOn.comp (t := Metric.closedBall p₀ r)
          (f := fun t ↦ p₀ + t • u.1) (g := V) ?_ ?_ ?_
        · intro x hx
          exact (h_closedBall x hx).2.2.1.continuousAt.continuousWithinAt
        · exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        · intro t ht
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
            Real.norm_of_nonneg ht.1]
          exact ht.2
      have hg0 : g 0 = V p₀ := by simp [g]
      have hgr : V p₀ + (1 / 2 : ℝ) * r ^ 2 ≤ g r := by
        have hx_cb : p₀ + r • u.1 ∈ Metric.closedBall p₀ r := by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
            Real.norm_of_nonneg hr_pos.le]
        have hq := (h_closedBall (p₀ + r • u.1) hx_cb).2.1.1
        rw [add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_of_nonneg hr_pos.le] at hq
        dsimp only [g]
        linarith
      have h_mem_Icc : V p₀ + ε ∈ Set.Icc (g 0) (g r) :=
        ⟨by linarith, by linarith⟩
      obtain ⟨t, ht_Icc, ht_eq⟩ := intermediate_value_Icc hr_pos.le hg_cont h_mem_Icc
      have ht_pos : 0 < t := by
        refine lt_of_le_of_ne ht_Icc.1 ?_
        intro h0
        rw [← h0, hg0] at ht_eq
        linarith
      have hx_cb : p₀ + t • u.1 ∈ Metric.closedBall p₀ r := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
          Real.norm_of_nonneg ht_Icc.1]
        exact ht_Icc.2
      refine ⟨⟨p₀ + t • u.1, hx_cb, ht_eq⟩, ?_⟩
      ext1
      dsimp only [ψFun]
      rw [add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_of_nonneg ht_pos.le,
        smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
  exact ⟨hψ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψFun hψ_bij)⟩

end CubeTrapEquipotentials

end Papers.arxiv_2208_03001
