module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingfeng Li, Xue-cheng Tai, Jiang Yang,
   Quanhui Zhu, "Priori Error Estimate of Deep Mixed Residual Method for Elliptic PDEs",
   arXiv:2206.07474, https://arxiv.org/abs/2206.07474. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07474.MainEstimatesCore
public import Papers.arxiv_2206_07474.MainNeumannEstimate

/-!
# Main A Priori Error Estimates for the Deep Mixed Residual Method (`Theorems 2.4 & 2.5`)

Re-exports `MainEstimatesCore` and `MainNeumannEstimate` ($O(m^{-1} + n^{-1/2})$ Neumann estimate,
Theorem 2.4), proves Theorem 2.5 for the Dirichlet problem
$-\Delta u = f$ in $(0, 1)^d$, $u = g_2$ on $\partial(0, 1)^d$ at rate $O(m^{-1/2} + n^{-1/4})$
(`main_dirichlet_error_estimate`, `main_dirichlet_error_estimate_gradClass`,
`main_dirichlet_error_estimate_of_barron_data`), and establishes the planar unit-square witness
`witness_main_estimates_unitSquare` (`Section 5.2`).

See `Error_MRM_SINUMv0.tex` (`arXiv:2206.07474v1`, §§2.4, 4.3, 5.2)
and `Papers/arxiv_2206_07474/README.md` (`## Formalization Notes`).
-/

open Bornology Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.PDE
  TopologicalSpace
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Topology
open scoped Papers.arxiv_2206_07474

public section

noncomputable section

namespace Papers.arxiv_2206_07474

private abbrev RVec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev μInt := unitCubeInteriorProbMeasure
private abbrev μBdry := unitCubeBoundaryProbMeasure

section MainDirichletEstimate

private lemma dirichlet_quadrature_sup_bound {d m n nBar : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hnBar : 0 < nBar) (hn_le : n ≤ d ^ 2 * nBar) {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) {f g₂ u : RVec d → ℝ}
    (hu : MemBarron (unitCubeOpens d : Set (RVec d)) 4 u)
    (hSol : IsDirichletClassicalSol (unitCubeOpens d) f g₂ u) (hf_meas : Measurable f)
    (hg₂_meas : Measurable g₂)
    (hf_ae : ∀ᵐ x ∂unitCubeInteriorProbMeasure d,
      |f x| ≤ barronNorm (unitCubeOpens d : Set (RVec d)) 4 u)
    (hg₂_ae : ∀ᵐ y ∂unitCubeBoundaryProbMeasure d,
      |g₂ y| ≤ barronNorm (unitCubeOpens d : Set (RVec d)) 4 u)
    {B₂ : Fin d → ℝ} (hB₂_le : ∀ j : Fin d, B₂ j ≤
      barronNorm (unitCubeOpens d : Set (RVec d)) 4 u) :
    ∃ (D₁ : (Fin n → RVec d) → ℝ) (D₂ : (Fin nBar → RVec d) → ℝ),
      Integrable D₁ (Measure.pi fun _ : Fin n ↦ μInt d) ∧
      Integrable D₂ (Measure.pi fun _ : Fin nBar ↦ μBdry d) ∧
      (∀ x, 0 ≤ D₁ x) ∧ (∀ y, 0 ≤ D₂ y) ∧
      (∫ x, D₁ x ∂Measure.pi fun _ : Fin n ↦ μInt d) +
        (∫ y, D₂ y ∂Measure.pi fun _ : Fin nBar ↦ μBdry d) ≤
        2 * (rcLossConst d ((Real.sqrt d + 1) ^ 2) (2 * (Real.sqrt d + 1)) 2 lam₁
          (2 * (d : ℝ) * lam₂) * barronNorm (unitCubeOpens d : Set (RVec d)) 4 u ^ 2 /
            Real.sqrt (n : ℝ)) ∧
      ∀ᵐ s : (Fin n → RVec d) × (Fin nBar → RVec d) ∂trainSampleMeasure d n nBar,
        ∀ (φ : RVec d → ℝ) (hφ : φ ∈ scalarReQUClass (unitCubeOpens d : Set (RVec d)) m u)
          (ψ : RVec d → RVec d) (hψ : ψ ∈ vecNetClass d m requ B₂),
          |expectedLossDirichlet hd (isBoundedLipschitzDomain_unitCubeOpens hd)
              (hSol.memLp_rhs.toLp f) (hSol.memLp_bdry.toLp g₂) lam₁ lam₂
              (w1pOfContDiff1 (isBounded_unitCubeOpens d) (contDiff_one_of_mem_scalarReQUClass hφ))
              (sobolevH1VecOfContDiff1 (isBounded_unitCubeOpens d)
                (contDiff_one_of_mem_vecNetClass hψ)) -
            empiricalLossDirichlet f g₂ lam₁ (2 * (d : ℝ) * lam₂) s.1 s.2 φ ψ| ≤
          (2 * (D₁ s.1 + D₂ s.2)) / 2 := by
  have := isProbabilityMeasure_unitCubeBoundaryProbMeasure hd
  let Ω := unitCubeOpens d; let B := barronNorm (Ω : Set (RVec d)) 4 u
  let B₁ := barronNorm3 (Ω : Set (RVec d)) u
  have hB : 0 ≤ B := barronNorm_nonneg _ 4 u
  have hB₁_le : B₁ ≤ B := barronNorm_mono (by norm_num) hu
  let lam₂w := 2 * (d : ℝ) * lam₂; have hlam₂w : 0 < lam₂w := by positivity
  let U_int := scalarWeightBox d m B₁ ×ˢ vecWeightBox d m B₂
  let ℓ_int : ScalarTwoLayerWeights d m × VecTwoLayerWeights d m → RVec d → ℝ := fun p x ↦
    dirichletIntLossDensity f lam₁ (evalScalarTwoLayer requ p.1) (evalVecTwoLayer requ p.2) x
  let ℓ_bdry : ScalarTwoLayerWeights d m → RVec d → ℝ :=
    fun θ y ↦ dirichletBdryLossDensity g₂ lam₂w (evalScalarTwoLayer requ θ) y
  let D_int : (Fin n → RVec d) → ℝ := fun xInt ↦
    sSup ((fun p ↦ |(∫ x, ℓ_int p x ∂μInt d) - empiricalExpectation xInt (ℓ_int p)|) '' U_int)
  let D_bdry : (Fin nBar → RVec d) → ℝ := fun xBdry ↦
    sSup ((fun θ ↦ |(∫ y, ℓ_bdry θ y ∂μBdry d) - empiricalExpectation xBdry (ℓ_bdry θ)|) ''
      scalarWeightBox d m B₁)
  have hℓ_int_im : ℓ_int '' U_int = dirichletIntLossClass f lam₁
      (scalarReQUClass (Ω : Set (RVec d)) m u) (vecNetClass d m requ B₂) := by
    ext h; refine ⟨fun ⟨⟨θ, Θ⟩, ⟨hθ, hΘ⟩, hq⟩ ↦ hq ▸ mem_dirichletIntLossClass_iff.mpr
        ⟨_, mem_scalarReQUClass_iff.mpr ⟨θ, hθ, rfl⟩, _, mem_vecNetClass_iff.mpr ⟨Θ, hΘ, rfl⟩, rfl⟩,
      fun hh ↦ ?_⟩
    rcases mem_dirichletIntLossClass_iff.mp hh with ⟨_, hφ, _, hψ, rfl⟩
    rcases mem_scalarReQUClass_iff.mp hφ with ⟨θ, hθ, rfl⟩
    rcases mem_vecNetClass_iff.mp hψ with ⟨Θ, hΘ, rfl⟩; exact ⟨(θ, Θ), ⟨hθ, hΘ⟩, rfl⟩
  have hℓ_bdry_im : ℓ_bdry '' scalarWeightBox d m B₁ =
      dirichletBdryLossClass g₂ lam₂w (scalarReQUClass (Ω : Set (RVec d)) m u) := by
    ext h; refine ⟨fun ⟨θ, hθ, hq⟩ ↦
        hq ▸ mem_dirichletBdryLossClass_iff.mpr ⟨_, mem_scalarReQUClass_iff.mpr ⟨θ, hθ, rfl⟩, rfl⟩,
      fun hh ↦ ?_⟩
    rcases mem_dirichletBdryLossClass_iff.mp hh with ⟨_, hφ, rfl⟩
    rcases mem_scalarReQUClass_iff.mp hφ with ⟨θ, hθ, rfl⟩; exact ⟨θ, hθ, rfl⟩
  obtain ⟨S_i, hSi, hPi, hSi_box, hf_Si⟩ :=
    unitCube_support_of_ae (unitCubeInteriorProbMeasure_compl_unitClosedCube d) hf_meas hf_ae
  obtain ⟨S_b, hSb, hPb, hSb_box, hg₂_Sb⟩ :=
    unitCube_support_of_ae (unitCubeBoundaryProbMeasure_compl_unitClosedCube d) hg₂_meas hg₂_ae
  have hsep_int : IsSeparableMeasurableClass S_i (ℓ_int '' U_int) := by
    rw [hℓ_int_im, scalarReQUClass_def]; exact isSeparableMeasurableClass_dirichletIntLossClass
      contDiff_one_requ S_i hf_meas lam₁ B₁ B₂
  have hsep_bdry : IsSeparableMeasurableClass S_b (ℓ_bdry '' scalarWeightBox d m B₁) := by
    rw [hℓ_bdry_im, scalarReQUClass_def]; exact isSeparableMeasurableClass_dirichletBdryLossClass
      contDiff_one_requ S_b hg₂_meas lam₂w B₁
  let M_int := (d : ℝ) * ((2 + 8 * (Real.sqrt d + 1) ^ 2 + 8 * (2 * (Real.sqrt d + 1))) * B) ^ 2 +
    lam₁ * ((1 + (2 + 8 * (Real.sqrt d + 1) ^ 2 + 8 * (d : ℝ) * (2 * (Real.sqrt d + 1)))) * B) ^ 2
  let M_bdry := lam₂w * ((1 + (2 + 8 * (Real.sqrt d + 1) ^ 2)) * B) ^ 2
  have hbdd_int : ∀ p ∈ U_int, ∀ x ∈ S_i, |ℓ_int p x| ≤ M_int := fun p hp x hx ↦
    bdd_dirichletIntLossDensity_box hB₁_le hB₂_le hlam₁.le hSi_box hf_Si hp.1 hp.2 hx
  have hbdd_bdry : ∀ θ ∈ scalarWeightBox d m B₁, ∀ y ∈ S_b, |ℓ_bdry θ y| ≤ M_bdry :=
    fun θ hθ y hy ↦ bdd_dirichletBdryLossDensity_box hB₁_le hlam₂w.le hSb_box hg₂_Sb hθ hy
  have hD1_exp := hℓ_int_im ▸ (quadrature_error_image_le hn hSi hPi U_int ℓ_int hsep_int
    (by positivity) hbdd_int).2
  have hD2_exp := hℓ_bdry_im ▸ (quadrature_error_image_le hnBar hSb hPb (scalarWeightBox d m B₁)
    ℓ_bdry hsep_bdry (by positivity) hbdd_bdry).2
  have hrc_sum : popRademacher n (μInt d) (dirichletIntLossClass f lam₁
        (scalarReQUClass (Ω : Set (RVec d)) m u) (vecNetClass d m requ B₂)) +
      popRademacher nBar (μBdry d) (dirichletBdryLossClass g₂ lam₂w
        (scalarReQUClass (Ω : Set (RVec d)) m u)) ≤
      rcLossConst d ((Real.sqrt d + 1) ^ 2) (2 * (Real.sqrt d + 1)) 2 lam₁ lam₂w *
        B ^ 2 / Real.sqrt (n : ℝ) := by
    have hV_sub := scalarReQUClass_subset_of_memBarron_four m hu
    have h1 := popRademacher_mono n hSi hPi (dirichletIntLossClass_mono hV_sub
      (vecNetClass_mono hB₂_le)) (hℓ_int_im ▸ hsep_int)
      (isSeparableMeasurableClass_dirichletIntLossClass contDiff_one_requ S_i hf_meas lam₁ B
        (fun _ ↦ B)) (M := M_int) (by positivity) fun _ hh x hx ↦ by
        rcases mem_dirichletIntLossClass_iff.mp hh with ⟨_, hφ, _, hψ, rfl⟩
        rcases mem_scalarNetClass_iff.mp hφ with ⟨θ, hθ, rfl⟩
        rcases mem_vecNetClass_iff.mp hψ with ⟨Θ, hΘ, rfl⟩
        exact bdd_dirichletIntLossDensity_box le_rfl (fun _ ↦ le_rfl) hlam₁.le
          hSi_box hf_Si hθ hΘ hx
    have h2 := popRademacher_mono nBar hSb hPb (dirichletBdryLossClass_mono hV_sub)
      (hℓ_bdry_im ▸ hsep_bdry) (isSeparableMeasurableClass_dirichletBdryLossClass
        contDiff_one_requ S_b hg₂_meas lam₂w B) (M := M_bdry) (by positivity) fun _ hh y hy ↦ by
        rcases mem_dirichletBdryLossClass_iff.mp hh with ⟨_, hφ, rfl⟩
        rcases mem_scalarNetClass_iff.mp hφ with ⟨θ, hθ, rfl⟩
        exact bdd_dirichletBdryLossDensity_box le_rfl hlam₂w.le hSb_box hg₂_Sb hθ hy
    exact (add_le_add h1 h2).trans (popRademacher_dirichlet_loss_ae_le hd hn hnBar hn_le m
      (isAdmissibleActivation_requ d) hB hlam₁.le hlam₂w.le hf_meas hf_ae hg₂_meas hg₂_ae)
  refine ⟨D_int, D_bdry, integrable_sup_image_discrepancy hn hSi hPi U_int ℓ_int hsep_int
      (by positivity) hbdd_int, integrable_sup_image_discrepancy hnBar hSb hPb
      (scalarWeightBox d m B₁) ℓ_bdry hsep_bdry (by positivity) hbdd_bdry,
    nonneg_sup_image_discrepancy U_int ℓ_int,
    nonneg_sup_image_discrepancy (scalarWeightBox d m B₁) ℓ_bdry,
    by linarith [hD1_exp, hD2_exp, hrc_sum], ?_⟩
  filter_upwards [ae_trainSample_mem_support hd hSi hPi hSb hPb] with s ⟨hs1, hs2⟩
  intro φ hφ ψ hψ
  rcases mem_scalarReQUClass_iff.mp hφ with ⟨θ, hθ, rfl⟩
  rcases mem_vecNetClass_iff.mp hψ with ⟨Θ, hΘ, rfl⟩
  rw [integral_expectedLossDirichlet_weighted_eq hd hSol.memLp_rhs.coeFn_toLp
      hSol.memLp_bdry.coeFn_toLp lam₁ lam₂ (contDiff_one_evalScalarTwoLayer contDiff_one_requ θ)
      (contDiff_one_evalVecTwoLayer_coord contDiff_one_requ Θ),
    show empiricalLossDirichlet f g₂ lam₁ (2 * (d : ℝ) * lam₂) s.1 s.2
        (evalScalarTwoLayer requ θ) (evalVecTwoLayer requ Θ) =
      empiricalExpectation s.1 (ℓ_int (θ, Θ)) + empiricalExpectation s.2 (ℓ_bdry θ) by
      simp only [empiricalLossDirichlet_def, empiricalExpectation_def, Fintype.card_fin,
        ℓ_int, ℓ_bdry, lam₂w], add_sub_add_comm]
  linarith [abs_add_le ((∫ x, ℓ_int (θ, Θ) x ∂μInt d) - empiricalExpectation s.1 (ℓ_int (θ, Θ)))
      ((∫ y, ℓ_bdry θ y ∂μBdry d) - empiricalExpectation s.2 (ℓ_bdry θ)),
    le_csSup (bddAbove_sup_image_discrepancy hPi U_int ℓ_int hsep_int (by positivity) hbdd_int
      s.1 hs1) ⟨(θ, Θ), ⟨hθ, hΘ⟩, rfl⟩,
    le_csSup (bddAbove_sup_image_discrepancy hPb (scalarWeightBox d m B₁) ℓ_bdry hsep_bdry
      (by positivity) hbdd_bdry s.2 hs2) ⟨θ, hθ, rfl⟩]

/-- Square-root error prefactor in Theorem 2.5. -/
def dirichletSqrtPreConst {d : ℕ} (hd : 0 < d) (lam₁ lam₂ : ℝ) : ℝ :=
  4 * (Real.sqrt (2 * (d : ℝ)) * Real.sqrt d * (2 + 8 * (Real.sqrt d + 1) ^ 2) +
    traceConst hd (isBoundedLipschitzDomain_unitCubeOpens hd) * Real.sqrt (2 * (d : ℝ))) *
    poincareTraceConst hd (isBoundedLipschitzDomain_unitCubeOpens hd) *
    Real.sqrt ((lam₂ / (2 * (d : ℝ)))⁻¹ * dirichletLossConst hd
      (isBoundedLipschitzDomain_unitCubeOpens hd) lam₁ (lam₂ / (2 * (d : ℝ))))

/-- Definitional expansion of `dirichletSqrtPreConst`. -/
theorem dirichletSqrtPreConst_def {d : ℕ} (hd : 0 < d) (lam₁ lam₂ : ℝ) :
    dirichletSqrtPreConst hd lam₁ lam₂ =
      4 * (Real.sqrt (2 * (d : ℝ)) * Real.sqrt d * (2 + 8 * (Real.sqrt d + 1) ^ 2) +
        traceConst hd (isBoundedLipschitzDomain_unitCubeOpens hd) * Real.sqrt (2 * (d : ℝ))) *
        poincareTraceConst hd (isBoundedLipschitzDomain_unitCubeOpens hd) *
        Real.sqrt ((lam₂ / (2 * (d : ℝ)))⁻¹ * dirichletLossConst hd
          (isBoundedLipschitzDomain_unitCubeOpens hd) lam₁ (lam₂ / (2 * (d : ℝ)))) := by rfl

/-- Explicit approximation-rate constant $C_{D,1}(d, \lambda_1, \lambda_2)$ in Theorem 2.5. -/
def dirichletMainApproxConst {d : ℕ} (hd : 0 < d) (lam₁ lam₂ : ℝ) : ℝ :=
  let C_A := ((d : ℝ) + 1) * (8 * (d : ℝ) + 32 * Real.sqrt d + 26) ^ 2
  dirichletSqrtPreConst hd lam₁ lam₂ * Real.sqrt C_A +
    dirichletEmpLinConst hd (isBoundedLipschitzDomain_unitCubeOpens hd)
      lam₁ (lam₂ / (2 * (d : ℝ))) * C_A

/-- Definitional expansion of `dirichletMainApproxConst`. -/
theorem dirichletMainApproxConst_def {d : ℕ} (hd : 0 < d) (lam₁ lam₂ : ℝ) :
    dirichletMainApproxConst hd lam₁ lam₂ =
      let C_A := ((d : ℝ) + 1) * (8 * (d : ℝ) + 32 * Real.sqrt d + 26) ^ 2
      dirichletSqrtPreConst hd lam₁ lam₂ * Real.sqrt C_A +
        dirichletEmpLinConst hd (isBoundedLipschitzDomain_unitCubeOpens hd)
          lam₁ (lam₂ / (2 * (d : ℝ))) * C_A := by rfl

/-- Explicit quadrature-rate constant $C_{D,2}(d, \lambda_1, \lambda_2)$ in Theorem 2.5. -/
def dirichletMainQuadConst {d : ℕ} (hd : 0 < d) (lam₁ lam₂ : ℝ) : ℝ :=
  let C_Q := 4 * rcLossConst d ((Real.sqrt d + 1) ^ 2) (2 * (Real.sqrt d + 1)) 2 lam₁ lam₂
  dirichletSqrtPreConst hd lam₁ lam₂ * Real.sqrt C_Q +
    dirichletEmpLinConst hd (isBoundedLipschitzDomain_unitCubeOpens hd)
      lam₁ (lam₂ / (2 * (d : ℝ))) * C_Q

/-- Definitional expansion of `dirichletMainQuadConst`. -/
theorem dirichletMainQuadConst_def {d : ℕ} (hd : 0 < d) (lam₁ lam₂ : ℝ) :
    dirichletMainQuadConst hd lam₁ lam₂ =
      let C_Q := 4 * rcLossConst d ((Real.sqrt d + 1) ^ 2) (2 * (Real.sqrt d + 1)) 2 lam₁ lam₂
      dirichletSqrtPreConst hd lam₁ lam₂ * Real.sqrt C_Q +
        dirichletEmpLinConst hd (isBoundedLipschitzDomain_unitCubeOpens hd)
          lam₁ (lam₂ / (2 * (d : ℝ))) * C_Q := by rfl

private lemma dirichletSqrtPreConst_nonneg {d : ℕ} (hd : 0 < d) (lam₁ lam₂ : ℝ) :
    0 ≤ dirichletSqrtPreConst hd lam₁ lam₂ := by
  rw [dirichletSqrtPreConst_def]
  have := (pos_traceConst hd (isBoundedLipschitzDomain_unitCubeOpens hd)).le
  have := (pos_poincareTraceConst hd (isBoundedLipschitzDomain_unitCubeOpens hd)).le; positivity

private lemma dirichletEmpLinConst_nonneg {d : ℕ} {Ω : Opens (RVec d)} (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (RVec d)))
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) :
    0 ≤ dirichletEmpLinConst hd hΩ lam₁ lam₂ := by
  rw [dirichletEmpLinConst_def]; have := (pos_poincareTraceConst hd hΩ).le
  have := (zero_lt_two.trans_le (two_le_dirichletLossConst hd hΩ lam₁ lam₂)).le; positivity

private lemma dirichletEmpSqrtConst_nonneg {d : ℕ} {Ω : Opens (RVec d)} (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (RVec d))) (lam₁ lam₂ : ℝ) {M nrm : ℝ}
    (hM : 0 ≤ M) (hnrm : 0 ≤ nrm) : 0 ≤ dirichletEmpSqrtConst hd hΩ lam₁ lam₂ M nrm := by
  rw [dirichletEmpSqrtConst_def]
  have := (pos_traceConst hd hΩ).le; have := (pos_poincareTraceConst hd hΩ).le; positivity

/-- Nonnegativity of `dirichletMainApproxConst` when $\lambda_1, \lambda_2 \ge 0$. -/
theorem dirichletMainApproxConst_nonneg {d : ℕ} (hd : 0 < d) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) : 0 ≤ dirichletMainApproxConst hd lam₁ lam₂ := by
  rw [dirichletMainApproxConst_def]; dsimp only
  have hlin := dirichletEmpLinConst_nonneg hd (isBoundedLipschitzDomain_unitCubeOpens hd)
    hlam₁ (div_nonneg hlam₂ (mul_nonneg zero_le_two (Nat.cast_nonneg d)))
  exact add_nonneg (mul_nonneg (dirichletSqrtPreConst_nonneg hd lam₁ lam₂) (Real.sqrt_nonneg _))
    (mul_nonneg hlin (by positivity))

/-- Nonnegativity of `dirichletMainQuadConst` when $\lambda_1, \lambda_2 \ge 0$. -/
theorem dirichletMainQuadConst_nonneg {d : ℕ} (hd : 0 < d) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) : 0 ≤ dirichletMainQuadConst hd lam₁ lam₂ := by
  rw [dirichletMainQuadConst_def]; dsimp only
  have hrc := rcLossConst_nonneg d (by positivity : 0 ≤ (Real.sqrt d + 1) ^ 2)
    (by positivity : 0 ≤ 2 * (Real.sqrt d + 1)) zero_le_two hlam₁ hlam₂
  have hlin := dirichletEmpLinConst_nonneg hd (isBoundedLipschitzDomain_unitCubeOpens hd)
    hlam₁ (div_nonneg hlam₂ (mul_nonneg zero_le_two (Nat.cast_nonneg d)))
  exact add_nonneg (mul_nonneg (dirichletSqrtPreConst_nonneg hd lam₁ lam₂) (Real.sqrt_nonneg _))
    (mul_nonneg hlin (mul_nonneg (by norm_num) hrc))

private lemma dirichlet_error_of_contDiff1_emp {d : ℕ} {Ω : Opens (RVec d)} (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (RVec d))) (hΩb : IsBounded (Ω : Set (RVec d)))
    {f g₂ u : RVec d → ℝ} (hu : IsDirichletClassicalSol Ω f g₂ u)
    {fLp : Lp ℝ 2 (volume.restrict (Ω : Set (RVec d)))}
    (hf_ae : (fLp : RVec d → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f)
    {g₂Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (RVec d)))}
    (hg₂_ae : (g₂Lp : RVec d → ℝ) =ᵐ[euclideanSurfaceMeasure (Ω : Set _)] g₂)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {V_fn : Set (RVec d → ℝ)} (hVne : V_fn.Nonempty) (hVcd : ∀ φ ∈ V_fn, ContDiff ℝ (1 : ℕ∞) φ)
    {W_fn : Set (RVec d → RVec d)} (hWne : W_fn.Nonempty)
    (hWcd : ∀ ψ ∈ W_fn, ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j))
    (Lemp_fn : (RVec d → ℝ) → (RVec d → RVec d) → ℝ) {φHat : RVec d → ℝ} (hφHat : φHat ∈ V_fn)
    {ψHat : RVec d → RVec d} (hψHat : ψHat ∈ W_fn)
    (hmin : ∀ φ ∈ V_fn, ∀ ψ ∈ W_fn, Lemp_fn φHat ψHat ≤ Lemp_fn φ ψ)
    {M_pt : ℝ} (hM_pt : 0 ≤ M_pt) (hbdd_pt : ∀ y ∈ frontier (Ω : Set (RVec d)), ‖ψHat y‖ ≤ M_pt)
    {E₃ : ℝ} (hE₃ : ∀ (φ : RVec d → ℝ) (hφ : φ ∈ V_fn) (ψ : RVec d → RVec d) (hψ : ψ ∈ W_fn),
      |expectedLossDirichlet hd hΩ fLp g₂Lp lam₁ lam₂
          (w1pOfContDiff1 hΩb (hVcd φ hφ)) (sobolevH1VecOfContDiff1 hΩb (hWcd ψ hψ)) -
        Lemp_fn φ ψ| ≤ E₃ / 2) :
    let uStar := hu.c2.toW1p hΩb; let ug := hu.c2.gradToSobolevH1Vec hΩb
    let M_W := Real.sqrt (euclideanSurfaceMeasure (Ω : Set (RVec d)) univ).toReal * M_pt
    let K₁ := dirichletEmpSqrtConst hd hΩ lam₁ lam₂ M_W ‖ug‖
    let K₂ := dirichletEmpLinConst hd hΩ lam₁ lam₂
    let E₄ := (⨅ ψ : {ψ // ψ ∈ W_fn}, ‖HDiv.ofSobolevH1VecL
        (sobolevH1VecOfContDiff1 hΩb (hWcd ψ.1 ψ.2) - ug)‖ ^ 2) +
      (⨅ φ : {φ // φ ∈ V_fn}, ‖w1pOfContDiff1 hΩb (hVcd φ.1 φ.2) - uStar‖ ^ 2)
    ‖w1pOfContDiff1 hΩb (hVcd φHat hφHat) - uStar‖ ^ 2 ≤ K₁ * Real.sqrt (E₃ + E₄) + K₂ * (E₃ + E₄) ∧
      ‖HDiv.ofSobolevH1VecL (sobolevH1VecOfContDiff1 hΩb (hWcd ψHat hψHat)) -
        HDiv.ofSobolevH1VecL ug‖ ^ 2 ≤ K₁ * Real.sqrt (E₃ + E₄) + K₂ * (E₃ + E₄) := by
  classical
  intro uStar ug M_W K₁ K₂ E₄
  let toV : {φ // φ ∈ V_fn} → W1p volume Ω 2 := fun φ ↦ w1pOfContDiff1 hΩb (hVcd φ.1 φ.2)
  let toW : {ψ // ψ ∈ W_fn} → SobolevH1Vec Ω := fun ψ ↦ sobolevH1VecOfContDiff1 hΩb (hWcd ψ.1 ψ.2)
  let V := range toV; let W := range toW
  let vHat := toV ⟨φHat, hφHat⟩; let wHat := toW ⟨ψHat, hψHat⟩
  let Lemp : W1p volume Ω 2 → SobolevH1Vec Ω → ℝ := fun v w ↦
    if v = vHat ∧ w = wHat then Lemp_fn φHat ψHat else if hvw : v ∈ V ∧ w ∈ W then
      Lemp_fn (Classical.choose hvw.1).1 (Classical.choose hvw.2).1 else 0
  have hvHat_mem : vHat ∈ V := ⟨⟨φHat, hφHat⟩, rfl⟩
  have hwHat_mem : wHat ∈ W := ⟨⟨ψHat, hψHat⟩, rfl⟩
  have hL_hat : Lemp vHat wHat = Lemp_fn φHat ψHat := by simp only [Lemp, and_self, ite_true]
  have h_min' : ∀ v ∈ V, ∀ w ∈ W, Lemp vHat wHat ≤ Lemp v w := fun v hv w hw ↦ by
    rw [hL_hat]; dsimp only [Lemp]; split_ifs with h1 h2
    exacts [le_rfl, hmin _ (Classical.choose h2.1).2 _ (Classical.choose h2.2).2,
      (h2 ⟨hv, hw⟩).elim]
  have h_E₃' : ∀ v ∈ V, ∀ w ∈ W,
      |expectedLossDirichlet hd hΩ fLp g₂Lp lam₁ lam₂ v w - Lemp v w| ≤ E₃ / 2 := fun v hv w hw ↦ by
    dsimp only [Lemp]; split_ifs with h1 h2
    · rcases h1 with ⟨rfl, rfl⟩; exact hE₃ φHat hφHat ψHat hψHat
    · have hb := hE₃ _ (Classical.choose h2.1).2 _ (Classical.choose h2.2).2
      have hv_eq : w1pOfContDiff1 hΩb (hVcd (Classical.choose h2.1).1
          (Classical.choose h2.1).2) = v := Classical.choose_spec h2.1
      have hw_eq : sobolevH1VecOfContDiff1 hΩb (hWcd (Classical.choose h2.2).1
          (Classical.choose h2.2).2) = w := Classical.choose_spec h2.2
      rwa [hv_eq, hw_eq] at hb
    · exact (h2 ⟨hv, hw⟩).elim
  have hmain := dirichlet_error_of_empirical hd hΩ hΩb hu hf_ae hg₂_ae hlam₁ hlam₂
    ⟨vHat, hvHat_mem⟩ ⟨wHat, hwHat_mem⟩ Lemp hvHat_mem hwHat_mem h_min'
    (norm_normalFrontierTraceL_le_of_bddOn_frontier hd hΩ hΩb (hWcd ψHat hψHat) hM_pt hbdd_pt)
    h_E₃'
  dsimp only at hmain
  have := hWne.to_subtype; have := hVne.to_subtype
  have hW_le : sInf ((fun ψ : SobolevH1Vec Ω ↦ ‖HDiv.ofSobolevH1VecL (ψ - ug)‖ ^ 2) '' W) ≤
      ⨅ ψ : {ψ // ψ ∈ W_fn}, ‖HDiv.ofSobolevH1VecL (toW ψ - ug)‖ ^ 2 :=
    le_ciInf fun ψ ↦ csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; positivity⟩ ⟨toW ψ, ⟨ψ, rfl⟩, rfl⟩
  have hV_le : sInf ((fun φ : W1p volume Ω 2 ↦ ‖φ - uStar‖ ^ 2) '' V) ≤
      ⨅ φ : {φ // φ ∈ V_fn}, ‖toV φ - uStar‖ ^ 2 :=
    le_ciInf fun φ ↦ csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; positivity⟩ ⟨toV φ, ⟨φ, rfl⟩, rfl⟩
  have hsum := add_le_add (le_refl E₃) (add_le_add hW_le hV_le)
  have hK₁_nn : 0 ≤ K₁ := dirichletEmpSqrtConst_nonneg hd hΩ lam₁ lam₂ (M := M_W)
    (mul_nonneg (Real.sqrt_nonneg _) hM_pt) (norm_nonneg ug)
  have hE := add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) hK₁_nn)
    (mul_le_mul_of_nonneg_left hsum (dirichletEmpLinConst_nonneg hd hΩ hlam₁.le hlam₂.le))
  exact ⟨hmain.1.trans hE, hmain.2.trans hE⟩

private lemma dirichlet_weighted_box_U_bd {d m n nBar : ℕ} (hd : 0 < d) (hm : 0 < m) (hn : 0 < n)
    {lam₁ lam₂ B : ℝ} (hB : 0 ≤ B) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    {Z : (Fin n → RVec d) × (Fin nBar → RVec d) → ℝ} (hZ_nn : ∀ s, 0 ≤ Z s)
    (hZ_int : Integrable Z (trainSampleMeasure d n nBar))
    (hsqrtZ_int : Integrable (fun s ↦ Real.sqrt (Z s)) (trainSampleMeasure d n nBar))
    (hI_le : (∫ s, Z s ∂trainSampleMeasure d n nBar) ≤
      ((d : ℝ) + 1) * (8 * (d : ℝ) + 32 * Real.sqrt d + 26) ^ 2 * B ^ 2 / (m : ℝ) +
        4 * rcLossConst d ((Real.sqrt d + 1) ^ 2) (2 * (Real.sqrt d + 1)) 2 lam₁
          (2 * (d : ℝ) * lam₂) * B ^ 2 / Real.sqrt (n : ℝ)) :
    let hΩ := isBoundedLipschitzDomain_unitCubeOpens hd
    let K₂ := dirichletEmpLinConst hd hΩ lam₁ lam₂
    (∫ s, (dirichletSqrtPreConst hd lam₁ (2 * (d : ℝ) * lam₂) * B) * Real.sqrt (Z s) +
        K₂ * Z s ∂trainSampleMeasure d n nBar) ≤
      dirichletMainApproxConst hd lam₁ (2 * (d : ℝ) * lam₂) * B ^ 2 / Real.sqrt (m : ℝ) +
        dirichletMainQuadConst hd lam₁ (2 * (d : ℝ) * lam₂) * B ^ 2 / (n : ℝ) ^ (1 / 4 : ℝ) := by
  intro hΩ K₂; have := isProbabilityMeasure_trainSampleMeasure hd n nBar
  have hd_ne : 2 * (d : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hd.ne')
  have hK₂_nn : 0 ≤ K₂ := dirichletEmpLinConst_nonneg hd hΩ hlam₁ hlam₂
  have hCA_nn : 0 ≤ ((d : ℝ) + 1) * (8 * (d : ℝ) + 32 * Real.sqrt d + 26) ^ 2 :=
    mul_nonneg (add_nonneg (Nat.cast_nonneg d) zero_le_one) (sq_nonneg _)
  have hCQ_nn : 0 ≤ 4 * rcLossConst d ((Real.sqrt d + 1) ^ 2) (2 * (Real.sqrt d + 1)) 2 lam₁
      (2 * (d : ℝ) * lam₂) :=
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (rcLossConst_nonneg d (sq_nonneg _)
      (mul_nonneg zero_le_two (add_nonneg (Real.sqrt_nonneg d) zero_le_one)) zero_le_two hlam₁
      (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg d)) hlam₂))
  rw [integral_add (hsqrtZ_int.const_mul _) (hZ_int.const_mul K₂), integral_const_mul,
    integral_const_mul]
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left
      (jensen_sqrt_integral_le hZ_int.aestronglyMeasurable hZ_nn hZ_int) (mul_nonneg
        (dirichletSqrtPreConst_nonneg hd lam₁ (2 * (d : ℝ) * lam₂)) hB))
    (le_refl (K₂ * ∫ s, Z s ∂trainSampleMeasure d n nBar))
  refine hcomb.trans ((dirichlet_jensen_rate_alg hm hn hB (dirichletSqrtPreConst_nonneg hd lam₁
    (2 * (d : ℝ) * lam₂)) hK₂_nn hCA_nn hCQ_nn hI_le).trans_eq ?_)
  rw [dirichletMainApproxConst_def, dirichletMainQuadConst_def, mul_div_cancel_left₀ _ hd_ne]

private theorem main_dirichlet_error_estimate_weighted_box {d m n nBar : ℕ} (hd : 0 < d)
    (hm : 0 < m)
    (hn : 0 < n) (hnBar : 0 < nBar) (hn_le : n ≤ d ^ 2 * nBar) {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) {f g₂ u : RVec d → ℝ}
    (hu : MemBarron (unitCubeOpens d : Set (RVec d)) 4 u)
    (hSol : IsDirichletClassicalSol (unitCubeOpens d) f g₂ u) (hf_meas : Measurable f)
    (hg₂_meas : Measurable g₂)
    (hf_ae : ∀ᵐ x ∂unitCubeInteriorProbMeasure d,
      |f x| ≤ barronNorm (unitCubeOpens d : Set (RVec d)) 4 u)
    (hg₂_ae : ∀ᵐ y ∂unitCubeBoundaryProbMeasure d,
      |g₂ y| ≤ barronNorm (unitCubeOpens d : Set (RVec d)) 4 u)
    {B₂ : Fin d → ℝ} (hB₂_le : ∀ j : Fin d, B₂ j ≤ barronNorm (unitCubeOpens d : Set (RVec d)) 4 u)
    (hW_grad : vecReQUClass (unitCubeOpens d : Set (RVec d)) m (∇ u) ⊆ vecNetClass d m requ B₂)
    {θHat : (Fin n → RVec d) × (Fin nBar → RVec d) → ScalarTwoLayerWeights d m}
    {ΘHat : (Fin n → RVec d) × (Fin nBar → RVec d) → VecTwoLayerWeights d m}
    (hθ_meas : Measurable θHat) (hΘ_meas : Measurable ΘHat)
    (hθ_mem : ∀ s, θHat s ∈ scalarWeightBox d m (barronNorm3 (unitCubeOpens d : Set (RVec d)) u))
    (hΘ_mem : ∀ s, ΘHat s ∈ vecWeightBox d m B₂)
    (hmin : ∀ s, ∀ θ ∈ scalarWeightBox d m (barronNorm3 (unitCubeOpens d : Set (RVec d)) u),
      ∀ Θ ∈ vecWeightBox d m B₂,
        empiricalLossDirichlet f g₂ lam₁ (2 * (d : ℝ) * lam₂) s.1 s.2
            (evalScalarTwoLayer requ (θHat s)) (evalVecTwoLayer requ (ΘHat s)) ≤
          empiricalLossDirichlet f g₂ lam₁ (2 * (d : ℝ) * lam₂) s.1 s.2
            (evalScalarTwoLayer requ θ) (evalVecTwoLayer requ Θ)) :
    let hΩb := isBounded_unitCubeOpens d; let B := barronNorm (unitCubeOpens d : Set (RVec d)) 4 u
    (∫ s, ‖w1pOfContDiff1 hΩb (contDiff_one_evalScalarTwoLayer contDiff_one_requ (θHat s)) -
        hSol.c2.toW1p hΩb‖ ^ 2 ∂trainSampleMeasure d n nBar) ≤
      dirichletMainApproxConst hd lam₁ (2 * (d : ℝ) * lam₂) * B ^ 2 / Real.sqrt (m : ℝ) +
        dirichletMainQuadConst hd lam₁ (2 * (d : ℝ) * lam₂) * B ^ 2 / (n : ℝ) ^ (1 / 4 : ℝ) ∧
    (∫ s, ‖HDiv.ofSobolevH1VecL (sobolevH1VecOfContDiff1 hΩb
          (contDiff_one_evalVecTwoLayer_coord contDiff_one_requ (ΘHat s))) -
        HDiv.ofSobolevH1VecL (hSol.c2.gradToSobolevH1Vec hΩb)‖ ^ 2 ∂trainSampleMeasure d n nBar) ≤
      dirichletMainApproxConst hd lam₁ (2 * (d : ℝ) * lam₂) * B ^ 2 / Real.sqrt (m : ℝ) +
        dirichletMainQuadConst hd lam₁ (2 * (d : ℝ) * lam₂) * B ^ 2 / (n : ℝ) ^ (1 / 4 : ℝ) := by
  intro hΩb B
  let Ω := unitCubeOpens d; let hΩ := isBoundedLipschitzDomain_unitCubeOpens hd
  let uStar := hSol.c2.toW1p hΩb; let ug := hSol.c2.gradToSobolevH1Vec hΩb
  let φHat := fun s ↦
    w1pOfContDiff1 hΩb (contDiff_one_evalScalarTwoLayer contDiff_one_requ (θHat s))
  let ψHat := fun s ↦
    sobolevH1VecOfContDiff1 hΩb (contDiff_one_evalVecTwoLayer_coord contDiff_one_requ (ΘHat s))
  have := isProbabilityMeasure_trainSampleMeasure hd n nBar
  have hB : 0 ≤ B := barronNorm_nonneg _ 4 u; have hd_ne : 2 * (d : ℝ) ≠ 0 := by positivity
  obtain ⟨D₁, D₂, hD1_int, hD2_int, hD1_nn, hD2_nn, hD_sum, hae_quad⟩ :=
    dirichlet_quadrature_sup_bound hd hn hnBar hn_le hlam₁ hlam₂ hu hSol
      hf_meas hg₂_meas hf_ae hg₂_ae hB₂_le
  let C_A := ((d : ℝ) + 1) * (8 * (d : ℝ) + 32 * Real.sqrt d + 26) ^ 2
  let C_Q := 4 * rcLossConst d ((Real.sqrt d + 1) ^ 2) (2 * (Real.sqrt d + 1)) 2
    lam₁ (2 * (d : ℝ) * lam₂)
  let M_pt := Real.sqrt d * (2 + 8 * (Real.sqrt d + 1) ^ 2) * B
  have hM_pt_nn : 0 ≤ M_pt := by positivity
  let M_W := Real.sqrt (euclideanSurfaceMeasure (Ω : Set (RVec d)) univ).toReal * M_pt
  let K₁ := dirichletEmpSqrtConst hd hΩ lam₁ lam₂ M_W ‖ug‖
  let K₂ := dirichletEmpLinConst hd hΩ lam₁ lam₂
  have hK₂_nn : 0 ≤ K₂ := dirichletEmpLinConst_nonneg hd hΩ hlam₁.le hlam₂.le
  have hK₁_nn : 0 ≤ K₁ := dirichletEmpSqrtConst_nonneg hd hΩ lam₁ lam₂ (M := M_W)
    (mul_nonneg (Real.sqrt_nonneg _) hM_pt_nn) (norm_nonneg ug)
  have hK₁_le : K₁ ≤ dirichletSqrtPreConst hd lam₁ (2 * (d : ℝ) * lam₂) * B := by
    dsimp only [K₁]; rw [dirichletEmpSqrtConst_def, dirichletSqrtPreConst_def,
      mul_div_cancel_left₀ _ hd_ne]
    have h1 : M_W + traceConst hd hΩ * ‖ug‖ ≤ (Real.sqrt (2 * (d : ℝ)) * Real.sqrt d *
        (2 + 8 * (Real.sqrt d + 1) ^ 2) + traceConst hd hΩ * Real.sqrt (2 * (d : ℝ))) * B := by
      dsimp only [M_W, M_pt]; rw [toReal_euclideanSurfaceMeasure_unitCubeOpens_univ hd]
      nlinarith [mul_le_mul_of_nonneg_left (norm_gradToSobolevH1Vec_unitCube_le hu hSol.c2)
        (pos_traceConst hd hΩ).le]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1
      (by norm_num)) (pos_poincareTraceConst hd hΩ).le) (Real.sqrt_nonneg _)).trans_eq (by ring)
  have hE₄_bd := (requ_approx_inf_bounds hd hm hu hSol.c2 hW_grad).2
  let Z : (Fin n → RVec d) × (Fin nBar → RVec d) → ℝ :=
    fun s ↦ 2 * (D₁ s.1 + D₂ s.2) + C_A * B ^ 2 / (m : ℝ)
  have hZ_nn : ∀ s, 0 ≤ Z s := fun s ↦ by
    have := hD1_nn s.1; have := hD2_nn s.2; dsimp only [Z]; positivity
  obtain ⟨hZ_int, hZ_exp⟩ := integral_trainSample_linear_bound hd hD1_int hD2_int
    1 (C_A * B ^ 2 / (m : ℝ))
  have hZ_int' : Integrable Z (trainSampleMeasure d n nBar) := by
    simpa only [Z, one_mul] using hZ_int
  have hae_pt : ∀ᵐ s : (Fin n → RVec d) × (Fin nBar → RVec d) ∂trainSampleMeasure d n nBar,
      ‖φHat s - uStar‖ ^ 2 ≤
        (dirichletSqrtPreConst hd lam₁ (2 * (d : ℝ) * lam₂) * B) * Real.sqrt (Z s) + K₂ * Z s ∧
      ‖HDiv.ofSobolevH1VecL (ψHat s) - HDiv.ofSobolevH1VecL ug‖ ^ 2 ≤
        (dirichletSqrtPreConst hd lam₁ (2 * (d : ℝ) * lam₂) * B) * Real.sqrt (Z s) + K₂ * Z s := by
    filter_upwards [hae_quad] with s hE₃
    have hdir := dirichlet_error_of_contDiff1_emp hd hΩ hΩb hSol hSol.memLp_rhs.coeFn_toLp
      hSol.memLp_bdry.coeFn_toLp hlam₁ hlam₂ ⟨0, zero_mem_scalarReQUClass _ m u⟩ (fun _ hφ ↦
        contDiff_one_of_mem_scalarReQUClass hφ) ⟨0, hW_grad (zero_mem_vecReQUClass _ m (∇ u))⟩
      (fun _ hψ ↦ contDiff_one_of_mem_vecNetClass hψ) (fun φ ψ ↦
        empiricalLossDirichlet f g₂ lam₁ (2 * (d : ℝ) * lam₂) s.1 s.2 φ ψ)
      (mem_scalarReQUClass_iff.mpr ⟨θHat s, hθ_mem s, rfl⟩) (mem_vecNetClass_iff.mpr ⟨ΘHat s,
        hΘ_mem s, rfl⟩) (fun _ hφ _ hψ ↦ by
        rcases mem_scalarReQUClass_iff.mp hφ with ⟨θ, hθ, rfl⟩
        rcases mem_vecNetClass_iff.mp hψ with ⟨Θ, hΘ, rfl⟩; exact hmin s θ hθ Θ hΘ)
      hM_pt_nn (fun y hy ↦ norm_evalVecTwoLayer_le (isAdmissibleActivation_requ d) hB hB₂_le
        (hΘ_mem s) (abs_coord_le_one_of_mem_unitClosedCube
          (frontier_unitCubeOpens_subset_unitClosedCube d hy))) hE₃
    dsimp only at hdir
    have hE_sum : _ ≤ Z s := add_le_add (le_refl (2 * (D₁ s.1 + D₂ s.2))) hE₄_bd
    have hcomb := add_le_add ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE_sum) hK₁_nn).trans
      (mul_le_mul_of_nonneg_right hK₁_le (Real.sqrt_nonneg _))) (mul_le_mul_of_nonneg_left hE_sum
      hK₂_nn)
    exact ⟨hdir.1.trans hcomb, hdir.2.trans hcomb⟩
  have hsqrtZ_int : Integrable (fun s ↦ Real.sqrt (Z s)) (trainSampleMeasure d n nBar) :=
    ((integrable_const (1 : ℝ)).add hZ_int').mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable hZ_int'.aestronglyMeasurable)
      (.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
        exact Real.sqrt_le_iff.mpr ⟨by linarith [hZ_nn s], by nlinarith [hZ_nn s]⟩)
  have hU_int := (hsqrtZ_int.const_mul (dirichletSqrtPreConst hd lam₁ (2 * (d : ℝ) * lam₂) * B)).add
    (hZ_int'.const_mul K₂)
  have hφ_int : Integrable (fun s ↦ ‖φHat s - uStar‖ ^ 2) (trainSampleMeasure d n nBar) :=
    hU_int.mono' ((measurable_w1p_evalScalarTwoLayer_sub_norm_sq hΩb uStar).comp
      hθ_meas).aestronglyMeasurable (hae_pt.mono fun _ h ↦
        (Real.norm_of_nonneg (sq_nonneg _)).trans_le h.1)
  have hψ_int : Integrable (fun s ↦ ‖HDiv.ofSobolevH1VecL (ψHat s) - HDiv.ofSobolevH1VecL ug‖ ^ 2)
      (trainSampleMeasure d n nBar) :=
    hU_int.mono' ((measurable_hdiv_evalVecTwoLayer_sub_norm_sq hΩb ug).comp
      hΘ_meas).aestronglyMeasurable (hae_pt.mono fun _ h ↦
        (Real.norm_of_nonneg (sq_nonneg _)).trans_le h.2)
  have hI_le : (∫ s, Z s ∂trainSampleMeasure d n nBar) ≤
      C_A * B ^ 2 / (m : ℝ) + C_Q * B ^ 2 / Real.sqrt (n : ℝ) := by
    rw [show (∫ s, Z s ∂trainSampleMeasure d n nBar) = 2 * ((∫ x, D₁ x ∂Measure.pi fun _ ↦ μInt d)
        + ∫ y, D₂ y ∂Measure.pi fun _ ↦ μBdry d) + C_A * B ^ 2 / (m : ℝ) from by
      simpa only [Z, one_mul] using hZ_exp]
    exact (add_le_add (mul_le_mul_of_nonneg_left hD_sum (by norm_num)) (le_refl _)).trans_eq
      (by dsimp only [C_Q]; ring)
  have hU_bd := dirichlet_weighted_box_U_bd hd hm hn hB hlam₁.le hlam₂.le hZ_nn hZ_int'
    hsqrtZ_int hI_le
  exact ⟨(integral_mono_ae hφ_int hU_int (hae_pt.mono fun _ h ↦ h.1)).trans hU_bd,
    (integral_mono_ae hψ_int hU_int (hae_pt.mono fun _ h ↦ h.2)).trans hU_bd⟩

/-- **Theorem 2.5 (`\label{theorem:main_D}`, scalar-bound class $V^m_{u^*_D} \times W^m_{u^*_D}$)**:
under $\bar{n} \ge n / d^2$ and $u^*_D \in \mathcal{B}^4((0, 1)^d)$, any measurable empirical
minimizer $(\hat{\phi}(s), \hat{\boldsymbol{\psi}}(s))$ over `scalarWeightBox` $\times$
`vecWeightBox` satisfies
$$\mathbb{E}_{s \sim \mathbb{P}_{\mathrm{train}}}\left[\|\hat{\phi}(s) -
u^*_D\|_{H^1(\Omega)}^2\right]
  \le C_{D,1} \frac{\|u^*_D\|_{\mathcal{B}^4(\Omega)}^2}{\sqrt{m}} +
    C_{D,2} \frac{\|u^*_D\|_{\mathcal{B}^4(\Omega)}^2}{n^{1/4}},$$
and the identical bound for
$\mathbb{E}_{s \sim \mathbb{P}_{\mathrm{train}}}\left[\|\hat{\boldsymbol{\psi}}(s) -
  \nabla u^*_D\|_{H(\mathrm{div}; \Omega)}^2\right]$. -/
theorem main_dirichlet_error_estimate {d m n nBar : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hn : 0 < n) (hnBar : 0 < nBar) (hn_le : n ≤ d ^ 2 * nBar)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {f g₂ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemBarron (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u)
    (hSol : IsDirichletClassicalSol (unitCubeOpens d) f g₂ u)
    (hf_meas : Measurable f) (hg₂_meas : Measurable g₂)
    (hf_ae : ∀ᵐ x ∂unitCubeInteriorProbMeasure d,
      |f x| ≤ barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u)
    (hg₂_ae : ∀ᵐ y ∂unitCubeBoundaryProbMeasure d,
      |g₂ y| ≤ barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u)
    {θHat : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin nBar → EuclideanSpace ℝ (Fin d)) →
      ScalarTwoLayerWeights d m}
    {ΘHat : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin nBar → EuclideanSpace ℝ (Fin d)) →
      VecTwoLayerWeights d m}
    (hθ_meas : Measurable θHat) (hΘ_meas : Measurable ΘHat)
    (hθ_mem : ∀ s, θHat s ∈ scalarWeightBox d m
      (barronNorm3 (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) u))
    (hΘ_mem : ∀ s, ΘHat s ∈ vecWeightBox d m
      (fun _ ↦ barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u))
    (hmin : ∀ s, ∀ θ ∈ scalarWeightBox d m
        (barronNorm3 (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) u),
      ∀ Θ ∈ vecWeightBox d m
        (fun _ ↦ barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u),
        empiricalLossDirichlet f g₂ lam₁ lam₂ s.1 s.2
            (evalScalarTwoLayer requ (θHat s)) (evalVecTwoLayer requ (ΘHat s)) ≤
          empiricalLossDirichlet f g₂ lam₁ lam₂ s.1 s.2
            (evalScalarTwoLayer requ θ) (evalVecTwoLayer requ Θ)) :
    let hΩb := isBounded_unitCubeOpens d
    let B := barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u
    (∫ s, ‖w1pOfContDiff1 hΩb (contDiff_one_evalScalarTwoLayer contDiff_one_requ (θHat s)) -
        hSol.c2.toW1p hΩb‖ ^ 2 ∂trainSampleMeasure d n nBar) ≤
      dirichletMainApproxConst hd lam₁ lam₂ * B ^ 2 / Real.sqrt (m : ℝ) +
        dirichletMainQuadConst hd lam₁ lam₂ * B ^ 2 / (n : ℝ) ^ (1 / 4 : ℝ) ∧
    (∫ s, ‖HDiv.ofSobolevH1VecL (sobolevH1VecOfContDiff1 hΩb
          (contDiff_one_evalVecTwoLayer_coord contDiff_one_requ (ΘHat s))) -
        HDiv.ofSobolevH1VecL (hSol.c2.gradToSobolevH1Vec hΩb)‖ ^ 2
        ∂trainSampleMeasure d n nBar) ≤
      dirichletMainApproxConst hd lam₁ lam₂ * B ^ 2 / Real.sqrt (m : ℝ) +
        dirichletMainQuadConst hd lam₁ lam₂ * B ^ 2 / (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hw : 2 * (d : ℝ) * (lam₂ / (2 * (d : ℝ))) = lam₂ := mul_div_cancel₀ _ (by positivity)
  simpa only [hw] using main_dirichlet_error_estimate_weighted_box hd hm hn hnBar hn_le hlam₁
    (div_pos hlam₂ (mul_pos zero_lt_two (Nat.cast_pos.mpr hd))) hu hSol hf_meas hg₂_meas hf_ae
    hg₂_ae (fun _ ↦ le_rfl) (by simpa only [vecReQUScalarBoundClass_def] using
      vecReQUClass_gradient_subset_vecReQUScalarBoundClass m hu)
    hθ_meas hΘ_meas hθ_mem hΘ_mem (by simpa only [hw] using hmin)

/-- **Theorem 2.5 (`\label{theorem:main_D}`, gradient-class variant
$V^m_{u^*_D} \times W^m_{\nabla u^*_D}$)**. -/
theorem main_dirichlet_error_estimate_gradClass {d m n nBar : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hn : 0 < n) (hnBar : 0 < nBar) (hn_le : n ≤ d ^ 2 * nBar)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {f g₂ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemBarron (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u)
    (hSol : IsDirichletClassicalSol (unitCubeOpens d) f g₂ u)
    (hf_meas : Measurable f) (hg₂_meas : Measurable g₂)
    (hf_ae : ∀ᵐ x ∂unitCubeInteriorProbMeasure d,
      |f x| ≤ barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u)
    (hg₂_ae : ∀ᵐ y ∂unitCubeBoundaryProbMeasure d,
      |g₂ y| ≤ barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u)
    {θHat : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin nBar → EuclideanSpace ℝ (Fin d)) →
      ScalarTwoLayerWeights d m}
    {ΘHat : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin nBar → EuclideanSpace ℝ (Fin d)) →
      VecTwoLayerWeights d m}
    (hθ_meas : Measurable θHat) (hΘ_meas : Measurable ΘHat)
    (hθ_mem : ∀ s, θHat s ∈ scalarWeightBox d m
      (barronNorm3 (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) u))
    (hΘ_mem : ∀ s, ΘHat s ∈ vecWeightBox d m
      (fun j ↦ barronNorm3 (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) (fun x ↦ ∇ u x j)))
    (hmin : ∀ s, ∀ θ ∈ scalarWeightBox d m
        (barronNorm3 (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) u),
      ∀ Θ ∈ vecWeightBox d m
        (fun j ↦ barronNorm3 (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) (fun x ↦ ∇ u x j)),
        empiricalLossDirichlet f g₂ lam₁ lam₂ s.1 s.2
            (evalScalarTwoLayer requ (θHat s)) (evalVecTwoLayer requ (ΘHat s)) ≤
          empiricalLossDirichlet f g₂ lam₁ lam₂ s.1 s.2
            (evalScalarTwoLayer requ θ) (evalVecTwoLayer requ Θ)) :
    let Ω := unitCubeOpens d
    let B := barronNorm (Ω : Set (EuclideanSpace ℝ (Fin d))) 4 u
    (∫ s, ‖w1pOfContDiff1 (isBounded_unitCubeOpens d)
          (contDiff_one_evalScalarTwoLayer contDiff_one_requ (θHat s)) -
        hSol.c2.toW1p (isBounded_unitCubeOpens d)‖ ^ 2 ∂trainSampleMeasure d n nBar) ≤
      dirichletMainApproxConst hd lam₁ lam₂ * B ^ 2 / Real.sqrt (m : ℝ) +
        dirichletMainQuadConst hd lam₁ lam₂ * B ^ 2 / (n : ℝ) ^ (1 / 4 : ℝ) ∧
    (∫ s, ‖HDiv.ofSobolevH1VecL (sobolevH1VecOfContDiff1 (isBounded_unitCubeOpens d)
          (contDiff_one_evalVecTwoLayer_coord contDiff_one_requ (ΘHat s))) -
        HDiv.ofSobolevH1VecL (hSol.c2.gradToSobolevH1Vec (isBounded_unitCubeOpens d))‖ ^ 2
        ∂trainSampleMeasure d n nBar) ≤
      dirichletMainApproxConst hd lam₁ lam₂ * B ^ 2 / Real.sqrt (m : ℝ) +
        dirichletMainQuadConst hd lam₁ lam₂ * B ^ 2 / (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hw : 2 * (d : ℝ) * (lam₂ / (2 * (d : ℝ))) = lam₂ := mul_div_cancel₀ _ (by positivity)
  have hgu := (memVecBarron_gradient_of_memBarron_add_one (Ω := unitCubeOpens d) (s := 3)
    (by norm_num) ((by norm_num : (3 : ℝ) + 1 = 4).symm ▸ hu)).2
  rw [show (3 : ℝ) + 1 = 4 by norm_num] at hgu
  simpa only [hw] using main_dirichlet_error_estimate_weighted_box hd hm hn hnBar hn_le hlam₁
    (div_pos hlam₂ (mul_pos zero_lt_two (Nat.cast_pos.mpr hd))) hu hSol hf_meas hg₂_meas hf_ae
    hg₂_ae (fun j ↦ (barronNorm_coord_le_vecBarronNorm _ 3 (∇ u) j).trans hgu)
    (by rw [vecReQUClass_def]) hθ_meas hΘ_meas hθ_mem hΘ_mem (by simpa only [hw] using hmin)

/-- **Theorem 2.5 (`\label{theorem:main_D}`, automatic $\mathcal{B}^4$ PDE data)**: when
$f = -\Delta u$ and $g_2 = u$, both $L^\infty$ bounds follow automatically from
`abs_neg_laplacian_le_barronNorm` and `abs_apply_le_barronNorm_of_mem_closure`. -/
theorem main_dirichlet_error_estimate_of_barron_data {d m n nBar : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hn : 0 < n) (hnBar : 0 < nBar) (hn_le : n ≤ d ^ 2 * nBar)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable u)
    (hu : MemBarron (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u)
    (hSol : IsDirichletClassicalSol (unitCubeOpens d) (fun x ↦ -Δ u x) u u)
    {θHat : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin nBar → EuclideanSpace ℝ (Fin d)) →
      ScalarTwoLayerWeights d m}
    {ΘHat : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin nBar → EuclideanSpace ℝ (Fin d)) →
      VecTwoLayerWeights d m}
    (hθ_meas : Measurable θHat) (hΘ_meas : Measurable ΘHat)
    (hθ_mem : ∀ s, θHat s ∈ scalarWeightBox d m
      (barronNorm3 (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) u))
    (hΘ_mem : ∀ s, ΘHat s ∈ vecWeightBox d m
      (fun _ ↦ barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u))
    (hmin : ∀ s, ∀ θ ∈ scalarWeightBox d m
        (barronNorm3 (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) u),
      ∀ Θ ∈ vecWeightBox d m
        (fun _ ↦ barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u),
        empiricalLossDirichlet (fun x ↦ -Δ u x) u lam₁ lam₂ s.1 s.2
            (evalScalarTwoLayer requ (θHat s)) (evalVecTwoLayer requ (ΘHat s)) ≤
          empiricalLossDirichlet (fun x ↦ -Δ u x) u lam₁ lam₂ s.1 s.2
            (evalScalarTwoLayer requ θ) (evalVecTwoLayer requ Θ)) :
    (∫ s, ‖w1pOfContDiff1 (isBounded_unitCubeOpens d)
          (contDiff_one_evalScalarTwoLayer contDiff_one_requ (θHat s)) -
        hSol.c2.toW1p (isBounded_unitCubeOpens d)‖ ^ 2 ∂trainSampleMeasure d n nBar) ≤
      dirichletMainApproxConst hd lam₁ lam₂ *
          barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u ^ 2 /
            Real.sqrt (m : ℝ) +
        dirichletMainQuadConst hd lam₁ lam₂ *
          barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u ^ 2 /
            (n : ℝ) ^ (1 / 4 : ℝ) ∧
    (∫ s, ‖HDiv.ofSobolevH1VecL (sobolevH1VecOfContDiff1 (isBounded_unitCubeOpens d)
          (contDiff_one_evalVecTwoLayer_coord contDiff_one_requ (ΘHat s))) -
        HDiv.ofSobolevH1VecL (hSol.c2.gradToSobolevH1Vec (isBounded_unitCubeOpens d))‖ ^ 2
        ∂trainSampleMeasure d n nBar) ≤
      dirichletMainApproxConst hd lam₁ lam₂ *
          barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u ^ 2 /
            Real.sqrt (m : ℝ) +
        dirichletMainQuadConst hd lam₁ lam₂ *
          barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u ^ 2 /
            (n : ℝ) ^ (1 / 4 : ℝ) := by
  refine main_dirichlet_error_estimate hd hm hn hnBar hn_le hlam₁ hlam₂ hu hSol
    (measurable_gradient_and_laplacian u).2.neg hu_meas ?_ ?_ hθ_meas hΘ_meas hθ_mem hΘ_mem hmin
  · rw [unitCubeInteriorProbMeasure_def]
    filter_upwards [ae_restrict_mem (unitCubeOpens d).isOpen.measurableSet] with x hx
    exact abs_neg_laplacian_le_barronNorm (by norm_num) hu hx
  · filter_upwards [ae_iff.mpr (unitCubeBoundaryProbMeasure_compl_unitClosedCube d)] with y hy
    rw [← closure_unitCubeOpens_eq d] at hy
    exact abs_apply_le_barronNorm_of_mem_closure (by norm_num) hSol.c2.continuousOn hu hy

end MainDirichletEstimate

section PlanarUnitSquareWitness

private lemma mem_unitCubeOpens_two {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    (WithLp.toLp 2 ![a, b] : RVec 2) ∈ (unitCubeOpens 2 : Set (RVec 2)) := by
  rw [SetLike.mem_coe, mem_unitCubeOpens_iff]; intro k
  change (![a, b] : Fin 2 → ℝ) k ∈ Ioo (0 : ℝ) 1; fin_cases k <;> assumption

/-- **Unconditional non-vacuity witness on $\Omega = (0, 1)^2$ (`Section 5.2`)**: exhibits both
the homogeneous Neumann benchmark solution $u^*_N(x) = \cos(\pi x_0) + \cos(\pi x_1)$ ($g_1 = 0$)
and the homogeneous Dirichlet benchmark solution $u^*_D(x) = \sin(\pi x_0)\sin(\pi x_1)$
($g_2 = 0$), proving that `uN` and `uD` belong to $\mathcal{B}^4((0, 1)^2)$ with strictly positive
Barron norms, admit measurable empirical minimizer selectors `(θHatN, ΘHatN)` and
`(θHatD, ΘHatD)`, and unconditionally satisfy both `main_neumann_error_estimate` and
`main_dirichlet_error_estimate` in $H^1 \times H(\mathrm{div})$. -/
theorem witness_main_estimates_unitSquare {m n nBar : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hnBar : 0 < nBar) (hn_le : n ≤ 2 ^ 2 * nBar) :
    let Ω := unitCubeOpens 2
    let hΩb := isBounded_unitCubeOpens 2
    let uN : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ Real.cos (Real.pi * x 0) + Real.cos (Real.pi * x 1)
    let uD : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1)
    ∃ (hSolN : IsNeumannClassicalSol Ω (fun x ↦ -Δ uN x + uN x) 0 uN)
      (hSolD : IsDirichletClassicalSol Ω (fun x ↦ -Δ uD x) 0 uD),
      MemBarron (Ω : Set (EuclideanSpace ℝ (Fin 2))) 4 uN ∧
      0 < barronNorm (Ω : Set (EuclideanSpace ℝ (Fin 2))) 4 uN ∧
      MemBarron (Ω : Set (EuclideanSpace ℝ (Fin 2))) 4 uD ∧
      0 < barronNorm (Ω : Set (EuclideanSpace ℝ (Fin 2))) 4 uD ∧
      (∃ (θHatN : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin nBar → EuclideanSpace ℝ (Fin 2)) →
          ScalarTwoLayerWeights 2 m)
        (ΘHatN : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin nBar → EuclideanSpace ℝ (Fin 2)) →
          VecTwoLayerWeights 2 m),
        Measurable θHatN ∧ Measurable ΘHatN ∧
        (∀ s, θHatN s ∈ scalarWeightBox 2 m (barronNorm3 (Ω : Set _) uN)) ∧
        (∀ s, ΘHatN s ∈ vecWeightBox 2 m (fun _ ↦ barronNorm (Ω : Set _) 4 uN)) ∧
        (∀ s, ∀ θ ∈ scalarWeightBox 2 m (barronNorm3 (Ω : Set _) uN),
          ∀ Θ ∈ vecWeightBox 2 m (fun _ ↦ barronNorm (Ω : Set _) 4 uN),
            empiricalLossNeumann (fun x ↦ -Δ uN x + uN x) (unitCubeOuterNormal 2) 0 1 1 s.1 s.2
                (evalScalarTwoLayer requ (θHatN s)) (evalVecTwoLayer requ (ΘHatN s)) ≤
              empiricalLossNeumann (fun x ↦ -Δ uN x + uN x) (unitCubeOuterNormal 2) 0 1 1 s.1 s.2
                (evalScalarTwoLayer requ θ) (evalVecTwoLayer requ Θ)) ∧
        (∫ s, ‖w1pOfContDiff1 hΩb (contDiff_one_evalScalarTwoLayer contDiff_one_requ (θHatN s)) -
            hSolN.c2.toW1p hΩb‖ ^ 2 ∂trainSampleMeasure 2 n nBar) ≤
          neumannMainApproxConst (by decide : 0 < 2) 1 1 *
            barronNorm (Ω : Set (EuclideanSpace ℝ (Fin 2))) 4 uN ^ 2 / (m : ℝ) +
          neumannMainQuadConst (by decide : 0 < 2) 1 1 *
            barronNorm (Ω : Set (EuclideanSpace ℝ (Fin 2))) 4 uN ^ 2 / Real.sqrt (n : ℝ) ∧
        (∫ s, ‖HDiv.ofSobolevH1VecL (sobolevH1VecOfContDiff1 hΩb
              (contDiff_one_evalVecTwoLayer_coord contDiff_one_requ (ΘHatN s))) -
            HDiv.ofSobolevH1VecL (hSolN.c2.gradToSobolevH1Vec hΩb)‖ ^ 2
            ∂trainSampleMeasure 2 n nBar) ≤
          neumannMainApproxConst (by decide : 0 < 2) 1 1 *
            barronNorm (Ω : Set (EuclideanSpace ℝ (Fin 2))) 4 uN ^ 2 / (m : ℝ) +
          neumannMainQuadConst (by decide : 0 < 2) 1 1 *
            barronNorm (Ω : Set (EuclideanSpace ℝ (Fin 2))) 4 uN ^ 2 / Real.sqrt (n : ℝ)) ∧
      (∃ (θHatD : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin nBar → EuclideanSpace ℝ (Fin 2)) →
          ScalarTwoLayerWeights 2 m)
        (ΘHatD : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin nBar → EuclideanSpace ℝ (Fin 2)) →
          VecTwoLayerWeights 2 m),
        Measurable θHatD ∧ Measurable ΘHatD ∧
        (∀ s, θHatD s ∈ scalarWeightBox 2 m (barronNorm3 (Ω : Set _) uD)) ∧
        (∀ s, ΘHatD s ∈ vecWeightBox 2 m (fun _ ↦ barronNorm (Ω : Set _) 4 uD)) ∧
        (∀ s, ∀ θ ∈ scalarWeightBox 2 m (barronNorm3 (Ω : Set _) uD),
          ∀ Θ ∈ vecWeightBox 2 m (fun _ ↦ barronNorm (Ω : Set _) 4 uD),
            empiricalLossDirichlet (fun x ↦ -Δ uD x) 0 1 1 s.1 s.2
                (evalScalarTwoLayer requ (θHatD s)) (evalVecTwoLayer requ (ΘHatD s)) ≤
              empiricalLossDirichlet (fun x ↦ -Δ uD x) 0 1 1 s.1 s.2
                (evalScalarTwoLayer requ θ) (evalVecTwoLayer requ Θ)) ∧
        (∫ s, ‖w1pOfContDiff1 hΩb (contDiff_one_evalScalarTwoLayer contDiff_one_requ (θHatD s)) -
            hSolD.c2.toW1p hΩb‖ ^ 2 ∂trainSampleMeasure 2 n nBar) ≤
          dirichletMainApproxConst (by decide : 0 < 2) 1 1 *
            barronNorm (Ω : Set (EuclideanSpace ℝ (Fin 2))) 4 uD ^ 2 / Real.sqrt (m : ℝ) +
          dirichletMainQuadConst (by decide : 0 < 2) 1 1 *
            barronNorm (Ω : Set (EuclideanSpace ℝ (Fin 2))) 4 uD ^ 2 / (n : ℝ) ^ (1 / 4 : ℝ) ∧
        (∫ s, ‖HDiv.ofSobolevH1VecL (sobolevH1VecOfContDiff1 hΩb
              (contDiff_one_evalVecTwoLayer_coord contDiff_one_requ (ΘHatD s))) -
            HDiv.ofSobolevH1VecL (hSolD.c2.gradToSobolevH1Vec hΩb)‖ ^ 2
            ∂trainSampleMeasure 2 n nBar) ≤
          dirichletMainApproxConst (by decide : 0 < 2) 1 1 *
            barronNorm (Ω : Set (EuclideanSpace ℝ (Fin 2))) 4 uD ^ 2 / Real.sqrt (m : ℝ) +
          dirichletMainQuadConst (by decide : 0 < 2) 1 1 *
            barronNorm (Ω : Set (EuclideanSpace ℝ (Fin 2))) 4 uD ^ 2 / (n : ℝ) ^ (1 / 4 : ℝ)) := by
  intro Ω hΩb uN uD
  have hΩ := isBoundedLipschitzDomain_unitCubeOpens Nat.zero_lt_two
  have hc0 : ContDiff ℝ (⊤ : ℕ∞) _ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hc1 : ContDiff ℝ (⊤ : ℕ∞) _ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have huN_smooth : ContDiff ℝ (⊤ : ℕ∞) uN := (Real.contDiff_cos.comp (contDiff_const.mul hc0)).add
    (Real.contDiff_cos.comp (contDiff_const.mul hc1))
  have huD_smooth : ContDiff ℝ (⊤ : ℕ∞) uD := (Real.contDiff_sin.comp (contDiff_const.mul hc0)).mul
    (Real.contDiff_sin.comp (contDiff_const.mul hc1))
  have huN4 : MemBarron _ 4 uN := ContDiff.memBarron_of_isBounded hΩb (by norm_num) huN_smooth
  have huD4 : MemBarron _ 4 uD := ContDiff.memBarron_of_isBounded hΩb (by norm_num) huD_smooth
  have hSolN : IsNeumannClassicalSol Ω (fun x ↦ -Δ uN x + uN x) 0 uN :=
    IsNeumannClassicalSol.of_pde Nat.zero_lt_two hΩ
      (.of_contDiff Ω (huN_smooth.of_le (WithTop.coe_le_coe.mpr le_top))) (fun _ _ ↦ rfl)
      ((show uN = fun x : RVec 2 ↦ ∑ k : Fin 2, Real.cos (Real.pi * x k) from
          funext fun x ↦ by simp [uN, Fin.sum_univ_two]) ▸
        inner_gradient_sum_cos_unitCubeOuterNormal_ae_eq_zero Nat.zero_lt_two)
  have hSolD : IsDirichletClassicalSol Ω (fun x ↦ -Δ uD x) 0 uD := by
    refine IsDirichletClassicalSol.of_pde Nat.zero_lt_two hΩ
      (.of_contDiff Ω (huD_smooth.of_le (WithTop.coe_le_coe.mpr le_top)))
      (fun _ _ ↦ rfl) fun y hy ↦ ?_
    have hy_box := mem_unitClosedCube_iff.mp (frontier_unitCubeOpens_subset_unitClosedCube 2 hy)
    have hy_notOpen : y ∉ (Ω : Set (RVec 2)) := by
      have hfr := hy.2; rwa [(unitCubeOpens 2).isOpen.interior_eq] at hfr
    rw [SetLike.mem_coe, mem_unitCubeOpens_iff] at hy_notOpen; push Not at hy_notOpen
    obtain ⟨k, hk⟩ := hy_notOpen
    have hk_eq : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases eq_or_lt_of_le (hy_box k).1 with h0 | hpos
    · rcases hk_eq with rfl | rfl <;> simp [uD, ← h0]
    · have h1 := le_antisymm (hy_box k).2 (hk hpos)
      rcases hk_eq with rfl | rfl <;> simp [uD, h1]
  have hBN_pos : 0 < barronNorm (Ω : Set (RVec 2)) 4 uN := by
    have huNx : 0 < uN (WithLp.toLp 2 ![1 / 4, 1 / 4]) := by
      change 0 < Real.cos (Real.pi * (![1 / 4, 1 / 4] : Fin 2 → ℝ) 0) +
        Real.cos (Real.pi * (![1 / 4, 1 / 4] : Fin 2 → ℝ) 1)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.cos_pi_div_four]; positivity
    exact (abs_pos.mpr huNx.ne').trans_le (abs_apply_le_barronNorm (by norm_num) huN4
      (mem_unitCubeOpens_two (by norm_num) (by norm_num)))
  have hBD_pos : 0 < barronNorm (Ω : Set (RVec 2)) 4 uD := by
    have huDx : 0 < uD (WithLp.toLp 2 ![1 / 2, 1 / 2]) := by
      change 0 < Real.sin (Real.pi * (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0) *
        Real.sin (Real.pi * (![1 / 2, 1 / 2] : Fin 2 → ℝ) 1)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num
    exact (abs_pos.mpr huDx.ne').trans_le (abs_apply_le_barronNorm (by norm_num) huD4
      (mem_unitCubeOpens_two (by norm_num) (by norm_num)))
  obtain ⟨θHatN, ΘHatN, hθN_meas, hΘN_meas, hθN_mem, hΘN_mem, hminN⟩ :=
    exists_measurable_isMinOn_empiricalLossNeumann_weights (m := m) (n := n) (nBar := nBar)
      contDiff_one_requ (barronNorm_nonneg (Ω : Set (RVec 2)) 3 uN)
      (fun _ ↦ barronNorm_nonneg (Ω : Set (RVec 2)) 4 uN)
      ((measurable_gradient_and_laplacian uN).2.neg.add huN_smooth.continuous.measurable)
      (measurable_unitCubeOuterNormal 2) measurable_const 1 1
  have hNeumann := main_neumann_error_estimate (d := 2) (m := m) (n := n) (nBar := nBar)
    Nat.zero_lt_two hm hn hnBar hn_le zero_lt_one zero_lt_one huN4 hSolN
    ((measurable_gradient_and_laplacian uN).2.neg.add huN_smooth.continuous.measurable)
    measurable_const (by
      rw [unitCubeInteriorProbMeasure_def]
      filter_upwards [ae_restrict_mem (unitCubeOpens 2).isOpen.measurableSet] with x hx
      exact abs_neg_laplacian_add_self_le_barronNorm (by norm_num) huN4 hx)
    (.of_forall fun _ ↦ by simp [barronNorm_nonneg _ 4 uN])
    hθN_meas hΘN_meas hθN_mem hΘN_mem hminN
  obtain ⟨θHatD, ΘHatD, hθD_meas, hΘD_meas, hθD_mem, hΘD_mem, hminD⟩ :=
    exists_measurable_isMinOn_empiricalLossDirichlet_weights (m := m) (n := n) (nBar := nBar)
      contDiff_one_requ (barronNorm_nonneg (Ω : Set (RVec 2)) 3 uD)
      (fun _ ↦ barronNorm_nonneg (Ω : Set (RVec 2)) 4 uD)
      (measurable_gradient_and_laplacian uD).2.neg measurable_const 1 1
  have hDirichlet := main_dirichlet_error_estimate (d := 2) (m := m) (n := n) (nBar := nBar)
    Nat.zero_lt_two hm hn hnBar hn_le zero_lt_one zero_lt_one huD4 hSolD
    (measurable_gradient_and_laplacian uD).2.neg measurable_const (by
      rw [unitCubeInteriorProbMeasure_def]
      filter_upwards [ae_restrict_mem (unitCubeOpens 2).isOpen.measurableSet] with x hx
      exact abs_neg_laplacian_le_barronNorm (by norm_num) huD4 hx)
    (.of_forall fun _ ↦ by simp [barronNorm_nonneg _ 4 uD])
    hθD_meas hΘD_meas hθD_mem hΘD_mem hminD
  exact ⟨hSolN, hSolD, huN4, hBN_pos, huD4, hBD_pos,
    ⟨θHatN, ΘHatN, hθN_meas, hΘN_meas, hθN_mem, hΘN_mem, hminN, hNeumann.1, hNeumann.2⟩,
    ⟨θHatD, ΘHatD, hθD_meas, hΘD_meas, hθD_mem, hΘD_mem, hminD, hDirichlet.1, hDirichlet.2⟩⟩

end PlanarUnitSquareWitness

end Papers.arxiv_2206_07474
