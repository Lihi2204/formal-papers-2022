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

/-!
# Main A Priori Error Estimate for the Neumann Problem (`arXiv:2206.07474`)

Proves Theorem 2.4: for $u^*_N \in \mathcal{B}^4((0, 1)^d)$ solving the
classical Neumann problem $-\Delta u + u = f$ in $(0, 1)^d$, $\nabla u \cdot \boldsymbol{n} = g_1$
on $\partial(0, 1)^d$, with $\bar{n} \ge n / d^2$, any measurable empirical minimizer
$(\hat{\phi}(s), \hat{\boldsymbol{\psi}}(s))$ over two-layer ReQU parameter boxes satisfies the
expected $H^1 \times H(\mathrm{div})$ rate $O(m^{-1} + n^{-1/2})$ (`main_neumann_error_estimate`,
`main_neumann_error_estimate_gradClass`, `main_neumann_error_estimate_of_barron_data`).

See `Error_MRM_SINUMv0.tex` (`arXiv:2206.07474v1`, §§2.4, 4.3)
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

section MainNeumannEstimate

private lemma neumann_quadrature_sup_bound {d m n nBar : ℕ} (hd : 0 < d)
    (hn : 0 < n) (hnBar : 0 < nBar) (hn_le : n ≤ d ^ 2 * nBar)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {f g₁ u : RVec d → ℝ} (hu : MemBarron (unitCubeOpens d : Set (RVec d)) 4 u)
    (hSol : IsNeumannClassicalSol (unitCubeOpens d) f g₁ u)
    (hf_meas : Measurable f) (hg₁_meas : Measurable g₁)
    (hf_ae : ∀ᵐ x ∂unitCubeInteriorProbMeasure d,
      |f x| ≤ barronNorm (unitCubeOpens d : Set (RVec d)) 4 u)
    (hg₁_ae : ∀ᵐ y ∂unitCubeBoundaryProbMeasure d,
      |g₁ y| ≤ barronNorm (unitCubeOpens d : Set (RVec d)) 4 u)
    {B₂ : Fin d → ℝ} (hB₂_le : ∀ j : Fin d, B₂ j ≤
      barronNorm (unitCubeOpens d : Set (RVec d)) 4 u) :
    ∃ (D₁ : (Fin n → RVec d) → ℝ) (D₂ : (Fin nBar → RVec d) → ℝ),
      Integrable D₁ (Measure.pi fun _ : Fin n ↦ μInt d) ∧
      Integrable D₂ (Measure.pi fun _ : Fin nBar ↦ μBdry d) ∧
      (∫ x, D₁ x ∂Measure.pi fun _ : Fin n ↦ μInt d) +
        (∫ y, D₂ y ∂Measure.pi fun _ : Fin nBar ↦ μBdry d) ≤
        2 * (rcLossConst d ((Real.sqrt d + 1) ^ 2) (2 * (Real.sqrt d + 1)) 2
          lam₁ (2 * (d : ℝ) * lam₂) *
          barronNorm (unitCubeOpens d : Set (RVec d)) 4 u ^ 2 / Real.sqrt (n : ℝ)) ∧
      ∀ᵐ s : (Fin n → RVec d) × (Fin nBar → RVec d) ∂trainSampleMeasure d n nBar,
        ∀ (φ : RVec d → ℝ) (hφ : φ ∈ scalarReQUClass (unitCubeOpens d : Set (RVec d)) m u)
          (ψ : RVec d → RVec d) (hψ : ψ ∈ vecNetClass d m requ B₂),
          |expectedLossNeumann hd (isBoundedLipschitzDomain_unitCubeOpens hd)
              (hSol.memLp_rhs.toLp f) (hSol.memLp_bdry.toLp g₁) lam₁ lam₂
              (w1pOfContDiff1 (isBounded_unitCubeOpens d) (contDiff_one_of_mem_scalarReQUClass hφ))
              (sobolevH1VecOfContDiff1 (isBounded_unitCubeOpens d)
                (contDiff_one_of_mem_vecNetClass hψ)) -
            empiricalLossNeumann f (unitCubeOuterNormal d) g₁
              lam₁ (2 * (d : ℝ) * lam₂) s.1 s.2 φ ψ| ≤
          (2 * (D₁ s.1 + D₂ s.2)) / 2 := by
  have := isProbabilityMeasure_unitCubeBoundaryProbMeasure hd
  let Ω := unitCubeOpens d
  let B := barronNorm (Ω : Set (RVec d)) 4 u
  let B₁ := barronNorm3 (Ω : Set (RVec d)) u
  have hB : 0 ≤ B := barronNorm_nonneg _ 4 u
  have hB₁_le : B₁ ≤ B := barronNorm_mono (by norm_num) hu
  let lam₂w := 2 * (d : ℝ) * lam₂
  have hlam₂w : 0 < lam₂w := by positivity
  let U_int := scalarWeightBox d m B₁ ×ˢ vecWeightBox d m B₂
  let ℓ_int : ScalarTwoLayerWeights d m × VecTwoLayerWeights d m → RVec d → ℝ :=
    fun p x ↦ neumannIntLossDensity f lam₁
      (evalScalarTwoLayer requ p.1) (evalVecTwoLayer requ p.2) x
  let ℓ_bdry : VecTwoLayerWeights d m → RVec d → ℝ :=
    fun Θ y ↦ neumannBdryLossDensity (unitCubeOuterNormal d) g₁ lam₂w
      (evalVecTwoLayer requ Θ) y
  let D_int : (Fin n → RVec d) → ℝ := fun xInt ↦
    sSup ((fun p ↦ |(∫ x, ℓ_int p x ∂μInt d) - empiricalExpectation xInt (ℓ_int p)|) '' U_int)
  let D_bdry : (Fin nBar → RVec d) → ℝ := fun xBdry ↦
    sSup ((fun Θ ↦ |(∫ y, ℓ_bdry Θ y ∂μBdry d) - empiricalExpectation xBdry (ℓ_bdry Θ)|) ''
      vecWeightBox d m B₂)
  have hℓ_int_im : ℓ_int '' U_int =
      neumannIntLossClass f lam₁ (scalarReQUClass (Ω : Set (RVec d)) m u)
        (vecNetClass d m requ B₂) := by
    ext h; constructor
    · rintro ⟨⟨θ, Θ⟩, ⟨hθ, hΘ⟩, rfl⟩
      exact mem_neumannIntLossClass_iff.mpr ⟨evalScalarTwoLayer requ θ,
        mem_scalarReQUClass_iff.mpr ⟨θ, hθ, rfl⟩,
        evalVecTwoLayer requ Θ, mem_vecNetClass_iff.mpr ⟨Θ, hΘ, rfl⟩, rfl⟩
    · intro hh; obtain ⟨_, hφ, _, hψ, rfl⟩ := mem_neumannIntLossClass_iff.mp hh
      obtain ⟨θ, hθ, rfl⟩ := mem_scalarReQUClass_iff.mp hφ
      obtain ⟨Θ, hΘ, rfl⟩ := mem_vecNetClass_iff.mp hψ
      exact ⟨(θ, Θ), ⟨hθ, hΘ⟩, rfl⟩
  have hℓ_bdry_im : ℓ_bdry '' vecWeightBox d m B₂ =
      neumannBdryLossClass (unitCubeOuterNormal d) g₁ lam₂w (vecNetClass d m requ B₂) := by
    ext h; constructor
    · rintro ⟨Θ, hΘ, rfl⟩
      exact mem_neumannBdryLossClass_iff.mpr ⟨evalVecTwoLayer requ Θ,
        mem_vecNetClass_iff.mpr ⟨Θ, hΘ, rfl⟩, rfl⟩
    · intro hh; obtain ⟨_, hψ, rfl⟩ := mem_neumannBdryLossClass_iff.mp hh
      obtain ⟨Θ, hΘ, rfl⟩ := mem_vecNetClass_iff.mp hψ
      exact ⟨Θ, hΘ, rfl⟩
  obtain ⟨S_i, hSi, hPi, hSi_box, hf_Si⟩ :=
    unitCube_support_of_ae (unitCubeInteriorProbMeasure_compl_unitClosedCube d) hf_meas hf_ae
  obtain ⟨S_b, hSb, hPb, hSb_box, hg₁_Sb⟩ :=
    unitCube_support_of_ae (unitCubeBoundaryProbMeasure_compl_unitClosedCube d) hg₁_meas hg₁_ae
  have hsep_int : IsSeparableMeasurableClass S_i (ℓ_int '' U_int) := by
    rw [hℓ_int_im, scalarReQUClass_def]
    exact isSeparableMeasurableClass_neumannIntLossClass contDiff_one_requ S_i hf_meas lam₁ B₁ B₂
  have hsep_bdry : IsSeparableMeasurableClass S_b (ℓ_bdry '' vecWeightBox d m B₂) := by
    rw [hℓ_bdry_im]
    exact isSeparableMeasurableClass_neumannBdryLossClass contDiff_one_requ S_b
      (measurable_unitCubeOuterNormal d) hg₁_meas lam₂w B₂
  let M_int := (d : ℝ) * ((2 + 8 * (Real.sqrt d + 1) ^ 2 +
    8 * (2 * (Real.sqrt d + 1))) * B) ^ 2 +
    lam₁ * ((1 + (2 + 8 * (Real.sqrt d + 1) ^ 2 +
      8 * (d : ℝ) * (2 * (Real.sqrt d + 1)))) * B) ^ 2
  let M_bdry := lam₂w * ((1 + (d : ℝ) * (2 + 8 * (Real.sqrt d + 1) ^ 2)) * B) ^ 2
  have hbdd_int : ∀ p ∈ U_int, ∀ x ∈ S_i, |ℓ_int p x| ≤ M_int := fun p hp x hx ↦
    bdd_neumannIntLossDensity_box hB₁_le hB₂_le hlam₁.le hSi_box hf_Si hp.1 hp.2 hx
  have hbdd_bdry : ∀ Θ ∈ vecWeightBox d m B₂, ∀ y ∈ S_b, |ℓ_bdry Θ y| ≤ M_bdry :=
    fun Θ hΘ y hy ↦ bdd_neumannBdryLossDensity_box hB₂_le hlam₂w.le hSb_box hg₁_Sb hΘ hy
  have hD1_exp : (∫ xInt, D_int xInt ∂Measure.pi fun _ : Fin n ↦ μInt d) ≤
      2 * popRademacher n (μInt d)
        (neumannIntLossClass f lam₁ (scalarReQUClass (Ω : Set (RVec d)) m u)
          (vecNetClass d m requ B₂)) := by
    rw [← hℓ_int_im]
    exact (quadrature_error_image_le hn hSi hPi U_int ℓ_int hsep_int (by positivity) hbdd_int).2
  have hD2_exp : (∫ xBdry, D_bdry xBdry ∂Measure.pi fun _ : Fin nBar ↦ μBdry d) ≤
      2 * popRademacher nBar (μBdry d)
        (neumannBdryLossClass (unitCubeOuterNormal d) g₁ lam₂w (vecNetClass d m requ B₂)) := by
    rw [← hℓ_bdry_im]
    exact (quadrature_error_image_le hnBar hSb hPb (vecWeightBox d m B₂) ℓ_bdry hsep_bdry
      (by positivity) hbdd_bdry).2
  have hrc_sum : popRademacher n (μInt d)
        (neumannIntLossClass f lam₁ (scalarReQUClass (Ω : Set (RVec d)) m u)
          (vecNetClass d m requ B₂)) +
      popRademacher nBar (μBdry d)
        (neumannBdryLossClass (unitCubeOuterNormal d) g₁ lam₂w (vecNetClass d m requ B₂)) ≤
      rcLossConst d ((Real.sqrt d + 1) ^ 2) (2 * (Real.sqrt d + 1)) 2 lam₁ lam₂w *
        B ^ 2 / Real.sqrt (n : ℝ) := by
    have h1 := popRademacher_mono n hSi hPi
      (neumannIntLossClass_mono (scalarReQUClass_subset_of_memBarron_four m hu)
        (vecNetClass_mono hB₂_le))
      (by rw [← hℓ_int_im]; exact hsep_int)
      (isSeparableMeasurableClass_neumannIntLossClass contDiff_one_requ S_i hf_meas lam₁ B
        (fun _ ↦ B))
      (M := M_int) (by positivity) fun _ hh x hx ↦ by
        obtain ⟨_, hφ, _, hψ, rfl⟩ := mem_neumannIntLossClass_iff.mp hh
        obtain ⟨θ, hθ, rfl⟩ := mem_scalarNetClass_iff.mp hφ
        obtain ⟨Θ, hΘ, rfl⟩ := mem_vecNetClass_iff.mp hψ
        exact bdd_neumannIntLossDensity_box le_rfl (fun _ ↦ le_rfl) hlam₁.le hSi_box hf_Si
          hθ hΘ hx
    have h2 := popRademacher_mono nBar hSb hPb
      (neumannBdryLossClass_mono (vecNetClass_mono hB₂_le))
      (by rw [← hℓ_bdry_im]; exact hsep_bdry)
      (isSeparableMeasurableClass_neumannBdryLossClass contDiff_one_requ S_b
        (measurable_unitCubeOuterNormal d) hg₁_meas lam₂w (fun _ ↦ B))
      (M := M_bdry) (by positivity) fun _ hh y hy ↦ by
        obtain ⟨_, hψ, rfl⟩ := mem_neumannBdryLossClass_iff.mp hh
        obtain ⟨Θ, hΘ, rfl⟩ := mem_vecNetClass_iff.mp hψ
        exact bdd_neumannBdryLossDensity_box (fun _ ↦ le_rfl) hlam₂w.le hSb_box hg₁_Sb hΘ hy
    exact (add_le_add h1 h2).trans
      (popRademacher_neumann_loss_ae_le hd hn hnBar hn_le m (isAdmissibleActivation_requ d)
        hB hlam₁.le hlam₂w.le hf_meas hf_ae hg₁_meas hg₁_ae)
  refine ⟨D_int, D_bdry,
    integrable_sup_image_discrepancy hn hSi hPi U_int ℓ_int hsep_int (by positivity) hbdd_int,
    integrable_sup_image_discrepancy hnBar hSb hPb (vecWeightBox d m B₂) ℓ_bdry hsep_bdry
      (by positivity) hbdd_bdry,
    by linarith [hD1_exp, hD2_exp, hrc_sum], ?_⟩
  filter_upwards [ae_trainSample_mem_support hd hSi hPi hSb hPb] with s ⟨hs1, hs2⟩
  have hBdd_i := bddAbove_sup_image_discrepancy hPi U_int ℓ_int hsep_int
    (by positivity) hbdd_int s.1 hs1
  have hBdd_b := bddAbove_sup_image_discrepancy hPb (vecWeightBox d m B₂) ℓ_bdry hsep_bdry
    (by positivity) hbdd_bdry s.2 hs2
  intro φ hφ ψ hψ
  obtain ⟨θ, hθ, rfl⟩ := mem_scalarReQUClass_iff.mp hφ
  obtain ⟨Θ, hΘ, rfl⟩ := mem_vecNetClass_iff.mp hψ
  have hemp : empiricalLossNeumann f (unitCubeOuterNormal d) g₁
        lam₁ (2 * (d : ℝ) * lam₂) s.1 s.2
        (evalScalarTwoLayer requ θ) (evalVecTwoLayer requ Θ) =
      empiricalExpectation s.1 (ℓ_int (θ, Θ)) + empiricalExpectation s.2 (ℓ_bdry Θ) := by
    simp only [empiricalLossNeumann_def, empiricalExpectation_def, Fintype.card_fin,
      ℓ_int, ℓ_bdry, lam₂w]
  rw [integral_expectedLossNeumann_weighted_eq hd hSol.memLp_rhs.coeFn_toLp
      hSol.memLp_bdry.coeFn_toLp lam₁ lam₂
      (contDiff_one_evalScalarTwoLayer contDiff_one_requ θ)
      (contDiff_one_evalVecTwoLayer_coord contDiff_one_requ Θ), hemp]
  have htri : |((∫ x, ℓ_int (θ, Θ) x ∂μInt d) + ∫ y, ℓ_bdry Θ y ∂μBdry d) -
      (empiricalExpectation s.1 (ℓ_int (θ, Θ)) + empiricalExpectation s.2 (ℓ_bdry Θ))| ≤
      |(∫ x, ℓ_int (θ, Θ) x ∂μInt d) - empiricalExpectation s.1 (ℓ_int (θ, Θ))| +
      |(∫ y, ℓ_bdry Θ y ∂μBdry d) - empiricalExpectation s.2 (ℓ_bdry Θ)| := by
    rw [show ((∫ x, ℓ_int (θ, Θ) x ∂μInt d) + ∫ y, ℓ_bdry Θ y ∂μBdry d) -
        (empiricalExpectation s.1 (ℓ_int (θ, Θ)) + empiricalExpectation s.2 (ℓ_bdry Θ)) =
        ((∫ x, ℓ_int (θ, Θ) x ∂μInt d) - empiricalExpectation s.1 (ℓ_int (θ, Θ))) +
        ((∫ y, ℓ_bdry Θ y ∂μBdry d) - empiricalExpectation s.2 (ℓ_bdry Θ)) by ring]
    exact abs_add_le _ _
  have hle1 : |(∫ x, ℓ_int (θ, Θ) x ∂μInt d) - empiricalExpectation s.1 (ℓ_int (θ, Θ))| ≤
      D_int s.1 := le_csSup hBdd_i ⟨(θ, Θ), ⟨hθ, hΘ⟩, rfl⟩
  have hle2 : |(∫ y, ℓ_bdry Θ y ∂μBdry d) - empiricalExpectation s.2 (ℓ_bdry Θ)| ≤
      D_bdry s.2 := le_csSup hBdd_b ⟨Θ, hΘ, rfl⟩
  linarith

/-- Explicit approximation-rate constant $C_{N,1}(d, \lambda_1, \lambda_2)$ in Theorem 2.4. -/
def neumannMainApproxConst {d : ℕ} (hd : 0 < d) (lam₁ lam₂ : ℝ) : ℝ :=
  neumannPostConst hd (isBoundedLipschitzDomain_unitCubeOpens hd) lam₁ (lam₂ / (2 * (d : ℝ))) *
    neumannLossConst hd (isBoundedLipschitzDomain_unitCubeOpens hd) lam₁ (lam₂ / (2 * (d : ℝ))) *
    ((d : ℝ) + 2) * (8 * (d : ℝ) + 32 * Real.sqrt d + 26) ^ 2

/-- Definitional expansion of `neumannMainApproxConst`. -/
theorem neumannMainApproxConst_def {d : ℕ} (hd : 0 < d) (lam₁ lam₂ : ℝ) :
    neumannMainApproxConst hd lam₁ lam₂ =
      neumannPostConst hd (isBoundedLipschitzDomain_unitCubeOpens hd) lam₁ (lam₂ / (2 * (d : ℝ))) *
        neumannLossConst hd (isBoundedLipschitzDomain_unitCubeOpens hd)
          lam₁ (lam₂ / (2 * (d : ℝ))) *
        ((d : ℝ) + 2) * (8 * (d : ℝ) + 32 * Real.sqrt d + 26) ^ 2 := by rfl

/-- Nonnegativity of `neumannMainApproxConst`. -/
theorem neumannMainApproxConst_nonneg {d : ℕ} (hd : 0 < d) (lam₁ lam₂ : ℝ) :
    0 ≤ neumannMainApproxConst hd lam₁ lam₂ := by
  rw [neumannMainApproxConst_def]
  have h1 : 0 ≤ neumannPostConst hd (isBoundedLipschitzDomain_unitCubeOpens hd)
      lam₁ (lam₂ / (2 * (d : ℝ))) :=
    (by positivity : (0 : ℝ) ≤ 6).trans (six_le_neumannPostConst _ _ _ _)
  have h2 : 0 ≤ neumannLossConst hd (isBoundedLipschitzDomain_unitCubeOpens hd)
      lam₁ (lam₂ / (2 * (d : ℝ))) :=
    zero_le_two.trans (two_le_neumannLossConst _ _ _ _)
  positivity

/-- Explicit quadrature-rate constant $C_{N,2}(d, \lambda_1, \lambda_2)$ in Theorem 2.4. -/
def neumannMainQuadConst {d : ℕ} (hd : 0 < d) (lam₁ lam₂ : ℝ) : ℝ :=
  4 * (neumannPostConst hd (isBoundedLipschitzDomain_unitCubeOpens hd)
      lam₁ (lam₂ / (2 * (d : ℝ))) *
    neumannLossConst hd (isBoundedLipschitzDomain_unitCubeOpens hd)
      lam₁ (lam₂ / (2 * (d : ℝ)))) *
    rcLossConst d ((Real.sqrt d + 1) ^ 2) (2 * (Real.sqrt d + 1)) 2 lam₁ lam₂

/-- Definitional expansion of `neumannMainQuadConst`. -/
theorem neumannMainQuadConst_def {d : ℕ} (hd : 0 < d) (lam₁ lam₂ : ℝ) :
    neumannMainQuadConst hd lam₁ lam₂ =
      4 * (neumannPostConst hd (isBoundedLipschitzDomain_unitCubeOpens hd)
          lam₁ (lam₂ / (2 * (d : ℝ))) *
        neumannLossConst hd (isBoundedLipschitzDomain_unitCubeOpens hd)
          lam₁ (lam₂ / (2 * (d : ℝ)))) *
        rcLossConst d ((Real.sqrt d + 1) ^ 2) (2 * (Real.sqrt d + 1)) 2 lam₁ lam₂ := by rfl

/-- Nonnegativity of `neumannMainQuadConst` when $\lambda_1, \lambda_2 \ge 0$. -/
theorem neumannMainQuadConst_nonneg {d : ℕ} (hd : 0 < d) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) :
    0 ≤ neumannMainQuadConst hd lam₁ lam₂ := by
  rw [neumannMainQuadConst_def]
  have h1 : 0 ≤ neumannPostConst hd (isBoundedLipschitzDomain_unitCubeOpens hd)
      lam₁ (lam₂ / (2 * (d : ℝ))) :=
    (by positivity : (0 : ℝ) ≤ 6).trans (six_le_neumannPostConst _ _ _ _)
  have h2 : 0 ≤ neumannLossConst hd (isBoundedLipschitzDomain_unitCubeOpens hd)
      lam₁ (lam₂ / (2 * (d : ℝ))) :=
    zero_le_two.trans (two_le_neumannLossConst _ _ _ _)
  have h3 := rcLossConst_nonneg d (by positivity : 0 ≤ (Real.sqrt d + 1) ^ 2)
    (by positivity : 0 ≤ 2 * (Real.sqrt d + 1)) zero_le_two hlam₁ hlam₂
  positivity

private lemma neumann_error_of_contDiff1_emp {d : ℕ} {Ω : Opens (RVec d)} (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (RVec d))) (hΩb : IsBounded (Ω : Set (RVec d)))
    {f g₁ u : RVec d → ℝ} (hu : IsNeumannClassicalSol Ω f g₁ u)
    {fLp : Lp ℝ 2 (volume.restrict (Ω : Set (RVec d)))}
    (hf_ae : (fLp : RVec d → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f)
    {g₁Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (RVec d)))}
    (hg₁_ae : (g₁Lp : RVec d → ℝ) =ᵐ[euclideanSurfaceMeasure (Ω : Set _)] g₁)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {V_fn : Set (RVec d → ℝ)} (hVne : V_fn.Nonempty)
    (hVcd : ∀ φ ∈ V_fn, ContDiff ℝ (1 : ℕ∞) φ)
    {W_fn : Set (RVec d → RVec d)} (hWne : W_fn.Nonempty)
    (hWcd : ∀ ψ ∈ W_fn, ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j))
    (Lemp_fn : (RVec d → ℝ) → (RVec d → RVec d) → ℝ)
    {φHat : RVec d → ℝ} (hφHat : φHat ∈ V_fn)
    {ψHat : RVec d → RVec d} (hψHat : ψHat ∈ W_fn)
    (hmin : ∀ φ ∈ V_fn, ∀ ψ ∈ W_fn, Lemp_fn φHat ψHat ≤ Lemp_fn φ ψ) {E₁ : ℝ}
    (hE₁ : ∀ (φ : RVec d → ℝ) (hφ : φ ∈ V_fn) (ψ : RVec d → RVec d) (hψ : ψ ∈ W_fn),
      |expectedLossNeumann hd hΩ fLp g₁Lp lam₁ lam₂
          (w1pOfContDiff1 hΩb (hVcd φ hφ)) (sobolevH1VecOfContDiff1 hΩb (hWcd ψ hψ)) -
        Lemp_fn φ ψ| ≤ E₁ / 2) :
    let uStar := hu.c2.toW1p hΩb
    let ug := hu.c2.gradToSobolevH1Vec hΩb
    let C_N := neumannPostConst hd hΩ lam₁ lam₂ * neumannLossConst hd hΩ lam₁ lam₂
    let E₂ :=
      (⨅ ψ : {ψ // ψ ∈ W_fn},
        ‖HDiv.ofSobolevH1VecL (sobolevH1VecOfContDiff1 hΩb (hWcd ψ.1 ψ.2) - ug)‖ ^ 2 +
          ‖sobolevH1VecOfContDiff1 hΩb (hWcd ψ.1 ψ.2) - ug‖ ^ 2) +
      (⨅ φ : {φ // φ ∈ V_fn}, ‖w1pOfContDiff1 hΩb (hVcd φ.1 φ.2) - uStar‖ ^ 2)
    ‖w1pOfContDiff1 hΩb (hVcd φHat hφHat) - uStar‖ ^ 2 ≤ C_N * (E₁ + E₂) ∧
      ‖HDiv.ofSobolevH1VecL (sobolevH1VecOfContDiff1 hΩb (hWcd ψHat hψHat)) -
        HDiv.ofSobolevH1VecL ug‖ ^ 2 ≤ C_N * (E₁ + E₂) := by
  classical
  intro uStar ug C_N E₂
  let toV : {φ // φ ∈ V_fn} → W1p volume Ω 2 := fun φ ↦ w1pOfContDiff1 hΩb (hVcd φ.1 φ.2)
  let toW : {ψ // ψ ∈ W_fn} → SobolevH1Vec Ω := fun ψ ↦ sobolevH1VecOfContDiff1 hΩb (hWcd ψ.1 ψ.2)
  let V : Set (W1p volume Ω 2) := range toV
  let W : Set (SobolevH1Vec Ω) := range toW
  let vHat := toV ⟨φHat, hφHat⟩; let wHat := toW ⟨ψHat, hψHat⟩
  let Lemp : W1p volume Ω 2 → SobolevH1Vec Ω → ℝ := fun v w ↦
    if v = vHat ∧ w = wHat then Lemp_fn φHat ψHat
    else if hvw : v ∈ V ∧ w ∈ W then
      Lemp_fn (Classical.choose hvw.1).1 (Classical.choose hvw.2).1
    else 0
  have hvHat_mem : vHat ∈ V := ⟨⟨φHat, hφHat⟩, rfl⟩
  have hwHat_mem : wHat ∈ W := ⟨⟨ψHat, hψHat⟩, rfl⟩
  have hL_hat : Lemp vHat wHat = Lemp_fn φHat ψHat := by simp only [Lemp, and_self, ite_true]
  have h_min' : ∀ v ∈ V, ∀ w ∈ W, Lemp vHat wHat ≤ Lemp v w := by
    intro v hv w hw; rw [hL_hat]; dsimp only [Lemp]
    split_ifs with h1 h2
    · exact le_rfl
    · exact hmin _ (Classical.choose h2.1).2 _ (Classical.choose h2.2).2
    · exact (h2 ⟨hv, hw⟩).elim
  have h_E₁' : ∀ v ∈ V, ∀ w ∈ W,
      |expectedLossNeumann hd hΩ fLp g₁Lp lam₁ lam₂ v w - Lemp v w| ≤ E₁ / 2 := by
    intro v hv w hw; dsimp only [Lemp]
    split_ifs with h1 h2
    · rcases h1 with ⟨rfl, rfl⟩; exact hE₁ φHat hφHat ψHat hψHat
    · have hv_eq : w1pOfContDiff1 hΩb
          (hVcd (Classical.choose h2.1).1 (Classical.choose h2.1).2) = v :=
        Classical.choose_spec h2.1
      have hw_eq : sobolevH1VecOfContDiff1 hΩb
          (hWcd (Classical.choose h2.2).1 (Classical.choose h2.2).2) = w :=
        Classical.choose_spec h2.2
      have hbase := hE₁ _ (Classical.choose h2.1).2 _ (Classical.choose h2.2).2
      rwa [hv_eq, hw_eq] at hbase
    · exact (h2 ⟨hv, hw⟩).elim
  have hmain := neumann_error_of_empirical hd hΩ hΩb hu hf_ae hg₁_ae hlam₁ hlam₂
    ⟨vHat, hvHat_mem⟩ ⟨wHat, hwHat_mem⟩ Lemp hvHat_mem hwHat_mem h_min' h_E₁'
  dsimp only at hmain
  have : Nonempty {ψ // ψ ∈ W_fn} := hWne.to_subtype
  have : Nonempty {φ // φ ∈ V_fn} := hVne.to_subtype
  have hW_le : sInf ((fun ψ : SobolevH1Vec Ω ↦
      ‖HDiv.ofSobolevH1VecL (ψ - ug)‖ ^ 2 + ‖ψ - ug‖ ^ 2) '' W) ≤
      ⨅ ψ : {ψ // ψ ∈ W_fn}, ‖HDiv.ofSobolevH1VecL (toW ψ - ug)‖ ^ 2 + ‖toW ψ - ug‖ ^ 2 :=
    le_ciInf fun ψ ↦ csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; positivity⟩ ⟨toW ψ, ⟨ψ, rfl⟩, rfl⟩
  have hV_le : sInf ((fun φ : W1p volume Ω 2 ↦ ‖φ - uStar‖ ^ 2) '' V) ≤
      ⨅ φ : {φ // φ ∈ V_fn}, ‖toV φ - uStar‖ ^ 2 :=
    le_ciInf fun φ ↦ csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; positivity⟩ ⟨toV φ, ⟨φ, rfl⟩, rfl⟩
  have hCN_nn : 0 ≤ C_N := mul_nonneg
    ((by positivity : (0 : ℝ) ≤ 6).trans (six_le_neumannPostConst hd hΩ lam₁ lam₂))
    (zero_le_two.trans (two_le_neumannLossConst hd hΩ lam₁ lam₂))
  have hE₂_mono :=
    mul_le_mul_of_nonneg_left (add_le_add (le_refl E₁) (add_le_add hW_le hV_le)) hCN_nn
  exact ⟨hmain.1.trans hE₂_mono, hmain.2.trans hE₂_mono⟩

private theorem main_neumann_error_estimate_weighted_box {d m n nBar : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hn : 0 < n) (hnBar : 0 < nBar) (hn_le : n ≤ d ^ 2 * nBar)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {f g₁ u : RVec d → ℝ} (hu : MemBarron (unitCubeOpens d : Set (RVec d)) 4 u)
    (hSol : IsNeumannClassicalSol (unitCubeOpens d) f g₁ u)
    (hf_meas : Measurable f) (hg₁_meas : Measurable g₁)
    (hf_ae : ∀ᵐ x ∂unitCubeInteriorProbMeasure d,
      |f x| ≤ barronNorm (unitCubeOpens d : Set (RVec d)) 4 u)
    (hg₁_ae : ∀ᵐ y ∂unitCubeBoundaryProbMeasure d,
      |g₁ y| ≤ barronNorm (unitCubeOpens d : Set (RVec d)) 4 u)
    {B₂ : Fin d → ℝ} (hB₂_le : ∀ j : Fin d, B₂ j ≤ barronNorm (unitCubeOpens d : Set (RVec d)) 4 u)
    (hW_grad : vecReQUClass (unitCubeOpens d : Set (RVec d)) m (∇ u) ⊆
      vecNetClass d m requ B₂)
    {θHat : (Fin n → RVec d) × (Fin nBar → RVec d) → ScalarTwoLayerWeights d m}
    {ΘHat : (Fin n → RVec d) × (Fin nBar → RVec d) → VecTwoLayerWeights d m}
    (hθ_meas : Measurable θHat) (hΘ_meas : Measurable ΘHat)
    (hθ_mem : ∀ s, θHat s ∈ scalarWeightBox d m
      (barronNorm3 (unitCubeOpens d : Set (RVec d)) u))
    (hΘ_mem : ∀ s, ΘHat s ∈ vecWeightBox d m B₂)
    (hmin : ∀ s, ∀ θ ∈ scalarWeightBox d m (barronNorm3 (unitCubeOpens d : Set (RVec d)) u),
      ∀ Θ ∈ vecWeightBox d m B₂,
        empiricalLossNeumann f (unitCubeOuterNormal d) g₁
            lam₁ (2 * (d : ℝ) * lam₂) s.1 s.2
            (evalScalarTwoLayer requ (θHat s)) (evalVecTwoLayer requ (ΘHat s)) ≤
          empiricalLossNeumann f (unitCubeOuterNormal d) g₁
            lam₁ (2 * (d : ℝ) * lam₂) s.1 s.2
            (evalScalarTwoLayer requ θ) (evalVecTwoLayer requ Θ)) :
    let hΩb := isBounded_unitCubeOpens d
    let B := barronNorm (unitCubeOpens d : Set (RVec d)) 4 u
    (∫ s, ‖w1pOfContDiff1 hΩb (contDiff_one_evalScalarTwoLayer contDiff_one_requ (θHat s)) -
        hSol.c2.toW1p hΩb‖ ^ 2 ∂trainSampleMeasure d n nBar) ≤
      neumannMainApproxConst hd lam₁ (2 * (d : ℝ) * lam₂) * B ^ 2 / (m : ℝ) +
        neumannMainQuadConst hd lam₁ (2 * (d : ℝ) * lam₂) * B ^ 2 / Real.sqrt (n : ℝ) ∧
    (∫ s, ‖HDiv.ofSobolevH1VecL (sobolevH1VecOfContDiff1 hΩb
          (contDiff_one_evalVecTwoLayer_coord contDiff_one_requ (ΘHat s))) -
        HDiv.ofSobolevH1VecL (hSol.c2.gradToSobolevH1Vec hΩb)‖ ^ 2
        ∂trainSampleMeasure d n nBar) ≤
      neumannMainApproxConst hd lam₁ (2 * (d : ℝ) * lam₂) * B ^ 2 / (m : ℝ) +
        neumannMainQuadConst hd lam₁ (2 * (d : ℝ) * lam₂) * B ^ 2 / Real.sqrt (n : ℝ) := by
  intro hΩb B
  let Ω := unitCubeOpens d
  let uStar := hSol.c2.toW1p hΩb; let ug := hSol.c2.gradToSobolevH1Vec hΩb
  let φHat := fun s ↦ w1pOfContDiff1 hΩb
    (contDiff_one_evalScalarTwoLayer contDiff_one_requ (θHat s))
  let ψHat := fun s ↦ sobolevH1VecOfContDiff1 hΩb
    (contDiff_one_evalVecTwoLayer_coord contDiff_one_requ (ΘHat s))
  have := isProbabilityMeasure_trainSampleMeasure hd n nBar
  let hΩ := isBoundedLipschitzDomain_unitCubeOpens hd
  obtain ⟨D₁, D₂, hD1_int, hD2_int, hD_sum, hae_quad⟩ :=
    neumann_quadrature_sup_bound hd hn hnBar hn_le hlam₁ hlam₂ hu hSol
      hf_meas hg₁_meas hf_ae hg₁_ae hB₂_le
  have hVne : (scalarReQUClass (Ω : Set (RVec d)) m u).Nonempty :=
    ⟨0, zero_mem_scalarReQUClass _ m u⟩
  have hWne : (vecNetClass d m requ B₂).Nonempty :=
    ⟨0, hW_grad (zero_mem_vecReQUClass _ m (∇ u))⟩
  let C_N := neumannPostConst hd hΩ lam₁ lam₂ * neumannLossConst hd hΩ lam₁ lam₂
  have hCN_nn : 0 ≤ C_N := mul_nonneg
    ((by positivity : (0 : ℝ) ≤ 6).trans (six_le_neumannPostConst hd hΩ lam₁ lam₂))
    (zero_le_two.trans (two_le_neumannLossConst hd hΩ lam₁ lam₂))
  let C_app := ((d : ℝ) + 2) * (8 * (d : ℝ) + 32 * Real.sqrt d + 26) ^ 2
  have hE₂_bd := (requ_approx_inf_bounds hd hm hu hSol.c2 hW_grad).1
  have hae_pt : ∀ᵐ s : (Fin n → RVec d) × (Fin nBar → RVec d) ∂trainSampleMeasure d n nBar,
      ‖φHat s - uStar‖ ^ 2 ≤ C_N * (2 * (D₁ s.1 + D₂ s.2) + C_app * B ^ 2 / (m : ℝ)) ∧
      ‖HDiv.ofSobolevH1VecL (ψHat s) - HDiv.ofSobolevH1VecL ug‖ ^ 2 ≤
        C_N * (2 * (D₁ s.1 + D₂ s.2) + C_app * B ^ 2 / (m : ℝ)) := by
    filter_upwards [hae_quad] with s hE₁
    have hnet := neumann_error_of_contDiff1_emp hd hΩ hΩb hSol
      hSol.memLp_rhs.coeFn_toLp hSol.memLp_bdry.coeFn_toLp hlam₁ hlam₂
      hVne (fun _ hφ ↦ contDiff_one_of_mem_scalarReQUClass hφ)
      hWne (fun _ hψ ↦ contDiff_one_of_mem_vecNetClass hψ)
      (fun φ ψ ↦ empiricalLossNeumann f (unitCubeOuterNormal d) g₁
        lam₁ (2 * (d : ℝ) * lam₂) s.1 s.2 φ ψ)
      (mem_scalarReQUClass_iff.mpr ⟨θHat s, hθ_mem s, rfl⟩)
      (mem_vecNetClass_iff.mpr ⟨ΘHat s, hΘ_mem s, rfl⟩)
      (fun _ hφ _ hψ ↦ by
        obtain ⟨θ, hθ, rfl⟩ := mem_scalarReQUClass_iff.mp hφ
        obtain ⟨Θ, hΘ, rfl⟩ := mem_vecNetClass_iff.mp hψ
        exact hmin s θ hθ Θ hΘ)
      hE₁
    dsimp only at hnet
    have hcomb : C_N * (2 * (D₁ s.1 + D₂ s.2) +
        ((⨅ ψ : {ψ // ψ ∈ vecNetClass d m requ B₂},
          ‖HDiv.ofSobolevH1VecL (sobolevH1VecOfContDiff1 hΩb
            (contDiff_one_of_mem_vecNetClass ψ.2) - ug)‖ ^ 2 +
          ‖sobolevH1VecOfContDiff1 hΩb (contDiff_one_of_mem_vecNetClass ψ.2) - ug‖ ^ 2) +
        (⨅ φ : {φ // φ ∈ scalarReQUClass (Ω : Set (RVec d)) m u},
          ‖w1pOfContDiff1 hΩb (contDiff_one_of_mem_scalarReQUClass φ.2) - uStar‖ ^ 2))) ≤
        C_N * (2 * (D₁ s.1 + D₂ s.2) + C_app * B ^ 2 / (m : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hE₂_bd) hCN_nn
    exact ⟨hnet.1.trans hcomb, hnet.2.trans hcomb⟩
  obtain ⟨hU_int, hU_eq⟩ := integral_trainSample_linear_bound hd hD1_int hD2_int
    C_N (C_app * B ^ 2 / (m : ℝ))
  have hφ_int : Integrable (fun s ↦ ‖φHat s - uStar‖ ^ 2) (trainSampleMeasure d n nBar) :=
    hU_int.mono' ((measurable_w1p_evalScalarTwoLayer_sub_norm_sq hΩb uStar).comp
      hθ_meas).aestronglyMeasurable
      (hae_pt.mono fun s hs ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hs.1)
  have hψ_int : Integrable
      (fun s ↦ ‖HDiv.ofSobolevH1VecL (ψHat s) - HDiv.ofSobolevH1VecL ug‖ ^ 2)
      (trainSampleMeasure d n nBar) :=
    hU_int.mono' ((measurable_hdiv_evalVecTwoLayer_sub_norm_sq hΩb ug).comp
      hΘ_meas).aestronglyMeasurable
      (hae_pt.mono fun s hs ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hs.2)
  have hU_bd : (∫ s, C_N * (2 * (D₁ s.1 + D₂ s.2) + C_app * B ^ 2 / (m : ℝ))
        ∂trainSampleMeasure d n nBar) ≤
      neumannMainApproxConst hd lam₁ (2 * (d : ℝ) * lam₂) * B ^ 2 / (m : ℝ) +
        neumannMainQuadConst hd lam₁ (2 * (d : ℝ) * lam₂) * B ^ 2 / Real.sqrt (n : ℝ) := by
    rw [hU_eq]
    have hd_ne : 2 * (d : ℝ) ≠ 0 := by positivity
    refine (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left hD_sum zero_le_two) (C_app * B ^ 2 / (m : ℝ)))
      hCN_nn).trans_eq ?_
    rw [neumannMainApproxConst_def, neumannMainQuadConst_def, mul_div_cancel_left₀ _ hd_ne]
    dsimp only [C_N, C_app, hΩ]
    ring
  exact ⟨(integral_mono_ae hφ_int hU_int (hae_pt.mono fun _ h ↦ h.1)).trans hU_bd,
    (integral_mono_ae hψ_int hU_int (hae_pt.mono fun _ h ↦ h.2)).trans hU_bd⟩

/-- **Theorem 2.4 (`\label{theorem:main_N}`, scalar-bound class $V^m_{u^*_N} \times W^m_{u^*_N}$)**:
under $\bar{n} \ge n / d^2$ and $u^*_N \in \mathcal{B}^4((0, 1)^d)$, any measurable empirical
minimizer $(\hat{\phi}(s), \hat{\boldsymbol{\psi}}(s))$ over `scalarWeightBox` $\times$
`vecWeightBox` satisfies
$$\mathbb{E}_{s \sim \mathbb{P}_{\mathrm{train}}}\left[\|\hat{\phi}(s) -
u^*_N\|_{H^1(\Omega)}^2\right]
  \le C_{N,1} \frac{\|u^*_N\|_{\mathcal{B}^4(\Omega)}^2}{m} +
    C_{N,2} \frac{\|u^*_N\|_{\mathcal{B}^4(\Omega)}^2}{\sqrt{n}},$$
and the identical bound for
$\mathbb{E}_{s \sim \mathbb{P}_{\mathrm{train}}}\left[\|\hat{\boldsymbol{\psi}}(s) -
  \nabla u^*_N\|_{H(\mathrm{div}; \Omega)}^2\right]$. -/
theorem main_neumann_error_estimate {d m n nBar : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hn : 0 < n) (hnBar : 0 < nBar) (hn_le : n ≤ d ^ 2 * nBar)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {f g₁ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemBarron (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u)
    (hSol : IsNeumannClassicalSol (unitCubeOpens d) f g₁ u)
    (hf_meas : Measurable f) (hg₁_meas : Measurable g₁)
    (hf_ae : ∀ᵐ x ∂unitCubeInteriorProbMeasure d,
      |f x| ≤ barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u)
    (hg₁_ae : ∀ᵐ y ∂unitCubeBoundaryProbMeasure d,
      |g₁ y| ≤ barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u)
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
        empiricalLossNeumann f (unitCubeOuterNormal d) g₁ lam₁ lam₂ s.1 s.2
            (evalScalarTwoLayer requ (θHat s)) (evalVecTwoLayer requ (ΘHat s)) ≤
          empiricalLossNeumann f (unitCubeOuterNormal d) g₁ lam₁ lam₂ s.1 s.2
            (evalScalarTwoLayer requ θ) (evalVecTwoLayer requ Θ)) :
    let Ω := unitCubeOpens d
    let hΩb := isBounded_unitCubeOpens d
    let B := barronNorm (Ω : Set (EuclideanSpace ℝ (Fin d))) 4 u
    let uStar := hSol.c2.toW1p hΩb
    let ug := hSol.c2.gradToSobolevH1Vec hΩb
    let φHat := fun s ↦ w1pOfContDiff1 hΩb
      (contDiff_one_evalScalarTwoLayer contDiff_one_requ (θHat s))
    let ψHat := fun s ↦ sobolevH1VecOfContDiff1 hΩb
      (contDiff_one_evalVecTwoLayer_coord contDiff_one_requ (ΘHat s))
    (∫ s, ‖φHat s - uStar‖ ^ 2 ∂trainSampleMeasure d n nBar) ≤
      neumannMainApproxConst hd lam₁ lam₂ * B ^ 2 / (m : ℝ) +
        neumannMainQuadConst hd lam₁ lam₂ * B ^ 2 / Real.sqrt (n : ℝ) ∧
    (∫ s, ‖HDiv.ofSobolevH1VecL (ψHat s) - HDiv.ofSobolevH1VecL ug‖ ^ 2
        ∂trainSampleMeasure d n nBar) ≤
      neumannMainApproxConst hd lam₁ lam₂ * B ^ 2 / (m : ℝ) +
        neumannMainQuadConst hd lam₁ lam₂ * B ^ 2 / Real.sqrt (n : ℝ) := by
  have hd_ne : 2 * (d : ℝ) ≠ 0 := by positivity
  have hlam₂' : 0 < lam₂ / (2 * (d : ℝ)) := div_pos hlam₂ (by positivity)
  have hw : 2 * (d : ℝ) * (lam₂ / (2 * (d : ℝ))) = lam₂ := mul_div_cancel₀ _ hd_ne
  simpa only [hw] using main_neumann_error_estimate_weighted_box hd hm hn hnBar hn_le
    hlam₁ hlam₂' hu hSol hf_meas hg₁_meas hf_ae hg₁_ae (fun _ ↦ le_rfl)
    (by simpa only [vecReQUScalarBoundClass_def] using
      vecReQUClass_gradient_subset_vecReQUScalarBoundClass m hu)
    hθ_meas hΘ_meas hθ_mem hΘ_mem (by simpa only [hw] using hmin)

/-- **Theorem 2.4 (`\label{theorem:main_N}`, gradient-class variant
$V^m_{u^*_N} \times W^m_{\nabla u^*_N}$)**. -/
theorem main_neumann_error_estimate_gradClass {d m n nBar : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hn : 0 < n) (hnBar : 0 < nBar) (hn_le : n ≤ d ^ 2 * nBar)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {f g₁ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemBarron (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u)
    (hSol : IsNeumannClassicalSol (unitCubeOpens d) f g₁ u)
    (hf_meas : Measurable f) (hg₁_meas : Measurable g₁)
    (hf_ae : ∀ᵐ x ∂unitCubeInteriorProbMeasure d,
      |f x| ≤ barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u)
    (hg₁_ae : ∀ᵐ y ∂unitCubeBoundaryProbMeasure d,
      |g₁ y| ≤ barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u)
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
        empiricalLossNeumann f (unitCubeOuterNormal d) g₁ lam₁ lam₂ s.1 s.2
            (evalScalarTwoLayer requ (θHat s)) (evalVecTwoLayer requ (ΘHat s)) ≤
          empiricalLossNeumann f (unitCubeOuterNormal d) g₁ lam₁ lam₂ s.1 s.2
            (evalScalarTwoLayer requ θ) (evalVecTwoLayer requ Θ)) :
    (∫ s, ‖w1pOfContDiff1 (isBounded_unitCubeOpens d)
          (contDiff_one_evalScalarTwoLayer contDiff_one_requ (θHat s)) -
        hSol.c2.toW1p (isBounded_unitCubeOpens d)‖ ^ 2 ∂trainSampleMeasure d n nBar) ≤
      neumannMainApproxConst hd lam₁ lam₂ *
          barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u ^ 2 / (m : ℝ) +
        neumannMainQuadConst hd lam₁ lam₂ *
          barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u ^ 2 /
            Real.sqrt (n : ℝ) ∧
    (∫ s, ‖HDiv.ofSobolevH1VecL (sobolevH1VecOfContDiff1 (isBounded_unitCubeOpens d)
          (contDiff_one_evalVecTwoLayer_coord contDiff_one_requ (ΘHat s))) -
        HDiv.ofSobolevH1VecL (hSol.c2.gradToSobolevH1Vec (isBounded_unitCubeOpens d))‖ ^ 2
        ∂trainSampleMeasure d n nBar) ≤
      neumannMainApproxConst hd lam₁ lam₂ *
          barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u ^ 2 / (m : ℝ) +
        neumannMainQuadConst hd lam₁ lam₂ *
          barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u ^ 2 /
            Real.sqrt (n : ℝ) := by
  have hd_ne : 2 * (d : ℝ) ≠ 0 := by positivity
  have hlam₂' : 0 < lam₂ / (2 * (d : ℝ)) := div_pos hlam₂ (by positivity)
  have hw : 2 * (d : ℝ) * (lam₂ / (2 * (d : ℝ))) = lam₂ := mul_div_cancel₀ _ hd_ne
  have hgu := (memVecBarron_gradient_of_memBarron_add_one (Ω := unitCubeOpens d) (s := 3)
    (by norm_num) ((by norm_num : (3 : ℝ) + 1 = 4).symm ▸ hu)).2
  rw [show (3 : ℝ) + 1 = 4 by norm_num] at hgu
  simpa only [hw] using main_neumann_error_estimate_weighted_box hd hm hn hnBar hn_le
    hlam₁ hlam₂' hu hSol hf_meas hg₁_meas hf_ae hg₁_ae
    (fun j ↦ (barronNorm_coord_le_vecBarronNorm _ 3 (∇ u) j).trans hgu)
    (by rw [vecReQUClass_def]) hθ_meas hΘ_meas hθ_mem hΘ_mem (by simpa only [hw] using hmin)

/-- **Theorem 2.4 (`\label{theorem:main_N}`, automatic $\mathcal{B}^4$ PDE data)**: when
$f = -\Delta u + u$ and $g_1 = \langle \nabla u, \boldsymbol{n} \rangle$, both $L^\infty$ bounds
follow automatically from `abs_neg_laplacian_add_self_le_barronNorm` and
`abs_inner_gradient_le_barronNorm_four_of_mem_closure`. -/
theorem main_neumann_error_estimate_of_barron_data {d m n nBar : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hn : 0 < n) (hnBar : 0 < nBar) (hn_le : n ≤ d ^ 2 * nBar)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable u)
    (hu : MemBarron (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u)
    (hSol : IsNeumannClassicalSol (unitCubeOpens d)
      (fun x ↦ -Δ u x + u x) (fun y ↦ ⟪∇ u y, unitCubeOuterNormal d y⟫_ℝ) u)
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
        empiricalLossNeumann (fun x ↦ -Δ u x + u x) (unitCubeOuterNormal d)
            (fun y ↦ ⟪∇ u y, unitCubeOuterNormal d y⟫_ℝ) lam₁ lam₂ s.1 s.2
            (evalScalarTwoLayer requ (θHat s)) (evalVecTwoLayer requ (ΘHat s)) ≤
          empiricalLossNeumann (fun x ↦ -Δ u x + u x) (unitCubeOuterNormal d)
            (fun y ↦ ⟪∇ u y, unitCubeOuterNormal d y⟫_ℝ) lam₁ lam₂ s.1 s.2
            (evalScalarTwoLayer requ θ) (evalVecTwoLayer requ Θ)) :
    let hΩb := isBounded_unitCubeOpens d
    let B := barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u
    (∫ s, ‖w1pOfContDiff1 hΩb (contDiff_one_evalScalarTwoLayer contDiff_one_requ (θHat s)) -
        hSol.c2.toW1p hΩb‖ ^ 2 ∂trainSampleMeasure d n nBar) ≤
      neumannMainApproxConst hd lam₁ lam₂ * B ^ 2 / (m : ℝ) +
        neumannMainQuadConst hd lam₁ lam₂ * B ^ 2 / Real.sqrt (n : ℝ) ∧
    (∫ s, ‖HDiv.ofSobolevH1VecL (sobolevH1VecOfContDiff1 hΩb
          (contDiff_one_evalVecTwoLayer_coord contDiff_one_requ (ΘHat s))) -
        HDiv.ofSobolevH1VecL (hSol.c2.gradToSobolevH1Vec hΩb)‖ ^ 2
        ∂trainSampleMeasure d n nBar) ≤
      neumannMainApproxConst hd lam₁ lam₂ * B ^ 2 / (m : ℝ) +
        neumannMainQuadConst hd lam₁ lam₂ * B ^ 2 / Real.sqrt (n : ℝ) := by
  obtain ⟨hgrad_meas, hlap_meas⟩ := measurable_gradient_and_laplacian u
  have hg₁_meas : Measurable (fun y ↦ ⟪∇ u y, unitCubeOuterNormal d y⟫_ℝ) :=
    continuous_inner.measurable.comp (hgrad_meas.prodMk (measurable_unitCubeOuterNormal d))
  have hf_ae : ∀ᵐ x ∂unitCubeInteriorProbMeasure d,
      |-Δ u x + u x| ≤ barronNorm (unitCubeOpens d : Set (RVec d)) 4 u := by
    rw [unitCubeInteriorProbMeasure_def]
    filter_upwards [ae_restrict_mem (unitCubeOpens d).isOpen.measurableSet] with x hx
    exact abs_neg_laplacian_add_self_le_barronNorm (by norm_num) hu hx
  have hg₁_ae : ∀ᵐ y ∂unitCubeBoundaryProbMeasure d,
      |⟪∇ u y, unitCubeOuterNormal d y⟫_ℝ| ≤
        barronNorm (unitCubeOpens d : Set (RVec d)) 4 u := by
    filter_upwards [ae_iff.mpr (unitCubeBoundaryProbMeasure_compl_unitClosedCube d)] with y hy
    rw [← closure_unitCubeOpens_eq d] at hy
    exact abs_inner_gradient_le_barronNorm_four_of_mem_closure hSol.c2.continuousOn_gradient hu hy
      (norm_unitCubeOuterNormal_le_one d y)
  exact main_neumann_error_estimate hd hm hn hnBar hn_le hlam₁ hlam₂ hu hSol
    (hlap_meas.neg.add hu_meas) hg₁_meas hf_ae hg₁_ae hθ_meas hΘ_meas hθ_mem hΘ_mem hmin

end MainNeumannEstimate

end Papers.arxiv_2206_07474
