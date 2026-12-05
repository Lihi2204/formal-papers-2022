module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihua Fan, Pengfei Zhang, Yingfei Gu,
   "Generalized Real-space Chern Number Formula and Entanglement Hamiltonian", arXiv:2211.04510
   (v1), https://arxiv.org/abs/2211.04510, DOI: https://doi.org/10.21468/SciPostPhys.15.6.249.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04510.SectorInvariance
public import Papers.arxiv_2211_04510.SlowVaryingDiag
import Papers.arxiv_2211_04510.ExpDecayOperators

/-!
# Smooth Ramp Commutator Formula (Appendix B, Eqs. B.4–B.5)

Proves regulator-scale independence of the smooth half-space ramp commutator trace:
$2\pi i \,\mathrm{Tr}[P \Pi_x^{\Delta x} P, P \Pi_y^{\Delta y} P] =
4\pi i \,\mathrm{Tr}[P A P, P B P] = \nu(P)$ for any $\Delta x, \Delta y > 0$.

## Main declarations

- `smoothRamp_commutator_eq_chern`: trace invariance under smooth ramp regularization
  (Eqs. B.4–B.5).

## Source correspondence

`main.tex`, Appendix B,
Eqs. B.4–B.5.
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace lp

namespace Papers.arxiv_2211_04510

section TraceClassLocalization

private lemma operatorTrace_spatialProj_diag_comm_eq_zero {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) {U V : Set (ℤ × ℤ)} {C₀ : ℝ}
    (hsep : ∀ a ∈ U, ∀ b ∈ V, latNorm a + latNorm b - C₀ ≤ latDist a b)
    {w : ℝ × ℝ → ℝ} (hw : ∃ M : ℝ, ∀ p : ℝ × ℝ, |w p| ≤ M) :
    (P.op * spatialProj U * P.op * diagMulOp w * spatialProj V * P.op -
      P.op * diagMulOp w * spatialProj V * P.op * spatialProj U * P.op).operatorTrace = 0 := by
  classical
  have hdiag_V : (diagMulOp w : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) *
      spatialProj V = spatialProj V * diagMulOp w := by
    ext ψ j; by_cases hj : j.1 ∈ V <;> simp [diagMulOp_apply hw, spatialProj_apply, hj]
  have hUV : IsTraceClassOp
      ((spatialProj U : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) *
        P.op * spatialProj V) :=
    isTraceClassOp_spatialProj_mul_of_sep P hsep
  have hVU : IsTraceClassOp
      ((spatialProj V : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) *
        P.op * spatialProj U) :=
    isTraceClassOp_spatialProj_mul_of_sep P (C₀ := C₀) fun b hb a ha ↦ by
      rw [latDist_comm, add_comm]; exact hsep a ha b hb
  have h1_tc : IsTraceClassOp
      (P.op * spatialProj U * P.op * diagMulOp w * spatialProj V * P.op) := by
    have hrew : P.op * spatialProj U * P.op * diagMulOp w * spatialProj V * P.op =
        (P.op * (spatialProj U * P.op * spatialProj V)) * (diagMulOp w * P.op) := by
      calc P.op * spatialProj U * P.op * diagMulOp w * spatialProj V * P.op
          = P.op * spatialProj U * P.op * (diagMulOp w * spatialProj V) * P.op := by
            simp only [mul_assoc]
        _ = P.op * spatialProj U * P.op * (spatialProj V * diagMulOp w) * P.op := by
            rw [hdiag_V]
        _ = (P.op * (spatialProj U * P.op * spatialProj V)) * (diagMulOp w * P.op) := by
            simp only [mul_assoc]
    rw [hrew]
    exact (hUV.mul_left P.op).mul_right (diagMulOp w * P.op)
  have h2_tc : IsTraceClassOp
      (P.op * diagMulOp w * spatialProj V * P.op * spatialProj U * P.op) := by
    have hrew : P.op * diagMulOp w * spatialProj V * P.op * spatialProj U * P.op =
        ((P.op * diagMulOp w) * (spatialProj V * P.op * spatialProj U)) * P.op := by
      simp only [mul_assoc]
    rw [hrew]
    exact (hVU.mul_left (P.op * diagMulOp w)).mul_right P.op
  rw [operatorTrace_sub h1_tc h2_tc, sub_eq_zero]
  set T₁ : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
    spatialProj U * P.op * spatialProj V
  set T₂ : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
    spatialProj V * P.op * spatialProj U
  have htr1 : (P.op * spatialProj U * P.op * diagMulOp w * spatialProj V * P.op).operatorTrace =
      (T₁ * (diagMulOp w * P.op)).operatorTrace := by
    have hassoc : P.op * spatialProj U * P.op * diagMulOp w * spatialProj V * P.op =
        (P.op * T₁) * (diagMulOp w * P.op) := by
      calc P.op * spatialProj U * P.op * diagMulOp w * spatialProj V * P.op
          = P.op * spatialProj U * P.op * (diagMulOp w * spatialProj V) * P.op := by
            simp only [mul_assoc]
        _ = P.op * spatialProj U * P.op * (spatialProj V * diagMulOp w) * P.op := by
            rw [hdiag_V]
        _ = (P.op * T₁) * (diagMulOp w * P.op) := by simp only [T₁, mul_assoc]
    have h1 : (P.op * T₁) * (diagMulOp w * P.op) =
        P.op * (T₁ * (diagMulOp w * P.op)) := by simp only [mul_assoc]
    rw [hassoc, h1, operatorTrace_mul_comm (hUV.mul_right (diagMulOp w * P.op)) P.op]
    congr 1; simp only [mul_assoc, P.isIdempotent]
  have htr2 : (P.op * diagMulOp w * spatialProj V * P.op * spatialProj U * P.op).operatorTrace =
      (T₂ * (P.op * diagMulOp w)).operatorTrace := by
    have hassoc : P.op * diagMulOp w * spatialProj V * P.op * spatialProj U * P.op =
        ((P.op * diagMulOp w * T₂) * P.op) := by simp only [T₂, mul_assoc]
    rw [hassoc, ← operatorTrace_mul_comm ((hVU.mul_left (P.op * diagMulOp w))) P.op]
    have hassoc2 : P.op * (P.op * diagMulOp w * T₂) = (P.op * diagMulOp w) * T₂ := by
      rw [← mul_assoc P.op, ← mul_assoc P.op, P.isIdempotent, mul_assoc]
    rw [hassoc2, operatorTrace_mul_comm hVU (P.op * diagMulOp w)]
  rw [htr1, htr2,
    ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      ((isTraceClassOp_def (T₁ * (diagMulOp w * P.op))).mp (hUV.mul_right (diagMulOp w * P.op)))
      (siteHilbertBasis σ),
    ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      ((isTraceClassOp_def (T₂ * (P.op * diagMulOp w))).mp (hVU.mul_right (P.op * diagMulOp w)))
      (siteHilbertBasis σ)]
  simp only [siteHilbertBasis_apply]
  have ⟨M, hM⟩ := hw
  let F : LatticeSite σ → LatticeSite σ → ℂ := fun j k ↦
    if j.1 ∈ U ∧ k.1 ∈ V then
      ⟪siteBasis j, P.op (siteBasis k)⟫_ℂ *
        (w ((k.1.1 : ℝ), (k.1.2 : ℝ)) : ℂ) * ⟪siteBasis k, P.op (siteBasis j)⟫_ℂ
    else 0
  have hF_sum : Summable (Function.uncurry F) := by
    refine ((summable_matrix_spatialProj_mul_of_sep P hsep).mul_left
      (|M| * P.decayConst)).of_norm_bounded fun ⟨j, k⟩ ↦ ?_
    dsimp only [Function.uncurry, F]
    rw [inner_spatialProj_mul_siteBasis]
    split_ifs with hjk
    · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hPkj : ‖⟪siteBasis k, P.op (siteBasis j)⟫_ℂ‖ ≤ P.decayConst :=
        (P.decay k j).trans (mul_le_of_le_one_right P.decayConst_pos.le
          (Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (latDist_nonneg _ _))
              P.corrLength_pos.le)))
      calc ‖⟪siteBasis j, P.op (siteBasis k)⟫_ℂ‖ * |w (k.1.1, k.1.2)| *
              ‖⟪siteBasis k, P.op (siteBasis j)⟫_ℂ‖
          ≤ ‖⟪siteBasis j, P.op (siteBasis k)⟫_ℂ‖ * (|M| * P.decayConst) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul ((hM _).trans (le_abs_self M)) hPkj (norm_nonneg _) (abs_nonneg M))
              (norm_nonneg _)
        _ = |M| * P.decayConst * ‖⟪siteBasis j, P.op (siteBasis k)⟫_ℂ‖ := by ring
    · simp only [norm_zero, mul_zero, le_rfl]
  have hrow1 : ∀ j : LatticeSite σ,
      ⟪siteBasis j, ((T₁ * (diagMulOp w * P.op) :
        SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (siteBasis j))⟫_ℂ =
        ∑' k : LatticeSite σ, F j k := by
    intro j
    have hmap :=
      (((siteHilbertBasis σ).hasSum_repr
        (((diagMulOp w * P.op : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
          (siteBasis j)))).mapL T₁).mapL (innerSL ℂ (siteBasis j))
    change (innerSL ℂ (siteBasis j))
        (T₁ ((diagMulOp w * P.op : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
          (siteBasis j))) = _
    rw [← hmap.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    have hk_coeff : (siteHilbertBasis σ).repr
        (((diagMulOp w * P.op : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
          (siteBasis j))) k =
        (w ((k.1.1 : ℝ), (k.1.2 : ℝ)) : ℂ) * ⟪siteBasis k, P.op (siteBasis j)⟫_ℂ := by
      rw [(siteHilbertBasis σ).repr_apply_apply, siteHilbertBasis_apply]
      change ⟪siteBasis k, diagMulOp w (P.op (siteBasis j))⟫_ℂ = _
      have hadj : ⟪siteBasis k, diagMulOp w (P.op (siteBasis j))⟫_ℂ =
          ⟪diagMulOp w (siteBasis k), P.op (siteBasis j)⟫_ℂ :=
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (diagMulOp_isSelfAdjoint w) _ _).symm
      rw [hadj, diagMulOp_siteBasis hw k, inner_smul_left, Complex.conj_ofReal]
    rw [hk_coeff, siteHilbertBasis_apply, map_smul, map_smul, innerSL_apply_apply, smul_eq_mul]
    change (w (k.1.1, k.1.2) : ℂ) * ⟪siteBasis k, P.op (siteBasis j)⟫_ℂ *
      ⟪siteBasis j, T₁ (siteBasis k)⟫_ℂ = F j k
    dsimp only [T₁]; rw [inner_spatialProj_mul_siteBasis]; dsimp only [F]; split_ifs <;> ring
  have hrow2 : ∀ k : LatticeSite σ,
      ⟪siteBasis k, ((T₂ * (P.op * diagMulOp w) :
        SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (siteBasis k))⟫_ℂ =
        ∑' j : LatticeSite σ, F j k := by
    intro k
    have hmap :=
      (((siteHilbertBasis σ).hasSum_repr
        (((P.op * diagMulOp w : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
          (siteBasis k)))).mapL T₂).mapL (innerSL ℂ (siteBasis k))
    change (innerSL ℂ (siteBasis k))
        (T₂ ((P.op * diagMulOp w : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
          (siteBasis k))) = _
    rw [← hmap.tsum_eq]
    refine tsum_congr fun j ↦ ?_
    have hj_coeff : (siteHilbertBasis σ).repr
        (((P.op * diagMulOp w : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
          (siteBasis k))) j =
        (w ((k.1.1 : ℝ), (k.1.2 : ℝ)) : ℂ) * ⟪siteBasis j, P.op (siteBasis k)⟫_ℂ := by
      rw [(siteHilbertBasis σ).repr_apply_apply, siteHilbertBasis_apply]
      change ⟪siteBasis j, P.op (diagMulOp w (siteBasis k))⟫_ℂ = _
      rw [diagMulOp_siteBasis hw k, map_smul, inner_smul_right]
    rw [hj_coeff, siteHilbertBasis_apply, map_smul, map_smul, innerSL_apply_apply, smul_eq_mul]
    change (w (k.1.1, k.1.2) : ℂ) * ⟪siteBasis j, P.op (siteBasis k)⟫_ℂ *
      ⟪siteBasis k, T₂ (siteBasis j)⟫_ℂ = F j k
    dsimp only [T₂]; rw [inner_spatialProj_mul_siteBasis]; dsimp only [F]
    split_ifs with h1 h2 h3
    · ring
    · exact absurd ⟨h1.2, h1.1⟩ h2
    · exact absurd ⟨h3.2, h3.1⟩ h1
    · rw [mul_zero]
  change (∑' j : LatticeSite σ, ⟪siteBasis j, ((T₁ * (diagMulOp w * P.op) :
      SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (siteBasis j))⟫_ℂ) =
    ∑' k : LatticeSite σ, ⟪siteBasis k, ((T₂ * (P.op * diagMulOp w) :
      SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (siteBasis k))⟫_ℂ
  simp_rw [hrow1, hrow2]
  exact hF_sum.tsum_comm.symm

private lemma operatorTrace_strip_halfplane_comm_zero {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) {S Hpos Hneg : Set (ℤ × ℤ)} {C₀ : ℝ}
    (hH_disj : Disjoint Hpos Hneg) (hH_univ : Hpos ∪ Hneg = Set.univ)
    (hsep1 : ∀ a ∈ S ∩ Hpos, ∀ b ∈ Hneg, latNorm a + latNorm b - C₀ ≤ latDist a b)
    (hsep2 : ∀ a ∈ S ∩ Hneg, ∀ b ∈ Hpos, latNorm a + latNorm b - C₀ ≤ latDist a b)
    {w : ℝ × ℝ → ℝ} (hw : ∃ M : ℝ, ∀ p : ℝ × ℝ, |w p| ≤ M) :
    IsTraceClassOp (P.op * (spatialProj S * diagMulOp w) * P.op * spatialProj Hpos * P.op -
      P.op * spatialProj Hpos * P.op * (spatialProj S * diagMulOp w) * P.op) ∧
    (P.op * (spatialProj S * diagMulOp w) * P.op * spatialProj Hpos * P.op -
      P.op * spatialProj Hpos * P.op * (spatialProj S * diagMulOp w) * P.op).operatorTrace = 0 := by
  have hdiag_sp : ∀ U : Set (ℤ × ℤ),
      (diagMulOp w : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) * spatialProj U =
        spatialProj U * diagMulOp w := by
    intro U; ext ψ j; by_cases hj : j.1 ∈ U <;> simp [diagMulOp_apply hw, spatialProj_apply, hj]
  have hH_sum : spatialProj Hpos + spatialProj Hneg =
      (1 : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) := by
    rw [← spatialProj_union_of_disjoint hH_disj, hH_univ, spatialProj_univ]
  have hHpos_eq : (spatialProj Hpos : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      1 - spatialProj Hneg := eq_sub_of_add_eq hH_sum
  have hS_split : (spatialProj S : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) *
      diagMulOp w =
      diagMulOp w * spatialProj (S ∩ Hpos) + diagMulOp w * spatialProj (S ∩ Hneg) := by
    have hdisj_sub : Disjoint (S ∩ Hpos) (S ∩ Hneg) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp hH_disj h1.2 h2.2
    rw [← hdiag_sp S, ← mul_add, ← spatialProj_union_of_disjoint hdisj_sub]
    congr 2; rw [← Set.inter_union_distrib_left, hH_univ, Set.inter_univ]
  have h1_part : P.op * (diagMulOp w * spatialProj (S ∩ Hpos)) * P.op *
      spatialProj Hpos * P.op -
      P.op * spatialProj Hpos * P.op * (diagMulOp w * spatialProj (S ∩ Hpos)) * P.op =
      P.op * spatialProj Hneg * P.op * diagMulOp w * spatialProj (S ∩ Hpos) * P.op -
      P.op * diagMulOp w * spatialProj (S ∩ Hpos) * P.op * spatialProj Hneg * P.op := by
    rw [hHpos_eq]; simp only [sub_mul, mul_sub, mul_one, P.isIdempotent, mul_assoc]; abel
  have h2_part : P.op * (diagMulOp w * spatialProj (S ∩ Hneg)) * P.op *
      spatialProj Hpos * P.op -
      P.op * spatialProj Hpos * P.op * (diagMulOp w * spatialProj (S ∩ Hneg)) * P.op =
      -(P.op * spatialProj Hpos * P.op * diagMulOp w * spatialProj (S ∩ Hneg) * P.op -
        P.op * diagMulOp w * spatialProj (S ∩ Hneg) * P.op * spatialProj Hpos * P.op) := by
    simp only [mul_assoc]; abel
  have hdecomp : P.op * (spatialProj S * diagMulOp w) * P.op * spatialProj Hpos * P.op -
      P.op * spatialProj Hpos * P.op * (spatialProj S * diagMulOp w) * P.op =
      (P.op * spatialProj Hneg * P.op * diagMulOp w * spatialProj (S ∩ Hpos) * P.op -
        P.op * diagMulOp w * spatialProj (S ∩ Hpos) * P.op * spatialProj Hneg * P.op) +
      -(P.op * spatialProj Hpos * P.op * diagMulOp w * spatialProj (S ∩ Hneg) * P.op -
        P.op * diagMulOp w * spatialProj (S ∩ Hneg) * P.op * spatialProj Hpos * P.op) := by
    rw [hS_split]; simp only [add_mul, mul_add]; rw [← h1_part, ← h2_part]; abel
  have hsep1' : ∀ a ∈ Hneg, ∀ b ∈ S ∩ Hpos, latNorm a + latNorm b - C₀ ≤ latDist a b :=
    fun a ha b hb ↦ by rw [latDist_comm, add_comm]; exact hsep1 b hb a ha
  have hsep2' : ∀ a ∈ Hpos, ∀ b ∈ S ∩ Hneg, latNorm a + latNorm b - C₀ ≤ latDist a b :=
    fun a ha b hb ↦ by rw [latDist_comm, add_comm]; exact hsep2 b hb a ha
  have htc1 : IsTraceClassOp
      (P.op * spatialProj Hneg * P.op * diagMulOp w * spatialProj (S ∩ Hpos) * P.op -
        P.op * diagMulOp w * spatialProj (S ∩ Hpos) * P.op * spatialProj Hneg * P.op) := by
    refine IsTraceClassOp.sub ?_ ?_
    · have ha : P.op * spatialProj Hneg * P.op * diagMulOp w * spatialProj (S ∩ Hpos) * P.op =
          (P.op * (spatialProj Hneg * P.op * spatialProj (S ∩ Hpos))) * (diagMulOp w * P.op) := by
        calc P.op * spatialProj Hneg * P.op * diagMulOp w * spatialProj (S ∩ Hpos) * P.op
            = P.op * spatialProj Hneg * P.op * (diagMulOp w * spatialProj (S ∩ Hpos)) * P.op := by
              simp only [mul_assoc]
          _ = P.op * spatialProj Hneg * P.op * (spatialProj (S ∩ Hpos) * diagMulOp w) * P.op := by
              rw [hdiag_sp (S ∩ Hpos)]
          _ = (P.op * (spatialProj Hneg * P.op * spatialProj (S ∩ Hpos))) *
                (diagMulOp w * P.op) := by simp only [mul_assoc]
      rw [ha]
      exact ((isTraceClassOp_spatialProj_mul_of_sep P hsep1').mul_left P.op).mul_right
        (diagMulOp w * P.op)
    · have hb : P.op * diagMulOp w * spatialProj (S ∩ Hpos) * P.op * spatialProj Hneg * P.op =
          ((P.op * diagMulOp w) * (spatialProj (S ∩ Hpos) * P.op * spatialProj Hneg)) * P.op := by
        simp only [mul_assoc]
      rw [hb]
      exact ((isTraceClassOp_spatialProj_mul_of_sep P hsep1).mul_left
        (P.op * diagMulOp w)).mul_right P.op
  have htc2 : IsTraceClassOp
      (P.op * spatialProj Hpos * P.op * diagMulOp w * spatialProj (S ∩ Hneg) * P.op -
        P.op * diagMulOp w * spatialProj (S ∩ Hneg) * P.op * spatialProj Hpos * P.op) := by
    refine IsTraceClassOp.sub ?_ ?_
    · have ha : P.op * spatialProj Hpos * P.op * diagMulOp w * spatialProj (S ∩ Hneg) * P.op =
          (P.op * (spatialProj Hpos * P.op * spatialProj (S ∩ Hneg))) * (diagMulOp w * P.op) := by
        calc P.op * spatialProj Hpos * P.op * diagMulOp w * spatialProj (S ∩ Hneg) * P.op
            = P.op * spatialProj Hpos * P.op * (diagMulOp w * spatialProj (S ∩ Hneg)) * P.op := by
              simp only [mul_assoc]
          _ = P.op * spatialProj Hpos * P.op * (spatialProj (S ∩ Hneg) * diagMulOp w) * P.op := by
              rw [hdiag_sp (S ∩ Hneg)]
          _ = (P.op * (spatialProj Hpos * P.op * spatialProj (S ∩ Hneg))) *
                (diagMulOp w * P.op) := by simp only [mul_assoc]
      rw [ha]
      exact ((isTraceClassOp_spatialProj_mul_of_sep P hsep2').mul_left P.op).mul_right
        (diagMulOp w * P.op)
    · have hb : P.op * diagMulOp w * spatialProj (S ∩ Hneg) * P.op * spatialProj Hpos * P.op =
          ((P.op * diagMulOp w) * (spatialProj (S ∩ Hneg) * P.op * spatialProj Hpos)) * P.op := by
        simp only [mul_assoc]
      rw [hb]
      exact ((isTraceClassOp_spatialProj_mul_of_sep P hsep2).mul_left
        (P.op * diagMulOp w)).mul_right P.op
  rw [hdecomp]
  refine ⟨htc1.add htc2.neg, ?_⟩
  rw [operatorTrace_add htc1 htc2.neg, operatorTrace_neg htc2,
    operatorTrace_spatialProj_diag_comm_eq_zero P hsep1' hw,
    operatorTrace_spatialProj_diag_comm_eq_zero P hsep2' hw, neg_zero, add_zero]




private lemma latNorm_strip_halfplane_sep1 {Δ : ℝ} {ax ay bx by_ : ℤ}
    (hax0 : 0 ≤ ax) (haxΔ : (ax : ℝ) ≤ Δ) (hay : 0 ≤ ay) (hby : by_ < 0) :
    latNorm (ax, ay) + latNorm (bx, by_) - 2 * Δ ≤ latDist (ax, ay) (bx, by_) := by
  have hax0' : (0 : ℝ) ≤ ax := by exact_mod_cast hax0
  have hay' : (0 : ℝ) ≤ ay := by exact_mod_cast hay
  have hby' : (by_ : ℝ) < 0 := by exact_mod_cast hby
  simp only [latNorm_def, latDist_def]
  rw [abs_of_nonneg hax0', abs_of_nonneg hay', abs_of_neg hby',
    abs_of_pos (show (0 : ℝ) < ay - by_ by linarith)]
  have h1 := abs_sub_abs_le_abs_sub (bx : ℝ) (ax : ℝ)
  rw [abs_of_nonneg hax0', abs_sub_comm] at h1
  linarith

private lemma latNorm_strip_halfplane_sep2 {Δ : ℝ} {ax ay bx by_ : ℤ}
    (hax0 : 0 ≤ ax) (haxΔ : (ax : ℝ) ≤ Δ) (hay : ay < 0) (hby : 0 ≤ by_) :
    latNorm (ax, ay) + latNorm (bx, by_) - 2 * Δ ≤ latDist (ax, ay) (bx, by_) := by
  have hax0' : (0 : ℝ) ≤ ax := by exact_mod_cast hax0
  have hay' : (ay : ℝ) < 0 := by exact_mod_cast hay
  have hby' : (0 : ℝ) ≤ by_ := by exact_mod_cast hby
  simp only [latNorm_def, latDist_def]
  rw [abs_of_nonneg hax0', abs_of_neg hay', abs_of_nonneg hby',
    abs_of_neg (show (ay : ℝ) - by_ < 0 by linarith)]
  have h1 := abs_sub_abs_le_abs_sub (bx : ℝ) (ax : ℝ)
  rw [abs_of_nonneg hax0', abs_sub_comm] at h1
  linarith

/-- **Smooth ramp commutator formula (Appendix B, Eqs. B.4–B.5)**:
Replacing the sharp half-space projectors $\Pi_x, \Pi_y$ by smooth ramp operators
$\Pi_x^{\Delta x}, \Pi_y^{\Delta y}$ of arbitrary positive widths $\Delta x, \Delta y > 0$
leaves the commutator trace invariant:
$2\pi i \, \mathrm{Tr}[P \Pi_x^{\Delta x} P, P \Pi_y^{\Delta y} P] =
4\pi i \, \mathrm{Tr}[P A P, P B P]$ (equal to $\alpha_2(1, 1)$ in Eq. 2.9). -/
theorem smoothRamp_commutator_eq_chern {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) {Δx Δy : ℝ} (hΔx : 0 < Δx) (hΔy : 0 < Δy) :
    (2 * Real.pi * Complex.I) *
        (P.op * diagMulOp (fun p ↦ smoothRampX Δx p.1) * P.op *
            diagMulOp (fun p ↦ smoothRampY Δy p.2) * P.op -
          P.op * diagMulOp (fun p ↦ smoothRampY Δy p.2) * P.op *
            diagMulOp (fun p ↦ smoothRampX Δx p.1) * P.op).operatorTrace =
      (4 * Real.pi * Complex.I) *
        (P.op * spatialProj standardKitaevPartition.A * P.op *
            spatialProj standardKitaevPartition.B * P.op -
          P.op * spatialProj standardKitaevPartition.B * P.op *
            spatialProj standardKitaevPartition.A * P.op).operatorTrace := by
  classical
  let Q := standardFourQuadrantPartition
  let Rx : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
    diagMulOp (fun p ↦ smoothRampX Δx p.1)
  let Ry : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
    diagMulOp (fun p ↦ smoothRampY Δy p.2)
  let Px : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ := Q.projX
  let Py : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ := Q.projY
  let Dx : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ := Rx - Px
  let Dy : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ := Ry - Py
  let wx : ℝ × ℝ → ℝ := fun p ↦ smoothRampX Δx p.1 - if 0 ≤ p.1 then 1 else 0
  let wy : ℝ × ℝ → ℝ := fun p ↦ smoothRampY Δy p.2 - if 0 ≤ p.2 then 1 else 0
  have hwx_bdd : ∃ M : ℝ, ∀ p : ℝ × ℝ, |wx p| ≤ M :=
    ⟨2, fun p ↦ by
      dsimp only [wx]
      calc |smoothRampX Δx p.1 - if 0 ≤ p.1 then 1 else 0|
          ≤ |smoothRampX Δx p.1| + |if 0 ≤ p.1 then (1 : ℝ) else 0| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add
            (abs_le.mpr ⟨by linarith [smoothRampX_nonneg (x := p.1) hΔx], smoothRampX_le_one hΔx⟩)
            (by split_ifs <;> norm_num)
        _ = 2 := by norm_num⟩
  have hwy_bdd : ∃ M : ℝ, ∀ p : ℝ × ℝ, |wy p| ≤ M :=
    ⟨2, fun p ↦ by
      dsimp only [wy]; rw [smoothRampY_def]
      calc |smoothRampX Δy p.2 - if 0 ≤ p.2 then 1 else 0|
          ≤ |smoothRampX Δy p.2| + |if 0 ≤ p.2 then (1 : ℝ) else 0| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add
            (abs_le.mpr ⟨by linarith [smoothRampX_nonneg (x := p.2) hΔy], smoothRampX_le_one hΔy⟩)
            (by split_ifs <;> norm_num)
        _ = 2 := by norm_num⟩
  let Sx : Set (ℤ × ℤ) := {p | 0 ≤ p.1 ∧ (p.1 : ℝ) ≤ Δx}
  let Sy : Set (ℤ × ℤ) := {p | 0 ≤ p.2 ∧ (p.2 : ℝ) ≤ Δy}
  let Hy_pos : Set (ℤ × ℤ) := {p | 0 ≤ p.2}
  let Hy_neg : Set (ℤ × ℤ) := {p | p.2 < 0}
  let Hx_pos : Set (ℤ × ℤ) := {p | 0 ≤ p.1}
  let Hx_neg : Set (ℤ × ℤ) := {p | p.1 < 0}
  have hPy_eq : (Py : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      spatialProj Hy_pos := by
    rw [show Py = Q.projY from rfl, FourQuadrantPartition.projY_def]
    congr 1; ext ⟨x, y⟩
    rw [Set.mem_union, show Q = standardFourQuadrantPartition from rfl,
      standardFourQuadrantPartition_Q₁, standardFourQuadrantPartition_Q₂]
    dsimp only [Hy_pos]
    simp only [Set.mem_ofPred_eq]
    omega
  have hPx_eq : (Px : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      spatialProj Hx_pos := by
    rw [show Px = Q.projX from rfl, FourQuadrantPartition.projX_def]
    congr 1; ext ⟨x, y⟩
    rw [Set.mem_union, show Q = standardFourQuadrantPartition from rfl,
      standardFourQuadrantPartition_Q₁, standardFourQuadrantPartition_Q₄]
    dsimp only [Hx_pos]
    simp only [Set.mem_ofPred_eq]
    omega
  have hDx_eq : Dx = diagMulOp wx := by
    ext ψ j
    change Rx ψ j - Px ψ j = (diagMulOp wx ψ) j
    rw [hPx_eq]
    simp only [Rx, diagMulOp_apply (smoothRampX_bdd hΔx), diagMulOp_apply hwx_bdd,
      spatialProj_apply, wx, Hx_pos, smul_eq_mul, Set.mem_ofPred_eq]
    by_cases hj : (0 : ℤ) ≤ j.1.1
    · have hjR : (0 : ℝ) ≤ (j.1.1 : ℝ) := by exact_mod_cast hj
      simp [hj, hjR, sub_mul]
    · have hjR : ¬ (0 : ℝ) ≤ (j.1.1 : ℝ) := by exact_mod_cast hj
      simp [hj, hjR]
  have hDy_eq : Dy = diagMulOp wy := by
    ext ψ j
    change Ry ψ j - Py ψ j = (diagMulOp wy ψ) j
    rw [hPy_eq]
    simp only [Ry, diagMulOp_apply (smoothRampY_bdd hΔy), diagMulOp_apply hwy_bdd,
      spatialProj_apply, wy, Hy_pos, smul_eq_mul, Set.mem_ofPred_eq]
    by_cases hj : (0 : ℤ) ≤ j.1.2
    · have hjR : (0 : ℝ) ≤ (j.1.2 : ℝ) := by exact_mod_cast hj
      simp [hj, hjR, sub_mul]
    · have hjR : ¬ (0 : ℝ) ≤ (j.1.2 : ℝ) := by exact_mod_cast hj
      simp [hj, hjR]
  have hDx_supp : Dx = spatialProj Sx * diagMulOp wx := by
    rw [hDx_eq]; ext ψ j
    change diagMulOp wx ψ j = spatialProj Sx (diagMulOp wx ψ) j
    rw [spatialProj_apply, diagMulOp_apply hwx_bdd]
    by_cases hjS : j.1 ∈ Sx
    · simp [hjS]
    · simp only [hjS, ↓reduceIte, smul_eq_mul, wx]
      have hwx0 : smoothRampX Δx (j.1.1 : ℝ) -
          (if (0 : ℝ) ≤ (j.1.1 : ℝ) then 1 else 0) = 0 := by
        by_cases h1 : (0 : ℤ) ≤ j.1.1
        · have h0 : (0 : ℝ) ≤ (j.1.1 : ℝ) := by exact_mod_cast h1
          have h2 : Δx < (j.1.1 : ℝ) := lt_of_not_ge fun hle ↦ hjS ⟨h1, hle⟩
          simp [h0, smoothRampX_of_gt hΔx h2]
        · have hlt : (j.1.1 : ℝ) < 0 := by exact_mod_cast lt_of_not_ge h1
          simp [smoothRampX_of_lt_zero hlt, not_le.mpr hlt]
      rw [hwx0, Complex.ofReal_zero, zero_mul]
  have hDy_supp : Dy = spatialProj Sy * diagMulOp wy := by
    rw [hDy_eq]; ext ψ j
    change diagMulOp wy ψ j = spatialProj Sy (diagMulOp wy ψ) j
    rw [spatialProj_apply, diagMulOp_apply hwy_bdd]
    by_cases hjS : j.1 ∈ Sy
    · simp [hjS]
    · simp only [hjS, ↓reduceIte, smul_eq_mul, wy, smoothRampY_def]
      have hwy0 : smoothRampX Δy (j.1.2 : ℝ) -
          (if (0 : ℝ) ≤ (j.1.2 : ℝ) then 1 else 0) = 0 := by
        by_cases h1 : (0 : ℤ) ≤ j.1.2
        · have h0 : (0 : ℝ) ≤ (j.1.2 : ℝ) := by exact_mod_cast h1
          have h2 : Δy < (j.1.2 : ℝ) := lt_of_not_ge fun hle ↦ hjS ⟨h1, hle⟩
          simp [h0, smoothRampX_of_gt hΔy h2]
        · have hlt : (j.1.2 : ℝ) < 0 := by exact_mod_cast lt_of_not_ge h1
          simp [smoothRampX_of_lt_zero hlt, not_le.mpr hlt]
      rw [hwy0, Complex.ofReal_zero, zero_mul]
  have hDx_Py := operatorTrace_strip_halfplane_comm_zero P (S := Sx) (Hpos := Hy_pos)
    (Hneg := Hy_neg) (C₀ := 2 * Δx)
    (Set.disjoint_left.mpr fun p (h1 : 0 ≤ p.2) (h2 : p.2 < 0) ↦ not_lt.mpr h1 h2)
    (by ext p; simp [Hy_pos, Hy_neg]; omega)
    (fun ⟨ax, ay⟩ ⟨⟨hax0, haxΔ⟩, hay⟩ ⟨bx, by_⟩ hby ↦
      latNorm_strip_halfplane_sep1 hax0 haxΔ hay hby)
    (fun ⟨ax, ay⟩ ⟨⟨hax0, haxΔ⟩, hay⟩ ⟨bx, by_⟩ hby ↦
      latNorm_strip_halfplane_sep2 hax0 haxΔ hay hby)
    hwx_bdd
  have hDy_Px := operatorTrace_strip_halfplane_comm_zero P (S := Sy) (Hpos := Hx_pos)
    (Hneg := Hx_neg) (C₀ := 2 * Δy)
    (Set.disjoint_left.mpr fun p (h1 : 0 ≤ p.1) (h2 : p.1 < 0) ↦ not_lt.mpr h1 h2)
    (by ext p; simp [Hx_pos, Hx_neg]; omega)
    (fun ⟨ax, ay⟩ ⟨⟨hay0, hayΔ⟩, hax⟩ ⟨bx, by_⟩ hbx ↦ by
      have h := latNorm_strip_halfplane_sep1 (ax := ay) (ay := ax) (bx := by_) (by_ := bx)
        hay0 hayΔ hax hbx
      simp only [latNorm_def, latDist_def] at h ⊢; linarith)
    (fun ⟨ax, ay⟩ ⟨⟨hay0, hayΔ⟩, hax⟩ ⟨bx, by_⟩ hbx ↦ by
      have h := latNorm_strip_halfplane_sep2 (ax := ay) (ay := ax) (bx := by_) (by_ := bx)
        hay0 hayΔ hax hbx
      simp only [latNorm_def, latDist_def] at h ⊢; linarith)
    hwy_bdd
  have hDx_Py' : IsTraceClassOp (P.op * Dx * P.op * Py * P.op - P.op * Py * P.op * Dx * P.op) ∧
      (P.op * Dx * P.op * Py * P.op - P.op * Py * P.op * Dx * P.op).operatorTrace = 0 := by
    simpa [hDx_supp, hPy_eq] using hDx_Py
  have hPx_Dy' : IsTraceClassOp (P.op * Px * P.op * Dy * P.op - P.op * Dy * P.op * Px * P.op) ∧
      (P.op * Px * P.op * Dy * P.op - P.op * Dy * P.op * Px * P.op).operatorTrace = 0 := by
    have hneg : P.op * Px * P.op * Dy * P.op - P.op * Dy * P.op * Px * P.op =
        -(P.op * (spatialProj Sy * diagMulOp wy) * P.op * spatialProj Hx_pos * P.op -
          P.op * spatialProj Hx_pos * P.op * (spatialProj Sy * diagMulOp wy) * P.op) := by
      rw [hDy_supp, hPx_eq]; abel
    rw [hneg]
    refine ⟨hDy_Px.1.neg, ?_⟩
    rw [operatorTrace_neg hDy_Px.1, hDy_Px.2, neg_zero]
  have hsep_SxSy : ∀ a ∈ Sx, ∀ b ∈ Sy,
      latNorm a + latNorm b - (2 * Δx + 2 * Δy) ≤ latDist a b := by
    rintro ⟨ax, ay⟩ ⟨hax0, haxΔ⟩ ⟨bx, by_⟩ ⟨hby0, hbyΔ⟩
    have hax0' : (0 : ℝ) ≤ ax := by exact_mod_cast hax0
    have hby0' : (0 : ℝ) ≤ by_ := by exact_mod_cast hby0
    simp only [latNorm_def, latDist_def]; rw [abs_of_nonneg hax0', abs_of_nonneg hby0']
    have h1 := abs_sub_abs_le_abs_sub (bx : ℝ) (ax : ℝ)
    rw [abs_sub_comm, abs_of_nonneg hax0'] at h1
    have h2 := abs_sub_abs_le_abs_sub (ay : ℝ) (by_ : ℝ)
    rw [abs_of_nonneg hby0'] at h2
    linarith
  have hdiag_sp : ∀ (w : ℝ × ℝ → ℝ) (hw : ∃ M, ∀ p, |w p| ≤ M) (U : Set (ℤ × ℤ)),
      (diagMulOp w : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) * spatialProj U =
        spatialProj U * diagMulOp w := by
    intro w hw U; ext ψ j
    by_cases hj : j.1 ∈ U <;> simp [diagMulOp_apply hw, spatialProj_apply, hj]
  have hDx_Dy' : IsTraceClassOp (P.op * Dx * P.op * Dy * P.op - P.op * Dy * P.op * Dx * P.op) ∧
      (P.op * Dx * P.op * Dy * P.op - P.op * Dy * P.op * Dx * P.op).operatorTrace = 0 := by
    have htc_xy := isTraceClassOp_spatialProj_mul_of_sep P hsep_SxSy
    have htc_yx := isTraceClassOp_spatialProj_mul_of_sep P (C₀ := 2 * Δx + 2 * Δy)
      fun b hb a ha ↦ by
      rw [latDist_comm, add_comm]; exact hsep_SxSy a ha b hb
    have htc_mid1 : IsTraceClassOp (Dx * P.op * Dy * P.op) := by
      have ha : Dx * P.op * Dy * P.op =
          (diagMulOp wx * (spatialProj Sx * P.op * spatialProj Sy)) * (diagMulOp wy * P.op) := by
        rw [hDx_supp, hDy_supp]
        calc spatialProj Sx * diagMulOp wx * P.op * (spatialProj Sy * diagMulOp wy) * P.op
            = (diagMulOp wx * spatialProj Sx) * P.op * (spatialProj Sy * diagMulOp wy) * P.op := by
              rw [hdiag_sp wx hwx_bdd Sx]
          _ = (diagMulOp wx * (spatialProj Sx * P.op * spatialProj Sy)) *
                (diagMulOp wy * P.op) := by
              simp only [mul_assoc]
      rw [ha]; exact (htc_xy.mul_left (diagMulOp wx)).mul_right (diagMulOp wy * P.op)
    have htc_mid2 : IsTraceClassOp (Dy * P.op * Dx * P.op) := by
      have ha : Dy * P.op * Dx * P.op =
          (diagMulOp wy * (spatialProj Sy * P.op * spatialProj Sx)) * (diagMulOp wx * P.op) := by
        rw [hDx_supp, hDy_supp]
        calc spatialProj Sy * diagMulOp wy * P.op * (spatialProj Sx * diagMulOp wx) * P.op
            = (diagMulOp wy * spatialProj Sy) * P.op * (spatialProj Sx * diagMulOp wx) * P.op := by
              rw [hdiag_sp wy hwy_bdd Sy]
          _ = (diagMulOp wy * (spatialProj Sy * P.op * spatialProj Sx)) *
                (diagMulOp wx * P.op) := by
              simp only [mul_assoc]
      rw [ha]; exact (htc_yx.mul_left (diagMulOp wy)).mul_right (diagMulOp wx * P.op)
    have ht1 : IsTraceClassOp (P.op * Dx * P.op * Dy * P.op) := by
      simpa only [mul_assoc] using htc_mid1.mul_left P.op
    have ht2 : IsTraceClassOp (P.op * Dy * P.op * Dx * P.op) := by
      simpa only [mul_assoc] using htc_mid2.mul_left P.op
    refine ⟨ht1.sub ht2, ?_⟩
    rw [operatorTrace_sub ht1 ht2, sub_eq_zero]
    have hcyc1 : (P.op * Dx * P.op * Dy * P.op).operatorTrace =
        (Dx * P.op * Dy * P.op).operatorTrace := by
      have ha : P.op * Dx * P.op * Dy * P.op = P.op * (Dx * P.op * Dy * P.op) := by
        simp only [mul_assoc]
      rw [ha, operatorTrace_mul_comm htc_mid1 P.op]
      congr 1; simp only [mul_assoc, P.isIdempotent]
    have hcyc2 : (P.op * Dy * P.op * Dx * P.op).operatorTrace =
        (Dy * P.op * Dx * P.op).operatorTrace := by
      have ha : P.op * Dy * P.op * Dx * P.op = P.op * (Dy * P.op * Dx * P.op) := by
        simp only [mul_assoc]
      rw [ha, operatorTrace_mul_comm htc_mid2 P.op]
      congr 1; simp only [mul_assoc, P.isIdempotent]
    rw [hcyc1, hcyc2, operatorTrace_eq_tsum_siteBasis htc_mid1,
      operatorTrace_eq_tsum_siteBasis htc_mid2]
    have ⟨Mx, hMx⟩ := hwx_bdd
    have ⟨My, hMy⟩ := hwy_bdd
    let G : LatticeSite σ → LatticeSite σ → ℂ := fun j k ↦
      if j.1 ∈ Sx ∧ k.1 ∈ Sy then
        (wx ((j.1.1 : ℝ), (j.1.2 : ℝ)) : ℂ) * ⟪siteBasis j, P.op (siteBasis k)⟫_ℂ *
          (wy ((k.1.1 : ℝ), (k.1.2 : ℝ)) : ℂ) * ⟪siteBasis k, P.op (siteBasis j)⟫_ℂ
      else 0
    have hG_sum : Summable (Function.uncurry G) := by
      refine ((summable_matrix_spatialProj_mul_of_sep P hsep_SxSy).mul_left
        (|Mx| * |My| * P.decayConst)).of_norm_bounded fun ⟨j, k⟩ ↦ ?_
      dsimp only [Function.uncurry, G]; rw [inner_spatialProj_mul_siteBasis]
      split_ifs with hjk
      · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hPkj : ‖⟪siteBasis k, P.op (siteBasis j)⟫_ℂ‖ ≤ P.decayConst :=
          (P.decay k j).trans (mul_le_of_le_one_right P.decayConst_pos.le
            (Real.exp_le_one_iff.mpr
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (latDist_nonneg _ _))
                P.corrLength_pos.le)))
        have hwxj : |wx (j.1.1, j.1.2)| ≤ |Mx| := (hMx _).trans (le_abs_self Mx)
        have hwyk : |wy (k.1.1, k.1.2)| ≤ |My| := (hMy _).trans (le_abs_self My)
        calc |wx (j.1.1, j.1.2)| * ‖⟪siteBasis j, P.op (siteBasis k)⟫_ℂ‖ *
                |wy (k.1.1, k.1.2)| * ‖⟪siteBasis k, P.op (siteBasis j)⟫_ℂ‖
            ≤ |Mx| * ‖⟪siteBasis j, P.op (siteBasis k)⟫_ℂ‖ * |My| * P.decayConst := by gcongr
          _ = |Mx| * |My| * P.decayConst * ‖⟪siteBasis j, P.op (siteBasis k)⟫_ℂ‖ := by ring
      · simp only [norm_zero, mul_zero, le_rfl]
    have hwx_zero : ∀ j : LatticeSite σ, j.1 ∉ Sx → wx (j.1.1, j.1.2) = 0 := by
      intro j hj
      have hsp : (spatialProj Sx : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
          (siteBasis j) = 0 := by
        rw [spatialProj_siteBasis]
        exact @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun hm ↦ absurd hm hj
      have h := congr_arg (fun T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ ↦
        ⟪siteBasis j, T (siteBasis j)⟫_ℂ) hDx_supp
      rw [hDx_eq, diagMulOp_siteBasis hwx_bdd j, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, diagMulOp_siteBasis hwx_bdd j, map_smul, hsp, smul_zero,
        inner_zero_right, inner_smul_right, inner_self_eq_norm_sq_to_K, siteBasis_norm] at h
      simpa using h
    have hwy_zero : ∀ k : LatticeSite σ, k.1 ∉ Sy → wy (k.1.1, k.1.2) = 0 := by
      intro k hk
      have hsp : (spatialProj Sy : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
          (siteBasis k) = 0 := by
        rw [spatialProj_siteBasis]
        exact @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun hm ↦ absurd hm hk
      have h := congr_arg (fun T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ ↦
        ⟪siteBasis k, T (siteBasis k)⟫_ℂ) hDy_supp
      rw [hDy_eq, diagMulOp_siteBasis hwy_bdd k, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, diagMulOp_siteBasis hwy_bdd k, map_smul, hsp, smul_zero,
        inner_zero_right, inner_smul_right, inner_self_eq_norm_sq_to_K, siteBasis_norm] at h
      simpa using h
    have hrow1 : ∀ j : LatticeSite σ,
        ⟪siteBasis j, (Dx * P.op * Dy * P.op) (siteBasis j)⟫_ℂ = ∑' k : LatticeSite σ, G j k := by
      intro j
      have hmap := (((siteHilbertBasis σ).hasSum_repr ((Dy * P.op) (siteBasis j))).mapL
        (Dx * P.op)).mapL (innerSL ℂ (siteBasis j))
      change (innerSL ℂ (siteBasis j)) ((Dx * P.op) ((Dy * P.op) (siteBasis j))) = _
      rw [← hmap.tsum_eq]; refine tsum_congr fun k ↦ ?_
      have hk_c : (siteHilbertBasis σ).repr ((Dy * P.op) (siteBasis j)) k =
          (wy ((k.1.1 : ℝ), (k.1.2 : ℝ)) : ℂ) * ⟪siteBasis k, P.op (siteBasis j)⟫_ℂ := by
        rw [(siteHilbertBasis σ).repr_apply_apply, siteHilbertBasis_apply,
          ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hDy_eq]
        have hadj : ⟪siteBasis k, diagMulOp wy (P.op (siteBasis j))⟫_ℂ =
            ⟪diagMulOp wy (siteBasis k), P.op (siteBasis j)⟫_ℂ :=
          (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
            (diagMulOp_isSelfAdjoint wy) (siteBasis k) (P.op (siteBasis j))).symm
        rw [hadj, diagMulOp_siteBasis hwy_bdd k, inner_smul_left, Complex.conj_ofReal]
      have hDx_jk : ⟪siteBasis j, (Dx * P.op) (siteBasis k)⟫_ℂ =
          (wx ((j.1.1 : ℝ), (j.1.2 : ℝ)) : ℂ) * ⟪siteBasis j, P.op (siteBasis k)⟫_ℂ := by
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hDx_eq]
        have hadj : ⟪siteBasis j, diagMulOp wx (P.op (siteBasis k))⟫_ℂ =
            ⟪diagMulOp wx (siteBasis j), P.op (siteBasis k)⟫_ℂ :=
          (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
            (diagMulOp_isSelfAdjoint wx) (siteBasis j) (P.op (siteBasis k))).symm
        rw [hadj, diagMulOp_siteBasis hwx_bdd j, inner_smul_left, Complex.conj_ofReal]
      rw [hk_c, siteHilbertBasis_apply, map_smul, map_smul, innerSL_apply_apply, smul_eq_mul]
      change (wy (k.1.1, k.1.2) : ℂ) * ⟪siteBasis k, P.op (siteBasis j)⟫_ℂ *
        ⟪siteBasis j, (Dx * P.op) (siteBasis k)⟫_ℂ = G j k
      rw [hDx_jk]; dsimp only [G]
      split_ifs with hjk
      · ring
      · by_cases hj : j.1 ∈ Sx
        · simp [hwy_zero k (fun hk ↦ hjk ⟨hj, hk⟩)]
        · simp [hwx_zero j hj]
    have hrow2 : ∀ k : LatticeSite σ,
        ⟪siteBasis k, (Dy * P.op * Dx * P.op) (siteBasis k)⟫_ℂ = ∑' j : LatticeSite σ, G j k := by
      intro k
      have hmap := (((siteHilbertBasis σ).hasSum_repr ((Dx * P.op) (siteBasis k))).mapL
        (Dy * P.op)).mapL (innerSL ℂ (siteBasis k))
      change (innerSL ℂ (siteBasis k)) ((Dy * P.op) ((Dx * P.op) (siteBasis k))) = _
      rw [← hmap.tsum_eq]; refine tsum_congr fun j ↦ ?_
      have hj_c : (siteHilbertBasis σ).repr ((Dx * P.op) (siteBasis k)) j =
          (wx ((j.1.1 : ℝ), (j.1.2 : ℝ)) : ℂ) * ⟪siteBasis j, P.op (siteBasis k)⟫_ℂ := by
        rw [(siteHilbertBasis σ).repr_apply_apply, siteHilbertBasis_apply,
          ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hDx_eq]
        have hadj : ⟪siteBasis j, diagMulOp wx (P.op (siteBasis k))⟫_ℂ =
            ⟪diagMulOp wx (siteBasis j), P.op (siteBasis k)⟫_ℂ :=
          (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
            (diagMulOp_isSelfAdjoint wx) (siteBasis j) (P.op (siteBasis k))).symm
        rw [hadj, diagMulOp_siteBasis hwx_bdd j, inner_smul_left, Complex.conj_ofReal]
      have hDy_kj : ⟪siteBasis k, (Dy * P.op) (siteBasis j)⟫_ℂ =
          (wy ((k.1.1 : ℝ), (k.1.2 : ℝ)) : ℂ) * ⟪siteBasis k, P.op (siteBasis j)⟫_ℂ := by
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hDy_eq]
        have hadj : ⟪siteBasis k, diagMulOp wy (P.op (siteBasis j))⟫_ℂ =
            ⟪diagMulOp wy (siteBasis k), P.op (siteBasis j)⟫_ℂ :=
          (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
            (diagMulOp_isSelfAdjoint wy) (siteBasis k) (P.op (siteBasis j))).symm
        rw [hadj, diagMulOp_siteBasis hwy_bdd k, inner_smul_left, Complex.conj_ofReal]
      rw [hj_c, siteHilbertBasis_apply, map_smul, map_smul, innerSL_apply_apply, smul_eq_mul]
      change (wx (j.1.1, j.1.2) : ℂ) * ⟪siteBasis j, P.op (siteBasis k)⟫_ℂ *
        ⟪siteBasis k, (Dy * P.op) (siteBasis j)⟫_ℂ = G j k
      rw [hDy_kj]; dsimp only [G]
      split_ifs with hjk
      · ring
      · by_cases hj : j.1 ∈ Sx
        · simp [hwy_zero k (fun hk ↦ hjk ⟨hj, hk⟩)]
        · simp [hwx_zero j hj]
    simp_rw [hrow1, hrow2]; exact hG_sum.tsum_comm.symm
  have hRx_eq : (Rx : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) = Px + Dx :=
    (add_sub_cancel Px Rx).symm
  have hRy_eq : (Ry : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) = Py + Dy :=
    (add_sub_cancel Py Ry).symm
  have hsplit_all : P.op * Rx * P.op * Ry * P.op - P.op * Ry * P.op * Rx * P.op =
      (P.op * Px * P.op * Py * P.op - P.op * Py * P.op * Px * P.op) +
      ((P.op * Dx * P.op * Py * P.op - P.op * Py * P.op * Dx * P.op) +
        ((P.op * Px * P.op * Dy * P.op - P.op * Dy * P.op * Px * P.op) +
          (P.op * Dx * P.op * Dy * P.op - P.op * Dy * P.op * Dx * P.op))) := by
    rw [hRx_eq, hRy_eq]; simp only [add_mul, mul_add]; abel
  have hPP_mid : ∀ X Y : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ,
      (P.op * X * P.op) * (P.op * Y * P.op) = P.op * X * P.op * Y * P.op := by
    intro X Y
    calc (P.op * X * P.op) * (P.op * Y * P.op)
        = P.op * X * (P.op * P.op) * Y * P.op := by simp only [mul_assoc]
      _ = P.op * X * P.op * Y * P.op := by rw [P.isIdempotent]
  have hxy_tc : IsTraceClassOp
      (P.op * Px * P.op * Py * P.op - P.op * Py * P.op * Px * P.op) := by
    have h := isTraceClassOp_comm_quadrant_pow P standardFourQuadrantPartition 1 1
    simpa only [pow_one, hPP_mid] using h
  have hquad_eq :
      (2 * Real.pi * Complex.I) *
          (P.op * Px * P.op * Py * P.op - P.op * Py * P.op * Px * P.op).operatorTrace =
        (4 * Real.pi * Complex.I) *
          (P.op * spatialProj standardKitaevPartition.A * P.op *
              spatialProj standardKitaevPartition.B * P.op -
            P.op * spatialProj standardKitaevPartition.B * P.op *
              spatialProj standardKitaevPartition.A * P.op).operatorTrace := by
    have hrho := rhoQuadrant_one_one P standardFourQuadrantPartition
    have ha2 := alphaTwo_one_one P standardKitaevPartition
    have hsec : realSpaceChern P standardFourQuadrantPartition.toSector =
        realSpaceChern P standardKitaevPartition := by
      rw [realSpaceChern_def P standardFourQuadrantPartition.toSector,
        realSpaceChern_def P standardKitaevPartition]
      have hA : standardFourQuadrantPartition.toSector.A = standardKitaevPartition.A := by
        rw [FourQuadrantPartition.toSector_A, standardFourQuadrantPartition_Q₁,
          standardKitaevPartition_A]
      have hB : standardFourQuadrantPartition.toSector.B = standardKitaevPartition.B := by
        rw [FourQuadrantPartition.toSector_B, standardFourQuadrantPartition_Q₂,
          standardKitaevPartition_B]
      have hC : standardFourQuadrantPartition.toSector.C = standardKitaevPartition.C := by
        rw [FourQuadrantPartition.toSector_C, standardFourQuadrantPartition_Q₃,
          standardFourQuadrantPartition_Q₄, standardKitaevPartition_C]
        ext p; simp only [Set.mem_union, Set.mem_ofPred_eq]; omega
      rw [hA, hB, hC]
    have heq : rhoQuadrant P standardFourQuadrantPartition 1 1 =
        alphaTwo P standardKitaevPartition 1 1 := hrho.trans (hsec.trans ha2.symm)
    rw [rhoQuadrant_def P standardFourQuadrantPartition 1 1,
      alphaTwo_def P standardKitaevPartition 1 1] at heq
    simp only [pow_one, hPP_mid] at heq
    exact heq
  have htr_eq : (P.op * Rx * P.op * Ry * P.op - P.op * Ry * P.op * Rx * P.op).operatorTrace =
      (P.op * Px * P.op * Py * P.op - P.op * Py * P.op * Px * P.op).operatorTrace := by
    rw [hsplit_all,
      operatorTrace_add hxy_tc (hDx_Py'.1.add (hPx_Dy'.1.add hDx_Dy'.1)),
      operatorTrace_add hDx_Py'.1 (hPx_Dy'.1.add hDx_Dy'.1),
      operatorTrace_add hPx_Dy'.1 hDx_Dy'.1,
      hDx_Py'.2, hPx_Dy'.2, hDx_Dy'.2, add_zero, add_zero, add_zero]
  change (2 * Real.pi * Complex.I) *
      (P.op * Rx * P.op * Ry * P.op - P.op * Ry * P.op * Rx * P.op).operatorTrace = _
  rw [htr_eq]
  exact hquad_eq

end TraceClassLocalization

end Papers.arxiv_2211_04510
