module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tirthankar Bhattacharyya, Sushil Singla,
   "Sequences of operator algebras converging to odd spheres in the quantum Gromov-Hausdorff
   distance", arXiv:2211.04321, https://arxiv.org/abs/2211.04321. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Calkin
public import PaperLib.Analysis.CStarAlgebra.Irreducible
public import PaperLib.Analysis.Fredholm.CalkinAlgebra
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Topology.Algebra.StarSubalgebra
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Papers.arxiv_2211_04321.BergmanSpace

import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Toeplitz Operators, Toeplitz $C^*$-Algebras, and Canonical Bergman Unitaries

Constructs Toeplitz operators $T_{\varphi, \alpha} = P_\alpha M_\varphi|_{\mathcal{H}_\alpha}$
on the generalized Bergman Hilbert spaces $\mathcal{H}_\alpha \subseteq L^2(B^{2d}, dV_\alpha)$
for $d \ge 1$ and $\alpha \ge d$, computes the exact weighted shift action of coordinate Toeplitz
operators $T_{z_j, \alpha}$ and their adjoints on the monomial Hilbert basis $(e_{k, \alpha})$,
introduces the Toeplitz $C^*$-algebra $\mathcal{T}_\alpha$, proves compactness of coordinate
Toeplitz commutators $[T_{z_i, \alpha}^*, T_{z_j, \alpha}]$, and constructs the canonical
monomial-basis unitary $U_\alpha : \mathcal{H}_\alpha \simeq \mathcal{H}_d$ and conjugation
$*$-isomorphism $\mathcal{B}(\mathcal{H}_d) \simeq_{\star} \mathcal{B}(\mathcal{H}_\alpha)$.

## Main declarations

* `Papers.«arxiv-2211.04321».bergmanProjection`, `bergmanMulCLM`, `toeplitzOp`, `toeplitzCLM`:
  orthogonal Bergman projection $P_\alpha$, bounded symbol multiplication on $L^2(dV_\alpha)$,
  and Toeplitz operator $T_{\varphi, \alpha}$ with linearity, unitality, star compatibility, norm
  bound, positivity, inner-product formula, and holomorphic right-multiplicativity.
* `Papers.«arxiv-2211.04321».coordSymbol`, `toeplitzOp_coordSymbol_basis`,
  `star_toeplitzOp_coordSymbol_basis`, `toeplitzOp_antiWick_monomial`, `coordStarSubalgebra`,
  `topologicalClosure_coordStarSubalgebra`: coordinate symbols, exact shift formulas on
  `bergmanHilbertBasis`, anti-Wick monomial factorization, and Stone--Weierstrass density.
* `Papers.«arxiv-2211.04321».toeplitzAlgebra`,
  `toeplitzAlgebra_eq_topologicalClosure_adjoin_coordSymbol`,
  `isCompactOperator_commutator_coordSymbol`, `bergmanUnitary`, `bergmanUnitaryConj`: Toeplitz
  $C^*$-algebra $\mathcal{T}_\alpha$, coordinate generator characterization, compactness of
  coordinate commutators, and canonical unitary equivalence $U_\alpha : \mathcal{H}_\alpha \simeq
  \mathcal{H}_d$.

## Source correspondence

Formalizes `arXiv:2211.04321v2` (`main.tex`):
* `\label{section2}` (`main.tex:115--118`): $P_n$, $T_{\varphi, n}$, and $\mathcal{T}_n$.
* `\label{2}` (`main.tex:122`): canonical unitary $U : \mathcal{H}_n \to \mathcal{H}_d$.
* `\label{remarks}` (`main.tex:178`, Remark 4.3): continuous-weight family $\mathcal{T}_\alpha$
  for $\alpha \in [d, \infty)$.

## Formalization notes

None. All declarations in this module depend only on standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2211_04321

open Complex ContinuousLinearMap Filter Finset Function MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators CStarAlgebra ComplexOrder ENNReal InnerProductSpace Topology

/-! ### 1. Completeness Instances, Bergman Projection, and Toeplitz Operators -/

/-- Compactness of `closedUnitBall d` as a `CompactSpace` instance on the subtype. -/
instance instCompactSpaceClosedUnitBall (d : ℕ) : CompactSpace (closedUnitBall d) :=
  isCompact_iff_compactSpace.mp (isCompact_closedUnitBall d)

private lemma isClosed_weightedBergmanSpace_all (d : ℕ) (α : ℝ) :
    IsClosed (weightedBergmanSpace d α : Set (Lp ℂ 2 (weightedBergmanMeasure d α))) := by
  rcases lt_or_ge ((d : ℝ) - 1) α with hdα | hle
  · exact isClosed_weightedBergmanSpace hdα
  · rcases le_or_gt (bergmanConst d α) 0 with hc0 | hc_pos
    · have hμ0 : weightedBergmanMeasure d α = 0 := by
        ext s hs; rw [weightedBergmanMeasure_apply d α hs, FunLike.coe_zero, Pi.zero_apply]
        have hzero : ∀ z ∈ s ∩ unitBall d, bergmanDensity d α z = 0 := fun z hz ↦ by
          rw [bergmanDensity_apply, ENNReal.ofReal_eq_zero]
          exact mul_nonpos_of_nonpos_of_nonneg hc0
            (Real.rpow_nonneg (by nlinarith [mem_unitBall_iff.mp hz.2, norm_nonneg z]) _)
        rw [setLIntegral_congr_fun (hs.inter (measurableSet_unitBall d)) hzero, lintegral_zero]
      have huniv : (weightedBergmanSpace d α : Set (Lp ℂ 2 (weightedBergmanMeasure d α))) =
          Set.univ := by
        ext u; simp only [SetLike.mem_coe, mem_weightedBergmanSpace_iff, Set.mem_univ, iff_true]
        exact ⟨0, differentiableOn_const 0, by
          rw [Filter.EventuallyEq, ae_iff]
          exact le_antisymm ((measure_mono (Set.subset_univ _)).trans (by rw [hμ0]; simp))
            (by positivity)⟩
      exact huniv ▸ isClosed_univ
    · have hd_sub : (d : ℝ) - 1 < (d : ℝ) := by linarith
      have hac_vol : volume.restrict (unitBall d) ≪ weightedBergmanMeasure d α := by
        rw [weightedBergmanMeasure_def, funext (bergmanDensity_eq_ofReal_bergmanRealWeight d α)]
        refine MeasureTheory.absolutelyContinuous_withDensity_ofReal
          (measurable_bergmanRealWeight d α).aemeasurable
          (ae_restrict_of_forall_mem (measurableSet_unitBall d) fun z hz ↦ ?_)
        rw [bergmanRealWeight_apply]
        exact mul_pos hc_pos
          (Real.rpow_pos_of_pos (by nlinarith [mem_unitBall_iff.mp hz, norm_nonneg z]) _)
      set c : ℝ := bergmanConst d (d : ℝ) / bergmanConst d α
      have hc : 0 < c := div_pos (bergmanConst_pos le_rfl) hc_pos
      have hdens_le : ∀ z ∈ unitBall d,
          bergmanDensity d (d : ℝ) z ≤ ENNReal.ofReal c * bergmanDensity d α z := fun z hz ↦ by
        rw [bergmanDensity_apply, bergmanDensity_apply, sub_self, Real.rpow_zero, mul_one,
          ← ENNReal.ofReal_mul hc.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_unitBall_iff.mp hz, norm_nonneg z]
        have h1z_le : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z‖]
        have hge1 : 1 ≤ (1 - ‖z‖ ^ 2) ^ (α - (d : ℝ)) :=
          (Real.rpow_zero _).symm.trans_le
            (Real.rpow_le_rpow_of_exponent_ge h1z h1z_le (by linarith : α - (d : ℝ) ≤ 0))
        calc bergmanConst d (d : ℝ) = (c * bergmanConst d α) * 1 := by
              rw [div_mul_cancel₀ _ hc_pos.ne', mul_one]
          _ ≤ (c * bergmanConst d α) * (1 - ‖z‖ ^ 2) ^ (α - (d : ℝ)) :=
              mul_le_mul_of_nonneg_left hge1 (mul_nonneg hc.le hc_pos.le)
          _ = c * (bergmanConst d α * (1 - ‖z‖ ^ 2) ^ (α - (d : ℝ))) := mul_assoc _ _ _
      have heLp_le : ∀ {g : EuclideanSpace ℂ (Fin d) → ℂ},
          MemLp g 2 (weightedBergmanMeasure d α) →
          MemLp g 2 (weightedBergmanMeasure d (d : ℝ)) ∧
            eLpNorm g 2 (weightedBergmanMeasure d (d : ℝ)) ≤
              ENNReal.ofReal (Real.sqrt c) * eLpNorm g 2 (weightedBergmanMeasure d α) := by
        intro g hg
        have hg_vol := hg.aestronglyMeasurable.mono_ac hac_vol
        have hg_d : AEStronglyMeasurable g (weightedBergmanMeasure d (d : ℝ)) :=
          hg_vol.mono_ac (weightedBergmanMeasure_absolutelyContinuous d (d : ℝ))
        have hlint : ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) ∂weightedBergmanMeasure d (d : ℝ) ≤
            ENNReal.ofReal c * ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) ∂weightedBergmanMeasure d α := by
          rw [weightedBergmanMeasure_def, weightedBergmanMeasure_def,
            lintegral_withDensity_eq_lintegral_mul₀
              (measurable_bergmanDensity d (d : ℝ)).aemeasurable (hg_vol.eNorm.pow_const (2 : ℝ)),
            lintegral_withDensity_eq_lintegral_mul₀
              (measurable_bergmanDensity d α).aemeasurable (hg_vol.eNorm.pow_const (2 : ℝ)),
            ← lintegral_const_mul'' _ ((measurable_bergmanDensity d α).aemeasurable.restrict.mul
              (hg_vol.eNorm.pow_const (2 : ℝ)))]
          refine setLIntegral_mono' (measurableSet_unitBall d) fun z hz ↦ ?_
          dsimp only [Pi.mul_apply]
          exact (mul_le_mul_of_nonneg_right (hdens_le z hz) (by positivity)).trans_eq
            (mul_assoc _ _ _)
        have hpow := (ENNReal.rpow_le_rpow hlint (by norm_num : (0 : ℝ) ≤ 2⁻¹)).trans_eq
          (ENNReal.mul_rpow_of_nonneg _ _ (by norm_num))
        have heLp : eLpNorm g 2 (weightedBergmanMeasure d (d : ℝ)) ≤
            ENNReal.ofReal (Real.sqrt c) * eLpNorm g 2 (weightedBergmanMeasure d α) := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg_d,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
              hg.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div]
          rwa [show (ENNReal.ofReal c) ^ (2⁻¹ : ℝ) = ENNReal.ofReal (Real.sqrt c) by
            rw [Real.sqrt_eq_rpow, one_div, ENNReal.ofReal_rpow_of_nonneg hc.le (by norm_num)]]
            at hpow
        exact ⟨memLp_iff.mpr (heLp.trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)), heLp⟩
      refine IsSeqClosed.isClosed fun v u hv hlim ↦ ?_
      let f : ℕ → EuclideanSpace ℂ (Fin d) → ℂ := fun n ↦ bergmanRep ⟨v n, hv n⟩
      have hf_d (n : ℕ) : MemLp (f n) 2 (weightedBergmanMeasure d (d : ℝ)) :=
        (heLp_le (memLp_bergmanRep ⟨v n, hv n⟩)).1
      let w : ℕ → Lp ℂ 2 (weightedBergmanMeasure d (d : ℝ)) := fun n ↦ (hf_d n).toLp (f n)
      have hw_mem (n : ℕ) : w n ∈ weightedBergmanSpace d (d : ℝ) :=
        mem_weightedBergmanSpace_iff.mpr
          ⟨f n, differentiableOn_bergmanRep ⟨v n, hv n⟩, (hf_d n).coeFn_toLp⟩
      have hw_cauchy : CauchySeq w := by
        rw [Metric.cauchySeq_iff]; intro ε hε
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε / (Real.sqrt c + 1))
          (div_pos hε (by positivity))
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        have hdiff_α : MemLp (f m - f n) 2 (weightedBergmanMeasure d α) :=
          (memLp_bergmanRep ⟨v m, hv m⟩).sub (memLp_bergmanRep ⟨v n, hv n⟩)
        have hae_w : (w m - w n : Lp ℂ 2 (weightedBergmanMeasure d (d : ℝ)))
            =ᵐ[weightedBergmanMeasure d (d : ℝ)] f m - f n :=
          (Lp.coeFn_sub (w m) (w n)).trans ((hf_d m).coeFn_toLp.sub (hf_d n).coeFn_toLp)
        have hae_v : (v m - v n : Lp ℂ 2 (weightedBergmanMeasure d α))
            =ᵐ[weightedBergmanMeasure d α] f m - f n :=
          (Lp.coeFn_sub (v m) (v n)).trans
            ((coeFn_ae_eq_bergmanRep ⟨v m, hv m⟩).sub (coeFn_ae_eq_bergmanRep ⟨v n, hv n⟩))
        have htoR := (ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdiff_α.eLpNorm_ne_top)
          (heLp_le hdiff_α).2).trans_eq (by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg c),
              ← eLpNorm_congr_ae hae_v, ← Lp.norm_def])
        rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hae_w]
        calc (eLpNorm (f m - f n) 2 (weightedBergmanMeasure d (d : ℝ))).toReal
            ≤ Real.sqrt c * ‖v m - v n‖ := htoR
          _ ≤ (Real.sqrt c + 1) * dist (v m) (v n) := by
              rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ < (Real.sqrt c + 1) * (ε / (Real.sqrt c + 1)) :=
              mul_lt_mul_of_pos_left (hN m hm n hn) (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)
      obtain ⟨ud, hud_lim⟩ := cauchySeq_tendsto_of_complete hw_cauchy
      have hud_mem : ud ∈ weightedBergmanSpace d (d : ℝ) :=
        (isClosed_weightedBergmanSpace hd_sub).mem_of_tendsto hud_lim (Eventually.of_forall hw_mem)
      obtain ⟨ns, hns, hns_v⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
      obtain ⟨ms, hms, hms_w⟩ :=
        (tendstoInMeasure_of_tendsto_Lp (hud_lim.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
      rw [SetLike.mem_coe, mem_weightedBergmanSpace_iff]
      refine ⟨bergmanRep ⟨ud, hud_mem⟩, differentiableOn_bergmanRep ⟨ud, hud_mem⟩, ?_⟩
      have hv_vol : ∀ᵐ z ∂volume.restrict (unitBall d),
          Tendsto (fun j ↦ f (ns (ms j)) z) atTop (𝓝 (u z)) := by
        filter_upwards [hac_vol.ae_le hns_v,
          hac_vol.ae_le (ae_all_iff.mpr fun n ↦ coeFn_ae_eq_bergmanRep ⟨v n, hv n⟩)] with z hz hfz
        exact (hz.comp hms.tendsto_atTop).congr fun j ↦ hfz (ns (ms j))
      have hw_vol : ∀ᵐ z ∂volume.restrict (unitBall d),
          Tendsto (fun j ↦ f (ns (ms j)) z) atTop (𝓝 (bergmanRep ⟨ud, hud_mem⟩ z)) := by
        have hac_d := volume_restrict_unitBall_absolutelyContinuous hd_sub
        filter_upwards [hac_d.ae_le hms_w,
          hac_d.ae_le (ae_all_iff.mpr fun n ↦ (hf_d n).coeFn_toLp),
          hac_d.ae_le (coeFn_ae_eq_bergmanRep ⟨ud, hud_mem⟩)] with z hz hfw hud_ae
        exact (hud_ae ▸ hz).congr fun j ↦ hfw (ns (ms j))
      have heq_vol : (u : EuclideanSpace ℂ (Fin d) → ℂ) =ᵐ[volume.restrict (unitBall d)]
          bergmanRep ⟨ud, hud_mem⟩ := by
        filter_upwards [hv_vol, hw_vol] with z h1 h2 using tendsto_nhds_unique h1 h2
      exact (weightedBergmanMeasure_absolutelyContinuous d α).ae_eq heq_vol

/-- Norm-closedness instance for `weightedBergmanSpace d α` in $L^2(dV_\alpha)$. -/
instance instIsClosedWeightedBergmanSpace (d : ℕ) (α : ℝ) :
    IsClosed (weightedBergmanSpace d α : Set (Lp ℂ 2 (weightedBergmanMeasure d α))) :=
  isClosed_weightedBergmanSpace_all d α

/-- Hilbert-space completeness instance for `weightedBergmanSpace d α`. -/
instance instCompleteSpaceWeightedBergmanSpace (d : ℕ) (α : ℝ) :
    CompleteSpace (weightedBergmanSpace d α) :=
  (instIsClosedWeightedBergmanSpace d α).completeSpace_coe

/-- The orthogonal Bergman projection $P_\alpha : L^2(B^{2d}, dV_\alpha) \to \mathcal{H}_\alpha$
onto `weightedBergmanSpace d α` (`main.tex:115`). -/
def bergmanProjection {d : ℕ} (_hd : 0 < d) {α : ℝ} (_hdα : (d : ℝ) ≤ α) :
    Lp ℂ 2 (weightedBergmanMeasure d α) →L[ℂ] weightedBergmanSpace d α :=
  (weightedBergmanSpace d α).orthogonalProjectionOnto

theorem bergmanProjection_def {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    bergmanProjection hd hdα = (weightedBergmanSpace d α).orthogonalProjectionOnto := by rfl

@[simp, grind =]
theorem bergmanProjection_coe {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (u : weightedBergmanSpace d α) :
    bergmanProjection hd hdα (u : Lp ℂ 2 (weightedBergmanMeasure d α)) = u :=
  (weightedBergmanSpace d α).orthogonalProjectionOnto_mem_subspace_eq_self u

@[simp]
theorem bergmanProjection_comp_subtypeL {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    (bergmanProjection hd hdα).comp (weightedBergmanSpace d α).subtypeL =
      ContinuousLinearMap.id ℂ (weightedBergmanSpace d α) := by
  ext u : 1; exact bergmanProjection_coe hd hdα u

theorem adjoint_bergmanProjection {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    (bergmanProjection hd hdα).adjoint = (weightedBergmanSpace d α).subtypeL :=
  (weightedBergmanSpace d α).adjoint_orthogonalProjectionOnto

theorem adjoint_subtypeL_weightedBergmanSpace {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    (weightedBergmanSpace d α).subtypeL.adjoint = bergmanProjection hd hdα :=
  (weightedBergmanSpace d α).adjoint_subtypeL

theorem norm_bergmanProjection_le {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    ‖bergmanProjection hd hdα‖ ≤ 1 :=
  (weightedBergmanSpace d α).orthogonalProjectionOnto_norm_le

theorem inner_bergmanProjection_right {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (u : weightedBergmanSpace d α) (f : Lp ℂ 2 (weightedBergmanMeasure d α)) :
    ⟪u, bergmanProjection hd hdα f⟫_ℂ =
      ⟪(u : Lp ℂ 2 (weightedBergmanMeasure d α)), f⟫_ℂ := by
  rw [← adjoint_subtypeL_weightedBergmanSpace hd hdα, ContinuousLinearMap.adjoint_inner_right]
  rfl

/-- Zero-extension of a continuous symbol $\varphi \in C(\overline{B}^{2d}, \mathbb{C})$ to
`EuclideanSpace ℂ (Fin d)`. -/
def closedUnitBallExtend {d : ℕ} (φ : C(closedUnitBall d, ℂ))
    (z : EuclideanSpace ℂ (Fin d)) : ℂ :=
  @dite _ (z ∈ closedUnitBall d) (Classical.propDecidable _) (fun hz ↦ φ ⟨z, hz⟩) (fun _ ↦ 0)

theorem closedUnitBallExtend_def {d : ℕ} (φ : C(closedUnitBall d, ℂ))
    (z : EuclideanSpace ℂ (Fin d)) :
    closedUnitBallExtend φ z =
      @dite _ (z ∈ closedUnitBall d) (Classical.propDecidable _)
        (fun hz ↦ φ ⟨z, hz⟩) (fun _ ↦ 0) := by rfl

@[simp, grind =]
theorem closedUnitBallExtend_of_mem {d : ℕ} (φ : C(closedUnitBall d, ℂ))
    {z : EuclideanSpace ℂ (Fin d)} (hz : z ∈ closedUnitBall d) :
    closedUnitBallExtend φ z = φ ⟨z, hz⟩ := by
  rw [closedUnitBallExtend_def]; split_ifs; rfl

@[simp, grind =]
theorem closedUnitBallExtend_of_notMem {d : ℕ} (φ : C(closedUnitBall d, ℂ))
    {z : EuclideanSpace ℂ (Fin d)} (hz : z ∉ closedUnitBall d) :
    closedUnitBallExtend φ z = 0 := by
  rw [closedUnitBallExtend_def]; split_ifs; rfl

theorem closedUnitBallExtend_of_mem_unitBall {d : ℕ} (φ : C(closedUnitBall d, ℂ))
    {z : EuclideanSpace ℂ (Fin d)} (hz : z ∈ unitBall d) :
    closedUnitBallExtend φ z = φ ⟨z, unitBall_subset_closedUnitBall d hz⟩ :=
  closedUnitBallExtend_of_mem φ (unitBall_subset_closedUnitBall d hz)

theorem continuousOn_closedUnitBallExtend {d : ℕ} (φ : C(closedUnitBall d, ℂ)) :
    ContinuousOn (closedUnitBallExtend φ) (closedUnitBall d) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (closedUnitBall d).domRestrict (closedUnitBallExtend φ) = φ := by
    ext ⟨z, hz⟩; exact closedUnitBallExtend_of_mem φ hz
  exact heq ▸ φ.continuous

theorem norm_closedUnitBallExtend_le {d : ℕ} (φ : C(closedUnitBall d, ℂ))
    (z : EuclideanSpace ℂ (Fin d)) :
    ‖closedUnitBallExtend φ z‖ ≤ ‖φ‖ := by
  by_cases hz : z ∈ closedUnitBall d
  · rw [closedUnitBallExtend_of_mem φ hz]; exact ContinuousMap.norm_coe_le_norm φ ⟨z, hz⟩
  · rw [closedUnitBallExtend_of_notMem φ hz, norm_zero]; exact norm_nonneg φ

private lemma aestronglyMeasurable_closedUnitBallExtend (d : ℕ) (α : ℝ)
    (φ : C(closedUnitBall d, ℂ)) :
    AEStronglyMeasurable (closedUnitBallExtend φ) (weightedBergmanMeasure d α) :=
  (((continuousOn_closedUnitBallExtend φ).mono
    (unitBall_subset_closedUnitBall d)).aestronglyMeasurable
    (measurableSet_unitBall d)).mono_ac (weightedBergmanMeasure_absolutelyContinuous d α)

/-- Multiplication by `closedUnitBallExtend φ` preserves $L^2(dV_\alpha)$ membership. -/
theorem memLp_closedUnitBallExtend_mul (d : ℕ) (α : ℝ) (φ : C(closedUnitBall d, ℂ))
    (f : Lp ℂ 2 (weightedBergmanMeasure d α)) :
    MemLp (fun z ↦ closedUnitBallExtend φ z * f z) 2 (weightedBergmanMeasure d α) := by
  refine ((Lp.memLp f).const_smul (‖φ‖ : ℂ)).mono
    ((aestronglyMeasurable_closedUnitBallExtend d α φ).mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun z ↦ ?_)
  rw [norm_mul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg φ)]
  exact mul_le_mul_of_nonneg_right (norm_closedUnitBallExtend_le φ z) (norm_nonneg _)

private lemma norm_toLp_closedUnitBallExtend_mul_le (d : ℕ) (α : ℝ) (φ : C(closedUnitBall d, ℂ))
    (f : Lp ℂ 2 (weightedBergmanMeasure d α)) :
    ‖(memLp_closedUnitBallExtend_mul d α φ f).toLp
        (fun z ↦ closedUnitBallExtend φ z * f z)‖ ≤ ‖φ‖ * ‖f‖ := by
  have hle : eLpNorm (fun z ↦ closedUnitBallExtend φ z * f z) 2 (weightedBergmanMeasure d α) ≤
      eLpNorm ((‖φ‖ : ℂ) • (f : EuclideanSpace ℂ (Fin d) → ℂ)) 2 (weightedBergmanMeasure d α) := by
    refine eLpNorm_mono (memLp_closedUnitBallExtend_mul d α φ f).aestronglyMeasurable fun z ↦ ?_
    rw [norm_mul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg φ)]
    exact mul_le_mul_of_nonneg_right (norm_closedUnitBallExtend_le φ z) (norm_nonneg _)
  rw [Lp.norm_toLp]
  refine (ENNReal.toReal_mono (((Lp.memLp f).const_smul (‖φ‖ : ℂ)).eLpNorm_ne_top) hle).trans_eq ?_
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, ← Lp.norm_def]
  simp

/-- Bounded multiplication operator $M_\varphi : L^2(dV_\alpha) \to L^2(dV_\alpha)$ attached to a
continuous symbol $\varphi \in C(\overline{B}^{2d}, \mathbb{C})$. -/
def bergmanMulCLM (d : ℕ) (α : ℝ) (φ : C(closedUnitBall d, ℂ)) :
    Lp ℂ 2 (weightedBergmanMeasure d α) →L[ℂ] Lp ℂ 2 (weightedBergmanMeasure d α) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_closedUnitBallExtend_mul d α φ f).toLp
        (fun z ↦ closedUnitBallExtend φ z * f z)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(memLp_closedUnitBallExtend_mul d α φ (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_closedUnitBallExtend_mul d α φ f).toLp _)
            ((memLp_closedUnitBallExtend_mul d α φ g).toLp _),
          (memLp_closedUnitBallExtend_mul d α φ f).coeFn_toLp,
          (memLp_closedUnitBallExtend_mul d α φ g).coeFn_toLp,
          Lp.coeFn_add f g] with z hfg hadd hf hg hfg_in
        rw [hfg, hadd, Pi.add_apply, hf, hg, hfg_in, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(memLp_closedUnitBallExtend_mul d α φ (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_closedUnitBallExtend_mul d α φ f).toLp _),
          (memLp_closedUnitBallExtend_mul d α φ f).coeFn_toLp,
          Lp.coeFn_smul c f] with z hcf hsmul hf hcf_in
        rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf, hcf_in, Pi.smul_apply]
        simp [mul_left_comm] }
    ‖φ‖ (norm_toLp_closedUnitBallExtend_mul_le d α φ)

theorem bergmanMulCLM_def (d : ℕ) (α : ℝ) (φ : C(closedUnitBall d, ℂ))
    (f : Lp ℂ 2 (weightedBergmanMeasure d α)) :
    bergmanMulCLM d α φ f =
      (memLp_closedUnitBallExtend_mul d α φ f).toLp
        (fun z ↦ closedUnitBallExtend φ z * f z) := by rfl

theorem coeFn_bergmanMulCLM (d : ℕ) (α : ℝ) (φ : C(closedUnitBall d, ℂ))
    (f : Lp ℂ 2 (weightedBergmanMeasure d α)) :
    (bergmanMulCLM d α φ f : EuclideanSpace ℂ (Fin d) → ℂ)
      =ᵐ[weightedBergmanMeasure d α] fun z ↦ closedUnitBallExtend φ z * f z :=
  (memLp_closedUnitBallExtend_mul d α φ f).coeFn_toLp

theorem norm_bergmanMulCLM_le (d : ℕ) (α : ℝ) (φ : C(closedUnitBall d, ℂ)) :
    ‖bergmanMulCLM d α φ‖ ≤ ‖φ‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg φ) (norm_toLp_closedUnitBallExtend_mul_le d α φ)

@[simp]
theorem bergmanMulCLM_zero (d : ℕ) (α : ℝ) : bergmanMulCLM d α 0 = 0 := by
  ext f : 1; rw [zero_apply]; apply Lp.ext
  filter_upwards [coeFn_bergmanMulCLM d α 0 f,
    Lp.coeFn_zero ℂ 2 (weightedBergmanMeasure d α)] with z hf h0
  rw [hf, h0]; by_cases hz : z ∈ closedUnitBall d <;> simp [hz]

@[simp]
theorem bergmanMulCLM_one (d : ℕ) (α : ℝ) : bergmanMulCLM d α 1 = 1 := by
  ext f : 1; rw [one_apply_eq_self]; apply Lp.ext
  filter_upwards [coeFn_bergmanMulCLM d α 1 f,
    ae_mem_unitBall_weightedBergmanMeasure d α] with z hf hz
  rw [hf, closedUnitBallExtend_of_mem_unitBall 1 hz, ContinuousMap.one_apply, one_mul]

theorem bergmanMulCLM_add (d : ℕ) (α : ℝ) (φ ψ : C(closedUnitBall d, ℂ)) :
    bergmanMulCLM d α (φ + ψ) = bergmanMulCLM d α φ + bergmanMulCLM d α ψ := by
  ext f : 1; rw [add_apply]; apply Lp.ext
  filter_upwards [coeFn_bergmanMulCLM d α (φ + ψ) f,
    Lp.coeFn_add (bergmanMulCLM d α φ f) (bergmanMulCLM d α ψ f),
    coeFn_bergmanMulCLM d α φ f, coeFn_bergmanMulCLM d α ψ f] with z h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4]
  by_cases hz : z ∈ closedUnitBall d <;> simp [hz, add_mul]

theorem bergmanMulCLM_smul (d : ℕ) (α : ℝ) (c : ℂ) (φ : C(closedUnitBall d, ℂ)) :
    bergmanMulCLM d α (c • φ) = c • bergmanMulCLM d α φ := by
  ext f : 1; rw [smul_apply]; apply Lp.ext
  filter_upwards [coeFn_bergmanMulCLM d α (c • φ) f,
    Lp.coeFn_smul c (bergmanMulCLM d α φ f),
    coeFn_bergmanMulCLM d α φ f] with z h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3]
  by_cases hz : z ∈ closedUnitBall d <;> simp [hz, mul_assoc]

theorem bergmanMulCLM_mul (d : ℕ) (α : ℝ) (φ ψ : C(closedUnitBall d, ℂ)) :
    bergmanMulCLM d α (φ * ψ) = bergmanMulCLM d α φ * bergmanMulCLM d α ψ := by
  ext f : 1; rw [mul_apply_eq_comp]; apply Lp.ext
  filter_upwards [coeFn_bergmanMulCLM d α (φ * ψ) f,
    coeFn_bergmanMulCLM d α φ (bergmanMulCLM d α ψ f),
    coeFn_bergmanMulCLM d α ψ f] with z h1 h2 h3
  rw [h1, h2, h3]
  by_cases hz : z ∈ closedUnitBall d <;> simp [hz, mul_assoc]

@[simp]
theorem star_bergmanMulCLM (d : ℕ) (α : ℝ) (φ : C(closedUnitBall d, ℂ)) :
    star (bergmanMulCLM d α φ) = bergmanMulCLM d α (star φ) := by
  ext f : 1; refine ext_inner_left ℂ fun g ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_bergmanMulCLM d α φ g,
    coeFn_bergmanMulCLM d α (star φ) f] with z h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply]
  by_cases hz : z ∈ closedUnitBall d <;> simp [hz, mul_comm, mul_left_comm]

/-- The Toeplitz operator $T_{\varphi, \alpha} = P_\alpha M_\varphi|_{\mathcal{H}_\alpha} :
\mathcal{H}_\alpha \to \mathcal{H}_\alpha$ on `weightedBergmanSpace d α` with continuous symbol
$\varphi \in C(\overline{B}^{2d}, \mathbb{C})$ (`main.tex:115, 178`). -/
def toeplitzOp {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (φ : C(closedUnitBall d, ℂ)) :
    weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α :=
  (bergmanProjection hd hdα).comp ((bergmanMulCLM d α φ).comp (weightedBergmanSpace d α).subtypeL)

theorem toeplitzOp_def {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (φ : C(closedUnitBall d, ℂ)) :
    toeplitzOp hd hdα φ =
      (bergmanProjection hd hdα).comp
        ((bergmanMulCLM d α φ).comp (weightedBergmanSpace d α).subtypeL) := by rfl

@[simp, grind =]
theorem toeplitzOp_apply {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (φ : C(closedUnitBall d, ℂ)) (u : weightedBergmanSpace d α) :
    toeplitzOp hd hdα φ u =
      bergmanProjection hd hdα
        (bergmanMulCLM d α φ (u : Lp ℂ 2 (weightedBergmanMeasure d α))) := by rfl

/-- Inner-product characterization of `toeplitzOp` via `bergmanMulCLM`. -/
theorem inner_toeplitzOp_eq_inner_bergmanMulCLM {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (φ : C(closedUnitBall d, ℂ)) (u v : weightedBergmanSpace d α) :
    ⟪u, toeplitzOp hd hdα φ v⟫_ℂ =
      ⟪(u : Lp ℂ 2 (weightedBergmanMeasure d α)),
        bergmanMulCLM d α φ (v : Lp ℂ 2 (weightedBergmanMeasure d α))⟫_ℂ := by
  rw [toeplitzOp_apply, inner_bergmanProjection_right]

/-- Bochner-integral formula for $\langle u, T_{\varphi, \alpha} v \rangle_{\mathcal{H}_\alpha}$. -/
theorem inner_toeplitzOp {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (φ : C(closedUnitBall d, ℂ)) (u v : weightedBergmanSpace d α) :
    ⟪u, toeplitzOp hd hdα φ v⟫_ℂ =
      ∫ z, starRingEnd ℂ (bergmanRep u z) * (closedUnitBallExtend φ z * bergmanRep v z)
        ∂weightedBergmanMeasure d α := by
  rw [inner_toeplitzOp_eq_inner_bergmanMulCLM, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ae_eq_bergmanRep u, coeFn_bergmanMulCLM d α φ v,
    coeFn_ae_eq_bergmanRep v] with z hu hmul hv
  rw [hu, hmul, hv, RCLike.inner_apply, mul_comm]

@[simp]
theorem toeplitzOp_zero {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    toeplitzOp hd hdα 0 = 0 := by simp [toeplitzOp_def]

@[simp]
theorem toeplitzOp_one {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    toeplitzOp hd hdα 1 = 1 := by
  rw [toeplitzOp_def, bergmanMulCLM_one]; exact bergmanProjection_comp_subtypeL hd hdα

theorem toeplitzOp_add {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (φ ψ : C(closedUnitBall d, ℂ)) :
    toeplitzOp hd hdα (φ + ψ) = toeplitzOp hd hdα φ + toeplitzOp hd hdα ψ := by
  rw [toeplitzOp_def, bergmanMulCLM_add, add_comp, comp_add, ← toeplitzOp_def, ← toeplitzOp_def]

theorem toeplitzOp_smul {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (c : ℂ) (φ : C(closedUnitBall d, ℂ)) :
    toeplitzOp hd hdα (c • φ) = c • toeplitzOp hd hdα φ := by
  rw [toeplitzOp_def, bergmanMulCLM_smul, smul_comp, comp_smul, ← toeplitzOp_def]

theorem toeplitzOp_neg {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (φ : C(closedUnitBall d, ℂ)) :
    toeplitzOp hd hdα (-φ) = -toeplitzOp hd hdα φ := by
  simpa using toeplitzOp_smul hd hdα (-1) φ

theorem toeplitzOp_sub {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (φ ψ : C(closedUnitBall d, ℂ)) :
    toeplitzOp hd hdα (φ - ψ) = toeplitzOp hd hdα φ - toeplitzOp hd hdα ψ := by
  rw [sub_eq_add_neg, toeplitzOp_add, toeplitzOp_neg, sub_eq_add_neg]

/-- Adjoint / `star` compatibility of Toeplitz operators:
$(T_{\varphi, \alpha})^* = T_{\overline{\varphi}, \alpha}$. -/
@[simp]
theorem star_toeplitzOp {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (φ : C(closedUnitBall d, ℂ)) :
    star (toeplitzOp hd hdα φ) = toeplitzOp hd hdα (star φ) := by
  rw [ContinuousLinearMap.star_eq_adjoint, toeplitzOp_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, adjoint_bergmanProjection hd hdα,
    adjoint_subtypeL_weightedBergmanSpace hd hdα, ← ContinuousLinearMap.star_eq_adjoint,
    star_bergmanMulCLM, ContinuousLinearMap.comp_assoc, ← toeplitzOp_def]

/-- Operator-norm bound $\lVert T_{\varphi, \alpha} \rVert \le \lVert \varphi \rVert_\infty$. -/
theorem norm_toeplitzOp_le {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (φ : C(closedUnitBall d, ℂ)) :
    ‖toeplitzOp hd hdα φ‖ ≤ ‖φ‖ := by
  have hsub : ‖(weightedBergmanSpace d α).subtypeL‖ ≤ 1 :=
    (weightedBergmanSpace d α).subtypeₗᵢ.norm_toContinuousLinearMap_le
  rw [toeplitzOp_def]
  calc ‖(bergmanProjection hd hdα).comp
          ((bergmanMulCLM d α φ).comp (weightedBergmanSpace d α).subtypeL)‖
      ≤ ‖bergmanProjection hd hdα‖ *
          ‖(bergmanMulCLM d α φ).comp (weightedBergmanSpace d α).subtypeL‖ := opNorm_comp_le _ _
    _ ≤ 1 * (‖bergmanMulCLM d α φ‖ * ‖(weightedBergmanSpace d α).subtypeL‖) := by
          gcongr
          · exact norm_bergmanProjection_le hd hdα
          · exact opNorm_comp_le _ _
    _ ≤ 1 * (‖φ‖ * 1) := by gcongr; exact norm_bergmanMulCLM_le d α φ
    _ = ‖φ‖ := by ring

/-- Continuous linear symbol-to-operator map $\varphi \mapsto T_{\varphi, \alpha}$. -/
def toeplitzCLM {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    C(closedUnitBall d, ℂ) →L[ℂ] (weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) :=
  LinearMap.mkContinuous
    { toFun := toeplitzOp hd hdα
      map_add' := toeplitzOp_add hd hdα
      map_smul' := fun c φ ↦ by simpa using toeplitzOp_smul hd hdα c φ }
    1 fun φ ↦ by
      change ‖toeplitzOp hd hdα φ‖ ≤ 1 * ‖φ‖; rw [one_mul]; exact norm_toeplitzOp_le hd hdα φ

theorem toeplitzCLM_def {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (φ : C(closedUnitBall d, ℂ)) : toeplitzCLM hd hdα φ = toeplitzOp hd hdα φ := by rfl

@[simp, grind =]
theorem toeplitzCLM_apply {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (φ : C(closedUnitBall d, ℂ)) : toeplitzCLM hd hdα φ = toeplitzOp hd hdα φ := by rfl

theorem norm_toeplitzCLM_le {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    ‖toeplitzCLM hd hdα‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Positivity of Toeplitz operators: if $0 \le \varphi$ pointwise on $\overline{B}^{2d}$, then
$0 \le T_{\varphi, \alpha}$ in $\mathcal{B}(\mathcal{H}_\alpha)$. -/
theorem toeplitzOp_nonneg {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    {φ : C(closedUnitBall d, ℂ)} (hφ : 0 ≤ φ) :
    0 ≤ toeplitzOp hd hdα φ := by
  let ψ : C(closedUnitBall d, ℂ) :=
    ⟨fun x ↦ (Real.sqrt (φ x).re : ℂ),
      Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp (Complex.continuous_re.comp φ.continuous))⟩
  have hsq : star ψ * ψ = φ := by
    ext x
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp (ContinuousMap.le_def.mp hφ x)
    change star (Real.sqrt (φ x).re : ℂ) * (Real.sqrt (φ x).re : ℂ) = φ x
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt hre]
    exact Complex.ext rfl him
  have hmul : bergmanMulCLM d α φ =
      (bergmanMulCLM d α ψ).adjoint.comp (bergmanMulCLM d α ψ) := by
    rw [← hsq, bergmanMulCLM_mul, ← star_bergmanMulCLM, ContinuousLinearMap.star_eq_adjoint]
    rfl
  have hposM : (bergmanMulCLM d α φ).IsPositive :=
    hmul ▸ ContinuousLinearMap.isPositive_adjoint_comp_self (bergmanMulCLM d α ψ)
  rw [ContinuousLinearMap.nonneg_iff_isPositive, toeplitzOp_def, ← ContinuousLinearMap.comp_assoc,
    bergmanProjection_def]
  exact hposM.orthogonalProjectionOnto_comp (weightedBergmanSpace d α)

/-- If $\psi \in C(\overline{B}^{2d}, \mathbb{C})$ is holomorphic on $B^{2d}$, then $M_\psi$ maps
$\mathcal{H}_\alpha$ into itself, so $P_\alpha M_\psi u = M_\psi u$ as $L^2(dV_\alpha)$ elements. -/
theorem subtypeL_toeplitzOp_of_differentiableOn {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    {ψ : C(closedUnitBall d, ℂ)} (hψ : DifferentiableOn ℂ (closedUnitBallExtend ψ) (unitBall d))
    (u : weightedBergmanSpace d α) :
    ((toeplitzOp hd hdα ψ u : weightedBergmanSpace d α) : Lp ℂ 2 (weightedBergmanMeasure d α)) =
      bergmanMulCLM d α ψ (u : Lp ℂ 2 (weightedBergmanMeasure d α)) := by
  have hmem : bergmanMulCLM d α ψ (u : Lp ℂ 2 (weightedBergmanMeasure d α)) ∈
      weightedBergmanSpace d α := by
    rw [mem_weightedBergmanSpace_iff]
    refine ⟨fun z ↦ closedUnitBallExtend ψ z * bergmanRep u z,
      hψ.mul (differentiableOn_bergmanRep u), ?_⟩
    filter_upwards [coeFn_bergmanMulCLM d α ψ u, coeFn_ae_eq_bergmanRep u] with z h1 h2
    rw [h1, h2]
  simpa only [toeplitzOp_apply, bergmanProjection_def, Submodule.coe_orthogonalProjectionOnto_apply]
    using (weightedBergmanSpace d α).starProjection_eq_self_iff.mpr hmem

/-- Pointwise evaluation of `bergmanRep (toeplitzOp hd hdα ψ u)` on `unitBall d` when $\psi$ is
holomorphic on $B^{2d}$. -/
theorem bergmanRep_toeplitzOp_of_differentiableOn {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) {ψ : C(closedUnitBall d, ℂ)}
    (hψ : DifferentiableOn ℂ (closedUnitBallExtend ψ) (unitBall d))
    (u : weightedBergmanSpace d α) {z : EuclideanSpace ℂ (Fin d)} (hz : z ∈ unitBall d) :
    bergmanRep (toeplitzOp hd hdα ψ u) z =
      ψ ⟨z, unitBall_subset_closedUnitBall d hz⟩ * bergmanRep u z := by
  have hdα' : (d : ℝ) - 1 < α := by linarith
  have hae : ((toeplitzOp hd hdα ψ u : weightedBergmanSpace d α) :
      Lp ℂ 2 (weightedBergmanMeasure d α)) =ᵐ[weightedBergmanMeasure d α]
      fun w ↦ closedUnitBallExtend ψ w * bergmanRep u w := by
    rw [subtypeL_toeplitzOp_of_differentiableOn hd hdα hψ u]
    filter_upwards [coeFn_bergmanMulCLM d α ψ u, coeFn_ae_eq_bergmanRep u] with w h1 h2
    rw [h1, h2]
  have heq := eqOn_bergmanRep hdα' (hψ.mul (differentiableOn_bergmanRep u)) hae hz
  dsimp only [Pi.mul_apply] at heq
  rwa [closedUnitBallExtend_of_mem_unitBall ψ hz] at heq

/-- Holomorphic right-multiplicativity: if $\psi \in C(\overline{B}^{2d}, \mathbb{C})$ is
holomorphic on $B^{2d}$, then $T_{\varphi \psi, \alpha} = T_{\varphi, \alpha} T_{\psi, \alpha}$. -/
theorem toeplitzOp_mul_of_differentiableOn {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (φ : C(closedUnitBall d, ℂ)) {ψ : C(closedUnitBall d, ℂ)}
    (hψ : DifferentiableOn ℂ (closedUnitBallExtend ψ) (unitBall d)) :
    toeplitzOp hd hdα (φ * ψ) = toeplitzOp hd hdα φ * toeplitzOp hd hdα ψ := by
  ext u : 1
  rw [mul_apply_eq_comp, toeplitzOp_apply, toeplitzOp_apply,
    subtypeL_toeplitzOp_of_differentiableOn hd hdα hψ u, bergmanMulCLM_mul, mul_apply_eq_comp]

/-- Anti-holomorphic left-multiplicativity: if $\psi \in C(\overline{B}^{2d}, \mathbb{C})$ is
holomorphic on $B^{2d}$, then
$T_{\overline{\psi} \varphi, \alpha} = T_{\overline{\psi}, \alpha} T_{\varphi, \alpha}$. -/
theorem toeplitzOp_star_mul_of_differentiableOn {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    {ψ : C(closedUnitBall d, ℂ)} (hψ : DifferentiableOn ℂ (closedUnitBallExtend ψ) (unitBall d))
    (φ : C(closedUnitBall d, ℂ)) :
    toeplitzOp hd hdα (star ψ * φ) = toeplitzOp hd hdα (star ψ) * toeplitzOp hd hdα φ := by
  apply star_injective
  rw [star_mul, star_toeplitzOp, star_toeplitzOp, star_toeplitzOp, star_mul, star_star]
  exact toeplitzOp_mul_of_differentiableOn hd hdα (star φ) hψ

/-! ### 2. Coordinate Toeplitz Shifts, Anti-Wick Monomials, and Stone--Weierstrass Density -/

/-- The $j$-th complex coordinate function $z \mapsto z_j$ on $\overline{B}^{2d}$ as an element of
$C(\overline{B}^{2d}, \mathbb{C})$. -/
def coordSymbol (d : ℕ) (j : Fin d) : C(closedUnitBall d, ℂ) where
  toFun z := (z : EuclideanSpace ℂ (Fin d)) j
  continuous_toFun := by fun_prop

theorem coordSymbol_def (d : ℕ) (j : Fin d) (z : closedUnitBall d) :
    coordSymbol d j z = (z : EuclideanSpace ℂ (Fin d)) j := by rfl

@[simp, grind =]
theorem coordSymbol_apply (d : ℕ) (j : Fin d) (z : closedUnitBall d) :
    coordSymbol d j z = (z : EuclideanSpace ℂ (Fin d)) j := by rfl

theorem differentiableOn_closedUnitBallExtend_coordSymbol (d : ℕ) (j : Fin d) :
    DifferentiableOn ℂ (closedUnitBallExtend (coordSymbol d j)) (unitBall d) := by
  let e := (PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin d ↦ ℂ).toContinuousLinearMap
  have hcoord : DifferentiableOn ℂ (fun z : EuclideanSpace ℂ (Fin d) ↦ z j) (unitBall d) :=
    ((ContinuousLinearMap.proj (R := ℂ) (ι := Fin d) j).comp e).differentiable.differentiableOn
  refine hcoord.congr fun z hz ↦ ?_
  rw [closedUnitBallExtend_of_mem_unitBall _ hz, coordSymbol_apply]

theorem differentiableOn_closedUnitBallExtend_prod_coordSymbol (d : ℕ) (a : Fin d → ℕ) :
    DifferentiableOn ℂ (closedUnitBallExtend (∏ j : Fin d, coordSymbol d j ^ a j))
      (unitBall d) := by
  refine (differentiableOn_monomial d a).congr fun z hz ↦ ?_
  rw [closedUnitBallExtend_of_mem_unitBall _ hz, monomial_apply]; simp

/-- Coordinate Toeplitz operators commute pairwise:
$T_{z_i, \alpha} T_{z_j, \alpha} = T_{z_j, \alpha} T_{z_i, \alpha}$. -/
theorem commute_toeplitzOp_coordSymbol {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (i j : Fin d) :
    Commute (toeplitzOp hd hdα (coordSymbol d i)) (toeplitzOp hd hdα (coordSymbol d j)) := by
  rw [commute_iff_eq,
    ← toeplitzOp_mul_of_differentiableOn hd hdα _
      (differentiableOn_closedUnitBallExtend_coordSymbol d j),
    ← toeplitzOp_mul_of_differentiableOn hd hdα _
      (differentiableOn_closedUnitBallExtend_coordSymbol d i),
    mul_comm (coordSymbol d i) (coordSymbol d j)]

private lemma monomial_add_single {d : ℕ} (k : Fin d → ℕ) (j : Fin d)
    (z : EuclideanSpace ℂ (Fin d)) :
    z j * monomial d k z = monomial d (k + Pi.single j (1 : ℕ)) z := by
  let k' : Fin d → ℕ := k + Pi.single j 1
  change z j * monomial d k z = monomial d k' z
  rw [monomial_apply, monomial_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hrest : (∏ i ∈ Finset.univ.erase j, z i ^ k i) =
      ∏ i ∈ Finset.univ.erase j, z i ^ k' i :=
    Finset.prod_congr rfl fun i hi ↦ by simp [k', Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
  have hj : z j ^ k' j = z j * z j ^ k j := by simp [k', pow_succ']
  rw [hrest, hj]; ring

private lemma monomialNorm_div_add_single {d : ℕ} {α : ℝ} (hdα : (d : ℝ) - 1 < α)
    (k : Fin d → ℕ) (j : Fin d) :
    monomialNorm d α (k + Pi.single j (1 : ℕ)) / monomialNorm d α k =
      Real.sqrt (((k j : ℝ) + 1) / ((∑ i : Fin d, (k i : ℝ)) + α + 1)) := by
  let k' : Fin d → ℕ := k + Pi.single j 1
  change monomialNorm d α k' / monomialNorm d α k = _
  rw [monomialNorm_def, monomialNorm_def, ← Real.sqrt_div (monomialNormSq_pos hdα k').le]
  congr 1; rw [monomialNormSq_def, monomialNormSq_def]
  have hsum : (∑ i : Fin d, k' i : ℕ) = (∑ i : Fin d, k i) + 1 := by
    simp [k', Finset.sum_add_distrib]
  have hprod : (∏ i : Fin d, ((k' i).factorial : ℝ)) =
      ((k j : ℝ) + 1) * ∏ i : Fin d, ((k i).factorial : ℝ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ ((k i).factorial : ℝ)) (Finset.mem_univ j)]
    have hrest : (∏ i ∈ Finset.univ.erase j, ((k' i).factorial : ℝ)) =
        ∏ i ∈ Finset.univ.erase j, ((k i).factorial : ℝ) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [k', Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
    have hj : ((k' j).factorial : ℝ) = ((k j : ℝ) + 1) * ((k j).factorial : ℝ) := by
      simp [k', Nat.factorial_succ]
    rw [hrest, hj]; ring
  have hs_pos : 0 < ((∑ i : Fin d, k i : ℕ) : ℝ) + α + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (∑ i : Fin d, k i), Nat.cast_nonneg (α := ℝ) d]
  have hgam : Real.Gamma (((∑ i : Fin d, k' i : ℕ) : ℝ) + α + 1) =
      (((∑ i : Fin d, k i : ℕ) : ℝ) + α + 1) *
        Real.Gamma (((∑ i : Fin d, k i : ℕ) : ℝ) + α + 1) := by
    rw [hsum, Nat.cast_add, Nat.cast_one,
      show ((∑ i : Fin d, k i : ℕ) : ℝ) + 1 + α + 1 =
        (((∑ i : Fin d, k i : ℕ) : ℝ) + α + 1) + 1 by ring,
      Real.Gamma_add_one hs_pos.ne']
  have hprod_ne : (∏ i : Fin d, ((k i).factorial : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (k i))).ne'
  have hg0_ne : Real.Gamma (α + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) d])).ne'
  have hg1_ne : Real.Gamma ((∑ i : Fin d, (k i : ℝ)) + α + 1) ≠ 0 := by
    rw [← Nat.cast_sum]; exact (Real.Gamma_pos_of_pos hs_pos).ne'
  rw [hprod, hgam, Nat.cast_sum]
  field_simp [hprod_ne, hg0_ne, hg1_ne]

/-- Exact weighted forward-shift action of $T_{z_j, \alpha}$ on `bergmanHilbertBasis`:
$T_{z_j, \alpha}(e_{k, \alpha}) =
\sqrt{\frac{k_j + 1}{|k| + \alpha + 1}}\,e_{k + \delta_j, \alpha}$. -/
theorem toeplitzOp_coordSymbol_basis {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (j : Fin d) (k : Fin d → ℕ) :
    toeplitzOp hd hdα (coordSymbol d j) (bergmanHilbertBasis hd hdα k) =
      (Real.sqrt (((k j : ℝ) + 1) / ((∑ i : Fin d, (k i : ℝ)) + α + 1)) : ℂ) •
        bergmanHilbertBasis hd hdα (k + Pi.single j 1) := by
  have hdα' : (d : ℝ) - 1 < α := by linarith
  ext z hz
  rw [bergmanRep_toeplitzOp_of_differentiableOn hd hdα
      (differentiableOn_closedUnitBallExtend_coordSymbol d j) _ hz,
    coordSymbol_apply, bergmanHilbertBasis_apply, bergmanHilbertBasis_apply,
    bergmanRep_smul hdα', bergmanRep_bergmanMonomial hd hdα' k hz,
    bergmanRep_bergmanMonomial hd hdα' (k + Pi.single j 1) hz,
    ← mul_left_comm, monomial_add_single, ← monomialNorm_div_add_single hdα' k j]
  have hne : (monomialNorm d α (k + Pi.single j 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (monomialNorm_pos hdα' _).ne'
  push_cast; field_simp [hne]

/-- Integer-weight specialization of `toeplitzOp_coordSymbol_basis` at $\alpha = n \ge d$. -/
theorem toeplitzOp_coordSymbol_basis_nat {d n : ℕ} (hd : 0 < d) (hdn : d ≤ n)
    (j : Fin d) (k : Fin d → ℕ) :
    toeplitzOp hd (Nat.cast_le.mpr hdn) (coordSymbol d j)
        (bergmanHilbertBasis hd (Nat.cast_le.mpr hdn) k) =
      (Real.sqrt (((k j : ℝ) + 1) / ((∑ i : Fin d, (k i : ℝ)) + (n : ℝ) + 1)) : ℂ) •
        bergmanHilbertBasis hd (Nat.cast_le.mpr hdn) (k + Pi.single j 1) :=
  toeplitzOp_coordSymbol_basis hd (Nat.cast_le.mpr hdn) j k

/-- Exact weighted backward-shift action of $(T_{z_j, \alpha})^*$ on `bergmanHilbertBasis`: `0`
when `k j = 0`, and $\sqrt{\frac{k_j}{|k| + \alpha}}\,e_{k - \delta_j, \alpha}$ when `k j > 0`. -/
theorem star_toeplitzOp_coordSymbol_basis {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (j : Fin d) (k : Fin d → ℕ) :
    star (toeplitzOp hd hdα (coordSymbol d j)) (bergmanHilbertBasis hd hdα k) =
      if k j = 0 then 0
      else (Real.sqrt ((k j : ℝ) / ((∑ i : Fin d, (k i : ℝ)) + α)) : ℂ) •
        bergmanHilbertBasis hd hdα (k - Pi.single j 1) := by
  let b := bergmanHilbertBasis hd hdα
  refine b.repr.injective ?_
  ext m
  rw [HilbertBasis.repr_apply_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  change ⟪toeplitzOp hd hdα (coordSymbol d j) (b m), b k⟫_ℂ =
    b.repr (if k j = 0 then 0 else
      (Real.sqrt ((k j : ℝ) / ((∑ i : Fin d, (k i : ℝ)) + α)) : ℂ) • b (k - Pi.single j 1)) m
  rw [HilbertBasis.repr_apply_apply, toeplitzOp_coordSymbol_basis hd hdα j m, inner_smul_left,
    Complex.conj_ofReal]
  change (Real.sqrt (((m j : ℝ) + 1) / ((∑ i : Fin d, (m i : ℝ)) + α + 1)) : ℂ) *
      ⟪b (m + Pi.single j 1), b k⟫_ℂ = _
  split_ifs with hkj
  · have hne : m + Pi.single j 1 ≠ k := fun heq ↦ by
      have := congrFun heq j; simp [hkj] at this
    rw [b.orthonormal.2 hne, mul_zero, inner_zero_right]
  · have hk_pos : 1 ≤ k j := Nat.one_le_iff_ne_zero.mpr hkj
    rw [inner_smul_right]
    by_cases hmk : m = k - Pi.single j 1
    · subst hmk
      have hadd : k - (Pi.single j 1 : Fin d → ℕ) + (Pi.single j 1 : Fin d → ℕ) = k := by
        ext i; by_cases hij : i = j
        · subst hij; simp [Nat.sub_add_cancel hk_pos]
        · simp [hij]
      have hk1 (v : Fin d → ℕ) : ⟪b v, b v⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 v]; norm_num
      rw [hadd, hk1 k, hk1 (k - (Pi.single j 1 : Fin d → ℕ)), mul_one, mul_one]
      congr 2
      have hmj : ((k - (Pi.single j 1 : Fin d → ℕ)) j : ℝ) + 1 = (k j : ℝ) := by
        simp [Nat.cast_sub hk_pos]
      have hps : (∑ i : Fin d, ((Pi.single j 1 : Fin d → ℕ) i : ℝ)) = 1 := by
        rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb]) (by simp)]; simp
      have hsum : (∑ i : Fin d, ((k - (Pi.single j 1 : Fin d → ℕ)) i : ℝ)) + α + 1 =
          (∑ i : Fin d, (k i : ℝ)) + α := by
        have h1 : (∑ i : Fin d, (k i : ℝ)) =
            (∑ i : Fin d, ((k - (Pi.single j 1 : Fin d → ℕ)) i : ℝ)) + 1 := by
          conv_lhs => rw [← hadd]
          simp [Finset.sum_add_distrib, hps]
        linarith
      rw [hmj, hsum]
    · have hne : m + Pi.single j 1 ≠ k := fun heq ↦ hmk <| by
        ext i; have hi := congrFun heq i
        by_cases hij : i = j
        · subst hij; simp at hi ⊢; omega
        · simpa [Pi.single_eq_of_ne hij] using hi
      rw [b.orthonormal.2 hne, b.orthonormal.2 hmk, mul_zero, mul_zero]

/-- Integer-weight specialization of `star_toeplitzOp_coordSymbol_basis` at $\alpha = n \ge d$. -/
theorem star_toeplitzOp_coordSymbol_basis_nat {d n : ℕ} (hd : 0 < d) (hdn : d ≤ n)
    (j : Fin d) (k : Fin d → ℕ) :
    star (toeplitzOp hd (Nat.cast_le.mpr hdn) (coordSymbol d j))
        (bergmanHilbertBasis hd (Nat.cast_le.mpr hdn) k) =
      if k j = 0 then 0
      else (Real.sqrt ((k j : ℝ) / ((∑ i : Fin d, (k i : ℝ)) + (n : ℝ))) : ℂ) •
        bergmanHilbertBasis hd (Nat.cast_le.mpr hdn) (k - Pi.single j 1) :=
  star_toeplitzOp_coordSymbol_basis hd (Nat.cast_le.mpr hdn) j k

/-- Exact factorization of `toeplitzOp` on holomorphic coordinate monomials
$\prod_{j=1}^d z_j^{a_j}$. -/
theorem toeplitzOp_prod_coordSymbol {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (a : Fin d → ℕ) :
    toeplitzOp hd hdα (∏ j : Fin d, coordSymbol d j ^ a j) =
      (List.ofFn fun j : Fin d ↦ toeplitzOp hd hdα (coordSymbol d j) ^ a j).prod := by
  have hpow (j : Fin d) (m : ℕ) :
      toeplitzOp hd hdα (coordSymbol d j ^ m) = toeplitzOp hd hdα (coordSymbol d j) ^ m := by
    induction m with
    | zero => simp [pow_zero]
    | succ m ih =>
        rw [pow_succ, pow_succ,
          toeplitzOp_mul_of_differentiableOn hd hdα _
            (differentiableOn_closedUnitBallExtend_coordSymbol d j), ih]
  rw [Fin.prod_univ_def]
  have hlist : ∀ l : List (Fin d),
      toeplitzOp hd hdα (l.map fun j ↦ coordSymbol d j ^ a j).prod =
        (l.map fun j ↦ toeplitzOp hd hdα (coordSymbol d j) ^ a j).prod := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
        have hdiff_tail : DifferentiableOn ℂ
            (closedUnitBallExtend (l.map fun i ↦ coordSymbol d i ^ a i).prod) (unitBall d) := by
          clear ih
          induction l with
          | nil =>
              refine (differentiableOn_const 1).congr fun z hz ↦ ?_
              simp [closedUnitBallExtend_of_mem_unitBall _ hz]
          | cons i l ihl =>
              refine (((differentiableOn_closedUnitBallExtend_coordSymbol d i).pow (a i)).mul
                ihl).congr fun z hz ↦ ?_
              simp [closedUnitBallExtend_of_mem_unitBall _ hz]
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
          toeplitzOp_mul_of_differentiableOn hd hdα _ hdiff_tail, hpow j (a j), ih]
  simpa [List.ofFn_eq_map] using hlist (List.finRange d)

/-- Exact anti-Wick monomial factorization for multi-indices
$a, b : \mathrm{Fin}\,d \to \mathbb{N}$:
$T_{(\prod_i \overline{z}_i^{b_i})(\prod_j z_j^{a_j}), \alpha} =
(\prod_i (T_{z_i, \alpha}^*)^{b_i})(\prod_j T_{z_j, \alpha}^{a_j})$. -/
theorem toeplitzOp_antiWick_monomial {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (a b : Fin d → ℕ) :
    toeplitzOp hd hdα
        ((∏ i : Fin d, star (coordSymbol d i) ^ b i) * (∏ j : Fin d, coordSymbol d j ^ a j)) =
      (List.ofFn fun i : Fin d ↦ star (toeplitzOp hd hdα (coordSymbol d i)) ^ b i).prod *
        (List.ofFn fun j : Fin d ↦ toeplitzOp hd hdα (coordSymbol d j) ^ a j).prod := by
  have hstar_prod : (∏ i : Fin d, star (coordSymbol d i) ^ b i) =
      star (∏ i : Fin d, coordSymbol d i ^ b i) := by simp [star_prod]
  have hcomm : ∀ i j : Fin d,
      Commute (star (toeplitzOp hd hdα (coordSymbol d i)) ^ b i)
        (star (toeplitzOp hd hdα (coordSymbol d j)) ^ b j) := fun i j ↦ by
    have hc := (commute_toeplitzOp_coordSymbol hd hdα j i).eq
    have hcs : Commute (star (toeplitzOp hd hdα (coordSymbol d i)))
        (star (toeplitzOp hd hdα (coordSymbol d j))) := by
      rw [commute_iff_eq, ← star_mul, hc, star_mul]
    exact hcs.pow_pow (b i) (b j)
  have hstar_op :
      star (toeplitzOp hd hdα (∏ i : Fin d, coordSymbol d i ^ b i)) =
        (List.ofFn fun i : Fin d ↦ star (toeplitzOp hd hdα (coordSymbol d i)) ^ b i).prod := by
    rw [toeplitzOp_prod_coordSymbol hd hdα b]
    have hlist : ∀ l : List (Fin d),
        star (l.map fun i ↦ toeplitzOp hd hdα (coordSymbol d i) ^ b i).prod =
          (l.map fun i ↦ star (toeplitzOp hd hdα (coordSymbol d i)) ^ b i).prod := by
      intro l
      induction l with
      | nil => simp
      | cons i l ih =>
          rw [List.map_cons, List.prod_cons, star_mul, ih, star_pow, List.map_cons, List.prod_cons]
          exact (Commute.list_prod_right _ _ fun x hx ↦ by
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact hcomm i j).eq.symm
    simpa [List.ofFn_eq_map] using hlist (List.finRange d)
  rw [hstar_prod,
    toeplitzOp_star_mul_of_differentiableOn hd hdα
      (differentiableOn_closedUnitBallExtend_prod_coordSymbol d b),
    ← star_toeplitzOp, hstar_op, toeplitzOp_prod_coordSymbol hd hdα a]

/-- The unital $*$-subalgebra of $C(\overline{B}^{2d}, \mathbb{C})$ generated by the coordinate
functions $\{z_j : j \in \mathrm{Fin}\,d\}$. -/
def coordStarSubalgebra (d : ℕ) : StarSubalgebra ℂ C(closedUnitBall d, ℂ) :=
  StarAlgebra.adjoin ℂ (Set.range (coordSymbol d))

theorem coordStarSubalgebra_def (d : ℕ) :
    coordStarSubalgebra d = StarAlgebra.adjoin ℂ (Set.range (coordSymbol d)) := by rfl

theorem coordSymbol_mem_coordStarSubalgebra (d : ℕ) (j : Fin d) :
    coordSymbol d j ∈ coordStarSubalgebra d :=
  StarAlgebra.subset_adjoin ℂ (Set.range (coordSymbol d)) ⟨j, rfl⟩

/-- `coordStarSubalgebra d` equals the `ℂ`-linear span of the anti-Wick coordinate monomials
$(\prod_i \overline{z}_i^{b_i})(\prod_j z_j^{a_j})$. -/
theorem coordStarSubalgebra_toSubmodule_eq_span (d : ℕ) :
    (coordStarSubalgebra d).toSubmodule =
      Submodule.span ℂ
        {f : C(closedUnitBall d, ℂ) | ∃ a b : Fin d → ℕ,
          (∏ i : Fin d, star (coordSymbol d i) ^ b i) * (∏ j : Fin d, coordSymbol d j ^ a j) =
            f} := by
  let S_set : Set C(closedUnitBall d, ℂ) :=
    {f | ∃ a b : Fin d → ℕ,
      (∏ i : Fin d, star (coordSymbol d i) ^ b i) * (∏ j : Fin d, coordSymbol d j ^ a j) = f}
  let M : Submodule ℂ C(closedUnitBall d, ℂ) := Submodule.span ℂ S_set
  refine le_antisymm ?_ ?_
  · have h1 : (1 : C(closedUnitBall d, ℂ)) ∈ M := Submodule.subset_span ⟨0, 0, by simp⟩
    have hmul : ∀ {x y : C(closedUnitBall d, ℂ)}, x ∈ M → y ∈ M → x * y ∈ M := by
      intro x y hx hy
      refine Submodule.span_induction (p := fun x _ ↦ ∀ y ∈ M, x * y ∈ M)
        (fun x hx y hy ↦ ?_) (fun y _ ↦ by simp)
        (fun u v _ _ ihu ihv y hy ↦ by rw [add_mul]; exact M.add_mem (ihu y hy) (ihv y hy))
        (fun c u _ ihu y hy ↦ by rw [smul_mul_assoc]; exact M.smul_mem c (ihu y hy)) hx y hy
      obtain ⟨a₁, b₁, rfl⟩ := hx
      refine Submodule.span_induction
        (p := fun y _ ↦
          ((∏ i, star (coordSymbol d i) ^ b₁ i) * ∏ j, coordSymbol d j ^ a₁ j) * y ∈ M)
        (fun y hy ↦ ?_) (by simp)
        (fun u v _ _ ihu ihv ↦ by rw [mul_add]; exact M.add_mem ihu ihv)
        (fun c u _ ihu ↦ by rw [mul_smul_comm]; exact M.smul_mem c ihu) hy
      obtain ⟨a₂, b₂, rfl⟩ := hy
      refine Submodule.subset_span ⟨a₁ + a₂, b₁ + b₂, ?_⟩
      have hp1 : (∏ i : Fin d, star (coordSymbol d i) ^ (b₁ + b₂) i) =
          (∏ i : Fin d, star (coordSymbol d i) ^ b₁ i) *
            ∏ i : Fin d, star (coordSymbol d i) ^ b₂ i := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [Pi.add_apply, pow_add]
      have hp2 : (∏ j : Fin d, coordSymbol d j ^ (a₁ + a₂) j) =
          (∏ j : Fin d, coordSymbol d j ^ a₁ j) *
            ∏ j : Fin d, coordSymbol d j ^ a₂ j := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ by rw [Pi.add_apply, pow_add]
      rw [hp1, hp2]; ring
    have hstar : ∀ {x : C(closedUnitBall d, ℂ)}, x ∈ M → star x ∈ M := by
      intro x hx
      refine Submodule.span_induction (p := fun x _ ↦ star x ∈ M)
        (fun x hx ↦ ?_) (by simp)
        (fun u v _ _ ihu ihv ↦ by rw [star_add]; exact M.add_mem ihu ihv)
        (fun c u _ ihu ↦ by rw [star_smul]; exact M.smul_mem (star c) ihu) hx
      obtain ⟨a, b, rfl⟩ := hx
      refine Submodule.subset_span ⟨b, a, ?_⟩
      rw [star_mul]; simp [star_prod]
    let A : StarSubalgebra ℂ C(closedUnitBall d, ℂ) :=
      { M.toAddSubmonoid with
        carrier := M
        mul_mem' := hmul
        algebraMap_mem' := fun c ↦ by rw [Algebra.algebraMap_eq_smul_one]; exact M.smul_mem c h1
        star_mem' := hstar }
    have hadj : coordStarSubalgebra d ≤ A := by
      rw [coordStarSubalgebra_def, StarAlgebra.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      refine Submodule.subset_span ⟨Pi.single j 1, 0, ?_⟩
      simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul]
      rw [Finset.prod_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    exact hadj
  · rw [Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    change (∏ i, star (coordSymbol d i) ^ b i) * (∏ j, coordSymbol d j ^ a j) ∈
      coordStarSubalgebra d
    exact mul_mem
      (prod_mem fun i _ ↦ pow_mem (star_mem (coordSymbol_mem_coordStarSubalgebra d i)) (b i))
      (prod_mem fun j _ ↦ pow_mem (coordSymbol_mem_coordStarSubalgebra d j) (a j))

/-- By the Stone--Weierstrass theorem, the coordinate $*$-subalgebra `coordStarSubalgebra d` is
uniformly dense in $C(\overline{B}^{2d}, \mathbb{C})$. -/
theorem topologicalClosure_coordStarSubalgebra (d : ℕ) :
    (coordStarSubalgebra d).topologicalClosure = ⊤ := by
  refine ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ ?_
  intro x y hxy
  have hval : (x : EuclideanSpace ℂ (Fin d)) ≠ (y : EuclideanSpace ℂ (Fin d)) :=
    Subtype.coe_ne_coe.mpr hxy
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (fun h ↦ hval (PiLp.ext (congrFun h)))
  exact ⟨_, ⟨coordSymbol d j, coordSymbol_mem_coordStarSubalgebra d j, rfl⟩, hj⟩

/-! ### 3. Toeplitz $C^*$-Algebra, Unitary Intertwining Modulo Compacts, and Commutators -/

/-- The Toeplitz $C^*$-algebra $\mathcal{T}_\alpha \subseteq \mathcal{B}(\mathcal{H}_\alpha)$,
defined as the norm closure of the unital $*$-algebra generated by
$\{T_{\varphi, \alpha} : \varphi \in C(\overline{B}^{2d}, \mathbb{C})\}$ (`main.tex:117, 178`). -/
def toeplitzAlgebra {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    StarSubalgebra ℂ (weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) :=
  (StarAlgebra.adjoin ℂ (Set.range (toeplitzOp hd hdα))).topologicalClosure

theorem toeplitzAlgebra_def {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    toeplitzAlgebra hd hdα =
      (StarAlgebra.adjoin ℂ (Set.range (toeplitzOp hd hdα))).topologicalClosure := by rfl

/-- Norm-closedness instance equipping `toeplitzAlgebra hd hdα` with `CStarAlgebra`. -/
instance instIsClosedToeplitzAlgebra {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    IsClosed (toeplitzAlgebra hd hdα :
      Set (weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α)) :=
  StarSubalgebra.isClosed_topologicalClosure _

/-- Every Toeplitz operator $T_{\varphi, \alpha}$ belongs to `toeplitzAlgebra hd hdα`. -/
theorem toeplitzOp_mem_toeplitzAlgebra {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (φ : C(closedUnitBall d, ℂ)) :
    toeplitzOp hd hdα φ ∈ toeplitzAlgebra hd hdα :=
  StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨φ, rfl⟩)

/-- `toeplitzAlgebra hd hdα` is generated as a unital $C^*$-subalgebra by the $d$ coordinate
Toeplitz shifts $\{T_{z_j, \alpha} : j \in \mathrm{Fin}\,d\}$. -/
theorem toeplitzAlgebra_eq_topologicalClosure_adjoin_coordSymbol {d : ℕ} (hd : 0 < d)
    {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    toeplitzAlgebra hd hdα =
      (StarAlgebra.adjoin ℂ
        (Set.range fun j : Fin d ↦ toeplitzOp hd hdα (coordSymbol d j))).topologicalClosure := by
  let B₀ := StarAlgebra.adjoin ℂ (Set.range fun j : Fin d ↦ toeplitzOp hd hdα (coordSymbol d j))
  let B := B₀.topologicalClosure
  refine le_antisymm ?_ ?_
  · refine StarSubalgebra.topologicalClosure_minimal ?_
      (StarSubalgebra.isClosed_topologicalClosure _)
    rw [StarAlgebra.adjoin_le_iff]
    rintro _ ⟨φ, rfl⟩
    have hclosed : IsClosed ((toeplitzCLM hd hdα) ⁻¹' (B : Set _)) :=
      (StarSubalgebra.isClosed_topologicalClosure B₀).preimage (toeplitzCLM hd hdα).continuous
    have hsub : (coordStarSubalgebra d : Set C(closedUnitBall d, ℂ)) ⊆
        (toeplitzCLM hd hdα) ⁻¹' (B : Set _) := by
      intro f hf
      change f ∈ (coordStarSubalgebra d).toSubmodule at hf
      rw [coordStarSubalgebra_toSubmodule_eq_span] at hf
      change toeplitzCLM hd hdα f ∈ B.toSubmodule
      refine Submodule.span_induction (p := fun g _ ↦ toeplitzCLM hd hdα g ∈ B.toSubmodule)
        (fun g hg ↦ ?_) (by simp)
        (fun u v _ _ ihu ihv ↦ by rw [map_add]; exact B.toSubmodule.add_mem ihu ihv)
        (fun c u _ ihu ↦ by rw [map_smul]; exact B.toSubmodule.smul_mem c ihu) hf
      obtain ⟨a, b, rfl⟩ := hg
      change toeplitzOp hd hdα _ ∈ B
      rw [toeplitzOp_antiWick_monomial hd hdα a b]
      have hmem (j : Fin d) : toeplitzOp hd hdα (coordSymbol d j) ∈ B :=
        StarSubalgebra.le_topologicalClosure B₀ (StarAlgebra.subset_adjoin ℂ _ ⟨j, rfl⟩)
      exact mul_mem (list_prod_mem fun x hx ↦ by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact pow_mem (star_mem (hmem i)) (b i))
        (list_prod_mem fun x hx ↦ by
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; exact pow_mem (hmem j) (a j))
    have htop : φ ∈ ((coordStarSubalgebra d).topologicalClosure : Set C(closedUnitBall d, ℂ)) := by
      rw [topologicalClosure_coordStarSubalgebra]; trivial
    rw [StarSubalgebra.topologicalClosure_coe] at htop
    exact closure_minimal hsub hclosed htop
  · exact StarSubalgebra.topologicalClosure_mono
      (StarAlgebra.adjoin_mono (by rintro _ ⟨j, rfl⟩; exact ⟨coordSymbol d j, rfl⟩))

private lemma opNorm_le_of_hilbertBasis_shift {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) {S : H →L[ℂ] H}
    {u : ι → ℂ} {σ : ι → ι} (hS : ∀ i, S (b i) = u i • b (σ i))
    (hσ : Set.InjOn σ {i | u i ≠ 0}) {C : ℝ} (hC : 0 ≤ C) (hu : ∀ i, ‖u i‖ ≤ C) :
    ‖S‖ ≤ C := by
  have hpair : Pairwise fun i j ↦ ⟪S (b i), S (b j)⟫_ℂ = 0 := fun i j hij ↦ by
    dsimp only; rw [hS i, hS j, inner_smul_left, inner_smul_right]
    by_cases hui : u i = 0
    · simp [hui]
    · by_cases huj : u j = 0
      · simp [huj]
      · rw [b.orthonormal.2 (hσ.ne hui huj hij), mul_zero, mul_zero]
  refine S.opNorm_le_bound hC fun x ↦ ?_
  have hs1 := b.hasSum_norm_sq_inner_mul_norm_sq_apply hpair x
  have hs2 := (b.hasSum_norm_sq_inner x).mul_right (C ^ 2)
  have hle : ‖S x‖ ^ 2 ≤ ‖x‖ ^ 2 * C ^ 2 :=
    hasSum_le (fun i ↦ by
      have hbi : ‖S (b i)‖ = ‖u i‖ := by rw [hS i, norm_smul, b.orthonormal.1 (σ i), mul_one]
      rw [hbi]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hu i) 2) (sq_nonneg _))
      hs1 hs2
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    (hle.trans_eq (by ring))

private lemma hasFiniteRange_rankOne_clm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u v : H) :
    ((InnerProductSpace.rankOne ℂ u v : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
  have hfactor : ((InnerProductSpace.rankOne ℂ u v : H →L[ℂ] H) : H →ₗ[ℂ] H) =
      (toSpanSingleton ℂ u).toLinearMap ∘ₗ (innerSL ℂ v).toLinearMap := rfl
  rw [hfactor]
  exact LinearMap.HasFiniteRange.of_finite_dom.comp_right _

private lemma isCompactOperator_of_hilbertBasis_shift {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H) {T : H →L[ℂ] H}
    {w : ι → ℂ} {σ : ι → ι} (hT : ∀ i, T (b i) = w i • b (σ i))
    (hσ : Set.InjOn σ {i | w i ≠ 0}) (hw : Tendsto (fun i ↦ ‖w i‖) Filter.cofinite (𝓝 0)) :
    IsCompactOperator T := by
  classical
  rw [← mem_compactTwoSidedIdeal_iff, ← SetLike.mem_coe,
    ← (instIsClosedCompactTwoSidedIdeal (𝕜 := ℂ) (E := H)).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hfin : {i : ι | ¬ ‖w i‖ < ε / 2}.Finite := by
    have hev := hw.eventually (Metric.ball_mem_nhds (0 : ℝ) (half_pos hε))
    rw [Filter.eventually_cofinite] at hev
    exact hev.subset fun i hi hball ↦ hi (by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)]
      using hball)
  let s : Finset ι := hfin.toFinset
  let R : H →L[ℂ] H := ∑ j ∈ s, w j • InnerProductSpace.rankOne ℂ (b (σ j)) (b j)
  have hR_mem : R ∈ (compactTwoSidedIdeal ℂ H : Set (H →L[ℂ] H)) := by
    change R ∈ (compactTwoSidedIdeal ℂ H).toSubmodule
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (w j)
      (mem_compactTwoSidedIdeal_iff.mpr
        (hasFiniteRange_rankOne_clm (b (σ j)) (b j)).isCompactOperator)
  let u : ι → ℂ := fun i ↦ if i ∈ s then 0 else w i
  have hTR : ∀ i, (T - R) (b i) = u i • b (σ i) := fun i ↦ by
    have hR_apply : R (b i) = if i ∈ s then w i • b (σ i) else 0 := by
      dsimp only [R]; rw [sum_apply]
      have hterm (j : ι) : (w j • InnerProductSpace.rankOne ℂ (b (σ j)) (b j)) (b i) =
          if j = i then w i • b (σ i) else 0 := by
        rw [smul_apply, InnerProductSpace.rankOne_apply]
        by_cases hji : j = i
        · subst hji; simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]
        · simp [hji, b.orthonormal.2 hji]
      simp_rw [hterm]
      exact Finset.sum_ite_eq' s i _
    rw [sub_apply, hT i, hR_apply]
    dsimp only [u]; split_ifs <;> simp
  have hσ_u : Set.InjOn σ {i | u i ≠ 0} := hσ.mono fun i hi ↦ by
    dsimp only [Set.mem_ofPred_eq, u] at hi
    by_cases his : i ∈ s
    · simp [his] at hi
    · simpa [his] using hi
  have hu_le : ∀ i, ‖u i‖ ≤ ε / 2 := fun i ↦ by
    dsimp only [u]; split_ifs with his
    · rw [norm_zero]; exact (half_pos hε).le
    · have hi' : ¬ ¬ ‖w i‖ < ε / 2 := fun h ↦ his (hfin.mem_toFinset.mpr h)
      exact (not_not.mp hi').le
  refine ⟨R, hR_mem, ?_⟩
  rw [dist_eq_norm]
  exact (opNorm_le_of_hilbertBasis_shift b hTR hσ_u (half_pos hε).le hu_le).trans_lt
    (half_lt_self hε)

private lemma tendsto_norm_cofinite_zero_of_bound {d : ℕ} {w : (Fin d → ℕ) → ℂ} {C : ℝ}
    (hw : ∀ k : Fin d → ℕ, ‖w k‖ ≤ C / ((∑ i : Fin d, (k i : ℝ)) + 1)) :
    Tendsto (fun k ↦ ‖w k‖) Filter.cofinite (𝓝 0) := by
  have hsum : Tendsto (fun k : Fin d → ℕ ↦ ∑ i : Fin d, k i) Filter.cofinite Filter.atTop := by
    rw [Filter.tendsto_atTop]; intro N; rw [Filter.eventually_cofinite]
    refine (Finset.finite_toSet (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic N)).subset
      fun k hk ↦ ?_
    rw [Finset.mem_coe, Fintype.mem_piFinset]; intro i; rw [Finset.mem_Iic]
    exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
      (not_le.mp hk).le
  have hlim : Tendsto (fun m : ℕ ↦ C / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hw ?_
  simpa only [Function.comp_def, Nat.cast_sum] using hlim.comp hsum

private lemma commutator_coordSymbol_self_basis {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (j : Fin d) (k : Fin d → ℕ) :
    (star (toeplitzOp hd hdα (coordSymbol d j)) * toeplitzOp hd hdα (coordSymbol d j) -
        toeplitzOp hd hdα (coordSymbol d j) * star (toeplitzOp hd hdα (coordSymbol d j)))
      (bergmanHilbertBasis hd hdα k) =
      ((((∑ i : Fin d, (k i : ℝ)) + α - (k j : ℝ)) /
          (((∑ i : Fin d, (k i : ℝ)) + α + 1) * ((∑ i : Fin d, (k i : ℝ)) + α)) : ℝ) : ℂ) •
        bergmanHilbertBasis hd hdα k := by
  let b := bergmanHilbertBasis hd hdα
  set m : ℝ := ∑ i : Fin d, (k i : ℝ)
  have hm_nn : 0 ≤ m := Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmα_pos : 0 < m + α := by linarith
  have hmα1_pos : 0 < m + α + 1 := by linarith
  have hk_add_ne : (k + (Pi.single j 1 : Fin d → ℕ)) j ≠ 0 := by simp
  have hk_add_sub :
      k + (Pi.single j 1 : Fin d → ℕ) - (Pi.single j 1 : Fin d → ℕ) = k := by
    ext i; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hps : (∑ i : Fin d, ((Pi.single j 1 : Fin d → ℕ) i : ℝ)) = 1 := by
    rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb]) (by simp)]; simp
  have hsum_add :
      (∑ i : Fin d, ((k + (Pi.single j 1 : Fin d → ℕ)) i : ℝ)) + α = m + α + 1 := by
    have : (∑ i : Fin d, ((k + (Pi.single j 1 : Fin d → ℕ)) i : ℝ)) = m + 1 := by
      simp [m, Finset.sum_add_distrib, hps]
    linarith
  have h1 : (star (toeplitzOp hd hdα (coordSymbol d j)) * toeplitzOp hd hdα (coordSymbol d j))
      (b k) = ((((k j : ℝ) + 1) / (m + α + 1) : ℝ) : ℂ) • b k := by
    rw [mul_apply_eq_comp, toeplitzOp_coordSymbol_basis hd hdα j k, map_smul,
      star_toeplitzOp_coordSymbol_basis hd hdα j (k + (Pi.single j 1 : Fin d → ℕ)),
      ite_eq_right_iff.mpr fun h ↦ absurd h hk_add_ne, hk_add_sub, hsum_add, smul_smul]
    congr 1
    have hkj1 : ((k + (Pi.single j 1 : Fin d → ℕ)) j : ℝ) = (k j : ℝ) + 1 := by simp
    rw [hkj1, ← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (by positivity) hmα1_pos.le)]
  have h2 : (toeplitzOp hd hdα (coordSymbol d j) * star (toeplitzOp hd hdα (coordSymbol d j)))
      (b k) = (((k j : ℝ) / (m + α) : ℝ) : ℂ) • b k := by
    rw [mul_apply_eq_comp, star_toeplitzOp_coordSymbol_basis hd hdα j k]
    split_ifs with hkj
    · simp [hkj]
    · have hk_pos : 1 ≤ k j := Nat.one_le_iff_ne_zero.mpr hkj
      have hsub_add :
          k - (Pi.single j 1 : Fin d → ℕ) + (Pi.single j 1 : Fin d → ℕ) = k := by
        ext i; by_cases hij : i = j
        · subst hij; simp [Nat.sub_add_cancel hk_pos]
        · simp [hij]
      have hkj_sub : ((k - (Pi.single j 1 : Fin d → ℕ)) j : ℝ) + 1 = (k j : ℝ) := by
        simp [Nat.cast_sub hk_pos]
      have hsum_sub :
          (∑ i : Fin d, ((k - (Pi.single j 1 : Fin d → ℕ)) i : ℝ)) + α + 1 = m + α := by
        have : m = (∑ i : Fin d, ((k - (Pi.single j 1 : Fin d → ℕ)) i : ℝ)) + 1 := by
          dsimp only [m]; conv_lhs => rw [← hsub_add]
          simp [Finset.sum_add_distrib, hps]
        linarith
      rw [map_smul, toeplitzOp_coordSymbol_basis hd hdα j (k - (Pi.single j 1 : Fin d → ℕ)),
        hsub_add, hkj_sub, hsum_sub, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (div_nonneg (Nat.cast_nonneg _) hmα_pos.le)]
  rw [sub_apply, h1, h2, ← sub_smul]
  congr 1
  rw [← Complex.ofReal_sub]
  congr 1
  field_simp [hmα1_pos.ne', hmα_pos.ne']
  ring

/-- Self- and cross-commutators $[T_{z_i, \alpha}^*, T_{z_j, \alpha}]$ of coordinate Toeplitz
shifts are compact operators for all $i, j \in \mathrm{Fin}\,d$. -/
theorem isCompactOperator_commutator_coordSymbol {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) (i j : Fin d) :
    IsCompactOperator
      (star (toeplitzOp hd hdα (coordSymbol d i)) * toeplitzOp hd hdα (coordSymbol d j) -
        toeplitzOp hd hdα (coordSymbol d j) * star (toeplitzOp hd hdα (coordSymbol d i))) := by
  let b := bergmanHilbertBasis hd hdα
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  by_cases hij : i = j
  · subst hij
    let w : (Fin d → ℕ) → ℂ := fun k ↦
      ((((∑ l : Fin d, (k l : ℝ)) + α - (k i : ℝ)) /
        (((∑ l : Fin d, (k l : ℝ)) + α + 1) * ((∑ l : Fin d, (k l : ℝ)) + α)) : ℝ) : ℂ)
    refine isCompactOperator_of_hilbertBasis_shift b (σ := id)
      (commutator_coordSymbol_self_basis hd hdα i) (Set.injOn_id _)
      (tendsto_norm_cofinite_zero_of_bound (C := 1) fun k ↦ ?_)
    set m : ℝ := ∑ l : Fin d, (k l : ℝ)
    have hki_le : (k i : ℝ) ≤ m :=
      Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
    have hm_nn : 0 ≤ m := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hmα_pos : 0 < m + α := by linarith
    have hmα1_pos : 0 < m + α + 1 := by linarith
    have hw_nn : 0 ≤ (m + α - (k i : ℝ)) / ((m + α + 1) * (m + α)) :=
      div_nonneg (by linarith) (mul_pos hmα1_pos hmα_pos).le
    rw [Complex.norm_of_nonneg hw_nn]
    calc (m + α - (k i : ℝ)) / ((m + α + 1) * (m + α))
        ≤ (m + α) / ((m + α + 1) * (m + α)) := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) (k i)]
      _ = 1 / (m + α + 1) := by field_simp [hmα_pos.ne', hmα1_pos.ne']
      _ ≤ 1 / (m + 1) := by gcongr; linarith
  · let σ : (Fin d → ℕ) → (Fin d → ℕ) := fun k ↦ k - Pi.single i 1 + Pi.single j 1
    let w : (Fin d → ℕ) → ℂ := fun k ↦
      if k i = 0 then 0
      else ((Real.sqrt (((k j : ℝ) + 1) * (k i : ℝ)) *
        (1 / ((∑ l : Fin d, (k l : ℝ)) + α + 1) -
          1 / ((∑ l : Fin d, (k l : ℝ)) + α)) : ℝ) : ℂ)
    have hact : ∀ k,
        (star (toeplitzOp hd hdα (coordSymbol d i)) * toeplitzOp hd hdα (coordSymbol d j) -
          toeplitzOp hd hdα (coordSymbol d j) * star (toeplitzOp hd hdα (coordSymbol d i)))
          (b k) = w k • b (σ k) := fun k ↦ by
      set m : ℝ := ∑ l : Fin d, (k l : ℝ)
      rw [sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
        toeplitzOp_coordSymbol_basis hd hdα j k, map_smul,
        star_toeplitzOp_coordSymbol_basis hd hdα i (k + (Pi.single j 1 : Fin d → ℕ)),
        star_toeplitzOp_coordSymbol_basis hd hdα i k]
      have hkji : (k + (Pi.single j 1 : Fin d → ℕ)) i = k i := by simp [hij]
      rw [hkji]
      split_ifs with hki
      · simp [w, hki]
      · have hki1 : 1 ≤ k i := Nat.one_le_iff_ne_zero.mpr hki
        have hσ_eq : k + (Pi.single j 1 : Fin d → ℕ) - (Pi.single i 1 : Fin d → ℕ) = σ k := by
          ext l; dsimp only [σ]
          by_cases hli : l = i
          · subst hli; simp [hij]
          · by_cases hlj : l = j
            · subst hlj; simp [Ne.symm hij]
            · simp [hli, hlj]
        have hsum1 :
            (∑ l : Fin d, ((k + (Pi.single j 1 : Fin d → ℕ)) l : ℝ)) + α = m + α + 1 := by
          have hps : (∑ l : Fin d, ((Pi.single j 1 : Fin d → ℕ) l : ℝ)) = 1 := by
            rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb]) (by simp)]; simp
          have : (∑ l : Fin d, ((k + (Pi.single j 1 : Fin d → ℕ)) l : ℝ)) = m + 1 := by
            simp [m, Finset.sum_add_distrib, hps]
          linarith
        have hksub_j : ((k - (Pi.single i 1 : Fin d → ℕ)) j : ℝ) = (k j : ℝ) := by
          simp [Ne.symm hij]
        have hsum2 :
            (∑ l : Fin d, ((k - (Pi.single i 1 : Fin d → ℕ)) l : ℝ)) + α + 1 = m + α := by
          have hadd : k - (Pi.single i 1 : Fin d → ℕ) + (Pi.single i 1 : Fin d → ℕ) = k := by
            ext l; by_cases hli : l = i
            · subst hli; simp [Nat.sub_add_cancel hki1]
            · simp [hli]
          have hps : (∑ l : Fin d, ((Pi.single i 1 : Fin d → ℕ) l : ℝ)) = 1 := by
            rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [hb]) (by simp)]; simp
          have : m = (∑ l : Fin d, ((k - (Pi.single i 1 : Fin d → ℕ)) l : ℝ)) + 1 := by
            dsimp only [m]; conv_lhs => rw [← hadd]
            simp [Finset.sum_add_distrib, hps]
          linarith
        have hm_nn : 0 ≤ m := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        have hmα_pos : 0 < m + α := by linarith
        have hmα1_pos : 0 < m + α + 1 := by linarith
        rw [map_smul, toeplitzOp_coordSymbol_basis hd hdα j (k - (Pi.single i 1 : Fin d → ℕ)),
          hσ_eq, hsum1, hksub_j, hsum2, smul_smul, smul_smul, ← sub_smul]
        dsimp only [w]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hki]; congr 1
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
        congr 1
        rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
          Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
          Real.sqrt_mul (by positivity)]
        have hs1 : Real.sqrt (m + α + 1) * Real.sqrt (m + α + 1) = m + α + 1 :=
          Real.mul_self_sqrt hmα1_pos.le
        have hs2 : Real.sqrt (m + α) * Real.sqrt (m + α) = m + α :=
          Real.mul_self_sqrt hmα_pos.le
        calc Real.sqrt ((k j : ℝ) + 1) / Real.sqrt (m + α + 1) *
              (Real.sqrt (k i : ℝ) / Real.sqrt (m + α + 1)) -
              Real.sqrt (k i : ℝ) / Real.sqrt (m + α) *
                (Real.sqrt ((k j : ℝ) + 1) / Real.sqrt (m + α))
            = Real.sqrt ((k j : ℝ) + 1) * Real.sqrt (k i : ℝ) *
                (1 / (Real.sqrt (m + α + 1) * Real.sqrt (m + α + 1)) -
                  1 / (Real.sqrt (m + α) * Real.sqrt (m + α))) := by ring
          _ = Real.sqrt ((k j : ℝ) + 1) * Real.sqrt (k i : ℝ) *
                (1 / (m + α + 1) - 1 / (m + α)) := by rw [hs1, hs2]
    have hσ_inj : Set.InjOn σ {k | w k ≠ 0} := fun k₁ hk₁ k₂ hk₂ heq ↦ by
      have h1 : k₁ i ≠ 0 := fun h ↦ hk₁ (by simp [w, h])
      have h2 : k₂ i ≠ 0 := fun h ↦ hk₂ (by simp [w, h])
      have h1_le : 1 ≤ k₁ i := Nat.one_le_iff_ne_zero.mpr h1
      have h2_le : 1 ≤ k₂ i := Nat.one_le_iff_ne_zero.mpr h2
      ext l; have hl := congrFun heq l; dsimp only [σ] at hl
      by_cases hli : l = i
      · subst hli; simp [Pi.single_eq_of_ne hij] at hl; omega
      · by_cases hlj : l = j
        · subst hlj; simp [Pi.single_eq_of_ne (Ne.symm hij)] at hl; omega
        · simpa [Pi.single_eq_of_ne hli, Pi.single_eq_of_ne hlj] using hl
    refine isCompactOperator_of_hilbertBasis_shift b hact hσ_inj
      (tendsto_norm_cofinite_zero_of_bound (C := 1) fun k ↦ ?_)
    set m : ℝ := ∑ l : Fin d, (k l : ℝ)
    have hm_nn : 0 ≤ m := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    dsimp only [w]; split_ifs with hki
    · rw [norm_zero]; positivity
    · have hkj_le : (k j : ℝ) ≤ m :=
        Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ j)
      have hki_le : (k i : ℝ) ≤ m :=
        Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
      have hmα_pos : 0 < m + α := by linarith
      have hmα1_pos : 0 < m + α + 1 := by linarith
      have hsq : Real.sqrt (((k j : ℝ) + 1) * (k i : ℝ)) ≤ m + α + 1 := by
        refine Real.sqrt_le_iff.mpr ⟨hmα1_pos.le, ?_⟩
        nlinarith [Nat.cast_nonneg (α := ℝ) (k j), Nat.cast_nonneg (α := ℝ) (k i)]
      have hdiff : |1 / (m + α + 1) - 1 / (m + α)| = 1 / ((m + α + 1) * (m + α)) := by
        have hneg : 1 / (m + α + 1) - 1 / (m + α) ≤ 0 :=
          sub_nonpos.mpr (one_div_le_one_div_of_le hmα_pos (by linarith))
        rw [abs_of_nonpos hneg]; field_simp [hmα_pos.ne', hmα1_pos.ne']; ring
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hdiff]
      calc Real.sqrt (((k j : ℝ) + 1) * (k i : ℝ)) * (1 / ((m + α + 1) * (m + α)))
          ≤ (m + α + 1) * (1 / ((m + α + 1) * (m + α))) := by gcongr
        _ = 1 / (m + α) := by field_simp [hmα_pos.ne', hmα1_pos.ne']
        _ ≤ 1 / (m + 1) := by gcongr; linarith

/-- The canonical unitary isomorphism $U_\alpha : \mathcal{H}_\alpha \simeq \mathcal{H}_d$ sending
$e_{k, \alpha} \mapsto e_{k, d}$ (`main.tex:122`). -/
def bergmanUnitary {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    weightedBergmanSpace d α ≃ₗᵢ[ℂ] weightedBergmanSpace d (d : ℝ) :=
  (bergmanHilbertBasis hd hdα).repr.trans (bergmanHilbertBasis hd le_rfl).repr.symm

theorem bergmanUnitary_def {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    bergmanUnitary hd hdα =
      (bergmanHilbertBasis hd hdα).repr.trans (bergmanHilbertBasis hd le_rfl).repr.symm := by rfl

@[grind =]
theorem bergmanUnitary_basis {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (k : Fin d → ℕ) :
    bergmanUnitary hd hdα (bergmanHilbertBasis hd hdα k) = bergmanHilbertBasis hd le_rfl k := by
  simp only [bergmanUnitary_def, LinearIsometryEquiv.coe_trans, Function.comp_apply,
    HilbertBasis.repr_self, HilbertBasis.repr_symm_single]

@[simp, grind =]
theorem bergmanUnitary_monomial {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (k : Fin d → ℕ) :
    bergmanUnitary hd hdα (bergmanMonomial hd (by linarith) k) =
      bergmanMonomial hd (by linarith) k := by
  simpa only [bergmanHilbertBasis_apply] using bergmanUnitary_basis hd hdα k

@[grind =]
theorem bergmanUnitary_symm_basis {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (k : Fin d → ℕ) :
    (bergmanUnitary hd hdα).symm (bergmanHilbertBasis hd le_rfl k) =
      bergmanHilbertBasis hd hdα k := by
  rw [← bergmanUnitary_basis hd hdα k, (bergmanUnitary hd hdα).symm_apply_apply]

@[simp, grind =]
theorem bergmanUnitary_symm_monomial {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (k : Fin d → ℕ) :
    (bergmanUnitary hd hdα).symm (bergmanMonomial hd (by linarith) k) =
      bergmanMonomial hd (by linarith) k := by
  simpa only [bergmanHilbertBasis_apply] using bergmanUnitary_symm_basis hd hdα k

/-- Unital isometric $*$-isomorphism $\mathcal{B}(\mathcal{H}_d) \simeq_{\star}
\mathcal{B}(\mathcal{H}_\alpha)$ given by conjugation $T \mapsto U_\alpha^* T U_\alpha$
(`main.tex:122`). -/
def bergmanUnitaryConj {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    (weightedBergmanSpace d (d : ℝ) →L[ℂ] weightedBergmanSpace d (d : ℝ)) ≃⋆ₐ[ℂ]
      (weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) :=
  (bergmanUnitary hd hdα).symm.conjStarAlgEquiv

theorem bergmanUnitaryConj_def {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    bergmanUnitaryConj hd hdα = (bergmanUnitary hd hdα).symm.conjStarAlgEquiv := by rfl

@[simp, grind =]
theorem bergmanUnitaryConj_apply {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (T : weightedBergmanSpace d (d : ℝ) →L[ℂ] weightedBergmanSpace d (d : ℝ)) :
    bergmanUnitaryConj hd hdα T =
      (bergmanUnitary hd hdα).symm ∘L T ∘L (bergmanUnitary hd hdα :
        weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d (d : ℝ)) := by rfl

@[simp, grind =]
theorem bergmanUnitaryConj_symm_apply {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (S : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) :
    (bergmanUnitaryConj hd hdα).symm S =
      (bergmanUnitary hd hdα :
        weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d (d : ℝ)) ∘L
        S ∘L (bergmanUnitary hd hdα).symm := by rfl

end Papers.arxiv_2211_04321
