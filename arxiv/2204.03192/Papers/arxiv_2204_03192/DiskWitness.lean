module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nan Li, Chuan-Shi Dong, Dong-Hui Du, Fu-Wen
   Shu, "Improved proof-by-contraction method and relative homologous entropy inequalities",
   arXiv:2204.03192 (v2), https://arxiv.org/abs/2204.03192, DOI:
   https://doi.org/10.1007/JHEP06(2022)153. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03192.Contraction
public import TauCeti.Geometry.Manifold.Riemannian.Induced
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Canonical Riemannian Manifold-with-Boundary Witnesses and Joint Non-Vacuity

Constructs genuine compact analytic Riemannian manifolds with boundary via `TauCeti` (`Disk2`,
`Interval1`) and proves joint non-vacuity of `contraction_inequality` (`RHE_revised.tex` §3.4, §5.1
SSA with exact infima `2, 2, √2, √2`), Lemma 1 (`RHE_revised.tex:691-695`), and Theorem 1
(`RHE_revised.tex:722-726`).

-/

public section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace Papers.arxiv_2204_03192

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> decide
private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide

/-! ### Closed Unit Ball Immersion and Induced Riemannian Metric -/
section ClosedBallMetric

/-- The differential `mvfderiv (𝓡∂ n) Subtype.val x` of `closedBall (0 : E) 1 → E` is injective
at every point `x`. -/
theorem forall_injective_mvfderiv_subtypeVal_closedBall (n : ℕ) [NeZero n]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = n)] (x : closedBall (0 : E) 1) :
    Function.Injective (mvfderiv (𝓡∂ n) (Subtype.val : closedBall (0 : E) 1 → E) x) := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  obtain ⟨φ, -, hchart⟩ := TauCeti.exists_chartAt_closedBall_eq (E := E) (n := n) x
  let z : EuclideanSpace ℝ (Fin n) := extChartAt (𝓡∂ n) x x
  have hz_range : z ∈ range (𝓡∂ n) := extChartAt_target_subset_range x (mem_extChartAt_target x)
  have hz_ne : z ≠ -e₀ := fun h ↦ by
    have hz0 : 0 ≤ (-e₀) 0 := by rwa [range_modelWithCornersEuclideanHalfSpace, h] at hz_range
    simp only [e₀, PiLp.neg_apply, PiLp.single_apply, ite_true] at hz0; linarith
  let L := (EuclideanGeometry.inversionFDerivEquiv (-e₀) z √2 (by positivity) hz_ne).trans
    φ.symm.toContinuousLinearEquiv
  have hg := φ.symm.toContinuousLinearEquiv.hasFDerivAt.comp z
    (EuclideanGeometry.hasFDerivAt_inversionFDerivEquiv (-e₀) z √2 (by positivity) hz_ne)
  have heq : EqOn (writtenInExtChartAt (𝓡∂ n) 𝓘(ℝ, E) x Subtype.val)
      (fun y ↦ φ.symm (EuclideanGeometry.inversion (-e₀) √2 y)) (range (𝓡∂ n)) := fun y hy ↦ by
    have hy0 : 0 ≤ y 0 := by rwa [range_modelWithCornersEuclideanHalfSpace] at hy
    simp only [writtenInExtChartAt, Function.comp_apply, ext_chart_model_space_apply,
      extChartAt_coe_symm, hchart, modelWithCornersEuclideanHalfSpace_symm_apply_of_le hy0,
      TauCeti.closedBallChart_symm_apply_coe, e₀]
  have hmv : mvfderiv (𝓡∂ n) (Subtype.val : closedBall (0 : E) 1 → E) x =
      L.toContinuousLinearMap :=
    ((TauCeti.contMDiff_subtypeVal_closedBall (n := n) (E := E) (k := ω) x).mdifferentiableAt
      (by simp)).mvfderiv.trans ((hg.hasFDerivWithinAt.congr heq (heq hz_range)).fderivWithin
        (by rw [← (𝓡∂ n).right_inv hz_range]; exact (𝓡∂ n).uniqueDiffWithinAt_image))
  exact fun u v huv ↦ L.injective (by rw [hmv] at huv; exact huv)

private noncomputable def closedBallMetric (d : ℕ) [NeZero d] :
    ContMDiffRiemannianMetric (𝓡∂ d) ω (EuclideanSpace ℝ (Fin d))
      (fun x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ TangentSpace (𝓡∂ d) x) :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d) := ⟨finrank_euclideanSpace_fin⟩
  TauCeti.inducedRiemannianMetric (n := ω) (Subtype.val : closedBall _ 1 → _)
    TauCeti.contMDiff_subtypeVal_closedBall (forall_injective_mvfderiv_subtypeVal_closedBall d)
private lemma compactSpace_closedBall_euclideanSpace (d : ℕ) :
    CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ 1)
private lemma enorm_tangentSpace_closedBall {d : ℕ} [NeZero d]
    [rb : RiemannianBundle
      (fun z : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ TangentSpace (𝓡∂ d) z)]
    (hrb : rb = ⟨(closedBallMetric d).toRiemannianMetric⟩)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (v : TangentSpace (𝓡∂ d) x) :
    ‖v‖ₑ = ‖mvfderiv (𝓡∂ d) (Subtype.val : closedBall _ 1 → _) x v‖ₑ := by
  have hnorm : ‖v‖ = ‖mvfderiv (𝓡∂ d) (Subtype.val : closedBall _ 1 → _) x v‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hrb]
    exact congrArg Real.sqrt (TauCeti.inducedRiemannianMetric_inner _ _ _ x v v)
  simp only [eNorm, nnNorm, hnorm]
private lemma closedBall_isRiemannianManifold (d : ℕ) [NeZero d]
    [rb : RiemannianBundle
      (fun x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ TangentSpace (𝓡∂ d) x)]
    (hrb : rb = ⟨(closedBallMetric d).toRiemannianMetric⟩) :
    IsRiemannianManifold (𝓡∂ d) (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨fun x y ↦ le_antisymm ?_ ?_⟩
  · simpa only [ENNReal.coe_one, one_mul, Subtype.edist_eq] using
      TauCeti.Manifold.edist_le_mul_riemannianEDist (I := 𝓡∂ d) (C := 1)
        (TauCeti.contMDiff_subtypeVal_closedBall (n := d) (k := 1)) one_ne_zero
        (fun z (v : TangentSpace (𝓡∂ d) z) ↦ by
          rw [enorm_tangentSpace_closedBall hrb z v]; simp) x y
  · let line (t : ℝ) : EuclideanSpace ℝ (Fin d) := (1 - t) • x.1 + t • y.1
    have hline t (ht : t ∈ Icc (0 : ℝ) 1) : line t ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      mem_closedBall_zero_iff.mpr <| (norm_add_le _ _).trans <| by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
          Real.norm_of_nonneg ht.1]
        nlinarith [mem_closedBall_zero_iff.mp x.2, mem_closedBall_zero_iff.mp y.2, ht.1, ht.2]
    let γ (t : ℝ) : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨line (projIcc 0 1 zero_le_one t), hline _ (projIcc 0 1 zero_le_one t).2⟩
    have hγ_eq : EqOn (Subtype.val ∘ γ) line (Icc 0 1) := fun t ht ↦ by
      simp [γ, projIcc_of_mem zero_le_one ht]
    have hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ d) 1 γ (Icc 0 1) := by
      rw [TauCeti.contMDiffOn_iff_comp_subtypeVal_closedBall]
      exact (contMDiff_iff_contDiff.mpr (((contDiff_const.sub contDiff_id).smul
        contDiff_const).add (contDiff_id.smul contDiff_const))).contMDiffOn.congr hγ_eq
    refine (Manifold.riemannianEDist_le_pathELength hγ_sm (Subtype.ext (by simp [γ, line,
      projIcc_left])) (Subtype.ext (by simp [γ, line, projIcc_right])) zero_le_one).trans_eq ?_
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
    have hfun : EqOn (fun t : ℝ ↦ ‖mfderiv 𝓘(ℝ, ℝ) (𝓡∂ d) γ t 1‖ₑ)
        (fun _ ↦ edist x y) (Ioo 0 1) := fun t ht ↦ by
      have hγt := (hγ_sm.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
      have hvalt := (TauCeti.contMDiff_subtypeVal_closedBall (n := d)
        (E := EuclideanSpace ℝ (Fin d)) (k := ω) (γ t)).mdifferentiableAt (by simp)
      have hev : (Subtype.val ∘ γ) =ᶠ[𝓝 t] line := Filter.eventually_of_mem
        (Ioo_mem_nhds ht.1 ht.2) fun _ hs ↦ hγ_eq (Ioo_subset_Icc_self hs)
      have hderiv : HasDerivAt line (y.1 - x.1) t := by
        convert ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).smul_const x.1 |>.add
          ((hasDerivAt_id' t).smul_const y.1) using 1; ext i; simp; ring
      have h1 : (1 : TangentSpace 𝓘(ℝ, ℝ) t) = (1 : ℝ) := rfl; dsimp only
      rw [enorm_tangentSpace_closedBall hrb (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ d) γ t 1),
        ← mvfderiv_comp_apply t hvalt hγt 1, TauCeti.mvfderiv_eq_fderiv_apply, hev.fderiv_eq,
        hderiv.hasFDerivAt.fderiv, h1, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
      simp [Subtype.edist_eq, eDist_eq_eNorm_sub, eNorm_sub_rev]
    rw [setLIntegral_congr_fun measurableSet_Ioo hfun]; simp
private lemma boundary_inter_subset_closure_inter_interior {d : ℕ} [NeZero d]
    {W : Set (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)} (hW : IsOpen W) :
    W ∩ (𝓡∂ d).boundary (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ⊆
      closure (W ∩ {x | (𝓡∂ d).IsInteriorPoint x}) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d) := ⟨finrank_euclideanSpace_fin⟩
  rintro x ⟨hxW, hxbd⟩
  rw [TauCeti.boundary_closedBall, mem_preimage, mem_sphere_zero_iff_norm] at hxbd
  rw [Metric.mem_closure_iff]; intro ε hε; obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW x hxW
  let t : ℝ := min (min (ε / 2) (δ / 2)) (1 / 2)
  have ht0 : 0 < t := lt_min (lt_min (half_pos hε) (half_pos hδ)) (by norm_num)
  have hyn : ‖(1 - t) • x.1‖ < 1 := by
    have : t ≤ 1 / 2 := min_le_right _ _
    rw [norm_smul, Real.norm_of_nonneg (by linarith), hxbd, mul_one]; linarith
  let y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := ⟨_, mem_closedBall_zero_iff.mpr hyn.le⟩
  have hdist : dist y x = t := by
    rw [Subtype.dist_eq, dist_eq_norm, show y.1 - x.1 = (-t) • x.1 by simp only [y]; module,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht0, hxbd, mul_one]
  exact ⟨y, ⟨hball <| hdist.trans_lt <| (min_le_left _ _).trans_lt <|
      (min_le_right _ _).trans_lt (half_lt_self hδ),
    by simpa [TauCeti.isInteriorPoint_closedBall_iff] using hyn⟩,
    by rw [dist_comm, hdist]; exact (min_le_left _ _).trans_lt <|
      (min_le_left _ _).trans_lt (half_lt_self hε)⟩

end ClosedBallMetric

/-! ### Compact Analytic Riemannian 2-Disk `Disk2` -/
section Disk2Witness

/-- The closed unit 2-disk `D²` in `EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
abbrev Disk2 : Type := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
/-- The open interior `M'` of `Disk2` consisting of intrinsic manifold interior points. -/
@[nolint defsWithUnderscore]
def openDisk2 : Set Disk2 := {x : Disk2 | (𝓡∂ 2).IsInteriorPoint x}
lemma openDisk2_def : openDisk2 = {x : Disk2 | (𝓡∂ 2).IsInteriorPoint x} := by rfl
lemma compactSpace_disk2 : CompactSpace Disk2 := compactSpace_closedBall_euclideanSpace 2
lemma openDisk2_eq : openDisk2 = {x : Disk2 | ‖(x : EuclideanSpace ℝ (Fin 2))‖ < 1} := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  ext x; simp [openDisk2_def, TauCeti.isInteriorPoint_closedBall_iff]
lemma isOpen_openDisk2 : IsOpen openDisk2 := by
  rw [openDisk2_eq]; exact isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
/-- The Euclidean induced analytic Riemannian metric on `Disk2`. -/
@[nolint defsWithUnderscore]
noncomputable def disk2RiemannianMetric : ContMDiffRiemannianMetric (𝓡∂ 2) ω
    (EuclideanSpace ℝ (Fin 2)) (fun x : Disk2 ↦ TangentSpace (𝓡∂ 2) x) := closedBallMetric 2
/-- Scoped Euclidean induced `RiemannianBundle` instance on `Disk2`. -/
@[nolint defsWithUnderscore]
noncomputable scoped instance instDisk2RiemannianBundle :
    RiemannianBundle (fun x : Disk2 ↦ TangentSpace (𝓡∂ 2) x) :=
  ⟨disk2RiemannianMetric.toRiemannianMetric⟩
scoped instance instDisk2IsContMDiffRiemannianBundle : IsContMDiffRiemannianBundle (𝓡∂ 2) ∞
    (EuclideanSpace ℝ (Fin 2)) (fun x : Disk2 ↦ TangentSpace (𝓡∂ 2) x) :=
  ⟨disk2RiemannianMetric.inner, disk2RiemannianMetric.contMDiff.of_le le_top, fun _ _ _ ↦ rfl⟩
scoped instance instDisk2IsRiemannianManifold : IsRiemannianManifold (𝓡∂ 2) Disk2 :=
  closedBall_isRiemannianManifold 2 rfl

/-! ### 4-Region Boundary Collar and Minimal SSA Cuts on `Disk2` -/
private noncomputable def origin2 : Disk2 := ⟨0, mem_closedBall_self zero_le_one⟩
private lemma invSqrt2_pos : (0 : ℝ) < 1 / √2 := by positivity
private lemma invSqrt2_sq : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
  rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
private lemma norm_sq_vec2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
private lemma openDisk2_norm_sq_lt {p : Disk2} (hp : p ∈ openDisk2) :
    p.1 0 ^ 2 + p.1 1 ^ 2 < 1 := by
  rw [← norm_sq_vec2]; nlinarith [norm_nonneg p.1, show ‖p.1‖ < 1 by rwa [openDisk2_eq] at hp]
private lemma abs_lt_invSqrt2_of_sq_lt_half {y : ℝ} (hy : y ^ 2 < 1 / 2) : |y| < 1 / √2 := by
  nlinarith [sq_abs y, invSqrt2_pos, invSqrt2_sq]
private lemma abs_coord_lt_of_openDisk2 {p : Disk2} (hp : p ∈ openDisk2) {k j : Fin 2}
    (hkj : k ≠ j) (hge : 1 / √2 ≤ |p.1 k|) : |p.1 j| < 1 / √2 := by
  have hnorm := openDisk2_norm_sq_lt hp
  have hp2 : p.1 k ^ 2 + p.1 j ^ 2 < 1 := by fin_cases k <;> fin_cases j <;> simp_all; linarith
  have hk2 : 1 / 2 ≤ p.1 k ^ 2 := by rw [← invSqrt2_sq]; nlinarith [sq_abs (p.1 k), invSqrt2_pos]
  exact abs_lt_invSqrt2_of_sq_lt_half (by linarith)

/-- Four open half-plane cap collars on `Disk2`: `0` bottom, `1` top, `2` right, `3` left. -/
@[nolint defsWithUnderscore]
noncomputable def diskW (i : Fin 4) : Set Disk2 :=
  ![{p : Disk2 | (p : EuclideanSpace ℝ (Fin 2)) 1 < -(1 / √2)},
    {p : Disk2 | 1 / √2 < (p : EuclideanSpace ℝ (Fin 2)) 1},
    {p : Disk2 | 1 / √2 < (p : EuclideanSpace ℝ (Fin 2)) 0},
    {p : Disk2 | (p : EuclideanSpace ℝ (Fin 2)) 0 < -(1 / √2)}] i
lemma diskW_def (i : Fin 4) : diskW i =
    ![{p : Disk2 | (p : EuclideanSpace ℝ (Fin 2)) 1 < -(1 / √2)},
      {p : Disk2 | 1 / √2 < (p : EuclideanSpace ℝ (Fin 2)) 1},
      {p : Disk2 | 1 / √2 < (p : EuclideanSpace ℝ (Fin 2)) 0},
      {p : Disk2 | (p : EuclideanSpace ℝ (Fin 2)) 0 < -(1 / √2)}] i := by rfl
lemma isOpen_diskW (i : Fin 4) : IsOpen (diskW i) := by
  have hc0 : Continuous (fun p : Disk2 ↦ p.1 0) :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
  have hc1 : Continuous (fun p : Disk2 ↦ p.1 1) :=
    (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    first | exact isOpen_lt hc1 continuous_const | exact isOpen_lt continuous_const hc1 |
      exact isOpen_lt continuous_const hc0 | exact isOpen_lt hc0 continuous_const
/-- Four disjoint boundary arc subregions `A_i ⊆ ∂Disk2` inside `diskW i`. -/
@[nolint defsWithUnderscore]
noncomputable def diskA (i : Fin 4) : Set Disk2 := diskW i ∩ (𝓡∂ 2).boundary Disk2
lemma diskA_def (i : Fin 4) : diskA i = diskW i ∩ (𝓡∂ 2).boundary Disk2 := by rfl

private lemma mem_diskW_inter_openDisk2 {p : Disk2} (hpM : p ∈ openDisk2) :
    (p ∈ diskW 0 → p.1 1 < -(1 / √2) ∧ |p.1 0| < 1 / √2) ∧
    (p ∈ diskW 1 → 1 / √2 < p.1 1 ∧ |p.1 0| < 1 / √2) ∧
    (p ∈ diskW 2 → 1 / √2 < p.1 0 ∧ |p.1 1| < 1 / √2) ∧
    (p ∈ diskW 3 → p.1 0 < -(1 / √2) ∧ |p.1 1| < 1 / √2) := by
  have hlt {k j : Fin 2} (hkj : k ≠ j) :
      (1 / √2 < p.1 k → |p.1 j| < 1 / √2) ∧ (p.1 k < -(1 / √2) → |p.1 j| < 1 / √2) :=
    ⟨fun h ↦ abs_coord_lt_of_openDisk2 hpM hkj
      (by rw [abs_of_pos (invSqrt2_pos.trans h)]; linarith),
     fun h ↦ abs_coord_lt_of_openDisk2 hpM hkj
      (by rw [abs_of_neg (h.trans (neg_lt_zero.mpr invSqrt2_pos))]; linarith)⟩
  exact ⟨fun h ↦ ⟨h, (hlt (by decide : (1 : Fin 2) ≠ 0)).2 h⟩,
    fun h ↦ ⟨h, (hlt (by decide : (1 : Fin 2) ≠ 0)).1 h⟩,
    fun h ↦ ⟨h, (hlt (by decide : (0 : Fin 2) ≠ 1)).1 h⟩,
    fun h ↦ ⟨h, (hlt (by decide : (0 : Fin 2) ≠ 1)).2 h⟩⟩
private lemma diskW_pairwise_disjoint :
    Pairwise (fun i j ↦ Disjoint (diskW i ∩ openDisk2) (diskW j ∩ openDisk2)) := by
  suffices hlt : ∀ {i j : Fin 4}, i < j → Disjoint (diskW i ∩ openDisk2) (diskW j ∩ openDisk2) from
    fun i j hij ↦ hij.lt_or_gt.elim hlt fun h ↦ (hlt h).symm
  intro i j hij; rw [disjoint_left]; rintro p ⟨hpi, hpM⟩ ⟨hpj, _⟩
  have h := mem_diskW_inter_openDisk2 hpM
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;> try exact absurd hij (by decide)
  · linarith [(h.1 hpi).1, (h.2.1 hpj).1, invSqrt2_pos]
  · linarith [(abs_lt.mp (h.1 hpi).2).2, (h.2.2.1 hpj).1]
  · linarith [(abs_lt.mp (h.1 hpi).2).1, (h.2.2.2 hpj).1]
  · linarith [(abs_lt.mp (h.2.1 hpi).2).2, (h.2.2.1 hpj).1]
  · linarith [(abs_lt.mp (h.2.1 hpi).2).1, (h.2.2.2 hpj).1]
  · linarith [(h.2.2.1 hpi).1, (h.2.2.2 hpj).1, invSqrt2_pos]

/-- The 4-region cap collar satisfies `IsBoundaryCollar (𝓡∂ 2) openDisk2 diskA diskW`. -/
theorem disk_isBoundaryCollar : IsBoundaryCollar (𝓡∂ 2) openDisk2 diskA diskW where
  isOpen_bulk := isOpen_openDisk2; bulk_interior := Subset.rfl
  boundary_sub _ := inter_subset_right; isOpen_collar := isOpen_diskW
  subset_collar _ := inter_subset_left
  boundary_subset_closure i := by
    rw [diskA_def, openDisk2_def]
    exact boundary_inter_subset_closure_inter_interior (isOpen_diskW i)
  pairwise_disjoint_collar := diskW_pairwise_disjoint

/-- Minimal open SSA cut for `{0, 2}`: `{p ∈ openDisk2 | p 0 > p 1}`. -/
@[nolint defsWithUnderscore]
noncomputable def cut₀₂ : Set Disk2 :=
  {p : Disk2 | p ∈ openDisk2 ∧ (p : EuclideanSpace ℝ (Fin 2)) 1 < (p : EuclideanSpace ℝ (Fin 2)) 0}
lemma cut₀₂_def : cut₀₂ = {p : Disk2 | p ∈ openDisk2 ∧
    (p : EuclideanSpace ℝ (Fin 2)) 1 < (p : EuclideanSpace ℝ (Fin 2)) 0} := by rfl
/-- Minimal open SSA cut for `{1, 2}`: `{p ∈ openDisk2 | p 0 + p 1 > 0}`. -/
@[nolint defsWithUnderscore]
noncomputable def cut₁₂ : Set Disk2 := {p : Disk2 |
  p ∈ openDisk2 ∧ 0 < (p : EuclideanSpace ℝ (Fin 2)) 0 + (p : EuclideanSpace ℝ (Fin 2)) 1}
lemma cut₁₂_def : cut₁₂ = {p : Disk2 | p ∈ openDisk2 ∧
    0 < (p : EuclideanSpace ℝ (Fin 2)) 0 + (p : EuclideanSpace ℝ (Fin 2)) 1} := by rfl
/-- Minimal open SSA cut for `{2}`: `{p ∈ openDisk2 | p 0 > 1 / √2}`. -/
@[nolint defsWithUnderscore]
noncomputable def cut₂ : Set Disk2 :=
  {p : Disk2 | p ∈ openDisk2 ∧ 1 / √2 < (p : EuclideanSpace ℝ (Fin 2)) 0}
lemma cut₂_def : cut₂ =
    {p : Disk2 | p ∈ openDisk2 ∧ 1 / √2 < (p : EuclideanSpace ℝ (Fin 2)) 0} := by rfl
/-- Minimal open SSA cut for `{0, 1, 2}`: `{p ∈ openDisk2 | p 0 > -(1 / √2)}`. -/
@[nolint defsWithUnderscore]
noncomputable def cut₀₁₂ : Set Disk2 :=
  {p : Disk2 | p ∈ openDisk2 ∧ -(1 / √2) < (p : EuclideanSpace ℝ (Fin 2)) 0}
lemma cut₀₁₂_def : cut₀₁₂ =
    {p : Disk2 | p ∈ openDisk2 ∧ -(1 / √2) < (p : EuclideanSpace ℝ (Fin 2)) 0} := by rfl

private def linCut2 (a b c : ℝ) : Set Disk2 :=
  {p : Disk2 | p ∈ openDisk2 ∧
    0 < a * (p : EuclideanSpace ℝ (Fin 2)) 0 + b * (p : EuclideanSpace ℝ (Fin 2)) 1 + c}
private lemma cut₀₂_eq : cut₀₂ = linCut2 1 (-1) 0 := Set.ext fun _ ↦
  ⟨fun ⟨h, g⟩ ↦ ⟨h, by linarith⟩, fun ⟨h, g⟩ ↦ ⟨h, by linarith⟩⟩
private lemma cut₁₂_eq : cut₁₂ = linCut2 1 1 0 := Set.ext fun _ ↦
  ⟨fun ⟨h, g⟩ ↦ ⟨h, by linarith⟩, fun ⟨h, g⟩ ↦ ⟨h, by linarith⟩⟩
private lemma cut₂_eq : cut₂ = linCut2 1 0 (-(1 / √2)) := Set.ext fun _ ↦
  ⟨fun ⟨h, g⟩ ↦ ⟨h, by linarith⟩, fun ⟨h, g⟩ ↦ ⟨h, by linarith⟩⟩
private lemma cut₀₁₂_eq : cut₀₁₂ = linCut2 1 0 (1 / √2) := Set.ext fun _ ↦
  ⟨fun ⟨h, g⟩ ↦ ⟨h, by linarith⟩, fun ⟨h, g⟩ ↦ ⟨h, by linarith⟩⟩
private lemma isOpen_linCut2 (a b c : ℝ) : IsOpen (linCut2 a b c) :=
  isOpen_openDisk2.inter <| isOpen_lt continuous_const <| ((continuous_const.mul
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)).add (continuous_const.mul
    ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val))).add continuous_const
private lemma isRelHomCut_linCut2 {S : Finset (Fin 4)} {a b c : ℝ}
    (hpos : ∀ i ∈ S, ∀ p ∈ diskW i ∩ openDisk2, 0 < a * p.1 0 + b * p.1 1 + c)
    (hneg : ∀ i ∉ S, ∀ p ∈ diskW i ∩ openDisk2, a * p.1 0 + b * p.1 1 + c ≤ 0) :
    IsRelHomCut openDisk2 diskW S (linCut2 a b c) where
  isOpen := isOpen_linCut2 a b c; subset _ hp := hp.1
  contains_collar i hi p hp := ⟨hp.2, hpos i hi p hp⟩
  disjoint_collar i hi := by rw [disjoint_left]; rintro p hp hpC; linarith [hneg i hi p hp, hpC.2]

lemma isRelHomCut_cut₀₂ : IsRelHomCut openDisk2 diskW {0, 2} cut₀₂ := by
  rw [cut₀₂_eq]; refine isRelHomCut_linCut2 ?_ ?_ <;> intro i hi p ⟨hpW, hpM⟩ <;>
    have h := mem_diskW_inter_openDisk2 hpM <;> rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    try exact absurd hi (by decide)
  · linarith [(h.1 hpW).1, (abs_lt.mp (h.1 hpW).2).1]
  · linarith [(h.2.2.1 hpW).1, (abs_lt.mp (h.2.2.1 hpW).2).2]
  · linarith [(h.2.1 hpW).1, (abs_lt.mp (h.2.1 hpW).2).2]
  · linarith [(h.2.2.2 hpW).1, (abs_lt.mp (h.2.2.2 hpW).2).1]
lemma isRelHomCut_cut₁₂ : IsRelHomCut openDisk2 diskW {1, 2} cut₁₂ := by
  rw [cut₁₂_eq]; refine isRelHomCut_linCut2 ?_ ?_ <;> intro i hi p ⟨hpW, hpM⟩ <;>
    have h := mem_diskW_inter_openDisk2 hpM <;> rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    try exact absurd hi (by decide)
  · linarith [(h.2.1 hpW).1, (abs_lt.mp (h.2.1 hpW).2).1]
  · linarith [(h.2.2.1 hpW).1, (abs_lt.mp (h.2.2.1 hpW).2).1]
  · linarith [(h.1 hpW).1, (abs_lt.mp (h.1 hpW).2).2]
  · linarith [(h.2.2.2 hpW).1, (abs_lt.mp (h.2.2.2 hpW).2).2]
lemma isRelHomCut_cut₂ : IsRelHomCut openDisk2 diskW {2} cut₂ := by
  rw [cut₂_eq]; refine isRelHomCut_linCut2 ?_ ?_ <;> intro i hi p ⟨hpW, hpM⟩ <;>
    have h := mem_diskW_inter_openDisk2 hpM <;> rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    try exact absurd hi (by decide)
  · linarith [(h.2.2.1 hpW).1]
  · linarith [(abs_lt.mp (h.1 hpW).2).2]
  · linarith [(abs_lt.mp (h.2.1 hpW).2).2]
  · linarith [(h.2.2.2 hpW).1, invSqrt2_pos]
lemma isRelHomCut_cut₀₁₂ : IsRelHomCut openDisk2 diskW {0, 1, 2} cut₀₁₂ := by
  rw [cut₀₁₂_eq]; refine isRelHomCut_linCut2 ?_ ?_ <;> intro i hi p ⟨hpW, hpM⟩ <;>
    have h := mem_diskW_inter_openDisk2 hpM <;> rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    try exact absurd hi (by decide)
  · linarith [(abs_lt.mp (h.1 hpW).2).1]
  · linarith [(abs_lt.mp (h.2.1 hpW).2).1]
  · linarith [(h.2.2.1 hpW).1, invSqrt2_pos]
  · linarith [(h.2.2.2 hpW).1]

private lemma closure_linCut2 (a b c : ℝ) :
    closure (linCut2 a b c) ⊆ {q : Disk2 | 0 ≤ a * q.1 0 + b * q.1 1 + c} :=
  (isClosed_le continuous_const ((((continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp
    continuous_subtype_val)).add (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).comp
    continuous_subtype_val))).add continuous_const))).closure_subset_iff.mpr fun _ hq ↦ hq.2.le
private lemma isRegularIn_linCut2 (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    IsRegularIn openDisk2 (linCut2 a b c) := by
  have hcl := closure_linCut2 a b c; rw [isRegularIn_def]; rintro p ⟨hpM, hpint⟩
  refine ⟨hpM, lt_of_le_of_ne (hcl (interior_subset hpint)) fun hzero ↦ ?_⟩
  obtain ⟨V, hV_sub, hV_open, hpV⟩ := mem_interior.mp hpint
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV_open p hpV
  have hp_lt : ‖p.1‖ < 1 := by simpa [openDisk2_eq] using hpM
  have hsum : 0 < a ^ 2 + b ^ 2 := by rcases hab with ha | hb <;> positivity
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-a, -b]
  have hv2 : ‖v‖ ^ 2 = a ^ 2 + b ^ 2 := by rw [norm_sq_vec2]; simp [v]
  have hv_pos : 0 < ‖v‖ := by nlinarith [norm_nonneg v]
  let ε := min (δ / (2 * ‖v‖)) ((1 - ‖p.1‖) / (2 * ‖v‖))
  have hε_pos : 0 < ε := lt_min (by positivity) (div_pos (sub_pos.mpr hp_lt) (by positivity))
  have hεv1 : ε * ‖v‖ ≤ (1 - ‖p.1‖) / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hv_pos.le).trans_eq (by field_simp)
  let q : Disk2 := ⟨p.1 + ε • v, mem_closedBall_zero_iff.mpr <|
    (norm_add_le _ _).trans <| by rw [norm_smul, Real.norm_of_nonneg hε_pos.le]; linarith⟩
  have hdist : dist q p < δ := by
    rw [Subtype.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hε_pos.le]
    exact ((mul_le_mul_of_nonneg_right (min_le_left _ _) hv_pos.le).trans_eq
      (by field_simp)).trans_lt (half_lt_self hδ_pos)
  have hfq : 0 ≤ a * (p.1 0 + ε * (-a)) + b * (p.1 1 + ε * (-b)) + c := hcl (hV_sub (hball hdist))
  nlinarith
lemma isRegularIn_cut₀₂ : IsRegularIn openDisk2 cut₀₂ := by
  rw [cut₀₂_eq]; exact isRegularIn_linCut2 1 (-1) 0 (Or.inl one_ne_zero)
lemma isRegularIn_cut₁₂ : IsRegularIn openDisk2 cut₁₂ := by
  rw [cut₁₂_eq]; exact isRegularIn_linCut2 1 1 0 (Or.inl one_ne_zero)
lemma isRegularIn_cut₂ : IsRegularIn openDisk2 cut₂ := by
  rw [cut₂_eq]; exact isRegularIn_linCut2 1 0 (-(1 / √2)) (Or.inl one_ne_zero)
lemma isRegularIn_cut₀₁₂ : IsRegularIn openDisk2 cut₀₁₂ := by
  rw [cut₀₁₂_eq]; exact isRegularIn_linCut2 1 0 (1 / √2) (Or.inl one_ne_zero)
private lemma interiorFrontier_linCut2 {a b c : ℝ} :
    interiorFrontier openDisk2 (linCut2 a b c) ⊆
      {p : Disk2 | p ∈ openDisk2 ∧ a * p.1 0 + b * p.1 1 + c = 0} := by
  intro p hp; rcases mem_interiorFrontier.mp hp with ⟨hpM, hpfr⟩
  rw [(isOpen_linCut2 a b c).frontier_eq] at hpfr
  exact ⟨hpM, le_antisymm (not_lt.mp fun hgt ↦ hpfr.2 ⟨hpM, hgt⟩) (closure_linCut2 a b c hpfr.1)⟩
lemma eArea_inter_cut₀₂_cut₁₂ :
    eArea 1 (interiorFrontier openDisk2 cut₀₂ ∩ interiorFrontier openDisk2 cut₁₂) = 0 := by
  have hsub : interiorFrontier openDisk2 cut₀₂ ∩ interiorFrontier openDisk2 cut₁₂ ⊆
      {origin2} := fun p ⟨hp₁, hp₂⟩ ↦ by
    have h₁ := interiorFrontier_linCut2 (cut₀₂_eq ▸ hp₁)
    have h₂ := interiorFrontier_linCut2 (cut₁₂_eq ▸ hp₂)
    simp only [mem_ofPred_eq] at h₁ h₂
    ext i; fin_cases i <;> simp [origin2] <;> linarith [h₁.2, h₂.2]
  have := MeasureTheory.Measure.nullSingletonClass_hausdorff Disk2 one_pos
  exact le_antisymm ((eArea_mono hsub).trans (by simp [eArea_def])) bot_le

/-! ### Upper and Lower Bounds for Exact SSA Infima on `Disk2` -/
private lemma eArea_chord_param_le {U : Set Disk2} (p₀ v : EuclideanSpace ℝ (Fin 2))
    {len : ℝ} (hlen : 0 ≤ len) (hnorm : (2 * (1 / √2)) ^ 2 * ‖v‖ ^ 2 = len ^ 2)
    (hsub : ∀ p ∈ interiorFrontier openDisk2 U, ∃ u : ℝ, |u| < 1 / √2 ∧ p.1 = p₀ + u • v) :
    eArea 1 (interiorFrontier openDisk2 U) ≤ ENNReal.ofReal len := by
  let c : ℝ := 1 / √2; let a := p₀ + (-c) • v; let b := p₀ + c • v
  have hsub_seg : Subtype.val '' interiorFrontier openDisk2 U ⊆ segment ℝ a b := by
    rintro _ ⟨p, hp, rfl⟩; obtain ⟨u, hu, hpu⟩ := hsub p hp
    let t := (u + c) / (2 * c); have hc : 0 < c := invSqrt2_pos
    refine ⟨1 - t, t, sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (by linarith [(abs_lt.mp hu).2])), div_nonneg (by linarith [(abs_lt.mp hu).1])
      (by positivity), by ring, ?_⟩
    have htc : (1 - t) * (-c) + t * c = u := by dsimp [t]; field_simp; ring
    rw [show (1 - t) • a + t • b = p₀ + ((1 - t) * (-c) + t * c) • v by simp only [a, b]; module,
      htc, ← hpu]
  rw [eArea_def, ← (isometry_subtype_coe
    (s := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).hausdorffMeasure_image (Or.inl zero_le_one)]
  refine ((measure_mono hsub_seg).trans_eq (MeasureTheory.hausdorffMeasure_segment a b)).trans_eq ?_
  rw [edist_dist, dist_eq_norm, norm_sub_rev,
    show b - a = (2 * c) • v by simp only [a, b]; module,
    norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * c)]
  have h0 : 0 ≤ 2 * c * ‖v‖ := by positivity
  have hsq : ((2 * c) * ‖v‖) ^ 2 = len ^ 2 := by rw [mul_pow]; exact hnorm
  congr 1; nlinarith
private lemma eArea_diag_chord_le {s : ℝ} (hs : s ^ 2 = 1) {U : Set Disk2}
    (hsub_fr : interiorFrontier openDisk2 U ⊆ {p : Disk2 | p ∈ openDisk2 ∧ p.1 1 = s * p.1 0}) :
    eArea 1 (interiorFrontier openDisk2 U) ≤ ENNReal.ofReal 2 := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, s]
  have hv2 : ‖v‖ ^ 2 = 2 := by rw [norm_sq_vec2]; simp [v]; linarith
  refine eArea_chord_param_le 0 v (by norm_num) (by rw [hv2, mul_pow, invSqrt2_sq]; norm_num)
    fun p hp ↦ ?_
  have h := hsub_fr hp; simp only [mem_ofPred_eq] at h
  have hnorm := openDisk2_norm_sq_lt h.1; rw [h.2, mul_pow, hs, one_mul] at hnorm
  refine ⟨p.1 0, abs_lt_invSqrt2_of_sq_lt_half (by linarith), ?_⟩
  ext i; fin_cases i <;> simp [v, h.2, mul_comm]
private lemma eArea_cut₀₂_le : eArea 1 (interiorFrontier openDisk2 cut₀₂) ≤ ENNReal.ofReal 2 :=
  eArea_diag_chord_le (one_pow 2) fun _ hp ↦
    let h := interiorFrontier_linCut2 (cut₀₂_eq ▸ hp); ⟨h.1, by linarith [h.2]⟩
private lemma eArea_cut₁₂_le : eArea 1 (interiorFrontier openDisk2 cut₁₂) ≤ ENNReal.ofReal 2 :=
  eArea_diag_chord_le (s := -1) (by norm_num) fun _ hp ↦
    let h := interiorFrontier_linCut2 (cut₁₂_eq ▸ hp); ⟨h.1, by linarith [h.2]⟩
private lemma eArea_vertical_chord_le {x₀ : ℝ} (hx₀ : x₀ ^ 2 = 1 / 2) {U : Set Disk2}
    (hsub_fr : interiorFrontier openDisk2 U ⊆ {p : Disk2 | p ∈ openDisk2 ∧ p.1 0 = x₀}) :
    eArea 1 (interiorFrontier openDisk2 U) ≤ ENNReal.ofReal √2 := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀, 0]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hv2 : ‖v‖ ^ 2 = 1 := by rw [norm_sq_vec2]; simp [v]
  refine eArea_chord_param_le p₀ v (by positivity)
    (by rw [hv2, mul_pow, invSqrt2_sq, Real.sq_sqrt zero_le_two]; norm_num) fun p hp ↦ ?_
  have h := hsub_fr hp; simp only [mem_ofPred_eq] at h
  have hnorm := openDisk2_norm_sq_lt h.1; rw [h.2, hx₀] at hnorm
  refine ⟨p.1 1, abs_lt_invSqrt2_of_sq_lt_half (by linarith), ?_⟩
  ext i; fin_cases i <;> simp [p₀, v, h.2]
private lemma eArea_cut₂_le : eArea 1 (interiorFrontier openDisk2 cut₂) ≤ ENNReal.ofReal √2 :=
  eArea_vertical_chord_le invSqrt2_sq fun _ hp ↦
    let h := interiorFrontier_linCut2 (cut₂_eq ▸ hp); ⟨h.1, by linarith [h.2]⟩
private lemma eArea_cut₀₁₂_le :
    eArea 1 (interiorFrontier openDisk2 cut₀₁₂) ≤ ENNReal.ofReal √2 :=
  eArea_vertical_chord_le (by rw [neg_sq, invSqrt2_sq]) fun _ hp ↦
    let h := interiorFrontier_linCut2 (cut₀₁₂_eq ▸ hp); ⟨h.1, by linarith [h.2]⟩
private lemma exists_mem_interiorFrontier_on_segment {U : Set Disk2} (hU : IsOpen U)
    {p₀ p₁ : Disk2} (hp₀_M : p₀ ∈ openDisk2) (hp₁_M : p₁ ∈ openDisk2)
    (hp₀_not : p₀ ∉ closure U) (hp₁_in : p₁ ∈ U) :
    ∃ q ∈ interiorFrontier openDisk2 U, ∃ t : ℝ, q.1 = (1 - t) • p₀.1 + t • p₁.1 := by
  have hp0 : ‖p₀.1‖ < 1 := by rwa [openDisk2_eq] at hp₀_M
  have hp1 : ‖p₁.1‖ < 1 := by rwa [openDisk2_eq] at hp₁_M
  let line (t : ℝ) : EuclideanSpace ℝ (Fin 2) := (1 - t) • p₀.1 + t • p₁.1
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ‖line t‖ < 1 := fun t ht ↦ (norm_add_le _ _).trans_lt <| by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1]
    nlinarith [max_lt hp0 hp1, le_max_left ‖p₀.1‖ ‖p₁.1‖, le_max_right ‖p₀.1‖ ‖p₁.1‖, ht.1, ht.2]
  let γ (t : ℝ) : Disk2 := ⟨line (projIcc 0 1 zero_le_one t),
    mem_closedBall_zero_iff.mpr (hseg _ (projIcc 0 1 zero_le_one t).2).le⟩
  have hγ_cont : Continuous γ := ((((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)).comp
    (continuous_subtype_val.comp continuous_projIcc)).subtype_mk _
  by_contra hnone; push Not at hnone
  have hcov : Icc (0 : ℝ) 1 ⊆ γ ⁻¹' U ∪ γ ⁻¹' (closure U)ᶜ := fun t ht ↦ by
    have hnot_fr : γ t ∉ frontier U := fun hfr ↦ hnone (γ t) (mem_interiorFrontier.mpr
      ⟨openDisk2_eq ▸ by simpa [γ, projIcc_of_mem zero_le_one ht] using hseg t ht, hfr⟩)
      t (by simp [γ, line, projIcc_of_mem zero_le_one ht])
    rw [hU.frontier_eq, Set.mem_sdiff, not_and_or, not_not] at hnot_fr; exact hnot_fr.symm
  obtain ⟨t, -, htU, htncl⟩ := isPreconnected_Icc (γ ⁻¹' U) (γ ⁻¹' (closure U)ᶜ)
    (hU.preimage hγ_cont) (isClosed_closure.isOpen_compl.preimage hγ_cont) hcov
    ⟨1, right_mem_Icc.mpr zero_le_one, by simpa [γ, line, projIcc_right]⟩
    ⟨0, left_mem_Icc.mpr zero_le_one, by simpa [γ, line, projIcc_left]⟩
  exact htncl (subset_closure htU)
private lemma mkOpenDisk2_mem {x y : ℝ} (hxy : x ^ 2 + y ^ 2 < 1) :
    ‖WithLp.toLp 2 ![x, y]‖ < 1 := by
  have hsq : ‖WithLp.toLp 2 ![x, y]‖ ^ 2 < 1 := by
    rw [norm_sq_vec2]; simpa [PiLp.toLp_apply] using hxy
  nlinarith [norm_nonneg (WithLp.toLp 2 ![x, y])]
private lemma lower_bound_single_cap {S : Finset (Fin 4)} {U : Set Disk2}
    (hU : IsRelHomCut openDisk2 diskW S U) {k₁ k₀ : Fin 4}
    (hk₁ : k₁ ∈ S) (hk₀ : k₀ ∉ S) (hk₁_eq : k₁ = 2 ∨ k₁ = 3) (hk₀_eq : k₀ = 2 ∨ k₀ = 3) :
    ENNReal.ofReal √2 ≤ eArea 1 (interiorFrontier openDisk2 U) := by
  let proj : Disk2 → ℝ := fun p ↦ p.1 1
  have hLip : LipschitzWith 1 proj := fun p q ↦ by
    simpa [edist_dist, Subtype.dist_eq, proj, Real.dist_eq, dist_eq_norm] using
      ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (p.1 - q.1) 1)
  have hIoo : Ioo (-(1 / √2)) (1 / √2) ⊆ proj '' interiorFrontier openDisk2 U := fun y hy ↦ by
    have hy2 : y ^ 2 < 1 / 2 := by
      rw [← invSqrt2_sq, ← sq_abs y]
      exact sq_lt_sq' (by linarith [abs_nonneg y, invSqrt2_pos]) (abs_lt.mpr hy)
    let xmax := √(1 - y ^ 2); let xhi := (1 / √2 + xmax) / 2
    have hxhi_lt : 1 / √2 < xhi := by
      have : (1 / √2 : ℝ) ^ 2 < xmax ^ 2 := by
        rw [invSqrt2_sq, Real.sq_sqrt (by linarith)]; linarith
      dsimp [xhi]; nlinarith [invSqrt2_pos, Real.sqrt_nonneg (1 - y ^ 2)]
    have hxhi_sq : xhi ^ 2 + y ^ 2 < 1 := by
      have : xhi ^ 2 < xmax ^ 2 := by
        dsimp [xhi] at hxhi_lt ⊢; nlinarith [invSqrt2_pos, Real.sqrt_nonneg (1 - y ^ 2)]
      nlinarith [Real.sq_sqrt (show 0 ≤ 1 - y ^ 2 by linarith)]
    have hnxhi_sq : (-xhi) ^ 2 + y ^ 2 < 1 := by linarith [neg_sq xhi]
    let mk (x : ℝ) (hx : x ^ 2 + y ^ 2 < 1) : Disk2 :=
      ⟨WithLp.toLp 2 ![x, y], mem_closedBall_zero_iff.mpr (mkOpenDisk2_mem hx).le⟩
    have hpick k (hk : k = 2 ∨ k = 3) : ∃ p : Disk2, p ∈ diskW k ∩ openDisk2 ∧ p.1 1 = y := by
      rcases hk with rfl | rfl
      · exact ⟨mk xhi hxhi_sq, ⟨by simpa [diskW_def, mk] using hxhi_lt,
          openDisk2_eq ▸ mkOpenDisk2_mem hxhi_sq⟩, rfl⟩
      · exact ⟨mk (-xhi) hnxhi_sq, ⟨by simpa [diskW_def, mk] using hxhi_lt,
          openDisk2_eq ▸ mkOpenDisk2_mem hnxhi_sq⟩, rfl⟩
    obtain ⟨p₁, hp₁_col, hp₁_y⟩ := hpick k₁ hk₁_eq; obtain ⟨p₀, hp₀_col, hp₀_y⟩ := hpick k₀ hk₀_eq
    have hp₀_not : p₀ ∉ closure U := ((hU.disjoint_collar k₀ hk₀).closure_right
      ((isOpen_diskW k₀).inter isOpen_openDisk2)).notMem_of_mem_left hp₀_col
    obtain ⟨q, hqfr, t, hqt⟩ := exists_mem_interiorFrontier_on_segment hU.isOpen hp₀_col.2 hp₁_col.2
      hp₀_not (hU.contains_collar k₁ hk₁ hp₁_col)
    exact ⟨q, hqfr, by simp [proj, hqt, hp₀_y, hp₁_y]; ring⟩
  have hmeas : ENNReal.ofReal √2 = μH[1] (Ioo (-(1 / √2)) (1 / √2)) := by
    rw [MeasureTheory.hausdorffMeasure_real, Real.volume_Ioo]
    congr 1; field_simp; nlinarith [Real.sq_sqrt zero_le_two]
  exact hmeas.trans_le ((measure_mono hIoo).trans
    ((hLip.hausdorffMeasure_image_le zero_le_one _).trans_eq (by simp [eArea_def])))
private lemma diag_chord_endpoints (u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1 \ {0}) :
    ∃ v₀ v₁ : ℝ, u ^ 2 + v₀ ^ 2 < 1 ∧ u ^ 2 + v₁ ^ 2 < 1 ∧
      (u < 0 → v₀ < -u - 1 ∧ u + 1 < v₁) ∧ (0 < u → v₀ < u - 1 ∧ 1 - u < v₁) := by
  have hu_pos : 0 < |u| := abs_pos.mpr hu.2; have hu_lt : |u| < 1 := abs_lt.mpr hu.1
  let vmax := √(1 - u ^ 2); let v₁ := (1 - |u| + vmax) / 2
  have hvmax2 : vmax ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by nlinarith [sq_abs u])
  have hlt : 1 - |u| < vmax := by nlinarith [sq_abs u, Real.sqrt_nonneg (1 - u ^ 2), hvmax2]
  have hv1_sq : u ^ 2 + v₁ ^ 2 < 1 := by
    dsimp [v₁]; nlinarith [Real.sqrt_nonneg (1 - u ^ 2), hvmax2]
  refine ⟨-v₁, v₁, by linarith [neg_sq v₁], hv1_sq,
    fun h ↦ by dsimp [v₁]; rw [abs_of_neg h] at hlt ⊢; constructor <;> linarith,
    fun h ↦ by dsimp [v₁]; rw [abs_of_pos h] at hlt ⊢; constructor <;> linarith⟩
private lemma lower_bound_two_caps_linear {S : Finset (Fin 4)} {U : Set Disk2}
    (hU : IsRelHomCut openDisk2 diskW S U) (s : ℝ)
    (hs : (s = 1 ∧ (0 : Fin 4) ∈ S ∧ (1 : Fin 4) ∉ S) ∨
          (s = -1 ∧ (1 : Fin 4) ∈ S ∧ (0 : Fin 4) ∉ S))
    (h3 : (3 : Fin 4) ∉ S) (h2 : (2 : Fin 4) ∈ S) :
    ENNReal.ofReal 2 ≤ eArea 1 (interiorFrontier openDisk2 U) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  let proj : Disk2 → ℝ := fun p ↦ (p.1 0 + s * p.1 1) / √2
  have hLip : LipschitzWith 1 proj := fun p q ↦ by
    simp only [ENNReal.coe_one, one_mul, edist_dist, Subtype.dist_eq, proj]
    refine ENNReal.ofReal_le_ofReal ?_; let x := p.1 - q.1
    rw [Real.dist_eq, show (p.1 0 + s * p.1 1) / √2 - (q.1 0 + s * q.1 1) / √2 =
      (x 0 + s * x 1) / √2 by simp only [x, PiLp.sub_apply]; ring, dist_eq_norm]
    have hsq : ((x 0 + s * x 1) / √2) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [norm_sq_vec2, div_pow, Real.sq_sqrt zero_le_two]
      nlinarith [sq_nonneg (x 0 - s * x 1), sq_nonneg (x 1)]
    nlinarith [abs_nonneg ((x 0 + s * x 1) / √2), sq_abs ((x 0 + s * x 1) / √2), norm_nonneg x]
  have hsub : Ioo (-1 : ℝ) 1 \ {0} ⊆ proj '' interiorFrontier openDisk2 U := fun u hu ↦ by
    obtain ⟨v₀, v₁, hv₀, hv₁, hneg_case, hpos_case⟩ := diag_chord_endpoints u hu
    have hrot_eq (w : ℝ) : ((u + w) / √2) ^ 2 + (s * (u - w) / √2) ^ 2 = u ^ 2 + w ^ 2 := by
      field_simp; rw [Real.sq_sqrt zero_le_two]; linear_combination (u - w) ^ 2 * hs2
    let mkPt (w : ℝ) (hw : u ^ 2 + w ^ 2 < 1) : Disk2 :=
      ⟨WithLp.toLp 2 ![(u + w) / √2, s * (u - w) / √2],
        mem_closedBall_zero_iff.mpr (mkOpenDisk2_mem (hrot_eq w ▸ hw)).le⟩
    have hmk_M w hw : mkPt w hw ∈ openDisk2 := openDisk2_eq ▸ mkOpenDisk2_mem (hrot_eq w ▸ hw)
    have hmk_π w hw : proj (mkPt w hw) = u := by
      dsimp only [proj, mkPt]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp; rw [Real.sq_sqrt zero_le_two]; linear_combination (u - w) * hs2
    have step : ∀ {j₀ j₁ : Fin 4} {w₀ w₁ : ℝ} (hw₀ : u ^ 2 + w₀ ^ 2 < 1)
        (hw₁ : u ^ 2 + w₁ ^ 2 < 1), j₀ ∉ S → j₁ ∈ S →
        mkPt w₀ hw₀ ∈ diskW j₀ → mkPt w₁ hw₁ ∈ diskW j₁ →
        u ∈ proj '' interiorFrontier openDisk2 U := fun {j₀ j₁ w₀ w₁} hw₀ hw₁ hj₀ hj₁ hw₀W hw₁W ↦ by
      have hp₀_not : mkPt w₀ hw₀ ∉ closure U := ((hU.disjoint_collar j₀ hj₀).closure_right
        ((isOpen_diskW j₀).inter isOpen_openDisk2)).notMem_of_mem_left ⟨hw₀W, hmk_M w₀ hw₀⟩
      obtain ⟨q, hqfr, t, hqt⟩ := exists_mem_interiorFrontier_on_segment hU.isOpen (hmk_M w₀ hw₀)
        (hmk_M w₁ hw₁) hp₀_not (hU.contains_collar j₁ hj₁ ⟨hw₁W, hmk_M w₁ hw₁⟩)
      refine ⟨q, hqfr, ?_⟩
      have h₀ := hmk_π w₀ hw₀; have h₁ := hmk_π w₁ hw₁; dsimp [proj] at h₀ h₁ ⊢
      simp only [hqt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (1 - t) * h₀ + t * h₁
    have hW w hw : (u + w < -1 → mkPt w hw ∈ diskW 3) ∧ (1 < u + w → mkPt w hw ∈ diskW 2) ∧
        (s * (u - w) < -1 → mkPt w hw ∈ diskW 0) ∧ (1 < s * (u - w) → mkPt w hw ∈ diskW 1) :=
      have hd {a b : ℝ} (h : a < b) : a / √2 < b / √2 := div_lt_div_of_pos_right h (by positivity)
      ⟨fun h ↦ by simpa [diskW_def, mkPt, neg_div] using hd h,
       fun h ↦ by simpa [diskW_def, mkPt] using hd h,
       fun h ↦ by simpa [diskW_def, mkPt, neg_div] using hd h,
       fun h ↦ by simpa [diskW_def, mkPt] using hd h⟩
    rcases lt_trichotomy u 0 with hneg | rfl | hpos
    · obtain ⟨_, _⟩ := hneg_case hneg
      rcases hs with ⟨rfl, h0S, -⟩ | ⟨rfl, h1S, -⟩
      · exact step hv₀ hv₁ h3 h0S ((hW v₀ hv₀).1 (by linarith)) ((hW v₁ hv₁).2.2.1 (by linarith))
      · exact step hv₀ hv₁ h3 h1S ((hW v₀ hv₀).1 (by linarith)) ((hW v₁ hv₁).2.2.2 (by linarith))
    · exact absurd rfl hu.2
    · obtain ⟨_, _⟩ := hpos_case hpos
      rcases hs with ⟨rfl, -, h1nS⟩ | ⟨rfl, -, h0nS⟩
      · exact step hv₀ hv₁ h1nS h2 ((hW v₀ hv₀).2.2.2 (by linarith)) ((hW v₁ hv₁).2.1 (by linarith))
      · exact step hv₀ hv₁ h0nS h2 ((hW v₀ hv₀).2.2.1 (by linarith)) ((hW v₁ hv₁).2.1 (by linarith))
  have hmeas : ENNReal.ofReal 2 = μH[1] (Ioo (-1 : ℝ) 1 \ {0}) := by
    rw [hausdorffMeasure_real, measure_sdiff_null (by simp), Real.volume_Ioo]; norm_num
  exact hmeas.trans_le ((measure_mono hsub).trans
    ((hLip.hausdorffMeasure_image_le zero_le_one _).trans_eq (by simp [eArea_def])))

/-- Exact extended RHE of `{2}` on `Disk2` equals `ENNReal.ofReal √2`. -/
theorem relHomEEntropy_disk_two : relHomEEntropy openDisk2 diskW 1 {2} = ENNReal.ofReal √2 :=
  le_antisymm ((relHomEEntropy_le isRelHomCut_cut₂).trans eArea_cut₂_le)
    (le_relHomEEntropy fun _ hU ↦ lower_bound_single_cap hU
      (by decide) (by decide) (Or.inl rfl) (Or.inr rfl))
/-- Exact extended RHE of `{3}` on `Disk2` equals `ENNReal.ofReal √2`. -/
theorem relHomEEntropy_disk_three : relHomEEntropy openDisk2 diskW 1 {3} = ENNReal.ofReal √2 := by
  refine le_antisymm ?_ (le_relHomEEntropy fun _ hU ↦
    lower_bound_single_cap hU (by decide) (by decide) (Or.inr rfl) (Or.inl rfl))
  rw [show ({3} : Finset (Fin 4)) = Finset.univ \ {0, 1, 2} by decide,
    relHomEEntropy_compl isOpen_openDisk2 isOpen_diskW 1 {0, 1, 2}]
  exact (relHomEEntropy_le isRelHomCut_cut₀₁₂).trans eArea_cut₀₁₂_le
/-- Exact extended RHE of `{0, 1, 2}` on `Disk2` equals `ENNReal.ofReal √2`. -/
theorem relHomEEntropy_disk_zero_one_two :
    relHomEEntropy openDisk2 diskW 1 {0, 1, 2} = ENNReal.ofReal √2 := by
  rw [show ({0, 1, 2} : Finset (Fin 4)) = Finset.univ \ {3} by decide,
    relHomEEntropy_compl isOpen_openDisk2 isOpen_diskW 1 {3}]; exact relHomEEntropy_disk_three
/-- Exact extended RHE of `{0, 2}` on `Disk2` equals `ENNReal.ofReal 2`. -/
theorem relHomEEntropy_disk_zero_two : relHomEEntropy openDisk2 diskW 1 {0, 2} = ENNReal.ofReal 2 :=
  le_antisymm ((relHomEEntropy_le isRelHomCut_cut₀₂).trans eArea_cut₀₂_le)
    (le_relHomEEntropy fun _ hU ↦ lower_bound_two_caps_linear hU 1
      (Or.inl ⟨rfl, by decide, by decide⟩) (by decide) (by decide))
/-- Exact extended RHE of `{1, 2}` on `Disk2` equals `ENNReal.ofReal 2`. -/
theorem relHomEEntropy_disk_one_two : relHomEEntropy openDisk2 diskW 1 {1, 2} = ENNReal.ofReal 2 :=
  le_antisymm ((relHomEEntropy_le isRelHomCut_cut₁₂).trans eArea_cut₁₂_le)
    (le_relHomEEntropy fun _ hU ↦ lower_bound_two_caps_linear hU (-1)
      (Or.inr ⟨rfl, by decide, by decide⟩) (by decide) (by decide))
/-- Exact real-valued RHE of `{2}` on `Disk2` equals `√2`. -/
theorem relHomEntropy_disk_two : relHomEntropy openDisk2 diskW 1 {2} = √2 := by
  rw [relHomEntropy_def, relHomEEntropy_disk_two, ENNReal.toReal_ofReal (by positivity)]
/-- Exact real-valued RHE of `{0, 1, 2}` on `Disk2` equals `√2` (via `relHomEntropy_compl`). -/
theorem relHomEntropy_disk_zero_one_two : relHomEntropy openDisk2 diskW 1 {0, 1, 2} = √2 := by
  rw [show ({0, 1, 2} : Finset (Fin 4)) = Finset.univ \ {3} by decide,
    relHomEntropy_compl isOpen_openDisk2 isOpen_diskW 1 {3},
    relHomEntropy_def, relHomEEntropy_disk_three, ENNReal.toReal_ofReal (by positivity)]
/-- Exact real-valued RHE of `{0, 2}` on `Disk2` equals `2`. -/
theorem relHomEntropy_disk_zero_two : relHomEntropy openDisk2 diskW 1 {0, 2} = 2 := by
  rw [relHomEntropy_def, relHomEEntropy_disk_zero_two, ENNReal.toReal_ofReal (by norm_num)]
/-- Exact real-valued RHE of `{1, 2}` on `Disk2` equals `2`. -/
theorem relHomEntropy_disk_one_two : relHomEntropy openDisk2 diskW 1 {1, 2} = 2 := by
  rw [relHomEntropy_def, relHomEEntropy_disk_one_two, ENNReal.toReal_ofReal (by norm_num)]

/-- Joint non-vacuity of `contraction_inequality` on `Disk2` for SSA (`√2 + √2 ≤ 2 + 2`). -/
theorem disk2_ssa_joint_nonvacuity :
    CompactSpace Disk2 ∧ IsManifold (𝓡∂ 2) ω Disk2 ∧ IsRiemannianManifold (𝓡∂ 2) Disk2 ∧
    IsBoundaryCollar (𝓡∂ 2) openDisk2 diskA diskW ∧
    ∃ (I J : Fin 2 → Finset (Fin 4)) (σ : Fin 2 → Set Disk2) (α β : Fin 2 → ℝ)
      (f : Bitstring 2 → Bitstring 2),
      I = ![{0, 2}, {1, 2}] ∧ J = ![{2}, {0, 1, 2}] ∧
      (∀ l, IsRelHomCut openDisk2 diskW (I l) (σ l)) ∧
      (∀ l, relHomEEntropy openDisk2 diskW 1 (I l) = eArea 1 (interiorFrontier openDisk2 (σ l))) ∧
      (∀ l, IsRegularIn openDisk2 (σ l)) ∧
      (∀ l, eArea 1 (interiorFrontier openDisk2 (σ l)) ≠ ⊤) ∧
      (∀ i j : Fin 2, i ≠ j →
        eArea 1 (interiorFrontier openDisk2 (σ i) ∩ interiorFrontier openDisk2 (σ j)) = 0) ∧
      (∀ r, 0 ≤ β r) ∧ (∀ i r, f (charBitstring I i) r = decide (i ∈ J r)) ∧
      (∀ x x' : Bitstring 2, eArea 1 (surfaceFragment openDisk2 σ x x') ≠ 0 →
        weightedHammingDist β (f x) (f x') ≤ weightedHammingDist α x x') ∧
      ∑ r : Fin 2, β r * relHomEntropy openDisk2 diskW 1 (J r) = √2 + √2 ∧
      ∑ l : Fin 2, α l * relHomEntropy openDisk2 diskW 1 (I l) = 2 + 2 ∧
      ∑ r : Fin 2, β r * relHomEntropy openDisk2 diskW 1 (J r) ≤
        ∑ l : Fin 2, α l * relHomEntropy openDisk2 diskW 1 (I l) := by
  let I : Fin 2 → Finset (Fin 4) := ![{0, 2}, {1, 2}]
  let J : Fin 2 → Finset (Fin 4) := ![{2}, {0, 1, 2}]; let σ : Fin 2 → Set Disk2 := ![cut₀₂, cut₁₂]
  let α : Fin 2 → ℝ := fun _ ↦ 1; let β : Fin 2 → ℝ := fun _ ↦ 1
  let f : Bitstring 2 → Bitstring 2 := fun x ↦ ![x 0 && x 1, x 0 || x 1]
  have hCut : ∀ l, IsRelHomCut openDisk2 diskW (I l) (σ l) := fun l ↦ by
    rcases fin2_cases l with rfl | rfl <;> [exact isRelHomCut_cut₀₂; exact isRelHomCut_cut₁₂]
  have hmin : ∀ l, relHomEEntropy openDisk2 diskW 1 (I l) =
      eArea 1 (interiorFrontier openDisk2 (σ l)) := fun l ↦ by
    rcases fin2_cases l with rfl | rfl <;>
      [exact le_antisymm (relHomEEntropy_le isRelHomCut_cut₀₂)
        (relHomEEntropy_disk_zero_two ▸ eArea_cut₀₂_le);
       exact le_antisymm (relHomEEntropy_le isRelHomCut_cut₁₂)
        (relHomEEntropy_disk_one_two ▸ eArea_cut₁₂_le)]
  have hreg : ∀ l, IsRegularIn openDisk2 (σ l) := fun l ↦ by
    rcases fin2_cases l with rfl | rfl <;> [exact isRegularIn_cut₀₂; exact isRegularIn_cut₁₂]
  have hfin : ∀ l, eArea 1 (interiorFrontier openDisk2 (σ l)) ≠ ⊤ := fun l ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by
      rcases fin2_cases l with rfl | rfl <;> first | exact eArea_cut₀₂_le | exact eArea_cut₁₂_le)
  have hnull : ∀ i j : Fin 2, i ≠ j →
      eArea 1 (interiorFrontier openDisk2 (σ i) ∩ interiorFrontier openDisk2 (σ j)) = 0 := by
    intro i j hij; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      first | exact absurd rfl hij | exact eArea_inter_cut₀₂_cut₁₂ |
        (rw [inter_comm]; exact eArea_inter_cut₀₂_cut₁₂)
  have hf_bd : ∀ i r, f (charBitstring I i) r = decide (i ∈ J r) := fun i r ↦ by
    fin_cases i <;> fin_cases r <;> simp [I, J, f, charBitstring_apply]
  have hf_contr : ∀ x x' : Bitstring 2, eArea 1 (surfaceFragment openDisk2 σ x x') ≠ 0 →
      weightedHammingDist β (f x) (f x') ≤ weightedHammingDist α x x' := fun x x' _ ↦ by
    simp only [weightedHammingDist_one_eq_hammingDist, α, β]; norm_cast
    simp only [f, hammingDist, Finset.card_filter, Fin.sum_univ_two]
    cases x 0 <;> cases x 1 <;> cases x' 0 <;> cases x' 1 <;> decide
  refine ⟨compactSpace_disk2, inferInstance, instDisk2IsRiemannianManifold, disk_isBoundaryCollar,
    I, J, σ, α, β, f, rfl, rfl, hCut, hmin, hreg, hfin, hnull, fun _ ↦ zero_le_one, hf_bd,
    hf_contr,
    by simp [J, β, Fin.sum_univ_two, relHomEntropy_disk_two, relHomEntropy_disk_zero_one_two],
    by simp [I, α, Fin.sum_univ_two, relHomEntropy_disk_zero_two, relHomEntropy_disk_one_two],
    contraction_inequality isOpen_openDisk2 isOpen_diskW hCut hmin hreg hfin hnull
      (fun _ ↦ zero_le_one) hf_bd hf_contr⟩

end Disk2Witness

/-! ### Compact Analytic Riemannian 1-Manifold Witness for `IsUniqueMinCut` -/
section Interval1Witness

/-- The closed unit interval `[-1, 1]` as the closed unit ball in `EuclideanSpace ℝ (Fin 1)`. -/
@[nolint defsWithUnderscore]
abbrev Interval1 : Type := closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
/-- The open bulk interior `(-1, 1)` of `Interval1`. -/
@[nolint defsWithUnderscore]
def openInterval1 : Set Interval1 := {x : Interval1 | (𝓡∂ 1).IsInteriorPoint x}
lemma openInterval1_def : openInterval1 = {x : Interval1 | (𝓡∂ 1).IsInteriorPoint x} := by rfl
lemma compactSpace_interval1 : CompactSpace Interval1 := compactSpace_closedBall_euclideanSpace 1
lemma openInterval1_eq :
    openInterval1 = {x : Interval1 | ‖(x : EuclideanSpace ℝ (Fin 1))‖ < 1} := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1) := ⟨finrank_euclideanSpace_fin⟩
  ext x; simp [openInterval1_def, TauCeti.isInteriorPoint_closedBall_iff]
lemma isOpen_openInterval1 : IsOpen openInterval1 := by
  rw [openInterval1_eq]
  exact isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
/-- The Euclidean induced analytic Riemannian metric on `Interval1`. -/
@[nolint defsWithUnderscore]
noncomputable def interval1RiemannianMetric : ContMDiffRiemannianMetric (𝓡∂ 1) ω
    (EuclideanSpace ℝ (Fin 1)) (fun x : Interval1 ↦ TangentSpace (𝓡∂ 1) x) := closedBallMetric 1
/-- Scoped Euclidean induced `RiemannianBundle` instance on `Interval1`. -/
@[nolint defsWithUnderscore]
noncomputable scoped instance instInterval1RiemannianBundle :
    RiemannianBundle (fun x : Interval1 ↦ TangentSpace (𝓡∂ 1) x) :=
  ⟨interval1RiemannianMetric.toRiemannianMetric⟩
scoped instance instInterval1IsContMDiffRiemannianBundle : IsContMDiffRiemannianBundle (𝓡∂ 1) ∞
    (EuclideanSpace ℝ (Fin 1)) (fun x : Interval1 ↦ TangentSpace (𝓡∂ 1) x) :=
  ⟨interval1RiemannianMetric.inner, interval1RiemannianMetric.contMDiff.of_le le_top,
    fun _ _ _ ↦ rfl⟩
scoped instance instInterval1IsRiemannianManifold : IsRiemannianManifold (𝓡∂ 1) Interval1 :=
  closedBall_isRiemannianManifold 1 rfl
/-- Open left and right collar neighborhoods on `Interval1`. -/
@[nolint defsWithUnderscore]
def intW (i : Fin 2) : Set Interval1 :=
  ![{x : Interval1 | (x : EuclideanSpace ℝ (Fin 1)) 0 < 0},
    {x : Interval1 | 0 < (x : EuclideanSpace ℝ (Fin 1)) 0}] i
lemma intW_def (i : Fin 2) : intW i =
    ![{x : Interval1 | (x : EuclideanSpace ℝ (Fin 1)) 0 < 0},
      {x : Interval1 | 0 < (x : EuclideanSpace ℝ (Fin 1)) 0}] i := by rfl
private lemma mem_intW0 {x : Interval1} : x ∈ intW 0 ↔ x.1 0 < 0 := by
  simp only [intW_def, Matrix.cons_val_zero, mem_ofPred_eq]
private lemma mem_intW1 {x : Interval1} : x ∈ intW 1 ↔ 0 < x.1 0 := by
  simp only [intW_def, Matrix.cons_val_one, Matrix.cons_val_zero, mem_ofPred_eq]
lemma isOpen_intW (i : Fin 2) : IsOpen (intW i) := by
  have hc : Continuous (fun x : Interval1 ↦ x.1 0) :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
  rcases fin2_cases i with rfl | rfl <;>
    [exact isOpen_lt hc continuous_const; exact isOpen_lt continuous_const hc]
/-- Boundary endpoints `{-1}` and `{1}` of `Interval1` enclosed by `intW 0` and `intW 1`. -/
@[nolint defsWithUnderscore]
noncomputable def intA (i : Fin 2) : Set Interval1 := intW i ∩ (𝓡∂ 1).boundary Interval1
lemma intA_def (i : Fin 2) : intA i = intW i ∩ (𝓡∂ 1).boundary Interval1 := by rfl
theorem interval1_isBoundaryCollar : IsBoundaryCollar (𝓡∂ 1) openInterval1 intA intW where
  isOpen_bulk := isOpen_openInterval1; bulk_interior := Subset.rfl
  boundary_sub _ := inter_subset_right; isOpen_collar := isOpen_intW
  subset_collar _ := inter_subset_left
  boundary_subset_closure i := by
    rw [intA_def, openInterval1_def]
    exact boundary_inter_subset_closure_inter_interior (isOpen_intW i)
  pairwise_disjoint_collar i j hij := by
    dsimp only; rw [disjoint_left]; rintro x ⟨hx0, _⟩ ⟨hx1, _⟩
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      first | exact absurd rfl hij | (rw [mem_intW0] at *; rw [mem_intW1] at *; linarith)
/-- Canonical open left cut `(-1, 0)` on `openInterval1`. -/
@[nolint defsWithUnderscore]
def intCut0 : Set Interval1 := intW 0 ∩ openInterval1
lemma intCut0_def : intCut0 = intW 0 ∩ openInterval1 := by rfl
/-- Canonical open right cut `(0, 1)` on `openInterval1`. -/
@[nolint defsWithUnderscore]
def intCut1 : Set Interval1 := intW 1 ∩ openInterval1
lemma intCut1_def : intCut1 = intW 1 ∩ openInterval1 := by rfl
private noncomputable def origin1 : Interval1 := ⟨0, mem_closedBall_self zero_le_one⟩
private lemma single_mem_closedBall1 {r : ℝ} (hr : |r| ≤ 1) :
    EuclideanSpace.single (0 : Fin 1) r ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
  rwa [mem_closedBall_zero_iff, PiLp.norm_single, Real.norm_eq_abs]
private lemma mkInterval1_mem_open {r : ℝ} (hr : |r| < 1) :
    (⟨EuclideanSpace.single (0 : Fin 1) r, single_mem_closedBall1 hr.le⟩ : Interval1) ∈
      openInterval1 := by
  rw [openInterval1_eq]; simpa [PiLp.norm_single] using hr
private lemma origin1_mem_closure_intCut (i : Fin 2) :
    origin1 ∈ closure (intW i ∩ openInterval1) := by
  rw [Metric.mem_closure_iff]; intro ε hε
  let t : ℝ := min (ε / 2) (1 / 2); let r : ℝ := ![-t, t] i
  have ht0 : 0 < t := lt_min (half_pos hε) (by norm_num)
  have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hr : |r| = t := by rcases fin2_cases i with rfl | rfl <;> simp [r, abs_of_pos ht0]
  refine ⟨⟨EuclideanSpace.single 0 r, single_mem_closedBall1 (hr.trans_lt ht1).le⟩,
    ⟨?_, mkInterval1_mem_open (hr.trans_lt ht1)⟩, ?_⟩
  · rcases fin2_cases i with rfl | rfl <;>
      [rw [mem_intW0]; rw [mem_intW1]] <;> simpa [r] using ht0
  · simp only [Subtype.dist_eq, show (origin1 : EuclideanSpace ℝ (Fin 1)) = 0 from rfl,
      dist_zero_left, PiLp.norm_single, Real.norm_eq_abs, hr]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
private lemma eq_origin1_of_coord_zero {p : Interval1} (hp : p.1 0 = 0) : p = origin1 := by
  ext j; rw [Subsingleton.elim j 0]; exact hp
private lemma closure_intCut0_sub : closure intCut0 ⊆ {q : Interval1 | q.1 0 ≤ 0} :=
  (isClosed_le ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
    continuous_const).closure_subset_iff.mpr fun _ hq ↦ hq.1.le
private lemma closure_intCut1_sub : closure intCut1 ⊆ {q : Interval1 | 0 ≤ q.1 0} :=
  (isClosed_le continuous_const ((PiLp.continuous_apply 2 _ 0).comp
    continuous_subtype_val)).closure_subset_iff.mpr fun _ hq ↦ hq.1.le
private lemma int_cut_coord_sign {S : Finset (Fin 2)} {U : Set Interval1}
    (hU : IsRelHomCut openInterval1 intW S U) :
    ((0 : Fin 2) ∉ S → ∀ p ∈ U, 0 < p.1 0) ∧ ((1 : Fin 2) ∉ S → ∀ p ∈ U, p.1 0 < 0) := by
  have avoid (i : Fin 2) (hi : i ∉ S) {p : Interval1} (hp : p ∈ U) : p.1 0 ≠ 0 := fun h0 ↦
    ((hU.disjoint_collar i hi).closure_left hU.isOpen).notMem_of_mem_left
      (eq_origin1_of_coord_zero h0 ▸ origin1_mem_closure_intCut i) hp
  exact ⟨fun h0 p hp ↦ lt_of_le_of_ne (not_lt.mp fun hlt ↦
      (hU.disjoint_collar 0 h0).notMem_of_mem_left ⟨hlt, hU.subset hp⟩ hp) (avoid 0 h0 hp).symm,
    fun h1 p hp ↦ lt_of_le_of_ne (not_lt.mp fun hgt ↦
      (hU.disjoint_collar 1 h1).notMem_of_mem_left ⟨hgt, hU.subset hp⟩ hp) (avoid 1 h1 hp)⟩
private lemma int_cut_unique {S : Finset (Fin 2)} {U : Set Interval1}
    (hU : IsRelHomCut openInterval1 intW S U) :
    (S = ∅ → U = ∅) ∧ (S = {0} → U = intCut0) ∧ (S = {1} → U = intCut1) ∧
    (S = Finset.univ → interior (closure U) = univ) := by
  have ⟨hpos, hneg⟩ := int_cut_coord_sign hU; refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; rw [eq_empty_iff_forall_notMem]
    exact fun p hp ↦ absurd (hpos (by simp) p hp) (hneg (by simp) p hp).not_gt
  · rintro rfl; exact Subset.antisymm (fun p hp ↦ ⟨hneg (by decide) p hp, hU.subset hp⟩)
      (hU.contains_collar 0 (by decide))
  · rintro rfl; exact Subset.antisymm (fun p hp ↦ ⟨hpos (by decide) p hp, hU.subset hp⟩)
      (hU.contains_collar 1 (by decide))
  · rintro rfl
    have hcl_open : closure openInterval1 = univ := eq_univ_of_forall fun p ↦ by
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp p.2) with hp | hp
      · exact subset_closure (by rw [openInterval1_eq]; exact hp)
      · have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1) :=
          ⟨finrank_euclideanSpace_fin⟩
        have hbd := boundary_inter_subset_closure_inter_interior (d := 1) isOpen_univ ⟨mem_univ p,
          by rwa [TauCeti.boundary_closedBall, mem_preimage, mem_sphere_zero_iff_norm]⟩
        rwa [univ_inter, ← openInterval1_def] at hbd
    have hsub : openInterval1 ⊆ closure U := fun p hp ↦ by
      rcases lt_trichotomy (p.1 0) 0 with hlt | heq | hgt
      · exact subset_closure (hU.contains_collar 0 (Finset.mem_univ _) ⟨hlt, hp⟩)
      · rw [eq_origin1_of_coord_zero heq]; exact closure_mono
          (hU.contains_collar 0 (Finset.mem_univ _)) (origin1_mem_closure_intCut 0)
      · exact subset_closure (hU.contains_collar 1 (Finset.mem_univ _) ⟨hgt, hp⟩)
    rw [univ_subset_iff.mp (hcl_open.symm.subset.trans (closure_minimal hsub isClosed_closure)),
      interior_univ]
/-- Every boundary subsystem `S : Finset (Fin 2)` on `Interval1` has a unique minimal RH cut
up to its regular open core `interior (closure U)`. -/
theorem interval1_isUniqueMinCut : IsUniqueMinCut openInterval1 intW 0 := by
  rw [isUniqueMinCut_def]
  have hS : ∀ S : Finset (Fin 2), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by decide
  intro S U₁ U₂ hU₁ _ hU₂ _; have h1 := int_cut_unique hU₁; have h2 := int_cut_unique hU₂
  rcases hS S with rfl | rfl | rfl | rfl <;>
    simp [h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2.1, h2.2.2.1, h1.2.2.2, h2.2.2.2]
private lemma origin1_mem_openInterval1 : origin1 ∈ openInterval1 := by
  rw [openInterval1_eq]; change ‖(0 : EuclideanSpace ℝ (Fin 1))‖ < 1; simp
private lemma interiorFrontier_intCut_eq (i : Fin 2) :
    interiorFrontier openInterval1 (intW i ∩ openInterval1) = {origin1} := by
  ext p; simp only [mem_interiorFrontier, mem_singleton_iff]; constructor
  · intro ⟨hpM, hpfr⟩; rw [((isOpen_intW i).inter isOpen_openInterval1).frontier_eq] at hpfr
    exact eq_origin1_of_coord_zero (by
      rcases fin2_cases i with rfl | rfl
      · exact le_antisymm (closure_intCut0_sub hpfr.1) (not_lt.mp fun h ↦ hpfr.2 ⟨h, hpM⟩)
      · exact le_antisymm (not_lt.mp fun h ↦ hpfr.2 ⟨h, hpM⟩) (closure_intCut1_sub hpfr.1))
  · rintro rfl; refine ⟨origin1_mem_openInterval1, ?_⟩
    rw [((isOpen_intW i).inter isOpen_openInterval1).frontier_eq]
    refine ⟨origin1_mem_closure_intCut i, fun h ↦ ?_⟩
    rcases fin2_cases i with rfl | rfl <;> exact absurd h.1 (by simp [intW_def, origin1])
private lemma isRelHomCut_intCut (i : Fin 2) :
    IsRelHomCut openInterval1 intW {i} (intW i ∩ openInterval1) where
  isOpen := (isOpen_intW i).inter isOpen_openInterval1; subset := inter_subset_right
  contains_collar j hj := by rw [Finset.mem_singleton] at hj; subst hj; exact Subset.rfl
  disjoint_collar j hj :=
    interval1_isBoundaryCollar.pairwise_disjoint_collar (fun h ↦ hj (by simp [h]))
private lemma eArea_intCut (i : Fin 2) :
    eArea 0 (interiorFrontier openInterval1 (intW i ∩ openInterval1)) = 1 := by
  rw [interiorFrontier_intCut_eq i, eArea_def, Measure.hausdorffMeasure_zero_singleton]
private lemma relHomEEntropy_intCut (i : Fin 2) : relHomEEntropy openInterval1 intW 0 {i} = 1 :=
  le_antisymm ((relHomEEntropy_le (isRelHomCut_intCut i)).trans_eq (eArea_intCut i))
    (le_relHomEEntropy fun U hU ↦ by
      rcases fin2_cases i with rfl | rfl <;>
        [rw [(int_cut_unique hU).2.1 rfl, intCut0_def, eArea_intCut 0];
         rw [(int_cut_unique hU).2.2.1 rfl, intCut1_def, eArea_intCut 1]])
lemma relHomEEntropy_interval_zero : relHomEEntropy openInterval1 intW 0 {0} = 1 :=
  relHomEEntropy_intCut 0
lemma relHomEEntropy_interval_one : relHomEEntropy openInterval1 intW 0 {1} = 1 :=
  relHomEEntropy_intCut 1
private lemma min_intCut (i : Fin 2) : relHomEEntropy openInterval1 intW 0 {i} =
    eArea 0 (interiorFrontier openInterval1 (intW i ∩ openInterval1)) := by
  rw [eArea_intCut i, relHomEEntropy_intCut i]
private lemma fin_intCut (i : Fin 2) :
    eArea 0 (interiorFrontier openInterval1 (intW i ∩ openInterval1)) ≠ ⊤ :=
  (eArea_intCut i).symm ▸ ENNReal.one_ne_top

/-- Joint non-vacuity of Lemma 1 (`disjoint_of_disjoint_subsystems`) on `Interval1`. -/
theorem interval1_lemma1_joint_nonvacuity :
    CompactSpace Interval1 ∧ IsManifold (𝓡∂ 1) ω Interval1 ∧ IsRiemannianManifold (𝓡∂ 1) Interval1 ∧
    IsBoundaryCollar (𝓡∂ 1) openInterval1 intA intW ∧ IsUniqueMinCut openInterval1 intW 0 ∧
    Disjoint ({0} : Finset (Fin 2)) {1} ∧
    IsRelHomCut openInterval1 intW {0} intCut0 ∧ IsRelHomCut openInterval1 intW {1} intCut1 ∧
    relHomEEntropy openInterval1 intW 0 {0} = eArea 0 (interiorFrontier openInterval1 intCut0) ∧
    relHomEEntropy openInterval1 intW 0 {1} = eArea 0 (interiorFrontier openInterval1 intCut1) ∧
    eArea 0 (interiorFrontier openInterval1 intCut1) ≠ ⊤ ∧ Disjoint intCut0 intCut1 :=
  ⟨compactSpace_interval1, inferInstance, instInterval1IsRiemannianManifold,
    interval1_isBoundaryCollar, interval1_isUniqueMinCut, by decide, isRelHomCut_intCut 0,
    isRelHomCut_intCut 1, min_intCut 0, min_intCut 1, fin_intCut 1,
    disjoint_of_disjoint_subsystems isOpen_openInterval1 isOpen_intW interval1_isUniqueMinCut
      (by decide) (isRelHomCut_intCut 0) (min_intCut 0) (isRelHomCut_intCut 1) (min_intCut 1)
      (fin_intCut 1)⟩
private lemma interval1_adm_check :
    (![true, true] ∉ admissibleBitstrings (![{0}, {1}] : Fin 2 → Finset (Fin 2)) ∧
     ![false, false] ∉ admissibleBitstrings (![{0}, {1}] : Fin 2 → Finset (Fin 2)) ∧
     ![true, false] ∈ admissibleBitstrings (![{0}, {1}] : Fin 2 → Finset (Fin 2)) ∧
     ![false, true] ∈ admissibleBitstrings (![{0}, {1}] : Fin 2 → Finset (Fin 2))) ∧
    (![true, false] ∉ admissibleBitstrings (![{0}, {0}] : Fin 2 → Finset (Fin 2)) ∧
     ![false, true] ∉ admissibleBitstrings (![{0}, {0}] : Fin 2 → Finset (Fin 2))) := by
  simp only [mem_admissibleBitstrings, exclusionMap_eq_true_iff, Prod.forall, Fin.forall_fin_two,
    regionSigned_true, regionSigned_false, Matrix.cons_val_zero, Matrix.cons_val_one]; decide
private lemma int_half_mem_bulkPiece (b : Bool) (r : ℝ) (hr : |r| < 1)
    (h0 : b = true → r < 0) (h1 : b = false → 0 < r) :
    ⟨EuclideanSpace.single (0 : Fin 1) r, single_mem_closedBall1 hr.le⟩ ∈
      bulkPiece openInterval1 ![intCut0, intCut1] ![b, !b] := by
  have hl := mkInterval1_mem_open hr; refine mem_bulkPiece.mpr ⟨hl, fun l ↦ ?_⟩
  cases b <;> rcases fin2_cases l with rfl | rfl <;> simp only [Bool.not_false, Bool.not_true,
    Matrix.cons_val_zero, Matrix.cons_val_one, signedCut_true, signedCut_false]
  · exact ⟨hl, fun hcl ↦ by linarith [show r ≤ 0 by simpa using closure_intCut0_sub hcl, h1 rfl]⟩
  · exact ⟨mem_intW1.mpr (by simpa using h1 rfl), hl⟩
  · exact ⟨mem_intW0.mpr (by simpa using h0 rfl), hl⟩
  · exact ⟨hl, fun hcl ↦ by linarith [show 0 ≤ r by simpa using closure_intCut1_sub hcl, h0 rfl]⟩
private lemma int_cut_pair_props (j₀ j₁ : Fin 2) :
    (∀ l, IsRelHomCut openInterval1 intW (![{j₀}, {j₁}] l)
      (![intW j₀ ∩ openInterval1, intW j₁ ∩ openInterval1] l)) ∧
    (∀ l, relHomEEntropy openInterval1 intW 0 (![{j₀}, {j₁}] l) = eArea 0 (interiorFrontier
      openInterval1 (![intW j₀ ∩ openInterval1, intW j₁ ∩ openInterval1] l))) ∧
    (∀ l, eArea 0 (interiorFrontier openInterval1
      (![intW j₀ ∩ openInterval1, intW j₁ ∩ openInterval1] l)) ≠ ⊤) :=
  ⟨fun l ↦ by rcases fin2_cases l with rfl | rfl <;> exact isRelHomCut_intCut _,
   fun l ↦ by rcases fin2_cases l with rfl | rfl <;> exact min_intCut _,
   fun l ↦ by rcases fin2_cases l with rfl | rfl <;> exact fin_intCut _⟩

/-- Joint non-vacuity of Theorem 1 (`empty_bulkPiece_of_exclusionMap_ne_ones`) on `Interval1`,
instantiated for `I = ![{0}, {1}]` and `I' = ![{0}, {0}]`. -/
theorem interval1_theorem1_joint_nonvacuity :
    CompactSpace Interval1 ∧ IsManifold (𝓡∂ 1) ω Interval1 ∧ IsRiemannianManifold (𝓡∂ 1) Interval1 ∧
    IsBoundaryCollar (𝓡∂ 1) openInterval1 intA intW ∧ IsUniqueMinCut openInterval1 intW 0 ∧
    (let I : Fin 2 → Finset (Fin 2) := ![{0}, {1}]
     let σ : Fin 2 → Set Interval1 := ![intCut0, intCut1]
     (∀ l, IsRelHomCut openInterval1 intW (I l) (σ l)) ∧
     (∀ l, relHomEEntropy openInterval1 intW 0 (I l) =
       eArea 0 (interiorFrontier openInterval1 (σ l))) ∧
     (∀ l, eArea 0 (interiorFrontier openInterval1 (σ l)) ≠ ⊤) ∧
     (![true, true] ∉ admissibleBitstrings I) ∧ (![false, false] ∉ admissibleBitstrings I) ∧
     bulkPiece openInterval1 σ ![true, true] = ∅ ∧
     bulkPiece openInterval1 σ ![false, false] = ∅ ∧ (I 0 ≠ I 1 ∧ I 0 = Finset.univ \ I 1) ∧
     (![true, false] ∈ admissibleBitstrings I) ∧ (![false, true] ∈ admissibleBitstrings I) ∧
     (bulkPiece openInterval1 σ ![true, false]).Nonempty ∧
     (bulkPiece openInterval1 σ ![false, true]).Nonempty) ∧
    (let I' : Fin 2 → Finset (Fin 2) := ![{0}, {0}]
     let σ' : Fin 2 → Set Interval1 := ![intCut0, intCut0]
     (∀ l, IsRelHomCut openInterval1 intW (I' l) (σ' l)) ∧
     (∀ l, relHomEEntropy openInterval1 intW 0 (I' l) =
       eArea 0 (interiorFrontier openInterval1 (σ' l))) ∧
     (∀ l, eArea 0 (interiorFrontier openInterval1 (σ' l)) ≠ ⊤) ∧
     (![true, false] ∉ admissibleBitstrings I') ∧ (![false, true] ∉ admissibleBitstrings I') ∧
     bulkPiece openInterval1 σ' ![true, false] = ∅ ∧
     bulkPiece openInterval1 σ' ![false, true] = ∅) := by
  refine ⟨compactSpace_interval1, inferInstance, instInterval1IsRiemannianManifold,
    interval1_isBoundaryCollar, interval1_isUniqueMinCut, ?_, ?_⟩
  · dsimp only; obtain ⟨hCut, hmin, hfin⟩ := int_cut_pair_props 0 1
    obtain ⟨⟨hadm11, hadm00, hadm10, hadm01⟩, -⟩ := interval1_adm_check
    exact ⟨hCut, hmin, hfin, hadm11, hadm00,
      empty_bulkPiece_of_exclusionMap_ne_ones isOpen_openInterval1 isOpen_intW hCut
        interval1_isUniqueMinCut hmin hfin hadm11,
      empty_bulkPiece_of_exclusionMap_ne_ones isOpen_openInterval1 isOpen_intW hCut
        interval1_isUniqueMinCut hmin hfin hadm00,
      ⟨by decide, by decide⟩, hadm10, hadm01,
      ⟨_, int_half_mem_bulkPiece true (-1 / 2) (by norm_num) (fun _ ↦ by norm_num) (by simp)⟩,
      ⟨_, int_half_mem_bulkPiece false (1 / 2) (by norm_num) (by simp) (fun _ ↦ by norm_num)⟩⟩
  · dsimp only; obtain ⟨hCut, hmin, hfin⟩ := int_cut_pair_props 0 0
    obtain ⟨-, hadm10, hadm01⟩ := interval1_adm_check
    exact ⟨hCut, hmin, hfin, hadm10, hadm01,
      empty_bulkPiece_of_exclusionMap_ne_ones isOpen_openInterval1 isOpen_intW hCut
        interval1_isUniqueMinCut hmin hfin hadm10,
      empty_bulkPiece_of_exclusionMap_ne_ones isOpen_openInterval1 isOpen_intW hCut
        interval1_isUniqueMinCut hmin hfin hadm01⟩

end Interval1Witness

end Papers.arxiv_2204_03192
