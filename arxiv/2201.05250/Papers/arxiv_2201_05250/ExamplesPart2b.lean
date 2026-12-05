module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes O. Royset, "Consistent
   approximations in composite optimization", arXiv:2201.05250,
   https://arxiv.org/abs/2201.05250, DOI: https://doi.org/10.1007/s10107-022-01909-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalStability.WijsmanAttouch
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2201_05250.ExamplesPart2
import PaperLib.Optimization.VariationalAnalysis.SecondOrderSubdifferential
import PaperLib.Optimization.VariationalStability.GraphicalConvergence
import PaperLib.Optimization.VariationalStability.InteriorConvergence
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Instances.Matrix

/-! # Composite Approximation Examples: Oracle, Homotopy, Monitoring, and DC Models
Completes Section 3 of J. O. Royset, *Consistent approximations in composite optimization*
(`arXiv:2201.05250`, `Royset_consistency_approx_rev.tex`, 604–671):
- Example 3.9 (, 604–612): `oracleOuterApprox`, `convexOn_oracleOuterApprox`,
  `oracleOuterApprox_eq_at_sample`, `tendsto_oracleOuterApprox`, `tendstoGamma_oracleOuterApprox`,
  `oracleOuter_isConsistentApprox`.
- Example 3.10 (, 617–637): `homotopyInnerMap`,
  `locallyLipschitz_homotopyInnerMap`, `tendsto_homotopyApproxOuter_of_lt_top`,
  `tendstoGamma_homotopyApproxOuter`, `homotopy_isConsistentApprox`,
  `homotopyInnerMap_isConsistentApprox` (reusing `QuantitativeExamples` homotopy outer defs).
- Example 3.11 (, 645–656): `monitoringConj`, `monitoringOuter`,
  `monitoringOuter_apply_eq_biSup`, `tendstoGamma_monitoringOuter`, `monitoringOuter_ne_top`,
  `tendsto_monitoringOuter`, `monitoring_isConsistentApprox`, `monitoring_isWeaklyConsistentApprox`.
- Example 3.12 (, 658–670): `IsDCSmoothApprox`, `dcInitProj`, `dcOuter`, `dcInnerMap`,
  `isCoordSubdiffStable_iff_isDCSmoothApprox`, `isDCSmoothApprox_of_convexOn_of_tendstoGamma`,
  `dc_isWeaklyConsistentApprox`, `zero_mem_compositeOptMap_dc_iff`, `isCompositeStationary_dc_iff`.
- Errata: only blockwise epi-convergence in `SufficientConditionsRefinements` (`h^\nu = h`). -/

public section
noncomputable section
namespace Papers.arxiv_2201_05250
open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal Pointwise InnerProductSpace

private lemma inGamma0_coe_of_convexOn {k : ℕ} {g : EuclideanSpace ℝ (Fin k) → ℝ}
    (hg : ConvexOn ℝ Set.univ g) : InGamma0 (fun z ↦ (g z : EReal)) := by
  simpa using inGamma0_coe_add_charIndicator (continuousOn_univ.1 (hg.continuousOn isOpen_univ)) hg
    (mem_univ (0 : EuclideanSpace ℝ (Fin k))) isClosed_univ convex_univ
private lemma convexHull_innerLimitingSubdiff_coe_of_convexOn {k : ℕ}
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg : ConvexOn ℝ Set.univ g) (x) :
    convexHull ℝ (innerLimitingSubdiff (fun w ↦ (g w : EReal)) x) =
      innerLimitingSubdiff (fun w ↦ (g w : EReal)) x :=
  ((isEpiRegularAt_of_convex_epigraph (f := fun w ↦ (g w : EReal)) (x := x)
    (inGamma0_coe_of_convexOn hg).convex_epigraph (EReal.coe_ne_bot _)
    (EReal.coe_ne_top _)).convex_innerLimitingSubdiff).convexHull_eq
/-! ### Oracle Cutting-Plane Approximations -/
section OracleFunctions
variable {n m : ℕ}
/-- Cutting-plane outer model `max_{k ≤ ν} (h(z^k) + ⟪v^k, z - z^k⟫)` from `ν + 1` oracle cuts. -/
def oracleOuterApprox (h : EuclideanSpace ℝ (Fin m) → ℝ) (zPt vPt : ℕ → EuclideanSpace ℝ (Fin m))
    (ν : ℕ) (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (@Finset.univ (Fin (ν + 1)) _).sup' Finset.univ_nonempty
    fun k ↦ h (zPt k.1) + ⟪vPt k.1, z - zPt k.1⟫_ℝ
/-- Definitional unfolding of `oracleOuterApprox`. -/
theorem oracleOuterApprox_def (h : EuclideanSpace ℝ (Fin m) → ℝ) (zPt vPt) (ν : ℕ) (z) :
    oracleOuterApprox h zPt vPt ν z = (@Finset.univ (Fin (ν + 1)) _).sup' Finset.univ_nonempty
      fun k ↦ h (zPt k.1) + ⟪vPt k.1, z - zPt k.1⟫_ℝ := by unfold oracleOuterApprox; rfl
/-- Each cutting-plane model `oracleOuterApprox h zPt vPt ν` is convex on `ℝ^m`. -/
theorem convexOn_oracleOuterApprox (h : EuclideanSpace ℝ (Fin m) → ℝ) (zPt vPt) (ν : ℕ) :
    ConvexOn ℝ Set.univ (oracleOuterApprox h zPt vPt ν) := by
  refine ⟨convex_univ, fun u _ w _ a b ha hb hab ↦ ?_⟩
  simp only [oracleOuterApprox_def, smul_eq_mul]
  refine Finset.sup'_le Finset.univ_nonempty _ fun k hk ↦ ?_
  have hu := Finset.le_sup' (f := fun j : Fin (ν + 1) ↦ h (zPt j.1) + ⟪vPt j.1, u - zPt j.1⟫_ℝ) hk
  have hw := Finset.le_sup' (f := fun j : Fin (ν + 1) ↦ h (zPt j.1) + ⟪vPt j.1, w - zPt j.1⟫_ℝ) hk
  have haff : h (zPt k.1) + ⟪vPt k.1, (a • u + b • w) - zPt k.1⟫_ℝ = a * (h (zPt k.1) +
      ⟪vPt k.1, u - zPt k.1⟫_ℝ) + b * (h (zPt k.1) + ⟪vPt k.1, w - zPt k.1⟫_ℝ) := by
    obtain rfl : b = 1 - a := by linarith
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right]; ring
  linarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hw hb]
/-- Extended-real coercion of `oracleOuterApprox h zPt vPt ν` belongs to `InGamma0`. -/
theorem inGamma0_oracleOuterApprox (h : EuclideanSpace ℝ (Fin m) → ℝ) (zPt vPt) (ν : ℕ) :
    InGamma0 (fun z ↦ (oracleOuterApprox h zPt vPt ν z : EReal)) :=
  inGamma0_coe_of_convexOn (convexOn_oracleOuterApprox h zPt vPt ν)
section OracleConv
variable {h : EuclideanSpace ℝ (Fin m) → ℝ} {zPt vPt : ℕ → EuclideanSpace ℝ (Fin m)}
  (hh : ConvexOn ℝ Set.univ h)
  (hv : ∀ k, vPt k ∈ innerLimitingSubdiff (fun w ↦ (h w : EReal)) (zPt k))
include hh hv
/-- Supporting-hyperplane lower bound `oracleOuterApprox h zPt vPt ν z ≤ h z`. -/
theorem oracleOuterApprox_le (ν : ℕ) (z : EuclideanSpace ℝ (Fin m)) :
    oracleOuterApprox h zPt vPt ν z ≤ h z := by
  rw [oracleOuterApprox_def]; refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
  simpa only [← EReal.coe_add, EReal.coe_le_coe_iff] using
    ((mem_innerLimitingSubdiff_iff_of_inGamma0 (inGamma0_coe_of_convexOn hh)).1 (hv k.1)).2 z
/-- Exactness at sampled points: `oracleOuterApprox h zPt vPt ν (zPt k) = h (zPt k)` for `k ≤ ν`. -/
theorem oracleOuterApprox_eq_at_sample {k ν : ℕ} (hk : k ≤ ν) :
    oracleOuterApprox h zPt vPt ν (zPt k) = h (zPt k) := by
  refine le_antisymm (oracleOuterApprox_le hh hv ν (zPt k)) ?_; rw [oracleOuterApprox_def]
  exact le_trans (by simp) (Finset.le_sup' (f := fun j : Fin (ν + 1) ↦
    h (zPt j.1) + ⟪vPt j.1, zPt k - zPt j.1⟫_ℝ) (Finset.mem_univ ⟨k, Nat.lt_succ_of_le hk⟩))
private lemma tendsto_oracle_on_range :
    ∀ z ∈ Set.range zPt, Tendsto (fun ν ↦ oracleOuterApprox h zPt vPt ν z) atTop (𝓝 (h z)) := by
  rintro _ ⟨k, rfl⟩; exact tendsto_const_nhds.congr' ((eventually_ge_atTop k).mono fun _ hν ↦
    (oracleOuterApprox_eq_at_sample hh hv hν).symm)
/-- Pointwise convergence on `ℝ^m` of `oracleOuterApprox` when `Set.range zPt` is dense. -/
theorem tendsto_oracleOuterApprox (hdense : Dense (Set.range zPt)) (z) :
    Tendsto (fun ν ↦ oracleOuterApprox h zPt vPt ν z) atTop (𝓝 (h z)) :=
  VariationalAnalysis.tendsto_pointwise_of_convexOn_of_dense
    (convexOn_oracleOuterApprox h zPt vPt) hh hdense (tendsto_oracle_on_range hh hv) z
/-- Epi-convergence (`TendstoGamma`) of `oracleOuterApprox` when `Set.range zPt` is dense. -/
theorem tendstoGamma_oracleOuterApprox (hdense : Dense (Set.range zPt)) :
    TauCeti.TendstoGamma (fun ν z ↦ (oracleOuterApprox h zPt vPt ν z : EReal))
      (fun z ↦ (h z : EReal)) := VariationalAnalysis.tendstoGamma_coe_of_convexOn_of_dense
  (convexOn_oracleOuterApprox h zPt vPt) hh hdense (tendsto_oracle_on_range hh hv)
/-- Full consistency (`IsConsistentApprox`) of oracle cutting-plane composite approximations. -/
theorem oracleOuter_isConsistentApprox {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hdense : Dense (Set.range zPt))
    (hp : IsCompositeProblem X (fun z ↦ (h z : EReal)) F) : IsConsistentApprox
      (fun ν ↦ compositeObj X (fun z ↦ (oracleOuterApprox h zPt vPt ν z : EReal)) F)
      (fun ν ↦ compositeOptMap X (fun z ↦ (oracleOuterApprox h zPt vPt ν z : EReal)) F)
      (compositeObj X (fun z ↦ (h z : EReal)) F) (compositeOptMap X (fun z ↦ (h z : EReal)) F) :=
  isConsistentApprox_of_eq_set_of_eq_map (XSeq := fun _ ↦ X) (FSeq := fun _ ↦ F)
    (fun ν ↦ ⟨hp.nonempty, hp.isClosed, inGamma0_oracleOuterApprox h zPt vPt ν,
      hp.locallyLipschitz⟩) hp (tendstoGamma_oracleOuterApprox hh hv hdense)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (.realValued fun _ ↦ EReal.coe_ne_top _)
end OracleConv
end OracleFunctions
/-! ### Homotopy Method -/
section HomotopyMethod
variable {n m : ℕ}
/-- Augmented inner mapping `F(x) = (FHat(x), fLast(x)) ∈ ℝ^m`. -/
def homotopyInnerMap (_hm : 1 ≤ m)
    (FHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (m - 1)))
    (fLast : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ if hi : i.1 < m - 1 then (FHat x).ofLp ⟨i.1, hi⟩ else fLast x
/-- Definitional unfolding of `homotopyInnerMap`. -/
theorem homotopyInnerMap_def (hm : 1 ≤ m)
    (FHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (m - 1))) (fLast) (x) :
    homotopyInnerMap hm FHat fLast x = WithLp.toLp 2 fun i : Fin m ↦
      if hi : i.1 < m - 1 then (FHat x).ofLp ⟨i.1, hi⟩ else fLast x := by
  unfold homotopyInnerMap; rfl
@[simp, grind =] theorem homotopyInitProj_homotopyInnerMap (hm : 1 ≤ m)
    (FHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (m - 1))) (fLast) (x) :
    homotopyInitProj hm (homotopyInnerMap hm FHat fLast x) = FHat x := by
  ext j; simp [homotopyInitProj_def, homotopyInnerMap_def, j.isLt]
@[simp, grind =] theorem homotopyInnerMap_last (hm : 1 ≤ m)
    (FHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (m - 1))) (fLast) (x) :
    (homotopyInnerMap hm FHat fLast x).ofLp ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = fLast x := by
  simp [homotopyInnerMap_def]
/-- If `FHat` and `fLast` are locally Lipschitz, so is `homotopyInnerMap hm FHat fLast`. -/
theorem locallyLipschitz_homotopyInnerMap (hm : 1 ≤ m)
    {FHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (m - 1))} {fLast}
    (hFHat : LocallyLipschitz FHat) (hfLast : LocallyLipschitz fLast) :
    LocallyLipschitz (homotopyInnerMap hm FHat fLast) := by
  let emb : EuclideanSpace ℝ (Fin (m - 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y ↦ WithLp.toLp 2 fun i ↦ if h : i.1 < m - 1 then y.ofLp ⟨i.1, h⟩ else 0
        map_add' := fun _ _ ↦ by ext; dsimp; split_ifs <;> simp
        map_smul' := fun _ _ ↦ by ext; dsimp; split_ifs <;> simp }
  let lastCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) := LinearMap.toContinuousLinearMap
    { toFun := fun t ↦ WithLp.toLp 2 fun i ↦ if i.1 < m - 1 then 0 else t
      map_add' := fun _ _ ↦ by ext; dsimp; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by ext; dsimp; split_ifs <;> simp }
  have heq : homotopyInnerMap hm FHat fLast = fun x ↦ emb (FHat x) + lastCLM (fLast x) := by
    ext x i; change (if hi : i.1 < m - 1 then (FHat x).ofLp ⟨i.1, hi⟩ else fLast x) =
      (if hi : i.1 < m - 1 then (FHat x).ofLp ⟨i.1, hi⟩ else 0) + if i.1 < m - 1 then 0 else fLast x
    by_cases hi : i.1 < m - 1 <;> simp [hi]
  rw [heq]; exact (emb.lipschitzWith.locallyLipschitz.comp hFHat).add
    (lastCLM.lipschitzWith.locallyLipschitz.comp hfLast)
/-- Pointwise convergence on `{z | homotopyTargetOuter hm hHat z < ⊤}` as `lamSeq → 0`. -/
theorem tendsto_homotopyApproxOuter_of_lt_top (hm : 1 ≤ m) {hHat} (hhHat : InGamma0 hHat)
    {lamSeq : ℕ → ℝ} (hlam : Tendsto lamSeq atTop (𝓝 0)) {z : EuclideanSpace ℝ (Fin m)}
    (hz : homotopyTargetOuter hm hHat z < ⊤) :
    Tendsto (fun ν ↦ homotopyApproxOuter hm hHat (lamSeq ν) z) atTop
      (𝓝 (homotopyTargetOuter hm hHat z)) := by
  let y := homotopyInitProj hm z; set r : ℝ := (hHat y).toReal
  have hy_eq : hHat y = (r : EReal) :=
    (EReal.coe_toReal (by simpa [y, homotopyTargetOuter_def] using hz.ne) (hhHat.ne_bot y)).symm
  let zm : ℝ := z.ofLp ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  have hreal : Tendsto (fun ν ↦ (1 - lamSeq ν) * r + lamSeq ν * zm) atTop (𝓝 r) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hlam).mul_const r).add (hlam.mul_const zm)
  rw [homotopyTargetOuter_def, show hHat (homotopyInitProj hm z) = (r : EReal) from hy_eq]
  exact (EReal.tendsto_coe.2 hreal).congr fun ν ↦ by
    rw [homotopyApproxOuter_def, show hHat (homotopyInitProj hm z) = (r : EReal) from hy_eq,
      ← EReal.coe_mul, ← EReal.coe_add]
private lemma ereal_le_of_forall_coe_lt {u v : EReal} (hu : u ≠ ⊥)
    (h : ∀ b : ℝ, (b : EReal) < u → (b : EReal) ≤ v) : u ≤ v := by
  induction u using EReal.rec with
  | bot => exact (hu rfl).elim
  | coe r => induction v using EReal.rec with
    | bot => simpa [← EReal.coe_sub] using h (r - 1) (EReal.coe_lt_coe_iff.2 (sub_one_lt r))
    | coe l =>
      rw [EReal.coe_le_coe_iff]; by_contra! hlt
      linarith [EReal.coe_le_coe_iff.1 (h ((r + l) / 2) (EReal.coe_lt_coe_iff.2 (by linarith)))]
    | top => exact le_top
  | top => induction v using EReal.rec with
    | bot => simpa using h 0 (EReal.coe_lt_top 0)
    | coe l => linarith [EReal.coe_le_coe_iff.1 (h (l + 1) (EReal.coe_lt_top _))]
    | top => exact le_top
/-- Epi-convergence (`TauCeti.TendstoGamma`) of `homotopyApproxOuter hm hHat (lamSeq ν)` to
`homotopyTargetOuter hm hHat` as `lamSeq → 0`. -/
theorem tendstoGamma_homotopyApproxOuter (hm : 1 ≤ m) {hHat} (hhHat : InGamma0 hHat)
    {lamSeq : ℕ → ℝ} (hlam : Tendsto lamSeq atTop (𝓝 0)) : TauCeti.TendstoGamma
      (fun ν ↦ homotopyApproxOuter hm hHat (lamSeq ν)) (homotopyTargetOuter hm hHat) where
  le_liminf z zSeq hz := by
    let y := homotopyInitProj hm z; let iL : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
    have hy_lim := ((homotopyInitProj hm).continuous.tendsto z).comp hz
    have hzm_lim := ((PiLp.continuous_apply 2 _ iL).tendsto z).comp hz
    have hlam_lt : ∀ᶠ ν in atTop, lamSeq ν < 1 := hlam.eventually (Iio_mem_nhds zero_lt_one)
    rw [homotopyTargetOuter_def]; refine ereal_le_of_forall_coe_lt (hhHat.ne_bot y) fun b hb ↦ ?_
    have hev_lb : ∀ᶠ ν in atTop, (((1 - lamSeq ν) * b + lamSeq ν * (zSeq ν).ofLp iL : ℝ) : EReal) ≤
        homotopyApproxOuter hm hHat (lamSeq ν) (zSeq ν) :=
      ((hy_lim.eventually (hhHat.lowerSemicontinuous y b hb)).and hlam_lt).mono
        fun ν ⟨hgt, hlt⟩ ↦ by
        rw [homotopyApproxOuter_def, EReal.coe_add, EReal.coe_mul]
        exact add_le_add_left (mul_le_mul_of_nonneg_left hgt.le
          (EReal.coe_nonneg.2 (sub_pos.2 hlt).le)) _
    have hlb_lim : Tendsto (fun ν ↦ (((1 - lamSeq ν) * b + lamSeq ν * (zSeq ν).ofLp iL : ℝ) :
        EReal)) atTop (𝓝 (b : EReal)) := EReal.tendsto_coe.2 <| by simpa using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hlam).mul_const b).add (hlam.mul hzm_lim)
    exact hlb_lim.liminf_eq.symm.trans_le (liminf_le_liminf hev_lb)
  exists_tendsto_limsup_le z := ⟨fun _ ↦ z, tendsto_const_nhds, by
    by_cases hz : homotopyTargetOuter hm hHat z < ⊤
    · exact (tendsto_homotopyApproxOuter_of_lt_top hm hhHat hlam hz).limsup_eq.le
    · rw [not_lt_top_iff.1 hz]; exact le_top⟩
/-- Full consistency (`IsConsistentApprox`) of homotopy composite approximations as `lamSeq → 0`. -/
theorem homotopy_isConsistentApprox {X : Set (EuclideanSpace ℝ (Fin n))} {F} (hm : 1 ≤ m) {hHat}
    (hhHat : InGamma0 hHat) {lamSeq : ℕ → ℝ} (hlam : Tendsto lamSeq atTop (𝓝 0))
    (hp : IsCompositeProblem X (homotopyTargetOuter hm hHat) F) :
    IsConsistentApprox (fun ν ↦ compositeObj X (homotopyApproxOuter hm hHat (lamSeq ν)) F)
      (fun ν ↦ compositeOptMap X (homotopyApproxOuter hm hHat (lamSeq ν)) F)
      (compositeObj X (homotopyTargetOuter hm hHat) F)
      (compositeOptMap X (homotopyTargetOuter hm hHat) F) := by
  let lamSeq' : ℕ → ℝ := fun ν ↦ if lamSeq ν < 1 then lamSeq ν else 0
  have hlam_ev : ∀ᶠ ν in atTop, lamSeq ν < 1 := hlam.eventually (Iio_mem_nhds zero_lt_one)
  have hlam_eq : ∀ᶠ ν in atTop, lamSeq' ν = lamSeq ν := hlam_ev.mono fun ν h ↦ by simp [lamSeq', h]
  have hlam'_lt : ∀ ν, lamSeq' ν < 1 := fun ν ↦ by
    dsimp [lamSeq']; split_ifs with h
    · exact h
    · exact zero_lt_one
  have hlam' : Tendsto lamSeq' atTop (𝓝 0) := hlam.congr' (hlam_eq.mono fun _ h ↦ h.symm)
  have hcons' : IsConsistentApprox
      (fun ν ↦ compositeObj X (homotopyApproxOuter hm hHat (lamSeq' ν)) F)
      (fun ν ↦ compositeOptMap X (homotopyApproxOuter hm hHat (lamSeq' ν)) F)
      (compositeObj X (homotopyTargetOuter hm hHat) F)
      (compositeOptMap X (homotopyTargetOuter hm hHat) F) :=
    isConsistentApprox_of_eq_set_of_eq_map (XSeq := fun _ ↦ X) (FSeq := fun _ ↦ F)
      (fun ν ↦ ⟨hp.nonempty, hp.isClosed, inGamma0_homotopyApproxOuter hm hhHat (hlam'_lt ν),
        hp.locallyLipschitz⟩) hp (tendstoGamma_homotopyApproxOuter hm hhHat hlam')
      (fun _ ↦ rfl) (fun _ ↦ rfl) (.relDomBdry
        (fun _ hz ↦ tendsto_homotopyApproxOuter_of_lt_top hm hhHat hlam' hz.1)
        (fun _ _ _ ↦ rfl) (fun _ ↦ Subset.rfl))
  exact ⟨hcons'.1.congr (hlam_eq.mono fun ν h ↦ by simp [h]) rfl,
    hcons'.2.congr (hlam_eq.mono fun ν h ↦ by simp [h])⟩
/-- Specialization of `homotopy_isConsistentApprox` to `F = homotopyInnerMap hm FHat fLast`. -/
theorem homotopyInnerMap_isConsistentApprox {X : Set (EuclideanSpace ℝ (Fin n))} (hm : 1 ≤ m)
    {hHat} {FHat} {fLast} {lamSeq : ℕ → ℝ} (hX_ne : X.Nonempty) (hX_cl : IsClosed X)
    (hhHat : InGamma0 hHat) (hFHat : LocallyLipschitz FHat) (hfLast : LocallyLipschitz fLast)
    (hlam : Tendsto lamSeq atTop (𝓝 0)) :
    IsConsistentApprox
      (fun ν ↦ compositeObj X (homotopyApproxOuter hm hHat (lamSeq ν))
        (homotopyInnerMap hm FHat fLast))
      (fun ν ↦ compositeOptMap X (homotopyApproxOuter hm hHat (lamSeq ν))
        (homotopyInnerMap hm FHat fLast))
      (compositeObj X (homotopyTargetOuter hm hHat) (homotopyInnerMap hm FHat fLast))
      (compositeOptMap X (homotopyTargetOuter hm hHat) (homotopyInnerMap hm FHat fLast)) :=
  homotopy_isConsistentApprox hm hhHat hlam ⟨hX_ne, hX_cl,
    inGamma0_homotopyTargetOuter hm hhHat, locallyLipschitz_homotopyInnerMap hm hFHat hfLast⟩
end HomotopyMethod
/-! ### Monitoring Functions in Extended Nonlinear Programming -/
section MonitoringFunctions
variable {n m : ℕ}
private def quadHalf (B : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ⟪y, WithLp.toLp 2 (B.mulVec y.ofLp)⟫_ℝ
private lemma inner_mulVec_eq_dot (B : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪y, WithLp.toLp 2 (B.mulVec y.ofLp)⟫_ℝ = dotProduct y.ofLp (B.mulVec y.ofLp) := by
  rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
private lemma quadHalf_eq_sum (B : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    quadHalf B y = (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, B i j * (y.ofLp i * y.ofLp j) := by
  rw [quadHalf, inner_mulVec_eq_dot, dotProduct]; congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma continuous_quadHalf (B : Matrix (Fin m) (Fin m) ℝ) : Continuous (quadHalf B) := by
  rw [funext (quadHalf_eq_sum B)]; fun_prop
private lemma tendsto_quadHalf {BSeq : ℕ → Matrix (Fin m) (Fin m) ℝ} {B}
    {ySeq : ℕ → EuclideanSpace ℝ (Fin m)} {y} (hB : Tendsto BSeq atTop (𝓝 B))
    (hy : Tendsto ySeq atTop (𝓝 y)) :
    Tendsto (fun ν ↦ quadHalf (BSeq ν) (ySeq ν)) atTop (𝓝 (quadHalf B y)) := by
  simp_rw [quadHalf_eq_sum]; refine tendsto_const_nhds.mul <| tendsto_finsetSum _ fun i _ ↦
    tendsto_finsetSum _ fun j _ ↦ ((tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hB) i)) j).mul
      ((((PiLp.continuous_apply 2 _ i).tendsto y).comp hy).mul
        (((PiLp.continuous_apply 2 _ j).tendsto y).comp hy))
private lemma convexOn_quadHalf {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.PosSemidef) :
    ConvexOn ℝ Set.univ (quadHalf B) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * a * b * dotProduct (u - v).ofLp (B.mulVec (u - v).ofLp) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) ha) hb)
      (by simpa using hB.dotProduct_mulVec_nonneg (u - v).ofLp)
  have hdot : dotProduct (u - v).ofLp (B.mulVec (u - v).ofLp) =
      ∑ i : Fin m, ∑ j : Fin m, B i j * ((u.ofLp i - v.ofLp i) * (u.ofLp j - v.ofLp j)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, PiLp.sub_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiff : a * quadHalf B u + b * quadHalf B v - quadHalf B (a • u + b • v) =
      (1 / 2 : ℝ) * a * b * dotProduct (u - v).ofLp (B.mulVec (u - v).ofLp) := by
    obtain rfl : b = 1 - a := by linarith
    rw [quadHalf_eq_sum, quadHalf_eq_sum, quadHalf_eq_sum, hdot]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith
/-- Primal quadratic-indicator conjugate `(1 / 2) ⟪y, B y⟫ + ι_Y(y)` for monitoring functions. -/
def monitoringConj (Y : Set (EuclideanSpace ℝ (Fin m))) (B : Matrix (Fin m) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : EReal :=
  (((1 / 2 : ℝ) * ⟪y, WithLp.toLp 2 (B.mulVec y.ofLp)⟫_ℝ : ℝ) : EReal) + charIndicator Y y
/-- Definitional unfolding of `monitoringConj`. -/
theorem monitoringConj_def (Y : Set (EuclideanSpace ℝ (Fin m))) (B : Matrix (Fin m) (Fin m) ℝ) (y) :
    monitoringConj Y B y = (((1 / 2 : ℝ) * ⟪y, WithLp.toLp 2 (B.mulVec y.ofLp)⟫_ℝ : ℝ) : EReal) +
      charIndicator Y y := by unfold monitoringConj; rfl
/-- Extended-NLP monitoring outer function `h(z) = (monitoringConj Y B)^*(z)`. -/
def monitoringOuter (Y : Set (EuclideanSpace ℝ (Fin m))) (B : Matrix (Fin m) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) → EReal :=
  TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) (monitoringConj Y B)
/-- Definitional unfolding of `monitoringOuter`. -/
theorem monitoringOuter_def (Y : Set (EuclideanSpace ℝ (Fin m))) (B : Matrix (Fin m) (Fin m) ℝ) :
    monitoringOuter Y B =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) (monitoringConj Y B) := by
  unfold monitoringOuter; rfl
/-- Formula `monitoringOuter Y B z = ⨆ y ∈ Y, ((⟪z, y⟫ - (1 / 2) ⟪y, B y⟫ : ℝ) : EReal)`. -/
theorem monitoringOuter_apply_eq_biSup (Y : Set (EuclideanSpace ℝ (Fin m)))
    (B : Matrix (Fin m) (Fin m) ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    monitoringOuter Y B z = ⨆ y ∈ Y,
      (((⟪z, y⟫_ℝ - (1 / 2 : ℝ) * ⟪y, WithLp.toLp 2 (B.mulVec y.ofLp)⟫_ℝ) : ℝ) : EReal) := by
  rw [monitoringOuter_def, TauCeti.fenchelConjugate_apply]; refine iSup_congr fun y ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm y z, monitoringConj_def]; by_cases hy : y ∈ Y
  · rw [charIndicator_of_mem hy, add_zero, ← EReal.coe_sub]; simp [hy]
  · rw [charIndicator_of_notMem hy, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top]
    simp [hy]
/-- For nonempty closed convex `Y` and `B.PosSemidef`, `monitoringConj Y B` is in `InGamma0`. -/
theorem inGamma0_monitoringConj {Y : Set (EuclideanSpace ℝ (Fin m))} {B} (hY_ne : Y.Nonempty)
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y) (hB : B.PosSemidef) :
    InGamma0 (monitoringConj Y B) := by
  obtain ⟨y₀, hy₀⟩ := hY_ne; rw [funext (monitoringConj_def Y B)]
  exact inGamma0_coe_add_charIndicator (continuous_quadHalf B) (convexOn_quadHalf hB) hy₀ hY_cl
    hY_conv
/-- For nonempty closed convex `Y` and `B.PosSemidef`, `monitoringOuter Y B` is in `InGamma0`. -/
theorem inGamma0_monitoringOuter {Y : Set (EuclideanSpace ℝ (Fin m))} {B} (hY_ne : Y.Nonempty)
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y) (hB : B.PosSemidef) :
    InGamma0 (monitoringOuter Y B) := by
  rw [monitoringOuter_def]; exact (inGamma0_monitoringConj hY_ne hY_cl hY_conv hB).fenchelConjugate
/-- Epi-convergence of `monitoringConj (YSeq ν) (BSeq ν)` for `BSeq → B` and `TendstoPK YSeq Y`. -/
theorem tendstoGamma_monitoringConj {YSeq} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {BSeq : ℕ → Matrix (Fin m) (Fin m) ℝ} {B} (hB_lim : Tendsto BSeq atTop (𝓝 B))
    (hY_lim : TopologicalSpace.TendstoPK YSeq Y) :
    TauCeti.TendstoGamma (fun ν ↦ monitoringConj (YSeq ν) (BSeq ν)) (monitoringConj Y B) where
  le_liminf y ySeq hy := by
    have hInd := (VariationalAnalysis.tendstoGamma_charIndicator_iff.2 hY_lim).le_liminf hy
    by_cases hyY : y ∈ Y
    · rw [monitoringConj_def, charIndicator_of_mem hyY, add_zero]; change (quadHalf B y : EReal) ≤ _
      have hle : ∀ᶠ ν in atTop,
          (quadHalf (BSeq ν) (ySeq ν) : EReal) ≤ monitoringConj (YSeq ν) (BSeq ν) (ySeq ν) :=
        Eventually.of_forall fun ν ↦ by
          rw [monitoringConj_def]; change (quadHalf (BSeq ν) (ySeq ν) : EReal) ≤
            (quadHalf (BSeq ν) (ySeq ν) : EReal) + charIndicator (YSeq ν) (ySeq ν)
          by_cases hm : ySeq ν ∈ YSeq ν <;> simp [hm, charIndicator_of_mem,
            charIndicator_of_notMem, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact (EReal.tendsto_coe.2 (tendsto_quadHalf hB_lim hy)).liminf_eq.symm.trans_le
        (liminf_le_liminf hle)
    · rw [monitoringConj_def, charIndicator_of_notMem hyY,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      rw [charIndicator_of_notMem hyY, top_le_iff] at hInd
      have hev_not : ∀ᶠ ν in atTop, ySeq ν ∉ YSeq ν := by
        by_contra hf; rw [not_eventually] at hf
        have h0 : liminf (fun ν ↦ charIndicator (YSeq ν) (ySeq ν)) atTop ≤ 0 :=
          liminf_le_of_frequently_le' (hf.mono fun ν hν ↦ by
            rw [not_not] at hν; simp [charIndicator_of_mem hν])
        exact absurd (hInd ▸ h0) (by simp)
      rw [liminf_congr (hev_not.mono fun ν hν ↦ by
        rw [monitoringConj_def, charIndicator_of_notMem hν,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]), liminf_const]
  exists_tendsto_limsup_le y := by
    by_cases hyY : y ∈ Y
    · obtain ⟨ySeq, hy_lim, hy_sup⟩ :=
        (VariationalAnalysis.tendstoGamma_charIndicator_iff.2 hY_lim).exists_tendsto_limsup_le y
      rw [charIndicator_of_mem hyY] at hy_sup
      have hev_mem : ∀ᶠ ν in atTop, ySeq ν ∈ YSeq ν :=
        (eventually_lt_of_limsup_lt (hy_sup.trans_lt (by norm_num : (0 : EReal) < 1))).mono
          fun ν hν ↦ by by_contra hnot; simp [charIndicator_of_notMem hnot] at hν
      have hlim : Tendsto (fun ν ↦ monitoringConj (YSeq ν) (BSeq ν) (ySeq ν)) atTop
          (𝓝 (monitoringConj Y B y)) := by
        rw [monitoringConj_def, charIndicator_of_mem hyY, add_zero]
        refine (EReal.tendsto_coe.2 (tendsto_quadHalf hB_lim hy_lim)).congr' (hev_mem.mono ?_)
        intro ν hν; change (quadHalf (BSeq ν) (ySeq ν) : EReal) =
          monitoringConj (YSeq ν) (BSeq ν) (ySeq ν)
        rw [monitoringConj_def, charIndicator_of_mem hν, add_zero]; rfl
      exact ⟨ySeq, hy_lim, hlim.limsup_eq.le⟩
    · refine ⟨fun _ ↦ y, tendsto_const_nhds, ?_⟩
      rw [monitoringConj_def, charIndicator_of_notMem hyY,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
/-- If `B.PosSemidef` and `B.PosDef ∨ Bornology.IsBounded Y`, `monitoringOuter Y B z ≠ ⊤`. -/
theorem monitoringOuter_ne_top {Y : Set (EuclideanSpace ℝ (Fin m))} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.PosSemidef) (hfin : B.PosDef ∨ Bornology.IsBounded Y) (z) :
    monitoringOuter Y B z ≠ ⊤ := by
  rw [monitoringOuter_apply_eq_biSup]; rcases hfin with hB_pd | hY_bdd
  · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact ne_of_lt (lt_of_le_of_lt (iSup₂_le fun y _ ↦ by rw [Subsingleton.elim y 0]; simp)
        (EReal.coe_lt_top (0 : ℝ)))
    · let S : Set (EuclideanSpace ℝ (Fin m)) := Metric.sphere 0 1
      have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hm_pos⟩ (1 : ℝ), by
        simp [S, EuclideanSpace.single, PiLp.norm_single]⟩
      obtain ⟨u₀, hu₀_S, hu₀_min⟩ := isCompact_sphere (0 : EuclideanSpace ℝ (Fin m)) 1
        |>.exists_isMinOn hS_ne (continuous_const.mul (continuous_quadHalf B)).continuousOn
      have hu₀_ne : u₀.ofLp ≠ 0 := fun h0 ↦ by
        simp [show u₀ = 0 by ext i; exact congrFun h0 i] at hu₀_S
      set c : ℝ := 2 * quadHalf B u₀; have hc_pos : 0 < c := by
        dsimp [c, quadHalf]; rw [inner_mulVec_eq_dot]
        simpa using (Matrix.posDef_iff_dotProduct_mulVec.1 hB_pd).2 hu₀_ne
      have hcoer : ∀ y : EuclideanSpace ℝ (Fin m), c * ‖y‖ ^ 2 ≤ 2 * quadHalf B y := fun y ↦ by
        by_cases hy0 : y = 0; · subst hy0; simp [quadHalf]
        have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0; have hmin : c ≤ 2 * quadHalf B (‖y‖⁻¹ • y) :=
          hu₀_min (by simp [norm_smul, inv_mul_cancel₀ hy_pos.ne'])
        have hscale : 2 * quadHalf B (‖y‖⁻¹ • y) = (‖y‖⁻¹) ^ 2 * (2 * quadHalf B y) := by
          simp only [quadHalf_eq_sum, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        have hmul := mul_le_mul_of_nonneg_right (hscale ▸ hmin) (sq_nonneg ‖y‖)
        rwa [mul_right_comm ((‖y‖⁻¹) ^ 2), inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hy_pos.ne'), one_mul] at hmul
      refine ne_of_lt (lt_of_le_of_lt (iSup₂_le fun y _ ↦ EReal.coe_le_coe_iff.2 ?_)
        (EReal.coe_lt_top (‖z‖ ^ 2 / (2 * c))))
      have hq_lb : (c / 2) * ‖y‖ ^ 2 ≤ (1 / 2 : ℝ) * ⟪y, WithLp.toLp 2 (B.mulVec y.ofLp)⟫_ℝ := by
        have := hcoer y; dsimp [quadHalf] at this; linarith
      rw [le_div_iff₀ (by positivity : 0 < 2 * c)]
      nlinarith [real_inner_le_norm z y, sq_nonneg (c * ‖y‖ - ‖z‖)]
  · obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : _)).1 hY_bdd
    refine ne_of_lt (lt_of_le_of_lt (iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.2 ?_)
      (EReal.coe_lt_top (‖z‖ * max R 0)))
    have hyn : ‖y‖ ≤ max R 0 := (mem_closedBall_zero_iff.1 (hR hy)).trans (le_max_left R 0)
    have hq_nn : 0 ≤ (1 / 2 : ℝ) * ⟪y, WithLp.toLp 2 (B.mulVec y.ofLp)⟫_ℝ := by
      rw [inner_mulVec_eq_dot]; exact mul_nonneg (by positivity)
        (by simpa using hB.dotProduct_mulVec_nonneg y.ofLp)
    linarith [(real_inner_le_norm z y).trans (mul_le_mul_of_nonneg_left hyn (norm_nonneg z))]
section MonitoringSeq
variable {YSeq : ℕ → Set (EuclideanSpace ℝ (Fin m))} {Y : Set (EuclideanSpace ℝ (Fin m))}
  {BSeq : ℕ → Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin m) (Fin m) ℝ}
  (hYSeq_ne : ∀ ν, (YSeq ν).Nonempty) (hYSeq_cl : ∀ ν, IsClosed (YSeq ν))
  (hYSeq_conv : ∀ ν, Convex ℝ (YSeq ν)) (hBSeq : ∀ ν, (BSeq ν).PosSemidef)
  (hY_ne : Y.Nonempty) (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y) (hB : B.PosSemidef)
  (hB_lim : Tendsto BSeq atTop (𝓝 B)) (hY_lim : TopologicalSpace.TendstoPK YSeq Y)
include hYSeq_ne hYSeq_cl hYSeq_conv hBSeq hY_ne hY_cl hY_conv hB hB_lim hY_lim
/-- Epi-convergence of `monitoringOuter (YSeq ν) (BSeq ν)` via Wijsman's duality theorem. -/
theorem tendstoGamma_monitoringOuter :
    TauCeti.TendstoGamma (fun ν ↦ monitoringOuter (YSeq ν) (BSeq ν)) (monitoringOuter Y B) := by
  simp_rw [monitoringOuter_def]; exact (VariationalAnalysis.tendstoGamma_fenchelConjugate_iff
    (fun ν ↦ inGamma0_monitoringConj (hYSeq_ne ν) (hYSeq_cl ν) (hYSeq_conv ν) (hBSeq ν))
    (inGamma0_monitoringConj hY_ne hY_cl hY_conv hB)).1 (tendstoGamma_monitoringConj hB_lim hY_lim)
/-- Pointwise convergence everywhere on `ℝ^m` of `monitoringOuter (YSeq ν) (BSeq ν)`. -/
theorem tendsto_monitoringOuter (hfin : B.PosDef ∨ Bornology.IsBounded Y) (z) :
    Tendsto (fun ν ↦ monitoringOuter (YSeq ν) (BSeq ν) z) atTop (𝓝 (monitoringOuter Y B z)) :=
  (tendstoGamma_monitoringOuter hYSeq_ne hYSeq_cl hYSeq_conv hBSeq hY_ne hY_cl hY_conv hB hB_lim
    hY_lim).tendsto_apply_of_ne_top (fun ν ↦
      (inGamma0_monitoringOuter (hYSeq_ne ν) (hYSeq_cl ν) (hYSeq_conv ν) (hBSeq ν)).ne_bot)
    (inGamma0_monitoringOuter hY_ne hY_cl hY_conv hB).ne_bot (monitoringOuter_ne_top hB hfin)
    (fun ν ↦ (inGamma0_monitoringOuter (hYSeq_ne ν) (hYSeq_cl ν) (hYSeq_conv ν)
      (hBSeq ν)).convex_epigraph) tendsto_const_nhds
/-- Full consistency (`IsConsistentApprox`) of monitoring approximations on fixed `X` and `F`. -/
theorem monitoring_isConsistentApprox {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hfin : B.PosDef ∨ Bornology.IsBounded Y) (hp : IsCompositeProblem X (monitoringOuter Y B) F) :
    IsConsistentApprox (fun ν ↦ compositeObj X (monitoringOuter (YSeq ν) (BSeq ν)) F)
      (fun ν ↦ compositeOptMap X (monitoringOuter (YSeq ν) (BSeq ν)) F)
      (compositeObj X (monitoringOuter Y B) F) (compositeOptMap X (monitoringOuter Y B) F) :=
  isConsistentApprox_of_eq_set_of_eq_map (XSeq := fun _ ↦ X) (FSeq := fun _ ↦ F)
    (fun ν ↦ ⟨hp.nonempty, hp.isClosed, inGamma0_monitoringOuter (hYSeq_ne ν) (hYSeq_cl ν)
      (hYSeq_conv ν) (hBSeq ν), hp.locallyLipschitz⟩) hp
    (tendstoGamma_monitoringOuter hYSeq_ne hYSeq_cl hYSeq_conv hBSeq hY_ne hY_cl hY_conv hB hB_lim
      hY_lim) (fun _ ↦ rfl) (fun _ ↦ rfl) (.realValued (monitoringOuter_ne_top hB hfin))
/-- Weak consistency (`IsWeaklyConsistentApprox`) of monitoring approximations with approximated
convex feasible sets `XSeq` and subdifferentially stable inner maps `FSeq`. -/
theorem monitoring_isWeaklyConsistentApprox {XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {FSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hfin : B.PosDef ∨ Bornology.IsBounded Y)
    (hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (monitoringOuter (YSeq ν) (BSeq ν)) (FSeq ν))
    (hp : IsCompositeProblem X (monitoringOuter Y B) F) (hX : TopologicalSpace.TendstoPK XSeq X)
    (hXSeq_conv : ∀ ν, Convex ℝ (XSeq ν)) (hX_conv : Convex ℝ X) (hF : ∀ i : Fin m,
      IsCoordSubdiffStable XSeq X (fun ν y ↦ (FSeq ν y).ofLp i) (fun y ↦ (F y).ofLp i)) :
    IsWeaklyConsistentApprox
      (fun ν ↦ compositeObj (XSeq ν) (monitoringOuter (YSeq ν) (BSeq ν)) (FSeq ν))
      (fun ν ↦ compositeOptMap (XSeq ν) (monitoringOuter (YSeq ν) (BSeq ν)) (FSeq ν))
      (compositeObj X (monitoringOuter Y B) F) (compositeOptMap X (monitoringOuter Y B) F) :=
  isWeaklyConsistentApprox_of_ne_top hpSeq hp (tendstoGamma_monitoringOuter hYSeq_ne hYSeq_cl
    hYSeq_conv hBSeq hY_ne hY_cl hY_conv hB hB_lim hY_lim) hX hXSeq_conv hX_conv hF
    (monitoringOuter_ne_top hB hfin)
end MonitoringSeq
end MonitoringFunctions
/-! ### Difference-of-Convex Functions -/
section DifferenceOfConvex
variable {n : ℕ}
/-- Smooth difference-of-convex approximation condition on `X`: along every `xSeq ν ∈ X → x ∈ X`,
`gSeq ν (xSeq ν) → g x` and `{∇(gSeq ν)(xSeq ν) | ν}` is bounded with cluster points in `∂g(x)`. -/
def IsDCSmoothApprox (X : Set (EuclideanSpace ℝ (Fin n)))
    (gSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ X, ∀ xSeq : ℕ → EuclideanSpace ℝ (Fin n), (∀ ν, xSeq ν ∈ X) → Tendsto xSeq atTop (𝓝 x) →
    Tendsto (fun ν ↦ gSeq ν (xSeq ν)) atTop (𝓝 (g x)) ∧
    Bornology.IsBounded (Set.range fun ν ↦ gradient (gSeq ν) (xSeq ν)) ∧
    ∀ (φ : ℕ → ℕ) (vBar : EuclideanSpace ℝ (Fin n)), StrictMono φ →
      Tendsto (fun k ↦ gradient (gSeq (φ k)) (xSeq (φ k))) atTop (𝓝 vBar) →
      vBar ∈ innerLimitingSubdiff (fun w ↦ (g w : EReal)) x
@[simp, grind =] theorem isDCSmoothApprox_iff {X : Set (EuclideanSpace ℝ (Fin n))} {gSeq} {g} :
    IsDCSmoothApprox X gSeq g ↔ ∀ x ∈ X, ∀ xSeq : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ ν, xSeq ν ∈ X) → Tendsto xSeq atTop (𝓝 x) →
      Tendsto (fun ν ↦ gSeq ν (xSeq ν)) atTop (𝓝 (g x)) ∧
      Bornology.IsBounded (Set.range fun ν ↦ gradient (gSeq ν) (xSeq ν)) ∧
      ∀ (φ : ℕ → ℕ) (vBar : EuclideanSpace ℝ (Fin n)), StrictMono φ →
        Tendsto (fun k ↦ gradient (gSeq (φ k)) (xSeq (φ k))) atTop (𝓝 vBar) →
        vBar ∈ innerLimitingSubdiff (fun w ↦ (g w : EReal)) x := by unfold IsDCSmoothApprox; rfl
/-- For `C¹` smooth `gSeq ν` and convex `g`, coordinate subdifferential stability on constant `X`
is equivalent to `IsDCSmoothApprox X gSeq g`. -/
theorem isCoordSubdiffStable_iff_isDCSmoothApprox {X : Set (EuclideanSpace ℝ (Fin n))}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hgSeq : ∀ ν, ContDiff ℝ 1 (gSeq ν)) (hg : ConvexOn ℝ Set.univ g) :
    IsCoordSubdiffStable (fun _ ↦ X) X gSeq g ↔ IsDCSmoothApprox X gSeq g := by
  have hsub_eq (ν) (y) : innerLimitingSubdiff (fun w ↦ (gSeq ν w : EReal)) y =
      {gradient (gSeq ν) y} :=
    VariationalAnalysis.innerLimitingSubdiff_coe_eq_singleton_gradient_of_contDiffAt
      (hgSeq ν).contDiffAt
  rw [isCoordSubdiffStable_iff, isDCSmoothApprox_iff]
  refine forall₂_congr fun x _ ↦ forall_congr' fun xSeq ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ⟨fun H ↦ ?_, fun H vSeq hvSeq ↦ ?_⟩
  · simpa only [convexHull_innerLimitingSubdiff_coe_of_convexOn hg x] using
      H (fun ν ↦ gradient (gSeq ν) (xSeq ν)) fun ν ↦ by rw [hsub_eq]; rfl
  · obtain rfl : vSeq = fun ν ↦ gradient (gSeq ν) (xSeq ν) := funext fun ν ↦ by
      have hm := hvSeq ν; rwa [hsub_eq, mem_singleton_iff] at hm
    rwa [convexHull_innerLimitingSubdiff_coe_of_convexOn hg x]
/-- Smooth convex `gSeq ν` epi-converging to convex `g` satisfy `IsDCSmoothApprox X gSeq g`. -/
theorem isDCSmoothApprox_of_convexOn_of_tendstoGamma (X : Set (EuclideanSpace ℝ (Fin n)))
    {gSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hgSeq_cd : ∀ ν, ContDiff ℝ 1 (gSeq ν)) (hgSeq_conv : ∀ ν, ConvexOn ℝ Set.univ (gSeq ν))
    (hg : ConvexOn ℝ Set.univ g)
    (hGamma : TauCeti.TendstoGamma (fun ν w ↦ (gSeq ν w : EReal)) (fun w ↦ (g w : EReal))) :
    IsDCSmoothApprox X gSeq g := (isCoordSubdiffStable_iff_isDCSmoothApprox hgSeq_cd hg).1
  (isCoordSubdiffStable_of_convexOn_of_tendstoGamma hgSeq_conv hg hGamma)
private abbrev dcBlockSize (n : ℕ) (k : Fin 2) : ℕ := match k.1 with | 0 => n | _ => 1
private def dcIdxEquiv (n : ℕ) : Fin (n + 1) ≃ Σ k : Fin 2, Fin (dcBlockSize n k) where
  toFun idx := if h : idx.1 < n then ⟨⟨0, zero_lt_two⟩, ⟨idx.1, h⟩⟩
    else ⟨⟨1, one_lt_two⟩, ⟨0, zero_lt_one⟩⟩
  invFun
    | ⟨⟨0, _⟩, j⟩ => ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩ | ⟨⟨1, _⟩, _⟩ => Fin.last n
    | ⟨⟨k + 2, hk⟩, _⟩ => absurd hk (by omega)
  left_inv idx := by
    dsimp only; split_ifs with h
    · exact Fin.ext rfl
    · exact Fin.ext (by have := idx.isLt; dsimp [Fin.last]; omega)
  right_inv := fun
    | ⟨⟨0, _⟩, j⟩ => by dsimp only; split_ifs with h <;> [rfl; exact (h j.isLt).elim]
    | ⟨⟨k + 2, hk⟩, _⟩ => absurd hk (by omega)
    | ⟨⟨1, _⟩, ⟨j, hj⟩⟩ => by
      dsimp only [Fin.last]; simp only [lt_irrefl, ↓reduceDIte]
      obtain rfl : j = 0 := by change j < 1 at hj; omega
      rfl
/-- Continuous linear projection `(z_1, …, z_n, z_{n+1}) ↦ (z_1, …, z_n)` onto `ℝ^n`. -/
def dcInitProj : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  homotopyInitProj (Nat.le_add_left 1 n)
/-- Pointwise evaluation of `dcInitProj`. -/
theorem dcInitProj_def (z : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n) :
    (dcInitProj z).ofLp j = z.ofLp (Fin.castSucc j) := by
  unfold dcInitProj; exact homotopyInitProj_def (Nat.le_add_left 1 n) z j
/-- Difference-of-convex outer function `h(z_1, z_2) = f(z_1) - z_2` on `ℝ^{n+1}`. -/
def dcOuter (f : EuclideanSpace ℝ (Fin n) → EReal) (z : EuclideanSpace ℝ (Fin (n + 1))) : EReal :=
  f (dcInitProj z) + ((-z.ofLp (Fin.last n) : ℝ) : EReal)
/-- Definitional unfolding of `dcOuter`. -/
theorem dcOuter_def (f : EuclideanSpace ℝ (Fin n) → EReal) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    dcOuter f z = f (dcInitProj z) + ((-z.ofLp (Fin.last n) : ℝ) : EReal) := by unfold dcOuter; rfl
/-- Difference-of-convex inner mapping `F(x) = (x, g(x)) ∈ ℝ^{n+1}`. -/
def dcInnerMap (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
  homotopyInnerMap (Nat.le_add_left 1 n) id g
/-- Definitional unfolding of `dcInnerMap`. -/
theorem dcInnerMap_def (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    dcInnerMap g x = WithLp.toLp 2 fun i : Fin (n + 1) ↦
      if hi : i.1 < n then x.ofLp ⟨i.1, hi⟩ else g x := by
  unfold dcInnerMap; exact homotopyInnerMap_def (Nat.le_add_left 1 n) id g x
@[simp, grind =] theorem dcInitProj_dcInnerMap (g : EuclideanSpace ℝ (Fin n) → ℝ) (x) :
    dcInitProj (dcInnerMap g x) = x := by
  unfold dcInitProj dcInnerMap; exact homotopyInitProj_homotopyInnerMap (Nat.le_add_left 1 n) id g x
@[simp, grind =] theorem dcInnerMap_last (g : EuclideanSpace ℝ (Fin n) → ℝ) (x) :
    (dcInnerMap g x).ofLp (Fin.last n) = g x := by simp [dcInnerMap_def]
private lemma inGamma0_neg_coord {k : ℕ} (idx : Fin k) :
    InGamma0 (fun z : EuclideanSpace ℝ (Fin k) ↦ ((-z.ofLp idx : ℝ) : EReal)) :=
  inGamma0_coe_of_convexOn ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩
/-- When `f ∈ InGamma0`, `dcOuter f` belongs to `InGamma0`. -/
theorem inGamma0_dcOuter {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : InGamma0 f) :
    InGamma0 (dcOuter f) := by
  rw [funext (dcOuter_def f)]; obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
  have h1 : InGamma0 (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ f (dcInitProj z)) := by
    unfold dcInitProj; exact inGamma0_homotopyTargetOuter (Nat.le_add_left 1 n) hf
  exact h1.add_of_exists_ne_top (inGamma0_neg_coord (Fin.last n))
    ⟨dcInnerMap 0 x₀, by rwa [dcInitProj_dcInnerMap], EReal.coe_ne_top _⟩
/-- For real-valued convex `g`, `dcInnerMap g` is locally Lipschitz. -/
theorem locallyLipschitz_dcInnerMap_of_convexOn {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ConvexOn ℝ Set.univ g) : LocallyLipschitz (dcInnerMap g) := by
  unfold dcInnerMap; exact locallyLipschitz_homotopyInnerMap (Nat.le_add_left 1 n)
    LipschitzWith.id.locallyLipschitz
    (locallyLipschitzOn_univ.1 (hg.locallyLipschitzOn isOpen_univ))
/-- For `C¹` smooth `g`, `dcInnerMap g` is locally Lipschitz. -/
theorem locallyLipschitz_dcInnerMap_of_contDiff {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 1 g) : LocallyLipschitz (dcInnerMap g) := by
  unfold dcInnerMap; exact locallyLipschitz_homotopyInnerMap (Nat.le_add_left 1 n)
    LipschitzWith.id.locallyLipschitz
    (locallyLipschitzOn_univ.1 (hg.contDiffOn.locallyLipschitzOn convex_univ))
/-- Weak consistency (`IsWeaklyConsistentApprox`) of smooth difference-of-convex composite
approximations `min_{x ∈ X} f(x) - g^ν(x)` toward `min_{x ∈ X} f(x) - g(x)`. -/
theorem dc_isWeaklyConsistentApprox {X : Set (EuclideanSpace ℝ (Fin n))} {f} {gSeq} {g}
    (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hf : InGamma0 f) (hg : ConvexOn ℝ Set.univ g)
    (hgSeq_cd : ∀ ν, ContDiff ℝ 1 (gSeq ν)) (hdc : IsDCSmoothApprox X gSeq g) :
    IsWeaklyConsistentApprox (fun ν ↦ compositeObj X (dcOuter f) (dcInnerMap (gSeq ν)))
      (fun ν ↦ compositeOptMap X (dcOuter f) (dcInnerMap (gSeq ν)))
      (compositeObj X (dcOuter f) (dcInnerMap g))
      (compositeOptMap X (dcOuter f) (dcInnerMap g)) := by
  have hdc0 := inGamma0_dcOuter hf; have hp : IsCompositeProblem X (dcOuter f) (dcInnerMap g) :=
    ⟨hX_ne, hX_cl, hdc0, locallyLipschitz_dcInnerMap_of_convexOn hg⟩
  have hpSeq : ∀ ν, IsCompositeProblem X (dcOuter f) (dcInnerMap (gSeq ν)) := fun ν ↦
    ⟨hX_ne, hX_cl, hdc0, locallyLipschitz_dcInnerMap_of_contDiff (hgSeq_cd ν)⟩
  let hBlk : (k : Fin 2) → EuclideanSpace ℝ (Fin (dcBlockSize n k)) → EReal
    | ⟨0, _⟩ => f | ⟨k + 2, hk⟩ => absurd hk (by omega)
    | ⟨1, _⟩ => fun z₂ ↦ ((-z₂.ofLp ⟨0, zero_lt_one⟩ : ℝ) : EReal)
  let FBlkOf (ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
      (k : Fin 2) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (dcBlockSize n k))
    | ⟨0, _⟩ => id | ⟨k + 2, hk⟩ => absurd hk (by omega)
    | ⟨1, _⟩ => fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ ψ x
  have hhBlk : ∀ k : Fin 2, InGamma0 (hBlk k)
    | ⟨0, _⟩ => hf | ⟨k + 2, hk⟩ => absurd hk (by omega)
    | ⟨1, _⟩ => inGamma0_neg_coord (⟨0, zero_lt_one⟩ : Fin 1)
  have hproj0 (z) : coordBlockProj (dcIdxEquiv n) ⟨0, zero_lt_two⟩ z = dcInitProj z := by
    ext j; rw [coordBlockProj_ofLp, dcInitProj_def]; rfl
  have hFBlk (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (k : Fin 2) (x) :
      coordBlockProj (dcIdxEquiv n) k (dcInnerMap ψ x) = FBlkOf ψ k x := by
    rcases k with ⟨_ | _ | k, hk⟩
    · rw [hproj0]; exact dcInitProj_dcInnerMap ψ x
    · ext ⟨j, hj⟩; obtain rfl : j = 0 := by change j < 1 at hj; omega
      rw [coordBlockProj_ofLp]; exact dcInnerMap_last ψ x
    · exact absurd hk (by omega)
  have hdecomp (z) : dcOuter f z = ∑ k : Fin 2, hBlk k (coordBlockProj (dcIdxEquiv n) k z) := by
    rw [Fin.sum_univ_two]; change dcOuter f z = f (coordBlockProj (dcIdxEquiv n) ⟨0, zero_lt_two⟩ z)
      + ((-(coordBlockProj (dcIdxEquiv n) ⟨1, one_lt_two⟩ z).ofLp ⟨0, zero_lt_one⟩ : ℝ) : EReal)
    rw [dcOuter_def, hproj0, coordBlockProj_ofLp]; rfl
  refine isWeaklyConsistentApprox_of_eq_set (XSeq := fun _ ↦ X) hpSeq hp
    hdc0.lowerSemicontinuous.tendstoGamma_const (fun _ ↦ rfl) (fun i ↦ ?_)
    (.separable (dcIdxEquiv n) (FBlockSeq := fun k ν ↦ FBlkOf (gSeq ν) k) (FBlock := FBlkOf g)
      (hBlockSeq := fun k _ ↦ hBlk k) (hBlock := hBlk) (fun k _ ↦ hhBlk k) hhBlk
      (fun k ↦ (hhBlk k).lowerSemicontinuous.tendstoGamma_const) (fun ν k x ↦ hFBlk (gSeq ν) k x)
      (hFBlk g) (fun _ z ↦ hdecomp z) hdecomp (fun _ ↦ Subset.rfl) fun k ↦ ?_)
  · by_cases hi : i.1 < n
    · exact isCoordSubdiffStable_of_eq (fun x _ ↦ hp.isLocallyLipschitzAt_coord i x)
        fun ν ↦ funext fun y ↦ by simp [dcInnerMap_def, hi]
    · obtain rfl : i = Fin.last n := Fin.ext (by have := i.isLt; dsimp [Fin.last]; omega)
      simp only [dcInnerMap_last]
      exact (isCoordSubdiffStable_iff_isDCSmoothApprox hgSeq_cd hg).2 hdc
  · rcases k with ⟨_ | _ | k, hk⟩
    · exact .inr ⟨fun _ _ ↦ tendsto_const_nhds, fun _ _ _ ↦ rfl⟩
    · exact .inl fun _ ↦ EReal.coe_ne_top _
    · exact absurd hk (by omega)
private lemma inner_dc_split (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪u, v⟫_ℝ = ⟪dcInitProj u, dcInitProj v⟫_ℝ + u.ofLp (Fin.last n) * v.ofLp (Fin.last n) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ ?_) (by simp [mul_comm])
  rw [dcInitProj_def, dcInitProj_def]
private lemma ereal_add_coe_le_add_coe_iff {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) (c d : ℝ) :
    a + (c : EReal) ≤ b + (d : EReal) ↔ a + ((c - d : ℝ) : EReal) ≤ b := by
  induction a using EReal.rec with
  | bot => exact (ha rfl).elim
  | coe _ => induction b using EReal.rec with
    | bot => exact (hb rfl).elim
    | coe _ =>
      simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
      exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
    | top => rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; simp [le_top]
  | top => induction b using EReal.rec with
    | bot => exact (hb rfl).elim
    | coe _ =>
      simp only [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), ← EReal.coe_add, top_le_iff,
        EReal.coe_ne_top]
    | top => simp only [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), le_top]
private lemma dcOuter_subgrad_iff {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : InGamma0 f)
    {z z' y : EuclideanSpace ℝ (Fin (n + 1))} :
    dcOuter f z + (⟪y, z' - z⟫_ℝ : EReal) ≤ dcOuter f z' ↔
      f (dcInitProj z) + ((⟪dcInitProj y, dcInitProj z' - dcInitProj z⟫_ℝ +
        (y.ofLp (Fin.last n) + 1) * (z' - z).ofLp (Fin.last n) : ℝ) : EReal) ≤
      f (dcInitProj z') := by
  rw [dcOuter_def, dcOuter_def, inner_dc_split, map_sub, add_assoc, ← EReal.coe_add,
    ereal_add_coe_le_add_coe_iff (hf.ne_bot _) (hf.ne_bot _)]
  exact Iff.of_eq (by congr 3; simp only [PiLp.sub_apply]; ring)
private lemma mem_innerLimitingSubdiff_dcOuter_iff {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : InGamma0 f) {z y : EuclideanSpace ℝ (Fin (n + 1))} :
    y ∈ innerLimitingSubdiff (dcOuter f) z ↔
      y.ofLp (Fin.last n) = -1 ∧ dcInitProj y ∈ innerLimitingSubdiff f (dcInitProj z) := by
  rw [mem_innerLimitingSubdiff_iff_of_inGamma0 (inGamma0_dcOuter hf),
    mem_innerLimitingSubdiff_iff_of_inGamma0 hf]
  refine ⟨fun ⟨htop, hle⟩ ↦ ?_, fun ⟨hy₂, htop₁, hle₁⟩ ↦ ?_⟩
  · have htop₁ : f (dcInitProj z) ≠ ⊤ := fun ht ↦ htop (by
      rw [dcOuter_def, ht, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)])
    have hsc : ∀ t : ℝ, (y.ofLp (Fin.last n) + 1) * t ≤ 0 := fun t ↦ by
      have h := (dcOuter_subgrad_iff hf).1
        (hle (dcInnerMap (fun _ ↦ z.ofLp (Fin.last n) + t) (dcInitProj z)))
      rw [dcInitProj_dcInnerMap, sub_self, inner_zero_right, zero_add,
        show (dcInnerMap (fun _ ↦ z.ofLp (Fin.last n) + t) (dcInitProj z) - z).ofLp
          (Fin.last n) = t by simp,
        ← EReal.coe_toReal htop₁ (hf.ne_bot _), ← EReal.coe_add, EReal.coe_le_coe_iff] at h
      linarith
    refine ⟨by linarith [hsc 1, hsc (-1)], htop₁, fun w ↦ ?_⟩
    have h := (dcOuter_subgrad_iff hf).1 (hle (dcInnerMap (fun _ ↦ z.ofLp (Fin.last n)) w))
    simpa [dcInitProj_dcInnerMap] using h
  · refine ⟨by rw [dcOuter_def]; exact EReal.add_ne_top htop₁ (EReal.coe_ne_top _), fun z' ↦ ?_⟩
    rw [dcOuter_subgrad_iff hf, hy₂, neg_add_cancel, zero_mul, add_zero]; exact hle₁ (dcInitProj z')
private lemma innerLimitingSubdiff_coord_eq_singleton (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    innerLimitingSubdiff (fun x' : EuclideanSpace ℝ (Fin n) ↦ (x'.ofLp j : EReal)) x =
      {EuclideanSpace.single j (1 : ℝ)} := by
  have hc0 : InGamma0 (fun x' : EuclideanSpace ℝ (Fin n) ↦ (x'.ofLp j : EReal)) :=
    inGamma0_coe_of_convexOn ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩
  ext v; rw [mem_innerLimitingSubdiff_iff_of_inGamma0 hc0, mem_singleton_iff]
  refine ⟨fun ⟨_, hle⟩ ↦ ext_inner_right ℝ fun u ↦ ?_, fun hv ↦ ⟨EReal.coe_ne_top _, fun x' ↦ ?_⟩⟩
  · have h1 := hle (x + u); have h2 := hle (x - u)
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff, add_sub_cancel_left, sub_sub_cancel_left,
      PiLp.add_apply, PiLp.sub_apply, inner_neg_right, EuclideanSpace.inner_single_left,
      starRingEnd_apply, star_trivial, one_mul] at h1 h2 ⊢; linarith
  · subst hv; simp only [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial,
      one_mul, PiLp.sub_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
/-- Optimality-mapping reduction for the difference-of-convex composite problem:
`0 ∈ compositeOptMap X (dcOuter f) (dcInnerMap g) (x, y, z)` reduces to `z = (x, g x)`,
`y_{n+1} = -1`, `y_1 ∈ ∂f(x)`, and `0 ∈ {y_1 - v + b | v ∈ ∂g(x), b ∈ N_X(x)}`. -/
theorem zero_mem_compositeOptMap_dc_iff {X : Set (EuclideanSpace ℝ (Fin n))} {f} {g}
    (hX_cl : IsClosed X) (hf : InGamma0 f) (hg : ConvexOn ℝ Set.univ g) {x} {y z} :
    0 ∈ compositeOptMap X (dcOuter f) (dcInnerMap g) (x, y, z) ↔
      z = dcInnerMap g x ∧ y.ofLp (Fin.last n) = -1 ∧ dcInitProj y ∈ innerLimitingSubdiff f x ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ {u | ∃ v ∈ innerLimitingSubdiff (fun w ↦ (g w : EReal)) x,
        ∃ b ∈ innerLimitingNormalCone X x, u = dcInitProj y - v + b} := by
  have hconv_g := convexHull_innerLimitingSubdiff_coe_of_convexOn hg x
  have hcoord_grad (j : Fin n) : convexHull ℝ (innerLimitingSubdiff
      (fun x' : EuclideanSpace ℝ (Fin n) ↦ ((dcInnerMap g x').ofLp (Fin.castSucc j) : EReal)) x) =
      {EuclideanSpace.single j (1 : ℝ)} := by
    rw [show (fun x' ↦ ((dcInnerMap g x').ofLp (Fin.castSucc j) : EReal)) = fun x' ↦
      (x'.ofLp j : EReal) from funext fun _ ↦ by simp [dcInnerMap_def, j.isLt],
      innerLimitingSubdiff_coord_eq_singleton, convexHull_singleton]
  have hsum_single : ∑ j : Fin n, y.ofLp (Fin.castSucc j) • EuclideanSpace.single j (1 : ℝ) =
      dcInitProj y := by ext k; rw [dcInitProj_def]; simp [Pi.single_apply]
  rw [zero_mem_compositeOptMap_iff, innerLimitingSubdiff_charIndicator_eq_of_isClosed hX_cl x]
  refine ⟨fun ⟨hz, hy, a, b, ha, hb, hsum⟩ ↦ ?_, fun ⟨hz, hy₂, hy₁, v, hv, b, hb, h0⟩ ↦ ?_⟩
  · subst hz; rw [mem_innerLimitingSubdiff_dcOuter_iff hf, dcInitProj_dcInnerMap] at hy
    obtain ⟨hy₂, hy₁⟩ := hy
    have haj (j : Fin n) : a (Fin.castSucc j) = EuclideanSpace.single j (1 : ℝ) := by
      have hm := ha (Fin.castSucc j); rwa [hcoord_grad j, mem_singleton_iff] at hm
    have haL : a (Fin.last n) ∈ innerLimitingSubdiff (fun w ↦ (g w : EReal)) x := by
      simpa only [dcInnerMap_last, hconv_g] using ha (Fin.last n)
    rw [Fin.sum_univ_castSucc] at hsum; simp_rw [haj] at hsum
    rw [hsum_single, hy₂, neg_one_smul, ← sub_eq_add_neg] at hsum
    exact ⟨rfl, hy₂, hy₁, a (Fin.last n), haL, b, hb, hsum.symm⟩
  · subst hz; refine ⟨rfl, (mem_innerLimitingSubdiff_dcOuter_iff hf).2
      ⟨hy₂, by rwa [dcInitProj_dcInnerMap]⟩,
      fun i ↦ if hi : i.1 < n then EuclideanSpace.single ⟨i.1, hi⟩ (1 : ℝ) else v, b,
      fun i ↦ ?_, hb, ?_⟩
    · by_cases hi : i.1 < n
      · rw [show i = Fin.castSucc ⟨i.1, hi⟩ from Fin.ext rfl, hcoord_grad]; simp [hi]
      · rw [show i = Fin.last n from Fin.ext (by have := i.isLt; dsimp [Fin.last]; omega)]
        simp [dcInnerMap_last, hconv_g, hv]
    · have hf1 : (∑ j : Fin n, y.ofLp (Fin.castSucc j) • (if hi : (Fin.castSucc j).1 < n then
          EuclideanSpace.single ⟨(Fin.castSucc j).1, hi⟩ (1 : ℝ) else v)) = dcInitProj y :=
        (Finset.sum_congr rfl fun _ _ ↦ by simp).trans hsum_single
      rw [Fin.sum_univ_castSucc, hf1]; simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
      rw [hy₂, neg_one_smul, ← sub_eq_add_neg]; exact h0.symm
/-- Composite stationarity reduction `IsCompositeStationary X (dcOuter f) (dcInnerMap g) x ↔
0 ∈ ∂f(x) - ∂g(x) + N_X(x)`. -/
theorem isCompositeStationary_dc_iff {X : Set (EuclideanSpace ℝ (Fin n))} {f} {g}
    (hX_cl : IsClosed X) (hf : InGamma0 f) (hg : ConvexOn ℝ Set.univ g) {x} :
    IsCompositeStationary X (dcOuter f) (dcInnerMap g) x ↔
      ∃ u ∈ innerLimitingSubdiff f x, ∃ v ∈ innerLimitingSubdiff (fun w ↦ (g w : EReal)) x,
        ∃ b ∈ innerLimitingNormalCone X x, (0 : EuclideanSpace ℝ (Fin n)) = u - v + b := by
  rw [isCompositeStationary_iff]; refine ⟨fun ⟨y, z, h0⟩ ↦ ?_, fun ⟨u, hu, v, hv, b, hb, h0⟩ ↦ ?_⟩
  · obtain ⟨-, -, hy₁, v, hv, b, hb, heq⟩ := (zero_mem_compositeOptMap_dc_iff hX_cl hf hg).1 h0
    exact ⟨dcInitProj y, hy₁, v, hv, b, hb, heq⟩
  · refine ⟨dcInnerMap (fun _ ↦ -1) u, dcInnerMap g x,
      (zero_mem_compositeOptMap_dc_iff hX_cl hf hg).2
        ⟨rfl, dcInnerMap_last _ u, ?_, v, hv, b, hb, ?_⟩⟩ <;> rwa [dcInitProj_dcInnerMap]
end DifferenceOfConvex
end Papers.arxiv_2201_05250
