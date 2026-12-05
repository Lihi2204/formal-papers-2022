module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyeong Min Kim, "Regions exhibiting
   stationary values of average cross section", arXiv:2211.09704 (v1),
   https://arxiv.org/abs/2211.09704. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2211_09704.Defs
import PaperLib.MeasureTheory.Integral.BathtubPrinciple
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Axial Symmetry, Slice Symmetrization, and Hyper-Cylindrical Coordinates

Formalization of Sections 6.1--6.2 and Eqs. (7.36)--(7.37) of `arXiv:2211.09704v1` (*Regions
exhibiting stationary values of average cross section* by Kyeong Min Kim):

* **Section 6.1**: `axisStabilizerSubgroup`, colinearity of `regionMoment` and `Convex.centroid`
  with the symmetry axis, transverse-slice Schwarz symmetrization (`sliceSymRadiusSq`,
  `sliceSymmetrize`) preserving volume and axial moment while increasing `radialKernelThickness`,
  and reduction of `IsStationaryBoundaryPoint` to `polarStationaryEq` (Eqs. 6.1--6.4).
* **Section 6.2 & Eqs. (7.36)--(7.37)**: equivalence of `polarStationaryEq` and `cylRadiusSq`
  (Eqs. 6.6--6.8), compactness, and slice-integral formulas `volume_real_cylindricalRegion` and
  `axialMoment_cylindricalRegion`.

## Main declarations

* `Papers.«arxiv-2211.09704».axisStabilizerSubgroup`,
  `Papers.«arxiv-2211.09704».regionMoment_eq_axialMoment_smul_of_isGroupInvariantSet`,
  `Papers.«arxiv-2211.09704».centroid_eq_axialMoment_smul_of_isGroupInvariantSet`.
* `Papers.«arxiv-2211.09704».cylindricalSplitIsometry`,
  `Papers.«arxiv-2211.09704».transverseSlice`,
  `Papers.«arxiv-2211.09704».sliceSymRadiusSq`,
  `Papers.«arxiv-2211.09704».sliceSymmetrize`,
  `Papers.«arxiv-2211.09704».volume_real_sliceSymmetrize`,
  `Papers.«arxiv-2211.09704».axialMoment_sliceSymmetrize`,
  `Papers.«arxiv-2211.09704».centroid_sliceSymmetrize_eq_self`,
  `Papers.«arxiv-2211.09704».radialKernelThickness_le_sliceSymmetrize`.
* `Papers.«arxiv-2211.09704».isStationaryBoundaryPoint_smul_iff_polarStationaryEq`,
  `Papers.«arxiv-2211.09704».polarStationaryEq_iff_cylindrical_factor`,
  `Papers.«arxiv-2211.09704».cylindrical_eq_iff_cylRadiusSq`,
  `Papers.«arxiv-2211.09704».isCompact_cylindricalRegion`,
  `Papers.«arxiv-2211.09704».volume_real_cylindricalRegion`,
  `Papers.«arxiv-2211.09704».axialMoment_cylindricalRegion`,
  `Papers.«arxiv-2211.09704».volume_real_cylindricalRegion_pos`.

## Source correspondence

* `Regionsexhibitingstationaryvaluesofaveragecrosssection.tex`, Sections 6.1--6.2 (Eqs. 6.1--6.8)
  and Section 7.6 (Eqs. 7.36--7.37) (`arXiv:2211.09704v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_09704

open MeasureTheory Metric Set Filter
open scoped ENNReal RealInnerProductSpace Topology

/-! ### Section 6.1: Axial symmetry, centroid colinearity, and slice Schwarz symmetrization -/

/-- Orthogonal stabilizer subgroup $\{g \in O(n) : g(e) = e\}$ fixing an axis vector $e$. -/
def axisStabilizerSubgroup {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) :
    Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) where
  carrier := {g | g e = e}
  mul_mem' {g h} hg hh := by change g (h e) = e; rw [hh, hg]
  one_mem' := rfl
  inv_mem' {g} hg := by change g.symm e = e; simpa using congrArg g.symm hg.symm

@[simp]
theorem mem_axisStabilizerSubgroup_iff {n : ℕ} {e : EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)} :
    g ∈ axisStabilizerSubgroup e ↔ g e = e := Iff.rfl

private lemma axialCoord_eq_inner_single_last {d : ℕ} (x : EuclideanSpace ℝ (Fin (d + 1))) :
    axialCoord x = ⟪EuclideanSpace.single (Fin.last d) (1 : ℝ), x⟫ := by
  rw [axialCoord_apply, EuclideanSpace.inner_single_left]; simp

/-- Every `cylindricalRegion` is invariant under the orthogonal stabilizer of $e_{d+1}$. -/
theorem isGroupInvariantSet_cylindricalRegion (d : ℕ) (zMin zMax : ℝ) (radSq : ℝ → ℝ) :
    Convex.IsGroupInvariantSet
      (axisStabilizerSubgroup (EuclideanSpace.single (Fin.last d) 1))
      (cylindricalRegion d zMin zMax radSq) := by
  rw [Convex.isGroupInvariantSet_iff_mem_iff]
  intro g hg x; rw [mem_axisStabilizerSubgroup_iff] at hg
  have hax : axialCoord (g x) = axialCoord x := by
    rw [axialCoord_eq_inner_single_last, axialCoord_eq_inner_single_last,
      ← g.inner_map_map (EuclideanSpace.single (Fin.last d) 1) x, hg]
  have htr : transverseRadiusSq (g x) = transverseRadiusSq x := by
    have h1 := transverseRadiusSq_add_axialCoord_sq (g x)
    have h2 := transverseRadiusSq_add_axialCoord_sq x
    rw [g.norm_map, hax] at h1; linarith
  rw [mem_cylindricalRegion_iff, mem_cylindricalRegion_iff, hax, htr]

/-- For any `axisStabilizerSubgroup e`-invariant set $\Omega$ ($\|e\| = 1$), $M(\Omega) = M_e e$. -/
theorem regionMoment_eq_axialMoment_smul_of_isGroupInvariantSet {n : ℕ}
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Convex.IsGroupInvariantSet (axisStabilizerSubgroup e) Ω) :
    regionMoment Ω = axialMoment e Ω • e := by
  let r : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := Submodule.reflection (ℝ ∙ e)
  have hr_mem : r ∈ axisStabilizerSubgroup e :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self e)
  have hr_fix : r (regionMoment Ω) = regionMoment Ω := by
    rw [regionMoment_def, ← Convex.setIntegral_image_linearIsometryEquiv r Ω, hΩ.image_eq hr_mem]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((Submodule.reflection_eq_self_iff _).mp hr_fix)
  have hc_eq : c = axialMoment e Ω := by
    rw [axialMoment_apply, ← hc, inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
  rw [← hc, hc_eq]

/-- Any $w \perp e$ is orthogonal to `regionMoment Ω` when $\Omega$ is `axisStabilizerSubgroup e`
invariant ($\|e\| = 1$). -/
theorem inner_regionMoment_eq_zero_of_orthogonal {n : ℕ} {e w : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) (hw : ⟪w, e⟫ = 0) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Convex.IsGroupInvariantSet (axisStabilizerSubgroup e) Ω) :
    ⟪w, regionMoment Ω⟫ = 0 := by
  rw [regionMoment_eq_axialMoment_smul_of_isGroupInvariantSet he hΩ, inner_smul_right, hw, mul_zero]

/-- For any `axisStabilizerSubgroup e`-invariant set $\Omega$ ($\|e\| = 1$), `Convex.centroid Ω`
is colinear with $e$. -/
theorem centroid_eq_axialMoment_smul_of_isGroupInvariantSet {n : ℕ}
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Convex.IsGroupInvariantSet (axisStabilizerSubgroup e) Ω) :
    Convex.centroid Ω = (volume.real Ω)⁻¹ • (axialMoment e Ω • e) := by
  rw [centroid_eq_inv_volume_smul_regionMoment,
    regionMoment_eq_axialMoment_smul_of_isGroupInvariantSet he hΩ]

/-- Canonical linear isometric split $(\mathbb{R}^d \times \mathbb{R})_{\ell^2} \simeq_{\ell i}
\mathbb{R}^{d+1}$. -/
def cylindricalSplitIsometry (d : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun p := WithLp.toLp 2 (Fin.snoc (WithLp.ofLp (WithLp.ofLp p).1) (WithLp.ofLp p).2)
  invFun x := WithLp.toLp 2 (WithLp.toLp 2 (fun j : Fin d ↦ x (Fin.castSucc j)), x (Fin.last d))
  left_inv p := by
    apply WithLp.ofLp_injective; ext1
    · ext j; simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  right_inv x := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
  map_add' p₁ p₂ := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
  map_smul' c p := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_castSucc, WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq]
    simp [Fin.snoc_castSucc, Fin.snoc_last]

private def cylindricalSplitMeasurableEquiv (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (d + 1)) :=
  (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)).trans
    (cylindricalSplitIsometry d).toHomeomorph.toMeasurableEquiv

private lemma axialCoord_cylindricalSplit (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    axialCoord (cylindricalSplitIsometry d (WithLp.toLp 2 (y, z))) = z := by
  rw [axialCoord_apply]; simp [cylindricalSplitIsometry]

private lemma transverseRadiusSq_cylindricalSplit (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    transverseRadiusSq (cylindricalSplitIsometry d (WithLp.toLp 2 (y, z))) = ‖y‖ ^ 2 := by
  rw [transverseRadiusSq_apply, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [cylindricalSplitIsometry, Fin.snoc_castSucc]

private lemma norm_sq_cylindricalSplit (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    ‖cylindricalSplitIsometry d (WithLp.toLp 2 (y, z))‖ ^ 2 = ‖y‖ ^ 2 + z ^ 2 := by
  rw [← transverseRadiusSq_add_axialCoord_sq, transverseRadiusSq_cylindricalSplit,
    axialCoord_cylindricalSplit]

private lemma measurePreserving_cylindricalSplit (d : ℕ) :
    MeasurePreserving (cylindricalSplitMeasurableEquiv d) (volume.prod volume) volume :=
  (cylindricalSplitIsometry d).measurePreserving.comp
    (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin d)) ℝ)

/-- Transverse cross-sectional slice $\{y \in \mathbb{R}^d : (y, z) \in \Omega\}$ at height $z$. -/
def transverseSlice (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) (z : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {y | cylindricalSplitIsometry d (WithLp.toLp 2 (y, z)) ∈ Ω}

/-- Squared radius profile $R_\Omega^2(z) = (\mathrm{vol}_d(\Omega_z) / V_d)^{2/d}$ of the
transverse-slice Schwarz symmetrization. -/
def sliceSymRadiusSq (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) (z : ℝ) : ℝ :=
  (volume.real (transverseSlice d Ω z) / EuclideanSpace.unitBallVolume d) ^ ((2 : ℝ) / (d : ℝ))

theorem sliceSymRadiusSq_def (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) (z : ℝ) :
    sliceSymRadiusSq d Ω z =
      (volume.real (transverseSlice d Ω z) / EuclideanSpace.unitBallVolume d) ^
        ((2 : ℝ) / (d : ℝ)) := by rfl

/-- Transverse-slice Schwarz symmetrization of $\Omega \subseteq \mathbb{R}^{d+1}$ over
$[-B, B]$. -/
def sliceSymmetrize (d : ℕ) (B : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  cylindricalRegion d (-B) B (sliceSymRadiusSq d Ω)

theorem sliceSymmetrize_def (d : ℕ) (B : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) :
    sliceSymmetrize d B Ω = cylindricalRegion d (-B) B (sliceSymRadiusSq d Ω) := by rfl

/-- `sliceSymmetrize` is invariant under `axisStabilizerSubgroup` of $e_{d+1}$. -/
theorem isGroupInvariantSet_sliceSymmetrize (d : ℕ) (B : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) :
    Convex.IsGroupInvariantSet
      (axisStabilizerSubgroup (EuclideanSpace.single (Fin.last d) 1))
      (sliceSymmetrize d B Ω) :=
  isGroupInvariantSet_cylindricalRegion d (-B) B (sliceSymRadiusSq d Ω)

private lemma continuous_axialCoord (d : ℕ) : Continuous (axialCoord (d := d)) :=
  (funext axialCoord_apply) ▸ (EuclideanSpace.proj (Fin.last d)).continuous

private lemma continuous_transverseRadiusSq (d : ℕ) : Continuous (transverseRadiusSq (d := d)) :=
  (funext fun x ↦ eq_sub_of_add_eq (transverseRadiusSq_add_axialCoord_sq x)) ▸
    (continuous_norm.pow 2).sub ((continuous_axialCoord d).pow 2)

private lemma measurableSet_transverseSlice {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hΩ : MeasurableSet Ω) (z : ℝ) : MeasurableSet (transverseSlice d Ω z) :=
  (hΩ.preimage (cylindricalSplitMeasurableEquiv d).measurable).preimage
    (measurable_id.prodMk measurable_const)

private lemma measurableSet_sliceSymmetrize (d : ℕ) (B : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hΩ : MeasurableSet Ω) :
    MeasurableSet (sliceSymmetrize d B Ω) := by
  have hax := (continuous_axialCoord d).measurable
  have htr := (continuous_transverseRadiusSq d).measurable
  have hvol : Measurable (fun z : ℝ ↦ volume (transverseSlice d Ω z)) :=
    measurable_measure_prodMk_right (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (hΩ.preimage (cylindricalSplitMeasurableEquiv d).measurable)
  have hrad : Measurable (sliceSymRadiusSq d Ω) := (hvol.ennreal_toReal.div_const _).pow_const _
  have heq : sliceSymmetrize d B Ω = {x | -B ≤ axialCoord x} ∩
      ({x | axialCoord x ≤ B} ∩ {x | transverseRadiusSq x ≤ sliceSymRadiusSq d Ω (axialCoord x)}) :=
    Set.ext fun x ↦ by simp only [sliceSymmetrize_def, mem_cylindricalRegion_iff, mem_inter_iff,
      mem_ofPred_eq]
  exact heq ▸ (measurableSet_Ici.preimage hax).inter
    ((measurableSet_Iic.preimage hax).inter (measurableSet_le htr (hrad.comp hax)))

private lemma transverseSlice_cylindricalRegion {d : ℕ} {zMin zMax : ℝ} {radSq : ℝ → ℝ}
    {z : ℝ} (hz : z ∈ Icc zMin zMax) (hnonneg : 0 ≤ radSq z) :
    transverseSlice d (cylindricalRegion d zMin zMax radSq) z =
      closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt (radSq z)) := by
  ext y; simp only [transverseSlice, mem_ofPred_eq, mem_cylindricalRegion_iff,
    axialCoord_cylindricalSplit, transverseRadiusSq_cylindricalSplit, mem_closedBall_zero_iff]
  exact ⟨fun h ↦ Real.le_sqrt_of_sq_le h.2.2, fun hy ↦ ⟨hz.1, hz.2,
    (sq_le_sq' (by linarith [norm_nonneg y, Real.sqrt_nonneg (radSq z)]) hy).trans_eq
      (Real.sq_sqrt hnonneg)⟩⟩

private lemma transverseSlice_cylindricalRegion_of_notMem {d : ℕ} {zMin zMax : ℝ} {radSq : ℝ → ℝ}
    {z : ℝ} (hz : z ∉ Icc zMin zMax) :
    transverseSlice d (cylindricalRegion d zMin zMax radSq) z = ∅ := by
  ext y; simp only [transverseSlice, mem_ofPred_eq, mem_cylindricalRegion_iff,
    axialCoord_cylindricalSplit, mem_empty_iff_false, iff_false]
  exact fun h ↦ hz ⟨h.1, h.2.1⟩

private lemma isBounded_cylindricalRegion_of_bdd (d : ℕ) (zMin zMax : ℝ) {radSq : ℝ → ℝ} {M : ℝ}
    (hM : ∀ z ∈ Icc zMin zMax, radSq z ≤ M) :
    Bornology.IsBounded (cylindricalRegion d zMin zMax radSq) := by
  refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin (d + 1))))
    (r := Real.sqrt (max 0 M + max (zMin ^ 2) (zMax ^ 2)))).subset fun x hx ↦ ?_
  rw [mem_cylindricalRegion_iff] at hx; rw [mem_closedBall_zero_iff]
  have hrad : radSq (axialCoord x) ≤ max 0 M := (hM _ ⟨hx.1, hx.2.1⟩).trans (le_max_right 0 M)
  have hz_sq : axialCoord x ^ 2 ≤ max (zMin ^ 2) (zMax ^ 2) := by
    rcases le_total 0 (axialCoord x) with h0 | h0
    · exact (sq_le_sq' (by linarith) hx.2.1).trans (le_max_right _ _)
    · exact (show axialCoord x ^ 2 ≤ zMin ^ 2 by nlinarith [hx.1]).trans (le_max_left _ _)
  refine Real.le_sqrt_of_sq_le ?_; rw [← transverseRadiusSq_add_axialCoord_sq]; linarith [hx.2.2]

private lemma subset_closedBall_transverseSlice {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    {C : ℝ} (hC_pos : 0 < C) (hC : ∀ x ∈ Ω, ‖x‖ ≤ C) (z : ℝ) :
    transverseSlice d Ω z ⊆ closedBall 0 C := fun y hy ↦ by
  rw [mem_closedBall_zero_iff]
  have h1 := norm_sq_cylindricalSplit d y z
  have h2 := sq_le_sq'
    (by linarith [norm_nonneg (cylindricalSplitIsometry d (WithLp.toLp 2 (y, z)))]) (hC _ hy)
  exact (abs_le_of_sq_le_sq' (by linarith [sq_nonneg z]) hC_pos.le).2

private lemma isBounded_transverseSlice {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hΩ : Bornology.IsBounded Ω) (z : ℝ) : Bornology.IsBounded (transverseSlice d Ω z) := by
  obtain ⟨C, hC_pos, hC⟩ := hΩ.exists_pos_norm_le
  exact isBounded_closedBall.subset (subset_closedBall_transverseSlice hC_pos hC z)

private lemma isBounded_sliceSymmetrize {d : ℕ} (B : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hΩ_bdd : Bornology.IsBounded Ω) :
    Bornology.IsBounded (sliceSymmetrize d B Ω) := by
  obtain ⟨C, hC_pos, hC⟩ := hΩ_bdd.exists_pos_norm_le
  refine isBounded_cylindricalRegion_of_bdd d (-B) B (M := max 1 (C ^ 2)) fun z _ ↦ ?_
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [sliceSymRadiusSq_def]; simp
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    have hVd_pos := EuclideanSpace.unitBallVolume_pos d
    have hdiv_le : volume.real (transverseSlice d Ω z) / EuclideanSpace.unitBallVolume d ≤ C ^ d :=
      (div_le_iff₀' hVd_pos).mpr <|
        (measureReal_mono (subset_closedBall_transverseSlice hC_pos hC z)
          (isCompact_closedBall 0 C).measure_lt_top.ne).trans_eq
          (measureReal_def _ _ ▸ EuclideanSpace.volume_closedBall_toReal_eq d hC_pos.le)
    refine (Real.rpow_le_rpow (div_nonneg measureReal_nonneg hVd_pos.le) hdiv_le
      (by positivity)).trans ?_
    rw [← Real.rpow_natCast C d, ← Real.rpow_mul hC_pos.le,
      show (d : ℝ) * ((2 : ℝ) / (d : ℝ)) = 2 by field_simp [hd_pos.ne'], Real.rpow_two]
    exact le_max_right 1 (C ^ 2)

private lemma volume_transverseSlice_sliceSymmetrize {d : ℕ} (hd : 1 ≤ d) {B : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hB : ∀ x ∈ Ω, |axialCoord x| ≤ B) (z : ℝ) :
    volume (transverseSlice d (sliceSymmetrize d B Ω) z) = volume (transverseSlice d Ω z) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hVd_pos := EuclideanSpace.unitBallVolume_pos d
  have hfin : volume (transverseSlice d Ω z) ≠ ⊤ :=
    (isBounded_transverseSlice hΩ_bdd z).measure_lt_top.ne
  by_cases hz : z ∈ Icc (-B) B
  · have hnn : 0 ≤ sliceSymRadiusSq d Ω z :=
      Real.rpow_nonneg (div_nonneg measureReal_nonneg hVd_pos.le) _
    rw [sliceSymmetrize_def, transverseSlice_cylindricalRegion hz hnn,
      EuclideanSpace.volume_closedBall_eq_ofReal d (Real.sqrt_nonneg _)]
    set q := volume.real (transverseSlice d Ω z) / EuclideanSpace.unitBallVolume d
    have hq : 0 ≤ q := div_nonneg measureReal_nonneg hVd_pos.le
    have hsqrt_pow : Real.sqrt (sliceSymRadiusSq d Ω z) ^ d = q := by
      rw [sliceSymRadiusSq_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq,
        ← Real.rpow_mul hq,
        show (2 : ℝ) / (d : ℝ) * (1 / 2) * (d : ℝ) = 1 by field_simp [hd_pos.ne'], Real.rpow_one]
    rw [hsqrt_pow, mul_div_cancel₀ _ hVd_pos.ne', measureReal_def, ENNReal.ofReal_toReal hfin]
  · rw [sliceSymmetrize_def, transverseSlice_cylindricalRegion_of_notMem hz, measure_empty]
    have hemp : transverseSlice d Ω z = ∅ := Set.ext fun y ↦ by
      simp only [transverseSlice, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun hy ↦ hz (abs_le.mp (axialCoord_cylindricalSplit d y z ▸ hB _ hy))
    rw [hemp, measure_empty]

private lemma setIntegral_cylindricalSplit {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS_meas : MeasurableSet S) {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hg : IntegrableOn g S volume) :
    Integrable (fun z : ℝ ↦ ∫ y in transverseSlice d S z,
        g (cylindricalSplitIsometry d (WithLp.toLp 2 (y, z)))) volume ∧
      ∫ x in S, g x = ∫ z : ℝ, ∫ y in transverseSlice d S z,
        g (cylindricalSplitIsometry d (WithLp.toLp 2 (y, z))) := by
  have hmp := measurePreserving_cylindricalSplit d
  have hemb := (cylindricalSplitMeasurableEquiv d).measurableEmbedding
  have hint_prod : Integrable (fun p ↦ S.indicator g (cylindricalSplitMeasurableEquiv d p))
      (volume.prod volume) := (hmp.integrable_comp_emb hemb).mpr (hg.integrable_indicator hS_meas)
  have hinner : ∀ z : ℝ, (∫ y : EuclideanSpace ℝ (Fin d),
      S.indicator g (cylindricalSplitMeasurableEquiv d (y, z))) =
      ∫ y in transverseSlice d S z, g (cylindricalSplitIsometry d (WithLp.toLp 2 (y, z))) :=
    fun z ↦ by
      rw [← integral_indicator (measurableSet_transverseSlice hS_meas z)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      by_cases hy : y ∈ transverseSlice d S z
      · have hy' : cylindricalSplitIsometry d (WithLp.toLp 2 (y, z)) ∈ S := hy
        change S.indicator g (cylindricalSplitIsometry d (WithLp.toLp 2 (y, z))) = _
        rw [indicator_of_mem hy', indicator_of_mem hy]
      · have hy' : cylindricalSplitIsometry d (WithLp.toLp 2 (y, z)) ∉ S := hy
        change S.indicator g (cylindricalSplitIsometry d (WithLp.toLp 2 (y, z))) = _
        rw [indicator_of_notMem hy', indicator_of_notMem hy]
  refine ⟨(funext hinner) ▸ hint_prod.swap.integral_prod_left, ?_⟩
  rw [← integral_indicator hS_meas, ← hmp.integral_comp hemb (S.indicator g),
    integral_prod_symm _ hint_prod]
  exact integral_congr_ae (ae_of_all _ hinner)

private lemma axialMoment_last_eq_integral_slice {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hS_meas : MeasurableSet S)
    (hS_bdd : Bornology.IsBounded S) :
    axialMoment (EuclideanSpace.single (Fin.last d) 1) S =
      ∫ z : ℝ, z * volume.real (transverseSlice d S z) := by
  have hint_id : IntegrableOn (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ x) S volume :=
    continuous_id.continuousOn.integrableOn_compact hS_bdd.isCompact_closure |>.mono_set
      subset_closure
  have hinter : ⟪EuclideanSpace.single (Fin.last d) (1 : ℝ), ∫ x in S, x⟫ =
      innerSL ℝ (EuclideanSpace.single (Fin.last d) (1 : ℝ)) (∫ x in S, x) := rfl
  rw [axialMoment_apply, regionMoment_def, hinter,
    ← (innerSL ℝ (EuclideanSpace.single (Fin.last d) (1 : ℝ))).integral_comp_comm hint_id]
  change ∫ x in S, ⟪EuclideanSpace.single (Fin.last d) (1 : ℝ), x⟫ = _
  simp_rw [← axialCoord_eq_inner_single_last]
  rw [(setIntegral_cylindricalSplit hS_meas ((continuous_axialCoord d).continuousOn
    |>.integrableOn_compact hS_bdd.isCompact_closure |>.mono_set subset_closure)).2]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by
    dsimp only; simp_rw [axialCoord_cylindricalSplit, setIntegral_const, smul_eq_mul, mul_comm])

/-- Slice Schwarz symmetrization preserves $(d+1)$-dimensional Lebesgue volume. -/
theorem volume_real_sliceSymmetrize {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {B : ℝ} (hB : ∀ x ∈ Ω, |axialCoord x| ≤ B) :
    volume.real (sliceSymmetrize d B Ω) = volume.real Ω := by
  have hvol : ∀ {S : Set (EuclideanSpace ℝ (Fin (d + 1)))}, MeasurableSet S →
      volume S = ∫⁻ z : ℝ, volume (transverseSlice d S z) := fun hS ↦ by
    rw [← (measurePreserving_cylindricalSplit d).measure_preimage hS.nullMeasurableSet,
      Measure.prod_apply_symm (hS.preimage (cylindricalSplitMeasurableEquiv d).measurable)]; rfl
  rw [measureReal_def, measureReal_def, hvol (measurableSet_sliceSymmetrize d B hΩ_meas),
    hvol hΩ_meas]
  exact congrArg ENNReal.toReal
    (lintegral_congr fun z ↦ volume_transverseSlice_sliceSymmetrize hd hΩ_bdd hB z)

/-- Slice Schwarz symmetrization preserves the axial moment along $e_{d+1}$. -/
theorem axialMoment_sliceSymmetrize {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {B : ℝ} (hB : ∀ x ∈ Ω, |axialCoord x| ≤ B) :
    axialMoment (EuclideanSpace.single (Fin.last d) 1) (sliceSymmetrize d B Ω) =
      axialMoment (EuclideanSpace.single (Fin.last d) 1) Ω := by
  rw [axialMoment_last_eq_integral_slice (measurableSet_sliceSymmetrize d B hΩ_meas)
    (isBounded_sliceSymmetrize B hΩ_bdd), axialMoment_last_eq_integral_slice hΩ_meas hΩ_bdd]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by
    simp [measureReal_def, volume_transverseSlice_sliceSymmetrize hd hΩ_bdd hB z])

/-- Slice Schwarz symmetrization projects `regionMoment` onto $e_{d+1}$. -/
theorem regionMoment_sliceSymmetrize {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {B : ℝ} (hB : ∀ x ∈ Ω, |axialCoord x| ≤ B) :
    regionMoment (sliceSymmetrize d B Ω) =
      axialMoment (EuclideanSpace.single (Fin.last d) 1) Ω •
        EuclideanSpace.single (Fin.last d) 1 := by
  have he : ‖(EuclideanSpace.single (Fin.last d) (1 : ℝ) :
      EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := by simp
  rw [regionMoment_eq_axialMoment_smul_of_isGroupInvariantSet he
    (isGroupInvariantSet_sliceSymmetrize d B Ω), axialMoment_sliceSymmetrize hd hΩ_meas hΩ_bdd hB]

/-- When `Convex.centroid Ω` lies on $\mathbb{R} \cdot e_{d+1}$, `sliceSymmetrize` preserves
`Convex.centroid`. -/
theorem centroid_sliceSymmetrize_eq_self {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {B : ℝ} (hB : ∀ x ∈ Ω, |axialCoord x| ≤ B)
    (hcent : Convex.centroid Ω ∈ ℝ ∙ (EuclideanSpace.single (Fin.last d) 1 :
      EuclideanSpace ℝ (Fin (d + 1)))) :
    Convex.centroid (sliceSymmetrize d B Ω) = Convex.centroid Ω := by
  set e : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single (Fin.last d) 1
  have he : ‖e‖ = 1 := by simp [e]
  rw [centroid_eq_inv_volume_smul_regionMoment, volume_real_sliceSymmetrize hd hΩ_meas hΩ_bdd hB,
    regionMoment_sliceSymmetrize hd hΩ_meas hΩ_bdd hB, centroid_eq_inv_volume_smul_regionMoment]
  by_cases hvol : volume.real Ω = 0
  · simp [hvol]
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hcent
    have hmom : regionMoment Ω = (volume.real Ω * c) • e := by
      calc regionMoment Ω = volume.real Ω • ((volume.real Ω)⁻¹ • regionMoment Ω) := by
            rw [smul_smul, mul_inv_cancel₀ hvol, one_smul]
        _ = (volume.real Ω * c) • e := by
            rw [← centroid_eq_inv_volume_smul_regionMoment, ← hc, mul_smul]
    have hax : axialMoment e Ω = volume.real Ω * c := by
      rw [axialMoment_apply, hmom, inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
    rw [hax, hmom]

/-- Slice Schwarz symmetrization increases `radialKernelThickness` for all $1 \le m < d + 1$. -/
theorem radialKernelThickness_le_sliceSymmetrize {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hmd : m < d + 1) {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {B : ℝ} (hB : ∀ x ∈ Ω, |axialCoord x| ≤ B) :
    radialKernelThickness m (d + 1) Ω ≤
      radialKernelThickness m (d + 1) (sliceSymmetrize d B Ω) := by
  set kReal : ℝ := ((d + 1 : ℕ) : ℝ) - (m : ℝ)
  have hα : 0 < kReal / 2 := by have := Nat.cast_lt (α := ℝ).mpr hmd; linarith
  have hint_kern : ∀ {S : Set (EuclideanSpace ℝ (Fin (d + 1)))}, Bornology.IsBounded S →
      IntegrableOn (fun x ↦ ‖x‖ ^ (-kReal)) S volume := fun hS_bdd ↦ by
    obtain ⟨R, _, hR_sub⟩ := hS_bdd.exists_pos_norm_le
    refine IntegrableOn.mono_set ?_ (t := ball 0 (R + 1))
      (fun x hx ↦ mem_ball_zero_iff.mpr (by linarith [hR_sub x hx]))
    rw [integrableOn_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
      (f := fun y : ℝ ↦ y ^ (-kReal)), finrank_euclideanSpace_fin, Nat.add_sub_cancel]
    refine ((continuous_pow (m - 1)).continuousOn.integrableOn_compact isCompact_Icc
      |>.mono_set Ioo_subset_Icc_self).congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
    dsimp only; rw [smul_eq_mul, ← Real.rpow_natCast y d, ← Real.rpow_add hy.1,
      ← Real.rpow_natCast y (m - 1)]
    congr 1; dsimp only [kReal]; push_cast [Nat.cast_sub hm]; ring
  have hF_Ω := setIntegral_cylindricalSplit hΩ_meas (hint_kern hΩ_bdd)
  have hF_S := setIntegral_cylindricalSplit (measurableSet_sliceSymmetrize d B hΩ_meas)
    (hint_kern (isBounded_sliceSymmetrize B hΩ_bdd))
  rw [radialKernelThickness_def, radialKernelThickness_def, Nat.add_sub_cancel]
  refine mul_le_mul_of_nonneg_left ?_
    (div_nonneg (mul_nonneg (Nat.cast_nonneg m) (unitBallVolume_nonneg m))
      (TauCeti.roundSphereVolume_pos d).le)
  rw [hF_Ω.2, hF_S.2]
  refine integral_mono_ae hF_Ω.1 hF_S.1 ?_
  filter_upwards [show ∀ᵐ z : ℝ ∂volume, z ≠ 0 by rw [ae_iff]; simp] with z hz
  have hz2 : 0 < z ^ 2 := sq_pos_of_ne_zero hz
  have hkern : ∀ y : EuclideanSpace ℝ (Fin d),
      ‖cylindricalSplitIsometry d (WithLp.toLp 2 (y, z))‖ ^ (-kReal) =
        (‖y‖ ^ 2 + z ^ 2) ^ (-(kReal / 2)) := fun y ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_cylindricalSplit, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by linarith [sq_nonneg ‖y‖])]; ring_nf
  simp_rw [hkern]
  by_cases hzB : z ∈ Icc (-B) B
  · set R := Real.sqrt (sliceSymRadiusSq d Ω z)
    have hnn : 0 ≤ sliceSymRadiusSq d Ω z :=
      Real.rpow_nonneg (div_nonneg measureReal_nonneg (unitBallVolume_nonneg d)) _
    have hvol := volume_transverseSlice_sliceSymmetrize hd hΩ_bdd hB z
    rw [sliceSymmetrize_def, transverseSlice_cylindricalRegion hzB hnn] at hvol ⊢
    set g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (‖y‖ ^ 2 + z ^ 2) ^ (-(kReal / 2))
    have hg_cont : Continuous g :=
      ((continuous_norm.pow 2).add (continuous_const (y := z ^ 2))).rpow_const
        fun y ↦ Or.inl (ne_of_gt (by linarith [sq_nonneg ‖y‖] : 0 < ‖y‖ ^ 2 + z ^ 2))
    have hint_g : ∀ {U : Set (EuclideanSpace ℝ (Fin d))}, volume U ≠ ⊤ → IntegrableOn g U volume :=
      fun hU ↦ IntegrableOn.of_bound hU.lt_top hg_cont.aestronglyMeasurable
        ((z ^ 2) ^ (-(kReal / 2))) (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [sq_nonneg ‖y‖]) _)]
          exact Real.rpow_le_rpow_of_nonpos hz2 (by linarith [sq_nonneg ‖y‖]) (by linarith))
    have hA_fin : volume (transverseSlice d Ω z) ≠ ⊤ :=
      (isBounded_transverseSlice hΩ_bdd z).measure_lt_top.ne
    have hB_fin : volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) ≠ ⊤ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).measure_lt_top.ne
    exact setIntegral_rearrangement_le_of_measureReal_eq (t_bar := (R ^ 2 + z ^ 2) ^ (-(kReal / 2)))
      measurableSet_closedBall (measurableSet_transverseSlice hΩ_meas z) hB_fin hA_fin
      (hint_g hB_fin) (hint_g hA_fin) (by simp [measureReal_def, hvol])
      (fun y hy ↦ Real.rpow_le_rpow_of_nonpos (by linarith [sq_nonneg R])
        (by
          have := not_le.mp (mem_closedBall_zero_iff.not.mp hy.2)
          nlinarith [Real.sqrt_nonneg (sliceSymRadiusSq d Ω z)])
        (by linarith))
      (fun y hy ↦ Real.rpow_le_rpow_of_nonpos (by linarith [sq_nonneg ‖y‖])
        (by have := mem_closedBall_zero_iff.mp hy.1; nlinarith [norm_nonneg y]) (by linarith))
  · have hemp : transverseSlice d Ω z = ∅ := Set.ext fun y ↦ by
      simp only [transverseSlice, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun hy ↦ hzB (abs_le.mp (axialCoord_cylindricalSplit d y z ▸ hB _ hy))
    rw [sliceSymmetrize_def, transverseSlice_cylindricalRegion_of_notMem hzB, hemp,
      setIntegral_empty]

/-- Axisymmetric polar form $r^{m-1} - \lambda r^{n-1} - \mu r^n \cos\theta = 0$ of the
Euler–Lagrange stationary boundary equation along an axis multiplier $\mu e$. -/
theorem isStationaryBoundaryPoint_smul_iff_eq63 {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {lam mu r θ : ℝ} {e v : EuclideanSpace ℝ (Fin n)} (hr : 0 < r) (hv : ‖v‖ = 1)
    (hθ : Real.cos θ = ⟪e, v⟫) :
    IsStationaryBoundaryPoint m n lam (mu • e) (r • v) ↔
      r ^ (m - 1) - lam * r ^ (n - 1) - mu * r ^ n * Real.cos θ = 0 := by
  have hnorm : ‖r • v‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, hv, mul_one]
  have hpow : r ^ (n - 1) * r = r ^ n := by rw [← pow_succ, Nat.sub_add_cancel (hm.trans hmn)]
  rw [isStationaryBoundaryPoint_iff, hnorm, inner_smul_left, inner_smul_right, conj_trivial, ← hθ]
  rw [show r ^ (n - 1) * (mu * (r * Real.cos θ)) = mu * (r ^ (n - 1) * r) * Real.cos θ by ring,
    hpow]

/-- Equivalence of $r^{m-1} - \lambda r^{n-1} - \mu r^n \cos\theta = 0$ and `polarStationaryEq`
for $r > 0$ and $1 \le m \le n$. -/
theorem eq63_iff_polarStationaryEq {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {lam mu r θ : ℝ}
    (hr : 0 < r) :
    r ^ (m - 1) - lam * r ^ (n - 1) - mu * r ^ n * Real.cos θ = 0 ↔
      polarStationaryEq (n - m) lam mu r θ := by
  rw [polarStationaryEq_iff]
  have h1 : r ^ (m - 1) * r ^ (n - m) = r ^ (n - 1) := by
    rw [← pow_add, show m - 1 + (n - m) = n - 1 by omega]
  have h2 : r ^ (m - 1) * r ^ (n - m + 1) = r ^ n := by
    rw [← pow_add, show m - 1 + (n - m + 1) = n by omega]
  rw [show r ^ (m - 1) - lam * r ^ (n - 1) - mu * r ^ n * Real.cos θ =
      r ^ (m - 1) * (1 - lam * r ^ (n - m) - mu * r ^ (n - m + 1) * Real.cos θ) by
        rw [← h1, ← h2]; ring,
    mul_eq_zero, or_iff_right (pow_ne_zero (m - 1) hr.ne')]

/-- Reduction of `IsStationaryBoundaryPoint` along axis $\mu e$ to `polarStationaryEq` for
$r > 0$ and $1 \le m \le n$. -/
theorem isStationaryBoundaryPoint_smul_iff_polarStationaryEq {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) {lam mu r θ : ℝ} {e v : EuclideanSpace ℝ (Fin n)} (hr : 0 < r) (hv : ‖v‖ = 1)
    (hθ : Real.cos θ = ⟪e, v⟫) :
    IsStationaryBoundaryPoint m n lam (mu • e) (r • v) ↔
      polarStationaryEq (n - m) lam mu r θ :=
  (isStationaryBoundaryPoint_smul_iff_eq63 hm hmn hr hv hθ).trans
    (eq63_iff_polarStationaryEq hm hmn hr)

/-! ### Section 6.2 & Eqs. (7.36)--(7.37): Hyper-cylindrical equation and slice integrals -/

/-- Equivalence of `polarStationaryEq` and the factorized cylindrical equation
$1 - r^k (\lambda + \mu z) = 0$ when $z = r \cos\theta$. -/
theorem polarStationaryEq_iff_cylindrical_factor (k : ℕ) (lam mu r θ z : ℝ)
    (hz : z = r * Real.cos θ) :
    polarStationaryEq k lam mu r θ ↔ 1 - r ^ k * (lam + mu * z) = 0 := by
  rw [polarStationaryEq_iff, hz, pow_succ]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma rpow_half_k_eq_iff {k : ℕ} (hk : 1 ≤ k) {s c : ℝ} (hs : 0 ≤ s) (hc : 0 < c) :
    s ^ ((k : ℝ) / 2) = 1 / c ↔ s = (1 / c) ^ ((2 : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have ha_pos : 0 < 1 / c := one_div_pos.mpr hc
  constructor <;> intro h
  · have hs_pos : 0 < s := hs.lt_of_ne' fun h0 ↦ by
      rw [h0, Real.zero_rpow (by positivity)] at h; linarith
    have hp : (s ^ ((k : ℝ) / 2)) ^ ((2 : ℝ) / (k : ℝ)) = (1 / c) ^ ((2 : ℝ) / (k : ℝ)) := by
      rw [h]
    rwa [← Real.rpow_mul hs_pos.le,
      show ((k : ℝ) / 2) * ((2 : ℝ) / (k : ℝ)) = 1 by field_simp [hk_pos.ne'], Real.rpow_one] at hp
  · rw [h, ← Real.rpow_mul ha_pos.le,
      show ((2 : ℝ) / (k : ℝ)) * ((k : ℝ) / 2) = 1 by field_simp [hk_pos.ne'], Real.rpow_one]

/-- Equivalence of $1 - r^k (\lambda + \mu z) = 0$ and $R^2 = \mathrm{cylRadiusSq}(k,\lambda,\mu,z)$
for $r = \sqrt{R^2 + z^2}$, $k \ge 1$, and $\lambda + \mu z > 0$. -/
theorem cylindrical_eq_iff_cylRadiusSq {k : ℕ} (hk : 1 ≤ k) {lam mu R z r : ℝ}
    (hr_eq : r = Real.sqrt (R ^ 2 + z ^ 2)) (hpos : 0 < lam + mu * z) :
    1 - r ^ k * (lam + mu * z) = 0 ↔ R ^ 2 = cylRadiusSq k lam mu z := by
  have hrk : r ^ k = (R ^ 2 + z ^ 2) ^ ((k : ℝ) / 2) := by
    rw [hr_eq, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
  have h1 : 1 - r ^ k * (lam + mu * z) = 0 ↔ r ^ k = 1 / (lam + mu * z) :=
    ⟨fun h ↦ eq_one_div_of_mul_eq_one_left (by linarith),
      fun h ↦ by rw [h, one_div_mul_cancel hpos.ne', sub_self]⟩
  rw [h1, hrk, rpow_half_k_eq_iff hk (by positivity) hpos, cylRadiusSq_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Any `cylindricalRegion` over $[z_-, z_+]$ with `ContinuousOn radSq (Icc zMin zMax)` is
compact. -/
theorem isCompact_cylindricalRegion (d : ℕ) {zMin zMax : ℝ} {radSq : ℝ → ℝ}
    (hcont : ContinuousOn radSq (Icc zMin zMax)) :
    IsCompact (cylindricalRegion d zMin zMax radSq) := by
  have hax := continuous_axialCoord d
  have htr := continuous_transverseRadiusSq d
  set S : Set (EuclideanSpace ℝ (Fin (d + 1))) := axialCoord ⁻¹' Icc zMin zMax
  have hdiff : ContinuousOn (fun x ↦ transverseRadiusSq x - radSq (axialCoord x)) S :=
    htr.continuousOn.sub (hcont.comp hax.continuousOn fun _ hx ↦ hx)
  have heq : cylindricalRegion d zMin zMax radSq =
      S ∩ (fun x ↦ transverseRadiusSq x - radSq (axialCoord x)) ⁻¹' Iic 0 := by
    ext x; simp only [mem_cylindricalRegion_iff, S, mem_inter_iff, mem_preimage, mem_Icc,
      mem_Iic, sub_nonpos]; tauto
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  exact Metric.isCompact_of_isClosed_isBounded
    (heq ▸ hdiff.preimage_isClosed_of_isClosed (isClosed_Icc.preimage hax) isClosed_Iic)
    (isBounded_cylindricalRegion_of_bdd d zMin zMax fun z hz ↦ (le_abs_self _).trans (hM z hz))

/-- Exact Lebesgue volume of `cylindricalRegion d zMin zMax radSq` by transverse-slice
integration over $[z_{\min}, z_{\max}]$. -/
theorem volume_real_cylindricalRegion (d : ℕ) {zMin zMax : ℝ} {radSq : ℝ → ℝ}
    (hz : zMin ≤ zMax) (hcont : ContinuousOn radSq (Icc zMin zMax))
    (hnonneg : ∀ z ∈ Icc zMin zMax, 0 ≤ radSq z) :
    volume.real (cylindricalRegion d zMin zMax radSq) =
      ∫ z in zMin..zMax, EuclideanSpace.unitBallVolume d * Real.sqrt (radSq z) ^ d := by
  set Ω := cylindricalRegion d zMin zMax radSq
  have hK : IsCompact Ω := isCompact_cylindricalRegion d hcont
  rw [show volume.real Ω = ∫ _ in Ω, (1 : ℝ) by rw [setIntegral_const, smul_eq_mul, mul_one],
    (setIntegral_cylindricalSplit hK.isClosed.measurableSet
      (integrableOn_const hK.measure_lt_top.ne)).2,
    intervalIntegral.integral_of_le hz, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only; rw [setIntegral_const, smul_eq_mul, mul_one]
  by_cases hmem : z ∈ Icc zMin zMax
  · rw [indicator_of_mem hmem, measureReal_def,
      transverseSlice_cylindricalRegion hmem (hnonneg z hmem),
      EuclideanSpace.volume_closedBall_toReal_eq d (Real.sqrt_nonneg _)]
  · rw [indicator_of_notMem hmem, show Ω = cylindricalRegion d zMin zMax radSq from rfl,
      transverseSlice_cylindricalRegion_of_notMem hmem, measureReal_empty]

/-- Set-integral formulation of `volume_real_cylindricalRegion` over `Icc zMin zMax`. -/
theorem volume_real_cylindricalRegion_eq_setIntegral (d : ℕ) {zMin zMax : ℝ} {radSq : ℝ → ℝ}
    (hz : zMin ≤ zMax) (hcont : ContinuousOn radSq (Icc zMin zMax))
    (hnonneg : ∀ z ∈ Icc zMin zMax, 0 ≤ radSq z) :
    volume.real (cylindricalRegion d zMin zMax radSq) =
      ∫ z in Icc zMin zMax, EuclideanSpace.unitBallVolume d * Real.sqrt (radSq z) ^ d := by
  rw [volume_real_cylindricalRegion d hz hcont hnonneg, intervalIntegral.integral_of_le hz,
    integral_Icc_eq_integral_Ioc]

/-- Exact axial moment of `cylindricalRegion d zMin zMax radSq` along $e_{d+1}$ by
transverse-slice integration over $[z_{\min}, z_{\max}]$. -/
theorem axialMoment_cylindricalRegion (d : ℕ) {zMin zMax : ℝ} {radSq : ℝ → ℝ}
    (hz : zMin ≤ zMax) (hcont : ContinuousOn radSq (Icc zMin zMax))
    (hnonneg : ∀ z ∈ Icc zMin zMax, 0 ≤ radSq z) :
    axialMoment (EuclideanSpace.single (Fin.last d) 1) (cylindricalRegion d zMin zMax radSq) =
      ∫ z in zMin..zMax, EuclideanSpace.unitBallVolume d * Real.sqrt (radSq z) ^ d * z := by
  set Ω := cylindricalRegion d zMin zMax radSq
  have hK : IsCompact Ω := isCompact_cylindricalRegion d hcont
  rw [axialMoment_last_eq_integral_slice hK.isClosed.measurableSet hK.isBounded,
    intervalIntegral.integral_of_le hz, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  by_cases hmem : z ∈ Icc zMin zMax
  · rw [indicator_of_mem hmem, measureReal_def,
      transverseSlice_cylindricalRegion hmem (hnonneg z hmem),
      EuclideanSpace.volume_closedBall_toReal_eq d (Real.sqrt_nonneg _)]; ring
  · rw [indicator_of_notMem hmem, show Ω = cylindricalRegion d zMin zMax radSq from rfl,
      transverseSlice_cylindricalRegion_of_notMem hmem, measureReal_empty, mul_zero]

/-- Strict positivity of the Lebesgue volume of `cylindricalRegion` when `radSq > 0` on the open
interval. -/
theorem volume_real_cylindricalRegion_pos (d : ℕ) {zMin zMax : ℝ} {radSq : ℝ → ℝ}
    (hz : zMin < zMax) (hcont : ContinuousOn radSq (Icc zMin zMax))
    (hpos : ∀ z ∈ Ioo zMin zMax, 0 < radSq z) :
    0 < volume.real (cylindricalRegion d zMin zMax radSq) := by
  set a := (2 * zMin + zMax) / 3
  set b := (zMin + 2 * zMax) / 3
  have hab : a < b := by dsimp only [a, b]; linarith
  have hsub_Icc : Icc a b ⊆ Icc zMin zMax := fun z h ↦ ⟨by dsimp [a] at h; linarith [h.1],
    by dsimp [b] at h; linarith [h.2]⟩
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hab.le) (hcont.mono hsub_Icc)
  have hc_pos : 0 < radSq z₀ := hpos z₀ ⟨by dsimp [a] at hz₀_mem; linarith [hz₀_mem.1],
    by dsimp [b] at hz₀_mem; linarith [hz₀_mem.2]⟩
  have hsub : cylindricalRegion d a b (fun _ ↦ radSq z₀) ⊆ cylindricalRegion d zMin zMax radSq :=
    fun x hx ↦ by
      rw [mem_cylindricalRegion_iff] at hx ⊢
      exact ⟨(hsub_Icc ⟨hx.1, hx.2.1⟩).1, (hsub_Icc ⟨hx.1, hx.2.1⟩).2,
        hx.2.2.trans (hz₀_min ⟨hx.1, hx.2.1⟩)⟩
  have hvol_sub : 0 < volume.real (cylindricalRegion d a b (fun _ ↦ radSq z₀)) := by
    rw [volume_real_cylindricalRegion d hab.le continuousOn_const (fun _ _ ↦ hc_pos.le),
      intervalIntegral.integral_const, smul_eq_mul]
    exact mul_pos (sub_pos.mpr hab)
      (mul_pos (EuclideanSpace.unitBallVolume_pos d) (pow_pos (Real.sqrt_pos.mpr hc_pos) d))
  exact hvol_sub.trans_le
    (measureReal_mono hsub (isCompact_cylindricalRegion d hcont).measure_lt_top.ne)


end Papers.arxiv_2211_09704

end

end
