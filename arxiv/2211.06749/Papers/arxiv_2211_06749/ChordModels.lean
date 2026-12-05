module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "Bertrand's paradox on a
   monitor", arXiv:2211.06749, https://arxiv.org/abs/2211.06749. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06749.ContinuousSolutions
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Half-Space Solution 1 and Funkenbusch's Disc-Point Model

This module formalizes the bijective half-space restriction of Solution 1 and Solution 4
(Funkenbusch's disc-point model) from Section 1 of Martin Klazar, *Bertrand's paradox on a monitor*
(`arXiv:2211.06749`), under standard Lean axioms, building on `ContinuousSolutions`.
(Solutions 5 and 7 appear in `CoinAndContinuumModels`, and Section 4's limiting density and
double integral appear in `MonitorDensityIntegral`.)

## Main declarations

* `Solution1HalfSpace`, `solution1HalfMeasure`, `solution1HalfMap`,
  `solution1HalfMap_bijective`, `bertrandProb_solution1Half`: bijective half-space restriction
  $G : S' \to \mathcal{CH}$ of Solution 1 ($\mathrm{Pr}_{\mathrm{Be}} = 1/3$).
* `Solution4Space`, `closedDiscProbMeasure`, `solution4Measure`, `solution4Map`,
  `solution4Map_surjective`, `mk_preimage_solution4Map`, `not_injective_solution4Map`,
  `closedDiscProbMeasure_long_fiber`, `solution4Measure_longGeometricChords`,
  `bertrandProb_solution4`: Funkenbusch's disc-point chord model
  ($\mathrm{Pr}_{\mathrm{Be}} = 1/3 + \sqrt{3}/(2\pi)$).

## Source correspondence

Maps Section 1 (lines 71–77, 114–117, 124–132) of `main.tex` in
`arXiv:2211.06749`:
* Solution 1 half-space bijection (127–130): `Solution1HalfSpace`, `solution1HalfMeasure`,
  `solution1HalfMap`, `solution1HalfMap_bijective`, `bertrandProb_solution1Half`.
* Solution 4 (71–77, 114–117, 124–125, 132): `Solution4Space`, `solution4Measure`,
  `solution4Map`, `solution4Map_surjective`, `mk_preimage_solution4Map`,
  `not_injective_solution4Map`, `bertrandProb_solution4`.

## Formalization Notes

None in Solutions 1 and 4; see `CoinAndContinuumModels` for Solution 5.
-/

public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace Cardinal

namespace Papers.arxiv_2211_06749

/-! ### Planar Helpers -/

private theorem ext_vec2 {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i; fin_cases i <;> assumption

private theorem norm_sq_eq_coords (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private theorem inner_eq_coords (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private theorem mem_unitSphere_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ (p 0) ^ 2 + (p 1) ^ 2 = 1 := by
  rw [Metric.mem_sphere, dist_zero_right, ← norm_sq_eq_coords]
  exact ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by nlinarith [norm_nonneg p]⟩

private noncomputable def planeMeasurableEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private theorem planeMeasurableEquiv_symm_apply (q : ℝ × ℝ) :
    planeMeasurableEquiv.symm q = !₂[q.1, q.2] := by
  apply ext_vec2 <;> simp [planeMeasurableEquiv]

private theorem volumePreserving_planeMeasurableEquiv :
    MeasurePreserving planeMeasurableEquiv volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (MeasureTheory.volume_preserving_finTwoArrow ℝ)

private theorem isProbabilityMeasure_comap_volume_plane {s : Set (EuclideanSpace ℝ (Fin 2))}
    {A : ℝ} (hs : MeasurableSet s) (hA : 0 < A) (hvol : volume s = ENNReal.ofReal A) :
    IsProbabilityMeasure
      (Measure.comap (Subtype.val : s → EuclideanSpace ℝ (Fin 2))
        ((ENNReal.ofReal A)⁻¹ • volume)) := by
  constructor
  rw [(MeasurableEmbedding.subtype_coe hs).comap_apply, Set.image_univ, Subtype.range_coe_subtype]
  simp only [Set.ofPred_mem_eq, smul_apply, hvol, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hA).ne' ENNReal.ofReal_ne_top

/-! ### Solution 1 Half-Space Bijection ($G : S' \to \mathcal{CH}$) -/

/-- Half-space $S' = \{(a, b) \in C \times C \mid \theta(a) < \theta(b)\}$ selecting one ordered
representative from each pair of distinct points on $S^1$. -/
abbrev Solution1HalfSpace : Type :=
  {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 // circleAngle p.1 < circleAngle p.2}

/-- Normalized probability measure on `Solution1HalfSpace`, twice the restricted product of
`circleArcMeasure`. -/
@[expose] noncomputable def solution1HalfMeasure : Measure Solution1HalfSpace :=
  (2 : ℝ≥0∞) • Measure.comap Subtype.val (circleArcMeasure.prod circleArcMeasure)

/-- Definitional equation for `solution1HalfMeasure`. -/
theorem solution1HalfMeasure_def :
    solution1HalfMeasure =
      (2 : ℝ≥0∞) • Measure.comap Subtype.val (circleArcMeasure.prod circleArcMeasure) := rfl

private theorem measurableSet_solution1Half :
    MeasurableSet
      {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | circleAngle p.1 < circleAngle p.2} :=
  measurableSet_lt (measurable_circleAngle.comp measurable_fst)
    (measurable_circleAngle.comp measurable_snd)

private theorem measurableEmbedding_solution1Half :
    MeasurableEmbedding (Subtype.val : Solution1HalfSpace → _) :=
  MeasurableEmbedding.subtype_coe measurableSet_solution1Half

private theorem prod_circleArc_diag_zero :
    (circleArcMeasure.prod circleArcMeasure)
      {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | p.1 = p.2} = 0 := by
  rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
  have h0 : (fun a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      circleArcMeasure (Prod.mk a ⁻¹' {p | p.1 = p.2})) = fun _ ↦ 0 := by
    ext a
    have hpre : Prod.mk a ⁻¹' {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | p.1 = p.2} = {a} := by
      ext b; simp [eq_comm]
    rw [hpre, circleArcMeasure_singleton]
  rw [h0, lintegral_const, zero_mul]

private theorem halfSpace_measure_eq_of_swap_invariant
    (E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hE : MeasurableSet E)
    (hswap : ∀ p, p ∈ E ↔ Prod.swap p ∈ E) :
    (circleArcMeasure.prod circleArcMeasure)
        (E ∩ {p | circleAngle p.1 < circleAngle p.2}) =
      (2 : ℝ≥0∞)⁻¹ * (circleArcMeasure.prod circleArcMeasure) E := by
  let L := E ∩ {p | circleAngle p.1 < circleAngle p.2}
  let R := E ∩ {p | circleAngle p.2 < circleAngle p.1}
  let D := E ∩ {p | p.1 = p.2}
  have hLm : MeasurableSet L := hE.inter measurableSet_solution1Half
  have hRm : MeasurableSet R := hE.inter
    (measurableSet_lt (measurable_circleAngle.comp measurable_snd)
      (measurable_circleAngle.comp measurable_fst))
  have hDm : MeasurableSet D := hE.inter (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hL_eq_R : (circleArcMeasure.prod circleArcMeasure) L =
      (circleArcMeasure.prod circleArcMeasure) R := by
    have hpre : Prod.swap ⁻¹' L = R := by
      ext p; simp only [L, R, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Prod.fst_swap, Prod.snd_swap, ← hswap p]
    rw [← hpre, ← Measure.prod_swap, Measure.map_apply measurable_swap hLm, Measure.prod_swap]
  have hE_eq : E = L ∪ R ∪ D := by
    ext p
    simp only [L, R, D, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hp
      rcases lt_trichotomy (circleAngle p.1) (circleAngle p.2) with h | h | h
      · exact Or.inl (Or.inl ⟨hp, h⟩)
      · exact Or.inr ⟨hp, circleAngle_injective h⟩
      · exact Or.inl (Or.inr ⟨hp, h⟩)
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hLR_disj : Disjoint L R := Set.disjoint_left.mpr fun p ⟨_, h1⟩ ⟨_, h2⟩ ↦
    lt_asymm (a := circleAngle p.1) (b := circleAngle p.2) h1 h2
  have hLRD_disj : Disjoint (L ∪ R) D := Set.disjoint_left.mpr fun p h1 ⟨_, h2⟩ ↦ by
    rcases h1 with ⟨_, hlt⟩ | ⟨_, hlt⟩
    · have hlt' : circleAngle p.1 < circleAngle p.2 := hlt
      exact hlt'.ne (congrArg circleAngle h2)
    · have hlt' : circleAngle p.2 < circleAngle p.1 := hlt
      exact hlt'.ne (congrArg circleAngle h2).symm
  have hD_zero : (circleArcMeasure.prod circleArcMeasure) D = 0 :=
    measure_mono_null Set.inter_subset_right prod_circleArc_diag_zero
  have hsum : (circleArcMeasure.prod circleArcMeasure) E =
      2 * (circleArcMeasure.prod circleArcMeasure) L := by
    rw [hE_eq, measure_union hLRD_disj hDm, hD_zero, add_zero, measure_union hLR_disj hRm,
      ← hL_eq_R, two_mul]
  rw [hsum, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero (by norm_num), one_mul]

/-- The half-space measure `solution1HalfMeasure` is a probability measure. -/
instance : IsProbabilityMeasure solution1HalfMeasure := by
  constructor
  rw [solution1HalfMeasure, smul_apply, measurableEmbedding_solution1Half.comap_apply,
    Set.image_univ, Subtype.range_coe_subtype]
  have huniv := halfSpace_measure_eq_of_swap_invariant Set.univ MeasurableSet.univ (fun _ ↦ Iff.rfl)
  rw [Set.univ_inter] at huniv
  rw [huniv, measure_univ, mul_one, smul_eq_mul,
    ENNReal.mul_inv_cancel two_ne_zero (by norm_num)]

/-- Bijective chord map $G : S' \to \mathcal{CH}$ sending $(a, b)$ with $\theta(a) < \theta(b)$ to
the unordered chord $\{a, b\}$. -/
@[expose] noncomputable def solution1HalfMap (p : Solution1HalfSpace) : GeometricChord :=
  mkGeometricChord p.1.1.1 p.1.2.1 p.1.1.2 p.1.2.2
    (Subtype.coe_ne_coe.mpr fun h ↦ p.2.ne (congrArg circleAngle h))

/-- Definitional equation for `solution1HalfMap`. -/
theorem solution1HalfMap_def (p : Solution1HalfSpace) :
    solution1HalfMap p =
      mkGeometricChord p.1.1.1 p.1.2.1 p.1.1.2 p.1.2.2
        (Subtype.coe_ne_coe.mpr fun h ↦ p.2.ne (congrArg circleAngle h)) := rfl

/-- The half-space chord map `solution1HalfMap` is a bijection onto `GeometricChord`. -/
theorem solution1HalfMap_bijective : Function.Bijective solution1HalfMap := by
  constructor
  · intro p q h
    unfold solution1HalfMap at h
    rw [mkGeometricChord_eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
    · have hp : circleAngle p.1.1 < circleAngle p.1.2 := p.2
      have hq : circleAngle q.1.1 < circleAngle q.1.2 := q.2
      have h1' : p.1.1 = q.1.2 := Subtype.ext h1
      have h2' : p.1.2 = q.1.1 := Subtype.ext h2
      rw [h1', h2'] at hp
      exact absurd (hp.trans hq) (lt_irrefl _)
  · intro T
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := exists_eq_mkGeometricChord T
    let aS : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨a, ha⟩
    let bS : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨b, hb⟩
    have hne : aS ≠ bS := fun h ↦ hab (congrArg Subtype.val h)
    rcases lt_trichotomy (circleAngle aS) (circleAngle bS) with hlt | heq | hgt
    · exact ⟨⟨(aS, bS), hlt⟩, rfl⟩
    · exact absurd (circleAngle_injective heq) hne
    · refine ⟨⟨(bS, aS), hgt⟩, ?_⟩
      exact mkGeometricChord_comm b a hb ha hab.symm

/-- The preimage of `longGeometricChords` under `solution1HalfMap` is measurable. -/
theorem measurableSet_preimage_solution1HalfMap :
    MeasurableSet (solution1HalfMap ⁻¹' longGeometricChords) := by
  have h_eq : solution1HalfMap ⁻¹' longGeometricChords =
      {p : Solution1HalfSpace | Real.sqrt 3 < dist p.1.1.1 p.1.2.1} := by
    ext p
    rw [Set.mem_preimage, solution1HalfMap, mkGeometricChord_mem_longGeometricChords_iff]
    rfl
  rw [h_eq]
  exact (isOpen_lt continuous_const
    ((continuous_fst.comp continuous_subtype_val).subtype_val.dist
      (continuous_snd.comp continuous_subtype_val).subtype_val)).measurableSet

/-- The half-space bijection $G : S' \to \mathcal{CH}$ yields
$\mathrm{Pr}_{\mathrm{Be}} = 1 / 3$. -/
theorem bertrandProb_solution1Half :
    bertrandProb solution1HalfMeasure solution1HalfMap = 1 / 3 := by
  let E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {q | Real.sqrt 3 < dist q.1.1 q.2.1}
  have hEm : MeasurableSet E :=
    (isOpen_lt continuous_const
      (continuous_fst.subtype_val.dist continuous_snd.subtype_val)).measurableSet
  have hEswap : ∀ q, q ∈ E ↔ Prod.swap q ∈ E := fun q ↦ by
    simp only [E, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap, dist_comm]
  have himg : Subtype.val '' (solution1HalfMap ⁻¹' longGeometricChords) =
      E ∩ {q | circleAngle q.1 < circleAngle q.2} := by
    ext q
    simp only [Set.mem_image, Set.mem_preimage, solution1HalfMap,
      mkGeometricChord_mem_longGeometricChords_iff, Set.mem_inter_iff, E, Set.mem_ofPred_eq]
    exact ⟨fun ⟨p, hp, hq⟩ ↦ hq ▸ ⟨hp, p.2⟩, fun ⟨hq, hlt⟩ ↦ ⟨⟨q, hlt⟩, hq, rfl⟩⟩
  have hE_meas : (circleArcMeasure.prod circleArcMeasure) E = ENNReal.ofReal (1 / 3) := by
    have hsol1 : Subtype.val '' (solution1Map ⁻¹' longGeometricChords) = E := by
      ext q
      simp only [Set.mem_image, Set.mem_preimage, solution1Map_def,
        mkGeometricChord_mem_longGeometricChords_iff, E, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, hp, hq⟩ ↦ hq ▸ hp, fun h ↦ ⟨⟨q, fun heq ↦ by
        rw [heq, dist_self] at h; linarith [Real.sqrt_nonneg 3]⟩, h, rfl⟩⟩
    have hemb : MeasurableEmbedding (Subtype.val : Solution1Space → _) :=
      MeasurableEmbedding.subtype_coe (isOpen_ne_fun continuous_fst continuous_snd).measurableSet
    have h1 := solution1Measure_longGeometricChords
    rw [solution1Measure_def, hemb.comap_apply, hsol1] at h1
    exact h1
  rw [bertrandProb_def, solution1HalfMeasure, smul_apply,
    measurableEmbedding_solution1Half.comap_apply, himg,
    halfSpace_measure_eq_of_swap_invariant E hEm hEswap, hE_meas, smul_eq_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero (by norm_num), one_mul,
    ENNReal.toReal_ofReal (by norm_num)]

/-! ### Solution 4: Funkenbusch's Disc-Point Chord Model -/

/-- Sample space $\Omega_4 = (C \times \overline{D}) \setminus \{(a, a) \mid a \in C\}$ for
Funkenbusch's chord model. -/
abbrev Solution4Space : Type :=
  {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 // p.1.1 ≠ p.2.1}

/-- Normalized planar Lebesgue probability measure $\pi^{-1} \cdot \mathrm{volume}$ on the closed
unit disc $\overline{D}$. -/
@[expose] noncomputable def closedDiscProbMeasure :
    Measure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  Measure.comap Subtype.val ((ENNReal.ofReal Real.pi)⁻¹ • volume)

/-- Definitional equation for `closedDiscProbMeasure`. -/
theorem closedDiscProbMeasure_def :
    closedDiscProbMeasure = Measure.comap Subtype.val ((ENNReal.ofReal Real.pi)⁻¹ • volume) := rfl

private theorem measurableEmbedding_closedDisc :
    MeasurableEmbedding
      (Subtype.val : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        EuclideanSpace ℝ (Fin 2)) :=
  MeasurableEmbedding.subtype_coe Metric.isClosed_closedBall.measurableSet

/-- The normalized planar Lebesgue measure `closedDiscProbMeasure` on $\overline{D}$ is a
probability measure. -/
instance : IsProbabilityMeasure closedDiscProbMeasure := by
  refine isProbabilityMeasure_comap_volume_plane Metric.isClosed_closedBall.measurableSet
    Real.pi_pos ?_
  rw [EuclideanSpace.volume_closedBall_fin_two, ENNReal.ofReal_one, one_pow, one_mul]

/-- Product probability measure on `Solution4Space`, induced by `circleArcMeasure` and
`closedDiscProbMeasure`. -/
@[expose] noncomputable def solution4Measure : Measure Solution4Space :=
  Measure.comap Subtype.val (circleArcMeasure.prod closedDiscProbMeasure)

/-- Definitional equation for `solution4Measure`. -/
theorem solution4Measure_def :
    solution4Measure =
      Measure.comap Subtype.val (circleArcMeasure.prod closedDiscProbMeasure) := rfl

private theorem measurableSet_solution4Space :
    MeasurableSet
      {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 | p.1.1 ≠ p.2.1} :=
  (isOpen_ne_fun (continuous_subtype_val.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd)).measurableSet

private theorem measurableEmbedding_solution4 :
    MeasurableEmbedding (Subtype.val : Solution4Space → _) :=
  MeasurableEmbedding.subtype_coe measurableSet_solution4Space

private theorem closedDiscProbMeasure_singleton
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    closedDiscProbMeasure {x} = 0 := by
  rw [closedDiscProbMeasure, measurableEmbedding_closedDisc.comap_apply, Set.image_singleton,
    smul_apply, measure_singleton, smul_zero]

/-- The product measure `solution4Measure` on $(C \times \overline{D}) \setminus \Delta$ is a
probability measure. -/
instance : IsProbabilityMeasure solution4Measure := by
  constructor
  rw [solution4Measure, measurableEmbedding_solution4.comap_apply, Set.image_univ,
    Subtype.range_coe_subtype]
  have hdiag_meas : MeasurableSet
      {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 | p.1.1 = p.2.1} :=
    (isClosed_eq continuous_fst.subtype_val continuous_snd.subtype_val).measurableSet
  have hdiag : (circleArcMeasure.prod closedDiscProbMeasure)
      {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 | p.1.1 = p.2.1} = 0 := by
    rw [Measure.prod_apply hdiag_meas]
    have h0 : (fun a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        closedDiscProbMeasure (Prod.mk a ⁻¹' {p | p.1.1 = p.2.1})) = fun _ ↦ 0 := by
      ext a
      have ha : a.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        Metric.sphere_subset_closedBall a.2
      have hpre : Prod.mk a ⁻¹' {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 | p.1.1 = p.2.1} = {⟨a.1, ha⟩} := by
        ext b; simp [Subtype.ext_iff, eq_comm]
      rw [hpre, closedDiscProbMeasure_singleton]
    rw [h0, lintegral_const, zero_mul]
  have hcompl : {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 | p.1.1 ≠ p.2.1} =
      {p | p.1.1 = p.2.1}ᶜ := by
    ext p; simp
  rw [hcompl, prob_compl_eq_one_iff hdiag_meas, hdiag]

/-- Second intersection point of the line through $a \in S^1$ and $b \in \overline{D} \setminus
\{a\}$ with the unit circle $S^1$. -/
@[expose] noncomputable def funkSecondPoint (a b : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  a - ((2 * inner ℝ a (b - a)) / ‖b - a‖ ^ 2) • (b - a)

/-- Definitional equation for `funkSecondPoint`. -/
theorem funkSecondPoint_def (a b : EuclideanSpace ℝ (Fin 2)) :
    funkSecondPoint a b = a - ((2 * inner ℝ a (b - a)) / ‖b - a‖ ^ 2) • (b - a) := rfl

private theorem two_inner_sub_le_neg_norm_sq {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hb : b ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    2 * inner ℝ a (b - a) ≤ -‖b - a‖ ^ 2 := by
  have ha1 : ‖a‖ ^ 2 = 1 := by
    rw [Metric.mem_sphere, dist_zero_right] at ha; rw [ha, one_pow]
  have hb1 : ‖b‖ ^ 2 ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    nlinarith [norm_nonneg b]
  have hnorm : ‖b‖ ^ 2 = ‖a + (b - a)‖ ^ 2 := by rw [add_sub_cancel]
  rw [norm_add_sq_real, ha1] at hnorm
  linarith

/-- For $a \in S^1$ and $b \ne a$, `funkSecondPoint a b` lies on the unit circle $S^1$. -/
theorem funkSecondPoint_mem_sphere {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hab : a ≠ b) :
    funkSecondPoint a b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have hne : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm)
  have hsq_ne : ‖b - a‖ ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have ha1 : ‖a‖ ^ 2 = 1 := by
    rw [Metric.mem_sphere, dist_zero_right] at ha; rw [ha, one_pow]
  rw [Metric.mem_sphere, dist_zero_right]
  have hnorm_sq : ‖funkSecondPoint a b‖ ^ 2 = 1 := by
    set t : ℝ := (2 * inner ℝ a (b - a)) / ‖b - a‖ ^ 2
    change ‖a - t • (b - a)‖ ^ 2 = 1
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ha1]
    have ht : t * ‖b - a‖ ^ 2 = 2 * inner ℝ a (b - a) := div_mul_cancel₀ _ hsq_ne
    calc 1 - 2 * (t * inner ℝ a (b - a)) + t ^ 2 * ‖b - a‖ ^ 2
        = 1 + t * (t * ‖b - a‖ ^ 2 - 2 * inner ℝ a (b - a)) := by ring
      _ = 1 := by rw [ht, sub_self, mul_zero, add_zero]
  nlinarith [norm_nonneg (funkSecondPoint a b)]

/-- For $a \in S^1$ and $b \in \overline{D} \setminus \{a\}$, `funkSecondPoint a b` is distinct
from $a$. -/
theorem funkSecondPoint_ne {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hb : b ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hab : a ≠ b) :
    a ≠ funkSecondPoint a b := by
  have hpos : 0 < ‖b - a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm))
  have hneg : 2 * inner ℝ a (b - a) ≤ -‖b - a‖ ^ 2 := two_inner_sub_le_neg_norm_sq ha hb
  have ht_neg : (2 * inner ℝ a (b - a)) / ‖b - a‖ ^ 2 ≤ -1 := by
    rw [div_le_iff₀ hpos]; linarith
  intro h
  have hzero : ((2 * inner ℝ a (b - a)) / ‖b - a‖ ^ 2) • (b - a) = 0 :=
    sub_eq_self.mp h.symm
  rcases smul_eq_zero.mp hzero with ht0 | hba
  · linarith
  · exact hab (sub_eq_zero.mp hba).symm

private theorem funkSecondPoint_self_of_sphere {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hb : b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (hab : a ≠ b) :
    funkSecondPoint a b = b := by
  have ha1 : ‖a‖ ^ 2 = 1 := by
    rw [Metric.mem_sphere, dist_zero_right] at ha; rw [ha, one_pow]
  have hb1 : ‖b‖ ^ 2 = 1 := by
    rw [Metric.mem_sphere, dist_zero_right] at hb; rw [hb, one_pow]
  have hnorm : ‖b‖ ^ 2 = ‖a + (b - a)‖ ^ 2 := by rw [add_sub_cancel]
  rw [norm_add_sq_real, ha1, hb1] at hnorm
  have hinner : 2 * inner ℝ a (b - a) = -‖b - a‖ ^ 2 := by linarith
  have hne : ‖b - a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm))
  rw [funkSecondPoint, hinner, neg_div, div_self hne, neg_one_smul, sub_neg_eq_add, add_sub_cancel]

private theorem dist_funkSecondPoint {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hb : b ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (hab : a ≠ b) :
    dist a (funkSecondPoint a b) = (-2 * inner ℝ a (b - a)) / ‖b - a‖ := by
  have hpos : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  have hneg : 2 * inner ℝ a (b - a) ≤ -‖b - a‖ ^ 2 := two_inner_sub_le_neg_norm_sq ha hb
  have ht_nonpos : (2 * inner ℝ a (b - a)) / ‖b - a‖ ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [sq_nonneg ‖b - a‖]) (sq_nonneg _)
  rw [dist_eq_norm, funkSecondPoint]
  have hsub : a - (a - ((2 * inner ℝ a (b - a)) / ‖b - a‖ ^ 2) • (b - a)) =
      ((2 * inner ℝ a (b - a)) / ‖b - a‖ ^ 2) • (b - a) := sub_sub_cancel _ _
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonpos ht_nonpos]
  field_simp [hpos.ne']

/-- Funkenbusch's chord map $F_4 : (C \times \overline{D}) \setminus \Delta \to \mathcal{CH}$
sending $(a, b)$ to the chord through $a$ and $b$. -/
@[expose] noncomputable def solution4Map (p : Solution4Space) : GeometricChord :=
  mkGeometricChord p.1.1.1 (funkSecondPoint p.1.1.1 p.1.2.1) p.1.1.2
    (funkSecondPoint_mem_sphere p.1.1.2 p.2)
    (funkSecondPoint_ne p.1.1.2 p.1.2.2 p.2)

/-- Definitional equation for `solution4Map`. -/
theorem solution4Map_def (p : Solution4Space) :
    solution4Map p =
      mkGeometricChord p.1.1.1 (funkSecondPoint p.1.1.1 p.1.2.1) p.1.1.2
        (funkSecondPoint_mem_sphere p.1.1.2 p.2)
        (funkSecondPoint_ne p.1.1.2 p.1.2.2 p.2) := rfl

/-- Funkenbusch's chord map `solution4Map` is surjective onto `GeometricChord`. -/
theorem solution4Map_surjective : Function.Surjective solution4Map := fun T ↦ by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := exists_eq_mkGeometricChord T
  refine ⟨⟨(⟨a, ha⟩, ⟨b, Metric.sphere_subset_closedBall hb⟩), hab⟩, ?_⟩
  simp only [solution4Map, funkSecondPoint_self_of_sphere ha hb hab]

private theorem funkSecondPoint_on_segment {a b : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (ha : a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hb : b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hab : a ≠ b) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    a + t • (b - a) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      a ≠ a + t • (b - a) ∧
      funkSecondPoint a (a + t • (b - a)) = b := by
  let q := a + t • (b - a)
  have ha1 : ‖a‖ ^ 2 = 1 := by
    rw [Metric.mem_sphere, dist_zero_right] at ha; rw [ha, one_pow]
  have hb1 : ‖b‖ ^ 2 = 1 := by
    rw [Metric.mem_sphere, dist_zero_right] at hb; rw [hb, one_pow]
  have hinner : 2 * inner ℝ a (b - a) = -‖b - a‖ ^ 2 := by
    have hnorm : ‖b‖ ^ 2 = ‖a + (b - a)‖ ^ 2 := by rw [add_sub_cancel]
    rw [norm_add_sq_real, ha1, hb1] at hnorm
    linarith
  have hba_ne : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm)
  have hq_norm_sq : ‖q‖ ^ 2 = 1 - t * (1 - t) * ‖b - a‖ ^ 2 := by
    change ‖a + t • (b - a)‖ ^ 2 = _
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ha1]
    linear_combination t * hinner
  have hq_ball : q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnonneg : 0 ≤ t * (1 - t) * ‖b - a‖ ^ 2 :=
      mul_nonneg (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2)) (sq_nonneg _)
    nlinarith [norm_nonneg q]
  have haq : a ≠ q := by
    intro h
    have hsm : t • (b - a) = 0 := (add_eq_left.mp h.symm)
    rcases smul_eq_zero.mp hsm with ht0 | hba0
    · linarith [ht.1]
    · exact hab (sub_eq_zero.mp hba0).symm
  have hsecond : funkSecondPoint a q = b := by
    rw [funkSecondPoint]
    have hqa : q - a = t • (b - a) := add_sub_cancel_left a (t • (b - a))
    rw [hqa, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    have hcoef : (2 * (t * inner ℝ a (b - a))) / (t * ‖b - a‖) ^ 2 * t = -1 := by
      have ht0 : t ≠ 0 := ht.1.ne'
      calc (2 * (t * inner ℝ a (b - a))) / (t * ‖b - a‖) ^ 2 * t
          = (t * (2 * inner ℝ a (b - a))) / (t * ‖b - a‖ ^ 2) := by
            field_simp [ht0, hba_ne]
        _ = (2 * inner ℝ a (b - a)) / ‖b - a‖ ^ 2 := mul_div_mul_left _ _ ht0
        _ = -1 := by rw [hinner, neg_div, div_self (pow_ne_zero 2 hba_ne)]
    rw [smul_smul, hcoef, neg_one_smul, sub_neg_eq_add, add_sub_cancel]
  exact ⟨hq_ball, haq, hsecond⟩

/-- Every fiber `(solution4Map ⁻¹' {T})` in Funkenbusch's model has cardinality of the continuum. -/
theorem mk_preimage_solution4Map (T : GeometricChord) :
    #(solution4Map ⁻¹' {T}) = 𝔠 := by
  refine le_antisymm ?_ ?_
  · have hle1 : #(solution4Map ⁻¹' {T}) ≤ #Solution4Space := Cardinal.mk_set_le _
    have hle2 : #Solution4Space ≤
        #(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      Cardinal.mk_subtype_le _
    have hplane : #(EuclideanSpace ℝ (Fin 2)) = 𝔠 := by
      rw [Cardinal.eq.mpr ⟨planeMeasurableEquiv.toEquiv⟩, Cardinal.mk_prod,
        Cardinal.lift_id, Cardinal.mk_real, Cardinal.continuum_mul_self]
    have hsp : #(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≤ 𝔠 :=
      (Cardinal.mk_set_le _).trans hplane.le
    have hball : #(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≤ 𝔠 :=
      (Cardinal.mk_set_le _).trans hplane.le
    have hprod : #(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≤ 𝔠 := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      exact (mul_le_mul' hsp hball).trans_eq Cardinal.continuum_mul_self
    exact hle1.trans (hle2.trans hprod)
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := exists_eq_mkGeometricChord T
    let f : Set.Ioc (0 : ℝ) 1 → (solution4Map ⁻¹' {mkGeometricChord a b ha hb hab}) :=
      fun t ↦
        have ht := funkSecondPoint_on_segment ha hb hab t.2
        ⟨⟨(⟨a, ha⟩, ⟨a + t.1 • (b - a), ht.1⟩), ht.2.1⟩, by
          simp only [Set.mem_preimage, Set.mem_singleton_iff, solution4Map]
          have h2 : funkSecondPoint a (a + t.1 • (b - a)) = b := ht.2.2
          rw [mkGeometricChord_eq_iff]
          exact Or.inl ⟨rfl, h2⟩⟩
    have hf : Function.Injective f := fun t₁ t₂ h ↦ by
      have hvec : a + t₁.1 • (b - a) = a + t₂.1 • (b - a) :=
        congrArg (fun p : solution4Map ⁻¹' {mkGeometricChord a b ha hb hab} ↦ p.1.1.2.1) h
      have hsm : t₁.1 • (b - a) = t₂.1 • (b - a) := add_left_cancel hvec
      exact Subtype.ext (smul_left_injective ℝ (sub_ne_zero.mpr hab.symm) hsm)
    rw [← Cardinal.mk_Ioc_real zero_lt_one]
    exact Cardinal.mk_le_of_injective hf

/-- Funkenbusch's chord map `solution4Map` is not injective. -/
theorem not_injective_solution4Map : ¬ Function.Injective solution4Map := by
  intro hinj
  have ha : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.sphere 0 1 := by
    rw [mem_unitSphere_iff]; norm_num
  have hb : (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.sphere 0 1 := by
    rw [mem_unitSphere_iff]; norm_num
  have hab : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[-1, 0] := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num at this
  let T := mkGeometricChord !₂[1, 0] !₂[-1, 0] ha hb hab
  obtain ⟨p, hp⟩ := solution4Map_surjective T
  have hsub : solution4Map ⁻¹' {T} = {p} := Set.ext fun q ↦
    ⟨fun hq ↦ hinj (hq.trans hp.symm), fun hq ↦ hq.symm ▸ hp⟩
  have hc := mk_preimage_solution4Map T
  rw [hsub, Cardinal.mk_singleton] at hc
  exact absurd hc.symm (Cardinal.one_lt_aleph0.trans_le Cardinal.aleph0_le_continuum).ne'

private theorem long_iff_dist_funkSecondPoint {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hb : b ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (hab : a ≠ b) :
    Real.sqrt 3 < dist a (funkSecondPoint a b) ↔
      Real.sqrt 3 * ‖b - a‖ < -2 * inner ℝ a (b - a) := by
  have hpos : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  rw [dist_funkSecondPoint ha hb hab, lt_div_iff₀ hpos]

/-- The preimage of `longGeometricChords` under `solution4Map` is measurable. -/
theorem measurableSet_preimage_solution4Map :
    MeasurableSet (solution4Map ⁻¹' longGeometricChords) := by
  have h_eq : solution4Map ⁻¹' longGeometricChords =
      {p : Solution4Space |
        Real.sqrt 3 * ‖p.1.2.1 - p.1.1.1‖ < -2 * inner ℝ p.1.1.1 (p.1.2.1 - p.1.1.1)} := by
    ext p
    rw [Set.mem_preimage, solution4Map, mkGeometricChord_mem_longGeometricChords_iff,
      long_iff_dist_funkSecondPoint p.1.1.2 p.1.2.2 p.2]
    rfl
  rw [h_eq]
  have hcont_lhs : Continuous fun p : Solution4Space ↦ Real.sqrt 3 * ‖p.1.2.1 - p.1.1.1‖ :=
    continuous_const.mul
      (((continuous_snd.comp continuous_subtype_val).subtype_val.sub
        (continuous_fst.comp continuous_subtype_val).subtype_val).norm)
  have hcont_rhs : Continuous fun p : Solution4Space ↦
      -2 * inner ℝ p.1.1.1 (p.1.2.1 - p.1.1.1) :=
    continuous_const.mul
      ((continuous_fst.comp continuous_subtype_val).subtype_val.inner
        ((continuous_snd.comp continuous_subtype_val).subtype_val.sub
          (continuous_fst.comp continuous_subtype_val).subtype_val))
  exact (isOpen_lt hcont_lhs hcont_rhs).measurableSet

private noncomputable def planeRotLinIso (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1]
  map_add' u v := by
    apply ext_vec2 <;> simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> ring
  map_smul' c u := by
    apply ext_vec2 <;> simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> ring
  norm_map' v := by
    change ‖(!₂[Real.cos θ * v 0 - Real.sin θ * v 1,
      Real.sin θ * v 0 + Real.cos θ * v 1] : EuclideanSpace ℝ (Fin 2))‖ = ‖v‖
    have hsq : ‖(!₂[Real.cos θ * v 0 - Real.sin θ * v 1,
        Real.sin θ * v 0 + Real.cos θ * v 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_sq_eq_coords, norm_sq_eq_coords]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    nlinarith [norm_nonneg (!₂[Real.cos θ * v 0 - Real.sin θ * v 1,
      Real.sin θ * v 0 + Real.cos θ * v 1] : EuclideanSpace ℝ (Fin 2)), norm_nonneg v]

private theorem planeRotLinIso_apply (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planeRotLinIso θ v =
      !₂[Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1] := rfl

private theorem planeRotLinIso_comp_neg (θ : ℝ) :
    (planeRotLinIso θ).toLinearMap ∘ₗ (planeRotLinIso (-θ)).toLinearMap = LinearMap.id := by
  refine LinearMap.ext fun v ↦ ?_
  apply ext_vec2
  · simp only [LinearMap.coe_comp, Function.comp_apply, LinearIsometry.coe_toLinearMap,
      planeRotLinIso_apply, LinearMap.id_apply, Real.cos_neg, Real.sin_neg, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (v 0) * Real.sin_sq_add_cos_sq θ
  · simp only [LinearMap.coe_comp, Function.comp_apply, LinearIsometry.coe_toLinearMap,
      planeRotLinIso_apply, LinearMap.id_apply, Real.cos_neg, Real.sin_neg, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (v 1) * Real.sin_sq_add_cos_sq θ

private noncomputable def planeRotEquiv (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.ofLinearIsometry (planeRotLinIso θ) (planeRotLinIso (-θ)).toLinearMap
    (planeRotLinIso_comp_neg θ)
    (by simpa [neg_neg] using planeRotLinIso_comp_neg (-θ))

private theorem planeRotEquiv_apply (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planeRotEquiv θ v =
      !₂[Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1] := rfl

private theorem planeRotEquiv_e0 (θ : ℝ) :
    planeRotEquiv θ !₂[1, 0] = (bertrandCirclePoint θ).1 := by
  apply ext_vec2
  · rw [planeRotEquiv_apply]; simp
  · rw [planeRotEquiv_apply]; simp

private noncomputable def funkFiberBase : Set (EuclideanSpace ℝ (Fin 2)) :=
  {b : EuclideanSpace ℝ (Fin 2) |
    b ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      !₂[1, 0] ≠ b ∧
      Real.sqrt 3 * ‖b - !₂[1, 0]‖ <
        -2 * inner ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) (b - !₂[1, 0])}

private theorem mem_funkFiberBase_iff (x y : ℝ) :
    !₂[x, y] ∈ funkFiberBase ↔
      x ^ 2 + y ^ 2 ≤ 1 ∧ x < 1 ∧ |y| < (1 - x) / Real.sqrt 3 := by
  have hnorm_le : (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ x ^ 2 + y ^ 2 ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro h
      have hsq : ‖(!₂[x, y] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (!₂[x, y] : EuclideanSpace ℝ (Fin 2))]
      rwa [norm_sq_eq_coords] at hsq
    · intro h
      have hsq : ‖(!₂[x, y] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ 1 ^ 2 := by
        rw [norm_sq_eq_coords]; simpa using h
      exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
  have hinner : -2 * inner ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))
      ((!₂[x, y] : EuclideanSpace ℝ (Fin 2)) - !₂[1, 0]) = 2 * (1 - x) := by
    rw [inner_eq_coords]; simp; ring
  have hdiff_norm : ‖(!₂[x, y] : EuclideanSpace ℝ (Fin 2)) - !₂[1, 0]‖ ^ 2 =
      (1 - x) ^ 2 + y ^ 2 := by
    rw [norm_sq_eq_coords]; simp; ring
  rw [funkFiberBase, Set.mem_ofPred_eq, hnorm_le, hinner]
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · rintro ⟨hxy, _, hlt⟩
    have hpos : 0 < 2 * (1 - x) := lt_of_le_of_lt (by positivity) hlt
    have hlt_sq : (Real.sqrt 3 * ‖(!₂[x, y] : EuclideanSpace ℝ (Fin 2)) - !₂[1, 0]‖) ^ 2 <
        (2 * (1 - x)) ^ 2 :=
      pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt (by norm_num), hdiff_norm] at hlt_sq
    have hy_sq : y ^ 2 < ((1 - x) / Real.sqrt 3) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
    have habs : |y| < (1 - x) / Real.sqrt 3 := by
      refine lt_of_pow_lt_pow_left₀ 2 (div_nonneg (by linarith) hs3.le) ?_
      simpa [sq_abs] using hy_sq
    exact ⟨hxy, by linarith, habs⟩
  · rintro ⟨hxy, hx1, habs⟩
    have hne : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[x, y] := fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp at h0; linarith
    refine ⟨hxy, hne, ?_⟩
    have hy_sq : y ^ 2 < ((1 - x) / Real.sqrt 3) ^ 2 := by
      have := pow_lt_pow_left₀ habs (abs_nonneg y) two_ne_zero
      simpa [sq_abs] using this
    rw [div_pow, Real.sq_sqrt (by norm_num)] at hy_sq
    have hlt_sq : (Real.sqrt 3 * ‖(!₂[x, y] : EuclideanSpace ℝ (Fin 2)) - !₂[1, 0]‖) ^ 2 <
        (2 * (1 - x)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), hdiff_norm]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith) hlt_sq

private theorem integral_sqrt_one_sub_sq_left_half :
    ∫ x in (-1 : ℝ)..(-1 / 2 : ℝ), 2 * Real.sqrt (1 - x ^ 2) =
      Real.pi / 3 - Real.sqrt 3 / 4 := by
  have hc1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [(by ring : 2 * Real.pi / 3 = Real.pi - Real.pi / 3),
      Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hc2 : Real.cos Real.pi = -1 := Real.cos_pi
  have hsub : ∫ x in (-1 : ℝ)..(-1 / 2 : ℝ), Real.sqrt (1 - x ^ 2) =
      ∫ u in (2 * Real.pi / 3)..Real.pi, Real.sin u ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv
      (a := Real.pi) (b := 2 * Real.pi / 3)
      (f := fun u ↦ Real.cos u) (f' := fun u ↦ -Real.sin u)
      (g := fun x ↦ Real.sqrt (1 - x ^ 2))
      (fun x _ ↦ Real.hasDerivAt_cos x) Real.continuous_sin.neg.continuousOn
      (by fun_prop)
    rw [hc2, hc1] at hcomp
    have hcongr : ∫ u in Real.pi..(2 * Real.pi / 3),
        Real.sqrt (1 - Real.cos u ^ 2) * (-Real.sin u) =
        ∫ u in (2 * Real.pi / 3)..Real.pi, Real.sin u ^ 2 := by
      rw [intervalIntegral.integral_symm]
      have hneg : ∫ u in (2 * Real.pi / 3)..Real.pi,
          Real.sqrt (1 - Real.cos u ^ 2) * (-Real.sin u) =
          ∫ u in (2 * Real.pi / 3)..Real.pi, -(Real.sin u ^ 2) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
        rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hu
        have hsin_nonneg : 0 ≤ Real.sin u :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos, hu.1]) hu.2
        rw [← Real.sin_sq, Real.sqrt_sq hsin_nonneg]
        ring
      rw [hneg, intervalIntegral.integral_neg, neg_neg]
    exact hcomp.symm.trans hcongr
  have hsin_int : ∫ u in (2 * Real.pi / 3)..Real.pi, Real.sin u ^ 2 =
      Real.pi / 6 - Real.sqrt 3 / 8 := by
    let F : ℝ → ℝ := fun u ↦ u / 2 - Real.sin (2 * u) / 4
    have hderiv : ∀ u ∈ Set.uIcc (2 * Real.pi / 3) Real.pi,
        HasDerivAt F (Real.sin u ^ 2) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun t ↦ t / 2) (1 / 2) u := (hasDerivAt_id u).div_const 2
      have h2 : HasDerivAt (fun t ↦ Real.sin (2 * t) / 4) (Real.cos (2 * u) * 2 / 4) u := by
        have hc := (Real.hasDerivAt_sin (2 * u)).comp u ((hasDerivAt_id u).const_mul 2)
        simpa [Function.comp] using hc.div_const 4
      convert h1.sub h2 using 1
      rw [Real.cos_two_mul', Real.sin_sq]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_sin.pow 2).intervalIntegrable _ _)]
    have hs43 : Real.sin (2 * (2 * Real.pi / 3)) = -Real.sqrt 3 / 2 := by
      rw [(by ring : 2 * (2 * Real.pi / 3) = Real.pi / 3 + Real.pi),
        Real.sin_add_pi, Real.sin_pi_div_three]; ring
    simp only [F]
    rw [Real.sin_two_pi, hs43]
    ring
  rw [intervalIntegral.integral_const_mul, hsub, hsin_int]
  ring

private theorem integral_linear_right_half :
    ∫ x in (-1 / 2 : ℝ)..1, 2 * ((1 - x) / Real.sqrt 3) = 3 * Real.sqrt 3 / 4 := by
  let F : ℝ → ℝ := fun x ↦ -(1 - x) ^ 2 / Real.sqrt 3
  have hderiv : ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) 1,
      HasDerivAt F (2 * ((1 - x) / Real.sqrt 3)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t ↦ 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
    have h2 : HasDerivAt (fun t ↦ -(1 - t) ^ 2) (-(↑2 * (1 - x) ^ (2 - 1) * (-1))) x :=
      (h1.pow 2).neg
    convert h2.div_const (Real.sqrt 3) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul ((continuous_const.sub continuous_id).div_const _)).intervalIntegrable
      _ _)]
  simp only [F, sub_self, zero_pow two_ne_zero, neg_zero, zero_div, zero_sub]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  field_simp [hs3]
  nlinarith [hsq]

private theorem measurableSet_funkFiberBase : MeasurableSet funkFiberBase := by
  have h1 : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Metric.isClosed_closedBall.measurableSet
  have h2 : MeasurableSet
      {b : EuclideanSpace ℝ (Fin 2) | (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ b} :=
    (isOpen_ne_fun continuous_const continuous_id).measurableSet
  have h3 : MeasurableSet {b : EuclideanSpace ℝ (Fin 2) |
      Real.sqrt 3 * ‖b - !₂[1, 0]‖ <
        -2 * inner ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) (b - !₂[1, 0])} :=
    (isOpen_lt (continuous_const.mul (continuous_id.sub continuous_const).norm)
      (continuous_const.mul
        (continuous_const.inner (continuous_id.sub continuous_const)))).measurableSet
  convert (h1.inter h2).inter h3 using 1
  ext b
  simp [funkFiberBase, and_assoc]

private theorem volume_funkFiberBase :
    volume funkFiberBase = ENNReal.ofReal (Real.pi / 3 + Real.sqrt 3 / 2) := by
  let S : Set (ℝ × ℝ) := planeMeasurableEquiv.symm ⁻¹' funkFiberBase
  have hm_funk : MeasurableSet funkFiberBase := measurableSet_funkFiberBase
  have hm_S : MeasurableSet S := planeMeasurableEquiv.symm.measurable hm_funk
  have hvol_eq : volume funkFiberBase = (volume : Measure (ℝ × ℝ)) S := by
    rw [← volumePreserving_planeMeasurableEquiv.symm.measure_preimage hm_funk.nullMeasurableSet]
  have hS_iff : ∀ x y : ℝ, (x, y) ∈ S ↔
      x ^ 2 + y ^ 2 ≤ 1 ∧ x < 1 ∧ |y| < (1 - x) / Real.sqrt 3 := fun x y ↦ by
    simp only [S, Set.mem_preimage, planeMeasurableEquiv_symm_apply, mem_funkFiberBase_iff]
  have hslice_le : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) ≤ ENNReal.ofReal 2 := fun x ↦ by
    have hsub : Prod.mk x ⁻¹' S ⊆ Set.Icc (-1 : ℝ) 1 := fun y hy ↦ by
      rw [Set.mem_preimage, hS_iff] at hy
      exact ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg x]⟩
    refine (measure_mono hsub).trans_eq ?_
    rw [Real.volume_Icc]; norm_num
  have hslice_real : ∀ x : ℝ, (volume (Prod.mk x ⁻¹' S)).toReal =
      if x ∈ Set.Ioo (-1 : ℝ) (-1 / 2) then 2 * Real.sqrt (1 - x ^ 2)
      else if x ∈ Set.Ico (-1 / 2 : ℝ) 1 then 2 * ((1 - x) / Real.sqrt 3)
      else 0 := by
    intro x
    have hpre : Prod.mk x ⁻¹' S =
        if x ∈ Set.Ioo (-1 : ℝ) (-1 / 2) then
          Set.Icc (-Real.sqrt (1 - x ^ 2)) (Real.sqrt (1 - x ^ 2))
        else if x ∈ Set.Ico (-1 / 2 : ℝ) 1 then
          Set.Ioo (-((1 - x) / Real.sqrt 3)) ((1 - x) / Real.sqrt 3)
        else if x = -1 then {(0 : ℝ)} else ∅ := by
      ext y
      simp only [Set.mem_preimage, hS_iff]
      have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      by_cases hx1 : x ∈ Set.Ioo (-1 : ℝ) (-1 / 2)
      · have h1mx2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx1.1, hx1.2]
        have hcmp : Real.sqrt (1 - x ^ 2) < (1 - x) / Real.sqrt 3 := by
          have h1 : (Real.sqrt (1 - x ^ 2)) ^ 2 < ((1 - x) / Real.sqrt 3) ^ 2 := by
            rw [Real.sq_sqrt h1mx2, div_pow, hs3_sq]
            nlinarith [hx1.1, hx1.2]
          exact lt_of_pow_lt_pow_left₀ 2 (div_nonneg (by linarith [hx1.2]) hs3_pos.le)
            (by simpa using h1)
        split_ifs
        rw [Set.mem_Icc]
        constructor
        · rintro ⟨hxy, _, _⟩
          have hy2 : y ^ 2 ≤ (Real.sqrt (1 - x ^ 2)) ^ 2 := by
            rw [Real.sq_sqrt h1mx2]; linarith
          exact abs_le.mp (le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _)
            (by simpa [sq_abs] using hy2))
        · intro hy
          have hy2 : y ^ 2 ≤ 1 - x ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg y) (abs_le.mpr hy) 2
            simpa [sq_abs, Real.sq_sqrt h1mx2] using this
          have habs_le : |y| ≤ Real.sqrt (1 - x ^ 2) := abs_le.mpr hy
          exact ⟨by linarith, by linarith [hx1.2], lt_of_le_of_lt habs_le hcmp⟩
      · by_cases hx2 : x ∈ Set.Ico (-1 / 2 : ℝ) 1
        · have hcmp : (1 - x) / Real.sqrt 3 ≤ Real.sqrt (1 - x ^ 2) := by
            have h1 : ((1 - x) / Real.sqrt 3) ^ 2 ≤ 1 - x ^ 2 := by
              rw [div_pow, hs3_sq]; nlinarith [hx2.1, hx2.2]
            exact Real.le_sqrt_of_sq_le h1
          split_ifs
          rw [Set.mem_Ioo]
          constructor
          · rintro ⟨_, _, habs⟩
            exact abs_lt.mp habs
          · intro hy
            have habs : |y| < (1 - x) / Real.sqrt 3 := abs_lt.mpr hy
            have hy_sq : y ^ 2 ≤ 1 - x ^ 2 := by
              have hle : |y| ≤ Real.sqrt (1 - x ^ 2) := habs.le.trans hcmp
              have := pow_le_pow_left₀ (abs_nonneg y) hle 2
              simpa [sq_abs, Real.sq_sqrt (by nlinarith [hx2.1, hx2.2] : 0 ≤ 1 - x ^ 2)] using this
            exact ⟨by linarith, hx2.2, habs⟩
        · by_cases hxm1 : x = -1
          · subst hxm1
            split_ifs <;> try contradiction
            · rw [Set.mem_singleton_iff]
              constructor
              · rintro ⟨hxy, _, _⟩; nlinarith
              · rintro rfl
                refine ⟨by norm_num, by norm_num, ?_⟩
                simp only [abs_zero, sub_neg_eq_add]
                positivity
          · split_ifs
            rw [Set.mem_empty_iff_false, iff_false]
            rintro ⟨hxy, hlt1, _⟩
            have hle : -1 ≤ x := by nlinarith [sq_nonneg y]
            have hlt_m1 : -1 < x := lt_of_le_of_ne hle (Ne.symm hxm1)
            rcases lt_or_ge x (-1 / 2) with h | h
            · exact hx1 ⟨hlt_m1, h⟩
            · exact hx2 ⟨h, hlt1⟩
    rw [hpre]
    split_ifs with hx1 hx2 _
    · rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [Real.sqrt_nonneg (1 - x ^ 2)])]
      ring
    · rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by
        have := div_nonneg (by linarith [hx2.2] : 0 ≤ 1 - x) (Real.sqrt_nonneg 3)
        linarith)]
      ring
    · simp
    · simp
  let g : ℝ → ℝ := fun x ↦ (volume (Prod.mk x ⁻¹' S)).toReal
  have hg_left : ∫ x in (-1 : ℝ)..(-1 / 2 : ℝ), g x = Real.pi / 3 - Real.sqrt 3 / 4 := by
    rw [← integral_sqrt_one_sub_sq_left_half]
    refine intervalIntegral.integral_congr_uIoo fun x hx ↦ ?_
    rw [Set.uIoo_of_le (by norm_num)] at hx
    dsimp only [g]
    rw [hslice_real x]
    split_ifs <;> try contradiction
    rfl
  have hg_right : ∫ x in (-1 / 2 : ℝ)..1, g x = 3 * Real.sqrt 3 / 4 := by
    rw [← integral_linear_right_half]
    refine intervalIntegral.integral_congr_uIoo fun x hx ↦ ?_
    rw [Set.uIoo_of_le (by norm_num)] at hx
    have hx_co : x ∈ Set.Ico (-1 / 2 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    have hx_not_oo : x ∉ Set.Ioo (-1 : ℝ) (-1 / 2) := fun h ↦ by linarith [h.2, hx.1]
    dsimp only [g]
    rw [hslice_real x]
    split_ifs
    rfl
  have hg_int1 : IntervalIntegrable g volume (-1) (-1 / 2) := by
    have hcont : Continuous fun x : ℝ ↦ 2 * Real.sqrt (1 - x ^ 2) := by fun_prop
    refine (hcont.intervalIntegrable (-1) (-1 / 2)).congr_ae ?_
    have hne : ∀ᵐ x : ℝ, x ≠ -1 / 2 := ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne] with x hx_mem hx_ne
    rw [Set.uIoc_of_le (by norm_num)] at hx_mem
    have hx_oo : x ∈ Set.Ioo (-1 : ℝ) (-1 / 2) := ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hx_ne⟩
    dsimp only [g]
    rw [hslice_real x]
    split_ifs
    rfl
  have hg_int2 : IntervalIntegrable g volume (-1 / 2) 1 := by
    have hcont2 : Continuous fun x : ℝ ↦ 2 * ((1 - x) / Real.sqrt 3) := by fun_prop
    refine (hcont2.intervalIntegrable (-1 / 2) 1).congr_ae ?_
    have hne : ∀ᵐ x : ℝ, x ≠ 1 := ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne] with x hmem hx_ne
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    have hx_co : x ∈ Set.Ico (-1 / 2 : ℝ) 1 := ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hx_ne⟩
    have hx_not_oo : x ∉ Set.Ioo (-1 : ℝ) (-1 / 2) := fun h ↦ by linarith [h.2, hmem.1]
    dsimp only [g]
    rw [hslice_real x]
    split_ifs
    rfl
  have hg_sum : ∫ x in (-1 : ℝ)..1, g x = Real.pi / 3 + Real.sqrt 3 / 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hg_int1 hg_int2, hg_left, hg_right]
    ring
  have hg_int_univ : Integrable g (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp (hg_int1.trans hg_int2)
  have hS_lint :
      (volume : Measure (ℝ × ℝ)) S = ∫⁻ x in Set.Ioc (-1 : ℝ) 1, ENNReal.ofReal (g x) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hm_S]
    have hcongr : (fun x ↦ volume (Prod.mk x ⁻¹' S)) =
        (Set.Ioc (-1 : ℝ) 1).indicator (fun x ↦ ENNReal.ofReal (g x)) := by
      ext x
      have hne_top : volume (Prod.mk x ⁻¹' S) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hslice_le x)
      by_cases hx : x ∈ Set.Ioc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hx]
        exact (ENNReal.ofReal_toReal hne_top).symm
      · rw [Set.indicator_of_notMem hx]
        have hx1 : x ∉ Set.Ioo (-1 : ℝ) (-1 / 2) := fun h ↦ hx ⟨h.1, by linarith [h.2]⟩
        have hx2 : x ∉ Set.Ico (-1 / 2 : ℝ) 1 := by
          intro h
          by_cases hxm : x = -1 / 2
          · exact hx ⟨by linarith, by linarith⟩
          · exact hx ⟨by linarith [lt_of_le_of_ne h.1 (Ne.symm hxm)], h.2.le⟩
        have hzero : (volume (Prod.mk x ⁻¹' S)).toReal = 0 := by
          rw [hslice_real x]
          split_ifs
          rfl
        exact ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right hne_top
    rw [hcongr, lintegral_indicator measurableSet_Ioc]
  rw [hvol_eq, hS_lint, ← ofReal_integral_eq_lintegral_ofReal hg_int_univ
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact congrArg ENNReal.ofReal hg_sum

/-- For every fixed $a \in S^1$, the normalized closed-disc measure of the set of points
$b \in \overline{D} \setminus \{a\}$ determining a long chord with $a$ equals
$1/3 + \sqrt{3}/(2\pi)$. -/
theorem closedDiscProbMeasure_long_fiber
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    closedDiscProbMeasure
        {b : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          a.1 ≠ b.1 ∧ Real.sqrt 3 * ‖b.1 - a.1‖ < -2 * inner ℝ a.1 (b.1 - a.1)} =
      ENNReal.ofReal (1 / 3 + Real.sqrt 3 / (2 * Real.pi)) := by
  let θ := circleAngle a
  have ha_eq : a.1 = (bertrandCirclePoint θ).1 :=
    congrArg Subtype.val (bertrandCirclePoint_circleAngle a).symm
  let R := planeRotEquiv θ
  have himg : Subtype.val ''
      {b : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        a.1 ≠ b.1 ∧ Real.sqrt 3 * ‖b.1 - a.1‖ < -2 * inner ℝ a.1 (b.1 - a.1)} =
      R '' funkFiberBase := by
    have ha_rot : a.1 = R !₂[1, 0] := ha_eq.trans (planeRotEquiv_e0 θ).symm
    ext y
    constructor
    · rintro ⟨⟨y, hy_ball⟩, ⟨hne, hlt⟩, rfl⟩
      refine ⟨R.symm y, ⟨?_, ?_, ?_⟩, R.apply_symm_apply y⟩
      · rw [Metric.mem_closedBall, dist_zero_right, R.symm.norm_map]
        simpa [Metric.mem_closedBall, dist_zero_right] using hy_ball
      · intro h
        exact hne (by rw [ha_rot, h, R.apply_symm_apply])
      · have h1 : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) = R.symm a.1 := by
          rw [ha_rot, R.symm_apply_apply]
        have hnorm : ‖R.symm y - !₂[1, 0]‖ = ‖y - a.1‖ := by
          rw [h1, ← map_sub, R.symm.norm_map]
        have hinner : inner ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) (R.symm y - !₂[1, 0]) =
            inner ℝ a.1 (y - a.1) := by
          rw [h1, ← map_sub, R.symm.inner_map_map]
        rw [hnorm, hinner]
        exact hlt
    · rintro ⟨x, ⟨hx_ball, hne, hlt⟩, rfl⟩
      have hx_ball' : R x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, R.norm_map]
        simpa [Metric.mem_closedBall, dist_zero_right] using hx_ball
      refine ⟨⟨R x, hx_ball'⟩, ⟨?_, ?_⟩, rfl⟩
      · intro h
        exact hne (R.injective (ha_rot.symm.trans h))
      · have hnorm : ‖R x - a.1‖ = ‖x - !₂[1, 0]‖ := by
          rw [ha_rot, ← map_sub, R.norm_map]
        have hinner : inner ℝ a.1 (R x - a.1) =
            inner ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) (x - !₂[1, 0]) := by
          rw [ha_rot, ← map_sub, R.inner_map_map]
        rw [hnorm, hinner]
        exact hlt
  rw [closedDiscProbMeasure, measurableEmbedding_closedDisc.comap_apply, himg, smul_apply,
    smul_eq_mul]
  have hvol_rot : volume (R '' funkFiberBase) = volume funkFiberBase := by
    have hpre : R ⁻¹' (R '' funkFiberBase) = funkFiberBase := R.injective.preimage_image _
    have hm_img : MeasurableSet (R '' funkFiberBase) :=
      (R.toHomeomorph.toMeasurableEquiv.measurableSet_image).mpr measurableSet_funkFiberBase
    rw [← (R.measurePreserving).measure_preimage hm_img.nullMeasurableSet, hpre]
  rw [hvol_rot, volume_funkFiberBase, ← ENNReal.ofReal_inv_of_pos Real.pi_pos,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp [Real.pi_pos.ne']

/-- The `solution4Measure` of the long-chord preimage under `solution4Map` equals
$1 / 3 + \sqrt{3} / (2 \pi)$. -/
theorem solution4Measure_longGeometricChords :
    solution4Measure (solution4Map ⁻¹' longGeometricChords) =
      ENNReal.ofReal (1 / 3 + Real.sqrt 3 / (2 * Real.pi)) := by
  rw [solution4Measure, measurableEmbedding_solution4.comap_apply]
  let E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {q | q.1.1 ≠ q.2.1 ∧ Real.sqrt 3 * ‖q.2.1 - q.1.1‖ < -2 * inner ℝ q.1.1 (q.2.1 - q.1.1)}
  have himg : Subtype.val '' (solution4Map ⁻¹' longGeometricChords) = E := by
    ext q
    simp only [Set.mem_image, Set.mem_preimage, solution4Map,
      mkGeometricChord_mem_longGeometricChords_iff, E, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.2, (long_iff_dist_funkSecondPoint p.1.1.2 p.1.2.2 p.2).mp hp⟩
    · rintro ⟨hne, hlt⟩
      exact ⟨⟨q, hne⟩, (long_iff_dist_funkSecondPoint q.1.2 q.2.2 hne).mpr hlt, rfl⟩
  have hEm : MeasurableSet E := by
    have h1 : MeasurableSet {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 | q.1.1 ≠ q.2.1} :=
      measurableSet_solution4Space
    have h2 : MeasurableSet {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        Real.sqrt 3 * ‖q.2.1 - q.1.1‖ < -2 * inner ℝ q.1.1 (q.2.1 - q.1.1)} := by
      have hc1 : Continuous fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          Real.sqrt 3 * ‖q.2.1 - q.1.1‖ :=
        continuous_const.mul
          (((continuous_subtype_val.comp continuous_snd).sub
            (continuous_subtype_val.comp continuous_fst)).norm)
      have hc2 : Continuous fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          -2 * inner ℝ q.1.1 (q.2.1 - q.1.1) :=
        continuous_const.mul
          ((continuous_subtype_val.comp continuous_fst).inner
            ((continuous_subtype_val.comp continuous_snd).sub
              (continuous_subtype_val.comp continuous_fst)))
      exact (isOpen_lt hc1 hc2).measurableSet
    exact h1.inter h2
  rw [himg, Measure.prod_apply hEm]
  have hconst : (fun a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      closedDiscProbMeasure (Prod.mk a ⁻¹' E)) =
      fun _ ↦ ENNReal.ofReal (1 / 3 + Real.sqrt 3 / (2 * Real.pi)) := funext fun a ↦
    closedDiscProbMeasure_long_fiber a
  rw [hconst, lintegral_const, measure_univ, mul_one]

/-- Funkenbusch's disc-point chord model yields
$\mathrm{Pr}_{\mathrm{Be}} = 1 / 3 + \sqrt{3} / (2\pi)$. -/
theorem bertrandProb_solution4 :
    bertrandProb solution4Measure solution4Map = 1 / 3 + Real.sqrt 3 / (2 * Real.pi) := by
  rw [bertrandProb_def, solution4Measure_longGeometricChords,
    ENNReal.toReal_ofReal (by positivity)]

end Papers.arxiv_2211_06749
