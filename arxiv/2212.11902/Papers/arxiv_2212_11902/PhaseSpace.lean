module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Di Persio, Yuri Kondratiev, Viktorya
   Vardanyan, "Classical gases with singular densities", arXiv:2212.11902 (v3),
   https://arxiv.org/abs/2212.11902. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Punctured Velocity Space, Pinpointed Configurations, and Plato Space

This module constructs the foundational spaces of Section 2.1 of *Classical gases with singular
densities* (`arXiv:2212.11902v3`):

- `PuncturedEuclidean d`: the locally compact punctured velocity space `ℝ^d \ {0}` equipped with a
  proper metric inducing the subspace topology from `EuclideanSpace ℝ (Fin d)`, so bounded sets
  coincide with relatively compact sets.
- `PhaseSpace d`: the phase space `ℝ^d_0 × ℝ^d`.
- `ConfigSpace d`: the configuration space `Γ(ℝ^d_0 × ℝ^d) = PointConfig (PhaseSpace d)` with its
  vague topology and proof that the vague Borel σ-algebra equals the bounded-counting σ-algebra.
- `IsPinpointed`, `spatialSupport`, `velAt`, `localVelFunctional`, `IsPlatoConfig`, and
  `PlatoSpace d` (`Π(ℝ^d_0 × ℝ^d)`), including Borel measurability of `Γ_p` and `Π` and the
  standard Borel structure on `PlatoSpace d`.

## Main declarations

- `PuncturedEuclidean`, `PuncturedEuclidean.homeomorphSubtype`,
  `PuncturedEuclidean.isOpenEmbedding_val`, `PuncturedEuclidean.instProperSpace`,
  `PuncturedEuclidean.exists_norm_bounds_of_isCompact`.
- `PhaseSpace`, `ConfigSpace`, `vagueTopologyConfig`, `borel_vagueTopologyConfig_eq`.
- `IsPinpointed`, `measurableSet_isPinpointed`, `spatialSupport`, `localVelFunctional`,
  `measurable_localVelFunctional`, `IsPlatoConfig`, `measurableSet_isPlatoConfig`.
- `PlatoSpace`, `PlatoSpace.instTopologicalSpace`, `PlatoSpace.instBorelSpace`,
  `PlatoSpace.instStandardBorelSpace`, `PlatoSpace.velAt`, `PlatoSpace.window`,
  `PlatoSpace.insertPt`, `PlatoSpace.erasePt`.

## Source correspondence

- `main.tex` (`arXiv:2212.11902v3`, Section 2.1):
  - `PuncturedEuclidean`, `PhaseSpace`, `ConfigSpace`, `vagueTopologyConfig`: lines 234–241.
  - `IsPinpointed`, `measurableSet_isPinpointed`, `spatialSupport`: lines 243–254.
  - `localVelFunctional`, `IsPlatoConfig`, `PlatoSpace`: lines 259–269.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2212_11902

/-! ### 1. Punctured Euclidean velocity space `ℝ^d_0 = ℝ^d \ {0}` -/

section PuncturedEuclidean

/-- The punctured Euclidean velocity space `ℝ^d_0 = ℝ^d \ {0}` realized on
`EuclideanSpace ℝ (Fin d)`. -/
@[ext]
structure PuncturedEuclidean (d : ℕ) where
  /-- Underlying nonzero vector in `ℝ^d`. -/
  val : EuclideanSpace ℝ (Fin d)
  /-- Proof that the vector is nonzero. -/
  ne_zero : val ≠ 0

namespace PuncturedEuclidean

variable {d : ℕ}

/-- Every element of `PuncturedEuclidean d` has strictly positive Euclidean norm. -/
theorem norm_pos (v : PuncturedEuclidean d) : 0 < ‖v.val‖ :=
  norm_pos_iff.mpr v.ne_zero

/-- Every element of `PuncturedEuclidean d` has nonzero Euclidean norm. -/
theorem norm_ne_zero (v : PuncturedEuclidean d) : ‖v.val‖ ≠ 0 :=
  v.norm_pos.ne'

/-- Closed proper embedding `v ↦ (v, ‖v‖⁻¹)` of `ℝ^d_0` into `ℝ^d × ℝ`. -/
def toEmb (v : PuncturedEuclidean d) : EuclideanSpace ℝ (Fin d) × ℝ :=
  (v.val, ‖v.val‖⁻¹)

/-- Defining equation for `PuncturedEuclidean.toEmb`. -/
theorem toEmb_def (v : PuncturedEuclidean d) : toEmb v = (v.val, ‖v.val‖⁻¹) := (rfl)

/-- The embedding `v ↦ (v, ‖v‖⁻¹)` is injective. -/
theorem toEmb_injective : Injective (toEmb (d := d)) := fun _ _ h ↦
  PuncturedEuclidean.ext (congrArg Prod.fst h)

/-- Proper metric on `PuncturedEuclidean d` induced by the closed embedding `v ↦ (v, ‖v‖⁻¹)`
into `ℝ^d × ℝ`. Its topology is the subspace topology from `ℝ^d` and its bounded sets are the
relatively compact subsets of `ℝ^d_0`. -/
instance instMetricSpace : MetricSpace (PuncturedEuclidean d) :=
  MetricSpace.induced toEmb toEmb_injective inferInstance

/-- `toEmb` is an isometry into `ℝ^d × ℝ`. -/
theorem isometry_toEmb : Isometry (toEmb (d := d)) := fun _ _ ↦ rfl

/-- `toEmb` induces the topology on `PuncturedEuclidean d`. -/
theorem isInducing_toEmb : IsInducing (toEmb (d := d)) :=
  isometry_toEmb.isUniformInducing.isInducing

/-- Explicit distance formula on `PuncturedEuclidean d`. -/
theorem dist_eq (u v : PuncturedEuclidean d) :
    dist u v = max (dist u.val v.val) |‖u.val‖⁻¹ - ‖v.val‖⁻¹| := by
  change dist (toEmb u) (toEmb v) = _
  rw [Prod.dist_eq, Real.dist_eq, toEmb_def, toEmb_def]

/-- The image of `toEmb` is the closed hypersurface `{(x, t) ∈ ℝ^d × ℝ | ‖x‖ * t = 1}`. -/
theorem range_toEmb_eq :
    range (toEmb (d := d)) = {p : EuclideanSpace ℝ (Fin d) × ℝ | ‖p.1‖ * p.2 = 1} := by
  ext ⟨x, t⟩
  simp only [mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨v, h⟩
    have h1 : v.val = x := congrArg Prod.fst h
    have h2 : ‖v.val‖⁻¹ = t := congrArg Prod.snd h
    rw [← h1, ← h2, mul_inv_cancel₀ v.norm_ne_zero]
  · intro h
    have hx0 : ‖x‖ ≠ 0 := left_ne_zero_of_mul_eq_one h
    have hx : x ≠ 0 := norm_ne_zero_iff.mp hx0
    refine ⟨⟨x, hx⟩, Prod.ext rfl ?_⟩
    exact (eq_inv_of_mul_eq_one_right h).symm

/-- The image of `toEmb` is closed in `ℝ^d × ℝ`. -/
theorem isClosed_range_toEmb : IsClosed (range (toEmb (d := d))) := by
  rw [range_toEmb_eq]
  exact isClosed_eq (continuous_norm.comp continuous_fst |>.mul continuous_snd) continuous_const

/-- `PuncturedEuclidean d` is a proper metric space: closed balls are compact, so bounded sets
coincide with relatively compact subsets of `ℝ^d \ {0}`. -/
instance instProperSpace : ProperSpace (PuncturedEuclidean d) where
  isCompact_closedBall x r := by
    rw [isInducing_toEmb.isCompact_iff]
    have himg : toEmb '' Metric.closedBall x r =
        Metric.closedBall (toEmb x) r ∩ range (toEmb (d := d)) := by
      ext p
      simp only [mem_image, Metric.mem_closedBall, mem_inter_iff, mem_range]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨by simpa only [isometry_toEmb.dist_eq] using hy, y, rfl⟩
      · rintro ⟨hp, y, rfl⟩
        exact ⟨y, by simpa only [isometry_toEmb.dist_eq] using hp, rfl⟩
    rw [himg]
    exact (isCompact_closedBall (toEmb x) r).inter_right isClosed_range_toEmb

/-- `PuncturedEuclidean d` is second countable. -/
instance instSecondCountableTopology : SecondCountableTopology (PuncturedEuclidean d) :=
  isInducing_toEmb.secondCountableTopology

/-- Coercion `PuncturedEuclidean.val` into `ℝ^d` is continuous. -/
@[fun_prop]
theorem continuous_val : Continuous (PuncturedEuclidean.val (d := d)) :=
  continuous_fst.comp isometry_toEmb.continuous

/-- Homeomorphism between `PuncturedEuclidean d` and the subtype `{v : ℝ^d // v ≠ 0}`. -/
def homeomorphSubtype :
    PuncturedEuclidean d ≃ₜ {v : EuclideanSpace ℝ (Fin d) // v ≠ 0} where
  toFun v := ⟨v.val, v.ne_zero⟩
  invFun v := ⟨v.1, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_val.subtype_mk _
  continuous_invFun := by
    rw [isInducing_toEmb.continuous_iff]
    refine Continuous.prodMk continuous_subtype_val ?_
    exact (continuous_norm.comp continuous_subtype_val).inv₀
      (fun v ↦ norm_ne_zero_iff.mpr v.2)

/-- `PuncturedEuclidean.val` is an open embedding onto `ℝ^d \ {0}`. -/
theorem isOpenEmbedding_val : IsOpenEmbedding (PuncturedEuclidean.val (d := d)) := by
  have hsub : IsOpenEmbedding (Subtype.val : {v : EuclideanSpace ℝ (Fin d) // v ≠ 0} → _) :=
    isOpen_ne.isOpenEmbedding_subtypeVal
  simpa [Function.comp_def, homeomorphSubtype] using hsub.comp homeomorphSubtype.isOpenEmbedding

/-- Equip `PuncturedEuclidean d` with its Borel σ-algebra. -/
instance instMeasurableSpace : MeasurableSpace (PuncturedEuclidean d) :=
  borel (PuncturedEuclidean d)

/-- `PuncturedEuclidean d` is a Borel space. -/
instance instBorelSpace : BorelSpace (PuncturedEuclidean d) := ⟨rfl⟩

/-- `PuncturedEuclidean.val` is a measurable embedding into `ℝ^d`. -/
theorem measurableEmbedding_val : MeasurableEmbedding (PuncturedEuclidean.val (d := d)) :=
  isOpenEmbedding_val.measurableEmbedding

/-- `PuncturedEuclidean.val` is measurable. -/
@[fun_prop]
theorem measurable_val : Measurable (PuncturedEuclidean.val (d := d)) :=
  continuous_val.measurable

/-- Every compact subset of `ℝ^d_0` is bounded away from `0` and `∞`. -/
theorem exists_norm_bounds_of_isCompact {I : Set (PuncturedEuclidean d)} (hI : IsCompact I) :
    ∃ a b : ℝ, 0 < a ∧ ∀ v ∈ I, a ≤ ‖v.val‖ ∧ ‖v.val‖ ≤ b := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 1, zero_lt_one, fun _ h ↦ False.elim h⟩
  · have hc : ContinuousOn (fun v : PuncturedEuclidean d ↦ ‖v.val‖) I :=
      (continuous_norm.comp continuous_val).continuousOn
    obtain ⟨v₀, hv₀, hmin⟩ := hI.exists_isMinOn hne hc
    obtain ⟨v₁, hv₁, hmax⟩ := hI.exists_isMaxOn hne hc
    exact ⟨‖v₀.val‖, ‖v₁.val‖, v₀.norm_pos, fun v hv ↦ ⟨hmin hv, hmax hv⟩⟩

/-- Closed annuli `{v ∈ ℝ^d_0 | a ≤ ‖v‖ ≤ b}` (`0 < a`) are compact in `PuncturedEuclidean d`. -/
theorem isCompact_annulus {a b : ℝ} (ha : 0 < a) :
    IsCompact {v : PuncturedEuclidean d | a ≤ ‖v.val‖ ∧ ‖v.val‖ ≤ b} := by
  have hclosed : IsClosed {v : PuncturedEuclidean d | a ≤ ‖v.val‖ ∧ ‖v.val‖ ≤ b} :=
    (isClosed_le continuous_const (continuous_norm.comp continuous_val)).inter
      (isClosed_le (continuous_norm.comp continuous_val) continuous_const)
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨hclosed, ?_⟩
  have hsub : toEmb '' {v : PuncturedEuclidean d | a ≤ ‖v.val‖ ∧ ‖v.val‖ ≤ b} ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) b ×ˢ
        Metric.closedBall (0 : ℝ) a⁻¹ := by
    rintro _ ⟨v, ⟨hva, hvb⟩, rfl⟩
    rw [toEmb_def]
    refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hvb, ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr v.norm_pos)]
    exact inv_anti₀ ha hva
  have hbdd := (Metric.isBounded_closedBall.prod Metric.isBounded_closedBall).subset hsub
  rw [Metric.isBounded_iff] at hbdd ⊢
  obtain ⟨C, hC⟩ := hbdd
  exact ⟨C, fun u hu v hv ↦ by
    rw [← isometry_toEmb.dist_eq]
    exact hC (mem_image_of_mem toEmb hu) (mem_image_of_mem toEmb hv)⟩

/-- Characterization of bounded sets in `PuncturedEuclidean d` as relatively compact sets. -/
theorem isBounded_iff_isCompact_closure {s : Set (PuncturedEuclidean d)} :
    IsBounded s ↔ IsCompact (closure s) :=
  ⟨fun hs ↦ hs.isCompact_closure, fun hc ↦ hc.isBounded.subset subset_closure⟩

end PuncturedEuclidean

end PuncturedEuclidean

/-! ### 2. Phase space `ℝ^d_0 × ℝ^d` and configuration space `Γ(ℝ^d_0 × ℝ^d)` -/

section ConfigSpace

/-- The phase space `ℝ^d_0 × ℝ^d` of velocity-position pairs `(v, x)`. -/
abbrev PhaseSpace (d : ℕ) := PuncturedEuclidean d × EuclideanSpace ℝ (Fin d)

/-- The configuration space `Γ(ℝ^d_0 × ℝ^d)` of locally finite simple subsets of `ℝ^d_0 × ℝ^d`,
realized on the canonical carrier `ProbabilityTheory.PointConfig`. -/
abbrev ConfigSpace (d : ℕ) := PointConfig (PhaseSpace d)

/-- Embed a configuration `γ ∈ Γ(ℝ^d_0 × ℝ^d)` into the space of locally finite counting
measures `LocallyFiniteMeasure (PhaseSpace d)`. -/
def configToLocallyFiniteMeasure {d : ℕ} (γ : ConfigSpace d) :
    LocallyFiniteMeasure (PhaseSpace d) :=
  ⟨γ.toMeasure, inferInstance⟩

/-- Defining equation for `configToLocallyFiniteMeasure`. -/
theorem configToLocallyFiniteMeasure_def {d : ℕ} (γ : ConfigSpace d) :
    configToLocallyFiniteMeasure γ = ⟨γ.toMeasure, inferInstance⟩ := (rfl)

/-- `configToLocallyFiniteMeasure` is injective on `ConfigSpace d`. -/
theorem configToLocallyFiniteMeasure_injective {d : ℕ} :
    Injective (configToLocallyFiniteMeasure (d := d)) := fun γ₁ γ₂ h ↦ by
  have hm : γ₁.toMeasure = γ₂.toMeasure := congrArg LocallyFiniteMeasure.toMeasure h
  simpa [PointConfig.ofMeasure_toMeasure] using congrArg PointConfig.ofMeasure hm

/-- The vague topology on `Γ(ℝ^d_0 × ℝ^d)`, pulled back from the vague topology on
`LocallyFiniteMeasure (PhaseSpace d)`. -/
@[instance_reducible]
def vagueTopologyConfig (d : ℕ) : TopologicalSpace (ConfigSpace d) :=
  TopologicalSpace.induced configToLocallyFiniteMeasure inferInstance

/-- The Borel σ-algebra of the vague topology on `Γ(ℝ^d_0 × ℝ^d)` coincides with the canonical
bounded-counting σ-algebra `instMeasurableSpacePointConfig`. -/
theorem borel_vagueTopologyConfig_eq (d : ℕ) :
    @borel (ConfigSpace d) (vagueTopologyConfig d) =
      (inferInstance : MeasurableSpace (ConfigSpace d)) := by
  rw [vagueTopologyConfig, borel_comap, LocallyFiniteMeasure.borel_eq_comap_toMeasure,
    MeasurableSpace.comap_comp]
  exact (eq_comap_toMeasure_instMeasurableSpacePointConfig (S := PhaseSpace d)).symm

/-- Every configuration in `Γ(ℝ^d_0 × ℝ^d)` has at most countably many points. -/
theorem countable_pts_config {d : ℕ} (γ : ConfigSpace d) : γ.pts.Countable := by
  by_cases hne : Nonempty (PhaseSpace d)
  · obtain ⟨p₀⟩ := hne
    have hcov : γ.pts = ⋃ k : ℕ, γ.pts ∩ Metric.closedBall p₀ k := by
      ext p; simp only [mem_iUnion, mem_inter_iff]
      refine ⟨fun hp ↦ ?_, fun ⟨_, hp, _⟩ ↦ hp⟩
      obtain ⟨k, hk⟩ := exists_nat_ge (dist p p₀)
      exact ⟨k, hp, Metric.mem_closedBall.mpr hk⟩
    rw [hcov]
    exact countable_iUnion fun k ↦ (γ.finite_inter Metric.isBounded_closedBall).countable
  · have : IsEmpty (PhaseSpace d) := not_nonempty_iff.mp hne
    exact Set.to_countable _

end ConfigSpace

/-! ### 3. Pinpointed configurations `Γ_p`, local velocity functional `V_Λ`, and Plato space `Π` -/

section PlatoSpace

/-- A configuration `γ ∈ Γ(ℝ^d_0 × ℝ^d)` is **pinpointed** if each spatial position `x ∈ ℝ^d`
carries at most one velocity `v ∈ ℝ^d_0`. -/
def IsPinpointed {d : ℕ} (γ : ConfigSpace d) : Prop :=
  ∀ ⦃p₁⦄, p₁ ∈ γ.pts → ∀ ⦃p₂⦄, p₂ ∈ γ.pts → p₁.2 = p₂.2 → p₁.1 = p₂.1

/-- Characterization of `IsPinpointed`. -/
@[grind =]
theorem isPinpointed_iff {d : ℕ} {γ : ConfigSpace d} :
    IsPinpointed γ ↔ ∀ ⦃p₁⦄, p₁ ∈ γ.pts → ∀ ⦃p₂⦄, p₂ ∈ γ.pts → p₁.2 = p₂.2 → p₁.1 = p₂.1 :=
  Iff.rfl

/-- The empty configuration is pinpointed. -/
@[simp]
theorem isPinpointed_empty (d : ℕ) : IsPinpointed (PointConfig.empty : ConfigSpace d) :=
  fun _ h ↦ by simp at h

/-- Subconfigurations of a pinpointed configuration remain pinpointed. -/
theorem IsPinpointed.subset {d : ℕ} {γ₁ γ₂ : ConfigSpace d} (h : IsPinpointed γ₂)
    (hsub : γ₁.pts ⊆ γ₂.pts) : IsPinpointed γ₁ :=
  fun _ hp₁ _ hp₂ hx ↦ h (hsub hp₁) (hsub hp₂) hx

/-- Window restriction preserves pinpointedness. -/
theorem IsPinpointed.window {d : ℕ} {γ : ConfigSpace d} (h : IsPinpointed γ)
    (Λ : Set (PhaseSpace d)) : IsPinpointed (γ.window Λ) :=
  h.subset (by simp)

/-- Single-point deletion preserves pinpointedness. -/
theorem IsPinpointed.erasePt {d : ℕ} {γ : ConfigSpace d} (h : IsPinpointed γ)
    (p : PhaseSpace d) : IsPinpointed (γ.erasePt p) :=
  h.subset (by simp [sdiff_subset])

/-- Spatial projection `τ(γ) = {x ∈ ℝ^d | ∃ v, (v, x) ∈ γ}` of a configuration. -/
def spatialSupport {d : ℕ} (γ : ConfigSpace d) : Set (EuclideanSpace ℝ (Fin d)) :=
  Prod.snd '' γ.pts

/-- Defining equation for `spatialSupport`. -/
theorem spatialSupport_def {d : ℕ} (γ : ConfigSpace d) :
    spatialSupport γ = Prod.snd '' γ.pts := (rfl)

/-- Membership characterization of `spatialSupport`. -/
@[simp, grind =]
theorem mem_spatialSupport {d : ℕ} {γ : ConfigSpace d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ spatialSupport γ ↔ ∃ v : PuncturedEuclidean d, (v, x) ∈ γ.pts := by
  simp [spatialSupport_def]

/-- `spatialSupport` of the empty configuration is empty. -/
@[simp, grind =]
theorem spatialSupport_empty (d : ℕ) :
    spatialSupport (PointConfig.empty : ConfigSpace d) = ∅ := by
  simp [spatialSupport_def]

private lemma not_isPinpointed_iff_countable {d : ℕ} (γ : ConfigSpace d) :
    ¬ IsPinpointed γ ↔
      ∃ (U₁ U₂ : countableBasis (PuncturedEuclidean d)),
        Disjoint (U₁ : Set (PuncturedEuclidean d)) (U₂ : Set (PuncturedEuclidean d)) ∧
        IsBounded (U₁ : Set (PuncturedEuclidean d)) ∧
        IsBounded (U₂ : Set (PuncturedEuclidean d)) ∧
        ∃ R : ℕ, ∀ k : ℕ, ∃ B : countableBasis (EuclideanSpace ℝ (Fin d)),
          IsBounded (B : Set (EuclideanSpace ℝ (Fin d))) ∧
          (B : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.closedBall 0 (R + 1) ∧
          Metric.diam (B : Set (EuclideanSpace ℝ (Fin d))) ≤ (k + 1 : ℝ)⁻¹ ∧
          0 < (γ.pts ∩ ((U₁ : Set _) ×ˢ (B : Set _))).ncard ∧
          0 < (γ.pts ∩ ((U₂ : Set _) ×ˢ (B : Set _))).ncard := by
  constructor
  · intro hnot
    rw [isPinpointed_iff] at hnot
    push Not at hnot
    obtain ⟨⟨v₁, x₁⟩, hp₁, ⟨v₂, x₂⟩, hp₂, hx, hv⟩ := hnot
    dsimp only at hx hv
    subst hx
    obtain ⟨V₁, V₂, hV₁o, hV₂o, hv₁V₁, hv₂V₂, hdisjV⟩ := t2_separation hv
    obtain ⟨U₁, hU₁b, hv₁U₁, hU₁sub⟩ :=
      (isBasis_countableBasis (PuncturedEuclidean d)).mem_nhds_iff.mp
        ((hV₁o.inter Metric.isOpen_ball).mem_nhds ⟨hv₁V₁, Metric.mem_ball_self zero_lt_one⟩)
    obtain ⟨U₂, hU₂b, hv₂U₂, hU₂sub⟩ :=
      (isBasis_countableBasis (PuncturedEuclidean d)).mem_nhds_iff.mp
        ((hV₂o.inter Metric.isOpen_ball).mem_nhds ⟨hv₂V₂, Metric.mem_ball_self zero_lt_one⟩)
    have hU₁bdd : IsBounded U₁ := Metric.isBounded_ball.subset (hU₁sub.trans inter_subset_right)
    have hU₂bdd : IsBounded U₂ := Metric.isBounded_ball.subset (hU₂sub.trans inter_subset_right)
    have hUdisj : Disjoint U₁ U₂ :=
      hdisjV.mono (hU₁sub.trans inter_subset_left) (hU₂sub.trans inter_subset_left)
    obtain ⟨R, hR⟩ := exists_nat_ge ‖x₁‖
    refine ⟨⟨U₁, hU₁b⟩, ⟨U₂, hU₂b⟩, hUdisj, hU₁bdd, hU₂bdd, R, fun k ↦ ?_⟩
    have hr : (0 : ℝ) < (2 * (k + 1 : ℝ))⁻¹ := by positivity
    let r := min (1 : ℝ) (2 * (k + 1 : ℝ))⁻¹
    have hr_pos : 0 < r := lt_min zero_lt_one hr
    obtain ⟨B, hBb, hx₁B, hBsub⟩ :=
      (isBasis_countableBasis (EuclideanSpace ℝ (Fin d))).mem_nhds_iff.mp
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))
    have hBbdd : IsBounded B := Metric.isBounded_ball.subset hBsub
    have hBball : B ⊆ Metric.closedBall 0 (R + 1) := fun y hy ↦ by
      have h1 : dist y x₁ < r := hBsub hy
      have h2 : dist y x₁ < 1 := h1.trans_le (min_le_left _ _)
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖y‖ = ‖(y - x₁) + x₁‖ := by abel_nf
        _ ≤ ‖y - x₁‖ + ‖x₁‖ := norm_add_le _ _
        _ = dist y x₁ + ‖x₁‖ := by rw [dist_eq_norm]
        _ ≤ 1 + R := by linarith
        _ = R + 1 := add_comm _ _
    have hBdiam : Metric.diam B ≤ (k + 1 : ℝ)⁻¹ := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) fun y hy z hz ↦ ?_
      have hy1 : dist y x₁ < (2 * (k + 1 : ℝ))⁻¹ := (hBsub hy).trans_le (min_le_right _ _)
      have hz1 : dist z x₁ < (2 * (k + 1 : ℝ))⁻¹ := (hBsub hz).trans_le (min_le_right _ _)
      have hsum : (2 * (k + 1 : ℝ))⁻¹ + (2 * (k + 1 : ℝ))⁻¹ = (k + 1 : ℝ)⁻¹ := by
        have hkpos : (k + 1 : ℝ) ≠ 0 := by positivity
        field_simp
        ring
      calc dist y z ≤ dist y x₁ + dist x₁ z := dist_triangle y x₁ z
        _ = dist y x₁ + dist z x₁ := by rw [dist_comm x₁ z]
        _ ≤ (2 * (k + 1 : ℝ))⁻¹ + (2 * (k + 1 : ℝ))⁻¹ := by linarith
        _ = (k + 1 : ℝ)⁻¹ := hsum
    refine ⟨⟨B, hBb⟩, hBbdd, hBball, hBdiam, ?_, ?_⟩
    · exact (Set.ncard_pos (γ.finite_inter (hU₁bdd.prod hBbdd))).mpr
        ⟨(v₁, x₁), hp₁, hv₁U₁, hx₁B⟩
    · exact (Set.ncard_pos (γ.finite_inter (hU₂bdd.prod hBbdd))).mpr
        ⟨(v₂, x₁), hp₂, hv₂U₂, hx₁B⟩
  · rintro ⟨U₁, U₂, hdisj, hU₁bdd, hU₂bdd, R, hk⟩ hpin
    have hstep : ∀ k : ℕ, ∃ p₁ ∈ γ.pts ∩ ((U₁ : Set _) ×ˢ Metric.closedBall 0 (R + 1)),
        ∃ p₂ ∈ γ.pts ∩ ((U₂ : Set _) ×ˢ Metric.closedBall 0 (R + 1)),
        dist p₁.2 p₂.2 ≤ (k + 1 : ℝ)⁻¹ := fun k ↦ by
      obtain ⟨B, hBbdd, hBball, hBdiam, h1, h2⟩ := hk k
      obtain ⟨p₁, hp₁γ, hp₁U, hp₁B⟩ :=
        (Set.ncard_pos (γ.finite_inter (hU₁bdd.prod hBbdd))).mp h1
      obtain ⟨p₂, hp₂γ, hp₂U, hp₂B⟩ :=
        (Set.ncard_pos (γ.finite_inter (hU₂bdd.prod hBbdd))).mp h2
      exact ⟨p₁, ⟨hp₁γ, hp₁U, hBball hp₁B⟩, p₂, ⟨hp₂γ, hp₂U, hBball hp₂B⟩,
        (Metric.dist_le_diam_of_mem hBbdd hp₁B hp₂B).trans hBdiam⟩
    choose p₁ hp₁ p₂ hp₂ hdist using hstep
    let S₁ := γ.pts ∩ ((U₁ : Set _) ×ˢ Metric.closedBall 0 (R + 1))
    let S₂ := γ.pts ∩ ((U₂ : Set _) ×ˢ Metric.closedBall 0 (R + 1))
    have hSfin : (S₁ ×ˢ S₂).Finite :=
      (γ.finite_inter (hU₁bdd.prod Metric.isBounded_closedBall)).prod
        (γ.finite_inter (hU₂bdd.prod Metric.isBounded_closedBall))
    let : Finite ↥(S₁ ×ˢ S₂) := hSfin.to_subtype
    obtain ⟨⟨⟨q₁, q₂⟩, hqmem⟩, hinf⟩ :=
      Finite.exists_infinite_fiber (f := fun k : ℕ ↦ (⟨(p₁ k, p₂ k), hp₁ k, hp₂ k⟩ : ↥(S₁ ×ˢ S₂)))
    have hdist0 : dist q₁.2 q₂.2 = 0 := by
      refine le_antisymm ?_ dist_nonneg
      by_contra hpos
      push Not at hpos
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
      have hfin : {k : ℕ | k < N}.Finite := finite_lt_nat N
      obtain ⟨k, hkfib, hkge⟩ := ((Set.infinite_coe_iff.mp hinf).sdiff hfin).nonempty
      simp only [mem_preimage, mem_singleton_iff] at hkfib
      have hpair : (p₁ k, p₂ k) = (q₁, q₂) := congrArg Subtype.val hkfib
      have hkN : N ≤ k := not_lt.mp hkge
      have hd := hdist k
      rw [(Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2] at hd
      have hle : (k + 1 : ℝ)⁻¹ ≤ (N + 1 : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hkN 1)
      have h1 : (N + 1 : ℝ)⁻¹ < dist q₁.2 q₂.2 := by simpa [one_div] using hN
      linarith
    have hx : q₁.2 = q₂.2 := dist_eq_zero.mp hdist0
    have hv : q₁.1 = q₂.1 := hpin hqmem.1.1 hqmem.2.1 hx
    exact disjoint_left.mp hdisj hqmem.1.2.1 (hv ▸ hqmem.2.2.1)

/-- The set `Γ_p(ℝ^d_0 × ℝ^d)` of pinpointed configurations is Borel measurable in
`Γ(ℝ^d_0 × ℝ^d)`. -/
theorem measurableSet_isPinpointed (d : ℕ) :
    MeasurableSet {γ : ConfigSpace d | IsPinpointed γ} := by
  have : Countable (countableBasis (PuncturedEuclidean d)) :=
    (countable_countableBasis _).to_subtype
  have : Countable (countableBasis (EuclideanSpace ℝ (Fin d))) :=
    (countable_countableBasis _).to_subtype
  rw [← MeasurableSet.compl_iff]
  have hcompl : {γ : ConfigSpace d | IsPinpointed γ}ᶜ =
      ⋃ (U₁ : countableBasis (PuncturedEuclidean d))
        (U₂ : countableBasis (PuncturedEuclidean d))
        (_ : Disjoint (U₁ : Set (PuncturedEuclidean d)) (U₂ : Set (PuncturedEuclidean d)))
        (hU₁ : IsBounded (U₁ : Set (PuncturedEuclidean d)))
        (hU₂ : IsBounded (U₂ : Set (PuncturedEuclidean d)))
        (R : ℕ),
        ⋂ (k : ℕ),
          ⋃ (B : countableBasis (EuclideanSpace ℝ (Fin d)))
            (hB : IsBounded (B : Set (EuclideanSpace ℝ (Fin d))))
            (_ : (B : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.closedBall 0 (R + 1))
            (_ : Metric.diam (B : Set (EuclideanSpace ℝ (Fin d))) ≤ (k + 1 : ℝ)⁻¹),
            ({γ : ConfigSpace d | 0 < (γ.pts ∩ ((U₁ : Set _) ×ˢ (B : Set _))).ncard} ∩
              {γ : ConfigSpace d | 0 < (γ.pts ∩ ((U₂ : Set _) ×ˢ (B : Set _))).ncard}) := by
    ext γ
    simp only [mem_compl_iff, mem_ofPred_eq, not_isPinpointed_iff_countable, mem_iUnion, mem_iInter,
      mem_inter_iff, exists_prop]
  rw [hcompl]
  refine MeasurableSet.iUnion fun U₁ ↦ MeasurableSet.iUnion fun U₂ ↦
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun hU₁ ↦
    MeasurableSet.iUnion fun hU₂ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun B ↦
    MeasurableSet.iUnion fun hB ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iUnion fun _ ↦ ?_
  have hmU₁ : MeasurableSet (U₁ : Set (PuncturedEuclidean d)) :=
    (isOpen_of_mem_countableBasis U₁.2).measurableSet
  have hmU₂ : MeasurableSet (U₂ : Set (PuncturedEuclidean d)) :=
    (isOpen_of_mem_countableBasis U₂.2).measurableSet
  have hmB : MeasurableSet (B : Set (EuclideanSpace ℝ (Fin d))) :=
    (isOpen_of_mem_countableBasis B.2).measurableSet
  exact (measurableSet_lt measurable_const
      (measurable_ncard_inter_of_isBounded (hU₁.prod hB) (hmU₁.prod hmB))).inter
    (measurableSet_lt measurable_const
      (measurable_ncard_inter_of_isBounded (hU₂.prod hB) (hmU₂.prod hmB)))

/-- The local velocity functional `V_Λ(γ) = ∑_{(v,x) ∈ γ, x ∈ Λ} ‖v‖ ∈ [0, ∞]`. -/
def localVelFunctional {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) (γ : ConfigSpace d) : ℝ≥0∞ :=
  ∑' p : γ.pts, Λ.indicator (fun _ ↦ (‖p.1.1.val‖₊ : ℝ≥0∞)) p.1.2

/-- Defining equation for `localVelFunctional`. -/
theorem localVelFunctional_def {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) (γ : ConfigSpace d) :
    localVelFunctional Λ γ =
      ∑' p : γ.pts, Λ.indicator (fun _ ↦ (‖p.1.1.val‖₊ : ℝ≥0∞)) p.1.2 := (rfl)

/-- `localVelFunctional Λ γ` equals the counting-measure Lebesgue integral of `‖v‖ · 1_Λ(x)`. -/
theorem localVelFunctional_eq_lintegral {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : MeasurableSet Λ) (γ : ConfigSpace d) :
    localVelFunctional Λ γ =
      ∫⁻ p : PhaseSpace d, Λ.indicator (fun _ ↦ (‖p.1.val‖₊ : ℝ≥0∞)) p.2 ∂γ.toMeasure := by
  have hm : Measurable (fun p : PhaseSpace d ↦ Λ.indicator (fun _ ↦ (‖p.1.val‖₊ : ℝ≥0∞)) p.2) := by
    have heq : (fun p : PhaseSpace d ↦ Λ.indicator (fun _ ↦ (‖p.1.val‖₊ : ℝ≥0∞)) p.2) =
        (univ ×ˢ Λ).indicator (fun p : PhaseSpace d ↦ (‖p.1.val‖₊ : ℝ≥0∞)) := by
      ext ⟨v, x⟩; by_cases hx : x ∈ Λ <;> simp [hx]
    rw [heq]
    have hnorm : Measurable (fun p : PhaseSpace d ↦ (‖p.1.val‖₊ : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp
        (continuous_nnNorm.comp (PuncturedEuclidean.continuous_val.comp continuous_fst)).measurable
    exact hnorm.indicator (MeasurableSet.univ.prod hΛ)
  rw [γ.lintegral_toMeasure hm, localVelFunctional_def]

/-- Monotonicity of `localVelFunctional` in the spatial region `Λ`. -/
theorem localVelFunctional_mono {d : ℕ} {Λ₁ Λ₂ : Set (EuclideanSpace ℝ (Fin d))} (h : Λ₁ ⊆ Λ₂)
    (γ : ConfigSpace d) : localVelFunctional Λ₁ γ ≤ localVelFunctional Λ₂ γ := by
  refine tsum_le_tsum fun p ↦ ?_
  by_cases hp : p.1.2 ∈ Λ₁
  · simp [hp, h hp]
  · simp [hp]

/-- For every Borel set `Λ ⊆ ℝ^d`, `γ ↦ V_Λ(γ)` is measurable on `Γ(ℝ^d_0 × ℝ^d)`. -/
@[fun_prop]
theorem measurable_localVelFunctional {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : MeasurableSet Λ) : Measurable (localVelFunctional Λ : ConfigSpace d → ℝ≥0∞) := by
  have heq : (localVelFunctional Λ : ConfigSpace d → ℝ≥0∞) =
      fun γ ↦ ∫⁻ p : PhaseSpace d,
        (univ ×ˢ Λ).indicator (fun p : PhaseSpace d ↦ (‖p.1.val‖₊ : ℝ≥0∞)) p ∂γ.toMeasure := by
    ext γ
    rw [localVelFunctional_eq_lintegral hΛ]
    refine lintegral_congr fun ⟨v, x⟩ ↦ ?_
    by_cases hx : x ∈ Λ <;> simp [hx]
  rw [heq]
  have hnorm : Measurable (fun p : PhaseSpace d ↦ (‖p.1.val‖₊ : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp
      (continuous_nnNorm.comp (PuncturedEuclidean.continuous_val.comp continuous_fst)).measurable
  have hf : Measurable ((univ ×ˢ Λ).indicator fun p : PhaseSpace d ↦ (‖p.1.val‖₊ : ℝ≥0∞)) :=
    hnorm.indicator (MeasurableSet.univ.prod hΛ)
  exact (Measure.measurable_lintegral hf).comp PointConfig.measurable_toMeasure

/-- Membership predicate for the Plato space `Π(ℝ^d_0 × ℝ^d)`: pinpointed configurations whose
total velocity norm in every compact spatial region `Λ ⊆ ℝ^d` is finite. -/
def IsPlatoConfig {d : ℕ} (γ : ConfigSpace d) : Prop :=
  IsPinpointed γ ∧ ∀ Λ : Set (EuclideanSpace ℝ (Fin d)), IsCompact Λ → localVelFunctional Λ γ < ⊤

/-- Characterization of `IsPlatoConfig` via compact spatial sets. -/
@[grind =]
theorem isPlatoConfig_iff {d : ℕ} {γ : ConfigSpace d} :
    IsPlatoConfig γ ↔
      IsPinpointed γ ∧
        ∀ Λ : Set (EuclideanSpace ℝ (Fin d)), IsCompact Λ → localVelFunctional Λ γ < ⊤ :=
  Iff.rfl

/-- Characterization of `IsPlatoConfig` via centered closed integer balls `closedBall 0 k`. -/
theorem isPlatoConfig_iff_closedBall {d : ℕ} {γ : ConfigSpace d} :
    IsPlatoConfig γ ↔
      IsPinpointed γ ∧ ∀ k : ℕ, localVelFunctional (Metric.closedBall 0 k) γ < ⊤ := by
  refine ⟨fun ⟨hp, hV⟩ ↦ ⟨hp, fun k ↦ hV _ (isCompact_closedBall 0 k)⟩, fun ⟨hp, hV⟩ ↦ ⟨hp, ?_⟩⟩
  intro Λ hΛ
  obtain ⟨r, hr⟩ := hΛ.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  obtain ⟨k, hk⟩ := exists_nat_ge r
  exact (localVelFunctional_mono (hr.trans (Metric.closedBall_subset_closedBall hk)) γ).trans_lt
    (hV k)

/-- Characterization of `IsPlatoConfig` via bounded spatial sets (`ℬ_c(ℝ^d)`). -/
theorem isPlatoConfig_iff_isBounded {d : ℕ} {γ : ConfigSpace d} :
    IsPlatoConfig γ ↔
      IsPinpointed γ ∧
        ∀ Λ : Set (EuclideanSpace ℝ (Fin d)), IsBounded Λ → localVelFunctional Λ γ < ⊤ := by
  refine ⟨fun ⟨hp, hV⟩ ↦ ⟨hp, fun Λ hΛ ↦
    (localVelFunctional_mono subset_closure γ).trans_lt (hV _ hΛ.isCompact_closure)⟩,
    fun ⟨hp, hV⟩ ↦ ⟨hp, fun Λ hΛ ↦ hV Λ hΛ.isBounded⟩⟩

/-- The empty configuration belongs to the Plato space. -/
@[simp]
theorem isPlatoConfig_empty (d : ℕ) : IsPlatoConfig (PointConfig.empty : ConfigSpace d) :=
  ⟨isPinpointed_empty d, fun _ _ ↦ by simp [localVelFunctional_def]⟩

/-- Every subconfiguration of a Plato configuration is a Plato configuration. -/
theorem IsPlatoConfig.subset {d : ℕ} {γ₁ γ₂ : ConfigSpace d} (h : IsPlatoConfig γ₂)
    (hsub : γ₁.pts ⊆ γ₂.pts) : IsPlatoConfig γ₁ := by
  refine ⟨h.1.subset hsub, fun Λ hΛ ↦ ?_⟩
  have hle : localVelFunctional Λ γ₁ ≤ localVelFunctional Λ γ₂ := by
    rw [localVelFunctional_def, localVelFunctional_def]
    let ι : γ₁.pts → γ₂.pts := fun p ↦ ⟨p.1, hsub p.2⟩
    have hinj : Injective ι := fun _ _ heq ↦
      Subtype.ext (congrArg (Subtype.val : γ₂.pts → PhaseSpace d) heq)
    exact tsum_comp_le_tsum_of_injective hinj
      (fun p : γ₂.pts ↦ Λ.indicator (fun _ ↦ (‖p.1.1.val‖₊ : ℝ≥0∞)) p.1.2)
  exact hle.trans_lt (h.2 Λ hΛ)

/-- Every finite pinpointed configuration belongs to the Plato space. -/
theorem isPlatoConfig_of_finite {d : ℕ} {γ : ConfigSpace d} (hp : IsPinpointed γ)
    (hfin : γ.pts.Finite) : IsPlatoConfig γ := by
  refine ⟨hp, fun Λ _ ↦ ?_⟩
  rw [localVelFunctional_def]
  let : Fintype γ.pts := hfin.fintype
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun p _ ↦ by
    by_cases hmem : p.1.2 ∈ Λ <;> simp [hmem]

/-- The Plato space `Π(ℝ^d_0 × ℝ^d)` is a Borel measurable subset of `Γ(ℝ^d_0 × ℝ^d)`. -/
theorem measurableSet_isPlatoConfig (d : ℕ) :
    MeasurableSet {γ : ConfigSpace d | IsPlatoConfig γ} := by
  have heq : {γ : ConfigSpace d | IsPlatoConfig γ} =
      {γ : ConfigSpace d | IsPinpointed γ} ∩
        ⋂ k : ℕ, {γ : ConfigSpace d | localVelFunctional (Metric.closedBall 0 k) γ < ⊤} := by
    ext γ; simp [isPlatoConfig_iff_closedBall]
  rw [heq]
  exact (measurableSet_isPinpointed d).inter (MeasurableSet.iInter fun k ↦
    measurableSet_lt (measurable_localVelFunctional measurableSet_closedBall) measurable_const)

/-- The **Plato space** `Π(ℝ^d_0 × ℝ^d)` of pinpointed configurations with finite total velocity
in every compact spatial subset of `ℝ^d`. -/
@[ext]
structure PlatoSpace (d : ℕ) where
  /-- Underlying locally finite configuration in `Γ(ℝ^d_0 × ℝ^d)`. -/
  toConfig : ConfigSpace d
  /-- Proof that `toConfig` is pinpointed and has finite local velocity on compact sets. -/
  isPlato : IsPlatoConfig toConfig

namespace PlatoSpace

variable {d : ℕ}

/-- Coercion from `PlatoSpace d` to `ConfigSpace d` is injective. -/
theorem toConfig_injective : Injective (PlatoSpace.toConfig (d := d)) := fun _ _ h ↦
  PlatoSpace.ext h

/-- The underlying point set `γ.pts ⊆ ℝ^d_0 × ℝ^d` of a Plato configuration. -/
def pts (γ : PlatoSpace d) : Set (PhaseSpace d) := γ.toConfig.pts

/-- Defining equation for `PlatoSpace.pts`. -/
theorem pts_def (γ : PlatoSpace d) : γ.pts = γ.toConfig.pts := (rfl)

/-- Extensionality for `PlatoSpace d` via underlying point sets. -/
theorem ext_pts {γ₁ γ₂ : PlatoSpace d} (h : γ₁.pts = γ₂.pts) : γ₁ = γ₂ :=
  PlatoSpace.ext (PointConfig.ext h)

/-- Every Plato configuration is pinpointed. -/
theorem isPinpointed (γ : PlatoSpace d) : IsPinpointed γ.toConfig := γ.isPlato.1

/-- Spatial projection `τ(γ) ⊆ ℝ^d` of a Plato configuration. -/
def spatialSupport (γ : PlatoSpace d) : Set (EuclideanSpace ℝ (Fin d)) :=
  Papers.arxiv_2212_11902.spatialSupport γ.toConfig

/-- Defining equation for `PlatoSpace.spatialSupport`. -/
theorem spatialSupport_def (γ : PlatoSpace d) :
    γ.spatialSupport = Prod.snd '' γ.pts := (rfl)

/-- Membership in `γ.spatialSupport`. -/
@[simp, grind =]
theorem mem_spatialSupport {γ : PlatoSpace d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ γ.spatialSupport ↔ ∃ v : PuncturedEuclidean d, (v, x) ∈ γ.pts := by
  simp [spatialSupport_def]

/-- The local velocity functional `V_Λ(γ)` on a Plato configuration. -/
def localVel (Λ : Set (EuclideanSpace ℝ (Fin d))) (γ : PlatoSpace d) : ℝ≥0∞ :=
  localVelFunctional Λ γ.toConfig

/-- On every compact spatial set `Λ`, `V_Λ(γ) < ⊤`. -/
theorem localVel_lt_top (γ : PlatoSpace d) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsCompact Λ) : γ.localVel Λ < ⊤ :=
  γ.isPlato.2 Λ hΛ

/-- On every bounded spatial set `Λ`, `V_Λ(γ) < ⊤`. -/
theorem localVel_lt_top_of_isBounded (γ : PlatoSpace d) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsBounded Λ) : γ.localVel Λ < ⊤ :=
  (isPlatoConfig_iff_isBounded.mp γ.isPlato).2 Λ hΛ

/-- The velocity vector `v_x ∈ ℝ^d` at spatial position `x` in `γ` (`0` if `x ∉ τ(γ)`). -/
def velAt (γ : PlatoSpace d) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ v : PuncturedEuclidean d, (v, x) ∈ γ.pts then h.choose.val else 0

/-- Defining equation for `PlatoSpace.velAt`. -/
theorem velAt_def (γ : PlatoSpace d) (x : EuclideanSpace ℝ (Fin d)) :
    γ.velAt x = by
      classical
      exact if h : ∃ v : PuncturedEuclidean d, (v, x) ∈ γ.pts then h.choose.val else 0 := (rfl)

/-- If `(v, x) ∈ γ.pts`, then `γ.velAt x = v.val`. -/
theorem velAt_eq_of_mem {γ : PlatoSpace d} {v : PuncturedEuclidean d}
    {x : EuclideanSpace ℝ (Fin d)} (h : (v, x) ∈ γ.pts) : γ.velAt x = v.val := by
  classical
  have hex : ∃ w : PuncturedEuclidean d, (w, x) ∈ γ.pts := ⟨v, h⟩
  rw [velAt_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact congrArg PuncturedEuclidean.val (γ.isPinpointed hex.choose_spec h rfl)

/-- If `x ∉ τ(γ)`, then `γ.velAt x = 0`. -/
theorem velAt_eq_zero_of_notMem {γ : PlatoSpace d} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ γ.spatialSupport) : γ.velAt x = 0 := by
  classical
  have hnot : ¬ ∃ w : PuncturedEuclidean d, (w, x) ∈ γ.pts := by
    simpa [mem_spatialSupport] using hx
  rw [velAt_def, dite_eq_right_of_eq_false (eq_false hnot)]

/-- `γ.velAt x ≠ 0` if and only if `x ∈ τ(γ)`. -/
theorem velAt_ne_zero_iff {γ : PlatoSpace d} {x : EuclideanSpace ℝ (Fin d)} :
    γ.velAt x ≠ 0 ↔ x ∈ γ.spatialSupport := by
  constructor
  · intro hne
    by_contra hx
    exact hne (velAt_eq_zero_of_notMem hx)
  · intro hx
    obtain ⟨v, hv⟩ := mem_spatialSupport.mp hx
    rw [velAt_eq_of_mem hv]
    exact v.ne_zero

/-- The punctured velocity `v_x ∈ ℝ^d_0` at `x ∈ τ(γ)`. -/
def velAtPunctured (γ : PlatoSpace d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ γ.spatialSupport) : PuncturedEuclidean d :=
  ⟨γ.velAt x, velAt_ne_zero_iff.mpr hx⟩

/-- For `x ∈ τ(γ)`, `(γ.velAtPunctured hx, x) ∈ γ.pts`. -/
theorem velAtPunctured_mem (γ : PlatoSpace d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ γ.spatialSupport) : (γ.velAtPunctured hx, x) ∈ γ.pts := by
  obtain ⟨v, hv⟩ := mem_spatialSupport.mp hx
  have heq : γ.velAtPunctured hx = v := PuncturedEuclidean.ext (velAt_eq_of_mem hv)
  rwa [heq]

/-- Bijection between `γ.pts` and `γ.spatialSupport` via `(v, x) ↦ x`. -/
def ptsEquivSpatialSupport (γ : PlatoSpace d) : γ.pts ≃ γ.spatialSupport where
  toFun p := ⟨p.1.2, mem_spatialSupport.mpr ⟨p.1.1, p.2⟩⟩
  invFun x := ⟨(γ.velAtPunctured x.2, x.1), γ.velAtPunctured_mem x.2⟩
  left_inv p := Subtype.ext (Prod.ext (PuncturedEuclidean.ext (velAt_eq_of_mem p.2)) rfl)
  right_inv _ := rfl

/-- Every Plato configuration has at most countably many points. -/
theorem countable_pts (γ : PlatoSpace d) : γ.pts.Countable :=
  countable_pts_config γ.toConfig

/-- Every Plato configuration has at most countable spatial support `τ(γ)`. -/
theorem countable_spatialSupport (γ : PlatoSpace d) : γ.spatialSupport.Countable :=
  γ.countable_pts.image Prod.snd

/-- The empty Plato configuration. -/
def empty : PlatoSpace d := ⟨PointConfig.empty, isPlatoConfig_empty d⟩

/-- Defining equation for `PlatoSpace.empty`. -/
theorem empty_def : (empty : PlatoSpace d) = ⟨PointConfig.empty, isPlatoConfig_empty d⟩ := (rfl)

@[simp, grind =]
theorem toConfig_empty : (empty : PlatoSpace d).toConfig = PointConfig.empty := (rfl)

@[simp, grind =]
theorem pts_empty : (empty : PlatoSpace d).pts = ∅ := by
  rw [pts_def, toConfig_empty, PointConfig.pts_empty]

@[simp, grind =]
theorem spatialSupport_empty : (empty : PlatoSpace d).spatialSupport = ∅ := by
  simp [spatialSupport_def]

instance instInhabited : Inhabited (PlatoSpace d) := ⟨empty⟩

/-- Singleton Plato configuration `{(v, x)}`. -/
def singleton (p : PhaseSpace d) : PlatoSpace d :=
  ⟨PointConfig.singleton p, isPlatoConfig_of_finite
    (fun _ h₁ _ h₂ _ ↦ by
      simp only [PointConfig.pts_singleton, mem_singleton_iff] at h₁ h₂
      rw [h₁, h₂])
    (by simp)⟩

@[simp, grind =]
theorem pts_singleton (p : PhaseSpace d) : (singleton p).pts = {p} := by
  rw [pts_def]; exact PointConfig.pts_singleton p

/-- Window restriction `p_Λ(γ) = γ ∩ Λ` on `PlatoSpace d`. -/
def window (Λ : Set (PhaseSpace d)) (γ : PlatoSpace d) : PlatoSpace d :=
  ⟨γ.toConfig.window Λ, γ.isPlato.subset (by simp)⟩

@[simp, grind =]
theorem toConfig_window (Λ : Set (PhaseSpace d)) (γ : PlatoSpace d) :
    (γ.window Λ).toConfig = γ.toConfig.window Λ := (rfl)

@[simp, grind =]
theorem pts_window (Λ : Set (PhaseSpace d)) (γ : PlatoSpace d) :
    (γ.window Λ).pts = γ.pts ∩ Λ := by
  rw [pts_def, toConfig_window, PointConfig.pts_window, pts_def]

/-- Single-point deletion `γ \ {p}` on `PlatoSpace d`. -/
def erasePt (p : PhaseSpace d) (γ : PlatoSpace d) : PlatoSpace d :=
  ⟨γ.toConfig.erasePt p, γ.isPlato.subset (by simp [sdiff_subset])⟩

@[simp, grind =]
theorem pts_erasePt (p : PhaseSpace d) (γ : PlatoSpace d) :
    (γ.erasePt p).pts = γ.pts \ {p} := by
  rw [pts_def]; exact PointConfig.pts_erasePt p γ.toConfig

/-- Single-point insertion `γ ∪ {(v, x)}` when `x ∉ τ(γ)` (or already `(v, x) ∈ γ`). -/
def insertPt {p : PhaseSpace d} {γ : PlatoSpace d}
    (hp : p.2 ∉ γ.spatialSupport ∨ p ∈ γ.pts) : PlatoSpace d :=
  ⟨γ.toConfig.insertPt p, by
    refine ⟨fun q₁ hq₁ q₂ hq₂ hx ↦ ?_, fun Λ hΛ ↦ ?_⟩
    · simp only [PointConfig.pts_insertPt, mem_insert_iff] at hq₁ hq₂
      rcases hq₁ with rfl | hq₁ <;> rcases hq₂ with rfl | hq₂
      · rfl
      · rcases hp with hnot | hmem
        · exact False.elim (hnot (mem_spatialSupport.mpr ⟨q₂.1, hx.symm ▸ hq₂⟩))
        · exact γ.isPinpointed hmem hq₂ hx
      · rcases hp with hnot | hmem
        · exact False.elim (hnot (mem_spatialSupport.mpr ⟨q₁.1, hx ▸ hq₁⟩))
        · exact γ.isPinpointed hq₁ hmem hx
      · exact γ.isPinpointed hq₁ hq₂ hx
    · have hle : localVelFunctional Λ (γ.toConfig.insertPt p) ≤
          (‖p.1.val‖₊ : ℝ≥0∞) + localVelFunctional Λ γ.toConfig := by
        classical
        rw [localVelFunctional_def, localVelFunctional_def]
        have hsub : (γ.toConfig.insertPt p).pts = insert p γ.pts :=
          PointConfig.pts_insertPt p γ.toConfig
        let g : PhaseSpace d → ℝ≥0∞ := fun q ↦ Λ.indicator (fun _ ↦ (‖q.1.val‖₊ : ℝ≥0∞)) q.2
        calc ∑' q : (γ.toConfig.insertPt p).pts, g q.1
            ≤ (∑' q : ({p} : Set (PhaseSpace d)), g q.1) + ∑' q : γ.pts, g q.1 := by
              rw [tsum_subtype ({p} : Set _) g, tsum_subtype γ.pts g,
                tsum_subtype (γ.toConfig.insertPt p).pts g, hsub, ← tsum_add]
              refine tsum_le_tsum fun q ↦ ?_
              by_cases hqp : q = p <;> by_cases hqγ : q ∈ γ.pts <;> simp [hqp, hqγ]
          _ ≤ (‖p.1.val‖₊ : ℝ≥0∞) + localVelFunctional Λ γ.toConfig := by
              gcongr
              · rw [tsum_singleton p g]
                by_cases hmem : p.2 ∈ Λ <;> simp [g, hmem]
              · exact le_rfl
      exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, γ.localVel_lt_top hΛ⟩)⟩

@[simp, grind =]
theorem pts_insertPt {p : PhaseSpace d} {γ : PlatoSpace d}
    (hp : p.2 ∉ γ.spatialSupport ∨ p ∈ γ.pts) :
    (γ.insertPt hp).pts = insert p γ.pts := by
  rw [pts_def]; exact PointConfig.pts_insertPt p γ.toConfig

/-- The vague topology on `PlatoSpace d`, induced from `vagueTopologyConfig d` on
`Γ(ℝ^d_0 × ℝ^d)`. -/
instance instTopologicalSpace : TopologicalSpace (PlatoSpace d) :=
  @TopologicalSpace.induced (PlatoSpace d) (ConfigSpace d) toConfig (vagueTopologyConfig d)

/-- Embedding of `PlatoSpace d` into `LocallyFiniteMeasure (PhaseSpace d)` is a topological
embedding for the vague topology. -/
theorem isEmbedding_toLocallyFiniteMeasure :
    IsEmbedding (fun γ : PlatoSpace d ↦ configToLocallyFiniteMeasure γ.toConfig) := by
  refine ⟨⟨?_⟩, fun _ _ h ↦ toConfig_injective (configToLocallyFiniteMeasure_injective h)⟩
  change TopologicalSpace.induced toConfig
      (TopologicalSpace.induced configToLocallyFiniteMeasure inferInstance) = _
  rw [induced_compose]
  rfl

/-- `PlatoSpace d` is Hausdorff (`T2Space`) in the vague topology. -/
instance instT2Space : T2Space (PlatoSpace d) :=
  isEmbedding_toLocallyFiniteMeasure.t2Space

/-- `PlatoSpace d` is second countable in the vague topology. -/
instance instSecondCountableTopology : SecondCountableTopology (PlatoSpace d) :=
  isEmbedding_toLocallyFiniteMeasure.secondCountableTopology

/-- Borel measurable space structure on `PlatoSpace d`. -/
instance instMeasurableSpace : MeasurableSpace (PlatoSpace d) :=
  borel (PlatoSpace d)

/-- `PlatoSpace d` is a `BorelSpace` for its vague topology. -/
instance instBorelSpace : BorelSpace (PlatoSpace d) := ⟨rfl⟩

/-- The Borel σ-algebra of the vague topology on `PlatoSpace d` coincides with the subspace
σ-algebra pulled back along `PlatoSpace.toConfig : Π → Γ`. -/
theorem borel_eq_comap_toConfig :
    (instMeasurableSpace (d := d)) =
      MeasurableSpace.comap (PlatoSpace.toConfig (d := d)) inferInstance := by
  change @borel (PlatoSpace d) (instTopologicalSpace (d := d)) = _
  rw [instTopologicalSpace, borel_comap, borel_vagueTopologyConfig_eq d]

/-- `PlatoSpace.toConfig` is measurable. -/
@[fun_prop]
theorem measurable_toConfig : Measurable (PlatoSpace.toConfig (d := d)) := by
  rw [measurable_iff_comap_le, borel_eq_comap_toConfig]

/-- Measurable equivalence between `PlatoSpace d` and the Borel subset `{γ | IsPlatoConfig γ}`
of `ConfigSpace d`. -/
def measurableEquivSubtype :
    PlatoSpace d ≃ᵐ {γ : ConfigSpace d // IsPlatoConfig γ} where
  toFun γ := ⟨γ.toConfig, γ.isPlato⟩
  invFun γ := ⟨γ.1, γ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_toConfig.subtype_mk
  measurable_invFun := by
    rw [measurable_iff_comap_le, borel_eq_comap_toConfig, MeasurableSpace.comap_comp]
    exact measurable_subtype_coe.comap_le

/-- `PlatoSpace d` is a `StandardBorelSpace`. -/
instance instStandardBorelSpace : StandardBorelSpace (PlatoSpace d) := by
  have hsb : StandardBorelSpace {γ : ConfigSpace d // IsPlatoConfig γ} :=
    (measurableSet_isPlatoConfig d).standardBorel
  obtain ⟨τ, hB, hP⟩ := hsb.polish
  let e := measurableEquivSubtype (d := d)
  let τp : TopologicalSpace (PlatoSpace d) := TopologicalSpace.induced e τ
  exact ⟨⟨τp, @MeasurableEmbedding.borelSpace _ _ _ τp _ τ hB e e.measurableEmbedding ⟨rfl⟩,
    @Equiv.polishSpace_induced _ _ τ hP e.toEquiv⟩⟩

/-- `PlatoSpace.window Λ` is measurable for every Borel set `Λ ⊆ ℝ^d_0 × ℝ^d`. -/
@[fun_prop]
theorem measurable_window {Λ : Set (PhaseSpace d)} (hΛ : MeasurableSet Λ) :
    Measurable (PlatoSpace.window Λ : PlatoSpace d → PlatoSpace d) := by
  rw [measurable_iff_comap_le, borel_eq_comap_toConfig, MeasurableSpace.comap_comp]
  have hcomp : toConfig ∘ window Λ = PointConfig.window Λ ∘ toConfig := funext fun _ ↦ rfl
  rw [hcomp, ← borel_eq_comap_toConfig]
  exact ((measurable_window_of_measurableSet hΛ).comp measurable_toConfig).comap_le

end PlatoSpace

end PlatoSpace

end Papers.arxiv_2212_11902
