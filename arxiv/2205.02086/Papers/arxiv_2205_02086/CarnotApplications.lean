module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Di Donato, Enrico Le Donne,
   "Intrinsically Lipschitz sections and applications to metric groups", arXiv:2205.02086v2,
   https://arxiv.org/abs/2205.02086v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02086.GroupAhlfors
public import Papers.arxiv_2205_02086.FSSCAndQuotient
public import PaperLib.Geometry.SubRiemannian.HeisenbergMetric
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.PathELength

import all TauCeti.Geometry.Manifold.Riemannian.Nil.Basic

/-!
# Carnot Group Applications (`Coroll [FSSC]`) and Concrete Carnot Witnesses

Formalization of Corollary `Coroll [FSSC]` (`2023_10_02-DD_LD.tex`, lines 2209–2219) from
Daniela Di Donato and Enrico Le Donne, *Intrinsically Lipschitz sections and applications to metric
groups* (`arXiv:2205.02086`), under standard Lean axioms, together with concrete intended-domain
Carnot witnesses jointly satisfying `coroll_FSSC`, `theoremAhlfors`
(`isLocallyAhlforsRegularOn_of_semidirect_lipschitz`), and `ideaCarnot_i`–`iv` on:
1. the abelian step-`1` Euclidean Carnot group `Multiplicative (EuclideanSpace ℝ (Fin 2))`, and
2. the geodesic non-abelian step-`2` sub-Riemannian Heisenberg group
   `TauCeti.Nil.WithSubRiemannianMetric`.

## Main declarations

- `coroll_FSSC_section`, `coroll_FSSC`: Corollary `Coroll [FSSC]`.
- `eucLeftSubgroup`, `eucRightSubgroup`, `eucSplitting`, `eucLeftMeasure`, `eucDiagonalMap`,
  `coroll_FSSC_euclidean_witness`, `euclidean_carnot_witness`: step-`1` Euclidean witness.
- `coroll_FSSC_nil_witness`, `nil_carnot_witness`: step-`2` witness on
  `TauCeti.Nil.WithSubRiemannianMetric`.

## Source correspondence

- Corollary `[FSSC]` (`2023_10_02-DD_LD.tex`, lines 2209–2219): `coroll_FSSC`,
  `coroll_FSSC_section`.
-/

public section

namespace Papers.arxiv_2205_02086

open Bundle Filter Function MeasureTheory Metric Set Topology TopologicalGroup
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal commutatorElement

private lemma norm_toLp2_eq_sqrt (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = √(a ^ 2 + b ^ 2) := by
  have hsq : ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma isHaarMeasure_map_of_add {E N : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [BorelSpace E] [Add E] (ν : Measure E) [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν]
    (hmp : ∀ a : E, MeasurePreserving (a + ·) ν ν) [Group N] [TopologicalSpace N]
    [IsTopologicalGroup N] [T2Space N] [MeasurableSpace N] [BorelSpace N] (e : E ≃ₜ N)
    (hmul : ∀ n : N, ∀ u : E, n * e u = e (e.symm n + u)) :
    (Measure.map e ν).IsHaarMeasure := by
  refine
    { toIsFiniteMeasureOnCompacts := ⟨fun K hK ↦ ?_⟩
      toIsMulLeftInvariant := ⟨fun n ↦ ?_⟩
      toIsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective }
  · rw [Measure.map_apply e.continuous.measurable hK.isClosed.measurableSet]
    exact (e.isClosedEmbedding.isCompact_preimage hK).measure_lt_top
  · rw [Measure.map_map (continuous_const_mul n).measurable e.continuous.measurable,
      show (n * ·) ∘ (e : E → N) = e ∘ (e.symm n + ·) from funext (hmul n),
      ← Measure.map_map e.continuous.measurable (hmp (e.symm n)).measurable,
      (hmp (e.symm n)).map_eq]

/-! ### Part 1: Corollary `Coroll [FSSC]` -/

section CorollFSSC

/-- Section form of Corollary `Coroll [FSSC]`: in a Carnot group `G = N · H` splitting into closed
homogeneous subgroups (`N` normal and nontrivial), the graph pushforward of any regular left Haar
measure `μ_N` along any FSSC intrinsically Lipschitz map `ψ : N → H` makes
`Set.range (sectionOfMap hsplit ψ)` locally `Q`-Ahlfors regular for some `Q > 0`. -/
theorem coroll_FSSC_section {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G] {N H : Subgroup G} [N.Normal] [Nontrivial N]
    (hN_closed : IsClosed (N : Set G)) (hH_closed : IsClosed (H : Set G))
    (hN_hom : IsHomogeneousSubgroup N) (hH_hom : IsHomogeneousSubgroup H)
    (hsplit : IsGroupSplitting N H) (μ_N : Measure N) [μ_N.IsHaarMeasure] [μ_N.Regular]
    {ψ : N → H} {K : ℝ} (hψ : IsFSSCIntrinsicallyLipschitz hsplit ψ K) :
    ∃ Q > (0 : ℝ), IsLocallyAhlforsRegularOn Q (Set.range (sectionOfMap hsplit ψ))
      (Measure.map (fun n : N ↦ (n : G) * (ψ n : G)) μ_N) := by
  have hd : IsLeftInvariantDist (dist : G → G → ℝ) :=
    isLeftInvariantDist_iff.mpr fun x y g ↦ CarnotGroup.dist_mul_left g x y
  obtain ⟨hia, _⟩ := ideaCarnot_i hN_closed hH_closed hN_hom hH_hom hsplit
  obtain ⟨Q, hQ_pos, _, _, hN_reg⟩ :=
    exists_homDim_isAhlforsRegular_homogeneousSubgroup hN_closed hN_hom μ_N
  obtain ⟨L, hsec_ilip, _⟩ := ideaCarnot_iii hd hsplit (Or.inl hia) hψ
  have hreg := isLocallyAhlforsRegularOn_of_semidirect_lipschitz hd hN_closed hsplit hia μ_N
    hQ_pos hN_reg hsec_ilip
  let e : (G ⧸ H) ≃ₜ N := splitQuotientHomeomorph hsplit hia
  have hsec_meas : Measurable (sectionOfMap hsplit ψ) := by
    rw [QuotientGroup.measurable_from_quotient]
    exact ((hsec_ilip.continuous QuotientGroup.isOpenQuotientMap_mk).comp
      QuotientGroup.continuous_mk).measurable
  have he_symm_meas : Measurable e.symm := by
    rw [show (e.symm : N → G ⧸ H) = QuotientGroup.mk ∘ Subtype.val from
      funext fun n ↦ splitQuotientHomeomorph_symm_apply hsplit hia n]
    exact QuotientGroup.measurable_coe.comp measurable_subtype_coe
  have hcomp : (sectionOfMap hsplit ψ) ∘ e.symm = fun n : N ↦ (n : G) * (ψ n : G) := funext fun n ↦
    by rw [Function.comp_apply, splitQuotientHomeomorph_symm_apply hsplit hia n, sectionOfMap_mk,
      splitProjLeft_of_mem_left hsplit n.2, show splitProjLeftSub hsplit (n : G) = n from
      Subtype.ext (by rw [coe_splitProjLeftSub, splitProjLeft_of_mem_left hsplit n.2])]
  dsimp only at hreg
  rw [Measure.map_map hsec_meas he_symm_meas, hcomp] at hreg
  exact ⟨Q, hQ_pos, hreg⟩

/-- Corollary `Coroll [FSSC]` (`2023_10_02-DD_LD.tex`, lines 2209–2219): in a Carnot group
`G = N · H` splitting as the semidirect product of two closed homogeneous subgroups (`N` normal
and nontrivial), for every regular left Haar measure `μ_N` on `N` and every FSSC intrinsically
Lipschitz map `ψ : N → H`, there exists `Q > 0` such that `intrinsicGraph ψ` is locally
`Q`-Ahlfors regular with respect to the graph pushforward of `μ_N`. -/
theorem coroll_FSSC {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G] {N H : Subgroup G} [N.Normal] [Nontrivial N]
    (hN_closed : IsClosed (N : Set G)) (hH_closed : IsClosed (H : Set G))
    (hN_hom : IsHomogeneousSubgroup N) (hH_hom : IsHomogeneousSubgroup H)
    (hsplit : IsGroupSplitting N H) (μ_N : Measure N) [μ_N.IsHaarMeasure] [μ_N.Regular]
    {ψ : N → H} {K : ℝ} (hψ : IsFSSCIntrinsicallyLipschitz hsplit ψ K) :
    ∃ Q > (0 : ℝ), IsLocallyAhlforsRegularOn Q (intrinsicGraph ψ)
      (Measure.map (fun n : N ↦ (n : G) * (ψ n : G)) μ_N) := by
  simpa only [range_sectionOfMap_eq_intrinsicGraph hsplit ψ] using
    coroll_FSSC_section hN_closed hH_closed hN_hom hH_hom hsplit μ_N hψ

end CorollFSSC

/-! ### Part 2: Euclidean Step-1 Carnot Witness (`Multiplicative (EuclideanSpace ℝ (Fin 2))`) -/

section EuclideanWitness

/-- First coordinate axis subgroup `N = {(x, 0) | x ∈ ℝ}` of
`Multiplicative (EuclideanSpace ℝ (Fin 2))`. -/
def eucLeftSubgroup : Subgroup (Multiplicative (EuclideanSpace ℝ (Fin 2))) where
  carrier := {g | Multiplicative.toAdd g 1 = 0}
  one_mem' := by simp
  mul_mem' ha hb := by simp only [Set.mem_ofPred_eq] at ha hb ⊢; simp [ha, hb]
  inv_mem' ha := by simp only [Set.mem_ofPred_eq] at ha ⊢; simp [ha]

/-- Definitional unfolding of `eucLeftSubgroup`. -/
theorem eucLeftSubgroup_def :
    eucLeftSubgroup =
      { carrier := {g : Multiplicative (EuclideanSpace ℝ (Fin 2)) | Multiplicative.toAdd g 1 = 0}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by simp only [Set.mem_ofPred_eq] at ha hb ⊢; simp [ha, hb]
        inv_mem' := fun {a} ha ↦ by simp only [Set.mem_ofPred_eq] at ha ⊢; simp [ha] } := by
  rw [eucLeftSubgroup]

/-- Membership characterization for `eucLeftSubgroup`. -/
@[simp, grind =] theorem mem_eucLeftSubgroup_iff {g : Multiplicative (EuclideanSpace ℝ (Fin 2))} :
    g ∈ eucLeftSubgroup ↔ Multiplicative.toAdd g 1 = 0 := by rw [eucLeftSubgroup]; rfl

/-- Second coordinate axis subgroup `H = {(0, y) | y ∈ ℝ}` of
`Multiplicative (EuclideanSpace ℝ (Fin 2))`. -/
def eucRightSubgroup : Subgroup (Multiplicative (EuclideanSpace ℝ (Fin 2))) where
  carrier := {g | Multiplicative.toAdd g 0 = 0}
  one_mem' := by simp
  mul_mem' ha hb := by simp only [Set.mem_ofPred_eq] at ha hb ⊢; simp [ha, hb]
  inv_mem' ha := by simp only [Set.mem_ofPred_eq] at ha ⊢; simp [ha]

/-- Definitional unfolding of `eucRightSubgroup`. -/
theorem eucRightSubgroup_def :
    eucRightSubgroup =
      { carrier := {g : Multiplicative (EuclideanSpace ℝ (Fin 2)) | Multiplicative.toAdd g 0 = 0}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by simp only [Set.mem_ofPred_eq] at ha hb ⊢; simp [ha, hb]
        inv_mem' := fun {a} ha ↦ by simp only [Set.mem_ofPred_eq] at ha ⊢; simp [ha] } := by
  rw [eucRightSubgroup]

/-- Membership characterization for `eucRightSubgroup`. -/
@[simp, grind =] theorem mem_eucRightSubgroup_iff {g : Multiplicative (EuclideanSpace ℝ (Fin 2))} :
    g ∈ eucRightSubgroup ↔ Multiplicative.toAdd g 0 = 0 := by rw [eucRightSubgroup]; rfl

private def eucLeftHomeomorph : ℝ ≃ₜ eucLeftSubgroup where
  toFun t := ⟨Multiplicative.ofAdd (WithLp.toLp 2 ![t, 0]), by simp⟩
  invFun n := Multiplicative.toAdd (n : Multiplicative (EuclideanSpace ℝ (Fin 2))) 0
  left_inv t := by simp
  right_inv n := by
    apply Subtype.ext; apply Multiplicative.toAdd.injective; ext i
    fin_cases i <;> [rfl; simpa using (mem_eucLeftSubgroup_iff.mp n.2).symm]
  continuous_toFun := (continuous_ofAdd.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_id; exact continuous_const]))
    ).subtype_mk fun _ ↦ by simp
  continuous_invFun := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val

private lemma eucLeftHomeomorph_apply (t : ℝ) :
    (eucLeftHomeomorph t : Multiplicative (EuclideanSpace ℝ (Fin 2))) =
      Multiplicative.ofAdd (WithLp.toLp 2 ![t, 0]) := rfl
private lemma eucLeftHomeomorph_symm_apply (n : eucLeftSubgroup) :
    eucLeftHomeomorph.symm n =
      Multiplicative.toAdd (n : Multiplicative (EuclideanSpace ℝ (Fin 2))) 0 := rfl

/-- Lebesgue pushforward Haar measure on `eucLeftSubgroup`. -/
noncomputable def eucLeftMeasure : Measure eucLeftSubgroup :=
  Measure.map (fun t : ℝ ↦ (⟨Multiplicative.ofAdd (WithLp.toLp 2 ![t, 0]), by simp⟩ :
    eucLeftSubgroup)) volume

/-- Definitional formula for `eucLeftMeasure`. -/
theorem eucLeftMeasure_def : eucLeftMeasure = Measure.map (fun t : ℝ ↦
    (⟨Multiplicative.ofAdd (WithLp.toLp 2 ![t, 0]), by simp⟩ : eucLeftSubgroup)) volume := by
  rw [eucLeftMeasure]

/-- `eucLeftSubgroup` is closed. -/
theorem eucLeftSubgroup_isClosed :
    IsClosed (eucLeftSubgroup : Set (Multiplicative (EuclideanSpace ℝ (Fin 2)))) :=
  isClosed_singleton.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)

/-- `eucRightSubgroup` is closed. -/
theorem eucRightSubgroup_isClosed :
    IsClosed (eucRightSubgroup : Set (Multiplicative (EuclideanSpace ℝ (Fin 2)))) :=
  isClosed_singleton.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)

/-- `eucLeftSubgroup` is a homogeneous subgroup. -/
theorem eucLeftSubgroup_isHomogeneous :
    let _ : Fact (1 ≤ 2) := ⟨by omega⟩; IsHomogeneousSubgroup eucLeftSubgroup := by
  let _ : Fact (1 ≤ 2) := ⟨by omega⟩; rw [isHomogeneousSubgroup_iff]; intro r _ g hg
  rw [mem_eucLeftSubgroup_iff] at hg ⊢
  rw [CarnotGroup.toAdd_dilation_euclidean]; simp [hg]

/-- `eucRightSubgroup` is a homogeneous subgroup. -/
theorem eucRightSubgroup_isHomogeneous :
    let _ : Fact (1 ≤ 2) := ⟨by omega⟩; IsHomogeneousSubgroup eucRightSubgroup := by
  let _ : Fact (1 ≤ 2) := ⟨by omega⟩; rw [isHomogeneousSubgroup_iff]; intro r _ g hg
  rw [mem_eucRightSubgroup_iff] at hg ⊢
  rw [CarnotGroup.toAdd_dilation_euclidean]; simp [hg]

/-- `eucLeftSubgroup` and `eucRightSubgroup` split `Multiplicative (EuclideanSpace ℝ (Fin 2))`. -/
theorem eucSplitting : IsGroupSplitting eucLeftSubgroup eucRightSubgroup := by
  rw [isGroupSplitting_iff]; refine ⟨fun g ↦ ?_, ?_⟩
  · refine ⟨Multiplicative.ofAdd (WithLp.toLp 2 ![Multiplicative.toAdd g 0, 0]), by simp,
      Multiplicative.ofAdd (WithLp.toLp 2 ![0, Multiplicative.toAdd g 1]), by simp, ?_⟩
    apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp
  · rw [eq_bot_iff]; rintro g ⟨hg1, hg2⟩; rw [Subgroup.mem_bot]
    apply Multiplicative.toAdd.injective; ext i; fin_cases i
    · exact mem_eucRightSubgroup_iff.mp hg2
    · exact mem_eucLeftSubgroup_iff.mp hg1

private theorem eucLeftMeasure_isHaar : eucLeftMeasure.IsHaarMeasure := by
  rw [eucLeftMeasure_def]
  exact isHaarMeasure_map_of_add volume (fun a ↦ measurePreserving_add_left volume a)
    eucLeftHomeomorph fun n u ↦ by
      have hn : ((n * eucLeftHomeomorph u : eucLeftSubgroup) :
          Multiplicative (EuclideanSpace ℝ (Fin 2))) = (n : _) * (eucLeftHomeomorph u : _) := rfl
      apply Subtype.ext; apply Multiplicative.toAdd.injective; ext i; fin_cases i
      · simp [hn, eucLeftHomeomorph_apply, eucLeftHomeomorph_symm_apply]
      · simp [hn, eucLeftHomeomorph_apply, mem_eucLeftSubgroup_iff.mp n.2]

private theorem eucLeftMeasure_regular : eucLeftMeasure.Regular := by
  rw [eucLeftMeasure_def]; exact Measure.Regular.map eucLeftHomeomorph

/-- Nontrivial FSSC `1`-Lipschitz map `ψ : eucLeftSubgroup → eucRightSubgroup` sending
`(x, 0)` to `(0, x)`. -/
def eucDiagonalMap (n : eucLeftSubgroup) : eucRightSubgroup :=
  ⟨Multiplicative.ofAdd (WithLp.toLp 2 ![0, Multiplicative.toAdd
    (n : Multiplicative (EuclideanSpace ℝ (Fin 2))) 0]), by simp⟩

/-- Coercion of `eucDiagonalMap n` to `Multiplicative (EuclideanSpace ℝ (Fin 2))`. -/
@[simp, grind =] theorem coe_eucDiagonalMap (n : eucLeftSubgroup) :
    (eucDiagonalMap n : Multiplicative (EuclideanSpace ℝ (Fin 2))) =
      Multiplicative.ofAdd (WithLp.toLp 2 ![0, Multiplicative.toAdd
        (n : Multiplicative (EuclideanSpace ℝ (Fin 2))) 0]) := by rw [eucDiagonalMap]

/-- `eucDiagonalMap` is FSSC intrinsically `1`-Lipschitz. -/
theorem eucDiagonalMap_isFSSC : IsFSSCIntrinsicallyLipschitz eucSplitting eucDiagonalMap 1 := by
  rw [isFSSCIntrinsicallyLipschitz_iff]; refine ⟨zero_lt_one, fun x hx x' hx' ↦ ?_⟩
  obtain ⟨n₁, rfl⟩ := mem_intrinsicGraph_iff.mp hx
  obtain ⟨n₂, rfl⟩ := mem_intrinsicGraph_iff.mp hx'
  let a : ℝ := Multiplicative.toAdd (n₂ : Multiplicative (EuclideanSpace ℝ (Fin 2))) 0 -
    Multiplicative.toAdd (n₁ : Multiplicative (EuclideanSpace ℝ (Fin 2))) 0
  let l : Multiplicative (EuclideanSpace ℝ (Fin 2)) := Multiplicative.ofAdd (WithLp.toLp 2 ![a, 0])
  let r : Multiplicative (EuclideanSpace ℝ (Fin 2)) := Multiplicative.ofAdd (WithLp.toLp 2 ![0, a])
  have hu : ((n₁ : Multiplicative (EuclideanSpace ℝ (Fin 2))) * (eucDiagonalMap n₁ : _))⁻¹ *
      ((n₂ : Multiplicative (EuclideanSpace ℝ (Fin 2))) * (eucDiagonalMap n₂ : _)) = l * r := by
    apply Multiplicative.toAdd.injective; ext i
    fin_cases i <;> simp [l, r, a, mem_eucLeftSubgroup_iff.mp n₁.2,
      mem_eucLeftSubgroup_iff.mp n₂.2] <;> ring
  have hproj := splitProj_unique eucSplitting (show l ∈ eucLeftSubgroup by simp [l])
    (show r ∈ eucRightSubgroup by simp [r]) hu
  have hdl : dist (1 : Multiplicative (EuclideanSpace ℝ (Fin 2))) l = |a| := by
    change dist (0 : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![a, 0]) = |a|
    rw [dist_zero_left, norm_toLp2_eq_sqrt]; simp [Real.sqrt_sq_eq_abs]
  have hdr : dist (1 : Multiplicative (EuclideanSpace ℝ (Fin 2))) r = |a| := by
    change dist (0 : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![0, a]) = |a|
    rw [dist_zero_left, norm_toLp2_eq_sqrt]; simp [Real.sqrt_sq_eq_abs]
  rw [one_mul, hproj.1, hproj.2, hdl, hdr]

/-- Concrete step-`1` Euclidean witness for `coroll_FSSC`. -/
theorem coroll_FSSC_euclidean_witness :
    ∃ Q > (0 : ℝ), IsLocallyAhlforsRegularOn Q (intrinsicGraph eucDiagonalMap)
      (Measure.map (fun n : eucLeftSubgroup ↦
        (n : Multiplicative (EuclideanSpace ℝ (Fin 2))) * (eucDiagonalMap n : _))
        eucLeftMeasure) := by
  let _ : Fact (1 ≤ 2) := ⟨by omega⟩
  let _ : Nontrivial eucLeftSubgroup :=
    ⟨1, ⟨Multiplicative.ofAdd (WithLp.toLp 2 ![1, 0]), by simp⟩, fun h ↦ by
      have h0 := congrArg (fun n : eucLeftSubgroup ↦
        Multiplicative.toAdd (n : Multiplicative (EuclideanSpace ℝ (Fin 2))) 0) h; simp at h0⟩
  let _ := eucLeftMeasure_isHaar; let _ := eucLeftMeasure_regular
  exact coroll_FSSC eucLeftSubgroup_isClosed eucRightSubgroup_isClosed
    eucLeftSubgroup_isHomogeneous eucRightSubgroup_isHomogeneous
    eucSplitting eucLeftMeasure eucDiagonalMap_isFSSC

/-- Joint step-`1` Euclidean Carnot witness exercising `ideaCarnot_i`–`iv`,
`isLocallyAhlforsRegularOn_of_semidirect_lipschitz`, and `coroll_FSSC`, together with
non-constancy of `eucDiagonalMap`. -/
theorem euclidean_carnot_witness :
    let _ : Fact (1 ≤ 2) := ⟨by omega⟩
    (eucDiagonalMap 1 ≠
      eucDiagonalMap ⟨Multiplicative.ofAdd (WithLp.toLp 2 ![1, 0]), by simp⟩) ∧
    ((∃ C > (0 : ℝ), ∀ g p : Multiplicative (EuclideanSpace ℝ (Fin 2)),
        dist (splitProjRight eucSplitting g) (splitProjRight eucSplitting p) ≤ C * dist g p) ∧
      (∃ K ≥ (1 : ℝ), IsLipschitzAtOne (splitProjLeft eucSplitting) K)) ∧
    (∀ g : Multiplicative (EuclideanSpace ℝ (Fin 2)), ∃ L ≥ (1 : ℝ),
      IsIntrinsicallyLipschitz
        (QuotientGroup.mk : Multiplicative (EuclideanSpace ℝ (Fin 2)) →
          Multiplicative (EuclideanSpace ℝ (Fin 2)) ⧸ eucRightSubgroup)
        (standardSection eucSplitting g) L ∧
      Set.range (standardSection eucSplitting g) =
        (g * ·) '' (eucLeftSubgroup : Set (Multiplicative (EuclideanSpace ℝ (Fin 2))))) ∧
    (∃ L : ℝ, ∃ hsec : IsIntrinsicallyLipschitz
        (QuotientGroup.mk : Multiplicative (EuclideanSpace ℝ (Fin 2)) →
          Multiplicative (EuclideanSpace ℝ (Fin 2)) ⧸ eucRightSubgroup)
        (sectionOfMap eucSplitting eucDiagonalMap) L,
      Set.range (sectionOfMap eucSplitting eucDiagonalMap) = intrinsicGraph eucDiagonalMap ∧
      IsFSSCIntrinsicallyLipschitz eucSplitting
        (mapOfSection eucLeftSubgroup (sectionOfMap eucSplitting eucDiagonalMap) hsec.leftInverse)
        (L + 1) ∧
      Set.range (sectionOfMap eucSplitting eucDiagonalMap) =
        intrinsicGraph (mapOfSection eucLeftSubgroup
          (sectionOfMap eucSplitting eucDiagonalMap) hsec.leftInverse)) ∧
    (∃ Q > (0 : ℝ), IsLocallyAhlforsRegularOn Q (intrinsicGraph eucDiagonalMap)
      (Measure.map (fun n : eucLeftSubgroup ↦
        (n : Multiplicative (EuclideanSpace ℝ (Fin 2))) * (eucDiagonalMap n : _))
        eucLeftMeasure)) := by
  let _ : Fact (1 ≤ 2) := ⟨by omega⟩
  have hd : IsLeftInvariantDist (dist : Multiplicative (EuclideanSpace ℝ (Fin 2)) → _ → ℝ) :=
    isLeftInvariantDist_iff.mpr fun x y g ↦ CarnotGroup.dist_mul_left g x y
  have hne : eucDiagonalMap 1 ≠
      eucDiagonalMap ⟨Multiplicative.ofAdd (WithLp.toLp 2 ![1, 0]), by simp⟩ := fun h ↦ by
    have h1 := congrArg (fun m : eucRightSubgroup ↦
      Multiplicative.toAdd (m : Multiplicative (EuclideanSpace ℝ (Fin 2))) 1) h; simp at h1
  have h1 := ideaCarnot_i eucLeftSubgroup_isClosed eucRightSubgroup_isClosed
    eucLeftSubgroup_isHomogeneous eucRightSubgroup_isHomogeneous eucSplitting
  obtain ⟨L, hL, hrange⟩ := ideaCarnot_iii hd eucSplitting (Or.inl h1.1) eucDiagonalMap_isFSSC
  have h4 := ideaCarnot_iv hd eucSplitting hL
  exact ⟨hne, h1, fun g ↦ ideaCarnot_ii hd eucSplitting (Or.inl h1.1) g,
    ⟨L, hL, hrange, h4.1, h4.2⟩, coroll_FSSC_euclidean_witness⟩

end EuclideanWitness

/-! ### Part 3: Non-Abelian Step-2 Carnot Witness (`TauCeti.Nil.WithSubRiemannianMetric`) -/

section NilWitness

open TauCeti (Nil)
open TauCeti.Nil (ofSubRiemannian toSubRiemannian)

private abbrev WNil := Nil.WithSubRiemannianMetric

@[instance_reducible]
private noncomputable def nilGroup : Group WNil where
  mul x y := toSubRiemannian (ofSubRiemannian x * ofSubRiemannian y)
  one := toSubRiemannian 1
  inv x := toSubRiemannian (ofSubRiemannian x)⁻¹
  mul_assoc _ _ _ := ofSubRiemannian.injective (mul_assoc _ _ _)
  one_mul _ := ofSubRiemannian.injective (one_mul _)
  mul_one _ := ofSubRiemannian.injective (mul_one _)
  inv_mul_cancel _ := ofSubRiemannian.injective (inv_mul_cancel _)

private theorem nilIsTopologicalGroup : @IsTopologicalGroup WNil inferInstance nilGroup := by
  let _ := nilGroup; let np := Nil.WithSubRiemannianMetric.homeomorphProd
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · rw [← np.comp_continuous_iff]
    let f : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun q ↦
      (q.1.1 + q.2.1, q.1.2.1 + q.2.2.1, q.1.2.2 + q.2.2.2 + q.1.1 * q.2.2.1)
    have hm : (⇑np ∘ fun p : WNil × WNil ↦ p.1 * p.2) = f ∘ Prod.map np np := by
      funext p; change np (toSubRiemannian (ofSubRiemannian p.1 * ofSubRiemannian p.2)) = _
      ext <;> simp [f, np]
    rw [hm]; exact (by fun_prop : Continuous f).comp (np.continuous.prodMap np.continuous)
  · rw [← np.comp_continuous_iff]
    let f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q ↦ (-q.1, -q.2.1, -q.2.2 + q.1 * q.2.1)
    have hi : (⇑np ∘ fun p : WNil ↦ p⁻¹) = f ∘ np := by
      funext p; change np (toSubRiemannian (ofSubRiemannian p)⁻¹) = _; ext <;> simp [f, np]
    rw [hi]; exact (by fun_prop : Continuous f).comp np.continuous

@[instance_reducible] private noncomputable def nilMeasurableSpace : MeasurableSpace WNil :=
  borel WNil
private theorem nilBorelSpace : @BorelSpace WNil inferInstance nilMeasurableSpace :=
  @BorelSpace.mk WNil inferInstance nilMeasurableSpace rfl

private noncomputable def nilCoords : WNil ≃ₜ (Fin 3 → ℝ) where
  toFun p := ![(ofSubRiemannian p).x, (ofSubRiemannian p).y, (ofSubRiemannian p).z]
  invFun u := toSubRiemannian (Nil.mk (u 0) (u 1) (u 2))
  left_inv _ := rfl
  right_inv u := by ext i; fin_cases i <;> rfl
  continuous_toFun := continuous_pi fun i ↦ by
    have hc := Nil.WithSubRiemannianMetric.homeomorphProd.continuous
    fin_cases i
    · exact continuous_fst.comp hc
    · exact (continuous_fst.comp continuous_snd).comp hc
    · exact (continuous_snd.comp continuous_snd).comp hc
  continuous_invFun := Nil.WithSubRiemannianMetric.homeomorphProd.symm.continuous.comp
    ((continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2)))

private lemma nilCoords_apply (p : WNil) (i : Fin 3) :
    nilCoords p i =
      (![(ofSubRiemannian p).x, (ofSubRiemannian p).y, (ofSubRiemannian p).z] : Fin 3 → ℝ) i :=
  rfl
private lemma nilCoords_symm_apply (u : Fin 3 → ℝ) :
    nilCoords.symm u = toSubRiemannian (Nil.mk (u 0) (u 1) (u 2)) := rfl

private theorem measurePreserving_prodShear {fx fy : ℝ → ℝ} {φ : ℝ × ℝ → ℝ}
    (hfx : MeasurePreserving fx volume volume) (hfy : MeasurePreserving fy volume volume)
    (hφ : Continuous φ) :
    MeasurePreserving (fun p : ℝ × ℝ × ℝ ↦ (fx p.1, fy p.2.1, p.2.2 + φ (p.1, p.2.1)))
      volume volume := by
  have hskew : MeasurePreserving
      (fun q : (ℝ × ℝ) × ℝ ↦ ((fx q.1.1, fy q.1.2), q.2 + φ q.1)) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact MeasurePreserving.skew_product (μc := volume) (μd := volume) (g := fun p z ↦ z + φ p)
      (hfx.prod hfy) (continuous_snd.add (hφ.comp continuous_fst)).measurable
      (Filter.Eventually.of_forall fun p ↦ (measurePreserving_add_right volume (φ p)).map_eq)
  exact volume_preserving_prodAssoc.comp (hskew.comp volume_preserving_prodAssoc.symm)

private lemma map_nilCoords_symm_volume :
    @Measure.map _ _ _ nilMeasurableSpace nilCoords.symm volume =
      @Measure.map _ _ _ nilMeasurableSpace
        Nil.WithSubRiemannianMetric.homeomorphProd.symm volume := by
  let _ := nilMeasurableSpace; let _ := nilBorelSpace
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
    (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).trans
      (MeasurableEquiv.prodCongr (.refl ℝ) MeasurableEquiv.finTwoArrow)
  have he_mp : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
      ((MeasurePreserving.id volume).prod (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)))
  rw [show (nilCoords.symm : (Fin 3 → ℝ) → WNil) =
      Nil.WithSubRiemannianMetric.homeomorphProd.symm ∘ e from rfl,
    ← Measure.map_map Nil.WithSubRiemannianMetric.homeomorphProd.symm.continuous.measurable
      e.measurable, he_mp.map_eq]

private lemma nil_map_haar_eq {f : WNil → WNil} {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hf : @Continuous WNil WNil _ _ f) (hF : MeasurePreserving F volume volume)
    (hc : f ∘ Nil.WithSubRiemannianMetric.homeomorphProd.symm =
      Nil.WithSubRiemannianMetric.homeomorphProd.symm ∘ F) :
    @Measure.map WNil WNil nilMeasurableSpace nilMeasurableSpace f
      (@Measure.map _ _ _ nilMeasurableSpace
        Nil.WithSubRiemannianMetric.homeomorphProd.symm volume) =
      @Measure.map _ _ _ nilMeasurableSpace
        Nil.WithSubRiemannianMetric.homeomorphProd.symm volume := by
  let _ := nilMeasurableSpace; let _ := nilBorelSpace
  let np := Nil.WithSubRiemannianMetric.homeomorphProd
  rw [Measure.map_map hf.measurable np.symm.continuous.measurable, hc,
    ← Measure.map_map np.symm.continuous.measurable hF.measurable, hF.map_eq]

@[instance_reducible]
private noncomputable def nilSmoothHomogeneousGroup :
    @SmoothHomogeneousGroup WNil nilGroup inferInstance nilIsTopologicalGroup
      nilMeasurableSpace nilBorelSpace := by
  let _ := nilGroup; let _ := nilIsTopologicalGroup
  let _ := nilMeasurableSpace; let _ := nilBorelSpace
  have hmul (x y : WNil) : x * y = toSubRiemannian (ofSubRiemannian x * ofSubRiemannian y) := rfl
  have hone : (1 : WNil) = toSubRiemannian 1 := rfl
  have hinv (x : WNil) : x⁻¹ = toSubRiemannian (ofSubRiemannian x)⁻¹ := rfl
  have hmul_eq : (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        nilCoords (nilCoords.symm p.1 * nilCoords.symm p.2)) =
      fun p ↦ ![p.1 0 + p.2 0, p.1 1 + p.2 1, p.1 2 + p.2 2 + p.1 0 * p.2 1] := by
    funext p; ext i; fin_cases i <;> simp [hmul, nilCoords_apply, nilCoords_symm_apply]
  have hinv_eq : (fun u : Fin 3 → ℝ ↦ nilCoords (nilCoords.symm u)⁻¹) =
      fun u ↦ ![-u 0, -u 1, -u 2 + u 0 * u 1] := by
    funext u; ext i; fin_cases i <;> simp [hinv, nilCoords_apply, nilCoords_symm_apply]
  refine
    { dim := 3, coords := nilCoords
      coords_one := by ext i; fin_cases i <;> simp [nilCoords_apply, hone]
      weights := ![1, 1, 2], weights_pos := fun i ↦ by fin_cases i <;> norm_num
      dilation_mul_raw := fun {r} _ x y ↦ by
        apply ofSubRiemannian.injective
        ext <;> simp [hmul, nilCoords_apply, nilCoords_symm_apply] <;> ring
      isLeftInvariant_haarMeasure := by
        rw [map_nilCoords_symm_volume]; refine ⟨fun g ↦ ?_⟩
        exact nil_map_haar_eq (continuous_const_mul g)
          (measurePreserving_prodShear (measurePreserving_add_left volume (ofSubRiemannian g).x)
            (measurePreserving_add_left volume (ofSubRiemannian g).y)
            (by fun_prop : Continuous fun q : ℝ × ℝ ↦
              (ofSubRiemannian g).z + (ofSubRiemannian g).x * q.2))
          (by funext p; apply ofSubRiemannian.injective; ext <;> simp [hmul]; ring)
      isRightInvariant_haarMeasure := by
        rw [map_nilCoords_symm_volume]; refine ⟨fun g ↦ ?_⟩
        exact nil_map_haar_eq (continuous_mul_const g)
          (measurePreserving_prodShear (measurePreserving_add_right volume (ofSubRiemannian g).x)
            (measurePreserving_add_right volume (ofSubRiemannian g).y)
            (by fun_prop : Continuous fun q : ℝ × ℝ ↦
              (ofSubRiemannian g).z + q.1 * (ofSubRiemannian g).y))
          (by funext p; apply ofSubRiemannian.injective; ext <;> simp [hmul]; ring)
      contDiff_mul_coords := by
        have h1 (k : Fin 3) : ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.1 k) :=
          (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) k).comp contDiff_fst
        have h2 (k : Fin 3) : ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.2 k) :=
          (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) k).comp contDiff_snd
        rw [hmul_eq]; refine contDiff_pi.mpr fun i ↦ ?_; fin_cases i
        · exact (h1 0).add (h2 0)
        · exact (h1 1).add (h2 1)
        · exact ((h1 2).add (h2 2)).add ((h1 0).mul (h2 1))
      contDiff_inv_coords := by
        have h (k : Fin 3) : ContDiff ℝ ⊤ (fun u : Fin 3 → ℝ ↦ u k) :=
          contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) k
        rw [hinv_eq]; refine contDiff_pi.mpr fun i ↦ ?_; fin_cases i
        · exact (h 0).neg
        · exact (h 1).neg
        · exact (h 2).neg.add ((h 0).mul (h 1)) }

private lemma nil_dilation_eq (r : ℝ) (x : WNil) :
    @HomogeneousGroup.dilation WNil nilGroup inferInstance nilIsTopologicalGroup
      nilMeasurableSpace nilBorelSpace nilSmoothHomogeneousGroup.toHomogeneousGroup r x =
      toSubRiemannian (Nil.dilation r (ofSubRiemannian x)) := by
  let _ := nilGroup; let _ := nilIsTopologicalGroup
  let _ := nilMeasurableSpace; let _ := nilBorelSpace; let _ := nilSmoothHomogeneousGroup
  apply ofSubRiemannian.injective; rw [HomogeneousGroup.dilation_def]
  change ofSubRiemannian
    (nilCoords.symm fun i ↦ r ^ (![1, 1, 2] : Fin 3 → ℝ) i * nilCoords x i) = _
  rw [nilCoords_symm_apply]; ext <;> simp [nilCoords_apply, Real.rpow_one]

private lemma deriv_toProd_nil_comp {γ : ℝ → Nil} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ t) :
    deriv (Nil.toProd ∘ γ) t = tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)
      (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ t) := by
  have hp : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Nil.toProd (γ t) :=
    (Nil.toProdDiffeomorph.mdifferentiable (by simp)) (γ t)
  have hmap := TauCeti.Manifold.curveVelocityWithin_map hp uniqueDiffWithinAt_univ
    hγ.mdifferentiableWithinAt
  rw [TauCeti.Manifold.curveVelocityWithin_univ, TauCeti.Manifold.curveVelocityWithin_univ] at hmap
  have hcast := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Nil.toProd (γ t))) hmap
  have hmf : ∀ v, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Nil.toProd (γ t) v =
      (NormedSpace.fromTangentSpace (Nil.toProd (γ t))).symm
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t) v) :=
    fun v ↦ congrArg (fun L ↦ L v) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)).mfderiv_eq
  rw [hmf, ContinuousLinearEquiv.apply_symm_apply, NormedSpace.fromTangentSpace_apply,
    TauCeti.Manifold.curveVelocity_eq_deriv] at hcast
  exact hcast

private lemma tangentSpaceCastModel_mfderiv_toProd_symm_apply (r : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) r) :
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (Nil.toProd.symm r)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Nil.toProd.symm r v) =
      NormedSpace.fromTangentSpace r v :=
  congrArg (fun L ↦ L v) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)).mfderiv_eq

private lemma tangentSpaceCastModel_curveVelocity_nil_symm {g : ℝ → ℝ × ℝ × ℝ} {w : ℝ × ℝ × ℝ}
    {t : ℝ} (hg : HasDerivAt g w t) :
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (Nil.toProd.symm (g t))
      (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) (Nil.toProd.symm ∘ g) t) = w := by
  have hsymm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Nil.toProd.symm (g t) :=
    (Nil.toProdDiffeomorph.symm.mdifferentiable (by simp)) (g t)
  exact (congrArg (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (Nil.toProd.symm (g t)))
    (hsymm.curveVelocity_comp_mfderiv hg)).trans
    ((tangentSpaceCastModel_mfderiv_toProd_symm_apply (g t) _).trans
      (NormedSpace.fromTangentSpace_apply (g t) _))

private lemma nil_subRiemannianEDist_one_mk_horizontal_le (a b : ℝ) :
    Nil.subRiemannianEDist 1 (Nil.mk a b (a * b / 2)) ≤ ENNReal.ofReal √(a ^ 2 + b ^ 2) := by
  let g : ℝ → ℝ × ℝ × ℝ := fun t ↦ (t * a, t * b, (t ^ 2 / 2) * a * b)
  let γ : ℝ → Nil := Nil.toProd.symm ∘ g
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 γ :=
    (Nil.toProdDiffeomorph.symm.contMDiff.of_le (by simp)).comp
      (by fun_prop : ContDiff ℝ 1 g).contMDiff
  have hdz (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) * a * b) (t * a * b) t := by
    simpa using (((by simpa using (hasDerivAt_pow 2 t).div_const 2 :
      HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t).mul_const a).mul_const b)
  have hvel (t : ℝ) : tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)
      (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ t) = (a, b, t * a * b) :=
    tangentSpaceCastModel_curveVelocity_nil_symm
      (((by simpa using (hasDerivAt_id t).mul_const a : HasDerivAt (fun s ↦ s * a) a t)).prodMk
        (((by simpa using (hasDerivAt_id t).mul_const b :
          HasDerivAt (fun s ↦ s * b) b t)).prodMk (hdz t)))
  have hhor : Manifold.IsHorizontalCurve 𝓘(ℝ, ℝ × ℝ × ℝ) Nil.horizontalDistribution γ :=
    Manifold.isHorizontalCurve_iff_curveVelocity.mpr fun t ↦ by
      rw [Nil.mem_horizontalDistribution_iff, hvel t]
      change t * a * b = (γ t).x * b; simp [γ, g, mul_assoc]
  have hnorm (t : ℝ) :
      ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ t 1‖ₑ = ENNReal.ofReal √(a ^ 2 + b ^ 2) := by
    rw [← ofReal_norm]; change ENNReal.ofReal ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ t (1 : ℝ)‖ = _
    rw [← TauCeti.Manifold.curveVelocity_apply, Nil.norm_of_mem_horizontalDistribution
      (Manifold.isHorizontalCurve_iff_curveVelocity.mp hhor t), hvel t]
  have hlen : Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) γ 0 1 = ENNReal.ofReal √(a ^ 2 + b ^ 2) := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]; simp_rw [hnorm]; simp
  rw [Nil.subRiemannianEDist_def, ← hlen]
  exact Manifold.carnotCaratheodoryEDist_le_pathELength hγ.contMDiffOn
    (hhor.isHorizontalCurveOn (hγ.mdifferentiable one_ne_zero) (Icc 0 1))
    (by ext <;> simp [γ, g]) (by ext <;> simp [γ, g]; ring) zero_le_one

private lemma nil_sqrt_le_subRiemannianEDist_one (q : Nil) :
    ENNReal.ofReal √(q.x ^ 2 + q.y ^ 2) ≤ Nil.subRiemannianEDist 1 q := by
  refine le_of_forall_gt fun b hb ↦ ?_
  obtain ⟨r, hlt_r, hr_b⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  obtain ⟨η, h0, h1, hη, hhor, hlen, -⟩ :=
    Manifold.exists_isHorizontalCurve_lt_of_carnotCaratheodoryEDist_lt hlt_r
  let g : ℝ → ℝ × ℝ × ℝ := Nil.toProd ∘ η
  have hg_c1 : ContDiff ℝ 1 g :=
    ((Nil.toProdDiffeomorph.contMDiff.of_le (by simp)).comp hη).contDiff
  have hgx_c1 : ContDiff ℝ 1 (fun t ↦ (g t).1) := contDiff_fst.comp hg_c1
  have hgy_c1 : ContDiff ℝ 1 (fun t ↦ (g t).2.1) := contDiff_fst.comp (contDiff_snd.comp hg_c1)
  have hgz_c1 : ContDiff ℝ 1 (fun t ↦ (g t).2.2) := contDiff_snd.comp (contDiff_snd.comp hg_c1)
  let vx := deriv (fun t ↦ (g t).1); let vy := deriv (fun t ↦ (g t).2.1)
  let spd : ℝ → ℝ := fun t ↦ √(vx t ^ 2 + vy t ^ 2)
  have hvx_cont := hgx_c1.continuous_deriv le_rfl; have hvy_cont := hgy_c1.continuous_deriv le_rfl
  have hspd_cont : Continuous spd := by dsimp [spd]; fun_prop
  have hderiv_g (t : ℝ) : deriv g t = (vx t, vy t, deriv (fun s ↦ (g s).2.2) t) :=
    (((hgx_c1.differentiable one_ne_zero t).hasDerivAt).prodMk
      (((hgy_c1.differentiable one_ne_zero t).hasDerivAt).prodMk
        ((hgz_c1.differentiable one_ne_zero t).hasDerivAt))).deriv
  have hspd_eq (t : ℝ) : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) η t 1‖ = spd t := by
    change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) η t (1 : ℝ)‖ = spd t
    rw [← TauCeti.Manifold.curveVelocity_apply, Nil.norm_of_mem_horizontalDistribution
      (Manifold.isHorizontalCurve_iff_curveVelocity.mp hhor t),
      ← deriv_toProd_nil_comp ((hη.mdifferentiable one_ne_zero) t)]
    change √((deriv g t).1 ^ 2 + (deriv g t).2.1 ^ 2) = spd t; rw [hderiv_g t]
  have hint_spd : ∫ t in (0 : ℝ)..1, spd t ≤ (r : ℝ) := by
    have h_ofReal : ENNReal.ofReal (∫ t in (0 : ℝ)..1, spd t) =
        Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) η 0 1 := by
      rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc,
        ofReal_integral_eq_lintegral_ofReal hspd_cont.integrableOn_Icc
          (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _),
        Manifold.pathELength_eq_lintegral_mfderiv_Icc]
      exact lintegral_congr fun t ↦ by rw [← hspd_eq t, ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal_iff r.coe_nonneg).mp
      (h_ofReal.trans_le (hlen.le.trans_eq ENNReal.ofReal_coe_nnreal.symm))
  let γ₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![(g t).1, (g t).2.1]
  let v₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![vx t, vy t]
  have hderiv₂ : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt γ₂ (v₂ t) t := fun t _ ↦ by
    have hpi : HasDerivAt (fun s ↦ ![(g s).1, (g s).2.1]) ![vx t, vy t] t := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact (hgx_c1.differentiable one_ne_zero t).hasDerivAt
      · exact (hgy_c1.differentiable one_ne_zero t).hasDerivAt
    exact
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt t hpi
  have hv₂_cont : Continuous v₂ := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> [exact hvx_cont; exact hvy_cont])
  have hγ₀ : γ₂ 0 = 0 := by ext i; fin_cases i <;> simp [γ₂, g, h0]
  have hγ₁ : γ₂ 1 = WithLp.toLp 2 ![q.x, q.y] := by ext i; fin_cases i <;> simp [γ₂, g, h1]
  have hnorm_le : √(q.x ^ 2 + q.y ^ 2) ≤ (r : ℝ) := by
    rw [← norm_toLp2_eq_sqrt q.x q.y, ← hγ₁, show γ₂ 1 = γ₂ 1 - γ₂ 0 by rw [hγ₀, sub_zero],
      ← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv₂ (hv₂_cont.intervalIntegrable 0 1)]
    calc ‖∫ t in (0 : ℝ)..1, v₂ t‖
        ≤ ∫ t in (0 : ℝ)..1, ‖v₂ t‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ = ∫ t in (0 : ℝ)..1, spd t :=
          intervalIntegral.integral_congr fun t _ ↦ norm_toLp2_eq_sqrt (vx t) (vy t)
      _ ≤ (r : ℝ) := hint_spd
  exact ((ENNReal.ofReal_le_ofReal hnorm_le).trans_eq ENNReal.ofReal_coe_nnreal).trans_lt hr_b

@[instance_reducible]
private noncomputable def nilCarnotGroup :
    @CarnotGroup WNil nilGroup inferInstance nilIsTopologicalGroup
      nilMeasurableSpace nilBorelSpace := by
  let _ := nilGroup; let _ := nilIsTopologicalGroup
  let _ := nilMeasurableSpace; let _ := nilBorelSpace; let _ := nilSmoothHomogeneousGroup
  have hmul (x y : WNil) : x * y = toSubRiemannian (ofSubRiemannian x * ofSubRiemannian y) := rfl
  have hinv (x : WNil) : x⁻¹ = toSubRiemannian (ofSubRiemannian x)⁻¹ := rfl
  have hw : ∀ i : Fin 3, HomogeneousGroup.weights (G := WNil) i = (![1, 1, 2] : Fin 3 → ℝ) i :=
    fun _ ↦ rfl
  have hhe_eq : (fun v : EuclideanSpace ℝ (Fin 2) ↦
        nilCoords (toSubRiemannian (Nil.mk (v 0) (v 1) (v 0 * v 1 / 2)))) =
      fun v ↦ ![v 0, v 1, v 0 * v 1 / 2] := by
    funext v; ext i; fin_cases i <;> simp [nilCoords_apply]
  refine
    { step := 2, step_pos := by omega, horDim := 2, horDim_pos := by omega
      weights_mem_Icc := fun i ↦ by
        rw [hw i]; fin_cases i <;>
          [exact ⟨1, le_rfl, by omega, by simp⟩; exact ⟨1, le_rfl, by omega, by simp⟩;
            exact ⟨2, by omega, le_rfl, by simp⟩]
      dist_mul_left := fun g x y ↦
        (Nil.isometry_mul_left_withSubRiemannianMetric (ofSubRiemannian g)).dist_eq x y
      dist_dilation := fun {r} hr x y ↦ by
        rw [nil_dilation_eq, nil_dilation_eq, Nil.dist_toSubRiemannian,
          Nil.dist_withSubRiemannianMetric_def, Nil.subRiemannianEDist_dilation,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg r), abs_of_nonneg hr]
      piOne := fun x ↦ WithLp.toLp 2 ![(ofSubRiemannian x).x, (ofSubRiemannian x).y]
      piOne_mul := fun x y ↦ by ext i; fin_cases i <;> simp [hmul]
      piOne_dilation := fun {r} _ x ↦ by rw [nil_dilation_eq]; ext i; fin_cases i <;> simp
      lipschitzWith_piOne := LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [NNReal.coe_one, one_mul, dist_eq_norm]
        set q := (ofSubRiemannian x)⁻¹ * ofSubRiemannian y
        have hsub : (WithLp.toLp 2 ![(ofSubRiemannian x).x, (ofSubRiemannian x).y] :
              EuclideanSpace ℝ (Fin 2)) -
            WithLp.toLp 2 ![(ofSubRiemannian y).x, (ofSubRiemannian y).y] =
              WithLp.toLp 2 ![-q.x, -q.y] := by
          ext i; fin_cases i <;> simp [q, sub_eq_add_neg] <;> ring
        rw [hsub, norm_toLp2_eq_sqrt (-q.x) (-q.y), Nil.dist_withSubRiemannianMetric_def,
          Nil.subRiemannianEDist_eq_one_inv_mul]
        simpa [Real.sqrt_nonneg] using ENNReal.toReal_mono
          (Nil.subRiemannianEDist_ne_top 1 q) (nil_sqrt_le_subRiemannianEDist_one q)
      horizontalEmbed := fun v ↦ toSubRiemannian (Nil.mk (v 0) (v 1) (v 0 * v 1 / 2))
      piOne_horizontalEmbed := fun v ↦ by ext i; fin_cases i <;> simp
      horizontalEmbed_smul := fun {r} _ v ↦ by
        rw [nil_dilation_eq]; apply ofSubRiemannian.injective; ext <;> simp; ring
      horizontalEmbed_neg := fun v ↦ by
        apply ofSubRiemannian.injective; ext <;> simp [hinv]; ring
      horizontalEmbed_add_smul := fun a b v ↦ by
        apply ofSubRiemannian.injective; ext <;> simp [hmul] <;> ring
      ker_piOne_le_commutator := fun {x} hx ↦ by
        have hx0 : (ofSubRiemannian x).x = 0 := by
          simpa using congrFun (congrArg WithLp.ofLp hx) 0
        have hy0 : (ofSubRiemannian x).y = 0 := by
          simpa using congrFun (congrArg WithLp.ofLp hx) 1
        let a : WNil := toSubRiemannian (Nil.mk (ofSubRiemannian x).z 0 0)
        let b : WNil := toSubRiemannian (Nil.mk 0 1 0)
        have hcomm : ⁅a, b⁆ = x := by
          rw [commutatorElement_def]; apply ofSubRiemannian.injective
          ext <;> simp [a, b, hx0, hy0, hmul, hinv]
        exact hcomm ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      dist_one_horizontalEmbed := fun v ↦ by
        have h1 : dist (1 : WNil) (toSubRiemannian (Nil.mk (v 0) (v 1) (v 0 * v 1 / 2))) =
            (Nil.subRiemannianEDist 1 (Nil.mk (v 0) (v 1) (v 0 * v 1 / 2))).toReal := rfl
        have hve : v = WithLp.toLp 2 ![v 0, v 1] := by ext i; fin_cases i <;> rfl
        have hnv : √(v 0 ^ 2 + v 1 ^ 2) = ‖v‖ := by
          conv_rhs => rw [hve]
          exact (norm_toLp2_eq_sqrt (v 0) (v 1)).symm
        rw [h1]; apply le_antisymm
        · have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
            (nil_subRiemannianEDist_one_mk_horizontal_le (v 0) (v 1))
          rwa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), hnv] at htr
        · simpa [hnv] using ENNReal.toReal_mono (Nil.subRiemannianEDist_ne_top _ _)
            (nil_sqrt_le_subRiemannianEDist_one (Nil.mk (v 0) (v 1) (v 0 * v 1 / 2)))
      contDiff_coords_horizontalEmbed := by
        have hp (k : Fin 2) : ContDiff ℝ ⊤ (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k) :=
          (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) k).comp
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).contDiff
        change ContDiff ℝ ⊤ fun v : EuclideanSpace ℝ (Fin 2) ↦
          nilCoords (toSubRiemannian (Nil.mk (v 0) (v 1) (v 0 * v 1 / 2)))
        rw [hhe_eq]; refine contDiff_pi.mpr fun i ↦ ?_; fin_cases i
        · exact hp 0
        · exact hp 1
        · exact ((hp 0).mul (hp 1)).div_const 2 }

private noncomputable def nilLeftSubgroup : @Subgroup WNil nilGroup :=
  let _ := nilGroup
  { carrier := {p | (ofSubRiemannian p).y = 0}, one_mem' := rfl
    mul_mem' {a b} ha hb := by
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      change (ofSubRiemannian a * ofSubRiemannian b).y = 0; simp [ha, hb]
    inv_mem' {a} ha := by
      simp only [Set.mem_ofPred_eq] at ha ⊢; change (ofSubRiemannian a)⁻¹.y = 0; simp [ha] }

private noncomputable def nilRightSubgroup : @Subgroup WNil nilGroup :=
  let _ := nilGroup
  { carrier := {p | (ofSubRiemannian p).x = 0 ∧ (ofSubRiemannian p).z = 0}, one_mem' := ⟨rfl, rfl⟩
    mul_mem' {a b} ha hb := by
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      change (ofSubRiemannian a * ofSubRiemannian b).x = 0 ∧
        (ofSubRiemannian a * ofSubRiemannian b).z = 0
      simp [ha.1, ha.2, hb.1, hb.2]
    inv_mem' {a} ha := by
      simp only [Set.mem_ofPred_eq] at ha ⊢
      change (ofSubRiemannian a)⁻¹.x = 0 ∧ (ofSubRiemannian a)⁻¹.z = 0; simp [ha.1, ha.2] }

private theorem nilLeftSubgroup_normal : @Subgroup.Normal WNil nilGroup nilLeftSubgroup :=
  let _ := nilGroup
  ⟨fun n hn g ↦ by
    change (ofSubRiemannian g * ofSubRiemannian n * (ofSubRiemannian g)⁻¹).y = 0
    have hny : (ofSubRiemannian n).y = 0 := hn; simp [hny]⟩

private theorem nilLeftSubgroup_isClosed : IsClosed (nilLeftSubgroup : Set WNil) :=
  isClosed_singleton.preimage ((continuous_fst.comp continuous_snd).comp
    Nil.WithSubRiemannianMetric.homeomorphProd.continuous)

private theorem nilRightSubgroup_isClosed : IsClosed (nilRightSubgroup : Set WNil) :=
  (isClosed_singleton.preimage
    (continuous_fst.comp Nil.WithSubRiemannianMetric.homeomorphProd.continuous)).inter
    (isClosed_singleton.preimage ((continuous_snd.comp continuous_snd).comp
      Nil.WithSubRiemannianMetric.homeomorphProd.continuous))

private theorem nilLeftSubgroup_isHomogeneous :
    @IsHomogeneousSubgroup WNil nilGroup inferInstance nilIsTopologicalGroup
      nilMeasurableSpace nilBorelSpace nilSmoothHomogeneousGroup.toHomogeneousGroup
      nilLeftSubgroup := by
  let _ := nilGroup; let _ := nilIsTopologicalGroup; let _ := nilMeasurableSpace
  let _ := nilBorelSpace; let _ := nilSmoothHomogeneousGroup.toHomogeneousGroup
  rw [isHomogeneousSubgroup_iff]; intro r _ g hg; rw [nil_dilation_eq]
  change (Nil.dilation r (ofSubRiemannian g)).y = 0
  have hgy : (ofSubRiemannian g).y = 0 := hg; simp [hgy]

private theorem nilRightSubgroup_isHomogeneous :
    @IsHomogeneousSubgroup WNil nilGroup inferInstance nilIsTopologicalGroup
      nilMeasurableSpace nilBorelSpace nilSmoothHomogeneousGroup.toHomogeneousGroup
      nilRightSubgroup := by
  let _ := nilGroup; let _ := nilIsTopologicalGroup; let _ := nilMeasurableSpace
  let _ := nilBorelSpace; let _ := nilSmoothHomogeneousGroup.toHomogeneousGroup
  rw [isHomogeneousSubgroup_iff]; intro r _ g hg; rw [nil_dilation_eq]
  change (Nil.dilation r (ofSubRiemannian g)).x = 0 ∧ (Nil.dilation r (ofSubRiemannian g)).z = 0
  have hgx : (ofSubRiemannian g).x = 0 := hg.1; have hgz : (ofSubRiemannian g).z = 0 := hg.2
  simp [hgx, hgz]

private theorem nilSplitting :
    @IsGroupSplitting WNil nilGroup nilLeftSubgroup nilRightSubgroup := by
  let _ := nilGroup
  have hmul (x y : WNil) : x * y = toSubRiemannian (ofSubRiemannian x * ofSubRiemannian y) := rfl
  have hone : (1 : WNil) = toSubRiemannian 1 := rfl
  rw [isGroupSplitting_iff]; refine ⟨fun g ↦ ?_, ?_⟩
  · set p := ofSubRiemannian g
    refine ⟨toSubRiemannian (Nil.mk p.x 0 (p.z - p.x * p.y)), rfl,
      toSubRiemannian (Nil.mk 0 p.y 0), ⟨rfl, rfl⟩, ?_⟩
    apply ofSubRiemannian.injective; ext <;> simp [hmul, p]
  · rw [eq_bot_iff]; rintro g ⟨hgN, hgH⟩; rw [Subgroup.mem_bot]
    apply ofSubRiemannian.injective
    have hy : (ofSubRiemannian g).y = 0 := hgN; have hx : (ofSubRiemannian g).x = 0 := hgH.1
    have hz : (ofSubRiemannian g).z = 0 := hgH.2; ext <;> simp [hone, hx, hy, hz]

private noncomputable def nilLeftHomeomorph : (ℝ × ℝ) ≃ₜ nilLeftSubgroup where
  toFun u := ⟨toSubRiemannian (Nil.mk u.1 0 u.2), rfl⟩
  invFun n := ((ofSubRiemannian (n : WNil)).x, (ofSubRiemannian (n : WNil)).z)
  left_inv _ := rfl
  right_inv n := by
    apply Subtype.ext; apply ofSubRiemannian.injective
    have hy : (ofSubRiemannian (n : WNil)).y = 0 := n.2; ext <;> simp [hy]
  continuous_toFun :=
    (Nil.WithSubRiemannianMetric.homeomorphProd.symm.continuous.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).subtype_mk _
  continuous_invFun :=
    (continuous_fst.comp (Nil.WithSubRiemannianMetric.homeomorphProd.continuous.comp
      continuous_subtype_val)).prodMk ((continuous_snd.comp continuous_snd).comp
        (Nil.WithSubRiemannianMetric.homeomorphProd.continuous.comp continuous_subtype_val))

private lemma nilLeftHomeomorph_apply (u : ℝ × ℝ) :
    (nilLeftHomeomorph u : WNil) = toSubRiemannian (Nil.mk u.1 0 u.2) := rfl

private noncomputable def nilLeftMeasure :
    @Measure nilLeftSubgroup (@Subtype.instMeasurableSpace WNil _ nilMeasurableSpace) :=
  let _ := nilMeasurableSpace; Measure.map nilLeftHomeomorph volume

private theorem nilLeftMeasure_isHaar :
    @Measure.IsHaarMeasure nilLeftSubgroup (@Subgroup.toGroup WNil nilGroup nilLeftSubgroup)
      inferInstance (@Subtype.instMeasurableSpace WNil _ nilMeasurableSpace) nilLeftMeasure := by
  let _ := nilGroup; let _ := nilIsTopologicalGroup; let _ := nilMeasurableSpace
  let _ := nilBorelSpace
  let _ : T2Space WNil := Nil.WithSubRiemannianMetric.homeomorphProd.isEmbedding.t2Space
  have hmul (x y : WNil) : x * y = toSubRiemannian (ofSubRiemannian x * ofSubRiemannian y) := rfl
  unfold nilLeftMeasure
  exact isHaarMeasure_map_of_add volume
    (fun a ↦ (measurePreserving_add_left volume a.1).prod (measurePreserving_add_left volume a.2))
    nilLeftHomeomorph fun n u ↦ by
      apply Subtype.ext; apply ofSubRiemannian.injective
      have hy : (ofSubRiemannian (n : WNil)).y = 0 := n.2
      have hs : ((n * nilLeftHomeomorph u : nilLeftSubgroup) : WNil) =
          (n : WNil) * (nilLeftHomeomorph u : WNil) := rfl
      have hsymm : nilLeftHomeomorph.symm n =
          ((ofSubRiemannian (n : WNil)).x, (ofSubRiemannian (n : WNil)).z) := rfl
      ext <;> simp [hs, hsymm, hmul, nilLeftHomeomorph_apply, hy]

private theorem nilLeftMeasure_regular :
    @Measure.Regular nilLeftSubgroup (@Subtype.instMeasurableSpace WNil _ nilMeasurableSpace)
      inferInstance nilLeftMeasure := by
  let _ := nilMeasurableSpace; let _ := nilBorelSpace
  let _ : SecondCountableTopology WNil :=
    Nil.WithSubRiemannianMetric.homeomorphProd.isInducing.secondCountableTopology
  let _ : T2Space WNil := Nil.WithSubRiemannianMetric.homeomorphProd.isEmbedding.t2Space
  unfold nilLeftMeasure; exact Measure.Regular.map nilLeftHomeomorph

private noncomputable def nilShearMap (n : nilLeftSubgroup) : nilRightSubgroup :=
  ⟨toSubRiemannian (Nil.mk 0 (ofSubRiemannian (n : WNil)).x 0), ⟨rfl, rfl⟩⟩

private theorem nilShearMap_isFSSC :
    @IsFSSCIntrinsicallyLipschitz WNil nilGroup inferInstance
      nilLeftSubgroup nilRightSubgroup nilSplitting nilShearMap 1 := by
  let _ := nilGroup; let _ := nilIsTopologicalGroup
  let _ := nilMeasurableSpace; let _ := nilBorelSpace; let _ := nilCarnotGroup
  have hmul (x y : WNil) : x * y = toSubRiemannian (ofSubRiemannian x * ofSubRiemannian y) := rfl
  have hinv (x : WNil) : x⁻¹ = toSubRiemannian (ofSubRiemannian x)⁻¹ := rfl
  rw [isFSSCIntrinsicallyLipschitz_iff]; refine ⟨zero_lt_one, fun x hx x' hx' ↦ ?_⟩
  obtain ⟨n₁, rfl⟩ := mem_intrinsicGraph_iff.mp hx
  obtain ⟨n₂, rfl⟩ := mem_intrinsicGraph_iff.mp hx'
  let x₁ := (ofSubRiemannian (n₁ : WNil)).x; let z₁ := (ofSubRiemannian (n₁ : WNil)).z
  let x₂ := (ofSubRiemannian (n₂ : WNil)).x; let z₂ := (ofSubRiemannian (n₂ : WNil)).z
  let l : WNil := toSubRiemannian (Nil.mk (x₂ - x₁) 0 (z₂ - z₁ + x₁ * (x₂ - x₁)))
  let r : WNil := toSubRiemannian (Nil.mk 0 (x₂ - x₁) 0)
  have hu_eq : ((n₁ : WNil) * (nilShearMap n₁ : WNil))⁻¹ *
      ((n₂ : WNil) * (nilShearMap n₂ : WNil)) = l * r := by
    apply ofSubRiemannian.injective
    have hy₁ : (ofSubRiemannian (n₁ : WNil)).y = 0 := n₁.2
    have hy₂ : (ofSubRiemannian (n₂ : WNil)).y = 0 := n₂.2
    ext <;> simp [hmul, hinv, l, r, x₁, z₁, x₂, z₂, nilShearMap, hy₁, hy₂] <;> ring
  have hproj := splitProj_unique nilSplitting (show l ∈ nilLeftSubgroup by rfl)
    (show r ∈ nilRightSubgroup by exact ⟨rfl, rfl⟩) hu_eq
  have hemb (v : EuclideanSpace ℝ (Fin 2)) : CarnotGroup.horizontalEmbed v =
      toSubRiemannian (Nil.mk (v 0) (v 1) (v 0 * v 1 / 2)) := rfl
  have hr_eq : r = CarnotGroup.horizontalEmbed (WithLp.toLp 2 ![0, x₂ - x₁]) := by
    apply ofSubRiemannian.injective; ext <;> simp [r, hemb]
  have hdr : dist (1 : WNil) r = |x₂ - x₁| := by
    rw [hr_eq, CarnotGroup.dist_one_horizontalEmbed, norm_toLp2_eq_sqrt 0 (x₂ - x₁)]
    simp [Real.sqrt_sq_eq_abs]
  have hpi : ‖CarnotGroup.piOne l‖ = |x₂ - x₁| := by
    change ‖(WithLp.toLp 2 ![x₂ - x₁, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ = |x₂ - x₁|
    rw [norm_toLp2_eq_sqrt (x₂ - x₁) 0]; simp [Real.sqrt_sq_eq_abs]
  rw [one_mul, hproj.1, hproj.2]
  calc dist (1 : WNil) r = |x₂ - x₁| := hdr
    _ = ‖CarnotGroup.piOne l‖ := hpi.symm
    _ ≤ CarnotGroup.homNorm l := CarnotGroup.norm_piOne_le_homNorm l
    _ = dist (1 : WNil) l := rfl

private theorem nilGraph_eq :
    @intrinsicGraph WNil nilGroup nilLeftSubgroup nilRightSubgroup nilShearMap =
      {p : WNil | (ofSubRiemannian p).y = (ofSubRiemannian p).x} := by
  let _ := nilGroup
  have hmul (x y : WNil) : x * y = toSubRiemannian (ofSubRiemannian x * ofSubRiemannian y) := rfl
  ext p; simp only [mem_intrinsicGraph_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hp ↦ ?_⟩
  · have hny : (ofSubRiemannian (n : WNil)).y = 0 := n.2; subst hn; simp [hmul, nilShearMap, hny]
  · refine ⟨⟨toSubRiemannian (Nil.mk (ofSubRiemannian p).x 0
      ((ofSubRiemannian p).z - (ofSubRiemannian p).x ^ 2)), rfl⟩, ?_⟩
    apply ofSubRiemannian.injective; ext <;> simp [hmul, hp, nilShearMap, sq]

private theorem nilGraph_measure_eq :
    @Measure.map nilLeftSubgroup WNil (@Subtype.instMeasurableSpace WNil _ nilMeasurableSpace)
      nilMeasurableSpace (fun n : nilLeftSubgroup ↦
        @HMul.hMul _ _ _ (@instHMul _ nilGroup.toMul) (n : WNil) (nilShearMap n : WNil))
      nilLeftMeasure =
      @Measure.map (ℝ × ℝ) WNil inferInstance nilMeasurableSpace
        (fun u : ℝ × ℝ ↦ toSubRiemannian (Nil.mk u.1 u.1 (u.2 + u.1 ^ 2))) volume := by
  let _ := nilGroup; let _ := nilIsTopologicalGroup
  let _ := nilMeasurableSpace; let _ := nilBorelSpace
  have hmul (x y : WNil) : x * y = toSubRiemannian (ofSubRiemannian x * ofSubRiemannian y) := rfl
  have hf_meas : Measurable (fun n : nilLeftSubgroup ↦ (n : WNil) * (nilShearMap n : WNil)) :=
    (continuous_subtype_val.mul (by
      change Continuous (fun n : nilLeftSubgroup ↦
        toSubRiemannian (Nil.mk 0 (ofSubRiemannian (n : WNil)).x 0))
      rw [← Nil.WithSubRiemannianMetric.homeomorphProd.comp_continuous_iff]
      exact continuous_const.prodMk ((continuous_fst.comp
        (Nil.WithSubRiemannianMetric.homeomorphProd.continuous.comp
          continuous_subtype_val)).prodMk continuous_const))).measurable
  have hcomp : (fun n : nilLeftSubgroup ↦ (n : WNil) * (nilShearMap n : WNil)) ∘
        (nilLeftHomeomorph : ℝ × ℝ → nilLeftSubgroup) =
      fun u : ℝ × ℝ ↦ toSubRiemannian (Nil.mk u.1 u.1 (u.2 + u.1 ^ 2)) := by
    funext u; apply ofSubRiemannian.injective
    ext <;> simp [hmul, nilLeftHomeomorph_apply, nilShearMap, sq]
  unfold nilLeftMeasure
  change Measure.map (fun n : nilLeftSubgroup ↦ (n : WNil) * (nilShearMap n : WNil))
      (Measure.map nilLeftHomeomorph volume) = _
  rw [Measure.map_map hf_meas nilLeftHomeomorph.continuous.measurable, hcomp]

/-- Concrete geodesic non-abelian step-`2` Heisenberg witness for `coroll_FSSC`. -/
theorem coroll_FSSC_nil_witness :
    let _ : MeasurableSpace TauCeti.Nil.WithSubRiemannianMetric :=
      borel TauCeti.Nil.WithSubRiemannianMetric
    ∃ Q > (0 : ℝ), IsLocallyAhlforsRegularOn Q
      {p : TauCeti.Nil.WithSubRiemannianMetric |
        (TauCeti.Nil.ofSubRiemannian p).y = (TauCeti.Nil.ofSubRiemannian p).x}
      (Measure.map (fun u : ℝ × ℝ ↦
        TauCeti.Nil.toSubRiemannian (TauCeti.Nil.mk u.1 u.1 (u.2 + u.1 ^ 2)))
        (volume : Measure (ℝ × ℝ))) := by
  let _ := nilGroup; let _ := nilIsTopologicalGroup
  let _ := nilMeasurableSpace; let _ := nilBorelSpace; let _ := nilCarnotGroup
  let _ : nilLeftSubgroup.Normal := nilLeftSubgroup_normal
  let _ : Nontrivial nilLeftSubgroup := ⟨1, nilLeftHomeomorph (1, 0), fun h ↦ by
    have hx := congrArg (fun n : nilLeftSubgroup ↦ (ofSubRiemannian (n : WNil)).x) h
    have hone : (1 : WNil) = toSubRiemannian 1 := rfl
    simp [nilLeftHomeomorph_apply, hone] at hx⟩
  let _ := nilLeftMeasure_isHaar; let _ := nilLeftMeasure_regular
  obtain ⟨Q, hQ_pos, hreg⟩ := coroll_FSSC nilLeftSubgroup_isClosed nilRightSubgroup_isClosed
    nilLeftSubgroup_isHomogeneous nilRightSubgroup_isHomogeneous nilSplitting
    nilLeftMeasure nilShearMap_isFSSC
  rw [nilGraph_eq, nilGraph_measure_eq] at hreg; exact ⟨Q, hQ_pos, hreg⟩

/-- Comprehensive geodesic non-abelian step-`2` Carnot witness on
`TauCeti.Nil.WithSubRiemannianMetric`: constructs the step-`2` Carnot structure matching
`TauCeti.Nil` multiplication, exhibits non-commutativity, closed homogeneous semidirect splitting
`N ⋊ H`, regular Haar measure `μ_N`, and a non-constant FSSC `1`-Lipschitz map `ψ : N → H`
jointly satisfying `ideaCarnot_i`–`iv`, `isLocallyAhlforsRegularOn_of_semidirect_lipschitz`, and
`coroll_FSSC`. -/
theorem nil_carnot_witness :
    ∃ (gInst : Group TauCeti.Nil.WithSubRiemannianMetric)
      (tgInst : @IsTopologicalGroup TauCeti.Nil.WithSubRiemannianMetric _ gInst)
      (mInst : MeasurableSpace TauCeti.Nil.WithSubRiemannianMetric)
      (bInst : @BorelSpace TauCeti.Nil.WithSubRiemannianMetric _ mInst)
      (cInst : @CarnotGroup TauCeti.Nil.WithSubRiemannianMetric gInst _ tgInst mInst bInst)
      (N H : @Subgroup TauCeti.Nil.WithSubRiemannianMetric gInst)
      (_hN_norm : @Subgroup.Normal TauCeti.Nil.WithSubRiemannianMetric gInst N)
      (_hN_nt : Nontrivial N)
      (hsplit : @IsGroupSplitting TauCeti.Nil.WithSubRiemannianMetric gInst N H)
      (μ_N : @Measure N (@Subtype.instMeasurableSpace _ _ mInst)) (ψ : N → H),
      (∀ x y : TauCeti.Nil.WithSubRiemannianMetric,
        @HMul.hMul _ _ _ (@instHMul _ gInst.toMul) x y =
          TauCeti.Nil.toSubRiemannian
            (TauCeti.Nil.ofSubRiemannian x * TauCeti.Nil.ofSubRiemannian y)) ∧
      (∃ x y : TauCeti.Nil.WithSubRiemannianMetric,
        @HMul.hMul _ _ _ (@instHMul _ gInst.toMul) x y ≠
          @HMul.hMul _ _ _ (@instHMul _ gInst.toMul) y x) ∧
      (@CarnotGroup.step _ gInst _ tgInst mInst bInst cInst = 2 ∧
        @CarnotGroup.horDim _ gInst _ tgInst mInst bInst cInst = 2 ∧
        @HomogeneousGroup.homDim _ gInst _ tgInst mInst bInst cInst.toHomogeneousGroup = 4) ∧
      (∃ n₁ n₂ : N, ψ n₁ ≠ ψ n₂) ∧
      ((∃ C > (0 : ℝ), ∀ g p : TauCeti.Nil.WithSubRiemannianMetric,
          dist (@splitProjRight _ gInst N H hsplit g) (@splitProjRight _ gInst N H hsplit p) ≤
            C * dist g p) ∧
        (∃ K ≥ (1 : ℝ),
          @IsLipschitzAtOne _ gInst _ (@splitProjLeft _ gInst N H hsplit) K)) ∧
      (∀ g : TauCeti.Nil.WithSubRiemannianMetric, ∃ L ≥ (1 : ℝ),
        @IsIntrinsicallyLipschitz _ _ inferInstance (@QuotientGroup.mk _ gInst H)
          (@standardSection _ gInst N H hsplit g) L ∧
        Set.range (@standardSection _ gInst N H hsplit g) =
          (fun x ↦ @HMul.hMul _ _ _ (@instHMul _ gInst.toMul) g x) '' (N : Set _)) ∧
      (∃ L : ℝ, ∃ hsec : @IsIntrinsicallyLipschitz _ _ inferInstance
          (@QuotientGroup.mk _ gInst H) (@sectionOfMap _ gInst N H hsplit ψ) L,
        Set.range (@sectionOfMap _ gInst N H hsplit ψ) = @intrinsicGraph _ gInst N H ψ ∧
        @IsFSSCIntrinsicallyLipschitz _ gInst _ N H hsplit
          (@mapOfSection _ gInst N H (@sectionOfMap _ gInst N H hsplit ψ) hsec.leftInverse)
          (L + 1) ∧
        Set.range (@sectionOfMap _ gInst N H hsplit ψ) =
          @intrinsicGraph _ gInst N H
            (@mapOfSection _ gInst N H (@sectionOfMap _ gInst N H hsplit ψ) hsec.leftInverse)) ∧
      @IsFSSCIntrinsicallyLipschitz _ gInst _ N H hsplit ψ 1 ∧
      (∃ Q > (0 : ℝ),
        @IsLocallyAhlforsRegularOn _ _ mInst Q (@intrinsicGraph _ gInst N H ψ)
          (@Measure.map _ _ (@Subtype.instMeasurableSpace _ _ mInst) mInst
            (fun n : N ↦ @HMul.hMul _ _ _ (@instHMul _ gInst.toMul) (n : _) (ψ n : _)) μ_N)) := by
  let _ := nilGroup; let _ := nilIsTopologicalGroup
  let _ := nilMeasurableSpace; let _ := nilBorelSpace; let _ := nilCarnotGroup
  let _ : nilLeftSubgroup.Normal := nilLeftSubgroup_normal
  have hmul (x y : WNil) : x * y = toSubRiemannian (ofSubRiemannian x * ofSubRiemannian y) := rfl
  have hone : (1 : WNil) = toSubRiemannian 1 := rfl
  let hN_nt : Nontrivial nilLeftSubgroup := ⟨1, nilLeftHomeomorph (1, 0), fun h ↦ by
    have hx := congrArg (fun n : nilLeftSubgroup ↦ (ofSubRiemannian (n : WNil)).x) h
    simp [nilLeftHomeomorph_apply, hone] at hx⟩
  let _ := nilLeftMeasure_isHaar; let _ := nilLeftMeasure_regular
  have hd : IsLeftInvariantDist (dist : WNil → WNil → ℝ) :=
    isLeftInvariantDist_iff.mpr fun x y g ↦ CarnotGroup.dist_mul_left g x y
  have hnoncomm : ∃ x y : WNil, x * y ≠ y * x := by
    refine ⟨toSubRiemannian (Nil.mk 1 0 0), toSubRiemannian (Nil.mk 0 1 0), fun h ↦ ?_⟩
    have hz := congrArg (fun p : WNil ↦ (ofSubRiemannian p).z) h; simp [hmul] at hz
  have hhom : HomogeneousGroup.homDim WNil = 4 := by
    rw [HomogeneousGroup.homDim_def]; change ∑ i : Fin 3, (![1, 1, 2] : Fin 3 → ℝ) i = 4
    simp [Fin.sum_univ_three]; norm_num
  have hψ_nc : ∃ n₁ n₂ : nilLeftSubgroup, nilShearMap n₁ ≠ nilShearMap n₂ := by
    refine ⟨1, nilLeftHomeomorph (1, 0), fun h ↦ ?_⟩
    have hy := congrArg (fun m : nilRightSubgroup ↦ (ofSubRiemannian (m : WNil)).y) h
    simp [nilShearMap, nilLeftHomeomorph_apply, hone] at hy
  have h1 := ideaCarnot_i nilLeftSubgroup_isClosed nilRightSubgroup_isClosed
    nilLeftSubgroup_isHomogeneous nilRightSubgroup_isHomogeneous nilSplitting
  obtain ⟨L, hL, hrange⟩ := ideaCarnot_iii hd nilSplitting (Or.inl h1.1) nilShearMap_isFSSC
  have h4 := ideaCarnot_iv hd nilSplitting hL
  have hf := coroll_FSSC nilLeftSubgroup_isClosed nilRightSubgroup_isClosed
    nilLeftSubgroup_isHomogeneous nilRightSubgroup_isHomogeneous nilSplitting
    nilLeftMeasure nilShearMap_isFSSC
  exact ⟨nilGroup, nilIsTopologicalGroup, nilMeasurableSpace, nilBorelSpace, nilCarnotGroup,
    nilLeftSubgroup, nilRightSubgroup, nilLeftSubgroup_normal, hN_nt, nilSplitting,
    nilLeftMeasure, nilShearMap, fun _ _ ↦ rfl, hnoncomm, ⟨rfl, rfl, hhom⟩, hψ_nc,
    h1, fun g ↦ ideaCarnot_ii hd nilSplitting (Or.inl h1.1) g, ⟨L, hL, hrange, h4.1, h4.2⟩,
    nilShearMap_isFSSC, hf⟩

end NilWitness

end Papers.arxiv_2205_02086
