module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, Anh N. Le, Thái Hoàng Lê,
   "Bohr sets in sumsets II: countable abelian groups", arXiv:2207.04150 (v3),
   https://arxiv.org/abs/2207.04150, DOI: https://doi.org/10.1017/fms.2023.49. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.Metrizable.Urysohn
public import Papers.arxiv_2207_04150.FolnerMean

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Data.Set.BoolIndicator
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Symbolic Orbit Closures, Griesmer's Return-Time Lemma, and Furstenberg Correspondence

Compact metrizable symbolic shift systems, Griesmer's return-time finite embeddability lemma, and
Furstenberg's ergodic correspondence principle on countable abelian groups for Griesmer–Le–Lê,
*Bohr sets in sumsets II: countable abelian groups* (`arXiv:2207.04150v3`).

## Main declarations
* `Papers.arxiv_2207_04150.ShiftSpace`, `Papers.arxiv_2207_04150.zeroCyl`,
  `Papers.arxiv_2207_04150.charPoint`, `Papers.arxiv_2207_04150.shiftAction`,
  `Papers.arxiv_2207_04150.orbitClosureSet`, `Papers.arxiv_2207_04150.orbitBasePoint`,
  `Papers.arxiv_2207_04150.shiftHomeo`, `Papers.arxiv_2207_04150.zeroCylSub`: symbolic orbit
  closures and their compact, metrizable, second-countable, Borel, and separable-$L^2$ properties.
* `Papers.arxiv_2207_04150.isFinitelyEmbeddable_shiftHomeo_iUnion_add`,
  `Papers.arxiv_2207_04150.isFinitelyEmbeddable_returnTimes_orbitClosureSet`: Griesmer's
  return-time finite embeddability lemma for sumsets `B + C`.
* `Papers.arxiv_2207_04150.exists_ergodic_shift_measure`,
  `Papers.arxiv_2207_04150.exists_ergodic_shift_measure_three`: Krylov–Bogolyubov and
  Krein–Milman ergodic shift measures realizing Furstenberg's correspondence principle.
* Concrete computation and hypothesis-separation witnesses on `ℤ`:
  `Papers.arxiv_2207_04150.hasUCLim_even_indicator_int`,
  `Papers.arxiv_2207_04150.upperBanachDensity_even_int`,
  `Papers.arxiv_2207_04150.exists_ergodic_shift_measure_even_int`.

## Source correspondence
`main.tex` Proposition 6.2,
Lemma 9.2, and equation `\eqref{eqn:BOAprecAB1}`.
-/

public section
noncomputable section

namespace Papers.arxiv_2207_04150

open Filter Finset MeasureTheory Set TopologicalSpace Topology
open scoped BoundedContinuousFunction ENNReal Pointwise symmDiff

/-! ### Part 1: Symbolic Orbit Closures and Topological / Measurable Structure -/

private def DiscreteCopyShift (G : Type*) : Type _ := G
private instance instAddCommGroupDiscreteCopyShift {G : Type*} [AddCommGroup G] :
    AddCommGroup (DiscreteCopyShift G) := inferInstanceAs (AddCommGroup G)
private instance instCountableDiscreteCopyShift {G : Type*} [Countable G] :
    Countable (DiscreteCopyShift G) := inferInstanceAs (Countable G)
private instance instTopologicalSpaceDiscreteCopyShift {G : Type*} :
    TopologicalSpace (DiscreteCopyShift G) := ⊥
private instance instDiscreteTopologyDiscreteCopyShift {G : Type*} :
    DiscreteTopology (DiscreteCopyShift G) := ⟨rfl⟩
private instance instLocallyConvexSpaceWeakDual {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] : LocallyConvexSpace ℝ (WeakDual ℝ E) :=
  WeakBilin.locallyConvexSpace (B := topDualPairing ℝ E)

/-- Full symbolic space `G → Bool` with the product topology. -/
abbrev ShiftSpace (G : Type*) : Type _ := G → Bool

/-- Clopen zero-coordinate cylinder `{x : ShiftSpace G | x 0 = true}`. -/
def zeroCyl {G : Type*} [Zero G] : Set (ShiftSpace G) := {x : ShiftSpace G | x 0 = true}
/-- Definitional unfolding of `zeroCyl`. -/
theorem zeroCyl_def {G : Type*} [Zero G] :
    (zeroCyl : Set (ShiftSpace G)) = {x : ShiftSpace G | x 0 = true} := by rfl
@[simp] theorem mem_zeroCyl {G : Type*} [Zero G] {x : ShiftSpace G} :
    x ∈ zeroCyl ↔ x 0 = true := by rfl

/-- Characteristic configuration `1_C : ShiftSpace G` of `C ⊆ G`. -/
def charPoint {G : Type*} (C : Set G) : ShiftSpace G := C.boolIndicator
/-- Definitional unfolding of `charPoint`. -/
theorem charPoint_def {G : Type*} (C : Set G) : charPoint C = C.boolIndicator := by rfl
@[simp] theorem charPoint_eq_true_iff {G : Type*} {C : Set G} {g : G} :
    charPoint C g = true ↔ g ∈ C := by
  rw [charPoint_def]; exact (C.mem_iff_boolIndicator g).symm

section OrbitClosure
variable {G : Type*} [AddCommGroup G]

/-- Left shift action `(shiftAction g x) h = x (h + g)` of `G` on `ShiftSpace G`. -/
def shiftAction (g : G) (x : ShiftSpace G) : ShiftSpace G := fun h ↦ x (h + g)
/-- Definitional unfolding of `shiftAction`. -/
theorem shiftAction_def (g : G) (x : ShiftSpace G) :
    shiftAction g x = fun h ↦ x (h + g) := by rfl
@[simp] theorem shiftAction_apply (g : G) (x : ShiftSpace G) (h : G) :
    shiftAction g x h = x (h + g) := by rfl
@[simp] theorem shiftAction_zero (x : ShiftSpace G) : shiftAction (0 : G) x = x := by
  ext h; simp

/-- Additivity of the shift action on `ShiftSpace G`. -/
theorem shiftAction_add (g₁ g₂ : G) (x : ShiftSpace G) :
    shiftAction (g₁ + g₂) x = shiftAction g₁ (shiftAction g₂ x) := by
  ext h; simp [add_assoc, add_comm g₁ g₂]

/-- Continuity of `shiftAction g` in the product topology on `ShiftSpace G`. -/
theorem continuous_shiftAction (g : G) :
    Continuous (shiftAction g : ShiftSpace G → ShiftSpace G) := by
  have heq : (shiftAction g : ShiftSpace G → ShiftSpace G) = fun x h ↦ x (h + g) :=
    funext fun x ↦ shiftAction_def g x
  rw [heq]; exact continuous_pi fun h ↦ continuous_apply (h + g)

/-- Compact `G`-invariant orbit closure `closure {shiftAction g (charPoint C) | g ∈ G}`. -/
def orbitClosureSet (C : Set G) : Set (ShiftSpace G) :=
  closure (Set.range fun g : G ↦ shiftAction g (charPoint C))
/-- Definitional unfolding of `orbitClosureSet`. -/
theorem orbitClosureSet_def (C : Set G) :
    orbitClosureSet C = closure (Set.range fun g : G ↦ shiftAction g (charPoint C)) := by rfl
/-- `orbitClosureSet C` is closed in `ShiftSpace G`. -/
theorem isClosed_orbitClosureSet (C : Set G) : IsClosed (orbitClosureSet C) := by
  rw [orbitClosureSet_def]; exact isClosed_closure

/-- Compactness of `↥(orbitClosureSet C)` as a closed subspace of `G → Bool`. -/
scoped instance instCompactSpaceOrbitClosure (C : Set G) : CompactSpace ↥(orbitClosureSet C) :=
  isCompact_iff_compactSpace.mp (isClosed_orbitClosureSet C).isCompact

/-- Canonical base point `charPoint C` inside `↥(orbitClosureSet C)`. -/
def orbitBasePoint (C : Set G) : ↥(orbitClosureSet C) :=
  ⟨charPoint C, subset_closure ⟨0, shiftAction_zero _⟩⟩
@[simp] theorem coe_orbitBasePoint (C : Set G) :
    (orbitBasePoint C : ShiftSpace G) = charPoint C := by rfl

/-- `↥(orbitClosureSet C)` is always nonempty, witnessed by `orbitBasePoint C`. -/
scoped instance instNonemptyOrbitClosure (C : Set G) : Nonempty ↥(orbitClosureSet C) :=
  ⟨orbitBasePoint C⟩

/-- On a countable abelian group, `↥(orbitClosureSet C)` is second-countable. -/
theorem secondCountableTopology_orbitClosureSet [Countable G] (C : Set G) :
    SecondCountableTopology ↥(orbitClosureSet C) := inferInstance
/-- On a countable abelian group, `↥(orbitClosureSet C)` is metrizable. -/
theorem metrizableSpace_orbitClosureSet [Countable G] (C : Set G) :
    MetrizableSpace ↥(orbitClosureSet C) := inferInstance
/-- On a countable abelian group, the product-subspace σ-algebra on `↥(orbitClosureSet C)` is the
Borel σ-algebra. -/
theorem borelSpace_orbitClosureSet [Countable G] (C : Set G) :
    BorelSpace ↥(orbitClosureSet C) := inferInstance
/-- On a countable abelian group, `↥(orbitClosureSet C)` is countably generated as a measurable
space. -/
theorem countablyGenerated_orbitClosureSet [Countable G] (C : Set G) :
    MeasurableSpace.CountablyGenerated ↥(orbitClosureSet C) := inferInstance
/-- On a countable abelian group, `Lp ℂ 2 μ` is separable for every probability measure `μ` on
`↥(orbitClosureSet C)`. -/
theorem separableSpace_lp_orbitClosureSet [Countable G] (C : Set G)
    (μ : Measure ↥(orbitClosureSet C)) [IsProbabilityMeasure μ] :
    SeparableSpace (Lp ℂ 2 μ) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  infer_instance

/-- Invariance of `orbitClosureSet C` under `shiftAction g`. -/
theorem shiftAction_mem_orbitClosureSet {C : Set G} (g : G) {x : ShiftSpace G}
    (hx : x ∈ orbitClosureSet C) : shiftAction g x ∈ orbitClosureSet C := by
  rw [orbitClosureSet_def] at hx ⊢
  exact closure_minimal
    (by rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩; exact subset_closure ⟨g + s, shiftAction_add _ _ _⟩)
    isClosed_closure (image_closure_subset_closure_image (continuous_shiftAction g) ⟨x, hx, rfl⟩)

/-- Shift homeomorphism `T_g` on the compact orbit closure `↥(orbitClosureSet C)`. -/
def shiftHomeo (C : Set G) (g : G) : ↥(orbitClosureSet C) ≃ₜ ↥(orbitClosureSet C) where
  toFun x := ⟨shiftAction g x.1, shiftAction_mem_orbitClosureSet g x.2⟩
  invFun x := ⟨shiftAction (-g) x.1, shiftAction_mem_orbitClosureSet (-g) x.2⟩
  left_inv x := Subtype.ext <| by
    dsimp only; rw [← shiftAction_add, neg_add_cancel, shiftAction_zero]
  right_inv x := Subtype.ext <| by
    dsimp only; rw [← shiftAction_add, add_neg_cancel, shiftAction_zero]
  continuous_toFun := ((continuous_shiftAction g).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_shiftAction (-g)).comp continuous_subtype_val).subtype_mk _

@[simp] theorem coe_shiftHomeo_apply (C : Set G) (g : G) (x : ↥(orbitClosureSet C)) :
    (shiftHomeo C g x : ShiftSpace G) = shiftAction g x.1 := by rfl
@[simp] theorem shiftHomeo_zero (C : Set G) :
    shiftHomeo C 0 = Homeomorph.refl ↥(orbitClosureSet C) := by
  ext x : 1; exact Subtype.ext (shiftAction_zero x.1)
/-- Group action law `T_{g₁ + g₂} = T_{g₁} ∘ T_{g₂}` for `shiftHomeo`. -/
theorem shiftHomeo_add (C : Set G) (g₁ g₂ : G) (x : ↥(orbitClosureSet C)) :
    shiftHomeo C (g₁ + g₂) x = shiftHomeo C g₁ (shiftHomeo C g₂ x) :=
  Subtype.ext (shiftAction_add g₁ g₂ x.1)
@[simp] theorem shiftHomeo_symm (C : Set G) (g : G) :
    (shiftHomeo C g).symm = shiftHomeo C (-g) := by
  ext x : 1; rfl

/-- The `G`-orbit of `orbitBasePoint C` is dense in `↥(orbitClosureSet C)`. -/
theorem denseRange_shiftHomeo_orbitBasePoint (C : Set G) :
    DenseRange (fun g : G ↦ shiftHomeo C g (orbitBasePoint C)) := by
  have himg : Subtype.val '' Set.range (fun g : G ↦ shiftHomeo C g (orbitBasePoint C)) =
      Set.range (fun g : G ↦ shiftAction g (charPoint C)) := by ext y; simp
  rw [DenseRange, Topology.IsInducing.subtypeVal.dense_iff]; rintro ⟨x, hx⟩
  rw [himg]; exact (orbitClosureSet_def C ▸ hx)

private def shiftContMap (C : Set G) (g : G) : C(↥(orbitClosureSet C), ↥(orbitClosureSet C)) :=
  ⟨shiftHomeo C g, (shiftHomeo C g).continuous⟩

/-- Clopen zero-coordinate cylinder inside `↥(orbitClosureSet C)`. -/
def zeroCylSub (C : Set G) : Set ↥(orbitClosureSet C) := Subtype.val ⁻¹' zeroCyl
/-- Definitional unfolding of `zeroCylSub`. -/
theorem zeroCylSub_def (C : Set G) : zeroCylSub C = Subtype.val ⁻¹' zeroCyl := by rfl
@[simp] theorem mem_zeroCylSub {C : Set G} {x : ↥(orbitClosureSet C)} :
    x ∈ zeroCylSub C ↔ x.1 0 = true := by rfl
/-- Clopenness of `zeroCylSub C` inside `↥(orbitClosureSet C)`. -/
theorem isClopen_zeroCylSub (C : Set G) : IsClopen (zeroCylSub C) := by
  rw [zeroCylSub_def, zeroCyl_def]
  exact ((isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply 0)).preimage
    continuous_subtype_val
/-- Measurability of `zeroCylSub C` on countable groups. -/
theorem measurableSet_zeroCylSub [Countable G] (C : Set G) : MeasurableSet (zeroCylSub C) :=
  (isClopen_zeroCylSub C).isOpen.measurableSet

/-! ### Part 2: Griesmer's Return-Time Finite Embeddability Lemma -/

/-- For any `B, C ⊆ G` and `x : ↥(orbitClosureSet C)`, the return-time set to
`⋃ b ∈ B, shiftHomeo C b '' zeroCylSub C` is finitely embeddable in `B + C`. -/
theorem isFinitelyEmbeddable_shiftHomeo_iUnion_add (B C : Set G) (x : ↥(orbitClosureSet C)) :
    IsFinitelyEmbeddable
      {g : G | shiftHomeo C g x ∈ ⋃ b ∈ B, shiftHomeo C b '' zeroCylSub C} (B + C) := by
  rw [isFinitelyEmbeddable_def]; intro F hF
  have hex (s : ↥F) : ∃ b ∈ B, shiftHomeo C (s.1 - b) x ∈ zeroCylSub C := by
    rcases Set.mem_iUnion₂.mp (hF s.2) with ⟨b, hbB, y, hyC, hyx⟩
    have hxy : shiftHomeo C (-b) (shiftHomeo C s.1 x) = y := by
      rw [← hyx, ← shiftHomeo_add, neg_add_cancel, shiftHomeo_zero]; rfl
    exact ⟨b, hbB, by simpa [sub_eq_neg_add, shiftHomeo_add, hxy] using hyC⟩
  choose bOf hb_mem hb_cyl using hex
  have hU_open : IsOpen (⋂ s : ↥F, shiftHomeo C (s.1 - bOf s) ⁻¹' zeroCylSub C) :=
    isOpen_iInter_of_finite fun s ↦
      (isClopen_zeroCylSub C).isOpen.preimage (shiftHomeo C (s.1 - bOf s)).continuous
  obtain ⟨t, htU⟩ := (denseRange_shiftHomeo_orbitBasePoint C).exists_mem_open hU_open
    ⟨x, Set.mem_iInter.mpr hb_cyl⟩
  refine ⟨t, fun s hs ↦ ?_⟩
  have hst := (Set.mem_iInter.mp htU) ⟨s, hs⟩
  rw [Set.mem_preimage, ← shiftHomeo_add] at hst
  exact ⟨bOf ⟨s, hs⟩, hb_mem ⟨s, hs⟩, (s - bOf ⟨s, hs⟩) + t,
    by simpa [mem_zeroCylSub] using hst, by abel_nf⟩

/-- Return-time sets `{g : G | shiftAction g x ∈ zeroCyl}` of points in `orbitClosureSet C` are
finitely embeddable in `C`. -/
theorem isFinitelyEmbeddable_returnTimes_orbitClosureSet (C : Set G) {x : ShiftSpace G}
    (hx : x ∈ orbitClosureSet C) :
    IsFinitelyEmbeddable {g : G | shiftAction g x ∈ zeroCyl} C := by
  simpa [zeroCylSub_def, zeroCyl_def] using
    isFinitelyEmbeddable_shiftHomeo_iUnion_add ({(0 : G)} : Set G) C ⟨x, hx⟩

/-! ### Part 3: Krylov–Bogolyubov States and Furstenberg's Ergodic Correspondence -/

private def zeroCylContinuousMap (C : Set G) : C(↥(orbitClosureSet C), ℝ) :=
  ⟨fun x ↦ if x.1 0 then 1 else 0,
    (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      ((continuous_apply 0).comp continuous_subtype_val)⟩

private theorem zeroCylContinuousMap_eq_indicator (C : Set G) (x : ↥(orbitClosureSet C)) :
    zeroCylContinuousMap C x = (zeroCylSub C).indicator 1 x := by
  by_cases h : x.1 0 = true <;> simp [zeroCylContinuousMap, mem_zeroCylSub, h]

private def interCylContinuousMap (C : Set G) (D : Finset G) : C(↥(orbitClosureSet C), ℝ) :=
  ∏ g ∈ D, (zeroCylContinuousMap C).comp (shiftContMap C g)

private theorem interCylContinuousMap_eq_indicator (C : Set G) (D : Finset G)
    (x : ↥(orbitClosureSet C)) :
    interCylContinuousMap C D x = (⋂ g ∈ D, shiftHomeo C g ⁻¹' zeroCylSub C).indicator 1 x := by
  rw [interCylContinuousMap, ContinuousMap.coe_prod, Finset.prod_apply]
  by_cases hx : x ∈ ⋂ g ∈ D, shiftHomeo C g ⁻¹' zeroCylSub C
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    refine Finset.prod_eq_one fun g hg ↦ ?_
    have hxg : shiftHomeo C g x ∈ zeroCylSub C := (Set.mem_iInter₂.mp hx) g hg
    change zeroCylContinuousMap C (shiftHomeo C g x) = 1
    rw [zeroCylContinuousMap_eq_indicator, Set.indicator_of_mem hxg, Pi.one_apply]
  · rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_iInter, not_forall] at hx; rcases hx with ⟨g, hg, hxg⟩
    have hxg' : shiftHomeo C g x ∉ zeroCylSub C := hxg
    refine Finset.prod_eq_zero hg ?_
    change zeroCylContinuousMap C (shiftHomeo C g x) = 0
    rw [zeroCylContinuousMap_eq_indicator, Set.indicator_of_notMem hxg']

private theorem interCylContinuousMap_orbitBasePoint (C : Set G) (D : Finset G) (t : G) :
    interCylContinuousMap C D (shiftHomeo C t (orbitBasePoint C)) =
      (⋂ g ∈ D, (-g) +ᵥ C).indicator 1 t := by
  rw [interCylContinuousMap_eq_indicator]
  have hiff : shiftHomeo C t (orbitBasePoint C) ∈ ⋂ g ∈ D, shiftHomeo C g ⁻¹' zeroCylSub C ↔
      t ∈ ⋂ g ∈ D, (-g) +ᵥ C := by
    simp only [Set.mem_iInter, Set.mem_preimage, ← shiftHomeo_add, mem_zeroCylSub,
      coe_shiftHomeo_apply, coe_orbitBasePoint, shiftAction_apply, add_zero,
      charPoint_eq_true_iff, mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, add_comm]
  by_cases ht : t ∈ ⋂ g ∈ D, (-g) +ᵥ C <;> simp [hiff, ht]

private def invStates (C : Set G) : Set (WeakDual ℝ C(↥(orbitClosureSet C), ℝ)) :=
  {φ | (∀ h : C(↥(orbitClosureSet C), ℝ), 0 ≤ h → 0 ≤ φ h) ∧ φ 1 = 1 ∧
    ∀ (g : G) (h : C(↥(orbitClosureSet C), ℝ)), φ (h.comp (shiftContMap C g)) = φ h}

private theorem isCompact_invStates (C : Set G) : IsCompact (invStates C) := by
  refine (WeakDual.isCompact_closedBall 0 1).of_isClosed_subset ?_ fun φ hφ ↦ ?_
  · simp only [invStates, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun h ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (WeakDual.eval_continuous h)).inter
      ((isClosed_eq (WeakDual.eval_continuous 1) continuous_const).inter
        (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
          isClosed_eq (WeakDual.eval_continuous _) (WeakDual.eval_continuous _)))
  · rcases hφ with ⟨hpos, hone, -⟩
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ ?_
    rw [one_mul, WeakDual.toStrongDual_apply, Real.norm_eq_abs, abs_le]
    have h1 := hpos (h + ‖h‖ • 1) fun x ↦ by
      simpa [ContinuousMap.add_apply] using neg_le_iff_add_nonneg.mp (h.neg_norm_le_apply x)
    have h2 := hpos (‖h‖ • 1 - h) fun x ↦ by
      simpa [ContinuousMap.sub_apply] using sub_nonneg.mpr (h.apply_le_norm x)
    simp only [map_add, map_sub, map_smul, hone, smul_eq_mul, mul_one] at h1 h2
    exact ⟨by linarith, by linarith⟩

private theorem invStates_interCyl_le_upperBanachDensity [Countable G] (C : Set G)
    {φ : WeakDual ℝ C(↥(orbitClosureSet C), ℝ)} (hφ : φ ∈ invStates C) (D : Finset G) :
    φ (interCylContinuousMap C D) ≤ upperBanachDensity (⋂ g ∈ D, (-g) +ᵥ C) := by
  rcases hφ with ⟨hpos, hone, hinv⟩
  obtain ⟨F₀, hF₀⟩ := exists_isFolnerSeq G
  let A_D : Set G := ⋂ g ∈ D, (-g) +ᵥ C
  let M : ℕ → ℝ := fun N ↦ ⨆ t : G, folnerDensity (fun K ↦ translateFinset t (F₀ K)) A_D N
  have hle_M (N : ℕ) : φ (interCylContinuousMap C D) ≤ M N := by
    let avg : C(↥(orbitClosureSet C), ℝ) :=
      (((F₀ N).card : ℝ)⁻¹) • ∑ g ∈ F₀ N, (interCylContinuousMap C D).comp (shiftContMap C g)
    have hφ_avg : φ avg = φ (interCylContinuousMap C D) := by
      simp [avg, map_smul, map_sum, hinv, (hF₀.cast_card_pos N).ne']
    have horb (t : G) : avg (shiftHomeo C t (orbitBasePoint C)) ≤ M N := by
      have hval : avg (shiftHomeo C t (orbitBasePoint C)) =
          folnerDensity (fun K ↦ translateFinset t (F₀ K)) A_D N := by
        simp only [avg, shiftContMap, folnerDensity_def, sum_translateFinset, card_translateFinset,
          div_eq_inv_mul, ContinuousMap.smul_apply, ContinuousMap.coe_sum, Finset.sum_apply,
          smul_eq_mul, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        congr 1; refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [← shiftHomeo_add, add_comm g t]
        exact interCylContinuousMap_orbitBasePoint C D (t + g)
      rw [hval]; exact le_ciSup (bddAbove_translate_folnerDensity F₀ A_D N) t
    have hall (x : ↥(orbitClosureSet C)) : avg x ≤ M N :=
      closure_minimal (Set.range_subset_iff.mpr horb) (isClosed_le avg.continuous continuous_const)
        ((denseRange_shiftHomeo_orbitBasePoint C).closure_eq ▸ Set.mem_univ x)
    have hφ_sub := hpos (M N • 1 - avg) fun x ↦ by
      simpa [ContinuousMap.sub_apply, ContinuousMap.smul_apply] using sub_nonneg.mpr (hall x)
    simp only [map_sub, map_smul, hone, smul_eq_mul, mul_one, hφ_avg] at hφ_sub; linarith
  exact (le_limsup_of_frequently_le (Frequently.of_forall hle_M)
    ⟨1, eventually_map.mpr <| Eventually.of_forall fun N ↦ ciSup_le fun _ ↦
      folnerDensity_le_one _ _ N⟩).trans (limsup_iSup_folnerDensity_le_upperBanachDensity hF₀ A_D)

private theorem exists_attaining_invState [Countable G] (C : Set G) :
    ∃ φ ∈ invStates C, φ (zeroCylContinuousMap C) = upperBanachDensity C := by
  let Cd : Set (DiscreteCopyShift G) := C
  let Gm := Multiplicative (DiscreteCopyShift G)
  obtain ⟨ν, hν_inv, hν_eq⟩ := exists_invariantMean_apply_eq_upperBanachDensity Cd
  let r : Gm → ↥(orbitClosureSet C) :=
    fun x ↦ shiftHomeo C (Multiplicative.toAdd x : G) (orbitBasePoint C)
  let pull (h : C(↥(orbitClosureSet C), ℝ)) : TauCeti.UCB Gm :=
    (TauCeti.UCB.discreteAlgEquiv Gm).symm
      ((BoundedContinuousFunction.mkOfCompact h).compContinuous ⟨r, continuous_of_discreteTopology⟩)
  have hpull (h : C(↥(orbitClosureSet C), ℝ)) (x : Gm) : (pull h : Gm →ᵇ ℝ) x = h (r x) := by
    simp [pull]
  let φ : WeakDual ℝ C(↥(orbitClosureSet C), ℝ) := StrongDual.toWeakDual <| LinearMap.mkContinuous
    { toFun h := ν (pull h)
      map_add' h₁ h₂ := by rw [← map_add]; congr 1; ext x; simp [hpull]
      map_smul' c h := by rw [← map_smul, RingHom.id_apply]; congr 1; ext x; simp [hpull] } 1
    (fun h ↦ by
      rw [one_mul, Real.norm_eq_abs, abs_le]
      exact ⟨ν.le_apply_of_forall_le fun x ↦ by rw [hpull]; exact h.neg_norm_le_apply _,
        ν.apply_le_of_forall_le fun x ↦ by rw [hpull]; exact h.apply_le_norm _⟩)
  refine ⟨φ, ⟨fun h hh ↦ ν.le_apply_of_forall_le fun x ↦ ?_, ?_, fun g h ↦ ?_⟩, ?_⟩
  · rw [hpull]; exact hh (r x)
  · change ν (pull 1) = 1; rw [show pull 1 = 1 by ext x; simp [hpull], ν.map_one]
  · change ν (pull (h.comp (shiftContMap C g))) = ν (pull h)
    rw [← hν_inv.apply_leftTranslation (Multiplicative.ofAdd (show DiscreteCopyShift G from g))]
    congr 1; ext x; rw [hpull, TauCeti.UCB.leftTranslation_apply, hpull]
    simp only [ContinuousMap.comp_apply, shiftContMap, ContinuousMap.coe_mk, r, ← shiftHomeo_add]
    refine congrArg (fun k ↦ h (shiftHomeo C k (orbitBasePoint C))) ?_
    change g + (-g + (Multiplicative.toAdd x : G)) = (Multiplicative.toAdd x : G); abel
  · change ν (pull (zeroCylContinuousMap C)) = upperBanachDensity Cd
    rw [← hν_eq]; congr 1; ext x; rw [hpull, setIndicatorUCB_apply]
    let gx : G := Multiplicative.toAdd x
    change (if charPoint C (0 + gx) = true then (1 : ℝ) else 0) = C.indicator 1 gx
    by_cases hx : gx ∈ C <;> simp [hx]

private theorem exists_extreme_attaining_invState [Countable G] (C : Set G) :
    ∃ φ ∈ (invStates C).extremePoints ℝ, φ (zeroCylContinuousMap C) = upperBanachDensity C := by
  have hzero_le {ψ : WeakDual ℝ C(↥(orbitClosureSet C), ℝ)} (hψ : ψ ∈ invStates C) :
      ψ (zeroCylContinuousMap C) ≤ upperBanachDensity C := by
    have h1 : interCylContinuousMap C ({(0 : G)} : Finset G) = zeroCylContinuousMap C := by
      ext x; simp [interCylContinuousMap, shiftContMap]
    have h2 : (⋂ g ∈ ({(0 : G)} : Finset G), (-g) +ᵥ C) = C := by ext x; simp
    simpa only [h1, h2] using invStates_interCyl_le_upperBanachDensity C hψ {(0 : G)}
  have hcomp : IsCompact {φ ∈ invStates C | φ (zeroCylContinuousMap C) = upperBanachDensity C} :=
    (isCompact_invStates C).inter_right (isClosed_eq (WeakDual.eval_continuous _) continuous_const)
  obtain ⟨φ₀, hφ₀_inv, hφ₀_val⟩ := exists_attaining_invState C
  obtain ⟨φ, ⟨hφ_inv, hφ_val⟩, hφ_ext⟩ := hcomp.extremePoints_nonempty ⟨φ₀, hφ₀_inv, hφ₀_val⟩
  refine ⟨φ, ⟨hφ_inv, fun φ₁ hφ₁ φ₂ hφ₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩, hφ_val⟩
  have heval : a * φ₁ (zeroCylContinuousMap C) + b * φ₂ (zeroCylContinuousMap C) =
      upperBanachDensity C := by
    simpa [hφ_val] using congrArg (fun ψ : WeakDual ℝ C(↥(orbitClosureSet C), ℝ) ↦
      WeakDual.toStrongDual ψ (zeroCylContinuousMap C)) hcomb
  have hsum_d : a * upperBanachDensity C + b * upperBanachDensity C = upperBanachDensity C := by
    rw [← add_mul, hab, one_mul]
  have hle₁ := hzero_le hφ₁; have hle₂ := hzero_le hφ₂
  have heq₁ : φ₁ (zeroCylContinuousMap C) = upperBanachDensity C := by
    by_contra hne; linarith [heval, hsum_d, mul_lt_mul_of_pos_left (lt_of_le_of_ne hle₁ hne) ha,
      mul_le_mul_of_nonneg_left hle₂ hb.le]
  have heq₂ : φ₂ (zeroCylContinuousMap C) = upperBanachDensity C := by
    by_contra hne; linarith [heval, hsum_d, mul_le_mul_of_nonneg_left hle₁ ha.le,
      mul_lt_mul_of_pos_left (lt_of_le_of_ne hle₂ hne) hb]
  exact hφ_ext ⟨hφ₁, heq₁⟩ ⟨hφ₂, heq₂⟩ ⟨a, b, ha, hb, hab, hcomb⟩

private theorem integrable_contMap {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (h : C(X, ℝ)) : Integrable h μ :=
  h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)

private def probMeasureToWeakDual {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν] :
    WeakDual ℝ C(X, ℝ) :=
  StrongDual.toWeakDual <| LinearMap.mkContinuous
    { toFun h := ∫ x, h x ∂ν
      map_add' h₁ h₂ := integral_add (integrable_contMap ν h₁) (integrable_contMap ν h₂)
      map_smul' _ _ := by simp [integral_const_mul] } 1
    (fun h ↦ by
      simpa using norm_integral_le_of_norm_le_const (μ := ν)
        (Eventually.of_forall fun x ↦ h.norm_coe_le_norm x))

private theorem condProb_mem_invStates [Countable G] {C : Set G}
    {μ : Measure ↥(orbitClosureSet C)} [IsProbabilityMeasure μ]
    (hmp : ∀ g : G, MeasurePreserving (shiftHomeo C g) μ μ)
    {S : Set ↥(orbitClosureSet C)} (hS : MeasurableSet S) (hS0 : μ S ≠ 0)
    (hS_inv : ∀ g : G, μ ((shiftHomeo C g ⁻¹' S) ∆ S) = 0) :
    ∃ (ν : Measure ↥(orbitClosureSet C)) (_ : IsProbabilityMeasure ν),
      ν = (μ S)⁻¹ • μ.restrict S ∧ probMeasureToWeakDual ν ∈ invStates C ∧
      ∀ h : C(↥(orbitClosureSet C), ℝ),
        (μ S).toReal * (probMeasureToWeakDual ν h) = ∫ x in S, h x ∂μ := by
  let ν : Measure ↥(orbitClosureSet C) := (μ S)⁻¹ • μ.restrict S
  have hν : IsProbabilityMeasure ν :=
    ⟨by simp [ν, ENNReal.inv_mul_cancel hS0 (measure_ne_top μ S)]⟩
  have hψ (h : C(↥(orbitClosureSet C), ℝ)) :
      probMeasureToWeakDual ν h = ((μ S).toReal)⁻¹ * ∫ x in S, h x ∂μ := by
    simp [probMeasureToWeakDual, ν, integral_smul_measure, ENNReal.toReal_inv]
  refine ⟨ν, hν, rfl,
    ⟨fun h hh ↦ integral_nonneg hh, by change ∫ _x, (1 : ℝ) ∂ν = 1; simp, fun g h ↦ ?_⟩,
    fun h ↦ by
      rw [hψ, mul_inv_cancel_left₀ (ENNReal.toReal_ne_zero.mpr ⟨hS0, measure_ne_top μ S⟩)]⟩
  rw [hψ, hψ]; congr 1
  have hae : shiftHomeo C g ⁻¹' S =ᵐ[μ] S :=
    ae_eq_set.mpr ⟨measure_mono_null (fun _ hx ↦ Or.inl hx) (hS_inv g),
      measure_mono_null (fun _ hx ↦ Or.inr hx) (hS_inv g)⟩
  rw [← setIntegral_congr_set hae,
    show (∫ x in shiftHomeo C g ⁻¹' S, (h.comp (shiftContMap C g)) x ∂μ) =
      ∫ x, (S.indicator h) (shiftHomeo C g x) ∂μ by
      rw [← integral_indicator (hS.preimage (shiftHomeo C g).measurable)]; rfl,
    (hmp g).integral_comp (shiftHomeo C g).measurableEmbedding, integral_indicator hS]

/-- **Furstenberg's Ergodic Correspondence Principle** on countable abelian groups: for every
`C ⊆ G`, there exists a regular `G`-shift-invariant ergodic Borel probability measure `μ` on
`↥(orbitClosureSet C)` attaining `upperBanachDensity C` on `zeroCylSub C` and satisfying the
finite-intersection upper Banach density bound. -/
theorem exists_ergodic_shift_measure [Countable G] (C : Set G) :
    ∃ μ : Measure ↥(orbitClosureSet C),
      IsProbabilityMeasure μ ∧ μ.Regular ∧
      (∀ g : G, MeasurePreserving (shiftHomeo C g) μ μ) ∧
      (∀ E : Set ↥(orbitClosureSet C), MeasurableSet E →
        (∀ g : G, μ ((shiftHomeo C g ⁻¹' E) ∆ E) = 0) → μ E = 0 ∨ μ E = 1) ∧
      μ.real (zeroCylSub C) = upperBanachDensity C ∧
      ∀ D : Finset G,
        μ.real (⋂ g ∈ D, shiftHomeo C g ⁻¹' zeroCylSub C) ≤
          upperBanachDensity (⋂ g ∈ D, (-g) +ᵥ C) := by
  obtain ⟨φ, ⟨⟨hpos, hone, hinv⟩, hφ_ext⟩, hφ_val⟩ := exists_extreme_attaining_invState C
  let L : C(↥(orbitClosureSet C), ℝ) →ₗ[ℝ] ℝ := (WeakDual.toStrongDual φ).toLinearMap
  obtain ⟨μ, hprob, hreg, hμ_div⟩ :=
    LinearMap.exists_isProbabilityMeasure_integral_eq_div L
      (by change (0 : ℝ) < φ 1; rw [hone]; exact zero_lt_one) hpos
  have hμ_int (h : C(↥(orbitClosureSet C), ℝ)) : ∫ x, h x ∂μ = φ h := by
    simpa [L, hone] using hμ_div h
  have hmp (g : G) : MeasurePreserving (shiftHomeo C g) μ μ := by
    refine ⟨(shiftHomeo C g).measurable, ?_⟩
    have : IsProbabilityMeasure (Measure.map (shiftHomeo C g) μ) :=
      ⟨by rw [Measure.map_apply (shiftHomeo C g).measurable MeasurableSet.univ,
            Set.preimage_univ, measure_univ]⟩
    exact Measure.ext_of_integral_eq_on_compactlySupported fun f ↦
      (integral_map (shiftHomeo C g).measurable.aemeasurable
        f.continuous.aestronglyMeasurable).trans
        ((hμ_int (f.toContinuousMap.comp (shiftContMap C g))).trans
          ((hinv g f.toContinuousMap).trans (hμ_int f.toContinuousMap).symm))
  refine ⟨μ, hprob, hreg, hmp, ?_, ?_, ?_⟩
  · intro E hE hE_inv
    rcases eq_or_ne (μ E) 0 with hE0 | hE0; · exact Or.inl hE0
    rcases eq_or_ne (μ E) 1 with hE1 | hE1; · exact Or.inr hE1
    exfalso
    have hsum_prob : μ E + μ Eᶜ = 1 := by rw [measure_add_measure_compl hE, measure_univ]
    have hEc0 : μ Eᶜ ≠ 0 := fun hc ↦ hE1 (by rwa [hc, add_zero] at hsum_prob)
    have hEc_inv (g : G) : μ ((shiftHomeo C g ⁻¹' Eᶜ) ∆ Eᶜ) = 0 := by
      rw [show (shiftHomeo C g ⁻¹' Eᶜ) ∆ Eᶜ = (shiftHomeo C g ⁻¹' E) ∆ E by
        ext x; by_cases h1 : x ∈ shiftHomeo C g ⁻¹' E <;> by_cases h2 : x ∈ E <;>
          simp [mem_symmDiff, h1, h2]]
      exact hE_inv g
    obtain ⟨μ₁, hμ₁, hμ₁_eq, hφ₁_inv, hφ₁_mul⟩ := condProb_mem_invStates hmp hE hE0 hE_inv
    obtain ⟨μ₂, hμ₂, -, hφ₂_inv, hφ₂_mul⟩ := condProb_mem_invStates hmp hE.compl hEc0 hEc_inv
    let a : ℝ := (μ E).toReal; let b : ℝ := (μ Eᶜ).toReal
    have hab : a + b = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top μ E) (measure_ne_top μ Eᶜ), hsum_prob,
        ENNReal.toReal_one]
    have hcomb : a • probMeasureToWeakDual μ₁ + b • probMeasureToWeakDual μ₂ = φ :=
      (WeakDual.toStrongDual_inj _ _).mp <| ContinuousLinearMap.ext fun h ↦ by
        simp only [map_add, map_smul, add_apply, smul_apply, WeakDual.toStrongDual_apply,
          smul_eq_mul, a, b]
        rw [hφ₁_mul h, hφ₂_mul h, integral_add_compl hE (integrable_contMap μ h), hμ_int]
    have hφ₁_eq : probMeasureToWeakDual μ₁ = φ := hφ_ext hφ₁_inv hφ₂_inv
      ⟨a, b, ENNReal.toReal_pos hE0 (measure_ne_top μ E),
        ENNReal.toReal_pos hEc0 (measure_ne_top μ Eᶜ), hab, hcomb⟩
    have hμ₁_μ : μ₁ = μ := Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ by
      change probMeasureToWeakDual μ₁ f.toContinuousMap = ∫ x, f.toContinuousMap x ∂μ
      rw [hφ₁_eq, hμ_int]
    exact hEc0 (by rw [← hμ₁_μ, hμ₁_eq]; simp [Measure.restrict_apply hE.compl])
  · rw [← integral_indicator_one (measurableSet_zeroCylSub C),
      show (zeroCylSub C).indicator (1 : ↥(orbitClosureSet C) → ℝ) = zeroCylContinuousMap C from
        funext fun x ↦ (zeroCylContinuousMap_eq_indicator C x).symm, hμ_int, hφ_val]
  · intro D
    have hmeas : MeasurableSet (⋂ g ∈ D, shiftHomeo C g ⁻¹' zeroCylSub C) :=
      MeasurableSet.biInter D.countable_toSet fun g _ ↦
        (measurableSet_zeroCylSub C).preimage (shiftHomeo C g).measurable
    rw [← integral_indicator_one hmeas,
      show (⋂ g ∈ D, shiftHomeo C g ⁻¹' zeroCylSub C).indicator
        (1 : ↥(orbitClosureSet C) → ℝ) = interCylContinuousMap C D from
        funext fun x ↦ (interCylContinuousMap_eq_indicator C D x).symm, hμ_int]
    exact invStates_interCyl_le_upperBanachDensity C ⟨hpos, hone, hinv⟩ D

/-- Three-fold Furstenberg correspondence specialization for `C ∩ ((-w₁) +ᵥ C) ∩ ((-w₂) +ᵥ C)`. -/
theorem exists_ergodic_shift_measure_three [Countable G] (C : Set G) :
    ∃ μ : Measure ↥(orbitClosureSet C),
      IsProbabilityMeasure μ ∧ μ.Regular ∧
      (∀ g : G, MeasurePreserving (shiftHomeo C g) μ μ) ∧
      (∀ E : Set ↥(orbitClosureSet C), MeasurableSet E →
        (∀ g : G, μ ((shiftHomeo C g ⁻¹' E) ∆ E) = 0) → μ E = 0 ∨ μ E = 1) ∧
      μ.real (zeroCylSub C) = upperBanachDensity C ∧
      ∀ w₁ w₂ : G,
        μ.real (zeroCylSub C ∩ shiftHomeo C w₁ ⁻¹' zeroCylSub C ∩
          shiftHomeo C w₂ ⁻¹' zeroCylSub C) ≤
            upperBanachDensity (C ∩ ((-w₁) +ᵥ C) ∩ ((-w₂) +ᵥ C)) := by
  classical
  obtain ⟨μ, hprob, hreg, hmp, herg, hzero, hinter⟩ := exists_ergodic_shift_measure C
  refine ⟨μ, hprob, hreg, hmp, herg, hzero, fun w₁ w₂ ↦ ?_⟩
  have h1 : (⋂ g ∈ ({0, w₁, w₂} : Finset G), shiftHomeo C g ⁻¹' zeroCylSub C) =
      zeroCylSub C ∩ shiftHomeo C w₁ ⁻¹' zeroCylSub C ∩ shiftHomeo C w₂ ⁻¹' zeroCylSub C := by
    ext x; simp [Set.mem_inter_iff, and_assoc]
  have h2 : (⋂ g ∈ ({0, w₁, w₂} : Finset G), (-g) +ᵥ C) =
      C ∩ ((-w₁) +ᵥ C) ∩ ((-w₂) +ᵥ C) := by
    ext x; simp [Set.mem_inter_iff, and_assoc]
  simpa only [h1, h2] using hinter {0, w₁, w₂}
end OrbitClosure

/-! ### Part 4: Concrete Witnesses and Hypothesis Separation on `ℤ` -/

section Witnesses

/-- Indicator of the even integers has uniform Cesàro limit `1 / 2` on `ℤ`. -/
theorem hasUCLim_even_indicator_int :
    HasUCLim ({n : ℤ | Even n}.indicator (1 : ℤ → ℝ)) (1 / 2) := by
  rw [hasUCLim_def]; intro F hF
  let f : ℤ → ℝ := {n : ℤ | Even n}.indicator 1
  change Tendsto (fun N ↦ (((F N).card : ℝ)⁻¹) • ∑ x ∈ F N, f x) atTop (𝓝 (1 / 2))
  have hpair (x : ℤ) : f (1 + x) + f x = 1 := by
    dsimp only [f]
    by_cases hx : Even x
    · have hx1 : ¬ Even (1 + x) := by rcases hx with ⟨k, rfl⟩; rintro ⟨m, hm⟩; omega
      rw [Set.indicator_of_notMem hx1, Set.indicator_of_mem hx, Pi.one_apply, zero_add]
    · rcases Int.not_even_iff_odd.mp hx with ⟨k, rfl⟩
      have hx1 : Even (1 + (2 * k + 1)) := ⟨k + 1, by ring⟩
      rw [Set.indicator_of_mem hx1, Set.indicator_of_notMem hx, Pi.one_apply, add_zero]
  have hfb (x : ℤ) : ‖f x‖ ≤ 1 := by dsimp only [f]; by_cases hx : Even x <;> simp [hx]
  have hdiff : Tendsto (fun N ↦ (((F N).card : ℝ)⁻¹) •
      (∑ x ∈ F N, f (1 + x) - ∑ x ∈ F N, f x)) atTop (𝓝 0) :=
    MeasureTheory.tendsto_folner_shift_sub_zero hfb ((isFolnerSeq_iff_isAddFolnerSeq F).mp hF) 1
  have hident (N : ℕ) : (((F N).card : ℝ)⁻¹) • ∑ x ∈ F N, f x =
      1 / 2 - (1 / 2) * ((((F N).card : ℝ)⁻¹) • (∑ x ∈ F N, f (1 + x) - ∑ x ∈ F N, f x)) := by
    have hpos : ((F N).card : ℝ) ≠ 0 := (hF.cast_card_pos N).ne'
    have hsum1 : ∑ x ∈ F N, (f (1 + x) + f x) = ((F N).card : ℝ) := by simp_rw [hpair]; simp
    rw [Finset.sum_add_distrib] at hsum1; simp only [smul_eq_mul]; field_simp [hpos]; linarith
  simp_rw [hident]
  simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (hdiff.const_mul (1 / 2 : ℝ))

/-- Exact computation witness: `upperBanachDensity {n : ℤ | Even n} = 1 / 2`. -/
theorem upperBanachDensity_even_int : upperBanachDensity {n : ℤ | Even n} = 1 / 2 := by
  obtain ⟨F₀, hF₀⟩ := exists_isFolnerSeq ℤ
  have hall {F : ℕ → Finset ℤ} (hF : IsFolnerSeq F) :
      folnerUpperDensity F {n : ℤ | Even n} = 1 / 2 := by
    have hlim := (hasUCLim_def _ _).mp hasUCLim_even_indicator_int F hF
    have heq : (fun N ↦ (((F N).card : ℝ)⁻¹) • ∑ g ∈ F N,
        ({n : ℤ | Even n}.indicator (1 : ℤ → ℝ)) g) = folnerDensity F {n : ℤ | Even n} := by
      ext N; simp [folnerDensity_def, div_eq_inv_mul]
    rw [heq] at hlim; rw [folnerUpperDensity_def]; exact hlim.limsup_eq
  exact le_antisymm (upperBanachDensity_le_of_forall fun _ hF ↦ (hall hF).le)
    (by simpa [hall hF₀] using folnerUpperDensity_le_upperBanachDensity hF₀ {n : ℤ | Even n})

/-- Separation witness: a constant singleton sequence is not a Følner sequence on `ℤ`. -/
theorem not_isFolnerSeq_const_singleton_int :
    ¬ IsFolnerSeq (fun _ : ℕ ↦ ({(0 : ℤ)} : Finset ℤ)) := fun hF ↦ by
  have h1 := ((isFolnerSeq_iff_card_image_symmDiff _).mp hF).2 1
  have heq : (fun _ : ℕ ↦
      ((((({(0 : ℤ)} : Finset ℤ)).image ((1 : ℤ) + ·)) ∆ ({(0 : ℤ)} : Finset ℤ)).card : ℝ) /
      (({(0 : ℤ)} : Finset ℤ).card : ℝ)) = fun _ ↦ (2 : ℝ) := funext fun _ ↦ by
    rw [(by decide : ((({(0 : ℤ)} : Finset ℤ).image ((1 : ℤ) + ·)) ∆ {(0 : ℤ)}).card = 2),
      (by decide : ({(0 : ℤ)} : Finset ℤ).card = 1)]; norm_num
  rw [heq] at h1
  have h20 : (2 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := (2 : ℝ))) h1
  norm_num at h20

/-- Separation witness: the indicator of `{n : ℤ | 0 ≤ n}` has no uniform Cesàro limit on `ℤ`. -/
theorem not_hasUCLim_nonneg_indicator_int (L : ℝ) :
    ¬ HasUCLim ({n : ℤ | 0 ≤ n}.indicator (1 : ℤ → ℝ)) L := fun hUC ↦ by
  have hF_neg : IsFolnerSeq (fun N : ℕ ↦ Finset.Ico (-(N : ℤ) - 1) 0) := by
    refine isFolnerSeq_int_Ico (fun _ ↦ by omega) ?_
    rw [show (fun N : ℕ ↦ (0 : ℤ) - (-(N : ℤ) - 1)) = fun N : ℕ ↦ (N : ℤ) + 1 from
      funext fun _ ↦ by ring]
    exact tendsto_atTop_add_const_right atTop (1 : ℤ) tendsto_natCast_atTop_atTop
  have h1 := (hasUCLim_def _ _).mp hUC _ isFolnerSeq_Ico_zero_nat
  have h0 := (hasUCLim_def _ _).mp hUC _ hF_neg
  have heq1 : (fun N : ℕ ↦ (((Finset.Ico (0 : ℤ) ((N : ℤ) + 1)).card : ℝ)⁻¹) •
      ∑ g ∈ Finset.Ico (0 : ℤ) ((N : ℤ) + 1), ({n : ℤ | 0 ≤ n}.indicator (1 : ℤ → ℝ)) g) =
      fun _ ↦ (1 : ℝ) := funext fun N ↦ by
    have hsum : ∑ g ∈ Finset.Ico (0 : ℤ) ((N : ℤ) + 1),
        ({n : ℤ | 0 ≤ n}.indicator (1 : ℤ → ℝ)) g =
        ((Finset.Ico (0 : ℤ) ((N : ℤ) + 1)).card : ℝ) :=
      (Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ))
        fun g hg ↦ by simp [(Finset.mem_Ico.mp hg).1]).trans (by simp)
    rw [hsum, smul_eq_mul, inv_mul_cancel₀ (isFolnerSeq_Ico_zero_nat.cast_card_pos N).ne']
  have heq0 : (fun N : ℕ ↦ (((Finset.Ico (-(N : ℤ) - 1) 0).card : ℝ)⁻¹) •
      ∑ g ∈ Finset.Ico (-(N : ℤ) - 1) 0, ({n : ℤ | 0 ≤ n}.indicator (1 : ℤ → ℝ)) g) =
      fun _ ↦ (0 : ℝ) := funext fun _ ↦ by
    rw [Finset.sum_eq_zero fun g hg ↦ by simp [not_le.mpr (Finset.mem_Ico.mp hg).2], smul_zero]
  rw [heq1] at h1; rw [heq0] at h0
  linarith [tendsto_nhds_unique h1 (tendsto_const_nhds (x := (1 : ℝ))),
    tendsto_nhds_unique h0 (tendsto_const_nhds (x := (0 : ℝ)))]

/-- Separation witness: `{0, 1}` is not finitely embeddable in the even integers on `ℤ`. -/
theorem not_isFinitelyEmbeddable_pair_even_int :
    ¬ IsFinitelyEmbeddable ({(0 : ℤ), 1} : Set ℤ) {n : ℤ | Even n} := fun h ↦ by
  obtain ⟨t, ht⟩ := (isFinitelyEmbeddable_def _ _).mp h {0, 1} (by intro x hx; simpa using hx)
  rcases ht 0 (by simp) with ⟨a, ha⟩; rcases ht 1 (by simp) with ⟨b, hb⟩; omega

/-- Non-vacuity witness on `ℤ`: the even integers admit an ergodic shift probability measure with
cylinder measure `1 / 2` and separable complex `L²` space. -/
theorem exists_ergodic_shift_measure_even_int :
    ∃ μ : Measure ↥(orbitClosureSet {n : ℤ | Even n}),
      IsProbabilityMeasure μ ∧ SeparableSpace (Lp ℂ 2 μ) ∧
      μ.real (zeroCylSub {n : ℤ | Even n}) = 1 / 2 := by
  obtain ⟨μ, hprob, -, -, -, hzero, -⟩ := exists_ergodic_shift_measure_three {n : ℤ | Even n}
  exact ⟨μ, hprob, separableSpace_lp_orbitClosureSet _ μ, hzero.trans upperBanachDensity_even_int⟩

end Witnesses
end Papers.arxiv_2207_04150
end
