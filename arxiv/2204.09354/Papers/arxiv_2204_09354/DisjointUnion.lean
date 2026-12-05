module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, "Concatenation of dishonest
   Feller processes, exit laws, and limit theorems on graphs", arXiv:2204.09354,
   https://arxiv.org/abs/2204.09354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09354.ExitLaws

/-!
# Disjoint-Union State Spaces and Componentwise Feller Resolvents

Formalizes Sections 5.1–5.2 (, `\eqref{du}`, `\eqref{sumdel}`,
`konkusarchiv.tex`, ll. 613–651) of Adam Bobrowski, *Concatenation of dishonest Feller processes,
exit laws, and limit theorems on graphs*, `arXiv:2204.09354v1`, under standard Lean axioms:

1. **Disjoint-union continuous function space & Borel measurability**: `sigmaRestrict`,
   `sigmaExtend`, isometric equivalence
   `sigmaContinuousMapEquiv : C(Σ i, S i, ℝ) ≃ₗᵢ[ℝ] Π i, C(S i, ℝ)`,
   `opensMeasurableSpace_sigma`, and `borelSpace_sigma`.
2. **Disjoint-union Feller resolvent (`disjointUnionResolvent`, `\eqref{du}`, `\eqref{sumdel}`)**:
   `isFellerResolvent_disjointUnionResolvent`, `lifetimeExitLaw_disjointUnionResolvent`, and
   `isConservative_disjointUnionResolvent_iff`.

## Source correspondence

* Section 5.1–5.2,  (ll. 613–643): `opensMeasurableSpace_sigma`,
  `borelSpace_sigma`, `sigmaRestrict`, `sigmaExtend`, `sigmaContinuousMapEquiv`.
* Section 5.2, `\eqref{du}`–`\eqref{sumdel}` (ll. 645–651): `disjointUnionResolvent`,
  `isFellerResolvent_disjointUnionResolvent`, `lifetimeExitLaw_disjointUnionResolvent`,
  `isConservative_disjointUnionResolvent_iff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory TauCeti.Semigroups
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2204_09354

/-! ### 1. Disjoint-union continuous function space and Borel/open measurability -/

section DisjointUnionSpace

/-- On a disjoint union `Σ i, S i` equipped with the sigma measurable structure, every open set
is measurable whenever every component `S i` is an `OpensMeasurableSpace`. -/
theorem opensMeasurableSpace_sigma {ι : Type*} (S : ι → Type*)
    [∀ i, TopologicalSpace (S i)] [∀ i, MeasurableSpace (S i)]
    [∀ i, OpensMeasurableSpace (S i)] :
    OpensMeasurableSpace (Σ i, S i) := by
  refine ⟨MeasurableSpace.generateFrom_le fun U hU ↦ ?_⟩
  rw [MeasurableSpace.measurableSet_iInf]
  intro i
  rw [MeasurableSpace.map_def]
  exact (isOpen_sigma_iff.mp hU i).measurableSet

/-- On a countable disjoint union `Σ i, S i`, the sigma measurable structure coincides with the
Borel σ-algebra whenever every component `S i` is a `BorelSpace`. -/
theorem borelSpace_sigma {ι : Type*} [Countable ι] (S : ι → Type*)
    [∀ i, TopologicalSpace (S i)] [∀ i, MeasurableSpace (S i)]
    [∀ i, BorelSpace (S i)] :
    BorelSpace (Σ i, S i) := by
  refine ⟨le_antisymm ?_ (opensMeasurableSpace_sigma S).borel_le⟩
  intro U hU
  rw [MeasurableSpace.measurableSet_iInf] at hU
  have himage : ∀ i : ι, ∀ A : Set (S i),
      MeasurableSet[borel (S i)] A →
        MeasurableSet[borel (Σ j, S j)] (Sigma.mk i '' A) := by
    intro i
    let mImg : MeasurableSpace (S i) :=
      { MeasurableSet' := fun A ↦ MeasurableSet[borel (Σ j, S j)] (Sigma.mk i '' A)
        measurableSet_empty := by
          simpa only [Set.image_empty] using @MeasurableSet.empty (Σ j, S j) (borel (Σ j, S j))
        measurableSet_compl := fun A hA ↦ by
          have hrange : IsOpen (Set.range (Sigma.mk i : S i → Σ j, S j)) :=
            Topology.IsOpenEmbedding.sigmaMk.isOpen_range
          have hrange_b : MeasurableSet[borel (Σ j, S j)]
              (Set.range (Sigma.mk i : S i → Σ j, S j)) :=
            MeasurableSpace.measurableSet_generateFrom hrange
          have hcomp : (Sigma.mk i : S i → Σ j, S j) '' Aᶜ =
              Set.range (Sigma.mk i : S i → Σ j, S j) \ (Sigma.mk i '' A) := by
            ext ⟨j, y⟩
            simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_range]
            constructor
            · rintro ⟨x, hxA, hxy⟩
              cases hxy
              refine ⟨⟨x, rfl⟩, ?_⟩
              rintro ⟨x', hx'A, hxx'⟩
              cases hxx'
              exact hxA hx'A
            · rintro ⟨⟨x, hxy⟩, hnot⟩
              cases hxy
              exact ⟨x, fun hxA ↦ hnot ⟨x, hxA, rfl⟩, rfl⟩
          rw [hcomp]
          exact MeasurableSet.diff (m := borel (Σ j, S j)) hrange_b hA
        measurableSet_iUnion := fun f hf ↦ by
          simpa only [Set.image_iUnion] using
            MeasurableSet.iUnion (m := borel (Σ j, S j)) hf }
    have hle : borel (S i) ≤ mImg :=
      MeasurableSpace.generateFrom_le fun V hV ↦
        MeasurableSpace.measurableSet_generateFrom
          (Topology.IsOpenEmbedding.sigmaMk.isOpenMap V hV)
    exact fun A hA ↦ hle A hA
  have hUnion : U = ⋃ i : ι, (Sigma.mk i '' (Sigma.mk i ⁻¹' U)) := by
    ext ⟨i, x⟩
    constructor
    · intro hx
      exact Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨j, y, hy, hxy⟩
      cases hxy
      exact hy
  rw [hUnion]
  refine MeasurableSet.iUnion (m := borel (Σ j, S j)) fun i ↦ himage i (Sigma.mk i ⁻¹' U) ?_
  rw [← BorelSpace.measurable_eq (α := S i)]
  simpa only [MeasurableSpace.map_def] using hU i

/-- Every continuous real-valued function on a finite compact disjoint union `Σ i, S i` is
integrable against any finite measure whenever every `S i` is an `OpensMeasurableSpace`. -/
theorem integrable_continuous_sigma {ι : Type*} [Finite ι] (S : ι → Type*)
    [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)]
    [∀ i, MeasurableSpace (S i)] [∀ i, OpensMeasurableSpace (S i)]
    (μ : Measure (Σ i, S i)) [IsFiniteMeasure μ] (f : C(Σ i, S i, ℝ)) :
    Integrable f μ := by
  have : OpensMeasurableSpace (Σ i, S i) := opensMeasurableSpace_sigma S
  exact ⟨f.continuous.aestronglyMeasurable,
    .of_bounded (Eventually.of_forall fun p ↦ f.norm_coe_le_norm p)⟩

section Maps

section FiniteMaps

variable {ι : Type*} [Finite ι] (S : ι → Type*)
  [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)]

/-- Restriction of a continuous function `f : C(Σ i, S i, ℝ)` to the `i`-th component `C(S i, ℝ)`
as a bounded linear map. -/
def sigmaRestrict (i : ι) : C(Σ j, S j, ℝ) →L[ℝ] C(S i, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.comp (ContinuousMap.sigmaMk i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun f ↦ by
      rw [one_mul, ContinuousMap.norm_le_iff_abs_le (norm_nonneg f)]
      intro x
      change |f ⟨i, x⟩| ≤ ‖f‖
      simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm ⟨i, x⟩)

/-- Definitional unfolding of `sigmaRestrict`. -/
theorem sigmaRestrict_def (i : ι) (f : C(Σ j, S j, ℝ)) :
    sigmaRestrict S i f = f.comp (ContinuousMap.sigmaMk i) := rfl

/-- Pointwise evaluation of `sigmaRestrict`. -/
@[simp]
theorem sigmaRestrict_apply (i : ι) (f : C(Σ j, S j, ℝ)) (x : S i) :
    sigmaRestrict S i f x = f ⟨i, x⟩ := rfl

/-- Restricting the constant function `1` gives `1` on every component. -/
@[simp]
theorem sigmaRestrict_one (i : ι) :
    sigmaRestrict S i (1 : C(Σ j, S j, ℝ)) = 1 := rfl

/-- `sigmaRestrict` preserves nonnegativity. -/
theorem sigmaRestrict_nonneg {i : ι} {f : C(Σ j, S j, ℝ)} (hf : 0 ≤ f) :
    0 ≤ sigmaRestrict S i f :=
  ContinuousMap.zero_le_iff.mpr fun x ↦ ContinuousMap.zero_le_iff.mp hf ⟨i, x⟩

/-- Extension by zero of a continuous function `g : C(S i, ℝ)` to the disjoint union `Σ j, S j`
as an isometric linear embedding into `C(Σ j, S j, ℝ)`. -/
def sigmaExtend (i : ι) : C(S i, ℝ) →L[ℝ] C(Σ j, S j, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        { toFun := fun p ↦ by
            classical exact if h : p.1 = i then g (h ▸ p.2) else 0
          continuous_toFun := by
            classical
            refine continuous_sigma fun j ↦ ?_
            by_cases h : j = i
            · subst h
              simpa only [↓reduceDIte] using g.continuous
            · simpa only [h, ↓reduceDIte] using continuous_const }
      map_add' := fun g h ↦ by
        classical
        ext ⟨j, x⟩
        by_cases hij : j = i
        · subst hij; simp
        · simp [hij]
      map_smul' := fun c g ↦ by
        classical
        ext ⟨j, x⟩
        by_cases hij : j = i
        · subst hij; simp
        · simp [hij] }
    1
    (fun g ↦ by
      classical
      rw [one_mul, ContinuousMap.norm_le_iff_abs_le (norm_nonneg g)]
      rintro ⟨j, x⟩
      change |(if h : j = i then g (h ▸ x) else 0)| ≤ ‖g‖
      by_cases hij : j = i
      · subst hij
        simp only [↓reduceDIte]
        simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm x
      · simp only [hij, ↓reduceDIte, abs_zero]
        exact norm_nonneg g)

/-- On the `i`-th summand, `sigmaExtend S i g` equals `g`. -/
@[simp]
theorem sigmaExtend_apply_same (i : ι) (g : C(S i, ℝ)) (x : S i) :
    sigmaExtend S i g ⟨i, x⟩ = g x := by
  classical
  change (if h : i = i then g (h ▸ x) else 0) = g x
  simp

/-- Outside the `i`-th summand, `sigmaExtend S i g` vanishes. -/
@[simp]
theorem sigmaExtend_apply_ne {i j : ι} (g : C(S i, ℝ)) (x : S j) (h : j ≠ i) :
    sigmaExtend S i g ⟨j, x⟩ = 0 := by
  classical
  change (if hij : j = i then g (hij ▸ x) else 0) = 0
  simp [h]

/-- Restricting `sigmaExtend S i g` back to `S i` recovers `g`. -/
@[simp]
theorem sigmaRestrict_sigmaExtend_self (i : ι) (g : C(S i, ℝ)) :
    sigmaRestrict S i (sigmaExtend S i g) = g := by
  ext x
  exact sigmaExtend_apply_same S i g x

/-- Restricting `sigmaExtend S i g` to a distinct summand `S j` (`j ≠ i`) yields `0`. -/
@[simp]
theorem sigmaRestrict_sigmaExtend_ne {i j : ι} (g : C(S i, ℝ)) (h : j ≠ i) :
    sigmaRestrict S j (sigmaExtend S i g) = 0 := by
  ext x
  exact sigmaExtend_apply_ne S g x h

/-- `sigmaExtend S i` preserves the supremum norm. -/
@[simp]
theorem norm_sigmaExtend (i : ι) (g : C(S i, ℝ)) :
    ‖sigmaExtend S i g‖ = ‖g‖ := by
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.norm_le_iff_abs_le (norm_nonneg g)]
    rintro ⟨j, x⟩
    by_cases hij : j = i
    · subst hij
      rw [sigmaExtend_apply_same]
      simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm x
    · rw [sigmaExtend_apply_ne S g x hij, abs_zero]
      exact norm_nonneg g
  · rw [ContinuousMap.norm_le_iff_abs_le (norm_nonneg (sigmaExtend S i g))]
    intro x
    rw [← sigmaExtend_apply_same S i g x]
    simpa only [Real.norm_eq_abs] using (sigmaExtend S i g).norm_coe_le_norm ⟨i, x⟩

/-- Nonnegativity equivalence `0 ≤ sigmaExtend S i g ↔ 0 ≤ g`. -/
@[simp]
theorem sigmaExtend_nonneg_iff {i : ι} {g : C(S i, ℝ)} :
    0 ≤ sigmaExtend S i g ↔ 0 ≤ g := by
  constructor
  · intro hg
    refine ContinuousMap.zero_le_iff.mpr fun x ↦ ?_
    rw [← sigmaExtend_apply_same S i g x]
    exact ContinuousMap.zero_le_iff.mp hg ⟨i, x⟩
  · intro hg
    refine ContinuousMap.zero_le_iff.mpr ?_
    rintro ⟨j, x⟩
    by_cases hij : j = i
    · subst hij
      rw [sigmaExtend_apply_same]
      exact ContinuousMap.zero_le_iff.mp hg x
    · rw [sigmaExtend_apply_ne S g x hij]

/-- Zero-extension of `sigmaExtend S i g` preserves componentwise order. -/
theorem sigmaExtend_le_sigmaExtend_iff {i : ι} {g₁ g₂ : C(S i, ℝ)} :
    sigmaExtend S i g₁ ≤ sigmaExtend S i g₂ ↔ g₁ ≤ g₂ := by
  constructor
  · intro hle
    exact ContinuousMap.le_def.mpr fun x ↦ by
      simpa only [sigmaExtend_apply_same] using ContinuousMap.le_def.mp hle ⟨i, x⟩
  · intro hle
    refine ContinuousMap.le_def.mpr ?_
    rintro ⟨j, x⟩
    by_cases hij : j = i
    · subst hij
      simpa only [sigmaExtend_apply_same] using ContinuousMap.le_def.mp hle x
    · simp [sigmaExtend_apply_ne, hij]

end FiniteMaps

section FintypeMaps

variable {ι : Type*} [Fintype ι] (S : ι → Type*)
  [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)]

/-- Decomposition of any `f : C(Σ i, S i, ℝ)` as the sum of its zero-extended restrictions. -/
@[simp]
theorem sum_sigmaExtend_sigmaRestrict (f : C(Σ i, S i, ℝ)) :
    ∑ i : ι, sigmaExtend S i (sigmaRestrict S i f) = f := by
  ext ⟨j, x⟩
  rw [ContinuousMap.coe_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    exact sigmaExtend_apply_ne S (sigmaRestrict S i f) x hij.symm
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Decomposition of `1 : C(Σ i, S i, ℝ)` as the sum of component unit extensions. -/
@[simp]
theorem sum_sigmaExtend_one :
    ∑ i : ι, sigmaExtend S i (1 : C(S i, ℝ)) = (1 : C(Σ i, S i, ℝ)) := by
  simpa only [sigmaRestrict_one] using
    sum_sigmaExtend_sigmaRestrict S (1 : C(Σ i, S i, ℝ))

/-- Isometric linear equivalence `C(Σ i, S i, ℝ) ≃ₗᵢ[ℝ] ∀ i : ι, C(S i, ℝ)`. -/
def sigmaContinuousMapEquiv : C(Σ i, S i, ℝ) ≃ₗᵢ[ℝ] ∀ i : ι, C(S i, ℝ) where
  toFun f i := sigmaRestrict S i f
  invFun g := ∑ i : ι, sigmaExtend S i (g i)
  map_add' _ _ := by ext i x; simp
  map_smul' _ _ := by ext i x; simp
  left_inv f := sum_sigmaExtend_sigmaRestrict S f
  right_inv g := by
    ext i x
    dsimp only
    rw [sigmaRestrict_apply, ContinuousMap.coe_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      exact sigmaExtend_apply_ne S (g j) x hji.symm
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  norm_map' f := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg f)]
      intro i
      rw [ContinuousMap.norm_le_iff_abs_le (norm_nonneg f)]
      intro x
      change |sigmaRestrict S i f x| ≤ ‖f‖
      rw [sigmaRestrict_apply]
      simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm ⟨i, x⟩
    · change ‖f‖ ≤ ‖fun i ↦ sigmaRestrict S i f‖
      rw [ContinuousMap.norm_le_iff_abs_le (norm_nonneg (fun i ↦ sigmaRestrict S i f))]
      rintro ⟨i, x⟩
      rw [← sigmaRestrict_apply S i f x]
      calc |sigmaRestrict S i f x|
          ≤ ‖sigmaRestrict S i f‖ := by
            simpa only [Real.norm_eq_abs] using (sigmaRestrict S i f).norm_coe_le_norm x
        _ ≤ ‖fun j ↦ sigmaRestrict S j f‖ := norm_le_pi_norm (fun j ↦ sigmaRestrict S j f) i

/-- Forward evaluation of `sigmaContinuousMapEquiv`. -/
@[simp]
theorem sigmaContinuousMapEquiv_apply (f : C(Σ i, S i, ℝ)) (i : ι) :
    sigmaContinuousMapEquiv S f i = sigmaRestrict S i f := rfl

/-- Inverse evaluation of `sigmaContinuousMapEquiv`. -/
@[simp]
theorem sigmaContinuousMapEquiv_symm_apply (g : ∀ i : ι, C(S i, ℝ)) :
    (sigmaContinuousMapEquiv S).symm g = ∑ i : ι, sigmaExtend S i (g i) := rfl

end FintypeMaps

end Maps

end DisjointUnionSpace

/-! ### 2. Disjoint-union resolvent (`\eqref{du}`, `\eqref{sumdel}`) -/

section DisjointUnionResolvent

variable {ι : Type*} [Fintype ι] {S : ι → Type*}
  [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)]

/-- The **disjoint-union resolvent** `(R_λ^{du})` acting componentwise on `C(Σ i, S i, ℝ)`
with no inter-component jumps. -/
def disjointUnionResolvent (R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ)) (lam : ℝ) :
    C(Σ i, S i, ℝ) →L[ℝ] C(Σ i, S i, ℝ) :=
  ∑ i : ι, (sigmaExtend S i).comp ((R i lam).comp (sigmaRestrict S i))

/-- Definitional unfolding of `disjointUnionResolvent`. -/
theorem disjointUnionResolvent_def (R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ)) (lam : ℝ) :
    disjointUnionResolvent R lam =
      ∑ i : ι, (sigmaExtend S i).comp ((R i lam).comp (sigmaRestrict S i)) := rfl

/-- Application formula for `disjointUnionResolvent`. -/
theorem disjointUnionResolvent_apply (R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ))
    (lam : ℝ) (f : C(Σ i, S i, ℝ)) :
    disjointUnionResolvent R lam f =
      ∑ i : ι, sigmaExtend S i (R i lam (sigmaRestrict S i f)) := by
  simp [disjointUnionResolvent_def]

/-- Restricting `disjointUnionResolvent R lam f` to the `i`-th summand yields
`R i lam (sigmaRestrict S i f)`. -/
@[simp]
theorem sigmaRestrict_disjointUnionResolvent
    (R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ)) (lam : ℝ) (i : ι) (f : C(Σ j, S j, ℝ)) :
    sigmaRestrict S i (disjointUnionResolvent R lam f) = R i lam (sigmaRestrict S i f) := by
  rw [disjointUnionResolvent_apply, map_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [sigmaRestrict_sigmaExtend_ne S _ hji.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Pointwise evaluation of `disjointUnionResolvent R lam f` at `⟨i, x⟩`. -/
@[simp]
theorem disjointUnionResolvent_apply_sigmaMk
    (R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ)) (lam : ℝ) (f : C(Σ j, S j, ℝ))
    (i : ι) (x : S i) :
    disjointUnionResolvent R lam f ⟨i, x⟩ = R i lam (sigmaRestrict S i f) x := by
  rw [← sigmaRestrict_apply S i (disjointUnionResolvent R lam f) x,
    sigmaRestrict_disjointUnionResolvent]

/-- `disjointUnionResolvent R lam` leaves each component summand invariant:
`disjointUnionResolvent R lam (sigmaExtend S i g) = sigmaExtend S i (R i lam g)`. -/
@[simp]
theorem disjointUnionResolvent_sigmaExtend
    (R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ)) (lam : ℝ) (i : ι) (g : C(S i, ℝ)) :
    disjointUnionResolvent R lam (sigmaExtend S i g) = sigmaExtend S i (R i lam g) := by
  rw [disjointUnionResolvent_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [sigmaRestrict_sigmaExtend_ne S g hji, map_zero, map_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- If each component `R i` is a Feller resolvent on `C(S i, ℝ)`, then `disjointUnionResolvent R`
is a Feller resolvent on `C(Σ i, S i, ℝ)`. -/
theorem isFellerResolvent_disjointUnionResolvent
    {R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ)} (hR : ∀ i : ι, IsFellerResolvent (R i)) :
    IsFellerResolvent (disjointUnionResolvent R) := by
  refine ⟨fun lam hlam f hf ↦ ?_, fun lam mu hlam hmu ↦ ?_, fun f ↦ ?_, fun lam hlam ↦ ?_⟩
  · rw [disjointUnionResolvent_apply, ContinuousMap.zero_le_iff]
    intro p
    rw [ContinuousMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact ContinuousMap.zero_le_iff.mp ((sigmaExtend_nonneg_iff S).mpr
      ((hR i).isNonnegativeOp hlam _ (sigmaRestrict_nonneg S hf))) p
  · apply ContinuousLinearMap.ext
    intro f
    simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply]
    rw [← sum_sigmaExtend_sigmaRestrict S
        ((lam - mu) • disjointUnionResolvent R mu (disjointUnionResolvent R lam f)),
      ← sum_sigmaExtend_sigmaRestrict S
        (disjointUnionResolvent R mu f - disjointUnionResolvent R lam f)]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (sigmaExtend S i) ?_
    simp only [map_smul, map_sub, sigmaRestrict_disjointUnionResolvent]
    exact congrArg (fun L : C(S i, ℝ) →L[ℝ] C(S i, ℝ) ↦ L (sigmaRestrict S i f))
      ((hR i).pseudoresolvent hlam hmu)
  · have hsum : Tendsto
        (fun lam : ℝ ↦ ∑ i : ι, sigmaExtend S i (lam • R i lam (sigmaRestrict S i f)))
        atTop (𝓝 (∑ i : ι, sigmaExtend S i (sigmaRestrict S i f))) :=
      tendsto_finsetSum Finset.univ fun i _ ↦
        (sigmaExtend S i).continuous.continuousAt.tendsto.comp
          ((hR i).tendsto_smul (sigmaRestrict S i f))
    simpa only [disjointUnionResolvent_apply, Finset.smul_sum, map_smul,
      sum_sigmaExtend_sigmaRestrict] using hsum
  · rw [disjointUnionResolvent_apply, Finset.smul_sum]
    nth_rw 2 [← sum_sigmaExtend_one S]
    refine ContinuousMap.le_def.mpr fun p ↦ ?_
    simp only [ContinuousMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle : sigmaExtend S i (lam • R i lam 1) ≤ sigmaExtend S i 1 :=
      (sigmaExtend_le_sigmaExtend_iff S).mpr ((hR i).smul_apply_one_le hlam)
    simpa only [map_smul, sigmaRestrict_one] using ContinuousMap.le_def.mp hle p

/-- The lifetime exit law of `disjointUnionResolvent R` is the zero-extended sum of the component
lifetime exit laws. -/
theorem lifetimeExitLaw_disjointUnionResolvent
    (R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ)) (lam : ℝ) :
    lifetimeExitLaw (disjointUnionResolvent R) lam =
      ∑ i : ι, sigmaExtend S i (lifetimeExitLaw (R i) lam) := by
  rw [lifetimeExitLaw_def, disjointUnionResolvent_apply, Finset.smul_sum]
  nth_rw 1 [← sum_sigmaExtend_one S]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← map_smul, ← map_sub, sigmaRestrict_one, lifetimeExitLaw_def]

/-- Conservativity of `disjointUnionResolvent R` is equivalent to componentwise conservativity. -/
theorem isConservative_disjointUnionResolvent_iff
    {R : ∀ i : ι, ℝ → C(S i, ℝ) →L[ℝ] C(S i, ℝ)} :
    IsFellerResolvent.isConservative (disjointUnionResolvent R) ↔
      ∀ i : ι, IsFellerResolvent.isConservative (R i) := by
  constructor
  · intro hcons i lam hlam
    have h1 := congrArg (sigmaRestrict S i) (hcons lam hlam)
    simpa only [map_smul, sigmaRestrict_disjointUnionResolvent, sigmaRestrict_one] using h1
  · intro hcons lam hlam
    rw [disjointUnionResolvent_apply, Finset.smul_sum]
    nth_rw 2 [← sum_sigmaExtend_one S]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← map_smul, sigmaRestrict_one, hcons i lam hlam]

end DisjointUnionResolvent

end Papers.arxiv_2204_09354

end
