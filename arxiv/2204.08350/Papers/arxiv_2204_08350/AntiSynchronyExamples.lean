module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eddie Nijholt, Lee DeVille, "Dynamical
   systems defined on simplicial complexes: symmetries, conjugacies, and invariant subspaces",
   arXiv:2204.08350, https://arxiv.org/abs/2204.08350, DOI: https://doi.org/10.1063/5.0093842.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import Papers.arxiv_2204_08350.AntiSynchrony

/-!
# Concrete Anti-Synchrony Classifications on the Diamond Complex and General 1-Skeletons

Formalization of Examples 7.8, 7.9, and 7.10 in Section 7 of Nijholt and
DeVille, *Dynamical systems defined on simplicial complexes: symmetries, conjugacies, and invariant
subspaces* (`arXiv:2204.08350v1`), verified under standard Lean axioms:
- **Example 7.8**: six triangle anti-colorings on
  `diamondComplex` and `diamond_antiSynchrony_trivialPartition_invariant_iff`.
- **Example 7.9**: two-block edge partition on
  `diamondComplex` and `diamond_antiSynchrony_twoBlockPartition_invariant_iff`.
- **Example 7.10**: node synchrony on `K.oneSkeleton` via
  `IsBalancedNodeColoring` (`nodeSynchrony_upCoupling_invariant_iff_isBalancedNodeColoring`).
-/

public section
noncomputable section

namespace Papers.arxiv_2204_08350

open AbstractSimplicialComplex
open scoped InnerProductSpace
universe u

/-! ### 1. Incidence sign table and cell enumerations on `diamondComplex` -/

section DiamondIncidenceTable

private def toPrev {ι : Type u} {K : AbstractSimplicialComplex ι} {m : ℕ}
    (e : K.RealizationCell m) : K.OrderedPrevCell (m + 1) := e
private def ofPrev {ι : Type u} {K : AbstractSimplicialComplex ι} {m : ℕ}
    (v : K.OrderedPrevCell (m + 1)) : K.RealizationCell m := v
private theorem toPrev_inj {ι : Type u} {K : AbstractSimplicialComplex ι} {m : ℕ}
    {e f : K.RealizationCell m} : toPrev e = toPrev f ↔ e = f := ⟨congrArg ofPrev, congrArg toPrev⟩
private theorem isPartition_singleton_univ {X : Type*} [Nonempty X] :
    Setoid.IsPartition ({Set.univ} : Set (Set X)) :=
  ⟨fun h ↦ absurd (Set.mem_singleton_iff.mp h).symm Set.univ_nonempty.ne_empty,
   fun x ↦ ⟨Set.univ, ⟨Set.mem_singleton _, Set.mem_univ x⟩,
     fun _ ⟨hQ, _⟩ ↦ Set.mem_singleton_iff.mp hQ⟩⟩
private theorem inducedDownColoring_toPrev {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {κ : Type*} (m : ℕ)
    (c : K.RealizationCell (m + 1) → (κ →₀ ℤ)) (e : K.RealizationCell m) :
    inducedDownColoring K (m + 1) c (toPrev e) =
      ∑ᶠ t : K.RealizationCell (m + 1), incSign K m e t • c t := by
  rw [inducedDownColoring_def]; exact finsum_congr fun t ↦ by
    change incSignPrev K (m + 1) e t • c t = incSign K m e t • c t; rw [incSignPrev_succ]
private theorem filteredDownColoring_zero {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {κ : Type*} (d : ℕ)
    (c : K.RealizationCell d → (κ →₀ ℤ)) (Q : Set (K.OrderedPrevCell d)) :
    filteredDownColoring K d c 0 Q = 0 := by
  classical
  funext w; rw [filteredDownColoring_apply, Pi.zero_apply]; split_ifs with hw
  · rcases hw.2 with hw0 | hw0 <;> [exact hw0; simpa using hw0]
  · rfl
private theorem filteredDownColoring_neg {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {κ : Type*} (d : ℕ)
    (c : K.RealizationCell d → (κ →₀ ℤ)) (a : κ →₀ ℤ) (Q : Set (K.OrderedPrevCell d)) :
    filteredDownColoring K d c (-a) Q = filteredDownColoring K d c a Q := by
  classical
  funext w; rw [filteredDownColoring_apply, filteredDownColoring_apply]
  exact if_congr (by rw [neg_neg, or_comm]) rfl rfl

/-- Every `2`-cell of `diamondComplex` is `diamondT1` or `diamondT2`. -/
theorem diamondCell_two_cases (t : diamondComplex.RealizationCell 2) :
    t = diamondT1 ∨ t = diamondT2 := by
  have hpow1 : ({0, 1, 2} : Finset (Fin 4)).powersetCard 3 = {{0, 1, 2}} := by decide
  have hpow2 : ({0, 2, 3} : Finset (Fin 4)).powersetCard 3 = {{0, 2, 3}} := by decide
  rcases (mem_diamondComplex_iff.mp t.1.2).2 with h1 | h2
  · have hm := Finset.mem_powersetCard.mpr ⟨h1, t.2⟩; rw [hpow1, Finset.mem_singleton] at hm
    exact Or.inl (RealizationCell.ext (hm.trans diamondT1_val.symm))
  · have hm := Finset.mem_powersetCard.mpr ⟨h2, t.2⟩; rw [hpow2, Finset.mem_singleton] at hm
    exact Or.inr (RealizationCell.ext (hm.trans diamondT2_val.symm))
/-- Every `1`-cell of `diamondComplex` is one of `diamondE1` through `diamondE5`. -/
theorem diamondCell_one_cases (e : diamondComplex.RealizationCell 1) :
    e = diamondE1 ∨ e = diamondE2 ∨ e = diamondE3 ∨ e = diamondE4 ∨ e = diamondE5 := by
  have hpow1 : ({0, 1, 2} : Finset (Fin 4)).powersetCard 2 = {{0, 1}, {1, 2}, {0, 2}} := by decide
  have hpow2 : ({0, 2, 3} : Finset (Fin 4)).powersetCard 2 = {{0, 2}, {0, 3}, {2, 3}} := by decide
  have hc : e.1.1 = {0, 1} ∨ e.1.1 = {1, 2} ∨ e.1.1 = {0, 2} ∨
      e.1.1 = {0, 3} ∨ e.1.1 = {2, 3} := by
    rcases (mem_diamondComplex_iff.mp e.1.2).2 with h1 | h2 <;>
      have hm := Finset.mem_powersetCard.mpr ⟨‹_›, e.2⟩
    · rw [hpow1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; tauto
    · rw [hpow2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; tauto
  rcases hc with h | h | h | h | h
  · exact Or.inl (RealizationCell.ext (h.trans diamondE1_val.symm))
  · exact Or.inr (Or.inl (RealizationCell.ext (h.trans diamondE2_val.symm)))
  · exact Or.inr (Or.inr (Or.inl (RealizationCell.ext (h.trans diamondE3_val.symm))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (RealizationCell.ext (h.trans diamondE4_val.symm)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (RealizationCell.ext (h.trans diamondE5_val.symm)))))
private theorem diamondPrevCell_two_cases (v : diamondComplex.OrderedPrevCell 2) :
    v = toPrev diamondE1 ∨ v = toPrev diamondE2 ∨ v = toPrev diamondE3 ∨
      v = toPrev diamondE4 ∨ v = toPrev diamondE5 := by
  rcases diamondCell_one_cases (ofPrev v) with h | h | h | h | h <;>
    [exact Or.inl (congrArg toPrev h); exact Or.inr (Or.inl (congrArg toPrev h));
     exact Or.inr (Or.inr (Or.inl (congrArg toPrev h)));
     exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg toPrev h))));
     exact Or.inr (Or.inr (Or.inr (Or.inr (congrArg toPrev h))))]
/-- Distinctness of the two triangles `diamondT1` and `diamondT2`. -/
theorem diamondT1_ne_diamondT2 : diamondT1 ≠ diamondT2 := fun h ↦ by
  have hv := congrArg (fun c ↦ c.1.1) h
  rw [diamondT1_val, diamondT2_val] at hv; exact absurd hv (by decide)
private theorem diamondE_ne_of_val {e f : diamondComplex.RealizationCell 1}
    (h : e.1.1 ≠ f.1.1) : e ≠ f := fun hef ↦ h (congrArg (fun c ↦ c.1.1) hef)
private theorem diamondE1_ne_other :
    diamondE1 ≠ diamondE2 ∧ diamondE1 ≠ diamondE3 ∧
      diamondE1 ≠ diamondE4 ∧ diamondE1 ≠ diamondE5 :=
  ⟨diamondE_ne_of_val (by rw [diamondE1_val, diamondE2_val]; decide),
   diamondE_ne_of_val (by rw [diamondE1_val, diamondE3_val]; decide),
   diamondE_ne_of_val (by rw [diamondE1_val, diamondE4_val]; decide),
   diamondE_ne_of_val (by rw [diamondE1_val, diamondE5_val]; decide)⟩
/-- Expansion of a finitely supported sum over `diamondComplex.RealizationCell 2`. -/
theorem finsum_diamondCell_two {M : Type*} [AddCommMonoid M]
    (g : diamondComplex.RealizationCell 2 → M) :
    (∑ᶠ t : diamondComplex.RealizationCell 2, g t) = g diamondT1 + g diamondT2 := by
  classical
  let := Fintype.ofFinite (diamondComplex.RealizationCell 2)
  have huniv : (Finset.univ : Finset (diamondComplex.RealizationCell 2)) =
      {diamondT1, diamondT2} := by ext t; simp [diamondCell_two_cases t]
  rw [finsum_eq_sum_of_fintype, huniv, Finset.sum_pair diamondT1_ne_diamondT2]
private theorem finsum_diamondCell_one {M : Type*} [AddCommMonoid M]
    (g : diamondComplex.RealizationCell 1 → M) :
    (∑ᶠ e : diamondComplex.RealizationCell 1, g e) =
      g diamondE1 + g diamondE2 + g diamondE3 + g diamondE4 + g diamondE5 := by
  classical
  let := Fintype.ofFinite (diamondComplex.RealizationCell 1)
  obtain ⟨h12, h13, h14, h15⟩ := diamondE1_ne_other
  let ne := @diamondE_ne_of_val
  have h23 : diamondE2 ≠ diamondE3 := ne (by rw [diamondE2_val, diamondE3_val]; decide)
  have h24 : diamondE2 ≠ diamondE4 := ne (by rw [diamondE2_val, diamondE4_val]; decide)
  have h25 : diamondE2 ≠ diamondE5 := ne (by rw [diamondE2_val, diamondE5_val]; decide)
  have h34 : diamondE3 ≠ diamondE4 := ne (by rw [diamondE3_val, diamondE4_val]; decide)
  have h35 : diamondE3 ≠ diamondE5 := ne (by rw [diamondE3_val, diamondE5_val]; decide)
  have h45 : diamondE4 ≠ diamondE5 := ne (by rw [diamondE4_val, diamondE5_val]; decide)
  have huniv : (Finset.univ : Finset (diamondComplex.RealizationCell 1)) =
      {diamondE1, diamondE2, diamondE3, diamondE4, diamondE5} := by
    ext e; simp [diamondCell_one_cases e]
  rw [finsum_eq_sum_of_fintype, huniv]
  simp only [Finset.mem_insert, Finset.mem_singleton, h12, h13, h14, h15, h23, h24, h25, h34, h35,
    h45, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]; abel
private theorem diamondT1_faces :
    diamondT1.face 0 = diamondE2 ∧ diamondT1.face 1 = diamondE3 ∧ diamondT1.face 2 = diamondE1 := by
  have hf := face_triple_fin4 diamondT1 (by decide) (by decide) diamondT1_val
  exact ⟨RealizationCell.ext (hf.1.trans diamondE2_val.symm),
    RealizationCell.ext (hf.2.1.trans diamondE3_val.symm),
    RealizationCell.ext (hf.2.2.trans diamondE1_val.symm)⟩
private theorem diamondT2_faces :
    diamondT2.face 0 = diamondE5 ∧ diamondT2.face 1 = diamondE4 ∧ diamondT2.face 2 = diamondE3 := by
  have hf := face_triple_fin4 diamondT2 (by decide) (by decide) diamondT2_val
  exact ⟨RealizationCell.ext (hf.1.trans diamondE5_val.symm),
    RealizationCell.ext (hf.2.1.trans diamondE4_val.symm),
    RealizationCell.ext (hf.2.2.trans diamondE3_val.symm)⟩
@[simp] private theorem incSign_diamondE1_diamondT1 :
    incSign diamondComplex 1 diamondE1 diamondT1 = 1 := by
  rw [← diamondT1_faces.2.2, incSign_face]; decide
@[simp] private theorem incSign_diamondE2_diamondT1 :
    incSign diamondComplex 1 diamondE2 diamondT1 = 1 := by
  rw [← diamondT1_faces.1, incSign_face]; decide
@[simp] private theorem incSign_diamondE3_diamondT1 :
    incSign diamondComplex 1 diamondE3 diamondT1 = -1 := by
  rw [← diamondT1_faces.2.1, incSign_face]; decide
@[simp] private theorem incSign_diamondE4_diamondT1 :
    incSign diamondComplex 1 diamondE4 diamondT1 = 0 :=
  incSign_eq_zero_of_not_subset _ 1 _ _ (by rw [diamondE4_val, diamondT1_val]; decide)
@[simp] private theorem incSign_diamondE5_diamondT1 :
    incSign diamondComplex 1 diamondE5 diamondT1 = 0 :=
  incSign_eq_zero_of_not_subset _ 1 _ _ (by rw [diamondE5_val, diamondT1_val]; decide)
@[simp] private theorem incSign_diamondE1_diamondT2 :
    incSign diamondComplex 1 diamondE1 diamondT2 = 0 :=
  incSign_eq_zero_of_not_subset _ 1 _ _ (by rw [diamondE1_val, diamondT2_val]; decide)
@[simp] private theorem incSign_diamondE2_diamondT2 :
    incSign diamondComplex 1 diamondE2 diamondT2 = 0 :=
  incSign_eq_zero_of_not_subset _ 1 _ _ (by rw [diamondE2_val, diamondT2_val]; decide)
@[simp] private theorem incSign_diamondE3_diamondT2 :
    incSign diamondComplex 1 diamondE3 diamondT2 = 1 := by
  rw [← diamondT2_faces.2.2, incSign_face]; decide
@[simp] private theorem incSign_diamondE4_diamondT2 :
    incSign diamondComplex 1 diamondE4 diamondT2 = -1 := by
  rw [← diamondT2_faces.2.1, incSign_face]; decide
@[simp] private theorem incSign_diamondE5_diamondT2 :
    incSign diamondComplex 1 diamondE5 diamondT2 = 1 := by
  rw [← diamondT2_faces.1, incSign_face]; decide
private theorem boundaryUp_diamond_one_edges (x : diamondComplex.HilbertChain 2) :
    boundaryUp diamondComplex 1 x diamondE1 = x diamondT1 ∧
    boundaryUp diamondComplex 1 x diamondE2 = x diamondT1 ∧
    boundaryUp diamondComplex 1 x diamondE3 = -x diamondT1 + x diamondT2 ∧
    boundaryUp diamondComplex 1 x diamondE4 = -x diamondT2 ∧
    boundaryUp diamondComplex 1 x diamondE5 = x diamondT2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [boundaryUp_apply, finsum_diamondCell_two]; simp)
private theorem diamond_downCoupling_two_func_odd
    {fDown : diamondComplex.PrevHilbertChain 2 → diamondComplex.PrevHilbertChain 2}
    {f g : ℝ → ℝ} (hf : Function.Odd f) (hg1 : ∀ y, fDown y diamondE1 = g (y diamondE1))
    (hf2 : ∀ y, fDown y diamondE2 = f (y diamondE2) ∧ fDown y diamondE3 = f (y diamondE3) ∧
      fDown y diamondE4 = f (y diamondE4) ∧ fDown y diamondE5 = f (y diamondE5))
    (x : diamondComplex.HilbertChain 2) :
    downCoupling diamondComplex 2 fDown x diamondT1 =
        f (x diamondT1) + g (x diamondT1) + f (x diamondT1 - x diamondT2) ∧
      downCoupling diamondComplex 2 fDown x diamondT2 =
        2 * f (x diamondT2) + f (x diamondT2 - x diamondT1) := by
  let fUp : diamondComplex.HilbertChain 1 → diamondComplex.HilbertChain 1 := fDown
  let bx : diamondComplex.HilbertChain 1 := boundaryUp diamondComplex 1 x
  have hdc : ∀ t, downCoupling diamondComplex 2 fDown x t =
      ContinuousLinearMap.adjoint (boundaryUp diamondComplex 1) (fUp bx) t := fun t ↦ by
    rw [downCoupling_apply, boundaryDown_succ]; rfl
  obtain ⟨h1, h2, h3, h4, h5⟩ := boundaryUp_diamond_one_edges x
  have he1 : fUp bx diamondE1 = g (bx diamondE1) := hg1 bx
  obtain ⟨he2, he3, he4, he5⟩ : fUp bx diamondE2 = f (bx diamondE2) ∧
    fUp bx diamondE3 = f (bx diamondE3) ∧ fUp bx diamondE4 = f (bx diamondE4) ∧
    fUp bx diamondE5 = f (bx diamondE5) := hf2 bx
  rw [hdc diamondT1, hdc diamondT2, adjoint_boundaryUp_apply, adjoint_boundaryUp_apply,
    finsum_diamondCell_one, finsum_diamondCell_one]
  simp only [incSign_diamondE1_diamondT1, incSign_diamondE2_diamondT1,
    incSign_diamondE3_diamondT1, incSign_diamondE4_diamondT1, incSign_diamondE5_diamondT1,
    incSign_diamondE1_diamondT2, incSign_diamondE2_diamondT2, incSign_diamondE3_diamondT2,
    incSign_diamondE4_diamondT2, incSign_diamondE5_diamondT2, he1, he2, he3, he4, he5,
    bx, h1, h2, h3, h4, h5]
  exact ⟨by rw [show -x diamondT1 + x diamondT2 = -(x diamondT1 - x diamondT2) by ring, hf]
            push_cast; ring,
    by rw [show -x diamondT1 + x diamondT2 = x diamondT2 - x diamondT1 by ring, hf (x diamondT2)]
       push_cast; ring⟩
private theorem colorCoboundaryDown_diamond_two_apply {κ : Type*}
    (u : diamondComplex.OrderedPrevCell 2 → (κ →₀ ℤ)) :
    colorCoboundaryDown diamondComplex 2 u diamondT1 =
      u (toPrev diamondE1) + u (toPrev diamondE2) - u (toPrev diamondE3) ∧
    colorCoboundaryDown diamondComplex 2 u diamondT2 =
      u (toPrev diamondE3) - u (toPrev diamondE4) + u (toPrev diamondE5) := by
  have hc : ∀ t, colorCoboundaryDown diamondComplex 2 u t = ∑ᶠ e : diamondComplex.RealizationCell 1,
      incSign diamondComplex 1 e t • u (toPrev e) := fun t ↦ by
    rw [colorCoboundaryDown_apply]
    exact finsum_congr fun e : diamondComplex.RealizationCell 1 ↦ by
      change incSignPrev diamondComplex 2 e t • u (toPrev e) = _; rw [incSignPrev_succ]
  rw [hc diamondT1, hc diamondT2, finsum_diamondCell_one, finsum_diamondCell_one]
  simp only [incSign_diamondE1_diamondT1, incSign_diamondE2_diamondT1,
    incSign_diamondE3_diamondT1, incSign_diamondE4_diamondT1, incSign_diamondE5_diamondT1,
    incSign_diamondE1_diamondT2, incSign_diamondE2_diamondT2, incSign_diamondE3_diamondT2,
    incSign_diamondE4_diamondT2, incSign_diamondE5_diamondT2]
  exact ⟨by module, by module⟩

end DiamondIncidenceTable

/-! ### 2. Diamond triangle anti-colorings under the trivial edge partition -/

section DiamondTrivialPartition

/-- Trivial one-block partition `{Set.univ}` of the edges `diamondComplex.OrderedPrevCell 2`. -/
def diamondTrivialEdgePartition : Set (Set (diamondComplex.OrderedPrevCell 2)) := {Set.univ}
/-- Definitional unfolding of `diamondTrivialEdgePartition`. -/
theorem diamondTrivialEdgePartition_def :
    diamondTrivialEdgePartition =
      ({Set.univ} : Set (Set (diamondComplex.OrderedPrevCell 2))) := by rfl
/-- `diamondTrivialEdgePartition` is a valid partition of `diamondComplex.OrderedPrevCell 2`. -/
theorem isPartition_diamondTrivialEdgePartition :
    Setoid.IsPartition diamondTrivialEdgePartition := by
  have : Nonempty (diamondComplex.OrderedPrevCell 2) := ⟨toPrev diamondE1⟩
  rw [diamondTrivialEdgePartition_def]; exact isPartition_singleton_univ
/-- Coordinate formula for `downCoupling diamondComplex 2` under any uniformly odd componentwise
edge coupling map `fDown` with scalar odd function `f`. -/
theorem diamond_downCoupling_uniform_odd_apply
    {fDown : diamondComplex.PrevHilbertChain 2 → diamondComplex.PrevHilbertChain 2}
    {f : ℝ → ℝ} (hf : Function.Odd f)
    (hfDown : ∀ y (e : diamondComplex.OrderedPrevCell 2), fDown y e = f (y e))
    (x : diamondComplex.HilbertChain 2) :
    downCoupling diamondComplex 2 fDown x diamondT1 =
        2 * f (x diamondT1) + f (x diamondT1 - x diamondT2) ∧
      downCoupling diamondComplex 2 fDown x diamondT2 =
        2 * f (x diamondT2) + f (x diamondT2 - x diamondT1) := by
  obtain ⟨h1, h2⟩ := diamond_downCoupling_two_func_odd hf (fun y ↦ hfDown y _)
    (fun y ↦ ⟨hfDown y _, hfDown y _, hfDown y _, hfDown y _⟩) x
  exact ⟨by linarith, h2⟩

/-- First canonical basis color `c = Finsupp.single 0 1` in `Fin 2 →₀ ℤ`. -/
def diamondColorC : Fin 2 →₀ ℤ := Finsupp.single 0 1
/-- Definitional unfolding of `diamondColorC`. -/
theorem diamondColorC_def : diamondColorC = Finsupp.single (0 : Fin 2) (1 : ℤ) := by rfl
/-- Second canonical basis color `d = Finsupp.single 1 1` in `Fin 2 →₀ ℤ`. -/
def diamondColorD : Fin 2 →₀ ℤ := Finsupp.single 1 1
/-- Definitional unfolding of `diamondColorD`. -/
theorem diamondColorD_def : diamondColorD = Finsupp.single (1 : Fin 2) (1 : ℤ) := by rfl
private theorem diamondColor_facts :
    diamondColorC ≠ 0 ∧ diamondColorD ≠ 0 ∧ diamondColorC ≠ diamondColorD ∧
      diamondColorC ≠ -diamondColorD ∧ diamondColorC ≠ -diamondColorC :=
  ⟨fun h ↦ by have h0 := DFunLike.congr_fun h 0; simp [diamondColorC_def] at h0,
   fun h ↦ by have h1 := DFunLike.congr_fun h 1; simp [diamondColorD_def] at h1,
   fun h ↦ by have h0 := DFunLike.congr_fun h 0; simp [diamondColorC_def, diamondColorD_def] at h0,
   fun h ↦ by have h0 := DFunLike.congr_fun h 0; simp [diamondColorC_def, diamondColorD_def] at h0,
   fun h ↦ by have h0 := DFunLike.congr_fun h 0; simp [diamondColorC_def] at h0⟩

/-- Pair constructor for color vectors on `diamondComplex.RealizationCell 2`. -/
def diamondPairColoring {κ : Type*} (a b : κ →₀ ℤ)
    (t : diamondComplex.RealizationCell 2) : κ →₀ ℤ := if t = diamondT1 then a else b
/-- Definitional unfolding of `diamondPairColoring`. -/
theorem diamondPairColoring_def {κ : Type*} (a b : κ →₀ ℤ) :
    diamondPairColoring a b = fun t ↦ if t = diamondT1 then a else b := by rfl
/-- Evaluation of `diamondPairColoring` at `diamondT1`. -/
@[simp, grind =] theorem diamondPairColoring_diamondT1 {κ : Type*} (a b : κ →₀ ℤ) :
    diamondPairColoring a b diamondT1 = a := by simp [diamondPairColoring_def]
/-- Evaluation of `diamondPairColoring` at `diamondT2`. -/
@[simp, grind =] theorem diamondPairColoring_diamondT2 {κ : Type*} (a b : κ →₀ ℤ) :
    diamondPairColoring a b diamondT2 = b := by
  simp [diamondPairColoring_def, diamondT1_ne_diamondT2.symm]

/-- First canonical triangle anti-coloring `K_{2,1}` assigning distinct colors `(c, d)`. -/
def diamondColoring1 : diamondComplex.RealizationCell 2 → (Fin 2 →₀ ℤ) :=
  diamondPairColoring diamondColorC diamondColorD
/-- Definitional unfolding of `diamondColoring1`. -/
theorem diamondColoring1_def :
    diamondColoring1 = diamondPairColoring diamondColorC diamondColorD := by rfl
/-- Second canonical triangle anti-coloring `K_{2,2}` assigning equal colors `(c, c)`. -/
def diamondColoring2 : diamondComplex.RealizationCell 2 → (Fin 2 →₀ ℤ) :=
  diamondPairColoring diamondColorC diamondColorC
/-- Definitional unfolding of `diamondColoring2`. -/
theorem diamondColoring2_def :
    diamondColoring2 = diamondPairColoring diamondColorC diamondColorC := by rfl
/-- Third canonical triangle anti-coloring `K_{2,3}` assigning opposite colors `(c, -c)`. -/
def diamondColoring3 : diamondComplex.RealizationCell 2 → (Fin 2 →₀ ℤ) :=
  diamondPairColoring diamondColorC (-diamondColorC)
/-- Definitional unfolding of `diamondColoring3`. -/
theorem diamondColoring3_def :
    diamondColoring3 = diamondPairColoring diamondColorC (-diamondColorC) := by rfl
/-- Fourth canonical triangle anti-coloring `K_{2,4}` assigning `(0, 0)`. -/
def diamondColoring4 : diamondComplex.RealizationCell 2 → (Fin 2 →₀ ℤ) := diamondPairColoring 0 0
/-- Definitional unfolding of `diamondColoring4`. -/
theorem diamondColoring4_def : diamondColoring4 = diamondPairColoring 0 0 := by rfl
/-- Fifth canonical triangle anti-coloring `K_{2,5}` assigning `(c, 0)`. -/
def diamondColoring5 : diamondComplex.RealizationCell 2 → (Fin 2 →₀ ℤ) :=
  diamondPairColoring diamondColorC 0
/-- Definitional unfolding of `diamondColoring5`. -/
theorem diamondColoring5_def : diamondColoring5 = diamondPairColoring diamondColorC 0 := by rfl
/-- Sixth canonical triangle anti-coloring `K_{2,6}` assigning `(0, c)`. -/
def diamondColoring6 : diamondComplex.RealizationCell 2 → (Fin 2 →₀ ℤ) :=
  diamondPairColoring 0 diamondColorC
/-- Definitional unfolding of `diamondColoring6`. -/
theorem diamondColoring6_def : diamondColoring6 = diamondPairColoring 0 diamondColorC := by rfl

private theorem isAntiColoring_diamondPair {κ : Type*} {a b : κ →₀ ℤ}
    (ha : a ∈ ColorBasis κ) (hb : b ∈ ColorBasis κ) :
    IsAntiColoring diamondComplex 2 (diamondPairColoring a b) :=
  isAntiColoring_iff.mpr fun t ↦ by rcases diamondCell_two_cases t with rfl | rfl <;> simp [ha, hb]
/-- `diamondColoring1` is an anti-coloring of `diamondComplex.RealizationCell 2`. -/
theorem isAntiColoring_diamondColoring1 : IsAntiColoring diamondComplex 2 diamondColoring1 := by
  rw [diamondColoring1_def, diamondColorC_def, diamondColorD_def]
  exact isAntiColoring_diamondPair (single_one_mem_colorBasis 0) (single_one_mem_colorBasis 1)
/-- `diamondColoring2` is an anti-coloring of `diamondComplex.RealizationCell 2`. -/
theorem isAntiColoring_diamondColoring2 : IsAntiColoring diamondComplex 2 diamondColoring2 := by
  rw [diamondColoring2_def, diamondColorC_def]; exact isAntiColoring_diamondPair
    (single_one_mem_colorBasis 0) (single_one_mem_colorBasis 0)
/-- `diamondColoring3` is an anti-coloring of `diamondComplex.RealizationCell 2`. -/
theorem isAntiColoring_diamondColoring3 : IsAntiColoring diamondComplex 2 diamondColoring3 := by
  rw [diamondColoring3_def, diamondColorC_def]; exact isAntiColoring_diamondPair
    (single_one_mem_colorBasis 0) (neg_single_one_mem_colorBasis 0)
/-- `diamondColoring4` is an anti-coloring of `diamondComplex.RealizationCell 2`. -/
theorem isAntiColoring_diamondColoring4 : IsAntiColoring diamondComplex 2 diamondColoring4 := by
  rw [diamondColoring4_def]
  exact isAntiColoring_diamondPair zero_mem_colorBasis zero_mem_colorBasis
/-- `diamondColoring5` is an anti-coloring of `diamondComplex.RealizationCell 2`. -/
theorem isAntiColoring_diamondColoring5 : IsAntiColoring diamondComplex 2 diamondColoring5 := by
  rw [diamondColoring5_def, diamondColorC_def]; exact isAntiColoring_diamondPair
    (single_one_mem_colorBasis 0) zero_mem_colorBasis
/-- `diamondColoring6` is an anti-coloring of `diamondComplex.RealizationCell 2`. -/
theorem isAntiColoring_diamondColoring6 : IsAntiColoring diamondComplex 2 diamondColoring6 := by
  rw [diamondColoring6_def, diamondColorC_def]; exact isAntiColoring_diamondPair
    zero_mem_colorBasis (single_one_mem_colorBasis 0)
/-- Synchrony subspace `{x ∈ ℋ₂(diamondComplex) | x t₁ = x t₂}`. -/
def diamondSyncSubspace : Submodule ℝ (diamondComplex.HilbertChain 2) :=
  { carrier := {x | x diamondT1 = x diamondT2}, zero_mem' := rfl
    add_mem' := fun {x y} hx hy ↦ by change x _ = _ at hx; change y _ = _ at hy; simp [hx, hy]
    smul_mem' := fun r {x} hx ↦ by change x _ = _ at hx; simp [hx] }
/-- Membership characterization for `diamondSyncSubspace`. -/
@[simp, grind =] theorem mem_diamondSyncSubspace_iff {x : diamondComplex.HilbertChain 2} :
    x ∈ diamondSyncSubspace ↔ x diamondT1 = x diamondT2 := Iff.rfl
/-- Anti-synchrony diagonal subspace `{x ∈ ℋ₂(diamondComplex) | x t₁ = -x t₂}`. -/
def diamondAntiSyncSubspace : Submodule ℝ (diamondComplex.HilbertChain 2) :=
  { carrier := {x | x diamondT1 = -x diamondT2}, zero_mem' := by simp
    add_mem' := fun {x y} hx hy ↦ by change x _ = _ at hx; change y _ = _ at hy; simp [hx, hy]; ring
    smul_mem' := fun r {x} hx ↦ by change x _ = _ at hx; simp [hx] }
/-- Membership characterization for `diamondAntiSyncSubspace`. -/
@[simp, grind =] theorem mem_diamondAntiSyncSubspace_iff {x : diamondComplex.HilbertChain 2} :
    x ∈ diamondAntiSyncSubspace ↔ x diamondT1 = -x diamondT2 := Iff.rfl
/-- Coordinate subspace `{x ∈ ℋ₂(diamondComplex) | x t₂ = 0}`. -/
def diamondZeroT2Subspace : Submodule ℝ (diamondComplex.HilbertChain 2) :=
  { carrier := {x | x diamondT2 = 0}, zero_mem' := rfl
    add_mem' := fun {x y} hx hy ↦ by change x _ = _ at hx; change y _ = _ at hy; simp [hx, hy]
    smul_mem' := fun r {x} hx ↦ by change x _ = _ at hx; simp [hx] }
/-- Membership characterization for `diamondZeroT2Subspace`. -/
@[simp, grind =] theorem mem_diamondZeroT2Subspace_iff {x : diamondComplex.HilbertChain 2} :
    x ∈ diamondZeroT2Subspace ↔ x diamondT2 = 0 := Iff.rfl
/-- Coordinate subspace `{x ∈ ℋ₂(diamondComplex) | x t₁ = 0}`. -/
def diamondZeroT1Subspace : Submodule ℝ (diamondComplex.HilbertChain 2) :=
  { carrier := {x | x diamondT1 = 0}, zero_mem' := rfl
    add_mem' := fun {x y} hx hy ↦ by change x _ = _ at hx; change y _ = _ at hy; simp [hx, hy]
    smul_mem' := fun r {x} hx ↦ by change x _ = _ at hx; simp [hx] }
/-- Membership characterization for `diamondZeroT1Subspace`. -/
@[simp, grind =] theorem mem_diamondZeroT1Subspace_iff {x : diamondComplex.HilbertChain 2} :
    x ∈ diamondZeroT1Subspace ↔ x diamondT1 = 0 := Iff.rfl
private theorem diamond_two_rel_iff {κ M : Type*} [AddCommGroup M]
    (hz : ∀ m : M, m = -m → m = 0) (c : diamondComplex.RealizationCell 2 → (κ →₀ ℤ))
    (f : diamondComplex.RealizationCell 2 → M) :
    ((∀ s t, c s = c t → f s = f t) ∧ (∀ s t, c s = -c t → f s = -f t)) ↔
      (c diamondT1 = c diamondT2 → f diamondT1 = f diamondT2) ∧
      (c diamondT1 = -c diamondT2 → f diamondT1 = -f diamondT2) ∧
      (c diamondT1 = 0 → f diamondT1 = 0) ∧ (c diamondT2 = 0 → f diamondT2 = 0) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 _ _, h2 _ _,
      fun h0 ↦ hz _ (h2 _ _ (by rw [h0, neg_zero])),
      fun h0 ↦ hz _ (h2 _ _ (by rw [h0, neg_zero]))⟩,
    fun ⟨heq, hneg, hz1, hz2⟩ ↦ ⟨fun s t hst ↦ ?_, fun s t hst ↦ ?_⟩⟩
  · rcases diamondCell_two_cases s with rfl | rfl <;>
      rcases diamondCell_two_cases t with rfl | rfl <;>
      [rfl; exact heq hst; exact (heq hst.symm).symm; rfl]
  · rcases diamondCell_two_cases s with rfl | rfl <;>
      rcases diamondCell_two_cases t with rfl | rfl
    · simp [hz1 (finsupp_int_eq_neg_self_iff.mp hst)]
    · exact hneg hst
    · exact (neg_eq_iff_eq_neg.mpr (hneg (neg_eq_iff_eq_neg.mp hst.symm))).symm
    · simp [hz2 (finsupp_int_eq_neg_self_iff.mp hst)]
private theorem mem_antiSynchronySubspace_diamond_iff {κ : Type*}
    {c : diamondComplex.RealizationCell 2 → (κ →₀ ℤ)} {x : diamondComplex.HilbertChain 2} :
    x ∈ antiSynchronySubspace diamondComplex 2 c ↔
      (c diamondT1 = c diamondT2 → x diamondT1 = x diamondT2) ∧
      (c diamondT1 = -c diamondT2 → x diamondT1 = -x diamondT2) ∧
      (c diamondT1 = 0 → x diamondT1 = 0) ∧ (c diamondT2 = 0 → x diamondT2 = 0) :=
  (mem_antiSynchronySubspace_iff).trans (diamond_two_rel_iff (fun _ h ↦ by linarith) c x)
private theorem mem_colorAntiSynchronySubmodule_diamond_iff {κ : Type*}
    {c z : diamondComplex.RealizationCell 2 → (κ →₀ ℤ)} :
    z ∈ colorAntiSynchronySubmodule diamondComplex 2 c ↔
      (c diamondT1 = c diamondT2 → z diamondT1 = z diamondT2) ∧
      (c diamondT1 = -c diamondT2 → z diamondT1 = -z diamondT2) ∧
      (c diamondT1 = 0 → z diamondT1 = 0) ∧ (c diamondT2 = 0 → z diamondT2 = 0) :=
  (mem_colorAntiSynchronySubmodule_iff).trans
    (diamond_two_rel_iff (fun _ ↦ finsupp_int_eq_neg_self_iff.mp) c z)
/-- `diamondColoring1` defines the full phase space `⊤`. -/
@[simp, grind =] theorem antiSynchronySubspace_diamondColoring1 :
    antiSynchronySubspace diamondComplex 2 diamondColoring1 = ⊤ := by
  obtain ⟨hc0, hd0, hcd, hcnd, _⟩ := diamondColor_facts
  ext x; rw [mem_antiSynchronySubspace_diamond_iff]
  simp [diamondColoring1_def, hc0, hd0, hcd, hcnd]
/-- `diamondColoring2` defines the synchrony subspace `{x | x t₁ = x t₂}`. -/
@[simp, grind =] theorem antiSynchronySubspace_diamondColoring2 :
    antiSynchronySubspace diamondComplex 2 diamondColoring2 = diamondSyncSubspace := by
  obtain ⟨hc0, _, _, _, hcnc⟩ := diamondColor_facts
  ext x; rw [mem_antiSynchronySubspace_diamond_iff]; simp [diamondColoring2_def, hc0, hcnc]
/-- `diamondColoring3` defines the anti-synchrony subspace `{x | x t₁ = -x t₂}`. -/
@[simp, grind =] theorem antiSynchronySubspace_diamondColoring3 :
    antiSynchronySubspace diamondComplex 2 diamondColoring3 = diamondAntiSyncSubspace := by
  obtain ⟨hc0, _, _, _, hcnc⟩ := diamondColor_facts
  ext x; rw [mem_antiSynchronySubspace_diamond_iff]; simp [diamondColoring3_def, hc0, hcnc]
/-- `diamondColoring4` defines the zero subspace `⊥`. -/
@[simp, grind =] theorem antiSynchronySubspace_diamondColoring4 :
    antiSynchronySubspace diamondComplex 2 diamondColoring4 = ⊥ := by
  ext x; rw [mem_antiSynchronySubspace_diamond_iff, Submodule.mem_bot]
  simp only [diamondColoring4_def, diamondPairColoring_diamondT1, diamondPairColoring_diamondT2,
    neg_zero, forall_const]
  exact ⟨fun h ↦ by ext t; rcases diamondCell_two_cases t with rfl | rfl <;> simp [h],
    fun h ↦ by simp [h]⟩
/-- `diamondColoring5` defines the coordinate subspace `{x | x t₂ = 0}`. -/
@[simp, grind =] theorem antiSynchronySubspace_diamondColoring5 :
    antiSynchronySubspace diamondComplex 2 diamondColoring5 = diamondZeroT2Subspace := by
  ext x; rw [mem_antiSynchronySubspace_diamond_iff]
  simp [diamondColoring5_def, diamondColor_facts.1]
/-- `diamondColoring6` defines the coordinate subspace `{x | x t₁ = 0}`. -/
@[simp, grind =] theorem antiSynchronySubspace_diamondColoring6 :
    antiSynchronySubspace diamondComplex 2 diamondColoring6 = diamondZeroT1Subspace := by
  ext x; rw [mem_antiSynchronySubspace_diamond_iff]
  simp [diamondColoring6_def, diamondColor_facts.1, diamondColor_facts.1.symm]
/-- Exhaustiveness of the six anti-synchrony subspaces on `diamondComplex.HilbertChain 2`. -/
theorem antiSynchronySubspace_diamond_two_cases {κ : Type*}
    (c : diamondComplex.RealizationCell 2 → (κ →₀ ℤ)) :
    antiSynchronySubspace diamondComplex 2 c = ⊤ ∨
      antiSynchronySubspace diamondComplex 2 c = diamondSyncSubspace ∨
      antiSynchronySubspace diamondComplex 2 c = diamondAntiSyncSubspace ∨
      antiSynchronySubspace diamondComplex 2 c = ⊥ ∨
      antiSynchronySubspace diamondComplex 2 c = diamondZeroT2Subspace ∨
      antiSynchronySubspace diamondComplex 2 c = diamondZeroT1Subspace := by
  by_cases h1 : c diamondT1 = 0
  · by_cases h2 : c diamondT2 = 0
    · refine Or.inr (Or.inr (Or.inr (Or.inl (Submodule.ext fun x ↦ ?_))))
      rw [mem_antiSynchronySubspace_diamond_iff, Submodule.mem_bot]; simp only [h1, h2, neg_zero]
      exact ⟨fun h ↦ by ext t; rcases diamondCell_two_cases t with rfl | rfl <;> simp [h.2.2],
        fun h ↦ by simp [h]⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Submodule.ext fun x ↦ ?_)))))
      have hne : c diamondT1 ≠ c diamondT2 := fun h ↦ h2 (h.symm.trans h1)
      have hneg : c diamondT1 ≠ -c diamondT2 := fun h ↦ h2 (neg_eq_zero.mp (h.symm.trans h1))
      rw [mem_antiSynchronySubspace_diamond_iff, mem_diamondZeroT1Subspace_iff]; tauto
  · by_cases h2 : c diamondT2 = 0
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Submodule.ext fun x ↦ ?_)))))
      have hne : c diamondT1 ≠ c diamondT2 := fun h ↦ h1 (h.trans h2)
      have hneg : c diamondT1 ≠ -c diamondT2 := fun h ↦ h1 (by rw [h, h2, neg_zero])
      rw [mem_antiSynchronySubspace_diamond_iff, mem_diamondZeroT2Subspace_iff]; tauto
    · by_cases heq : c diamondT1 = c diamondT2
      · refine Or.inr (Or.inl (Submodule.ext fun x ↦ ?_))
        have hneg : c diamondT1 ≠ -c diamondT2 := fun h ↦
          h1 (finsupp_int_eq_neg_self_iff.mp (h.trans (congrArg Neg.neg heq.symm)))
        rw [mem_antiSynchronySubspace_diamond_iff, mem_diamondSyncSubspace_iff]; tauto
      · by_cases hneg : c diamondT1 = -c diamondT2
        · refine Or.inr (Or.inr (Or.inl (Submodule.ext fun x ↦ ?_)))
          rw [mem_antiSynchronySubspace_diamond_iff, mem_diamondAntiSyncSubspace_iff]; tauto
        · refine Or.inl (Submodule.ext fun x ↦ ?_)
          rw [mem_antiSynchronySubspace_diamond_iff, iff_true_intro (Submodule.mem_top (x := x))]
          tauto
private theorem inducedDownColoring_diamond_toPrev {κ : Type*}
    (c : diamondComplex.RealizationCell 2 → (κ →₀ ℤ)) :
    inducedDownColoring diamondComplex 2 c (toPrev diamondE1) = c diamondT1 ∧
    inducedDownColoring diamondComplex 2 c (toPrev diamondE2) = c diamondT1 ∧
    inducedDownColoring diamondComplex 2 c (toPrev diamondE3) = -c diamondT1 + c diamondT2 ∧
    inducedDownColoring diamondComplex 2 c (toPrev diamondE4) = -c diamondT2 ∧
    inducedDownColoring diamondComplex 2 c (toPrev diamondE5) = c diamondT2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [inducedDownColoring_toPrev, finsum_diamondCell_two]; simp)
private theorem inducedDownColoring_diamondColoring2_toPrev :
    inducedDownColoring diamondComplex 2 diamondColoring2 (toPrev diamondE1) = diamondColorC ∧
    inducedDownColoring diamondComplex 2 diamondColoring2 (toPrev diamondE2) = diamondColorC ∧
    inducedDownColoring diamondComplex 2 diamondColoring2 (toPrev diamondE3) = 0 ∧
    inducedDownColoring diamondComplex 2 diamondColoring2 (toPrev diamondE4) = -diamondColorC ∧
    inducedDownColoring diamondComplex 2 diamondColoring2 (toPrev diamondE5) = diamondColorC := by
  have h := inducedDownColoring_diamond_toPrev diamondColoring2
  simpa [diamondColoring2_def] using h
private theorem inducedDownColoring_diamondColoring3_toPrev :
    inducedDownColoring diamondComplex 2 diamondColoring3 (toPrev diamondE1) = diamondColorC ∧
    inducedDownColoring diamondComplex 2 diamondColoring3 (toPrev diamondE2) = diamondColorC ∧
    inducedDownColoring diamondComplex 2 diamondColoring3 (toPrev diamondE3) =
      (-2 : ℤ) • diamondColorC ∧
    inducedDownColoring diamondComplex 2 diamondColoring3 (toPrev diamondE4) = diamondColorC ∧
    inducedDownColoring diamondComplex 2 diamondColoring3 (toPrev diamondE5) = -diamondColorC := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := inducedDownColoring_diamond_toPrev diamondColoring3
  simp only [diamondColoring3_def, diamondPairColoring_diamondT1,
    diamondPairColoring_diamondT2, neg_neg] at h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3.trans (by module), h4, h5⟩
private theorem inducedDownColoring_diamondColoring5_toPrev :
    inducedDownColoring diamondComplex 2 diamondColoring5 (toPrev diamondE1) = diamondColorC ∧
    inducedDownColoring diamondComplex 2 diamondColoring5 (toPrev diamondE2) = diamondColorC ∧
    inducedDownColoring diamondComplex 2 diamondColoring5 (toPrev diamondE3) = -diamondColorC ∧
    inducedDownColoring diamondComplex 2 diamondColoring5 (toPrev diamondE4) = 0 ∧
    inducedDownColoring diamondComplex 2 diamondColoring5 (toPrev diamondE5) = 0 := by
  have h := inducedDownColoring_diamond_toPrev diamondColoring5
  simpa [diamondColoring5_def] using h
/-- Explicit induced lower coloring `K_{2,2}^↓ = (c, c, 0, -c, c)` on `diamondComplex`. -/
theorem inducedDownColoring_diamondColoring2 :
    inducedDownColoring diamondComplex 2 diamondColoring2 diamondE1 = diamondColorC ∧
    inducedDownColoring diamondComplex 2 diamondColoring2 diamondE2 = diamondColorC ∧
    inducedDownColoring diamondComplex 2 diamondColoring2 diamondE3 = 0 ∧
    inducedDownColoring diamondComplex 2 diamondColoring2 diamondE4 = -diamondColorC ∧
    inducedDownColoring diamondComplex 2 diamondColoring2 diamondE5 = diamondColorC :=
  inducedDownColoring_diamondColoring2_toPrev
/-- Explicit induced lower coloring `K_{2,3}^↓ = (c, c, -2c, c, -c)` on `diamondComplex`. -/
theorem inducedDownColoring_diamondColoring3 :
    inducedDownColoring diamondComplex 2 diamondColoring3 diamondE1 = diamondColorC ∧
    inducedDownColoring diamondComplex 2 diamondColoring3 diamondE2 = diamondColorC ∧
    inducedDownColoring diamondComplex 2 diamondColoring3 diamondE3 = (-2 : ℤ) • diamondColorC ∧
    inducedDownColoring diamondComplex 2 diamondColoring3 diamondE4 = diamondColorC ∧
    inducedDownColoring diamondComplex 2 diamondColoring3 diamondE5 = -diamondColorC :=
  inducedDownColoring_diamondColoring3_toPrev
/-- Explicit induced lower coloring `K_{2,5}^↓ = (c, c, -c, 0, 0)` on `diamondComplex`. -/
theorem inducedDownColoring_diamondColoring5 :
    inducedDownColoring diamondComplex 2 diamondColoring5 diamondE1 = diamondColorC ∧
    inducedDownColoring diamondComplex 2 diamondColoring5 diamondE2 = diamondColorC ∧
    inducedDownColoring diamondComplex 2 diamondColoring5 diamondE3 = -diamondColorC ∧
    inducedDownColoring diamondComplex 2 diamondColoring5 diamondE4 = 0 ∧
    inducedDownColoring diamondComplex 2 diamondColoring5 diamondE5 = 0 :=
  inducedDownColoring_diamondColoring5_toPrev

private theorem filteredDownColoring_univ_eq_self {κ : Type*}
    (c : diamondComplex.RealizationCell 2 → (κ →₀ ℤ)) (a : κ →₀ ℤ)
    (h : ∀ v : diamondComplex.OrderedPrevCell 2,
      inducedDownColoring diamondComplex 2 c v = 0 ∨
        inducedDownColoring diamondComplex 2 c v = a ∨
        inducedDownColoring diamondComplex 2 c v = -a) :
    filteredDownColoring diamondComplex 2 c a Set.univ =
      inducedDownColoring diamondComplex 2 c := by
  classical
  funext v; rw [filteredDownColoring_apply]
  rcases h v with h0 | ha | hna <;> [simp [h0]; simp [ha]; simp [hna]]
/-- Filtered lower color vector identity `[K_{2,2}^↓]_{c, X₁} = K_{2,2}^↓` and coboundary
`B₂^T [K_{2,2}^↓]_{c, X₁} = (2c, 2c) ∈ Δ_{K_{2,2}}^𝒦`. -/
theorem colorCoboundaryDown_filtered_diamondColoring2_univ :
    filteredDownColoring diamondComplex 2 diamondColoring2 diamondColorC Set.univ =
      inducedDownColoring diamondComplex 2 diamondColoring2 ∧
    colorCoboundaryDown diamondComplex 2
      (filteredDownColoring diamondComplex 2 diamondColoring2 diamondColorC Set.univ) =
        diamondPairColoring ((2 : ℤ) • diamondColorC) ((2 : ℤ) • diamondColorC) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := inducedDownColoring_diamondColoring2_toPrev
  have hfilt := filteredDownColoring_univ_eq_self diamondColoring2 diamondColorC fun v ↦ by
    rcases diamondPrevCell_two_cases v with rfl | rfl | rfl | rfl | rfl <;>
      simp [h1, h2, h3, h4, h5]
  obtain ⟨hcob1, hcob2⟩ := colorCoboundaryDown_diamond_two_apply
    (inducedDownColoring diamondComplex 2 diamondColoring2)
  refine ⟨hfilt, funext fun t ↦ ?_⟩; rw [hfilt]; rcases diamondCell_two_cases t with rfl | rfl
  · rw [hcob1, diamondPairColoring_diamondT1, h1, h2, h3]; module
  · rw [hcob2, diamondPairColoring_diamondT2, h3, h4, h5]; module
/-- Coboundary evaluations `B₂^T [K_{2,3}^↓]_{c, X₁} = (2c, -2c)` and
`B₂^T [K_{2,3}^↓]_{2c, X₁} = (2c, -2c)` for `diamondColoring3` on `Set.univ`. -/
theorem colorCoboundaryDown_filtered_diamondColoring3_univ :
    colorCoboundaryDown diamondComplex 2
      (filteredDownColoring diamondComplex 2 diamondColoring3 diamondColorC Set.univ) =
        diamondPairColoring ((2 : ℤ) • diamondColorC) ((-2 : ℤ) • diamondColorC) ∧
    colorCoboundaryDown diamondComplex 2
      (filteredDownColoring diamondComplex 2 diamondColoring3 ((2 : ℤ) • diamondColorC)
        Set.univ) =
        diamondPairColoring ((2 : ℤ) • diamondColorC) ((-2 : ℤ) • diamondColorC) := by
  classical
  obtain ⟨h1, h2, h3, h4, h5⟩ := inducedDownColoring_diamondColoring3_toPrev
  have ne0 : ∀ {x y : Fin 2 →₀ ℤ}, x 0 ≠ y 0 → x ≠ y := fun h e ↦ h (DFunLike.congr_fun e 0)
  have hne1 : (-2 : ℤ) • diamondColorC ≠ diamondColorC := ne0 (by simp [diamondColorC_def])
  have hne2 : (-2 : ℤ) • diamondColorC ≠ -diamondColorC := ne0 (by simp [diamondColorC_def])
  have hne3 : diamondColorC ≠ (2 : ℤ) • diamondColorC := ne0 (by simp [diamondColorC_def])
  have hne4 : diamondColorC ≠ -((2 : ℤ) • diamondColorC) := ne0 (by simp [diamondColorC_def])
  have hne5 : -diamondColorC ≠ (2 : ℤ) • diamondColorC := ne0 (by simp [diamondColorC_def])
  have hne6 : -diamondColorC ≠ -((2 : ℤ) • diamondColorC) := ne0 (by simp [diamondColorC_def])
  have hm2 : (-2 : ℤ) • diamondColorC = -((2 : ℤ) • diamondColorC) := by module
  obtain ⟨hc1, hc2⟩ := colorCoboundaryDown_diamond_two_apply
    (filteredDownColoring diamondComplex 2 diamondColoring3 diamondColorC Set.univ)
  obtain ⟨hd1, hd2⟩ := colorCoboundaryDown_diamond_two_apply
    (filteredDownColoring diamondComplex 2 diamondColoring3 ((2 : ℤ) • diamondColorC) Set.univ)
  refine ⟨funext fun t ↦ ?_, funext fun t ↦ ?_⟩ <;> rcases diamondCell_two_cases t with rfl | rfl
  · rw [hc1, diamondPairColoring_diamondT1]
    simp only [filteredDownColoring_apply, Set.mem_univ, true_and, h1, h2, h3, hne1, hne2,
      true_or, or_self, ↓reduceIte]; module
  · rw [hc2, diamondPairColoring_diamondT2]
    simp only [filteredDownColoring_apply, Set.mem_univ, true_and, h3, h4, h5, hne1, hne2,
      true_or, or_true, or_self, ↓reduceIte]; module
  · rw [hd1, diamondPairColoring_diamondT1]
    simp only [filteredDownColoring_apply, Set.mem_univ, true_and, h1, h2, h3, hne3, hne4,
      hm2, or_true, or_self, ↓reduceIte]; module
  · rw [hd2, diamondPairColoring_diamondT2]
    simp only [filteredDownColoring_apply, Set.mem_univ, true_and, h3, h4, h5, hne3, hne4,
      hne5, hne6, hm2, or_true, or_self, ↓reduceIte]; module
/-- Filtered coboundary `B₂^T [K_{2,5}^↓]_{c, X₁} = (3c, -c) ∉ Δ_{K_{2,5}}^𝒦` refuting down-balance
of `diamondColoring5` under `{Set.univ}`. -/
theorem colorCoboundaryDown_filtered_diamondColoring5_univ :
    filteredDownColoring diamondComplex 2 diamondColoring5 diamondColorC Set.univ =
      inducedDownColoring diamondComplex 2 diamondColoring5 ∧
    colorCoboundaryDown diamondComplex 2
      (filteredDownColoring diamondComplex 2 diamondColoring5 diamondColorC Set.univ) =
        diamondPairColoring ((3 : ℤ) • diamondColorC) (-diamondColorC) ∧
    colorCoboundaryDown diamondComplex 2
      (filteredDownColoring diamondComplex 2 diamondColoring5 diamondColorC Set.univ) ∉
        colorAntiSynchronySubmodule diamondComplex 2 diamondColoring5 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := inducedDownColoring_diamondColoring5_toPrev
  have hfilt := filteredDownColoring_univ_eq_self diamondColoring5 diamondColorC fun v ↦ by
    rcases diamondPrevCell_two_cases v with rfl | rfl | rfl | rfl | rfl <;>
      simp [h1, h2, h3, h4, h5]
  obtain ⟨hcob1, hcob2⟩ := colorCoboundaryDown_diamond_two_apply
    (inducedDownColoring diamondComplex 2 diamondColoring5)
  have hcob : colorCoboundaryDown diamondComplex 2
      (filteredDownColoring diamondComplex 2 diamondColoring5 diamondColorC Set.univ) =
        diamondPairColoring ((3 : ℤ) • diamondColorC) (-diamondColorC) := funext fun t ↦ by
    rw [hfilt]; rcases diamondCell_two_cases t with rfl | rfl <;>
      [rw [hcob1, diamondPairColoring_diamondT1, h1, h2, h3];
       rw [hcob2, diamondPairColoring_diamondT2, h3, h4, h5]] <;> module
  refine ⟨hfilt, hcob, fun hmem ↦ ?_⟩
  rw [hcob, mem_colorAntiSynchronySubmodule_diamond_iff] at hmem
  have ht2 := hmem.2.2.2 (by simp [diamondColoring5_def])
  rw [diamondPairColoring_diamondT2] at ht2; exact diamondColor_facts.1 (neg_eq_zero.mp ht2)

/-- `diamondColoring1` is down-balanced with respect to any edge partition `cQ`. -/
theorem isDownBalanced_diamondColoring1 (cQ : Set (Set (diamondComplex.OrderedPrevCell 2))) :
    IsDownBalanced diamondComplex 2 cQ diamondColoring1 := by
  obtain ⟨hc0, hd0, hcd, hcnd, _⟩ := diamondColor_facts
  rw [isDownBalanced_iff_mem_colorAntiSynchronySubmodule]; intro Q _ a
  rw [mem_colorAntiSynchronySubmodule_diamond_iff]; simp [diamondColoring1_def, hc0, hd0, hcd, hcnd]
/-- `diamondColoring2` is down-balanced with respect to `{Set.univ}`. -/
theorem isDownBalanced_diamondColoring2_trivial :
    IsDownBalanced diamondComplex 2 diamondTrivialEdgePartition diamondColoring2 := by
  rw [isDownBalanced_iff_forall_inducedDownColoring]
  intro Q hQ v; rw [diamondTrivialEdgePartition_def, Set.mem_singleton_iff] at hQ; subst hQ
  obtain ⟨h1, h2, h3, h4, h5⟩ := inducedDownColoring_diamondColoring2_toPrev
  obtain ⟨hc0, _, _, _, hcnc⟩ := diamondColor_facts
  have hmem_c : colorCoboundaryDown diamondComplex 2
      (filteredDownColoring diamondComplex 2 diamondColoring2 diamondColorC Set.univ) ∈
      colorAntiSynchronySubmodule diamondComplex 2 diamondColoring2 := by
    rw [colorCoboundaryDown_filtered_diamondColoring2_univ.2,
      mem_colorAntiSynchronySubmodule_diamond_iff]; simp [diamondColoring2_def, hc0, hcnc]
  rcases diamondPrevCell_two_cases v with rfl | rfl | rfl | rfl | rfl <;>
    [exact h1 ▸ hmem_c; exact h2 ▸ hmem_c;
     (rw [h3, filteredDownColoring_zero, map_zero]; exact Submodule.zero_mem _);
     (rw [h4, filteredDownColoring_neg]; exact hmem_c); exact h5 ▸ hmem_c]
/-- `diamondColoring3` is down-balanced with respect to `{Set.univ}`. -/
theorem isDownBalanced_diamondColoring3_trivial :
    IsDownBalanced diamondComplex 2 diamondTrivialEdgePartition diamondColoring3 := by
  rw [isDownBalanced_iff_forall_inducedDownColoring]
  intro Q hQ v; rw [diamondTrivialEdgePartition_def, Set.mem_singleton_iff] at hQ; subst hQ
  obtain ⟨h1, h2, h3, h4, h5⟩ := inducedDownColoring_diamondColoring3_toPrev
  obtain ⟨hc1, hc2⟩ := colorCoboundaryDown_filtered_diamondColoring3_univ
  obtain ⟨hc0, _, _, _, hcnc⟩ := diamondColor_facts
  have hp : diamondPairColoring ((2 : ℤ) • diamondColorC) ((-2 : ℤ) • diamondColorC) ∈
      colorAntiSynchronySubmodule diamondComplex 2 diamondColoring3 := by
    rw [mem_colorAntiSynchronySubmodule_diamond_iff]; simp [diamondColoring3_def, hc0, hcnc]
  rcases diamondPrevCell_two_cases v with rfl | rfl | rfl | rfl | rfl
  · rw [h1, hc1]; exact hp
  · rw [h2, hc1]; exact hp
  · rw [h3, show (-2 : ℤ) • diamondColorC = -((2 : ℤ) • diamondColorC) by module,
      filteredDownColoring_neg, hc2]; exact hp
  · rw [h4, hc1]; exact hp
  · rw [h5, filteredDownColoring_neg, hc1]; exact hp
/-- `diamondColoring4` is down-balanced with respect to any edge partition `cQ`. -/
theorem isDownBalanced_diamondColoring4 (cQ : Set (Set (diamondComplex.OrderedPrevCell 2))) :
    IsDownBalanced diamondComplex 2 cQ diamondColoring4 := by
  classical
  rw [isDownBalanced_iff_mem_colorAntiSynchronySubmodule]; intro Q _ a
  have hind0 : inducedDownColoring diamondComplex 2 diamondColoring4 = 0 := by
    funext v; rw [inducedDownColoring_def, finsum_diamondCell_two]; simp [diamondColoring4_def]
  have hf0 : filteredDownColoring diamondComplex 2 diamondColoring4 a Q = 0 := by
    funext v; rw [filteredDownColoring_apply, hind0]; split_ifs <;> rfl
  rw [hf0, map_zero]; exact Submodule.zero_mem _
/-- `diamondColoring5` is NOT down-balanced with respect to `{Set.univ}`. -/
theorem not_isDownBalanced_diamondColoring5_trivial :
    ¬ IsDownBalanced diamondComplex 2 diamondTrivialEdgePartition diamondColoring5 := by
  rw [isDownBalanced_iff_mem_colorAntiSynchronySubmodule, diamondTrivialEdgePartition_def]
  exact fun h ↦ colorCoboundaryDown_filtered_diamondColoring5_univ.2.2
    (h Set.univ (Set.mem_singleton _) diamondColorC)
/-- `diamondColoring6` is NOT down-balanced with respect to `{Set.univ}`. -/
theorem not_isDownBalanced_diamondColoring6_trivial :
    ¬ IsDownBalanced diamondComplex 2 diamondTrivialEdgePartition diamondColoring6 := by
  classical
  rw [isDownBalanced_iff_mem_colorAntiSynchronySubmodule, diamondTrivialEdgePartition_def]; intro h
  have hmem := h Set.univ (Set.mem_singleton _) diamondColorC
  obtain ⟨h1, h2, h3, _, _⟩ := inducedDownColoring_diamond_toPrev diamondColoring6
  have hc6 : diamondColoring6 diamondT1 = 0 ∧ diamondColoring6 diamondT2 = diamondColorC := by
    simp [diamondColoring6_def]
  rw [hc6.1] at h1 h2; rw [hc6.1, hc6.2, neg_zero, zero_add] at h3
  obtain ⟨hcob1, _⟩ := colorCoboundaryDown_diamond_two_apply
    (filteredDownColoring diamondComplex 2 diamondColoring6 diamondColorC Set.univ)
  have ht1 : colorCoboundaryDown diamondComplex 2
      (filteredDownColoring diamondComplex 2 diamondColoring6 diamondColorC Set.univ)
        diamondT1 = -diamondColorC := by
    rw [hcob1]; simp [filteredDownColoring_apply, h1, h2, h3, diamondColor_facts.1.symm]
  rw [mem_colorAntiSynchronySubmodule_diamond_iff] at hmem
  exact diamondColor_facts.1 (neg_eq_zero.mp (ht1 ▸ hmem.2.2.1 (by simp [diamondColoring6_def])))

private theorem isDownBalanced_of_invariant_eq {κ₁ κ₂ : Type*}
    {cQ : Set (Set (diamondComplex.OrderedPrevCell 2))} (hcQ : Setoid.IsPartition cQ)
    {c₁ : diamondComplex.RealizationCell 2 → (κ₁ →₀ ℤ)}
    {c₂ : diamondComplex.RealizationCell 2 → (κ₂ →₀ ℤ)} (hc₂ : IsAntiColoring diamondComplex 2 c₂)
    (heq : antiSynchronySubspace diamondComplex 2 c₁ = antiSynchronySubspace diamondComplex 2 c₂)
    (hinv : ∀ fDown, IsPartitionedOddComponentwiseMap cQ fDown →
      Set.MapsTo (downCoupling diamondComplex 2 fDown)
        (antiSynchronySubspace diamondComplex 2 c₁)
        (antiSynchronySubspace diamondComplex 2 c₁)) :
    IsDownBalanced diamondComplex 2 cQ c₂ := by
  rw [← antiSynchronySubspace_downCoupling_invariant_iff diamondComplex 2 hcQ hc₂]
  intro fDown hf; rw [← heq]; exact hinv fDown hf
/-- Complete classification of invariant anti-synchrony subspaces of `diamondComplex.HilbertChain 2`
under `{Set.univ}`: invariant iff equal to `⊤`, `diamondSyncSubspace`, `diamondAntiSyncSubspace`,
or `⊥`. -/
theorem diamond_antiSynchrony_trivialPartition_invariant_iff {κ : Type*}
    (c : diamondComplex.RealizationCell 2 → (κ →₀ ℤ)) :
    (∀ fDown, IsPartitionedOddComponentwiseMap diamondTrivialEdgePartition fDown →
      Set.MapsTo (downCoupling diamondComplex 2 fDown)
        (antiSynchronySubspace diamondComplex 2 c)
        (antiSynchronySubspace diamondComplex 2 c)) ↔
      (antiSynchronySubspace diamondComplex 2 c = ⊤ ∨
        antiSynchronySubspace diamondComplex 2 c = diamondSyncSubspace ∨
        antiSynchronySubspace diamondComplex 2 c = diamondAntiSyncSubspace ∨
        antiSynchronySubspace diamondComplex 2 c = ⊥) := by
  have hpart := isPartition_diamondTrivialEdgePartition
  refine ⟨fun hinv ↦ ?_, fun hcases ↦ ?_⟩
  · rcases antiSynchronySubspace_diamond_two_cases c with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact False.elim (not_isDownBalanced_diamondColoring5_trivial
        (isDownBalanced_of_invariant_eq hpart isAntiColoring_diamondColoring5
          (h.trans antiSynchronySubspace_diamondColoring5.symm) hinv))
    · exact False.elim (not_isDownBalanced_diamondColoring6_trivial
        (isDownBalanced_of_invariant_eq hpart isAntiColoring_diamondColoring6
          (h.trans antiSynchronySubspace_diamondColoring6.symm) hinv))
  · rcases hcases with h | h | h | h
    · rw [h]; exact fun _ _ _ _ ↦ trivial
    · rw [h, ← antiSynchronySubspace_diamondColoring2]
      exact (antiSynchronySubspace_downCoupling_invariant_iff diamondComplex 2 hpart
        isAntiColoring_diamondColoring2).mpr isDownBalanced_diamondColoring2_trivial
    · rw [h, ← antiSynchronySubspace_diamondColoring3]
      exact (antiSynchronySubspace_downCoupling_invariant_iff diamondComplex 2 hpart
        isAntiColoring_diamondColoring3).mpr isDownBalanced_diamondColoring3_trivial
    · rw [h, ← antiSynchronySubspace_diamondColoring4]
      exact (antiSynchronySubspace_downCoupling_invariant_iff diamondComplex 2 hpart
        isAntiColoring_diamondColoring4).mpr (isDownBalanced_diamondColoring4 _)

end DiamondTrivialPartition

/-! ### 3. Diamond triangle anti-colorings under the two-block edge partition -/

section DiamondTwoBlockPartition

/-- First edge block `Q₁ = {diamondE1}` in `diamondComplex.OrderedPrevCell 2`. -/
def diamondEdgeBlock1 : Set (diamondComplex.OrderedPrevCell 2) := {diamondE1}
/-- Definitional unfolding of `diamondEdgeBlock1`. -/
theorem diamondEdgeBlock1_def :
    diamondEdgeBlock1 = ({diamondE1} : Set (diamondComplex.OrderedPrevCell 2)) := by rfl
/-- Second edge block `Q₂ = {diamondE2, diamondE3, diamondE4, diamondE5}`. -/
def diamondEdgeBlock2 : Set (diamondComplex.OrderedPrevCell 2) :=
  {diamondE2, diamondE3, diamondE4, diamondE5}
/-- Definitional unfolding of `diamondEdgeBlock2`. -/
theorem diamondEdgeBlock2_def : diamondEdgeBlock2 =
    ({diamondE2, diamondE3, diamondE4, diamondE5} : Set (diamondComplex.OrderedPrevCell 2)) := by
  rfl
/-- Two-block edge partition `𝒬 = {Q₁, Q₂}` of `diamondComplex.OrderedPrevCell 2`. -/
def diamondTwoBlockEdgePartition : Set (Set (diamondComplex.OrderedPrevCell 2)) :=
  {diamondEdgeBlock1, diamondEdgeBlock2}
/-- Definitional unfolding of `diamondTwoBlockEdgePartition`. -/
theorem diamondTwoBlockEdgePartition_def :
    diamondTwoBlockEdgePartition = {diamondEdgeBlock1, diamondEdgeBlock2} := by rfl
private theorem mem_diamondEdgeBlock1_iff (v : diamondComplex.OrderedPrevCell 2) :
    v ∈ diamondEdgeBlock1 ↔ v = toPrev diamondE1 := by
  change ofPrev v ∈ ({diamondE1} : Set (diamondComplex.RealizationCell 1)) ↔ v = toPrev diamondE1
  rw [Set.mem_singleton_iff]; exact ⟨congrArg toPrev, congrArg ofPrev⟩
private theorem mem_diamondEdgeBlock2_iff (v : diamondComplex.OrderedPrevCell 2) :
    v ∈ diamondEdgeBlock2 ↔ v ≠ toPrev diamondE1 := by
  obtain ⟨hne2, hne3, hne4, hne5⟩ := diamondE1_ne_other
  change ofPrev v ∈ ({diamondE2, diamondE3, diamondE4, diamondE5} :
    Set (diamondComplex.RealizationCell 1)) ↔ v ≠ toPrev diamondE1
  rcases diamondPrevCell_two_cases v with rfl | rfl | rfl | rfl | rfl
  · change diamondE1 ∈ _ ↔ _; simp [hne2, hne3, hne4, hne5]
  · change diamondE2 ∈ _ ↔ _; simp [toPrev_inj, hne2.symm]
  · change diamondE3 ∈ _ ↔ _; simp [toPrev_inj, hne3.symm]
  · change diamondE4 ∈ _ ↔ _; simp [toPrev_inj, hne4.symm]
  · change diamondE5 ∈ _ ↔ _; simp [toPrev_inj, hne5.symm]
/-- `diamondTwoBlockEdgePartition` is a valid partition of `diamondComplex.OrderedPrevCell 2`. -/
theorem isPartition_diamondTwoBlockEdgePartition :
    Setoid.IsPartition diamondTwoBlockEdgePartition := by
  rw [diamondTwoBlockEdgePartition_def]; refine ⟨?_, fun v ↦ ?_⟩
  · rintro (h1 | h2)
    · exact Set.notMem_empty _ (h1 ▸ (mem_diamondEdgeBlock1_iff _).mpr rfl)
    · exact Set.notMem_empty _ (Set.mem_singleton_iff.mp h2 ▸
        (mem_diamondEdgeBlock2_iff _).mpr (mt toPrev_inj.mp diamondE1_ne_other.1.symm))
  · by_cases hv : v = toPrev diamondE1
    · refine ⟨diamondEdgeBlock1, ⟨Or.inl rfl, (mem_diamondEdgeBlock1_iff v).mpr hv⟩, ?_⟩
      rintro Q ⟨rfl | hQ, hm⟩ <;> [rfl;
        exact False.elim (((mem_diamondEdgeBlock2_iff v).mp (Set.mem_singleton_iff.mp hQ ▸ hm)) hv)]
    · refine ⟨diamondEdgeBlock2, ⟨Or.inr rfl, (mem_diamondEdgeBlock2_iff v).mpr hv⟩, ?_⟩
      rintro Q ⟨rfl | hQ, hm⟩ <;>
        [exact False.elim (hv ((mem_diamondEdgeBlock1_iff v).mp hm));
         exact Set.mem_singleton_iff.mp hQ]
/-- Characterization of `IsPartitionedOddComponentwiseMap diamondTwoBlockEdgePartition` via two
odd scalar functions `g` (on `diamondE1`) and `f` (on `diamondE2`–`diamondE5`). -/
theorem isPartitionedOddComponentwiseMap_diamondTwoBlock_iff
    (fDown : diamondComplex.PrevHilbertChain 2 → diamondComplex.PrevHilbertChain 2) :
    IsPartitionedOddComponentwiseMap diamondTwoBlockEdgePartition fDown ↔
      ∃ f g : ℝ → ℝ, Function.Odd f ∧ Function.Odd g ∧
        (∀ y, fDown y diamondE1 = g (y diamondE1)) ∧
        (∀ y, fDown y diamondE2 = f (y diamondE2) ∧ fDown y diamondE3 = f (y diamondE3) ∧
          fDown y diamondE4 = f (y diamondE4) ∧ fDown y diamondE5 = f (y diamondE5)) := by
  rw [isPartitionedOddComponentwiseMap_iff_exists_coord, diamondTwoBlockEdgePartition_def]
  obtain ⟨hne2, hne3, hne4, hne5⟩ := diamondE1_ne_other
  refine ⟨fun ⟨φ, hodd, hP, hφ⟩ ↦ ?_, fun ⟨f, g, hf, hg, hg1, hf2⟩ ↦ ?_⟩
  · refine ⟨φ (toPrev diamondE2), φ (toPrev diamondE1), hodd _, hodd _, fun y ↦ hφ y _, fun y ↦ ?_⟩
    have h2 : ∀ v ∈ diamondEdgeBlock2, φ v = φ (toPrev diamondE2) := fun v hv ↦
      hP diamondEdgeBlock2 (Or.inr rfl) v hv (toPrev diamondE2)
        ((mem_diamondEdgeBlock2_iff _).mpr (mt toPrev_inj.mp hne2.symm))
    exact ⟨hφ y (toPrev diamondE2),
      (hφ y (toPrev diamondE3)).trans (congrFun (h2 (toPrev diamondE3)
        ((mem_diamondEdgeBlock2_iff _).mpr (mt toPrev_inj.mp hne3.symm))) _),
      (hφ y (toPrev diamondE4)).trans (congrFun (h2 (toPrev diamondE4)
        ((mem_diamondEdgeBlock2_iff _).mpr (mt toPrev_inj.mp hne4.symm))) _),
      (hφ y (toPrev diamondE5)).trans (congrFun (h2 (toPrev diamondE5)
        ((mem_diamondEdgeBlock2_iff _).mpr (mt toPrev_inj.mp hne5.symm))) _)⟩
  · classical
    refine ⟨fun v ↦ if v ∈ diamondEdgeBlock1 then g else f,
      fun v ↦ by dsimp only; split_ifs <;> assumption, fun Q hQ s hs t ht ↦ ?_, fun y v ↦ ?_⟩
    · rcases hQ with rfl | hQ
      · simp [hs, ht]
      · rw [Set.mem_singleton_iff.mp hQ] at hs ht
        have hs1 : s ∉ diamondEdgeBlock1 := fun h ↦
          (mem_diamondEdgeBlock2_iff s).mp hs ((mem_diamondEdgeBlock1_iff s).mp h)
        have ht1 : t ∉ diamondEdgeBlock1 := fun h ↦
          (mem_diamondEdgeBlock2_iff t).mp ht ((mem_diamondEdgeBlock1_iff t).mp h)
        simp [hs1, ht1]
    · dsimp only; rcases diamondPrevCell_two_cases v with rfl | rfl | rfl | rfl | rfl
      · simp only [mem_diamondEdgeBlock1_iff, ↓reduceIte]; exact hg1 y
      · simp only [mem_diamondEdgeBlock1_iff, toPrev_inj, hne2.symm, ↓reduceIte]; exact (hf2 y).1
      · simp only [mem_diamondEdgeBlock1_iff, toPrev_inj, hne3.symm, ↓reduceIte]; exact (hf2 y).2.1
      · simp only [mem_diamondEdgeBlock1_iff, toPrev_inj, hne4.symm, ↓reduceIte]
        exact (hf2 y).2.2.1
      · simp only [mem_diamondEdgeBlock1_iff, toPrev_inj, hne5.symm, ↓reduceIte]
        exact (hf2 y).2.2.2
/-- Coordinate formula for `downCoupling diamondComplex 2` under the two-block edge partition. -/
theorem diamond_downCoupling_twoBlock_odd_apply
    {fDown : diamondComplex.PrevHilbertChain 2 → diamondComplex.PrevHilbertChain 2}
    {f g : ℝ → ℝ} (hf : Function.Odd f) (hg1 : ∀ y, fDown y diamondE1 = g (y diamondE1))
    (hf2 : ∀ y, fDown y diamondE2 = f (y diamondE2) ∧ fDown y diamondE3 = f (y diamondE3) ∧
      fDown y diamondE4 = f (y diamondE4) ∧ fDown y diamondE5 = f (y diamondE5))
    (x : diamondComplex.HilbertChain 2) :
    downCoupling diamondComplex 2 fDown x diamondT1 =
        f (x diamondT1) + g (x diamondT1) + f (x diamondT1 - x diamondT2) ∧
      downCoupling diamondComplex 2 fDown x diamondT2 =
        2 * f (x diamondT2) + f (x diamondT2 - x diamondT1) :=
  diamond_downCoupling_two_func_odd hf hg1 hf2 x

private theorem filteredDownColoring_diamondEdgeBlock1 {κ : Type*}
    {c : diamondComplex.RealizationCell 2 → (κ →₀ ℤ)} {a : κ →₀ ℤ}
    (ha : inducedDownColoring diamondComplex 2 c (toPrev diamondE1) = a) :
    filteredDownColoring diamondComplex 2 c a diamondEdgeBlock1 =
      Set.indicator diamondEdgeBlock1 (fun _ ↦ a) := by
  classical
  funext v; rw [filteredDownColoring_apply, Set.indicator_apply]
  by_cases hv : v ∈ diamondEdgeBlock1
  · have hv1 := (mem_diamondEdgeBlock1_iff v).mp hv; subst hv1; simp [hv, ha]
  · simp [hv]
/-- Filtered lower color vectors and coboundaries on `Q₁ = {diamondE1}` for `diamondColoring2`
and `diamondColoring3`: both filter to `(c, 0, 0, 0, 0)` with coboundary `(c, 0)`. -/
theorem colorCoboundaryDown_filtered_diamondEdgeBlock1 :
    filteredDownColoring diamondComplex 2 diamondColoring2 diamondColorC diamondEdgeBlock1 =
      Set.indicator diamondEdgeBlock1 (fun _ ↦ diamondColorC) ∧
    filteredDownColoring diamondComplex 2 diamondColoring3 diamondColorC diamondEdgeBlock1 =
      Set.indicator diamondEdgeBlock1 (fun _ ↦ diamondColorC) ∧
    colorCoboundaryDown diamondComplex 2
      (filteredDownColoring diamondComplex 2 diamondColoring2 diamondColorC
        diamondEdgeBlock1) = diamondPairColoring diamondColorC 0 ∧
    colorCoboundaryDown diamondComplex 2
      (filteredDownColoring diamondComplex 2 diamondColoring3 diamondColorC
        diamondEdgeBlock1) = diamondPairColoring diamondColorC 0 := by
  classical
  obtain ⟨hne2, hne3, hne4, hne5⟩ := diamondE1_ne_other
  have hf2 := filteredDownColoring_diamondEdgeBlock1 inducedDownColoring_diamondColoring2_toPrev.1
  have hf3 := filteredDownColoring_diamondEdgeBlock1 inducedDownColoring_diamondColoring3_toPrev.1
  let u₁ : diamondComplex.OrderedPrevCell 2 → (Fin 2 →₀ ℤ) :=
    Set.indicator diamondEdgeBlock1 (fun _ ↦ diamondColorC)
  obtain ⟨hcob1, hcob2⟩ := colorCoboundaryDown_diamond_two_apply u₁
  have hcob : colorCoboundaryDown diamondComplex 2 u₁ =
      diamondPairColoring diamondColorC 0 := funext fun t ↦ by
    rcases diamondCell_two_cases t with rfl | rfl
    · rw [hcob1, diamondPairColoring_diamondT1]
      simp [u₁, mem_diamondEdgeBlock1_iff, toPrev_inj, hne2.symm, hne3.symm]
    · rw [hcob2, diamondPairColoring_diamondT2]
      simp [u₁, mem_diamondEdgeBlock1_iff, toPrev_inj, hne3.symm, hne4.symm, hne5.symm]
  exact ⟨hf2, hf3, hf2 ▸ hcob, hf3 ▸ hcob⟩
/-- `diamondColoring2` is NOT down-balanced under `diamondTwoBlockEdgePartition`. -/
theorem not_isDownBalanced_diamondColoring2_twoBlock :
    ¬ IsDownBalanced diamondComplex 2 diamondTwoBlockEdgePartition diamondColoring2 := by
  classical
  rw [isDownBalanced_iff_mem_colorAntiSynchronySubmodule, diamondTwoBlockEdgePartition_def]; intro h
  have hmem := h diamondEdgeBlock1 (Or.inl rfl) diamondColorC
  rw [colorCoboundaryDown_filtered_diamondEdgeBlock1.2.2.1,
    mem_colorAntiSynchronySubmodule_diamond_iff] at hmem
  have ht := hmem.1 (by simp [diamondColoring2_def])
  rw [diamondPairColoring_diamondT1, diamondPairColoring_diamondT2] at ht
  exact diamondColor_facts.1 ht
/-- `diamondColoring3` is NOT down-balanced under `diamondTwoBlockEdgePartition`. -/
theorem not_isDownBalanced_diamondColoring3_twoBlock :
    ¬ IsDownBalanced diamondComplex 2 diamondTwoBlockEdgePartition diamondColoring3 := by
  classical
  rw [isDownBalanced_iff_mem_colorAntiSynchronySubmodule, diamondTwoBlockEdgePartition_def]; intro h
  have hmem := h diamondEdgeBlock1 (Or.inl rfl) diamondColorC
  rw [colorCoboundaryDown_filtered_diamondEdgeBlock1.2.2.2,
    mem_colorAntiSynchronySubmodule_diamond_iff] at hmem
  have ht := hmem.2.1 (by simp [diamondColoring3_def])
  rw [diamondPairColoring_diamondT1, diamondPairColoring_diamondT2, neg_zero] at ht
  exact diamondColor_facts.1 ht
private theorem isDownBalanced_trivial_of_twoBlock {κ : Type*}
    {c : diamondComplex.RealizationCell 2 → (κ →₀ ℤ)} (hc : IsAntiColoring diamondComplex 2 c)
    (hbal : IsDownBalanced diamondComplex 2 diamondTwoBlockEdgePartition c) :
    IsDownBalanced diamondComplex 2 diamondTrivialEdgePartition c :=
  (antiSynchronySubspace_downCoupling_invariant_iff diamondComplex 2
    isPartition_diamondTrivialEdgePartition hc).mp fun fDown hf ↦
    (antiSynchronySubspace_downCoupling_invariant_iff diamondComplex 2
      isPartition_diamondTwoBlockEdgePartition hc).mpr hbal fDown
      (((isPartitionedOddComponentwiseMap_singleton_univ_iff fDown).mp
        (diamondTrivialEdgePartition_def ▸ hf)).isPartitionedOddComponentwiseMap _)
/-- `diamondColoring5` is NOT down-balanced under `diamondTwoBlockEdgePartition`. -/
theorem not_isDownBalanced_diamondColoring5_twoBlock :
    ¬ IsDownBalanced diamondComplex 2 diamondTwoBlockEdgePartition diamondColoring5 := fun hbal ↦
  not_isDownBalanced_diamondColoring5_trivial
    (isDownBalanced_trivial_of_twoBlock isAntiColoring_diamondColoring5 hbal)
/-- `diamondColoring6` is NOT down-balanced under `diamondTwoBlockEdgePartition`. -/
theorem not_isDownBalanced_diamondColoring6_twoBlock :
    ¬ IsDownBalanced diamondComplex 2 diamondTwoBlockEdgePartition diamondColoring6 := fun hbal ↦
  not_isDownBalanced_diamondColoring6_trivial
    (isDownBalanced_trivial_of_twoBlock isAntiColoring_diamondColoring6 hbal)
/-- Complete classification of invariant anti-synchrony subspaces of `diamondComplex.HilbertChain 2`
under `diamondTwoBlockEdgePartition`: ONLY `⊤` and `⊥` remain invariant. -/
theorem diamond_antiSynchrony_twoBlockPartition_invariant_iff {κ : Type*}
    (c : diamondComplex.RealizationCell 2 → (κ →₀ ℤ)) :
    (∀ fDown, IsPartitionedOddComponentwiseMap diamondTwoBlockEdgePartition fDown →
      Set.MapsTo (downCoupling diamondComplex 2 fDown)
        (antiSynchronySubspace diamondComplex 2 c)
        (antiSynchronySubspace diamondComplex 2 c)) ↔
      (antiSynchronySubspace diamondComplex 2 c = ⊤ ∨
        antiSynchronySubspace diamondComplex 2 c = ⊥) := by
  have hpart := isPartition_diamondTwoBlockEdgePartition
  refine ⟨fun hinv ↦ ?_, fun hcases ↦ ?_⟩
  · rcases antiSynchronySubspace_diamond_two_cases c with h | h | h | h | h | h
    · exact Or.inl h
    · exact False.elim (not_isDownBalanced_diamondColoring2_twoBlock (isDownBalanced_of_invariant_eq
        hpart isAntiColoring_diamondColoring2 (h.trans antiSynchronySubspace_diamondColoring2.symm)
        hinv))
    · exact False.elim (not_isDownBalanced_diamondColoring3_twoBlock (isDownBalanced_of_invariant_eq
        hpart isAntiColoring_diamondColoring3 (h.trans antiSynchronySubspace_diamondColoring3.symm)
        hinv))
    · exact Or.inr h
    · exact False.elim (not_isDownBalanced_diamondColoring5_twoBlock (isDownBalanced_of_invariant_eq
        hpart isAntiColoring_diamondColoring5 (h.trans antiSynchronySubspace_diamondColoring5.symm)
        hinv))
    · exact False.elim (not_isDownBalanced_diamondColoring6_twoBlock (isDownBalanced_of_invariant_eq
        hpart isAntiColoring_diamondColoring6 (h.trans antiSynchronySubspace_diamondColoring6.symm)
        hinv))
  · rcases hcases with h | h
    · rw [h]; exact fun _ _ _ _ ↦ trivial
    · rw [h, ← antiSynchronySubspace_diamondColoring4]
      exact (antiSynchronySubspace_downCoupling_invariant_iff diamondComplex 2 hpart
        isAntiColoring_diamondColoring4).mpr (isDownBalanced_diamondColoring4 _)

end DiamondTwoBlockPartition

/-! ### 4. Node synchrony subspaces and equitable colorings on general 1-skeletons -/

section NodeSynchronyOnOneSkeleton
section PureNodeColorings
variable {ι : Type u} (K : AbstractSimplicialComplex ι)

/-- Pure node anti-coloring `c₀ v = Finsupp.single (κ₀ v) 1` induced by `κ₀`. -/
def pureNodeColoring {α : Type*} (κ₀ : K.RealizationCell 0 → α)
    (v : K.RealizationCell 0) : α →₀ ℤ := Finsupp.single (κ₀ v) 1
/-- Definitional unfolding of `pureNodeColoring`. -/
theorem pureNodeColoring_def {α : Type*} (κ₀ : K.RealizationCell 0 → α) :
    pureNodeColoring K κ₀ = fun v ↦ Finsupp.single (κ₀ v) 1 := by rfl
/-- Evaluation of `pureNodeColoring` at a `0`-cell `v`. -/
@[simp, grind =] theorem pureNodeColoring_apply {α : Type*} (κ₀ : K.RealizationCell 0 → α)
    (v : K.RealizationCell 0) : pureNodeColoring K κ₀ v = Finsupp.single (κ₀ v) 1 := by rfl
/-- Every `pureNodeColoring` is an anti-coloring of `K.RealizationCell 0`. -/
theorem isAntiColoring_pureNodeColoring {α : Type*} (κ₀ : K.RealizationCell 0 → α) :
    IsAntiColoring K 0 (pureNodeColoring K κ₀) :=
  isAntiColoring_iff.mpr fun v ↦ single_one_mem_colorBasis (κ₀ v)
private theorem pureNodeColoring_eq_iff {α : Type*} {κ₀ : K.RealizationCell 0 → α}
    {u v : K.RealizationCell 0} :
    pureNodeColoring K κ₀ u = pureNodeColoring K κ₀ v ↔ κ₀ u = κ₀ v := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne; have hev := DFunLike.congr_fun h (κ₀ u); simp [Finsupp.single_eq_of_ne hne] at hev
private theorem pureNodeColoring_ne_neg {α : Type*} (κ₀ : K.RealizationCell 0 → α)
    (u v : K.RealizationCell 0) :
    pureNodeColoring K κ₀ u ≠ -pureNodeColoring K κ₀ v := by
  classical
  intro h; have hev := DFunLike.congr_fun h (κ₀ u)
  simp only [pureNodeColoring_apply, Finsupp.single_eq_same, Finsupp.coe_neg, Pi.neg_apply,
    Finsupp.single_apply] at hev
  split_ifs at hev; omega
/-- The anti-synchrony subspace of `pureNodeColoring K κ₀` is the classical node synchrony
subspace `{x ∈ ℋ₀(K) | ∀ u v, κ₀ u = κ₀ v → x u = x v}`. -/
theorem mem_antiSynchronySubspace_pureNodeColoring_iff {α : Type*}
    {κ₀ : K.RealizationCell 0 → α} {x : K.HilbertChain 0} :
    x ∈ antiSynchronySubspace K 0 (pureNodeColoring K κ₀) ↔
      ∀ u v : K.RealizationCell 0, κ₀ u = κ₀ v → x u = x v := by
  rw [mem_antiSynchronySubspace_iff]
  refine ⟨fun hx u v huv ↦ hx.1 u v (by simp [huv]),
    fun hx ↦ ⟨fun u v huv ↦ hx u v ((pureNodeColoring_eq_iff K).mp huv),
      fun u v huv ↦ False.elim (pureNodeColoring_ne_neg K κ₀ u v huv)⟩⟩

end PureNodeColorings

section GeneralOneSkeletonHelpers
variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)

/-- Ordered vertex pair decomposition of a `1`-cell `e : K.RealizationCell 1`. -/
theorem realizationCell_one_eq_pair (e : K.RealizationCell 1) :
    e.1.1 = {e.vertexEmbedding 0, e.vertexEmbedding 1} ∧
      e.vertexEmbedding 0 < e.vertexEmbedding 1 := by
  refine ⟨?_, e.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)⟩
  rw [← e.image_vertexEmbedding]; ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  rw [Fin.exists_fin_two]
  exact ⟨fun h ↦ h.elim (Or.inl ·.symm) (Or.inr ·.symm),
    fun h ↦ h.elim (Or.inl ·.symm) (Or.inr ·.symm)⟩
/-- `1`-cell of `K` associated to an adjacency `K.oneSkeleton.Adj i w`. -/
def edgeOfOneSkeletonAdj {i w : ι} (hadj : K.oneSkeleton.Adj i w) : K.RealizationCell 1 := by
  classical
  have h := (K.oneSkeleton_adj (u := i) (v := w)).mp hadj
  exact ⟨⟨{i, w}, h.2⟩, Finset.card_pair h.1⟩
/-- Underlying vertex Finset of `edgeOfOneSkeletonAdj`. -/
@[simp, grind =] theorem edgeOfOneSkeletonAdj_val {i w : ι} (hadj : K.oneSkeleton.Adj i w) :
    (edgeOfOneSkeletonAdj K hadj).1.1 = {i, w} := by unfold edgeOfOneSkeletonAdj; rfl
private theorem vertexEmbedding_edgeOfOneSkeletonAdj_of_lt {i w : ι}
    (hadj : K.oneSkeleton.Adj i w) (hlt : i < w) :
    (edgeOfOneSkeletonAdj K hadj).vertexEmbedding 0 = i ∧
      (edgeOfOneSkeletonAdj K hadj).vertexEmbedding 1 = w := by
  let e := edgeOfOneSkeletonAdj K hadj
  obtain ⟨he, h01⟩ := realizationCell_one_eq_pair K e; rw [edgeOfOneSkeletonAdj_val] at he
  have h0 : e.vertexEmbedding 0 = i ∨ e.vertexEmbedding 0 = w := by
    simpa using Finset.mem_of_subset he.symm.subset (Finset.mem_insert_self _ _)
  have h1 : e.vertexEmbedding 1 = i ∨ e.vertexEmbedding 1 = w := by
    simpa using Finset.mem_of_subset he.symm.subset
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact False.elim (h01.ne (h0.trans h1.symm))
  · exact ⟨h0, h1⟩
  · exact False.elim (hlt.not_gt (h0 ▸ h1 ▸ h01))
  · exact False.elim (h01.ne (h0.trans h1.symm))
private theorem vertexEmbedding_edgeOfOneSkeletonAdj {i w : ι} (hadj : K.oneSkeleton.Adj i w) :
    (i < w ∧ (edgeOfOneSkeletonAdj K hadj).vertexEmbedding 0 = i ∧
      (edgeOfOneSkeletonAdj K hadj).vertexEmbedding 1 = w) ∨
    (w < i ∧ (edgeOfOneSkeletonAdj K hadj).vertexEmbedding 0 = w ∧
      (edgeOfOneSkeletonAdj K hadj).vertexEmbedding 1 = i) := by
  rcases lt_trichotomy i w with hlt | heq | hgt
  · exact Or.inl ⟨hlt, vertexEmbedding_edgeOfOneSkeletonAdj_of_lt K hadj hlt⟩
  · exact False.elim (hadj.ne heq)
  · have hadj' : K.oneSkeleton.Adj w i := hadj.symm
    have heq_cell : edgeOfOneSkeletonAdj K hadj = edgeOfOneSkeletonAdj K hadj' :=
      RealizationCell.ext (by simp [Finset.pair_comm])
    obtain ⟨h0, h1⟩ := vertexEmbedding_edgeOfOneSkeletonAdj_of_lt K hadj' hgt
    exact Or.inr ⟨hgt, (congrArg (·.vertexEmbedding 0) heq_cell).trans h0,
      (congrArg (·.vertexEmbedding 1) heq_cell).trans h1⟩
/-- Bijection between `K.oneSkeleton`-neighbors of `i : ι` and `1`-cells of `K` containing `i`. -/
def oneSkeletonNeighborEquivIncidentEdge (i : ι) :
    {w : ι // K.oneSkeleton.Adj i w} ≃ {e : K.RealizationCell 1 // i ∈ e.1.1} where
  toFun w := ⟨edgeOfOneSkeletonAdj K w.2, by simp⟩
  invFun e :=
    ⟨if i = e.1.vertexEmbedding 0 then e.1.vertexEmbedding 1 else e.1.vertexEmbedding 0, by
      classical
      let c : K.RealizationCell 1 := e.1
      obtain ⟨he, hlt⟩ := realizationCell_one_eq_pair K c
      have hi : i = c.vertexEmbedding 0 ∨ i = c.vertexEmbedding 1 := by
        have hm : i ∈ c.1.1 := e.2; rw [he] at hm; simpa using hm
      change K.oneSkeleton.Adj i
        (if i = c.vertexEmbedding 0 then c.vertexEmbedding 1 else c.vertexEmbedding 0)
      rw [K.oneSkeleton_adj]; rcases hi with hi | hi
      · rw [hi]; simp [hlt.ne, ← he, c.1.2]
      · rw [hi]; simp only [hlt.ne', ↓reduceIte]
        exact ⟨hlt.ne', by rw [Finset.pair_comm, ← he]; exact c.1.2⟩⟩
  left_inv w := Subtype.ext <| by
    rcases vertexEmbedding_edgeOfOneSkeletonAdj K w.2 with ⟨_, h0, h1⟩ | ⟨hgt, h0, _⟩
    · dsimp only; rw [h0, h1]; simp
    · dsimp only; rw [h0, ite_eq_right_iff.mpr fun h ↦ False.elim (hgt.ne' h)]
  right_inv e := Subtype.ext <| RealizationCell.ext <| by
    let c : K.RealizationCell 1 := e.1
    obtain ⟨he, hlt⟩ := realizationCell_one_eq_pair K c
    have hi : i = c.vertexEmbedding 0 ∨ i = c.vertexEmbedding 1 := by
      have hm : i ∈ c.1.1 := e.2; rw [he] at hm; simpa using hm
    dsimp only; rw [edgeOfOneSkeletonAdj_val]
    change {i, if i = c.vertexEmbedding 0 then c.vertexEmbedding 1 else c.vertexEmbedding 0} = c.1.1
    rcases hi with hi | hi <;> [rw [hi]; rw [hi]] <;> simp [hlt.ne', Finset.pair_comm, he]
private theorem incSign_zero_vertex (u : K.RealizationCell 0) (e : K.RealizationCell 1) :
    (u.vertexEmbedding 0 = e.vertexEmbedding 0 → incSign K 0 u e = -1) ∧
    (u.vertexEmbedding 0 = e.vertexEmbedding 1 → incSign K 0 u e = 1) ∧
    (u.vertexEmbedding 0 ∉ e.1.1 → incSign K 0 u e = 0) := by
  obtain ⟨he, hlt⟩ := realizationCell_one_eq_pair K e
  obtain ⟨hf0, hf1⟩ := face_pair_eq e hlt he
  exact ⟨fun h0 ↦ by rw [show u = e.face 1 by rw [hf1, ← h0, ← u.eq_vertex], incSign_face]; decide,
    fun h1 ↦ by rw [show u = e.face 0 by rw [hf0, ← h1, ← u.eq_vertex], incSign_face]; decide,
    fun hnot ↦ incSign_eq_zero_of_not_subset K 0 u e fun hs ↦ hnot (hs (u.vertexEmbedding_mem 0))⟩
/-- Induced upper coloring of `pureNodeColoring K κ₀` on an ordered `1`-cell `e = {i, j}`
(`i < j`). -/
theorem inducedUpColoring_pureNodeColoring {α : Type*} (κ₀ : K.RealizationCell 0 → α)
    (e : K.RealizationCell 1) {i j : ι} (hij : i < j) (he : e.1.1 = {i, j}) :
    inducedUpColoring K 0 (pureNodeColoring K κ₀) e =
      Finsupp.single (κ₀ (RealizationCell.vertex K j)) 1 -
        Finsupp.single (κ₀ (RealizationCell.vertex K i)) 1 := by
  obtain ⟨hf0, hf1⟩ := face_pair_eq e hij he
  rw [inducedUpColoring_eq_sum_face, Fin.sum_univ_two, hf0, hf1]; simp [sub_eq_add_neg]
/-- `inducedUpColoring K 0 (pureNodeColoring K κ₀) e = 0` iff the two endpoints of `e` share the
same node color. -/
theorem inducedUpColoring_pureNodeColoring_eq_zero_iff {α : Type*} (κ₀ : K.RealizationCell 0 → α)
    (e : K.RealizationCell 1) {i j : ι} (hij : i < j) (he : e.1.1 = {i, j}) :
    inducedUpColoring K 0 (pureNodeColoring K κ₀) e = 0 ↔
      κ₀ (RealizationCell.vertex K i) = κ₀ (RealizationCell.vertex K j) := by
  rw [inducedUpColoring_pureNodeColoring K κ₀ e hij he, sub_eq_zero, eq_comm]
  exact pureNodeColoring_eq_iff K
private theorem edgeOfOneSkeletonAdj_cases (u : K.RealizationCell 0)
    {w : ι} (hadj : K.oneSkeleton.Adj (u.vertexEmbedding 0) w) :
    (u.vertexEmbedding 0 < w ∧ incSign K 0 u (edgeOfOneSkeletonAdj K hadj) = -1 ∧
      ∀ {α : Type*} (κ₀ : K.RealizationCell 0 → α),
        inducedUpColoring K 0 (pureNodeColoring K κ₀) (edgeOfOneSkeletonAdj K hadj) =
          Finsupp.single (κ₀ (RealizationCell.vertex K w)) 1 - Finsupp.single (κ₀ u) 1) ∨
    (w < u.vertexEmbedding 0 ∧ incSign K 0 u (edgeOfOneSkeletonAdj K hadj) = 1 ∧
      ∀ {α : Type*} (κ₀ : K.RealizationCell 0 → α),
        inducedUpColoring K 0 (pureNodeColoring K κ₀) (edgeOfOneSkeletonAdj K hadj) =
          Finsupp.single (κ₀ u) 1 - Finsupp.single (κ₀ (RealizationCell.vertex K w)) 1) := by
  let e := edgeOfOneSkeletonAdj K hadj
  rcases vertexEmbedding_edgeOfOneSkeletonAdj K hadj with ⟨hlt, h0, _⟩ | ⟨hgt, _, h1⟩
  · refine Or.inl ⟨hlt, (incSign_zero_vertex K u e).1 h0.symm, fun κ₀ ↦ ?_⟩
    rw [inducedUpColoring_pureNodeColoring K κ₀ e hlt (edgeOfOneSkeletonAdj_val K hadj),
      ← u.eq_vertex]
  · refine Or.inr ⟨hgt, (incSign_zero_vertex K u e).2.1 h1.symm, fun κ₀ ↦ ?_⟩
    rw [inducedUpColoring_pureNodeColoring K κ₀ e hgt
      (by rw [edgeOfOneSkeletonAdj_val, Finset.pair_comm]), ← u.eq_vertex]
/-- A node coloring `κ₀ : K.RealizationCell 0 → α` is balanced (an equitable graph partition) on
`K.oneSkeleton` if any two nodes of the same color have the same number of `K.oneSkeleton`
neighbors of every other color `k'`. -/
def IsBalancedNodeColoring {α : Type*} (κ₀ : K.RealizationCell 0 → α) : Prop :=
  ∀ u v : K.RealizationCell 0, κ₀ u = κ₀ v → ∀ k' : α, k' ≠ κ₀ u →
    Nat.card {w : ι | K.oneSkeleton.Adj (u.vertexEmbedding 0) w ∧
      κ₀ (RealizationCell.vertex K w) = k'} =
    Nat.card {w : ι | K.oneSkeleton.Adj (v.vertexEmbedding 0) w ∧
      κ₀ (RealizationCell.vertex K w) = k'}
/-- Definitional unfolding of `IsBalancedNodeColoring`. -/
theorem isBalancedNodeColoring_def {α : Type*} (κ₀ : K.RealizationCell 0 → α) :
    IsBalancedNodeColoring K κ₀ ↔
      ∀ u v : K.RealizationCell 0, κ₀ u = κ₀ v → ∀ k' : α, k' ≠ κ₀ u →
        Nat.card {w : ι | K.oneSkeleton.Adj (u.vertexEmbedding 0) w ∧
          κ₀ (RealizationCell.vertex K w) = k'} =
        Nat.card {w : ι | K.oneSkeleton.Adj (v.vertexEmbedding 0) w ∧
          κ₀ (RealizationCell.vertex K w) = k'} := Iff.rfl
/-- Characterization of `IsBalancedNodeColoring`. -/
@[simp, grind =] theorem isBalancedNodeColoring_iff {α : Type*} {κ₀ : K.RealizationCell 0 → α} :
    IsBalancedNodeColoring K κ₀ ↔
      ∀ u v : K.RealizationCell 0, κ₀ u = κ₀ v → ∀ k' : α, k' ≠ κ₀ u →
        Nat.card {w : ι | K.oneSkeleton.Adj (u.vertexEmbedding 0) w ∧
          κ₀ (RealizationCell.vertex K w) = k'} =
        Nat.card {w : ι | K.oneSkeleton.Adj (v.vertexEmbedding 0) w ∧
          κ₀ (RealizationCell.vertex K w) = k'} := Iff.rfl

end GeneralOneSkeletonHelpers

section FiniteOneSkeletonDynamics
variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

/-- Every vertex `i : ι` has finitely many `K.oneSkeleton`-neighbors when `K` has finitely many
faces. -/
theorem finite_oneSkeleton_neighbors (i : ι) : Finite {w : ι // K.oneSkeleton.Adj i w} :=
  Finite.of_equiv _ (oneSkeletonNeighborEquivIncidentEdge K i).symm
private theorem finite_oneSkeleton_adj_filter (i : ι) (P : ι → Prop) :
    Finite {w : ι | K.oneSkeleton.Adj i w ∧ P w} := by
  have := finite_oneSkeleton_neighbors K i
  exact Finite.of_injective (fun x : {w : ι | K.oneSkeleton.Adj i w ∧ P w} ↦
    (⟨x.1, x.2.1⟩ : {w : ι // K.oneSkeleton.Adj i w}))
    fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
private theorem finsum_realizationCell_one_eq_sum_neighbors {M : Type*} [AddCommMonoid M]
    (u : K.RealizationCell 0) [Fintype {w : ι // K.oneSkeleton.Adj (u.vertexEmbedding 0) w}]
    (g : K.RealizationCell 1 → M) (hg : ∀ e, u.vertexEmbedding 0 ∉ e.1.1 → g e = 0) :
    (∑ᶠ e : K.RealizationCell 1, g e) =
      ∑ w : {w : ι // K.oneSkeleton.Adj (u.vertexEmbedding 0) w},
        g (edgeOfOneSkeletonAdj K w.2) := by
  classical
  let := Fintype.ofFinite (K.RealizationCell 1)
  have hsub : ∑ e : K.RealizationCell 1, g e =
      ∑ e ∈ Finset.univ.filter (fun e : K.RealizationCell 1 ↦ u.vertexEmbedding 0 ∈ e.1.1),
        g e := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hi : u.vertexEmbedding 0 ∈ e.1.1 <;> [simp [hi]; simp [hi, hg e hi]]
  rw [finsum_eq_sum_of_fintype, hsub, eq_comm]
  refine Finset.sum_bij (fun w _ ↦ edgeOfOneSkeletonAdj K w.2)
    (fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    (fun w₁ _ w₂ _ h ↦ ?_) (fun e he ↦ ?_) (fun _ _ ↦ rfl)
  · have hev := congrArg (oneSkeletonNeighborEquivIncidentEdge K (u.vertexEmbedding 0)).symm
      (Subtype.ext h : (⟨edgeOfOneSkeletonAdj K w₁.2, by simp⟩ :
        {e : K.RealizationCell 1 // u.vertexEmbedding 0 ∈ e.1.1}) =
        ⟨edgeOfOneSkeletonAdj K w₂.2, by simp⟩)
    exact ((oneSkeletonNeighborEquivIncidentEdge K (u.vertexEmbedding 0)).left_inv w₁).symm.trans
      (hev.trans ((oneSkeletonNeighborEquivIncidentEdge K (u.vertexEmbedding 0)).left_inv w₂))
  · have hi : u.vertexEmbedding 0 ∈ e.1.1 := (Finset.mem_filter.mp he).2
    exact ⟨(oneSkeletonNeighborEquivIncidentEdge K (u.vertexEmbedding 0)).symm ⟨e, hi⟩,
      Finset.mem_univ _, congrArg Subtype.val
        ((oneSkeletonNeighborEquivIncidentEdge K (u.vertexEmbedding 0)).right_inv ⟨e, hi⟩)⟩
omit [LinearOrder ι] [Finite (TauCeti.SetLike.Face K)] in
private theorem sum_neighbors_ite_eq_natCard (i : ι)
    [Fintype {w : ι // K.oneSkeleton.Adj i w}] (Q : ι → Prop) [DecidablePred Q] :
    (∑ w : {w : ι // K.oneSkeleton.Adj i w}, if Q w.1 then (1 : ℤ) else 0) =
      (Nat.card {w : ι | K.oneSkeleton.Adj i w ∧ Q w} : ℤ) := by
  have hequiv : {w : {w : ι // K.oneSkeleton.Adj i w} // Q w.1} ≃
      {w : ι | K.oneSkeleton.Adj i w ∧ Q w} :=
    ⟨fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
private theorem adjoint_boundaryUp_zero_apply_pair (x : K.HilbertChain 0)
    (e : K.RealizationCell 1) :
    ContinuousLinearMap.adjoint (boundaryUp K 0) x e =
      x (RealizationCell.vertex K (e.vertexEmbedding 1)) -
        x (RealizationCell.vertex K (e.vertexEmbedding 0)) := by
  obtain ⟨he, hlt⟩ := realizationCell_one_eq_pair K e
  obtain ⟨hf0, hf1⟩ := face_pair_eq e hlt he
  rw [← K.inner_hilbertBasis_left 1 e, ContinuousLinearMap.adjoint_inner_right,
    boundaryUp_hilbertBasis, Fin.sum_univ_two, hf0, hf1]
  simp [inner_add_left, K.inner_hilbertBasis_left, sub_eq_add_neg]
/-- Coordinate ODE formula for `upCoupling K 0` under a uniformly odd map `fUp` with odd `f`:
`(B₁ F₀^↑ B₁^* x)_u = ∑_{w ~ u} f(x_u - x_w)` over `K.oneSkeleton` neighbors `w` of `u`. -/
theorem upCoupling_zero_uniform_odd_apply
    {fUp : K.HilbertChain 1 → K.HilbertChain 1} {f : ℝ → ℝ} (hf : Function.Odd f)
    (hfUp : ∀ y (e : K.RealizationCell 1), fUp y e = f (y e))
    (x : K.HilbertChain 0) (u : K.RealizationCell 0) :
    upCoupling K 0 fUp x u =
      ∑ᶠ w ∈ {w : ι | K.oneSkeleton.Adj (u.vertexEmbedding 0) w},
        f (x u - x (RealizationCell.vertex K w)) := by
  classical
  have := finite_oneSkeleton_neighbors K (u.vertexEmbedding 0)
  let := Fintype.ofFinite {w : ι // K.oneSkeleton.Adj (u.vertexEmbedding 0) w}
  rw [upCoupling_apply, boundaryUp_apply, finsum_realizationCell_one_eq_sum_neighbors K u _
      (fun e hi ↦ by simp [(incSign_zero_vertex K u e).2.2 hi]),
    ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  let e := edgeOfOneSkeletonAdj K w.2; rw [hfUp, adjoint_boundaryUp_zero_apply_pair K x e]
  rcases vertexEmbedding_edgeOfOneSkeletonAdj K w.2 with ⟨_, h0, h1⟩ | ⟨_, h0, h1⟩
  · rw [(incSign_zero_vertex K u e).1 h0.symm, h0, h1, ← u.eq_vertex,
      show x (RealizationCell.vertex K w.1) - x u =
        -(x u - x (RealizationCell.vertex K w.1)) by ring, hf]
    push_cast; ring
  · rw [(incSign_zero_vertex K u e).2.1 h1.symm, h0, h1, ← u.eq_vertex]; simp
private theorem single_sub_single_eq_iff {α : Type*} {k₁ k₂ m₁ m₂ : α} (hk : k₁ ≠ k₂) :
    Finsupp.single m₁ (1 : ℤ) - Finsupp.single m₂ (1 : ℤ) =
      Finsupp.single k₁ (1 : ℤ) - Finsupp.single k₂ (1 : ℤ) ↔ m₁ = k₁ ∧ m₂ = k₂ := by
  classical
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h1 := DFunLike.congr_fun h k₁; have h2 := DFunLike.congr_fun h k₂
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, ↓reduceIte, hk, hk.symm] at h1 h2
  exact ⟨by split_ifs at h1 <;> first | assumption | omega,
    by split_ifs at h2 <;> first | assumption | omega⟩
private theorem finsum_incSign_zero_eq_sum_neighbors (u : K.RealizationCell 0)
    (P : K.RealizationCell 1 → Prop) [DecidablePred P]
    [Fintype {w : ι // K.oneSkeleton.Adj (u.vertexEmbedding 0) w}] :
    (∑ᶠ e ∈ {e : K.RealizationCell 1 | P e}, incSign K 0 u e) =
      ∑ w : {w : ι // K.oneSkeleton.Adj (u.vertexEmbedding 0) w},
        if P (edgeOfOneSkeletonAdj K w.2) then
          incSign K 0 u (edgeOfOneSkeletonAdj K w.2) else 0 := by
  classical
  let := Fintype.ofFinite (K.RealizationCell 1)
  have hmem : (∑ᶠ e ∈ {e : K.RealizationCell 1 | P e}, incSign K 0 u e) =
      ∑ᶠ e : K.RealizationCell 1, if P e then incSign K 0 u e else 0 := by
    rw [finsum_mem_eq_toFinset_sum, finsum_eq_sum_of_fintype, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext e; simp
  rw [hmem]; exact finsum_realizationCell_one_eq_sum_neighbors K u _ fun e hi ↦ by
    simp [(incSign_zero_vertex K u e).2.2 hi]
private theorem upBalanceCoeff_pureNodeColoring_eq_zero_of_unmatched {α : Type*}
    (κ₀ : K.RealizationCell 0 → α) (u : K.RealizationCell 0) (a : α →₀ ℤ) (ha0 : a ≠ 0)
    (hpos : ∀ k' : α, k' ≠ κ₀ u → a ≠ Finsupp.single (κ₀ u) 1 - Finsupp.single k' 1)
    (hneg : ∀ k' : α, k' ≠ κ₀ u → a ≠ -(Finsupp.single (κ₀ u) 1 - Finsupp.single k' 1)) :
    upBalanceCoeff K 0 (pureNodeColoring K κ₀) Set.univ a u = 0 := by
  classical
  have := finite_oneSkeleton_neighbors K (u.vertexEmbedding 0)
  let := Fintype.ofFinite {w : ι // K.oneSkeleton.Adj (u.vertexEmbedding 0) w}
  have hvanish : ∀ b : α →₀ ℤ, b ≠ 0 →
      (∀ k' : α, k' ≠ κ₀ u → b ≠ Finsupp.single (κ₀ u) 1 - Finsupp.single k' 1) →
      (∀ k' : α, k' ≠ κ₀ u → b ≠ -(Finsupp.single (κ₀ u) 1 - Finsupp.single k' 1)) →
      (∑ᶠ e ∈ {e : K.RealizationCell 1 |
        inducedUpColoring K 0 (pureNodeColoring K κ₀) e = b}, incSign K 0 u e) = 0 := by
    intro b hb0 hb1 hb2; rw [finsum_incSign_zero_eq_sum_neighbors]
    refine Finset.sum_eq_zero fun w _ ↦ ite_eq_right_iff.mpr fun hb ↦ False.elim ?_
    rcases edgeOfOneSkeletonAdj_cases K u w.2 with ⟨_, _, hind⟩ | ⟨_, _, hind⟩ <;>
      by_cases hkw : κ₀ (RealizationCell.vertex K w.1) = κ₀ u
    · rw [hind κ₀, hkw, sub_self] at hb; exact hb0 hb.symm
    · exact hb2 _ hkw (hb.symm.trans ((hind κ₀).trans (neg_sub _ _).symm))
    · rw [hind κ₀, hkw, sub_self] at hb; exact hb0 hb.symm
    · exact hb1 _ hkw (hb.symm.trans (hind κ₀))
  rw [upBalanceCoeff_def]; simp only [Set.mem_univ, true_and]
  rw [hvanish a ha0 hpos hneg, hvanish (-a) (neg_ne_zero.mpr ha0)
    (fun k' hk' h ↦ hneg k' hk' (neg_eq_iff_eq_neg.mp h))
    (fun k' hk' h ↦ hpos k' hk' (neg_inj.mp h)), sub_self]
/-- Positive-orientation neighbor count identity for `pureNodeColoring` (`w < u` of color `k'`). -/
theorem sum_incSign_pureNodeColoring_pos {α : Type*} (κ₀ : K.RealizationCell 0 → α)
    (u : K.RealizationCell 0) {k' : α} (hk' : k' ≠ κ₀ u) :
    (∑ᶠ e ∈ {e : K.RealizationCell 1 |
        inducedUpColoring K 0 (pureNodeColoring K κ₀) e =
          Finsupp.single (κ₀ u) 1 - Finsupp.single k' 1}, incSign K 0 u e) =
      (Nat.card {w : ι | K.oneSkeleton.Adj (u.vertexEmbedding 0) w ∧
        w < u.vertexEmbedding 0 ∧ κ₀ (RealizationCell.vertex K w) = k'} : ℤ) := by
  classical
  let a := Finsupp.single (κ₀ u) (1 : ℤ) - Finsupp.single k' (1 : ℤ)
  have := finite_oneSkeleton_neighbors K (u.vertexEmbedding 0)
  let := Fintype.ofFinite {w : ι // K.oneSkeleton.Adj (u.vertexEmbedding 0) w}
  rw [finsum_incSign_zero_eq_sum_neighbors K u
    (fun e ↦ inducedUpColoring K 0 (pureNodeColoring K κ₀) e = a),
    ← sum_neighbors_ite_eq_natCard K (u.vertexEmbedding 0)
      (fun w ↦ w < u.vertexEmbedding 0 ∧ κ₀ (RealizationCell.vertex K w) = k')]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rcases edgeOfOneSkeletonAdj_cases K u w.2 with ⟨hlt, _, hind⟩ | ⟨hgt, hinc, hind⟩
  · have hne : inducedUpColoring K 0 (pureNodeColoring K κ₀) (edgeOfOneSkeletonAdj K w.2) ≠ a :=
      fun heq ↦ hk' ((single_sub_single_eq_iff hk'.symm).mp ((hind κ₀).symm.trans heq)).2.symm
    simp [hne, not_lt.mpr hlt.le]
  · have ha_iff : inducedUpColoring K 0 (pureNodeColoring K κ₀) (edgeOfOneSkeletonAdj K w.2) = a ↔
        κ₀ (RealizationCell.vertex K w.1) = k' := by
      rw [hind κ₀]; dsimp only [a]; rw [single_sub_single_eq_iff hk'.symm]
      exact ⟨And.right, fun h ↦ ⟨rfl, h⟩⟩
    by_cases hkw : κ₀ (RealizationCell.vertex K w.1) = k' <;>
      [simp [hgt, hkw, ha_iff.mpr hkw, hinc]; simp [hgt, hkw, mt ha_iff.mp hkw]]
/-- Negative-orientation neighbor count identity for `pureNodeColoring` (`w > u` of color `k'`). -/
theorem sum_incSign_pureNodeColoring_neg {α : Type*} (κ₀ : K.RealizationCell 0 → α)
    (u : K.RealizationCell 0) {k' : α} (hk' : k' ≠ κ₀ u) :
    (∑ᶠ e ∈ {e : K.RealizationCell 1 |
        inducedUpColoring K 0 (pureNodeColoring K κ₀) e =
          -(Finsupp.single (κ₀ u) 1 - Finsupp.single k' 1)}, incSign K 0 u e) =
      -(Nat.card {w : ι | K.oneSkeleton.Adj (u.vertexEmbedding 0) w ∧
        u.vertexEmbedding 0 < w ∧ κ₀ (RealizationCell.vertex K w) = k'} : ℤ) := by
  classical
  let b := Finsupp.single k' (1 : ℤ) - Finsupp.single (κ₀ u) (1 : ℤ)
  rw [show -(Finsupp.single (κ₀ u) (1 : ℤ) - Finsupp.single k' 1) = b from neg_sub _ _]
  have := finite_oneSkeleton_neighbors K (u.vertexEmbedding 0)
  let := Fintype.ofFinite {w : ι // K.oneSkeleton.Adj (u.vertexEmbedding 0) w}
  rw [finsum_incSign_zero_eq_sum_neighbors K u
    (fun e ↦ inducedUpColoring K 0 (pureNodeColoring K κ₀) e = b),
    ← sum_neighbors_ite_eq_natCard K (u.vertexEmbedding 0)
      (fun w ↦ u.vertexEmbedding 0 < w ∧ κ₀ (RealizationCell.vertex K w) = k'),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rcases edgeOfOneSkeletonAdj_cases K u w.2 with ⟨hlt, hinc, hind⟩ | ⟨hgt, _, hind⟩
  · have hb_iff : inducedUpColoring K 0 (pureNodeColoring K κ₀) (edgeOfOneSkeletonAdj K w.2) = b ↔
        κ₀ (RealizationCell.vertex K w.1) = k' := by
      rw [hind κ₀]; dsimp only [b]; rw [single_sub_single_eq_iff hk']
      exact ⟨And.left, fun h ↦ ⟨h, rfl⟩⟩
    by_cases hkw : κ₀ (RealizationCell.vertex K w.1) = k' <;>
      [simp [hlt, hkw, hb_iff.mpr hkw, hinc]; simp [hlt, hkw, mt hb_iff.mp hkw]]
  · have hne : inducedUpColoring K 0 (pureNodeColoring K κ₀) (edgeOfOneSkeletonAdj K w.2) ≠ b :=
      fun heq ↦ hk' ((single_sub_single_eq_iff hk').mp ((hind κ₀).symm.trans heq)).1.symm
    simp [hne, not_lt.mpr hgt.le]
/-- Exact `K.oneSkeleton` neighbor-count formula for `upBalanceCoeff`: for `k = κ₀ u` and `k' ≠ k`,
`upBalanceCoeff K 0 (pureNodeColoring K κ₀) Set.univ (k - k') u` counts `K.oneSkeleton`-neighbors
of `u` having color `k'`. -/
theorem upBalanceCoeff_pureNodeColoring_eq_neighbor_card {α : Type*}
    (κ₀ : K.RealizationCell 0 → α) (u : K.RealizationCell 0) {k' : α} (hk' : k' ≠ κ₀ u) :
    upBalanceCoeff K 0 (pureNodeColoring K κ₀) Set.univ
        (Finsupp.single (κ₀ u) 1 - Finsupp.single k' 1) u =
      (Nat.card {w : ι | K.oneSkeleton.Adj (u.vertexEmbedding 0) w ∧
        κ₀ (RealizationCell.vertex K w) = k'} : ℤ) := by
  classical
  let i := u.vertexEmbedding 0
  have : Finite {w : ι | K.oneSkeleton.Adj i w ∧ w < i ∧ κ₀ (RealizationCell.vertex K w) = k'} :=
    finite_oneSkeleton_adj_filter K i _
  have : Finite {w : ι | K.oneSkeleton.Adj i w ∧ i < w ∧ κ₀ (RealizationCell.vertex K w) = k'} :=
    finite_oneSkeleton_adj_filter K i _
  rw [upBalanceCoeff_def]; simp only [Set.mem_univ, true_and]
  rw [sum_incSign_pureNodeColoring_pos K κ₀ u hk', sum_incSign_pureNodeColoring_neg K κ₀ u hk',
    sub_neg_eq_add, ← Nat.cast_add, Nat.cast_inj, ← Nat.card_sum]
  exact Nat.card_congr
    { toFun := Sum.elim (fun x ↦ ⟨x.1, x.2.1, x.2.2.2⟩) (fun x ↦ ⟨x.1, x.2.1, x.2.2.2⟩)
      invFun := fun y ↦
        if hlt : y.1 < i then Sum.inl ⟨y.1, y.2.1, hlt, y.2.2⟩
        else Sum.inr ⟨y.1, y.2.1, lt_of_le_of_ne (not_lt.mp hlt) y.2.1.ne, y.2.2⟩
      left_inv := by
        rintro (x | x) <;> dsimp only <;> split_ifs with hlt <;>
          first | rfl | exact False.elim (hlt x.2.2.1) |
            exact False.elim ((not_lt.mpr x.2.2.1.le) hlt)
      right_inv := fun _ ↦ by dsimp only; split_ifs <;> rfl }
/-- `pureNodeColoring K κ₀` is up-balanced with respect to `{Set.univ}` iff `κ₀` is a balanced
graph coloring (`IsBalancedNodeColoring`) on `K.oneSkeleton`. -/
theorem isUpBalanced_pureNodeColoring_iff_isBalancedNodeColoring {α : Type*}
    (κ₀ : K.RealizationCell 0 → α) :
    IsUpBalanced K 0 ({Set.univ} : Set (Set (K.RealizationCell 1))) (pureNodeColoring K κ₀) ↔
      IsBalancedNodeColoring K κ₀ := by
  classical
  rw [isUpBalanced_iff, isBalancedNodeColoring_iff]
  refine ⟨fun ⟨heq, _⟩ u v huv k' hk' ↦ ?_,
    fun hbal ↦ ⟨fun u v huv P hP a ↦ ?_,
      fun u v huv _ _ _ ↦ False.elim (pureNodeColoring_ne_neg K κ₀ u v huv)⟩⟩
  · have hcoeff := heq u v (by simp [huv]) Set.univ (Set.mem_singleton _)
      (Finsupp.single (κ₀ u) 1 - Finsupp.single k' 1)
    rw [upBalanceCoeff_pureNodeColoring_eq_neighbor_card K κ₀ u hk', huv,
      upBalanceCoeff_pureNodeColoring_eq_neighbor_card K κ₀ v (huv ▸ hk')] at hcoeff
    exact Nat.cast_inj.mp hcoeff
  · rw [Set.mem_singleton_iff.mp hP]
    have hκ : κ₀ u = κ₀ v := (pureNodeColoring_eq_iff K).mp huv
    by_cases ha0 : a = 0
    · subst ha0; simp
    · by_cases hpos : ∃ k' : α, k' ≠ κ₀ u ∧ a = Finsupp.single (κ₀ u) 1 - Finsupp.single k' 1
      · rcases hpos with ⟨k', hk', rfl⟩
        rw [upBalanceCoeff_pureNodeColoring_eq_neighbor_card K κ₀ u hk', hκ,
          upBalanceCoeff_pureNodeColoring_eq_neighbor_card K κ₀ v (hκ ▸ hk'), hbal u v hκ k' hk']
      · by_cases hneg : ∃ k' : α, k' ≠ κ₀ u ∧ a = -(Finsupp.single (κ₀ u) 1 - Finsupp.single k' 1)
        · rcases hneg with ⟨k', hk', rfl⟩
          rw [upBalanceCoeff_neg, upBalanceCoeff_neg,
            upBalanceCoeff_pureNodeColoring_eq_neighbor_card K κ₀ u hk', hκ,
            upBalanceCoeff_pureNodeColoring_eq_neighbor_card K κ₀ v (hκ ▸ hk'), hbal u v hκ k' hk']
        · push Not at hpos hneg
          rw [upBalanceCoeff_pureNodeColoring_eq_zero_of_unmatched K κ₀ u a ha0 hpos hneg,
            upBalanceCoeff_pureNodeColoring_eq_zero_of_unmatched K κ₀ v a ha0
              (fun k' hk' ↦ by rw [← hκ]; exact hpos k' (hκ.symm ▸ hk'))
              (fun k' hk' ↦ by rw [← hκ]; exact hneg k' (hκ.symm ▸ hk'))]
/-- **Node synchrony characterization on general 1-skeletons**: for any finite simplicial complex
`K` and node coloring `κ₀ : K.RealizationCell 0 → α`, the synchrony subspace of
`pureNodeColoring K κ₀` is invariant under `upCoupling K 0 fUp` for all
`fUp ∈ IsPartitionedOddComponentwiseMap {Set.univ}` iff `κ₀` satisfies `IsBalancedNodeColoring`. -/
theorem nodeSynchrony_upCoupling_invariant_iff_isBalancedNodeColoring {α : Type*}
    (κ₀ : K.RealizationCell 0 → α) :
    (∀ fUp, IsPartitionedOddComponentwiseMap ({Set.univ} : Set (Set (K.RealizationCell 1))) fUp →
      Set.MapsTo (upCoupling K 0 fUp)
        (antiSynchronySubspace K 0 (pureNodeColoring K κ₀))
        (antiSynchronySubspace K 0 (pureNodeColoring K κ₀))) ↔
      IsBalancedNodeColoring K κ₀ := by
  rcases isEmpty_or_nonempty (K.RealizationCell 1) with hEmpty | hNonempty
  · have hno_adj : ∀ i w : ι, ¬ K.oneSkeleton.Adj i w := fun i w hadj ↦
      hEmpty.false (edgeOfOneSkeletonAdj K hadj)
    refine ⟨fun _ _ _ _ _ _ ↦ by simp only [hno_adj, false_and, Set.ofPred_false],
      fun _ fUp _ _ _ ↦ by rw [upCoupling_eq_zero_of_isEmpty K 0 fUp]; exact Submodule.zero_mem _⟩
  · exact (antiSynchronySubspace_upCoupling_invariant_iff K 0 isPartition_singleton_univ
      (isAntiColoring_pureNodeColoring K κ₀)).trans
      (isUpBalanced_pureNodeColoring_iff_isBalancedNodeColoring K κ₀)

end FiniteOneSkeletonDynamics
end NodeSynchronyOnOneSkeleton
end Papers.arxiv_2204_08350
