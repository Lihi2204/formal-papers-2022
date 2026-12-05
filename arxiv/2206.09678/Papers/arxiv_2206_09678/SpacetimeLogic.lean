module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Hefford, Aleks Kissinger, "On the
   Pre- and Promonoidal Structure of Spacetime", arXiv:2206.09678v1,
   https://arxiv.org/abs/2206.09678, DOI: https://doi.org/10.4204/EPTCS.380.17. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.OrderClosed
public import Papers.arxiv_2206_09678.PromonoidalSlice
public import Papers.arxiv_2206_09678.UnionStructure

/-!
# Logical Interpretation of Spacetime Operations in `Slice`

This module formalizes Section 6 (`sec:logic`) of Hefford and Kissinger, *On the Pre- and
Promonoidal Structure of Spacetime* (`arXiv:2206.09678v1`), interpreting the conjunction
(`conjPresheaf`) and disjunction (`disjPresheaf`) operations on constant-time predicate slices in
1+1-dimensional Minkowski space (`TauCeti.Manifold.minkowskiTimeOrientation2`, where coordinates
`(x, t) : ℝ × ℝ` have spatial coordinate `x` and temporal coordinate `t`):

* Constant-time predicate slices `minkowskiTimeSlice t P hP` representing a closed spatial
  predicate `P ⊆ ℝ` at fixed time `t ∈ ℝ`, and their equal-time joint spacelikeness.
* Equal-time conjunction and disjunction: when `t₁ = t₂ = t`, `conjPresheaf` is represented by
  `minkowskiTimeSlice t (P ∩ Q)` and `disjPresheaf` is represented by
  `minkowskiTimeSlice t (P ∪ Q)`, specialized to half-line predicates `[x₁, ∞)` and `(-∞, x₂]`.
* Different-time conjunction and disjunction relative to a probe slice `Z`: for `t₁ < t₂` and
  `x₁ ≤ x₂`, the half-line slices are not jointly spacelike and neither `conjPresheaf` nor
  `disjPresheaf` is representable; explicit curve-level characterizations describe elements of
  `(conjPresheaf X Y)(Z)` and `(disjPresheaf X Y)(Z)`, witnessed by concrete nonempty elements
  separating conjunction from disjunction.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09678

open CategoryTheory Opposite Set TauCeti.Manifold

/-! ### 1. Constant-Time Predicate Slices in 2D Minkowski Space -/

/-- A constant-time predicate slice `P × {t}` in 1+1D Minkowski space `(x, t) ∈ ℝ × ℝ`,
representing the logical predicate that a particle's position lies in the closed set `P` at time
`t`. -/
def minkowskiTimeSlice (t : ℝ) (P : Set ℝ) (hP : IsClosed P) :
    SliceObj minkowskiTimeOrientation2 :=
  ⟨P ×ˢ {t}, isSlice_minkowski_timeSlice t hP⟩

/-- The underlying spacetime region of a constant-time predicate slice is `P × {t}`. -/
@[simp]
theorem minkowskiTimeSlice_carrier (t : ℝ) (P : Set ℝ) (hP : IsClosed P) :
    (minkowskiTimeSlice t P hP).carrier = P ×ˢ {t} := by rfl

/-- Membership in a constant-time predicate slice `P × {t}` holds iff the spatial coordinate lies
in `P` and the temporal coordinate equals `t`. -/
theorem mem_minkowskiTimeSlice_carrier_iff (t : ℝ) {P : Set ℝ} (hP : IsClosed P) (x t' : ℝ) :
    (x, t') ∈ (minkowskiTimeSlice t P hP).carrier ↔ x ∈ P ∧ t' = t := by
  simp only [minkowskiTimeSlice_carrier, mem_prod, mem_singleton_iff]

/-- Any two constant-time predicate slices at the same time `t` are jointly spacelike. -/
theorem isJointlySpacelike_minkowskiTimeSlice_same_time (t : ℝ) {P Q : Set ℝ}
    (hP : IsClosed P) (hQ : IsClosed Q) :
    IsJointlySpacelike minkowskiTimeOrientation2
      (minkowskiTimeSlice t P hP).carrier (minkowskiTimeSlice t Q hQ).carrier := by
  rw [isJointlySpacelike_def, minkowskiTimeSlice_carrier, minkowskiTimeSlice_carrier, ← union_prod]
  exact (isSlice_minkowski_timeSlice t (hP.union hQ)).isSpacelike

/-! ### 2. Equal-Time Conjunction and Disjunction -/

/-- The slice intersection of two equal-time predicate slices is the predicate slice of `P ∩ Q`. -/
theorem minkowskiTimeSlice_inter_eq (t : ℝ) {P Q : Set ℝ} (hP : IsClosed P) (hQ : IsClosed Q) :
    SliceObj.inter (minkowskiTimeSlice t P hP) (minkowskiTimeSlice t Q hQ) =
      minkowskiTimeSlice t (P ∩ Q) (hP.inter hQ) := by
  apply SliceObj.ext
  simp only [SliceObj.inter_carrier, minkowskiTimeSlice_carrier, prod_inter_prod, inter_self]

/-- The slice union of two equal-time predicate slices is the predicate slice of `P ∪ Q`. -/
theorem minkowskiTimeSlice_union_eq (t : ℝ) {P Q : Set ℝ} (hP : IsClosed P) (hQ : IsClosed Q) :
    SliceObj.union (minkowskiTimeSlice t P hP) (minkowskiTimeSlice t Q hQ)
        (isJointlySpacelike_minkowskiTimeSlice_same_time t hP hQ) =
      minkowskiTimeSlice t (P ∪ Q) (hP.union hQ) := by
  apply SliceObj.ext
  simp only [SliceObj.union_carrier, minkowskiTimeSlice_carrier, union_prod]

/-- At equal times, the conjunction presheaf of `P × {t}` and `Q × {t}` is naturally isomorphic to
the representable presheaf of `(P ∩ Q) × {t}`. -/
def conjPresheaf_minkowskiTimeSlice_same_time_iso (t : ℝ) {P Q : Set ℝ}
    (hP : IsClosed P) (hQ : IsClosed Q) :
    conjPresheaf (minkowskiTimeSlice t P hP) (minkowskiTimeSlice t Q hQ) ≅
      yoneda.obj (minkowskiTimeSlice t (P ∩ Q) (hP.inter hQ)) :=
  conjPresheafIsoYonedaInter (minkowskiTimeSlice t P hP) (minkowskiTimeSlice t Q hQ)
      (isJointlySpacelike_minkowskiTimeSlice_same_time t hP hQ) ≪≫
    yoneda.mapIso (eqToIso (minkowskiTimeSlice_inter_eq t hP hQ))

/-- At equal times, the disjunction presheaf of `P × {t}` and `Q × {t}` is naturally isomorphic to
the representable presheaf of `(P ∪ Q) × {t}`. -/
def disjPresheaf_minkowskiTimeSlice_same_time_iso (t : ℝ) {P Q : Set ℝ}
    (hP : IsClosed P) (hQ : IsClosed Q) :
    disjPresheaf (minkowskiTimeSlice t P hP) (minkowskiTimeSlice t Q hQ) ≅
      yoneda.obj (minkowskiTimeSlice t (P ∪ Q) (hP.union hQ)) :=
  disjPresheafIsoYonedaUnion (minkowskiTimeSlice t P hP) (minkowskiTimeSlice t Q hQ)
      (isJointlySpacelike_minkowskiTimeSlice_same_time t hP hQ) ≪≫
    yoneda.mapIso (eqToIso (minkowskiTimeSlice_union_eq t hP hQ))

/-- At equal times, the intersection of the half-line slices `{x ≥ x₁} × {t}` and
`{x ≤ x₂} × {t}` is the closed interval slice `[x₁, x₂] × {t}`. -/
theorem minkowskiTimeSlice_Ici_inter_Iic (t x₁ x₂ : ℝ) :
    SliceObj.inter (minkowskiTimeSlice t (Ici x₁) isClosed_Ici)
        (minkowskiTimeSlice t (Iic x₂) isClosed_Iic) =
      minkowskiTimeSlice t (Icc x₁ x₂) isClosed_Icc := by
  rw [minkowskiTimeSlice_inter_eq]
  apply SliceObj.ext
  simp only [minkowskiTimeSlice_carrier, Ici_inter_Iic]

/-- At equal times, the conjunction presheaf of `{x ≥ x₁} × {t}` and `{x ≤ x₂} × {t}` is
represented by `[x₁, x₂] × {t}` ("position `≥ x₁` AND position `≤ x₂` at time `t`"). -/
def conjPresheaf_minkowskiTimeSlice_Ici_Iic_iso (t x₁ x₂ : ℝ) :
    conjPresheaf (minkowskiTimeSlice t (Ici x₁) isClosed_Ici)
        (minkowskiTimeSlice t (Iic x₂) isClosed_Iic) ≅
      yoneda.obj (minkowskiTimeSlice t (Icc x₁ x₂) isClosed_Icc) :=
  conjPresheafIsoYonedaInter _ _
      (isJointlySpacelike_minkowskiTimeSlice_same_time t isClosed_Ici isClosed_Iic) ≪≫
    yoneda.mapIso (eqToIso (minkowskiTimeSlice_Ici_inter_Iic t x₁ x₂))

/-- When `x₁ ≤ x₂`, the union of the equal-time half-line slices `{x ≥ x₁} × {t}` and
`{x ≤ x₂} × {t}` is the full constant-time slice `ℝ × {t}`. -/
theorem minkowskiTimeSlice_Ici_union_Iic (t : ℝ) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) :
    SliceObj.union (minkowskiTimeSlice t (Ici x₁) isClosed_Ici)
        (minkowskiTimeSlice t (Iic x₂) isClosed_Iic)
        (isJointlySpacelike_minkowskiTimeSlice_same_time t isClosed_Ici isClosed_Iic) =
      minkowskiTimeSlice t univ isClosed_univ := by
  rw [minkowskiTimeSlice_union_eq]
  apply SliceObj.ext
  have huniv : Ici x₁ ∪ Iic x₂ = univ := by
    ext x
    simp only [mem_union, mem_Ici, mem_Iic, mem_univ, iff_true]
    rcases le_total x₁ x with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (h1.trans hx)
  simp only [minkowskiTimeSlice_carrier, huniv]

/-- When `x₁ ≤ x₂`, the equal-time disjunction presheaf of `{x ≥ x₁} × {t}` and `{x ≤ x₂} × {t}`
is represented by the full constant-time slice `ℝ × {t}`. -/
def disjPresheaf_minkowskiTimeSlice_Ici_Iic_iso (t : ℝ) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) :
    disjPresheaf (minkowskiTimeSlice t (Ici x₁) isClosed_Ici)
        (minkowskiTimeSlice t (Iic x₂) isClosed_Iic) ≅
      yoneda.obj (minkowskiTimeSlice t univ isClosed_univ) :=
  disjPresheafIsoYonedaUnion _ _
      (isJointlySpacelike_minkowskiTimeSlice_same_time t isClosed_Ici isClosed_Iic) ≪≫
    yoneda.mapIso (eqToIso (minkowskiTimeSlice_Ici_union_Iic t hx))

/-! ### 3. Different-Time Operations Relative to a Probe Slice `Z` -/

/-- Two constant-time predicate slices at distinct times `t₁ < t₂` whose spatial predicates share
a common point `x₀ ∈ P ∩ Q` are not jointly spacelike, witnessed by the vertical timelike path at
`x₀` from `t₁` to `t₂`. -/
theorem not_isJointlySpacelike_minkowskiTimeSlice_of_lt {t₁ t₂ x₀ : ℝ} (ht : t₁ < t₂)
    {P Q : Set ℝ} (hP : IsClosed P) (hQ : IsClosed Q) (hxP : x₀ ∈ P) (hxQ : x₀ ∈ Q) :
    ¬ IsJointlySpacelike minkowskiTimeOrientation2
        (minkowskiTimeSlice t₁ P hP).carrier (minkowskiTimeSlice t₂ Q hQ).carrier := by
  intro hjoint
  have h1 : (x₀, t₁) ∈ (minkowskiTimeSlice t₁ P hP).carrier := ⟨hxP, rfl⟩
  have h2 : (x₀, t₂) ∈ (minkowskiTimeSlice t₂ Q hQ).carrier := ⟨hxQ, rfl⟩
  have hne : (x₀, t₁) ≠ (x₀, t₂) := fun heq ↦ ht.ne (congrArg Prod.snd heq)
  have hprec : CausalPrecedes minkowskiTimeOrientation2 (x₀, t₁) (x₀, t₂) :=
    (causalPrecedes_def minkowskiTimeOrientation2 _ _).mpr <|
      Or.inr ⟨minkowskiVerticalPath x₀ t₁ t₂ ht, t₁, t₂,
        (minkowskiVerticalPath_domain x₀ t₁ t₂ ht).symm ▸ left_mem_Icc.mpr ht.le,
        (minkowskiVerticalPath_domain x₀ t₁ t₂ ht).symm ▸ right_mem_Icc.mpr ht.le,
        ht.le, minkowskiVerticalPath_toFun x₀ t₁ t₂ ht t₁,
        minkowskiVerticalPath_toFun x₀ t₁ t₂ ht t₂⟩
  exact (isSpacelike_def _ _).mp ((isJointlySpacelike_def _ _ _).mp hjoint)
    (x₀, t₁) (Or.inl h1) (x₀, t₂) (Or.inr h2) hne hprec

/-- For `t₁ < t₂` and `x₁ ≤ x₂`, the half-line slices `{x ≥ x₁} × {t₁}` and `{x ≤ x₂} × {t₂}` are
not jointly spacelike (witnessed by the vertical path at `x₁` from `t₁` to `t₂`). -/
theorem not_isJointlySpacelike_minkowskiTimeSlice_Ici_Iic {t₁ t₂ x₁ x₂ : ℝ}
    (ht : t₁ < t₂) (hx : x₁ ≤ x₂) :
    ¬ IsJointlySpacelike minkowskiTimeOrientation2
        (minkowskiTimeSlice t₁ (Ici x₁) isClosed_Ici).carrier
        (minkowskiTimeSlice t₂ (Iic x₂) isClosed_Iic).carrier :=
  not_isJointlySpacelike_minkowskiTimeSlice_of_lt ht isClosed_Ici isClosed_Iic le_rfl hx

/-- For `t₁ < t₂` and `x₁ ≤ x₂`, the conjunction presheaf of `{x ≥ x₁} × {t₁}` and
`{x ≤ x₂} × {t₂}` is not representable. -/
theorem not_conjPresheaf_isRepresentable_minkowskiTimeSlice_Ici_Iic {t₁ t₂ x₁ x₂ : ℝ}
    (ht : t₁ < t₂) (hx : x₁ ≤ x₂) :
    ¬ (conjPresheaf (minkowskiTimeSlice t₁ (Ici x₁) isClosed_Ici)
        (minkowskiTimeSlice t₂ (Iic x₂) isClosed_Iic)).IsRepresentable :=
  not_conjPresheaf_isRepresentable_of_not_isJointlySpacelike _ _
    (not_isJointlySpacelike_minkowskiTimeSlice_Ici_Iic ht hx)

/-- For `t₁ < t₂` and `x₁ ≤ x₂`, the disjunction presheaf of `{x ≥ x₁} × {t₁}` and
`{x ≤ x₂} × {t₂}` is not representable. -/
theorem not_disjPresheaf_isRepresentable_minkowskiTimeSlice_Ici_Iic {t₁ t₂ x₁ x₂ : ℝ}
    (ht : t₁ < t₂) (hx : x₁ ≤ x₂) :
    ¬ (disjPresheaf (minkowskiTimeSlice t₁ (Ici x₁) isClosed_Ici)
        (minkowskiTimeSlice t₂ (Iic x₂) isClosed_Iic)).IsRepresentable :=
  not_disjPresheaf_isRepresentable_of_not_isJointlySpacelike _ _
    (not_isJointlySpacelike_minkowskiTimeSlice_Ici_Iic ht hx)

/-- A causal curve represented by `μ` in 2D Minkowski space passes through a probe slice `Z` and
then through a constant-time predicate slice `P × {t}` if and only if there is a parameter `q` at
which `μ` reaches time `t` with spatial coordinate in `P`, preceded by some parameter `p ≤ q` at
which `μ` passes through `Z`. -/
theorem mem_curvesThroughThen_minkowskiTimeSlice_iff
    (Z : SliceObj minkowskiTimeOrientation2) (t : ℝ) {P : Set ℝ} (hP : IsClosed P)
    (μ : CausalPath minkowskiTimeOrientation2) :
    CausalCurve.mk μ ∈ curvesThroughThen minkowskiTimeOrientation2 Z.carrier
        (minkowskiTimeSlice t P hP).carrier ↔
      ∃ q ∈ μ.domain, (μ.toFun q).2 = t ∧ (μ.toFun q).1 ∈ P ∧
        ∃ p ∈ μ.domain, p ≤ q ∧ μ.toFun p ∈ Z.carrier := by
  rw [mem_curvesThroughThen_mk, pathPassesThroughThen_def]
  constructor
  · rintro ⟨⟨q, hq, hqmem⟩, hall⟩
    have hqP : (μ.toFun q).1 ∈ P ∧ (μ.toFun q).2 = t := by
      simpa only [minkowskiTimeSlice_carrier, mem_prod, mem_singleton_iff] using hqmem
    obtain ⟨p, hp, hpq, hpZ⟩ := hall q hq hqmem
    exact ⟨q, hq, hqP.2, hqP.1, p, hp, hpq, hpZ⟩
  · rintro ⟨q, hq, hqt, hqP, p, hp, hpq, hpZ⟩
    have hqmem : μ.toFun q ∈ (minkowskiTimeSlice t P hP).carrier := by
      rw [minkowskiTimeSlice_carrier, mem_prod, mem_singleton_iff]
      exact ⟨hqP, hqt⟩
    refine ⟨⟨q, hq, hqmem⟩, fun q' hq' hq'mem ↦ ?_⟩
    have hq't : (μ.toFun q').2 = t := by
      simpa only [minkowskiTimeSlice_carrier, mem_prod, mem_singleton_iff] using hq'mem.2
    have hqq' : q' = q :=
      (minkowskiTime_strictMono μ).injOn hq' hq (hq't.trans hqt.symm)
    exact ⟨p, hp, hqq' ▸ hpq, hpZ⟩

/-- Characterization of sets of causal curves belonging to the conjunction presheaf `(X ⊗ Y)(Z)`
for constant-time predicate slices `X = P × {t₁}` and `Y = Q × {t₂}` relative to a probe slice `Z`:
every curve in `S` passes through `Z` and then both satisfies `P` at time `t₁` AND satisfies `Q` at
time `t₂`. -/
theorem mem_conjPresheaf_minkowskiTimeSlice_iff
    (Z : SliceObj minkowskiTimeOrientation2) (t₁ t₂ : ℝ) {P Q : Set ℝ}
    (hP : IsClosed P) (hQ : IsClosed Q)
    (S : Set (CausalCurve minkowskiTimeOrientation2)) :
    (∃ C : (conjPresheaf (minkowskiTimeSlice t₁ P hP)
        (minkowskiTimeSlice t₂ Q hQ)).obj (op Z), C.curves = S) ↔
      ∀ μ : CausalPath minkowskiTimeOrientation2, CausalCurve.mk μ ∈ S →
        (∃ q₁ ∈ μ.domain, (μ.toFun q₁).2 = t₁ ∧ (μ.toFun q₁).1 ∈ P ∧
          ∃ p₁ ∈ μ.domain, p₁ ≤ q₁ ∧ μ.toFun p₁ ∈ Z.carrier) ∧
        (∃ q₂ ∈ μ.domain, (μ.toFun q₂).2 = t₂ ∧ (μ.toFun q₂).1 ∈ Q ∧
          ∃ p₂ ∈ μ.domain, p₂ ≤ q₂ ∧ μ.toFun p₂ ∈ Z.carrier) := by
  constructor
  · rintro ⟨C, rfl⟩ μ hμ
    have hsub := C.subset hμ
    exact ⟨(mem_curvesThroughThen_minkowskiTimeSlice_iff Z t₁ hP μ).mp hsub.1,
      (mem_curvesThroughThen_minkowskiTimeSlice_iff Z t₂ hQ μ).mp hsub.2⟩
  · intro hS
    refine ⟨⟨S, fun γ hγ ↦ ?_⟩, rfl⟩
    induction γ using CausalCurve.ind with
    | h μ =>
      have hμ := hS μ hγ
      exact ⟨(mem_curvesThroughThen_minkowskiTimeSlice_iff Z t₁ hP μ).mpr hμ.1,
        (mem_curvesThroughThen_minkowskiTimeSlice_iff Z t₂ hQ μ).mpr hμ.2⟩

/-- Characterization of sets of causal curves belonging to the disjunction presheaf `(X ∨ Y)(Z)`
for constant-time predicate slices `X = P × {t₁}` and `Y = Q × {t₂}` relative to a probe slice `Z`:
every curve in `S` passes through `Z` and then either satisfies `P` at time `t₁` OR satisfies `Q`
at time `t₂`. -/
theorem mem_disjPresheaf_minkowskiTimeSlice_iff
    (Z : SliceObj minkowskiTimeOrientation2) (t₁ t₂ : ℝ) {P Q : Set ℝ}
    (hP : IsClosed P) (hQ : IsClosed Q)
    (S : Set (CausalCurve minkowskiTimeOrientation2)) :
    (∃ C : (disjPresheaf (minkowskiTimeSlice t₁ P hP)
        (minkowskiTimeSlice t₂ Q hQ)).obj (op Z), C.1 = S) ↔
      ∀ μ : CausalPath minkowskiTimeOrientation2, CausalCurve.mk μ ∈ S →
        (∃ q₁ ∈ μ.domain, (μ.toFun q₁).2 = t₁ ∧ (μ.toFun q₁).1 ∈ P ∧
          ∃ p₁ ∈ μ.domain, p₁ ≤ q₁ ∧ μ.toFun p₁ ∈ Z.carrier) ∨
        (∃ q₂ ∈ μ.domain, (μ.toFun q₂).2 = t₂ ∧ (μ.toFun q₂).1 ∈ Q ∧
          ∃ p₂ ∈ μ.domain, p₂ ≤ q₂ ∧ μ.toFun p₂ ∈ Z.carrier) := by
  constructor
  · rintro ⟨C, rfl⟩ μ hμ
    rcases C.2 hμ with hX | hY
    · exact Or.inl ((mem_curvesThroughThen_minkowskiTimeSlice_iff Z t₁ hP μ).mp hX)
    · exact Or.inr ((mem_curvesThroughThen_minkowskiTimeSlice_iff Z t₂ hQ μ).mp hY)
  · intro hS
    refine ⟨⟨S, fun γ hγ ↦ ?_⟩, rfl⟩
    induction γ using CausalCurve.ind with
    | h μ =>
      rcases hS μ hγ with h1 | h2
      · exact Or.inl ((mem_curvesThroughThen_minkowskiTimeSlice_iff Z t₁ hP μ).mpr h1)
      · exact Or.inr ((mem_curvesThroughThen_minkowskiTimeSlice_iff Z t₂ hQ μ).mpr h2)

/-- Every curve in an element `C` of `(conjPresheaf X Y)(Z)` for constant-time slices passes
through `Z` and then satisfies both `P` at `t₁` and `Q` at `t₂`. -/
theorem conjPresheaf_minkowskiTimeSlice_curve_spec
    (Z : SliceObj minkowskiTimeOrientation2) (t₁ t₂ : ℝ) {P Q : Set ℝ}
    (hP : IsClosed P) (hQ : IsClosed Q)
    (C : (conjPresheaf (minkowskiTimeSlice t₁ P hP)
      (minkowskiTimeSlice t₂ Q hQ)).obj (op Z))
    {μ : CausalPath minkowskiTimeOrientation2} (hμ : CausalCurve.mk μ ∈ C.curves) :
    (∃ q₁ ∈ μ.domain, (μ.toFun q₁).2 = t₁ ∧ (μ.toFun q₁).1 ∈ P ∧
      ∃ p₁ ∈ μ.domain, p₁ ≤ q₁ ∧ μ.toFun p₁ ∈ Z.carrier) ∧
    (∃ q₂ ∈ μ.domain, (μ.toFun q₂).2 = t₂ ∧ (μ.toFun q₂).1 ∈ Q ∧
      ∃ p₂ ∈ μ.domain, p₂ ≤ q₂ ∧ μ.toFun p₂ ∈ Z.carrier) :=
  (mem_conjPresheaf_minkowskiTimeSlice_iff Z t₁ t₂ hP hQ C.curves).mp ⟨C, rfl⟩ μ hμ

/-- Every curve in an element `C` of `(disjPresheaf X Y)(Z)` for constant-time slices passes
through `Z` and then satisfies `P` at `t₁` or `Q` at `t₂`. -/
theorem disjPresheaf_minkowskiTimeSlice_curve_spec
    (Z : SliceObj minkowskiTimeOrientation2) (t₁ t₂ : ℝ) {P Q : Set ℝ}
    (hP : IsClosed P) (hQ : IsClosed Q)
    (C : (disjPresheaf (minkowskiTimeSlice t₁ P hP)
      (minkowskiTimeSlice t₂ Q hQ)).obj (op Z))
    {μ : CausalPath minkowskiTimeOrientation2} (hμ : CausalCurve.mk μ ∈ C.1) :
    (∃ q₁ ∈ μ.domain, (μ.toFun q₁).2 = t₁ ∧ (μ.toFun q₁).1 ∈ P ∧
      ∃ p₁ ∈ μ.domain, p₁ ≤ q₁ ∧ μ.toFun p₁ ∈ Z.carrier) ∨
    (∃ q₂ ∈ μ.domain, (μ.toFun q₂).2 = t₂ ∧ (μ.toFun q₂).1 ∈ Q ∧
      ∃ p₂ ∈ μ.domain, p₂ ≤ q₂ ∧ μ.toFun p₂ ∈ Z.carrier) :=
  (mem_disjPresheaf_minkowskiTimeSlice_iff Z t₁ t₂ hP hQ C.1).mp ⟨C, rfl⟩ μ hμ

/-! ### 4. Concrete Non-Vacuity Witnesses at Distinct Times -/

private theorem minkowskiVerticalCurve_mem_timeSlice_probe {x₀ t₀ t a b : ℝ} (hab : a < b)
    {P : Set ℝ} (hP : IsClosed P)
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) (hle : t₀ ≤ t) (hxP : x₀ ∈ P) :
    minkowskiVerticalCurve x₀ a b hab ∈
      curvesThroughThen minkowskiTimeOrientation2
        (minkowskiTimeSlice t₀ univ isClosed_univ).carrier
        (minkowskiTimeSlice t P hP).carrier := by
  rw [minkowskiVerticalCurve_eq_mk, mem_curvesThroughThen_minkowskiTimeSlice_iff]
  refine ⟨t, (minkowskiVerticalPath_domain x₀ a b hab).symm ▸ ht,
    by rw [minkowskiVerticalPath_toFun], by rw [minkowskiVerticalPath_toFun]; exact hxP,
    t₀, (minkowskiVerticalPath_domain x₀ a b hab).symm ▸ ht₀, hle, ?_⟩
  simp only [minkowskiTimeSlice_carrier, minkowskiVerticalPath_toFun, mem_prod, mem_univ,
    mem_singleton_iff, and_self]

/-- Nonempty concrete element of `(conjPresheaf X Y)(Z)` for the probe slice
`Z = ℝ × {t₁ - 1}` and different-time half-line slices `X = [0, ∞) × {t₁}` and
`Y = (-∞, 1] × {t₁ + 1}`, given by the singleton of the vertical curve at `x = 0` on
`[t₁ - 1, t₁ + 1]`. -/
def minkowskiProbeConjWitness (t₁ : ℝ) :
    (conjPresheaf (minkowskiTimeSlice t₁ (Ici (0 : ℝ)) isClosed_Ici)
      (minkowskiTimeSlice (t₁ + 1) (Iic (1 : ℝ)) isClosed_Iic)).obj
      (op (minkowskiTimeSlice (t₁ - 1) univ isClosed_univ)) :=
  ⟨{minkowskiVerticalCurve 0 (t₁ - 1) (t₁ + 1) (by linarith)},
    singleton_subset_iff.mpr
      ⟨minkowskiVerticalCurve_mem_timeSlice_probe (by linarith) isClosed_Ici
          ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) le_rfl,
        minkowskiVerticalCurve_mem_timeSlice_probe (by linarith) isClosed_Iic
          ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith) zero_le_one⟩⟩

/-- The underlying curve set of `minkowskiProbeConjWitness t₁`. -/
@[simp]
theorem minkowskiProbeConjWitness_curves (t₁ : ℝ) :
    (minkowskiProbeConjWitness t₁).curves =
      {minkowskiVerticalCurve 0 (t₁ - 1) (t₁ + 1) (by linarith)} := by rfl

/-- The concrete conjunction probe element `minkowskiProbeConjWitness t₁` is nonempty. -/
theorem minkowskiProbeConjWitness_nonempty (t₁ : ℝ) :
    (minkowskiProbeConjWitness t₁).curves.Nonempty := by
  rw [minkowskiProbeConjWitness_curves]
  exact singleton_nonempty _

/-- Nonempty concrete element of `(disjPresheaf X Y)(Z)` for the probe slice
`Z = ℝ × {t₁ - 1}` and different-time half-line slices `X = [0, ∞) × {t₁}` and
`Y = (-∞, 1] × {t₁ + 1}`, given by the singleton of the vertical curve at `x = 2` on
`[t₁ - 1, t₁ + 1]` (which satisfies `X` at time `t₁` but fails `Y` at time `t₁ + 1`). -/
def minkowskiProbeDisjWitness (t₁ : ℝ) :
    (disjPresheaf (minkowskiTimeSlice t₁ (Ici (0 : ℝ)) isClosed_Ici)
      (minkowskiTimeSlice (t₁ + 1) (Iic (1 : ℝ)) isClosed_Iic)).obj
      (op (minkowskiTimeSlice (t₁ - 1) univ isClosed_univ)) :=
  ⟨{minkowskiVerticalCurve 2 (t₁ - 1) (t₁ + 1) (by linarith)},
    singleton_subset_iff.mpr <|
      Or.inl <| minkowskiVerticalCurve_mem_timeSlice_probe (by linarith) isClosed_Ici
        ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num)⟩

/-- The underlying curve set of `minkowskiProbeDisjWitness t₁`. -/
@[simp]
theorem minkowskiProbeDisjWitness_val (t₁ : ℝ) :
    (minkowskiProbeDisjWitness t₁).1 =
      {minkowskiVerticalCurve 2 (t₁ - 1) (t₁ + 1) (by linarith)} := by rfl

/-- The concrete disjunction probe element `minkowskiProbeDisjWitness t₁` is nonempty. -/
theorem minkowskiProbeDisjWitness_nonempty (t₁ : ℝ) :
    (minkowskiProbeDisjWitness t₁).1.Nonempty := by
  rw [minkowskiProbeDisjWitness_val]
  exact singleton_nonempty _

/-- The concrete disjunction probe witness does not belong to the conjunction presheaf at `Z`,
showing that different-time disjunction strictly extends different-time conjunction. -/
theorem minkowskiProbeDisjWitness_not_in_conj (t₁ : ℝ) :
    ¬ ∃ C : (conjPresheaf (minkowskiTimeSlice t₁ (Ici (0 : ℝ)) isClosed_Ici)
        (minkowskiTimeSlice (t₁ + 1) (Iic (1 : ℝ)) isClosed_Iic)).obj
        (op (minkowskiTimeSlice (t₁ - 1) univ isClosed_univ)),
      C.curves = (minkowskiProbeDisjWitness t₁).1 := by
  intro h
  have hmem :
      CausalCurve.mk (minkowskiVerticalPath 2 (t₁ - 1) (t₁ + 1) (by linarith)) ∈
        (minkowskiProbeDisjWitness t₁).1 := by
    rw [minkowskiProbeDisjWitness_val, minkowskiVerticalCurve_eq_mk]
    exact mem_singleton _
  have hspec := (mem_conjPresheaf_minkowskiTimeSlice_iff _ _ _ _ _ _).mp h
    (minkowskiVerticalPath 2 (t₁ - 1) (t₁ + 1) (by linarith)) hmem
  obtain ⟨q₂, -, -, hq₂, -⟩ := hspec.2
  simp only [minkowskiVerticalPath_toFun, mem_Iic] at hq₂
  linarith

end Papers.arxiv_2206_09678
