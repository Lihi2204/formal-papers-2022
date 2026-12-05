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

public import PaperLib.Geometry.Lorentzian.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import TauCeti.Geometry.Manifold.IntegralCurve.Regularity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Order.OrderClosed

/-!
# Spacetimes, Causal Curves, and Spacelike Slices

This module formalizes Section 3.1 (and Lemma `lem:tinycurves`) of Hefford and Kissinger,
*On the Pre- and Promonoidal Structure of Spacetime* (`arXiv:2206.09678v1`), on top of the
canonical Lorentzian spacetime carriers in `PaperLib.Geometry.Lorentzian.Basic`:

* Smooth regular future-directed causal paths (`CausalPath`) and reparametrization equivalence
  classes (`CausalCurve`).
* Causal precedence (`CausalPrecedes`), spacelike sets (`IsSpacelike`), spacelike slices
  (`IsSlice`), and jointly spacelike slices (`IsJointlySpacelike`).
* Sets of causal curves passing through `A` and then `B` (`curvesThroughThen`, `C[A, B]`) and
  passing through `A` (`curvesThrough`, `C[A]`), with full algebraic API.
* Existence of short causal curves avoiding a closed subset (`exists_causalCurve_mem_not_mem`,
  Lemma `lem:tinycurves`).
* Concrete 2D Minkowski witnesses using `TauCeti.Manifold.minkowskiMetric2` and
  `TauCeti.Manifold.minkowskiTimeOrientation2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09678

open Bundle Filter Set Topology TauCeti.Manifold
open scoped ContDiff Manifold

section GeneralSpacetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

/-! ### 1. Smooth Regular Future-Directed Causal Paths and Causal Curves -/

/-- A nontrivial real interval (`OrdConnected` and `Nontrivial`) has nonempty interior. -/
private theorem interior_nonempty_of_ordConnected_nontrivial {J : Set ℝ}
    (hJord : J.OrdConnected) (hJnontriv : J.Nontrivial) : (interior J).Nonempty := by
  obtain ⟨a, ha, b, hb, hab⟩ := hJnontriv
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨(a + b) / 2, interior_mono (Ioo_subset_Icc_self.trans (hJord.out ha hb)) ?_⟩
    rw [isOpen_Ioo.interior_eq]; exact ⟨by linarith, by linarith⟩
  · refine ⟨(b + a) / 2, interior_mono (Ioo_subset_Icc_self.trans (hJord.out hb ha)) ?_⟩
    rw [isOpen_Ioo.interior_eq]; exact ⟨by linarith, by linarith⟩

/-- A smooth regular future-directed causal path in a time-oriented spacetime `(X, g, τ)`, defined
on a nontrivial real interval `domain`. Regularity (`curveVelocityWithin ≠ 0`) follows from
`IsFutureCausalVector.ne_zero`. -/
structure CausalPath (τ : TimeOrientation g) where
  /-- The real interval on which the path is parametrized. -/
  domain : Set ℝ
  /-- The domain is a real interval (order-connected). -/
  ordConnected : domain.OrdConnected
  /-- The domain has at least two distinct points. -/
  nontrivial : domain.Nontrivial
  /-- The underlying map `ℝ → X`. -/
  toFun : ℝ → X
  /-- The path is smooth on its domain. -/
  smooth : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ toFun domain
  /-- At every parameter in the domain, the velocity is future-pointing causal. -/
  futureCausal : ∀ t ∈ domain,
    IsFutureCausalVector τ (toFun t) (curveVelocityWithin I toFun domain t)

namespace CausalPath

variable {τ : TimeOrientation g}

/-- A smooth causal path is continuous on its domain. -/
theorem continuousOn (μ : CausalPath τ) : ContinuousOn μ.toFun μ.domain :=
  μ.smooth.continuousOn

/-- The domain of a causal path is convex. -/
theorem convex_domain (μ : CausalPath τ) : Convex ℝ μ.domain :=
  μ.ordConnected.convex

/-- The domain of a causal path has unique derivatives at every point. -/
theorem uniqueDiffOn_domain (μ : CausalPath τ) : UniqueDiffOn ℝ μ.domain :=
  uniqueDiffOn_convex μ.convex_domain
    (interior_nonempty_of_ordConnected_nontrivial μ.ordConnected μ.nontrivial)

/-- The velocity of a causal path never vanishes on its domain. -/
theorem velocity_ne_zero (μ : CausalPath τ) {t : ℝ} (ht : t ∈ μ.domain) :
    curveVelocityWithin I μ.toFun μ.domain t ≠ 0 :=
  (μ.futureCausal t ht).ne_zero

/-- Restrict a smooth causal path to a nontrivial subinterval `J ⊆ μ.domain`. -/
def restrict (μ : CausalPath τ) (J : Set ℝ) (hJsub : J ⊆ μ.domain)
    (hJord : J.OrdConnected) (hJnontriv : J.Nontrivial) : CausalPath τ where
  domain := J
  ordConnected := hJord
  nontrivial := hJnontriv
  toFun := μ.toFun
  smooth := μ.smooth.mono hJsub
  futureCausal t ht := by
    have huniq : UniqueDiffWithinAt ℝ J t :=
      uniqueDiffOn_convex hJord.convex
        (interior_nonempty_of_ordConnected_nontrivial hJord hJnontriv) t ht
    have hmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I μ.toFun μ.domain t :=
      μ.smooth.mdifferentiableOn (by simp) t (hJsub ht)
    rw [curveVelocityWithin_subset hJsub huniq hmd]
    exact μ.futureCausal t (hJsub ht)

@[simp] theorem restrict_domain (μ : CausalPath τ) (J : Set ℝ) (hJsub : J ⊆ μ.domain)
    (hJord : J.OrdConnected) (hJnontriv : J.Nontrivial) :
    (μ.restrict J hJsub hJord hJnontriv).domain = J := by rfl

@[simp] theorem restrict_toFun (μ : CausalPath τ) (J : Set ℝ) (hJsub : J ⊆ μ.domain)
    (hJord : J.OrdConnected) (hJnontriv : J.Nontrivial) :
    (μ.restrict J hJsub hJord hJnontriv).toFun = μ.toFun := by rfl

/-- Restrict a smooth causal path to a closed subinterval `[p, q]` (`p < q`) inside its domain. -/
def restrictIcc (μ : CausalPath τ) {p q : ℝ} (hp : p ∈ μ.domain) (hq : q ∈ μ.domain)
    (hpq : p < q) : CausalPath τ :=
  μ.restrict (Icc p q) (μ.ordConnected.out hp hq) ordConnected_Icc
    ⟨p, left_mem_Icc.mpr hpq.le, q, right_mem_Icc.mpr hpq.le, hpq.ne⟩

@[simp] theorem restrictIcc_domain (μ : CausalPath τ) {p q : ℝ} (hp : p ∈ μ.domain)
    (hq : q ∈ μ.domain) (hpq : p < q) : (μ.restrictIcc hp hq hpq).domain = Icc p q := by rfl

@[simp] theorem restrictIcc_toFun (μ : CausalPath τ) {p q : ℝ} (hp : p ∈ μ.domain)
    (hq : q ∈ μ.domain) (hpq : p < q) : (μ.restrictIcc hp hq hpq).toFun = μ.toFun := by rfl

/-- A causal path restricted to `[p, q]` (`p < q`) is a `TauCeti.Manifold.IsFutureCausalCurveOn`. -/
theorem isFutureCausalCurveOn (μ : CausalPath τ) {p q : ℝ} (hp : p ∈ μ.domain)
    (hq : q ∈ μ.domain) (hpq : p < q) : IsFutureCausalCurveOn τ μ.toFun p q :=
  IsFutureCausalCurveOn.of_contMDiffOn hpq (μ.restrictIcc hp hq hpq).smooth
    (μ.restrictIcc hp hq hpq).futureCausal

end CausalPath

/-- Two causal paths are equivalent up to orientation-preserving reparametrization if there exists
an order isomorphism `r : μ.domain ≃o μ'.domain` with `μ' ∘ r = μ`. -/
def CausalPathRel {τ : TimeOrientation g} (μ μ' : CausalPath τ) : Prop :=
  ∃ r : μ.domain ≃o μ'.domain, ∀ t : μ.domain, μ'.toFun (r t) = μ.toFun t

theorem causalPathRel_refl {τ : TimeOrientation g} (μ : CausalPath τ) : CausalPathRel μ μ :=
  ⟨OrderIso.refl μ.domain, fun _ ↦ rfl⟩

theorem causalPathRel_symm {τ : TimeOrientation g} {μ μ' : CausalPath τ}
    (h : CausalPathRel μ μ') : CausalPathRel μ' μ := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r.symm, fun t ↦ ?_⟩
  have h1 := hr (r.symm t)
  simpa using h1.symm

theorem causalPathRel_trans {τ : TimeOrientation g} {μ μ' μ'' : CausalPath τ}
    (h₁ : CausalPathRel μ μ') (h₂ : CausalPathRel μ' μ'') : CausalPathRel μ μ'' := by
  obtain ⟨r₁, hr₁⟩ := h₁
  obtain ⟨r₂, hr₂⟩ := h₂
  exact ⟨r₁.trans r₂, fun t ↦ by simp [hr₂ (r₁ t), hr₁ t]⟩

theorem causalPathRel_equivalence (τ : TimeOrientation g) :
    Equivalence (@CausalPathRel _ _ _ _ _ _ _ _ _ _ _ τ) :=
  ⟨causalPathRel_refl, causalPathRel_symm, causalPathRel_trans⟩

/-- The setoid of smooth regular future-directed causal paths modulo orientation-preserving
reparametrization. -/
def causalPathSetoid (τ : TimeOrientation g) : Setoid (CausalPath τ) where
  r := CausalPathRel
  iseqv := causalPathRel_equivalence τ

/-- A future-directed causal curve: an equivalence class of smooth regular future-directed causal
paths up to orientation-preserving reparametrization. -/
def CausalCurve (τ : TimeOrientation g) : Type _ :=
  Quotient (causalPathSetoid τ)

namespace CausalCurve

variable {τ : TimeOrientation g}

/-- The causal curve represented by a smooth regular future-directed causal path. -/
def mk (μ : CausalPath τ) : CausalCurve τ :=
  Quotient.mk (causalPathSetoid τ) μ

@[simp]
theorem mk_eq_iff {μ μ' : CausalPath τ} :
    mk μ = mk μ' ↔ CausalPathRel μ μ' :=
  Quotient.eq (r := causalPathSetoid τ)

theorem sound {μ μ' : CausalPath τ} (h : CausalPathRel μ μ') : mk μ = mk μ' :=
  Quotient.sound h

/-- Induction principle for `CausalCurve`. -/
@[elab_as_elim]
theorem ind {motive : CausalCurve τ → Prop} (h : ∀ μ : CausalPath τ, motive (mk μ))
    (γ : CausalCurve τ) : motive γ :=
  Quotient.ind h γ

/-- Lift a reparametrization-invariant function on `CausalPath` to `CausalCurve`. -/
def lift {α : Sort*} (f : CausalPath τ → α)
    (hf : ∀ μ μ' : CausalPath τ, CausalPathRel μ μ' → f μ = f μ') : CausalCurve τ → α :=
  Quotient.lift f hf

@[simp]
theorem lift_mk {α : Sort*} (f : CausalPath τ → α)
    (hf : ∀ μ μ' : CausalPath τ, CausalPathRel μ μ' → f μ = f μ') (μ : CausalPath τ) :
    lift f hf (mk μ) = f μ := by rfl

/-- The image (trace) in `X` of a causal curve, invariant under reparametrization. -/
def range (γ : CausalCurve τ) : Set X :=
  lift (fun μ ↦ μ.toFun '' μ.domain) (fun μ μ' ⟨r, hr⟩ ↦ by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(r ⟨t, ht⟩ : ℝ), (r ⟨t, ht⟩).2, hr ⟨t, ht⟩⟩
    · rintro ⟨t', ht', rfl⟩
      refine ⟨(r.symm ⟨t', ht'⟩ : ℝ), (r.symm ⟨t', ht'⟩).2, ?_⟩
      have h1 := hr (r.symm ⟨t', ht'⟩)
      simpa using h1.symm) γ

@[simp]
theorem range_mk (μ : CausalPath τ) : (mk μ).range = μ.toFun '' μ.domain := by rfl

end CausalCurve

/-! ### 2. Causal Precedence, Spacelike Sets, Slices, and Jointly Spacelike Slices -/

/-- A point `x` causally precedes `y` (`x ≺ y`) if `x = y` or there exists a smooth regular
future-directed causal path passing from `x` to `y` at parameters `p ≤ q`. -/
def CausalPrecedes (τ : TimeOrientation g) (x y : X) : Prop :=
  x = y ∨ ∃ (μ : CausalPath τ) (p q : ℝ),
    p ∈ μ.domain ∧ q ∈ μ.domain ∧ p ≤ q ∧ μ.toFun p = x ∧ μ.toFun q = y

theorem causalPrecedes_def (τ : TimeOrientation g) (x y : X) :
    CausalPrecedes τ x y ↔
      x = y ∨ ∃ (μ : CausalPath τ) (p q : ℝ),
        p ∈ μ.domain ∧ q ∈ μ.domain ∧ p ≤ q ∧ μ.toFun p = x ∧ μ.toFun q = y := Iff.rfl

@[simp]
theorem CausalPrecedes.refl (τ : TimeOrientation g) (x : X) : CausalPrecedes τ x x :=
  Or.inl rfl

/-- Smooth causal precedence implies the canonical piecewise-smooth causal preorder
`TauCeti.Manifold.CausalLe`. -/
theorem CausalPrecedes.toCausalLe {τ : TimeOrientation g} {x y : X}
    (h : CausalPrecedes τ x y) : CausalLe τ x y := by
  rcases h with rfl | ⟨μ, p, q, hp, hq, hpq, hpx, hqy⟩
  · exact CausalLe.refl τ x
  · rcases eq_or_lt_of_le hpq with rfl | hlt
    · rw [← hpx, hqy]; exact CausalLe.refl τ y
    · exact (causalLe_iff τ x y).mpr
        (Or.inr ⟨μ.toFun, p, q, μ.isFutureCausalCurveOn hp hq hlt, hpx, hqy⟩)

/-- A region `A ⊆ X` is **spacelike** if no two distinct points of `A` causally precede one
another. -/
def IsSpacelike (τ : TimeOrientation g) (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ CausalPrecedes τ x y

theorem isSpacelike_def (τ : TimeOrientation g) (A : Set X) :
    IsSpacelike τ A ↔ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ CausalPrecedes τ x y := by rfl

theorem IsSpacelike.mono {τ : TimeOrientation g} {A B : Set X}
    (hB : IsSpacelike τ B) (hAB : A ⊆ B) : IsSpacelike τ A :=
  fun x hx y hy hxy ↦ hB x (hAB hx) y (hAB hy) hxy

@[simp] theorem isSpacelike_empty (τ : TimeOrientation g) : IsSpacelike τ ∅ :=
  fun _ hx ↦ hx.elim

@[simp] theorem isSpacelike_singleton (τ : TimeOrientation g) (x : X) : IsSpacelike τ {x} :=
  fun _ ha _ hb hab ↦ (hab (ha.trans hb.symm)).elim

/-- A **spacelike slice** (or simply a **slice**) is a closed spacelike subset of spacetime. -/
def IsSlice (τ : TimeOrientation g) (A : Set X) : Prop :=
  IsClosed A ∧ IsSpacelike τ A

theorem isSlice_def (τ : TimeOrientation g) (A : Set X) :
    IsSlice τ A ↔ IsClosed A ∧ IsSpacelike τ A := by rfl

theorem IsSlice.isClosed {τ : TimeOrientation g} {A : Set X} (h : IsSlice τ A) : IsClosed A :=
  h.1

theorem IsSlice.isSpacelike {τ : TimeOrientation g} {A : Set X} (h : IsSlice τ A) :
    IsSpacelike τ A := h.2

@[simp] theorem isSlice_empty (τ : TimeOrientation g) : IsSlice τ ∅ :=
  ⟨isClosed_empty, isSpacelike_empty τ⟩

theorem isSlice_inter {τ : TimeOrientation g} {A B : Set X}
    (hA : IsSlice τ A) (hB : IsSlice τ B) : IsSlice τ (A ∩ B) :=
  ⟨hA.1.inter hB.1, hA.2.mono inter_subset_left⟩

/-- Two regions `A` and `B` are **jointly spacelike** if their union `A ∪ B` is spacelike. -/
def IsJointlySpacelike (τ : TimeOrientation g) (A B : Set X) : Prop :=
  IsSpacelike τ (A ∪ B)

theorem isJointlySpacelike_def (τ : TimeOrientation g) (A B : Set X) :
    IsJointlySpacelike τ A B ↔ IsSpacelike τ (A ∪ B) := Iff.rfl

theorem isJointlySpacelike_symm {τ : TimeOrientation g} {A B : Set X}
    (h : IsJointlySpacelike τ A B) : IsJointlySpacelike τ B A := by
  rwa [IsJointlySpacelike, union_comm]

theorem isJointlySpacelike_comm (τ : TimeOrientation g) (A B : Set X) :
    IsJointlySpacelike τ A B ↔ IsJointlySpacelike τ B A :=
  ⟨isJointlySpacelike_symm, isJointlySpacelike_symm⟩

theorem isJointlySpacelike_self {τ : TimeOrientation g} {A : Set X}
    (hA : IsSpacelike τ A) : IsJointlySpacelike τ A A := by
  simpa [IsJointlySpacelike] using hA

theorem isSlice_union_of_isJointlySpacelike {τ : TimeOrientation g} {A B : Set X}
    (hA : IsSlice τ A) (hB : IsSlice τ B) (hAB : IsJointlySpacelike τ A B) :
    IsSlice τ (A ∪ B) :=
  ⟨hA.1.union hB.1, hAB⟩

/-- Along any smooth causal path, two parameter points `p ≤ q` landing in a spacelike set must
give the same spacetime point. -/
theorem IsSpacelike.eq_of_le {τ : TimeOrientation g} {A : Set X} (hA : IsSpacelike τ A)
    {μ : CausalPath τ} {p q : ℝ} (hp : p ∈ μ.domain) (hq : q ∈ μ.domain) (hpq : p ≤ q)
    (hpx : μ.toFun p ∈ A) (hqy : μ.toFun q ∈ A) : μ.toFun p = μ.toFun q := by
  by_contra hne
  exact hA (μ.toFun p) hpx (μ.toFun q) hqy hne (Or.inr ⟨μ, p, q, hp, hq, hpq, rfl, rfl⟩)

/-- Along any smooth causal path, any two parameter points landing in a spacelike set must give
the same spacetime point. -/
theorem IsSpacelike.eq_of_mem_domain {τ : TimeOrientation g} {A : Set X} (hA : IsSpacelike τ A)
    {μ : CausalPath τ} {p q : ℝ} (hp : p ∈ μ.domain) (hq : q ∈ μ.domain)
    (hpx : μ.toFun p ∈ A) (hqy : μ.toFun q ∈ A) : μ.toFun p = μ.toFun q := by
  rcases le_total p q with hpq | hqp
  · exact hA.eq_of_le hp hq hpq hpx hqy
  · exact (hA.eq_of_le hq hp hqp hqy hpx).symm

/-! ### 3. Sets of Causal Curves `C[A, B]` and `C[A]` -/

/-- A causal path `μ` **passes through `A` and then `B`** if there exists `q ∈ μ.domain` with
`μ.toFun q ∈ B` and for every such `q` there exists `p ∈ μ.domain` with `p ≤ q` and
`μ.toFun p ∈ A`. -/
def PathPassesThroughThen {τ : TimeOrientation g} (μ : CausalPath τ) (A B : Set X) : Prop :=
  (∃ q ∈ μ.domain, μ.toFun q ∈ B) ∧
    ∀ q ∈ μ.domain, μ.toFun q ∈ B → ∃ p ∈ μ.domain, p ≤ q ∧ μ.toFun p ∈ A

/-- Unfolding characterization of `PathPassesThroughThen`. -/
theorem pathPassesThroughThen_def {τ : TimeOrientation g} (μ : CausalPath τ) (A B : Set X) :
    PathPassesThroughThen μ A B ↔
      (∃ q ∈ μ.domain, μ.toFun q ∈ B) ∧
        ∀ q ∈ μ.domain, μ.toFun q ∈ B → ∃ p ∈ μ.domain, p ≤ q ∧ μ.toFun p ∈ A :=
  Iff.rfl

theorem pathPassesThroughThen_of_rel {τ : TimeOrientation g} {μ μ' : CausalPath τ}
    {A B : Set X} (hrel : CausalPathRel μ μ') (h : PathPassesThroughThen μ A B) :
    PathPassesThroughThen μ' A B := by
  obtain ⟨r, hr⟩ := hrel
  refine ⟨?_, ?_⟩
  · obtain ⟨q, hq, hqB⟩ := h.1
    refine ⟨(r ⟨q, hq⟩ : ℝ), (r ⟨q, hq⟩).2, ?_⟩
    rwa [hr ⟨q, hq⟩]
  · intro q' hq' hq'B
    let q := r.symm ⟨q', hq'⟩
    have hq_eq : μ.toFun q.1 = μ'.toFun q' := by
      have h1 := hr q
      simpa [q] using h1.symm
    have hqB : μ.toFun q.1 ∈ B := hq_eq.symm ▸ hq'B
    obtain ⟨p, hp, hpq, hpA⟩ := h.2 q.1 q.2 hqB
    refine ⟨(r ⟨p, hp⟩ : ℝ), (r ⟨p, hp⟩).2, ?_, ?_⟩
    · have hle : (⟨p, hp⟩ : μ.domain) ≤ q := hpq
      have hmap : r ⟨p, hp⟩ ≤ r q := r.monotone hle
      have hmap' : (r ⟨p, hp⟩ : ℝ) ≤ (r q : ℝ) := hmap
      simpa [q] using hmap'
    · rwa [hr ⟨p, hp⟩]

/-- The set `C[A, B]` of future-directed causal curves passing through `A` and then `B`. -/
def curvesThroughThen (τ : TimeOrientation g) (A B : Set X) : Set (CausalCurve τ) :=
  { γ | CausalCurve.lift (fun μ ↦ PathPassesThroughThen μ A B)
    (fun _ _ hrel ↦ propext ⟨pathPassesThroughThen_of_rel hrel,
      pathPassesThroughThen_of_rel (causalPathRel_symm hrel)⟩) γ }

/-- The set `C[A] := C[A, A]` of future-directed causal curves passing through `A`. -/
def curvesThrough (τ : TimeOrientation g) (A : Set X) : Set (CausalCurve τ) :=
  curvesThroughThen τ A A

theorem curvesThrough_eq_curvesThroughThen_self (τ : TimeOrientation g) (A : Set X) :
    curvesThrough τ A = curvesThroughThen τ A A := by rfl

theorem curvesThrough_subset_curvesThroughThen_self (τ : TimeOrientation g) (A : Set X) :
    curvesThrough τ A ⊆ curvesThroughThen τ A A :=
  (curvesThrough_eq_curvesThroughThen_self τ A).subset

theorem mem_curvesThroughThen_mk {τ : TimeOrientation g} {μ : CausalPath τ} {A B : Set X} :
    CausalCurve.mk μ ∈ curvesThroughThen τ A B ↔ PathPassesThroughThen μ A B := by rfl

@[simp]
theorem mem_curvesThrough_mk {τ : TimeOrientation g} {μ : CausalPath τ} {A : Set X} :
    CausalCurve.mk μ ∈ curvesThrough τ A ↔ ∃ q ∈ μ.domain, μ.toFun q ∈ A := by
  simp only [curvesThrough, mem_curvesThroughThen_mk, PathPassesThroughThen, and_iff_left_iff_imp]
  intro _ q hq hqA
  exact ⟨q, hq, le_rfl, hqA⟩

/-- Membership in `curvesThrough τ A` for a representative path `μ`. -/
theorem mem_curvesThrough_iff {τ : TimeOrientation g} {μ : CausalPath τ} {A : Set X} :
    CausalCurve.mk μ ∈ curvesThrough τ A ↔ ∃ q ∈ μ.domain, μ.toFun q ∈ A :=
  mem_curvesThrough_mk

theorem mem_curvesThrough_iff_nonempty_inter {τ : TimeOrientation g} {γ : CausalCurve τ}
    {A : Set X} :
    γ ∈ curvesThrough τ A ↔ (γ.range ∩ A).Nonempty := by
  induction γ using CausalCurve.ind with
  | h μ =>
    rw [mem_curvesThrough_mk, CausalCurve.range_mk]
    constructor
    · rintro ⟨q, hq, hqA⟩
      exact ⟨μ.toFun q, ⟨q, hq, rfl⟩, hqA⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, hqA⟩
      exact ⟨q, hq, hqA⟩

theorem curvesThroughThen_subset_left (τ : TimeOrientation g) (A B : Set X) :
    curvesThroughThen τ A B ⊆ curvesThrough τ A := by
  intro γ hγ
  induction γ using CausalCurve.ind with
  | h μ =>
    rw [mem_curvesThroughThen_mk] at hγ
    rw [mem_curvesThrough_mk]
    obtain ⟨q, hq, hqB⟩ := hγ.1
    obtain ⟨p, hp, -, hpA⟩ := hγ.2 q hq hqB
    exact ⟨p, hp, hpA⟩

theorem curvesThroughThen_subset_right (τ : TimeOrientation g) (A B : Set X) :
    curvesThroughThen τ A B ⊆ curvesThrough τ B := by
  intro γ hγ
  induction γ using CausalCurve.ind with
  | h μ =>
    rw [mem_curvesThroughThen_mk] at hγ
    rw [mem_curvesThrough_mk]
    exact hγ.1

theorem curvesThroughThen_trans (τ : TimeOrientation g) (A B C : Set X) :
    curvesThroughThen τ A B ∩ curvesThroughThen τ B C ⊆ curvesThroughThen τ A C := by
  intro γ ⟨hAB, hBC⟩
  induction γ using CausalCurve.ind with
  | h μ =>
    rw [mem_curvesThroughThen_mk] at hAB hBC ⊢
    refine ⟨hBC.1, fun r hr hrC ↦ ?_⟩
    obtain ⟨q, hq, hqr, hqB⟩ := hBC.2 r hr hrC
    obtain ⟨p, hp, hpq, hpA⟩ := hAB.2 q hq hqB
    exact ⟨p, hp, hpq.trans hqr, hpA⟩

@[simp]
theorem curvesThrough_empty (τ : TimeOrientation g) :
    curvesThrough τ ∅ = ∅ := by
  ext γ
  induction γ using CausalCurve.ind with
  | h μ => simp

@[simp]
theorem curvesThroughThen_empty_left (τ : TimeOrientation g) (B : Set X) :
    curvesThroughThen τ ∅ B = ∅ :=
  eq_empty_of_subset_empty ((curvesThroughThen_subset_left τ ∅ B).trans_eq (curvesThrough_empty τ))

@[simp]
theorem curvesThroughThen_empty_right (τ : TimeOrientation g) (A : Set X) :
    curvesThroughThen τ A ∅ = ∅ :=
  eq_empty_of_subset_empty
    ((curvesThroughThen_subset_right τ A ∅).trans_eq (curvesThrough_empty τ))

theorem curvesThrough_mono {τ : TimeOrientation g} {A B : Set X} (h : A ⊆ B) :
    curvesThrough τ A ⊆ curvesThrough τ B := by
  intro γ hγ
  induction γ using CausalCurve.ind with
  | h μ =>
    rw [mem_curvesThrough_mk] at hγ ⊢
    obtain ⟨q, hq, hqA⟩ := hγ
    exact ⟨q, hq, h hqA⟩

theorem curvesThrough_union (τ : TimeOrientation g) (A B : Set X) :
    curvesThrough τ (A ∪ B) = curvesThrough τ A ∪ curvesThrough τ B := by
  ext γ
  induction γ using CausalCurve.ind with
  | h μ =>
    simp only [mem_curvesThrough_mk, mem_union]
    constructor
    · rintro ⟨q, hq, hqA | hqB⟩
      · exact Or.inl ⟨q, hq, hqA⟩
      · exact Or.inr ⟨q, hq, hqB⟩
    · rintro (⟨q, hq, hqA⟩ | ⟨q, hq, hqB⟩)
      · exact ⟨q, hq, Or.inl hqA⟩
      · exact ⟨q, hq, Or.inr hqB⟩

theorem curvesThroughThen_mono_left {τ : TimeOrientation g} {A A' B : Set X} (h : A ⊆ A') :
    curvesThroughThen τ A B ⊆ curvesThroughThen τ A' B := by
  intro γ hγ
  induction γ using CausalCurve.ind with
  | h μ =>
    rw [mem_curvesThroughThen_mk] at hγ ⊢
    refine ⟨hγ.1, fun q hq hqB ↦ ?_⟩
    obtain ⟨p, hp, hpq, hpA⟩ := hγ.2 q hq hqB
    exact ⟨p, hp, hpq, h hpA⟩

theorem curvesThroughThen_union_left_of_left (τ : TimeOrientation g) (A B C : Set X) :
    curvesThroughThen τ A C ⊆ curvesThroughThen τ (A ∪ B) C :=
  curvesThroughThen_mono_left subset_union_left

theorem curvesThroughThen_union_left_of_right (τ : TimeOrientation g) (A B C : Set X) :
    curvesThroughThen τ B C ⊆ curvesThroughThen τ (A ∪ B) C :=
  curvesThroughThen_mono_left subset_union_right

theorem curvesThroughThen_union_right_subset (τ : TimeOrientation g) (Z A B : Set X) :
    curvesThroughThen τ Z (A ∪ B) ⊆ curvesThroughThen τ Z A ∪ curvesThroughThen τ Z B := by
  intro γ hγ
  induction γ using CausalCurve.ind with
  | h μ =>
    rw [mem_curvesThroughThen_mk] at hγ
    rw [mem_union, mem_curvesThroughThen_mk, mem_curvesThroughThen_mk]
    obtain ⟨q, hq, hqA | hqB⟩ := hγ.1
    · exact Or.inl ⟨⟨q, hq, hqA⟩, fun r hr hrA ↦ hγ.2 r hr (Or.inl hrA)⟩
    · exact Or.inr ⟨⟨q, hq, hqB⟩, fun r hr hrB ↦ hγ.2 r hr (Or.inr hrB)⟩

theorem curvesThroughThen_union_right_eq_of_isJointlySpacelike {τ : TimeOrientation g}
    {A B : Set X} (hAB : IsJointlySpacelike τ A B) (Z : Set X) :
    curvesThroughThen τ Z (A ∪ B) = curvesThroughThen τ Z A ∪ curvesThroughThen τ Z B := by
  refine subset_antisymm (curvesThroughThen_union_right_subset τ Z A B) ?_
  intro γ hγ
  induction γ using CausalCurve.ind with
  | h μ =>
    rw [mem_union, mem_curvesThroughThen_mk, mem_curvesThroughThen_mk] at hγ
    rw [mem_curvesThroughThen_mk]
    rcases hγ with ⟨⟨q₀, hq₀, hq₀A⟩, hA⟩ | ⟨⟨q₀, hq₀, hq₀B⟩, hB⟩
    · refine ⟨⟨q₀, hq₀, Or.inl hq₀A⟩, fun r hr hrAB ↦ ?_⟩
      rcases hrAB with hrA | hrB
      · exact hA r hr hrA
      · have hsame : μ.toFun r = μ.toFun q₀ :=
          hAB.eq_of_mem_domain hr hq₀ (Or.inr hrB) (Or.inl hq₀A)
        exact hA r hr (hsame.symm ▸ hq₀A)
    · refine ⟨⟨q₀, hq₀, Or.inr hq₀B⟩, fun r hr hrAB ↦ ?_⟩
      rcases hrAB with hrA | hrB
      · have hsame : μ.toFun r = μ.toFun q₀ :=
          hAB.eq_of_mem_domain hr hq₀ (Or.inl hrA) (Or.inr hq₀B)
        exact hB r hr (hsame.symm ▸ hq₀B)
      · exact hB r hr hrB

theorem curvesThroughThen_inter_right_eq_of_isJointlySpacelike {τ : TimeOrientation g}
    {A B : Set X} (hAB : IsJointlySpacelike τ A B) (Z : Set X) :
    curvesThroughThen τ Z A ∩ curvesThroughThen τ Z B = curvesThroughThen τ Z (A ∩ B) := by
  ext γ
  induction γ using CausalCurve.ind with
  | h μ =>
    simp only [mem_inter_iff, mem_curvesThroughThen_mk, PathPassesThroughThen]
    constructor
    · rintro ⟨⟨⟨qA, hqA, hqAmem⟩, hZA⟩, ⟨⟨qB, hqB, hqBmem⟩, -⟩⟩
      have hsame : μ.toFun qA = μ.toFun qB :=
        hAB.eq_of_mem_domain hqA hqB (Or.inl hqAmem) (Or.inr hqBmem)
      exact ⟨⟨qA, hqA, hqAmem, hsame.symm ▸ hqBmem⟩, fun q hq hqAB ↦ hZA q hq hqAB.1⟩
    · rintro ⟨⟨q, hq, hqA, hqB⟩, hZAB⟩
      refine ⟨⟨⟨q, hq, hqA⟩, fun r hr hrA ↦ ?_⟩, ⟨⟨q, hq, hqB⟩, fun r hr hrB ↦ ?_⟩⟩
      · have hsame : μ.toFun r = μ.toFun q :=
          hAB.eq_of_mem_domain hr hq (Or.inl hrA) (Or.inr hqB)
        exact hZAB r hr ⟨hrA, hsame.symm ▸ hqB⟩
      · have hsame : μ.toFun r = μ.toFun q :=
          hAB.eq_of_mem_domain hr hq (Or.inr hrB) (Or.inl hqA)
        exact hZAB r hr ⟨hsame.symm ▸ hqA, hrB⟩

theorem curvesThrough_inter_eq_empty_of_isJointlySpacelike_disjoint {τ : TimeOrientation g}
    {A B : Set X} (hAB : IsJointlySpacelike τ A B) (hdisj : Disjoint A B) :
    curvesThrough τ A ∩ curvesThrough τ B = ∅ := by
  ext γ
  induction γ using CausalCurve.ind with
  | h μ =>
    simp only [mem_inter_iff, mem_curvesThrough_mk, mem_empty_iff_false, iff_false, not_and]
    rintro ⟨p, hp, hpA⟩ ⟨q, hq, hqB⟩
    have hsame : μ.toFun p = μ.toFun q :=
      hAB.eq_of_mem_domain hp hq (Or.inl hpA) (Or.inr hqB)
    exact disjoint_left.mp hdisj hpA (hsame.symm ▸ hqB)

theorem curvesThrough_subset_curvesThroughThen_union_left (τ : TimeOrientation g) (A B : Set X) :
    curvesThrough τ A ⊆ curvesThroughThen τ (A ∪ B) A := by
  intro γ hγ
  induction γ using CausalCurve.ind with
  | h μ =>
    rw [mem_curvesThrough_mk] at hγ
    rw [mem_curvesThroughThen_mk]
    exact ⟨hγ, fun q hq hqA ↦ ⟨q, hq, le_rfl, Or.inl hqA⟩⟩

theorem curvesThrough_subset_curvesThroughThen_union_right {τ : TimeOrientation g}
    {A B : Set X} (hAB : IsJointlySpacelike τ A B) :
    curvesThrough τ A ⊆ curvesThroughThen τ A (A ∪ B) := by
  intro γ hγ
  rw [curvesThroughThen_union_right_eq_of_isJointlySpacelike hAB A]
  exact Or.inl hγ

/-! ### 4. Short Causal Curves Avoiding a Closed Set (`lem:tinycurves`) -/

/-- For any closed subset `A ⊆ X` and any point `x ∉ A`, there exists a future-directed causal
curve passing through `x` that does not intersect `A`. -/
theorem exists_causalCurve_mem_not_mem [CompleteSpace E] [BoundarylessManifold I X]
    (τ : TimeOrientation g) {A : Set X} (hA : IsClosed A) {x : X} (hx : x ∉ A) :
    ∃ γ : CausalCurve τ, γ ∈ curvesThrough τ {x} ∧ γ ∉ curvesThrough τ A := by
  let _ : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hvf : ContMDiff I I.tangent ∞
      (fun y : X ↦ (⟨y, τ y⟩ : TangentBundle I X)) := τ.contMDiff
  have hvf1 : CMDiffAt 1 (fun y : X ↦ (⟨y, τ y⟩ : TangentBundle I X)) x :=
    (hvf.of_le (by exact_mod_cast le_top)).contMDiffAt
  obtain ⟨γ, hγ0, hint⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless
    (I := I) (v := fun y ↦ τ y) 0 hvf1
  obtain ⟨ε, hε, hIC⟩ := isMIntegralCurveAt_iff'.mp hint
  have hcont : ContinuousAt γ 0 := hint.continuousAt
  have hopen : IsOpen Aᶜ := hA.isOpen_compl
  have hmem : γ 0 ∈ Aᶜ := by rw [hγ0]; exact hx
  have hev : γ ⁻¹' Aᶜ ∈ 𝓝 (0 : ℝ) := hcont.preimage_mem_nhds (hopen.mem_nhds hmem)
  obtain ⟨δ', hδ', hδ'sub⟩ := Metric.mem_nhds_iff.mp hev
  let δ : ℝ := min ε δ'
  have hδ : 0 < δ := lt_min hε hδ'
  have hball_sub_ε : Metric.ball (0 : ℝ) δ ⊆ Metric.ball 0 ε :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hball_sub_δ' : Metric.ball (0 : ℝ) δ ⊆ Metric.ball 0 δ' :=
    Metric.ball_subset_ball (min_le_right _ _)
  have hIoo_eq : Ioo (-δ) δ = Metric.ball (0 : ℝ) δ := by
    rw [Real.ball_eq_Ioo]; simp
  have hICδ : IsMIntegralCurveOn γ (fun y ↦ τ y) (Ioo (-δ) δ) :=
    hIC.mono (hIoo_eq ▸ hball_sub_ε)
  have hsmooth : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Ioo (-δ) δ) := by
    rw [contMDiffOn_infty]
    intro n
    let _ : IsManifold I (n + 1 : ℕ) X :=
      IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
    have hsm_succ : ContMDiffOn 𝓘(ℝ, ℝ) I (n + 1 : ℕ) γ (Ioo (-δ) δ) :=
      contMDiffOn_succ_of_isMIntegralCurveOn n isOpen_Ioo.uniqueDiffOn hICδ
        (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
        (fun _ _ ↦ (hvf.of_le (by exact_mod_cast le_top)).contMDiffAt)
    exact hsm_succ.of_le (by exact_mod_cast Nat.le_succ n)
  have hvel : ∀ t ∈ Ioo (-δ) δ,
      IsFutureCausalVector τ (γ t) (curveVelocityWithin I γ (Ioo (-δ) δ) t) := by
    intro t ht
    have huniq : UniqueDiffWithinAt ℝ (Ioo (-δ) δ) t := isOpen_Ioo.uniqueDiffOn t ht
    have hvel_eq : curveVelocityWithin I γ (Ioo (-δ) δ) t = τ (γ t) :=
      curveVelocityWithin_eq_of_hasMFDerivWithinAt (hICδ t ht) huniq
    rw [hvel_eq]
    exact (τ.isFutureTimelikeVector_self (γ t)).isFutureCausalVector
  have h0mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hhalf : δ / 2 ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  let μ : CausalPath τ :=
    { domain := Ioo (-δ) δ
      ordConnected := ordConnected_Ioo
      nontrivial := ⟨0, h0mem, δ / 2, hhalf, by linarith⟩
      toFun := γ
      smooth := hsmooth
      futureCausal := hvel }
  refine ⟨CausalCurve.mk μ, ?_, ?_⟩
  · rw [mem_curvesThrough_mk]
    exact ⟨0, h0mem, hγ0⟩
  · rw [mem_curvesThrough_mk]
    rintro ⟨t, ht, htA⟩
    have ht_ball : t ∈ Metric.ball (0 : ℝ) δ' := hball_sub_δ' (hIoo_eq ▸ ht)
    exact hδ'sub ht_ball htA

end GeneralSpacetime

/-! ### 5. Concrete 2D Minkowski Witnesses -/

section Minkowski2

/-- The vertical future-directed timelike path `t ↦ (x₀, t)` on `[a, b]` (`a < b`) in
2-dimensional Minkowski space `(ℝ × ℝ, dx² - dt², ∂_t)`. -/
def minkowskiVerticalPath (x₀ a b : ℝ) (hab : a < b) :
    CausalPath minkowskiTimeOrientation2 where
  domain := Icc a b
  ordConnected := ordConnected_Icc
  nontrivial := ⟨a, left_mem_Icc.mpr hab.le, b, right_mem_Icc.mpr hab.le, hab.ne⟩
  toFun := fun t ↦ (x₀, t)
  smooth := (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
  futureCausal t ht := by
    have hhd : HasDerivWithinAt (fun s : ℝ ↦ (x₀, s)) ((0 : ℝ), (1 : ℝ)) (Icc a b) t :=
      (hasDerivWithinAt_const t (Icc a b) x₀).prodMk (hasDerivWithinAt_id t (Icc a b))
    have hvel : (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ ↦ (x₀, s)) (Icc a b) t : ℝ × ℝ) =
        ((0 : ℝ), (1 : ℝ)) := by
      rw [curveVelocityWithin_eq_derivWithin, hhd.derivWithin (uniqueDiffOn_Icc hab t ht)]
    rw [isFutureCausalVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
      minkowskiTimeOrientation2_apply, hvel]
    norm_num

@[simp]
theorem minkowskiVerticalPath_domain (x₀ a b : ℝ) (hab : a < b) :
    (minkowskiVerticalPath x₀ a b hab).domain = Icc a b := by rfl

@[simp]
theorem minkowskiVerticalPath_toFun (x₀ a b : ℝ) (hab : a < b) (t : ℝ) :
    (minkowskiVerticalPath x₀ a b hab).toFun t = (x₀, t) := by rfl

/-- The vertical future-directed timelike causal curve `t ↦ (x₀, t)` on `[a, b]` in 2D Minkowski
space. -/
def minkowskiVerticalCurve (x₀ a b : ℝ) (hab : a < b) :
    CausalCurve minkowskiTimeOrientation2 :=
  CausalCurve.mk (minkowskiVerticalPath x₀ a b hab)

theorem minkowskiVerticalCurve_eq_mk (x₀ a b : ℝ) (hab : a < b) :
    minkowskiVerticalCurve x₀ a b hab = CausalCurve.mk (minkowskiVerticalPath x₀ a b hab) := by
  rfl

@[simp]
theorem minkowskiVerticalCurve_mem_curvesThrough {x₀ a b : ℝ} (hab : a < b) {A : Set (ℝ × ℝ)} :
    minkowskiVerticalCurve x₀ a b hab ∈ curvesThrough minkowskiTimeOrientation2 A ↔
      ∃ t ∈ Icc a b, (x₀, t) ∈ A := by
  rw [minkowskiVerticalCurve_eq_mk, mem_curvesThrough_mk]
  rfl

theorem minkowskiVerticalCurve_mem_curvesThroughThen {x₀ a b : ℝ} (hab : a < b)
    {A B : Set (ℝ × ℝ)} :
    minkowskiVerticalCurve x₀ a b hab ∈ curvesThroughThen minkowskiTimeOrientation2 A B ↔
      (∃ q ∈ Icc a b, (x₀, q) ∈ B) ∧
        ∀ q ∈ Icc a b, (x₀, q) ∈ B → ∃ p ∈ Icc a b, p ≤ q ∧ (x₀, p) ∈ A := by
  rw [minkowskiVerticalCurve_eq_mk, mem_curvesThroughThen_mk]
  rfl

@[simp]
theorem minkowskiVerticalCurve_range (x₀ a b : ℝ) (hab : a < b) :
    (minkowskiVerticalCurve x₀ a b hab).range = {x₀} ×ˢ Icc a b := by
  ext ⟨x, t⟩
  simp only [minkowskiVerticalCurve_eq_mk, CausalCurve.range_mk, minkowskiVerticalPath_domain,
    minkowskiVerticalPath_toFun, mem_image, mem_prod, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨s, hs, rfl, rfl⟩
    exact ⟨rfl, hs⟩
  · rintro ⟨rfl, ht⟩
    exact ⟨t, ht, rfl, rfl⟩

/-- Along any smooth future-directed causal path in 2D Minkowski space, the time coordinate
`t ↦ (μ.toFun t).2` is strictly increasing on `μ.domain`. -/
theorem minkowskiTime_strictMono (μ : CausalPath minkowskiTimeOrientation2) :
    StrictMonoOn (fun t ↦ (μ.toFun t).2) μ.domain := by
  have hdiff : DifferentiableOn ℝ (fun t ↦ (μ.toFun t).2) μ.domain :=
    (contMDiffOn_iff_contDiffOn.mp μ.smooth).snd.differentiableOn (by simp)
  refine strictMonoOn_of_deriv_pos μ.convex_domain hdiff.continuousOn fun t ht ↦ ?_
  have ht_dom : t ∈ μ.domain := interior_subset ht
  have hmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) μ.toFun μ.domain t :=
    μ.smooth.mdifferentiableOn (by simp) t ht_dom
  have h := ((isFutureCausalVector_iff _ _ _).mp (μ.futureCausal t ht_dom)).2
  rw [minkowskiMetric2_apply, minkowskiTimeOrientation2_apply,
    curveVelocityWithin_eq_derivWithin] at h
  have hhd2 : HasDerivWithinAt (fun s ↦ (μ.toFun s).2)
      (derivWithin μ.toFun μ.domain t).2 μ.domain t :=
    hmd.differentiableWithinAt.hasDerivWithinAt.snd
  have hpos : 0 < derivWithin (fun s ↦ (μ.toFun s).2) μ.domain t := by
    rw [hhd2.derivWithin (μ.uniqueDiffOn_domain t ht_dom)]
    linarith
  rwa [derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)] at hpos

/-- In 2D Minkowski space, causal precedence implies monotonicity of the time coordinate, with
strict inequality for distinct points. -/
theorem minkowskiTime_lt_of_causalPrecedes {p q : ℝ × ℝ}
    (h : CausalPrecedes minkowskiTimeOrientation2 p q) (hne : p ≠ q) : p.2 < q.2 := by
  rcases h with rfl | ⟨μ, a, b, ha, hb, hab, hpa, hqb⟩
  · exact (hne rfl).elim
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · exact (hne (hpa.symm.trans hqb)).elim
    · rw [← hpa, ← hqb]
      exact minkowskiTime_strictMono μ ha hb hlt

/-- Every constant-time closed subset `P × {t₀}` of 2D Minkowski space is a spacelike slice. -/
theorem isSlice_minkowski_timeSlice (t₀ : ℝ) {P : Set ℝ} (hP : IsClosed P) :
    IsSlice minkowskiTimeOrientation2 (P ×ˢ {t₀}) := by
  refine ⟨hP.prod isClosed_singleton, fun p hp q hq hne hprec ↦ ?_⟩
  have hlt := minkowskiTime_lt_of_causalPrecedes hprec hne
  have hp2 : p.2 = t₀ := hp.2
  have hq2 : q.2 = t₀ := hq.2
  linarith

theorem isSlice_minkowski_singleton (p : ℝ × ℝ) : IsSlice minkowskiTimeOrientation2 {p} :=
  ⟨isClosed_singleton, isSpacelike_singleton minkowskiTimeOrientation2 p⟩

/-- In 2D Minkowski space, `{(0, 0)}` and `{(0, 1)}` are not jointly spacelike. -/
theorem not_isJointlySpacelike_minkowski_vertical :
    ¬ IsJointlySpacelike minkowskiTimeOrientation2 {((0 : ℝ), (0 : ℝ))} {((0 : ℝ), (1 : ℝ))} := by
  intro h
  have hprec : CausalPrecedes minkowskiTimeOrientation2 ((0 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) :=
    Or.inr ⟨minkowskiVerticalPath 0 0 1 zero_lt_one, 0, 1,
      left_mem_Icc.mpr zero_le_one, right_mem_Icc.mpr zero_le_one, zero_le_one, rfl, rfl⟩
  exact h _ (Or.inl rfl) _ (Or.inr rfl) (by norm_num) hprec

/-- Vertical causal curves in 2D Minkowski space with different upper endpoints are distinct
elements of `CausalCurve`. -/
theorem minkowskiVerticalCurve_ne_of_snd_ne {x₀ a b₁ b₂ : ℝ} (h₁ : a < b₁) (h₂ : a < b₂)
    (hb : b₁ ≠ b₂) : minkowskiVerticalCurve x₀ a b₁ h₁ ≠ minkowskiVerticalCurve x₀ a b₂ h₂ := by
  intro heq
  have hrange := congrArg CausalCurve.range heq
  rw [minkowskiVerticalCurve_range, minkowskiVerticalCurve_range] at hrange
  rcases lt_or_gt_of_ne hb with hlt | hgt
  · have hmem : (x₀, b₂) ∈ ({x₀} : Set ℝ) ×ˢ Icc a b₂ := ⟨rfl, h₂.le, le_rfl⟩
    rw [← hrange] at hmem; linarith [hmem.2.2]
  · have hmem : (x₀, b₁) ∈ ({x₀} : Set ℝ) ×ˢ Icc a b₁ := ⟨rfl, h₁.le, le_rfl⟩
    rw [hrange] at hmem; linarith [hmem.2.2]

end Minkowski2

end Papers.arxiv_2206_09678
