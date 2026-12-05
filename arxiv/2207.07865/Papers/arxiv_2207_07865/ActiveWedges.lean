module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emily Frost, Dylan Helliwell, and Suki Shergill, "A new perspective on taxicab conic sections",
arXiv:2207.07865, https://arxiv.org/abs/2207.07865. Original paper copyright (c) 2022 Emily
Frost, Dylan Helliwell, and Suki Shergill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_07865.Vertices
public import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.FinCases

/-!
# Section 4.2 (Part 1): Active Wedges, Rays, Adjacency, and Conic Section Types

This module develops the 2D wedge, ray, adjacency, and conic-type definitions used in Sections 4.2,
4.3, 4.4, and 5 of *A new perspective on taxicab conic sections* (`arXiv:2207.07865`).

## Main declarations

* `closedRay`, `complementaryRays`: closed rays and complementary ray pairs along affine lines.
* `SameSideOfSlicePlane`, `OppositeSidesOfSlicePlane`: separation predicates across `P^S`.
* `activeRay`, `activeWedge`, `AreAdjacentRays`, `AreAntiAdjacentRays`: active wedge rays and
  their adjacency relations around `a`.
* `AreAdjacentVertices`, `AreAntiAdjacentVertices`, `AreAdjacentToInfVertex`: finite and infinite
  vertex adjacency along wedges.
* `infDist_activeWedge`, `exists_activeWedge_mem_of_mem_slicingPlane`: linear distance formula on
  each active wedge and covering of the slicing plane `S` by active wedges.
* `IsEllipseSection`, `IsParabolaSection`, `IsHyperbolaSection`: topological definitions of
  ellipses (bounded), parabolas (unbounded, one component), and hyperbolas (unbounded, two
  components), together with `nonempty_connectedComponents_equiv_fin2_of_union`.

## Source correspondence

* Section 4.2: `closedRay`, `complementaryRays`,
  `SameSideOfSlicePlane`, `OppositeSidesOfSlicePlane`, `activeRay`, `activeWedge`,
  `AreAdjacentRays`, `AreAntiAdjacentRays`, `AreAdjacentVertices`, `AreAntiAdjacentVertices`,
  `AreAdjacentToInfVertex`, `infDist_activeWedge`, `exists_activeWedge_mem_of_mem_slicingPlane`.
* Section 4.4: `IsEllipseSection`, `IsParabolaSection`,
  `IsHyperbolaSection`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_07865

open Metric Set

section ActiveWedges

/-- Closed ray based at `p` in direction `v`: `{p + t • v | 0 ≤ t}`. -/
def closedRay (p v : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ x = p + t • v}

theorem closedRay_def (p v : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    closedRay p v = {x | ∃ t : ℝ, 0 ≤ t ∧ x = p + t • v} := rfl

@[simp]
theorem mem_closedRay_iff {p v x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    x ∈ closedRay p v ↔ ∃ t : ℝ, 0 ≤ t ∧ x = p + t • v := Iff.rfl

theorem left_mem_closedRay (p v : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    p ∈ closedRay p v :=
  ⟨0, le_rfl, by simp⟩

theorem closedRay_smul_pos {p v : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {c : ℝ} (hc : 0 < c) :
    closedRay p (c • v) = closedRay p v := by
  ext x
  simp only [mem_closedRay_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t * c, mul_nonneg ht hc.le, by rw [smul_smul]⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t / c, div_nonneg ht hc.le, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ hc.ne']

/-- Complementary rays associated to two points `v` and `w`: `closedRay v (v - w) ∪
closedRay w (w - v)`. -/
def complementaryRays (v w : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  closedRay v (v - w) ∪ closedRay w (w - v)

theorem complementaryRays_def (v w : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    complementaryRays v w = closedRay v (v - w) ∪ closedRay w (w - v) := rfl

theorem complementaryRays_comm (v w : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    complementaryRays v w = complementaryRays w v :=
  Set.union_comm _ _

theorem mem_complementaryRays_iff_affine {v w x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    x ∈ complementaryRays v w ↔
      ∃ θ : ℝ, (θ ≤ 0 ∨ 1 ≤ θ) ∧ x = (1 - θ) • v + θ • w := by
  rw [complementaryRays_def, mem_union, mem_closedRay_iff, mem_closedRay_iff]
  constructor
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · refine ⟨-s, Or.inl (by linarith), ?_⟩
      module
    · refine ⟨1 + s, Or.inr (by linarith), ?_⟩
      module
  · rintro ⟨θ, hθ | hθ, rfl⟩
    · refine Or.inl ⟨-θ, by linarith, ?_⟩
      module
    · refine Or.inr ⟨θ - 1, by linarith, ?_⟩
      module

/-- Predicate expressing that `x` and `y` lie on the same open half-plane of `S \ P^S`. -/
def SameSideOfSlicePlane (A x y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : Prop :=
  0 < coneLinearVal A x * coneLinearVal A y

theorem sameSideOfSlicePlane_def (A x y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    SameSideOfSlicePlane A x y ↔ 0 < coneLinearVal A x * coneLinearVal A y := Iff.rfl

theorem sameSideOfSlicePlane_iff_segment_disjoint {A x y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hxS : x ∈ slicingPlane) (hyS : y ∈ slicingPlane)
    (hxP : x ∉ planeSliceLine A) (hyP : y ∉ planeSliceLine A) :
    SameSideOfSlicePlane A x y ↔ Disjoint (segment ℝ x y) (planeSliceLine A) := by
  have hx0 : coneLinearVal A x ≠ 0 := fun h ↦
    hxP ((coneLinearVal_eq_zero_iff_mem_planeSliceLine hxS).mp h)
  have hy0 : coneLinearVal A y ≠ 0 := fun h ↦
    hyP ((coneLinearVal_eq_zero_iff_mem_planeSliceLine hyS).mp h)
  rw [sameSideOfSlicePlane_def, Set.disjoint_left]
  constructor
  · intro hpos z hzseg hzP
    rw [segment_eq_image] at hzseg
    obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hzseg
    have hz0 : coneLinearVal A ((1 - θ) • x + θ • y) = 0 :=
      (coneLinearVal_eq_zero_iff_mem_planeSliceLine hzP.2).mpr hzP
    rw [coneLinearVal_add, coneLinearVal_smul, coneLinearVal_smul] at hz0
    rcases mul_pos_iff.mp hpos with ⟨hxpos, hypos⟩ | ⟨hxneg, hyneg⟩
    · have hmin : 0 < min (coneLinearVal A x) (coneLinearVal A y) := lt_min hxpos hypos
      nlinarith [min_le_left (coneLinearVal A x) (coneLinearVal A y),
        min_le_right (coneLinearVal A x) (coneLinearVal A y)]
    · have hmax : max (coneLinearVal A x) (coneLinearVal A y) < 0 := max_lt hxneg hyneg
      nlinarith [le_max_left (coneLinearVal A x) (coneLinearVal A y),
        le_max_right (coneLinearVal A x) (coneLinearVal A y)]
  · intro hdisj
    by_contra hle
    push Not at hle
    have hneg : coneLinearVal A x * coneLinearVal A y < 0 :=
      lt_of_le_of_ne hle (mul_ne_zero hx0 hy0)
    let θ := coneLinearVal A x / (coneLinearVal A x - coneLinearVal A y)
    have hdiff_ne : coneLinearVal A x - coneLinearVal A y ≠ 0 := by
      intro hd
      have : coneLinearVal A x = coneLinearVal A y := sub_eq_zero.mp hd
      rw [this] at hneg
      linarith [sq_nonneg (coneLinearVal A y)]
    have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := by
      rcases mul_neg_iff.mp hneg with ⟨hxpos, hyneg⟩ | ⟨hxneg, hypos⟩
      · have hdpos : 0 < coneLinearVal A x - coneLinearVal A y := by linarith
        exact ⟨div_nonneg hxpos.le hdpos.le, (div_le_one hdpos).mpr (by linarith)⟩
      · have hdneg : coneLinearVal A x - coneLinearVal A y < 0 := by linarith
        exact ⟨div_nonneg_of_nonpos hxneg.le hdneg.le, (div_le_one_of_neg hdneg).mpr (by linarith)⟩
    let z := (1 - θ) • x + θ • y
    have hz_seg : z ∈ segment ℝ x y := by
      rw [segment_eq_image]
      exact ⟨θ, hθ_mem, rfl⟩
    have hzS : z ∈ slicingPlane := by
      rw [mem_slicingPlane_iff]
      simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        mem_slicingPlane_iff.mp hxS, mem_slicingPlane_iff.mp hyS]
      ring
    have hzL : coneLinearVal A z = 0 := by
      simp only [z, coneLinearVal_add, coneLinearVal_smul]
      dsimp [θ]
      field_simp [hdiff_ne]
      ring
    exact hdisj hz_seg ((coneLinearVal_eq_zero_iff_mem_planeSliceLine hzS).mp hzL)

/-- Predicate expressing that `x` and `y` lie on opposite open half-planes of `S \ P^S`. -/
def OppositeSidesOfSlicePlane (A x y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : Prop :=
  coneLinearVal A x * coneLinearVal A y < 0

theorem oppositeSidesOfSlicePlane_def (A x y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    OppositeSidesOfSlicePlane A x y ↔ coneLinearVal A x * coneLinearVal A y < 0 := Iff.rfl

/-- Active ray based at `a` along reference line `ρ^i` in direction `signReal d`. -/
def activeRay (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i : Fin 3) (d : Bool) :
    Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  closedRay a (signReal d • refDirection a i)

theorem activeRay_def (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i : Fin 3) (d : Bool) :
    activeRay a i d = closedRay a (signReal d • refDirection a i) := rfl

/-- Closed 2D wedge generated from `a` by rays `(i₁, d₁)` and `(i₂, d₂)`. -/
def activeWedge (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i₁ : Fin 3) (d₁ : Bool)
    (i₂ : Fin 3) (d₂ : Bool) : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  {x | ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧
    x = a + t₁ • (signReal d₁ • refDirection a i₁) + t₂ • (signReal d₂ • refDirection a i₂)}

theorem activeWedge_def (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i₁ : Fin 3) (d₁ : Bool)
    (i₂ : Fin 3) (d₂ : Bool) :
    activeWedge a i₁ d₁ i₂ d₂ =
      {x | ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧
        x = a + t₁ • (signReal d₁ • refDirection a i₁) + t₂ • (signReal d₂ • refDirection a i₂)} :=
  rfl

/-- Two rays `(i₁, d₁)` and `(i₂, d₂)` are adjacent if both belong to distinct active reference
lines and the open wedge between them intersects no third active reference line. -/
def AreAdjacentRays (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i₁ : Fin 3) (d₁ : Bool)
    (i₂ : Fin 3) (d₂ : Bool) : Prop :=
  IsActiveRefLine a i₁ ∧ IsActiveRefLine a i₂ ∧ i₁ ≠ i₂ ∧
    ∀ i₃ : Fin 3, IsActiveRefLine a i₃ → i₃ ≠ i₁ → i₃ ≠ i₂ →
      ∀ t₁ t₂ : ℝ, 0 < t₁ → 0 < t₂ →
        a + t₁ • (signReal d₁ • refDirection a i₁) + t₂ • (signReal d₂ • refDirection a i₂) ∉
          refLine a i₃

theorem areAdjacentRays_def (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i₁ : Fin 3) (d₁ : Bool)
    (i₂ : Fin 3) (d₂ : Bool) :
    AreAdjacentRays a i₁ d₁ i₂ d₂ ↔
      IsActiveRefLine a i₁ ∧ IsActiveRefLine a i₂ ∧ i₁ ≠ i₂ ∧
        ∀ i₃ : Fin 3, IsActiveRefLine a i₃ → i₃ ≠ i₁ → i₃ ≠ i₂ →
          ∀ t₁ t₂ : ℝ, 0 < t₁ → 0 < t₂ →
            a + t₁ • (signReal d₁ • refDirection a i₁) + t₂ • (signReal d₂ • refDirection a i₂) ∉
              refLine a i₃ := Iff.rfl

theorem areAdjacentRays_symm {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {i₁ : Fin 3} {d₁ : Bool}
    {i₂ : Fin 3} {d₂ : Bool} (h : AreAdjacentRays a i₁ d₁ i₂ d₂) :
    AreAdjacentRays a i₂ d₂ i₁ d₁ := by
  refine ⟨h.2.1, h.1, h.2.2.1.symm, fun i₃ hi₃ h32 h31 t₂ t₁ ht₂ ht₁ ↦ ?_⟩
  rw [add_right_comm]
  exact h.2.2.2 i₃ hi₃ h31 h32 t₁ t₂ ht₁ ht₂

private lemma refLine_add_neg_iff {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    {i : Fin 3} {v : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hv2 : v 2 = 0) :
    a + v ∈ refLine a i ↔ a - v ∈ refLine a i := by
  fin_cases i
  · simp [mem_refLine_zero_iff_of_z_eq_one ha2, hv2, ha2]
  · simp [mem_refLine_one_iff_of_z_eq_one ha2, hv2, ha2]
  · simp only [Fin.reduceFinMk, mem_refLine_two_iff, PiLp.add_apply, PiLp.sub_apply, hv2, ha2,
      add_zero, sub_zero, and_true]
    constructor <;> intro h <;> linarith

theorem areAdjacentRays_neg {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    {i₁ : Fin 3} {d₁ : Bool} {i₂ : Fin 3} {d₂ : Bool}
    (h : AreAdjacentRays a i₁ d₁ i₂ d₂) :
    AreAdjacentRays a i₁ (!d₁) i₂ (!d₂) := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun i₃ hi₃ h31 h32 t₁ t₂ ht₁ ht₂ hmem ↦ ?_⟩
  let v := t₁ • (signReal d₁ • refDirection a i₁) + t₂ • (signReal d₂ • refDirection a i₂)
  have hv2 : v 2 = 0 := by simp [v, refDirection_apply_two]
  have hmem_neg : a - v ∈ refLine a i₃ := by
    have hpt : a + t₁ • (signReal (!d₁) • refDirection a i₁) +
        t₂ • (signReal (!d₂) • refDirection a i₂) = a - v := by
      simp only [signReal_not, v]
      module
    rwa [hpt] at hmem
  have hmem_pos : a + v ∈ refLine a i₃ := (refLine_add_neg_iff ha2 hv2).mpr hmem_neg
  exact h.2.2.2 i₃ hi₃ h31 h32 t₁ t₂ ht₁ ht₂ (by simpa [v, add_assoc] using hmem_pos)

/-- Two rays `(i₁, d₁)` and `(i₂, d₂)` are anti-adjacent if `(i₁, d₁)` is adjacent to the
opposite ray `(i₂, !d₂)` on `ρ^{i₂}`. -/
def AreAntiAdjacentRays (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i₁ : Fin 3) (d₁ : Bool)
    (i₂ : Fin 3) (d₂ : Bool) : Prop :=
  AreAdjacentRays a i₁ d₁ i₂ (!d₂)

theorem areAntiAdjacentRays_def (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i₁ : Fin 3) (d₁ : Bool)
    (i₂ : Fin 3) (d₂ : Bool) :
    AreAntiAdjacentRays a i₁ d₁ i₂ d₂ ↔ AreAdjacentRays a i₁ d₁ i₂ (!d₂) := Iff.rfl

/-- Two finite vertices `v^{i₁ s₁}` and `v^{i₂ s₂}` are adjacent if they lie on adjacent active
rays and on the same side of `P^S`. -/
def AreAdjacentVertices (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ)
    (i₁ : Fin 3) (s₁ : Bool) (i₂ : Fin 3) (s₂ : Bool) : Prop :=
  IsFiniteVertex a A κ i₁ s₁ ∧ IsFiniteVertex a A κ i₂ s₂ ∧
    SameSideOfSlicePlane A (nonhorizontalVertex a A κ i₁ s₁) (nonhorizontalVertex a A κ i₂ s₂) ∧
    ∃ d₁ d₂ : Bool, AreAdjacentRays a i₁ d₁ i₂ d₂ ∧
      nonhorizontalVertex a A κ i₁ s₁ ∈ activeRay a i₁ d₁ ∧
      nonhorizontalVertex a A κ i₂ s₂ ∈ activeRay a i₂ d₂

theorem areAdjacentVertices_def (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ)
    (i₁ : Fin 3) (s₁ : Bool) (i₂ : Fin 3) (s₂ : Bool) :
    AreAdjacentVertices a A κ i₁ s₁ i₂ s₂ ↔
      IsFiniteVertex a A κ i₁ s₁ ∧ IsFiniteVertex a A κ i₂ s₂ ∧
        SameSideOfSlicePlane A
          (nonhorizontalVertex a A κ i₁ s₁) (nonhorizontalVertex a A κ i₂ s₂) ∧
        ∃ d₁ d₂ : Bool, AreAdjacentRays a i₁ d₁ i₂ d₂ ∧
          nonhorizontalVertex a A κ i₁ s₁ ∈ activeRay a i₁ d₁ ∧
          nonhorizontalVertex a A κ i₂ s₂ ∈ activeRay a i₂ d₂ := Iff.rfl

/-- Two finite vertices `v^{i₁ s₁}` and `v^{i₂ s₂}` are anti-adjacent if they lie on
anti-adjacent active rays and on opposite sides of `P^S`. -/
def AreAntiAdjacentVertices (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ)
    (i₁ : Fin 3) (s₁ : Bool) (i₂ : Fin 3) (s₂ : Bool) : Prop :=
  IsFiniteVertex a A κ i₁ s₁ ∧ IsFiniteVertex a A κ i₂ s₂ ∧
    OppositeSidesOfSlicePlane A
      (nonhorizontalVertex a A κ i₁ s₁) (nonhorizontalVertex a A κ i₂ s₂) ∧
    ∃ d₁ d₂ : Bool, AreAntiAdjacentRays a i₁ d₁ i₂ d₂ ∧
      nonhorizontalVertex a A κ i₁ s₁ ∈ activeRay a i₁ d₁ ∧
      nonhorizontalVertex a A κ i₂ s₂ ∈ activeRay a i₂ d₂

theorem areAntiAdjacentVertices_def (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ)
    (i₁ : Fin 3) (s₁ : Bool) (i₂ : Fin 3) (s₂ : Bool) :
    AreAntiAdjacentVertices a A κ i₁ s₁ i₂ s₂ ↔
      IsFiniteVertex a A κ i₁ s₁ ∧ IsFiniteVertex a A κ i₂ s₂ ∧
        OppositeSidesOfSlicePlane A
          (nonhorizontalVertex a A κ i₁ s₁) (nonhorizontalVertex a A κ i₂ s₂) ∧
        ∃ d₁ d₂ : Bool, AreAntiAdjacentRays a i₁ d₁ i₂ d₂ ∧
          nonhorizontalVertex a A κ i₁ s₁ ∈ activeRay a i₁ d₁ ∧
          nonhorizontalVertex a A κ i₂ s₂ ∈ activeRay a i₂ d₂ := Iff.rfl

/-- A finite vertex `v^{i₁ s₁}` on active ray `(i₁, d₁)` is adjacent to a vertex at infinity
on active ray `(j₂, d₂)` with associated non-crossing ray `closedRay v^{i₁ s₁} (d₂ • refDir j₂)`.
-/
def AreAdjacentToInfVertex (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ)
    (i₁ : Fin 3) (s₁ d₁ : Bool) (j₂ : Fin 3) (d₂ : Bool) : Prop :=
  IsFiniteVertex a A κ i₁ s₁ ∧ (∃ s₂ : Bool, IsInfiniteVertex a A κ j₂ s₂) ∧
    AreAdjacentRays a i₁ d₁ j₂ d₂ ∧
    nonhorizontalVertex a A κ i₁ s₁ ∈ activeRay a i₁ d₁ ∧
    Disjoint (closedRay (nonhorizontalVertex a A κ i₁ s₁)
      (signReal d₂ • refDirection a j₂)) (planeSliceLine A)

theorem areAdjacentToInfVertex_def (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ)
    (i₁ : Fin 3) (s₁ d₁ : Bool) (j₂ : Fin 3) (d₂ : Bool) :
    AreAdjacentToInfVertex a A κ i₁ s₁ d₁ j₂ d₂ ↔
      IsFiniteVertex a A κ i₁ s₁ ∧ (∃ s₂ : Bool, IsInfiniteVertex a A κ j₂ s₂) ∧
        AreAdjacentRays a i₁ d₁ j₂ d₂ ∧
        nonhorizontalVertex a A κ i₁ s₁ ∈ activeRay a i₁ d₁ ∧
        Disjoint (closedRay (nonhorizontalVertex a A κ i₁ s₁)
          (signReal d₂ • refDirection a j₂)) (planeSliceLine A) := Iff.rfl

theorem isActiveRefLine_of_hasActiveDistCoord {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) {k : Fin 3} (hk : HasActiveDistCoord a k) (i : Fin 3) :
    IsActiveRefLine a i ↔ i ≠ k := by
  rw [isActiveRefLine_of_z_eq_one_iff ha2]
  constructor
  · intro h; exact h k hk
  · intro hik m hm
    by_contra him
    subst him
    rcases (by fin_cases i <;> fin_cases k <;> simp_all [hasActiveDistCoord_def] : i = k) with
      rfl
    exact hik rfl

private lemma signBool_of_nonneg (r : ℝ) :
    ∃ (b : Bool) (t : ℝ), 0 ≤ t ∧ r = t * signReal b := by
  rcases le_total 0 r with hr | hr
  · exact ⟨true, r, hr, by simp⟩
  · exact ⟨false, -r, neg_nonneg.mpr hr, by simp⟩

private lemma abs_mul_signReal_of_nonneg {t : ℝ} (ht : 0 ≤ t) (d : Bool) :
    |t * signReal d| = t := by
  rw [abs_mul, abs_signReal, mul_one, abs_of_nonneg ht]

private lemma infDist_wedge_nonintermediate {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    {k : Fin 3} (hk : HasActiveDistCoord a k) (d₁ d₂ : Bool) (t₁ t₂ : ℝ)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    let i₁ := (otherCoords k).1
    let i₂ := (otherCoords k).2
    Metric.infDist
      (a + t₁ • (signReal d₁ • refDirection a i₁) + t₂ • (signReal d₂ • refDirection a i₂))
      (taxicabLine a) = t₁ + t₂ := by
  have ha_ne : a ≠ 0 := fun hz ↦ by simp [hz] at ha2
  have hdom := dominates_or_transitionallyDominates_of_hasActiveDistCoord hk
  fin_cases k
  · dsimp only [Fin.zero_eta, otherCoords_zero]
    have hres := infDist_taxicabLine_of_dominates_or_transitionallyDominates ha_ne
      (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
      hdom (a + t₁ • (signReal d₁ • refDirection a 1) + t₂ • (signReal d₂ • refDirection a 2))
    have ha0 : a 0 ≠ 0 := hres.1
    rw [hres.2.2.1]
    have hx0 : (a + t₁ • (signReal d₁ • refDirection a 1) +
        t₂ • (signReal d₂ • refDirection a 2)) 0 = (1 + t₂ * signReal d₂) * a 0 := by
      simp [PiLp.add_apply]; ring
    have hx1 : (a + t₁ • (signReal d₁ • refDirection a 1) +
        t₂ • (signReal d₂ • refDirection a 2)) 1 =
        (1 + t₂ * signReal d₂) * a 1 + t₁ * signReal d₁ := by
      simp [PiLp.add_apply]; ring
    have hx2 : (a + t₁ • (signReal d₁ • refDirection a 1) +
        t₂ • (signReal d₂ • refDirection a 2)) 2 = 1 := by
      simp [PiLp.add_apply, ha2]
    rw [hx0, hx1, hx2, ha2]
    have e1 : (1 + t₂ * signReal d₂) * a 1 + t₁ * signReal d₁ -
        a 1 / a 0 * ((1 + t₂ * signReal d₂) * a 0) = t₁ * signReal d₁ := by
      field_simp [ha0]; ring
    have e2 : 1 - 1 / a 0 * ((1 + t₂ * signReal d₂) * a 0) = -(t₂ * signReal d₂) := by
      field_simp [ha0]; ring
    rw [e1, e2, abs_neg, abs_mul_signReal_of_nonneg ht₁, abs_mul_signReal_of_nonneg ht₂]
  · dsimp only [Fin.mk_one, otherCoords_one]
    have hres := infDist_taxicabLine_of_dominates_or_transitionallyDominates ha_ne
      (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)
      hdom (a + t₁ • (signReal d₁ • refDirection a 0) + t₂ • (signReal d₂ • refDirection a 2))
    have ha1 : a 1 ≠ 0 := hres.1
    rw [hres.2.2.1]
    have hx0 : (a + t₁ • (signReal d₁ • refDirection a 0) +
        t₂ • (signReal d₂ • refDirection a 2)) 0 =
        (1 + t₂ * signReal d₂) * a 0 + t₁ * signReal d₁ := by
      simp [PiLp.add_apply]; ring
    have hx1 : (a + t₁ • (signReal d₁ • refDirection a 0) +
        t₂ • (signReal d₂ • refDirection a 2)) 1 = (1 + t₂ * signReal d₂) * a 1 := by
      simp [PiLp.add_apply]; ring
    have hx2 : (a + t₁ • (signReal d₁ • refDirection a 0) +
        t₂ • (signReal d₂ • refDirection a 2)) 2 = 1 := by
      simp [PiLp.add_apply, ha2]
    rw [hx0, hx1, hx2, ha2]
    have e1 : (1 + t₂ * signReal d₂) * a 0 + t₁ * signReal d₁ -
        a 0 / a 1 * ((1 + t₂ * signReal d₂) * a 1) = t₁ * signReal d₁ := by
      field_simp [ha1]; ring
    have e2 : 1 - 1 / a 1 * ((1 + t₂ * signReal d₂) * a 1) = -(t₂ * signReal d₂) := by
      field_simp [ha1]; ring
    rw [e1, e2, abs_neg, abs_mul_signReal_of_nonneg ht₁, abs_mul_signReal_of_nonneg ht₂]
  · dsimp only [Fin.reduceFinMk, otherCoords_two]
    have hres := infDist_taxicabLine_of_dominates_or_transitionallyDominates ha_ne
      (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1)
      hdom (a + t₁ • (signReal d₁ • refDirection a 0) + t₂ • (signReal d₂ • refDirection a 1))
    rw [hres.2.2.1]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_zero, refDirection_one,
      mkVec3_zero, mkVec3_one, mkVec3_two, mul_one, mul_zero, add_zero, ha2, div_one,
      add_sub_cancel_left]
    rw [abs_mul_signReal_of_nonneg ht₁, abs_mul_signReal_of_nonneg ht₂]

private lemma signReal_mul_pos_iff_div (e : Bool) {c : ℝ} (hc : c ≠ 0) :
    (0 < signReal e * c ↔ 0 < signReal e / c) ∧
    (signReal e * c < 0 ↔ signReal e / c < 0) := by
  have h : signReal e * c = (signReal e / c) * c ^ 2 := by field_simp [hc]
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  constructor
  · rw [h]
    constructor
    · intro hp; by_contra hle; push Not at hle
      linarith [mul_nonpos_of_nonpos_of_nonneg hle hc2.le]
    · intro hp; exact mul_pos hp hc2
  · rw [h]
    constructor
    · intro hn; by_contra hle; push Not at hle
      linarith [mul_nonneg hle hc2.le]
    · intro hn; exact mul_neg_of_neg_of_pos hn hc2

private lemma exists_pos_eq_of_same_sign {u v : ℝ} (h : 0 < u * v) :
    ∃ s₁ s₂ : ℝ, 0 < s₁ ∧ 0 < s₂ ∧ s₁ * u = s₂ * v := by
  rcases mul_pos_iff.mp h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact ⟨v, u, hv, hu, by ring⟩
  · exact ⟨-v, -u, neg_pos.mpr hv, neg_pos.mpr hu, by ring⟩

private lemma exists_pos_add_eq_zero_of_opp_sign {u v : ℝ} (h : u * v < 0) :
    ∃ s₁ s₂ : ℝ, 0 < s₁ ∧ 0 < s₂ ∧ s₁ * u + s₂ * v = 0 := by
  rcases mul_neg_iff.mp h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact ⟨-v, u, neg_pos.mpr hv, hu, by ring⟩
  · exact ⟨v, -u, hv, neg_pos.mpr hu, by ring⟩

theorem areAdjacentRays_intermediate_zero_one {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hi : IsIntermediateLine a) (d₁ d₂ : Bool) :
    AreAdjacentRays a 0 d₁ 1 d₂ ↔ (signReal d₁ * a 0) * (signReal d₂ * a 1) < 0 := by
  have ha_ne : ∀ m, a m ≠ 0 := all_ne_zero_of_no_dom_fin3 hi.2.1 hi.2.2
  have ha2_ne : a 2 ≠ 0 := ha_ne 2
  constructor
  · intro hadj
    have hnot := hadj.2.2.2 2 (isActiveRefLine_of_intermediate ha2_ne hi 2)
      (by decide) (by decide)
    by_contra hle
    push Not at hle
    have hpos_prod : 0 < (signReal d₁ / a 0) * (signReal d₂ / a 1) := by
      have hp : 0 < (signReal d₁ * a 0) * (signReal d₂ * a 1) :=
        lt_of_le_of_ne hle (mul_ne_zero (mul_ne_zero (signReal_ne_zero _) (ha_ne 0))
          (mul_ne_zero (signReal_ne_zero _) (ha_ne 1))).symm
      rcases mul_pos_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mul_pos ((signReal_mul_pos_iff_div d₁ (ha_ne 0)).1.mp h1)
          ((signReal_mul_pos_iff_div d₂ (ha_ne 1)).1.mp h2)
      · exact mul_pos_of_neg_of_neg ((signReal_mul_pos_iff_div d₁ (ha_ne 0)).2.mp h1)
          ((signReal_mul_pos_iff_div d₂ (ha_ne 1)).2.mp h2)
    obtain ⟨s₁, s₂, hs₁, hs₂, heq⟩ := exists_pos_eq_of_same_sign hpos_prod
    refine hnot s₁ s₂ hs₁ hs₂ ?_
    rw [mem_refLine_two_iff]
    refine ⟨?_, by simp [ha2]⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_zero, refDirection_one,
      mkVec3_zero, mkVec3_one, mul_one, mul_zero, add_zero]
    have hmul : a 1 * (s₁ * signReal d₁) = a 0 * (s₂ * signReal d₂) := by
      have hd := congrArg (fun z ↦ a 0 * a 1 * z) heq
      field_simp [ha_ne 0, ha_ne 1] at hd
      linarith
    linarith
  · intro hneg
    refine ⟨isActiveRefLine_of_intermediate ha2_ne hi 0,
      isActiveRefLine_of_intermediate ha2_ne hi 1, by decide, ?_⟩
    intro i₃ _ h30 h31 s₁ s₂ hs₁ hs₂ hmem
    have hi3 : i₃ = 2 := by fin_cases i₃ <;> simp_all
    subst hi3
    rw [mem_refLine_two_iff] at hmem
    have hcoord : a 1 * (s₁ * signReal d₁) = a 0 * (s₂ * signReal d₂) := by
      have h1 := hmem.1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_zero, refDirection_one,
        mkVec3_zero, mkVec3_one, mul_one, mul_zero, add_zero] at h1
      linarith
    have hneg_div : (signReal d₁ / a 0) * (signReal d₂ / a 1) < 0 := by
      rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mul_neg_of_pos_of_neg ((signReal_mul_pos_iff_div d₁ (ha_ne 0)).1.mp h1)
          ((signReal_mul_pos_iff_div d₂ (ha_ne 1)).2.mp h2)
      · exact mul_neg_of_neg_of_pos ((signReal_mul_pos_iff_div d₁ (ha_ne 0)).2.mp h1)
          ((signReal_mul_pos_iff_div d₂ (ha_ne 1)).1.mp h2)
    have hdiv : s₁ * (signReal d₁ / a 0) = s₂ * (signReal d₂ / a 1) := by
      field_simp [ha_ne 0, ha_ne 1]
      linarith
    have hprod : (s₁ * (signReal d₁ / a 0)) * (s₂ * (signReal d₂ / a 1)) < 0 := by
      have : (s₁ * (signReal d₁ / a 0)) * (s₂ * (signReal d₂ / a 1)) =
          (s₁ * s₂) * ((signReal d₁ / a 0) * (signReal d₂ / a 1)) := by ring
      rw [this]
      exact mul_neg_of_pos_of_neg (mul_pos hs₁ hs₂) hneg_div
    rw [hdiv] at hprod
    linarith [sq_nonneg (s₂ * (signReal d₂ / a 1))]

theorem areAdjacentRays_intermediate_zero_two {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hi : IsIntermediateLine a) (d₁ d₂ : Bool) :
    AreAdjacentRays a 0 d₁ 2 d₂ ↔ 0 < (signReal d₁ * a 0) * signReal d₂ := by
  have ha_ne : ∀ m, a m ≠ 0 := all_ne_zero_of_no_dom_fin3 hi.2.1 hi.2.2
  have ha2_ne : a 2 ≠ 0 := ha_ne 2
  constructor
  · intro hadj
    have hnot := hadj.2.2.2 1 (isActiveRefLine_of_intermediate ha2_ne hi 1)
      (by decide) (by decide)
    by_contra hle
    push Not at hle
    have hneg_div : (signReal d₁ / a 0) * signReal d₂ < 0 := by
      have hn : (signReal d₁ * a 0) * signReal d₂ < 0 :=
        lt_of_le_of_ne hle (mul_ne_zero (mul_ne_zero (signReal_ne_zero _) (ha_ne 0))
          (signReal_ne_zero _))
      rcases mul_neg_iff.mp hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mul_neg_of_pos_of_neg ((signReal_mul_pos_iff_div d₁ (ha_ne 0)).1.mp h1) h2
      · exact mul_neg_of_neg_of_pos ((signReal_mul_pos_iff_div d₁ (ha_ne 0)).2.mp h1) h2
    obtain ⟨s₁, s₂, hs₁, hs₂, heq⟩ := exists_pos_add_eq_zero_of_opp_sign hneg_div
    refine hnot s₁ s₂ hs₁ hs₂ ?_
    rw [mem_refLine_one_iff_of_z_eq_one ha2]
    refine ⟨?_, by simp [ha2]⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_zero, refDirection_two,
      mkVec3_zero, mul_one]
    have hmul : s₁ * signReal d₁ + s₂ * (signReal d₂ * a 0) = 0 := by
      have hd := congrArg (fun z ↦ a 0 * z) heq
      field_simp [ha_ne 0] at hd
      linarith
    linarith
  · intro hpos
    refine ⟨isActiveRefLine_of_intermediate ha2_ne hi 0,
      isActiveRefLine_of_intermediate ha2_ne hi 2, by decide, ?_⟩
    intro i₃ _ h30 h32 s₁ s₂ hs₁ hs₂ hmem
    have hi3 : i₃ = 1 := by fin_cases i₃ <;> simp_all
    subst hi3
    rw [mem_refLine_one_iff_of_z_eq_one ha2] at hmem
    have h0 := hmem.1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_zero, refDirection_two,
      mkVec3_zero, mul_one] at h0
    have hsum : s₁ * (signReal d₁ / a 0) + s₂ * signReal d₂ = 0 := by
      field_simp [ha_ne 0]
      linarith
    have hpos_div : 0 < (signReal d₁ / a 0) * signReal d₂ := by
      rcases mul_pos_iff.mp hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mul_pos ((signReal_mul_pos_iff_div d₁ (ha_ne 0)).1.mp h1) h2
      · exact mul_pos_of_neg_of_neg ((signReal_mul_pos_iff_div d₁ (ha_ne 0)).2.mp h1) h2
    rcases mul_pos_iff.mp hpos_div with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith [mul_pos hs₁ h1, mul_pos hs₂ h2]
    · linarith [mul_neg_of_pos_of_neg hs₁ h1, mul_neg_of_pos_of_neg hs₂ h2]

theorem areAdjacentRays_intermediate_one_two {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hi : IsIntermediateLine a) (d₁ d₂ : Bool) :
    AreAdjacentRays a 1 d₁ 2 d₂ ↔ 0 < (signReal d₁ * a 1) * signReal d₂ := by
  have ha_ne : ∀ m, a m ≠ 0 := all_ne_zero_of_no_dom_fin3 hi.2.1 hi.2.2
  have ha2_ne : a 2 ≠ 0 := ha_ne 2
  constructor
  · intro hadj
    have hnot := hadj.2.2.2 0 (isActiveRefLine_of_intermediate ha2_ne hi 0)
      (by decide) (by decide)
    by_contra hle
    push Not at hle
    have hneg_div : (signReal d₁ / a 1) * signReal d₂ < 0 := by
      have hn : (signReal d₁ * a 1) * signReal d₂ < 0 :=
        lt_of_le_of_ne hle (mul_ne_zero (mul_ne_zero (signReal_ne_zero _) (ha_ne 1))
          (signReal_ne_zero _))
      rcases mul_neg_iff.mp hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mul_neg_of_pos_of_neg ((signReal_mul_pos_iff_div d₁ (ha_ne 1)).1.mp h1) h2
      · exact mul_neg_of_neg_of_pos ((signReal_mul_pos_iff_div d₁ (ha_ne 1)).2.mp h1) h2
    obtain ⟨s₁, s₂, hs₁, hs₂, heq⟩ := exists_pos_add_eq_zero_of_opp_sign hneg_div
    refine hnot s₁ s₂ hs₁ hs₂ ?_
    rw [mem_refLine_zero_iff_of_z_eq_one ha2]
    refine ⟨?_, by simp [ha2]⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_one, refDirection_two,
      mkVec3_one, mul_one]
    have hmul : s₁ * signReal d₁ + s₂ * (signReal d₂ * a 1) = 0 := by
      have hd := congrArg (fun z ↦ a 1 * z) heq
      field_simp [ha_ne 1] at hd
      linarith
    linarith
  · intro hpos
    refine ⟨isActiveRefLine_of_intermediate ha2_ne hi 1,
      isActiveRefLine_of_intermediate ha2_ne hi 2, by decide, ?_⟩
    intro i₃ _ h31 h32 s₁ s₂ hs₁ hs₂ hmem
    have hi3 : i₃ = 0 := by fin_cases i₃ <;> simp_all
    subst hi3
    rw [mem_refLine_zero_iff_of_z_eq_one ha2] at hmem
    have h1 := hmem.1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_one, refDirection_two,
      mkVec3_one, mul_one] at h1
    have hsum : s₁ * (signReal d₁ / a 1) + s₂ * signReal d₂ = 0 := by
      field_simp [ha_ne 1]
      linarith
    have hpos_div : 0 < (signReal d₁ / a 1) * signReal d₂ := by
      rcases mul_pos_iff.mp hpos with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact mul_pos ((signReal_mul_pos_iff_div d₁ (ha_ne 1)).1.mp h1') h2'
      · exact mul_pos_of_neg_of_neg ((signReal_mul_pos_iff_div d₁ (ha_ne 1)).2.mp h1') h2'
    rcases mul_pos_iff.mp hpos_div with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · linarith [mul_pos hs₁ h1', mul_pos hs₂ h2']
    · linarith [mul_neg_of_pos_of_neg hs₁ h1', mul_neg_of_pos_of_neg hs₂ h2']

private lemma infDist_wedge_intermediate_zero_one {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hi : IsIntermediateLine a) (e₁ e₂ : Bool)
    (hneg : (signReal e₁ * a 0) * (signReal e₂ * a 1) < 0)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    Metric.infDist
      (a + s₁ • (signReal e₁ • refDirection a 0) + s₂ • (signReal e₂ • refDirection a 1))
      (taxicabLine a) = s₁ + s₂ := by
  have ha_ne : ∀ m, a m ≠ 0 := all_ne_zero_of_no_dom_fin3 hi.2.1 hi.2.2
  let z := a + s₁ • (signReal e₁ • refDirection a 0) + s₂ • (signReal e₂ • refDirection a 1)
  have hz0 : z 0 / a 0 = 1 + s₁ * (signReal e₁ / a 0) := by
    simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_zero,
      refDirection_one, mkVec3_zero, mul_one, mul_zero, add_zero]
    field_simp [ha_ne 0]
  have hz1 : z 1 / a 1 = 1 + s₂ * (signReal e₂ / a 1) := by
    simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_zero,
      refDirection_one, mkVec3_one, mul_zero, add_zero, mul_one]
    field_simp [ha_ne 1]
  have hz2 : z 2 / a 2 = 1 := by simp [z, PiLp.add_apply, ha2]
  have hzW : z ∈ lineDoubleWedge a 2 := by
    rw [mem_lineDoubleWedge_iff_between ha_ne 2]
    dsimp only [otherCoords_two]
    rw [hz0, hz1, hz2]
    rcases mul_neg_iff.mp hneg with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · have h1 := mul_nonneg hs₁ ((signReal_mul_pos_iff_div e₁ (ha_ne 0)).1.mp hp).le
      have h2 := mul_nonpos_of_nonneg_of_nonpos hs₂
        ((signReal_mul_pos_iff_div e₂ (ha_ne 1)).2.mp hn).le
      exact Or.inr ⟨by linarith, by linarith⟩
    · have h1 := mul_nonpos_of_nonneg_of_nonpos hs₁
        ((signReal_mul_pos_iff_div e₁ (ha_ne 0)).2.mp hn).le
      have h2 := mul_nonneg hs₂ ((signReal_mul_pos_iff_div e₂ (ha_ne 1)).1.mp hp).le
      exact Or.inl ⟨by linarith, by linarith⟩
  have hdist := (infDist_taxicabLine_of_mem_doubleWedge hi.2.1 hi.2.2
    (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1)
    hzW).2.2.1
  rw [hdist]
  have hx0 : z 0 - a 0 / a 2 * z 2 = s₁ * signReal e₁ := by simp [z, PiLp.add_apply, ha2]
  have hx1 : z 1 - a 1 / a 2 * z 2 = s₂ * signReal e₂ := by simp [z, PiLp.add_apply, ha2]
  rw [hx0, hx1, abs_mul_signReal_of_nonneg hs₁, abs_mul_signReal_of_nonneg hs₂]

private lemma infDist_wedge_intermediate_zero_two {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hi : IsIntermediateLine a) (e₁ e₂ : Bool) (hpos : 0 < (signReal e₁ * a 0) * signReal e₂)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    Metric.infDist
      (a + s₁ • (signReal e₁ • refDirection a 0) + s₂ • (signReal e₂ • refDirection a 2))
      (taxicabLine a) = s₁ + s₂ := by
  have ha_ne : ∀ m, a m ≠ 0 := all_ne_zero_of_no_dom_fin3 hi.2.1 hi.2.2
  let z := a + s₁ • (signReal e₁ • refDirection a 0) + s₂ • (signReal e₂ • refDirection a 2)
  have hz0 : z 0 / a 0 = 1 + s₁ * (signReal e₁ / a 0) + s₂ * signReal e₂ := by
    simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_zero,
      refDirection_two, mkVec3_zero, mul_one]
    field_simp [ha_ne 0]
  have hz1 : z 1 / a 1 = 1 + s₂ * signReal e₂ := by
    simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_zero,
      refDirection_two, mkVec3_one, mul_zero, add_zero]
    field_simp [ha_ne 1]
  have hz2 : z 2 / a 2 = 1 := by simp [z, PiLp.add_apply, ha2]
  have hzW : z ∈ lineDoubleWedge a 1 := by
    rw [mem_lineDoubleWedge_iff_between ha_ne 1]
    dsimp only [otherCoords_one]
    rw [hz0, hz1, hz2]
    rcases mul_pos_iff.mp hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hd1 := mul_nonneg hs₁ ((signReal_mul_pos_iff_div e₁ (ha_ne 0)).1.mp h1).le
      have hd2 := mul_nonneg hs₂ h2.le
      exact Or.inr ⟨by linarith, by linarith⟩
    · have hd1 := mul_nonpos_of_nonneg_of_nonpos hs₁
        ((signReal_mul_pos_iff_div e₁ (ha_ne 0)).2.mp h1).le
      have hd2 := mul_nonpos_of_nonneg_of_nonpos hs₂ h2.le
      exact Or.inl ⟨by linarith, by linarith⟩
  have hdist := (infDist_taxicabLine_of_mem_doubleWedge hi.2.1 hi.2.2
    (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)
    hzW).2.2.1
  rw [hdist]
  have hx0 : z 0 - a 0 / a 1 * z 1 = s₁ * signReal e₁ := by
    simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_zero,
      refDirection_two, mkVec3_zero, mkVec3_one, mul_one, mul_zero, add_zero]
    field_simp [ha_ne 1]; ring
  have hx2 : z 2 - a 2 / a 1 * z 1 = -(s₂ * signReal e₂) := by
    simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_zero,
      refDirection_two, mkVec3_one, mkVec3_two, mul_zero, add_zero, ha2]
    field_simp [ha_ne 1]; ring
  rw [hx0, hx2, abs_neg, abs_mul_signReal_of_nonneg hs₁, abs_mul_signReal_of_nonneg hs₂]

private lemma infDist_wedge_intermediate_one_two {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hi : IsIntermediateLine a) (e₁ e₂ : Bool) (hpos : 0 < (signReal e₁ * a 1) * signReal e₂)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    Metric.infDist
      (a + s₁ • (signReal e₁ • refDirection a 1) + s₂ • (signReal e₂ • refDirection a 2))
      (taxicabLine a) = s₁ + s₂ := by
  have ha_ne : ∀ m, a m ≠ 0 := all_ne_zero_of_no_dom_fin3 hi.2.1 hi.2.2
  let z := a + s₁ • (signReal e₁ • refDirection a 1) + s₂ • (signReal e₂ • refDirection a 2)
  have hz0 : z 0 / a 0 = 1 + s₂ * signReal e₂ := by
    simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_one,
      refDirection_two, mkVec3_zero, mul_zero, add_zero]
    field_simp [ha_ne 0]
  have hz1 : z 1 / a 1 = 1 + s₁ * (signReal e₁ / a 1) + s₂ * signReal e₂ := by
    simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_one,
      refDirection_two, mkVec3_one, mul_one]
    field_simp [ha_ne 1]
  have hz2 : z 2 / a 2 = 1 := by simp [z, PiLp.add_apply, ha2]
  have hzW : z ∈ lineDoubleWedge a 0 := by
    rw [mem_lineDoubleWedge_iff_between ha_ne 0]
    dsimp only [otherCoords_zero]
    rw [hz0, hz1, hz2]
    rcases mul_pos_iff.mp hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hd1 := mul_nonneg hs₁ ((signReal_mul_pos_iff_div e₁ (ha_ne 1)).1.mp h1).le
      have hd2 := mul_nonneg hs₂ h2.le
      exact Or.inr ⟨by linarith, by linarith⟩
    · have hd1 := mul_nonpos_of_nonneg_of_nonpos hs₁
        ((signReal_mul_pos_iff_div e₁ (ha_ne 1)).2.mp h1).le
      have hd2 := mul_nonpos_of_nonneg_of_nonpos hs₂ h2.le
      exact Or.inl ⟨by linarith, by linarith⟩
  have hdist := (infDist_taxicabLine_of_mem_doubleWedge hi.2.1 hi.2.2
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
    hzW).2.2.1
  rw [hdist]
  have hx1 : z 1 - a 1 / a 0 * z 0 = s₁ * signReal e₁ := by
    simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_one,
      refDirection_two, mkVec3_zero, mkVec3_one, mul_one, mul_zero, add_zero]
    field_simp [ha_ne 0]; ring
  have hx2 : z 2 - a 2 / a 0 * z 0 = -(s₂ * signReal e₂) := by
    simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_one,
      refDirection_two, mkVec3_zero, mkVec3_two, mul_zero, add_zero, ha2]
    field_simp [ha_ne 0]; ring
  rw [hx1, hx2, abs_neg, abs_mul_signReal_of_nonneg hs₁, abs_mul_signReal_of_nonneg hs₂]

private lemma infDist_wedge_intermediate {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hi : IsIntermediateLine a) {i₁ i₂ : Fin 3} {d₁ d₂ : Bool}
    (hadj : AreAdjacentRays a i₁ d₁ i₂ d₂) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    Metric.infDist
      (a + t₁ • (signReal d₁ • refDirection a i₁) + t₂ • (signReal d₂ • refDirection a i₂))
      (taxicabLine a) = t₁ + t₂ := by
  have hne := hadj.2.2.1
  fin_cases i₁ <;> fin_cases i₂ <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hadj hne ⊢
  · exact absurd rfl hne
  · exact infDist_wedge_intermediate_zero_one ha2 hi d₁ d₂
      ((areAdjacentRays_intermediate_zero_one ha2 hi d₁ d₂).mp hadj) ht₁ ht₂
  · exact infDist_wedge_intermediate_zero_two ha2 hi d₁ d₂
      ((areAdjacentRays_intermediate_zero_two ha2 hi d₁ d₂).mp hadj) ht₁ ht₂
  · rw [add_right_comm, add_comm t₁ t₂]
    exact infDist_wedge_intermediate_zero_one ha2 hi d₂ d₁
      ((areAdjacentRays_intermediate_zero_one ha2 hi d₂ d₁).mp (areAdjacentRays_symm hadj)) ht₂ ht₁
  · exact absurd rfl hne
  · exact infDist_wedge_intermediate_one_two ha2 hi d₁ d₂
      ((areAdjacentRays_intermediate_one_two ha2 hi d₁ d₂).mp hadj) ht₁ ht₂
  · rw [add_right_comm, add_comm t₁ t₂]
    exact infDist_wedge_intermediate_zero_two ha2 hi d₂ d₁
      ((areAdjacentRays_intermediate_zero_two ha2 hi d₂ d₁).mp (areAdjacentRays_symm hadj)) ht₂ ht₁
  · rw [add_right_comm, add_comm t₁ t₂]
    exact infDist_wedge_intermediate_one_two ha2 hi d₂ d₁
      ((areAdjacentRays_intermediate_one_two ha2 hi d₂ d₁).mp (areAdjacentRays_symm hadj)) ht₂ ht₁
  · exact absurd rfl hne

theorem infDist_activeWedge {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    {i₁ i₂ : Fin 3} {d₁ d₂ : Bool} (hadj : AreAdjacentRays a i₁ d₁ i₂ d₂)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    Metric.infDist
      (a + t₁ • (signReal d₁ • refDirection a i₁) + t₂ • (signReal d₂ • refDirection a i₂))
      (taxicabLine a) = t₁ + t₂ := by
  have ha_ne : a ≠ 0 := fun hz ↦ by simp [hz] at ha2
  by_cases hex : ∃ k : Fin 3, HasActiveDistCoord a k
  · obtain ⟨k, hk⟩ := hex
    have hi1 : i₁ ≠ k := (isActiveRefLine_of_hasActiveDistCoord ha2 hk i₁).mp hadj.1
    have hi2 : i₂ ≠ k := (isActiveRefLine_of_hasActiveDistCoord ha2 hk i₂).mp hadj.2.1
    have hne : i₁ ≠ i₂ := hadj.2.2.1
    fin_cases k <;> fin_cases i₁ <;> fin_cases i₂ <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk hi1 hi2 hne ⊢
    all_goals first
      | exact absurd rfl hi1
      | exact absurd rfl hi2
      | exact absurd rfl hne
      | exact infDist_wedge_nonintermediate ha2 hk d₁ d₂ t₁ t₂ ht₁ ht₂
      | (rw [add_right_comm, add_comm t₁ t₂];
          exact infDist_wedge_nonintermediate ha2 hk d₂ d₁ t₂ t₁ ht₂ ht₁)
  · push Not at hex
    exact infDist_wedge_intermediate ha2 ((not_hasActiveDistCoord_iff ha_ne).mp hex) hadj ht₁ ht₂

theorem infDist_activeRay {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    {i₁ i₂ : Fin 3} {d₁ d₂ : Bool} (hadj : AreAdjacentRays a i₁ d₁ i₂ d₂)
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    Metric.infDist (a + t₁ • (signReal d₁ • refDirection a i₁)) (taxicabLine a) = t₁ := by
  have h := infDist_activeWedge ha2 hadj ht₁ le_rfl
  simpa using h

theorem areAdjacentRays_of_nonintermediate {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    {k : Fin 3} (hk : HasActiveDistCoord a k) (d₁ d₂ : Bool) :
    AreAdjacentRays a (otherCoords k).1 d₁ (otherCoords k).2 d₂ := by
  obtain ⟨hk1, hk2, h12⟩ := otherCoords_ne k
  refine ⟨(isActiveRefLine_of_hasActiveDistCoord ha2 hk _).mpr hk1.symm,
    (isActiveRefLine_of_hasActiveDistCoord ha2 hk _).mpr hk2.symm, h12, ?_⟩
  intro i₃ hi₃ h31 h32
  have hi3k : i₃ ≠ k := (isActiveRefLine_of_hasActiveDistCoord ha2 hk i₃).mp hi₃
  fin_cases k <;> fin_cases i₃ <;> simp_all [otherCoords_zero, otherCoords_one, otherCoords_two]

private lemma choose_sign_for_prod (c : ℝ) (hc : c ≠ 0) (pos : Bool) :
    ∃ d : Bool, (pos = true → 0 < signReal d * c) ∧ (pos = false → signReal d * c < 0) := by
  rcases lt_or_gt_of_ne hc with hlt | hgt
  · cases pos
    · exact ⟨true, by simp, fun _ ↦ by simpa using hlt⟩
    · exact ⟨false, fun _ ↦ by simpa using neg_pos.mpr hlt, by simp⟩
  · cases pos
    · exact ⟨false, by simp, fun _ ↦ by simpa using neg_neg_of_pos hgt⟩
    · exact ⟨true, fun _ ↦ by simpa using hgt, by simp⟩

private lemma wedge_pt_01 {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1) (hx2 : x 2 = 1)
    (ha0 : a 0 ≠ 0) (ha1 : a 1 ≠ 0) (d₀ d₁ : Bool) :
    x = a + ((x 0 / a 0 - 1) * a 0 * signReal d₀) • (signReal d₀ • refDirection a 0) +
      ((x 1 / a 1 - 1) * a 1 * signReal d₁) • (signReal d₁ • refDirection a 1) := by
  ext m
  fin_cases m
  · dsimp only [Fin.zero_eta]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_zero, refDirection_one,
      mkVec3_zero, mul_one, mul_zero, add_zero]
    rw [mul_assoc, signReal_mul_self, mul_one]
    field_simp [ha0]; ring
  · dsimp only [Fin.mk_one]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_zero, refDirection_one,
      mkVec3_one, mul_zero, add_zero, mul_one]
    rw [mul_assoc, signReal_mul_self, mul_one]
    field_simp [ha1]; ring
  · dsimp only [Fin.reduceFinMk]; simp [ha2, hx2]

private lemma wedge_pt_02 {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1) (hx2 : x 2 = 1)
    (ha0 : a 0 ≠ 0) (ha1 : a 1 ≠ 0) (d₀ s₂ : Bool) :
    let y₀ := x 0 / a 0 - 1
    let y₁ := x 1 / a 1 - 1
    x = a + ((y₀ - y₁) * a 0 * signReal d₀) • (signReal d₀ • refDirection a 0) +
      (y₁ * signReal s₂) • (signReal s₂ • refDirection a 2) := by
  intro y₀ y₁
  have hsd := signReal_mul_self d₀
  have hss := signReal_mul_self s₂
  ext m
  fin_cases m
  · dsimp only [Fin.zero_eta]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_zero, refDirection_two,
      mkVec3_zero, mul_one]
    have h1 : (y₀ - y₁) * a 0 * signReal d₀ * signReal d₀ = (y₀ - y₁) * a 0 := by
      rw [mul_assoc, hsd, mul_one]
    have h2 : y₁ * signReal s₂ * (signReal s₂ * a 0) = y₁ * a 0 := by
      calc y₁ * signReal s₂ * (signReal s₂ * a 0)
        _ = y₁ * (signReal s₂ * signReal s₂) * a 0 := by ring
        _ = y₁ * a 0 := by rw [hss, mul_one]
    rw [h1, h2]
    dsimp [y₀, y₁]; field_simp [ha0, ha1]; ring
  · dsimp only [Fin.mk_one]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_zero, refDirection_two,
      mkVec3_one, mul_zero, add_zero]
    have h2 : y₁ * signReal s₂ * (signReal s₂ * a 1) = y₁ * a 1 := by
      calc y₁ * signReal s₂ * (signReal s₂ * a 1)
        _ = y₁ * (signReal s₂ * signReal s₂) * a 1 := by ring
        _ = y₁ * a 1 := by rw [hss, mul_one]
    rw [h2]
    dsimp [y₁]; field_simp [ha1]; ring
  · dsimp only [Fin.reduceFinMk]; simp [ha2, hx2]

private lemma wedge_pt_12 {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1) (hx2 : x 2 = 1)
    (ha0 : a 0 ≠ 0) (ha1 : a 1 ≠ 0) (d₁ s₂ : Bool) :
    let y₀ := x 0 / a 0 - 1
    let y₁ := x 1 / a 1 - 1
    x = a + ((y₁ - y₀) * a 1 * signReal d₁) • (signReal d₁ • refDirection a 1) +
      (y₀ * signReal s₂) • (signReal s₂ • refDirection a 2) := by
  intro y₀ y₁
  have hsd := signReal_mul_self d₁
  have hss := signReal_mul_self s₂
  ext m
  fin_cases m
  · dsimp only [Fin.zero_eta]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_one, refDirection_two,
      mkVec3_zero, mul_zero, add_zero]
    have h2 : y₀ * signReal s₂ * (signReal s₂ * a 0) = y₀ * a 0 := by
      calc y₀ * signReal s₂ * (signReal s₂ * a 0)
        _ = y₀ * (signReal s₂ * signReal s₂) * a 0 := by ring
        _ = y₀ * a 0 := by rw [hss, mul_one]
    rw [h2]
    dsimp [y₀]; field_simp [ha0]; ring
  · dsimp only [Fin.mk_one]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_one, refDirection_two,
      mkVec3_one, mul_one]
    have h1 : (y₁ - y₀) * a 1 * signReal d₁ * signReal d₁ = (y₁ - y₀) * a 1 := by
      rw [mul_assoc, hsd, mul_one]
    have h2 : y₀ * signReal s₂ * (signReal s₂ * a 1) = y₀ * a 1 := by
      calc y₀ * signReal s₂ * (signReal s₂ * a 1)
        _ = y₀ * (signReal s₂ * signReal s₂) * a 1 := by ring
        _ = y₀ * a 1 := by rw [hss, mul_one]
    rw [h1, h2]
    dsimp [y₀, y₁]; field_simp [ha0, ha1]; ring
  · dsimp only [Fin.reduceFinMk]; simp [ha2, hx2]

private lemma exists_activeWedge_intermediate {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hi : IsIntermediateLine a) (hx : x ∈ slicingPlane) :
    ∃ (i₁ i₂ : Fin 3) (d₁ d₂ : Bool), AreAdjacentRays a i₁ d₁ i₂ d₂ ∧
      x ∈ activeWedge a i₁ d₁ i₂ d₂ := by
  have ha_all : ∀ m, a m ≠ 0 := all_ne_zero_of_no_dom_fin3 hi.2.1 hi.2.2
  have ha0 : a 0 ≠ 0 := ha_all 0
  have ha1 : a 1 ≠ 0 := ha_all 1
  have hx2 : x 2 = 1 := mem_slicingPlane_iff.mp hx
  let y₀ := x 0 / a 0 - 1
  let y₁ := x 1 / a 1 - 1
  rcases le_total 0 y₀ with hy0p | hy0n <;> rcases le_total 0 y₁ with hy1p | hy1n
  · rcases le_total y₁ y₀ with hy10 | hy01
    · obtain ⟨d₀, hd₀, _⟩ := choose_sign_for_prod (a 0) ha0 true
      have hd₀pos := hd₀ rfl
      refine ⟨0, 2, d₀, true,
        (areAdjacentRays_intermediate_zero_two ha2 hi d₀ true).mpr (by simpa using hd₀pos),
        (y₀ - y₁) * a 0 * signReal d₀, y₁ * signReal true,
        by have := mul_nonneg (sub_nonneg.mpr hy10) hd₀pos.le; linarith, by simpa using hy1p,
        wedge_pt_02 ha2 hx2 ha0 ha1 d₀ true⟩
    · obtain ⟨d₁, hd₁, _⟩ := choose_sign_for_prod (a 1) ha1 true
      have hd₁pos := hd₁ rfl
      refine ⟨1, 2, d₁, true,
        (areAdjacentRays_intermediate_one_two ha2 hi d₁ true).mpr (by simpa using hd₁pos),
        (y₁ - y₀) * a 1 * signReal d₁, y₀ * signReal true,
        by have := mul_nonneg (sub_nonneg.mpr hy01) hd₁pos.le; linarith, by simpa using hy0p,
        wedge_pt_12 ha2 hx2 ha0 ha1 d₁ true⟩
  · obtain ⟨d₀, hd₀, _⟩ := choose_sign_for_prod (a 0) ha0 true
    obtain ⟨d₁, _, hd₁⟩ := choose_sign_for_prod (a 1) ha1 false
    have hd₀pos := hd₀ rfl
    have hd₁neg := hd₁ rfl
    refine ⟨0, 1, d₀, d₁,
      (areAdjacentRays_intermediate_zero_one ha2 hi d₀ d₁).mpr
        (mul_neg_of_pos_of_neg hd₀pos hd₁neg),
      y₀ * a 0 * signReal d₀, y₁ * a 1 * signReal d₁,
      by have := mul_nonneg hy0p hd₀pos.le; linarith,
      by have := mul_nonneg_of_nonpos_of_nonpos hy1n hd₁neg.le; linarith,
      wedge_pt_01 ha2 hx2 ha0 ha1 d₀ d₁⟩
  · obtain ⟨d₀, _, hd₀⟩ := choose_sign_for_prod (a 0) ha0 false
    obtain ⟨d₁, hd₁, _⟩ := choose_sign_for_prod (a 1) ha1 true
    have hd₀neg := hd₀ rfl
    have hd₁pos := hd₁ rfl
    refine ⟨0, 1, d₀, d₁,
      (areAdjacentRays_intermediate_zero_one ha2 hi d₀ d₁).mpr
        (mul_neg_of_neg_of_pos hd₀neg hd₁pos),
      y₀ * a 0 * signReal d₀, y₁ * a 1 * signReal d₁,
      by have := mul_nonneg_of_nonpos_of_nonpos hy0n hd₀neg.le; linarith,
      by have := mul_nonneg hy1p hd₁pos.le; linarith,
      wedge_pt_01 ha2 hx2 ha0 ha1 d₀ d₁⟩
  · rcases le_total y₀ y₁ with hy01 | hy10
    · obtain ⟨d₀, _, hd₀⟩ := choose_sign_for_prod (a 0) ha0 false
      have hd₀neg := hd₀ rfl
      refine ⟨0, 2, d₀, false,
        (areAdjacentRays_intermediate_zero_two ha2 hi d₀ false).mpr
          (mul_pos_of_neg_of_neg hd₀neg (by norm_num)),
        (y₀ - y₁) * a 0 * signReal d₀, y₁ * signReal false,
        by have := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy01) hd₀neg.le; linarith,
        by simpa using neg_nonneg.mpr hy1n, wedge_pt_02 ha2 hx2 ha0 ha1 d₀ false⟩
    · obtain ⟨d₁, _, hd₁⟩ := choose_sign_for_prod (a 1) ha1 false
      have hd₁neg := hd₁ rfl
      refine ⟨1, 2, d₁, false,
        (areAdjacentRays_intermediate_one_two ha2 hi d₁ false).mpr
          (mul_pos_of_neg_of_neg hd₁neg (by norm_num)),
        (y₁ - y₀) * a 1 * signReal d₁, y₀ * signReal false,
        by have := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy10) hd₁neg.le; linarith,
        by simpa using neg_nonneg.mpr hy0n, wedge_pt_12 ha2 hx2 ha0 ha1 d₁ false⟩

theorem exists_activeWedge_mem_of_mem_slicingPlane {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hx : x ∈ slicingPlane) :
    ∃ (i₁ i₂ : Fin 3) (d₁ d₂ : Bool), AreAdjacentRays a i₁ d₁ i₂ d₂ ∧
      x ∈ activeWedge a i₁ d₁ i₂ d₂ := by
  have ha_ne : a ≠ 0 := fun hz ↦ by simp [hz] at ha2
  have hx2 : x 2 = 1 := mem_slicingPlane_iff.mp hx
  by_cases hex : ∃ k : Fin 3, HasActiveDistCoord a k
  · obtain ⟨k, hk⟩ := hex
    have hdom := dominates_or_transitionallyDominates_of_hasActiveDistCoord hk
    have ha_fun : (fun m : Fin 3 ↦ a m) ≠ 0 := fun hf ↦ ha_ne (by ext m; exact congrFun hf m)
    have hadj : ∀ d₁ d₂, AreAdjacentRays a (otherCoords k).1 d₁ (otherCoords k).2 d₂ :=
      fun d₁ d₂ ↦ areAdjacentRays_of_nonintermediate ha2 hk d₁ d₂
    fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hdom hadj
    · have ha0 : a 0 ≠ 0 := hdom.elim ne_zero_of_dominates
        (ne_zero_of_transitionallyDominates ha_fun)
      obtain ⟨d₁, t₁, ht₁, he₁⟩ := signBool_of_nonneg (x 1 - a 1 * (x 0 / a 0))
      obtain ⟨d₂, t₂, ht₂, he₂⟩ := signBool_of_nonneg (x 0 / a 0 - 1)
      refine ⟨1, 2, d₁, d₂, hadj d₁ d₂, t₁, t₂, ht₁, ht₂, ?_⟩
      ext m; fin_cases m
      · dsimp only [Fin.zero_eta]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_one,
          refDirection_two, mkVec3_zero, mul_zero, add_zero]
        rw [← mul_assoc, ← he₂]; field_simp [ha0]; ring
      · dsimp only [Fin.mk_one]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_one,
          refDirection_two, mkVec3_one, mul_one]
        rw [← he₁, ← mul_assoc, ← he₂]; field_simp [ha0]; ring
      · dsimp only [Fin.reduceFinMk]; simp [ha2, hx2]
    · have ha1 : a 1 ≠ 0 := hdom.elim ne_zero_of_dominates
        (ne_zero_of_transitionallyDominates ha_fun)
      obtain ⟨d₁, t₁, ht₁, he₁⟩ := signBool_of_nonneg (x 0 - a 0 * (x 1 / a 1))
      obtain ⟨d₂, t₂, ht₂, he₂⟩ := signBool_of_nonneg (x 1 / a 1 - 1)
      refine ⟨0, 2, d₁, d₂, hadj d₁ d₂, t₁, t₂, ht₁, ht₂, ?_⟩
      ext m; fin_cases m
      · dsimp only [Fin.zero_eta]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_zero,
          refDirection_two, mkVec3_zero, mul_one]
        rw [← he₁, ← mul_assoc, ← he₂]; field_simp [ha1]; ring
      · dsimp only [Fin.mk_one]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_zero,
          refDirection_two, mkVec3_one, mul_zero, add_zero]
        rw [← mul_assoc, ← he₂]; field_simp [ha1]; ring
      · dsimp only [Fin.reduceFinMk]; simp [ha2, hx2]
    · obtain ⟨d₁, t₁, ht₁, he₁⟩ := signBool_of_nonneg (x 0 - a 0)
      obtain ⟨d₂, t₂, ht₂, he₂⟩ := signBool_of_nonneg (x 1 - a 1)
      refine ⟨0, 1, d₁, d₂, hadj d₁ d₂, t₁, t₂, ht₁, ht₂, ?_⟩
      ext m; fin_cases m <;> simp [ha2, hx2, ← he₁, ← he₂]
  · push Not at hex
    exact exists_activeWedge_intermediate ha2 ((not_hasActiveDistCoord_iff ha_ne).mp hex) hx

theorem mem_activeRay_iff_param_pos {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    {i : Fin 3} (hact : IsActiveRefLine a i) (d : Bool) {c : ℝ} (hc : c ≠ 0) :
    a + c • refDirection a i ∈ activeRay a i d ↔ 0 < c * signReal d := by
  rw [activeRay_def, mem_closedRay_iff]
  have hdir : refDirection a i ≠ 0 := by
    fin_cases i
    · intro h; have := congrArg (· 0) h; simp at this
    · intro h; have := congrArg (· 1) h; simp at this
    · have ha01 := ne_zero_of_isActiveRefLine_two ha2 hact
      intro h
      exact ha01.elim
        (fun h0 ↦ h0 (by simpa using congrArg (· 0) h))
        (fun h1 ↦ h1 (by simpa using congrArg (· 1) h))
  have hcoord : ∃ m : Fin 3, refDirection a i m ≠ 0 := by
    by_contra hm; push Not at hm; exact hdir (by ext m; exact hm m)
  obtain ⟨m, hm⟩ := hcoord
  constructor
  · rintro ⟨t, ht, heq⟩
    have heqm : (a + c • refDirection a i) m =
        (a + t • (signReal d • refDirection a i)) m := congrArg (· m) heq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at heqm
    have hcm : c = t * signReal d := by
      have : (c - t * signReal d) * refDirection a i m = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hm)
    rw [hcm, mul_assoc, signReal_mul_self, mul_one]
    exact lt_of_le_of_ne ht fun hz ↦ hc (by simpa [← hz] using hcm)
  · intro hpos
    refine ⟨c * signReal d, hpos.le, ?_⟩
    rw [smul_smul, mul_assoc, signReal_mul_self, mul_one]


end ActiveWedges

section ConicTypes

/-- A conic section (subset of `ℝ³`) is an ellipse if it is bounded. -/
def IsEllipseSection (T : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) : Prop :=
  Bornology.IsBounded T

theorem isEllipseSection_def (T : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) :
    IsEllipseSection T ↔ Bornology.IsBounded T := Iff.rfl

/-- A conic section (subset of `ℝ³`) is a parabola if it is unbounded and connected (has a single
connected component). -/
def IsParabolaSection (T : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) : Prop :=
  ¬ Bornology.IsBounded T ∧ IsConnected T

theorem isParabolaSection_def (T : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) :
    IsParabolaSection T ↔ ¬ Bornology.IsBounded T ∧ IsConnected T := Iff.rfl

/-- A conic section (subset of `ℝ³`) is a hyperbola if it is unbounded and has exactly two
connected components. -/
def IsHyperbolaSection (T : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) : Prop :=
  ¬ Bornology.IsBounded T ∧ Nonempty (ConnectedComponents T ≃ Fin 2)

theorem isHyperbolaSection_def (T : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) :
    IsHyperbolaSection T ↔ ¬ Bornology.IsBounded T ∧ Nonempty (ConnectedComponents T ≃ Fin 2) :=
  Iff.rfl

/-- Connectedness of a subset is equivalent to having a single connected component. -/
theorem isConnected_iff_nonempty_connectedComponents_equiv_fin1 {X : Type*} [TopologicalSpace X]
    {T : Set X} :
    IsConnected T ↔ Nonempty (ConnectedComponents T ≃ Fin 1) := by
  constructor
  · intro hT
    have : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT
    refine ⟨⟨fun _ ↦ 0,
      fun _ ↦ ConnectedComponents.mk ⟨hT.nonempty.some, hT.nonempty.some_mem⟩,
      fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩⟩
  · rintro ⟨e⟩
    have : Nonempty (ConnectedComponents T) := ⟨e.symm 0⟩
    have hne : Nonempty T := ConnectedComponents.nonempty_iff_nonempty.mp inferInstance
    have hsub : Subsingleton (ConnectedComponents T) := e.subsingleton
    have hpre : PreconnectedSpace T := by
      refine ⟨?_⟩
      rw [isPreconnected_iff_subset_of_disjoint_closed]
      intro u v hu hv huv hdisj
      by_contra hnot
      rw [not_or] at hnot
      obtain ⟨x, -, hxu⟩ := Set.not_subset.mp hnot.1
      obtain ⟨y, -, hyv⟩ := Set.not_subset.mp hnot.2
      have hxv : x ∈ v := (huv trivial).resolve_left hxu
      have hyu : y ∈ u := (huv trivial).resolve_right hyv
      have hxy : connectedComponent x = connectedComponent y :=
        ConnectedComponents.coe_eq_coe.mp (Subsingleton.elim _ _)
      have hyx : y ∈ connectedComponent x := by
        rw [hxy]; exact mem_connectedComponent
      have hconn_x : IsPreconnected (connectedComponent x) := isPreconnected_connectedComponent
      rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hconn_x) u v hu hv
          (fun z _ ↦ huv trivial)
          (Set.eq_empty_of_subset_empty (by
            rintro z ⟨-, hzu, hzv⟩
            have hz : z ∈ Set.univ ∩ (u ∩ v) := ⟨trivial, hzu, hzv⟩
            rw [hdisj] at hz
            exact hz)) with hsubu | hsubv
      · exact hxu (hsubu mem_connectedComponent)
      · exact hyv (hsubv hyx)
    have : ConnectedSpace T := { toPreconnectedSpace := hpre, toNonempty := hne }
    exact isConnected_iff_connectedSpace.mpr inferInstance

/-- If `T = C₁ ∪ C₂` where `C₁` and `C₂` are connected sets separated by disjoint open sets
`U₁, U₂`, then `T` has exactly two connected components. -/
theorem nonempty_connectedComponents_equiv_fin2_of_union {X : Type*} [TopologicalSpace X]
    {T C₁ C₂ : Set X} (hU : T = C₁ ∪ C₂) (hC₁ : IsConnected C₁) (hC₂ : IsConnected C₂)
    (hsep : ∃ U₁ U₂ : Set X, IsOpen U₁ ∧ IsOpen U₂ ∧ C₁ ⊆ U₁ ∧ C₂ ⊆ U₂ ∧ Disjoint U₁ U₂) :
    Nonempty (ConnectedComponents T ≃ Fin 2) := by
  classical
  obtain ⟨U₁, U₂, hU₁, hU₂, hC₁U₁, hC₂U₂, hdisj⟩ := hsep
  obtain ⟨p₁, hp₁⟩ := hC₁.nonempty
  obtain ⟨p₂, hp₂⟩ := hC₂.nonempty
  have hC₁T : C₁ ⊆ T := by rw [hU]; exact Set.subset_union_left
  have hC₂T : C₂ ⊆ T := by rw [hU]; exact Set.subset_union_right
  let q₁ : T := ⟨p₁, hC₁T hp₁⟩
  let q₂ : T := ⟨p₂, hC₂T hp₂⟩
  have hsub1 : IsPreconnected ((Subtype.val : T → X) ⁻¹' C₁) := by
    rw [Topology.IsInducing.subtypeVal.isPreconnected_image.symm,
      Subtype.image_preimage_coe, Set.inter_eq_right.mpr hC₁T]
    exact hC₁.isPreconnected
  have hsub2 : IsPreconnected ((Subtype.val : T → X) ⁻¹' C₂) := by
    rw [Topology.IsInducing.subtypeVal.isPreconnected_image.symm,
      Subtype.image_preimage_coe, Set.inter_eq_right.mpr hC₂T]
    exact hC₂.isPreconnected
  let f : T → Fin 2 := fun x ↦ if x.1 ∈ U₁ then 0 else 1
  have hf_cont : Continuous f := by
    rw [continuous_discrete_rng]
    intro i
    fin_cases i
    · have heq : f ⁻¹' {(0 : Fin 2)} = (Subtype.val : T → X) ⁻¹' U₁ := by
        ext x; simp [f]
      exact heq ▸ hU₁.preimage continuous_subtype_val
    · have heq : f ⁻¹' {(1 : Fin 2)} = (Subtype.val : T → X) ⁻¹' U₂ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, f]
        have hx : x.1 ∈ C₁ ∨ x.1 ∈ C₂ := by simpa [hU] using x.2
        rcases hx with hx1 | hx2
        · have hxU1 : x.1 ∈ U₁ := hC₁U₁ hx1
          have hxU2 : x.1 ∉ U₂ := Set.disjoint_left.mp hdisj hxU1
          simp [hxU1, hxU2]
        · have hxU2 : x.1 ∈ U₂ := hC₂U₂ hx2
          have hxU1 : x.1 ∉ U₁ := Set.disjoint_right.mp hdisj hxU2
          simp [hxU1, hxU2]
      exact heq ▸ hU₂.preimage continuous_subtype_val
  have hcomp_eq : ∀ {x y : T}, connectedComponent x = connectedComponent y → f x = f y := by
    intro x y hxy
    have hy : y ∈ connectedComponent x := by
      rw [hxy]; exact mem_connectedComponent
    have hclopen : IsClopen (f ⁻¹' {f x}) := (isClopen_discrete {f x}).preimage hf_cont
    have hsub_fx : connectedComponent x ⊆ f ⁻¹' {f x} :=
      hclopen.connectedComponent_subset (Set.mem_preimage.mpr (Set.mem_singleton (f x)))
    exact (Set.mem_singleton_iff.mp (hsub_fx hy)).symm
  let toFun : ConnectedComponents T → Fin 2 :=
    Quotient.lift f (fun _ _ h ↦ hcomp_eq h)
  let invFun : Fin 2 → ConnectedComponents T := fun i ↦
    if i = 0 then ConnectedComponents.mk q₁ else ConnectedComponents.mk q₂
  have hleft : Function.LeftInverse invFun toFun := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    have hfx_eval : toFun (ConnectedComponents.mk x) = f x := rfl
    rw [hfx_eval]
    have hx : x.1 ∈ C₁ ∨ x.1 ∈ C₂ := by simpa [hU] using x.2
    rcases hx with hx1 | hx2
    · have hfx : f x = 0 := by simp [f, hC₁U₁ hx1]
      rw [hfx]
      simp only [invFun, ↓reduceIte]
      have hsub := hsub1.subset_connectedComponent (x := q₁) hp₁
      exact ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq (hsub hx1))
    · have hfx : f x = 1 := by simp [f, Set.disjoint_right.mp hdisj (hC₂U₂ hx2)]
      rw [hfx]
      simp only [invFun, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      have hsub := hsub2.subset_connectedComponent (x := q₂) hp₂
      exact ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq (hsub hx2))
  have hright : Function.RightInverse invFun toFun := by
    intro i
    fin_cases i
    · change f q₁ = 0
      simp [f, q₁, hC₁U₁ hp₁]
    · change f q₂ = 1
      simp [f, q₂, Set.disjoint_right.mp hdisj (hC₂U₂ hp₂)]
  exact ⟨⟨toFun, invFun, hleft, hright⟩⟩

end ConicTypes

end Papers.arxiv_2207_07865
