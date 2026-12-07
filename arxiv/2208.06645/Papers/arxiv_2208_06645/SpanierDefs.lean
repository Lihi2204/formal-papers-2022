module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John K. Aceti, Jeremy Brazas, "Elements of
   higher homotopy groups undetectable by polyhedral approximation", arXiv:2208.06645 (v2),
   https://arxiv.org/abs/2208.06645, DOI: https://doi.org/10.2140/pjm.2023.322.221. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06645.OpenCover
public import Papers.arxiv_2208_06645.StarRefinement
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Ball
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere
public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
public import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange

import all Papers.arxiv_2208_06645.StarRefinement
import TauCeti.Geometry.Sphere.LinearIsometry
import TauCeti.Topology.Homotopy.HomotopyGroup.Homotopy

/-!
# Pointed Simplex-Boundary Representations and Higher Spanier Group Definitions

Core carriers and definitions for Section 2.1 (line 234) and Section 3 (lines 276–332) of
Aceti–Brazas (`arXiv:2208.06645v2`):

- Pointed homeomorphisms between the standard simplex boundary
  `(|\partial \Delta_{n+1}|, \mathbf{o})` and the unit `n`-sphere `(S^n, d₀)`, representing
  elements of `π_n(X, x₀)` by pointed maps on `|\partial \Delta_{n+1}|` and extending
  null-homotopic boundary maps across `|\Delta_{n+1}|`.
- Path-conjugation isomorphisms `φ_α : π_n(X, y₀) ≃* π_n(X, x₀)` along paths `α : Path x₀ y₀`,
  path-conjugate subgroups `[α] * π_n(U)`, relative Spanier groups `π_n^{Sp}(𝒰, x₀)`, and absolute
  Spanier groups `π_n^{Sp}(X, x₀)`.
- Pointwise and global semilocal `π_n`-triviality and semilocal `n`-connectedness.

## Main declarations

- `Papers.arxiv_2208_06645.standardSimplex`,
  `Papers.arxiv_2208_06645.standardSimplexOrigin`,
  `Papers.arxiv_2208_06645.standardSuccSimplexBoundaryOrigin`,
  `Papers.arxiv_2208_06645.pointedSimplexBoundaryHomeomorphSphere`,
  `Papers.arxiv_2208_06645.simplexBoundaryGenLoop`,
  `Papers.arxiv_2208_06645.genLoopOfSimplexBoundaryMap`,
  `Papers.arxiv_2208_06645.exists_standardSimplex_extension_of_nullhomotopic`: standard simplex
  and boundary carriers, pointed sphere equivalence, and simplex disk extension.
- `Papers.arxiv_2208_06645.pathConjugateEquiv`,
  `Papers.arxiv_2208_06645.pathConjSubgroup`,
  `Papers.arxiv_2208_06645.relSpanierGroup`,
  `Papers.arxiv_2208_06645.spanierGroup`: path-conjugation isomorphism `φ_α` and higher Spanier
  subgroups.
- `Papers.arxiv_2208_06645.IsSemilocallyPiTrivialAt`,
  `Papers.arxiv_2208_06645.IsSemilocallyPiTrivial`,
  `Papers.arxiv_2208_06645.IsSemilocallyNConnectedAt`,
  `Papers.arxiv_2208_06645.IsSemilocallyNConnected`: semilocal `π_n`-triviality and semilocal
  `n`-connectedness.

## Source correspondence

- `Revised_arxiv_Spanier_Group_Manuscript.tex` (`arXiv:2208.06645v2`,
  Section 2.1, line 234; Section 3, lines 278–293 and 325–332).

## Formalization Notes

- In  item 2 (line 329), the text prints `every map S^k -> X, 0 <= k <= n is
  null-homotopic in X` in place of `every map S^k -> U, 0 <= k <= n is null-homotopic in X` (as
  confirmed by line 334 and line 395). `IsSemilocallyNConnectedAt` uses the intended domain `U`;
  the disproof of the literal `S^k -> X` reading on `S^1` is proved in `SpanierGroup.lean`.
-/

public section

noncomputable section

open Set TopologicalSpace AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped Topology Topology.Homotopy unitInterval

universe u v

namespace Papers.arxiv_2208_06645

/-! ### Standard simplex, boundary sphere, and homotopy group representations -/

/-- The standard `d`-simplex `\Delta_d` as the complete abstract simplicial complex on
`Fin (d + 1)`. -/
abbrev standardSimplex (d : ℕ) : AbstractSimplicialComplex (Fin (d + 1)) :=
  ⊤

/-- The distinguished base vertex `\mathbf{o}` (`0`) of `|\Delta_d|`. -/
def standardSimplexOrigin (d : ℕ) : Realization (standardSimplex d) :=
  vertex (standardSimplex d) 0

/-- The distinguished base vertex `\mathbf{o}` (`0`) of `|\partial \Delta_{n+1}|`. -/
def standardSuccSimplexBoundaryOrigin (n : ℕ) : Realization (standardSuccSimplexBoundary n) :=
  vertex (standardSuccSimplexBoundary n) 0

/-- The canonical inclusion `|\partial \Delta_{n+1}| \to |\Delta_{n+1}|` sends `\mathbf{o}` to
`\mathbf{o}`. -/
@[simp]
theorem realizationContinuousMap_boundary_origin (n : ℕ) :
    realizationContinuousMap (le_top : standardSuccSimplexBoundary n ≤ standardSimplex (n + 1))
        (standardSuccSimplexBoundaryOrigin n) =
      standardSimplexOrigin (n + 1) := by
  simp [standardSuccSimplexBoundaryOrigin, standardSimplexOrigin, realizationContinuousMap_apply,
    realizationMap_vertex]

private theorem exists_sphereHomeomorph_map_eq (n : ℕ)
    (u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ∃ e : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      e u = v := by
  obtain ⟨L, hL⟩ :=
    MulAction.exists_smul_eq (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      u v
  refine ⟨L.unitSphereIsometryEquiv.toHomeomorph, ?_⟩
  simpa [LinearIsometryEquiv.unitSphereIsometryEquiv_apply_eq_smul] using hL

/-- A pointed homeomorphism `(|\partial \Delta_{n+1}|, \mathbf{o}) \simeq_t (S^n, d₀)` sending
`standardSuccSimplexBoundaryOrigin n` to `TauCeti.sphereNorthPole n`. -/
def pointedSimplexBoundaryHomeomorphSphere (n : ℕ) :
    Realization (standardSuccSimplexBoundary n) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  let e₀ := realizationStandardSuccSimplexBoundaryHomeomorphSphere n
  let rot := Classical.choose
    (exists_sphereHomeomorph_map_eq n (e₀ (standardSuccSimplexBoundaryOrigin n))
      (TauCeti.sphereNorthPole n))
  e₀.trans rot

@[simp]
theorem pointedSimplexBoundaryHomeomorphSphere_origin (n : ℕ) :
    pointedSimplexBoundaryHomeomorphSphere n (standardSuccSimplexBoundaryOrigin n) =
      TauCeti.sphereNorthPole n := by
  dsimp [pointedSimplexBoundaryHomeomorphSphere]
  exact Classical.choose_spec
    (exists_sphereHomeomorph_map_eq n
      (realizationStandardSuccSimplexBoundaryHomeomorphSphere n
        (standardSuccSimplexBoundaryOrigin n))
      (TauCeti.sphereNorthPole n))

@[simp]
theorem pointedSimplexBoundaryHomeomorphSphere_symm_northPole (n : ℕ) :
    (pointedSimplexBoundaryHomeomorphSphere n).symm (TauCeti.sphereNorthPole n) =
      standardSuccSimplexBoundaryOrigin n :=
  (pointedSimplexBoundaryHomeomorphSphere n).symm_apply_eq.mpr
    (pointedSimplexBoundaryHomeomorphSphere_origin n).symm

/-- Universal `n`-loop on `(|\partial \Delta_{n+1}|, \mathbf{o})` (`n ≥ 1`) corresponding to the
inverse of `pointedSimplexBoundaryHomeomorphSphere n`. -/
def simplexBoundaryGenLoop (n : ℕ) [NeZero n] :
    Ω^ (Fin n) (Realization (standardSuccSimplexBoundary n))
      (standardSuccSimplexBoundaryOrigin n) :=
  (GenLoop.sphereEquiv n _ _).symm
    ⟨((pointedSimplexBoundaryHomeomorphSphere n).symm :
        C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          Realization (standardSuccSimplexBoundary n))),
      pointedSimplexBoundaryHomeomorphSphere_symm_northPole n⟩

@[simp]
theorem toSphere_simplexBoundaryGenLoop (n : ℕ) [NeZero n] :
    GenLoop.toSphere (simplexBoundaryGenLoop n) =
      ((pointedSimplexBoundaryHomeomorphSphere n).symm :
        C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          Realization (standardSuccSimplexBoundary n))) := by
  have heq := (GenLoop.sphereEquiv n (Realization (standardSuccSimplexBoundary n))
    (standardSuccSimplexBoundaryOrigin n)).apply_symm_apply
    ⟨((pointedSimplexBoundaryHomeomorphSphere n).symm :
        C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          Realization (standardSuccSimplexBoundary n))),
      pointedSimplexBoundaryHomeomorphSphere_symm_northPole n⟩
  exact (GenLoop.coe_sphereEquiv_apply (simplexBoundaryGenLoop n)).symm.trans
    (congrArg Subtype.val heq)

/-- Convert a pointed continuous map `f : (|\partial \Delta_{n+1}|, \mathbf{o}) \to (X, x₀)` into
an `n`-loop in `Ω^ (Fin n) X x₀`. -/
def genLoopOfSimplexBoundaryMap {n : ℕ} [NeZero n] {X : Type u} [TopologicalSpace X] {x₀ : X}
    (f : C(Realization (standardSuccSimplexBoundary n), X))
    (hf : f (standardSuccSimplexBoundaryOrigin n) = x₀) : Ω^ (Fin n) X x₀ :=
  GenLoop.map f hf (simplexBoundaryGenLoop n)

theorem genLoopOfSimplexBoundaryMap_def {n : ℕ} [NeZero n] {X : Type u} [TopologicalSpace X]
    {x₀ : X} (f : C(Realization (standardSuccSimplexBoundary n), X))
    (hf : f (standardSuccSimplexBoundaryOrigin n) = x₀) :
    genLoopOfSimplexBoundaryMap f hf = GenLoop.map f hf (simplexBoundaryGenLoop n) := by
  rfl

theorem toSphere_genLoopOfSimplexBoundaryMap {n : ℕ} [NeZero n] {X : Type u} [TopologicalSpace X]
    {x₀ : X} (f : C(Realization (standardSuccSimplexBoundary n), X))
    (hf : f (standardSuccSimplexBoundaryOrigin n) = x₀) :
    GenLoop.toSphere (genLoopOfSimplexBoundaryMap f hf) =
      f.comp ((pointedSimplexBoundaryHomeomorphSphere n).symm :
        C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          Realization (standardSuccSimplexBoundary n))) := by
  rw [genLoopOfSimplexBoundaryMap_def, GenLoop.toSphere_map, toSphere_simplexBoundaryGenLoop]

/-- Every element of `π_n(X, x₀)` (`n ≥ 1`) is represented by a pointed continuous map on
`(|\partial \Delta_{n+1}|, \mathbf{o})`. -/
theorem exists_simplexBoundaryMap_of_pi {n : ℕ} [NeZero n] {X : Type u} [TopologicalSpace X]
    {x₀ : X} (a : π_ n X x₀) :
    ∃ (f : C(Realization (standardSuccSimplexBoundary n), X))
      (hf : f (standardSuccSimplexBoundaryOrigin n) = x₀),
      (⟦genLoopOfSimplexBoundaryMap f hf⟧ : π_ n X x₀) = a := by
  induction a using Quotient.inductionOn with | h p => ?_
  let f : C(Realization (standardSuccSimplexBoundary n), X) :=
    (GenLoop.toSphere p).comp (pointedSimplexBoundaryHomeomorphSphere n :
      C(Realization (standardSuccSimplexBoundary n),
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
  have hf : f (standardSuccSimplexBoundaryOrigin n) = x₀ := by
    change GenLoop.toSphere p (pointedSimplexBoundaryHomeomorphSphere n _) = x₀
    rw [pointedSimplexBoundaryHomeomorphSphere_origin, GenLoop.toSphere_sphereNorthPole]
  refine ⟨f, hf, Quotient.sound ?_⟩
  change GenLoop.Homotopic (genLoopOfSimplexBoundaryMap f hf) p
  rw [GenLoop.homotopic_iff_toSphere, toSphere_genLoopOfSimplexBoundaryMap]
  have heq : f.comp ((pointedSimplexBoundaryHomeomorphSphere n).symm :
      C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        Realization (standardSuccSimplexBoundary n))) = GenLoop.toSphere p := by
    ext z
    simp [f]
  rw [heq]
  exact ⟨ContinuousMap.HomotopyRel.refl (GenLoop.toSphere p) {TauCeti.sphereNorthPole n}⟩

/-- Naturality of `genLoopOfSimplexBoundaryMap` under pointed continuous maps. -/
theorem mapHom_mk_genLoopOfSimplexBoundaryMap {n : ℕ} [NeZero n] {X : Type u} [TopologicalSpace X]
    {x₀ : X} {Y : Type v} [TopologicalSpace Y] {y₀ : Y} (g : C(X, Y)) (hg : g x₀ = y₀)
    (f : C(Realization (standardSuccSimplexBoundary n), X))
    (hf : f (standardSuccSimplexBoundaryOrigin n) = x₀) :
    HomotopyGroup.mapHom g hg (⟦genLoopOfSimplexBoundaryMap f hf⟧ : π_ n X x₀) =
      (⟦genLoopOfSimplexBoundaryMap (g.comp f) (by simp [hf, hg])⟧ : π_ n Y y₀) := by
  let a : π_ n X x₀ := ⟦genLoopOfSimplexBoundaryMap f hf⟧
  change HomotopyGroup.mapHom g hg a = _
  rw [HomotopyGroup.mapHom_apply]
  refine Quotient.sound ?_
  have heq : GenLoop.map g hg (GenLoop.map f hf (simplexBoundaryGenLoop n)) =
      GenLoop.map (g.comp f) (by simp [hf, hg]) (simplexBoundaryGenLoop n) := by
    ext z
    simp [GenLoop.map_apply]
  change GenLoop.Homotopic (GenLoop.map g hg (genLoopOfSimplexBoundaryMap f hf))
    (genLoopOfSimplexBoundaryMap (g.comp f) (by simp [hf, hg]))
  rw [genLoopOfSimplexBoundaryMap_def, genLoopOfSimplexBoundaryMap_def, heq]

/-- Two pointed maps on `(|\partial \Delta_{n+1}|, \mathbf{o})` represent the same class in
`π_n(X, x₀)` if and only if they are homotopic relative to `{\mathbf{o}}`. -/
theorem mk_genLoopOfSimplexBoundaryMap_eq_iff_homotopicRel {n : ℕ} [NeZero n] {X : Type u}
    [TopologicalSpace X] {x₀ : X}
    (f₁ f₂ : C(Realization (standardSuccSimplexBoundary n), X))
    (hf₁ : f₁ (standardSuccSimplexBoundaryOrigin n) = x₀)
    (hf₂ : f₂ (standardSuccSimplexBoundaryOrigin n) = x₀) :
    (⟦genLoopOfSimplexBoundaryMap f₁ hf₁⟧ : π_ n X x₀) =
        (⟦genLoopOfSimplexBoundaryMap f₂ hf₂⟧ : π_ n X x₀) ↔
      f₁.HomotopicRel f₂ {standardSuccSimplexBoundaryOrigin n} := by
  let e := pointedSimplexBoundaryHomeomorphSphere n
  rw [Quotient.eq'']
  change GenLoop.Homotopic (genLoopOfSimplexBoundaryMap f₁ hf₁)
      (genLoopOfSimplexBoundaryMap f₂ hf₂) ↔ _
  rw [GenLoop.homotopic_iff_toSphere, toSphere_genLoopOfSimplexBoundaryMap,
    toSphere_genLoopOfSimplexBoundaryMap]
  constructor
  · rintro ⟨H⟩
    refine ⟨{
      toFun := fun tx ↦ H (tx.1, e tx.2)
      continuous_toFun :=
        H.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))
      map_zero_left := fun x ↦ by simp [e]
      map_one_left := fun x ↦ by simp [e]
      prop' := fun t x hx ↦ by
        rw [mem_singleton_iff] at hx
        subst hx
        have hprop := H.prop' t (TauCeti.sphereNorthPole n) (mem_singleton _)
        simpa [e, hf₁] using hprop }⟩
  · rintro ⟨H⟩
    refine ⟨{
      toFun := fun tz ↦ H (tz.1, e.symm tz.2)
      continuous_toFun :=
        H.continuous.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))
      map_zero_left := fun z ↦ H.map_zero_left (e.symm z)
      map_one_left := fun z ↦ H.map_one_left (e.symm z)
      prop' := fun t z hz ↦ by
        rw [mem_singleton_iff] at hz
        subst hz
        simpa [e] using H.prop' t (standardSuccSimplexBoundaryOrigin n) (mem_singleton _) }⟩

/-- A pointed map on `(|\partial \Delta_{n+1}|, \mathbf{o})` represents `1 ∈ π_n(X, x₀)` if and
only if it is freely null-homotopic. -/
theorem mk_genLoopOfSimplexBoundaryMap_eq_one_iff_nullhomotopic {n : ℕ} [NeZero n] {X : Type u}
    [TopologicalSpace X] {x₀ : X}
    (f : C(Realization (standardSuccSimplexBoundary n), X))
    (hf : f (standardSuccSimplexBoundaryOrigin n) = x₀) :
    (⟦genLoopOfSimplexBoundaryMap f hf⟧ : π_ n X x₀) = (1 : π_ n X x₀) ↔ f.Nullhomotopic := by
  let e := pointedSimplexBoundaryHomeomorphSphere n
  have h1 := HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere
    (p := genLoopOfSimplexBoundaryMap f hf)
  change (⟦genLoopOfSimplexBoundaryMap f hf⟧ : π_ n X x₀) = (1 : π_ n X x₀) ↔ _ at h1
  rw [h1, toSphere_genLoopOfSimplexBoundaryMap]
  constructor
  · rintro ⟨y, ⟨H⟩⟩
    refine ⟨y, ⟨{
      toFun := fun tx ↦ H (tx.1, e tx.2)
      continuous_toFun :=
        H.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))
      map_zero_left := fun x ↦ by simp [e]
      map_one_left := fun x ↦ H.map_one_left (e x) }⟩⟩
  · rintro ⟨y, ⟨H⟩⟩
    refine ⟨y, ⟨{
      toFun := fun tz ↦ H (tz.1, e.symm tz.2)
      continuous_toFun :=
        H.continuous.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))
      map_zero_left := fun z ↦ H.map_zero_left (e.symm z)
      map_one_left := fun z ↦ H.map_one_left (e.symm z) }⟩⟩

/-- Every null-homotopic map `f : |\partial \Delta_{n+1}| \to X` extends continuously across the
standard `(n + 1)`-simplex `|\Delta_{n+1}|`. -/
theorem exists_standardSimplex_extension_of_nullhomotopic {n : ℕ} {X : Type u}
    [TopologicalSpace X] (f : C(Realization (standardSuccSimplexBoundary n), X))
    (hf : f.Nullhomotopic) :
    ∃ h : C(Realization (standardSimplex (n + 1)), X),
      h.comp (realizationContinuousMap
        (le_top : standardSuccSimplexBoundary n ≤ standardSimplex (n + 1))) = f :=
  exists_extension_of_nullhomotopic n f hf

/-! ### Path-conjugation and higher Spanier groups -/

section SpanierGroups

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- The basepoint-change (path-conjugation) group isomorphism
`φ_α : π_n(X, y₀) ≃* π_n(X, x₀)` along a path `α` from `x₀` to `y₀` (`[f] ↦ [α * f]`). -/
def pathConjugateEquiv (n : ℕ) [NeZero n] {x₀ y₀ : X} (α : Path x₀ y₀) :
    π_ n X y₀ ≃* π_ n X x₀ :=
  TauCeti.homotopyGroupMulEquivOfPath α.symm

theorem pathConjugateEquiv_def (n : ℕ) [NeZero n] {x₀ y₀ : X} (α : Path x₀ y₀) :
    pathConjugateEquiv n α = TauCeti.homotopyGroupMulEquivOfPath α.symm := by
  rfl

@[simp]
theorem pathConjugateEquiv_refl (n : ℕ) [NeZero n] (x₀ : X) :
    pathConjugateEquiv n (Path.refl x₀) = MulEquiv.refl (π_ n X x₀) := by
  simp [pathConjugateEquiv_def]

@[simp]
theorem pathConjugateEquiv_symm (n : ℕ) [NeZero n] {x₀ y₀ : X} (α : Path x₀ y₀) :
    (pathConjugateEquiv n α).symm = pathConjugateEquiv n α.symm := by
  rw [pathConjugateEquiv_def, pathConjugateEquiv_def, TauCeti.homotopyGroupMulEquivOfPath_symm,
    Path.symm_symm]

/-- Path-conjugation along a concatenation `β.trans α` (`x₁ → x₀ → y₀`) factors as `φ_β ∘ φ_α`. -/
theorem pathConjugateEquiv_trans (n : ℕ) [NeZero n] {x₁ x₀ y₀ : X}
    (β : Path x₁ x₀) (α : Path x₀ y₀) (a : π_ n X y₀) :
    pathConjugateEquiv n (β.trans α) a =
      pathConjugateEquiv n β (pathConjugateEquiv n α a) := by
  have hsymm : (β.trans α).symm = α.symm.trans β.symm := Path.trans_symm β α
  rw [pathConjugateEquiv_def, pathConjugateEquiv_def, pathConjugateEquiv_def, hsymm,
    TauCeti.homotopyGroupMulEquivOfPath_apply, TauCeti.homotopyGroupMulEquivOfPath_apply,
    TauCeti.homotopyGroupMulEquivOfPath_apply, TauCeti.homotopyGroupTransport_trans]
  rfl

/-- Path-conjugation depends only on the endpoint-relative homotopy class of the path. -/
theorem pathConjugateEquiv_congr (n : ℕ) [NeZero n] {x₀ y₀ : X} {α β : Path x₀ y₀}
    (h : α.Homotopic β) : pathConjugateEquiv n α = pathConjugateEquiv n β := by
  rw [pathConjugateEquiv_def, pathConjugateEquiv_def]
  refine TauCeti.homotopyGroupMulEquivOfPath_congr ?_
  obtain ⟨F⟩ := h
  exact ⟨F.symm₂⟩

/-- Naturality of `pathConjugateEquiv` under continuous maps. -/
theorem mapHom_pathConjugateEquiv (n : ℕ) [NeZero n] {x₀ y₀ : X} {z₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = z₀) (α : Path x₀ y₀) (a : π_ n X y₀) :
    HomotopyGroup.mapHom f hf (pathConjugateEquiv n α a) =
      pathConjugateEquiv n ((α.map f.continuous).cast hf.symm rfl)
        (HomotopyGroup.mapHom f (rfl : f y₀ = f y₀) a) := by
  subst hf
  simpa [pathConjugateEquiv_def, HomotopyGroup.mapHom_apply] using
    TauCeti.map_homotopyGroupEquivOfPath f α.symm a

/-- The path-conjugate subgroup `[α] * π_n(U) ≤ π_n(X, x₀)` for a path `α` from `x₀` to `y₀`
and an open set `U` containing `y₀`. -/
def pathConjSubgroup (n : ℕ) [NeZero n] {x₀ y₀ : X} (α : Path x₀ y₀) (U : Opens X)
    (hy₀ : y₀ ∈ U) : Subgroup (π_ n X x₀) :=
  ((HomotopyGroup.mapHom (x := (⟨y₀, hy₀⟩ : (U : Set X))) (y := y₀)
    (ContinuousMap.subtypeVal (s := (U : Set X))) rfl).range).map
      (pathConjugateEquiv n α).toMonoidHom

theorem pathConjSubgroup_def (n : ℕ) [NeZero n] {x₀ y₀ : X} (α : Path x₀ y₀) (U : Opens X)
    (hy₀ : y₀ ∈ U) :
    pathConjSubgroup n α U hy₀ =
      ((HomotopyGroup.mapHom (x := (⟨y₀, hy₀⟩ : (U : Set X))) (y := y₀)
        (ContinuousMap.subtypeVal (s := (U : Set X))) rfl).range).map
          (pathConjugateEquiv n α).toMonoidHom := by
  rfl

theorem mem_pathConjSubgroup_iff (n : ℕ) [NeZero n] {x₀ y₀ : X} (α : Path x₀ y₀) (U : Opens X)
    (hy₀ : y₀ ∈ U) {g : π_ n X x₀} :
    g ∈ pathConjSubgroup n α U hy₀ ↔
      ∃ a : π_ n (U : Set X) ⟨y₀, hy₀⟩,
        pathConjugateEquiv n α
          (HomotopyGroup.mapHom (x := (⟨y₀, hy₀⟩ : (U : Set X))) (y := y₀)
            (ContinuousMap.subtypeVal (s := (U : Set X))) rfl a) = g := by
  rw [pathConjSubgroup_def, Subgroup.mem_map]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, rfl⟩

theorem pathConjSubgroup_mono_set (n : ℕ) [NeZero n] {x₀ y₀ : X} (α : Path x₀ y₀)
    {V U : Opens X} (hVU : (V : Set X) ⊆ U) (hyV : y₀ ∈ V) :
    pathConjSubgroup n α V hyV ≤ pathConjSubgroup n α U (hVU hyV) := by
  intro g hg
  obtain ⟨a, rfl⟩ := (mem_pathConjSubgroup_iff n α V hyV).mp hg
  let inc : C((V : Set X), (U : Set X)) := ContinuousMap.inclusion hVU
  refine (mem_pathConjSubgroup_iff n α U (hVU hyV)).mpr
    ⟨HomotopyGroup.mapHom (x := (⟨y₀, hyV⟩ : (V : Set X))) (y := (⟨y₀, hVU hyV⟩ : (U : Set X)))
      inc rfl a, ?_⟩
  congr 1
  have hcomp := HomotopyGroup.mapHom_comp (N := Fin n)
    (x := (⟨y₀, hyV⟩ : (V : Set X))) (y := (⟨y₀, hVU hyV⟩ : (U : Set X))) (z := y₀)
    (ContinuousMap.subtypeVal (s := (U : Set X))) rfl inc rfl
  exact DFunLike.congr_fun hcomp a

/-- The `n`-th Spanier subgroup `π_n^{Sp}(𝒰, x₀) ≤ π_n(X, x₀)` relative to an open cover `𝒰`. -/
def relSpanierGroup (n : ℕ) [NeZero n] (𝒰 : OpenCover X) (x₀ : X) : Subgroup (π_ n X x₀) :=
  ⨆ (U : Opens X) (_ : U ∈ 𝒰) (y₀ : X) (hy₀ : y₀ ∈ U) (α : Path x₀ y₀),
    pathConjSubgroup n α U hy₀

theorem relSpanierGroup_def (n : ℕ) [NeZero n] (𝒰 : OpenCover X) (x₀ : X) :
    relSpanierGroup n 𝒰 x₀ =
      ⨆ (U : Opens X) (_ : U ∈ 𝒰) (y₀ : X) (hy₀ : y₀ ∈ U) (α : Path x₀ y₀),
        pathConjSubgroup n α U hy₀ := by
  rfl

theorem pathConjSubgroup_le_relSpanierGroup (n : ℕ) [NeZero n] {𝒰 : OpenCover X} {x₀ y₀ : X}
    (α : Path x₀ y₀) {U : Opens X} (hU : U ∈ 𝒰) (hy₀ : y₀ ∈ U) :
    pathConjSubgroup n α U hy₀ ≤ relSpanierGroup n 𝒰 x₀ := by
  rw [relSpanierGroup_def]
  exact le_iSup_of_le U <| le_iSup_of_le hU <| le_iSup_of_le y₀ <| le_iSup_of_le hy₀ <|
    le_iSup (fun α' : Path x₀ y₀ ↦ pathConjSubgroup n α' U hy₀) α

theorem pathConjugateEquiv_mapHom_mem_relSpanierGroup (n : ℕ) [NeZero n] {𝒰 : OpenCover X}
    {x₀ y₀ : X} (α : Path x₀ y₀) {U : Opens X} (hU : U ∈ 𝒰) (hy₀ : y₀ ∈ U)
    (a : π_ n (U : Set X) ⟨y₀, hy₀⟩) :
    pathConjugateEquiv n α
        (HomotopyGroup.mapHom (x := (⟨y₀, hy₀⟩ : (U : Set X))) (y := y₀)
          (ContinuousMap.subtypeVal (s := (U : Set X))) rfl a) ∈
      relSpanierGroup n 𝒰 x₀ :=
  pathConjSubgroup_le_relSpanierGroup n α hU hy₀
    ((mem_pathConjSubgroup_iff n α U hy₀).mpr ⟨a, rfl⟩)

/-- Refinement monotonicity: if `𝒱` refines `𝒰`, then `π_n^{Sp}(𝒱, x₀) ≤ π_n^{Sp}(𝒰, x₀)`. -/
theorem relSpanierGroup_mono (n : ℕ) [NeZero n] {𝒰 𝒱 : OpenCover X} (h : 𝒱.Refines 𝒰) (x₀ : X) :
    relSpanierGroup n 𝒱 x₀ ≤ relSpanierGroup n 𝒰 x₀ := by
  rw [relSpanierGroup_def]
  refine iSup₂_le fun V hV ↦ iSup₂_le fun y₀ hyV ↦ iSup_le fun α ↦ ?_
  obtain ⟨U, hU, hVU⟩ := h.exists_subset hV
  exact (pathConjSubgroup_mono_set n α hVU hyV).trans
    (pathConjSubgroup_le_relSpanierGroup n α hU (hVU hyV))

/-- Pullback functoriality on relative Spanier groups:
`f_#(π_n^{Sp}(f⁻¹(𝒱), x₀)) ≤ π_n^{Sp}(𝒱, y₀)`. -/
theorem map_relSpanierGroup_comap_le (n : ℕ) [NeZero n] {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) (𝒱 : OpenCover Y) :
    (relSpanierGroup n (𝒱.comap f) x₀).map (HomotopyGroup.mapHom f hf) ≤
      relSpanierGroup n 𝒱 y₀ := by
  rw [Subgroup.map_le_iff_le_comap, relSpanierGroup_def]
  refine iSup₂_le fun U hU ↦ iSup₂_le fun z hz ↦ iSup_le fun α ↦ ?_
  obtain ⟨V, hV, rfl⟩ := OpenCover.mem_comap_iff.mp hU
  intro g hg
  obtain ⟨a, rfl⟩ := (mem_pathConjSubgroup_iff n α (V.comap f) hz).mp hg
  rw [Subgroup.mem_comap, mapHom_pathConjugateEquiv]
  let fSub : C((V.comap f : Set X), (V : Set Y)) := ⟨fun p ↦ ⟨f p.1, p.2⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have h1 := HomotopyGroup.mapHom_comp (N := Fin n)
    (x := (⟨z, hz⟩ : (V.comap f : Set X))) (y := z) (z := f z)
    f rfl (ContinuousMap.subtypeVal (s := (V.comap f : Set X))) rfl
  have h2 := HomotopyGroup.mapHom_comp (N := Fin n)
    (x := (⟨z, hz⟩ : (V.comap f : Set X))) (y := (⟨f z, hz⟩ : (V : Set Y))) (z := f z)
    (ContinuousMap.subtypeVal (s := (V : Set Y))) rfl fSub rfl
  have hcomm : HomotopyGroup.mapHom f (rfl : f z = f z)
      (HomotopyGroup.mapHom (x := (⟨z, hz⟩ : (V.comap f : Set X))) (y := z)
        (ContinuousMap.subtypeVal (s := (V.comap f : Set X))) rfl a) =
      HomotopyGroup.mapHom (x := (⟨f z, hz⟩ : (V : Set Y))) (y := f z)
        (ContinuousMap.subtypeVal (s := (V : Set Y))) rfl
        (HomotopyGroup.mapHom (x := (⟨z, hz⟩ : (V.comap f : Set X)))
          (y := (⟨f z, hz⟩ : (V : Set Y))) fSub rfl a) :=
    (DFunLike.congr_fun h1 a).trans (DFunLike.congr_fun h2 a).symm
  rw [hcomm]
  exact pathConjugateEquiv_mapHom_mem_relSpanierGroup n _ hV hz _

end SpanierGroups

/-- The `n`-th (absolute) Spanier group `π_n^{Sp}(X, x₀) = ⋂_{𝒰 ∈ O(X)} π_n^{Sp}(𝒰, x₀)`. -/
def spanierGroup (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X] (x₀ : X) :
    Subgroup (π_ n X x₀) :=
  ⨅ 𝒰 : OpenCover X, relSpanierGroup n 𝒰 x₀

theorem spanierGroup_def (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X] (x₀ : X) :
    spanierGroup n X x₀ = ⨅ 𝒰 : OpenCover X, relSpanierGroup n 𝒰 x₀ := by
  rfl

@[simp]
theorem mem_spanierGroup_iff (n : ℕ) [NeZero n] {X : Type u} [TopologicalSpace X] {x₀ : X}
    {g : π_ n X x₀} :
    g ∈ spanierGroup n X x₀ ↔ ∀ 𝒰 : OpenCover X, g ∈ relSpanierGroup n 𝒰 x₀ := by
  rw [spanierGroup_def, Subgroup.mem_iInf]

theorem spanierGroup_le_relSpanierGroup (n : ℕ) [NeZero n] {X : Type u} [TopologicalSpace X]
    (𝒰 : OpenCover X) (x₀ : X) :
    spanierGroup n X x₀ ≤ relSpanierGroup n 𝒰 x₀ := by
  rw [spanierGroup_def]
  exact iInf_le _ 𝒰

/-! ### Semilocal `π_n`-triviality and semilocal `n`-connectedness -/

/-- A space `X` is semilocally `π_n`-trivial at `x` if `x` admits an open neighborhood `U` in `X`
such that every continuous map `S^n → U` is null-homotopic in `X`. -/
def IsSemilocallyPiTrivialAt (n : ℕ) (X : Type u) [TopologicalSpace X] (x : X) : Prop :=
  ∃ U : Opens X, x ∈ U ∧
    ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, (U : Set X)),
      ((ContinuousMap.subtypeVal (s := (U : Set X))).comp f).Nullhomotopic

theorem isSemilocallyPiTrivialAt_def (n : ℕ) (X : Type u) [TopologicalSpace X] (x : X) :
    IsSemilocallyPiTrivialAt n X x =
      ∃ U : Opens X, x ∈ U ∧
        ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, (U : Set X)),
          ((ContinuousMap.subtypeVal (s := (U : Set X))).comp f).Nullhomotopic := by
  rfl

/-- A space `X` is semilocally `π_n`-trivial if it is semilocally `π_n`-trivial at every point. -/
def IsSemilocallyPiTrivial (n : ℕ) (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ x : X, IsSemilocallyPiTrivialAt n X x

theorem isSemilocallyPiTrivial_def (n : ℕ) (X : Type u) [TopologicalSpace X] :
    IsSemilocallyPiTrivial n X = ∀ x : X, IsSemilocallyPiTrivialAt n X x := by
  rfl

/-- A space `X` is semilocally `n`-connected at `x` if `x` admits an open neighborhood `U` in `X`
such that for all `0 ≤ k ≤ n`, every continuous map `S^k → U` is null-homotopic in `X`. -/
def IsSemilocallyNConnectedAt (n : ℕ) (X : Type u) [TopologicalSpace X] (x : X) : Prop :=
  ∃ U : Opens X, x ∈ U ∧ ∀ k ≤ n,
    ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, (U : Set X)),
      ((ContinuousMap.subtypeVal (s := (U : Set X))).comp f).Nullhomotopic

theorem isSemilocallyNConnectedAt_def (n : ℕ) (X : Type u) [TopologicalSpace X] (x : X) :
    IsSemilocallyNConnectedAt n X x =
      ∃ U : Opens X, x ∈ U ∧ ∀ k ≤ n,
        ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, (U : Set X)),
          ((ContinuousMap.subtypeVal (s := (U : Set X))).comp f).Nullhomotopic := by
  rfl

/-- A space `X` is semilocally `n`-connected if it is semilocally `n`-connected at every point. -/
def IsSemilocallyNConnected (n : ℕ) (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ x : X, IsSemilocallyNConnectedAt n X x

theorem isSemilocallyNConnected_def (n : ℕ) (X : Type u) [TopologicalSpace X] :
    IsSemilocallyNConnected n X = ∀ x : X, IsSemilocallyNConnectedAt n X x := by
  rfl

end Papers.arxiv_2208_06645
