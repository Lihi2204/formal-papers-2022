module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John K. Aceti, Jeremy Brazas, "Elements of
   higher homotopy groups undetectable by polyhedral approximation", arXiv:2208.06645 (v1),
   https://arxiv.org/abs/2208.06645, DOI: https://doi.org/10.2140/pjm.2023.322.221. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06645.NerveCanonicalMap
public import Papers.arxiv_2208_06645.RealizationPartition

import all Papers.arxiv_2208_06645.OpenCover
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange

/-!
# Čech (Shape) Homotopy Groups and the Shape Kernel

Normal pointed open covers `Λ`, the `n`-th Čech (shape) homotopy group `π̌_n(X, x₀)`, the canonical
homomorphism `Ψ_n : π_n(X, x₀) →* π̌_n(X, x₀)`, the `n`-th shape kernel `ker(Ψ_n)`, `π_n`-shape
injectivity, functoriality and naturality along based continuous maps, and the general-space
polyhedral approximation characterization of `ker(Ψ_n)` from Section 1 and Section 2.2 of
Aceti–Brazas (`arXiv:2208.06645v1`).

## Main declarations

- `Papers.arxiv_2208_06645.NormalPointedOpenCover`: the index type `Λ` of normal pointed open
  covers `(𝒰, U₀)` of `(X, x₀)`, with refinement order, pullback, unconditional binary
  intersection, and paracompact Hausdorff cofinality.
- `Papers.arxiv_2208_06645.ShapeHomotopyGroup`,
  `Papers.arxiv_2208_06645.shapeHomotopyProj`: the inverse limit
  `π̌_n(X, x₀) = lim_{← 𝒰 ∈ Λ} π_n(|N(𝒰)|, [U₀])`, its group and commutative group structures, and
  canonical limit projections.
- `Papers.arxiv_2208_06645.shapeHomotopyHom`,
  `Papers.arxiv_2208_06645.shapeKernel`,
  `Papers.arxiv_2208_06645.mem_shapeKernel_iff_forall_realization`: the canonical homomorphism
  `Ψ_n`, its kernel `ker(Ψ_n)`, and the polyhedral approximation criterion on arbitrary topological
  spaces.
- `Papers.arxiv_2208_06645.IsPiShapeInjective`: `π_n`-shape injectivity and its characterizations.
- `Papers.arxiv_2208_06645.shapeHomotopyMap`,
  `Papers.arxiv_2208_06645.shapeHomotopyMap_comp_shapeHomotopyHom`,
  `Papers.arxiv_2208_06645.mapHom_shapeKernel_le`: functoriality of `π̌_n`, naturality of `Ψ_n`,
  and preservation of `ker(Ψ_n)` along based continuous maps.

## Source correspondence

- `Revised_arxiv_Spanier_Group_Manuscript.tex` (`arXiv:2208.06645v1`,
  Section 1, line 202; Section 2.2, lines 259–275): normal pointed open covers `Λ`, inverse limit
  `π̌_n(X, x₀)`, canonical homomorphism `Ψ_n`, shape kernel `ker(Ψ_n)`, polyhedral approximation
  characterization, and `π_n`-shape injectivity.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Filter TopologicalSpace
open scoped Topology Topology.Homotopy
open AbstractSimplicialComplex

universe u v w

namespace Papers.arxiv_2208_06645

/-! ### Normal pointed open covers -/

/-- The index type `Λ` of normal pointed open covers `(𝒰, U₀)` of `(X, x₀)`. -/
abbrev NormalPointedOpenCover (X : Type u) [TopologicalSpace X] (x₀ : X) : Type u :=
  {𝒰 : PointedOpenCover X x₀ // 𝒰.IsNormal}

/-- `NormalPointedOpenCover X x₀` is inhabited by the indiscrete cover `({⊤}, ⊤)`. -/
instance instInhabitedNormalPointedOpenCover (X : Type u) [TopologicalSpace X] (x₀ : X) :
    Inhabited (NormalPointedOpenCover X x₀) :=
  ⟨⟨PointedOpenCover.univ X x₀, PointedOpenCover.isNormal_univ X x₀⟩⟩

/-- Equip any pointed open cover of a paracompact Hausdorff space with its normality witness. -/
abbrev PointedOpenCover.toNormal {X : Type u} [TopologicalSpace X] [ParacompactSpace X]
    [T2Space X] {x₀ : X} (𝒰 : PointedOpenCover X x₀) : NormalPointedOpenCover X x₀ :=
  ⟨𝒰, 𝒰.isNormal_of_paracompact⟩

namespace NormalPointedOpenCover

/-- Pointed refinement order on `NormalPointedOpenCover X x₀`. -/
abbrev Refines {X : Type u} [TopologicalSpace X] {x₀ : X}
    (𝒱 𝒰 : NormalPointedOpenCover X x₀) : Prop :=
  𝒱.1.Refines 𝒰.1

/-- Reflexivity of pointed refinement on normal pointed open covers. -/
@[refl]
theorem Refines.refl {X : Type u} [TopologicalSpace X] {x₀ : X}
    (𝒰 : NormalPointedOpenCover X x₀) : 𝒰.Refines 𝒰 :=
  PointedOpenCover.Refines.refl 𝒰.1

/-- Transitivity of pointed refinement on normal pointed open covers. -/
theorem Refines.trans {X : Type u} [TopologicalSpace X] {x₀ : X}
    {𝒰 𝒱 𝒲 : NormalPointedOpenCover X x₀} (h₁ : 𝒲.Refines 𝒱) (h₂ : 𝒱.Refines 𝒰) :
    𝒲.Refines 𝒰 :=
  PointedOpenCover.Refines.trans h₁ h₂

/-- Pullback of a normal pointed open cover along a based continuous map `f : (X, x₀) → (Y, y₀)`. -/
abbrev comap {X : Type u} [TopologicalSpace X] {x₀ : X}
    {Y : Type v} [TopologicalSpace Y] {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (𝒱 : NormalPointedOpenCover Y y₀) : NormalPointedOpenCover X x₀ :=
  ⟨𝒱.1.comap f hf, PointedOpenCover.isNormal_comap f hf 𝒱.2⟩

/-- Underlying pointed open cover of `NormalPointedOpenCover.comap`. -/
@[simp]
theorem coe_comap {X : Type u} [TopologicalSpace X] {x₀ : X}
    {Y : Type v} [TopologicalSpace Y] {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (𝒱 : NormalPointedOpenCover Y y₀) : (𝒱.comap f hf).1 = 𝒱.1.comap f hf := by rfl

/-- Monotonicity of `NormalPointedOpenCover.comap` with respect to pointed refinement. -/
theorem comap_mono {X : Type u} [TopologicalSpace X] {x₀ : X}
    {Y : Type v} [TopologicalSpace Y] {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    {𝒱₁ 𝒱₂ : NormalPointedOpenCover Y y₀} (h : 𝒱₂.Refines 𝒱₁) :
    (𝒱₂.comap f hf).Refines (𝒱₁.comap f hf) :=
  PointedOpenCover.comap_mono f hf h

/-- Binary intersection normal pointed open cover on an arbitrary topological space. -/
abbrev inter {X : Type u} [TopologicalSpace X] {x₀ : X}
    (𝒰₁ 𝒰₂ : NormalPointedOpenCover X x₀) : NormalPointedOpenCover X x₀ :=
  ⟨𝒰₁.1.inter 𝒰₂.1, 𝒰₁.2.inter 𝒰₂.2⟩

/-- `NormalPointedOpenCover.inter 𝒰₁ 𝒰₂` refines `𝒰₁`. -/
theorem inter_refines_left {X : Type u} [TopologicalSpace X]
    {x₀ : X} (𝒰₁ 𝒰₂ : NormalPointedOpenCover X x₀) : (𝒰₁.inter 𝒰₂).Refines 𝒰₁ :=
  PointedOpenCover.inter_refines_left 𝒰₁.1 𝒰₂.1

/-- `NormalPointedOpenCover.inter 𝒰₁ 𝒰₂` refines `𝒰₂`. -/
theorem inter_refines_right {X : Type u} [TopologicalSpace X]
    {x₀ : X} (𝒰₁ 𝒰₂ : NormalPointedOpenCover X x₀) : (𝒰₁.inter 𝒰₂).Refines 𝒰₂ :=
  PointedOpenCover.inter_refines_right 𝒰₁.1 𝒰₂.1

/-- Any two normal pointed open covers have a common normal pointed refinement. -/
theorem exists_common_refinement {X : Type u} [TopologicalSpace X]
    {x₀ : X} (𝒰₁ 𝒰₂ : NormalPointedOpenCover X x₀) :
    ∃ 𝒲 : NormalPointedOpenCover X x₀, 𝒲.1.Refines 𝒰₁.1 ∧ 𝒲.1.Refines 𝒰₂.1 :=
  ⟨𝒰₁.inter 𝒰₂, 𝒰₁.inter_refines_left 𝒰₂, 𝒰₁.inter_refines_right 𝒰₂⟩

/-- Paracompact Hausdorff cofinality: every pointed open cover of `(X, x₀)` is refined by a normal
pointed open cover. -/
theorem exists_refines_of_paracompact {X : Type u} [TopologicalSpace X] [ParacompactSpace X]
    [T2Space X] {x₀ : X} (𝒰 : PointedOpenCover X x₀) :
    ∃ 𝒲 : NormalPointedOpenCover X x₀, 𝒲.1.Refines 𝒰 :=
  ⟨𝒰.toNormal, PointedOpenCover.Refines.refl 𝒰⟩

end NormalPointedOpenCover

/-! ### The Čech (shape) homotopy group -/

/-- The subgroup of coherent threads in `∏_{𝒰 ∈ Λ} π_n(|N(𝒰)|, [U₀])`. -/
@[expose] def shapeHomotopySubgroup (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X] (x₀ : X) :
    Subgroup (∀ 𝒰 : NormalPointedOpenCover X x₀,
      HomotopyGroup (Fin n) (Realization 𝒰.1.nerve) 𝒰.1.baseVertex) where
  carrier := {a | ∀ ⦃𝒱 𝒰 : NormalPointedOpenCover X x₀⦄ (h : 𝒱.1.Refines 𝒰.1),
    PointedOpenCover.bondingHom h (a 𝒱) = a 𝒰}
  mul_mem' ha hb _ _ h := by rw [Pi.mul_apply, Pi.mul_apply, map_mul, ha h, hb h]
  one_mem' _ _ h := by rw [Pi.one_apply, Pi.one_apply, map_one]
  inv_mem' ha _ _ h := by rw [Pi.inv_apply, Pi.inv_apply, map_inv, ha h]

/-- The `n`-th Čech (shape) homotopy group `π̌_n(X, x₀) = lim_{← 𝒰 ∈ Λ} π_n(|N(𝒰)|, [U₀])` over all
normal pointed open covers `(𝒰, U₀)` of `(X, x₀)`. -/
@[expose] def ShapeHomotopyGroup (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X] (x₀ : X) :
    Type u := ↥(shapeHomotopySubgroup n X x₀)

/-- Group structure on `π̌_n(X, x₀)` for `n ≥ 1`. -/
instance instGroupShapeHomotopyGroup (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X]
    (x₀ : X) : Group (ShapeHomotopyGroup n X x₀) := (shapeHomotopySubgroup n X x₀).toGroup

/-- Commutative group structure on `π̌_{n+2}(X, x₀)`. -/
instance instCommGroupShapeHomotopyGroupSuccSucc (n : ℕ) (X : Type u) [TopologicalSpace X]
    (x₀ : X) : CommGroup (ShapeHomotopyGroup (n + 2) X x₀) :=
  (shapeHomotopySubgroup (n + 2) X x₀).toCommGroup

/-- Multiplication in `ShapeHomotopyGroup n X x₀` is commutative whenever `2 ≤ n`. -/
theorem ShapeHomotopyGroup.mul_comm_of_two_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) {X : Type u}
    [TopologicalSpace X] {x₀ : X} (a b : ShapeHomotopyGroup n X x₀) : a * b = b * a := by
  let _ : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by simp)⟩
  exact Subtype.ext (funext fun 𝒰 ↦ mul_comm (a.1 𝒰) (b.1 𝒰))

/-- Limit projection homomorphism `π̌_n(X, x₀) →* π_n(|N(𝒰)|, [U₀])` at a normal pointed open cover
`𝒰 : NormalPointedOpenCover X x₀`. -/
@[expose] def shapeHomotopyProj (n : ℕ) [NeZero n] {X : Type u} [TopologicalSpace X] {x₀ : X}
    (𝒰 : NormalPointedOpenCover X x₀) :
    ShapeHomotopyGroup n X x₀ →*
      HomotopyGroup (Fin n) (Realization 𝒰.1.nerve) 𝒰.1.baseVertex :=
  (Pi.evalMonoidHom (fun 𝒱 : NormalPointedOpenCover X x₀ ↦
    HomotopyGroup (Fin n) (Realization 𝒱.1.nerve) 𝒱.1.baseVertex) 𝒰).comp
    (shapeHomotopySubgroup n X x₀).subtype

/-- Two elements of `ShapeHomotopyGroup n X x₀` are equal iff all their normal-cover projections
agree. -/
@[ext]
theorem ShapeHomotopyGroup.ext {n : ℕ} [NeZero n] {X : Type u} [TopologicalSpace X] {x₀ : X}
    {a b : ShapeHomotopyGroup n X x₀}
    (h : ∀ 𝒰 : NormalPointedOpenCover X x₀, shapeHomotopyProj n 𝒰 a = shapeHomotopyProj n 𝒰 b) :
    a = b := Subtype.ext (funext h)

/-- An element of `ShapeHomotopyGroup n X x₀` is `1` iff every normal-cover projection is `1`. -/
theorem ShapeHomotopyGroup.eq_one_iff {n : ℕ} [NeZero n] {X : Type u} [TopologicalSpace X]
    {x₀ : X} {a : ShapeHomotopyGroup n X x₀} :
    a = 1 ↔ ∀ 𝒰 : NormalPointedOpenCover X x₀, shapeHomotopyProj n 𝒰 a = 1 :=
  ⟨fun h 𝒰 ↦ by rw [h, map_one], fun h ↦ ShapeHomotopyGroup.ext fun 𝒰 ↦ by rw [h 𝒰, map_one]⟩

/-- Coherence of `shapeHomotopyProj` with `PointedOpenCover.bondingHom` on elements of `π̌_n`. -/
@[simp]
theorem bondingHom_shapeHomotopyProj {n : ℕ} [NeZero n] {X : Type u} [TopologicalSpace X]
    {x₀ : X} {𝒱 𝒰 : NormalPointedOpenCover X x₀} (h : 𝒱.1.Refines 𝒰.1)
    (a : ShapeHomotopyGroup n X x₀) :
    PointedOpenCover.bondingHom h (shapeHomotopyProj n 𝒱 a) = shapeHomotopyProj n 𝒰 a := a.2 h

/-- Limit projections commute with refinement bonding homomorphisms. -/
theorem bondingHom_comp_shapeHomotopyProj {n : ℕ} [NeZero n] {X : Type u} [TopologicalSpace X]
    {x₀ : X} {𝒱 𝒰 : NormalPointedOpenCover X x₀} (h : 𝒱.1.Refines 𝒰.1) :
    (PointedOpenCover.bondingHom (n := n) h).comp (shapeHomotopyProj n 𝒱) =
      shapeHomotopyProj n 𝒰 :=
  MonoidHom.ext (bondingHom_shapeHomotopyProj h)

/-- Universal cone-lifting property of the inverse limit `ShapeHomotopyGroup n X x₀`. -/
@[expose] def ShapeHomotopyGroup.lift {n : ℕ} [NeZero n] {X : Type u} [TopologicalSpace X]
    {x₀ : X} {G : Type*} [Group G]
    (φ : ∀ 𝒰 : NormalPointedOpenCover X x₀,
      G →* HomotopyGroup (Fin n) (Realization 𝒰.1.nerve) 𝒰.1.baseVertex)
    (hφ : ∀ ⦃𝒱 𝒰 : NormalPointedOpenCover X x₀⦄ (h : 𝒱.1.Refines 𝒰.1),
      (PointedOpenCover.bondingHom h).comp (φ 𝒱) = φ 𝒰) : G →* ShapeHomotopyGroup n X x₀ :=
  (MonoidHom.pi φ).codRestrict (shapeHomotopySubgroup n X x₀) fun g _ _ h ↦
    DFunLike.congr_fun (hφ h) g

/-- Projecting `ShapeHomotopyGroup.lift` at `𝒰` recovers `φ 𝒰`. -/
@[simp]
theorem shapeHomotopyProj_lift_apply {n : ℕ} [NeZero n] {X : Type u} [TopologicalSpace X]
    {x₀ : X} {G : Type*} [Group G]
    (φ : ∀ 𝒰 : NormalPointedOpenCover X x₀,
      G →* HomotopyGroup (Fin n) (Realization 𝒰.1.nerve) 𝒰.1.baseVertex)
    (hφ : ∀ ⦃𝒱 𝒰 : NormalPointedOpenCover X x₀⦄ (h : 𝒱.1.Refines 𝒰.1),
      (PointedOpenCover.bondingHom h).comp (φ 𝒱) = φ 𝒰)
    (𝒰 : NormalPointedOpenCover X x₀) (g : G) :
    shapeHomotopyProj n 𝒰 (ShapeHomotopyGroup.lift φ hφ g) = φ 𝒰 g := by rfl

/-- The canonical homomorphism `Ψ_n : π_n(X, x₀) →* π̌_n(X, x₀)` sending `[f]` to the coherent
family `([p_𝒰 ∘ f])_{𝒰 ∈ Λ}`. -/
@[expose] def shapeHomotopyHom (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X]
    (x₀ : X) : HomotopyGroup (Fin n) X x₀ →* ShapeHomotopyGroup n X x₀ :=
  ShapeHomotopyGroup.lift (fun 𝒰 ↦ 𝒰.1.canonicalHom 𝒰.2 n) fun _ _ h ↦
    PointedOpenCover.bondingHom_comp_canonicalHom h _ _

/-- Defining formula for `shapeHomotopyHom`. -/
theorem shapeHomotopyHom_def (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X] (x₀ : X) :
    shapeHomotopyHom n X x₀ = ShapeHomotopyGroup.lift (fun 𝒰 ↦ 𝒰.1.canonicalHom 𝒰.2 n)
      (fun _ _ h ↦ PointedOpenCover.bondingHom_comp_canonicalHom h _ _) := by rfl

/-- The `𝒰`-coordinate of `Ψ_n(α)` is `𝒰.1.canonicalHom 𝒰.2 n α`. -/
@[simp]
theorem shapeHomotopyProj_shapeHomotopyHom_apply {n : ℕ} [NeZero n] {X : Type u}
    [TopologicalSpace X] {x₀ : X} (𝒰 : NormalPointedOpenCover X x₀)
    (α : HomotopyGroup (Fin n) X x₀) :
    shapeHomotopyProj n 𝒰 (shapeHomotopyHom n X x₀ α) = 𝒰.1.canonicalHom 𝒰.2 n α := by rfl

/-! ### The `n`-th shape kernel, `π_n`-shape injectivity, and polyhedral approximation -/

/-- The `n`-th shape kernel `ker(Ψ_n) ≤ π_n(X, x₀)`, consisting of elements of `π_n(X, x₀)` sent to
`1` in `π̌_n(X, x₀)`. -/
@[expose] def shapeKernel (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X] (x₀ : X) :
    Subgroup (HomotopyGroup (Fin n) X x₀) :=
  (shapeHomotopyHom n X x₀).ker

/-- Defining formula for `shapeKernel`. -/
theorem shapeKernel_def (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X] (x₀ : X) :
    shapeKernel n X x₀ = (shapeHomotopyHom n X x₀).ker := by rfl

/-- Membership in `shapeKernel n X x₀` means `Ψ_n(α) = 1`. -/
@[simp]
theorem mem_shapeKernel_iff {n : ℕ} [NeZero n] {X : Type u} [TopologicalSpace X] {x₀ : X}
    {α : HomotopyGroup (Fin n) X x₀} :
    α ∈ shapeKernel n X x₀ ↔ shapeHomotopyHom n X x₀ α = 1 := by rfl

/-- An element belongs to `shapeKernel n X x₀` iff it lies in the kernel of `p_{𝒰#}` for every
normal pointed open cover `𝒰`. -/
theorem mem_shapeKernel_iff_forall_normal {n : ℕ} [NeZero n] {X : Type u} [TopologicalSpace X]
    {x₀ : X} {α : HomotopyGroup (Fin n) X x₀} :
    α ∈ shapeKernel n X x₀ ↔
      ∀ 𝒰 : NormalPointedOpenCover X x₀, 𝒰.1.canonicalHom 𝒰.2 n α = 1 :=
  ShapeHomotopyGroup.eq_one_iff

/-- `shapeKernel n X x₀` is the intersection of the kernels of `p_{𝒰#}` over all normal pointed
open covers `𝒰`. -/
theorem shapeKernel_eq_iInf (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X] (x₀ : X) :
    shapeKernel n X x₀ = ⨅ 𝒰 : NormalPointedOpenCover X x₀, (𝒰.1.canonicalHom 𝒰.2 n).ker := by
  ext α; simp only [mem_shapeKernel_iff_forall_normal, Subgroup.mem_iInf, MonoidHom.mem_ker]

/-- An element belongs to `shapeKernel n X x₀` iff `p_#(α) = 1` for every pointed open cover `𝒰`
and every pointed canonical map `p : (X, x₀) → (|N(𝒰)|, [U₀])`. -/
theorem mem_shapeKernel_iff_forall_isCanonicalMap {n : ℕ} [NeZero n] {X : Type u}
    [TopologicalSpace X] {x₀ : X} {α : HomotopyGroup (Fin n) X x₀} :
    α ∈ shapeKernel n X x₀ ↔
      ∀ (𝒰 : PointedOpenCover X x₀) (p : C(X, Realization 𝒰.nerve))
        (hp : 𝒰.IsCanonicalMap p), HomotopyGroup.mapHom p hp.map_basepoint α = 1 := by
  rw [mem_shapeKernel_iff_forall_normal]
  refine ⟨fun h 𝒰 p hp ↦ ?_, fun h 𝒰 ↦ ?_⟩
  · have h𝒰 : 𝒰.IsNormal := PointedOpenCover.isNormal_def.mpr ⟨p, hp⟩
    rw [← 𝒰.canonicalHom_eq_mapHom h𝒰 n hp]; exact h ⟨𝒰, h𝒰⟩
  · rw [PointedOpenCover.canonicalHom_def]
    exact h 𝒰.1 𝒰.2.chooseCanonicalMap 𝒰.2.isCanonicalMap_chooseCanonicalMap

/-- On a paracompact Hausdorff space, every pointed open cover `𝒰` is normal and
`α ∈ shapeKernel n X x₀` iff `p_{𝒰#}(α) = 1` for every pointed open cover `𝒰` of `(X, x₀)`. -/
theorem mem_shapeKernel_iff_forall_pointedOpenCover {n : ℕ} [NeZero n] {X : Type u}
    [TopologicalSpace X] [ParacompactSpace X] [T2Space X] {x₀ : X}
    {α : HomotopyGroup (Fin n) X x₀} :
    α ∈ shapeKernel n X x₀ ↔
      ∀ 𝒰 : PointedOpenCover X x₀, 𝒰.canonicalHom 𝒰.isNormal_of_paracompact n α = 1 := by
  rw [mem_shapeKernel_iff_forall_normal]
  exact ⟨fun h 𝒰 ↦ h ⟨𝒰, 𝒰.isNormal_of_paracompact⟩, fun h 𝒰 ↦ h 𝒰.1⟩

/-- Every element of `shapeKernel n X x₀` maps to `1` under any based continuous map into the weak
realization of any abstract simplicial complex (in any universe). -/
theorem mapHom_realization_eq_one_of_mem_shapeKernel {n : ℕ} [NeZero n] {X : Type u}
    [TopologicalSpace X] {x₀ : X}
    {α : HomotopyGroup (Fin n) X x₀} (hα : α ∈ shapeKernel n X x₀) {ι : Type*}
    (K : AbstractSimplicialComplex ι) (k₀ : Realization K) (f : C(X, Realization K))
    (hf : f x₀ = k₀) : HomotopyGroup.mapHom f hf α = 1 := by
  classical
  obtain ⟨γ, rfl⟩ : ∃ γ : Ω^ (Fin n) X x₀, (⟦γ⟧ : HomotopyGroup (Fin n) X x₀) = α :=
    Quotient.exists_rep α
  let cγ : HomotopyGroup (Fin n) X x₀ := ⟦γ⟧
  change HomotopyGroup.mapHom f hf cγ = 1
  obtain ⟨v₀, hv₀⟩ := K.exists_mem_openStarRealization k₀
  have hv₀_supp : v₀ ∈ k₀.1.support := (K.mem_openStarRealization_iff_mem_support).mp hv₀
  let U_fun (v : ι) : Opens X :=
    ⟨f ⁻¹' K.openStarRealization v, (K.isOpen_openStarRealization v).preimage f.continuous⟩
  have hU_cov : ∀ x : X, ∃ v : ι, x ∈ U_fun v := fun x ↦ K.exists_mem_openStarRealization (f x)
  let 𝒰 : PointedOpenCover X x₀ :=
    { toOpenCover := OpenCover.ofIndexed U_fun hU_cov
      baseSet := U_fun v₀
      baseSet_mem := ⟨v₀, rfl⟩
      basepoint_mem := by change f x₀ ∈ K.openStarRealization v₀; rwa [hf] }
  have h𝒰_norm : 𝒰.IsNormal := isNormal_openStarPreimageCover K k₀ v₀ hv₀ f hf
  obtain ⟨p, hp⟩ := PointedOpenCover.isNormal_def.mp h𝒰_norm
  have hpγ : HomotopyGroup.mapHom p hp.map_basepoint cγ = 1 :=
    (mem_shapeKernel_iff_forall_isCanonicalMap.mp hα) 𝒰 p hp
  have hu_mem : ∀ u : 𝒰.toOpenCover.NerveVertex, ∃ i : ι, U_fun i = u.1 :=
    fun u ↦ (OpenCover.mem_ofIndexed_iff (U := U_fun) (hU := hU_cov)).mp u.2.1
  let ψ : 𝒰.toOpenCover.NerveVertex → ι := fun u ↦
    if u = 𝒰.baseNerveVertex then v₀ else Classical.choose (hu_mem u)
  have hψ_set : ∀ u : 𝒰.toOpenCover.NerveVertex, U_fun (ψ u) = u.1 := fun u ↦ by
    dsimp only [ψ]; split_ifs with hu
    · subst hu; exact (PointedOpenCover.coe_baseNerveVertex 𝒰).symm
    · exact Classical.choose_spec (hu_mem u)
  let ψ_simp : PreAbstractSimplicialComplex.SimplicialMap
      𝒰.nerve.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
    { toFun := ψ
      map_face' := fun σ hσ ↦ by
        obtain ⟨hσne, x, hx⟩ := OpenCover.mem_nerve_iff.mp hσ
        rw [mem_iInter₂] at hx
        refine K.isRelLowerSet_faces.mem_of_le (support_mem K (f x)) (fun m hm ↦ ?_)
          (hσne.image ψ)
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
        have hxu : x ∈ U_fun (ψ u) := by rw [hψ_set u]; exact hx u hu
        exact (K.mem_openStarRealization_iff_mem_support).mp hxu }
  let q : C(Realization 𝒰.nerve, Realization K) := ψ_simp.realizationMap
  have hq_base : q 𝒰.baseVertex = vertex K v₀ := by
    rw [PointedOpenCover.baseVertex_def, ψ_simp.realizationMap_vertex]; simp [ψ_simp, ψ]
  have hqp_base : (q.comp p) x₀ = vertex K v₀ := by simp [hp.map_basepoint, hq_base]
  have hqpγ : HomotopyGroup.mapHom (q.comp p) hqp_base cγ = 1 := by
    rw [← HomotopyGroup.mapHom_comp q hq_base p hp.map_basepoint, MonoidHom.comp_apply,
      hpγ, map_one]
  let γ₁ : Ω^ (Fin n) (Realization K) (vertex K v₀) := _root_.GenLoop.map (q.comp p) hqp_base γ
  let γ₂ : Ω^ (Fin n) (Realization K) k₀ := _root_.GenLoop.map f hf γ
  let cγ₁ : HomotopyGroup (Fin n) (Realization K) (vertex K v₀) := ⟦γ₁⟧
  let cγ₂ : HomotopyGroup (Fin n) (Realization K) k₀ := ⟦γ₂⟧
  have hsupp_pt : ∀ x : X, ∀ m : ι, m ∈ (q (p x)).1.support ∨ m ∈ (f x).1.support →
      ∃ σ ∈ K, ∀ b : ι, b ∈ (q (p x)).1.support ∨ b ∈ (f x).1.support → b ∈ σ := by
    intro x _ _
    refine ⟨(f x).1.support, support_mem K (f x), fun b hb ↦ ?_⟩
    rcases hb with hb₁ | hb₂
    · rw [ψ_simp.realizationMap_val] at hb₁
      have hb' : b ∈ (Finsupp.mapDomain ψ (p x).1).support := hb₁
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hb')
      have hxu : x ∈ U_fun (ψ u) := by rw [hψ_set u]; exact hp.mem_of_mem_support hu
      exact (K.mem_openStarRealization_iff_mem_support).mp hxu
    · exact hb₂
  let H₀ := compactStraightLineHomotopy ((q.comp p).comp (γ : C(Fin n → unitInterval, X)))
    (f.comp (γ : C(Fin n → unitInterval, X))) (fun s m hm ↦ hsupp_pt (γ s) m hm)
  let δ_hom := compactStraightLineHomotopy (ContinuousMap.const Unit (vertex K v₀))
    (ContinuousMap.const Unit k₀) (fun _ _ _ ↦ by
      refine ⟨k₀.1.support, support_mem K k₀, fun b hb ↦ ?_⟩
      rcases hb with hb₁ | hb₂
      · simp only [ContinuousMap.const_apply, support_vertex, Finset.mem_singleton] at hb₁
        rwa [hb₁]
      · exact hb₂)
  let δ : Path (vertex K v₀) k₀ :=
    { toFun := fun t ↦ δ_hom (t, ())
      continuous_toFun := δ_hom.continuous.comp (continuous_id.prodMk continuous_const)
      source' := δ_hom.apply_zero ()
      target' := δ_hom.apply_one () }
  let H_along : TauCeti.GenLoop.HomotopyAlong δ γ₁ γ₂ :=
    { toContinuousMap := ⟨fun tp ↦ H₀ (tp.1, tp.2), H₀.continuous⟩
      map_zero_left := fun s ↦ (H₀.apply_zero s).trans
        (_root_.GenLoop.map_apply (q.comp p) hqp_base γ s).symm
      map_one_left := fun s ↦ (H₀.apply_one s).trans (_root_.GenLoop.map_apply f hf γ s).symm
      map_boundary := fun t s hs ↦ by
        have hgs : γ s = x₀ := γ.2 s hs
        apply Subtype.ext
        change ((H₀ (t, s) : Realization K) : ι →₀ ℝ) = (δ_hom (t, ())).1
        rw [compactStraightLineHomotopy_val, compactStraightLineHomotopy_val]
        change (1 - (t : ℝ)) • (q (p (γ s))).1 + (t : ℝ) • (f (γ s)).1 =
          (1 - (t : ℝ)) • (vertex K v₀).1 + (t : ℝ) • k₀.1
        rw [hgs, hp.map_basepoint, hq_base, hf] }
  have htrans : cγ₂ = TauCeti.homotopyGroupMulEquivOfPath δ cγ₁ :=
    (Quotient.sound (s := GenLoop.Homotopic.setoid (Fin n) k₀) H_along.homotopic_transport).trans
      ((TauCeti.homotopyGroupTransport_mk δ γ₁).symm.trans
        (TauCeti.homotopyGroupMulEquivOfPath_apply δ cγ₁).symm)
  have hcγ₂ : HomotopyGroup.mapHom f hf cγ = cγ₂ := by
    rw [HomotopyGroup.mapHom_apply]; exact HomotopyGroup.map_mk f hf γ
  have hcγ₁ : cγ₁ = HomotopyGroup.mapHom (q.comp p) hqp_base cγ := by
    rw [HomotopyGroup.mapHom_apply]; exact (HomotopyGroup.map_mk (q.comp p) hqp_base γ).symm
  rw [hcγ₂, htrans, hcγ₁, hqpγ, map_one]

/-- Polyhedral approximation characterization of `ker(Ψ_n)`: `α ∈ shapeKernel n X x₀` iff
`f_#(α) = 1` for every based continuous map `f : (X, x₀) → (|K|, k₀)` into the weak realization of
an abstract simplicial complex `K`. -/
theorem mem_shapeKernel_iff_forall_realization {n : ℕ} [NeZero n] {X : Type u}
    [TopologicalSpace X] {x₀ : X}
    {α : HomotopyGroup (Fin n) X x₀} :
    α ∈ shapeKernel n X x₀ ↔
      ∀ {ι : Type u} (K : AbstractSimplicialComplex ι) (k₀ : Realization K)
        (f : C(X, Realization K)) (hf : f x₀ = k₀), HomotopyGroup.mapHom f hf α = 1 :=
  ⟨fun hα _ K k₀ f hf ↦ mapHom_realization_eq_one_of_mem_shapeKernel hα K k₀ f hf, fun h ↦
    mem_shapeKernel_iff_forall_isCanonicalMap.mpr fun 𝒰 p hp ↦
      h 𝒰.nerve 𝒰.baseVertex p hp.map_basepoint⟩

/-- A pointed space `(X, x₀)` is `π_n`-*shape injective* if the canonical homomorphism
`Ψ_n : π_n(X, x₀) →* π̌_n(X, x₀)` is injective. -/
def IsPiShapeInjective (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X] (x₀ : X) : Prop :=
  Function.Injective (shapeHomotopyHom n X x₀)

/-- Defining characterization of `IsPiShapeInjective`. -/
theorem isPiShapeInjective_def (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X] (x₀ : X) :
    IsPiShapeInjective n X x₀ ↔ Function.Injective (shapeHomotopyHom n X x₀) := by rfl

/-- `(X, x₀)` is `π_n`-shape injective if and only if `shapeKernel n X x₀ = ⊥`. -/
theorem isPiShapeInjective_iff_shapeKernel_eq_bot {n : ℕ} [NeZero n] {X : Type u}
    [TopologicalSpace X] {x₀ : X} :
    IsPiShapeInjective n X x₀ ↔ shapeKernel n X x₀ = ⊥ :=
  (MonoidHom.ker_eq_bot_iff (shapeHomotopyHom n X x₀)).symm

/-- A pointed space `(X, x₀)` is `π_n`-shape injective iff every nontrivial element of `π_n(X, x₀)`
has nontrivial image in `π_n(|K|, k₀)` for some based continuous map into a weak simplicial
realization. -/
theorem isPiShapeInjective_iff_forall_ne_one_exists_realization {n : ℕ} [NeZero n] {X : Type u}
    [TopologicalSpace X] {x₀ : X} :
    IsPiShapeInjective n X x₀ ↔
      ∀ α : HomotopyGroup (Fin n) X x₀, α ≠ 1 →
        ∃ (ι : Type u) (K : AbstractSimplicialComplex ι) (k₀ : Realization K)
          (f : C(X, Realization K)) (hf : f x₀ = k₀), HomotopyGroup.mapHom f hf α ≠ 1 := by
  rw [isPiShapeInjective_iff_shapeKernel_eq_bot, Subgroup.eq_bot_iff_forall]
  refine ⟨fun h α hα ↦ ?_, fun h α hα ↦ ?_⟩
  · by_contra! hall
    exact hα (h α (mem_shapeKernel_iff_forall_realization.mpr fun K k₀ f hf ↦ hall _ K k₀ f hf))
  · by_contra hne
    obtain ⟨ι, K, k₀, f, hf, hmap⟩ := h α hne
    exact hmap ((mem_shapeKernel_iff_forall_realization.mp hα) K k₀ f hf)

/-! ### Functoriality and naturality of `π̌_n` and `Ψ_n` -/

private theorem shapeHomotopyMap_coherent (n : ℕ) [NeZero n] {X : Type u} [TopologicalSpace X]
    {x₀ : X} {Y : Type v} [TopologicalSpace Y] {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    ⦃𝒱₂ 𝒱₁ : NormalPointedOpenCover Y y₀⦄ (h : 𝒱₂.1.Refines 𝒱₁.1) :
    (PointedOpenCover.bondingHom h).comp
        ((PointedOpenCover.comapNerveHom f hf 𝒱₂.1).comp
          (shapeHomotopyProj n (𝒱₂.comap f hf))) =
      (PointedOpenCover.comapNerveHom f hf 𝒱₁.1).comp
        (shapeHomotopyProj n (𝒱₁.comap f hf)) := by
  ext a
  simp only [MonoidHom.coe_comp, Function.comp_apply]
  have hcomm := DFunLike.congr_fun
    (PointedOpenCover.bondingHom_comp_comapNerveHom (n := n) f hf h)
    (shapeHomotopyProj n (𝒱₂.comap f hf) a)
  simp only [MonoidHom.coe_comp, Function.comp_apply] at hcomm
  rw [hcomm]; congr 1
  exact bondingHom_shapeHomotopyProj
    (𝒱 := 𝒱₂.comap f hf) (𝒰 := 𝒱₁.comap f hf) (PointedOpenCover.comap_mono f hf h) a

/-- Induced homomorphism `f̌_# : π̌_n(X, x₀) →* π̌_n(Y, y₀)` on Čech (shape) homotopy groups along a
based continuous map `f : (X, x₀) → (Y, y₀)`. -/
def shapeHomotopyMap (n : ℕ) [NeZero n] {X : Type u} [TopologicalSpace X] {x₀ : X}
    {Y : Type v} [TopologicalSpace Y] {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) :
    ShapeHomotopyGroup n X x₀ →* ShapeHomotopyGroup n Y y₀ :=
  ShapeHomotopyGroup.lift
    (fun 𝒱 ↦ (PointedOpenCover.comapNerveHom f hf 𝒱.1).comp
      (shapeHomotopyProj n (𝒱.comap f hf)))
    (shapeHomotopyMap_coherent n f hf)

/-- Coordinate evaluation of `shapeHomotopyMap` at a normal pointed open cover `𝒱` of `(Y, y₀)`. -/
@[simp]
theorem shapeHomotopyProj_shapeHomotopyMap_apply {n : ℕ} [NeZero n] {X : Type u}
    [TopologicalSpace X] {x₀ : X} {Y : Type v} [TopologicalSpace Y] {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) (𝒱 : NormalPointedOpenCover Y y₀)
    (a : ShapeHomotopyGroup n X x₀) :
    shapeHomotopyProj n 𝒱 (shapeHomotopyMap n f hf a) =
      PointedOpenCover.comapNerveHom f hf 𝒱.1
        (shapeHomotopyProj n (𝒱.comap f hf) a) := by rfl

/-- The identity based continuous map induces the identity homomorphism on `π̌_n(X, x₀)`. -/
@[simp]
theorem shapeHomotopyMap_id (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X] (x₀ : X) :
    shapeHomotopyMap n (x₀ := x₀) (y₀ := x₀) (ContinuousMap.id X) rfl =
      MonoidHom.id (ShapeHomotopyGroup n X x₀) := by
  have hid : ContinuousMap.id X x₀ = x₀ := rfl
  ext a 𝒰
  change shapeHomotopyProj n 𝒰 (shapeHomotopyMap n (ContinuousMap.id X) hid a) =
    shapeHomotopyProj n 𝒰 a
  rw [shapeHomotopyProj_shapeHomotopyMap_apply (ContinuousMap.id X) hid 𝒰 a]
  have href : (𝒰.comap (ContinuousMap.id X) hid).1.Refines 𝒰.1 := by
    refine ⟨fun V hV ↦ ?_, Subset.rfl⟩
    obtain ⟨U, hU, rfl⟩ := (OpenCover.mem_comap_iff (f := ContinuousMap.id X)).mp hV
    exact ⟨U, hU, Subset.rfl⟩
  rw [PointedOpenCover.comapNerveHom_id_eq_bondingHom 𝒰.1 hid href]
  exact bondingHom_shapeHomotopyProj (𝒱 := 𝒰.comap (ContinuousMap.id X) hid) (𝒰 := 𝒰) href a

/-- Functoriality of `shapeHomotopyMap` under composition of based continuous maps. -/
theorem shapeHomotopyMap_comp (n : ℕ) [NeZero n] {X : Type u} [TopologicalSpace X] {x₀ : X}
    {Y : Type v} [TopologicalSpace Y] {y₀ : Y} {Z : Type w} [TopologicalSpace Z] {z₀ : Z}
    (g : C(Y, Z)) (hg : g y₀ = z₀) (f : C(X, Y)) (hf : f x₀ = y₀) :
    (shapeHomotopyMap n g hg).comp (shapeHomotopyMap n f hf) =
      shapeHomotopyMap n (g.comp f) (by simp [hf, hg]) := by
  have hgf : (g.comp f) x₀ = z₀ := by simp [hf, hg]
  ext a 𝒲
  simp only [MonoidHom.coe_comp, Function.comp_apply, shapeHomotopyProj_shapeHomotopyMap_apply]
  let 𝒲_gf : NormalPointedOpenCover X x₀ := 𝒲.comap (g.comp f) hgf
  let 𝒲_gf' : NormalPointedOpenCover X x₀ := (𝒲.comap g hg).comap f hf
  have href : 𝒲_gf.1.Refines 𝒲_gf'.1 :=
    (PointedOpenCover.ext (OpenCover.comap_comp g f 𝒲.1.toOpenCover) rfl : 𝒲_gf.1 = 𝒲_gf'.1) ▸
      PointedOpenCover.Refines.refl 𝒲_gf.1
  change PointedOpenCover.comapNerveHom g hg 𝒲.1
      (PointedOpenCover.comapNerveHom f hf (𝒲.comap g hg).1 (shapeHomotopyProj n 𝒲_gf' a)) =
    PointedOpenCover.comapNerveHom (g.comp f) hgf 𝒲.1 (shapeHomotopyProj n 𝒲_gf a)
  rw [← bondingHom_shapeHomotopyProj href a]
  exact DFunLike.congr_fun
    (PointedOpenCover.comapNerveHom_comp_bondingHom g hg f hf hgf 𝒲.1 href)
    (shapeHomotopyProj n 𝒲_gf a)

/-- Pointwise functoriality of `shapeHomotopyMap` under composition of based continuous maps. -/
@[simp]
theorem shapeHomotopyMap_shapeHomotopyMap_apply {n : ℕ} [NeZero n] {X : Type u}
    [TopologicalSpace X] {x₀ : X} {Y : Type v} [TopologicalSpace Y] {y₀ : Y}
    {Z : Type w} [TopologicalSpace Z] {z₀ : Z} (g : C(Y, Z)) (hg : g y₀ = z₀)
    (f : C(X, Y)) (hf : f x₀ = y₀) (a : ShapeHomotopyGroup n X x₀) :
    shapeHomotopyMap n g hg (shapeHomotopyMap n f hf a) =
      shapeHomotopyMap n (g.comp f) (by simp [hf, hg]) a :=
  DFunLike.congr_fun (shapeHomotopyMap_comp n g hg f hf) a

/-- Naturality of the canonical homomorphism `Ψ_n` along based continuous maps:
`f̌_# ∘ Ψ_n(X, x₀) = Ψ_n(Y, y₀) ∘ f_#`. -/
theorem shapeHomotopyMap_comp_shapeHomotopyHom (n : ℕ) [NeZero n] {X : Type u}
    [TopologicalSpace X] {x₀ : X} {Y : Type v} [TopologicalSpace Y] {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) :
    (shapeHomotopyMap n f hf).comp (shapeHomotopyHom n X x₀) =
      (shapeHomotopyHom n Y y₀).comp (HomotopyGroup.mapHom f hf) := by
  ext α 𝒱
  simp only [MonoidHom.coe_comp, Function.comp_apply, shapeHomotopyProj_shapeHomotopyMap_apply,
    shapeHomotopyProj_shapeHomotopyHom_apply]
  exact DFunLike.congr_fun (PointedOpenCover.comapNerveHom_comp_canonicalHom f hf 𝒱.2
    (PointedOpenCover.isNormal_comap f hf 𝒱.2)) α

/-- Pointwise naturality `shapeHomotopyMap n f hf (Ψ_n α) = Ψ_n (f_# α)`. -/
@[simp]
theorem shapeHomotopyMap_shapeHomotopyHom_apply {n : ℕ} [NeZero n] {X : Type u}
    [TopologicalSpace X] {x₀ : X} {Y : Type v} [TopologicalSpace Y] {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) (α : HomotopyGroup (Fin n) X x₀) :
    shapeHomotopyMap n f hf (shapeHomotopyHom n X x₀ α) =
      shapeHomotopyHom n Y y₀ (HomotopyGroup.mapHom f hf α) :=
  DFunLike.congr_fun (shapeHomotopyMap_comp_shapeHomotopyHom n f hf) α

/-- Based continuous maps send `shapeKernel n X x₀` into `shapeKernel n Y y₀`. -/
theorem mapHom_shapeKernel_le {n : ℕ} [NeZero n] {X : Type u} [TopologicalSpace X] {x₀ : X}
    {Y : Type v} [TopologicalSpace Y] {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) :
    (shapeKernel n X x₀).map (HomotopyGroup.mapHom f hf) ≤ shapeKernel n Y y₀ := by
  rintro _ ⟨α, hα, rfl⟩
  change α ∈ shapeKernel n X x₀ at hα; change HomotopyGroup.mapHom f hf α ∈ shapeKernel n Y y₀
  rw [mem_shapeKernel_iff] at hα ⊢
  rw [← shapeHomotopyMap_shapeHomotopyHom_apply f hf α, hα, map_one]

end Papers.arxiv_2208_06645
