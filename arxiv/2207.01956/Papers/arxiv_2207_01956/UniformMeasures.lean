module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Pachl, "An embedding theorem for
   uniform measures on topological groups", arXiv:2207.01956 (v4),
   https://arxiv.org/abs/2207.01956. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.UniformConvergenceCLM
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import TauCeti.Analysis.Normed.Order.PositiveLinearMap
public import TauCeti.Topology.ContinuousMap.Bounded.UniformContinuous

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Uniform measures and dual topologies on $U_b(X)$

Formalization of Section 2.3 of Jan Pachl, *An embedding theorem for uniform measures on
topological groups* (`arXiv:2207.01956v4`), together with the canonical Banach-space isometric
bridge between `BoundedUniformContinuousFunction X` and
`BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ`.

## Main declarations
- `BoundedUniformContinuousFunction`: the Banach lattice $U_b(X)$ of bounded uniformly continuous
  real-valued functions on a uniform space $X$, functorial pullback `precomp`, and the canonical
  isometric linear equivalence `toUniformContinuousSubmoduleEquiv` to
  `BoundedContinuousFunction.uniformContinuousSubmodule`.
- `IsUEB`: the family $\mathsf{UEB}(X)$ of uniformly equicontinuous, norm-bounded subsets of
  $U_b(X)$ and its closure properties.
- `UbDual`, `posPart`, `negPart`: the Banach dual $U_b(X)^*$ and Riesz–Kantorovich lattice
  decomposition $\mathfrak{m} = \mathfrak{m}^+ - \mathfrak{m}^-$.
- `uebUniformSpace`, `uebTopologicalSpace`, `weakUbTopologicalSpace`: the $\mathsf{UEB}$
  uniformity/topology and $U_b(X)$-weak topology on $U_b(X)^*$, plus Banach–Alaoglu compactness.
- `pointMass`, `molecularSubmodule`, `positiveMolecularSet`, `uniformMeasureSet`,
  `UniformMeasure`, `PositiveUniformMeasure`, `UniformMeasure.map`: point masses $\partial(x)$,
  molecular measures $\mathsf{Mol}(X)$, uniform measures $\mathfrak{M}_u(X)$, and pushforward.

## Source correspondence
- `main.tex` Section 2.3 (lines 426–504)
- Canonical isometric bridge to `BoundedContinuousFunction.uniformContinuousSubmodule`

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function Set Topology
open scoped BoundedContinuousFunction NNReal Pointwise UniformConvergence Uniformity

namespace Papers.arxiv_2207_01956

private lemma uniformEquicontinuous_real_iff {X ι : Type*} [UniformSpace X] (F : ι → X → ℝ) :
    UniformEquicontinuous F ↔
      ∀ ε > 0, ∃ U ∈ 𝓤 X, ∀ {x y : X}, (x, y) ∈ U → ∀ i : ι, dist (F i x) (F i y) < ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h U hU ↦ ?_⟩
  · obtain ⟨V, hV, hVH⟩ := Filter.eventually_iff_exists_mem.1 (h _ (Metric.dist_mem_uniformity hε))
    exact ⟨V, hV, fun hxy i ↦ hVH _ hxy i⟩
  · obtain ⟨ε, hε, hεU⟩ := (Metric.uniformity_basis_dist (α := ℝ)).mem_iff.1 hU
    obtain ⟨V, hV, hVH⟩ := h ε hε
    filter_upwards [hV] with p hp i
    exact hεU (hVH hp i)

/-! ### Bounded uniformly continuous functions $U_b(X)$ -/

/-- The space $U_b(X)$ of bounded uniformly continuous real-valued functions on a uniform space
`X`. -/
structure BoundedUniformContinuousFunction (X : Type*) [UniformSpace X] where
  /-- The underlying real-valued function. -/
  toFun : X → ℝ
  /-- Uniform continuity of the underlying function. -/
  uniformContinuous_toFun : UniformContinuous toFun
  /-- Uniform boundedness of the range in `ℝ`. -/
  map_bounded' : ∃ C, ∀ x y, dist (toFun x) (toFun y) ≤ C

namespace BoundedUniformContinuousFunction

section Basic

variable {X : Type*} [UniformSpace X]

instance instFunLike : FunLike (BoundedUniformContinuousFunction X) X ℝ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- Two bounded uniformly continuous functions are equal if they agree pointwise. -/
@[ext]
theorem ext {f g : BoundedUniformContinuousFunction X} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem coe_mk (f : X → ℝ) (hu : UniformContinuous f) (hb : ∃ C, ∀ x y, dist (f x) (f y) ≤ C) :
    (mk f hu hb : X → ℝ) = f :=
  rfl

/-- Forget uniform continuity to view an element of $U_b(X)$ as a bounded continuous function. -/
def toBoundedContinuousFunction (f : BoundedUniformContinuousFunction X) : X →ᵇ ℝ where
  toFun := f.toFun
  continuous_toFun := f.uniformContinuous_toFun.continuous
  map_bounded' := f.map_bounded'

@[simp]
theorem coe_toBoundedContinuousFunction (f : BoundedUniformContinuousFunction X) :
    (f.toBoundedContinuousFunction : X → ℝ) = f :=
  rfl

theorem toBoundedContinuousFunction_injective :
    Function.Injective (toBoundedContinuousFunction (X := X)) := fun _ _ h ↦
  ext fun x ↦ DFunLike.congr_fun h x

instance instNormedAddCommGroup : NormedAddCommGroup (BoundedUniformContinuousFunction X) where
  zero := ⟨0, uniformContinuous_const, ⟨0, fun _ _ ↦ by simp⟩⟩
  add f g := ⟨f + g, f.uniformContinuous_toFun.add g.uniformContinuous_toFun,
    (f.toBoundedContinuousFunction + g.toBoundedContinuousFunction).map_bounded'⟩
  neg f := ⟨-f, f.uniformContinuous_toFun.neg, (-f.toBoundedContinuousFunction).map_bounded'⟩
  sub f g := ⟨f - g, f.uniformContinuous_toFun.sub g.uniformContinuous_toFun,
    (f.toBoundedContinuousFunction - g.toBoundedContinuousFunction).map_bounded'⟩
  nsmul := @nsmulRec (BoundedUniformContinuousFunction X)
    ⟨⟨0, uniformContinuous_const, ⟨0, fun _ _ ↦ by simp⟩⟩⟩
    ⟨fun f g ↦ ⟨f + g, f.uniformContinuous_toFun.add g.uniformContinuous_toFun,
      (f.toBoundedContinuousFunction + g.toBoundedContinuousFunction).map_bounded'⟩⟩
  zsmul := @zsmulRec (BoundedUniformContinuousFunction X)
    ⟨⟨0, uniformContinuous_const, ⟨0, fun _ _ ↦ by simp⟩⟩⟩
    ⟨fun f g ↦ ⟨f + g, f.uniformContinuous_toFun.add g.uniformContinuous_toFun,
      (f.toBoundedContinuousFunction + g.toBoundedContinuousFunction).map_bounded'⟩⟩
    ⟨fun f ↦ ⟨-f, f.uniformContinuous_toFun.neg, (-f.toBoundedContinuousFunction).map_bounded'⟩⟩
    (@nsmulRec (BoundedUniformContinuousFunction X)
      ⟨⟨0, uniformContinuous_const, ⟨0, fun _ _ ↦ by simp⟩⟩⟩
      ⟨fun f g ↦ ⟨f + g, f.uniformContinuous_toFun.add g.uniformContinuous_toFun,
        (f.toBoundedContinuousFunction + g.toBoundedContinuousFunction).map_bounded'⟩⟩)
  add_assoc f g h := ext fun x ↦ add_assoc (f x) (g x) (h x)
  zero_add f := ext fun x ↦ zero_add (f x)
  add_zero f := ext fun x ↦ add_zero (f x)
  neg_add_cancel f := ext fun x ↦ neg_add_cancel (f x)
  add_comm f g := ext fun x ↦ add_comm (f x) (g x)
  sub_eq_add_neg f g := ext fun x ↦ sub_eq_add_neg (f x) (g x)
  norm f := ‖f.toBoundedContinuousFunction‖
  dist f g := dist f.toBoundedContinuousFunction g.toBoundedContinuousFunction
  dist_self f := dist_self f.toBoundedContinuousFunction
  dist_comm f g := dist_comm f.toBoundedContinuousFunction g.toBoundedContinuousFunction
  dist_triangle f g h :=
    dist_triangle f.toBoundedContinuousFunction g.toBoundedContinuousFunction
      h.toBoundedContinuousFunction
  eq_of_dist_eq_zero h := toBoundedContinuousFunction_injective (eq_of_dist_eq_zero h)
  dist_eq f g := (dist_comm _ _).trans
    ((dist_eq_norm_sub g.toBoundedContinuousFunction f.toBoundedContinuousFunction).trans
      (by rw [sub_eq_neg_add]; rfl))

instance instSMul : SMul ℝ (BoundedUniformContinuousFunction X) where
  smul c f := ⟨c • (f : X → ℝ), (uniformContinuous_const_smul c).comp f.uniformContinuous_toFun,
    (c • f.toBoundedContinuousFunction).map_bounded'⟩

@[simp] theorem coe_zero : ((0 : BoundedUniformContinuousFunction X) : X → ℝ) = 0 := rfl
@[simp] theorem zero_apply (x : X) : (0 : BoundedUniformContinuousFunction X) x = 0 := rfl
@[simp] theorem coe_add (f g : BoundedUniformContinuousFunction X) :
    ((f + g : BoundedUniformContinuousFunction X) : X → ℝ) = f + g := rfl
@[simp] theorem add_apply (f g : BoundedUniformContinuousFunction X) (x : X) :
    (f + g) x = f x + g x := rfl
@[simp] theorem coe_neg (f : BoundedUniformContinuousFunction X) :
    ((-f : BoundedUniformContinuousFunction X) : X → ℝ) = -f := rfl
@[simp] theorem neg_apply (f : BoundedUniformContinuousFunction X) (x : X) :
    (-f) x = -f x := rfl
@[simp] theorem coe_sub (f g : BoundedUniformContinuousFunction X) :
    ((f - g : BoundedUniformContinuousFunction X) : X → ℝ) = f - g := rfl
@[simp] theorem sub_apply (f g : BoundedUniformContinuousFunction X) (x : X) :
    (f - g) x = f x - g x := rfl
@[simp] theorem coe_smul (c : ℝ) (f : BoundedUniformContinuousFunction X) :
    ((c • f : BoundedUniformContinuousFunction X) : X → ℝ) = c • (f : X → ℝ) := rfl
@[simp] theorem smul_apply (c : ℝ) (f : BoundedUniformContinuousFunction X) (x : X) :
    (c • f) x = c * f x := rfl

instance instModule : Module ℝ (BoundedUniformContinuousFunction X) where
  one_smul f := ext fun x ↦ one_smul ℝ (f x)
  mul_smul a b f := ext fun x ↦ mul_smul a b (f x)
  smul_zero a := ext fun _ ↦ smul_zero a
  smul_add a f g := ext fun x ↦ smul_add a (f x) (g x)
  add_smul a b f := ext fun x ↦ add_smul a b (f x)
  zero_smul f := ext fun x ↦ zero_smul ℝ (f x)

instance instLattice : Lattice (BoundedUniformContinuousFunction X) where
  le f g := ∀ x, f x ≤ g x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ x := (h₁ x).trans (h₂ x)
  le_antisymm _ _ h₁ h₂ := ext fun x ↦ le_antisymm (h₁ x) (h₂ x)
  sup f g := ⟨fun x ↦ max (f x) (g x), by
    have huc : UniformContinuous (fun x : X ↦ (1 / 2 : ℝ) • (f x + g x + ‖f x - g x‖)) :=
      (uniformContinuous_const_smul (1 / 2 : ℝ)).comp
        ((f.uniformContinuous_toFun.add g.uniformContinuous_toFun).add
          (uniformContinuous_norm.comp
            (f.uniformContinuous_toFun.sub g.uniformContinuous_toFun)))
    convert huc using 1
    ext x
    simp only [Real.norm_eq_abs, smul_eq_mul]
    rcases le_total (f x) (g x) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring,
    (f.toBoundedContinuousFunction ⊔ g.toBoundedContinuousFunction).map_bounded'⟩
  le_sup_left _ _ x := le_max_left _ _
  le_sup_right _ _ x := le_max_right _ _
  sup_le _ _ _ h₁ h₂ x := max_le (h₁ x) (h₂ x)
  inf f g := ⟨fun x ↦ min (f x) (g x), by
    have huc : UniformContinuous (fun x : X ↦ (1 / 2 : ℝ) • (f x + g x - ‖f x - g x‖)) :=
      (uniformContinuous_const_smul (1 / 2 : ℝ)).comp
        ((f.uniformContinuous_toFun.add g.uniformContinuous_toFun).sub
          (uniformContinuous_norm.comp
            (f.uniformContinuous_toFun.sub g.uniformContinuous_toFun)))
    convert huc using 1
    ext x
    simp only [Real.norm_eq_abs, smul_eq_mul]
    rcases le_total (f x) (g x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring,
    (f.toBoundedContinuousFunction ⊓ g.toBoundedContinuousFunction).map_bounded'⟩
  inf_le_left _ _ x := min_le_left _ _
  inf_le_right _ _ x := min_le_right _ _
  le_inf _ _ _ h₁ h₂ x := le_min (h₁ x) (h₂ x)

@[simp] theorem sup_apply (f g : BoundedUniformContinuousFunction X) (x : X) :
    (f ⊔ g) x = max (f x) (g x) := rfl
@[simp] theorem inf_apply (f g : BoundedUniformContinuousFunction X) (x : X) :
    (f ⊓ g) x = min (f x) (g x) := rfl

theorem le_def {f g : BoundedUniformContinuousFunction X} : f ≤ g ↔ ∀ x, f x ≤ g x :=
  Iff.rfl

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (BoundedUniformContinuousFunction X) where
  add_le_add_left _ _ h c x := add_le_add_left (h x) (c x)

instance instPosSMulMono : PosSMulMono ℝ (BoundedUniformContinuousFunction X) where
  smul_le_smul_of_nonneg_left _ hc _ _ h x := mul_le_mul_of_nonneg_left (h x) hc

instance instNormedSpace : NormedSpace ℝ (BoundedUniformContinuousFunction X) where
  norm_smul_le c f := norm_smul_le c f.toBoundedContinuousFunction

instance instHasSolidNorm : HasSolidNorm (BoundedUniformContinuousFunction X) where
  solid {f g} h := @HasSolidNorm.solid (X →ᵇ ℝ) _ _ _ f.toBoundedContinuousFunction
    g.toBoundedContinuousFunction (fun x ↦ le_def.1 h x)

@[simp]
theorem norm_toBoundedContinuousFunction (f : BoundedUniformContinuousFunction X) :
    ‖f.toBoundedContinuousFunction‖ = ‖f‖ :=
  rfl

@[simp]
theorem dist_toBoundedContinuousFunction (f g : BoundedUniformContinuousFunction X) :
    dist f.toBoundedContinuousFunction g.toBoundedContinuousFunction = dist f g :=
  rfl

theorem isUniformInducing_toBoundedContinuousFunction :
    IsUniformInducing (toBoundedContinuousFunction (X := X)) where
  comap_uniformity := Filter.ext fun U ↦ by
    simp only [Filter.mem_comap, Metric.mem_uniformity_dist]
    refine ⟨?_, ?_⟩
    · rintro ⟨V, ⟨ε, hε, hV⟩, hsub⟩
      exact ⟨ε, hε, fun {a b} hab ↦ hsub (hV hab)⟩
    · rintro ⟨ε, hε, hU⟩
      exact ⟨{p : (X →ᵇ ℝ) × (X →ᵇ ℝ) | dist p.1 p.2 < ε}, ⟨ε, hε, fun _ _ hab ↦ hab⟩,
        fun {p} hp ↦ hU hp⟩

theorem isClosed_range_toBoundedContinuousFunction :
    IsClosed (Set.range (toBoundedContinuousFunction (X := X))) := by
  refine isClosed_of_closure_subset fun f hf ↦ ?_
  have huc : UniformContinuous f := by
    rw [UniformContinuous, (Metric.uniformity_basis_dist (α := ℝ)).tendsto_right_iff]
    intro ε hε
    obtain ⟨_, ⟨g, rfl⟩, hfg⟩ := Metric.mem_closure_iff.1 hf (ε / 3) (by positivity)
    have hg_uc : ∀ᶠ p : X × X in 𝓤 X, dist (g p.1) (g p.2) < ε / 3 :=
      (Metric.uniformity_basis_dist (α := ℝ)).tendsto_right_iff.1 g.uniformContinuous_toFun
        (ε / 3) (by positivity)
    filter_upwards [hg_uc] with p hp
    have h1 : dist (f p.1) (g p.1) < ε / 3 :=
      (BoundedContinuousFunction.dist_coe_le_dist p.1).trans_lt hfg
    have h2 : dist (g p.2) (f p.2) < ε / 3 :=
      (BoundedContinuousFunction.dist_coe_le_dist p.2).trans_lt (by rwa [dist_comm])
    calc dist (f p.1) (f p.2)
        ≤ dist (f p.1) (g p.1) + dist (g p.1) (g p.2) + dist (g p.2) (f p.2) :=
          dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 hp) h2
      _ = ε := by ring
  exact ⟨⟨f, huc, f.map_bounded'⟩, rfl⟩

instance instCompleteSpace : CompleteSpace (BoundedUniformContinuousFunction X) := by
  rw [completeSpace_iff_isComplete_range isUniformInducing_toBoundedContinuousFunction]
  exact isClosed_range_toBoundedContinuousFunction.isComplete

theorem apply_le_norm (f : BoundedUniformContinuousFunction X) (x : X) : f x ≤ ‖f‖ :=
  f.toBoundedContinuousFunction.apply_le_norm x

theorem neg_norm_le_apply (f : BoundedUniformContinuousFunction X) (x : X) : -‖f‖ ≤ f x :=
  f.toBoundedContinuousFunction.neg_norm_le_apply x

theorem abs_apply_le_norm (f : BoundedUniformContinuousFunction X) (x : X) : |f x| ≤ ‖f‖ :=
  f.toBoundedContinuousFunction.norm_coe_le_norm x

theorem norm_le {f : BoundedUniformContinuousFunction X} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ x, |f x| ≤ C :=
  f.toBoundedContinuousFunction.norm_le hC

variable (X) in
/-- The constant function `x ↦ c` in $U_b(X)$. -/
def const (c : ℝ) : BoundedUniformContinuousFunction X where
  toFun _ := c
  uniformContinuous_toFun := uniformContinuous_const
  map_bounded' := ⟨0, fun _ _ ↦ by simp⟩

@[simp]
theorem const_apply (c : ℝ) (x : X) : const X c x = c :=
  rfl

variable (X) in
/-- The constant unit function `x ↦ 1` in $U_b(X)$. -/
def one : BoundedUniformContinuousFunction X :=
  const X 1

@[simp]
theorem one_apply (x : X) : one X x = 1 :=
  rfl

theorem norm_const_le (c : ℝ) : ‖const X c‖ ≤ |c| :=
  (norm_le (abs_nonneg c)).2 fun _ ↦ le_rfl

theorem norm_one_le : ‖one X‖ ≤ 1 := by
  have h := norm_const_le (X := X) 1
  simpa [one] using h

theorem le_norm_smul_one (f : BoundedUniformContinuousFunction X) : f ≤ ‖f‖ • one X :=
  le_def.2 fun x ↦ by simpa using f.apply_le_norm x

/-- Functorial pullback `g ↦ g ∘ φ` along a uniformly continuous map `φ : X → Y`. -/
def precomp {Y : Type*} [UniformSpace Y] {φ : X → Y} (hφ : UniformContinuous φ) :
    BoundedUniformContinuousFunction Y →L[ℝ] BoundedUniformContinuousFunction X :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        ⟨g ∘ φ, g.uniformContinuous_toFun.comp hφ,
          let ⟨C, hC⟩ := g.map_bounded'; ⟨C, fun x y ↦ hC (φ x) (φ y)⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ ext fun _ ↦ rfl }
    1
    (fun g ↦ by
      rw [one_mul, norm_le (norm_nonneg g)]
      intro x
      exact g.abs_apply_le_norm (φ x))

@[simp]
theorem precomp_apply {Y : Type*} [UniformSpace Y] {φ : X → Y} (hφ : UniformContinuous φ)
    (g : BoundedUniformContinuousFunction Y) (x : X) :
    precomp hφ g x = g (φ x) := by
  simp [precomp]

theorem norm_precomp_le {Y : Type*} [UniformSpace Y] {φ : X → Y} (hφ : UniformContinuous φ)
    (g : BoundedUniformContinuousFunction Y) :
    ‖precomp hφ g‖ ≤ ‖g‖ := by
  have h := (precomp hφ).opNorm_le_bound zero_le_one (fun f ↦ by
    rw [one_mul, norm_le (norm_nonneg f)]
    intro x
    exact f.abs_apply_le_norm (φ x))
  exact ((precomp hφ).le_opNorm g).trans (by nlinarith [norm_nonneg g])

theorem precomp_monotone {Y : Type*} [UniformSpace Y] {φ : X → Y} (hφ : UniformContinuous φ)
    {g₁ g₂ : BoundedUniformContinuousFunction Y} (h : g₁ ≤ g₂) :
    precomp hφ g₁ ≤ precomp hφ g₂ :=
  le_def.2 fun x ↦ le_def.1 h (φ x)

@[simp]
theorem precomp_const {Y : Type*} [UniformSpace Y] {φ : X → Y} (hφ : UniformContinuous φ)
    (c : ℝ) :
    precomp hφ (const Y c) = const X c :=
  ext fun _ ↦ rfl

@[simp]
theorem precomp_one {Y : Type*} [UniformSpace Y] {φ : X → Y} (hφ : UniformContinuous φ) :
    precomp hφ (one Y) = one X :=
  ext fun _ ↦ rfl

/-- The canonical isometric linear equivalence between `BoundedUniformContinuousFunction X` and
the closed submodule `BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ`. -/
def toUniformContinuousSubmoduleEquiv :
    BoundedUniformContinuousFunction X ≃ₗᵢ[ℝ]
      BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ where
  toFun f :=
    ⟨f.toBoundedContinuousFunction,
      (BoundedContinuousFunction.mem_uniformContinuousSubmodule _).2 f.uniformContinuous_toFun⟩
  invFun g :=
    ⟨g.1, (BoundedContinuousFunction.mem_uniformContinuousSubmodule _).1 g.2, g.1.map_bounded'⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  norm_map' _ := rfl

@[simp]
theorem toUniformContinuousSubmoduleEquiv_apply (f : BoundedUniformContinuousFunction X) (x : X) :
    ((toUniformContinuousSubmoduleEquiv f : X →ᵇ ℝ) : X → ℝ) x = f x :=
  rfl

@[simp]
theorem toUniformContinuousSubmoduleEquiv_symm_apply
    (g : BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ) (x : X) :
    toUniformContinuousSubmoduleEquiv.symm g x = g.1 x :=
  rfl

theorem toUniformContinuousSubmoduleEquiv_le_iff {f g : BoundedUniformContinuousFunction X} :
    f ≤ g ↔ (toUniformContinuousSubmoduleEquiv f : X →ᵇ ℝ) ≤
      (toUniformContinuousSubmoduleEquiv g : X →ᵇ ℝ) :=
  Iff.rfl

end Basic

end BoundedUniformContinuousFunction

/-! ### $\mathsf{UEB}(X)$ subsets of $U_b(X)$ -/

/-- A subset `H` of $U_b(X)$ belongs to $\mathsf{UEB}(X)$ if it is uniformly equicontinuous and
uniformly bounded in the supremum norm. -/
def IsUEB (X : Type*) [UniformSpace X] (H : Set (BoundedUniformContinuousFunction X)) : Prop :=
  UniformEquicontinuous (fun f : H ↦ (f.1 : X → ℝ)) ∧ Bornology.IsBounded H

namespace IsUEB

variable {X : Type*} [UniformSpace X]

theorem subset {H₁ H₂ : Set (BoundedUniformContinuousFunction X)} (h₂ : IsUEB X H₂)
    (hsub : H₁ ⊆ H₂) : IsUEB X H₁ :=
  ⟨h₂.1.comp (Set.inclusion hsub), h₂.2.subset hsub⟩

theorem union {H₁ H₂ : Set (BoundedUniformContinuousFunction X)} (h₁ : IsUEB X H₁)
    (h₂ : IsUEB X H₂) : IsUEB X (H₁ ∪ H₂) := by
  refine ⟨?_, h₁.2.union h₂.2⟩
  intro U hU
  filter_upwards [h₁.1 U hU, h₂.1 U hU] with p hp₁ hp₂ f
  rcases f with ⟨f, hf | hf⟩
  · exact hp₁ ⟨f, hf⟩
  · exact hp₂ ⟨f, hf⟩

theorem singleton (f : BoundedUniformContinuousFunction X) : IsUEB X {f} := by
  refine ⟨?_, isBounded_singleton⟩
  intro U hU
  filter_upwards [f.uniformContinuous_toFun hU] with p hp ⟨g, hg⟩
  cases Set.mem_singleton_iff.1 hg
  exact hp

theorem singleton_one : IsUEB X {BoundedUniformContinuousFunction.one X} :=
  singleton _

theorem image_precomp {Y : Type*} [UniformSpace Y] {φ : X → Y} (hφ : UniformContinuous φ)
    {H : Set (BoundedUniformContinuousFunction Y)} (hH : IsUEB Y H) :
    IsUEB X (BoundedUniformContinuousFunction.precomp hφ '' H) := by
  refine ⟨?_, (BoundedUniformContinuousFunction.precomp hφ).lipschitzWith.isBounded_image hH.2⟩
  intro U hU
  have hpre : {p : X × X | ∀ i : H, (i.1 (φ p.1), i.1 (φ p.2)) ∈ U} ∈ 𝓤 X :=
    (uniformContinuous_def.1 hφ) {q : Y × Y | ∀ i : H, (i.1 q.1, i.1 q.2) ∈ U} (hH.1 U hU)
  filter_upwards [hpre] with p hp ⟨_, ⟨g, hg, rfl⟩⟩
  exact hp ⟨g, hg⟩

theorem isBounded_solid_nonneg {H : Set (BoundedUniformContinuousFunction X)}
    (hH : Bornology.IsBounded H) :
    Bornology.IsBounded {g : BoundedUniformContinuousFunction X |
      ∃ f ∈ H, 0 ≤ f ∧ 0 ≤ g ∧ g ≤ f} := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hH
  refine isBounded_iff_forall_norm_le.2 ⟨max 0 C, ?_⟩
  rintro g ⟨f, hf, -, hg₀, hgf⟩
  rw [BoundedUniformContinuousFunction.norm_le (le_max_left 0 C)]
  intro x
  have hg₀x : 0 ≤ g x := BoundedUniformContinuousFunction.le_def.1 hg₀ x
  have hgfx : g x ≤ f x := BoundedUniformContinuousFunction.le_def.1 hgf x
  rw [abs_of_nonneg hg₀x]
  exact hgfx.trans ((f.apply_le_norm x).trans ((hC f hf).trans (le_max_right 0 C)))

theorem abs {H : Set (BoundedUniformContinuousFunction X)} (hH : IsUEB X H) :
    IsUEB X ((fun f ↦ |f|) '' H) := by
  refine ⟨?_, ?_⟩
  · rw [uniformEquicontinuous_real_iff]
    intro ε hε
    obtain ⟨U, hU, hUH⟩ := (uniformEquicontinuous_real_iff _).1 hH.1 ε hε
    refine ⟨U, hU, fun {x y} hxy ⟨_, ⟨f, hf, rfl⟩⟩ ↦ ?_⟩
    exact (abs_abs_sub_abs_le_abs_sub (f x) (f y)).trans_lt (hUH hxy ⟨f, hf⟩)
  · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hH.2
    refine isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    rw [norm_abs_eq_norm]
    exact hC f hf

theorem posPart_sub_const {H : Set (BoundedUniformContinuousFunction X)} (hH : IsUEB X H)
    (g₀ : BoundedUniformContinuousFunction X) :
    IsUEB X ((fun f ↦ (f - g₀) ⊔ 0) '' H) := by
  refine ⟨?_, ?_⟩
  · rw [uniformEquicontinuous_real_iff]
    intro ε hε
    obtain ⟨U, hU, hUH⟩ := (uniformEquicontinuous_real_iff _).1 hH.1 (ε / 2) (half_pos hε)
    have hg_uc : ∀ᶠ p : X × X in 𝓤 X, dist (g₀ p.1) (g₀ p.2) < ε / 2 :=
      (Metric.uniformity_basis_dist (α := ℝ)).tendsto_right_iff.1 g₀.uniformContinuous_toFun
        (ε / 2) (half_pos hε)
    obtain ⟨V, hV, hgV⟩ := Filter.eventually_iff_exists_mem.1 hg_uc
    refine ⟨U ∩ V, Filter.inter_mem hU hV, fun {x y} hxy ⟨_, ⟨f, hf, rfl⟩⟩ ↦ ?_⟩
    have hlip : dist (max (f x - g₀ x) 0) (max (f y - g₀ y) 0) ≤
        dist (f x - g₀ x) (f y - g₀ y) := by
      rw [Real.dist_eq, Real.dist_eq]
      exact abs_max_sub_max_le_abs _ _ _
    have htri : dist (f x - g₀ x) (f y - g₀ y) ≤ dist (f x) (f y) + dist (g₀ x) (g₀ y) := by
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
      have : (f x - g₀ x) - (f y - g₀ y) = (f x - f y) - (g₀ x - g₀ y) := by ring
      rw [this]
      exact (abs_sub _ _).trans_eq rfl
    exact hlip.trans_lt (htri.trans_lt (by linarith [hUH hxy.1 ⟨f, hf⟩, hgV _ hxy.2]))
  · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hH.2
    refine isBounded_iff_forall_norm_le.2 ⟨max 0 C + ‖g₀‖, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    rw [BoundedUniformContinuousFunction.norm_le (by positivity)]
    intro x
    have hval : ((f - g₀) ⊔ 0) x = max (f x - g₀ x) 0 := rfl
    rw [hval, abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    have h1 := f.apply_le_norm x
    have h2 := g₀.neg_norm_le_apply x
    have h3 := hC f hf
    have h4 : C ≤ max 0 C := le_max_right 0 C
    linarith

end IsUEB

/-! ### Banach dual $U_b(X)^*$ and Riesz–Kantorovich decomposition -/

/-- The Banach space dual $U_b(X)^*$ of $U_b(X)$. -/
abbrev UbDual (X : Type*) [UniformSpace X] :=
  StrongDual ℝ (BoundedUniformContinuousFunction X)

section DualOrder

variable {X : Type*} [UniformSpace X]

/-- Pointwise order on $U_b(X)^*$: `m ≤ n` iff `m f ≤ n f` for all `0 ≤ f`. -/
instance instPartialOrderUbDual : PartialOrder (UbDual X) where
  le m n := ∀ f : BoundedUniformContinuousFunction X, 0 ≤ f → m f ≤ n f
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ f hf := (h₁ f hf).trans (h₂ f hf)
  le_antisymm m n h₁ h₂ := by
    ext f
    have hpos : 0 ≤ f ⊔ 0 :=
      BoundedUniformContinuousFunction.le_def.2 fun x ↦ le_max_right (f x) 0
    have hneg : 0 ≤ (-f) ⊔ 0 :=
      BoundedUniformContinuousFunction.le_def.2 fun x ↦ le_max_right (-f x) 0
    have hdecomp : f = (f ⊔ 0) - ((-f) ⊔ 0) := by
      ext x
      simp only [BoundedUniformContinuousFunction.sub_apply,
        BoundedUniformContinuousFunction.sup_apply,
        BoundedUniformContinuousFunction.neg_apply, BoundedUniformContinuousFunction.zero_apply]
      rcases le_total 0 (f x) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
    have heq₁ : m (f ⊔ 0) = n (f ⊔ 0) := le_antisymm (h₁ _ hpos) (h₂ _ hpos)
    have heq₂ : m ((-f) ⊔ 0) = n ((-f) ⊔ 0) := le_antisymm (h₁ _ hneg) (h₂ _ hneg)
    conv_lhs => rw [hdecomp, map_sub, heq₁, heq₂]
    conv_rhs => rw [hdecomp, map_sub]

theorem ubDual_le_def {m n : UbDual X} :
    m ≤ n ↔ ∀ f : BoundedUniformContinuousFunction X, 0 ≤ f → m f ≤ n f :=
  Iff.rfl

theorem ubDual_nonneg_iff {m : UbDual X} :
    0 ≤ m ↔ ∀ f : BoundedUniformContinuousFunction X, 0 ≤ f → 0 ≤ m f :=
  Iff.rfl

/-- The set of real values $\{\mathfrak{m}(g) \mid 0 \le g \le f\}$ appearing in the
Riesz–Kantorovich supremum formula for $\mathfrak{m}^+(f)$. -/
def posPartSet (m : UbDual X) (f : BoundedUniformContinuousFunction X) : Set ℝ :=
  {r : ℝ | ∃ g : BoundedUniformContinuousFunction X, 0 ≤ g ∧ g ≤ f ∧ m g = r}

theorem posPartSet_nonempty (m : UbDual X) {f : BoundedUniformContinuousFunction X}
    (hf : 0 ≤ f) : (posPartSet m f).Nonempty :=
  ⟨0, 0, le_rfl, hf, map_zero m⟩

private lemma sup_zero_nonneg (f : BoundedUniformContinuousFunction X) : 0 ≤ f ⊔ 0 :=
  BoundedUniformContinuousFunction.le_def.2 fun x ↦ le_max_right (f x) 0

theorem posPartSet_bddAbove (m : UbDual X) (f : BoundedUniformContinuousFunction X) :
    BddAbove (posPartSet m f) := by
  refine ⟨‖m‖ * ‖f‖, ?_⟩
  rintro r ⟨g, hg₀, hgf, rfl⟩
  have hgn : ‖g‖ ≤ ‖f‖ := (BoundedUniformContinuousFunction.norm_le (norm_nonneg f)).2 fun x ↦ by
    rw [abs_of_nonneg (BoundedUniformContinuousFunction.le_def.1 hg₀ x)]
    exact (BoundedUniformContinuousFunction.le_def.1 hgf x).trans (f.apply_le_norm x)
  exact (Real.le_norm_self _).trans ((m.le_opNorm g).trans
    (mul_le_mul_of_nonneg_left hgn (norm_nonneg m)))

/-- Auxiliary Riesz–Kantorovich supremum $\sup \{\mathfrak{m}(g) \mid 0 \le g \le f\}$ on
$U_b(X)^+$. -/
def posPartNonneg (m : UbDual X) (f : BoundedUniformContinuousFunction X) : ℝ :=
  sSup (posPartSet m f)

theorem posPartNonneg_nonneg (m : UbDual X) {f : BoundedUniformContinuousFunction X}
    (hf : 0 ≤ f) : 0 ≤ posPartNonneg m f :=
  le_csSup (posPartSet_bddAbove m f) ⟨0, le_rfl, hf, map_zero m⟩

theorem posPartNonneg_le_norm_mul (m : UbDual X) {f : BoundedUniformContinuousFunction X}
    (hf : 0 ≤ f) : posPartNonneg m f ≤ ‖m‖ * ‖f‖ := by
  refine csSup_le (posPartSet_nonempty m hf) ?_
  rintro r ⟨g, hg₀, hgf, rfl⟩
  have hgn : ‖g‖ ≤ ‖f‖ := (BoundedUniformContinuousFunction.norm_le (norm_nonneg f)).2 fun x ↦ by
    rw [abs_of_nonneg (BoundedUniformContinuousFunction.le_def.1 hg₀ x)]
    exact (BoundedUniformContinuousFunction.le_def.1 hgf x).trans (f.apply_le_norm x)
  exact (Real.le_norm_self _).trans ((m.le_opNorm g).trans
    (mul_le_mul_of_nonneg_left hgn (norm_nonneg m)))

theorem posPartNonneg_add (m : UbDual X) {f₁ f₂ : BoundedUniformContinuousFunction X}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) :
    posPartNonneg m (f₁ + f₂) = posPartNonneg m f₁ + posPartNonneg m f₂ := by
  apply le_antisymm
  · refine csSup_le (posPartSet_nonempty m (add_nonneg hf₁ hf₂)) ?_
    rintro r ⟨g, hg₀, hgf, rfl⟩
    let g₁ := g ⊓ f₁
    let g₂ := g - g₁
    have hg₁₀ : 0 ≤ g₁ := BoundedUniformContinuousFunction.le_def.2 fun x ↦
      le_min (BoundedUniformContinuousFunction.le_def.1 hg₀ x)
        (BoundedUniformContinuousFunction.le_def.1 hf₁ x)
    have hg₁f : g₁ ≤ f₁ := BoundedUniformContinuousFunction.le_def.2 fun x ↦ min_le_right _ _
    have hg₂₀ : 0 ≤ g₂ := BoundedUniformContinuousFunction.le_def.2 fun x ↦
      sub_nonneg.2 (min_le_left _ _)
    have hg₂f : g₂ ≤ f₂ := BoundedUniformContinuousFunction.le_def.2 fun x ↦ by
      have hf₂x : 0 ≤ f₂ x := BoundedUniformContinuousFunction.le_def.1 hf₂ x
      have hgfx : g x ≤ f₁ x + f₂ x := BoundedUniformContinuousFunction.le_def.1 hgf x
      change g x - min (g x) (f₁ x) ≤ f₂ x
      rcases le_total (g x) (f₁ x) with h | h
      · rw [min_eq_left h, sub_self]; exact hf₂x
      · rw [min_eq_right h]; linarith
    calc m g = m g₁ + m g₂ := by rw [← map_add, add_sub_cancel]
      _ ≤ posPartNonneg m f₁ + posPartNonneg m f₂ :=
          add_le_add (le_csSup (posPartSet_bddAbove m f₁) ⟨g₁, hg₁₀, hg₁f, rfl⟩)
            (le_csSup (posPartSet_bddAbove m f₂) ⟨g₂, hg₂₀, hg₂f, rfl⟩)
  · rw [← le_sub_iff_add_le]
    refine csSup_le (posPartSet_nonempty m hf₁) ?_
    rintro r₁ ⟨g₁, hg₁₀, hg₁f, rfl⟩
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    refine csSup_le (posPartSet_nonempty m hf₂) ?_
    rintro r₂ ⟨g₂, hg₂₀, hg₂f, rfl⟩
    rw [le_sub_iff_add_le, add_comm]
    exact le_csSup (posPartSet_bddAbove m (f₁ + f₂))
      ⟨g₁ + g₂, add_nonneg hg₁₀ hg₂₀, add_le_add hg₁f hg₂f, map_add m g₁ g₂⟩

theorem posPartNonneg_smul (m : UbDual X) {c : ℝ} (hc : 0 ≤ c)
    {f : BoundedUniformContinuousFunction X} (hf : 0 ≤ f) :
    posPartNonneg m (c • f) = c * posPartNonneg m f := by
  rcases hc.eq_or_lt with rfl | hcpos
  · rw [zero_smul, zero_mul]
    refine le_antisymm (csSup_le (posPartSet_nonempty m le_rfl) ?_) (posPartNonneg_nonneg m le_rfl)
    rintro _ ⟨g, hg₀, hgf, rfl⟩
    simp [le_antisymm hgf hg₀]
  · apply le_antisymm
    · refine csSup_le (posPartSet_nonempty m (smul_nonneg hc hf)) ?_
      rintro _ ⟨g, hg₀, hgf, rfl⟩
      have h2 : c⁻¹ • g ≤ f := BoundedUniformContinuousFunction.le_def.2 fun x ↦ by
        have := BoundedUniformContinuousFunction.le_def.1 hgf x
        change c⁻¹ * g x ≤ f x
        rwa [inv_mul_le_iff₀ hcpos]
      have h3 := le_csSup (posPartSet_bddAbove m f)
        ⟨c⁻¹ • g, smul_nonneg (inv_nonneg.2 hc) hg₀, h2, rfl⟩
      rwa [map_smul, smul_eq_mul, inv_mul_le_iff₀ hcpos] at h3
    · rw [← le_div_iff₀' hcpos, div_eq_inv_mul]
      refine csSup_le (posPartSet_nonempty m hf) ?_
      rintro _ ⟨g, hg₀, hgf, rfl⟩
      rw [← div_eq_inv_mul, le_div_iff₀' hcpos]
      have h := le_csSup (posPartSet_bddAbove m (c • f))
        ⟨c • g, smul_nonneg hc hg₀, smul_le_smul_of_nonneg_left hgf hc, rfl⟩
      rwa [map_smul, smul_eq_mul] at h

theorem posPartNonneg_sub_eq (m : UbDual X) {u v : BoundedUniformContinuousFunction X}
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    posPartNonneg m ((u - v) ⊔ 0) - posPartNonneg m ((-(u - v)) ⊔ 0) =
      posPartNonneg m u - posPartNonneg m v := by
  have heq : u + (-(u - v)) ⊔ 0 = v + (u - v) ⊔ 0 := by
    ext x
    change u x + max (-(u x - v x)) 0 = v x + max (u x - v x) 0
    rcases le_total (u x) (v x) with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hadd := congr_arg (posPartNonneg m) heq
  rw [posPartNonneg_add m hu (sup_zero_nonneg _),
    posPartNonneg_add m hv (sup_zero_nonneg _)] at hadd
  linarith

/-- The Riesz–Kantorovich positive part $\mathfrak{m}^+ \in U_b(X)^*$ of $\mathfrak{m}$. -/
def posPart (m : UbDual X) : UbDual X :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ posPartNonneg m (f ⊔ 0) - posPartNonneg m ((-f) ⊔ 0)
      map_add' := fun f g ↦ by
        have hdecomp : f + g = ((f ⊔ 0) + (g ⊔ 0)) - (((-f) ⊔ 0) + ((-g) ⊔ 0)) := by
          ext x
          change f x + g x = (max (f x) 0 + max (g x) 0) - (max (-f x) 0 + max (-g x) 0)
          rcases le_total 0 (f x) with h₁ | h₁ <;> rcases le_total 0 (g x) with h₂ | h₂
          · rw [max_eq_left h₁, max_eq_left h₂, max_eq_right (by linarith),
              max_eq_right (by linarith)]; ring
          · rw [max_eq_left h₁, max_eq_right h₂, max_eq_right (by linarith),
              max_eq_left (by linarith)]; ring
          · rw [max_eq_right h₁, max_eq_left h₂, max_eq_left (by linarith),
              max_eq_right (by linarith)]; ring
          · rw [max_eq_right h₁, max_eq_right h₂, max_eq_left (by linarith),
              max_eq_left (by linarith)]; ring
        conv_lhs => rw [hdecomp]
        rw [posPartNonneg_sub_eq m (add_nonneg (sup_zero_nonneg f) (sup_zero_nonneg g))
              (add_nonneg (sup_zero_nonneg (-f)) (sup_zero_nonneg (-g))),
          posPartNonneg_add m (sup_zero_nonneg f) (sup_zero_nonneg g),
          posPartNonneg_add m (sup_zero_nonneg (-f)) (sup_zero_nonneg (-g))]
        ring
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rcases le_total 0 c with hc | hc
        · have h1 : (c • f) ⊔ 0 = c • (f ⊔ 0) := by
            ext x; change max (c * f x) 0 = c * max (f x) 0
            rw [mul_max_of_nonneg _ _ hc, mul_zero]
          have h2 : (-(c • f)) ⊔ 0 = c • ((-f) ⊔ 0) := by
            ext x; change max (-(c * f x)) 0 = c * max (-f x) 0
            rw [show -(c * f x) = c * (-f x) by ring, mul_max_of_nonneg _ _ hc, mul_zero]
          rw [h1, h2, posPartNonneg_smul m hc (sup_zero_nonneg f),
            posPartNonneg_smul m hc (sup_zero_nonneg (-f))]
          ring
        · have hc' : 0 ≤ -c := neg_nonneg.2 hc
          have h1 : (c • f) ⊔ 0 = (-c) • ((-f) ⊔ 0) := by
            ext x; change max (c * f x) 0 = (-c) * max (-f x) 0
            rw [show c * f x = (-c) * (-f x) by ring, mul_max_of_nonneg _ _ hc', mul_zero]
          have h2 : (-(c • f)) ⊔ 0 = (-c) • (f ⊔ 0) := by
            ext x; change max (-(c * f x)) 0 = (-c) * max (f x) 0
            rw [show -(c * f x) = (-c) * f x by ring, mul_max_of_nonneg _ _ hc', mul_zero]
          rw [h1, h2, posPartNonneg_smul m hc' (sup_zero_nonneg (-f)),
            posPartNonneg_smul m hc' (sup_zero_nonneg f)]
          ring }
    ‖m‖
    (fun f ↦ by
      have hp_norm : ‖f ⊔ 0‖ ≤ ‖f‖ :=
        (BoundedUniformContinuousFunction.norm_le (norm_nonneg f)).2 fun x ↦ by
          change |max (f x) 0| ≤ ‖f‖
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le (f.apply_le_norm x) (norm_nonneg f)
      have hn_norm : ‖(-f) ⊔ 0‖ ≤ ‖f‖ :=
        (BoundedUniformContinuousFunction.norm_le (norm_nonneg f)).2 fun x ↦ by
          change |max (-f x) 0| ≤ ‖f‖
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le (neg_le.1 (f.neg_norm_le_apply x)) (norm_nonneg f)
      have ha₀ := posPartNonneg_nonneg m (sup_zero_nonneg f)
      have ha₁ := (posPartNonneg_le_norm_mul m (sup_zero_nonneg f)).trans
        (mul_le_mul_of_nonneg_left hp_norm (norm_nonneg m))
      have hb₀ := posPartNonneg_nonneg m (sup_zero_nonneg (-f))
      have hb₁ := (posPartNonneg_le_norm_mul m (sup_zero_nonneg (-f))).trans
        (mul_le_mul_of_nonneg_left hn_norm (norm_nonneg m))
      change |posPartNonneg m (f ⊔ 0) - posPartNonneg m ((-f) ⊔ 0)| ≤ ‖m‖ * ‖f‖
      rw [abs_sub_le_iff]
      constructor <;> linarith)

/-- Pachl's formula for $\mathfrak{m}^+(f)$ on nonnegative functions $f \in U_b(X)^+$. -/
theorem posPart_apply_nonneg (m : UbDual X) {f : BoundedUniformContinuousFunction X} (hf : 0 ≤ f) :
    posPart m f =
      sSup {r : ℝ | ∃ g : BoundedUniformContinuousFunction X, 0 ≤ g ∧ g ≤ f ∧ m g = r} := by
  have h0 : posPartNonneg m 0 = 0 :=
    le_antisymm (csSup_le (posPartSet_nonempty m le_rfl) fun _ ⟨g, hg₀, hgf, hr⟩ ↦ by
      rw [← hr, le_antisymm hgf hg₀, map_zero]) (posPartNonneg_nonneg m le_rfl)
  simp only [posPart, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sup_of_le_left hf, sup_of_le_right (neg_nonpos.2 hf), h0, sub_zero]
  rfl

theorem posPart_nonneg (m : UbDual X) : 0 ≤ posPart m := fun f hf ↦ by
  rw [posPart_apply_nonneg m hf]
  exact posPartNonneg_nonneg m hf

theorem norm_posPart_le (m : UbDual X) : ‖posPart m‖ ≤ ‖m‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg m) _

/-- The Riesz–Kantorovich negative part $\mathfrak{m}^- := \mathfrak{m}^+ - \mathfrak{m}$. -/
def negPart (m : UbDual X) : UbDual X :=
  posPart m - m

theorem negPart_def (m : UbDual X) : negPart m = posPart m - m :=
  rfl

theorem negPart_nonneg (m : UbDual X) : 0 ≤ negPart m := fun f hf ↦ by
  change 0 ≤ posPart m f - m f
  rw [sub_nonneg, posPart_apply_nonneg m hf]
  exact le_csSup (posPartSet_bddAbove m f) ⟨f, hf, le_rfl, rfl⟩

theorem posPart_sub_negPart (m : UbDual X) : posPart m - negPart m = m :=
  sub_sub_cancel (posPart m) m

theorem negPart_eq_posPart_neg (m : UbDual X) : negPart m = posPart (-m) := by
  have hsub_le : ∀ {f g : BoundedUniformContinuousFunction X}, 0 ≤ g → f - g ≤ f :=
    fun {f g} hg x ↦ by
      have hgx : 0 ≤ g x := BoundedUniformContinuousFunction.le_def.1 hg x
      change f x - g x ≤ f x
      linarith
  apply le_antisymm <;> rw [ubDual_le_def] <;> intro f hf
  · change posPart m f - m f ≤ posPart (-m) f
    rw [posPart_apply_nonneg m hf, posPart_apply_nonneg (-m) hf, sub_le_iff_le_add]
    refine csSup_le (posPartSet_nonempty m hf) ?_
    rintro _ ⟨g, hg₀, hgf, rfl⟩
    rw [← sub_le_iff_le_add]
    refine le_csSup (posPartSet_bddAbove (-m) f) ⟨f - g, sub_nonneg.2 hgf, hsub_le hg₀, ?_⟩
    simp [map_sub]; ring
  · change posPart (-m) f ≤ posPart m f - m f
    rw [posPart_apply_nonneg (-m) hf, posPart_apply_nonneg m hf]
    refine csSup_le (posPartSet_nonempty (-m) hf) ?_
    rintro _ ⟨g, hg₀, hgf, rfl⟩
    rw [le_sub_iff_add_le]
    have h := le_csSup (posPartSet_bddAbove m f) ⟨f - g, sub_nonneg.2 hgf, hsub_le hg₀, rfl⟩
    change -m g + m f ≤ sSup (posPartSet m f)
    linarith [map_sub m f g]

theorem norm_negPart_le (m : UbDual X) : ‖negPart m‖ ≤ ‖m‖ := by
  rw [negPart_eq_posPart_neg]
  simpa using norm_posPart_le (-m)

theorem norm_eq_apply_one_of_nonneg {m : UbDual X} (hm : 0 ≤ m) :
    ‖m‖ = m (BoundedUniformContinuousFunction.one X) :=
  m.opNorm_eq_apply_of_monotone
    (fun f g hfg ↦ by
      have h0 : 0 ≤ m (g - f) := hm (g - f) (sub_nonneg.2 hfg)
      rw [map_sub, sub_nonneg] at h0
      exact h0)
    BoundedUniformContinuousFunction.le_norm_smul_one
    BoundedUniformContinuousFunction.norm_one_le

end DualOrder

/-! ### Two topologies on $U_b(X)^*$: $\mathsf{UEB}$ and $U_b(X)$-weak -/

section DualTopologies

variable (X : Type*) [UniformSpace X]

/-- The $\mathsf{UEB}$ uniformity on $U_b(X)^*$ (uniform convergence on $\mathsf{UEB}(X)$
sets). -/
@[instance_reducible]
def uebUniformSpace : UniformSpace (UbDual X) :=
  UniformSpace.comap
    (UniformConvergenceCLM.ofFun (RingHom.id ℝ) ℝ {H | IsUEB X H}) inferInstance

theorem uebUniformSpace_def :
    uebUniformSpace X = UniformSpace.comap
      (UniformConvergenceCLM.ofFun (RingHom.id ℝ) ℝ {H | IsUEB X H}) inferInstance :=
  rfl

/-- The $\mathsf{UEB}$ topology on $U_b(X)^*$. -/
@[instance_reducible]
def uebTopologicalSpace : TopologicalSpace (UbDual X) :=
  (uebUniformSpace X).toTopologicalSpace

/-- The $U_b(X)$-weak topology on $U_b(X)^*$. -/
@[instance_reducible]
def weakUbTopologicalSpace : TopologicalSpace (UbDual X) :=
  TopologicalSpace.induced
    (StrongDual.toWeakDual : UbDual X → WeakDual ℝ (BoundedUniformContinuousFunction X))
    inferInstance

theorem weakUbTopologicalSpace_eq_induced :
    weakUbTopologicalSpace X = TopologicalSpace.induced
      (StrongDual.toWeakDual : UbDual X → WeakDual ℝ (BoundedUniformContinuousFunction X))
      inferInstance :=
  rfl

theorem uebTopologicalSpace_eq_induced :
    uebTopologicalSpace X = TopologicalSpace.induced
      (UniformConvergenceCLM.ofFun (RingHom.id ℝ) ℝ {H | IsUEB X H}) inferInstance :=
  UniformSpace.toTopologicalSpace_comap

theorem isEmbedding_ofFun_ueb :
    @IsEmbedding (UbDual X) _ (uebTopologicalSpace X) inferInstance
      (UniformConvergenceCLM.ofFun (RingHom.id ℝ) ℝ {H | IsUEB X H}) := by
  let _ : TopologicalSpace (UbDual X) := uebTopologicalSpace X
  exact
    { toIsInducing := ⟨uebTopologicalSpace_eq_induced X⟩
      injective := (UniformConvergenceCLM.ofFun (RingHom.id ℝ) ℝ {H | IsUEB X H}).injective }

theorem isEmbedding_toWeakDual :
    @IsEmbedding (UbDual X) _ (weakUbTopologicalSpace X) inferInstance
      (StrongDual.toWeakDual : UbDual X → WeakDual ℝ (BoundedUniformContinuousFunction X)) := by
  let _ : TopologicalSpace (UbDual X) := weakUbTopologicalSpace X
  exact
    { toIsInducing := ⟨rfl⟩
      injective := StrongDual.toWeakDual.injective }

theorem t2Space_ueb : @T2Space (UbDual X) (uebTopologicalSpace X) := by
  let _ : TopologicalSpace (UbDual X) := uebTopologicalSpace X
  have hcov : ⋃₀ {H | IsUEB X H} = Set.univ := by
    ext f
    simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨{f}, IsUEB.singleton f, Set.mem_singleton f⟩
  have hT2 := UniformConvergenceCLM.t2Space (RingHom.id ℝ) ℝ {H | IsUEB X H} hcov
  exact (isEmbedding_ofFun_ueb X).t2Space

theorem continuousAdd_ueb :
    @ContinuousAdd (UbDual X) (uebTopologicalSpace X) _ := by
  let _ : TopologicalSpace (UbDual X) := uebTopologicalSpace X
  refine ⟨?_⟩
  rw [(isEmbedding_ofFun_ueb X).continuous_iff]
  exact ((isEmbedding_ofFun_ueb X).continuous.comp continuous_fst).add
    ((isEmbedding_ofFun_ueb X).continuous.comp continuous_snd)

theorem continuousSMul_ueb :
    @ContinuousSMul ℝ (UbDual X) _ _ (uebTopologicalSpace X) := by
  let _ : TopologicalSpace (UbDual X) := uebTopologicalSpace X
  have hvb : ∀ S ∈ {H | IsUEB X H}, Bornology.IsVonNBounded ℝ S := fun _ hS ↦
    (NormedSpace.isVonNBounded_iff ℝ).2 hS.2
  have hSMul := UniformConvergenceCLM.continuousSMul (RingHom.id ℝ) ℝ {H | IsUEB X H} hvb
  refine ⟨?_⟩
  rw [(isEmbedding_ofFun_ueb X).continuous_iff]
  exact @Continuous.smul ℝ (UniformConvergenceCLM (RingHom.id ℝ) ℝ {H | IsUEB X H})
    (ℝ × UbDual X) _ _ inferInstance inferInstance hSMul _ _
    continuous_fst ((isEmbedding_ofFun_ueb X).continuous.comp continuous_snd)

theorem uebTopologicalSpace_le_weakUbTopologicalSpace :
    uebTopologicalSpace X ≤ weakUbTopologicalSpace X := by
  intro U hU
  rw [weakUbTopologicalSpace, isOpen_induced_iff] at hU
  rcases hU with ⟨V, hV, rfl⟩
  let _ : TopologicalSpace (UbDual X) := uebTopologicalSpace X
  have hcont : Continuous (StrongDual.toWeakDual :
      UbDual X → WeakDual ℝ (BoundedUniformContinuousFunction X)) := by
    refine WeakDual.continuous_of_continuous_eval fun f ↦ ?_
    have hmem : ({f} : Set (BoundedUniformContinuousFunction X)) ∈ {H | IsUEB X H} :=
      IsUEB.singleton f
    have hev := (UniformOnFun.uniformContinuous_eval_of_mem (β := ℝ) {H | IsUEB X H}
      (Set.mem_singleton f) hmem).continuous
    exact hev.comp
      ((UniformConvergenceCLM.isEmbedding_coeFn (RingHom.id ℝ) ℝ {H | IsUEB X H}).continuous.comp
        (isEmbedding_ofFun_ueb X).continuous)
  exact hcont.isOpen_preimage V hV

/-- Banach–Alaoglu compactness of nonnegative norm-bounded sets in the $U_b(X)$-weak
topology. -/
theorem isCompact_nonneg_norm_le_weakUb (r : ℝ) :
    @IsCompact (UbDual X) (weakUbTopologicalSpace X) {n : UbDual X | 0 ≤ n ∧ ‖n‖ ≤ r} := by
  let _ : TopologicalSpace (UbDual X) := weakUbTopologicalSpace X
  rw [(isEmbedding_toWeakDual X).isCompact_iff]
  have hball : IsCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : UbDual X) r) :=
    WeakDual.isCompact_closedBall 0 r
  have hclosed : IsClosed
      (⋂ (f : BoundedUniformContinuousFunction X) (_ : 0 ≤ f),
        {φ : WeakDual ℝ (BoundedUniformContinuousFunction X) | 0 ≤ φ f}) :=
    isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (WeakDual.eval_continuous (𝕜 := ℝ) f)
  have himg :
      (StrongDual.toWeakDual : UbDual X → WeakDual ℝ (BoundedUniformContinuousFunction X)) ''
        {n : UbDual X | 0 ≤ n ∧ ‖n‖ ≤ r} =
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : UbDual X) r) ∩
        (⋂ (f : BoundedUniformContinuousFunction X) (_ : 0 ≤ f),
          {φ : WeakDual ℝ (BoundedUniformContinuousFunction X) | 0 ≤ φ f}) := by
    ext φ
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Metric.mem_closedBall, dist_zero_right, Set.mem_iInter, ubDual_nonneg_iff]
    constructor
    · rintro ⟨n, ⟨hn₀, hnr⟩, rfl⟩
      exact ⟨hnr, fun f hf ↦ hn₀ f hf⟩
    · rintro ⟨hφr, hφ₀⟩
      exact ⟨WeakDual.toStrongDual φ, ⟨hφ₀, hφr⟩, rfl⟩
  rw [himg]
  exact hball.inter_right hclosed

end DualTopologies

/-! ### Point masses, molecular measures, and uniform measures -/

section UniformMeasuresDef

variable (X : Type*) [UniformSpace X]

/-- The point mass $\partial(x) \in U_b(X)^*$ at $x \in X$, sending $f \mapsto f(x)$. -/
def pointMass (x : X) : UbDual X :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun f ↦ by simpa using f.abs_apply_le_norm x)

@[simp]
theorem pointMass_apply (x : X) (f : BoundedUniformContinuousFunction X) :
    pointMass X x f = f x := by
  simp [pointMass]

theorem pointMass_nonneg (x : X) : 0 ≤ pointMass X x := fun _ hf ↦
  BoundedUniformContinuousFunction.le_def.1 hf x

theorem norm_pointMass_le (x : X) : ‖pointMass X x‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The linear span $\mathsf{Mol}(X) \subseteq U_b(X)^*$ of point masses (molecular measures). -/
def molecularSubmodule : Submodule ℝ (UbDual X) :=
  Submodule.span ℝ (Set.range (pointMass X))

/-- The cone $\mathsf{Mol}(X)^+$ of nonnegative finite linear combinations of point masses. -/
def positiveMolecularSet : Set (UbDual X) :=
  {m : UbDual X | ∃ (s : Finset X) (w : X → ℝ),
    (∀ x ∈ s, 0 ≤ w x) ∧ m = ∑ x ∈ s, w x • pointMass X x}

theorem positiveMolecularSet_subset_molecularSubmodule :
    positiveMolecularSet X ⊆ molecularSubmodule X := by
  rintro _ ⟨s, w, -, rfl⟩
  exact Submodule.sum_mem _ fun x _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

theorem positiveMolecularSet_nonneg {m : UbDual X} (hm : m ∈ positiveMolecularSet X) :
    0 ≤ m := by
  rcases hm with ⟨s, w, hw, rfl⟩
  intro _ hf
  simp only [sum_apply, smul_apply, smul_eq_mul, pointMass_apply]
  exact Finset.sum_nonneg fun x hx ↦
    mul_nonneg (hw x hx) (BoundedUniformContinuousFunction.le_def.1 hf x)

/-- The submodule $\mathfrak{M}_u(X) \subseteq U_b(X)^*$ of uniform measures, defined as the
$\mathsf{UEB}$-closure of $\mathsf{Mol}(X)$. -/
def uniformMeasureSubmodule : Submodule ℝ (UbDual X) := by
  let _ : TopologicalSpace (UbDual X) := uebTopologicalSpace X
  have _ := continuousAdd_ueb X
  have _ : ContinuousConstSMul ℝ (UbDual X) :=
    ⟨fun c ↦ (continuousSMul_ueb X).continuous_smul.comp (continuous_const.prodMk continuous_id)⟩
  exact (molecularSubmodule X).topologicalClosure

/-- The subset $\mathfrak{M}_u(X) \subseteq U_b(X)^*$ of uniform measures. -/
def uniformMeasureSet : Set (UbDual X) :=
  uniformMeasureSubmodule X

/-- The space $\mathfrak{M}_u(X)$ of uniform measures on $X$. -/
abbrev UniformMeasure :=
  uniformMeasureSubmodule X

/-- The positive cone $\mathfrak{M}_u(X)^+$ of nonnegative uniform measures on $X$. -/
def PositiveUniformMeasure :=
  {m : UniformMeasure X // 0 ≤ m.1}

/-- Non-vacuity witness: the point mass at `0 : ℝ` is a nonzero positive uniform measure on
`ℝ`. -/
theorem exists_ne_zero_uniformMeasure :
    ∃ m : PositiveUniformMeasure ℝ, m.1.1 ≠ 0 := by
  let _ : TopologicalSpace (UbDual ℝ) := uebTopologicalSpace ℝ
  have hmem : pointMass ℝ 0 ∈ uniformMeasureSubmodule ℝ :=
    subset_closure (Submodule.subset_span ⟨0, rfl⟩)
  refine ⟨⟨⟨pointMass ℝ 0, hmem⟩, pointMass_nonneg ℝ 0⟩, fun h0 ↦ ?_⟩
  have h1 := congrArg (fun φ : UbDual ℝ ↦ φ (BoundedUniformContinuousFunction.one ℝ)) h0
  simp only [pointMass_apply, BoundedUniformContinuousFunction.one_apply, zero_apply] at h1
  exact one_ne_zero h1

end UniformMeasuresDef

/-! ### Functorial pushforward $\mathfrak{M}_u(\varphi)$ -/

section Functoriality

/-- Continuous linear dual pushforward `U_b(X)^* →L[ℝ] U_b(Y)^*` induced by a uniformly continuous
map `φ : X → Y`. -/
def ubDualMap {X Y : Type*} [UniformSpace X] [UniformSpace Y] {φ : X → Y}
    (hφ : UniformContinuous φ) : UbDual X →L[ℝ] UbDual Y :=
  LinearMap.mkContinuous
    { toFun := fun m ↦ m.comp (BoundedUniformContinuousFunction.precomp hφ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun m ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg m) fun g ↦ ?_
      exact (m.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (BoundedUniformContinuousFunction.norm_precomp_le hφ g)
          (norm_nonneg m)))

@[simp]
theorem ubDualMap_apply {X Y : Type*} [UniformSpace X] [UniformSpace Y] {φ : X → Y}
    (hφ : UniformContinuous φ) (m : UbDual X) (g : BoundedUniformContinuousFunction Y) :
    ubDualMap hφ m g = m (BoundedUniformContinuousFunction.precomp hφ g) :=
  rfl

theorem ubDualMap_pointMass {X Y : Type*} [UniformSpace X] [UniformSpace Y] {φ : X → Y}
    (hφ : UniformContinuous φ) (x : X) :
    ubDualMap hφ (pointMass X x) = pointMass Y (φ x) := by
  ext g
  simp

theorem ubDualMap_nonneg {X Y : Type*} [UniformSpace X] [UniformSpace Y] {φ : X → Y}
    (hφ : UniformContinuous φ) {m : UbDual X} (hm : 0 ≤ m) :
    0 ≤ ubDualMap hφ m := fun _ hg ↦
  hm _ (BoundedUniformContinuousFunction.precomp_monotone hφ hg)

private lemma hasBasis_uniformity_ueb (X : Type*) [UniformSpace X] :
    (@uniformity (UbDual X) (uebUniformSpace X)).HasBasis
      (fun Hε : Set (BoundedUniformContinuousFunction X) × ℝ ↦ IsUEB X Hε.1 ∧ 0 < Hε.2)
      (fun Hε ↦ {p : UbDual X × UbDual X | ∀ f ∈ Hε.1, dist (p.1 f) (p.2 f) < Hε.2}) := by
  have h_coe := UniformConvergenceCLM.isUniformInducing_coeFn
    (RingHom.id ℝ) ℝ {H | IsUEB X H}
  have hbas := UniformOnFun.hasBasis_uniformity
    (α := BoundedUniformContinuousFunction X) (β := ℝ) {H | IsUEB X H}
    ⟨{BoundedUniformContinuousFunction.one X}, IsUEB.singleton_one⟩
    (fun H₁ hH₁ H₂ hH₂ ↦
      ⟨H₁ ∪ H₂, hH₁.union hH₂, Set.subset_union_left, Set.subset_union_right⟩)
  have hcomap : @uniformity (UbDual X) (uebUniformSpace X) =
      Filter.comap (fun p : UbDual X × UbDual X ↦
        (UniformOnFun.ofFun {H | IsUEB X H} (p.1 : BoundedUniformContinuousFunction X → ℝ),
         UniformOnFun.ofFun {H | IsUEB X H} (p.2 : BoundedUniformContinuousFunction X → ℝ)))
        (𝓤 (BoundedUniformContinuousFunction X →ᵤ[{H | IsUEB X H}] ℝ)) := by
    rw [uebUniformSpace, uniformity_comap, ← h_coe.comap_uniformity, Filter.comap_comap]
    rfl
  rw [hcomap]
  refine (hbas.comap _).to_hasBasis ?_ ?_
  · rintro ⟨H, V⟩ ⟨hH, hV⟩
    obtain ⟨ε, hε, hεV⟩ := (Metric.uniformity_basis_dist (α := ℝ)).mem_iff.1 hV
    exact ⟨⟨H, ε⟩, ⟨hH, hε⟩, fun p hp f hf ↦ hεV (hp f hf)⟩
  · rintro ⟨H, ε⟩ ⟨hH, hε⟩
    exact ⟨⟨H, {q : ℝ × ℝ | dist q.1 q.2 < ε}⟩, ⟨hH, Metric.dist_mem_uniformity hε⟩, fun _ hp ↦ hp⟩

private lemma hasBasis_nhds_ueb {X : Type*} [UniformSpace X] (m : UbDual X) :
    (@nhds (UbDual X) (uebTopologicalSpace X) m).HasBasis
      (fun Hε : Set (BoundedUniformContinuousFunction X) × ℝ ↦ IsUEB X Hε.1 ∧ 0 < Hε.2)
      (fun Hε ↦ {n : UbDual X | ∀ f ∈ Hε.1, dist (n f) (m f) < Hε.2}) := by
  rw [uebTopologicalSpace, @UniformSpace.nhds_eq_comap_uniformity _ (uebUniformSpace X)]
  refine ((hasBasis_uniformity_ueb X).comap _).congr (fun _ ↦ Iff.rfl) (fun _ _ ↦ ?_)
  ext n
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, dist_comm]

theorem uniformContinuous_ubDualMap_ueb {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {φ : X → Y} (hφ : UniformContinuous φ) :
    @UniformContinuous (UbDual X) (UbDual Y) (uebUniformSpace X) (uebUniformSpace Y)
      (ubDualMap hφ) := by
  refine ((hasBasis_uniformity_ueb X).tendsto_iff (hasBasis_uniformity_ueb Y)).2 ?_
  rintro ⟨H, ε⟩ ⟨hH, hε⟩
  refine ⟨⟨BoundedUniformContinuousFunction.precomp hφ '' H, ε⟩,
    ⟨hH.image_precomp hφ, hε⟩, fun p hp g hg ↦ ?_⟩
  exact hp (BoundedUniformContinuousFunction.precomp hφ g) ⟨g, hg, rfl⟩

theorem continuous_ubDualMap_ueb {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {φ : X → Y} (hφ : UniformContinuous φ) :
    @Continuous (UbDual X) (UbDual Y) (uebTopologicalSpace X) (uebTopologicalSpace Y)
      (ubDualMap hφ) :=
  @UniformContinuous.continuous (UbDual X) (UbDual Y)
    (uebUniformSpace X) (uebUniformSpace Y) (ubDualMap hφ)
    (uniformContinuous_ubDualMap_ueb hφ)

theorem continuous_ubDualMap_weakUb {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {φ : X → Y} (hφ : UniformContinuous φ) :
    @Continuous (UbDual X) (UbDual Y) (weakUbTopologicalSpace X) (weakUbTopologicalSpace Y)
      (ubDualMap hφ) := by
  let _ : TopologicalSpace (UbDual X) := weakUbTopologicalSpace X
  let _ : TopologicalSpace (UbDual Y) := weakUbTopologicalSpace Y
  rw [(isEmbedding_toWeakDual Y).continuous_iff]
  refine WeakDual.continuous_of_continuous_eval fun g ↦ ?_
  exact (WeakDual.eval_continuous (𝕜 := ℝ) (BoundedUniformContinuousFunction.precomp hφ g)).comp
    (isEmbedding_toWeakDual X).continuous

theorem ubDualMap_mem_uniformMeasureSet {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {φ : X → Y} (hφ : UniformContinuous φ) {m : UbDual X} (hm : m ∈ uniformMeasureSet X) :
    ubDualMap hφ m ∈ uniformMeasureSet Y := by
  have hmol : Set.MapsTo (ubDualMap hφ) (molecularSubmodule X) (molecularSubmodule Y) := by
    intro μ hμ
    rw [molecularSubmodule, SetLike.mem_coe, Submodule.mem_span] at hμ ⊢
    intro p hp
    refine hμ (p.comap (ubDualMap hφ).toLinearMap) ?_
    rintro _ ⟨x, rfl⟩
    change ubDualMap hφ (pointMass X x) ∈ p
    rw [ubDualMap_pointMass]
    exact hp ⟨φ x, rfl⟩
  exact (@Set.MapsTo.closure (UbDual X) (UbDual Y)
    (uebTopologicalSpace X) (uebTopologicalSpace Y) (ubDualMap hφ) _ _
    hmol (continuous_ubDualMap_ueb hφ)) hm

/-- Functorial pushforward $\mathfrak{M}_u(\varphi) : \mathfrak{M}_u(X) \to \mathfrak{M}_u(Y)$
of uniform measures along a uniformly continuous mapping $\varphi : X \to Y$. -/
def UniformMeasure.map {X Y : Type*} [UniformSpace X] [UniformSpace Y] {φ : X → Y}
    (hφ : UniformContinuous φ) : UniformMeasure X →ₗ[ℝ] UniformMeasure Y where
  toFun m := ⟨ubDualMap hφ m.1, ubDualMap_mem_uniformMeasureSet hφ m.2⟩
  map_add' m₁ m₂ := Subtype.ext ((ubDualMap hφ).map_add m₁.1 m₂.1)
  map_smul' c m := Subtype.ext ((ubDualMap hφ).map_smul c m.1)

@[simp]
theorem UniformMeasure.map_apply {X Y : Type*} [UniformSpace X] [UniformSpace Y] {φ : X → Y}
    (hφ : UniformContinuous φ) (m : UniformMeasure X) (g : BoundedUniformContinuousFunction Y) :
    (UniformMeasure.map hφ m).1 g = m.1 (BoundedUniformContinuousFunction.precomp hφ g) :=
  rfl

theorem UniformMeasure.continuous_map_ueb {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {φ : X → Y} (hφ : UniformContinuous φ) :
    @Continuous (UniformMeasure X) (UniformMeasure Y)
      (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace X))
      (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace Y))
      (UniformMeasure.map hφ) := by
  let _ : TopologicalSpace (UbDual X) := uebTopologicalSpace X
  let _ : TopologicalSpace (UbDual Y) := uebTopologicalSpace Y
  exact ((continuous_ubDualMap_ueb hφ).comp continuous_subtype_val).subtype_mk _

theorem UniformMeasure.continuous_map_weakUb {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {φ : X → Y} (hφ : UniformContinuous φ) :
    @Continuous (UniformMeasure X) (UniformMeasure Y)
      (@instTopologicalSpaceSubtype _ _ (weakUbTopologicalSpace X))
      (@instTopologicalSpaceSubtype _ _ (weakUbTopologicalSpace Y))
      (UniformMeasure.map hφ) := by
  let _ : TopologicalSpace (UbDual X) := weakUbTopologicalSpace X
  let _ : TopologicalSpace (UbDual Y) := weakUbTopologicalSpace Y
  exact ((continuous_ubDualMap_weakUb hφ).comp continuous_subtype_val).subtype_mk _

/-- Restriction of $\mathfrak{M}_u(\varphi)$ to the positive cone $\mathfrak{M}_u(X)^+$. -/
def positiveUniformMeasureMap {X Y : Type*} [UniformSpace X] [UniformSpace Y] {φ : X → Y}
    (hφ : UniformContinuous φ) (m : PositiveUniformMeasure X) : PositiveUniformMeasure Y :=
  ⟨UniformMeasure.map hφ m.1, ubDualMap_nonneg hφ m.2⟩

theorem continuous_positiveUniformMeasureMap_ueb {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {φ : X → Y} (hφ : UniformContinuous φ) :
    @Continuous (PositiveUniformMeasure X) (PositiveUniformMeasure Y)
      (@instTopologicalSpaceSubtype _ _
        (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace X)))
      (@instTopologicalSpaceSubtype _ _
        (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace Y)))
      (positiveUniformMeasureMap hφ) := by
  let _ : TopologicalSpace (UbDual X) := uebTopologicalSpace X
  let _ : TopologicalSpace (UbDual Y) := uebTopologicalSpace Y
  exact ((UniformMeasure.continuous_map_ueb hφ).comp continuous_subtype_val).subtype_mk _

theorem continuous_positiveUniformMeasureMap_weakUb {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {φ : X → Y} (hφ : UniformContinuous φ) :
    @Continuous (PositiveUniformMeasure X) (PositiveUniformMeasure Y)
      (@instTopologicalSpaceSubtype _ _
        (@instTopologicalSpaceSubtype _ _ (weakUbTopologicalSpace X)))
      (@instTopologicalSpaceSubtype _ _
        (@instTopologicalSpaceSubtype _ _ (weakUbTopologicalSpace Y)))
      (positiveUniformMeasureMap hφ) := by
  let _ : TopologicalSpace (UbDual X) := weakUbTopologicalSpace X
  let _ : TopologicalSpace (UbDual Y) := weakUbTopologicalSpace Y
  exact ((UniformMeasure.continuous_map_weakUb hφ).comp continuous_subtype_val).subtype_mk _

theorem UniformMeasure.map_of_le_apply {S : Type*} {uX uY : UniformSpace S} (hle : uX ≤ uY)
    (m : @UniformMeasure S uX) (g : @BoundedUniformContinuousFunction S uY) :
    (@UniformMeasure.map S S uX uY id (Filter.tendsto_id'.2 hle) m).1 g =
      m.1 (@BoundedUniformContinuousFunction.precomp S uX S uY id
        (Filter.tendsto_id'.2 hle) g) :=
  rfl

end Functoriality

end Papers.arxiv_2207_01956
