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

public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import Papers.arxiv_2207_01956.Pseudometrics
public import Papers.arxiv_2207_01956.UniformMeasures

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.Algebra.UniformConvergence
import Mathlib.Topology.UniformSpace.Compact

/-!
# Free Uniform Measures and Counterexample to Group Embedding

Formalization of Section 6 (`\ref{sec:freeunif}`) of Jan Pachl, *"An embedding theorem for uniform
measures on topological groups"* (`arXiv:2207.01956v4`, lines 1236–1274), together with the cited
Roelcke–Dierolf precompactness property for the infinite symmetric group (`[9.14]`).

## Main declarations

- `UniformlyContinuousFunction` ($\mathsf{U}(X)$): the real vector lattice of uniformly
  continuous real-valued functions on a uniform space $X$.
- `IsUE` ($\mathsf{UE}(X)$): the family of uniformly equicontinuous, pointwise bounded subsets of
  $\mathsf{U}(X)$.
- `ueUniformSpace`, `ueTopologicalSpace`: the $\mathsf{UE}$ uniformity and topology of uniform
  convergence on $\mathsf{UE}(X)$ sets.
- `FreeUniformMeasure` ($\mathfrak{M}_F(X)$), `PositiveFreeUniformMeasure` ($\mathfrak{M}_F(X)^+$),
  `freeUniformMeasureMap`, `positiveFreeUniformMeasureMap`: free uniform measures as the
  $\mathsf{UE}$-closure of molecular functionals on $\mathsf{U}(X)$ and functorial pushforwards.
- `freeUniformMeasureToUniformMeasure`, `freeUniformMeasureToUniformMeasure_injective`,
  `freeUniformMeasureToUniformMeasure_comp_map`,
  `freeUniformMeasureMap_injective_of_uniformMeasureMap_injective`,
  `toUniformlyContinuousFunction_bijective_iff`,
  `ueTopologicalSpace_eq_induced_uebTopologicalSpace_iff`,
  `freeUniformMeasureToUniformMeasure_bijective_of_forall_bounded`: linear injection
  $\mathfrak{M}_F(X) \hookrightarrow \mathfrak{M}_u(X)$, injectivity transfer, and topology
  agreement iff $\mathsf{U}(X) = U_b(X)$.
- `not_isEmbedding_positiveFreeUniformMeasureMap_right_to_lower`,
  `not_isEmbedding_freeUniformMeasureMap_of_not_positive`: Pachl's general counterexample
  showing $\mathfrak{M}_F(\mathsf{u_R} G)^+ \to \mathfrak{M}_F(\mathsf{u_\wedge} G)^+$ fails to
  be a topological embedding whenever $\mathsf{U}(\mathsf{u_R} G)$ contains an unbounded function
  while $\mathsf{U}(\mathsf{u_\wedge} G) = U_b(\mathsf{u_\wedge} G)$, and transfer to
  $\mathfrak{M}_F$.
- `not_isEmbedding_positiveFreeUniformMeasureMap_perm_nat`,
  `not_isEmbedding_freeUniformMeasureMap_perm_nat`: concrete instantiations on
  `Equiv.Perm ℕ` equipped with the topology of pointwise convergence.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function Set Topology
open scoped NNReal Pointwise UniformConvergence Uniformity

namespace Papers.arxiv_2207_01956

private lemma uniformEquicontinuous_real_iff' {X ι : Type*} [UniformSpace X] (F : ι → X → ℝ) :
    UniformEquicontinuous F ↔
      ∀ ε > 0, ∃ U ∈ 𝓤 X, ∀ {x y : X}, (x, y) ∈ U → ∀ i : ι, dist (F i x) (F i y) < ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h U hU ↦ ?_⟩
  · obtain ⟨V, hV, hVH⟩ := Filter.eventually_iff_exists_mem.1 (h _ (Metric.dist_mem_uniformity hε))
    exact ⟨V, hV, fun hxy i ↦ hVH _ hxy i⟩
  · obtain ⟨ε, hε, hεU⟩ := (Metric.uniformity_basis_dist (α := ℝ)).mem_iff.1 hU
    obtain ⟨V, hV, hVH⟩ := h ε hε
    filter_upwards [hV] with p hp i
    exact hεU (hVH hp i)

private lemma abs_min_const_sub_le (N a b : ℝ) : |min N a - min N b| ≤ |a - b| := by
  rcases le_total N a with ha | ha <;> rcases le_total N b with hb | hb
  · simp [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (sub_nonneg.2 hb)]
    exact (sub_le_sub_right ha b).trans (le_abs_self _)
  · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (sub_nonpos.2 ha)]
    exact (by linarith : -(a - N) ≤ -(a - b)).trans (neg_le_abs _)
  · simp [min_eq_right ha, min_eq_right hb]

/-! ### Uniformly continuous real-valued functions $\mathsf{U}(X)$ -/

/-- The space $\mathsf{U}(X)$ of uniformly continuous real-valued functions on a uniform space
`X`. -/
structure UniformlyContinuousFunction (X : Type*) [UniformSpace X] where
  /-- The underlying real-valued function. -/
  toFun : X → ℝ
  /-- Uniform continuity of the underlying function. -/
  uniformContinuous_toFun : UniformContinuous toFun

namespace UniformlyContinuousFunction

section Basic

variable {X : Type*} [UniformSpace X]

instance instFunLike : FunLike (UniformlyContinuousFunction X) X ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Two uniformly continuous functions are equal if they agree pointwise. -/
@[ext]
theorem ext {f g : UniformlyContinuousFunction X} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp] theorem coe_mk (f : X → ℝ) (hu : UniformContinuous f) : (mk f hu : X → ℝ) = f := rfl

instance instAddCommGroup : AddCommGroup (UniformlyContinuousFunction X) where
  zero := ⟨0, uniformContinuous_const⟩
  add f g := ⟨f + g, f.uniformContinuous_toFun.add g.uniformContinuous_toFun⟩
  neg f := ⟨-f, f.uniformContinuous_toFun.neg⟩
  sub f g := ⟨f - g, f.uniformContinuous_toFun.sub g.uniformContinuous_toFun⟩
  nsmul := @nsmulRec _ ⟨⟨0, uniformContinuous_const⟩⟩
    ⟨fun f g ↦ ⟨f + g, f.uniformContinuous_toFun.add g.uniformContinuous_toFun⟩⟩
  zsmul := @zsmulRec _ ⟨⟨0, uniformContinuous_const⟩⟩
    ⟨fun f g ↦ ⟨f + g, f.uniformContinuous_toFun.add g.uniformContinuous_toFun⟩⟩
    ⟨fun f ↦ ⟨-f, f.uniformContinuous_toFun.neg⟩⟩
    (@nsmulRec _ ⟨⟨0, uniformContinuous_const⟩⟩
      ⟨fun f g ↦ ⟨f + g, f.uniformContinuous_toFun.add g.uniformContinuous_toFun⟩⟩)
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _; zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _; neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm _ _; sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _

instance instSMul : SMul ℝ (UniformlyContinuousFunction X) where
  smul c f := ⟨c • (f : X → ℝ), (uniformContinuous_const_smul c).comp f.uniformContinuous_toFun⟩

@[simp] theorem coe_zero : ((0 : UniformlyContinuousFunction X) : X → ℝ) = 0 := rfl
@[simp] theorem zero_apply (x : X) : (0 : UniformlyContinuousFunction X) x = 0 := rfl
@[simp] theorem coe_add (f g : UniformlyContinuousFunction X) :
    ((f + g : UniformlyContinuousFunction X) : X → ℝ) = f + g := rfl
@[simp] theorem add_apply (f g : UniformlyContinuousFunction X) (x : X) :
    (f + g) x = f x + g x := rfl
@[simp] theorem coe_neg (f : UniformlyContinuousFunction X) :
    ((-f : UniformlyContinuousFunction X) : X → ℝ) = -f := rfl
@[simp] theorem neg_apply (f : UniformlyContinuousFunction X) (x : X) : (-f) x = -f x := rfl
@[simp] theorem coe_sub (f g : UniformlyContinuousFunction X) :
    ((f - g : UniformlyContinuousFunction X) : X → ℝ) = f - g := rfl
@[simp] theorem sub_apply (f g : UniformlyContinuousFunction X) (x : X) :
    (f - g) x = f x - g x := rfl
@[simp] theorem coe_smul (c : ℝ) (f : UniformlyContinuousFunction X) :
    ((c • f : UniformlyContinuousFunction X) : X → ℝ) = c • (f : X → ℝ) := rfl
@[simp] theorem smul_apply (c : ℝ) (f : UniformlyContinuousFunction X) (x : X) :
    (c • f) x = c * f x := rfl

instance instModule : Module ℝ (UniformlyContinuousFunction X) where
  one_smul f := ext fun x ↦ one_smul ℝ (f x)
  mul_smul a b f := ext fun x ↦ mul_smul a b (f x)
  smul_zero a := ext fun _ ↦ smul_zero a
  smul_add a f g := ext fun x ↦ smul_add a (f x) (g x)
  add_smul a b f := ext fun x ↦ add_smul a b (f x)
  zero_smul f := ext fun x ↦ zero_smul ℝ (f x)

instance instLattice : Lattice (UniformlyContinuousFunction X) where
  le f g := ∀ x, f x ≤ g x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ x := (h₁ x).trans (h₂ x)
  le_antisymm _ _ h₁ h₂ := ext fun x ↦ le_antisymm (h₁ x) (h₂ x)
  sup f g := ⟨fun x ↦ max (f x) (g x), by
    have huc := (uniformContinuous_const_smul (1 / 2 : ℝ)).comp
      ((f.uniformContinuous_toFun.add g.uniformContinuous_toFun).add
        (uniformContinuous_norm.comp (f.uniformContinuous_toFun.sub g.uniformContinuous_toFun)))
    convert huc using 1; ext x
    simp only [Function.comp_apply, Real.norm_eq_abs, smul_eq_mul]
    change max (f x) (g x) = 1 / 2 * (f x + g x + |f x - g x|)
    rcases le_total (f x) (g x) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring⟩
  le_sup_left _ _ _ := le_max_left _ _
  le_sup_right _ _ _ := le_max_right _ _
  sup_le _ _ _ h₁ h₂ x := max_le (h₁ x) (h₂ x)
  inf f g := ⟨fun x ↦ min (f x) (g x), by
    have huc := (uniformContinuous_const_smul (1 / 2 : ℝ)).comp
      ((f.uniformContinuous_toFun.add g.uniformContinuous_toFun).sub
        (uniformContinuous_norm.comp (f.uniformContinuous_toFun.sub g.uniformContinuous_toFun)))
    convert huc using 1; ext x
    simp only [Function.comp_apply, Real.norm_eq_abs, smul_eq_mul]
    change min (f x) (g x) = 1 / 2 * (f x + g x - |f x - g x|)
    rcases le_total (f x) (g x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring⟩
  inf_le_left _ _ _ := min_le_left _ _
  inf_le_right _ _ _ := min_le_right _ _
  le_inf _ _ _ h₁ h₂ x := le_min (h₁ x) (h₂ x)

@[simp] theorem sup_apply (f g : UniformlyContinuousFunction X) (x : X) :
    (f ⊔ g) x = max (f x) (g x) := rfl
@[simp] theorem inf_apply (f g : UniformlyContinuousFunction X) (x : X) :
    (f ⊓ g) x = min (f x) (g x) := rfl

theorem le_def {f g : UniformlyContinuousFunction X} : f ≤ g ↔ ∀ x, f x ≤ g x := Iff.rfl

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (UniformlyContinuousFunction X) where
  add_le_add_left _ _ h c x := add_le_add_left (h x) (c x)

instance instPosSMulMono : PosSMulMono ℝ (UniformlyContinuousFunction X) where
  smul_le_smul_of_nonneg_left _ hc _ _ h x := mul_le_mul_of_nonneg_left (h x) hc

variable (X) in
/-- The constant function `x ↦ c` in $\mathsf{U}(X)$. -/
def const (c : ℝ) : UniformlyContinuousFunction X := ⟨fun _ ↦ c, uniformContinuous_const⟩

@[simp] theorem const_apply (c : ℝ) (x : X) : const X c x = c := rfl

variable (X) in
/-- The constant unit function `x ↦ 1` in $\mathsf{U}(X)$. -/
def one : UniformlyContinuousFunction X := const X 1

@[simp] theorem one_apply (x : X) : one X x = 1 := rfl

/-- Functorial pullback `g ↦ g ∘ φ` along a uniformly continuous map `φ : X → Y`. -/
def precomp {Y : Type*} [UniformSpace Y] {φ : X → Y} (hφ : UniformContinuous φ) :
    UniformlyContinuousFunction Y →ₗ[ℝ] UniformlyContinuousFunction X where
  toFun g := ⟨g ∘ φ, g.uniformContinuous_toFun.comp hφ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := ext fun _ ↦ rfl

@[simp] theorem precomp_apply {Y : Type*} [UniformSpace Y] {φ : X → Y} (hφ : UniformContinuous φ)
    (g : UniformlyContinuousFunction Y) (x : X) : precomp hφ g x = g (φ x) := rfl

theorem precomp_monotone {Y : Type*} [UniformSpace Y] {φ : X → Y} (hφ : UniformContinuous φ)
    {g₁ g₂ : UniformlyContinuousFunction Y} (h : g₁ ≤ g₂) : precomp hφ g₁ ≤ precomp hφ g₂ :=
  le_def.2 fun x ↦ le_def.1 h (φ x)

@[simp] theorem precomp_const {Y : Type*} [UniformSpace Y] {φ : X → Y} (hφ : UniformContinuous φ)
    (c : ℝ) : precomp hφ (const Y c) = const X c := ext fun _ ↦ rfl

@[simp] theorem precomp_one {Y : Type*} [UniformSpace Y] {φ : X → Y} (hφ : UniformContinuous φ) :
    precomp hφ (one Y) = one X := ext fun _ ↦ rfl

/-- Symmetric truncation `x ↦ max (-N) (min N (f x))` of `f ∈ U(X)` into `U_b(X)` for `N ≥ 0`. -/
def clampBounded (f : UniformlyContinuousFunction X) (N : ℝ) (hN : 0 ≤ N) :
    BoundedUniformContinuousFunction X where
  toFun x := max (-N) (min N (f x))
  uniformContinuous_toFun := by
    have hlip : LipschitzWith 1 (fun t : ℝ ↦ max (-N) (min N t)) := by
      refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, max_comm (-N), max_comm (-N)]
      exact (abs_max_sub_max_le_abs (min N a) (min N b) (-N)).trans (abs_min_const_sub_le N a b)
    exact hlip.uniformContinuous.comp f.uniformContinuous_toFun
  map_bounded' := ⟨2 * N, fun x y ↦ by
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith [le_max_left (-N) (min N (f x)),
      max_le (neg_le_self hN) (min_le_left N (f x)),
      le_max_left (-N) (min N (f y)), max_le (neg_le_self hN) (min_le_left N (f y))]⟩

@[simp] theorem clampBounded_apply (f : UniformlyContinuousFunction X) (N : ℝ) (hN : 0 ≤ N)
    (x : X) : clampBounded f N hN x = max (-N) (min N (f x)) := rfl

theorem clampBounded_eq_self_of_abs_le (f : UniformlyContinuousFunction X) {N : ℝ} (hN : 0 ≤ N)
    {x : X} (hx : |f x| ≤ N) : clampBounded f N hN x = f x := by
  rcases abs_le.1 hx with ⟨h1, h2⟩
  simp [clampBounded, min_eq_right h2, max_eq_right h1]

theorem abs_clampBounded_le (f : UniformlyContinuousFunction X) (N : ℝ) (hN : 0 ≤ N) (x : X) :
    |clampBounded f N hN x| ≤ |f x| :=
  abs_le.2 ⟨le_max_of_le_right (le_min ((neg_nonpos.2 (abs_nonneg (f x))).trans hN)
    (neg_abs_le (f x))), max_le ((neg_nonpos.2 hN).trans (abs_nonneg (f x)))
    ((min_le_right _ _).trans (le_abs_self (f x)))⟩

end Basic

end UniformlyContinuousFunction

/-- Canonical linear inclusion $U_b(X) \hookrightarrow \mathsf{U}(X)$. -/
def BoundedUniformContinuousFunction.toUniformlyContinuousFunction {X : Type*} [UniformSpace X] :
    BoundedUniformContinuousFunction X →ₗ[ℝ] UniformlyContinuousFunction X where
  toFun f := ⟨f.toFun, f.uniformContinuous_toFun⟩
  map_add' _ _ := rfl
  map_smul' _ _ := UniformlyContinuousFunction.ext fun _ ↦ rfl

@[simp] theorem BoundedUniformContinuousFunction.toUniformlyContinuousFunction_apply
    {X : Type*} [UniformSpace X] (f : BoundedUniformContinuousFunction X) (x : X) :
    f.toUniformlyContinuousFunction x = f x := rfl

theorem BoundedUniformContinuousFunction.toUniformlyContinuousFunction_injective
    {X : Type*} [UniformSpace X] :
    Function.Injective (BoundedUniformContinuousFunction.toUniformlyContinuousFunction (X := X)) :=
  fun _ _ h ↦ BoundedUniformContinuousFunction.ext fun x ↦ by simpa using DFunLike.congr_fun h x

theorem BoundedUniformContinuousFunction.toUniformlyContinuousFunction_monotone
    {X : Type*} [UniformSpace X] {f g : BoundedUniformContinuousFunction X} (h : f ≤ g) :
    f.toUniformlyContinuousFunction ≤ g.toUniformlyContinuousFunction :=
  UniformlyContinuousFunction.le_def.2 fun x ↦ by
    simpa using BoundedUniformContinuousFunction.le_def.1 h x

/-! ### $\mathsf{UE}(X)$ subsets of $\mathsf{U}(X)$ -/

/-- A subset `H` of $\mathsf{U}(X)$ belongs to $\mathsf{UE}(X)$ if it is uniformly equicontinuous
and pointwise bounded on `X`. -/
def IsUE (X : Type*) [UniformSpace X] (H : Set (UniformlyContinuousFunction X)) : Prop :=
  UniformEquicontinuous (fun f : H ↦ (f.1 : X → ℝ)) ∧
    ∀ x : X, Bornology.IsBounded ((fun f : UniformlyContinuousFunction X ↦ f x) '' H)

namespace IsUE
variable {X : Type*} [UniformSpace X]

theorem subset {H₁ H₂ : Set (UniformlyContinuousFunction X)} (h₂ : IsUE X H₂)
    (hsub : H₁ ⊆ H₂) : IsUE X H₁ :=
  ⟨h₂.1.comp (Set.inclusion hsub), fun x ↦ (h₂.2 x).subset (Set.image_mono hsub)⟩

theorem union {H₁ H₂ : Set (UniformlyContinuousFunction X)} (h₁ : IsUE X H₁)
    (h₂ : IsUE X H₂) : IsUE X (H₁ ∪ H₂) := by
  refine ⟨fun U hU ↦ ?_, fun x ↦ by rw [Set.image_union]; exact (h₁.2 x).union (h₂.2 x)⟩
  filter_upwards [h₁.1 U hU, h₂.1 U hU] with p hp₁ hp₂ f
  rcases f with ⟨f, hf | hf⟩
  · exact hp₁ ⟨f, hf⟩
  · exact hp₂ ⟨f, hf⟩

theorem singleton (f : UniformlyContinuousFunction X) : IsUE X {f} := by
  refine ⟨fun U hU ↦ ?_, fun x ↦ by rw [Set.image_singleton]; exact isBounded_singleton⟩
  filter_upwards [f.uniformContinuous_toFun hU] with p hp ⟨g, hg⟩
  cases Set.mem_singleton_iff.1 hg; exact hp

theorem singleton_one : IsUE X {UniformlyContinuousFunction.one X} := singleton _

theorem image_precomp {Y : Type*} [UniformSpace Y] {φ : X → Y} (hφ : UniformContinuous φ)
    {H : Set (UniformlyContinuousFunction Y)} (hH : IsUE Y H) :
    IsUE X (UniformlyContinuousFunction.precomp hφ '' H) := by
  refine ⟨fun U hU ↦ ?_, fun x ↦ ?_⟩
  · filter_upwards [(uniformContinuous_def.1 hφ) _ (hH.1 U hU)] with p hp ⟨_, ⟨g, hg, rfl⟩⟩
    simpa using hp ⟨g, hg⟩
  · rw [show (fun g : UniformlyContinuousFunction X ↦ g x) ''
        (UniformlyContinuousFunction.precomp hφ '' H) =
      (fun f : UniformlyContinuousFunction Y ↦ f (φ x)) '' H by ext r; simp]; exact hH.2 (φ x)

theorem image_toUniformlyContinuousFunction {H : Set (BoundedUniformContinuousFunction X)}
    (hH : IsUEB X H) :
    IsUE X (BoundedUniformContinuousFunction.toUniformlyContinuousFunction '' H) := by
  refine ⟨?_, ?_⟩
  · rw [uniformEquicontinuous_real_iff']; intro ε hε
    obtain ⟨U, hU, hUH⟩ := (uniformEquicontinuous_real_iff' _).1 hH.1 ε hε
    exact ⟨U, hU, fun hxy ⟨_, ⟨f, hf, rfl⟩⟩ ↦ by simpa using hUH hxy ⟨f, hf⟩⟩
  · intro x; obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hH.2
    refine Metric.isBounded_iff_subset_closedBall 0 |>.2 ⟨max 0 C, ?_⟩
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    simpa [dist_zero_right] using (f.abs_apply_le_norm x).trans ((hC f hf).trans (le_max_right 0 C))

theorem clampBounded_range (f : UniformlyContinuousFunction X) :
    IsUE X (Set.range fun n : ℕ ↦
      (f.clampBounded n (Nat.cast_nonneg n)).toUniformlyContinuousFunction) := by
  refine ⟨?_, fun x ↦ Metric.isBounded_iff_subset_closedBall 0 |>.2 ⟨|f x|, ?_⟩⟩
  · rw [uniformEquicontinuous_real_iff']; intro ε hε
    obtain ⟨U, hU, hUf⟩ := (uniformEquicontinuous_real_iff' _).1 (singleton f).1 ε hε
    refine ⟨U, hU, fun {x y} hxy ⟨_, ⟨n, rfl⟩⟩ ↦ ?_⟩
    simp only [BoundedUniformContinuousFunction.toUniformlyContinuousFunction_apply, Real.dist_eq,
      UniformlyContinuousFunction.clampBounded_apply]
    rw [max_comm (-(n : ℝ)), max_comm (-(n : ℝ))]
    refine ((abs_max_sub_max_le_abs _ _ _).trans (abs_min_const_sub_le n (f x) (f y))).trans_lt
      (by simpa [Real.dist_eq] using hUf hxy ⟨f, rfl⟩)
  · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    simpa [dist_zero_right] using f.abs_clampBounded_le n (Nat.cast_nonneg n) x

/-- If every uniformly continuous real-valued function on `X` is bounded, then every
`H ∈ UE(X)` is uniformly bounded on `X`. -/
theorem isUniformlyBounded_of_forall_bounded
    (hbdd : ∀ g : UniformlyContinuousFunction X, ∃ C : ℝ, ∀ x : X, |g x| ≤ C)
    {H : Set (UniformlyContinuousFunction X)} (hH : IsUE X H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ H, ∀ x : X, |f x| ≤ C := by
  rcases H.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · exact ⟨0, le_rfl, fun _ h ↦ False.elim h⟩
  · have hpt_bdd : ∀ x : X, BddAbove ((fun f : UniformlyContinuousFunction X ↦ |f x|) '' H) := by
      intro x; obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 (hH.2 x)
      exact ⟨max 0 R, by
        rintro _ ⟨f, hf, rfl⟩; simpa [dist_zero_right] using (hR ⟨f, hf,
          rfl⟩).trans (le_max_right 0 R)⟩
    let env : X → ℝ := fun x ↦ sSup ((fun f : UniformlyContinuousFunction X ↦ |f x|) '' H)
    have hle_env : ∀ f ∈ H, ∀ x : X, |f x| ≤ env x := fun f hf x ↦
      le_csSup (hpt_bdd x) ⟨f, hf, rfl⟩
    have henv_uc : UniformContinuous env := by
      rw [UniformContinuous, (Metric.uniformity_basis_dist (α := ℝ)).tendsto_right_iff]; intro ε hε
      obtain ⟨U, hU, hUH⟩ := (uniformEquicontinuous_real_iff' _).1 hH.1 (ε / 2) (half_pos hε)
      filter_upwards [hU] with p hp; rw [Real.dist_eq, abs_lt]
      have h1 : env p.1 - env p.2 ≤ ε / 2 := by
        rw [sub_le_iff_le_add]; refine csSup_le ⟨|f₀ p.1|, f₀, hf₀, rfl⟩ ?_; rintro _ ⟨f, hf, rfl⟩
        have hstep := hUH hp ⟨f, hf⟩; rw [Real.dist_eq] at hstep
        linarith [abs_sub_abs_le_abs_sub (f p.1) (f p.2), hle_env f hf p.2]
      have h2 : env p.2 - env p.1 ≤ ε / 2 := by
        rw [sub_le_iff_le_add]; refine csSup_le ⟨|f₀ p.2|, f₀, hf₀, rfl⟩ ?_; rintro _ ⟨f, hf, rfl⟩
        have hstep := hUH hp ⟨f, hf⟩; rw [Real.dist_eq, abs_sub_comm] at hstep
        linarith [abs_sub_abs_le_abs_sub (f p.2) (f p.1), hle_env f hf p.1]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨C, hC⟩ := hbdd ⟨env, henv_uc⟩
    exact ⟨max 0 C, le_max_left 0 C, fun f hf x ↦
      (hle_env f hf x).trans ((le_abs_self _).trans ((hC x).trans (le_max_right 0 C)))⟩
end IsUE

/-! ### Dual functionals $\mathsf{U}(X)^*$ and the $\mathsf{UE}$ topology -/
/-- The algebraic dual space of linear functionals on $\mathsf{U}(X)$. -/
abbrev UDual (X : Type*) [UniformSpace X] := UniformlyContinuousFunction X →ₗ[ℝ] ℝ

section UDualTopology
variable (X : Type*) [UniformSpace X]

/-- Pointwise order on `UDual X`: `m ≤ n` iff `m f ≤ n f` for all `0 ≤ f`. -/
instance instPartialOrderUDual : PartialOrder (UDual X) where
  le m n := ∀ f : UniformlyContinuousFunction X, 0 ≤ f → m f ≤ n f
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ f hf := (h₁ f hf).trans (h₂ f hf)
  le_antisymm m n h₁ h₂ := by
    ext f
    have hpos : 0 ≤ f ⊔ 0 := UniformlyContinuousFunction.le_def.2 fun x ↦ le_max_right (f x) 0
    have hneg : 0 ≤ (-f) ⊔ 0 := UniformlyContinuousFunction.le_def.2 fun x ↦ le_max_right (-f x) 0
    have hdecomp : f = (f ⊔ 0) - ((-f) ⊔ 0) := by
      ext x
      simp only [UniformlyContinuousFunction.sub_apply, UniformlyContinuousFunction.sup_apply,
        UniformlyContinuousFunction.neg_apply, UniformlyContinuousFunction.zero_apply]
      rcases le_total 0 (f x) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
    have heq₁ : m (f ⊔ 0) = n (f ⊔ 0) := le_antisymm (h₁ _ hpos) (h₂ _ hpos)
    have heq₂ : m ((-f) ⊔ 0) = n ((-f) ⊔ 0) := le_antisymm (h₁ _ hneg) (h₂ _ hneg)
    conv_lhs => rw [hdecomp, map_sub, heq₁, heq₂]
    conv_rhs => rw [hdecomp, map_sub]

/-- View a linear functional `m : UDual X` as an element of `UniformOnFun` indexed by
$\mathsf{UE}(X)$. -/
def toUniformOnFunUE (m : UDual X) : UniformlyContinuousFunction X →ᵤ[{H | IsUE X H}] ℝ :=
  UniformOnFun.ofFun {H | IsUE X H} (m : UniformlyContinuousFunction X → ℝ)

theorem toUniformOnFunUE_injective : Function.Injective (toUniformOnFunUE X) := fun _ _ h ↦
  DFunLike.coe_injective (congr_arg (UniformOnFun.toFun {H | IsUE X H}) h)

/-- The $\mathsf{UE}$ uniformity on `UDual X` (uniform convergence on $\mathsf{UE}(X)$ sets). -/
@[instance_reducible]
def ueUniformSpace : UniformSpace (UDual X) := UniformSpace.comap (toUniformOnFunUE X) inferInstance

/-- The $\mathsf{UE}$ topology on `UDual X`. -/
@[instance_reducible]
def ueTopologicalSpace : TopologicalSpace (UDual X) := (ueUniformSpace X).toTopologicalSpace

theorem ueTopologicalSpace_eq_induced :
    ueTopologicalSpace X = TopologicalSpace.induced (toUniformOnFunUE X) inferInstance :=
  UniformSpace.toTopologicalSpace_comap

theorem isEmbedding_toUniformOnFunUE :
    @IsEmbedding (UDual X) _ (ueTopologicalSpace X) inferInstance (toUniformOnFunUE X) := by
  let _ : TopologicalSpace (UDual X) := ueTopologicalSpace X
  exact ⟨⟨ueTopologicalSpace_eq_induced X⟩, toUniformOnFunUE_injective X⟩

theorem t2Space_ue : @T2Space (UDual X) (ueTopologicalSpace X) := by
  let _ : TopologicalSpace (UDual X) := ueTopologicalSpace X
  have hcov : ⋃₀ {H | IsUE X H} = Set.univ := by
    ext f; simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨{f}, IsUE.singleton f, Set.mem_singleton f⟩
  have _ : T2Space (UniformlyContinuousFunction X →ᵤ[{H | IsUE X H}] ℝ) :=
    UniformOnFun.t2Space_of_covering hcov
  exact (isEmbedding_toUniformOnFunUE X).t2Space

theorem continuousAdd_ue : @ContinuousAdd (UDual X) (ueTopologicalSpace X) _ := by
  let _ := ueTopologicalSpace X
  refine ⟨(isEmbedding_toUniformOnFunUE X).continuous_iff.2 ?_⟩
  exact ((isEmbedding_toUniformOnFunUE X).continuous.comp continuous_fst).add
    ((isEmbedding_toUniformOnFunUE X).continuous.comp continuous_snd)

theorem continuousConstSMul_ue :
    @ContinuousConstSMul ℝ (UDual X) (ueTopologicalSpace X) _ := by
  let _ := ueTopologicalSpace X
  exact ⟨fun c ↦ (isEmbedding_toUniformOnFunUE X).continuous_iff.2
    (((isEmbedding_toUniformOnFunUE X).continuous).const_smul c)⟩

private lemma hasBasis_uniformity_ue :
    (@uniformity (UDual X) (ueUniformSpace X)).HasBasis
      (fun Hε : Set (UniformlyContinuousFunction X) × ℝ ↦ IsUE X Hε.1 ∧ 0 < Hε.2)
      (fun Hε ↦ {p : UDual X × UDual X | ∀ f ∈ Hε.1, dist (p.1 f) (p.2 f) < Hε.2}) := by
  have hbas := UniformOnFun.hasBasis_uniformity
    (α := UniformlyContinuousFunction X) (β := ℝ) {H | IsUE X H}
    ⟨{UniformlyContinuousFunction.one X}, IsUE.singleton_one⟩
    (fun H₁ hH₁ H₂ hH₂ ↦ ⟨H₁ ∪ H₂, hH₁.union hH₂, Set.subset_union_left, Set.subset_union_right⟩)
  rw [ueUniformSpace, uniformity_comap]
  refine (hbas.comap _).to_hasBasis ?_ ?_
  · rintro ⟨H, V⟩ ⟨hH, hV⟩
    obtain ⟨ε, hε, hεV⟩ := (Metric.uniformity_basis_dist (α := ℝ)).mem_iff.1 hV
    exact ⟨⟨H, ε⟩, ⟨hH, hε⟩, fun p hp f hf ↦ hεV (hp f hf)⟩
  · rintro ⟨H, ε⟩ ⟨hH, hε⟩
    exact ⟨⟨H, {q : ℝ × ℝ | dist q.1 q.2 < ε}⟩, ⟨hH, Metric.dist_mem_uniformity hε⟩, fun _ hp ↦ hp⟩

private lemma hasBasis_nhds_ue (m : UDual X) :
    (@nhds (UDual X) (ueTopologicalSpace X) m).HasBasis
      (fun Hε : Set (UniformlyContinuousFunction X) × ℝ ↦ IsUE X Hε.1 ∧ 0 < Hε.2)
      (fun Hε ↦ {n : UDual X | ∀ f ∈ Hε.1, dist (n f) (m f) < Hε.2}) := by
  rw [ueTopologicalSpace, @UniformSpace.nhds_eq_comap_uniformity _ (ueUniformSpace X)]
  refine ((hasBasis_uniformity_ue X).comap _).congr (fun _ ↦ Iff.rfl) (fun _ _ ↦ ?_)
  ext n; simp only [Set.mem_preimage, Set.mem_ofPred_eq, dist_comm]
end UDualTopology

/-! ### Free uniform measures $\mathfrak{M}_F(X)$, positive cone, and pushforwards -/

section FreeUniformMeasuresDef

variable (X : Type*) [UniformSpace X]

/-- The point mass $\partial(x) \in \mathsf{U}(X)^*$ at $x \in X$, sending $f \mapsto f(x)$. -/
def freePointMass (x : X) : UDual X where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' c f := UniformlyContinuousFunction.smul_apply c f x

@[simp] theorem freePointMass_apply (x : X) (f : UniformlyContinuousFunction X) :
    freePointMass X x f = f x := rfl

theorem freePointMass_nonneg (x : X) : 0 ≤ freePointMass X x :=
  fun _ hf ↦ UniformlyContinuousFunction.le_def.1 hf x

/-- The linear span $\mathsf{Mol}_F(X) \subseteq \mathsf{U}(X)^*$ of point masses on
$\mathsf{U}(X)$. -/
def freeMolecularSubmodule : Submodule ℝ (UDual X) := Submodule.span ℝ (Set.range (freePointMass X))

/-- The submodule $\mathfrak{M}_F(X) \subseteq \mathsf{U}(X)^*$ of free uniform measures, defined
as the $\mathsf{UE}$-closure of the linear span of point masses. -/
def freeUniformMeasureSubmodule : Submodule ℝ (UDual X) := by
  let _ := ueTopologicalSpace X; have _ := continuousAdd_ue X; have _ := continuousConstSMul_ue X
  exact (freeMolecularSubmodule X).topologicalClosure

/-- The subset $\mathfrak{M}_F(X) \subseteq \mathsf{U}(X)^*$ of free uniform measures. -/
def freeUniformMeasureSet : Set (UDual X) := freeUniformMeasureSubmodule X

/-- The space $\mathfrak{M}_F(X)$ of free uniform measures on $X$. -/
abbrev FreeUniformMeasure := freeUniformMeasureSubmodule X

/-- The positive cone $\mathfrak{M}_F(X)^+$ of nonnegative free uniform measures on $X$. -/
abbrev PositiveFreeUniformMeasure := {m : FreeUniformMeasure X // 0 ≤ m.1}

end FreeUniformMeasuresDef

private lemma freeMolecularSubmodule_induction {X : Type*} [UniformSpace X]
    {P : UDual X → Prop} (h0 : P 0) (hadd : ∀ n₁ n₂, P n₁ → P n₂ → P (n₁ + n₂))
    (hsmul : ∀ (c : ℝ) n, P n → P (c • n)) (hpt : ∀ x, P (freePointMass X x))
    {ν : UDual X} (hν : ν ∈ freeMolecularSubmodule X) : P ν := by
  rw [freeMolecularSubmodule, Submodule.mem_span] at hν
  refine hν { carrier := {n | P n}, zero_mem' := h0, add_mem' := hadd _ _, smul_mem' := hsmul } ?_
  rintro _ ⟨x, rfl⟩; exact hpt x

section FreeFunctoriality

/-- Linear dual pushforward $\mathsf{U}(X)^* \to \mathsf{U}(Y)^*$ induced by a uniformly
continuous map $\varphi : X \to Y$. -/
def freeUDualMap {X Y : Type*} [UniformSpace X] [UniformSpace Y] {φ : X → Y}
    (hφ : UniformContinuous φ) : UDual X →ₗ[ℝ] UDual Y where
  toFun m := m.comp (UniformlyContinuousFunction.precomp hφ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem freeUDualMap_apply {X Y : Type*} [UniformSpace X] [UniformSpace Y] {φ : X → Y}
    (hφ : UniformContinuous φ) (m : UDual X) (g : UniformlyContinuousFunction Y) :
    freeUDualMap hφ m g = m (UniformlyContinuousFunction.precomp hφ g) := rfl

theorem freeUDualMap_pointMass {X Y : Type*} [UniformSpace X] [UniformSpace Y] {φ : X → Y}
    (hφ : UniformContinuous φ) (x : X) :
    freeUDualMap hφ (freePointMass X x) = freePointMass Y (φ x) := by ext g; simp

theorem freeUDualMap_nonneg {X Y : Type*} [UniformSpace X] [UniformSpace Y] {φ : X → Y}
    (hφ : UniformContinuous φ) {m : UDual X} (hm : 0 ≤ m) : 0 ≤ freeUDualMap hφ m := fun _ hg ↦
  hm _ (by simpa using UniformlyContinuousFunction.precomp_monotone hφ hg)

theorem uniformContinuous_freeUDualMap_ue {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {φ : X → Y} (hφ : UniformContinuous φ) :
    @UniformContinuous (UDual X) (UDual Y) (ueUniformSpace X) (ueUniformSpace Y)
      (freeUDualMap hφ) := by
  refine ((hasBasis_uniformity_ue X).tendsto_iff (hasBasis_uniformity_ue Y)).2 ?_
  rintro ⟨H, ε⟩ ⟨hH, hε⟩
  exact ⟨⟨UniformlyContinuousFunction.precomp hφ '' H, ε⟩, ⟨hH.image_precomp hφ, hε⟩,
    fun p hp g hg ↦ hp (UniformlyContinuousFunction.precomp hφ g) ⟨g, hg, rfl⟩⟩

theorem continuous_freeUDualMap_ue {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {φ : X → Y} (hφ : UniformContinuous φ) :
    @Continuous (UDual X) (UDual Y) (ueTopologicalSpace X) (ueTopologicalSpace Y)
      (freeUDualMap hφ) :=
  @UniformContinuous.continuous (UDual X) (UDual Y) (ueUniformSpace X) (ueUniformSpace Y)
    (freeUDualMap hφ) (uniformContinuous_freeUDualMap_ue hφ)

theorem freeUDualMap_mem_freeUniformMeasureSet {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {φ : X → Y} (hφ : UniformContinuous φ) {m : UDual X} (hm : m ∈ freeUniformMeasureSet X) :
    freeUDualMap hφ m ∈ freeUniformMeasureSet Y := by
  have hmol : Set.MapsTo (freeUDualMap hφ) (freeMolecularSubmodule X) (freeMolecularSubmodule Y) :=
    fun _ hμ ↦ freeMolecularSubmodule_induction
      (P := fun n ↦ freeUDualMap hφ n ∈ freeMolecularSubmodule Y)
      (by simp) (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
      (fun c _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h)
      (fun x ↦ by rw [freeUDualMap_pointMass]; exact Submodule.subset_span ⟨φ x, rfl⟩) hμ
  rw [freeUniformMeasureSet, freeUniformMeasureSubmodule] at hm ⊢
  exact (@Set.MapsTo.closure (UDual X) (UDual Y) (ueTopologicalSpace X) (ueTopologicalSpace Y)
    (freeUDualMap hφ) _ _ hmol (continuous_freeUDualMap_ue hφ)) hm

/-- Functorial pushforward $\mathfrak{M}_F(\varphi) : \mathfrak{M}_F(X) \to \mathfrak{M}_F(Y)$
of free uniform measures along a uniformly continuous mapping $\varphi : X \to Y$. -/
def freeUniformMeasureMap {X Y : Type*} [UniformSpace X] [UniformSpace Y] {φ : X → Y}
    (hφ : UniformContinuous φ) : FreeUniformMeasure X →ₗ[ℝ] FreeUniformMeasure Y where
  toFun m := ⟨freeUDualMap hφ m.1, freeUDualMap_mem_freeUniformMeasureSet hφ m.2⟩
  map_add' m₁ m₂ := Subtype.ext ((freeUDualMap hφ).map_add m₁.1 m₂.1)
  map_smul' c m := Subtype.ext ((freeUDualMap hφ).map_smul c m.1)

@[simp] theorem freeUniformMeasureMap_apply {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {φ : X → Y} (hφ : UniformContinuous φ) (m : FreeUniformMeasure X)
    (g : UniformlyContinuousFunction Y) :
    (freeUniformMeasureMap hφ m).1 g = m.1 (UniformlyContinuousFunction.precomp hφ g) := rfl
theorem continuous_freeUniformMeasureMap_ue {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {φ : X → Y} (hφ : UniformContinuous φ) :
    @Continuous (FreeUniformMeasure X) (FreeUniformMeasure Y)
      (@instTopologicalSpaceSubtype _ _ (ueTopologicalSpace X))
      (@instTopologicalSpaceSubtype _ _ (ueTopologicalSpace Y)) (freeUniformMeasureMap hφ) := by
  let _ : TopologicalSpace (UDual X) := ueTopologicalSpace X
  let _ : TopologicalSpace (UDual Y) := ueTopologicalSpace Y
  exact ((continuous_freeUDualMap_ue hφ).comp continuous_subtype_val).subtype_mk _

/-- Restriction of $\mathfrak{M}_F(\varphi)$ to the positive cone $\mathfrak{M}_F(X)^+$. -/
def positiveFreeUniformMeasureMap {X Y : Type*} [UniformSpace X] [UniformSpace Y] {φ : X → Y}
    (hφ : UniformContinuous φ) (m : PositiveFreeUniformMeasure X) : PositiveFreeUniformMeasure Y :=
  ⟨freeUniformMeasureMap hφ m.1, freeUDualMap_nonneg hφ m.2⟩

theorem continuous_positiveFreeUniformMeasureMap_ue {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {φ : X → Y} (hφ : UniformContinuous φ) :
    @Continuous (PositiveFreeUniformMeasure X) (PositiveFreeUniformMeasure Y)
      (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _ (ueTopologicalSpace X)))
      (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _ (ueTopologicalSpace Y)))
      (positiveFreeUniformMeasureMap hφ) := by
  let _ : TopologicalSpace (UDual X) := ueTopologicalSpace X
  let _ : TopologicalSpace (UDual Y) := ueTopologicalSpace Y
  exact ((continuous_freeUniformMeasureMap_ue hφ).comp continuous_subtype_val).subtype_mk _
end FreeFunctoriality
/-! ### Identification $\mathfrak{M}_F(X) \hookrightarrow \mathfrak{M}_u(X)$ and coincidence -/
section Identification
variable (X : Type*) [UniformSpace X]

@[instance_reducible]
private def pointwiseUbTopology : TopologicalSpace (BoundedUniformContinuousFunction X) :=
  TopologicalSpace.induced (fun f : BoundedUniformContinuousFunction X ↦ (f : X → ℝ)) inferInstance

private lemma hasBasis_uniformity_ueb' :
    (@uniformity (UbDual X) (uebUniformSpace X)).HasBasis
      (fun Hε : Set (BoundedUniformContinuousFunction X) × ℝ ↦ IsUEB X Hε.1 ∧ 0 < Hε.2)
      (fun Hε ↦ {p : UbDual X × UbDual X | ∀ f ∈ Hε.1, dist (p.1 f) (p.2 f) < Hε.2}) := by
  have h_coe := UniformConvergenceCLM.isUniformInducing_coeFn (RingHom.id ℝ) ℝ {H | IsUEB X H}
  have hbas := UniformOnFun.hasBasis_uniformity
    (α := BoundedUniformContinuousFunction X) (β := ℝ) {H | IsUEB X H}
    ⟨{BoundedUniformContinuousFunction.one X}, IsUEB.singleton_one⟩
    (fun H₁ hH₁ H₂ hH₂ ↦ ⟨H₁ ∪ H₂, hH₁.union hH₂, Set.subset_union_left, Set.subset_union_right⟩)
  rw [uebUniformSpace_def, uniformity_comap, ← h_coe.comap_uniformity, Filter.comap_comap]
  refine (hbas.comap _).to_hasBasis ?_ ?_
  · rintro ⟨H, V⟩ ⟨hH, hV⟩
    obtain ⟨ε, hε, hεV⟩ := (Metric.uniformity_basis_dist (α := ℝ)).mem_iff.1 hV
    exact ⟨⟨H, ε⟩, ⟨hH, hε⟩, fun p hp f hf ↦ hεV (hp f hf)⟩
  · rintro ⟨H, ε⟩ ⟨hH, hε⟩
    exact ⟨⟨H, {q : ℝ × ℝ | dist q.1 q.2 < ε}⟩, ⟨hH, Metric.dist_mem_uniformity hε⟩, fun _ hp ↦ hp⟩

private lemma hasBasis_nhds_ueb' (m : UbDual X) :
    (@nhds (UbDual X) (uebTopologicalSpace X) m).HasBasis
      (fun Hε : Set (BoundedUniformContinuousFunction X) × ℝ ↦ IsUEB X Hε.1 ∧ 0 < Hε.2)
      (fun Hε ↦ {n : UbDual X | ∀ f ∈ Hε.1, dist (n f) (m f) < Hε.2}) := by
  change (@nhds (UbDual X) (uebUniformSpace X).toTopologicalSpace m).HasBasis _ _
  rw [@UniformSpace.nhds_eq_comap_uniformity _ (uebUniformSpace X)]
  refine ((hasBasis_uniformity_ueb' X).comap _).congr (fun _ ↦ Iff.rfl) (fun _ _ ↦ ?_)
  ext n; simp only [Set.mem_preimage, Set.mem_ofPred_eq, dist_comm]

private lemma continuousOn_isUEB_pointwise {m : UDual X} (hm : m ∈ freeUniformMeasureSet X)
    {H : Set (BoundedUniformContinuousFunction X)} (hH : IsUEB X H) :
    @ContinuousOn (BoundedUniformContinuousFunction X) ℝ (pointwiseUbTopology X) inferInstance
      (fun f ↦ m f.toUniformlyContinuousFunction) H := by
  let _ : TopologicalSpace (BoundedUniformContinuousFunction X) := pointwiseUbTopology X
  let _ : TopologicalSpace (UDual X) := ueTopologicalSpace X
  rw [freeUniformMeasureSet, freeUniformMeasureSubmodule] at hm
  rw [continuousOn_iff]; intro f₀ hf₀ V hV hf₀V
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV _ hf₀V
  obtain ⟨μ, hμ_mem, hμ_close⟩ :=
    mem_closure_iff_nhds_basis (hasBasis_nhds_ue X m) |>.1 hm
      ⟨BoundedUniformContinuousFunction.toUniformlyContinuousFunction '' H, ε / 3⟩
      ⟨IsUE.image_toUniformlyContinuousFunction hH, by positivity⟩
  have hμ_cont : Continuous (fun f : BoundedUniformContinuousFunction X ↦
      μ f.toUniformlyContinuousFunction) :=
    freeMolecularSubmodule_induction
      (P := fun n ↦ Continuous (fun f : BoundedUniformContinuousFunction X ↦
        n f.toUniformlyContinuousFunction))
      continuous_const (fun _ _ ha hb ↦ ha.add hb) (fun c _ ha ↦ ha.const_smul c)
      (fun x ↦ (continuous_apply x).comp continuous_induced_dom) hμ_mem
  refine ⟨(fun f ↦ μ f.toUniformlyContinuousFunction) ⁻¹'
      Metric.ball (μ f₀.toUniformlyContinuousFunction) (ε / 3),
    hμ_cont.isOpen_preimage _ Metric.isOpen_ball, by simp [hε], fun f ⟨hfU, hfH⟩ ↦ hball ?_⟩
  have h1 := hμ_close _ ⟨f, hfH, rfl⟩
  have h3 := hμ_close _ ⟨f₀, hf₀, rfl⟩
  simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, abs_lt] at hfU h1 h3 ⊢
  constructor <;> linarith

private def lipschitzUnitBall (Δ : X → X → ℝ) : Set (BoundedUniformContinuousFunction X) :=
  {f | ‖f‖ ≤ 1 ∧ ∀ x y, |f x - f y| ≤ Δ x y}

private lemma isUEB_lipschitzUnitBall {Δ : X → X → ℝ}
    (hΔ : Δ ∈ uniformPseudometrics ‹UniformSpace X›) : IsUEB X (lipschitzUnitBall X Δ) := by
  refine ⟨?_, isBounded_iff_forall_norm_le.2 ⟨1, fun _ hf ↦ hf.1⟩⟩
  rw [uniformEquicontinuous_real_iff']; intro ε hε
  refine ⟨{p : X × X | Δ p.1 p.2 < ε}, hΔ.2 ε hε, fun {x y} hxy ⟨f, hf⟩ ↦ ?_⟩
  rw [Real.dist_eq]; exact (hf.2 x y).trans_lt hxy

private lemma isCompact_lipschitzUnitBall_pointwise {Δ : X → X → ℝ}
    (hΔ : Δ ∈ uniformPseudometrics ‹UniformSpace X›) :
    @IsCompact (BoundedUniformContinuousFunction X) (pointwiseUbTopology X)
      (lipschitzUnitBall X Δ) := by
  let _ : TopologicalSpace (BoundedUniformContinuousFunction X) := pointwiseUbTopology X
  have hind : IsInducing (fun f : BoundedUniformContinuousFunction X ↦ (f : X → ℝ)) := ⟨rfl⟩
  rw [hind.isCompact_iff]
  let K : Set (X → ℝ) :=
    {g : X → ℝ | (∀ x, g x ∈ Set.Icc (-1 : ℝ) 1) ∧ ∀ x y, |g x - g y| ≤ Δ x y}
  have himg : (fun f : BoundedUniformContinuousFunction X ↦ (f : X → ℝ)) ''
      lipschitzUnitBall X Δ = K := by
    ext g; simp only [Set.mem_image, lipschitzUnitBall, Set.mem_ofPred_eq, K, Set.mem_Icc]
    constructor
    · rintro ⟨f, ⟨hfn, hflip⟩, rfl⟩
      exact ⟨fun x ↦
        abs_le.1 ((BoundedUniformContinuousFunction.norm_le zero_le_one).1 hfn x), hflip⟩
    · rintro ⟨hgbdd, hglip⟩
      have huc : UniformContinuous g := by
        rw [UniformContinuous, (Metric.uniformity_basis_dist (α := ℝ)).tendsto_right_iff]
        intro ε hε; filter_upwards [hΔ.2 ε hε] with p hp
        rw [Real.dist_eq]; exact (hglip p.1 p.2).trans_lt hp
      have hb : ∃ C, ∀ x y, dist (g x) (g y) ≤ C := ⟨2, fun x y ↦ by
        rw [Real.dist_eq, abs_sub_le_iff]; constructor <;> linarith [hgbdd x, hgbdd y]⟩
      refine ⟨⟨g, huc, hb⟩, ⟨?_, hglip⟩, rfl⟩
      rw [BoundedUniformContinuousFunction.norm_le zero_le_one]; exact fun x ↦ abs_le.2 (hgbdd x)
  rw [himg]
  have hbox : IsCompact (Set.univ.pi fun _ : X ↦ Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed : IsClosed K := by
    rw [show K = (Set.univ.pi fun _ : X ↦ Set.Icc (-1 : ℝ) 1) ∩
        ⋂ (x : X) (y : X), {g : X → ℝ | |g x - g y| ≤ Δ x y} by
      ext g; simp only [K, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
        forall_true_left, Set.mem_iInter]]
    exact hbox.isClosed.inter (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_le ((continuous_apply x).sub (continuous_apply y)).abs continuous_const)
  exact hbox.of_isClosed_subset hclosed fun _ hg x _ ↦ hg.1 x

/-- Every free uniform measure $\mathfrak{m} \in \mathfrak{M}_F(X)$ restricts to a norm-bounded
linear functional on $U_b(X)$. -/
theorem exists_norm_bound_on_ub {m : UDual X} (hm : m ∈ freeUniformMeasureSet X) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : BoundedUniformContinuousFunction X, |m f.toUniformlyContinuousFunction| ≤ C * ‖f‖ := by
  let _ : TopologicalSpace (BoundedUniformContinuousFunction X) := pointwiseUbTopology X
  by_contra hnot; push Not at hnot
  choose f hf using fun n : ℕ ↦ hnot ((n + 1 : ℝ) * (2 : ℝ) ^ (n + 2)) (by positivity)
  have hfnorm_pos : ∀ n : ℕ, 0 < ‖f n‖ := fun n ↦ by
    by_contra hle; push Not at hle; have h := hf n
    rw [norm_le_zero_iff.1 hle, norm_zero, mul_zero, map_zero, map_zero, abs_zero] at h
    exact lt_irrefl 0 h
  let g : ℕ → BoundedUniformContinuousFunction X := fun n ↦ (1 / ‖f n‖) • f n
  have hgnorm : ∀ n : ℕ, ‖g n‖ = 1 := fun n ↦ by
    simp [g, norm_smul, inv_mul_cancel₀ (hfnorm_pos n).ne']
  have hgm : ∀ n : ℕ,
      (n + 1 : ℝ) * (2 : ℝ) ^ (n + 2) ≤ |m (g n).toUniformlyContinuousFunction| := fun n ↦ by
    change (n + 1 : ℝ) * (2 : ℝ) ^ (n + 2) ≤
      |m ((1 / ‖f n‖) • (f n).toUniformlyContinuousFunction)|
    rw [LinearMap.map_smul m, smul_eq_mul, abs_mul, abs_of_pos (one_div_pos.2 (hfnorm_pos n)),
      one_div_mul_eq_div, le_div_iff₀ (hfnorm_pos n)]
    exact (hf n).le
  have hterm_le : ∀ (x y : X) (n : ℕ), 0 ≤ (1 / 2 : ℝ) ^ (n + 1) * |(g n) x - (g n) y| ∧
      (1 / 2 : ℝ) ^ (n + 1) * |(g n) x - (g n) y| ≤ (1 / 2 : ℝ) ^ n := fun x y n ↦ by
    refine ⟨by positivity, ?_⟩
    have hdiff : |(g n) x - (g n) y| ≤ 2 := by
      have hx := abs_le.1 ((g n).abs_apply_le_norm x)
      have hy := abs_le.1 ((g n).abs_apply_le_norm y)
      rw [hgnorm n] at hx hy; rw [abs_sub_le_iff]; constructor <;> linarith
    calc (1 / 2 : ℝ) ^ (n + 1) * |(g n) x - (g n) y| ≤ (1 / 2 : ℝ) ^ (n + 1) * 2 := by gcongr
      _ = (1 / 2 : ℝ) ^ n := by ring
  have hsumm : ∀ x y : X, Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * |(g n) x - (g n) y|) :=
    fun x y ↦ Summable.of_nonneg_of_le (fun n ↦ (hterm_le x y n).1) (fun n ↦ (hterm_le x y n).2)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  let Δ : X → X → ℝ := fun x y ↦ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * |(g n) x - (g n) y|
  have hΔ_ps : IsPseudometric Δ :=
    { self := fun x ↦ by simp [Δ]
      comm := fun x y ↦ tsum_congr fun n ↦ by rw [abs_sub_comm]
      triangle := fun x y z ↦ by
        rw [← (hsumm x y).tsum_add (hsumm y z)]
        exact ((hsumm x z).tsum_le_tsum (fun n ↦ by
          nlinarith [abs_sub_le ((g n) x) ((g n) y) ((g n) z),
            show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) by positivity])
          ((hsumm x y).add (hsumm y z))) }
  have hΔ_unif : Δ ∈ uniformPseudometrics ‹UniformSpace X› := by
    refine ⟨hΔ_ps, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    have hU : {p : X × X | ∀ i : Fin (N + 1), dist ((g i) p.1) ((g i) p.2) < ε / 2} ∈ 𝓤 X := by
      rw [Set.ofPred_forall, Filter.iInter_mem]
      exact fun i ↦ (g i).uniformContinuous_toFun (Metric.dist_mem_uniformity (half_pos hε))
    filter_upwards [hU] with p hp; simp only [Δ] at hp ⊢
    rw [← (hsumm p.1 p.2).sum_add_tsum_nat_add (N + 1)]
    have hhead : ∑ i ∈ Finset.range (N + 1),
        (1 / 2 : ℝ) ^ (i + 1) * |(g i) p.1 - (g i) p.2| < ε / 2 := by
      have hle : ∑ i ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (i + 1) * |(g i) p.1 - (g i) p.2| ≤
          (∑ i ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (i + 1)) * (ε / 2) := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
        have hlt := hp ⟨i, Finset.mem_range.1 hi⟩; rw [Real.dist_eq] at hlt
        exact mul_le_mul_of_nonneg_left hlt.le (by positivity)
      have hgeom_eq : ∀ n : ℕ,
          ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ (n + 1) :=
        fun n ↦ by
          induction n with
          | zero => norm_num
          | succ k ih => rw [Finset.sum_range_succ, ih]; ring
      have hgeom : ∑ i ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (i + 1) < 1 := by
        rw [hgeom_eq N]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (N + 1) by positivity]
      nlinarith
    have htail : ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + (N + 1) + 1) *
        |(g (i + (N + 1))) p.1 - (g (i + (N + 1))) p.2| ≤ (1 / 2 : ℝ) ^ N := by
      refine (((summable_nat_add_iff (N + 1)).2 (hsumm p.1 p.2)).tsum_le_tsum
        (fun i ↦ (hterm_le p.1 p.2 (i + (N + 1))).2)
        ((summable_nat_add_iff (N + 1)).2
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)))).trans ?_
      rw [show (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + (N + 1))) =
          fun i : ℕ ↦ (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ i from funext fun _ ↦ by ring,
        tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      linarith [show (1 / 2 : ℝ) ^ (N + 1) * (1 - 1 / 2 : ℝ)⁻¹ = (1 / 2 : ℝ) ^ N by ring]
    linarith
  have hcomp := isCompact_lipschitzUnitBall_pointwise X hΔ_unif
  have hcont := continuousOn_isUEB_pointwise X hm (isUEB_lipschitzUnitBall X hΔ_unif)
  obtain ⟨M, hM⟩ := (hcomp.image_of_continuousOn hcont).isBounded.subset_closedBall 0
  let h : ℕ → BoundedUniformContinuousFunction X := fun n ↦ ((1 / 2 : ℝ) ^ (n + 2)) • g n
  have hh_mem : ∀ n : ℕ, h n ∈ lipschitzUnitBall X Δ := fun n ↦ by
    refine ⟨?_, fun x y ↦ ?_⟩
    · simp only [h, norm_smul, hgnorm n, mul_one, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2))]
      exact pow_le_one₀ (by positivity) (by norm_num)
    · simp only [h, BoundedUniformContinuousFunction.smul_apply, ← mul_sub, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2))]
      refine (le_trans ?_ ((hsumm x y).le_tsum n (fun k _ ↦ (hterm_le x y k).1)))
      rw [pow_succ']; nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) * |(g n) x - (g n) y|
        by positivity]
  obtain ⟨N, hN⟩ := exists_nat_gt M
  have hbound := hM ⟨h N, hh_mem N, rfl⟩
  simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hbound
  change |m (((1 / 2 : ℝ) ^ (N + 2)) • (g N).toUniformlyContinuousFunction)| ≤ M at hbound
  rw [LinearMap.map_smul m, smul_eq_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (N + 2))] at hbound
  have hpow : (1 / 2 : ℝ) ^ (N + 2) * (2 : ℝ) ^ (N + 2) = 1 := by rw [← mul_pow]; norm_num
  have h2 : (N : ℝ) + 1 = (1 / 2 : ℝ) ^ (N + 2) * ((N + 1 : ℝ) * (2 : ℝ) ^ (N + 2)) := by
    calc (N : ℝ) + 1 = ((N : ℝ) + 1) * ((1 / 2 : ℝ) ^ (N + 2) * (2 : ℝ) ^ (N + 2)) := by
          rw [hpow, mul_one]
      _ = (1 / 2 : ℝ) ^ (N + 2) * ((N + 1 : ℝ) * (2 : ℝ) ^ (N + 2)) := by ring
  nlinarith [hgm N, show (0 : ℝ) < (1 / 2 : ℝ) ^ (N + 2) by positivity]

/-- Restriction of a free uniform measure $\mathfrak{m} \in \mathfrak{M}_F(X)$ to $U_b(X)$,
producing an element of $U_b(X)^*$. -/
def restrictToUbDual (m : FreeUniformMeasure X) : UbDual X :=
  let h := exists_norm_bound_on_ub X m.2
  LinearMap.mkContinuous
    { toFun := fun f ↦ m.1 f.toUniformlyContinuousFunction
      map_add' := fun f g ↦
        m.1.map_add f.toUniformlyContinuousFunction g.toUniformlyContinuousFunction
      map_smul' := fun _ _ ↦ by simp }
    (Classical.choose h) (Classical.choose_spec h).2

@[simp] theorem restrictToUbDual_apply (m : FreeUniformMeasure X)
    (f : BoundedUniformContinuousFunction X) :
    restrictToUbDual X m f = m.1 f.toUniformlyContinuousFunction := rfl

theorem restrictToUbDual_mem_uniformMeasureSet (m : FreeUniformMeasure X) :
    restrictToUbDual X m ∈ uniformMeasureSet X := by
  let _ := uebTopologicalSpace X; let _ := ueTopologicalSpace X
  change restrictToUbDual X m ∈ closure (molecularSubmodule X : Set (UbDual X))
  rw [mem_closure_iff_nhds_basis (hasBasis_nhds_ueb' X (restrictToUbDual X m))]
  rintro ⟨H, ε⟩ ⟨hH, hε⟩
  obtain ⟨ν, hν_mem, hν_close⟩ := mem_closure_iff_nhds_basis (hasBasis_nhds_ue X m.1) |>.1 m.2
    ⟨BoundedUniformContinuousFunction.toUniformlyContinuousFunction '' H, ε⟩
    ⟨IsUE.image_toUniformlyContinuousFunction hH, hε⟩
  obtain ⟨μ, hμ_mem, hμ_eq⟩ := freeMolecularSubmodule_induction
    (P := fun n ↦ ∃ μ ∈ molecularSubmodule X,
      ∀ f : BoundedUniformContinuousFunction X, μ f = n f.toUniformlyContinuousFunction)
    ⟨0, zero_mem _, fun _ ↦ rfl⟩
    (fun _ _ ⟨μ₁, h₁, e₁⟩ ⟨μ₂, h₂, e₂⟩ ↦ ⟨μ₁ + μ₂, add_mem h₁ h₂, fun f ↦ by simp [e₁ f, e₂ f]⟩)
    (fun c _ ⟨μ, hμ, e⟩ ↦ ⟨c • μ, Submodule.smul_mem _ c hμ, fun f ↦ by simp [e f]⟩)
    (fun x ↦ ⟨pointMass X x, Submodule.subset_span ⟨x, rfl⟩, fun f ↦ by simp⟩) hν_mem
  refine ⟨μ, hμ_mem, fun f hf ↦ ?_⟩
  rw [restrictToUbDual_apply, hμ_eq f]; exact hν_close _ ⟨f, hf, rfl⟩

/-- Canonical linear embedding $\mathfrak{M}_F(X) \hookrightarrow \mathfrak{M}_u(X)$ obtained by
restricting functionals on $\mathsf{U}(X)$ to $U_b(X)$. -/
def freeUniformMeasureToUniformMeasure : FreeUniformMeasure X →ₗ[ℝ] UniformMeasure X where
  toFun m := ⟨restrictToUbDual X m, restrictToUbDual_mem_uniformMeasureSet X m⟩
  map_add' _ _ := Subtype.ext (by ext f; simp)
  map_smul' _ _ := Subtype.ext (by ext f; simp)
@[simp] theorem freeUniformMeasureToUniformMeasure_apply (m : FreeUniformMeasure X)
    (f : BoundedUniformContinuousFunction X) :
    (freeUniformMeasureToUniformMeasure X m).1 f = m.1 f.toUniformlyContinuousFunction := by
  simp [freeUniformMeasureToUniformMeasure]

/-- The canonical linear map $\mathfrak{M}_F(X) \to \mathfrak{M}_u(X)$ is injective. -/
theorem freeUniformMeasureToUniformMeasure_injective :
    Function.Injective (freeUniformMeasureToUniformMeasure X) := by
  let _ := ueTopologicalSpace X
  intro m₁ m₂ hm; rw [← sub_eq_zero]; let m : FreeUniformMeasure X := m₁ - m₂
  have hzero : ∀ f : BoundedUniformContinuousFunction X, m.1 f.toUniformlyContinuousFunction = 0 :=
    fun f ↦ by
      have hf := DFunLike.congr_fun (congr_arg Subtype.val hm) f
      simp only [freeUniformMeasureToUniformMeasure_apply] at hf; simp [m, hf]
  ext g; simp only [Submodule.coe_zero, LinearMap.zero_apply]
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  let H := Set.range fun n : ℕ ↦
    (g.clampBounded n (Nat.cast_nonneg n)).toUniformlyContinuousFunction
  obtain ⟨ν, hν_mem, hν_close⟩ := mem_closure_iff_nhds_basis (hasBasis_nhds_ue X m.1) |>.1 m.2
    ⟨H ∪ {g}, ε / 2⟩ ⟨(IsUE.clampBounded_range g).union (IsUE.singleton g), half_pos hε⟩
  obtain ⟨s, hs⟩ := freeMolecularSubmodule_induction
    (P := fun n ↦ ∃ s : Finset X, ∀ h₁ h₂ : UniformlyContinuousFunction X,
      (∀ x ∈ s, h₁ x = h₂ x) → n h₁ = n h₂)
    ⟨∅, fun _ _ _ ↦ rfl⟩
    (fun _ _ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ ↦ by
      classical
      exact ⟨s₁ ∪ s₂, fun h₁ h₂ heq ↦ by
        simp only [LinearMap.add_apply]
        rw [hs₁ h₁ h₂ fun x hx ↦ heq x (Finset.mem_union_left _ hx),
          hs₂ h₁ h₂ fun x hx ↦ heq x (Finset.mem_union_right _ hx)]⟩)
    (fun c _ ⟨s, hs⟩ ↦ ⟨s, fun h₁ h₂ heq ↦ by simp [hs h₁ h₂ heq]⟩)
    (fun x ↦ ⟨{x}, fun h₁ h₂ heq ↦ by simpa using heq x (Finset.mem_singleton_self x)⟩) hν_mem
  obtain ⟨N, hN⟩ := exists_nat_ge (∑ x ∈ s, |g x|)
  let gN := (g.clampBounded N (Nat.cast_nonneg N)).toUniformlyContinuousFunction
  have hgN_eq : ν gN = ν g := hs gN g fun x hx ↦ by
    simp only [gN, BoundedUniformContinuousFunction.toUniformlyContinuousFunction_apply]
    exact g.clampBounded_eq_self_of_abs_le (Nat.cast_nonneg N)
      ((Finset.single_le_sum (fun y _ ↦ abs_nonneg (g y)) hx).trans hN)
  have h1 : dist (m.1 g) (ν g) < ε / 2 := by rw [dist_comm]; exact hν_close g (.inr rfl)
  have h2 : dist (ν gN) (m.1 gN) < ε / 2 := hν_close gN (.inl ⟨N, rfl⟩)
  rw [hzero _, hgN_eq, dist_zero_right, Real.norm_eq_abs] at h2
  rw [Real.dist_eq] at h1; rw [dist_zero_right, Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (m.1 g) (ν g)]

/-- The $\mathsf{UE}$ topology on $\mathfrak{M}_F(X)$ is finer than the $\mathsf{UEB}$ topology
inherited from $\mathfrak{M}_u(X)$. -/
theorem continuous_freeUniformMeasureToUniformMeasure :
    @Continuous (FreeUniformMeasure X) (UniformMeasure X)
      (@instTopologicalSpaceSubtype _ _ (ueTopologicalSpace X))
      (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace X))
      (freeUniformMeasureToUniformMeasure X) := by
  let _ : UniformSpace (UDual X) := ueUniformSpace X
  let _ : UniformSpace (UbDual X) := uebUniformSpace X
  refine UniformContinuous.continuous ?_
  rw [UniformContinuous, uniformity_subtype, uniformity_subtype, Filter.tendsto_comap_iff]
  refine ((hasBasis_uniformity_ue X).comap _).tendsto_iff (hasBasis_uniformity_ueb' X) |>.2 ?_
  rintro ⟨H, ε⟩ ⟨hH, hε⟩
  exact ⟨⟨BoundedUniformContinuousFunction.toUniformlyContinuousFunction '' H, ε⟩,
    ⟨IsUE.image_toUniformlyContinuousFunction hH, hε⟩,
    fun p hp f hf ↦ by simpa using hp f.toUniformlyContinuousFunction ⟨f, hf, rfl⟩⟩

/-- When every uniformly continuous real-valued function on `X` is bounded, the canonical
inclusion $U_b(X) \hookrightarrow \mathsf{U}(X)$ is bijective. -/
theorem toUniformlyContinuousFunction_bijective_of_forall_bounded
    (hbdd : ∀ g : UniformlyContinuousFunction X, ∃ C : ℝ, ∀ x : X, |g x| ≤ C) :
    Function.Bijective
      (BoundedUniformContinuousFunction.toUniformlyContinuousFunction (X := X)) := by
  refine ⟨BoundedUniformContinuousFunction.toUniformlyContinuousFunction_injective, fun g ↦ ?_⟩
  obtain ⟨C, hC⟩ := hbdd g
  refine ⟨⟨g.toFun, g.uniformContinuous_toFun, ⟨2 * max 0 C, fun x y ↦ ?_⟩⟩, rfl⟩
  change |g x - g y| ≤ 2 * max 0 C; rw [abs_sub_le_iff]
  have hx := abs_le.1 ((hC x).trans (le_max_right 0 C))
  have hy := abs_le.1 ((hC y).trans (le_max_right 0 C))
  exact ⟨by linarith, by linarith⟩

/-- The canonical inclusion $U_b(X) \hookrightarrow \mathsf{U}(X)$ is bijective if and only if
every uniformly continuous real-valued function on `X` is bounded. -/
theorem toUniformlyContinuousFunction_bijective_iff :
    Function.Bijective
        (BoundedUniformContinuousFunction.toUniformlyContinuousFunction (X := X)) ↔
      ∀ g : UniformlyContinuousFunction X, ∃ C : ℝ, ∀ x : X, |g x| ≤ C :=
  ⟨fun hbij g ↦ let ⟨f, hf⟩ := hbij.2 g; ⟨‖f‖, fun x ↦ hf ▸ f.abs_apply_le_norm x⟩,
    toUniformlyContinuousFunction_bijective_of_forall_bounded X⟩

private lemma isUEB_preimage_toUC_of_forall_bounded
    (hbdd : ∀ g : UniformlyContinuousFunction X, ∃ C : ℝ, ∀ x : X, |g x| ≤ C)
    {H : Set (UniformlyContinuousFunction X)} (hH : IsUE X H) :
    IsUEB X {f : BoundedUniformContinuousFunction X | f.toUniformlyContinuousFunction ∈ H} := by
  obtain ⟨C, _, hC⟩ := IsUE.isUniformlyBounded_of_forall_bounded hbdd hH
  refine ⟨?_, isBounded_iff_forall_norm_le.2 ⟨C, fun f hf ↦ ?_⟩⟩
  · rw [uniformEquicontinuous_real_iff']; intro δ hδ
    obtain ⟨U, hU, hUH⟩ := (uniformEquicontinuous_real_iff' _).1 hH.1 δ hδ
    exact ⟨U, hU, fun hxy ⟨f, hf⟩ ↦ by simpa using hUH hxy ⟨f.toUniformlyContinuousFunction, hf⟩⟩
  · rw [BoundedUniformContinuousFunction.norm_le (by positivity)]
    simpa using hC f.toUniformlyContinuousFunction hf

/-- When every uniformly continuous real-valued function on `X` is bounded, the $\mathsf{UE}$
uniformity on $\mathfrak{M}_F(X)$ coincides with the pullback of the $\mathsf{UEB}$ uniformity
on $\mathfrak{M}_u(X)$. -/
theorem ueUniformSpace_eq_comap_uebUniformSpace_of_forall_bounded
    (hbdd : ∀ g : UniformlyContinuousFunction X, ∃ C : ℝ, ∀ x : X, |g x| ≤ C) :
    @instUniformSpaceSubtype _ _ (ueUniformSpace X) =
      UniformSpace.comap (freeUniformMeasureToUniformMeasure X)
        (@instUniformSpaceSubtype _ _ (uebUniformSpace X)) := by
  let _ : UniformSpace (UDual X) := ueUniformSpace X
  let _ : UniformSpace (UbDual X) := uebUniformSpace X
  apply UniformSpace.ext
  have hbas_ueb : (@uniformity (FreeUniformMeasure X)
      (UniformSpace.comap (freeUniformMeasureToUniformMeasure X)
        (inferInstance : UniformSpace (UniformMeasure X)))).HasBasis
      (fun Hε : Set (BoundedUniformContinuousFunction X) × ℝ ↦ IsUEB X Hε.1 ∧ 0 < Hε.2)
      (fun Hε ↦ {p : FreeUniformMeasure X × FreeUniformMeasure X |
        ∀ f ∈ Hε.1, dist (p.1.1 f.toUniformlyContinuousFunction)
          (p.2.1 f.toUniformlyContinuousFunction) < Hε.2}) := by
    rw [uniformity_comap, uniformity_subtype, Filter.comap_comap]
    exact ((hasBasis_uniformity_ueb' X).comap _).congr
      (fun _ ↦ Iff.rfl) (fun _ _ ↦ by ext p; simp)
  refine ((hasBasis_uniformity_ue X).comap _).ext hbas_ueb ?_ ?_
  · rintro ⟨H, ε⟩ ⟨hH, hε⟩
    refine ⟨⟨{f | f.toUniformlyContinuousFunction ∈ H}, ε⟩,
      ⟨isUEB_preimage_toUC_of_forall_bounded X hbdd hH, hε⟩, fun p hp g hg ↦ ?_⟩
    obtain ⟨f, rfl⟩ := (toUniformlyContinuousFunction_bijective_of_forall_bounded X hbdd).2 g
    exact hp f hg
  · rintro ⟨H, ε⟩ ⟨hH, hε⟩
    exact ⟨⟨BoundedUniformContinuousFunction.toUniformlyContinuousFunction '' H, ε⟩,
      ⟨IsUE.image_toUniformlyContinuousFunction hH, hε⟩, fun p hp f hf ↦ hp _ ⟨f, hf, rfl⟩⟩

private lemma forall_bounded_of_ueTopology_eq_induced_ueb
    (heq : @instTopologicalSpaceSubtype _ _ (ueTopologicalSpace X) =
      TopologicalSpace.induced (freeUniformMeasureToUniformMeasure X)
        (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace X))) :
    ∀ g : UniformlyContinuousFunction X, ∃ C : ℝ, ∀ x : X, |g x| ≤ C := fun g ↦ by
  have hmem : {μ : FreeUniformMeasure X | |μ.1 g| < 1} ∈
      @nhds (FreeUniformMeasure X) (@instTopologicalSpaceSubtype _ _ (ueTopologicalSpace X)) 0 := by
    rw [@nhds_induced _ _ (ueTopologicalSpace X) Subtype.val 0, Submodule.coe_zero]
    exact Filter.mem_comap.2 ⟨_,
      (hasBasis_nhds_ue X 0).mem_of_mem (i := ({g}, 1)) ⟨IsUE.singleton g, zero_lt_one⟩,
      fun μ hμ ↦ by simpa [dist_zero_right, Real.norm_eq_abs] using hμ g rfl⟩
  rw [heq, @nhds_induced _ _ (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace X))
    (freeUniformMeasureToUniformMeasure X) 0, map_zero,
    @nhds_induced _ _ (uebTopologicalSpace X) Subtype.val 0, Submodule.coe_zero,
    Filter.comap_comap] at hmem
  obtain ⟨⟨H, ε⟩, ⟨hH, hε⟩, hsub⟩ := ((hasBasis_nhds_ueb' X 0).comap _).mem_iff.1 hmem
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.1 hH.2
  let M : ℝ := max 1 M₀; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 M₀)
  refine ⟨2 * M / ε, fun x ↦ ?_⟩
  have hpt : freePointMass X x ∈ FreeUniformMeasure X := by
    let _ : TopologicalSpace (UDual X) := ueTopologicalSpace X
    exact subset_closure (Submodule.subset_span ⟨x, rfl⟩)
  let c : ℝ := ε / (2 * M); have hc_pos : 0 < c := by positivity
  let μ : FreeUniformMeasure X := c • ⟨freePointMass X x, hpt⟩
  have hμ_in : |μ.1 g| < 1 := hsub fun f hf ↦ by
    simp only [Function.comp_apply, freeUniformMeasureToUniformMeasure_apply, μ, SetLike.val_smul,
      LinearMap.smul_apply, freePointMass_apply,
      BoundedUniformContinuousFunction.toUniformlyContinuousFunction_apply, smul_eq_mul,
      zero_apply, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hc_pos]
    have hfx : |f x| ≤ M := (f.abs_apply_le_norm x).trans ((hM₀ f hf).trans (le_max_right 1 M₀))
    calc c * |f x| ≤ (ε / (2 * M)) * M := mul_le_mul_of_nonneg_left hfx hc_pos.le
      _ = ε / 2 := by field_simp [hM_pos.ne']
      _ < ε := half_lt_self hε
  simp only [μ, SetLike.val_smul, LinearMap.smul_apply, freePointMass_apply, smul_eq_mul, abs_mul,
    abs_of_pos hc_pos, c] at hμ_in
  rw [le_div_iff₀ hε]
  linarith [(div_lt_iff₀ (by positivity : 0 < 2 * M)).1 (by rwa [div_mul_eq_mul_div] at hμ_in)]

/-- The $\mathsf{UE}$ topology on $\mathfrak{M}_F(X)$ agrees with the $\mathsf{UEB}$ topology
inherited from $\mathfrak{M}_u(X)$ if and only if every $g \in \mathsf{U}(X)$ is bounded. -/
theorem ueTopologicalSpace_eq_induced_uebTopologicalSpace_iff :
    @instTopologicalSpaceSubtype _ _ (ueTopologicalSpace X) =
        TopologicalSpace.induced (freeUniformMeasureToUniformMeasure X)
          (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace X)) ↔
      ∀ g : UniformlyContinuousFunction X, ∃ C : ℝ, ∀ x : X, |g x| ≤ C :=
  ⟨forall_bounded_of_ueTopology_eq_induced_ueb X, fun hbdd ↦
    congr_arg (@UniformSpace.toTopologicalSpace (FreeUniformMeasure X))
      (ueUniformSpace_eq_comap_uebUniformSpace_of_forall_bounded X hbdd)⟩

/-- The $\mathsf{UE}$ topology on $\mathfrak{M}_F(X)$ agrees with the inherited $\mathsf{UEB}$
topology if and only if $U_b(X) \hookrightarrow \mathsf{U}(X)$ is bijective. -/
theorem ueTopologicalSpace_eq_induced_iff_toUniformlyContinuousFunction_bijective :
    @instTopologicalSpaceSubtype _ _ (ueTopologicalSpace X) =
        TopologicalSpace.induced (freeUniformMeasureToUniformMeasure X)
          (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace X)) ↔
      Function.Bijective
        (BoundedUniformContinuousFunction.toUniformlyContinuousFunction (X := X)) :=
  (ueTopologicalSpace_eq_induced_uebTopologicalSpace_iff X).trans
    (toUniformlyContinuousFunction_bijective_iff X).symm

/-- The $\mathsf{UE}$ uniformity on $\mathfrak{M}_F(X)$ agrees with the pullback $\mathsf{UEB}$
uniformity if and only if every $g \in \mathsf{U}(X)$ is bounded. -/
theorem ueUniformSpace_eq_comap_uebUniformSpace_iff :
    @instUniformSpaceSubtype _ _ (ueUniformSpace X) =
        UniformSpace.comap (freeUniformMeasureToUniformMeasure X)
          (@instUniformSpaceSubtype _ _ (uebUniformSpace X)) ↔
      ∀ g : UniformlyContinuousFunction X, ∃ C : ℝ, ∀ x : X, |g x| ≤ C :=
  ⟨fun h ↦ forall_bounded_of_ueTopology_eq_induced_ueb X
      (congr_arg (@UniformSpace.toTopologicalSpace (FreeUniformMeasure X)) h),
    ueUniformSpace_eq_comap_uebUniformSpace_of_forall_bounded X⟩

/-- When every uniformly continuous function on `X` is bounded ($\mathsf{U}(X) = U_b(X)$), the
canonical map $\mathfrak{M}_F(X) \to \mathfrak{M}_u(X)$ is bijective. -/
theorem freeUniformMeasureToUniformMeasure_bijective_of_forall_bounded
    (hbdd : ∀ g : UniformlyContinuousFunction X, ∃ C : ℝ, ∀ x : X, |g x| ≤ C) :
    Function.Bijective (freeUniformMeasureToUniformMeasure X) := by
  let _ : TopologicalSpace (UDual X) := ueTopologicalSpace X
  let _ : TopologicalSpace (UbDual X) := uebTopologicalSpace X
  refine ⟨freeUniformMeasureToUniformMeasure_injective X, fun μ ↦ ?_⟩
  let e := LinearEquiv.ofBijective
    (BoundedUniformContinuousFunction.toUniformlyContinuousFunction (X := X))
    (toUniformlyContinuousFunction_bijective_of_forall_bounded X hbdd)
  let m₀ : UDual X := μ.1.toLinearMap.comp e.symm.toLinearMap
  have hm₀_mem : m₀ ∈ freeUniformMeasureSet X := by
    change m₀ ∈ closure (freeMolecularSubmodule X : Set (UDual X))
    rw [mem_closure_iff_nhds_basis (hasBasis_nhds_ue X m₀)]
    rintro ⟨H, ε⟩ ⟨hH, hε⟩
    obtain ⟨ν, hν_mem, hν_close⟩ :=
      mem_closure_iff_nhds_basis (hasBasis_nhds_ueb' X μ.1) |>.1 μ.2
        ⟨{f | f.toUniformlyContinuousFunction ∈ H}, ε⟩
        ⟨isUEB_preimage_toUC_of_forall_bounded X hbdd hH, hε⟩
    change ν ∈ Submodule.span ℝ (Set.range (pointMass X)) at hν_mem
    obtain ⟨ν', hν'_mem, hν'_eq⟩ : ∃ ν' ∈ freeMolecularSubmodule X,
        ∀ f : BoundedUniformContinuousFunction X, ν' f.toUniformlyContinuousFunction = ν f := by
      refine Submodule.mem_span.1 hν_mem
        { carrier := {n : UbDual X | ∃ ν' ∈ freeMolecularSubmodule X,
            ∀ f : BoundedUniformContinuousFunction X, ν' f.toUniformlyContinuousFunction = n f}
          zero_mem' := ⟨0, zero_mem _, fun _ ↦ rfl⟩
          add_mem' := fun ⟨ν₁, h₁, e₁⟩ ⟨ν₂, h₂, e₂⟩ ↦
            ⟨ν₁ + ν₂, add_mem h₁ h₂, fun f ↦ by simp [e₁ f, e₂ f]⟩
          smul_mem' := fun c _ ⟨ν', hν', e⟩ ↦
            ⟨c • ν', Submodule.smul_mem _ c hν', fun f ↦ by simp [e f]⟩ } ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨freePointMass X x, Submodule.subset_span ⟨x, rfl⟩, fun f ↦ by simp⟩
    refine ⟨ν', hν'_mem, fun g hg ↦ ?_⟩
    obtain ⟨f, rfl⟩ := e.surjective g
    change dist (ν' f.toUniformlyContinuousFunction) (m₀ (e f)) < ε
    rw [hν'_eq f]; change dist (ν f) (μ.1 (e.symm (e f))) < ε
    rw [e.symm_apply_apply f]; exact hν_close f hg
  refine ⟨⟨m₀, hm₀_mem⟩, Subtype.ext (ContinuousLinearMap.ext fun f ↦ ?_)⟩
  simp only [freeUniformMeasureToUniformMeasure_apply]; change m₀ (e f) = μ.1 f; simp [m₀]
end Identification

/-- Pushforward of free uniform measures commutes with the canonical linear embedding into
uniform measures. -/
theorem freeUniformMeasureToUniformMeasure_comp_map {X Y : Type*} [UniformSpace X]
    [UniformSpace Y] {φ : X → Y} (hφ : UniformContinuous φ) (m : FreeUniformMeasure X) :
    freeUniformMeasureToUniformMeasure Y (freeUniformMeasureMap hφ m) =
      UniformMeasure.map hφ (freeUniformMeasureToUniformMeasure X m) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun f ↦ ?_)
  rw [freeUniformMeasureToUniformMeasure_apply, freeUniformMeasureMap_apply,
    UniformMeasure.map_apply, freeUniformMeasureToUniformMeasure_apply]; rfl

/-- If `UniformMeasure.map hφ : M_u(X) → M_u(Y)` is injective, then the corresponding map
`freeUniformMeasureMap hφ : M_F(X) → M_F(Y)` on free uniform measures is also injective. -/
theorem freeUniformMeasureMap_injective_of_uniformMeasureMap_injective {X Y : Type*}
    [UniformSpace X] [UniformSpace Y] {φ : X → Y} (hφ : UniformContinuous φ)
    (hinj : Function.Injective (UniformMeasure.map hφ)) :
    Function.Injective (freeUniformMeasureMap hφ) := fun m₁ m₂ hm ↦
  freeUniformMeasureToUniformMeasure_injective X <| hinj <| by
    rw [← freeUniformMeasureToUniformMeasure_comp_map hφ m₁,
      ← freeUniformMeasureToUniformMeasure_comp_map hφ m₂, hm]

/-- If the positive-cone map `M_F(X)^+ → M_F(Y)^+` is not a topological embedding in the
`UE` topologies, then the full linear map `M_F(X) → M_F(Y)` is not a topological embedding
either. -/
theorem not_isEmbedding_freeUniformMeasureMap_of_not_positive {X Y : Type*}
    [UniformSpace X] [UniformSpace Y] {φ : X → Y} (hφ : UniformContinuous φ)
    (hnot : ¬ @IsEmbedding _ _
      (@instTopologicalSpaceSubtype _ _
        (@instTopologicalSpaceSubtype _ _ (ueTopologicalSpace X)))
      (@instTopologicalSpaceSubtype _ _
        (@instTopologicalSpaceSubtype _ _ (ueTopologicalSpace Y)))
      (positiveFreeUniformMeasureMap hφ)) :
    ¬ @IsEmbedding _ _
      (@instTopologicalSpaceSubtype _ _ (ueTopologicalSpace X))
      (@instTopologicalSpaceSubtype _ _ (ueTopologicalSpace Y))
      (freeUniformMeasureMap hφ) := by
  let _ : TopologicalSpace (UDual X) := ueTopologicalSpace X
  let _ : TopologicalSpace (UDual Y) := ueTopologicalSpace Y
  exact fun hemb ↦ hnot ((hemb.comp IsEmbedding.subtypeVal).of_comp
    (continuous_positiveFreeUniformMeasureMap_ue hφ) continuous_subtype_val)

/-! ### Counterexample: failure of the embedding theorem for $\mathfrak{M}_F$ -/
section Counterexample
private lemma tendsto_positiveFreeUniformMeasure_iff {X : Type*} [UniformSpace X] {ι : Type*}
    {l : Filter ι} {m : ι → PositiveFreeUniformMeasure X} {z : PositiveFreeUniformMeasure X} :
    @Filter.Tendsto ι (PositiveFreeUniformMeasure X) m l
        (@nhds _ (@instTopologicalSpaceSubtype _ _
          (@instTopologicalSpaceSubtype _ _ (ueTopologicalSpace X))) z) ↔
      @Filter.Tendsto ι (UDual X) (fun i ↦ (m i).1.1) l
        (@nhds _ (ueTopologicalSpace X) z.1.1) := by
  let _ : TopologicalSpace (UDual X) :=
    ueTopologicalSpace X; rw [tendsto_subtype_rng, tendsto_subtype_rng]

/-- Pachl's counterexample (`\ref{sec:freeunif}`, lines 1259–1273): if `G` is a topological
group such that $\mathsf{U}(\mathsf{u_R} G)$ contains an unbounded function while every function
in $\mathsf{U}(\mathsf{u_\wedge} G)$ is bounded, then the canonical map
$\mathfrak{M}_F(\mathsf{u_R} G)^+ \to \mathfrak{M}_F(\mathsf{u_\wedge} G)^+$ is not a
topological embedding. -/
theorem not_isEmbedding_positiveFreeUniformMeasureMap_right_to_lower
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hunbdd : ∃ f : @UniformlyContinuousFunction G (rightUniformity G), ∀ C : ℝ, ∃ x : G, C < f x)
    (hbdd : ∀ g : @UniformlyContinuousFunction G (lowerUniformity G), ∃ C : ℝ, ∀ x : G, |g x| ≤ C) :
    ¬ @IsEmbedding (@PositiveFreeUniformMeasure G (rightUniformity G))
        (@PositiveFreeUniformMeasure G (lowerUniformity G))
        (@instTopologicalSpaceSubtype _ _
          (@instTopologicalSpaceSubtype _ _ (@ueTopologicalSpace G (rightUniformity G))))
        (@instTopologicalSpaceSubtype _ _
          (@instTopologicalSpaceSubtype _ _ (@ueTopologicalSpace G (lowerUniformity G))))
        (@positiveFreeUniformMeasureMap G G (rightUniformity G) (lowerUniformity G) id
          (Filter.tendsto_id'.2 (le_sup_right : rightUniformity G ≤ lowerUniformity G))) := by
  let _ : TopologicalSpace (@PositiveFreeUniformMeasure G (rightUniformity G)) :=
    @instTopologicalSpaceSubtype _ _
      (@instTopologicalSpaceSubtype _ _ (@ueTopologicalSpace G (rightUniformity G)))
  let _ : TopologicalSpace (@PositiveFreeUniformMeasure G (lowerUniformity G)) :=
    @instTopologicalSpaceSubtype _ _
      (@instTopologicalSpaceSubtype _ _ (@ueTopologicalSpace G (lowerUniformity G)))
  let ι := @positiveFreeUniformMeasureMap G G (rightUniformity G) (lowerUniformity G) id
    (Filter.tendsto_id'.2 (le_sup_right : rightUniformity G ≤ lowerUniformity G))
  intro hemb; obtain ⟨f, hf_unbdd⟩ := hunbdd
  choose x hx using fun j : ℕ ↦ hf_unbdd (j + 1 : ℝ)
  have hfx_pos : ∀ j : ℕ, 0 < f (x j) := fun j ↦ lt_trans (by positivity) (hx j)
  have hpt_mem : ∀ j : ℕ,
      @freePointMass G (rightUniformity G) (x j) ∈ @FreeUniformMeasure G (rightUniformity G) :=
    fun j ↦ by
      let _ := @ueTopologicalSpace G (rightUniformity G)
      exact subset_closure (Submodule.subset_span ⟨x j, rfl⟩)
  let m : ℕ → @PositiveFreeUniformMeasure G (rightUniformity G) := fun j ↦
    ⟨⟨(1 / f (x j)) • @freePointMass G (rightUniformity G) (x j),
      Submodule.smul_mem _ _ (hpt_mem j)⟩, fun g hg ↦ mul_nonneg (one_div_nonneg.2 (hfx_pos j).le)
        (@freePointMass_nonneg G (rightUniformity G) (x j) g hg)⟩
  let zR : @PositiveFreeUniformMeasure G (rightUniformity G) := ⟨⟨0, zero_mem _⟩, le_rfl⟩
  let zL : @PositiveFreeUniformMeasure G (lowerUniformity G) := ⟨⟨0, zero_mem _⟩, le_rfl⟩
  have hι_z : ι zR = zL := rfl
  have htend_L : Tendsto (fun j ↦ ι (m j)) atTop (𝓝 zL) := by
    rw [@tendsto_positiveFreeUniformMeasure_iff G (lowerUniformity G)]
    refine ((@hasBasis_nhds_ue G (lowerUniformity G) zL.1.1).tendsto_right_iff).2 ?_
    rintro ⟨H, ε⟩ ⟨hH, hε⟩
    obtain ⟨C, _, hC⟩ := @IsUE.isUniformlyBounded_of_forall_bounded G (lowerUniformity G) hbdd H hH
    obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
    refine Filter.eventually_atTop.2 ⟨N, fun j hj g hg ↦ ?_⟩
    have hfj : (N : ℝ) + 1 ≤ f (x j) := by linarith [show (N : ℝ) ≤ j from Nat.cast_le.2 hj, hx j]
    have hmul : C < ε * f (x j) := by linarith [(div_lt_iff₀ hε).1 (hN.trans_le (by linarith))]
    change dist ((1 / f (x j)) * g (x j)) 0 < ε
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.2 (hfx_pos j)),
      one_div_mul_eq_div, div_lt_iff₀ (hfx_pos j)]
    exact (hC g hg (x j)).trans_lt hmul
  have htend_R0 :=
    (@tendsto_positiveFreeUniformMeasure_iff G (rightUniformity G) _ _ m zR).1
      (hemb.isInducing.tendsto_nhds_iff.2 (by
        change Tendsto (fun j ↦ ι (m j)) atTop (𝓝 (ι zR)); rwa [hι_z]))
  obtain ⟨j, hj⟩ := Filter.eventually_atTop.1
    ((((@hasBasis_nhds_ue G (rightUniformity G) 0).tendsto_right_iff).1 htend_R0)
      ⟨{f}, 1 / 2⟩ ⟨@IsUE.singleton G (rightUniformity G) f, by norm_num⟩)
  have h1 := hj j le_rfl f rfl
  simp only [m, LinearMap.zero_apply, LinearMap.smul_apply, freePointMass_apply, smul_eq_mul] at h1
  rw [one_div_mul_cancel (hfx_pos j).ne', dist_zero_right, Real.norm_eq_abs, abs_one] at h1
  norm_num at h1

/-! #### Concrete instantiation on `Equiv.Perm ℕ` -/
private lemma permNat_apply_inv (σ : Equiv.Perm ℕ) (k : ℕ) : σ (σ⁻¹ k) = k :=
  Equiv.apply_symm_apply σ k
private lemma permNat_inv_apply (σ : Equiv.Perm ℕ) (k : ℕ) : σ⁻¹ (σ k) = k :=
  Equiv.symm_apply_apply σ k

/-- The topology of pointwise convergence on `Equiv.Perm ℕ`. -/
@[instance_reducible]
def instTopologicalSpacePermNat : TopologicalSpace (Equiv.Perm ℕ) :=
  TopologicalSpace.induced (fun σ : Equiv.Perm ℕ ↦ (σ : ℕ → ℕ)) inferInstance

/-- `Equiv.Perm ℕ` equipped with the topology of pointwise convergence is a topological group. -/
theorem instIsTopologicalGroupPermNat :
    @IsTopologicalGroup (Equiv.Perm ℕ) instTopologicalSpacePermNat _ := by
  let _ : TopologicalSpace (Equiv.Perm ℕ) := instTopologicalSpacePermNat
  have hind : IsInducing (fun σ : Equiv.Perm ℕ ↦ (σ : ℕ → ℕ)) := ⟨rfl⟩
  have hcoord : ∀ k : ℕ, Continuous (fun σ : Equiv.Perm ℕ ↦ σ k) := fun k ↦
    (continuous_apply k).comp continuous_induced_dom
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · rw [hind.continuous_iff, continuous_pi_iff]; intro k
    rw [continuous_iff_continuousAt]; rintro ⟨σ₀, τ₀⟩
    rw [ContinuousAt, nhds_prod_eq, tendsto_nhds]; intro s _ hmem
    have hU : {τ : Equiv.Perm ℕ | τ k = τ₀ k} ∈ 𝓝 τ₀ :=
      ((hcoord k).isOpen_preimage {τ₀ k} (isOpen_discrete _)).mem_nhds rfl
    have hV : {σ : Equiv.Perm ℕ | σ (τ₀ k) = σ₀ (τ₀ k)} ∈ 𝓝 σ₀ :=
      ((hcoord (τ₀ k)).isOpen_preimage {σ₀ (τ₀ k)} (isOpen_discrete _)).mem_nhds rfl
    refine Filter.mem_of_superset (Filter.prod_mem_prod hV hU) fun ⟨σ, τ⟩ ⟨hσ, hτ⟩ ↦ ?_
    change (σ * τ) k ∈ s; simp only [Equiv.Perm.coe_mul, Function.comp_apply] at hσ hτ ⊢
    rwa [hτ, hσ]
  · rw [hind.continuous_iff, continuous_pi_iff]; intro k
    rw [continuous_iff_continuousAt]; intro σ₀; rw [ContinuousAt, tendsto_nhds]; intro s _ hmem
    refine Filter.mem_of_superset
      (((hcoord (σ₀⁻¹ k)).isOpen_preimage {k} (isOpen_discrete _)).mem_nhds
        (permNat_apply_inv σ₀ k))
      fun σ hσ ↦ ?_
    change σ⁻¹ k ∈ s
    rwa [show σ⁻¹ k = σ₀⁻¹ k by conv_lhs => rw [← hσ]; exact permNat_inv_apply σ (σ₀⁻¹ k)]

/-- `Equiv.Perm ℕ` equipped with the topology of pointwise convergence is Hausdorff. -/
theorem t2SpacePermNat : @T2Space (Equiv.Perm ℕ) instTopologicalSpacePermNat := by
  let _ : TopologicalSpace (Equiv.Perm ℕ) := instTopologicalSpacePermNat
  exact IsEmbedding.t2Space ⟨⟨rfl⟩, DFunLike.coe_injective⟩

private def permFixPrefix (N : ℕ) : Set (Equiv.Perm ℕ) := {σ | ∀ i < N, σ i = i}
private lemma one_mem_permFixPrefix (N : ℕ) : (1 : Equiv.Perm ℕ) ∈ permFixPrefix N := fun _ _ ↦ rfl
private lemma mul_mem_permFixPrefix {N : ℕ} {σ τ : Equiv.Perm ℕ}
    (hσ : σ ∈ permFixPrefix N) (hτ : τ ∈ permFixPrefix N) : σ * τ ∈ permFixPrefix N :=
  fun i hi ↦ by simp [hτ i hi, hσ i hi]
private lemma inv_mem_permFixPrefix {N : ℕ} {σ : Equiv.Perm ℕ}
    (hσ : σ ∈ permFixPrefix N) : σ⁻¹ ∈ permFixPrefix N := fun i hi ↦ by
  have h := hσ i hi; conv_lhs => rw [← h]; exact permNat_inv_apply σ i
private lemma swap_mem_permFixPrefix {N a b : ℕ} (ha : N ≤ a) (hb : N ≤ b) :
    Equiv.swap a b ∈ permFixPrefix N := fun _ hi ↦
  Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

private lemma exists_permFixPrefix_subset_nhds_one
    {U : Set (Equiv.Perm ℕ)} (hU : U ∈ @nhds (Equiv.Perm ℕ) instTopologicalSpacePermNat 1) :
    ∃ N : ℕ, permFixPrefix N ⊆ U := by
  let _ : TopologicalSpace (Equiv.Perm ℕ) := instTopologicalSpacePermNat
  rw [nhds_induced, Filter.mem_comap] at hU; obtain ⟨V, hV, hVU⟩ := hU
  rw [nhds_pi, Filter.mem_pi] at hV; obtain ⟨I, hI, t, ht, htV⟩ := hV
  refine ⟨hI.toFinset.sup id + 1, fun σ hσ ↦ hVU (htV fun i hi ↦ ?_)⟩; change σ i ∈ t i
  rw [hσ i (Nat.lt_succ_of_le (Finset.le_sup (f := id) (hI.mem_toFinset.2 hi)))]
  exact mem_of_mem_nhds (ht i)

private lemma exists_perm_prefix_match (N : ℕ) {σ τ : Equiv.Perm ℕ}
    (hmatch : ∀ i < N, (σ i < N ↔ τ i < N) ∧ (σ i < N → τ i = σ i)) :
    ∃ a ∈ permFixPrefix N, ∃ b ∈ permFixPrefix N, τ = a * σ * b := by
  have hex_fin : ∀ T : Finset (Fin N), (∀ i ∈ T, N ≤ σ i.1) →
      ∃ a ∈ permFixPrefix N, ∀ i ∈ T, a (σ i.1) = τ i.1 := by
    intro T; induction T using Finset.induction_on with
    | empty =>
      exact fun _ ↦ ⟨1, one_mem_permFixPrefix N, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | @insert i₀ S' hi₀ ih =>
      intro hT
      obtain ⟨a₀, ha₀_fix, ha₀_eq⟩ := ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)
      have hσi₀_ge : N ≤ σ i₀.1 := hT i₀ (Finset.mem_insert_self i₀ S')
      have hτi₀_ge : N ≤ τ i₀.1 := by
        by_contra! hlt; exact absurd ((hmatch i₀.1 i₀.2).1.2 hlt) (not_lt.2 hσi₀_ge)
      have ha₀σ_ge : N ≤ a₀ (σ i₀.1) := by
        by_contra! hlt; have := a₀.injective (ha₀_fix (a₀ (σ i₀.1)) hlt).symm; omega
      refine ⟨Equiv.swap (a₀ (σ i₀.1)) (τ i₀.1) * a₀,
        mul_mem_permFixPrefix (swap_mem_permFixPrefix ha₀σ_ge hτi₀_ge) ha₀_fix, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hiS'
      · simp
      · have hne_i : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hiS')
        have hne_τ : τ i.1 ≠ τ i₀.1 := fun h ↦ hne_i (Fin.ext (τ.injective h))
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, ha₀_eq i hiS']
        exact Equiv.swap_apply_of_ne_of_ne
          (by rw [← ha₀_eq i hiS']; exact fun h ↦ hne_i (Fin.ext (σ.injective (a₀.injective h))))
          hne_τ
  obtain ⟨a, ha_fix, ha_eq⟩ :=
    hex_fin (Finset.univ.filter fun i : Fin N ↦ N ≤ σ i.1) fun _ hi ↦ (Finset.mem_filter.1 hi).2
  refine ⟨a, ha_fix, σ⁻¹ * a⁻¹ * τ, fun i hi ↦ ?_, by group⟩
  have haστ : a (σ i) = τ i := by
    by_cases hlt : σ i < N
    · rw [(hmatch i hi).2 hlt, ha_fix (σ i) hlt]
    · push Not at hlt; exact ha_eq ⟨i, hi⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, ← haστ]
  rw [permNat_inv_apply, permNat_inv_apply]

/-- Roelcke–Dierolf [9.14]: the lower (Roelcke) uniformity on `Equiv.Perm ℕ` equipped with the
topology of pointwise convergence is precompact (`TotallyBounded`). -/
theorem totallyBounded_lowerUniformity_permNat :
    @TotallyBounded (Equiv.Perm ℕ)
      (@lowerUniformity (Equiv.Perm ℕ) _ instTopologicalSpacePermNat instIsTopologicalGroupPermNat)
      Set.univ := by
  let _ : TopologicalSpace (Equiv.Perm ℕ) := instTopologicalSpacePermNat
  have _ : IsTopologicalGroup (Equiv.Perm ℕ) := instIsTopologicalGroupPermNat
  let uL : UniformSpace (Equiv.Perm ℕ) := lowerUniformity (Equiv.Perm ℕ)
  rw [@totallyBounded_iff_subset (Equiv.Perm ℕ) uL]; intro E hE
  obtain ⟨E₀, hE₀, hcomp⟩ := @comp_mem_uniformity_sets (Equiv.Perm ℕ) uL E hE
  let E' := E₀ ∩ Prod.swap ⁻¹' E₀
  have hE'_mem : E' ∈ 𝓤[uL] := Filter.inter_mem hE₀ (@symm_le_uniformity _ uL E₀ hE₀)
  obtain ⟨UL, hUL, hUL_sub⟩ := (uniformity_eq_comap_nhds_one_left (G := Equiv.Perm ℕ) ▸
    Filter.mem_comap).1 ((le_sup_left : leftUniformity (Equiv.Perm ℕ) ≤ uL) hE'_mem)
  obtain ⟨UR, hUR, hUR_sub⟩ := (uniformity_eq_comap_nhds_one' (G := Equiv.Perm ℕ) ▸
    Filter.mem_comap).1 ((le_sup_right : rightUniformity (Equiv.Perm ℕ) ≤ uL) hE'_mem)
  obtain ⟨N, hN_sub⟩ := exists_permFixPrefix_subset_nhds_one (Filter.inter_mem hUL hUR)
  let φ : Equiv.Perm ℕ → (Fin N → Option (Fin N)) := fun σ i ↦
    if h : σ i.1 < N then some ⟨σ i.1, h⟩ else none
  choose rep hrep using fun c : Set.range φ ↦ c.2
  refine ⟨Set.range rep, Set.subset_univ _, Set.finite_range rep, fun σ _ ↦ ?_⟩
  simp only [Set.mem_iUnion, Set.mem_range, exists_prop, exists_exists_eq_and]
  let c : Set.range φ := ⟨φ σ, ⟨σ, rfl⟩⟩; refine ⟨c, ?_⟩
  have hφ_eq : φ (rep c) = φ σ := hrep c
  obtain ⟨a, ha, b, hb, hτ_eq⟩ := exists_perm_prefix_match N (σ := rep c) (τ := σ) fun i hi ↦ by
    have h1 := congr_fun hφ_eq ⟨i, hi⟩
    by_cases hlt1 : (rep c) i < N <;> by_cases hlt2 : σ i < N
    · simp only [φ, dite_eq_left, hlt1, hlt2, Option.some.injEq, Fin.mk.injEq] at h1
      exact ⟨⟨fun _ ↦ hlt2, fun _ ↦ hlt1⟩, fun _ ↦ h1.symm⟩
    · simp [φ, hlt1, hlt2] at h1
    · simp [φ, hlt1, hlt2] at h1
    · exact ⟨⟨fun h ↦ absurd h hlt1, fun h ↦ absurd h hlt2⟩, fun h ↦ absurd h hlt1⟩
  refine hτ_eq ▸ hcomp ⟨a * rep c, (hUL_sub (hN_sub ?_).1).1, (hUR_sub (hN_sub ?_).2).1⟩
  · dsimp only; rw [show (a * rep c * b)⁻¹ * (a * rep c) = b⁻¹ by group]
    exact inv_mem_permFixPrefix hb
  · dsimp only; rw [show rep c * (a * rep c)⁻¹ = a⁻¹ by group]; exact inv_mem_permFixPrefix ha

/-- Every lower-uniformly continuous real-valued function on `Equiv.Perm ℕ` is bounded. -/
theorem forall_bounded_uniformlyContinuousFunction_lower_permNat
    (g : @UniformlyContinuousFunction (Equiv.Perm ℕ)
      (@lowerUniformity (Equiv.Perm ℕ) _ instTopologicalSpacePermNat
        instIsTopologicalGroupPermNat)) : ∃ C : ℝ, ∀ σ : Equiv.Perm ℕ, |g σ| ≤ C := by
  let uL : UniformSpace (Equiv.Perm ℕ) :=
    @lowerUniformity (Equiv.Perm ℕ) _ instTopologicalSpacePermNat instIsTopologicalGroupPermNat
  obtain ⟨t, _, ht_fin, ht⟩ := (@totallyBounded_iff_subset (Equiv.Perm ℕ) uL Set.univ).1
    totallyBounded_lowerUniformity_permNat _
    (g.uniformContinuous_toFun (Metric.dist_mem_uniformity zero_lt_one))
  refine ⟨(∑ τ ∈ ht_fin.toFinset, |g τ|) + 1, fun σ ↦ ?_⟩
  have hmem := ht (Set.mem_univ σ)
  simp only [Set.mem_iUnion, exists_prop, Set.mem_preimage, Set.mem_ofPred_eq,
    Real.dist_eq] at hmem
  obtain ⟨τ, hτt, hdist⟩ := hmem
  have hdist' : |g σ - g τ| < 1 := hdist
  linarith [abs_sub_abs_le_abs_sub (g σ) (g τ),
    Finset.single_le_sum (fun ρ _ ↦ abs_nonneg (g ρ)) (ht_fin.mem_toFinset.2 hτt), hdist']

/-- The function `σ ↦ ((σ⁻¹ 0 : ℕ) : ℝ)` is right-uniformly continuous and unbounded on
`Equiv.Perm ℕ`. -/
theorem exists_unbounded_uniformlyContinuousFunction_right_permNat :
    ∃ f : @UniformlyContinuousFunction (Equiv.Perm ℕ)
      (@rightUniformity (Equiv.Perm ℕ) _ instTopologicalSpacePermNat
        instIsTopologicalGroupPermNat), ∀ C : ℝ, ∃ σ : Equiv.Perm ℕ, C < f σ := by
  let _ : TopologicalSpace (Equiv.Perm ℕ) := instTopologicalSpacePermNat
  have _ : IsTopologicalGroup (Equiv.Perm ℕ) := instIsTopologicalGroupPermNat
  let uR : UniformSpace (Equiv.Perm ℕ) := rightUniformity (Equiv.Perm ℕ)
  have huc : @UniformContinuous (Equiv.Perm ℕ) ℝ uR inferInstance
      (fun σ : Equiv.Perm ℕ ↦ ((σ⁻¹ 0 : ℕ) : ℝ)) := by
    rw [UniformContinuous, (Metric.uniformity_basis_dist (α := ℝ)).tendsto_right_iff]; intro ε hε
    have hU : {ρ : Equiv.Perm ℕ | ρ 0 = 0} ∈ 𝓝 (1 : Equiv.Perm ℕ) :=
      (((continuous_apply 0).comp continuous_induced_dom).isOpen_preimage {0}
        (isOpen_discrete ({0} : Set ℕ))).mem_nhds rfl
    rw [Filter.eventually_iff, uniformity_eq_comap_nhds_one', Filter.mem_comap]
    refine ⟨{ρ : Equiv.Perm ℕ | ρ 0 = 0}, hU, fun p hp ↦ ?_⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Equiv.Perm.coe_mul, Function.comp_apply] at hp ⊢
    have hinv : p.2⁻¹ 0 = p.1⁻¹ 0 := by
      conv_lhs => rw [← (hp : p.2 (p.1⁻¹ 0) = 0)]
      exact permNat_inv_apply p.2 _
    simp [hinv, hε]
  refine ⟨⟨fun σ ↦ ((σ⁻¹ 0 : ℕ) : ℝ), huc⟩, fun C ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  exact ⟨Equiv.swap 0 n, by change C < (((Equiv.swap 0 n)⁻¹ 0 : ℕ) : ℝ); simpa using hn⟩

/-- Pachl's concrete counterexample (`\ref{sec:freeunif}`, lines 1262–1273): for `G = Equiv.Perm ℕ`
with the topology of pointwise convergence, the canonical mapping
$\mathfrak{M}_F(\mathsf{u_R} G)^+ \to \mathfrak{M}_F(\mathsf{u_\wedge} G)^+$ is not a
topological embedding. -/
theorem not_isEmbedding_positiveFreeUniformMeasureMap_perm_nat :
    ¬ @IsEmbedding
        (@PositiveFreeUniformMeasure (Equiv.Perm ℕ) (@rightUniformity (Equiv.Perm ℕ) _
          instTopologicalSpacePermNat instIsTopologicalGroupPermNat))
        (@PositiveFreeUniformMeasure (Equiv.Perm ℕ) (@lowerUniformity (Equiv.Perm ℕ) _
          instTopologicalSpacePermNat instIsTopologicalGroupPermNat))
        (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
          (@ueTopologicalSpace (Equiv.Perm ℕ) (@rightUniformity (Equiv.Perm ℕ) _
            instTopologicalSpacePermNat instIsTopologicalGroupPermNat))))
        (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
          (@ueTopologicalSpace (Equiv.Perm ℕ) (@lowerUniformity (Equiv.Perm ℕ) _
            instTopologicalSpacePermNat instIsTopologicalGroupPermNat))))
        (@positiveFreeUniformMeasureMap (Equiv.Perm ℕ) (Equiv.Perm ℕ)
          (@rightUniformity (Equiv.Perm ℕ) _ instTopologicalSpacePermNat
            instIsTopologicalGroupPermNat)
          (@lowerUniformity (Equiv.Perm ℕ) _ instTopologicalSpacePermNat
            instIsTopologicalGroupPermNat)
          id (Filter.tendsto_id'.2 (le_sup_right :
            @rightUniformity (Equiv.Perm ℕ) _ instTopologicalSpacePermNat
              instIsTopologicalGroupPermNat ≤
            @lowerUniformity (Equiv.Perm ℕ) _ instTopologicalSpacePermNat
              instIsTopologicalGroupPermNat))) :=
  @not_isEmbedding_positiveFreeUniformMeasureMap_right_to_lower
    (Equiv.Perm ℕ) _ instTopologicalSpacePermNat instIsTopologicalGroupPermNat
    exists_unbounded_uniformlyContinuousFunction_right_permNat
    forall_bounded_uniformlyContinuousFunction_lower_permNat

/-- Pachl's concrete counterexample (`\ref{sec:freeunif}`, lines 1262–1273) on the full space:
for `G = Equiv.Perm ℕ` with the topology of pointwise convergence, the canonical linear mapping
$\mathfrak{M}_F(\mathsf{u_R} G) \to \mathfrak{M}_F(\mathsf{u_\wedge} G)$ is not a topological
embedding. -/
theorem not_isEmbedding_freeUniformMeasureMap_perm_nat :
    ¬ @IsEmbedding
        (@FreeUniformMeasure (Equiv.Perm ℕ) (@rightUniformity (Equiv.Perm ℕ) _
          instTopologicalSpacePermNat instIsTopologicalGroupPermNat))
        (@FreeUniformMeasure (Equiv.Perm ℕ) (@lowerUniformity (Equiv.Perm ℕ) _
          instTopologicalSpacePermNat instIsTopologicalGroupPermNat))
        (@instTopologicalSpaceSubtype _ _
          (@ueTopologicalSpace (Equiv.Perm ℕ) (@rightUniformity (Equiv.Perm ℕ) _
            instTopologicalSpacePermNat instIsTopologicalGroupPermNat)))
        (@instTopologicalSpaceSubtype _ _
          (@ueTopologicalSpace (Equiv.Perm ℕ) (@lowerUniformity (Equiv.Perm ℕ) _
            instTopologicalSpacePermNat instIsTopologicalGroupPermNat)))
        (@freeUniformMeasureMap (Equiv.Perm ℕ) (Equiv.Perm ℕ)
          (@rightUniformity (Equiv.Perm ℕ) _ instTopologicalSpacePermNat
            instIsTopologicalGroupPermNat)
          (@lowerUniformity (Equiv.Perm ℕ) _ instTopologicalSpacePermNat
            instIsTopologicalGroupPermNat)
          id (Filter.tendsto_id'.2 (le_sup_right :
            @rightUniformity (Equiv.Perm ℕ) _ instTopologicalSpacePermNat
              instIsTopologicalGroupPermNat ≤
            @lowerUniformity (Equiv.Perm ℕ) _ instTopologicalSpacePermNat
              instIsTopologicalGroupPermNat))) :=
  @not_isEmbedding_freeUniformMeasureMap_of_not_positive
    (Equiv.Perm ℕ) (Equiv.Perm ℕ)
    (@rightUniformity (Equiv.Perm ℕ) _ instTopologicalSpacePermNat instIsTopologicalGroupPermNat)
    (@lowerUniformity (Equiv.Perm ℕ) _ instTopologicalSpacePermNat instIsTopologicalGroupPermNat)
    id _ not_isEmbedding_positiveFreeUniformMeasureMap_perm_nat
end Counterexample
end Papers.arxiv_2207_01956
