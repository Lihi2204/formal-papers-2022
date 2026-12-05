module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kenichi Bannai and Makiko Sasada, "Varadhan's Decomposition of Shift-Invariant Closed Uniform Forms
for Large Scale Interacting Systems on General Crystal Lattices", arXiv:2208.14917 (v1),
https://arxiv.org/abs/2208.14917v1. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Papers.arxiv_2208_14917.ConfigSpace

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Quot
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forms, Closed Forms, Uniform Forms, Conserved Kernel, and Local Pairings

Alternating 1-forms $C^1(S^X_*)$, exterior differential $\partial_{\mathcal{X}}$, path integrals,
exactness of closed forms, uniform forms $C^1_R(S^X)$, $C^1_{\mathrm{unif}}(S^X)$,
$Z^1_{\mathrm{unif}}(S^X)$, conserved kernel of $\partial_{\mathcal{X}}$ on infinite locales
(with a 2-vertex finite-locale counterexample), dependence lemma, and separated local pairings
(`arXiv:2208.14917v1`, §2.3).

## Formalization notes

On finite locales, `\label{thm: old}` (`conservedEquivKerUniformDiffZero`) fails: on
`twoVertexLocale` with `simpleExclusion`, the indicator of `{η | η 0 = 1 ∧ η 1 = 1}` lies in
`ker (uniformDiffZero simpleExclusion 0 twoVertexLocale)` outside the conserved-sum image
(`exists_finiteLocale_ker_uniformDiffZero_ne_conserved`). Thus `conservedEquivKerUniformDiffZero`
assumes `[Infinite X.V]`.
-/

@[expose] public section

universe u v uV uE
namespace Papers.arxiv_2208_14917
open PointedConfig SymMultigraph
variable {S : Type u} {I : Interaction S} {base : S} {X : SymMultigraph.{uV, uE}}

/-! ### Alternating 1-forms, edge components, and differential -/

private theorem pcm_inv_eq {η : PointedConfig S base X.V} {e : X.E}
    (h : I.pointedTransition base X η e = η) :
    (I.pointedConfigMultigraph base X).inv (η, e) = (η, e) := ite_eq_left h
private theorem pcm_inv_ne {η : PointedConfig S base X.V} {e : X.E}
    (h : I.pointedTransition base X η e ≠ η) :
    (I.pointedConfigMultigraph base X).inv (η, e) = (I.pointedTransition base X η e, X.inv e) :=
  ite_eq_right h
private lemma pointedTransition_eq_on {η₁ η₂ : PointedConfig S base X.V} {e : X.E}
    (ho : η₁ (X.o e) = η₂ (X.o e)) (ht : η₁ (X.t e) = η₂ (X.t e)) {x : X.V} (hx : η₁ x = η₂ x) :
    I.pointedTransition base X η₁ e x = I.pointedTransition base X η₂ e x := by
  simp only [I.coe_pointedTransition]; by_cases hl : X.o e = X.t e; · simp [hl, hx]
  by_cases hxo : x = X.o e; · subst hxo; simp [hl, ho, ht]
  by_cases hxt : x = X.t e; · subst hxt; simp [hl, ho, ht]
  simp [hxo, hxt, hx]

variable (I base X) in
/-- Alternating 1-form `ω ∈ C¹(S^X_*)` on `I.pointedConfigMultigraph base X`. -/
structure ConfigForm where
  /-- Underlying map on configuration edges `PointedConfig S base X.V × X.E`. -/
  toFun : PointedConfig S base X.V × X.E → ℝ
  /-- Alternating condition `ω(inv p) = -ω(p)`. -/
  map_inv' : ∀ p, toFun ((I.pointedConfigMultigraph base X).inv p) = -toFun p

namespace ConfigForm
/-- Coercion of a `ConfigForm` to `PointedConfig S base X.V × X.E → ℝ`. -/
instance instCoeFun : CoeFun (ConfigForm I base X) fun _ ↦ PointedConfig S base X.V × X.E → ℝ :=
  ⟨toFun⟩
/-- Pointwise extensionality for `ConfigForm`. -/
@[ext] theorem ext {ω₁ ω₂ : ConfigForm I base X} (h : ∀ p, ω₁ p = ω₂ p) : ω₁ = ω₂ := by
  cases ω₁; cases ω₂; congr; exact funext h
/-- Alternating identity `ω(inv p) = -ω(p)` for `ω : ConfigForm I base X`. -/
@[simp] theorem map_inv (ω : ConfigForm I base X) (p) :
    ω ((I.pointedConfigMultigraph base X).inv p) = -ω p := ω.map_inv' p
/-- Zero 1-form. -/
noncomputable instance instZero : Zero (ConfigForm I base X) := ⟨⟨fun _ ↦ 0, fun _ ↦ by simp⟩⟩
/-- Pointwise sum of 1-forms. -/
noncomputable instance instAdd : Add (ConfigForm I base X) :=
  ⟨fun ω₁ ω₂ ↦ ⟨fun p ↦ ω₁ p + ω₂ p, fun p ↦ by rw [ω₁.2, ω₂.2]; ring⟩⟩
/-- Pointwise negation of 1-forms. -/
noncomputable instance instNeg : Neg (ConfigForm I base X) :=
  ⟨fun ω ↦ ⟨fun p ↦ -ω p, fun p ↦ by rw [ω.2]⟩⟩
/-- Pointwise difference of 1-forms. -/
noncomputable instance instSub : Sub (ConfigForm I base X) :=
  ⟨fun ω₁ ω₂ ↦ ⟨fun p ↦ ω₁ p - ω₂ p, fun p ↦ by rw [ω₁.2, ω₂.2]; ring⟩⟩
/-- Pointwise `ℝ`-scalar multiple of a 1-form. -/
noncomputable instance instSMul : SMul ℝ (ConfigForm I base X) :=
  ⟨fun c ω ↦ ⟨fun p ↦ c * ω p, fun p ↦ by rw [ω.2, mul_neg]⟩⟩
@[simp] theorem zero_apply (p) : (0 : ConfigForm I base X) p = 0 := rfl
@[simp] theorem add_apply (ω₁ ω₂ : ConfigForm I base X) (p) : (ω₁ + ω₂) p = ω₁ p + ω₂ p := rfl
@[simp] theorem neg_apply (ω : ConfigForm I base X) (p) : (-ω) p = -ω p := rfl
@[simp] theorem sub_apply (ω₁ ω₂ : ConfigForm I base X) (p) : (ω₁ - ω₂) p = ω₁ p - ω₂ p := rfl
@[simp] theorem smul_apply (r : ℝ) (ω : ConfigForm I base X) (p) : (r • ω) p = r * ω p := rfl
/-- Additive commutative group structure on `ConfigForm I base X`. -/
noncomputable instance instAddCommGroup : AddCommGroup (ConfigForm I base X) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _; zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _; add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _; neg_add_cancel _ := ext fun _ ↦ by simp
  nsmul := nsmulRec; zsmul := zsmulRec
/-- `ℝ`-module structure on `ConfigForm I base X`. -/
noncomputable instance instModule : Module ℝ (ConfigForm I base X) where
  one_smul _ := ext fun _ ↦ one_mul _; mul_smul _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ ↦ mul_zero _; smul_add _ _ _ := ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_mul _ _ _; zero_smul _ := ext fun _ ↦ zero_mul _
/-- Edge component `ω_e : PointedConfig S base X.V → ℝ` (`η ↦ ω(η, e)`) of `ω`. -/
def edgeComp (ω : ConfigForm I base X) (e : X.E) (η : PointedConfig S base X.V) : ℝ := ω (η, e)
@[simp] theorem edgeComp_apply (ω : ConfigForm I base X) (e) (η) : ω.edgeComp e η = ω (η, e) := rfl
/-- The edge-component map `ω ↦ (ω_e)_{e ∈ X.E}` is injective. -/
theorem edgeComp_injective : Function.Injective (edgeComp (I := I) (base := base) (X := X)) :=
  fun _ _ h ↦ ext fun ⟨η, e⟩ ↦ congrFun (congrFun h e) η
end ConfigForm

/-- Edge-component characterization of `ConfigForm I base X`. -/
theorem isConfigForm_iff_edgeComp (F : X.E → PointedConfig S base X.V → ℝ) :
    (∃ ω : ConfigForm I base X, ω.edgeComp = F) ↔ ∀ (e : X.E) (η : PointedConfig S base X.V),
      (I.pointedTransition base X η e ≠ η →
        F e η = -F (X.inv e) (I.pointedTransition base X η e)) ∧
      (I.pointedTransition base X η e = η → F e η = 0) := by
  refine ⟨fun ⟨ω, hω⟩ e η ↦ ?_, fun hF ↦ ⟨⟨fun p ↦ F p.2 p.1, fun ⟨η, e⟩ ↦ ?_⟩, rfl⟩⟩
  · subst hω; refine ⟨fun hne ↦ ?_, fun heq ↦ ?_⟩ <;> have h := ω.map_inv (η, e)
    · rw [pcm_inv_ne hne] at h; simp; linarith
    · rw [pcm_inv_eq heq] at h; simp; linarith
  · by_cases h : I.pointedTransition base X η e = η
    · rw [pcm_inv_eq h]; simp [(hF e η).2 h]
    · rw [pcm_inv_ne h]; linarith [(hF e η).1 h]

variable (I base X) in
/-- Discrete gradient `∇_e f(η) = f(η^e) - f(η)` along edge `e : X.E`. -/
noncomputable def edgeDiff (e : X.E) (f : PointedConfig S base X.V → ℝ)
    (η : PointedConfig S base X.V) : ℝ := f (I.pointedTransition base X η e) - f η
@[simp] theorem edgeDiff_apply (e : X.E) (f) (η) :
    edgeDiff I base X e f η = f (I.pointedTransition base X η e) - f η := rfl

variable (I base X) in
/-- Exterior differential `∂_X : C(S^X_*) →ₗ[ℝ] C¹(S^X_*)` (`f ↦ ((η, e) ↦ f(η^e) - f(η))`). -/
noncomputable def formDiff : (PointedConfig S base X.V → ℝ) →ₗ[ℝ] ConfigForm I base X where
  toFun f := ⟨fun p ↦ f (I.pointedTransition base X p.1 p.2) - f p.1, fun ⟨η, e⟩ ↦ by
    by_cases h : I.pointedTransition base X η e = η
    · rw [pcm_inv_eq h, h]; ring
    · rw [pcm_inv_ne h]; dsimp; rw [I.pointedTransition_inv_of_ne base h]; ring⟩
  map_add' _ _ := ConfigForm.ext fun _ ↦ by simp; ring
  map_smul' _ _ := ConfigForm.ext fun _ ↦ by simp; ring
@[simp] theorem formDiff_apply (f) (p) :
    formDiff I base X f p = f (I.pointedTransition base X p.1 p.2) - f p.1 := rfl
@[simp] theorem formDiff_edgeComp (f) (e : X.E) :
    (formDiff I base X f).edgeComp e = edgeDiff I base X e f := rfl

/-! ### Path integrals, closed forms, and exactness -/

/-- Path integral `∫_γ ω = ∑_i ω(φ_i)` of `ω : ConfigForm I base X` along a configuration path. -/
def pathIntegral (ω : ConfigForm I base X) :
    ∀ {a b}, (I.pointedConfigMultigraph base X).Path a b → ℝ
  | _, _, .nil => 0 | _, _, .cons φ _ _ q => ω φ + pathIntegral ω q
@[simp] theorem pathIntegral_nil (ω : ConfigForm I base X) (η) :
    pathIntegral ω (.nil : (I.pointedConfigMultigraph base X).Path η η) = 0 := rfl
@[simp] theorem pathIntegral_cons (ω : ConfigForm I base X) {a b c} (φ)
    (ho : (I.pointedConfigMultigraph base X).o φ = a)
    (ht : (I.pointedConfigMultigraph base X).t φ = b)
    (q : (I.pointedConfigMultigraph base X).Path b c) :
    pathIntegral ω (.cons φ ho ht q) = ω φ + pathIntegral ω q := rfl
@[simp] theorem pathIntegral_zero : ∀ {a b} (p : (I.pointedConfigMultigraph base X).Path a b),
    pathIntegral (0 : ConfigForm I base X) p = 0
  | _, _, .nil => rfl
  | _, _, .cons φ _ _ q => by
      rw [pathIntegral_cons]
      rcases φ with ⟨η, e⟩
      rw [ConfigForm.zero_apply (η, e), pathIntegral_zero q, add_zero]
@[simp] theorem pathIntegral_add (ω₁ ω₂ : ConfigForm I base X) :
    ∀ {a b} (p : (I.pointedConfigMultigraph base X).Path a b),
      pathIntegral (ω₁ + ω₂) p = pathIntegral ω₁ p + pathIntegral ω₂ p
  | _, _, .nil => by simp only [pathIntegral_nil, add_zero]
  | _, _, .cons φ _ _ q => by
      rw [pathIntegral_cons, pathIntegral_cons, pathIntegral_cons]
      rcases φ with ⟨η, e⟩
      rw [ConfigForm.add_apply (p := (η, e)), pathIntegral_add ω₁ ω₂ q]; ring
@[simp] theorem pathIntegral_smul (r : ℝ) (ω : ConfigForm I base X) :
    ∀ {a b} (p : (I.pointedConfigMultigraph base X).Path a b),
      pathIntegral (r • ω) p = r * pathIntegral ω p
  | _, _, .nil => by simp only [pathIntegral_nil, mul_zero]
  | _, _, .cons φ _ _ q => by
      rw [pathIntegral_cons, pathIntegral_cons]
      rcases φ with ⟨η, e⟩
      rw [ConfigForm.smul_apply (p := (η, e)), pathIntegral_smul r ω q]; ring
@[simp] theorem pathIntegral_append (ω : ConfigForm I base X) :
    ∀ {a b c} (p : (I.pointedConfigMultigraph base X).Path a b)
      (q : (I.pointedConfigMultigraph base X).Path b c),
      pathIntegral ω (p.append q) = pathIntegral ω p + pathIntegral ω q
  | _, _, _, .nil, _ => by simp
  | _, _, _, .cons _ _ _ p, q => by simp [pathIntegral_append ω p q, add_assoc]
private theorem path_reverse_cons {G : SymMultigraph.{uV, uE}} {x y z : G.V} (e : G.E)
    (ho : G.o e = x) (ht : G.t e = y) (p : G.Path y z) : (Path.cons e ho ht p).reverse =
      p.reverse.append (.cons (G.inv e) (by simp [ht]) (by simp [ho]) .nil) := rfl
@[simp] theorem pathIntegral_reverse (ω : ConfigForm I base X) :
    ∀ {a b} (p : (I.pointedConfigMultigraph base X).Path a b),
      pathIntegral ω p.reverse = -pathIntegral ω p
  | _, _, .nil => by simp | _, _, .cons φ _ _ q => by
      rw [path_reverse_cons, pathIntegral_append, pathIntegral_reverse ω q]; simp [ω.map_inv φ]
@[simp] theorem pathIntegral_formDiff (f : PointedConfig S base X.V → ℝ) :
    ∀ {a b} (p : (I.pointedConfigMultigraph base X).Path a b),
      pathIntegral (formDiff I base X f) p = f b - f a
  | _, _, .nil => by simp | _, _, .cons φ ho ht q => by
      rw [pathIntegral_cons, pathIntegral_formDiff f q]; rcases φ with ⟨η, e⟩
      have ho' : η = _ := ho; have ht' : I.pointedTransition base X η e = _ := ht
      rw [formDiff_apply, ← ho', ← ht']; ring

/-- A 1-form `ω : ConfigForm I base X` is closed if `∫_p ω = 0` along every closed path `p`. -/
def IsClosedForm (ω : ConfigForm I base X) : Prop :=
  ∀ (η) (p : (I.pointedConfigMultigraph base X).Path η η), pathIntegral ω p = 0
/-- Definitional expansion of `IsClosedForm`. -/
theorem isClosedForm_def (ω : ConfigForm I base X) : IsClosedForm ω ↔
    ∀ (η) (p : (I.pointedConfigMultigraph base X).Path η η), pathIntegral ω p = 0 := Iff.rfl
variable (I base X) in
/-- `ℝ`-submodule `Z¹(S^X_*)` of closed 1-forms on `I.pointedConfigMultigraph base X`. -/
noncomputable def ClosedForm : Submodule ℝ (ConfigForm I base X) :=
  { carrier := {ω | IsClosedForm ω}, zero_mem' := fun _ _ ↦ by simp
    add_mem' := fun h₁ h₂ η p ↦ by simp [h₁ η p, h₂ η p]
    smul_mem' := fun _ _ h η p ↦ by simp [h η p] }
@[simp] theorem mem_closedForm {ω} : ω ∈ ClosedForm I base X ↔ IsClosedForm ω := Iff.rfl
/-- Every exact 1-form `formDiff I base X f` is closed. -/
theorem formDiff_mem_closedForm (f) : formDiff I base X f ∈ ClosedForm I base X :=
  fun _ _ ↦ by simp
/-- `ω ∈ C¹(S^X_*)` is closed if and only if it is exact (`∃ f, formDiff I base X f = ω`). -/
theorem isClosedForm_iff_exact {ω : ConfigForm I base X} :
    IsClosedForm ω ↔ ∃ f : PointedConfig S base X.V → ℝ, formDiff I base X f = ω := by
  refine ⟨fun hω ↦ ?_, fun ⟨f, hf⟩ ↦ hf ▸ formDiff_mem_closedForm f⟩
  let G := I.pointedConfigMultigraph base X
  let s : Setoid G.V := ⟨fun a b ↦ Nonempty (G.Path a b),
    ⟨fun _ ↦ ⟨.nil⟩, fun ⟨p⟩ ↦ ⟨p.reverse⟩, fun ⟨p⟩ ⟨q⟩ ↦ ⟨p.append q⟩⟩⟩
  have hp (η : G.V) : Nonempty (G.Path (@Quotient.out _ s (Quotient.mk s η)) η) :=
    Quotient.exact (Quotient.out_eq (Quotient.mk s η))
  have htr : ∀ {a b : G.V} (h : a = b) {c} (γ : G.Path b c),
      pathIntegral ω (h ▸ γ) = pathIntegral ω γ := by rintro _ _ rfl _ _; rfl
  refine ⟨fun η ↦ pathIntegral ω (hp η).some, ConfigForm.ext fun φ ↦ ?_⟩
  have hb := congrArg (@Quotient.out _ s) (Quotient.sound ⟨.cons φ rfl rfl .nil⟩)
  have hl := hω _ (((hp (G.o φ)).some.append (.cons φ rfl rfl .nil)).append
    (hb ▸ (hp (G.t φ)).some : G.Path _ (G.t φ)).reverse)
  rw [pathIntegral_append ω, pathIntegral_append ω, pathIntegral_reverse ω, htr hb] at hl
  have h1 : pathIntegral ω (Path.cons φ rfl rfl Path.nil) = ω φ := add_zero (ω φ)
  rw [h1] at hl; change pathIntegral ω (hp (G.t φ)).some - pathIntegral ω (hp (G.o φ)).some = ω φ
  linarith
/-- The range of `formDiff I base X` equals `ClosedForm I base X`. -/
theorem range_formDiff_eq_closedForm :
    LinearMap.range (formDiff I base X) = ClosedForm I base X :=
  Submodule.ext fun _ ↦ isClosedForm_iff_exact.symm
variable (I base X) in
/-- Linear isomorphism `C(S^X_*) ⧸ ker ∂_X ≃ₗ[ℝ] Z¹(S^X_*)` induced by `formDiff`. -/
noncomputable def quotKerFormDiffEquivClosedForm :
    ((PointedConfig S base X.V → ℝ) ⧸ LinearMap.ker (formDiff I base X)) ≃ₗ[ℝ]
      ClosedForm I base X :=
  (formDiff I base X).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ range_formDiff_eq_closedForm)

/-! ### Uniform 1-forms and differential on uniform functions -/

private lemma sum_powerset_clusterCoeff_of_support_subset {V : Type v}
    (f : PointedConfig S base V → ℝ) (τ : PointedConfig S base V) {U : Finset V}
    (hU : τ.support ⊆ U) : ∑ Λ ∈ U.powerset, clusterCoeff base f Λ (τ.projFinset Λ) = f τ := by
  rw [← clusterCoeff_sum_eq base f τ]
  refine (Finset.sum_subset (Finset.powerset_mono.mpr hU) fun Λ _ hΛ ↦ ?_).symm
  obtain ⟨x, hxΛ, hx⟩ := Finset.not_subset.mp (Finset.mem_powerset.not.mp hΛ)
  exact clusterCoeff_isNormalizedCylinder base f Λ _
    ⟨⟨x, hxΛ⟩, not_ne_iff.mp (mt mem_support.mpr hx)⟩

/-- `ω : ConfigForm I base X` is `R`-uniform if each `ω_e` depends only on `X.ball (X.o e) R`. -/
def IsRUniformForm (R : ℕ) (ω : ConfigForm I base X) : Prop :=
  ∀ e : X.E, IsDependsOnlyOn (X.ball (X.o e) R) (ω.edgeComp e)
/-- Definitional expansion of `IsRUniformForm`. -/
theorem isRUniformForm_def (R : ℕ) (ω : ConfigForm I base X) :
    IsRUniformForm R ω ↔ ∀ e : X.E, IsDependsOnlyOn (X.ball (X.o e) R) (ω.edgeComp e) := Iff.rfl
/-- Monotonicity of `IsRUniformForm` in the radius `R`. -/
theorem IsRUniformForm.mono {R₁ R₂ : ℕ} {ω : ConfigForm I base X} (h : R₁ ≤ R₂)
    (hω : IsRUniformForm R₁ ω) : IsRUniformForm R₂ ω :=
  fun e η₁ η₂ hη ↦ hω e η₁ η₂ fun x hx ↦ hη x (X.ball_subset_ball h hx)
variable (I base X) in
/-- `ℝ`-submodule `C¹_R(S^X)` of `R`-uniform 1-forms. -/
noncomputable def RUniformForm (R : ℕ) : Submodule ℝ (ConfigForm I base X) :=
  { carrier := {ω | IsRUniformForm R ω}, zero_mem' := fun _ _ _ _ ↦ rfl
    add_mem' := fun h₁ h₂ e η₁ η₂ h ↦ congrArg₂ (· + ·) (h₁ e η₁ η₂ h) (h₂ e η₁ η₂ h)
    smul_mem' := fun r _ hω e η₁ η₂ h ↦ congrArg (r * ·) (hω e η₁ η₂ h) }
@[simp] theorem mem_rUniformForm {R ω} :
    ω ∈ RUniformForm I base X R ↔ IsRUniformForm R ω := Iff.rfl
/-- `ω : ConfigForm I base X` is uniform (`C¹_unif(S^X)`) if `IsRUniformForm R ω` for some `R`. -/
def IsUniformForm (ω : ConfigForm I base X) : Prop := ∃ R : ℕ, IsRUniformForm R ω
/-- Definitional expansion of `IsUniformForm`. -/
theorem isUniformForm_def (ω : ConfigForm I base X) :
    IsUniformForm ω ↔ ∃ R : ℕ, IsRUniformForm R ω := Iff.rfl
variable (I base X) in
/-- `ℝ`-submodule `C¹_unif(S^X)` of uniform 1-forms. -/
noncomputable def UniformForm : Submodule ℝ (ConfigForm I base X) :=
  { carrier := {ω | IsUniformForm ω}, zero_mem' := ⟨0, fun _ _ _ _ ↦ rfl⟩
    add_mem' := fun ⟨R₁, h₁⟩ ⟨R₂, h₂⟩ ↦ ⟨max R₁ R₂, fun e η₁ η₂ h ↦ congrArg₂ (· + ·)
      (h₁.mono (le_max_left R₁ R₂) e η₁ η₂ h) (h₂.mono (le_max_right R₁ R₂) e η₁ η₂ h)⟩
    smul_mem' := fun r _ ⟨R, hω⟩ ↦ ⟨R, fun e η₁ η₂ h ↦ congrArg (r * ·) (hω e η₁ η₂ h)⟩ }
@[simp] theorem mem_uniformForm {ω} : ω ∈ UniformForm I base X ↔ IsUniformForm ω := Iff.rfl
variable (I base X) in
/-- `ℝ`-submodule `Z¹_unif(S^X) = C¹_unif(S^X) ∩ Z¹(S^X_*)` of closed uniform 1-forms. -/
noncomputable def ClosedUniformForm : Submodule ℝ (ConfigForm I base X) :=
  UniformForm I base X ⊓ ClosedForm I base X
@[simp] theorem mem_closedUniformForm {ω : ConfigForm I base X} :
    ω ∈ ClosedUniformForm I base X ↔ ω ∈ UniformForm I base X ∧ ω ∈ ClosedForm I base X := Iff.rfl

/-- If `f` is `R`-uniform, then `formDiff I base X f` is `(R + 1)`-uniform. -/
theorem isRUniformForm_formDiff_of_isRUniformFn {R : ℕ} {f : PointedConfig S base X.V → ℝ}
    (hf : IsRUniformFn base X R f) : IsRUniformForm (R + 1) (formDiff I base X f) := by
  classical
  intro e η₁ η₂ hball; simp only [formDiff_edgeComp, edgeDiff_apply]
  set η₁' := I.pointedTransition base X η₁ e; set η₂' := I.pointedTransition base X η₂ e
  set U := η₁.support ∪ η₁'.support ∪ η₂.support ∪ η₂'.support
  have hs (τ : PointedConfig S base X.V) (hτ : τ.support ⊆ U) :=
    (sum_powerset_clusterCoeff_of_support_subset f τ hτ).symm
  rw [hs η₁' (by intro x hx; simp [U, hx]), hs η₁ (by intro x hx; simp [U, hx]),
    hs η₂' (by intro x hx; simp [U, hx]), hs η₂ (by intro x hx; simp [U, hx]),
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun Λ _ ↦ ?_
  by_cases hdiam : X.diam (↑Λ : Set X.V) ≤ R
  · by_cases hmeet : X.o e ∈ Λ ∨ X.t e ∈ Λ
    · have hdl {z y} (hz : z ∈ Λ) (hy : y ∈ Λ) : X.edist z y ≤ R := le_trans
        (by rw [diam_def]; exact le_iSup₂_of_le z hz (le_iSup₂_of_le y hy le_rfl)) hdiam
      have hΛb (y) (hy : y ∈ Λ) : y ∈ X.ball (X.o e) (R + 1) := hmeet.elim
        (fun hz ↦ mem_ball.mpr (le_trans (hdl hz hy) (by exact_mod_cast R.le_succ)))
        fun hz ↦ mem_ball.mpr <| le_trans (X.edist_triangle _ (X.t e) _) <|
          le_trans (add_le_add (X.edist_o_t_le_one e) (hdl hz hy)) (by push_cast; rw [add_comm])
      have ho := hball _ (X.mem_ball_self _ _)
      have ht := hball _ (mem_ball.mpr (le_trans (X.edist_o_t_le_one e)
        (by exact_mod_cast Nat.le_add_left 1 R)))
      rw [show η₁.projFinset Λ = η₂.projFinset Λ from funext fun ⟨y, hy⟩ ↦ hball y (hΛb y hy),
        show η₁'.projFinset Λ = η₂'.projFinset Λ from
          funext fun ⟨y, hy⟩ ↦ pointedTransition_eq_on ho ht (hball y (hΛb y hy))]
    · push Not at hmeet
      have hp (τ : PointedConfig S base X.V) : (I.pointedTransition base X τ e).projFinset Λ =
          τ.projFinset Λ := funext fun ⟨y, hy⟩ ↦
        I.transition_apply_of_ne τ (fun h ↦ hmeet.1 (h ▸ hy)) (fun h ↦ hmeet.2 (h ▸ hy))
      rw [hp η₁, hp η₂, sub_self, sub_self]
  · rw [hf Λ hdiam]; simp
/-- The differential of any uniform function belongs to `ClosedUniformForm I base X`. -/
theorem formDiff_mem_closedUniformForm {f : PointedConfig S base X.V → ℝ}
    (hf : f ∈ UniformFn base X) : formDiff I base X f ∈ ClosedUniformForm I base X :=
  let ⟨R, hR⟩ := hf
  ⟨mem_uniformForm.mpr ⟨R + 1, isRUniformForm_formDiff_of_isRUniformFn hR⟩,
    formDiff_mem_closedForm f⟩
variable (I base X) in
/-- Restricted exterior differential `∂_X : C_unif(S^X) →ₗ[ℝ] Z¹_unif(S^X)`. -/
noncomputable def uniformDiff : UniformFn base X →ₗ[ℝ] ClosedUniformForm I base X :=
  { toFun f := ⟨formDiff I base X f.1, formDiff_mem_closedUniformForm f.2⟩
    map_add' _ _ := Subtype.ext (map_add (formDiff I base X) _ _)
    map_smul' r _ := Subtype.ext (map_smul (formDiff I base X) r _) }
@[simp] theorem coe_uniformDiff (f : UniformFn base X) :
    (uniformDiff I base X f : ConfigForm I base X) = formDiff I base X f.1 := rfl
variable (I base X) in
/-- Restricted exterior differential `∂_X : C⁰_unif(S^X) →ₗ[ℝ] Z¹_unif(S^X)`. -/
noncomputable def uniformDiffZero : UniformFnZero base X →ₗ[ℝ] ClosedUniformForm I base X :=
  { toFun f := ⟨formDiff I base X f.1, formDiff_mem_closedUniformForm f.2.1⟩
    map_add' _ _ := Subtype.ext (map_add (formDiff I base X) _ _)
    map_smul' r _ := Subtype.ext (map_smul (formDiff I base X) r _) }
@[simp] theorem coe_uniformDiffZero (f : UniformFnZero base X) :
    (uniformDiffZero I base X f : ConfigForm I base X) = formDiff I base X f.1 := rfl

/-! ### Finite connected enclosures, irreducibly quantified paths, and kernel of `∂_X` -/

private noncomputable def glueConfig {V : Type v} (A : Set V)
    (η₁ η₂ : PointedConfig S base V) : PointedConfig S base V :=
  ⟨by classical exact fun x ↦ if x ∈ A then η₁ x else η₂ x, by
    classical exact (η₁.finite_support.union η₂.finite_support).subset fun x hx ↦
      if h : x ∈ A then Or.inl (by simpa [h] using hx) else Or.inr (by simpa [h] using hx)⟩
private noncomputable def patchConfig {V : Type v} {Y₀ : Set V} (hfin : Y₀.Finite)
    (η_out : PointedConfig S base V) (σ : ↥Y₀ → S) : PointedConfig S base V :=
  ⟨by classical exact fun x ↦ if hx : x ∈ Y₀ then σ ⟨x, hx⟩ else η_out x, by
    classical exact (hfin.union η_out.finite_support).subset fun x hx ↦
      if hxY : x ∈ Y₀ then Or.inl hxY else Or.inr (by simpa [dite_eq_right hxY] using hx)⟩

private lemma exists_enclosure_of_path {G : SymMultigraph.{uV, uE}} {Y : Set G.V} :
    ∀ {a b : G.V}, a ∈ Y → (p : G.Path a b) → (∀ e ∈ p.edges, G.o e ∈ Y ∧ G.t e ∈ Y) →
      ∃ S : Set G.V, S.Finite ∧ a ∈ S ∧ b ∈ S ∧ S ⊆ Y ∧
        ∀ z ∈ S, ∃ q : G.Path a z, ∀ e ∈ q.edges, G.o e ∈ S ∧ G.t e ∈ S
  | a, _, ha, .nil, _ => ⟨{a}, Set.finite_singleton a, rfl, rfl, Set.singleton_subset_iff.mpr ha,
      fun _ hz ↦ (Set.mem_singleton_iff.mp hz) ▸ ⟨.nil, fun _ h ↦ by cases h⟩⟩
  | a, _, ha, .cons e₀ ho ht r, hp => by
      obtain ⟨S', hfin, ha', hb', hsub, hpath⟩ := exists_enclosure_of_path
        (ht ▸ (hp e₀ (by simp)).2) r fun e he ↦ hp e (List.mem_cons_of_mem _ he)
      refine ⟨insert a S', hfin.insert a, Set.mem_insert a S', Set.mem_insert_of_mem a hb',
        Set.insert_subset ha hsub, fun z hz ↦ (Set.mem_insert_iff.mp hz).elim
          (fun h ↦ h ▸ ⟨.nil, fun _ he ↦ by cases he⟩) fun hz' ↦
            let ⟨q, hq⟩ := hpath z hz'; ⟨.cons e₀ ho ht q, fun e he ↦ (List.mem_cons.mp he).elim
              (fun h ↦ ⟨by rw [h, ho]; exact Set.mem_insert a S',
                by rw [h, ht]; exact Set.mem_insert_of_mem a ha'⟩)
              fun he' ↦ (hq e he').imp (Set.mem_insert_of_mem a) (Set.mem_insert_of_mem a)⟩⟩

private lemma exists_finite_connected_superset {Y K : Set X.V} (hconn : X.IsConnectedSubset Y)
    (hKY : K ⊆ Y) (hKfin : K.Finite) (hYne : Y.Nonempty) :
    ∃ Y₀ : Set X.V, Y₀ ⊆ Y ∧ K ⊆ Y₀ ∧ Y₀.Nonempty ∧ Y₀.Finite ∧ X.IsConnectedSubset Y₀ := by
  obtain ⟨y₀, hy₀⟩ := hYne
  choose p hpY using fun x : ↥K ↦ (isConnectedSubset_def X Y).mp hconn y₀ hy₀ x.1 (hKY x.2)
  choose S hSfin _ hxS hSY hSp using fun x : ↥K ↦ exists_enclosure_of_path hy₀ (p x) (hpY x)
  let Y₀ : Set X.V := {y₀} ∪ ⋃ x : ↥K, S x; have _ : Finite ↥K := hKfin.to_subtype
  have toBase : ∀ z ∈ Y₀, ∃ q : X.Path y₀ z, ∀ e ∈ q.edges, X.o e ∈ Y₀ ∧ X.t e ∈ Y₀ := by
    rintro z (rfl | ⟨_, ⟨x, rfl⟩, hz⟩); · exact ⟨.nil, fun _ h ↦ by cases h⟩
    exact (hSp x z hz).imp fun _ hq e he ↦ (hq e he).imp
      (fun h ↦ Or.inr (Set.mem_iUnion.mpr ⟨x, h⟩)) (fun h ↦ Or.inr (Set.mem_iUnion.mpr ⟨x, h⟩))
  refine ⟨Y₀, Set.union_subset (Set.singleton_subset_iff.mpr hy₀) (Set.iUnion_subset hSY),
    fun x hx ↦ Or.inr (Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxS ⟨x, hx⟩⟩), ⟨y₀, Or.inl rfl⟩,
    (Set.finite_singleton y₀).union (Set.finite_iUnion hSfin),
    (isConnectedSubset_def X Y₀).mpr fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  obtain ⟨q₁, hq₁⟩ := toBase z₁ hz₁; obtain ⟨q₂, hq₂⟩ := toBase z₂ hz₂
  refine ⟨q₁.reverse.append q₂, fun e he ↦ ?_⟩
  rcases List.mem_append.mp (Path.edges_append q₁.reverse q₂ ▸ he) with he₁ | he₂
  · obtain ⟨ho, ht⟩ := hq₁ (X.inv e) ((Path.mem_edges_reverse q₁).mp he₁)
    exact ⟨by simpa using ht, by simpa using ho⟩
  · exact hq₂ e he₂

private noncomputable def liftSubgraphConfigPath {Y₀ : Set X.V} (hfin : Y₀.Finite)
    (η_out : PointedConfig S base X.V) : ∀ {σ₁ σ₂ : (X.inducedSubgraph Y₀).V → S},
      (I.configMultigraph (X.inducedSubgraph Y₀)).Path σ₁ σ₂ →
      {p : (I.pointedConfigMultigraph base X).Path
          (patchConfig hfin η_out σ₁) (patchConfig hfin η_out σ₂) //
        ∀ φ ∈ p.edges, X.o φ.2 ∈ Y₀ ∧ X.t φ.2 ∈ Y₀}
  | _, _, .nil => ⟨.nil, fun _ h ↦ by cases h⟩
  | _, _, .cons (σ, ⟨e, he⟩) ho ht q =>
      let G₀ := X.inducedSubgraph Y₀; let ⟨p', hp'⟩ := liftSubgraphConfigPath hfin η_out q
      have hstep : I.pointedTransition base X (patchConfig hfin η_out σ) e =
          patchConfig hfin η_out (I.transition G₀ σ ⟨e, he⟩) := by
        ext x; simp only [I.coe_pointedTransition, patchConfig]
        have he_iff : G₀.o ⟨e, he⟩ = G₀.t ⟨e, he⟩ ↔ X.o e = X.t e := Subtype.ext_iff
        by_cases hl : X.o e = X.t e
        · rw [I.transition_of_loop _ hl, I.transition_of_loop _ (he_iff.mpr hl)]
        · have hl' := mt he_iff.mp hl; by_cases hxo : x = X.o e
          · subst hxo; rw [I.transition_apply_o _ hl, dite_eq_left he.1, dite_eq_left he.1,
              dite_eq_left he.2]; exact (I.transition_apply_o σ hl').symm
          · by_cases hxt : x = X.t e
            · subst hxt; rw [I.transition_apply_t _ hl, dite_eq_left he.2, dite_eq_left he.1,
                dite_eq_left he.2]; exact (I.transition_apply_t σ hl').symm
            · rw [I.transition_apply_of_ne _ hxo hxt]; by_cases hxY : x ∈ Y₀
              · rw [dite_eq_left hxY, dite_eq_left hxY]; exact (I.transition_apply_of_ne (X := G₀)
                  (e := ⟨e, he⟩) σ (mt (congrArg Subtype.val) hxo)
                  (mt (congrArg Subtype.val) hxt)).symm
              · rw [dite_eq_right hxY, dite_eq_right hxY]
      ⟨.cons (patchConfig hfin η_out σ, e) (congrArg (patchConfig hfin η_out) ho)
        (hstep.trans (congrArg (patchConfig hfin η_out) ht)) p',
        fun φ hφ ↦ (List.mem_cons.mp hφ).elim (· ▸ he) (hp' φ)⟩

private lemma exists_pointedPath_on_connected (hlf : X.IsLocallyFinite)
    (hIQ : I.IsIrreduciblyQuantified base) {Y : Set X.V} (hY : X.IsConnectedSubset Y)
    {η₁ η₂ : PointedConfig S base X.V} (hout : ∀ x ∉ Y, η₁ x = η₂ x)
    (heval : conservedEvalOn I Y η₁ = conservedEvalOn I Y η₂) :
    ∃ p : (I.pointedConfigMultigraph base X).Path η₁ η₂,
      ∀ φ ∈ p.edges, X.o φ.2 ∈ Y ∧ X.t φ.2 ∈ Y := by
  classical
  have hb {x : X.V} (hx : x ∉ η₁.support ∪ η₂.support) : η₁ x = η₂ x := by
    rw [Finset.mem_union, not_or, mem_support, mem_support, not_ne_iff, not_ne_iff] at hx
    rw [hx.1, hx.2]
  rcases ((↑(η₁.support ∪ η₂.support) : Set X.V) ∩ Y).eq_empty_or_nonempty with hK0 | hKne
  · exact (PointedConfig.ext fun x ↦ if hxY : x ∈ Y
      then hb fun hm ↦ Set.eq_empty_iff_forall_notMem.mp hK0 x ⟨hm, hxY⟩ else hout x hxY) ▸
      ⟨.nil, fun _ h ↦ by cases h⟩
  · obtain ⟨Y₀, hY₀Y, hKY₀, hY₀ne, hY₀fin, hY₀conn⟩ := exists_finite_connected_superset hY
      Set.inter_subset_right ((η₁.support ∪ η₂.support).finite_toSet.inter_of_left Y)
      (hKne.mono Set.inter_subset_right)
    have hout₀ (x : X.V) (hx₀ : x ∉ Y₀) : η₁ x = η₂ x :=
      if hxY : x ∈ Y then hb fun hm ↦ hx₀ (hKY₀ ⟨hm, hxY⟩) else hout x hxY
    have hev₀ (τ : PointedConfig S base X.V) (hτ : ∀ x ∈ τ.support, x ∈ Y → x ∈ Y₀) :
        conservedEvalOn I Y₀ τ = conservedEvalOn I Y τ := LinearMap.ext fun ξ ↦ by
      simp only [conservedEvalOn_apply, conservedSumOn_eq_sum]
      refine congrArg (Finset.sum · _) (Finset.ext fun x ↦ ?_); simp only [Finset.mem_filter]
      exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, hY₀Y h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, hτ x h₁ h₂⟩⟩
    have heval₀ : conservedEvalOn I Y₀ η₁ = conservedEvalOn I Y₀ η₂ := by
      rw [hev₀ η₁ fun x hx hy ↦ hKY₀ ⟨Finset.mem_coe.mpr (Finset.mem_union_left _ hx), hy⟩,
        hev₀ η₂ fun x hx hy ↦ hKY₀ ⟨Finset.mem_coe.mpr (Finset.mem_union_right _ hx), hy⟩, heval]
    let Λ := X.inducedSubgraph Y₀; have hfinY₀ : Finite ↥Y₀ := hY₀fin.to_subtype
    have hΛlf : Λ.IsLocallyFinite := (isLocallyFinite_def Λ).mpr fun u ↦
      (((isLocallyFinite_def X).mp hlf u.1).preimage Subtype.val_injective.injOn).subset fun e he ↦
        Set.mem_preimage.mpr (mem_outEdges.mpr (congrArg Subtype.val (mem_outEdges.mp he)))
    let _ : Fintype ↥Y₀ := @Fintype.ofFinite ↥Y₀ hfinY₀; let F := hY₀fin.toFinset
    let eF : ↥Y₀ ≃ ↥F := Equiv.subtypeEquivRight fun _ ↦ hY₀fin.mem_toFinset.symm
    have h₁ := conservedEvalOn_coe_finset I F η₁; have h₂ := conservedEvalOn_coe_finset I F η₂
    rw [hY₀fin.coe_toFinset] at h₁ h₂
    obtain ⟨q⟩ := hIQ.exists_path Λ
      ((isLocale_def Λ).mpr ⟨(isConnected_inducedSubgraph_iff hY₀ne).mpr hY₀conn, hΛlf⟩)
      ((isFinite_iff_finite_V_of_isLocallyFinite hΛlf).mpr hfinY₀) (fun u ↦ η₁ u.1) (fun u ↦ η₂ u.1)
      ((conservedEvalFin_comp_equiv I base eF (η₁.projFinset F)).trans <| (h₁.symm.trans
        (heval₀.trans h₂)).trans (conservedEvalFin_comp_equiv I base eF (η₂.projFinset F)).symm)
    obtain ⟨p, hp⟩ := liftSubgraphConfigPath hY₀fin η₁ q
    have hex : ∃ q' : (I.pointedConfigMultigraph base X).Path
        (patchConfig hY₀fin η₁ fun u : Λ.V ↦ η₁ u.1) (patchConfig hY₀fin η₁ fun u : Λ.V ↦ η₂ u.1),
        ∀ φ ∈ q'.edges, X.o φ.2 ∈ Y ∧ X.t φ.2 ∈ Y :=
      ⟨p, fun φ hφ ↦ (hp φ hφ).imp (hY₀Y ·) (hY₀Y ·)⟩
    rwa [show (patchConfig hY₀fin η₁ fun u : Λ.V ↦ η₁ u.1) = η₁ by
        ext; simp only [patchConfig]; split_ifs <;> rfl,
      show (patchConfig hY₀fin η₁ fun u : Λ.V ↦ η₂ u.1) = η₂ by
        ext x; simp only [patchConfig]; split_ifs with h; exacts [rfl, hout₀ x h]] at hex

/-- Every conserved sum `conservedSum base X.V ξ` lies in the kernel of `formDiff I base X`. -/
@[simp] theorem formDiff_conservedSum_eq_zero (ξ : ConservedSubspace I base) :
    formDiff I base X (conservedSum base X.V ξ) = 0 := by ext ⟨η, e⟩; simp
/-- Any path in `I.pointedConfigMultigraph base X` preserves `conservedEval I`. -/
theorem conservedEval_eq_of_path :
    ∀ {a b}, (I.pointedConfigMultigraph base X).Path a b → conservedEval I a = conservedEval I b
  | _, _, .nil => rfl | _, _, .cons (η, e) ho ht q => by
      have ho' : η = _ := ho; have ht' : I.pointedTransition base X η e = _ := ht
      rw [← ho', ← conservedEval_eq_of_path q, ← ht']; ext ξ; simp
/-- On any locale `X` for an irreducibly quantified interaction, two pointed configurations are
joined by a path in `I.pointedConfigMultigraph base X` iff their `conservedEval` values agree. -/
theorem nonempty_path_pointedConfigMultigraph_iff (hloc : X.IsLocale)
    (hIQ : I.IsIrreduciblyQuantified base) (η₁ η₂ : PointedConfig S base X.V) :
    Nonempty ((I.pointedConfigMultigraph base X).Path η₁ η₂) ↔
      conservedEval I η₁ = conservedEval I η₂ := by
  refine ⟨fun ⟨p⟩ ↦ conservedEval_eq_of_path p, fun heval ↦ ?_⟩; rw [isLocale_def] at hloc
  have hevU (τ : PointedConfig S base X.V) : conservedEvalOn I Set.univ τ = conservedEval I τ :=
    LinearMap.ext fun ξ ↦ by
      rw [conservedEvalOn_apply, conservedEval_apply, conservedSumOn_eq_sum, conservedSum_def]
      exact congrArg (Finset.sum · _) (Finset.ext fun _ ↦ by simp)
  exact ⟨(exists_pointedPath_on_connected (η₁ := η₁) (η₂ := η₂) hloc.2 hIQ
    ((isConnected_iff_nonempty_and_isConnectedSubset_univ X).mp hloc.1).2
    (fun _ hx ↦ (hx trivial).elim) (by rw [hevU, hevU, heval])).choose⟩
/-- On a locale `X` for an irreducibly quantified interaction, `formDiff I base X f = 0` iff `f`
factors through `conservedEval I`. -/
theorem formDiff_eq_zero_iff_of_isLocale (hloc : X.IsLocale) (hIQ : I.IsIrreduciblyQuantified base)
    (f : PointedConfig S base X.V → ℝ) : formDiff I base X f = 0 ↔
      ∀ η₁ η₂ : PointedConfig S base X.V, conservedEval I η₁ = conservedEval I η₂ → f η₁ = f η₂ :=
  ⟨fun hf η₁ η₂ hev ↦ by
    obtain ⟨p⟩ := (nonempty_path_pointedConfigMultigraph_iff hloc hIQ η₁ η₂).mpr hev
    have h0 := pathIntegral_formDiff f p; rw [hf, pathIntegral_zero p] at h0; linarith,
   fun h ↦ ConfigForm.ext fun ⟨η, e⟩ ↦ by
    simp only [formDiff_apply, ConfigForm.zero_apply, sub_eq_zero]
    exact h _ _ (conservedEval_eq_of_path (.cons (η, e) rfl rfl .nil)).symm⟩

variable (I base X) in
/-- Canonical linear map `Consv^φ(S) →ₗ[ℝ] ker(∂_X : C⁰_unif(S^X) → Z¹_unif(S^X))`. -/
noncomputable def conservedToKerUniformDiffZero :
    ConservedSubspace I base →ₗ[ℝ] LinearMap.ker (uniformDiffZero I base X) where
  toFun ξ := ⟨⟨conservedSum base X.V ξ, conservedSum_mem_uniformFnZero base X ξ⟩,
    Subtype.ext (formDiff_conservedSum_eq_zero ξ)⟩
  map_add' _ _ := Subtype.ext <| Subtype.ext <| funext fun _ ↦ by
    simp [conservedSum_def, Finset.sum_add_distrib]
  map_smul' _ _ := Subtype.ext <| Subtype.ext <| funext fun _ ↦ by
    simp [conservedSum_def, Finset.mul_sum]
@[simp] theorem coe_conservedToKerUniformDiffZero (ξ : ConservedSubspace I base) :
    ((conservedToKerUniformDiffZero I base X ξ : UniformFnZero base X) :
      PointedConfig S base X.V → ℝ) = conservedSum base X.V ξ := rfl

private lemma exists_spaced_config (hlf : X.IsLocallyFinite) [Infinite X.V] (R : ℕ)
    (η : PointedConfig S base X.V) : ∀ A : Finset X.V, ∃ η' : PointedConfig S base X.V,
      (∀ H : S → ℝ, H base = 0 → ∑ x ∈ A, H (η x) = ∑ x ∈ η'.support, H (η' x)) ∧
      ∀ x ∈ η'.support, ∀ y ∈ η'.support, x ≠ y → ¬ X.edist x y ≤ R := by
  classical
  refine Finset.induction ⟨.baseConfig, fun _ _ ↦ by simp, fun _ h ↦ by simp at h⟩ ?_
  intro a A ha ⟨η₀, hsum, hsp⟩; by_cases h0 : η a = base
  · exact ⟨η₀, fun H hH ↦ by rw [Finset.sum_insert ha, h0, hH, zero_add, hsum H hH], hsp⟩
  · obtain ⟨z, _, hzB⟩ := (Set.Infinite.sdiff Set.infinite_univ
      (Set.finite_iUnion fun y : ↥η₀.support ↦ X.ball_finite hlf y.1 R)).nonempty
    have hz (y) (hy : y ∈ η₀.support) : ¬ X.edist y z ≤ R :=
      fun h ↦ hzB (Set.mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball.mpr h⟩)
    have hzn : z ∉ η₀.support := fun h ↦ hz z h (by simp)
    let η' : PointedConfig S base X.V := glueConfig {z} (.single z (η a)) η₀
    have hsupp : η'.support = insert z η₀.support := by
      ext v; by_cases hv : v = z <;> simp [η', glueConfig, hv, h0]
    refine ⟨η', fun H hH ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · rw [Finset.sum_insert ha, hsupp, Finset.sum_insert hzn, hsum H hH]
      simp only [η', glueConfig, Set.mem_singleton_iff, ↓reduceIte, single_apply_self]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun y hy ↦ by simp [ne_of_mem_of_not_mem hy hzn])
    · rw [hsupp] at hx hy; by_cases hxz : x = z <;> by_cases hyz : y = z
      · exact (hxy (hxz.trans hyz.symm)).elim
      · subst hxz; rw [X.edist_comm]; exact hz y (Finset.mem_of_mem_insert_of_ne hy hyz)
      · subst hyz; exact hz x (Finset.mem_of_mem_insert_of_ne hx hxz)
      · exact hsp x (Finset.mem_of_mem_insert_of_ne hx hxz) y
          (Finset.mem_of_mem_insert_of_ne hy hyz) hxy

private lemma exists_nonLoop_edge_of_infinite (hconn : X.IsConnected) [Infinite X.V] :
    ∃ e : X.E, X.o e ≠ X.t e := by
  obtain ⟨x⟩ := ((isConnected_def X).mp hconn).1; obtain ⟨y, hxy⟩ := exists_ne x
  obtain ⟨p⟩ := ((isConnected_def X).mp hconn).2 y x
  induction p with
  | nil => exact (hxy rfl).elim
  | cons e ho ht _ ih =>
      by_cases hl : X.o e = X.t e
      · exact ih fun h ↦ hxy (ho.symm.trans (hl.trans (ht.trans h)))
      · exact ⟨e, hl⟩

/-- `conservedToKerUniformDiffZero` is bijective on every infinite locale when `(S, φ)` is
irreducibly quantified. -/
theorem conservedToKerUniformDiffZero_bijective (hloc : X.IsLocale) [Infinite X.V]
    (hIQ : I.IsIrreduciblyQuantified base) :
    Function.Bijective (conservedToKerUniformDiffZero I base X) := by
  classical
  refine ⟨fun _ _ h ↦ conservedSum_injective base X.V
    (congrArg (fun u : LinearMap.ker (uniformDiffZero I base X) ↦ u.1.1) h),
    fun ⟨⟨f, ⟨R, hR⟩, hf0⟩, hker⟩ ↦ ?_⟩
  have hdf0 : formDiff I base X f = 0 := congrArg Subtype.val hker
  have hfeq := (formDiff_eq_zero_iff_of_isLocale hloc hIQ f).mp hdf0
  obtain ⟨hconn, hlf⟩ := (isLocale_def X).mp hloc
  have hc0 (σ : ↥(∅ : Finset X.V) → S) : clusterCoeff base f ∅ σ = 0 := by
    rw [clusterCoeff_def, Finset.powerset_empty, Finset.sum_singleton]; simp [hf0]
  have hsb0 (z : X.V) : (single z base : PointedConfig S base X.V) = .baseConfig := by
    ext y; by_cases hy : y = z <;> simp [hy]
  obtain ⟨x₀⟩ := hconn.1; let ξ : S → ℝ := fun s ↦ f (.single x₀ s)
  have hξbase : ξ base = 0 := by change f (.single x₀ base) = 0; rw [hsb0 x₀, hf0]
  have hsingle (x : X.V) (s : S) : f (.single x s) = ξ s := hfeq _ _ <| LinearMap.ext fun ζ ↦ by
    have hs (z : X.V) : conservedSum base X.V ζ (.single z s) = ζ.1 s := by
      by_cases hsb : s = base; · rw [hsb, ζ.2.1, hsb0 z, conservedSum_baseConfig]
      rw [conservedSum_def, show (single z s : PointedConfig S base X.V).support = {z} by
        ext y; by_cases hy : y = z <;> simp [hy, hsb]]; simp
    rw [conservedEval_apply, conservedEval_apply, hs x, hs x₀]
  have hc1 (z : X.V) (τ : PointedConfig S base X.V) :
      clusterCoeff base f {z} (τ.projFinset {z}) = ξ (τ z) := by
    let τ₀ : PointedConfig S base X.V := .single z (τ z)
    have hsum := sum_powerset_clusterCoeff_of_support_subset f τ₀ (U := {z}) fun y hy ↦
      Finset.mem_singleton.mpr (by by_contra h; exact mem_support.mp hy (single_apply_of_ne _ h))
    rw [show ({z} : Finset X.V) = insert z ∅ from rfl,
      Finset.sum_powerset_insert (Finset.notMem_empty z), Finset.powerset_empty,
      Finset.sum_singleton, Finset.sum_singleton, hc0, zero_add] at hsum
    have hpj : τ₀.projFinset (insert z ∅) = τ.projFinset {z} := funext fun ⟨y, hy⟩ ↦ by
      rcases Finset.mem_singleton.mp (show y ∈ {z} from hy) with rfl; simp [τ₀]
    change clusterCoeff base f (insert z ∅) (τ.projFinset {z}) = ξ (τ z); rw [← hpj, hsum, hsingle]
  have hf_sum (η : PointedConfig S base X.V) : f η = ∑ x ∈ η.support, ξ (η x) := by
    obtain ⟨η', hsum, hsp⟩ := exists_spaced_config hlf R η η.support
    rw [hfeq η η' (LinearMap.ext fun ζ ↦ by
        rw [conservedEval_apply, conservedEval_apply, conservedSum_def, conservedSum_def]
        exact hsum ζ.1 ζ.2.1), ← clusterCoeff_sum_eq base f η',
      ← Finset.sum_subset (s₁ := η'.support.image (fun z ↦ ({z} : Finset X.V)))
        (fun Λ hΛ ↦ by rcases Finset.mem_image.mp hΛ with ⟨z, hz, rfl⟩
                       exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hz))
        fun Λ hΛ hn ↦ by
          by_cases h0 : Λ.card = 0; · rw [Finset.card_eq_zero.mp h0]; exact hc0 _
          by_cases h1 : Λ.card ≤ 1
          · obtain ⟨z, rfl⟩ := Finset.card_eq_one (s := Λ) |>.mp (by omega)
            exact (hn (Finset.mem_image.mpr ⟨z, Finset.mem_powerset.mp hΛ (by simp), rfl⟩)).elim
          · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card (s := Λ) |>.mp (by omega)
            rw [hR Λ fun hd ↦ hsp u (Finset.mem_powerset.mp hΛ hu) v
              (Finset.mem_powerset.mp hΛ hv) huv <| le_trans
                (by rw [diam_def]; exact le_iSup₂_of_le u hu (le_iSup₂_of_le v hv le_rfl)) hd]
            rfl, Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
    exact (Finset.sum_congr rfl fun z _ ↦ hc1 z η').trans (hsum ξ hξbase).symm
  refine ⟨⟨ξ, hξbase, fun s₁ s₂ ↦ ?_⟩, Subtype.ext <| Subtype.ext <| funext fun η ↦ (hf_sum η).symm⟩
  obtain ⟨e₀, he₀⟩ := exists_nonLoop_edge_of_infinite hconn
  let τ : PointedConfig S base X.V :=
    glueConfig {X.o e₀} (.single (X.o e₀) s₁) (.single (X.t e₀) s₂)
  have hsumP (η₀ : PointedConfig S base X.V) (h0 : ∀ x, x ≠ X.o e₀ → x ≠ X.t e₀ → η₀ x = base) :
      f η₀ = ξ (η₀ (X.o e₀)) + ξ (η₀ (X.t e₀)) := by
    rw [hf_sum η₀, Finset.sum_subset (s₂ := {X.o e₀, X.t e₀})
      (fun x hx ↦ by by_contra h; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
                     exact mem_support.mp hx (h0 x h.1 h.2))
      (fun x _ hx ↦ by rw [not_ne_iff.mp (mt mem_support.mpr hx), hξbase]), Finset.sum_pair he₀]
  have hτ0 (x) (h1 : x ≠ X.o e₀) (h2 : x ≠ X.t e₀) : τ x = base := by simp [τ, glueConfig, h1, h2]
  have hd : f (I.pointedTransition base X τ e₀) - f τ = 0 := by
    rw [← formDiff_apply (I := I) f (τ, e₀), hdf0, ConfigForm.zero_apply]
  rw [hsumP τ hτ0, hsumP _ fun x h1 h2 ↦ by
    rw [I.coe_pointedTransition, I.transition_apply_of_ne τ h1 h2, hτ0 x h1 h2]] at hd
  simp only [I.coe_pointedTransition, I.transition_apply_o τ he₀, I.transition_apply_t τ he₀,
    show τ (X.o e₀) = s₁ by simp [τ, glueConfig],
    show τ (X.t e₀) = s₂ by simp [τ, glueConfig, he₀.symm]] at hd; linarith

/-- On any infinite locale `X` for an irreducibly quantified interaction `(S, φ)`, conserved
quantities are linearly isomorphic to `ker(uniformDiffZero I base X)`. -/
noncomputable def conservedEquivKerUniformDiffZero (hloc : X.IsLocale) [Infinite X.V]
    (hIQ : I.IsIrreduciblyQuantified base) :
    ConservedSubspace I base ≃ₗ[ℝ] LinearMap.ker (uniformDiffZero I base X) :=
  LinearEquiv.ofBijective (conservedToKerUniformDiffZero I base X)
    (conservedToKerUniformDiffZero_bijective hloc hIQ)

/-- Two-vertex finite locale `P₂` (`V = Fin 2`, `E = Fin 2`, single undirected non-loop edge). -/
abbrev twoVertexLocale : SymMultigraph.{0, 0} where
  V := Fin 2; E := Fin 2; o := id; t := Equiv.swap 0 1; inv := Equiv.swap 0 1
  inv_inv e := Equiv.swap_apply_self 0 1 e; o_inv _ := rfl; t_inv e := Equiv.swap_apply_self 0 1 e

/-- On `twoVertexLocale` with `simpleExclusion`, `conservedToKerUniformDiffZero` fails to be
surjective despite all locale, symmetry, simplicity, and irreducibility hypotheses. -/
theorem exists_finiteLocale_ker_uniformDiffZero_ne_conserved :
    twoVertexLocale.IsLocale ∧ twoVertexLocale.IsFinite ∧
      twoVertexLocale.IsStrictlySymmetric ∧ twoVertexLocale.IsSimpleGraph ∧
      simpleExclusion.IsIrreduciblyQuantified 0 ∧
      ∃ u : LinearMap.ker (uniformDiffZero simpleExclusion 0 twoVertexLocale),
        u ∉ LinearMap.range (conservedToKerUniformDiffZero simpleExclusion 0 twoVertexLocale) := by
  have hconn : twoVertexLocale.IsConnected := (isConnected_def _).mpr ⟨⟨0⟩, fun x y ↦ by
    fin_cases x <;> fin_cases y <;> first | exact ⟨.nil⟩ | exact ⟨.cons _ rfl (by decide) .nil⟩⟩
  have hlf := (isLocallyFinite_def twoVertexLocale).mpr fun _ ↦ Set.toFinite _
  have hss := (isStrictlySymmetric_def twoVertexLocale).mpr fun e ↦ by fin_cases e <;> decide
  have hsg := (isSimpleGraph_def twoVertexLocale).mpr ⟨fun _ _ h ↦ congrArg Prod.fst h,
    fun e ↦ by rw [isLoop_def]; fin_cases e <;> decide⟩
  let f : PointedConfig (Fin 2) 0 (Fin 2) → ℝ := fun η ↦ if η 0 = 1 ∧ η 1 = 1 then 1 else 0
  have hedist (x y : twoVertexLocale.V) : twoVertexLocale.edist x y ≤ 1 := by
    fin_cases x <;> fin_cases y
    · exact le_trans (twoVertexLocale.edist_le_length .nil) (by decide)
    · exact twoVertexLocale.edist_le_length (.cons 0 rfl (by decide : twoVertexLocale.t 0 = 1) .nil)
    · exact twoVertexLocale.edist_le_length (.cons 1 rfl (by decide : twoVertexLocale.t 1 = 0) .nil)
    · exact le_trans (twoVertexLocale.edist_le_length .nil) (by decide)
  have hfU : f ∈ UniformFnZero 0 twoVertexLocale := ⟨⟨1, fun Λ hΛ ↦ (hΛ <| by
    rw [diam_def]; exact iSup₂_le fun x _ ↦ iSup₂_le fun y _ ↦ hedist x y).elim⟩,
    ite_eq_right fun h ↦ absurd (baseConfig_apply (base := (0 : Fin 2)) 0 ▸ h.1) (by decide)⟩
  have hker : uniformDiffZero simpleExclusion 0 twoVertexLocale ⟨f, hfU⟩ = 0 := Subtype.ext <|
    ConfigForm.ext fun ⟨η, e⟩ ↦ by
      change f (simpleExclusion.pointedTransition 0 twoVertexLocale η e) - f η = 0
      simp only [sub_eq_zero, f, show ⇑(simpleExclusion.pointedTransition 0 twoVertexLocale η e) =
        η ∘ Equiv.swap (twoVertexLocale.o e) (twoVertexLocale.t e) by
          rw [simpleExclusion_def, Interaction.coe_pointedTransition,
            multiSpeciesExclusion_transition]]
      fin_cases e <;> simp [and_comm]
  refine ⟨(isLocale_def _).mpr ⟨hconn, hlf⟩, ⟨inferInstance, inferInstance⟩, hss, hsg,
    simpleExclusion_def ▸ isIrreduciblyQuantified_multiSpeciesExclusion 1,
    ⟨⟨f, hfU⟩, hker⟩, fun ⟨ξ, hξ⟩ ↦ ?_⟩
  have hfn : conservedSum 0 (Fin 2) ξ = f := congrArg (fun v : LinearMap.ker _ ↦ v.1.1) hξ
  have h01 := congrFun hfn (single 0 1)
  rw [conservedSum_def, show (single (base := (0 : Fin 2)) (0 : Fin 2) 1).support = {0} by
    ext i; fin_cases i <;> simp, Finset.sum_singleton] at h01
  let η₁₁ : PointedConfig (Fin 2) 0 (Fin 2) := ⟨fun _ ↦ 1, Set.toFinite _⟩
  have h11 := congrFun hfn η₁₁
  rw [conservedSum_def, show η₁₁.support = {0, 1} by ext i; fin_cases i <;> simp [η₁₁]] at h11
  simp [η₁₁, f, show ξ.1 1 = 0 by simpa [f] using h01] at h11

/-! ### Connected-subset dependence lemma and separated local pairing -/

variable (I base) in
/-- Separated local pairing `h^{Λ₁, Λ₂}_f(α, β)` on `Dual ℝ (ConservedSubspace I base)`. -/
noncomputable def localPairing {V : Type v} (f : PointedConfig S base V → ℝ) (Λ₁ Λ₂ : Set V)
    (α β : Module.Dual ℝ (ConservedSubspace I base)) : ℝ := by
  classical exact if h : ∃ η : PointedConfig S base V,
      conservedEvalOn I Λ₁ η = α ∧ conservedEvalOn I Λ₂ η = β
    then trunc base (Λ₁ ∪ Λ₂) f h.choose - trunc base Λ₁ f h.choose - trunc base Λ₂ f h.choose
    else 0

private lemma not_edist_le_of_lt_setEdist {A B : Set X.V} {R : ℕ} (h : (R : ℕ∞) < X.setEdist A B)
    {x y : X.V} (hx : x ∈ A) (hy : y ∈ B) : ¬ X.edist x y ≤ R := by
  rw [setEdist_def] at h
  exact not_le_of_gt (lt_of_lt_of_le h (iInf₂_le_of_le x hx (iInf₂_le y hy)))
private lemma setEdist_symm (A B : Set X.V) : X.setEdist A B = X.setEdist B A := by
  suffices ∀ U W : Set X.V, X.setEdist U W ≤ X.setEdist W U from le_antisymm (this A B) (this B A)
  intro U W; rw [setEdist_def, setEdist_def]; exact le_iInf₂ fun y hy ↦ le_iInf₂ fun x hx ↦
    X.edist_comm y x ▸ iInf₂_le_of_le x hx (iInf₂_le y hy)
private lemma conservedEvalOn_restrict_of_subset {V : Type v} {A B : Set V} (hAB : A ⊆ B)
    (τ : PointedConfig S base V) : conservedEvalOn I A (τ.restrict B) = conservedEvalOn I A τ := by
  classical
  refine LinearMap.ext fun ξ ↦ ?_
  rw [conservedEvalOn_apply, conservedEvalOn_apply, conservedSumOn_eq_sum, conservedSumOn_eq_sum,
    support_restrict, Finset.filter_filter, show {x ∈ τ.support | x ∈ B ∧ x ∈ A} =
      {x ∈ τ.support | x ∈ A} by ext x; simp only [Finset.mem_filter]; exact
        ⟨fun ⟨h₁, _, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, hAB h₂, h₂⟩⟩]
  exact Finset.sum_congr rfl fun x hx ↦ by
    rw [restrict_apply_of_mem _ (hAB (Finset.mem_filter.mp hx).2)]

section DepAndPairing
variable (hlf : X.IsLocallyFinite) (hIQ : I.IsIrreduciblyQuantified base) {R : ℕ}
  {f : PointedConfig S base X.V → ℝ} (hf : IsRUniformForm R (formDiff I base X f))

include hf in
private lemma sub_trunc_eq_of_pointedPath {Y W : Set X.V} (hW : X.setBall Y R ⊆ W) :
    ∀ {a b} (q : (I.pointedConfigMultigraph base X).Path a b),
      (∀ φ ∈ q.edges, X.o φ.2 ∈ Y ∧ X.t φ.2 ∈ Y) → f a - trunc base W f a = f b - trunc base W f b
  | _, _, .nil, _ => rfl
  | _, _, .cons φ ho ht q', hq => by
      obtain ⟨hoY, htY⟩ := hq φ (by simp); rcases φ with ⟨τ, e⟩
      have ho' : τ = _ := ho; have ht' : I.pointedTransition base X τ e = _ := ht
      have hballW : X.ball (X.o e) R ⊆ W := fun z hz ↦ hW (mem_setBall.mpr ⟨X.o e, hoY, hz⟩)
      have hoW := hballW (X.mem_ball_self _ R)
      have htW := hW (mem_setBall.mpr ⟨X.t e, htY, X.mem_ball_self _ R⟩)
      have hdiff := hf e τ (τ.restrict W) fun z hz ↦ (τ.restrict_apply_of_mem (hballW hz)).symm
      simp only [ConfigForm.edgeComp_apply, formDiff_apply] at hdiff
      have htrW : (I.pointedTransition base X τ e).restrict W =
          I.pointedTransition base X (τ.restrict W) e := by
        ext z; by_cases hzW : z ∈ W
        · exact (restrict_apply_of_mem _ hzW).trans <| pointedTransition_eq_on
            (τ.restrict_apply_of_mem hoW).symm (τ.restrict_apply_of_mem htW).symm
            (τ.restrict_apply_of_mem hzW).symm
        · rw [restrict_apply_of_notMem _ hzW, I.coe_pointedTransition,
            I.transition_apply_of_ne (X := X) (e := e) (τ.restrict W) (x := z)
              (fun h ↦ hzW (h ▸ hoW)) (fun h ↦ hzW (h ▸ htW)), restrict_apply_of_notMem _ hzW]
      rw [← ho', show f τ - trunc base W f τ = f (I.pointedTransition base X τ e) -
        trunc base W f (I.pointedTransition base X τ e) by simp only [trunc_apply, htrW]; linarith,
        ht']
      exact sub_trunc_eq_of_pointedPath hW q' fun φ' hφ' ↦ hq φ' (List.mem_cons_of_mem _ hφ')

include hlf hIQ hf
/-- Dependence lemma: if `∂_X f ∈ C¹_R(S^X)`, `Y ⊆ X.V` is connected, and `X.setBall Y R ⊆ W`,
then `(f - ι^W f)(η)` depends only on `conservedEvalOn I Y η` and `η|_{X \ Y}`. -/
theorem sub_trunc_eq_of_conservedEvalOn_eq {Y W : Set X.V} (hY : X.IsConnectedSubset Y)
    (hW : X.setBall Y R ⊆ W) {η₁ η₂ : PointedConfig S base X.V}
    (hout : η₁.restrict (Set.univ \ Y) = η₂.restrict (Set.univ \ Y))
    (heval : conservedEvalOn I Y η₁ = conservedEvalOn I Y η₂) :
    f η₁ - trunc base W f η₁ = f η₂ - trunc base W f η₂ := by
  obtain ⟨p, hp⟩ := exists_pointedPath_on_connected hlf hIQ hY (fun x hx ↦ by
    have h := congrArg (fun τ : PointedConfig S base X.V ↦ τ x) hout
    have hm : x ∈ Set.univ \ Y := ⟨trivial, hx⟩
    rwa [η₁.restrict_apply_of_mem hm, η₂.restrict_apply_of_mem hm] at h) heval
  exact sub_trunc_eq_of_pointedPath hf hW p hp

private lemma trunc_union_sub_eq_one_sided {Λ₁ Λ₂ : Set X.V} (hΛ₁ : X.IsConnectedSubset Λ₁)
    (hdist : (R : ℕ∞) < X.setEdist Λ₁ Λ₂) {η₁ η₂ : PointedConfig S base X.V}
    (h₁ : conservedEvalOn I Λ₁ η₁ = conservedEvalOn I Λ₁ η₂)
    (h₂ : η₁.restrict Λ₂ = η₂.restrict Λ₂) :
    trunc base (Λ₁ ∪ Λ₂) f η₁ - trunc base Λ₁ f η₁ - trunc base Λ₂ f η₁ =
      trunc base (Λ₁ ∪ Λ₂) f η₂ - trunc base Λ₁ f η₂ - trunc base Λ₂ f η₂ := by
  have hinter : (Λ₁ ∪ Λ₂) ∩ X.setBall Λ₁ R = Λ₁ := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_union, mem_setBall]
    exact ⟨fun ⟨hzU, x, hx₁, hxz⟩ ↦ hzU.elim id fun hz₂ ↦
      (not_edist_le_of_lt_setEdist hdist hx₁ hz₂ hxz).elim, fun hz₁ ↦ ⟨Or.inl hz₁, z, hz₁, by simp⟩⟩
  let η₁' := η₁.restrict (Λ₁ ∪ Λ₂); let η₂' := η₂.restrict (Λ₁ ∪ Λ₂)
  have hout : η₁'.restrict (Set.univ \ Λ₁) = η₂'.restrict (Set.univ \ Λ₁) := by
    ext z; by_cases hz₁ : z ∈ Λ₁; · simp [hz₁]
    by_cases hz₂ : z ∈ Λ₂
    · simpa [η₁', η₂', hz₁, hz₂] using congrArg (fun τ : PointedConfig S base X.V ↦ τ z) h₂
    · simp [η₁', η₂', hz₁, hz₂]
  have hdep := sub_trunc_eq_of_conservedEvalOn_eq hlf hIQ hf hΛ₁ Set.Subset.rfl hout
    (by rw [conservedEvalOn_restrict_of_subset Set.subset_union_left,
          conservedEvalOn_restrict_of_subset Set.subset_union_left, h₁])
  simp only [trunc_apply, η₁', η₂', restrict_restrict, hinter] at hdep ⊢; rw [h₂]; linarith

variable {Λ₁ Λ₂ : Set X.V} (hΛ₁ : X.IsConnectedSubset Λ₁) (hΛ₂ : X.IsConnectedSubset Λ₂)
  (hdist : (R : ℕ∞) < X.setEdist Λ₁ Λ₂)
include hΛ₁ hΛ₂ hdist
/-- Pairing identity `ι^{Λ₁ ∪ Λ₂} f(η) - ι^{Λ₁} f(η) - ι^{Λ₂} f(η) = h_f(ξ_{Λ₁}(η), ξ_{Λ₂}(η))`. -/
theorem localPairing_conservedEvalOn (η : PointedConfig S base X.V) :
    trunc base (Λ₁ ∪ Λ₂) f η - trunc base Λ₁ f η - trunc base Λ₂ f η =
      localPairing I base f Λ₁ Λ₂ (conservedEvalOn I Λ₁ η) (conservedEvalOn I Λ₂ η) := by
  classical
  have hex : ∃ η' : PointedConfig S base X.V,
      conservedEvalOn I Λ₁ η' = conservedEvalOn I Λ₁ η ∧
      conservedEvalOn I Λ₂ η' = conservedEvalOn I Λ₂ η := ⟨η, rfl, rfl⟩
  simp only [localPairing, dite_eq_left hex]; set η₂ := hex.choose
  have h₁ : conservedEvalOn I Λ₁ η = conservedEvalOn I Λ₁ η₂ := hex.choose_spec.1.symm
  have h₂ : conservedEvalOn I Λ₂ η = conservedEvalOn I Λ₂ η₂ := hex.choose_spec.2.symm
  have hdisj := Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    not_edist_le_of_lt_setEdist hdist hx₁ hx₂ (by simp)
  let ηm := (glueConfig Λ₁ η η₂).restrict (Λ₁ ∪ Λ₂)
  have hm₁ : ηm.restrict Λ₁ = η.restrict Λ₁ := by
    ext x; by_cases hx : x ∈ Λ₁ <;> simp [ηm, glueConfig, hx]
  have hm₂ : ηm.restrict Λ₂ = η₂.restrict Λ₂ := by
    ext x; by_cases hx : x ∈ Λ₂ <;> simp [ηm, glueConfig, hx, Set.disjoint_right.mp hdisj]
  have hev_r (A : Set X.V) (τ₁ τ₂ : PointedConfig S base X.V) (hr : τ₁.restrict A = τ₂.restrict A) :
      conservedEvalOn I A τ₁ = conservedEvalOn I A τ₂ := by
    rw [← conservedEvalOn_restrict_of_subset Set.Subset.rfl τ₁, hr,
      conservedEvalOn_restrict_of_subset Set.Subset.rfl τ₂]
  have step₁ := trunc_union_sub_eq_one_sided hlf hIQ hf hΛ₂ (setEdist_symm Λ₁ Λ₂ ▸ hdist)
    (h₂.trans (hev_r Λ₂ ηm η₂ hm₂).symm) hm₁.symm
  have step₂ := trunc_union_sub_eq_one_sided hlf hIQ hf hΛ₁ hdist
    ((hev_r Λ₁ ηm η hm₁).trans h₁) hm₂
  rw [Set.union_comm] at step₁; linarith

/-- Existence of `H` representing `ι^{Λ₁ ∪ Λ₂} f - ι^{Λ₁} f - ι^{Λ₂} f` when `d_X(Λ₁, Λ₂) > R`. -/
theorem exists_localPairing :
    ∃ H : Module.Dual ℝ (ConservedSubspace I base) → Module.Dual ℝ (ConservedSubspace I base) → ℝ,
      ∀ η : PointedConfig S base X.V,
        trunc base (Λ₁ ∪ Λ₂) f η - trunc base Λ₁ f η - trunc base Λ₂ f η =
          H (conservedEvalOn I Λ₁ η) (conservedEvalOn I Λ₂ η) :=
  ⟨localPairing I base f Λ₁ Λ₂, localPairing_conservedEvalOn hlf hIQ hf hΛ₁ hΛ₂ hdist⟩

omit hlf hIQ hf hΛ₁ hΛ₂ hdist in
/-- Every element of `conservedImageCard I base Λ.ncard` is realized by `conservedEvalOn I Λ`. -/
theorem exists_conservedEvalOn_eq_of_mem_conservedImageCard {V : Type v} (Λ : Set V)
    (hΛ : Λ.Finite) {α : Module.Dual ℝ (ConservedSubspace I base)}
    (hα : α ∈ conservedImageCard I base Λ.ncard) :
    ∃ η : PointedConfig S base V, conservedEvalOn I Λ η = α := by
  classical
  rw [Set.ncard_eq_toFinset_card Λ hΛ, ← range_conservedEvalFin_finset_eq I base] at hα
  rcases hα with ⟨σ, rfl⟩
  let η : PointedConfig S base V :=
    patchConfig hΛ .baseConfig fun x ↦ σ ⟨x.1, hΛ.mem_toFinset.mpr x.2⟩
  refine ⟨η, ?_⟩
  have h : conservedEvalOn I (↑hΛ.toFinset : Set V) η =
      conservedEvalFin I base (η.projFinset hΛ.toFinset) :=
    conservedEvalOn_coe_finset I hΛ.toFinset η
  rw [hΛ.coe_toFinset] at h; rw [h]
  exact congrArg _ (funext fun ⟨x, hx⟩ ↦ by simp [η, patchConfig, hΛ.mem_toFinset.mp hx])

/-- Uniqueness of `localPairing` on `ℳ_{|Λ₁|} × ℳ_{|Λ₂|}` for finite connected `Λ₁, Λ₂` (`> R`). -/
theorem localPairing_unique (hΛ₁fin : Λ₁.Finite) (hΛ₂fin : Λ₂.Finite)
    {H : Module.Dual ℝ (ConservedSubspace I base) → Module.Dual ℝ (ConservedSubspace I base) → ℝ}
    (hH : ∀ η : PointedConfig S base X.V,
      trunc base (Λ₁ ∪ Λ₂) f η - trunc base Λ₁ f η - trunc base Λ₂ f η =
        H (conservedEvalOn I Λ₁ η) (conservedEvalOn I Λ₂ η))
    {α β : Module.Dual ℝ (ConservedSubspace I base)}
    (hα : α ∈ conservedImageCard I base Λ₁.ncard) (hβ : β ∈ conservedImageCard I base Λ₂.ncard) :
    H α β = localPairing I base f Λ₁ Λ₂ α β := by
  classical
  obtain ⟨η₁, rfl⟩ := exists_conservedEvalOn_eq_of_mem_conservedImageCard Λ₁ hΛ₁fin hα
  obtain ⟨η₂, rfl⟩ := exists_conservedEvalOn_eq_of_mem_conservedImageCard Λ₂ hΛ₂fin hβ
  let η := glueConfig Λ₁ η₁ η₂
  have hdisj := Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    not_edist_le_of_lt_setEdist hdist hx₁ hx₂ (by simp)
  have he₁ : conservedEvalOn I Λ₁ η = conservedEvalOn I Λ₁ η₁ := by
    rw [← conservedEvalOn_restrict_of_subset Set.Subset.rfl η,
      ← conservedEvalOn_restrict_of_subset Set.Subset.rfl η₁]
    exact congrArg _ (by ext x; by_cases hx : x ∈ Λ₁ <;> simp [η, glueConfig, hx])
  have he₂ : conservedEvalOn I Λ₂ η = conservedEvalOn I Λ₂ η₂ := by
    rw [← conservedEvalOn_restrict_of_subset Set.Subset.rfl η,
      ← conservedEvalOn_restrict_of_subset Set.Subset.rfl η₂]
    exact congrArg _ (by ext x; by_cases hx : x ∈ Λ₂ <;>
      simp [η, glueConfig, hx, Set.disjoint_right.mp hdisj])
  rw [← he₁, ← he₂, ← hH η, localPairing_conservedEvalOn hlf hIQ hf hΛ₁ hΛ₂ hdist η]

/-- Symmetry `h^{Λ₁, Λ₂}_f(α, β) = h^{Λ₂, Λ₁}_f(β, α)` of `localPairing` when `d_X(Λ₁, Λ₂) > R`. -/
theorem localPairing_symm (α β : Module.Dual ℝ (ConservedSubspace I base)) :
    localPairing I base f Λ₁ Λ₂ α β = localPairing I base f Λ₂ Λ₁ β α := by
  classical
  by_cases hex : ∃ η : PointedConfig S base X.V,
      conservedEvalOn I Λ₁ η = α ∧ conservedEvalOn I Λ₂ η = β
  · rcases hex with ⟨η, rfl, rfl⟩
    rw [← localPairing_conservedEvalOn hlf hIQ hf hΛ₁ hΛ₂ hdist η,
      ← localPairing_conservedEvalOn hlf hIQ hf hΛ₂ hΛ₁ (setEdist_symm Λ₁ Λ₂ ▸ hdist) η,
      Set.union_comm]; ring
  · have hex' : ¬ ∃ η : PointedConfig S base X.V,
        conservedEvalOn I Λ₂ η = β ∧ conservedEvalOn I Λ₁ η = α := fun ⟨η, h₂, h₁⟩ ↦ hex ⟨η, h₁, h₂⟩
    simp [localPairing, dite_eq_right hex, dite_eq_right hex']
end DepAndPairing

end Papers.arxiv_2208_14917
