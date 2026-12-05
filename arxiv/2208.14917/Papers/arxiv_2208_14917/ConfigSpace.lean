module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kenichi Bannai and Makiko Sasada, "Varadhan's Decomposition of Shift-Invariant Closed Uniform Forms
for Large Scale Interacting Systems on General Crystal Lattices", arXiv:2208.14917 (v1),
https://arxiv.org/abs/2208.14917v1. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Papers.arxiv_2208_14917.Multigraph
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Finset.Basic
/-!
# Configuration Spaces, Cluster Expansion, Uniform Functions, and Conserved Quantities

Interactions $(S, \phi)$, configuration multigraphs, cluster expansion, truncation $\iota^W$,
uniform functions $C_{\mathrm{unif}}(S^X)$, conserved quantities $\mathrm{Consv}^\phi(S)$, dual
monoid $\mathcal{M}$, irreducibility, simplicity, and exclusion (`arXiv:2208.14917v1`, §2.2).
-/
@[expose] public section
universe u v uV uE
namespace Papers.arxiv_2208_14917
/-- Component-swapping involution `(s₁, s₂) ↦ (s₂, s₁)` on pairs of states. -/
def swapProd {S : Type u} (p : S × S) : S × S := (p.2, p.1)
/-- `swapProd` coincides with `Prod.swap`. -/
@[simp] theorem swapProd_eq_swap {S : Type u} (p : S × S) : swapProd p = Prod.swap p := rfl
/-- Interaction `(S, φ)`: two-site map `phi` with `swap (phi (swap (phi p))) = p` if `phi p ≠ p`. -/
@[ext] structure Interaction (S : Type u) where
  /-- Two-site transition map on `S × S`. -/
  phi : S × S → S × S
  /-- Reversibility of nontrivial two-site transitions under swapping sites. -/
  symm : ∀ p : S × S, phi p ≠ p → Prod.swap (phi (Prod.swap (phi p))) = p
namespace Interaction
variable {S : Type u} (I : Interaction S) {X : SymMultigraph.{uV, uE}} {e : X.E}
/-- Conjugate transition map `p ↦ Prod.swap (I.phi (Prod.swap p))`. -/
def barPhi (p : S × S) : S × S := Prod.swap (I.phi (Prod.swap p))
/-- Definitional expansion of `Interaction.barPhi`. -/
theorem barPhi_def (p : S × S) : I.barPhi p = Prod.swap (I.phi (Prod.swap p)) := rfl
/-- Transition `η^e` of `η : X.V → S` across `e : X.E`. -/
noncomputable def transition (X : SymMultigraph.{uV, uE}) (η : X.V → S) (e : X.E) : X.V → S := by
  classical exact if X.o e = X.t e then η else let p := I.phi (η (X.o e), η (X.t e))
    fun x ↦ if x = X.o e then p.1 else if x = X.t e then p.2 else η x
/-- Transitions along loop edges leave every configuration unchanged. -/
@[simp] theorem transition_of_loop (η : X.V → S) (h : X.o e = X.t e) :
    I.transition X η e = η := by simp [transition, h]
/-- Value of `I.transition X η e` at `X.o e` for a non-loop edge. -/
@[simp] theorem transition_apply_o (η : X.V → S) (h : X.o e ≠ X.t e) :
    I.transition X η e (X.o e) = (I.phi (η (X.o e), η (X.t e))).1 := by simp [transition, h]
/-- Value of `I.transition X η e` at `X.t e` for a non-loop edge. -/
@[simp] theorem transition_apply_t (η : X.V → S) (h : X.o e ≠ X.t e) :
    I.transition X η e (X.t e) = (I.phi (η (X.o e), η (X.t e))).2 := by simp [transition, h, h.symm]
/-- Value of `I.transition X η e` away from both endpoints of `e`. -/
@[simp] theorem transition_apply_of_ne (η : X.V → S) {x : X.V} (ho : x ≠ X.o e) (ht : x ≠ X.t e) :
    I.transition X η e x = η x := by by_cases hl : X.o e = X.t e <;> simp [transition, hl, ho, ht]
/-- If `η^e ≠ η`, transitioning `η^e` along `X.inv e` recovers `η`. -/
theorem transition_inv_of_ne {η : X.V → S} (hne : I.transition X η e ≠ η) :
    I.transition X (I.transition X η e) (X.inv e) = η := by
  have hl : X.o e ≠ X.t e := fun h ↦ hne (I.transition_of_loop η h)
  have hp : I.phi (η (X.o e), η (X.t e)) ≠ (η (X.o e), η (X.t e)) := fun h ↦ hne <| by
    ext x; by_cases hxo : x = X.o e <;> by_cases hxt : x = X.t e <;> simp_all
  have hl' : X.o (X.inv e) ≠ X.t (X.inv e) := by simpa using hl.symm
  have hsymm := I.symm _ hp; ext x; by_cases hxt : x = X.t e
  · subst hxt; rw [← X.o_inv e, I.transition_apply_o _ hl', X.o_inv, X.t_inv,
      I.transition_apply_t η hl, I.transition_apply_o η hl]; exact congrArg Prod.snd hsymm
  · by_cases hxo : x = X.o e
    · subst hxo; rw [← X.t_inv e, I.transition_apply_t _ hl', X.o_inv, X.t_inv,
        I.transition_apply_t η hl, I.transition_apply_o η hl]; exact congrArg Prod.fst hsymm
    · simp [hxt, hxo]
/-- Configuration space symmetric multigraph `(S^X, Φ_X)` associated to `X` and `I`. -/
noncomputable def configMultigraph (X : SymMultigraph.{uV, uE}) :
    SymMultigraph.{max uV u, max (max uV u) uE} where
  V := X.V → S; E := (X.V → S) × X.E; o p := p.1; t p := I.transition X p.1 p.2
  inv p := by
    classical exact if I.transition X p.1 p.2 = p.1 then p else (I.transition X p.1 p.2, X.inv p.2)
  inv_inv := fun ⟨η, e⟩ ↦ by
    classical by_cases h : I.transition X η e = η <;> simp [h, I.transition_inv_of_ne, Ne.symm]
  o_inv := fun ⟨η, e⟩ ↦ by classical by_cases h : I.transition X η e = η <;> simp [h]
  t_inv := fun ⟨η, e⟩ ↦ by
    classical by_cases h : I.transition X η e = η <;> simp [h, I.transition_inv_of_ne]
/-- Origin of an edge in `I.configMultigraph X`. -/
@[simp] theorem configMultigraph_o (p : (X.V → S) × X.E) : (I.configMultigraph X).o p = p.1 := rfl
/-- Target of an edge in `I.configMultigraph X`. -/
@[simp] theorem configMultigraph_t (p : (X.V → S) × X.E) :
    (I.configMultigraph X).t p = I.transition X p.1 p.2 := rfl
/-- Whenever `I.transition X η e = η`, `I.configMultigraph X` is not strictly symmetric. -/
theorem not_isStrictlySymmetric_configMultigraph {η : X.V → S} (h : I.transition X η e = η) :
    ¬ (I.configMultigraph X).IsStrictlySymmetric :=
  fun hss ↦ SymMultigraph.isStrictlySymmetric_def _ |>.mp hss (η, e) (by simp [configMultigraph, h])
end Interaction
/-- Pointed configuration on `V` equal to `base` outside a finite set (`S^X_*`). -/
structure PointedConfig (S : Type u) (base : S) (V : Type v) where
  /-- Underlying vertex-to-state function. -/
  toFun : V → S
  /-- Finiteness of the set of vertices not in `base`. -/
  finite_support : {x : V | toFun x ≠ base}.Finite
namespace PointedConfig
variable {S : Type u} {base : S} {V : Type v} (η : PointedConfig S base V) {W : Set V}
/-- Coercion of a pointed configuration to `V → S`. -/
instance instCoeFun : CoeFun (PointedConfig S base V) (fun _ ↦ V → S) := ⟨PointedConfig.toFun⟩
/-- Extensionality for pointed configurations. -/
@[ext] theorem ext {η₁ η₂ : PointedConfig S base V} (h : ∀ x, η₁ x = η₂ x) : η₁ = η₂ := by
  cases η₁; cases η₂; congr; exact funext h
/-- Finite support `{x : V | η x ≠ base}` of `η` as a `Finset V`. -/
noncomputable def support : Finset V := η.finite_support.toFinset
/-- Membership in `η.support` characterizes vertices where `η x ≠ base`. -/
@[simp] theorem mem_support {η : PointedConfig S base V} {x : V} : x ∈ η.support ↔ η x ≠ base := by
  simp [support]
/-- Base configuration `⋆` constant equal to `base`. -/
def baseConfig : PointedConfig S base V := ⟨fun _ ↦ base, by simp⟩
/-- `PointedConfig S base V` is inhabited by `baseConfig`. -/
instance instInhabited : Inhabited (PointedConfig S base V) := ⟨baseConfig⟩
/-- Evaluating `baseConfig` at any vertex gives `base`. -/
@[simp] theorem baseConfig_apply (x : V) : baseConfig (S := S) (base := base) x = base := rfl
/-- The support of `baseConfig` is empty. -/
@[simp] theorem support_baseConfig : (baseConfig : PointedConfig S base V).support = ∅ := by
  ext x; simp
/-- Pointed configuration equal to `s` at `x` and `base` elsewhere. -/
noncomputable def single (x : V) (s : S) : PointedConfig S base V :=
  ⟨by classical exact fun y ↦ if y = x then s else base,
    by classical exact (Set.finite_singleton x).subset fun _ _ ↦ by by_contra h; simp_all⟩
/-- Evaluating `single x s` at `x` gives `s`. -/
@[simp] theorem single_apply_self (x : V) (s : S) : single (base := base) x s x = s :=
  ite_eq_left rfl
/-- Evaluating `single x s` away from `x` gives `base`. -/
@[simp] theorem single_apply_of_ne {x y : V} (s : S) (h : y ≠ x) :
    single (base := base) x s y = base := ite_eq_right h
/-- Restriction `η|_W` of `η` to `W : Set V`, equal to `base` outside `W`. -/
noncomputable def restrict (W : Set V) (η : PointedConfig S base V) : PointedConfig S base V :=
  ⟨by classical exact fun x ↦ if x ∈ W then η x else base,
    by classical exact η.finite_support.subset fun x _ ↦ by by_cases hxW : x ∈ W <;> simp_all⟩
/-- Evaluating `η.restrict W` inside `W`. -/
@[simp] theorem restrict_apply_of_mem {x : V} (h : x ∈ W) : η.restrict W x = η x := ite_eq_left h
/-- Evaluating `η.restrict W` outside `W`. -/
@[simp] theorem restrict_apply_of_notMem {x} (h : x ∉ W) : η.restrict W x = base := ite_eq_right h
/-- Restricting to `Set.univ` is the identity. -/
@[simp] theorem restrict_univ : η.restrict Set.univ = η := by ext x; simp
/-- Restricting to `∅` gives `baseConfig`. -/
@[simp] theorem restrict_empty : η.restrict ∅ = baseConfig := by ext x; simp
/-- Iterated restriction agrees with restriction to `W₁ ∩ W₂`. -/
@[simp] theorem restrict_restrict (W₁ W₂ : Set V) :
    (η.restrict W₁).restrict W₂ = η.restrict (W₁ ∩ W₂) := by
  ext x; by_cases hx₂ : x ∈ W₂ <;> by_cases hx₁ : x ∈ W₁ <;> simp [hx₁, hx₂]
private theorem mem_support_restrict {η : PointedConfig S base V} {x : V} :
    x ∈ (η.restrict W).support ↔ x ∈ η.support ∧ x ∈ W := by by_cases hx : x ∈ W <;> simp [hx]
/-- Support of `η.restrict W` as a filtered `Finset`. -/
@[simp] theorem support_restrict (W : Set V) [DecidablePred (· ∈ W)] :
    (η.restrict W).support = {x ∈ η.support | x ∈ W} := by
  ext x; simp only [Finset.mem_filter, mem_support_restrict]
/-- Cylinder projection `S^X_* → S^Λ` onto `Λ : Finset V`. -/
def projFinset (Λ : Finset V) (η : PointedConfig S base V) : ↥Λ → S := fun x ↦ η x.1
/-- Evaluation of `PointedConfig.projFinset`. -/
@[simp] theorem projFinset_apply (Λ : Finset V) (x : ↥Λ) : η.projFinset Λ x = η x.1 := rfl
/-- Extension of `σ : ↥Λ → S` to `PointedConfig S base V` by `base` outside `Λ`. -/
noncomputable def extendFinset (base : S) (Λ : Finset V) (σ : ↥Λ → S) : PointedConfig S base V :=
  ⟨by classical exact fun x ↦ if hx : x ∈ Λ then σ ⟨x, hx⟩ else base, by
    classical exact Λ.finite_toSet.subset fun _ _ ↦ Finset.mem_coe.mpr (by by_contra h; simp_all)⟩
@[simp] private theorem extendFinset_apply_of_mem {Λ : Finset V} (σ : ↥Λ → S) {x : V}
    (hx : x ∈ Λ) : extendFinset base Λ σ x = σ ⟨x, hx⟩ := dite_eq_left hx
@[simp] private theorem extendFinset_apply_of_notMem {Λ : Finset V} (σ : ↥Λ → S) {x : V}
    (hx : x ∉ Λ) : extendFinset base Λ σ x = base := dite_eq_right hx
@[simp] private theorem projFinset_extendFinset (Λ : Finset V) (σ : ↥Λ → S) :
    (extendFinset base Λ σ).projFinset Λ = σ := funext fun ⟨_, hx⟩ ↦ dite_eq_left hx
@[simp] private theorem extendFinset_projFinset (Λ : Finset V) :
    extendFinset base Λ (η.projFinset Λ) = η.restrict ↑Λ := by ext x; by_cases x ∈ Λ <;> simp [*]
end PointedConfig
namespace Interaction
variable {S : Type u} (I : Interaction S) (base : S) (X : SymMultigraph.{uV, uE})
/-- Transition `η^e` lifted to pointed configurations `PointedConfig S base X.V`. -/
noncomputable def pointedTransition (η : PointedConfig S base X.V) (e : X.E) :
    PointedConfig S base X.V := ⟨I.transition X η e, (η.finite_support.union
  ((Set.finite_singleton (X.t e)).insert (X.o e))).subset fun x _ ↦ by
    by_cases x = X.o e <;> by_cases x = X.t e <;> simp_all⟩
/-- Coercing `I.pointedTransition base X η e` yields `I.transition X η e`. -/
@[simp] theorem coe_pointedTransition (η : PointedConfig S base X.V) (e : X.E) :
    ⇑(I.pointedTransition base X η e) = I.transition X η e := rfl
/-- Reversibility of nontrivial transitions on pointed configurations (`(η^e)^{inv e} = η`). -/
theorem pointedTransition_inv_of_ne {X : SymMultigraph.{uV, uE}} {η : PointedConfig S base X.V}
    {e : X.E} (hne : I.pointedTransition base X η e ≠ η) :
    I.pointedTransition base X (I.pointedTransition base X η e) (X.inv e) = η :=
  PointedConfig.ext (congrFun (I.transition_inv_of_ne fun h ↦ hne (PointedConfig.ext (congrFun h))))
/-- Pointed configuration space symmetric multigraph `(S^X_*, Φ^*_X)`. -/
noncomputable def pointedConfigMultigraph : SymMultigraph.{max uV u, max (max uV u) uE} :=
  let tr := I.pointedTransition base X
  { V := PointedConfig S base X.V, E := PointedConfig S base X.V × X.E
    o p := p.1, t p := tr p.1 p.2
    inv p := by classical exact if tr p.1 p.2 = p.1 then p else (tr p.1 p.2, X.inv p.2)
    inv_inv := fun ⟨η, e⟩ ↦ by
      classical by_cases h : tr η e = η <;>
        simp [tr, h, I.pointedTransition_inv_of_ne base, Ne.symm]
    o_inv := fun ⟨η, e⟩ ↦ by classical by_cases h : tr η e = η <;> simp [tr, h]
    t_inv := fun ⟨η, e⟩ ↦ by
      classical by_cases h : tr η e = η <;> simp [tr, h, I.pointedTransition_inv_of_ne base] }
/-- Origin of an edge in `I.pointedConfigMultigraph base X`. -/
@[simp] theorem pointedConfigMultigraph_o (p : PointedConfig S base X.V × X.E) :
    (I.pointedConfigMultigraph base X).o p = p.1 := rfl
/-- Target of an edge in `I.pointedConfigMultigraph base X`. -/
@[simp] theorem pointedConfigMultigraph_t (p : PointedConfig S base X.V × X.E) :
    (I.pointedConfigMultigraph base X).t p = I.pointedTransition base X p.1 p.2 := rfl
end Interaction
section ClusterAndUniform
open PointedConfig
variable {S : Type u} (base : S) {V : Type v}
/-- Linear cylinder embedding `C(S^Λ) →ₗ[ℝ] C(S^X_*)` induced by `PointedConfig.projFinset Λ`. -/
def cylEmbed (Λ : Finset V) : ((↥Λ → S) → ℝ) →ₗ[ℝ] (PointedConfig S base V → ℝ) :=
  { toFun g η := g (η.projFinset Λ), map_add' _ _ := rfl, map_smul' _ _ := rfl }
/-- Evaluation of `cylEmbed`. -/
@[simp] theorem cylEmbed_apply (Λ : Finset V) (g) (η) :
    cylEmbed base Λ g η = g (η.projFinset Λ) := rfl
/-- Injectivity of `cylEmbed base Λ`. -/
theorem cylEmbed_injective (Λ : Finset V) :
    Function.Injective (cylEmbed (S := S) (V := V) base Λ) :=
  fun _ _ h ↦ funext fun σ ↦ by simpa using congrFun h (extendFinset base Λ σ)
/-- Predicate that `f : PointedConfig S base V → ℝ` depends only on `W : Set V`. -/
def IsDependsOnlyOn {base : S} (W : Set V) (f : PointedConfig S base V → ℝ) : Prop :=
  ∀ η₁ η₂, (∀ x ∈ W, η₁ x = η₂ x) → f η₁ = f η₂
/-- Definitional expansion of `IsDependsOnlyOn`. -/
theorem isDependsOnlyOn_def {base : S} (W : Set V) (f : PointedConfig S base V → ℝ) :
    IsDependsOnlyOn W f ↔ ∀ η₁ η₂, (∀ x ∈ W, η₁ x = η₂ x) → f η₁ = f η₂ := Iff.rfl
/-- Predicate that `f : PointedConfig S base V → ℝ` depends only on a finite set of vertices. -/
def IsLocalFn {base : S} (f : PointedConfig S base V → ℝ) : Prop :=
  ∃ Λ : Finset V, IsDependsOnlyOn (↑Λ : Set V) f
/-- Definitional expansion of `IsLocalFn`. -/
theorem isLocalFn_def {base : S} (f : PointedConfig S base V → ℝ) :
    IsLocalFn f ↔ ∃ Λ : Finset V, IsDependsOnlyOn (↑Λ : Set V) f := Iff.rfl
/-- Normalized cylinder predicate `C_Λ(S^X)`: `g σ = 0` whenever `σ x = base` for some `x ∈ Λ`. -/
def IsNormalizedCylinder (Λ : Finset V) (g : (↥Λ → S) → ℝ) : Prop :=
  ∀ σ : ↥Λ → S, (∃ x : ↥Λ, σ x = base) → g σ = 0
/-- Definitional expansion of `IsNormalizedCylinder`. -/
theorem isNormalizedCylinder_def (Λ : Finset V) (g : (↥Λ → S) → ℝ) :
    IsNormalizedCylinder base Λ g ↔ ∀ σ : ↥Λ → S, (∃ x : ↥Λ, σ x = base) → g σ = 0 := Iff.rfl
/-- Möbius cluster coefficient `f_Λ : (↥Λ → S) → ℝ` of `f : PointedConfig S base V → ℝ`. -/
noncomputable def clusterCoeff (f : PointedConfig S base V → ℝ) (Λ : Finset V) (σ : ↥Λ → S) : ℝ :=
  ∑ Δ ∈ Λ.powerset, (-1 : ℝ) ^ (Λ.card - Δ.card) * f ((extendFinset base Λ σ).restrict ↑Δ)
/-- Definitional expansion of `clusterCoeff`. -/
theorem clusterCoeff_def (f : PointedConfig S base V → ℝ) (Λ : Finset V) (σ : ↥Λ → S) :
    clusterCoeff base f Λ σ =
    ∑ Δ ∈ Λ.powerset, (-1 : ℝ) ^ (Λ.card - Δ.card) * f ((extendFinset base Λ σ).restrict ↑Δ) := rfl
/-- The cluster coefficients of `0` vanish identically. -/
@[simp] theorem clusterCoeff_zero (Λ : Finset V) :
    clusterCoeff base (0 : PointedConfig S base V → ℝ) Λ = 0 := by funext σ; simp [clusterCoeff_def]
/-- `clusterCoeff` is additive in the function argument. -/
@[simp] theorem clusterCoeff_add (f₁ f₂ : PointedConfig S base V → ℝ) (Λ : Finset V) :
    clusterCoeff base (f₁ + f₂) Λ = clusterCoeff base f₁ Λ + clusterCoeff base f₂ Λ := by
  funext σ; simp [clusterCoeff_def, mul_add, Finset.sum_add_distrib]
/-- `clusterCoeff` is `ℝ`-homogeneous in the function argument. -/
@[simp] theorem clusterCoeff_smul (r : ℝ) (f : PointedConfig S base V → ℝ) (Λ : Finset V) :
    clusterCoeff base (r • f) Λ = r • clusterCoeff base f Λ := funext fun σ ↦ by
  simp only [clusterCoeff_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext; ring
private lemma sum_powerset_cancel_of_mem [DecidableEq V] {Λ : Finset V} {v : V} (hv : v ∈ Λ)
    (F : Finset V → ℝ) (hF : ∀ Δ ∈ (Λ.erase v).powerset, F (insert v Δ) = F Δ) :
    ∑ Δ ∈ Λ.powerset, (-1 : ℝ) ^ (Λ.card - Δ.card) * F Δ = 0 := by
  have hvn := Finset.notMem_erase v Λ
  rw [← Finset.insert_erase hv, Finset.sum_powerset_insert hvn, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun Δ h ↦ ?_; have hle := Finset.card_le_card (Finset.mem_powerset.mp h)
  simp only [Finset.card_insert_of_notMem hvn, hF Δ h,
    Finset.card_insert_of_notMem fun m ↦ hvn (Finset.mem_powerset.mp h m)]
  rw [show (Λ.erase v).card + 1 - Δ.card = ((Λ.erase v).card - Δ.card) + 1 by omega,
    Nat.add_sub_add_right, pow_succ]; ring
private lemma filter_powerset_subset [DecidableEq V] {A B : Finset V} (hAB : A ⊆ B) :
    {Γ ∈ B.powerset | Γ ⊆ A} = A.powerset := by
  ext Γ; simpa [Finset.mem_powerset] using fun h ↦ h.trans hAB
private lemma filter_powerset_superset [DecidableEq V] (A B : Finset V) :
    {C ∈ B.powerset | A ⊆ C} = Finset.Icc A B := by ext C; simp [Finset.mem_Icc, and_comm]
/-- Every cluster coefficient `clusterCoeff base f Λ` is a normalized cylinder function on `Λ`. -/
theorem clusterCoeff_isNormalizedCylinder (f : PointedConfig S base V → ℝ) (Λ : Finset V) :
    IsNormalizedCylinder base Λ (clusterCoeff base f Λ) := by
  classical
  rintro σ ⟨⟨v, hv⟩, hσv⟩; rw [clusterCoeff_def]
  refine sum_powerset_cancel_of_mem hv _ fun Δ _ ↦ congrArg f ?_
  ext x; by_cases hxv : x = v <;> [subst hxv; skip] <;> by_cases hxΔ : x ∈ Δ <;> simp_all
/-- Cluster expansion identity: `f η = ∑ Λ ∈ η.support.powerset, clusterCoeff base f Λ (η|_Λ)`. -/
theorem clusterCoeff_sum_eq (f : PointedConfig S base V → ℝ) (η : PointedConfig S base V) :
    ∑ Λ ∈ η.support.powerset, clusterCoeff base f Λ (η.projFinset Λ) = f η := by
  classical
  have h1 (Λ) (hΛ : Λ ∈ η.support.powerset) : clusterCoeff base f Λ (η.projFinset Λ) =
      ∑ Δ ∈ η.support.powerset,
        if Δ ⊆ Λ then (-1 : ℝ) ^ (Λ.card - Δ.card) * f (η.restrict ↑Δ) else 0 := by
    rw [clusterCoeff_def, extendFinset_projFinset, ← Finset.sum_filter,
      filter_powerset_subset (Finset.mem_powerset.mp hΛ)]; refine Finset.sum_congr rfl fun Δ h ↦ ?_
    rw [restrict_restrict,
      Set.inter_eq_right.mpr (Finset.coe_subset.mpr (Finset.mem_powerset.mp h))]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl fun Δ _ ↦
    show (∑ Λ ∈ η.support.powerset, _) = if Δ = η.support then f (η.restrict ↑η.support) else 0 by
      rw [← Finset.sum_filter, filter_powerset_superset, ← Finset.sum_mul,
        Finset.sum_Icc_neg_one_pow_card_sub_card_left]; split_ifs with h <;> simp [h]]
  simp [Finset.sum_ite_eq' η.support.powerset η.support,
    show η.restrict ↑η.support = η by ext x; by_cases x ∈ η.support <;> simp_all]
/-- Uniqueness of the normalized cylinder cluster expansion on `PointedConfig S base V`. -/
theorem clusterCoeff_unique (f : PointedConfig S base V → ℝ)
    {c : ∀ Λ : Finset V, (↥Λ → S) → ℝ} (hnorm : ∀ Λ, IsNormalizedCylinder base Λ (c Λ))
    (hsum : ∀ η, ∑ Λ ∈ η.support.powerset, c Λ (η.projFinset Λ) = f η) :
    c = clusterCoeff base f := by
  classical
  funext Λ σ; by_cases hbase : ∃ x : ↥Λ, σ x = base
  · rw [hnorm Λ σ hbase, clusterCoeff_isNormalizedCylinder base f Λ σ hbase]
  · push Not at hbase; set η := extendFinset base Λ σ
    have hsupp (Δ) (hΔ : Δ ∈ Λ.powerset) : (η.restrict ↑Δ).support = Δ := by
      ext x; by_cases hx : x ∈ Δ
      · have hxΛ := Finset.mem_powerset.mp hΔ hx; simp [η, hx, hxΛ, hbase ⟨x, hxΛ⟩]
      · simp [hx]
    have h1 (Δ) (hΔ : Δ ∈ Λ.powerset) : (-1 : ℝ) ^ (Λ.card - Δ.card) * f (η.restrict ↑Δ) =
    ∑ Γ ∈ Λ.powerset, if Γ ⊆ Δ then (-1 : ℝ) ^ (Λ.card - Δ.card) * c Γ (η.projFinset Γ) else 0 := by
      rw [← hsum (η.restrict ↑Δ), hsupp Δ hΔ, Finset.mul_sum, ← Finset.sum_filter,
        filter_powerset_subset (Finset.mem_powerset.mp hΔ)]
      exact Finset.sum_congr rfl fun Γ hΓ ↦ congrArg (fun z ↦ _ * c Γ z)
        (funext fun x ↦ by simp [Finset.mem_powerset.mp hΓ x.2])
    rw [clusterCoeff_def, Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl fun Γ _ ↦
      show (∑ Δ ∈ Λ.powerset, _) = if Γ = Λ then c Λ (η.projFinset Λ) else 0 by
        rw [← Finset.sum_filter, filter_powerset_superset, ← Finset.sum_mul,
          Finset.sum_Icc_neg_one_pow_card_sub_card_right]
        by_cases h : Γ = Λ <;> [subst h; skip] <;> simp [*]]
    simp [Finset.sum_ite_eq' Λ.powerset Λ, η]
/-- Configuration truncation linear map `ι^W : C(S^X_*) →ₗ[ℝ] C(S^X_*)` (`f ↦ (η ↦ f(η|_W))`). -/
noncomputable def trunc (W : Set V) :
    (PointedConfig S base V → ℝ) →ₗ[ℝ] (PointedConfig S base V → ℝ) :=
  { toFun f η := f (η.restrict W), map_add' _ _ := rfl, map_smul' _ _ := rfl }
/-- Evaluation of `trunc base W f` at `η`. -/
@[simp] theorem trunc_apply (W : Set V) (f) (η) : trunc base W f η = f (η.restrict W) := rfl
/-- Composition of truncations equals truncation to `W₁ ∩ W₂`. -/
@[simp] theorem trunc_comp_trunc (W₁ W₂ : Set V) (f : PointedConfig S base V → ℝ) :
    trunc base W₁ (trunc base W₂ f) = trunc base (W₁ ∩ W₂) f := by funext η; simp
/-- Cluster expansion of `trunc base W f η` over subsets `Λ ⊆ η.support` contained in `W`. -/
theorem trunc_eq_sum_clusterCoeff (W : Set V) [DecidablePred fun Λ : Finset V ↦ (↑Λ : Set V) ⊆ W]
    (f : PointedConfig S base V → ℝ) (η : PointedConfig S base V) :
    trunc base W f η = ∑ Λ ∈ η.support.powerset.filter (fun Λ : Finset V ↦ (↑Λ : Set V) ⊆ W),
      clusterCoeff base f Λ (η.projFinset Λ) := by
  have hp : (η.restrict W).support.powerset =
      η.support.powerset.filter (fun Λ : Finset V ↦ (↑Λ : Set V) ⊆ W) := by
    ext Λ; rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
    simp only [Finset.subset_iff, PointedConfig.mem_support_restrict, Set.subset_def,
      Finset.mem_coe]
    exact ⟨fun h ↦ ⟨fun _ hx ↦ (h hx).1, fun _ hx ↦ (h hx).2⟩,
      fun ⟨h₁, h₂⟩ _ hx ↦ ⟨h₁ hx, h₂ _ hx⟩⟩
  rw [trunc_apply, ← clusterCoeff_sum_eq base f (η.restrict W), hp]
  exact Finset.sum_congr rfl fun Λ hΛ ↦ congrArg (clusterCoeff base f Λ)
    (funext fun x ↦ restrict_apply_of_mem η ((Finset.mem_filter.mp hΛ).2 x.2))
/-- `f : PointedConfig S base X.V → ℝ` is `R`-uniform if `f_Λ = 0` whenever `¬ X.diam ↑Λ ≤ R`. -/
def IsRUniformFn (X : SymMultigraph.{uV, uE}) (R : ℕ) (f : PointedConfig S base X.V → ℝ) : Prop :=
  ∀ Λ : Finset X.V, ¬ X.diam (↑Λ : Set X.V) ≤ R → clusterCoeff base f Λ = 0
/-- Definitional expansion of `IsRUniformFn`. -/
theorem isRUniformFn_def (X : SymMultigraph.{uV, uE}) (R : ℕ) (f : PointedConfig S base X.V → ℝ) :
  IsRUniformFn base X R f ↔ ∀ Λ : Finset X.V, ¬ X.diam ↑Λ ≤ R → clusterCoeff base f Λ = 0 := Iff.rfl
/-- `f : PointedConfig S base X.V → ℝ` is uniform (`C_unif(S^X)`) if `R`-uniform for some `R`. -/
def IsUniformFn (X : SymMultigraph.{uV, uE}) (f : PointedConfig S base X.V → ℝ) : Prop :=
  ∃ R : ℕ, ∀ Λ : Finset X.V, ¬ X.diam (↑Λ : Set X.V) ≤ R → clusterCoeff base f Λ = 0
/-- Definitional expansion of `IsUniformFn`. -/
theorem isUniformFn_def (X : SymMultigraph.{uV, uE}) (f : PointedConfig S base X.V → ℝ) :
    IsUniformFn base X f ↔ ∃ R : ℕ, ∀ Λ : Finset X.V, ¬ X.diam ↑Λ ≤ R → clusterCoeff base f Λ = 0 :=
  Iff.rfl
/-- `ℝ`-submodule `C_unif(S^X)` of uniform functions on `PointedConfig S base X.V`. -/
def UniformFn (X : SymMultigraph.{uV, uE}) : Submodule ℝ (PointedConfig S base X.V → ℝ) where
  carrier := {f | IsUniformFn base X f}; zero_mem' := ⟨0, fun Λ _ ↦ clusterCoeff_zero base Λ⟩
  add_mem' := fun ⟨R₁, h₁⟩ ⟨R₂, h₂⟩ ↦ ⟨max R₁ R₂, fun Λ hΛ ↦ by
    rw [clusterCoeff_add, h₁ Λ fun h ↦ hΛ (h.trans (by exact_mod_cast le_max_left R₁ R₂)),
      h₂ Λ fun h ↦ hΛ (h.trans (by exact_mod_cast le_max_right R₁ R₂)), add_zero]⟩
  smul_mem' := fun r _ ⟨R, h⟩ ↦ ⟨R, fun Λ hΛ ↦ by rw [clusterCoeff_smul, h Λ hΛ, smul_zero]⟩
/-- Membership in `UniformFn base X`. -/
@[simp] theorem mem_uniformFn {base : S} {X : SymMultigraph.{uV, uE}} {f} :
    f ∈ UniformFn base X ↔ IsUniformFn base X f := Iff.rfl
/-- `ℝ`-submodule `C^0_unif(S^X)` of uniform functions vanishing at `baseConfig`. -/
def UniformFnZero (X : SymMultigraph.{uV, uE}) : Submodule ℝ (PointedConfig S base X.V → ℝ) where
  carrier := {f | f ∈ UniformFn base X ∧ f baseConfig = 0}; zero_mem' := ⟨Submodule.zero_mem _, rfl⟩
  add_mem' := fun ⟨h₁, hz₁⟩ ⟨h₂, hz₂⟩ ↦ ⟨Submodule.add_mem _ h₁ h₂, by simp [hz₁, hz₂]⟩
  smul_mem' := fun r _ ⟨h, hz⟩ ↦ ⟨Submodule.smul_mem _ r h, by simp [hz]⟩
/-- Membership in `UniformFnZero base X`. -/
@[simp] theorem mem_uniformFnZero {base : S} {X : SymMultigraph.{uV, uE}} {f} :
    f ∈ UniformFnZero base X ↔ f ∈ UniformFn base X ∧ f baseConfig = 0 := Iff.rfl
end ClusterAndUniform
section Conserved
open PointedConfig
variable {S : Type u} {V : Type v}
/-- `ξ : S → ℝ` is conserved for `(I, base)` if `ξ base = 0` and `I.phi` preserves two-site sums. -/
def Interaction.IsConserved (I : Interaction S) (base : S) (ξ : S → ℝ) : Prop :=
  ξ base = 0 ∧ ∀ s₁ s₂ : S, ξ (I.phi (s₁, s₂)).1 + ξ (I.phi (s₁, s₂)).2 = ξ s₁ + ξ s₂
/-- Definitional expansion of `Interaction.IsConserved`. -/
theorem Interaction.isConserved_def (I : Interaction S) (base : S) (ξ : S → ℝ) :
    I.IsConserved base ξ ↔
      ξ base = 0 ∧ ∀ s₁ s₂ : S, ξ (I.phi (s₁, s₂)).1 + ξ (I.phi (s₁, s₂)).2 = ξ s₁ + ξ s₂ := Iff.rfl
/-- `ℝ`-submodule `Consv^φ(S)` of conserved quantities of `(I, base)`. -/
def ConservedSubspace (I : Interaction S) (base : S) : Submodule ℝ (S → ℝ) where
  carrier := {ξ | I.IsConserved base ξ}; zero_mem' := ⟨rfl, fun _ _ ↦ rfl⟩
  add_mem' := fun ⟨hb₁, hp₁⟩ ⟨hb₂, hp₂⟩ ↦ ⟨by simp [hb₁, hb₂], fun s₁ s₂ ↦ by
    simp only [Pi.add_apply]; linarith [hp₁ s₁ s₂, hp₂ s₁ s₂]⟩
  smul_mem' := fun r _ ⟨hb, hp⟩ ↦ ⟨by simp [hb], fun s₁ s₂ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; rw [← mul_add, hp s₁ s₂, mul_add]⟩
/-- Membership in `ConservedSubspace I base`. -/
@[simp] theorem mem_conservedSubspace {I : Interaction S} {base : S} {ξ : S → ℝ} :
    ξ ∈ ConservedSubspace I base ↔ I.IsConserved base ξ := Iff.rfl
section Sums
variable {I : Interaction S} (base : S)
/-- Partial sum `∑_{x ∈ W} ξ(η_x)` of `ξ ∈ ConservedSubspace I base` over `W : Set V`. -/
noncomputable def conservedSumOn (W : Set V) (ξ : ConservedSubspace I base)
    (η : PointedConfig S base V) : ℝ := by classical exact ∑ x ∈ η.support.filter (· ∈ W), ξ.1 (η x)
/-- Explicit sum formula for `conservedSumOn` over `η.support` filtered by `W`. -/
theorem conservedSumOn_eq_sum (W : Set V) [DecidablePred (· ∈ W)] (ξ : ConservedSubspace I base)
    (η) : conservedSumOn base W ξ η = ∑ x ∈ η.support.filter (· ∈ W), ξ.1 (η x) := by
  simp only [conservedSumOn]; congr
/-- Global conserved sum `ξ_V(η) = ∑_{x ∈ V} ξ(η_x)` on `PointedConfig S base V`. -/
noncomputable def conservedSum (V : Type v) (ξ : ConservedSubspace I base)
    (η : PointedConfig S base V) : ℝ := ∑ x ∈ η.support, ξ.1 (η x)
/-- Definitional expansion of `conservedSum`. -/
theorem conservedSum_def (V : Type v) (ξ) (η) :
    conservedSum (I := I) base V ξ η = ∑ x ∈ η.support, ξ.1 (η x) := rfl
/-- Every `conservedSum` vanishes on `baseConfig`. -/
@[simp] theorem conservedSum_baseConfig (V : Type v) (ξ : ConservedSubspace I base) :
    conservedSum base V ξ baseConfig = 0 := by simp [conservedSum_def]
private lemma sum_eq_conservedSum_of_support_subset {base : S} (ξ : ConservedSubspace I base)
    (η : PointedConfig S base V) {S₀ : Finset V} (hS₀ : η.support ⊆ S₀) :
    ∑ x ∈ S₀, ξ.1 (η x) = conservedSum base V ξ η :=
  (Finset.sum_subset hS₀ fun _ _ hx ↦ by rw [not_ne_iff.mp (mt mem_support.mpr hx), ξ.2.1]).symm
/-- Every conserved sum `ξ_X` is invariant under pointed configuration transitions `η ↦ η^e`. -/
@[simp] theorem conservedSum_pointedTransition (X : SymMultigraph.{uV, uE})
    (ξ : ConservedSubspace I base) (η : PointedConfig S base X.V) (e : X.E) :
    conservedSum base X.V ξ (I.pointedTransition base X η e) = conservedSum base X.V ξ η := by
  classical
  by_cases hl : X.o e = X.t e
  · rw [show I.pointedTransition base X η e = η by ext x; simp [hl]]
  · set η' := I.pointedTransition base X η e
    set S₀ := insert (X.o e) (insert (X.t e) (η.support ∪ η'.support))
    have hsum (τ : PointedConfig S base X.V) (hτ : τ.support ⊆ S₀) : conservedSum base X.V ξ τ =
        ξ.1 (τ (X.o e)) + (ξ.1 (τ (X.t e)) +
          ∑ x ∈ (S₀.erase (X.o e)).erase (X.t e), ξ.1 (τ x)) := by
      rw [← sum_eq_conservedSum_of_support_subset ξ τ hτ,
        ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _), ← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨Ne.symm hl, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩)]
    have ins : η.support ∪ η'.support ⊆ S₀ :=
      (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
    rw [hsum η' (Finset.subset_union_right.trans ins), hsum η (Finset.subset_union_left.trans ins),
      Finset.sum_congr rfl fun x hx ↦ show ξ.1 (η' x) = ξ.1 (η x) by
        simp [η', (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1]]
    simp only [η', I.coe_pointedTransition, I.transition_apply_o η hl, I.transition_apply_t η hl]
    linarith [ξ.2.2 (η (X.o e)) (η (X.t e))]
/-- Every `conservedSum` belongs to `UniformFnZero base X`. -/
theorem conservedSum_mem_uniformFnZero (X : SymMultigraph.{uV, uE})
    (ξ : ConservedSubspace I base) : conservedSum base X.V ξ ∈ UniformFnZero base X := by
  classical
  refine ⟨⟨0, fun Λ hΛ ↦ funext fun σ ↦ ?_⟩, conservedSum_baseConfig base X.V ξ⟩
  obtain ⟨u, hu, v, hv, huv⟩ : ∃ u ∈ Λ, ∃ v ∈ Λ, u ≠ v := by
    by_contra! h; apply hΛ; rw [SymMultigraph.diam_def]
    simp only [Nat.cast_zero, iSup_le_iff]; intro u hu v hv; simp [h u hu v hv]
  set η₀ := extendFinset base Λ σ; rw [clusterCoeff_def, Finset.sum_congr rfl fun Δ hΔ ↦ by
      rw [← sum_eq_conservedSum_of_support_subset ξ (η₀.restrict ↑Δ) fun x hx ↦
        Finset.mem_powerset.mp hΔ (PointedConfig.mem_support_restrict.mp hx).2, Finset.mul_sum],
    Finset.sum_comm]; refine Finset.sum_eq_zero fun x _ ↦ ?_
  obtain ⟨w, hw, hwx⟩ : ∃ w ∈ Λ, w ≠ x :=
    if hxu : x = u then ⟨v, hv, hxu ▸ huv.symm⟩ else ⟨u, hu, Ne.symm hxu⟩
  refine sum_powerset_cancel_of_mem hw _ fun Δ _ ↦ congrArg ξ.1 ?_
  by_cases hxΔ : x ∈ Δ <;> simp [hxΔ, hwx.symm]
/-- When `V` is nonempty, `ξ ↦ conservedSum base V ξ` is injective on `ConservedSubspace I base`. -/
theorem conservedSum_injective (V : Type v) [Nonempty V] :
    Function.Injective (conservedSum (I := I) base V) := fun ξ₁ ξ₂ h ↦ by
  obtain ⟨x₀⟩ := ‹Nonempty V›; refine Subtype.ext (funext fun s ↦ ?_)
  have hs (ξ : ConservedSubspace I base) : ξ.1 s = conservedSum base V ξ (.single x₀ s) := by
    simpa using sum_eq_conservedSum_of_support_subset ξ (.single x₀ s) (S₀ := {x₀})
      fun y hy ↦ Finset.mem_singleton.mpr (by by_contra hne; simp [hne] at hy)
  rw [hs ξ₁, hs ξ₂, h]
end Sums
section Eval
variable (I : Interaction S)
/-- Canonical evaluation `ξ_W : S^W → Dual ℝ (ConservedSubspace I base)` on a finite `W`. -/
noncomputable def conservedEvalFin (base : S) {W : Type*} [Fintype W] (η : W → S) :
    Module.Dual ℝ (ConservedSubspace I base) :=
  { toFun ξ := ∑ x : W, ξ.1 (η x), map_add' _ _ := by simp [Finset.sum_add_distrib]
    map_smul' _ _ := by simp [Finset.mul_sum] }
/-- Evaluation of `conservedEvalFin`. -/
@[simp] theorem conservedEvalFin_apply (base : S) {W : Type*} [Fintype W] (η : W → S) (ξ) :
    conservedEvalFin I base η ξ = ∑ x : W, ξ.1 (η x) := rfl
/-- `conservedEvalFin` is invariant under precomposition with bijections. -/
@[simp] theorem conservedEvalFin_comp_equiv (base : S) {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (e : W₁ ≃ W₂) (η : W₂ → S) : conservedEvalFin I base (η ∘ e) = conservedEvalFin I base η :=
  LinearMap.ext fun ξ ↦ Equiv.sum_comp e fun x ↦ ξ.1 (η x)
/-- Conserved-quantity evaluation `ξ_W(η) ∈ Dual ℝ (ConservedSubspace I base)` over `W : Set V`. -/
noncomputable def conservedEvalOn {base : S} (W : Set V) (η : PointedConfig S base V) :
    Module.Dual ℝ (ConservedSubspace I base) :=
  { toFun ξ := conservedSumOn base W ξ η, map_smul' _ _ := by simp [conservedSumOn, Finset.mul_sum]
    map_add' _ _ := by simp [conservedSumOn, Finset.sum_add_distrib] }
/-- Evaluation of `conservedEvalOn`. -/
@[simp] theorem conservedEvalOn_apply {base : S} (W : Set V) (η : PointedConfig S base V) (ξ) :
    conservedEvalOn I W η ξ = conservedSumOn base W ξ η := rfl
/-- Global conserved-quantity evaluation `ξ_V : S^V_* → Dual ℝ (ConservedSubspace I base)`. -/
noncomputable def conservedEval {base : S} (η : PointedConfig S base V) :
    Module.Dual ℝ (ConservedSubspace I base) :=
  { toFun ξ := conservedSum base V ξ η, map_smul' _ _ := by simp [conservedSum_def, Finset.mul_sum]
    map_add' _ _ := by simp [conservedSum_def, Finset.sum_add_distrib] }
/-- Evaluation of `conservedEval`. -/
@[simp] theorem conservedEval_apply {base : S} (η : PointedConfig S base V) (ξ) :
    conservedEval I η ξ = conservedSum base V ξ η := rfl
/-- On `Λ : Finset V`, `conservedEvalOn I ↑Λ η` agrees with `conservedEvalFin` on `η|_Λ`. -/
theorem conservedEvalOn_coe_finset {base : S} (Λ : Finset V) (η : PointedConfig S base V) :
    conservedEvalOn I (↑Λ : Set V) η = conservedEvalFin I base (η.projFinset Λ) := by
  let _ : DecidablePred (· ∈ (↑Λ : Set V)) := Classical.decPred _
  ext ξ; rw [conservedEvalOn_apply, conservedSumOn, conservedEvalFin_apply, Finset.univ_eq_attach]
  dsimp only [projFinset]; rw [Finset.sum_attach Λ fun x ↦ ξ.1 (η x)]
  exact Finset.sum_subset (fun _ hx ↦ (Finset.mem_filter.mp hx).2) fun x hx hn ↦ by
    rw [not_ne_iff.mp fun h ↦ hn (Finset.mem_filter.mpr ⟨mem_support.mpr h, hx⟩), ξ.2.1]
variable (base : S)
/-- Image `ℳ_k` of `Fin k → S` under `conservedEvalFin I base`. -/
noncomputable def conservedImageCard (k : ℕ) : Set (Module.Dual ℝ (ConservedSubspace I base)) :=
  Set.range (conservedEvalFin I base : (Fin k → S) → Module.Dual ℝ (ConservedSubspace I base))
/-- Definitional expansion of `conservedImageCard`. -/
theorem conservedImageCard_def (k : ℕ) :
    conservedImageCard I base k = Set.range (conservedEvalFin I base : (Fin k → S) → _) := rfl
/-- `conservedImageCard I base 0` is `{0}`. -/
@[simp] theorem conservedImageCard_zero : conservedImageCard I base 0 = {0} := by
  ext α; refine ⟨fun ⟨η, h⟩ ↦ by rw [← h]; ext; simp, fun h ↦ ⟨Fin.elim0, by rw [h]; ext; simp⟩⟩
/-- On any finite `W`, the image of `W → S` under `conservedEvalFin` equals `ℳ_{Nat.card W}`. -/
theorem range_conservedEvalFin_eq_conservedImageCard (W : Type*) [Fintype W] :
    Set.range (conservedEvalFin I base : (W → S) → _) = conservedImageCard I base (Nat.card W) := by
  let e : W ≃ Fin (Nat.card W) := Finite.equivFin W; ext α
  exact ⟨fun ⟨η, hη⟩ ↦ ⟨η ∘ e.symm, by simpa using hη⟩, fun ⟨σ, hσ⟩ ↦ ⟨σ ∘ e, by simpa using hσ⟩⟩
/-- On `Λ : Finset V`, the image of `↥Λ → S` under `conservedEvalFin` equals `ℳ_{Λ.card}`. -/
theorem range_conservedEvalFin_finset_eq (Λ : Finset V) :
    Set.range (conservedEvalFin I base : (↥Λ → S) → _) = conservedImageCard I base Λ.card := by
  rw [range_conservedEvalFin_eq_conservedImageCard, Nat.card_eq_fintype_card, Fintype.card_coe]
/-- Monotonicity `k₁ ≤ k₂ → ℳ_{k₁} ⊆ ℳ_{k₂}` of `conservedImageCard`. -/
theorem conservedImageCard_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    conservedImageCard I base k₁ ⊆ conservedImageCard I base k₂ :=
  Nat.le_induction Set.Subset.rfl (fun _ _ ih ↦ ih.trans fun _ ⟨η, hη⟩ ↦
    ⟨Fin.cases base η, hη ▸ LinearMap.ext fun ξ ↦ by simp [Fin.sum_univ_succ, ξ.2.1]⟩) k₂ h
/-- Intersection formula `ℳ_{k₁} ∩ ℳ_{k₂} = ℳ_{min k₁ k₂}`. -/
@[simp] theorem conservedImageCard_inter (k₁ k₂ : ℕ) :
    conservedImageCard I base k₁ ∩ conservedImageCard I base k₂ =
      conservedImageCard I base (min k₁ k₂) := by rcases le_total k₁ k₂ with h | h <;>
  [simp [min_eq_left h, conservedImageCard_mono I base h];
   simp [min_eq_right h, conservedImageCard_mono I base h]]
/-- Additive submonoid `ℳ = ⋃_k ℳ_k` of realizable conserved-quantity totals. -/
noncomputable def conservedImageMonoid : AddSubmonoid (Module.Dual ℝ (ConservedSubspace I base)) :=
  { carrier := ⋃ k : ℕ, conservedImageCard I base k, zero_mem' := Set.mem_iUnion.mpr ⟨0, by simp⟩
    add_mem' hα hβ := by
      rcases Set.mem_iUnion.mp hα with ⟨k₁, η₁, rfl⟩; rcases Set.mem_iUnion.mp hβ with ⟨k₂, η₂, rfl⟩
      exact Set.mem_iUnion.mpr ⟨_, Sum.elim η₁ η₂ ∘ finSumFinEquiv.symm, LinearMap.ext fun ξ ↦ by
        rw [conservedEvalFin_comp_equiv, conservedEvalFin_apply, Fintype.sum_sum_type]; rfl⟩ }
/-- Membership in `conservedImageMonoid I base`. -/
@[simp] theorem mem_conservedImageMonoid {I : Interaction S} {base : S}
    {α : Module.Dual ℝ (ConservedSubspace I base)} :
    α ∈ conservedImageMonoid I base ↔ ∃ k : ℕ, α ∈ conservedImageCard I base k := Set.mem_iUnion
/-- On any infinite `V`, `conservedImageMonoid I base` equals `Set.range conservedEval`. -/
theorem coe_conservedImageMonoid_eq_range_conservedEval (V : Type v) [Infinite V] :
    (conservedImageMonoid I base : Set (Module.Dual ℝ (ConservedSubspace I base))) =
      Set.range (conservedEval I : PointedConfig S base V → _) := by
  classical
  ext α; refine ⟨fun hα ↦ ?_, fun ⟨η, hη⟩ ↦ ?_⟩
  · rcases Set.mem_iUnion.mp hα with ⟨k, σ, rfl⟩
    let g : Fin k ↪ V := Fin.valEmbedding.trans (Infinite.natEmbedding V)
    have hs : {v : V | (if h : ∃ i, g i = v then σ h.choose else base) ≠ base} ⊆
        ↑(Finset.univ.map g) := fun v hv ↦ by
      rw [Finset.mem_coe, Finset.mem_map]; by_contra! h
      exact hv (dite_eq_right fun ⟨i, hi⟩ ↦ h i (Finset.mem_univ _) hi)
    let η : PointedConfig S base V := ⟨_, (Finset.univ.map g).finite_toSet.subset hs⟩
    have hs' : η.support ⊆ Finset.univ.map g := fun _ h ↦ Finset.mem_coe.mp (hs (mem_support.mp h))
    refine ⟨η, LinearMap.ext fun ξ ↦ ?_⟩; rw [conservedEval_apply,
      ← sum_eq_conservedSum_of_support_subset ξ η hs', Finset.sum_map, conservedEvalFin_apply]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg ξ.1 ?_; simp only [η]; split_ifs with h
    exacts [congrArg σ (g.injective h.choose_spec), absurd ⟨i, rfl⟩ h]
  · rw [← hη]; refine Set.mem_iUnion.mpr ⟨η.support.card, ?_⟩
    rw [← range_conservedEvalFin_finset_eq I base η.support]
    exact ⟨η.projFinset η.support, LinearMap.ext fun ξ ↦ by
      rw [conservedEvalFin_apply, conservedEval_apply, conservedSum_def, Finset.univ_eq_attach]
      dsimp only [projFinset]; exact Finset.sum_attach η.support fun x ↦ ξ.1 (η x)⟩
end Eval
/-- `(S, φ)` is irreducibly quantified if on every finite locale `Λ`, configurations with equal
conserved-quantity evaluations are joined by a path in `I.configMultigraph Λ`. -/
def Interaction.IsIrreduciblyQuantified (I : Interaction S) (base : S) : Prop :=
  ∀ (Λ : SymMultigraph.{0, 0}), Λ.IsLocale → ∀ (hfin : Λ.IsFinite) (η η' : Λ.V → S),
    (let _ := @Fintype.ofFinite Λ.V hfin.1; conservedEvalFin I base η) =
      (let _ := @Fintype.ofFinite Λ.V hfin.1; conservedEvalFin I base η') →
    Nonempty ((I.configMultigraph Λ).Path η η')
/-- Definitional expansion of `Interaction.IsIrreduciblyQuantified`. -/
theorem Interaction.isIrreduciblyQuantified_def (I : Interaction S) (base : S) :
    I.IsIrreduciblyQuantified base ↔
      ∀ (Λ : SymMultigraph.{0, 0}), Λ.IsLocale → ∀ (hfin : Λ.IsFinite) (η η' : Λ.V → S),
        (let _ := @Fintype.ofFinite Λ.V hfin.1; conservedEvalFin I base η) =
          (let _ := @Fintype.ofFinite Λ.V hfin.1; conservedEvalFin I base η') →
        Nonempty ((I.configMultigraph Λ).Path η η') := Iff.rfl
private def mapSymPath {X : SymMultigraph.{uV, uE}} {Y : SymMultigraph.{0, 0}} (eV : X.V ≃ Y.V)
    (eE : X.E ≃ Y.E) (ho : ∀ e, Y.o (eE e) = eV (X.o e)) (ht : ∀ e, Y.t (eE e) = eV (X.t e)) :
    ∀ {x y : X.V}, X.Path x y → Y.Path (eV x) (eV y)
  | _, _, .nil => .nil
  | _, _, .cons e h₁ h₂ p =>
      .cons (eE e) (by rw [ho, h₁]) (by rw [ht, h₂]) (mapSymPath eV eE ho ht p)
private noncomputable def mapConfigPath (I : Interaction S)
    {X : SymMultigraph.{uV, uE}} {Y : SymMultigraph.{0, 0}} (eV : X.V ≃ Y.V) (eE : X.E ≃ Y.E)
    (ho : ∀ e, Y.o e = eV (X.o (eE.symm e))) (ht : ∀ e, Y.t e = eV (X.t (eE.symm e))) :
    ∀ {σ₁ σ₂ : Y.V → S}, (I.configMultigraph Y).Path σ₁ σ₂ →
      (I.configMultigraph X).Path (σ₁ ∘ eV) (σ₂ ∘ eV)
  | _, _, .nil => .nil
  | _, _, .cons (σ, e) hp₁ hp₂ q => .cons (σ ∘ eV, eE.symm e) (congrArg (· ∘ eV) hp₁) (by
    refine Eq.trans ?_ (congrArg (· ∘ eV) hp₂); funext x
    change (I.transition X (σ ∘ eV) (eE.symm e)) x = (I.transition Y σ e) (eV x)
    by_cases hl : X.o (eE.symm e) = X.t (eE.symm e)
    · simp [Interaction.transition_of_loop, hl, show Y.o e = Y.t e by rw [ho, ht, hl]]
    · have hlY : Y.o e ≠ Y.t e := by rw [ho, ht]; exact eV.injective.ne hl
      by_cases hxo : x = X.o (eE.symm e)
      · subst hxo; rw [I.transition_apply_o _ hl, ← ho, I.transition_apply_o _ hlY]; simp [ho, ht]
      · by_cases hxt : x = X.t (eE.symm e)
        · subst hxt; rw [I.transition_apply_t _ hl, ← ht, I.transition_apply_t _ hlY]; simp [ho, ht]
        · simp [ho, ht, eV.injective.eq_iff, hxo, hxt]) (mapConfigPath I eV eE ho ht q)
/-- Universe-polymorphic elimination of `Interaction.IsIrreduciblyQuantified` for finite locales. -/
theorem Interaction.IsIrreduciblyQuantified.exists_path {I : Interaction S} {base : S}
    (hIQ : I.IsIrreduciblyQuantified base) (Λ : SymMultigraph.{uV, uE})
    (hloc : Λ.IsLocale) (hfin : Λ.IsFinite) (η η' : Λ.V → S)
    (heval : (let _ := @Fintype.ofFinite Λ.V hfin.1; conservedEvalFin I base η) =
      (let _ := @Fintype.ofFinite Λ.V hfin.1; conservedEvalFin I base η')) :
    Nonempty ((I.configMultigraph Λ).Path η η') := by
  have ⟨_, _⟩ := hfin; let eV := Finite.equivFin Λ.V; let eE := Finite.equivFin Λ.E
  let Λ₀ : SymMultigraph.{0, 0} :=
    { V := Fin (Nat.card Λ.V), E := Fin (Nat.card Λ.E)
      o e := eV (Λ.o (eE.symm e)), t e := eV (Λ.t (eE.symm e)), inv e := eE (Λ.inv (eE.symm e))
      inv_inv _ := by simp, o_inv _ := by simp, t_inv _ := by simp }
  have hloc₀ : Λ₀.IsLocale := by
    rw [SymMultigraph.isLocale_def, SymMultigraph.isConnected_def,
      SymMultigraph.isLocallyFinite_def] at hloc ⊢
    refine ⟨⟨let ⟨x₀⟩ := hloc.1.1; ⟨eV x₀⟩, fun x y ↦ ?_⟩, fun _ ↦ Set.toFinite _⟩
    obtain ⟨p⟩ := hloc.1.2 (eV.symm x) (eV.symm y); simpa using
      Nonempty.intro (mapSymPath (Y := Λ₀) eV eE (fun _ ↦ by simp [Λ₀]) (fun _ ↦ by simp [Λ₀]) p)
  have hfin₀ : Λ₀.IsFinite := ⟨inferInstance, inferInstance⟩; let _ := Fintype.ofFinite Λ.V
  obtain ⟨p₀⟩ := hIQ Λ₀ hloc₀ hfin₀ (η ∘ eV.symm) (η' ∘ eV.symm) (by
    rw [Subsingleton.elim (@Fintype.ofFinite Λ₀.V hfin₀.1) inferInstance,
      conservedEvalFin_comp_equiv, conservedEvalFin_comp_equiv]; exact heval)
  simpa [Function.comp_def] using
    Nonempty.intro (mapConfigPath I eV eE (fun _ ↦ rfl) (fun _ ↦ rfl) p₀)
/-- `(S, φ)` is simple if `dim_ℝ Consv^φ(S) = 1` and for every nonzero `ξ ∈ Consv^φ(S)`, the
additive submonoid of `ℝ` generated by `ξ(S)` is isomorphic to `ℕ` or `ℤ`. -/
def Interaction.IsSimple (I : Interaction S) (base : S) : Prop :=
  Module.finrank ℝ (ConservedSubspace I base) = 1 ∧ ∀ ξ ∈ ConservedSubspace I base, ξ ≠ 0 →
    Nonempty (AddSubmonoid.closure (Set.range ξ) ≃+ ℕ) ∨
      Nonempty (AddSubmonoid.closure (Set.range ξ) ≃+ ℤ)
/-- Definitional expansion of `Interaction.IsSimple`. -/
theorem Interaction.isSimple_def (I : Interaction S) (base : S) :
    I.IsSimple base ↔ Module.finrank ℝ (ConservedSubspace I base) = 1 ∧
      ∀ ξ ∈ ConservedSubspace I base, ξ ≠ 0 → Nonempty (AddSubmonoid.closure (Set.range ξ) ≃+ ℕ) ∨
        Nonempty (AddSubmonoid.closure (Set.range ξ) ≃+ ℤ) := Iff.rfl
/-- For any simple interaction, `conservedImageMonoid I base` is isomorphic to `ℕ` or `ℤ`. -/
theorem Interaction.IsSimple.conservedImageMonoid_addEquiv {I : Interaction S} {base : S}
    (h : I.IsSimple base) : Nonempty (conservedImageMonoid I base ≃+ ℕ) ∨
      Nonempty (conservedImageMonoid I base ≃+ ℤ) := by
  obtain ⟨ξ₀, hξ₀, hspan⟩ := (finrank_eq_one_iff' (K := ℝ) (V := ConservedSubspace I base)).mp h.1
  set M := AddSubmonoid.closure (Set.range ξ₀.1); let f : conservedImageMonoid I base →+ M :=
    { toFun := fun ⟨α, hα⟩ ↦ ⟨α ξ₀, by
        rcases Set.mem_iUnion.mp hα with ⟨k, σ, rfl⟩; change (∑ i : Fin k, ξ₀.1 (σ i)) ∈ M
        exact M.sum_mem fun i _ ↦ AddSubmonoid.subset_closure ⟨σ i, rfl⟩⟩
      map_zero' := rfl, map_add' _ _ := rfl }
  have hinj : Function.Injective f := fun _ _ heq ↦ Subtype.ext <| LinearMap.ext fun ξ ↦ by
    obtain ⟨c, rfl⟩ := hspan ξ; simpa [f] using congrArg (fun z : M ↦ c * z.1) heq
  have hsurj : Function.Surjective f := fun y ↦ by
    obtain ⟨x, hx⟩ : ∃ x : conservedImageMonoid I base, (f x).1 = y.1 :=
      AddSubmonoid.closure_induction
        (fun _ ⟨s, hs⟩ ↦ ⟨⟨conservedEvalFin I base (fun _ : Fin 1 ↦ s),
          Set.mem_iUnion.mpr ⟨1, ⟨fun _ ↦ s, rfl⟩⟩⟩, by simp [f, hs]⟩)
        ⟨0, rfl⟩ (fun _ _ _ _ ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ↦
          ⟨x₁ + x₂, by rw [map_add, AddSubmonoid.coe_add, h₁, h₂]⟩) y.2
    exact ⟨x, Subtype.ext hx⟩
  let e₀ := AddEquiv.ofBijective f ⟨hinj, hsurj⟩
  exact (h.2 ξ₀.1 ξ₀.2 fun hz ↦ hξ₀ (Subtype.ext hz)).imp (·.map e₀.trans) (·.map e₀.trans)
end Conserved
/-- The `m`-species exclusion process interaction on `Fin (m + 1)` via `Prod.swap`. -/
def multiSpeciesExclusion (m : ℕ) : Interaction (Fin (m + 1)) := ⟨Prod.swap, fun _ _ ↦ by simp⟩
/-- Two-site map of `multiSpeciesExclusion m`. -/
@[simp] theorem multiSpeciesExclusion_phi (m : ℕ) : (multiSpeciesExclusion m).phi = Prod.swap := rfl
/-- Transition of `multiSpeciesExclusion m` across `e` precomposes with `Equiv.swap`. -/
theorem multiSpeciesExclusion_transition {m : ℕ} (X : SymMultigraph.{uV, uE}) [DecidableEq X.V]
    (σ : X.V → Fin (m + 1)) (e : X.E) :
    (multiSpeciesExclusion m).transition X σ e = σ ∘ Equiv.swap (X.o e) (X.t e) := by
  funext x; by_cases hl : X.o e = X.t e <;> by_cases hxo : x = X.o e <;>
    by_cases hxt : x = X.t e <;> simp_all [Equiv.swap_apply_of_ne_of_ne]
/-- `ξ : Fin (m + 1) → ℝ` is conserved for `(multiSpeciesExclusion m, 0)` iff `ξ 0 = 0`. -/
theorem mem_conservedSubspace_multiSpeciesExclusion {m : ℕ} {ξ : Fin (m + 1) → ℝ} :
    ξ ∈ ConservedSubspace (multiSpeciesExclusion m) 0 ↔ ξ 0 = 0 :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun s₁ s₂ ↦ add_comm (ξ s₂) (ξ s₁)⟩⟩
/-- Dimension of `ConservedSubspace (multiSpeciesExclusion m) 0` equals `m`. -/
@[simp] theorem finrank_conservedSubspace_multiSpeciesExclusion (m : ℕ) :
    Module.finrank ℝ (ConservedSubspace (multiSpeciesExclusion m) 0) = m :=
  let e : ConservedSubspace (multiSpeciesExclusion m) 0 ≃ₗ[ℝ] (Fin m → ℝ) :=
    { toFun ξ i := ξ.1 i.succ, map_add' _ _ := rfl, map_smul' _ _ := rfl
      invFun v := ⟨Fin.cases 0 v, rfl, fun _ _ ↦ add_comm _ _⟩, right_inv _ := funext fun _ ↦ rfl
      left_inv ξ := by ext x; exact Fin.cases ξ.2.1.symm (fun _ ↦ rfl) x }
  e.finrank_eq.trans (Module.finrank_fin_fun ℝ)
private lemma multiSpecies_path_swap {m : ℕ} {Λ : SymMultigraph.{0, 0}} [DecidableEq Λ.V] :
    ∀ {x y : Λ.V}, Λ.Path x y → ∀ σ : Λ.V → Fin (m + 1),
      Nonempty (((multiSpeciesExclusion m).configMultigraph Λ).Path σ (σ ∘ Equiv.swap x y))
  | _, _, .nil, _ => ⟨by simpa using SymMultigraph.Path.nil⟩
  | x, z, .cons e ho ht q, σ =>
      have step (τ : Λ.V → Fin (m + 1)) : Nonempty (((multiSpeciesExclusion m).configMultigraph
          Λ).Path τ (τ ∘ Equiv.swap (Λ.o e) (Λ.t e))) :=
        ⟨.cons (τ, e) rfl (multiSpeciesExclusion_transition Λ τ e) .nil⟩
      if hxz : x = z then by subst hxz; exact ⟨by simpa using SymMultigraph.Path.nil⟩
      else if hxy : x = Λ.t e then by subst hxy; exact multiSpecies_path_swap (ht ▸ q) σ
      else if hyz : Λ.t e = z then by subst hyz; subst ho; exact step σ
      else by
        subst ho; obtain ⟨p₁⟩ := step σ
        obtain ⟨p₂⟩ := multiSpecies_path_swap (ht ▸ q) (σ ∘ Equiv.swap (Λ.o e) (Λ.t e))
        obtain ⟨p₃⟩ := step ((σ ∘ Equiv.swap (Λ.o e) (Λ.t e)) ∘ Equiv.swap (Λ.t e) z)
        have hc : ((σ ∘ Equiv.swap (Λ.o e) (Λ.t e)) ∘ Equiv.swap (Λ.t e) z) ∘
            Equiv.swap (Λ.o e) (Λ.t e) = σ ∘ Equiv.swap (Λ.o e) z := by
          funext w; simp only [Function.comp_apply]; by_cases w = Λ.o e <;> by_cases w = z <;>
            by_cases w = Λ.t e <;> simp_all [Equiv.swap_apply_of_ne_of_ne, Ne.symm]
        exact ⟨hc ▸ (p₁.append (p₂.append p₃))⟩
/-- The `m`-species exclusion process is irreducibly quantified for every `m : ℕ`. -/
theorem isIrreduciblyQuantified_multiSpeciesExclusion (m : ℕ) :
    (multiSpeciesExclusion m).IsIrreduciblyQuantified 0 := by
  classical
  intro Λ hloc hfin η η' h; rw [SymMultigraph.isLocale_def, SymMultigraph.isConnected_def] at hloc
  let _ : Fintype Λ.V := @Fintype.ofFinite Λ.V hfin.1
  let cnt (τ : Λ.V → Fin (m + 1)) (s : Fin (m + 1)) := (Finset.univ.filter (fun z ↦ τ z = s)).card
  have hcnt (s) : cnt η s = cnt η' s := by
    by_cases hs : s = 0
    · subst hs; let δ : ConservedSubspace (multiSpeciesExclusion m) 0 :=
        ⟨fun t ↦ 1 - if t = 0 then 1 else 0, by simp, fun _ _ ↦ add_comm _ _⟩
      simpa [conservedEvalFin_apply, δ, Finset.sum_sub_distrib, cnt] using congrArg (· δ) h
    · let δ : ConservedSubspace (multiSpeciesExclusion m) 0 :=
        ⟨fun t ↦ if t = s then 1 else 0, by simp [Ne.symm hs], fun _ _ ↦ add_comm _ _⟩
      simpa [conservedEvalFin_apply, δ, cnt] using congrArg (· δ) h
  suffices hgo : ∀ k (σ : Λ.V → Fin (m + 1)), (∀ s, cnt σ s = cnt η' s) →
      (Finset.univ.filter (fun z ↦ σ z ≠ η' z)).card = k →
      Nonempty (((multiSpeciesExclusion m).configMultigraph Λ).Path σ η') from hgo _ η hcnt rfl
  intro k; refine Nat.strongRecOn k fun k ih σ hc hk ↦ ?_; by_cases heq : σ = η'
  · subst heq; exact ⟨SymMultigraph.Path.nil⟩
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp heq
    have hns : ¬ (Finset.univ.filter (fun z ↦ σ z = η' x) ⊆
        Finset.univ.filter (fun z ↦ η' z = η' x)) := fun hs ↦
      absurd (hc (η' x)) (ne_of_lt (Finset.card_lt_card (hs.ssubset_of_ne fun he ↦ hx <| by
        have hm : x ∈ Finset.univ.filter (fun z ↦ η' z = η' x) := by simp
        rw [← he] at hm; exact (Finset.mem_filter.mp hm).2)))
    obtain ⟨y, hyσ, hyη⟩ := Finset.not_subset.mp hns; have hyσ' := (Finset.mem_filter.mp hyσ).2
    have hyη' : η' y ≠ η' x := fun h' ↦ hyη (by simp [h'])
    obtain ⟨pxy⟩ := hloc.1.2 x y; obtain ⟨p₁⟩ := multiSpecies_path_swap (m := m) pxy σ
    set σ₁ := σ ∘ Equiv.swap x y
    have hc₁ (t) : cnt σ₁ t = cnt η' t := by
      rw [← hc t]; dsimp only [cnt]; rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.swap x y) fun _ ↦ Iff.rfl)
    have hlt : (Finset.univ.filter (fun z ↦ σ₁ z ≠ η' z)).card < k := hk ▸ Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset fun z hz ↦ by
        rw [Finset.mem_filter] at hz ⊢; refine ⟨Finset.mem_univ _, ?_⟩
        if hzy : z = y then exact hzy ▸ hyσ' ▸ hyη'.symm else if hzx : z = x then exact hzx ▸ hx
        else simpa [σ₁, Equiv.swap_apply_of_ne_of_ne hzx hzy] using hz.2).mpr
        ⟨x, by simp [hx], by simp [σ₁, hyσ']⟩)
    obtain ⟨p₂⟩ := ih _ hlt σ₁ hc₁ rfl; exact ⟨p₁.append p₂⟩
/-- The `1`-species simple exclusion process on `Fin 2`. -/
def simpleExclusion : Interaction (Fin 2) := multiSpeciesExclusion 1
/-- Definitional expansion of `simpleExclusion`. -/
theorem simpleExclusion_def : simpleExclusion = multiSpeciesExclusion 1 := rfl
/-- `simpleExclusion` is a simple interaction (`dim Consv = 1` and value monoid `≃+ ℕ`). -/
theorem isSimple_simpleExclusion : simpleExclusion.IsSimple 0 := by
  refine ⟨finrank_conservedSubspace_multiSpeciesExclusion 1, fun ξ hξ hne ↦ Or.inl ?_⟩
  have hξ0 : ξ 0 = 0 := mem_conservedSubspace_multiSpeciesExclusion.mp hξ; set a := ξ 1
  have ha : a ≠ 0 := fun ha0 ↦ hne (funext fun x ↦
    Fin.cases hξ0 (fun i ↦ by rw [Subsingleton.elim i 0]; exact ha0) x)
  set M := AddSubmonoid.closure (Set.range ξ); let g : ℕ →+ M :=
    { toFun n := ⟨n • a, M.nsmul_mem (AddSubmonoid.subset_closure ⟨1, rfl⟩) n⟩
      map_zero' := Subtype.ext (zero_nsmul a), map_add' m n := Subtype.ext (add_nsmul a m n) }
  have hinj : Function.Injective g := fun m n h ↦ Nat.cast_injective <| mul_right_cancel₀ ha
    (by simpa [g, nsmul_eq_mul] using congrArg Subtype.val h)
  have hsurj : Function.Surjective g := fun y ↦ by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (g n).1 = y.1 := AddSubmonoid.closure_induction
      (fun _ ⟨x, hx⟩ ↦ hx ▸ Fin.cases ⟨0, by simp [g, hξ0]⟩
        (fun i ↦ ⟨1, by rw [Subsingleton.elim i 0]; simp [g, a]⟩) x)
      ⟨0, by simp [g]⟩ (fun _ _ _ _ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ ↦
        ⟨n₁ + n₂, by rw [map_add, AddSubmonoid.coe_add, h₁, h₂]⟩) y.2
    exact ⟨n, Subtype.ext hn⟩
  exact ⟨(AddEquiv.ofBijective g ⟨hinj, hsurj⟩).symm⟩
end Papers.arxiv_2208_14917
