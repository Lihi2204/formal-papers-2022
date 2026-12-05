module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kenichi Bannai and Makiko Sasada, "Varadhan's Decomposition of Shift-Invariant Closed Uniform Forms
for Large Scale Interacting Systems on General Crystal Lattices", arXiv:2208.14917 (v1),
https://arxiv.org/abs/2208.14917v1. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Papers.arxiv_2208_14917.CrystalLattice
public import TauCeti.Combinatorics.Graph.Serre.Cycle.Basis
public import TauCeti.GroupTheory.GraphOfGroups.PathGroup

import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.Balanced
import PaperLib.GroupTheory.GraphOfGroups.Morphism
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.GroupTheory.GraphOfGroups.Rank

/-!
# Maximal Abelian Coverings of Crystals and Fundamental Group Abelianization

Isomorphisms and covering transformations of symmetric multigraphs, $\pi_1(X_0, v_0)$ and
$\pi_1^{\mathrm{ab}}(X_0, v_0) \cong H_1(X_0, \mathbb{Z})$ with the first Betti rank formula,
the maximal abelian covering $X_0^{\mathrm{ab}}$ as a connected simple graph, the universal
property realizing every crystal lattice as a quotient of $X_0^{\mathrm{ab}}$, and the rank-$0$
tree $P_2$ (`\label{subsec: graphs}`, `\label{lem: maximal2}` in `arXiv:2208.14917v1`; note
Example 2.7(ii) and `\label{lem: maximal2}` omit $d > 0$: see
`isEmpty_crystalLattice_p2SeedCrystal`).
-/

public section
universe u v w u' v' w'

namespace Papers.arxiv_2208_14917
open TauCeti Multiplicative Additive

namespace SymMultigraph
/-- An isomorphism between two symmetric directed multigraphs. -/
structure Iso (X : SymMultigraph.{u, v}) (Y : SymMultigraph.{u', v'}) where
  /-- The bijection on vertices. -/
  equivV : X.V ≃ Y.V
  /-- The bijection on directed edges. -/
  equivE : X.E ≃ Y.E
  /-- Compatibility with origin. -/
  map_o : ∀ e, Y.o (equivE e) = equivV (X.o e)
  /-- Compatibility with target. -/
  map_t : ∀ e, Y.t (equivE e) = equivV (X.t e)
  /-- Compatibility with edge inversion. -/
  map_inv : ∀ e, equivE (X.inv e) = Y.inv (equivE e)

namespace Iso
variable {X : SymMultigraph.{u, v}} {Y : SymMultigraph.{u', v'}} {Z : SymMultigraph.{w, w'}}

@[simp, grind =] theorem map_o_apply (φ : X.Iso Y) (e : X.E) :
    Y.o (φ.equivE e) = φ.equivV (X.o e) := φ.map_o e
@[simp, grind =] theorem map_t_apply (φ : X.Iso Y) (e : X.E) :
    Y.t (φ.equivE e) = φ.equivV (X.t e) := φ.map_t e
@[simp, grind =] theorem map_inv_apply (φ : X.Iso Y) (e : X.E) :
    φ.equivE (X.inv e) = Y.inv (φ.equivE e) := φ.map_inv e
/-- Extensionality for symmetric multigraph isomorphisms. -/
@[ext] theorem ext {φ ψ : X.Iso Y} (hV : ∀ x, φ.equivV x = ψ.equivV x)
    (hE : ∀ e, φ.equivE e = ψ.equivE e) : φ = ψ := by
  obtain ⟨_, _, _, _, _⟩ := φ; obtain ⟨_, _, _, _, _⟩ := ψ
  obtain rfl := Equiv.ext hV; obtain rfl := Equiv.ext hE; rfl
/-- The identity isomorphism on a symmetric multigraph. -/
@[expose] def refl (X : SymMultigraph.{u, v}) : X.Iso X :=
  ⟨Equiv.refl X.V, Equiv.refl X.E, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Vertex bijection of `Iso.refl`. -/
@[simp, grind =] theorem refl_equivV (x : X.V) : (Iso.refl X).equivV x = x := rfl
/-- Edge bijection of `Iso.refl`. -/
@[simp, grind =] theorem refl_equivE (e : X.E) : (Iso.refl X).equivE e = e := rfl
/-- The inverse of a multigraph isomorphism. -/
@[expose] def symm (φ : X.Iso Y) : Y.Iso X :=
  ⟨φ.equivV.symm, φ.equivE.symm,
    fun _ ↦ by rw [Equiv.eq_symm_apply, ← φ.map_o, Equiv.apply_symm_apply],
    fun _ ↦ by rw [Equiv.eq_symm_apply, ← φ.map_t, Equiv.apply_symm_apply],
    fun _ ↦ by rw [Equiv.symm_apply_eq, φ.map_inv, Equiv.apply_symm_apply]⟩
/-- Vertex bijection of `Iso.symm`. -/
@[simp, grind =] theorem symm_equivV (φ : X.Iso Y) (y) : φ.symm.equivV y = φ.equivV.symm y := rfl
/-- Edge bijection of `Iso.symm`. -/
@[simp, grind =] theorem symm_equivE (φ : X.Iso Y) (e) : φ.symm.equivE e = φ.equivE.symm e := rfl
/-- Composition of multigraph isomorphisms. -/
@[expose] def trans (φ : X.Iso Y) (ψ : Y.Iso Z) : X.Iso Z :=
  ⟨φ.equivV.trans ψ.equivV, φ.equivE.trans ψ.equivE, fun _ ↦ by simp, fun _ ↦ by simp,
    fun _ ↦ by simp⟩
/-- Vertex bijection of `Iso.trans`. -/
@[simp, grind =] theorem trans_equivV (φ : X.Iso Y) (ψ : Y.Iso Z) (x) :
    (φ.trans ψ).equivV x = ψ.equivV (φ.equivV x) := rfl
/-- Edge bijection of `Iso.trans`. -/
@[simp, grind =] theorem trans_equivE (φ : X.Iso Y) (ψ : Y.Iso Z) (e) :
    (φ.trans ψ).equivE e = ψ.equivE (φ.equivE e) := rfl
/-- The underlying multigraph morphism of an isomorphism. -/
@[expose] def toHom (φ : X.Iso Y) : X.Hom Y := ⟨φ.equivV, φ.equivE, φ.map_o, φ.map_t, φ.map_inv⟩
/-- Vertex map of `Iso.toHom`. -/
@[simp, grind =] theorem toHom_mapV (φ : X.Iso Y) (x : X.V) : φ.toHom.mapV x = φ.equivV x := rfl
/-- Edge map of `Iso.toHom`. -/
@[simp, grind =] theorem toHom_mapE (φ : X.Iso Y) (e : X.E) : φ.toHom.mapE e = φ.equivE e := rfl
/-- Every multigraph isomorphism is a covering morphism. -/
theorem isCovering_toHom (φ : X.Iso Y) : IsCovering φ.toHom :=
  ⟨φ.equivV.surjective, φ.equivE.surjective, fun x ↦ ⟨fun _ he ↦ by simp [mem_outEdges.mp he],
    fun _ _ _ _ h ↦ φ.equivE.injective h, fun e he ↦ ⟨φ.equivE.symm e, by
      rw [mem_outEdges, ← symm_equivE, φ.symm.map_o, symm_equivV]
      exact (congrArg φ.equivV.symm (mem_outEdges.mp he)).trans (φ.equivV.symm_apply_apply x),
      φ.equivE.apply_symm_apply e⟩⟩⟩
/-- Multigraph isomorphisms preserve extended graph distances. -/
@[simp] theorem edist_eq (φ : X.Iso Y) (x y : X.V) :
    Y.edist (φ.equivV x) (φ.equivV y) = X.edist x y :=
  le_antisymm (φ.toHom.edist_le x y)
    (by simpa using φ.symm.toHom.edist_le (φ.equivV x) (φ.equivV y))
private lemma isConnected_of_iso (φ : X.Iso Y) (h : X.IsConnected) : Y.IsConnected :=
  ⟨let ⟨x₀⟩ := h.1; ⟨φ.equivV x₀⟩, fun y₁ y₂ ↦
    let ⟨p⟩ := h.2 (φ.equivV.symm y₁) (φ.equivV.symm y₂); ⟨by simpa using φ.toHom.mapPath p⟩⟩
/-- Multigraph isomorphisms preserve connectedness. -/
theorem isConnected_iff (φ : X.Iso Y) : X.IsConnected ↔ Y.IsConnected :=
  ⟨φ.isConnected_of_iso, φ.symm.isConnected_of_iso⟩
/-- Multigraph isomorphisms preserve local finiteness. -/
theorem isLocallyFinite_iff (φ : X.Iso Y) : X.IsLocallyFinite ↔ Y.IsLocallyFinite :=
  isLocallyFinite_iff_of_isCovering φ.isCovering_toHom
/-- Multigraph isomorphisms preserve strict symmetry. -/
theorem isStrictlySymmetric_iff (φ : X.Iso Y) : X.IsStrictlySymmetric ↔ Y.IsStrictlySymmetric :=
  ⟨fun h e he ↦ h (φ.equivE.symm e) (φ.equivE.injective (by simp [he])),
   fun h e he ↦ h (φ.equivE e) (by rw [← φ.map_inv, he])⟩
private lemma isSimpleGraph_of_iso (φ : X.Iso Y) (h : Y.IsSimpleGraph) : X.IsSimpleGraph :=
  ⟨fun _ _ heq ↦ φ.equivE.injective (h.1 (Prod.ext
      (by dsimp; rw [φ.map_o, φ.map_o]; exact congrArg (φ.equivV ∘ Prod.fst) heq)
      (by dsimp; rw [φ.map_t, φ.map_t]; exact congrArg (φ.equivV ∘ Prod.snd) heq))),
   fun e hl ↦ h.2 (φ.equivE e) (by change Y.o _ = Y.t _; rw [φ.map_o, φ.map_t, hl])⟩
/-- Multigraph isomorphisms preserve the `IsSimpleGraph` property. -/
theorem isSimpleGraph_iff (φ : X.Iso Y) : X.IsSimpleGraph ↔ Y.IsSimpleGraph :=
  ⟨φ.symm.isSimpleGraph_of_iso, φ.isSimpleGraph_of_iso⟩
/-- Multigraph isomorphisms preserve crystals. -/
theorem isCrystal_iff (φ : X.Iso Y) : X.IsCrystal ↔ Y.IsCrystal :=
  and_congr φ.isStrictlySymmetric_iff (and_congr φ.equivV.finite_iff φ.equivE.finite_iff)
end Iso

/-- The subgroup $\mathrm{Aut}(X / Y)$ of automorphisms $\sigma$ of $X$ commuting with $u$. -/
def CoveringAut {X : SymMultigraph.{u, v}} {Y : SymMultigraph.{u', v'}} (u : X.Hom Y) :
    Subgroup X.Aut where
  carrier := {σ : X.Aut | (∀ x, u.mapV (σ • x) = u.mapV x) ∧ (∀ e, u.mapE (σ • e) = u.mapE e)}
  one_mem' := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  mul_mem' hσ hτ := ⟨fun x ↦ by rw [mul_smul, hσ.1, hτ.1], fun e ↦ by rw [mul_smul, hσ.2, hτ.2]⟩
  inv_mem' {σ} hσ := ⟨fun x ↦ by simpa using (hσ.1 (σ⁻¹ • x)).symm,
    fun e ↦ by simpa using (hσ.2 (σ⁻¹ • e)).symm⟩
/-- Membership characterization for `CoveringAut`. -/
@[simp, grind =] theorem mem_coveringAut_iff {X : SymMultigraph.{u, v}} {Y : SymMultigraph.{u', v'}}
    {u : X.Hom Y} {σ : X.Aut} :
    σ ∈ CoveringAut u ↔ (∀ x, u.mapV (σ • x) = u.mapV x) ∧ (∀ e, u.mapE (σ • e) = u.mapE e) :=
  Iff.rfl
private lemma coveringAut_smul_path {X : SymMultigraph.{u, v}} {Y : SymMultigraph.{u', v'}}
    {u : X.Hom Y} (hu : IsCovering u) {σ : X.Aut} (hσ : σ ∈ CoveringAut u) :
    ∀ {x y : X.V}, X.Path x y → σ • x = x → σ • y = y
  | _, _, .nil, hx => hx
  | _, _, .cons e ho ht p, hx => coveringAut_smul_path hu hσ p (by
      rw [← ht, ← Aut.t_smul, (hu.2.2 _).injOn (by rw [mem_outEdges, Aut.o_smul, ho, hx]) ho
        (hσ.2 e)])
/-- On a connected covering, any covering transformation fixing a single vertex equals `1`. -/
theorem coveringAut_eq_one_of_smul_eq {X : SymMultigraph.{u, v}} {Y : SymMultigraph.{u', v'}}
    {u : X.Hom Y} (hc : X.IsConnected) (hu : IsCovering u) {σ : X.Aut} (hσ : σ ∈ CoveringAut u)
    {x₀ : X.V} (hfix : σ • x₀ = x₀) : σ = 1 :=
  let hV : ∀ x, σ • x = x := fun x ↦ coveringAut_smul_path hu hσ (hc.2 x₀ x).some hfix
  Aut.ext hV fun e ↦ (hu.2.2 (X.o e)).injOn
    (by rw [mem_outEdges]; exact (Aut.o_smul σ e).trans (hV (X.o e))) rfl (hσ.2 e)
/-- When $X$ is connected and $G$ acts freely on $X.V$ via $\alpha : G \to \mathrm{Aut}(X)$,
$\alpha$ induces a group isomorphism $G \simeq \mathrm{Aut}(X / (X / G))$. -/
noncomputable def quotientCoveringAutEquiv {X : SymMultigraph.{u, v}} {G : Type w} [Group G]
    {α : G →* X.Aut} (hc : X.IsConnected) (hfree : ∀ (g : G) (x : X.V), α g • x = x → g = 1) :
    G ≃* CoveringAut (X.quotientProj α) :=
  let f : G →* CoveringAut (X.quotientProj α) :=
    ⟨⟨fun g ↦ ⟨α g, X.quotientProj_mapV_smul α g, X.quotientProj_mapE_smul α g⟩,
      Subtype.ext (map_one α)⟩, fun g₁ g₂ ↦ Subtype.ext (map_mul α g₁ g₂)⟩
  MulEquiv.ofBijective f ⟨fun g₁ g₂ h ↦ by
      obtain ⟨x₀⟩ := hc.1
      have h' : α g₁ • x₀ = α g₂ • x₀ := congrArg (fun τ : CoveringAut _ ↦ (τ : X.Aut) • x₀) h
      refine (eq_of_inv_mul_eq_one (hfree (g₂⁻¹ * g₁) x₀ ?_)).symm
      rw [map_mul, map_inv, mul_smul]; change (α g₂)⁻¹ • (α g₁ • x₀) = x₀; rw [h', inv_smul_smul],
    fun ⟨σ, hσ⟩ ↦ by
      obtain ⟨x₀⟩ := hc.1; obtain ⟨g, hg⟩ := (X.quotientProj_mapV_eq_iff α).mp (hσ.1 x₀)
      refine ⟨g, Subtype.ext (eq_of_inv_mul_eq_one (coveringAut_eq_one_of_smul_eq hc
        (X.isCovering_quotientProj α hfree) ((CoveringAut _).mul_mem (f g)⁻¹.2 hσ) (x₀ := x₀) ?_))⟩
      change (α g)⁻¹ • (σ • x₀) = x₀; conv_lhs => rw [← hg]; exact inv_smul_smul (α g) x₀⟩
/-- Translate a path in a strictly symmetric multigraph to a path in its `TauCeti.SerreGraph`. -/
@[expose] def Path.toSerrePath {X : SymMultigraph.{u, v}} (hss : X.IsStrictlySymmetric) :
    ∀ {x y : X.V}, X.Path x y →
      (X.toSerreGraph hss).Path (x : (X.toSerreGraph hss).V) (y : (X.toSerreGraph hss).V)
  | _, _, .nil => Quiver.Path.nil
  | _, _, .cons e ho ht p => let Γ := X.toSerreGraph hss
      (@Quiver.Hom.toPath Γ.V Γ.toQuiver _ _ ⟨e, ho, (X.toSerreGraph_tgt hss e).trans ht⟩).comp
        (p.toSerrePath hss)
private def Path.ofSerrePath {X : SymMultigraph.{u, v}} (hss : X.IsStrictlySymmetric)
    {x : (X.toSerreGraph hss).V} :
    ∀ {y : (X.toSerreGraph hss).V}, (X.toSerreGraph hss).Path x y → X.Path x y
  | _, .nil => Path.nil
  | _, .cons p f => (Path.ofSerrePath hss p).append
      (Path.cons f.1 f.2.1 ((X.toSerreGraph_tgt hss f.1).symm.trans f.2.2) Path.nil)
/-- A strictly symmetric multigraph is connected iff its `TauCeti.SerreGraph` is connected. -/
theorem toSerreGraph_connected {X : SymMultigraph.{u, v}} (hss : X.IsStrictlySymmetric) :
    X.IsConnected ↔ (X.toSerreGraph hss).Connected := by
  rw [isConnected_def, (X.toSerreGraph hss).connected_iff, (X.toSerreGraph hss).preconnected_iff]
  exact and_congr Iff.rfl ⟨fun h a b ↦ ⟨(h a b).some.toSerrePath hss⟩,
    fun h a b ↦ ⟨Path.ofSerrePath hss (h a b).some⟩⟩
end SymMultigraph

/-! ### Fundamental group, abelianization, Hurewicz isomorphism, and Betti rank -/

/-- The fundamental group $\pi_1(X_0, v_0)$ of a strictly symmetric multigraph $X_0$ at $v_0$. -/
@[expose] def CrystalPi1 (X₀ : SymMultigraph.{u, v}) (hss : X₀.IsStrictlySymmetric) (v₀ : X₀.V) :
    Type (max u v) := SerreGraph.PathGroup (X₀.toSerreGraph hss) v₀
/-- Definitional equality for `CrystalPi1`. -/
theorem crystalPi1_def (X₀ : SymMultigraph.{u, v}) (hss : X₀.IsStrictlySymmetric) (v₀ : X₀.V) :
    CrystalPi1 X₀ hss v₀ = SerreGraph.PathGroup (X₀.toSerreGraph hss) v₀ := rfl
/-- Reduced closed paths at `v₀` form a group. -/
noncomputable instance instGroupCrystalPi1 (X₀ : SymMultigraph.{u, v})
    (hss : X₀.IsStrictlySymmetric) (v₀ : X₀.V) : Group (CrystalPi1 X₀ hss v₀) :=
  @SerreGraph.PathGroup.instGroup (X₀.toSerreGraph hss) v₀
/-- `CrystalPi1` is inhabited by `1`. -/
noncomputable instance instInhabitedCrystalPi1 (X₀ : SymMultigraph.{u, v})
    (hss : X₀.IsStrictlySymmetric) (v₀ : X₀.V) : Inhabited (CrystalPi1 X₀ hss v₀) := ⟨1⟩
/-- The maximal abelian quotient $\pi_1^{\mathrm{ab}}(X_0, v_0)$ of $\pi_1(X_0, v_0)$. -/
abbrev CrystalPi1Ab (X₀ : SymMultigraph.{u, v}) (hss : X₀.IsStrictlySymmetric) (v₀ : X₀.V) :
    Type (max u v) := Group.Abelianization (CrystalPi1 X₀ hss v₀)
/-- Definitional equality for `CrystalPi1Ab`. -/
theorem crystalPi1Ab_def (X₀ : SymMultigraph.{u, v}) (hss : X₀.IsStrictlySymmetric) (v₀ : X₀.V) :
    CrystalPi1Ab X₀ hss v₀ = Group.Abelianization (CrystalPi1 X₀ hss v₀) := rfl

private noncomputable def freeAbLinEquiv (α : Type*) :
    Additive (Group.Abelianization (FreeGroup α)) ≃ₗ[ℤ] (α →₀ ℤ) :=
  let φ := (MonoidHom.toAdditive (Group.Abelianization.lift
    (FreeGroup.lift fun a : α ↦ ofAdd (Finsupp.single a 1)))).toIntLinearMap
  let ψ : (α →₀ ℤ) →ₗ[ℤ] Additive (Group.Abelianization (FreeGroup α)) :=
    Finsupp.linearCombination ℤ fun a : α ↦ ofMul (Group.Abelianization.of (FreeGroup.of a))
  LinearEquiv.ofLinearMap φ ψ (Finsupp.lhom_ext' fun a ↦ LinearMap.ext_ring (by
    change toAdd (Group.Abelianization.lift _ (toMul (ψ (Finsupp.single a 1)))) = _
    simp [ψ, Finsupp.linearCombination_single]))
    (LinearMap.toAddMonoidHom_injective (MonoidHom.toAdditive.symm.injective
      (Group.Abelianization.hom_ext _ _ (FreeGroup.ext_hom _ _ fun a ↦ by
        change toMul (ψ (toAdd (Group.Abelianization.lift _
          (Group.Abelianization.of (FreeGroup.of a))))) = _
        simp [ψ, Finsupp.linearCombination_single]))))

section Pi1Props
variable {X₀ : SymMultigraph.{u, v}} (hss : X₀.IsStrictlySymmetric)
private noncomputable def crystalPi1AbFreeEquiv (v₀ : X₀.V)
    (T : (X₀.toSerreGraph hss).SpanningTree) {O : Set (X₀.toSerreGraph hss).E}
    (hO : (X₀.toSerreGraph hss).IsOrientation O) :
    Additive (CrystalPi1Ab X₀ hss v₀) ≃ₗ[ℤ] (↥(O \ T.darts) →₀ ℤ) :=
  let pEq : CrystalPi1 X₀ hss v₀ ≃* FreeGroup ↥(O \ T.darts) :=
    T.pathGroupEquivFreeGroup (v₀ : (X₀.toSerreGraph hss).V) hO
  (MulEquiv.toAdditive pEq.abelianizationCongr).toIntLinearEquiv.trans (freeAbLinEquiv _)
private lemma crystalPi1AbFreeEquiv_loop (v₀ : X₀.V) (T : (X₀.toSerreGraph hss).SpanningTree)
    {O : Set (X₀.toSerreGraph hss).E} (hO : (X₀.toSerreGraph hss).IsOrientation O)
    (z : ↥(O \ T.darts)) : crystalPi1AbFreeEquiv hss v₀ T hO (ofMul (Group.Abelianization.of
      (G := CrystalPi1 X₀ hss v₀) (T.loop (v₀ : (X₀.toSerreGraph hss).V) z.1))) =
      Finsupp.single z 1 := by
  dsimp only [crystalPi1AbFreeEquiv]; rw [LinearEquiv.trans_apply]
  change freeAbLinEquiv _ (ofMul (Group.Abelianization.of (T.pathGroupEquivFreeGroup
    (v₀ : (X₀.toSerreGraph hss).V) hO (T.loop (v₀ : (X₀.toSerreGraph hss).V) z.1)))) = _
  rw [T.pathGroupEquivFreeGroup_loop (v₀ : (X₀.toSerreGraph hss).V) hO z]
  dsimp only [freeAbLinEquiv]
  change toAdd (Group.Abelianization.lift (FreeGroup.lift fun a : ↥(O \ T.darts) ↦
    ofAdd (Finsupp.single a 1)) (Group.Abelianization.of (FreeGroup.of z))) = _
  rw [Group.Abelianization.lift_apply_of, FreeGroup.lift_apply_of, toAdd_ofAdd]
/-- For a connected finite strictly symmetric multigraph, $\pi_1^{\mathrm{ab}}(X_0, v_0)$ is
finitely generated. -/
theorem crystalPi1Ab_fg (hc : X₀.IsConnected) (hf : X₀.IsFinite) (v₀ : X₀.V) :
    Group.FG (CrystalPi1Ab X₀ hss v₀) := by
  let Γ := X₀.toSerreGraph hss; have hFE : Finite Γ.E := hf.2
  obtain ⟨O, hO⟩ := Γ.exists_isOrientation
  obtain ⟨T⟩ := Γ.exists_spanningTree ((SymMultigraph.toSerreGraph_connected hss).mp hc)
  have hFG : Group.FG (CrystalPi1 X₀ hss v₀) := (T.fg_pathGroup_iff (v₀ : Γ.V) hO).mpr
    (Finite.of_injective (Subtype.val : ↥(O \ T.darts) → Γ.E) Subtype.val_injective)
  exact Group.fg_of_surjective (f := Group.Abelianization.of (G := CrystalPi1 X₀ hss v₀))
    fun x ↦ Quotient.inductionOn x fun g ↦ ⟨g, rfl⟩
/-- For any connected strictly symmetric multigraph $X_0$, the additive group of
$\pi_1^{\mathrm{ab}}(X_0, v_0)$ is a free $\mathbb{Z}$-module. -/
theorem crystalPi1Ab_moduleFree (hc : X₀.IsConnected) (v₀ : X₀.V) :
    Module.Free ℤ (Additive (CrystalPi1Ab X₀ hss v₀)) := by
  obtain ⟨O, hO⟩ := (X₀.toSerreGraph hss).exists_isOrientation; obtain ⟨T⟩ :=
    (X₀.toSerreGraph hss).exists_spanningTree ((SymMultigraph.toSerreGraph_connected hss).mp hc)
  exact Module.Free.of_equiv (crystalPi1AbFreeEquiv hss v₀ T hO).symm

private noncomputable def dartChain {Γ : SerreGraph.{u, v}} {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (e : Γ.E) : O →₀ ℤ := by
  classical exact if he : e ∈ O then Finsupp.single ⟨e, he⟩ 1
    else -Finsupp.single ⟨Γ.rev e, (hO.mem_rev_iff Γ e).mpr he⟩ 1
private lemma dartChain_gain {Γ : SerreGraph.{u, v}} {O : Set Γ.E} (hO : Γ.IsOrientation O) :
    Γ.IsGainAssignment (fun e ↦ ofAdd (dartChain hO e)) := fun e ↦ by
  classical rw [← ofAdd_neg]; refine congrArg ofAdd ?_
  by_cases he : e ∈ O <;>
    simp [dartChain, he, hO.rev_notMem_of_mem Γ e, (hO.mem_rev_iff Γ e).mpr, Γ.rev_rev]
private lemma boundary_pathGain_dartChain {Γ : SerreGraph.{u, v}} {O : Set Γ.E}
    (hO : Γ.IsOrientation O) {a b : Γ.V} (p : Γ.Path a b) :
    Γ.incidenceBoundary O ℤ (toAdd (Γ.pathGain (fun e ↦ ofAdd (dartChain hO e)) p)) =
      Finsupp.single b 1 - Finsupp.single a 1 := by
  classical induction p with
  | nil => simp
  | cons p f ih =>
    rw [Γ.pathGain_cons, toAdd_mul, toAdd_ofAdd, map_add, ih]
    have hd : Γ.incidenceBoundary O ℤ (dartChain hO f.1) =
        Finsupp.single (Γ.tgt f.1) 1 - Finsupp.single (Γ.src f.1) 1 := by
      by_cases he : f.1 ∈ O <;> simp [dartChain, he, Γ.incidenceBoundary_single, neg_sub]
    rw [hd, f.2.1, f.2.2, sub_add_sub_cancel']
private lemma pathGain_tree_chord {Γ : SerreGraph.{u, v}} (T : Γ.SpanningTree) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) {a b : Γ.V} (p : Γ.Path a b)
    (hp : ∀ d ∈ SerreGraph.Path.darts Γ p, d ∈ T.darts) (z : ↥(O \ T.darts)) :
    (toAdd (Γ.pathGain (fun e ↦ ofAdd (dartChain hO e)) p)) ⟨z.1, z.2.1⟩ = 0 := by
  classical induction p with
  | nil => simp
  | cons p f ih =>
    rw [Γ.pathGain_cons, toAdd_mul, toAdd_ofAdd, Finsupp.add_apply,
      ih (fun d hd ↦ hp d (by simp [hd])), zero_add]; have hfT := hp f.1 (by simp)
    by_cases hfO : f.1 ∈ O
    · simp [dartChain, hfO, show (⟨f.1, hfO⟩ : ↥O) ≠ ⟨z.1, z.2.1⟩ from
        fun h ↦ z.2.2 (congrArg Subtype.val h ▸ hfT)]
    · simp [dartChain, hfO, show (⟨Γ.rev f.1, (hO.mem_rev_iff Γ f.1).mpr hfO⟩ : ↥O) ≠ ⟨z.1, z.2.1⟩
        from fun h ↦ z.2.2 (congrArg Subtype.val h ▸ T.rev_mem f.1 hfT)]
/-- Canonical Hurewicz $\mathbb{Z}$-linear isomorphism between the additive maximal abelian
fundamental group $\pi_1^{\mathrm{ab}}(X_0, v_0)$ and the integral cycle lattice
$H_1(X_0, \mathbb{Z})$ for any orientation $O$. -/
noncomputable def crystalHurewiczEquiv (hc : X₀.IsConnected) (v₀ : X₀.V)
    {O : Set (X₀.toSerreGraph hss).E} (hO : (X₀.toSerreGraph hss).IsOrientation O) :
    Additive (CrystalPi1Ab X₀ hss v₀) ≃ₗ[ℤ] (X₀.toSerreGraph hss).cycleLattice O := by
  classical
  let Γ := X₀.toSerreGraph hss; let v₀' : Γ.V := v₀; let ψ e := ofAdd (dartChain hO e)
  have hψ : Γ.IsGainAssignment ψ := dartChain_gain hO; let rawHom := hψ.pathGroupHom v₀'
  have hmem : ∀ p, toAdd (rawHom p) ∈ (Γ.incidenceBoundary O ℤ).ker := fun p ↦ by
    rw [LinearMap.mem_ker, hψ.pathGroupHom_apply, boundary_pathGain_dartChain hO, sub_self]
  let πHom : CrystalPi1 X₀ hss v₀ →* Multiplicative (Γ.incidenceBoundary O ℤ).ker :=
    ⟨⟨fun p ↦ ofAdd ⟨toAdd (rawHom p), hmem p⟩, toAdd.injective (Subtype.ext
        (by change toAdd (rawHom 1) = 0; rw [map_one, toAdd_one]))⟩,
      fun p q ↦ toAdd.injective (Subtype.ext ((congrArg toAdd (rawHom.map_mul p q)).trans
        (toAdd_mul _ _)))⟩
  let linMap : Additive (CrystalPi1Ab X₀ hss v₀) →ₗ[ℤ] (Γ.incidenceBoundary O ℤ).ker :=
    (MonoidHom.toAdditive (Group.Abelianization.lift (G :=
      CrystalPi1 X₀ hss v₀) πHom)).toIntLinearMap
  let T := (Γ.exists_spanningTree ((SymMultigraph.toSerreGraph_connected hss).mp hc)).some
  let eqFree := crystalPi1AbFreeEquiv hss v₀ T hO
  let chordRes := Γ.cycleChordCoordinates O T.darts ℤ
  have hcomp : chordRes.comp linMap = eqFree.toLinearMap := by
    have hs : (chordRes.comp linMap).comp eqFree.symm.toLinearMap = LinearMap.id := by
      refine Finsupp.lhom_ext' fun z ↦ LinearMap.ext_ring ?_
      have hz := eqFree.symm_apply_eq.mpr (crystalPi1AbFreeEquiv_loop hss v₀ T hO z).symm
      ext w; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply,
        Finsupp.lsingle_apply]; rw [hz]; dsimp only [chordRes, linMap, πHom, rawHom]
      rw [Γ.cycleChordCoordinates_apply]
      change (toAdd (hψ.pathGroupHom v₀' (T.loop v₀' z.1))) ⟨w.1, w.2.1⟩ = Finsupp.single z 1 w
      rw [T.loop_def, hψ.pathGroupHom_ofPath, Γ.pathGain_comp, Γ.pathGain_cons, SerreGraph.dart_val,
        toAdd_mul, toAdd_mul, toAdd_ofAdd, Finsupp.add_apply, Finsupp.add_apply,
        pathGain_tree_chord T hO _ (fun _ ↦ T.mem_of_mem_darts_path) w,
        pathGain_tree_chord T hO _ (fun _ ↦ T.mem_of_mem_darts_path) w, zero_add, add_zero]
      simp only [dartChain, z.2.1, ↓reduceDIte, Finsupp.single_apply]; congr 1
      exact propext ⟨fun h ↦ Subtype.ext (congrArg (Subtype.val : ↥O → Γ.E) h),
        fun h ↦ Subtype.ext (congrArg (Subtype.val : ↥(O \ T.darts) → Γ.E) h)⟩
    exact LinearMap.ext fun x ↦ (congrArg (fun u ↦ chordRes (linMap u))
      (eqFree.symm_apply_apply x)).symm.trans (DFunLike.congr_fun hs (eqFree x))
  have hchord_inj : Function.Injective chordRes := by
    rw [injective_iff_map_eq_zero]; intro c hc0; apply Subtype.ext
    let pot (x : Γ.V) : O →₀ ℤ := toAdd (Γ.pathGain ψ (T.path v₀' x))
    let P : (Γ.V →₀ ℤ) →ₗ[ℤ] (O →₀ ℤ) := Finsupp.linearCombination ℤ pot
    have hd (f : ↥O) (hfT : f.1 ∈ T.darts) :
        pot (Γ.tgt f.1) - pot (Γ.src f.1) = Finsupp.single f 1 := by
      have hsw := congrArg toAdd (hψ.switchGain_treePotential_eq_one_of_mem T v₀' hfT)
      rw [SerreGraph.switchGain_apply, SerreGraph.treePotential_apply,
        SerreGraph.treePotential_apply, inv_inv, toAdd_mul, toAdd_mul, toAdd_inv, toAdd_one] at hsw
      have hdf : toAdd (ψ f.1) = Finsupp.single f 1 := by
        dsimp only [ψ, dartChain]; rw [toAdd_ofAdd, dite_eq_left_of_eq_true (eq_true f.2)]
      rw [hdf] at hsw; exact eq_of_sub_eq_zero ((by abel :
        pot (Γ.tgt f.1) - pot (Γ.src f.1) - Finsupp.single f 1 =
          -(pot (Γ.src f.1) + Finsupp.single f 1 + -pot (Γ.tgt f.1))).trans (by rw [hsw, neg_zero]))
    have hPc : P (Γ.incidenceBoundary O ℤ c.1) = c.1 := by
      rw [← Finsupp.sum_single c.1, map_finsuppSum, map_finsuppSum]
      refine Finset.sum_congr rfl fun f hf ↦ ?_
      have hfT : f.1 ∈ T.darts := by_contra fun hn ↦ Finsupp.mem_support_iff.mp hf
        ((Γ.cycleChordCoordinates_apply c ⟨f.1, f.2, hn⟩).symm.trans
          (by rw [show Γ.cycleChordCoordinates O T.darts ℤ = chordRes from rfl, hc0]; rfl))
      simp only [P, Γ.incidenceBoundary_single, map_zsmul, map_sub,
        Finsupp.linearCombination_single, one_smul, hd f hfT, Finsupp.smul_single, smul_eq_mul,
        mul_one]
    rw [← hPc, LinearMap.mem_ker.mp c.2, map_zero]; rfl
  have hbij : Function.Bijective (chordRes ∘ linMap) := by
    change Function.Bijective (chordRes.comp linMap); rw [hcomp]; exact eqFree.bijective
  exact (LinearEquiv.ofBijective linMap ⟨hbij.1.of_comp, fun y ↦
    let ⟨x, hx⟩ := hbij.2 (chordRes y); ⟨x, hchord_inj hx⟩⟩).trans
    (LinearEquiv.ofEq (Γ.incidenceBoundary O ℤ).ker (Γ.cycleLattice O) Γ.cycleLattice_def.symm)
/-- Every orientation $O$ of a strictly symmetric multigraph satisfies $2|O| = |E|$. -/
theorem two_mul_card_orientation {O : Set (X₀.toSerreGraph hss).E}
    (hO : (X₀.toSerreGraph hss).IsOrientation O) : 2 * Nat.card O = Nat.card X₀.E := by
  classical
  let eSum : (↥O ⊕ ↥O) ≃ X₀.E :=
    (Equiv.sumCongr (Equiv.refl ↥O) hO.revEquivCompl).trans (Equiv.Set.sumCompl O)
  rw [← Nat.card_congr eSum]
  by_cases hOFin : Finite ↥O
  · let ft := Fintype.ofFinite ↥O; let ftS := @instFintypeSum ↥O ↥O ft ft
    rw [@Nat.card_eq_fintype_card (↥O ⊕ ↥O) ftS, @Fintype.card_sum ↥O ↥O ft ft,
      @Nat.card_eq_fintype_card ↥O ft, two_mul]
  · have hInfO := not_finite_iff_infinite.mp hOFin
    rw [@Nat.card_eq_zero_of_infinite ↥O hInfO, @Nat.card_eq_zero_of_infinite (↥O ⊕ ↥O)
      (Infinite.of_injective Sum.inl Sum.inl_injective), mul_zero]
private lemma card_cc_supportGraph (hc : X₀.IsConnected) {O : Set (X₀.toSerreGraph hss).E}
    (hO : (X₀.toSerreGraph hss).IsOrientation O) :
    Nat.card ((X₀.toSerreGraph hss).supportGraph O).ConnectedComponent = 1 := by
  let Γ := X₀.toSerreGraph hss
  have hpre : (Γ.supportGraph O).Preconnected := fun x y ↦ by
    obtain ⟨p⟩ := hc.2 x y; induction p with
    | nil => exact .refl _
    | @cons a b _ e ho ht _ ih =>
      by_cases hab : (a : Γ.V) = (b : Γ.V)
      · exact hab ▸ ih
      · refine (SimpleGraph.Adj.reachable ((Γ.supportGraph_adj O a b).mpr ?_)).trans ih
        by_cases heO : e ∈ O
        · exact ⟨hab, Or.inl ⟨e, heO, ho, (X₀.toSerreGraph_tgt hss e).trans ht⟩⟩
        · exact ⟨hab, Or.inr ⟨Γ.rev e, (hO.mem_rev_iff Γ e).mpr heO,
            (Γ.src_rev e).trans ((X₀.toSerreGraph_tgt hss e).trans ht), (Γ.tgt_rev e).trans ho⟩⟩
  have hne : Nonempty (Γ.supportGraph O).ConnectedComponent :=
    SimpleGraph.nonempty_connectedComponent_iff.mpr hc.1
  have hsub := SimpleGraph.subsingleton_connectedComponent_iff.mpr hpre
  let uCC : Unique (Γ.supportGraph O).ConnectedComponent :=
    uniqueOfSubsingleton Classical.ofNonempty
  exact Nat.card_unique
/-- First Betti rank formula for a connected crystal:
$2\,\mathrm{rank}\,\pi_1^{\mathrm{ab}}(X_0) + 2|V_0| = 2 + |E_0|$. -/
theorem two_mul_finrank_crystalPi1Ab_add_two_mul_card_V (hc : X₀.IsConnected) (hf : X₀.IsFinite)
    (v₀ : X₀.V) : 2 * Module.finrank ℤ (Additive (CrystalPi1Ab X₀ hss v₀)) + 2 * Nat.card X₀.V =
      2 + Nat.card X₀.E := by
  let Γ := X₀.toSerreGraph hss; obtain ⟨O, hO⟩ := Γ.exists_isOrientation
  have hFV : Finite Γ.V := hf.1; have hFE : Finite Γ.E := hf.2
  have hFO : Finite O := (Set.toFinite O).to_subtype
  have h1 : Module.finrank ℤ (Γ.incidenceBoundary O ℤ).ker + Nat.card X₀.V =
      Nat.card O + Nat.card (Γ.supportGraph O).ConnectedComponent :=
    Γ.finrank_ker_incidenceBoundary_add_card (O := O) (R := ℤ)
  rw [card_cc_supportGraph hss hc hO, ← (LinearEquiv.ofEq (Γ.cycleLattice O)
    (Γ.incidenceBoundary O ℤ).ker Γ.cycleLattice_def).finrank_eq,
    ← (crystalHurewiczEquiv hss hc v₀ hO).finrank_eq] at h1
  have h2 := two_mul_card_orientation hss hO; omega
/-- Real-valued first Betti rank formula $d = 1 - |V_0| + \frac{1}{2}|E_0|$ for a connected
crystal. -/
theorem finrank_crystalPi1Ab_real (hc : X₀.IsConnected) (hf : X₀.IsFinite) (v₀ : X₀.V) :
    (Module.finrank ℤ (Additive (CrystalPi1Ab X₀ hss v₀)) : ℝ) =
      1 - (Nat.card X₀.V : ℝ) + (Nat.card X₀.E : ℝ) / 2 := by
  have hR := congrArg (Nat.cast : ℕ → ℝ)
    (two_mul_finrank_crystalPi1Ab_add_two_mul_card_V hss hc hf v₀); push_cast at hR; linarith
/-- For a connected crystal, $\mathrm{rank}\,\pi_1^{\mathrm{ab}}(X_0) > 0$ iff
$2|V_0| < 2 + |E_0|$. -/
theorem finrank_crystalPi1Ab_pos_iff (hc : X₀.IsConnected) (hf : X₀.IsFinite) (v₀ : X₀.V) :
    0 < Module.finrank ℤ (Additive (CrystalPi1Ab X₀ hss v₀)) ↔
      2 * Nat.card X₀.V < 2 + Nat.card X₀.E := by
  have := two_mul_finrank_crystalPi1Ab_add_two_mul_card_V hss hc hf v₀; omega
end Pi1Props

/-! ### Maximal abelian covering $\mathcal{X}_0^{\mathrm{ab}}$ -/

section MaximalAbelian
variable (X₀ : SymMultigraph.{u, v}) (hss : X₀.IsStrictlySymmetric) (hc : X₀.IsConnected)
  (v₀ : X₀.V)
/-- Chosen spanning tree of the Serre graph of a connected strictly symmetric multigraph. -/
noncomputable def maximalAbelianTree : (X₀.toSerreGraph hss).SpanningTree :=
  ((X₀.toSerreGraph hss).exists_spanningTree
    ((SymMultigraph.toSerreGraph_connected hss).mp hc)).some
/-- Abelianized based tree-loop weight of a directed edge in $\pi_1^{\mathrm{ab}}(X_0, v_0)$. -/
@[expose] noncomputable def maximalAbelianWeight (e : X₀.E) : CrystalPi1Ab X₀ hss v₀ :=
  Group.Abelianization.of (G := CrystalPi1 X₀ hss v₀) ((maximalAbelianTree X₀ hss hc).loop v₀ e)
/-- Definitional expansion of `maximalAbelianWeight`. -/
theorem maximalAbelianWeight_def (e : X₀.E) : maximalAbelianWeight X₀ hss hc v₀ e =
    Group.Abelianization.of (G :=
      CrystalPi1 X₀ hss v₀) ((maximalAbelianTree X₀ hss hc).loop v₀ e) := rfl
/-- Inversion rule for `maximalAbelianWeight`. -/
@[simp, grind =] theorem maximalAbelianWeight_inv (e : X₀.E) :
    maximalAbelianWeight X₀ hss hc v₀ (X₀.inv e) = (maximalAbelianWeight X₀ hss hc v₀ e)⁻¹ :=
  (congrArg (Group.Abelianization.of (G := CrystalPi1 X₀ hss v₀))
    ((maximalAbelianTree X₀ hss hc).loop_rev (v₀ : (X₀.toSerreGraph hss).V) e)).trans
    ((Group.Abelianization.of (G := CrystalPi1 X₀ hss v₀)).map_inv _)
/-- Edges in the chosen spanning tree have trivial `maximalAbelianWeight`. -/
theorem maximalAbelianWeight_eq_one_of_mem {X₀ : SymMultigraph.{u, v}}
    {hss : X₀.IsStrictlySymmetric} {hc : X₀.IsConnected} {v₀ : X₀.V} {e : X₀.E}
    (he : e ∈ (maximalAbelianTree X₀ hss hc).darts) : maximalAbelianWeight X₀ hss hc v₀ e = 1 := by
  rw [maximalAbelianWeight_def, ← map_one (Group.Abelianization.of (G := CrystalPi1 X₀ hss v₀))]
  exact congrArg _ ((maximalAbelianTree X₀ hss hc).loop_eq_one (v₀ : (X₀.toSerreGraph hss).V) he)

/-- The maximal abelian covering $X_0^{\mathrm{ab}}$ of $X_0$ based at $v_0$. -/
@[expose] noncomputable def maximalAbelianCover : SymMultigraph.{max u v, max u v} where
  V := X₀.V × CrystalPi1Ab X₀ hss v₀; E := X₀.E × CrystalPi1Ab X₀ hss v₀
  o p := (X₀.o p.1, p.2); t p := (X₀.t p.1, p.2 * maximalAbelianWeight X₀ hss hc v₀ p.1)
  inv p := (X₀.inv p.1, p.2 * maximalAbelianWeight X₀ hss hc v₀ p.1)
  inv_inv p := Prod.ext (X₀.inv_inv p.1) (by simp)
  o_inv p := Prod.ext (X₀.o_inv p.1) rfl; t_inv p := Prod.ext (X₀.t_inv p.1) (by simp)
/-- Vertex type of `maximalAbelianCover`. -/
@[simp, grind =] theorem maximalAbelianCover_V :
    (maximalAbelianCover X₀ hss hc v₀).V = (X₀.V × CrystalPi1Ab X₀ hss v₀) := rfl
/-- Edge type of `maximalAbelianCover`. -/
@[simp, grind =] theorem maximalAbelianCover_E :
    (maximalAbelianCover X₀ hss hc v₀).E = (X₀.E × CrystalPi1Ab X₀ hss v₀) := rfl
/-- Origin map of `maximalAbelianCover`. -/
@[simp, grind =] theorem maximalAbelianCover_o (p) :
    (maximalAbelianCover X₀ hss hc v₀).o p = (X₀.o p.1, p.2) := rfl
/-- Target map of `maximalAbelianCover`. -/
@[simp, grind =] theorem maximalAbelianCover_t (p) : (maximalAbelianCover X₀ hss hc v₀).t p =
    (X₀.t p.1, p.2 * maximalAbelianWeight X₀ hss hc v₀ p.1) := rfl
/-- Edge inversion of `maximalAbelianCover`. -/
@[simp, grind =] theorem maximalAbelianCover_inv (p) : (maximalAbelianCover X₀ hss hc v₀).inv p =
    (X₀.inv p.1, p.2 * maximalAbelianWeight X₀ hss hc v₀ p.1) := rfl

/-- Free left translation action of $\pi_1^{\mathrm{ab}}(X_0, v_0)$ on `maximalAbelianCover`. -/
@[expose] noncomputable def maximalAbelianAction :
    CrystalPi1Ab X₀ hss v₀ →* (maximalAbelianCover X₀ hss hc v₀).Aut where
  toFun h :=
    { equivV := ⟨fun p ↦ (p.1, h * p.2), fun p ↦ (p.1, h⁻¹ * p.2),
        fun ⟨_, g⟩ ↦ Prod.ext rfl (inv_mul_cancel_left h g),
        fun ⟨_, g⟩ ↦ Prod.ext rfl (mul_inv_cancel_left h g)⟩
      equivE := ⟨fun p ↦ (p.1, h * p.2), fun p ↦ (p.1, h⁻¹ * p.2),
        fun ⟨_, g⟩ ↦ Prod.ext rfl (inv_mul_cancel_left h g),
        fun ⟨_, g⟩ ↦ Prod.ext rfl (mul_inv_cancel_left h g)⟩
      map_o := fun _ ↦ rfl, map_t := fun ⟨_, g⟩ ↦ Prod.ext rfl (mul_assoc h g _)
      map_inv := fun ⟨_, g⟩ ↦ Prod.ext rfl (mul_assoc h g _).symm }
  map_one' := SymMultigraph.Aut.ext (fun ⟨_, g⟩ ↦ Prod.ext rfl (one_mul g))
    (fun ⟨_, g⟩ ↦ Prod.ext rfl (one_mul g))
  map_mul' h₁ h₂ := SymMultigraph.Aut.ext (fun ⟨_, g⟩ ↦ Prod.ext rfl (mul_assoc h₁ h₂ g))
    (fun ⟨_, g⟩ ↦ Prod.ext rfl (mul_assoc h₁ h₂ g))
/-- Action on vertices of `maximalAbelianCover`. -/
@[simp, grind =] theorem maximalAbelianAction_smul_V (h : CrystalPi1Ab X₀ hss v₀)
    (p : (maximalAbelianCover X₀ hss hc v₀).V) :
    maximalAbelianAction X₀ hss hc v₀ h • p = (p.1, h * p.2) := rfl
/-- Action on edges of `maximalAbelianCover`. -/
@[simp, grind =] theorem maximalAbelianAction_smul_E (h : CrystalPi1Ab X₀ hss v₀)
    (p : (maximalAbelianCover X₀ hss hc v₀).E) :
    maximalAbelianAction X₀ hss hc v₀ h • p = (p.1, h * p.2) := rfl
/-- The action of $\pi_1^{\mathrm{ab}}(X_0, v_0)$ on vertices of `maximalAbelianCover` is free. -/
theorem maximalAbelianAction_isFree (h : CrystalPi1Ab X₀ hss v₀)
    (p : (maximalAbelianCover X₀ hss hc v₀).V)
    (hfix : maximalAbelianAction X₀ hss hc v₀ h • p = p) : h = 1 :=
  mul_right_cancel ((congrArg Prod.snd hfix).trans (one_mul p.2).symm)

/-- Canonical covering morphism from `maximalAbelianCover` onto $X_0$. -/
@[expose] noncomputable def maximalAbelianProj : (maximalAbelianCover X₀ hss hc v₀).Hom X₀ :=
  ⟨Prod.fst, Prod.fst, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Vertex map of `maximalAbelianProj`. -/
@[simp, grind =] theorem maximalAbelianProj_mapV (p) :
    (maximalAbelianProj X₀ hss hc v₀).mapV p = p.1 := rfl
/-- Edge map of `maximalAbelianProj`. -/
@[simp, grind =] theorem maximalAbelianProj_mapE (p) :
    (maximalAbelianProj X₀ hss hc v₀).mapE p = p.1 := rfl
/-- The projection `maximalAbelianProj` is a covering of symmetric multigraphs. -/
theorem isCovering_maximalAbelianProj :
    SymMultigraph.IsCovering (maximalAbelianProj X₀ hss hc v₀) :=
  ⟨fun x ↦ ⟨(x, 1), rfl⟩, fun e ↦ ⟨(e, 1), rfl⟩, fun ⟨x, g⟩ ↦
    ⟨fun ⟨e, _⟩ h ↦ (congrArg Prod.fst h : X₀.o e = x), fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ heq ↦
      Prod.ext heq ((congrArg Prod.snd h₁).trans (congrArg Prod.snd h₂).symm),
     fun e he ↦ ⟨(e, g), Prod.ext he rfl, rfl⟩⟩⟩
/-- `maximalAbelianCover` is strictly symmetric whenever $X_0$ is strictly symmetric. -/
theorem isStrictlySymmetric_maximalAbelianCover :
    (maximalAbelianCover X₀ hss hc v₀).IsStrictlySymmetric := fun ⟨e, _⟩ he ↦
  hss e (congrArg Prod.fst he)

private noncomputable abbrev maTree := maximalAbelianTree X₀ hss hc
private noncomputable abbrev maWt := maximalAbelianWeight X₀ hss hc v₀
private noncomputable abbrev maCov := maximalAbelianCover X₀ hss hc v₀
private noncomputable abbrev maAct := maximalAbelianAction X₀ hss hc v₀
private noncomputable abbrev maOf := Group.Abelianization.of (G := CrystalPi1 X₀ hss v₀)

private noncomputable def liftSerrePath {X₀ : SymMultigraph.{u, v}} (hss : X₀.IsStrictlySymmetric)
    (hc : X₀.IsConnected) (v₀ : X₀.V) {a : (X₀.toSerreGraph hss).V} :
    ∀ {b : (X₀.toSerreGraph hss).V} (p : (X₀.toSerreGraph hss).Path a b)
      (g : CrystalPi1Ab X₀ hss v₀), (maCov X₀ hss hc v₀).Path (a, g)
        (b, g * maOf X₀ hss v₀ ((maTree X₀ hss hc).basedPath (v₀ : (X₀.toSerreGraph hss).V) p))
  | _, .nil, g => ((congrArg (fun x ↦ g * maOf X₀ hss v₀ x)
      ((maTree X₀ hss hc).basedPath_nil _ a)).trans (mul_one g)).symm ▸
      SymMultigraph.Path.nil (X := maCov X₀ hss hc v₀)
  | c, .cons (b := b) p f, g => by
      let T := maTree X₀ hss hc; let v₀' : (X₀.toSerreGraph hss).V := v₀
      let g' := g * maOf X₀ hss v₀ (T.basedPath v₀' p)
      have hstep : (maCov X₀ hss hc v₀).Path (b, g') (c, g' * maWt X₀ hss hc v₀ f.1) :=
        SymMultigraph.Path.cons (f.1, g') (Prod.ext f.2.1 rfl)
          (show (maCov X₀ hss hc v₀).t (f.1, g') = (c, g' * maWt X₀ hss hc v₀ f.1) from
            Prod.ext ((X₀.toSerreGraph_tgt hss f.1).symm.trans f.2.2) rfl)
          (SymMultigraph.Path.nil (X := maCov X₀ hss hc v₀))
      have hbp : (T.basedPath v₀' (p.cons f) : CrystalPi1 X₀ hss v₀) =
          T.basedPath v₀' p * T.loop v₀' f.1 := by
        rw [← Quiver.Path.comp_toPath_eq_cons]
        exact (T.basedPath_comp v₀' p f.toPath).trans (congrArg _ (T.basedPath_toPath v₀' f))
      have heq : g' * maWt X₀ hss hc v₀ f.1 = g * maOf X₀ hss v₀ (T.basedPath v₀' (p.cons f)) :=
        (mul_assoc g _ _).trans ((congrArg (g * ·) ((maOf X₀ hss v₀).map_mul _ _).symm).trans
          (congrArg (fun x ↦ g * maOf X₀ hss v₀ x) hbp.symm))
      exact (liftSerrePath hss hc v₀ p g).append (heq ▸ hstep)

/-- The maximal abelian covering of a connected strictly symmetric multigraph is connected. -/
theorem isConnected_maximalAbelianCover : (maximalAbelianCover X₀ hss hc v₀).IsConnected := by
  let T := maTree X₀ hss hc; let v₀' : (X₀.toSerreGraph hss).V := v₀
  have fromOrigin : ∀ p : (maCov X₀ hss hc v₀).V, Nonempty ((maCov X₀ hss hc v₀).Path (v₀, 1) p) :=
    fun ⟨x, g⟩ ↦ by
      obtain ⟨γ, rfl⟩ := (fun z ↦ Quotient.inductionOn z fun γ ↦ ⟨γ, rfl⟩ :
        Function.Surjective (maOf X₀ hss v₀)) g
      have pLoop := liftSerrePath hss hc v₀ γ.toPath 1
      rw [one_mul, show T.basedPath v₀' γ.toPath = γ from
        (T.basedPath_self v₀' γ.toPath).trans (SerreGraph.PathGroup.ofPath_toPath γ)] at pLoop
      have pTree := liftSerrePath hss hc v₀ (T.path v₀' x) (maOf X₀ hss v₀ γ)
      rw [(congrArg (fun z ↦ _ * maOf X₀ hss v₀ z)
        (T.basedPath_eq_one v₀' (T.path v₀' x) (fun _ ↦ T.mem_of_mem_darts_path))).trans
        (mul_one _)] at pTree
      exact ⟨pLoop.append pTree⟩
  exact ⟨⟨(v₀, 1)⟩, fun p q ↦ ⟨(fromOrigin p).some.reverse.append (fromOrigin q).some⟩⟩

/-- The maximal abelian covering of a connected strictly symmetric multigraph is a simple graph. -/
theorem isSimpleGraph_maximalAbelianCover : (maximalAbelianCover X₀ hss hc v₀).IsSimpleGraph := by
  classical
  let Γ := X₀.toSerreGraph hss; let T := maTree X₀ hss hc; let wt := maWt X₀ hss hc v₀
  obtain ⟨O, hO⟩ := Γ.exists_isOrientation; let eqF := crystalPi1AbFreeEquiv hss v₀ T hO
  let wtV (e : X₀.E) := eqF (ofMul (wt e))
  have hpos : ∀ z : ↥(O \ T.darts), wtV z.1 = Finsupp.single z 1 :=
    crystalPi1AbFreeEquiv_loop hss v₀ T hO
  have hinvV (e : X₀.E) : wtV (X₀.inv e) = -wtV e := by
    change eqF (ofMul (maximalAbelianWeight X₀ hss hc v₀ (X₀.inv e))) = -eqF (ofMul (wt e))
    rw [maximalAbelianWeight_inv]; exact eqF.map_neg (ofMul (wt e))
  have hrev_notT {e : X₀.E} (he : e ∉ T.darts) : X₀.inv e ∉ T.darts := fun h ↦
    he (X₀.inv_inv e ▸ T.rev_mem (X₀.inv e) h)
  have hne_pos {e : X₀.E} (heO : e ∈ O) (heT : e ∉ T.darts) (h1 : wt e = 1) : False := by
    have hv := congrArg (· ⟨e, heO, heT⟩) ((hpos ⟨e, heO, heT⟩).symm.trans
      (by change eqF (ofMul (wt e)) = 0; rw [h1, ofMul_one, map_zero]))
    rw [Finsupp.single_eq_same, Finsupp.zero_apply] at hv; omega
  have hne_one {e : X₀.E} (heT : e ∉ T.darts) (h1 : wt e = 1) : False := by
    by_cases heO : e ∈ O
    · exact hne_pos heO heT h1
    · exact hne_pos ((hO.mem_rev_iff Γ e).mpr heO) (hrev_notT heT)
        ((maximalAbelianWeight_inv X₀ hss hc v₀ e).trans (by change (wt e)⁻¹ = 1; rw [h1, inv_one]))
  have hinj_pos {e₁ e₂ : X₀.E} (he₁O : e₁ ∈ O) (he₁T : e₁ ∉ T.darts) (he₂T : e₂ ∉ T.darts)
      (hwt : wt e₁ = wt e₂) : e₁ = e₂ := by
    let z₁ : ↥(O \ T.darts) := ⟨e₁, he₁O, he₁T⟩
    have h1 : wtV e₂ = Finsupp.single z₁ 1 :=
      (congrArg (fun x ↦ eqF (ofMul x)) hwt.symm).trans (hpos z₁)
    by_cases he₂O : e₂ ∈ O
    · exact congrArg Subtype.val (Finsupp.single_left_injective (by decide : (1 : ℤ) ≠ 0)
        (h1.symm.trans (hpos ⟨e₂, he₂O, he₂T⟩)))
    · let z₂ : ↥(O \ T.darts) := ⟨X₀.inv e₂, (hO.mem_rev_iff Γ e₂).mpr he₂O, hrev_notT he₂T⟩
      have hneg : wtV e₂ = -Finsupp.single z₂ 1 := by
        rw [← neg_eq_iff_eq_neg, ← hinvV, show X₀.inv e₂ = z₂.1 from rfl, hpos z₂]
      have hv := congrArg (· z₁) (hneg.symm.trans h1)
      rw [Finsupp.neg_apply, Finsupp.single_eq_same] at hv
      by_cases h : z₂ = z₁ <;> [rw [h, Finsupp.single_eq_same] at hv;
        rw [Finsupp.single_eq_of_ne (Ne.symm h)] at hv] <;> omega
  refine ⟨fun ⟨e₁, g₁⟩ ⟨e₂, g₂⟩ heq ↦ ?_, fun ⟨e, g⟩ hloop ↦ ?_⟩
  · obtain rfl : g₁ = g₂ := congrArg (Prod.snd ∘ Prod.fst) heq
    have ho : X₀.o e₁ = X₀.o e₂ := congrArg (Prod.fst ∘ Prod.fst) heq
    have ht : X₀.t e₁ = X₀.t e₂ := congrArg (Prod.fst ∘ Prod.snd) heq
    have hwt : wt e₁ = wt e₂ := mul_left_cancel (congrArg (Prod.snd ∘ Prod.snd) heq)
    suffices e₁ = e₂ from Prod.ext this rfl
    by_cases he₁T : e₁ ∈ T.darts <;> by_cases he₂T : e₂ ∈ T.darts
    · let f₂ : @Quiver.Hom Γ.V Γ.toQuiver (Γ.src e₁) (Γ.tgt e₁) := ⟨e₂, ho.symm,
        (X₀.toSerreGraph_tgt hss e₂).trans (ht.symm.trans (X₀.toSerreGraph_tgt hss e₁).symm)⟩
      have hd := congrArg (SerreGraph.Path.darts Γ) ((T.path_src_tgt he₁T).symm.trans (T.eq_path
        (SerreGraph.Path.isReduced_toPath Γ f₂) fun d hd ↦ by
          simp only [SerreGraph.Path.darts_toPath, List.mem_singleton] at hd
          exact hd ▸ he₂T).symm)
      simp only [SerreGraph.Path.darts_toPath, List.cons.injEq, and_true] at hd
      exact (SerreGraph.dart_val Γ e₁).symm.trans hd
    · exact False.elim (hne_one he₂T (hwt.symm.trans (maximalAbelianWeight_eq_one_of_mem he₁T)))
    · exact False.elim (hne_one he₁T (hwt.trans (maximalAbelianWeight_eq_one_of_mem he₂T)))
    · by_cases he₁O : e₁ ∈ O
      · exact hinj_pos he₁O he₁T he₂T hwt
      · exact X₀.inv_injective (hinj_pos ((hO.mem_rev_iff Γ e₁).mpr he₁O) (hrev_notT he₁T)
          (hrev_notT he₂T) ((maximalAbelianWeight_inv X₀ hss hc v₀ e₁).trans
            ((congrArg Inv.inv hwt).trans (maximalAbelianWeight_inv X₀ hss hc v₀ e₂).symm)))
  · exact hne_one (fun heT ↦ T.src_ne_tgt heT
      ((congrArg Prod.fst hloop).trans (X₀.toSerreGraph_tgt hss e).symm))
      (mul_left_cancel ((congrArg Prod.snd hloop).symm.trans (mul_one g).symm))

private def fstQuotEquiv {α G : Type*} [Group G] (s : Setoid (α × G))
    (hs : ∀ p q, s p q ↔ ∃ h : G, (q.1, h * q.2) = p) : Quotient s ≃ α :=
  ⟨Quotient.lift Prod.fst fun _ _ h ↦ let ⟨_, hg⟩ := (hs _ _).mp h; (congrArg Prod.fst hg).symm,
    fun x ↦ Quotient.mk s (x, 1), fun q ↦ Quotient.inductionOn q fun ⟨_, g⟩ ↦
      Quotient.sound ((hs _ _).mpr ⟨g⁻¹, Prod.ext rfl (inv_mul_cancel g)⟩), fun _ ↦ rfl⟩
/-- The quotient of `maximalAbelianCover` by `maximalAbelianAction` is isomorphic to $X_0$. -/
noncomputable def maximalAbelianQuotientIso :
    ((maximalAbelianCover X₀ hss hc v₀).quotient (maximalAbelianAction X₀ hss hc v₀)).Iso X₀ :=
  ⟨fstQuotEquiv _ fun _ _ ↦ Iff.rfl, fstQuotEquiv _ fun _ _ ↦ Iff.rfl,
    fun q ↦ Quotient.inductionOn q fun _ ↦ rfl, fun q ↦ Quotient.inductionOn q fun _ ↦ rfl,
    fun q ↦ Quotient.inductionOn q fun _ ↦ rfl⟩
/-- The group of covering transformations of `maximalAbelianProj` is isomorphic to
$\pi_1^{\mathrm{ab}}(X_0, v_0)$. -/
noncomputable def maximalAbelianCoveringAutEquiv :
    SymMultigraph.CoveringAut (maximalAbelianProj X₀ hss hc v₀) ≃* CrystalPi1Ab X₀ hss v₀ :=
  let iso := maximalAbelianQuotientIso X₀ hss hc v₀
  let qProj := (maCov X₀ hss hc v₀).quotientProj (maAct X₀ hss hc v₀)
  (MulEquiv.subgroupCongr (by
    ext σ; simp only [SymMultigraph.mem_coveringAut_iff]
    exact ⟨fun ⟨hV, hE⟩ ↦ ⟨fun x ↦ iso.equivV.injective
        (hV x : iso.equivV (qProj.mapV (σ • x)) = iso.equivV (qProj.mapV x)),
      fun e ↦ iso.equivE.injective
        (hE e : iso.equivE (qProj.mapE (σ • e)) = iso.equivE (qProj.mapE e))⟩,
      fun ⟨hV, hE⟩ ↦ ⟨fun x ↦ (congrArg iso.equivV (hV x) :
        (maximalAbelianProj X₀ hss hc v₀).mapV (σ • x) = _),
      fun e ↦ (congrArg iso.equivE (hE e) :
        (maximalAbelianProj X₀ hss hc v₀).mapE (σ • e) = _)⟩⟩)).trans
    (SymMultigraph.quotientCoveringAutEquiv (isConnected_maximalAbelianCover X₀ hss hc v₀)
      (maximalAbelianAction_isFree X₀ hss hc v₀)).symm
end MaximalAbelian

/-- For a connected crystal $X_0$ with $\mathrm{rank}\,\pi_1^{\mathrm{ab}}(X_0) > 0$,
`maximalAbelianCover` with `maximalAbelianAction` is a `CrystalLattice`. -/
@[expose] noncomputable def maximalAbelianCrystalLattice (X₀ : SymMultigraph.{u, v})
    (hcrys : X₀.IsCrystal) (hc : X₀.IsConnected) (v₀ : X₀.V)
    (hrank : 0 < Module.finrank ℤ (Additive (CrystalPi1Ab X₀ hcrys.1 v₀))) :
    @CrystalLattice (CrystalPi1Ab X₀ hcrys.1 v₀) _ (crystalPi1Ab_fg hcrys.1 hc hcrys.2 v₀) :=
  @CrystalLattice.mk _ _ (crystalPi1Ab_fg hcrys.1 hc hcrys.2 v₀)
    (maximalAbelianCover X₀ hcrys.1 hc v₀) (maximalAbelianAction X₀ hcrys.1 hc v₀)
    (isConnected_maximalAbelianCover X₀ hcrys.1 hc v₀)
    (maximalAbelianAction_isFree X₀ hcrys.1 hc v₀) hrank
    ((maximalAbelianQuotientIso X₀ hcrys.1 hc v₀).isCrystal_iff.mpr hcrys)
/-- Dimension of `maximalAbelianCrystalLattice` equals $\mathrm{rank}\,\pi_1^{\mathrm{ab}}(X_0)$. -/
@[simp] theorem dim_maximalAbelianCrystalLattice (X₀ : SymMultigraph.{u, v})
    (hcrys : X₀.IsCrystal) (hc : X₀.IsConnected) (v₀ : X₀.V)
    (hrank : 0 < Module.finrank ℤ (Additive (CrystalPi1Ab X₀ hcrys.1 v₀))) :
    @CrystalLattice.dim _ _ (crystalPi1Ab_fg hcrys.1 hc hcrys.2 v₀)
      (maximalAbelianCrystalLattice X₀ hcrys hc v₀ hrank) =
      Module.finrank ℤ (Additive (CrystalPi1Ab X₀ hcrys.1 v₀)) :=
  @CrystalLattice.dim_def _ _ (crystalPi1Ab_fg hcrys.1 hc hcrys.2 v₀) _

/-! ### Connected-tree rank-$0$ counterexample ($P_2$) -/

/-- The two-vertex path multigraph $P_2$ (`Fin 2` vertices, `Bool` directed edges), a connected
simple crystal with zero first Betti number. -/
@[expose] def p2SeedCrystal : SymMultigraph.{0, 0} where
  V := Fin 2; E := Bool; o b := if b then 1 else 0; t b := if b then 0 else 1
  inv := not; inv_inv := Bool.not_not; o_inv b := by cases b <;> rfl
  t_inv b := by cases b <;> rfl
/-- `p2SeedCrystal` is a crystal (strictly symmetric and finite). -/
theorem p2SeedCrystal_isCrystal : p2SeedCrystal.IsCrystal :=
  ⟨(by intro b hb; cases b <;> cases hb),
   ⟨inferInstanceAs (Finite (Fin 2)), inferInstanceAs (Finite Bool)⟩⟩
/-- `p2SeedCrystal` is connected. -/
theorem p2SeedCrystal_isConnected : p2SeedCrystal.IsConnected :=
  ⟨⟨(0 : Fin 2)⟩, fun (x : Fin 2) (y : Fin 2) ↦ by
    fin_cases x <;> fin_cases y
    · exact ⟨SymMultigraph.Path.nil (X := p2SeedCrystal)⟩
    · exact ⟨SymMultigraph.Path.cons false rfl rfl (SymMultigraph.Path.nil (X := p2SeedCrystal))⟩
    · exact ⟨SymMultigraph.Path.cons true rfl rfl (SymMultigraph.Path.nil (X := p2SeedCrystal))⟩
    · exact ⟨SymMultigraph.Path.nil (X := p2SeedCrystal)⟩⟩
/-- The maximal abelian fundamental group of $P_2$ has $\mathbb{Z}$-rank $0$. -/
@[simp] theorem finrank_crystalPi1Ab_p2SeedCrystal :
    Module.finrank ℤ
      (Additive (CrystalPi1Ab p2SeedCrystal p2SeedCrystal_isCrystal.1 (0 : Fin 2))) = 0 := by
  have := two_mul_finrank_crystalPi1Ab_add_two_mul_card_V p2SeedCrystal_isCrystal.1
    p2SeedCrystal_isConnected p2SeedCrystal_isCrystal.2 (0 : Fin 2)
  have : Nat.card p2SeedCrystal.V = 2 := Nat.card_fin 2
  have : Nat.card p2SeedCrystal.E = 2 := by simp [p2SeedCrystal]
  omega
/-- The maximal abelian covering of $P_2$ is finite (hence cannot be a crystal lattice). -/
theorem isFinite_maximalAbelianCover_p2SeedCrystal :
    (maximalAbelianCover p2SeedCrystal p2SeedCrystal_isCrystal.1 p2SeedCrystal_isConnected
      (0 : Fin 2)).IsFinite := by
  let Γ := p2SeedCrystal.toSerreGraph p2SeedCrystal_isCrystal.1
  have hFE : Finite Γ.E := p2SeedCrystal_isCrystal.2.2; obtain ⟨O, hO⟩ := Γ.exists_isOrientation
  obtain ⟨T⟩ := Γ.exists_spanningTree
    ((SymMultigraph.toSerreGraph_connected p2SeedCrystal_isCrystal.1).mp p2SeedCrystal_isConnected)
  let eqF := crystalPi1AbFreeEquiv p2SeedCrystal_isCrystal.1 (0 : Fin 2) T hO
  have hfin := Finite.of_injective (Subtype.val : ↥(O \ T.darts) → Γ.E) Subtype.val_injective
  have hcard : Nat.card ↥(O \ T.darts) = 0 := by
    rw [← Module.finrank_eq_nat_card_basis (Finsupp.basisSingleOne (R := ℤ)), ← eqF.finrank_eq,
      finrank_crystalPi1Ab_p2SeedCrystal]
  have hEmp : IsEmpty ↥(O \ T.darts) :=
    (Nat.card_eq_zero.mp hcard).resolve_right (not_infinite_iff_finite.mpr hfin)
  let G₀ := CrystalPi1Ab p2SeedCrystal p2SeedCrystal_isCrystal.1 (0 : Fin 2)
  have hSubAdd : Subsingleton (Additive G₀) := eqF.injective.subsingleton
  have hSubG : Subsingleton G₀ := ofMul.injective.subsingleton
  have hFV := p2SeedCrystal_isCrystal.2.1; have hFE0 := p2SeedCrystal_isCrystal.2.2
  exact ⟨inferInstanceAs (Finite (p2SeedCrystal.V × G₀)),
    inferInstanceAs (Finite (p2SeedCrystal.E × G₀))⟩
/-- No `CrystalLattice` structure exists over $\pi_1^{\mathrm{ab}}(P_2)$ because its rank vanishes,
and no `CrystalLattice` over any group can be isomorphic to $P_2^{\mathrm{ab}}$. -/
theorem isEmpty_crystalLattice_p2SeedCrystal :
    IsEmpty (@CrystalLattice (CrystalPi1Ab p2SeedCrystal p2SeedCrystal_isCrystal.1 (0 : Fin 2)) _
      (crystalPi1Ab_fg p2SeedCrystal_isCrystal.1 p2SeedCrystal_isConnected
        p2SeedCrystal_isCrystal.2 (0 : Fin 2))) ∧
      ∀ {G : Type w} [CommGroup G] [Group.FG G] (L : CrystalLattice.{u, v, w} G),
        IsEmpty (L.toSymMultigraph.Iso (maximalAbelianCover p2SeedCrystal
          p2SeedCrystal_isCrystal.1 p2SeedCrystal_isConnected (0 : Fin 2))) :=
  ⟨⟨fun L ↦ by
      have hr := @CrystalLattice.rank_pos _ _ (crystalPi1Ab_fg p2SeedCrystal_isCrystal.1
        p2SeedCrystal_isConnected p2SeedCrystal_isCrystal.2 (0 : Fin 2)) L
      rw [finrank_crystalPi1Ab_p2SeedCrystal] at hr; omega⟩,
   fun L ↦ ⟨fun φ ↦ L.infinite_V.not_finite
     (φ.equivV.finite_iff.mpr isFinite_maximalAbelianCover_p2SeedCrystal.1)⟩⟩

/-! ### Universal property of the maximal abelian covering -/

section UniversalProperty
variable {G : Type w} [CommGroup G] [Group.FG G]

/-- The seed crystal $X_0 = L / G$ of a crystal lattice $L$. -/
abbrev CrystalLattice.seedCrystal (L : CrystalLattice.{u, v, w} G) : SymMultigraph.{u, v} :=
  L.toSymMultigraph.quotient L.action
/-- The canonical covering projection from a crystal lattice $L$ to `L.seedCrystal`. -/
abbrev CrystalLattice.seedProj (L : CrystalLattice.{u, v, w} G) :
    L.toSymMultigraph.Hom L.seedCrystal :=
  L.toSymMultigraph.quotientProj L.action

section Helpers
variable (L : CrystalLattice.{u, v, w} G) (x₀ : L.toSymMultigraph.V)
private abbrev XL := L.toSymMultigraph
private abbrev v₀L := L.seedProj.mapV x₀
private noncomputable abbrev ΓL := L.seedCrystal.toSerreGraph L.quotient_isCrystal.1

private lemma action_inj {g₁ g₂ : G} {x : (XL L).V} (h : L.action g₁ • x = L.action g₂ • x) :
    g₁ = g₂ :=
  (eq_of_inv_mul_eq_one (L.isFree (g₂⁻¹ * g₁) x (by
    rw [map_mul, map_inv, mul_smul]; change (L.action g₂)⁻¹ • (L.action g₁ • x) = x
    rw [h, inv_smul_smul]))).symm
private noncomputable def sSec (v : L.seedCrystal.V) : (XL L).V := by
  classical exact if v = v₀L L x₀ then x₀ else (Quotient.mk_surjective v).choose
private lemma proj_sSec (v : L.seedCrystal.V) : L.seedProj.mapV (sSec L x₀ v) = v := by
  classical dsimp only [sSec]; split_ifs with h
  exacts [h.symm, (Quotient.mk_surjective v).choose_spec]
private lemma sSec_base : sSec L x₀ (v₀L L x₀) = x₀ := by classical simp [sSec]
private noncomputable def sLift (e₀ : L.seedCrystal.E) : (XL L).E :=
  ((L.isCovering_quotientProj.2.2 (sSec L x₀ (L.seedCrystal.o e₀))).surjOn
    (show e₀ ∈ L.seedCrystal.outEdges _ by simp [proj_sSec])).choose
private lemma sLift_spec (e₀ : L.seedCrystal.E) :
    (XL L).o (sLift L x₀ e₀) = sSec L x₀ (L.seedCrystal.o e₀) ∧
      L.seedProj.mapE (sLift L x₀ e₀) = e₀ :=
  let h := (L.isCovering_quotientProj.2.2 (sSec L x₀ (L.seedCrystal.o e₀))).surjOn
    (show e₀ ∈ L.seedCrystal.outEdges _ by simp [proj_sSec])
  ⟨SymMultigraph.mem_outEdges.mp h.choose_spec.1, h.choose_spec.2⟩
private lemma sLift_unique {e₀ : L.seedCrystal.E} {e : (XL L).E}
    (ho : (XL L).o e = sSec L x₀ (L.seedCrystal.o e₀)) (hm : L.seedProj.mapE e = e₀) :
    e = sLift L x₀ e₀ :=
  (L.isCovering_quotientProj.2.2 _).injOn ho (sLift_spec L x₀ e₀).1
    (hm.trans (sLift_spec L x₀ e₀).2.symm)
private lemma sCoc_ex (e₀ : L.seedCrystal.E) :
    ∃ g : G, L.action g • sSec L x₀ (L.seedCrystal.t e₀) = (XL L).t (sLift L x₀ e₀) :=
  ((XL L).quotientProj_mapV_eq_iff L.action).mp
    (by rw [← L.seedProj.map_t, (sLift_spec L x₀ e₀).2, proj_sSec])
private noncomputable def sCoc (e₀ : L.seedCrystal.E) : G := (sCoc_ex L x₀ e₀).choose
private lemma sCoc_spec (e₀ : L.seedCrystal.E) :
    L.action (sCoc L x₀ e₀) • sSec L x₀ (L.seedCrystal.t e₀) = (XL L).t (sLift L x₀ e₀) :=
  (sCoc_ex L x₀ e₀).choose_spec
private lemma sLift_inv (e₀ : L.seedCrystal.E) :
    (XL L).inv (sLift L x₀ e₀) = L.action (sCoc L x₀ e₀) • sLift L x₀ (L.seedCrystal.inv e₀) := by
  have huniq : L.action (sCoc L x₀ e₀)⁻¹ • (XL L).inv (sLift L x₀ e₀) =
      sLift L x₀ (L.seedCrystal.inv e₀) := sLift_unique L x₀ (by
    rw [SymMultigraph.Aut.o_smul, (XL L).o_inv, ← sCoc_spec L x₀ e₀, ← mul_smul, ← map_mul,
      inv_mul_cancel, map_one, one_smul, L.seedCrystal.o_inv])
    (by rw [(XL L).quotientProj_mapE_smul, L.seedProj.map_inv, (sLift_spec L x₀ e₀).2])
  rw [← huniq, ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
private lemma sCoc_gain : (ΓL L).IsGainAssignment (sCoc L x₀) := fun (e₀ : L.seedCrystal.E) ↦ by
  change sCoc L x₀ (L.seedCrystal.inv e₀) = (sCoc L x₀ e₀)⁻¹
  have ht := congrArg (XL L).t (sLift_inv L x₀ e₀)
  rw [(XL L).t_inv, (sLift_spec L x₀ e₀).1, SymMultigraph.Aut.t_smul,
    ← sCoc_spec L x₀ (L.seedCrystal.inv e₀), ← mul_smul, ← map_mul, L.seedCrystal.t_inv] at ht
  exact eq_inv_of_mul_eq_one_right (L.isFree _ _ ht.symm)
private lemma path_coc {x : (XL L).V} :
    ∀ {y : (XL L).V} (p : (XL L).Path x y) (g : G), x = L.action g • sSec L x₀ (L.seedProj.mapV x) →
      y = L.action (g * (ΓL L).pathGain (sCoc L x₀)
            ((L.seedProj.mapPath p).toSerrePath L.quotient_isCrystal.1))
        • sSec L x₀ (L.seedProj.mapV y)
  | _, .nil, g, hx => by
      have hp0 : (ΓL L).pathGain (sCoc L x₀) ((L.seedProj.mapPath
          (.nil : (XL L).Path x x)).toSerrePath L.quotient_isCrystal.1) = 1 :=
        SerreGraph.pathGain_nil _ _ _
      rw [hp0, mul_one]; exact hx
  | _, .cons (y := y) e ho ht p, g, hx => by
      let e₀ := L.seedProj.mapE e
      have he_eq : e = L.action g • sLift L x₀ e₀ := by
        have h1 : L.action g⁻¹ • e = sLift L x₀ e₀ := sLift_unique L x₀ (by
          rw [SymMultigraph.Aut.o_smul, ho, hx, ← mul_smul, ← map_mul, inv_mul_cancel, map_one,
            one_smul]; change _ = sSec L x₀ (L.seedCrystal.o (L.seedProj.mapE e))
          rw [L.seedProj.map_o, ho]) ((XL L).quotientProj_mapE_smul L.action g⁻¹ e)
        rw [← h1, ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
      have hy0 : y = L.action (g * sCoc L x₀ e₀) • sSec L x₀ (L.seedProj.mapV y) := by
        have hty : L.seedCrystal.t e₀ = L.seedProj.mapV y := by
          rw [← ht]; exact (L.seedProj.map_t e).symm
        conv_lhs => rw [← ht, he_eq, SymMultigraph.Aut.t_smul, ← sCoc_spec L x₀ e₀]
        rw [← mul_smul, ← map_mul, hty]
      let f : @Quiver.Hom (ΓL L).V (ΓL L).toQuiver _ _ := ⟨e₀, by
        change L.seedCrystal.o (L.seedProj.mapE e) = L.seedProj.mapV x; rw [L.seedProj.map_o, ho],
        by rw [L.seedCrystal.toSerreGraph_tgt L.quotient_isCrystal.1 e₀]
           change L.seedCrystal.t (L.seedProj.mapE e) = L.seedProj.mapV y
           rw [L.seedProj.map_t, ht]⟩
      have hpg : (ΓL L).pathGain (sCoc L x₀)
          ((L.seedProj.mapPath (.cons e ho ht p)).toSerrePath L.quotient_isCrystal.1) =
          sCoc L x₀ e₀ * (ΓL L).pathGain (sCoc L x₀)
            ((L.seedProj.mapPath p).toSerrePath L.quotient_isCrystal.1) :=
        ((ΓL L).pathGain_comp (sCoc L x₀) f.toPath _).trans
          (congrArg (· * _) ((ΓL L).pathGain_toPath (sCoc L x₀) f))
      exact (path_coc p (g * sCoc L x₀ e₀) hy0).trans (by rw [hpg, ← mul_assoc])
end Helpers

/-- Monodromy group homomorphism $\pi_1^{\mathrm{ab}}(X / G, v_0) \to G$ of a crystal lattice $L$
with basepoint $x_0$ above $v_0$. -/
noncomputable def crystalLatticeMonodromy (L : CrystalLattice.{u, v, w} G)
    (x₀ : L.toSymMultigraph.V) :
    CrystalPi1Ab L.seedCrystal L.quotient_isCrystal.1 (L.seedProj.mapV x₀) →* G :=
  Group.Abelianization.lift (G := CrystalPi1 L.seedCrystal L.quotient_isCrystal.1 (v₀L L x₀))
    ((sCoc_gain L x₀).pathGroupHom (v₀L L x₀))
/-- Evaluating `crystalLatticeMonodromy L x₀` on the projected loop of any path in $L$ from $x_0$
to $L.\mathrm{action}\,g \bullet x_0$ recovers $g$. -/
theorem crystalLatticeMonodromy_mapPath (L : CrystalLattice.{u, v, w} G)
    {x₀ : L.toSymMultigraph.V} {g : G} (p : L.toSymMultigraph.Path x₀ (L.action g • x₀)) :
    crystalLatticeMonodromy L x₀
      (Group.Abelianization.of (G :=
        CrystalPi1 L.seedCrystal L.quotient_isCrystal.1 (L.seedProj.mapV x₀))
        (SerreGraph.PathGroup.ofPath (((L.seedProj.mapPath p).toSerrePath
          L.quotient_isCrystal.1).cast rfl
          (L.toSymMultigraph.quotientProj_mapV_smul L.action g x₀)))) = g := by
  let w := (ΓL L).pathGain (sCoc L x₀) ((L.seedProj.mapPath p).toSerrePath L.quotient_isCrystal.1)
  have hy := path_coc L x₀ p 1 (by rw [sSec_base, map_one, one_smul] : x₀ = L.action 1 • _)
  have hsec : sSec L x₀ (L.seedProj.mapV (L.action g • x₀)) = x₀ :=
    (congrArg (sSec L x₀) ((XL L).quotientProj_mapV_smul L.action g x₀)).trans (sSec_base L x₀)
  have hgw : w = g :=
    (action_inj L (hy.trans (by change L.action (1 * w) • _ = _; rw [one_mul, hsec]))).symm
  exact (Group.Abelianization.lift_apply_of _ _).trans
    (((sCoc_gain L x₀).pathGroupHom_ofPath _).trans
      (((ΓL L).pathGain_cast (sCoc L x₀) rfl
        ((XL L).quotientProj_mapV_smul L.action g x₀) _).trans hgw))
/-- The monodromy homomorphism $\pi_1^{\mathrm{ab}}(X / G, v_0) \to G$ of a crystal lattice is
surjective. -/
theorem crystalLatticeMonodromy_surjective (L : CrystalLattice.{u, v, w} G)
    (x₀ : L.toSymMultigraph.V) : Function.Surjective (crystalLatticeMonodromy L x₀) := fun g ↦
  let ⟨p⟩ := L.isConnected.2 x₀ (L.action g • x₀); ⟨_, crystalLatticeMonodromy_mapPath L p⟩
/-- Quotient group isomorphism $\pi_1^{\mathrm{ab}}(X / G, v_0) / \ker \varphi \simeq G$ for a
crystal lattice $L$. -/
noncomputable def crystalLatticeQuotientMulEquiv (L : CrystalLattice.{u, v, w} G)
    (x₀ : L.toSymMultigraph.V) :
    CrystalPi1Ab L.seedCrystal L.quotient_isCrystal.1 (L.seedProj.mapV x₀) ⧸
      (crystalLatticeMonodromy L x₀).ker ≃* G :=
  QuotientGroup.quotientKerEquivOfSurjective (crystalLatticeMonodromy L x₀)
    (crystalLatticeMonodromy_surjective L x₀)

private noncomputable def orbEquiv {A B K : Type*} [Group K] (φ : K →* G)
    (hφ : Function.Surjective φ) (s : Setoid (A × K))
    (hs : ∀ p₁ p₂ : A × K, s p₁ p₂ ↔ ∃ h : φ.ker, (p₂.1, h.1 * p₂.2) = p₁)
    (act : G → B → B) (pr : B → A) (sec : A → B) (hsec : ∀ a, pr (sec a) = a)
    (hpr : ∀ g b, pr (act g b) = pr b) (horb : ∀ b₁ b₂, pr b₁ = pr b₂ ↔ ∃ g, act g b₂ = b₁)
    (hinj : ∀ g₁ g₂ a, act g₁ (sec a) = act g₂ (sec a) → g₁ = g₂) : Quotient s ≃ B :=
  Equiv.ofBijective (Quotient.lift (fun p ↦ act (φ p.2) (sec p.1)) fun _ _ h ↦ by
      obtain ⟨h, hh⟩ := (hs _ _).mp h
      rw [← congrArg Prod.fst hh, ← congrArg Prod.snd hh, map_mul, MonoidHom.mem_ker.mp h.2,
        one_mul])
    ⟨fun q₁ q₂ hq ↦ by
      obtain ⟨⟨a₁, k₁⟩, rfl⟩ := Quotient.mk_surjective q₁
      obtain ⟨⟨a₂, k₂⟩, rfl⟩ := Quotient.mk_surjective q₂
      obtain rfl : a₁ = a₂ := ((hpr _ _).trans (hsec a₁)).symm.trans
        ((congrArg pr hq).trans ((hpr _ _).trans (hsec a₂)))
      exact Quotient.sound ((hs _ _).mpr ⟨⟨k₁ * k₂⁻¹, by simp [map_mul, hinj _ _ _ hq]⟩,
        Prod.ext rfl (inv_mul_cancel_right k₁ k₂)⟩),
     fun b ↦ let ⟨g, hg⟩ := (horb b _).mp (hsec (pr b)).symm; let ⟨k, hk⟩ := hφ g
      ⟨Quotient.mk s (pr b, k), hk ▸ hg⟩⟩

/-- Every crystal lattice $L$ is isomorphic to the quotient of the maximal abelian covering of its
seed crystal $X_0 = L / G$ by the kernel of `crystalLatticeMonodromy`. -/
noncomputable def crystalLatticeIsoMaximalAbelianQuotient (L : CrystalLattice.{u, v, w} G)
    (x₀ : L.toSymMultigraph.V) :
    L.toSymMultigraph.Iso
      ((maximalAbelianCover L.seedCrystal L.quotient_isCrystal.1 L.quotient_isConnected
          (L.seedProj.mapV x₀)).quotient
        ((maximalAbelianAction L.seedCrystal L.quotient_isCrystal.1 L.quotient_isConnected
            (L.seedProj.mapV x₀)).comp (crystalLatticeMonodromy L x₀).ker.subtype)) := by
  let X := XL L; let X₀ := L.seedCrystal; let π := L.seedProj; let hss := L.quotient_isCrystal.1
  let hc := L.quotient_isConnected; let v₀ : X₀.V := v₀L L x₀
  let Γ := X₀.toSerreGraph hss; let v₀' : Γ.V := v₀; let T := maTree X₀ hss hc
  let φ := crystalLatticeMonodromy L x₀; let Xab := maCov X₀ hss hc v₀
  let actH := (maAct X₀ hss hc v₀).comp φ.ker.subtype
  have hψ : Γ.IsGainAssignment (sCoc L x₀) := sCoc_gain L x₀
  let pot (v : X₀.V) : G := Γ.pathGain (sCoc L x₀) (T.path v₀' v)
  let sec (v : X₀.V) : X.V := L.action (pot v) • sSec L x₀ v
  let liftE (e₀ : X₀.E) : X.E := L.action (pot (X₀.o e₀)) • sLift L x₀ e₀
  have hφ_wt (e₀ : X₀.E) :
      φ (maWt X₀ hss hc v₀ e₀) = pot (X₀.o e₀) * sCoc L x₀ e₀ * (pot (X₀.t e₀))⁻¹ :=
    (Group.Abelianization.lift_apply_of _ (T.loop v₀' e₀)).trans
      ((hψ.switchGain_treePotential_eq_pathGroupHom_loop T v₀' e₀).symm.trans
        ((show Γ.switchGain (sCoc L x₀) (Γ.treePotential T (sCoc L x₀) v₀') e₀ =
            pot (X₀.o e₀) * sCoc L x₀ e₀ * (pot (Γ.tgt e₀))⁻¹ by
          change (pot (X₀.o e₀))⁻¹⁻¹ * sCoc L x₀ e₀ * (pot (Γ.tgt e₀))⁻¹ = _; rw [inv_inv]).trans
          (by rw [X₀.toSerreGraph_tgt hss e₀])))
  have hlift_o (e₀ : X₀.E) : X.o (liftE e₀) = sec (X₀.o e₀) := by
    dsimp only [liftE, sec]; rw [SymMultigraph.Aut.o_smul, (sLift_spec L x₀ e₀).1]
  have hlift_t (e₀ : X₀.E) :
      X.t (liftE e₀) = L.action (φ (maWt X₀ hss hc v₀ e₀)) • sec (X₀.t e₀) := by
    dsimp only [liftE, sec]; rw [SymMultigraph.Aut.t_smul, ← sCoc_spec L x₀ e₀, ← mul_smul,
      ← mul_smul, ← map_mul, ← map_mul, hφ_wt e₀, inv_mul_cancel_right]
  have hlift_inv (e₀ : X₀.E) :
      X.inv (liftE e₀) = L.action (φ (maWt X₀ hss hc v₀ e₀)) • liftE (X₀.inv e₀) := by
    dsimp only [liftE]; rw [SymMultigraph.Aut.inv_smul, sLift_inv L x₀ e₀, ← mul_smul, ← mul_smul,
      ← map_mul, ← map_mul, hφ_wt e₀, X₀.o_inv, inv_mul_cancel_right]
  let eqV := orbEquiv φ (crystalLatticeMonodromy_surjective L x₀) (Xab.vertexOrbitSetoid actH)
    (fun _ _ ↦ Iff.rfl) (fun g x ↦ L.action g • x) π.mapV sec
    (fun v ↦ (X.quotientProj_mapV_smul L.action _ _).trans (proj_sSec L x₀ v))
    (X.quotientProj_mapV_smul L.action) (fun _ _ ↦ X.quotientProj_mapV_eq_iff L.action)
    (fun _ _ _ ↦ action_inj L)
  let eqE := orbEquiv φ (crystalLatticeMonodromy_surjective L x₀) (Xab.edgeOrbitSetoid actH)
    (fun _ _ ↦ Iff.rfl) (fun g e ↦ L.action g • e) π.mapE liftE
    (fun e₀ ↦ (X.quotientProj_mapE_smul L.action _ _).trans (sLift_spec L x₀ e₀).2)
    (X.quotientProj_mapE_smul L.action) (fun _ _ ↦ X.quotientProj_mapE_eq_iff L.action)
    (fun g₁ g₂ e₀ h ↦ action_inj L ((SymMultigraph.Aut.o_smul (L.action g₁) (liftE e₀)).symm.trans
      ((congrArg X.o h).trans (SymMultigraph.Aut.o_smul (L.action g₂) (liftE e₀)))))
  exact SymMultigraph.Iso.symm ⟨eqV, eqE,
    fun q ↦ Quotient.inductionOn q fun ⟨e₀, k⟩ ↦ by
      change X.o (L.action (φ k) • liftE e₀) = L.action (φ k) • sec (X₀.o e₀)
      rw [SymMultigraph.Aut.o_smul, hlift_o],
    fun q ↦ Quotient.inductionOn q fun ⟨e₀, k⟩ ↦ by
      change X.t (L.action (φ k) • liftE e₀) =
        L.action (φ (k * maWt X₀ hss hc v₀ e₀)) • sec (X₀.t e₀)
      rw [SymMultigraph.Aut.t_smul, hlift_t, map_mul φ, map_mul L.action, mul_smul],
    fun q ↦ Quotient.inductionOn q fun ⟨e₀, k⟩ ↦ by
      change L.action (φ (k * maWt X₀ hss hc v₀ e₀)) • liftE (X₀.inv e₀) =
        X.inv (L.action (φ k) • liftE e₀)
      rw [SymMultigraph.Aut.inv_smul, hlift_inv, map_mul φ, map_mul L.action, mul_smul]⟩

/-- Packaged universal property of the maximal abelian covering: for any crystal lattice $L$ over
$G$ with seed crystal $X_0 = L / G$ and basepoint $x_0$, there exists a subgroup
$H \le \pi_1^{\mathrm{ab}}(X_0, v_0)$ such that $\pi_1^{\mathrm{ab}}(X_0, v_0) / H \simeq G$ and
$L$ is isomorphic to $X_0^{\mathrm{ab}} / H$. -/
theorem exists_maximalAbelian_quotient_iso (L : CrystalLattice.{u, v, w} G)
    (x₀ : L.toSymMultigraph.V) :
    ∃ H : Subgroup (CrystalPi1Ab L.seedCrystal L.quotient_isCrystal.1 (L.seedProj.mapV x₀)),
      Nonempty (CrystalPi1Ab L.seedCrystal L.quotient_isCrystal.1 (L.seedProj.mapV x₀) ⧸ H ≃* G) ∧
      Nonempty (L.toSymMultigraph.Iso
        ((maximalAbelianCover L.seedCrystal L.quotient_isCrystal.1 L.quotient_isConnected
            (L.seedProj.mapV x₀)).quotient
          ((maximalAbelianAction L.seedCrystal L.quotient_isCrystal.1 L.quotient_isConnected
              (L.seedProj.mapV x₀)).comp H.subtype))) :=
  ⟨(crystalLatticeMonodromy L x₀).ker, ⟨crystalLatticeQuotientMulEquiv L x₀⟩,
    ⟨crystalLatticeIsoMaximalAbelianQuotient L x₀⟩⟩
end UniversalProperty
end Papers.arxiv_2208_14917
