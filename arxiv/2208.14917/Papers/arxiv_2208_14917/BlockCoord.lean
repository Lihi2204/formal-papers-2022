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
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Papers.arxiv_2208_14917.CrystalLattice

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.Graph.Serre.SpanningTree

/-!
# Block Coordinates and Essentially Euclidean Crystal Lattices

Path lifting for coverings, connected fundamental domains, finite-index subgroup restriction of
crystal lattices, block coordinates and distances/balls, essentially Euclidean crystal lattices,
complement connectivity (`d > 1` vs `d = 1` rays), and the Euler-characteristic criterion
(`arXiv:2208.14917v1`).
-/

@[expose] public section
universe u v w u' v'
namespace Papers.arxiv_2208_14917
open Function (Surjective Bijective update update_self update_of_ne update_eq_self)
open Multiplicative (ofAdd toAdd)
open Additive (ofMul toMul)

namespace SymMultigraph
namespace Path
variable {X : SymMultigraph.{u, v}}
private def castEnd {x x' y y' : X.V} (p : X.Path x y) (hx : x = x') (hy : y = y') :
    X.Path x' y' := hx ▸ hy ▸ p
private theorem edges_cast {x x' y y' : X.V} (p : X.Path x y) (hx : x = x') (hy : y = y') :
    (p.castEnd hx hy).edges = p.edges := by subst hx; subst hy; rfl
private theorem sig_eq {x y₁ y₂ : X.V} {p₁ : X.Path x y₁} {p₂ : X.Path x y₂}
    (h : p₁.edges = p₂.edges) : (⟨y₁, p₁⟩ : (y : X.V) × X.Path x y) = ⟨y₂, p₂⟩ := by
  induction p₁ generalizing y₂ with
  | nil => cases p₂ with | nil => rfl | cons _ _ _ _ => simp at h
  | cons e₁ ho₁ ht₁ _ ih =>
      cases p₂ with | nil => simp at h | cons e₂ ho₂ ht₂ _ =>
        simp only [edges_cons, List.cons.injEq] at h; obtain ⟨rfl, hr⟩ := h
        have ht := ht₁.symm.trans ht₂; subst ht; cases Subsingleton.elim ho₁ ho₂
        obtain ⟨rfl, hp⟩ := Sigma.mk.inj_iff.mp (ih hr); cases eq_of_heq hp; rfl
private def splitAt : ∀ {x y : X.V} (p : X.Path x y) (k : ℕ), k ≤ p.length →
    Σ z : X.V, {q : X.Path x z × X.Path z y // q.1.length = k ∧ q.1.append q.2 = p}
  | x, _, p, 0, _ => ⟨x, ⟨(.nil, p), rfl, rfl⟩⟩
  | _, _, .nil, _ + 1, hk => absurd hk (Nat.not_succ_le_zero _)
  | _, _, .cons e ho ht p, k + 1, hk =>
      let ⟨z, ⟨⟨q₁, q₂⟩, hl, ha⟩⟩ := p.splitAt k (Nat.le_of_succ_le_succ hk)
      ⟨z, ⟨(.cons e ho ht q₁, q₂), congrArg (· + 1) hl, by simp [ha]⟩⟩
end Path

private theorem Hom.edges_map {X : SymMultigraph.{u, v}} {Y : SymMultigraph.{u', v'}}
    (u : X.Hom Y) : ∀ {x y : X.V} (p : X.Path x y), (u.mapPath p).edges = p.edges.map u.mapE
  | _, _, .nil => rfl
  | _, _, .cons _ _ _ p => by simp [Hom.mapPath, Hom.edges_map u p]

private theorem Aut.conn_img {X : SymMultigraph.{u, v}} (φ : X.Aut) {Λ : Set X.V}
    (hΛ : X.IsConnectedSubset Λ) : X.IsConnectedSubset ((fun y ↦ φ • y) '' Λ) := by
  rw [isConnectedSubset_def] at hΛ ⊢; rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
  obtain ⟨p, hp⟩ := hΛ y₁ hy₁ y₂ hy₂; refine ⟨φ.toHom.mapPath p, fun e he ↦ ?_⟩
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp (φ.toHom.edges_map p ▸ he)
  exact ⟨⟨X.o e₀, (hp e₀ he₀).1, by simp⟩, ⟨X.t e₀, (hp e₀ he₀).2, by simp⟩⟩

namespace IsCovering
variable {X : SymMultigraph.{u, v}} {Y : SymMultigraph.{u', v'}} {u : X.Hom Y}
/-- Unique edge lifting for a multigraph covering at a starting vertex `x`. -/
theorem existsUnique_lift_edge (hu : IsCovering u) (x : X.V) {e₀ : Y.E} (he₀ : Y.o e₀ = u.mapV x) :
    ∃! e : X.E, X.o e = x ∧ u.mapE e = e₀ := by
  rw [isCovering_def] at hu; obtain ⟨e, hm, heq⟩ := (hu.2.2 x).surjOn he₀
  exact ⟨e, ⟨hm, heq⟩, fun e' ⟨h1, h2⟩ ↦ (hu.2.2 x).injOn h1 hm (h2.trans heq.symm)⟩
private theorem edges_eq (hu : IsCovering u) {x z₁ z₂ : X.V} {q₁ : X.Path x z₁}
    {q₂ : X.Path x z₂} (h : q₁.edges.map u.mapE = q₂.edges.map u.mapE) : q₁.edges = q₂.edges := by
  induction q₁ generalizing z₂ with
  | nil => cases q₂ with | nil => rfl | cons _ _ _ _ => simp at h
  | cons e₁ ho₁ ht₁ _ ih =>
      cases q₂ with | nil => simp at h | cons e₂ ho₂ ht₂ _ =>
        simp only [Path.edges_cons, List.map_cons, List.cons.injEq] at h; obtain ⟨he, hr⟩ := h
        rw [isCovering_def] at hu; obtain rfl : e₁ = e₂ := (hu.2.2 _).injOn ho₁ ho₂ he
        have ht := ht₁.symm.trans ht₂; subst ht; exact congrArg (e₁ :: ·) (ih hr)
/-- Unique path lifting for a multigraph covering starting at `x : X.V`. -/
theorem existsUnique_lift_path (hu : IsCovering u) (x : X.V) {y₀ : Y.V} (p : Y.Path (u.mapV x) y₀) :
    ∃! s : (y : X.V) × X.Path x y,
      (⟨u.mapV s.1, u.mapPath s.2⟩ : (z : Y.V) × Y.Path (u.mapV x) z) = ⟨y₀, p⟩ := by
  have key : ∀ {x₀ y₀ : Y.V} (q : Y.Path x₀ y₀) (x : X.V), u.mapV x = x₀ →
      ∃ s : (y : X.V) × X.Path x y, u.mapV s.1 = y₀ ∧ s.2.edges.map u.mapE = q.edges := by
    intro _ _ q; induction q with
    | nil => intro x hx; exact ⟨⟨x, .nil⟩, hx, rfl⟩
    | cons e₀ ho₀ ht₀ _ ih =>
        intro x hx; obtain ⟨e, ⟨hoe, hee⟩, _⟩ := hu.existsUnique_lift_edge x (ho₀.trans hx.symm)
        obtain ⟨s, hs1, hs2⟩ := ih (X.t e) (by rw [← u.map_t, hee, ht₀])
        exact ⟨⟨s.1, .cons e hoe rfl s.2⟩, hs1, by simp [hee, hs2]⟩
  obtain ⟨s, hs1, hs2⟩ := key p x rfl
  have hs : (⟨u.mapV s.1, u.mapPath s.2⟩ : (z : Y.V) × Y.Path (u.mapV x) z) = ⟨y₀, p⟩ := by
    rcases hs1 with rfl; exact Path.sig_eq ((Hom.edges_map u s.2).trans hs2)
  refine ⟨s, hs, fun s' hs' ↦ ?_⟩; obtain ⟨rfl, hp'⟩ := Sigma.mk.inj_iff.mp hs'; cases eq_of_heq hp'
  exact Path.sig_eq (hu.edges_eq ((Hom.edges_map u s'.2).symm.trans hs2.symm))
/-- The unique lifted endpoint and path starting at `x` above `p`. -/
noncomputable def liftPath (hu : IsCovering u) (x : X.V) {y₀ : Y.V} (p : Y.Path (u.mapV x) y₀) :
    (y : X.V) × X.Path x y := (hu.existsUnique_lift_path x p).choose
/-- The endpoint of `hu.liftPath x p` maps to `y₀` under `u.mapV`. -/
@[simp] theorem mapV_liftPath_fst (hu : IsCovering u) (x : X.V) {y₀ : Y.V}
    (p : Y.Path (u.mapV x) y₀) : u.mapV (hu.liftPath x p).1 = y₀ :=
  (Sigma.mk.inj_iff.mp (hu.existsUnique_lift_path x p).choose_spec.1).1
/-- Mapping the edges of `(hu.liftPath x p).2` via `u.mapE` recovers `p.edges`. -/
@[simp] theorem edges_liftPath_snd (hu : IsCovering u) (x : X.V) {y₀ : Y.V}
    (p : Y.Path (u.mapV x) y₀) : (hu.liftPath x p).2.edges.map u.mapE = p.edges :=
  (Hom.edges_map u _).symm.trans (congrArg (fun q : (z : Y.V) × Y.Path (u.mapV x) z ↦ q.2.edges)
    (hu.existsUnique_lift_path x p).choose_spec.1)
end IsCovering
end SymMultigraph

open SymMultigraph
local notation "Euc" => euclideanMultigraph
local notation "MG " L:max => CrystalLattice.toSymMultigraph L
local notation "VG " L:max => SymMultigraph.V (CrystalLattice.toSymMultigraph L)

section FundDomDef
variable {G : Type w} [Group G] (X : SymMultigraph.{u, v}) (α : G →* X.Aut) (Λ : Set X.V)
/-- A connected nonempty vertex subset `Λ` whose `G`-translates partition `X.V`. -/
def IsFundamentalDomain : Prop :=
  X.IsConnectedSubset Λ ∧ Λ.Nonempty ∧ ∀ x : X.V, ∃! g : G, x ∈ (fun y ↦ α g • y) '' Λ
/-- Definitional expansion of `IsFundamentalDomain`. -/
theorem isFundamentalDomain_def : IsFundamentalDomain X α Λ ↔
    X.IsConnectedSubset Λ ∧ Λ.Nonempty ∧ ∀ x : X.V, ∃! g : G, x ∈ (fun y ↦ α g • y) '' Λ := Iff.rfl
/-- Equivalent characterization of `IsFundamentalDomain` via `α g⁻¹ • x ∈ Λ`. -/
theorem isFundamentalDomain_iff_inv_smul : IsFundamentalDomain X α Λ ↔
    X.IsConnectedSubset Λ ∧ Λ.Nonempty ∧ ∀ x : X.V, ∃! g : G, α g⁻¹ • x ∈ Λ := by
  have h : ∀ (x : X.V) (g : G), x ∈ (fun y ↦ α g • y) '' Λ ↔ α g⁻¹ • x ∈ Λ := fun x g ↦
    ⟨fun ⟨_, hy, hx⟩ ↦ by dsimp only at hx; rwa [← hx, map_inv, inv_smul_smul],
     fun hx ↦ ⟨α g⁻¹ • x, hx, by dsimp only; rw [map_inv, smul_inv_smul]⟩⟩
  simp_rw [isFundamentalDomain_def, h]
end FundDomDef

namespace IsFundamentalDomain
variable {G : Type w} [Group G] {X : SymMultigraph.{u, v}} {α : G →* X.Aut} {Λ : Set X.V}
/-- The unique group element `g : G` with `x ∈ α g • Λ`. -/
noncomputable def orbitCoeff (hΛ : IsFundamentalDomain X α Λ) (x : X.V) : G := (hΛ.2.2 x).choose
private theorem inv_mem (hΛ : IsFundamentalDomain X α Λ) (x : X.V) :
    α (hΛ.orbitCoeff x)⁻¹ • x ∈ Λ := by
  let g := hΛ.orbitCoeff x; obtain ⟨_, hy, hx⟩ := (hΛ.2.2 x).choose_spec.1
  have hg : α g • _ = x := hx; change α g⁻¹ • x ∈ Λ; rwa [← hg, map_inv, inv_smul_smul]
private theorem oc_eq (hΛ : IsFundamentalDomain X α Λ) {x : X.V} {g : G} :
    hΛ.orbitCoeff x = g ↔ x ∈ (fun y ↦ α g • y) '' Λ :=
  ⟨fun h ↦ h ▸ (hΛ.2.2 x).choose_spec.1, fun hg ↦ ((hΛ.2.2 x).choose_spec.2 g hg).symm⟩
private theorem oc_smul (hΛ : IsFundamentalDomain X α Λ) (g : G) (x : X.V) :
    hΛ.orbitCoeff (α g • x) = g * hΛ.orbitCoeff x := by
  rw [hΛ.oc_eq]; obtain ⟨y, hy, hx⟩ := (hΛ.2.2 x).choose_spec.1
  have hx' : α (hΛ.orbitCoeff x) • y = x := hx
  exact ⟨y, hy, by dsimp only; rw [map_mul, mul_smul, hx']⟩
private theorem oc_one (hΛ : IsFundamentalDomain X α Λ) {x : X.V} :
    hΛ.orbitCoeff x = 1 ↔ x ∈ Λ := by rw [hΛ.oc_eq]; simp
private noncomputable def quotEquiv (hΛ : IsFundamentalDomain X α Λ) : ↥Λ ≃ (X.quotient α).V :=
  Equiv.ofBijective (fun y : ↥Λ ↦ (X.quotientProj α).mapV y.1) ⟨fun y₁ y₂ h ↦ by
    obtain ⟨g, hg⟩ := (X.quotientProj_mapV_eq_iff α).mp h
    obtain rfl := (hΛ.oc_eq.mpr ⟨y₂.1, y₂.2, hg⟩).symm.trans (hΛ.oc_one.mpr y₁.2)
    exact Subtype.ext (by simpa using hg.symm), fun v ↦ let ⟨x, hx⟩ := Quotient.mk_surjective v
    ⟨⟨α (hΛ.orbitCoeff x)⁻¹ • x, hΛ.inv_mem x⟩, (X.quotientProj_mapV_smul α _ x).trans hx⟩⟩
/-- A fundamental domain is finite whenever `X / G` is finite. -/
theorem finite_of_quotient_isFinite (hΛ : IsFundamentalDomain X α Λ)
    (hfin : (X.quotient α).IsFinite) : Λ.Finite := by
  have _ : Finite (X.quotient α).V := ((isFinite_def _).mp hfin).1
  have _ : Finite ↥Λ := Finite.of_equiv _ (quotEquiv hΛ).symm; exact Set.toFinite Λ
/-- Cardinality of a fundamental domain equals `Nat.card (X / G).V`. -/
theorem natCard_eq (hΛ : IsFundamentalDomain X α Λ) :
    Nat.card ↥Λ = Nat.card (X.quotient α).V := Nat.card_congr (quotEquiv hΛ)
end IsFundamentalDomain

private def toSerre {Y : SymMultigraph.{u, v}} (hss : Y.IsStrictlySymmetric) :
    ∀ {a b : (Y.toSerreGraph hss).V}, Y.Path a b → (Y.toSerreGraph hss).Path a b
  | _, _, .nil => Quiver.Path.nil
  | a, _, .cons (y := c) e ho ht p =>
      (@Quiver.Hom.toPath _ (Y.toSerreGraph hss).toQuiver a c
        ⟨e, ho, (Y.toSerreGraph_tgt hss e).trans ht⟩).comp (toSerre hss p)

private noncomputable def liftSerre {X : SymMultigraph.{u, v}} {Y : SymMultigraph.{u', v'}}
    {u : X.Hom Y} (hu : IsCovering u) (hss : Y.IsStrictlySymmetric) (x₀ : X.V)
    {v₀ : (Y.toSerreGraph hss).V} (hx₀ : u.mapV x₀ = v₀) :
    ∀ {v : (Y.toSerreGraph hss).V}, (Y.toSerreGraph hss).Path v₀ v →
      {s : (y : X.V) × X.Path x₀ y // u.mapV s.1 = v}
  | _, .nil => ⟨⟨x₀, .nil⟩, hx₀⟩
  | _, .cons p f =>
      let ⟨sp, hsp⟩ := liftSerre hu hss x₀ hx₀ p
      let hl := (hu.existsUnique_lift_edge sp.1 (f.2.1.trans hsp.symm)).exists
      ⟨⟨X.t hl.choose, sp.2.append (.cons hl.choose hl.choose_spec.1 rfl .nil)⟩,
        (u.map_t _).symm.trans
          (hl.choose_spec.2.symm ▸ (Y.toSerreGraph_tgt hss f.1).symm.trans f.2.2)⟩

/-- Existence of a connected fundamental domain lifted from a Serre-graph spanning tree. -/
theorem exists_isFundamentalDomain {G : Type w} [Group G] {X : SymMultigraph.{u, v}}
    {α : G →* X.Aut} (hconn : X.IsConnected) (hfree : ∀ (g : G) (x : X.V), α g • x = x → g = 1)
    (hss : (X.quotient α).IsStrictlySymmetric) : ∃ Λ : Set X.V, IsFundamentalDomain X α Λ := by
  let Y := X.quotient α; let π := X.quotientProj α; let Γ := Y.toSerreGraph hss
  have hcov := X.isCovering_quotientProj α hfree
  have hYc := (isConnected_def Y).mp (X.isConnected_quotient α hconn)
  obtain ⟨T₀⟩ := Γ.exists_spanningTree (Γ.connected_iff.mpr
    ⟨hYc.1, Γ.preconnected_iff.mpr fun a b ↦ ⟨toSerre hss (hYc.2 a b).some⟩⟩)
  obtain ⟨x₀⟩ := ((isConnected_def X).mp hconn).1; let v₀ : Γ.V := π.mapV x₀
  let liftV (v : Γ.V) := @liftSerre _ _ π hcov hss x₀ v₀ rfl v (T₀.path v₀ v)
  let Λ : Set X.V := Set.range fun v : Γ.V ↦ (liftV v).1.1
  have hstay : ∀ (v : Γ.V) (r : Γ.Path v₀ v), TauCeti.SerreGraph.Path.IsReduced Γ r →
      (∀ d ∈ TauCeti.SerreGraph.Path.darts Γ r, d ∈ T₀.darts) →
      ∀ e ∈ (@liftSerre _ _ π hcov hss x₀ v₀ rfl v r).1.2.edges, X.o e ∈ Λ ∧ X.t e ∈ Λ := by
    intro v r hr hd; induction r with
    | nil => rintro _ ⟨⟩
    | @cons b c p f ih =>
        have hpr := hr.of_cons Γ
        have hpd : ∀ d ∈ TauCeti.SerreGraph.Path.darts Γ p, d ∈ T₀.darts :=
          fun d hd' ↦ hd d (by simp [hd'])
        let sp := @liftSerre _ _ π hcov hss x₀ v₀ rfl b p
        let hl := (hcov.existsUnique_lift_edge sp.1.1 (f.2.1.trans sp.2.symm)).exists
        intro e he; simp only [liftSerre, Path.edges_append, Path.edges_cons, Path.edges_nil,
          List.mem_append, List.mem_singleton] at he
        refine he.elim (ih hpr hpd e) fun h ↦ ?_; subst h
        let fL {w : Γ.V} (q : Γ.Path v₀ w) := (@liftSerre _ _ π hcov hss x₀ v₀ rfl w q).1.1
        exact ⟨hl.choose_spec.1.symm ▸ ⟨b, congrArg fL (T₀.eq_path hpr hpd).symm⟩,
          ⟨c, congrArg fL (T₀.eq_path hr hd).symm⟩⟩
  refine ⟨Λ, ?_, ⟨(liftV v₀).1.1, v₀, rfl⟩, fun x ↦ ?_⟩
  · rw [isConnectedSubset_def]; rintro _ ⟨v₁, rfl⟩ _ ⟨v₂, rfl⟩
    have hp₁ := hstay v₁ _ (T₀.isReduced_path v₀ v₁) fun _ ↦ T₀.mem_of_mem_darts_path
    have hp₂ := hstay v₂ _ (T₀.isReduced_path v₀ v₂) fun _ ↦ T₀.mem_of_mem_darts_path
    refine ⟨(liftV v₁).1.2.reverse.append (liftV v₂).1.2, fun e he ↦ ?_⟩
    rw [Path.edges_append, List.mem_append] at he; exact he.elim (fun h ↦ by
      obtain ⟨ho, ht⟩ := hp₁ (X.inv e) ((Path.mem_edges_reverse _).mp h)
      exact ⟨by simpa using ht, by simpa using ho⟩) (hp₂ e)
  · obtain ⟨g, hg⟩ := (X.quotientProj_mapV_eq_iff α).mp (liftV (π.mapV x)).2.symm
    let z₀ := (liftV (π.mapV x)).1.1
    refine ⟨g, ⟨z₀, ⟨π.mapV x, rfl⟩, hg⟩, fun g' ⟨_, ⟨v', rfl⟩, hg'⟩ ↦ ?_⟩; dsimp only at hg'
    have hv' : (v' : Y.V) = π.mapV x := (liftV v').2.symm.trans
      ((X.quotientProj_mapV_smul α g' _).symm.trans (congrArg π.mapV hg'))
    subst hv'; refine (eq_of_inv_mul_eq_one (hfree (g⁻¹ * g') z₀ ?_)).symm
    have hg₀ : α g • z₀ = x := hg; have hg₀' : α g' • z₀ = x := hg'
    rw [map_mul, map_inv, mul_smul]; change (α g)⁻¹ • (α g' • z₀) = z₀
    rw [hg₀', ← hg₀, inv_smul_smul]

/-- Every subgroup of a finitely generated commutative group is finitely generated. -/
scoped instance instGroupFGSubgroupOfCommGroup {G : Type w} [CommGroup G] [Group.FG G]
    (F : Subgroup G) : Group.FG F := by
  have _ : Module.Finite ℤ (Additive G) :=
    Module.Finite.iff_addGroup_fg.mpr (GroupFG.iff_add_fg.mp ‹Group.FG G›)
  let N := F.toAddSubgroup.toIntSubmodule
  have hAdd : F.toAddSubgroup.FG := by
    rw [← AddSubgroup.toIntSubmodule_toAddSubgroup F.toAddSubgroup]
    exact (Submodule.fg_iff_addSubgroup_fg N).mp (IsNoetherian.noetherian N)
  exact (Group.fg_iff_subgroup_fg F).mpr ((Subgroup.fg_iff_add_fg F).mpr hAdd)

private theorem finrank_sub {G : Type w} [CommGroup G] [Group.FG G] (F : Subgroup G)
    (hF : F.FiniteIndex) : Module.finrank ℤ (Additive F) = Module.finrank ℤ (Additive G) := by
  have _ : Module.Finite ℤ (Additive G) :=
    Module.Finite.iff_addGroup_fg.mpr (GroupFG.iff_add_fg.mp ‹Group.FG G›)
  let f : Additive F →ₗ[ℤ] Additive G := (MonoidHom.toAdditive F.subtype).toIntLinearMap
  have _ : Finite (G ⧸ F) := Subgroup.finiteIndex_iff_finite_quotient.mp hF
  have hT : Module.IsTorsion ℤ (Additive G ⧸ LinearMap.range f) := fun q ↦ by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨⟨(F.index : ℤ), mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr
      F.index_ne_zero_of_finite)⟩, (Submodule.Quotient.eq _).mpr ?_⟩
    exact ⟨ofMul ⟨toMul a ^ F.index, F.pow_index_mem _⟩, by
      rw [sub_zero]; exact toMul.injective (by
        dsimp only; rw [natCast_zsmul, toMul_nsmul]; rfl)⟩
  have hs := (LinearMap.range f).finrank_quotient_add_finrank
  rwa [hT.finrank_eq_zero, zero_add, LinearMap.finrank_range_of_inj Subtype.val_injective] at hs

namespace CrystalLattice
variable {G : Type w} [CommGroup G] [Group.FG G] (L : CrystalLattice.{u, v, w} G)
/-- Every crystal lattice admits a connected fundamental domain for its group action. -/
theorem exists_fundamentalDomain : ∃ Λ : Set (VG L), IsFundamentalDomain (MG L) L.action Λ :=
  exists_isFundamentalDomain L.isConnected L.isFree L.quotient_isCrystal.1
/-- Restricting a crystal lattice to a finite-index subgroup `F ≤ G`. -/
def restrictSubgroup (F : Subgroup G) (hF : F.FiniteIndex) : CrystalLattice.{u, v, w} F where
  toSymMultigraph := MG L; action := L.action.comp F.subtype
  isConnected := L.isConnected; isFree g x h := Subtype.ext (L.isFree g.1 x h)
  rank_pos := by rw [finrank_sub F hF]; exact L.rank_pos
  quotient_isCrystal := by
    let X := MG L; let αF := L.action.comp F.subtype
    have hss : (X.quotient αF).IsStrictlySymmetric := fun e₀ he₀ ↦ by
      obtain ⟨e, rfl⟩ := Quotient.mk_surjective e₀
      obtain ⟨g, hg⟩ := (X.quotientProj_mapE_eq_iff αF).mp he₀
      exact L.quotient_isCrystal.1 ((X.quotientProj L.action).mapE e)
        ((X.quotientProj L.action).map_inv e ▸ (X.quotientProj_mapE_eq_iff L.action).mpr ⟨g.1, hg⟩)
    have hlf := (isLocallyFinite_iff_of_isCovering (X.isCovering_quotientProj αF
      fun g x h ↦ Subtype.ext (L.isFree g.1 x h))).mp L.isLocallyFinite
    rw [isCrystal_def, isFinite_iff_finite_V_of_isLocallyFinite hlf]
    have _ : Finite (X.quotient L.action).V := L.quotient_isCrystal.2.1
    have _ : Finite (G ⧸ F) := Subgroup.finiteIndex_iff_finite_quotient.mp hF
    refine ⟨hss, Finite.of_surjective (fun p : (X.quotient L.action).V × (G ⧸ F) ↦
      (X.quotientProj αF).mapV (L.action p.2.out • p.1.out)) fun v ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective v; let v₀ := (X.quotientProj L.action).mapV x
    obtain ⟨g, hg⟩ := (X.quotientProj_mapV_eq_iff L.action).mp (Quotient.out_eq v₀).symm
    let q : G ⧸ F := QuotientGroup.mk g
    let f : F := ⟨g * q.out⁻¹, by have := QuotientGroup.eq.mp (Quotient.out_eq q); rwa [mul_comm]⟩
    refine ⟨(v₀, q), (X.quotientProj_mapV_eq_iff αF).mpr ⟨f⁻¹, ?_⟩⟩
    change L.action (f⁻¹ : G) • x = L.action q.out • v₀.out
    rw [← hg, ← mul_smul, ← map_mul]; congr 2; simp [f, mul_assoc]
/-- `restrictSubgroup` preserves the underlying multigraph. -/
@[simp] theorem restrictSubgroup_toSymMultigraph (F : Subgroup G) (hF : F.FiniteIndex) :
    MG (L.restrictSubgroup F hF) = MG L := rfl
/-- `restrictSubgroup` restricts the group action along `F.subtype`. -/
@[simp] theorem restrictSubgroup_action (F : Subgroup G) (hF : F.FiniteIndex) :
    (L.restrictSubgroup F hF).action = L.action.comp F.subtype := rfl
/-- Restricting a crystal lattice to a finite-index subgroup preserves its dimension. -/
@[simp] theorem dim_restrictSubgroup (F : Subgroup G) (hF : F.FiniteIndex) :
    (L.restrictSubgroup F hF).dim = L.dim := by rw [dim_def, dim_def, finrank_sub F hF]
end CrystalLattice

/-- A block coordinate `(Λ_F, S⁺)` on a crystal lattice `L`. -/
structure BlockCoordinate {G : Type w} [CommGroup G] [Group.FG G]
    (L : CrystalLattice.{u, v, w} G) (d : ℕ) where
  /-- The finite-index free abelian subgroup `F ≤ G`. -/
  subgrp : Subgroup G
  /-- Proof that `subgrp` has finite index in `G`. -/
  finiteIndex : subgrp.FiniteIndex
  /-- The connected fundamental domain `Λ_F` for `subgrp`. -/
  fundDom : Set (VG L)
  /-- Proof that `fundDom` is a connected fundamental domain for `subgrp`. -/
  isFundamentalDomain : IsFundamentalDomain (MG L) (L.action.comp subgrp.subtype) fundDom
  /-- Isomorphism between `Multiplicative (Fin d → ℤ)` and `subgrp`. -/
  basisEquiv : Multiplicative (Fin d → ℤ) ≃* subgrp

namespace BlockCoordinate
variable {G : Type w} [CommGroup G] [Group.FG G] {L : CrystalLattice.{u, v, w} G} {d : ℕ}
/-- The coordinate dimension `d` of any `BlockCoordinate L d` equals `L.dim`. -/
theorem dim_eq (C : BlockCoordinate L d) : d = L.dim := by
  rw [CrystalLattice.dim_def, ← finrank_sub C.subgrp C.finiteIndex]
  let eL : (Fin d → ℤ) ≃ₗ[ℤ] Additive C.subgrp :=
    ((AddEquiv.additiveMultiplicative (Fin d → ℤ)).symm.trans
      (MulEquiv.toAdditive C.basisEquiv)).toIntLinearEquiv
  rw [← eL.finrank_eq, Module.finrank_pi, Fintype.card_fin]
/-- The coordinate dimension `d` of any `BlockCoordinate L d` is positive. -/
theorem dim_pos (C : BlockCoordinate L d) : 0 < d := C.dim_eq ▸ L.rank_pos

section Basic
variable (C : BlockCoordinate L d)
/-- The fundamental domain `C.fundDom` is finite. -/
theorem fundDom_finite : C.fundDom.Finite := C.isFundamentalDomain.finite_of_quotient_isFinite
  (L.restrictSubgroup C.subgrp C.finiteIndex).quotient_isCrystal.2
/-- The fundamental domain `C.fundDom` has finite extended graph diameter (`< ⊤`). -/
theorem diam_fundDom_lt_top : (MG L).diam C.fundDom < ⊤ := by
  classical
  let s := (C.fundDom_finite.prod C.fundDom_finite).toFinset
  refine lt_of_le_of_lt (b := ((s.sup fun p ↦ (MG L).dist p.1 p.2 : ℕ) : ℕ∞)) ?_
    (WithTop.coe_lt_top _)
  rw [diam_def]; refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_
  rw [← coe_dist_eq_edist (edist_lt_top_of_isConnected L.isConnected x y)]
  exact WithTop.coe_le_coe.mpr (Finset.le_sup (f := fun p : VG L × VG L ↦ (MG L).dist p.1 p.2)
    (b := (x, y)) ((C.fundDom_finite.prod C.fundDom_finite).mem_toFinset.mpr ⟨hx, hy⟩))
/-- The block coordinate map `u_{S⁺} : X → (Fin d → ℤ)`. -/
noncomputable def coord (x : VG L) : Fin d → ℤ :=
  toAdd (C.basisEquiv.symm (C.isFundamentalDomain.orbitCoeff x))
/-- Definitional expansion of `BlockCoordinate.coord`. -/
theorem coord_def (x : VG L) :
    C.coord x = toAdd (C.basisEquiv.symm (C.isFundamentalDomain.orbitCoeff x)) := rfl
/-- Equivariance of `C.coord` under `C.basisEquiv (ofAdd v)`. -/
@[simp] theorem coord_smul_basisEquiv (v : Fin d → ℤ) (x : VG L) :
    C.coord (L.action (C.basisEquiv (ofAdd v)) • x) = v + C.coord x := by
  let τ := C.basisEquiv (ofAdd v); rw [coord_def, coord_def]
  have h := C.isFundamentalDomain.oc_smul τ x
  change C.isFundamentalDomain.orbitCoeff (L.action τ • x) = τ * _ at h
  rw [h, map_mul, toAdd_mul]; simp [τ]
/-- Fiber characterization: `C.coord x = v` iff `x` lies in the `v`-translate of `C.fundDom`. -/
theorem coord_eq_iff {x : VG L} {v : Fin d → ℤ} :
    C.coord x = v ↔ x ∈ (fun y ↦ L.action (C.basisEquiv (ofAdd v)) • y) '' C.fundDom := by
  rw [coord_def]; refine ⟨fun h ↦ C.isFundamentalDomain.oc_eq.mp (C.basisEquiv.symm.injective ?_),
    fun hx ↦ by rw [C.isFundamentalDomain.oc_eq.mpr hx, MulEquiv.symm_apply_apply, toAdd_ofAdd]⟩
  rw [MulEquiv.symm_apply_apply]; exact toAdd.injective h
/-- `C.coord x = 0` if and only if `x ∈ C.fundDom`. -/
@[simp] theorem coord_eq_zero_iff {x : VG L} : C.coord x = 0 ↔ x ∈ C.fundDom := by
  rw [C.coord_eq_iff]; simp
/-- The block coordinate map `C.coord` is surjective onto `Fin d → ℤ`. -/
theorem coord_surjective : Surjective C.coord := fun v ↦ let ⟨y₀, hy₀⟩ := C.isFundamentalDomain.2.1
  ⟨L.action (C.basisEquiv (ofAdd v)) • y₀, by
    rw [C.coord_smul_basisEquiv, C.coord_eq_zero_iff.mpr hy₀, add_zero]⟩
private theorem fiber_conn (v : Fin d → ℤ) : (MG L).IsConnectedSubset (C.coord ⁻¹' {v}) :=
  (Set.ext fun _ ↦ C.coord_eq_iff : C.coord ⁻¹' {v} = _) ▸ Aut.conn_img _ C.isFundamentalDomain.1

/-- The block graph `ℤ_S` on `Fin d → ℤ` induced by `C.coord`. -/
def blockMultigraph : SymMultigraph.{0, 0} where
  V := Fin d → ℤ
  E := {p : (Fin d → ℤ) × (Fin d → ℤ) // ∃ e : (MG L).E,
    C.coord ((MG L).o e) = p.1 ∧ C.coord ((MG L).t e) = p.2}
  o p := p.1.1; t p := p.1.2
  inv p := ⟨(p.1.2, p.1.1), let ⟨e, ho, ht⟩ := p.2; ⟨(MG L).inv e, by simp [ht], by simp [ho]⟩⟩
  inv_inv _ := Subtype.ext (Prod.ext rfl rfl); o_inv _ := rfl; t_inv _ := rfl
local notation "BG " C':max => BlockCoordinate.blockMultigraph C'
/-- The block coordinate morphism `X → ℤ_S`. -/
noncomputable def coordHom : (MG L).Hom (BG C) where
  mapV := C.coord; mapE e := ⟨(C.coord ((MG L).o e), C.coord ((MG L).t e)), e, rfl, rfl⟩
  map_o _ := rfl; map_t _ := rfl
  map_inv _ := Subtype.ext (Prod.ext (by simp [blockMultigraph]) (by simp [blockMultigraph]))
/-- The block multigraph `ℤ_S` is a graph (no parallel directed edges). -/
theorem isGraph_blockMultigraph : (BG C).IsGraph :=
  fun _ _ h ↦ Subtype.ext (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
/-- The block multigraph `ℤ_S` is a locale. -/
theorem isLocale_blockMultigraph : (BG C).IsLocale := by
  refine ⟨⟨⟨fun _ ↦ 0⟩, fun y₁ y₂ ↦ ?_⟩, fun v ↦ ?_⟩
  · obtain ⟨x₁, rfl⟩ := C.coord_surjective y₁; obtain ⟨x₂, rfl⟩ := C.coord_surjective y₂
    exact let ⟨p⟩ := L.isConnected.2 x₁ x₂; ⟨C.coordHom.mapPath p⟩
  · have hf : (C.coord ⁻¹' {v}).Finite :=
      (Set.ext fun _ ↦ C.coord_eq_iff : C.coord ⁻¹' {v} = _) ▸ C.fundDom_finite.image _
    have hS : (⋃ x ∈ C.coord ⁻¹' {v},
        (fun e ↦ (v, C.coord ((MG L).t e))) '' (MG L).outEdges x).Finite :=
      hf.biUnion fun x _ ↦ (L.isLocallyFinite x).image _
    refine (hS.subset ?_).of_finite_image Subtype.val_injective.injOn
    rintro _ ⟨p, hp, rfl⟩; obtain ⟨e, ho, ht⟩ := p.2
    exact Set.mem_biUnion (ho.trans hp) ⟨e, rfl, Prod.ext (hp : p.1.1 = v).symm ht⟩

/-- Extended block distance `d_S(x, y)` in `ℕ∞`. -/
noncomputable def blockEdist (x y : VG L) : ℕ∞ := (BG C).edist (C.coord x) (C.coord y)
/-- Definitional expansion of `BlockCoordinate.blockEdist`. -/
theorem blockEdist_def (x y : VG L) : C.blockEdist x y = (BG C).edist (C.coord x) (C.coord y) := rfl
/-- Natural-number block distance `d_S(x, y)`. -/
noncomputable def blockDist (x y : VG L) : ℕ := (BG C).dist (C.coord x) (C.coord y)
/-- Definitional expansion of `BlockCoordinate.blockDist`. -/
theorem blockDist_def (x y : VG L) : C.blockDist x y = (BG C).dist (C.coord x) (C.coord y) := rfl
/-- Extended block distance is always finite (`< ⊤`). -/
theorem blockEdist_lt_top (x y : VG L) : C.blockEdist x y < ⊤ :=
  edist_lt_top_of_isConnected C.isLocale_blockMultigraph.1 _ _
/-- Coercing `C.blockDist x y` to `ℕ∞` recovers `C.blockEdist x y`. -/
@[simp] theorem coe_blockDist_eq_blockEdist (x y : VG L) :
    (C.blockDist x y : ℕ∞) = C.blockEdist x y := coe_dist_eq_edist (C.blockEdist_lt_top x y)
/-- Block distance from a vertex to itself is `0`. -/
@[simp] theorem blockDist_self (x : VG L) : C.blockDist x x = 0 := dist_self (X := BG C) (C.coord x)
/-- Symmetry of `C.blockDist`. -/
theorem blockDist_comm (x y : VG L) : C.blockDist x y = C.blockDist y x := dist_comm _ _
/-- Triangle inequality for `C.blockDist`. -/
theorem blockDist_triangle (x y z : VG L) : C.blockDist x z ≤ C.blockDist x y + C.blockDist y z :=
  dist_triangle (C.blockEdist_lt_top x y) (C.blockEdist_lt_top y z)
/-- Lower comparison bound: block distance does not exceed extended graph distance. -/
theorem blockEdist_le_edist (x y : VG L) : C.blockEdist x y ≤ (MG L).edist x y :=
  C.coordHom.edist_le x y

private theorem edist_fiber {x y : VG L} (h : C.coord x = C.coord y) :
    (MG L).edist x y ≤ (MG L).diam C.fundDom := by
  obtain ⟨x₀, hx₀, hx'⟩ := (C.coord_eq_iff (x := x)).mp rfl
  obtain ⟨y₀, hy₀, hy'⟩ := (C.coord_eq_iff (x := y)).mp h.symm
  dsimp only at hx' hy'; rw [← hx', ← hy', Aut.edist_smul, diam_def]
  exact le_iSup₂_of_le x₀ hx₀ (le_iSup₂_of_le y₀ hy₀ le_rfl)
private theorem edist_path {v w : (BG C).V} (p : (BG C).Path v w) {x y : VG L}
    (hx : C.coord x = v) (hy : C.coord y = w) :
    (MG L).edist x y ≤ ((MG L).diam C.fundDom + 1) * (p.length : ℕ∞) + (MG L).diam C.fundDom := by
  induction p generalizing x with
  | nil => simpa using edist_fiber C (hx.trans hy.symm)
  | cons eb hob htb q ih =>
      let X := MG L; let D := X.diam C.fundDom; obtain ⟨e, hoe, hte⟩ := eb.2
      calc X.edist x y ≤ X.edist x (X.o e) + (X.edist (X.o e) (X.t e) + X.edist (X.t e) y) :=
            (edist_triangle _ _ _).trans (add_le_add_right (edist_triangle _ _ _) _)
        _ ≤ D + (1 + ((D + 1) * (q.length : ℕ∞) + D)) :=
            add_le_add (edist_fiber C (hx.trans (hoe.trans hob).symm))
              (add_le_add (X.edist_o_t_le_one e) (ih (hte.trans htb) hy))
        _ = (D + 1) * ((q.length + 1 : ℕ) : ℕ∞) + D := by
            push_cast; rw [mul_add, mul_one]; ac_rfl
/-- Upper comparison bound: extended graph distance is bounded linearly in block distance. -/
theorem edist_le_of_blockEdist (x y : VG L) :
    (MG L).edist x y ≤ ((MG L).diam C.fundDom + 1) * C.blockEdist x y + (MG L).diam C.fundDom := by
  obtain ⟨p, hp⟩ := exists_path_length_eq_edist (C.blockEdist_lt_top x y)
  rw [blockEdist_def, ← hp]; exact edist_path C p rfl rfl

/-- The block ball `ℬ(x, R)` of center `x` and radius `R`. -/
def blockBall (x : VG L) (R : ℕ) : Set (VG L) := {y | C.blockDist x y ≤ R}
/-- Membership in `C.blockBall x R`. -/
@[simp, grind =] theorem mem_blockBall {x y : VG L} {R : ℕ} :
    y ∈ C.blockBall x R ↔ C.blockDist x y ≤ R := Iff.rfl
/-- Every block ball is the `C.coord`-preimage of the ball in `C.blockMultigraph`. -/
theorem blockBall_eq_preimage_ball (x : VG L) (R : ℕ) :
    C.blockBall x R = C.coord ⁻¹' (BG C).ball (C.coord x) R := by
  ext y; change C.blockDist x y ≤ R ↔ (BG C).edist (C.coord x) (C.coord y) ≤ R
  rw [← Nat.cast_le (α := ℕ∞), C.coe_blockDist_eq_blockEdist, blockEdist_def]
/-- The `R`-thickened block neighborhood `ℬ(Λ, R)` of a vertex subset `Λ`. -/
def blockSetBall (Λ : Set (VG L)) (R : ℕ) : Set (VG L) := ⋃ x ∈ Λ, C.blockBall x R
/-- Membership in `C.blockSetBall Λ R`. -/
@[simp, grind =] theorem mem_blockSetBall {Λ : Set (VG L)} {R : ℕ} {y : VG L} :
    y ∈ C.blockSetBall Λ R ↔ ∃ x ∈ Λ, C.blockDist x y ≤ R := by simp [blockSetBall]
/-- The block diameter `diam_S(Λ)` in `ℕ∞`. -/
noncomputable def blockDiam (Λ : Set (VG L)) : ℕ∞ := ⨆ x ∈ Λ, ⨆ y ∈ Λ, C.blockEdist x y
/-- Definitional expansion of `BlockCoordinate.blockDiam`. -/
theorem blockDiam_def (Λ : Set (VG L)) : C.blockDiam Λ = ⨆ x ∈ Λ, ⨆ y ∈ Λ, C.blockEdist x y := rfl
/-- The extended block distance `d_S(A, B)` between two subsets of vertices. -/
noncomputable def blockSetEdist (A B : Set (VG L)) : ℕ∞ := ⨅ x ∈ A, ⨅ y ∈ B, C.blockEdist x y
/-- Definitional expansion of `BlockCoordinate.blockSetEdist`. -/
theorem blockSetEdist_def (A B : Set (VG L)) :
    C.blockSetEdist A B = ⨅ x ∈ A, ⨅ y ∈ B, C.blockEdist x y := rfl
/-- Thickening `C.blockBall z r'` by `R` yields `C.blockBall z (r' + R)`. -/
@[simp] theorem blockSetBall_blockBall (z : VG L) (r' R : ℕ) :
    C.blockSetBall (C.blockBall z r') R = C.blockBall z (r' + R) := by
  ext y; simp only [mem_blockSetBall, mem_blockBall]
  refine ⟨fun ⟨w, hzw, hwy⟩ ↦ (C.blockDist_triangle z w y).trans (add_le_add hzw hwy), fun hzy ↦ ?_⟩
  obtain ⟨p, hp⟩ := exists_path_length_eq_dist (C.blockEdist_lt_top z y)
  by_cases hle : p.length ≤ r'
  · exact ⟨y, hp.symm.trans_le hle, C.blockDist_self y ▸ Nat.zero_le R⟩
  · let ⟨u, ⟨⟨q₁, q₂⟩, hq₁, happ⟩⟩ := p.splitAt r' (by omega); dsimp only at hq₁ happ
    obtain ⟨w, hcw⟩ := C.coord_surjective u
    have hpl : q₁.length + q₂.length ≤ r' + R := by
      rw [← q₁.length_append q₂, happ, hp, ← blockDist_def]; exact hzy
    exact ⟨w, by rw [blockDist_def, hcw]; exact (dist_le_length q₁).trans hq₁.le,
      by rw [blockDist_def, hcw]; exact (dist_le_length q₂).trans (by omega)⟩

private theorem lift_pre {S0 : Set (Fin d → ℤ)} {v w : (BG C).V} (q : (BG C).Path v w)
    (hq : ∀ eb ∈ q.edges, (BG C).o eb ∈ S0 ∧ (BG C).t eb ∈ S0) (hv : (v : Fin d → ℤ) ∈ S0) :
    ∀ {x y : VG L}, C.coord x = v → C.coord y = w → ∃ p : (MG L).Path x y,
      ∀ e ∈ p.edges, C.coord ((MG L).o e) ∈ S0 ∧ C.coord ((MG L).t e) ∈ S0 := by
  induction q with
  | nil => intro x y hx hy; obtain ⟨p, hp⟩ := fiber_conn C _ x hx y hy
           exact ⟨p, fun e he ↦ ⟨(hp e he).1.symm ▸ hv, (hp e he).2.symm ▸ hv⟩⟩
  | @cons _ _ _ eb hob htb _ ih =>
      intro x y hx hy; obtain ⟨ho_eb, he_t⟩ := hq eb (by simp); obtain ⟨e₀, hoe₀, hte₀⟩ := eb.2
      obtain ⟨p₁, hp₁⟩ := fiber_conn C _ x hx _ (hoe₀.trans hob)
      obtain ⟨p₂, hp₂⟩ := ih (fun e' he' ↦ hq e' (by simp [he'])) (htb ▸ he_t) (hte₀.trans htb) hy
      refine ⟨p₁.append (.cons e₀ rfl rfl p₂), fun e he ↦ ?_⟩
      simp only [Path.edges_append, Path.edges_cons, List.mem_append, List.mem_cons] at he
      rcases he with he | rfl | he
      · exact ⟨(hp₁ e he).1.symm ▸ hv, (hp₁ e he).2.symm ▸ hv⟩
      · exact ⟨hoe₀.symm ▸ ho_eb, hte₀.symm ▸ he_t⟩
      · exact hp₂ e he
/-- A subset `S0 ⊆ ℤᵈ` is connected in `C.blockMultigraph` iff `C.coord ⁻¹' S0` is connected. -/
theorem isConnectedSubset_preimage_coord_iff (S0 : Set (Fin d → ℤ)) :
    (BG C).IsConnectedSubset S0 ↔ (MG L).IsConnectedSubset (C.coord ⁻¹' S0) :=
  ⟨fun h x hx y hy ↦ let ⟨q, hq⟩ := h (C.coord x) hx (C.coord y) hy; lift_pre C q hq hx rfl rfl,
   fun h v hv w hw ↦ by
    obtain ⟨x, hcx⟩ := C.coord_surjective v; obtain ⟨y, hcy⟩ := C.coord_surjective w
    obtain ⟨p, hp⟩ := h x (by rwa [Set.mem_preimage, hcx]) y (by rwa [Set.mem_preimage, hcy])
    refine ⟨(C.coordHom.mapPath p).castEnd hcx hcy, fun eb heb ↦ ?_⟩
    rw [(C.coordHom.mapPath p).edges_cast hcx hcy, C.coordHom.edges_map p, List.mem_map] at heb
    obtain ⟨e, he, rfl⟩ := heb; exact hp e he⟩
/-- Every block ball `C.blockBall x R` is finite. -/
theorem blockBall_finite (x : VG L) (R : ℕ) : (C.blockBall x R).Finite := by
  have hB := (BG C).ball_finite C.isLocale_blockMultigraph.2 (C.coord x) R
  refine (hB.biUnion fun v _ ↦ (Set.ext fun _ ↦ C.coord_eq_iff : C.coord ⁻¹' {v} = _) ▸
    C.fundDom_finite.image _).subset fun y hy ↦ ?_
  rw [C.blockBall_eq_preimage_ball] at hy; exact Set.mem_biUnion hy rfl
/-- Every block ball `C.blockBall x R` is nonempty. -/
theorem blockBall_nonempty (x : VG L) (R : ℕ) : (C.blockBall x R).Nonempty :=
  ⟨x, C.mem_blockBall.mpr (C.blockDist_self x ▸ Nat.zero_le R)⟩
/-- Every block ball `C.blockBall x R` is a connected subset of `L.toSymMultigraph`. -/
theorem blockBall_isConnectedSubset (x : VG L) (R : ℕ) :
    (MG L).IsConnectedSubset (C.blockBall x R) := by
  rw [C.blockBall_eq_preimage_ball]; exact (C.isConnectedSubset_preimage_coord_iff _).mp
    ((BG C).ball_isConnectedSubset (C.coord x) R)
/-- Block balls around any center achieve arbitrarily large finite cardinalities. -/
theorem exists_le_ncard_blockBall (x : VG L) (r : ℕ) : ∃ R' : ℕ, r ≤ (C.blockBall x R').ncard := by
  have _ : Infinite (VG L) := L.infinite_V
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq (VG L) r
  exact ⟨s.sup (C.blockDist x), (hs.symm.trans (Set.ncard_coe_finset s).symm).trans_le <|
    Set.ncard_le_ncard (fun _ hy ↦ Finset.le_sup (f := C.blockDist x) hy) (C.blockBall_finite x _)⟩

/-- A block coordinate is essentially Euclidean if block distance equals `ℓ¹` distance. -/
def IsEssentiallyEuclideanCoord : Prop :=
  ∀ v w : Fin d → ℤ, (BG C).edist v w = (Euc d).edist v w
/-- Definitional expansion of `BlockCoordinate.IsEssentiallyEuclideanCoord`. -/
theorem isEssentiallyEuclideanCoord_def : C.IsEssentiallyEuclideanCoord ↔
    ∀ v w : Fin d → ℤ, (BG C).edist v w = (Euc d).edist v w := Iff.rfl
/-- The left ray `{y | C.coord y 0 < C.coord x 0 - R}` in `Set.univ \ C.blockBall x R`. -/
def leftRay (hd : 0 < d) (x : VG L) (R : ℕ) : Set (VG L) :=
  {y | C.coord y ⟨0, hd⟩ < C.coord x ⟨0, hd⟩ - (R : ℤ)}
/-- The right ray `{y | C.coord x 0 + R < C.coord y 0}` in `Set.univ \ C.blockBall x R`. -/
def rightRay (hd : 0 < d) (x : VG L) (R : ℕ) : Set (VG L) :=
  {y | C.coord x ⟨0, hd⟩ + (R : ℤ) < C.coord y ⟨0, hd⟩}
/-- Membership in `C.leftRay hd x R`. -/
@[simp, grind =] theorem mem_leftRay (hd : 0 < d) {x y : VG L} {R : ℕ} :
    y ∈ C.leftRay hd x R ↔ C.coord y ⟨0, hd⟩ < C.coord x ⟨0, hd⟩ - (R : ℤ) := Iff.rfl
/-- Membership in `C.rightRay hd x R`. -/
@[simp, grind =] theorem mem_rightRay (hd : 0 < d) {x y : VG L} {R : ℕ} :
    y ∈ C.rightRay hd x R ↔ C.coord x ⟨0, hd⟩ + (R : ℤ) < C.coord y ⟨0, hd⟩ := Iff.rfl
end Basic

local notation "BG " C':max => BlockCoordinate.blockMultigraph C'

private theorem map_stay {M₁ M₂ : SymMultigraph.{0, 0}} (f : M₁.V → M₂.V) {S : Set M₂.V}
    (hf : ∀ e : M₁.E, f (M₁.o e) ∈ S → f (M₁.t e) ∈ S →
      f (M₁.o e) = f (M₁.t e) ∨ ∃ e' : M₂.E, M₂.o e' = f (M₁.o e) ∧ M₂.t e' = f (M₁.t e)) :
    ∀ {a b : M₁.V} (p : M₁.Path a b), (∀ e ∈ p.edges, f (M₁.o e) ∈ S ∧ f (M₁.t e) ∈ S) →
      ∃ q : M₂.Path (f a) (f b), ∀ e' ∈ q.edges, M₂.o e' ∈ S ∧ M₂.t e' ∈ S
  | _, _, .nil, _ => ⟨.nil, fun _ h ↦ nomatch h⟩
  | _, _, .cons e ho ht p, hp => by
      obtain ⟨hoS, htS⟩ := hp e (by simp)
      obtain ⟨q, hq⟩ := map_stay f hf p fun e' he' ↦ hp e' (by simp [he'])
      rcases hf e hoS htS with heq | ⟨e', hoe', hte'⟩
      · have hxy := (congrArg f ht).symm.trans (heq.symm.trans (congrArg f ho))
        exact ⟨q.castEnd hxy rfl, fun d hd ↦ hq d (by rwa [q.edges_cast hxy rfl] at hd)⟩
      · refine ⟨.cons e' (hoe'.trans (congrArg f ho)) (hte'.trans (congrArg f ht)) q,
          fun d hd ↦ (List.mem_cons.mp hd).elim
            (fun h ↦ h ▸ ⟨hoe'.symm ▸ hoS, hte'.symm ▸ htS⟩) (hq d)⟩

private theorem segPath {d : ℕ} (i : Fin d) {S : Set (Fin d → ℤ)} :
    ∀ (k : ℕ) (v : Fin d → ℤ) (t : ℤ), (t - v i).natAbs = k →
      (∀ c : ℤ, min (v i) t ≤ c → c ≤ max (v i) t → update v i c ∈ S) →
      ∃ p : (Euc d).Path v (update v i t), ∀ e ∈ p.edges, (Euc d).o e ∈ S ∧ (Euc d).t e ∈ S
  | 0, v, t, hk, _ => by
      obtain rfl : t = v i := by omega
      rw [update_eq_self]; exact ⟨.nil, fun _ h ↦ nomatch h⟩
  | k + 1, v, t, hk, hS => by
      let s : ℤ := if v i ≤ t then 1 else -1; let v' := update v i (v i + s)
      have hs : (v i ≤ t ∧ s = 1) ∨ (t < v i ∧ s = -1) := by
        dsimp only [s]; split_ifs with h <;> [exact Or.inl ⟨h, rfl⟩; exact Or.inr ⟨by omega, rfl⟩]
      have he : ∑ j : Fin d, (v j - v' j).natAbs = 1 := by
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [v', update_of_ne hj])
          (fun hm ↦ absurd (Finset.mem_univ i) hm)]
        simp only [v', update_self]; omega
      obtain ⟨q, hq⟩ := segPath i k v' t (by simp only [v', update_self]; omega) fun c h1 h2 ↦ by
        simp only [v', update_self, Function.update_idem] at h1 h2 ⊢
        exact hS c (by omega) (by omega)
      let p₀ : (Euc d).Path v (update v' i t) := .cons ⟨(v, v'), he⟩ rfl rfl q
      have hu : (update v' i t : (Euc d).V) = update v i t := show update v' i t = _ by simp [v']
      refine ⟨p₀.castEnd rfl hu, fun e hm ↦ ?_⟩; rw [p₀.edges_cast rfl hu] at hm
      refine (List.mem_cons.mp hm).elim
        (fun h ↦ h ▸ ⟨?_, hS (v i + s) (by omega) (by omega)⟩) (hq e)
      change v ∈ S; rw [← update_eq_self i v]; exact hS (v i) (by omega) (by omega)

private theorem compl_euc {d : ℕ} (hd : 1 < d) (v₀ : Fin d → ℤ) (R : ℕ) :
    (Euc d).IsConnectedSubset (Set.univ \ (Euc d).ball v₀ R) := by
  classical
  let S0 : Set (Fin d → ℤ) := Set.univ \ (Euc d).ball v₀ R
  have mem_iff : ∀ u : Fin d → ℤ, u ∈ S0 ↔ R < ∑ j : Fin d, (v₀ j - u j).natAbs := fun u ↦ by
    change (True ∧ ¬ (Euc d).edist v₀ u ≤ R) ↔ _
    rw [edist_euclideanMultigraph v₀ u, true_and, not_le, Nat.cast_lt]
  have mem_c : ∀ (z : Fin d → ℤ) (j : Fin d), R < (v₀ j - z j).natAbs → z ∈ S0 := fun z j hj ↦
    (mem_iff z).mpr (hj.trans_le (Finset.single_le_sum (f := fun k ↦ (v₀ k - z k).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)))
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this
  let pr : (Fin d → ℤ) → (Fin d → ℤ) := fun z ↦ update z i₀ (v₀ i₀ + (R + 1))
  have pr_mem : ∀ z : Fin d → ℤ, pr z ∈ S0 := fun z ↦
    mem_c _ i₀ (by simp only [pr, update_self]; omega)
  have toHyp : ∀ v : Fin d → ℤ, v ∈ S0 → ∃ (u : Fin d → ℤ) (p : (Euc d).Path v (pr u)),
      ∀ e ∈ p.edges, (Euc d).o e ∈ S0 ∧ (Euc d).t e ∈ S0 := fun vf hv ↦ by
    have hv_s := (mem_iff vf).mp hv
    let t₁ : ℤ := if v₀ i₁ ≤ vf i₁ then vf i₁ + (R + 1) else vf i₁ - (R + 1)
    have ht₁ : (v₀ i₁ ≤ vf i₁ ∧ t₁ = vf i₁ + (R + 1)) ∨ (vf i₁ < v₀ i₁ ∧ t₁ = vf i₁ - (R + 1)) := by
      dsimp only [t₁]; split_ifs with h <;> [exact Or.inl ⟨h, rfl⟩; exact Or.inr ⟨by omega, rfl⟩]
    obtain ⟨p₁, hp₁⟩ := segPath (S := S0) i₁ _ vf t₁ rfl fun c hlo hhi ↦ (mem_iff _).mpr <|
      hv_s.trans_le <| Finset.sum_le_sum fun j _ ↦ by
        by_cases hj : j = i₁
        · subst hj; simp only [update_self]; omega
        · simp [update_of_ne hj]
    let u₁ := update vf i₁ t₁
    obtain ⟨p₂, hp₂⟩ := segPath (S := S0) i₀ _ u₁ (v₀ i₀ + (R + 1)) rfl fun c _ _ ↦
      mem_c _ i₁ (by simp only [u₁, update_of_ne hi01.symm, update_self]; omega)
    refine ⟨u₁, p₁.append p₂, fun e he ↦ ?_⟩
    rw [p₁.edges_append p₂, List.mem_append] at he; exact he.elim (hp₁ e) (hp₂ e)
  intro v hv w hw; obtain ⟨u₁, p₁, hp₁⟩ := toHyp v hv; obtain ⟨u₂, p₂, hp₂⟩ := toHyp w hw
  obtain ⟨pm, hpm⟩ := map_stay (M₁ := Euc d) (M₂ := Euc d) pr (S := S0) (fun e _ _ ↦
    if heq : pr e.1.1 = pr e.1.2 then Or.inl heq else Or.inr <| by
      have hle : ∑ j : Fin d, (pr e.1.1 j - pr e.1.2 j).natAbs ≤
          ∑ j : Fin d, (e.1.1 j - e.1.2 j).natAbs :=
        Finset.sum_le_sum fun j _ ↦ by by_cases hj : j = i₀ <;> simp [pr, hj]
      have h0 : ∑ j : Fin d, (pr e.1.1 j - pr e.1.2 j).natAbs ≠ 0 := fun h0 ↦ heq (funext
        fun j ↦ by have := Finset.sum_eq_zero_iff.mp h0 j (Finset.mem_univ j); omega)
      have hl1 : ∑ j : Fin d, (pr e.1.1 j - pr e.1.2 j).natAbs = 1 := by have := e.2; omega
      exact ⟨⟨(pr e.1.1, pr e.1.2), hl1⟩, rfl, rfl⟩)
    ((euclideanCrystalLattice d (Nat.zero_lt_of_lt hd)).isConnected.2 u₁ u₂).some
    (fun _ _ ↦ ⟨pr_mem _, pr_mem _⟩)
  refine ⟨(p₁.append pm).append p₂.reverse, fun e he ↦ ?_⟩
  rw [(p₁.append pm).edges_append p₂.reverse, p₁.edges_append pm, List.mem_append, List.mem_append]
    at he
  rcases he with (he | he) | he
  · exact hp₁ e he
  · exact hpm e he
  · obtain ⟨ho, ht⟩ := hp₂ ((Euc d).inv e) ((Path.mem_edges_reverse p₂).mp he)
    exact ⟨by rwa [t_inv] at ht, by rwa [o_inv] at ho⟩

section EucCoord
variable {C : BlockCoordinate L d} (hEE : C.IsEssentiallyEuclideanCoord)
include hEE

private theorem adj_euc (v w : Fin d → ℤ) :
    (v ≠ w ∧ ∃ e : (BG C).E, (BG C).o e = v ∧ (BG C).t e = w) ↔
      ∑ i : Fin d, (v i - w i).natAbs = 1 := by
  refine ⟨fun ⟨hne, e, hoe, hte⟩ ↦ ?_, fun h1 ↦ ⟨fun h ↦ by subst h; simp at h1, ?_⟩⟩
  · have h0 := mt (edist_eq_zero_iff (X := BG C) (x := v) (y := w)).mp hne
    have hle : (BG C).edist v w ≤ 1 := hoe ▸ hte ▸ (BG C).edist_o_t_le_one e
    rw [hEE v w, edist_euclideanMultigraph v w] at h0 hle
    have : ∑ i : Fin d, (v i - w i).natAbs ≠ 0 := by exact_mod_cast h0
    have : ∑ i : Fin d, (v i - w i).natAbs ≤ 1 := by exact_mod_cast hle
    omega
  · have hed : (BG C).edist v w = 1 := by
      rw [hEE v w, edist_euclideanMultigraph v w, h1, Nat.cast_one]
    obtain ⟨p, hp⟩ := exists_path_length_eq_edist (hed ▸ (by decide : (1 : ℕ∞) < ⊤))
    have hl : p.length = 1 := by rw [hed] at hp; exact_mod_cast hp
    have hlen : ∀ {a b : (BG C).V} (q : (BG C).Path a b), q.length = 1 →
        ∃ e : (BG C).E, (BG C).o e = a ∧ (BG C).t e = b
      | _, _, .nil, h => by simp at h
      | _, _, .cons e ho ht q, h => ⟨e, ho, ht.trans (q.eq_of_length_zero (Nat.add_right_cancel h))⟩
    exact hlen p hl

/-- Under `IsEssentiallyEuclideanCoord`, `(BG C).assocSimpleGraph` and `Euc d` share edge pairs. -/
theorem range_assocSimpleGraph_eq_euclideanMultigraph :
    Set.range (fun e : (BG C).assocSimpleGraph.E ↦
      ((BG C).assocSimpleGraph.o e, (BG C).assocSimpleGraph.t e)) =
    Set.range (fun e : (Euc d).E ↦ ((Euc d).o e, (Euc d).t e)) := by
  ext ⟨v, w⟩; constructor
  · rintro ⟨⟨⟨a, b⟩, hab⟩, h⟩; exact ⟨⟨(a, b), (adj_euc hEE a b).mp hab⟩, h⟩
  · rintro ⟨⟨⟨a, b⟩, hab⟩, h⟩; exact ⟨⟨(a, b), (adj_euc hEE a b).mpr hab⟩, h⟩

private theorem conn_euc (S0 : Set (Fin d → ℤ)) :
    (BG C).IsConnectedSubset S0 ↔ (Euc d).IsConnectedSubset S0 := by
  classical exact
    ⟨fun h a ha b hb ↦ let ⟨p, hp⟩ := h a ha b hb
      map_stay (M₁ := BG C) (M₂ := Euc d) id (fun e _ _ ↦
        if hl : (BG C).o e = (BG C).t e then Or.inl hl
        else Or.inr ⟨⟨_, (adj_euc hEE _ _).mp ⟨hl, e, rfl, rfl⟩⟩, rfl, rfl⟩) p hp,
     fun h a ha b hb ↦ let ⟨q, hq⟩ := h a ha b hb
      map_stay (M₁ := Euc d) (M₂ := BG C) id (fun e _ _ ↦
        Or.inr ((adj_euc hEE e.1.1 e.1.2).mpr e.2).2) q hq⟩

/-- When `1 < d` and `C.IsEssentiallyEuclideanCoord`, `X \ ℬ(x, R)` is infinite and connected. -/
theorem isConnectedSubset_compl_blockBall_of_one_lt (hd : 1 < d) (x : VG L) (R : ℕ) :
    (Set.univ \ C.blockBall x R).Infinite ∧
      (MG L).IsConnectedSubset (Set.univ \ C.blockBall x R) := by
  have _ : Infinite (VG L) := L.infinite_V
  let S0 : Set (Fin d → ℤ) := Set.univ \ (Euc d).ball (C.coord x) R
  have hpre : Set.univ \ C.blockBall x R = C.coord ⁻¹' S0 := by
    rw [C.blockBall_eq_preimage_ball]; ext y
    change (True ∧ ¬ (BG C).edist (C.coord x) (C.coord y) ≤ R) ↔
      True ∧ ¬ (Euc d).edist (C.coord x) (C.coord y) ≤ R; rw [hEE]
  exact ⟨Set.Infinite.sdiff Set.infinite_univ (C.blockBall_finite x R),
    hpre ▸ (C.isConnectedSubset_preimage_coord_iff S0).mp
      ((conn_euc hEE S0).mpr (compl_euc hd (C.coord x) R))⟩
/-- When `1 < d` and `C.IsEssentiallyEuclideanCoord`, `X \ ℬ(ℬ(z, r'), R)` is infinite/connected. -/
theorem isConnectedSubset_compl_blockSetBall_blockBall_of_one_lt (hd : 1 < d) (z : VG L)
    (r' R : ℕ) : (Set.univ \ C.blockSetBall (C.blockBall z r') R).Infinite ∧
      (MG L).IsConnectedSubset (Set.univ \ C.blockSetBall (C.blockBall z r') R) := by
  rw [C.blockSetBall_blockBall]; exact C.isConnectedSubset_compl_blockBall_of_one_lt hEE hd z _

/-- For `d = 1` and `C.IsEssentiallyEuclideanCoord`, `X \ ℬ(x, R)` splits into two rays. -/
theorem compl_blockBall_eq_union_rays_of_dim_one (hd1 : d = 1) (x : VG L) (R : ℕ) :
    let hd : 0 < d := by omega
    Set.univ \ C.blockBall x R = C.leftRay hd x R ∪ C.rightRay hd x R ∧
      Disjoint (C.leftRay hd x R) (C.rightRay hd x R) ∧
      (C.leftRay hd x R).Infinite ∧ (C.rightRay hd x R).Infinite ∧
      (MG L).IsConnectedSubset (C.leftRay hd x R) ∧
      (MG L).IsConnectedSubset (C.rightRay hd x R) ∧
      ∀ e : (MG L).E, ¬ ((MG L).o e ∈ C.leftRay hd x R ∧ (MG L).t e ∈ C.rightRay hd x R) := by
  intro hd; let z₀ : Fin d := ⟨0, hd⟩
  have hfin1 : ∀ i : Fin d, i = z₀ := fun _ ↦ Fin.ext (by omega)
  have hd1' : ∀ a b : VG L, (C.blockDist a b : ℕ∞) = ((C.coord a z₀ - C.coord b z₀).natAbs : ℕ∞) :=
    fun a b ↦ by
      rw [C.coe_blockDist_eq_blockEdist, blockEdist_def, hEE, edist_euclideanMultigraph,
        Finset.sum_eq_single z₀ (fun j _ hj ↦ absurd (hfin1 j) hj)
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  have hbd : ∀ a b : VG L, C.blockDist a b = (C.coord a z₀ - C.coord b z₀).natAbs :=
    fun a b ↦ by exact_mod_cast hd1' a b
  have hConn : ∀ P : ℤ → Prop, (∀ a b c : ℤ, P a → P b → min a b ≤ c → c ≤ max a b → P c) →
      (MG L).IsConnectedSubset (C.coord ⁻¹' {v : Fin d → ℤ | P (v z₀)}) := fun P hP ↦
    (C.isConnectedSubset_preimage_coord_iff _).mp ((conn_euc hEE _).mpr fun v hv w hw ↦ by
      let vf : Fin d → ℤ := v; let wf : Fin d → ℤ := w
      obtain ⟨p, hp⟩ := segPath (S := {z | P (z z₀)}) z₀ _ vf (wf z₀) rfl fun c hlo hhi ↦ by
        change P (update vf z₀ c z₀); rw [update_self]; exact hP _ _ c hv hw hlo hhi
      have hend : (update vf z₀ (wf z₀) : (Euc d).V) = w :=
        show update vf z₀ (wf z₀) = wf by ext j; rw [hfin1 j]; simp
      exact ⟨p.castEnd rfl hend, fun e he ↦ hp e (by rwa [p.edges_cast rfl hend] at he)⟩)
  have hInf : ∀ s : ℤ, (s = -1 ∨ s = 1) →
      {y : VG L | s * (C.coord y z₀ - C.coord x z₀) > R}.Infinite := fun s hs ↦ by
    let f : ℕ → VG L := fun n ↦ L.action (C.basisEquiv (ofAdd fun _ ↦ s * ((R : ℤ) + 1 + n))) • x
    have hf : ∀ n, C.coord (f n) z₀ = s * ((R : ℤ) + 1 + n) + C.coord x z₀ :=
      fun n ↦ congrFun (C.coord_smul_basisEquiv _ x) _
    refine Set.infinite_of_injective_forall_mem (f := f) (fun m n h ↦ ?_) (fun n ↦ ?_)
    · have := (hf m).symm.trans ((congrArg (C.coord · z₀) h).trans (hf n))
      rcases hs with rfl | rfl <;> omega
    · dsimp; rw [hf]; rcases hs with rfl | rfl <;> omega
  refine ⟨?_, Set.disjoint_left.mpr fun _ hl hr ↦ by simp at hl hr; omega,
    (hInf (-1) (Or.inl rfl)).mono fun _ hy ↦ by simp only [mem_leftRay]; dsimp [z₀] at hy; omega,
    (hInf 1 (Or.inr rfl)).mono fun _ hy ↦ by simp only [mem_rightRay]; dsimp [z₀] at hy; omega,
    hConn (fun t ↦ t < C.coord x z₀ - (R : ℤ)) (fun _ _ _ _ _ _ _ ↦ by omega),
    hConn (fun t ↦ C.coord x z₀ + (R : ℤ) < t) (fun _ _ _ _ _ _ _ ↦ by omega),
    fun e ⟨hl, hr⟩ ↦ ?_⟩
  · ext y; simp only [Set.mem_sdiff, Set.mem_univ, true_and, mem_blockBall, not_le, Set.mem_union,
      mem_leftRay, mem_rightRay, hbd]; dsimp only [z₀]; omega
  · simp only [mem_leftRay, mem_rightRay] at hl hr
    have hs := (C.coe_blockDist_eq_blockEdist _ _).symm ▸
      (C.blockEdist_le_edist _ _).trans ((MG L).edist_o_t_le_one e)
    have : C.blockDist ((MG L).o e) ((MG L).t e) ≤ 1 := by exact_mod_cast hs
    rw [hbd] at this; dsimp only [z₀] at this; omega
end EucCoord
end BlockCoordinate

namespace CrystalLattice
variable {G : Type w} [CommGroup G] [Group.FG G] (L : CrystalLattice.{u, v, w} G)
/-- `L` is essentially Euclidean if it admits an essentially Euclidean block coordinate. -/
def IsEssentiallyEuclidean : Prop := ∃ C : BlockCoordinate L L.dim, C.IsEssentiallyEuclideanCoord
/-- Definitional expansion of `CrystalLattice.IsEssentiallyEuclidean`. -/
theorem isEssentiallyEuclidean_def :
    L.IsEssentiallyEuclidean ↔ ∃ C : BlockCoordinate L L.dim, C.IsEssentiallyEuclideanCoord :=
  Iff.rfl
end CrystalLattice

namespace SymMultigraph
variable {X : SymMultigraph.{u, v}} {Λ : Set X.V} {e : X.E}
/-- Interior directed edges `E_Λ` with both endpoints in `Λ`. -/
def interiorEdges (X : SymMultigraph.{u, v}) (Λ : Set X.V) : Set X.E := {e | X.o e ∈ Λ ∧ X.t e ∈ Λ}
/-- Membership in `X.interiorEdges Λ`. -/
@[simp, grind =] theorem mem_interiorEdges :
    e ∈ X.interiorEdges Λ ↔ X.o e ∈ Λ ∧ X.t e ∈ Λ := Iff.rfl
/-- Boundary directed edges `∂E_Λ` originating in `Λ` and terminating outside `Λ`. -/
def boundaryEdges (X : SymMultigraph.{u, v}) (Λ : Set X.V) : Set X.E := {e | X.o e ∈ Λ ∧ X.t e ∉ Λ}
/-- Membership in `X.boundaryEdges Λ`. -/
@[simp, grind =] theorem mem_boundaryEdges :
    e ∈ X.boundaryEdges Λ ↔ X.o e ∈ Λ ∧ X.t e ∉ Λ := Iff.rfl
end SymMultigraph

private theorem xing_edge {X : SymMultigraph.{u, v}} {A : Finset X.V} :
    ∀ {x y : X.V} (p : X.Path x y), x ∈ A → y ∉ A → ∃ e ∈ p.edges, X.o e ∈ A ∧ X.t e ∉ A
  | _, _, .nil, hx, hy => absurd hx hy
  | _, _, .cons e ho ht p, hx, hy => by
      classical
      exact if hte : X.t e ∈ A then let ⟨d, hd, h1, h2⟩ := xing_edge p (ht ▸ hte) hy
        ⟨d, by simp [hd], h1, h2⟩ else ⟨e, by simp, ho.symm ▸ hx, hte⟩

private theorem ncard_int_lb {X : SymMultigraph.{u, v}} {Λ : Set X.V} (hV : Λ.Finite)
    (hne : Λ.Nonempty) (hc : X.IsConnectedSubset Λ) (hss : X.IsStrictlySymmetric)
    (hE : (X.interiorEdges Λ).Finite) : 2 * (Λ.ncard - 1) ≤ (X.interiorEdges Λ).ncard := by
  classical
  let V₀ := hV.toFinset; let E₀ := hE.toFinset; obtain ⟨v₀, hv₀Λ⟩ := hne
  let EA : Finset X.V → Finset X.E := fun A ↦ E₀.filter fun d ↦ X.o d ∈ A ∧ X.t d ∈ A
  rw [Set.ncard_eq_toFinset_card Λ hV, Set.ncard_eq_toFinset_card _ hE]
  suffices ∀ k (A : Finset X.V), V₀.card - A.card ≤ k → A ⊆ V₀ → v₀ ∈ A →
      2 * (A.card - 1) ≤ (EA A).card → 2 * (V₀.card - 1) ≤ E₀.card from
    this V₀.card {v₀} (Nat.sub_le _ _) (by simp [V₀, hv₀Λ]) (by simp) (by simp)
  intro k; induction k with
  | zero => intro A _ hAV _ _
            have h1 := Finset.card_le_card hAV
            have h2 : (EA A).card ≤ E₀.card := Finset.card_filter_le _ _; omega
  | succ _ ih =>
      intro A _ hAV hv₀ _; by_cases hf : A.card = V₀.card
      · have h2 : (EA A).card ≤ E₀.card := Finset.card_filter_le _ _; omega
      · obtain ⟨w, hwV, hwA⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (lt_of_le_of_ne (Finset.card_le_card hAV) hf)
        obtain ⟨p, hp⟩ := hc v₀ hv₀Λ w (hV.mem_toFinset.mp hwV)
        obtain ⟨e, hep, hoe, hte⟩ := xing_edge p hv₀ hwA
        have hne' : e ≠ X.inv e := fun h ↦ hss e h.symm
        have heA : e ∉ EA A := fun hm ↦ hte (Finset.mem_filter.mp hm).2.2
        have hiA : X.inv e ∉ EA A := fun hm ↦ hte (by simpa using (Finset.mem_filter.mp hm).2.1)
        let A' := insert (X.t e) A
        have hsub : insert e (insert (X.inv e) (EA A)) ⊆ EA A' := fun d hd ↦ by
          simp only [EA, E₀, A', Finset.mem_insert, Finset.mem_filter, Set.Finite.mem_toFinset,
            mem_interiorEdges] at hd ⊢
          rcases hd with rfl | rfl | ⟨hdE, ho, ht⟩
          · exact ⟨hp d hep, Or.inr hoe, Or.inl rfl⟩
          · exact ⟨⟨by simpa using (hp e hep).2, by simpa using (hp e hep).1⟩,
              Or.inl (by simp), Or.inr (by simpa using hoe)⟩
          · exact ⟨hdE, Or.inr ho, Or.inr ht⟩
        have hc2 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hne', heA]),
          Finset.card_insert_of_notMem hiA] at hc2
        have hcA : A'.card = A.card + 1 := Finset.card_insert_of_notMem hte
        have h1A : 1 ≤ A.card := Finset.one_le_card.mpr ⟨v₀, hv₀⟩
        exact ih A' (by omega) (Finset.insert_subset (hV.mem_toFinset.mpr (hp e hep).2) hAV)
          (Finset.mem_insert_of_mem hv₀) (by omega)

private theorem edist_le_one {M₁ M₂ : SymMultigraph.{0, 0}} (f : M₁.V → M₂.V)
    (hf : ∀ e : M₁.E, M₂.edist (f (M₁.o e)) (f (M₁.t e)) ≤ 1) (v w : M₁.V) :
    M₂.edist (f v) (f w) ≤ M₁.edist v w := by
  rw [edist_def]; refine le_iInf fun p ↦ ?_; induction p with
  | nil => exact (edist_self _).le
  | cons e ho ht _ ih =>
      calc M₂.edist _ _ ≤ M₂.edist _ _ + M₂.edist _ _ := edist_triangle _ _ _
        _ ≤ 1 + _ := add_le_add (ho ▸ ht ▸ hf e) ih
        _ = _ := add_comm _ _

private theorem eq_l1 {d : ℕ} {a b : Fin d → ℤ} (h : ∑ k : Fin d, (a k - b k).natAbs = 1) :
    ∃ (i : Fin d) (s : ℤ), (s = 1 ∨ s = -1) ∧ b - a = Pi.single i s := by
  have hex : ∃ i : Fin d, a i ≠ b i := by
    by_contra! ha; exact absurd (h.symm.trans (Finset.sum_eq_zero fun k _ ↦ by simp [ha k]))
      (by decide)
  obtain ⟨i, _⟩ := hex
  have hoth : ∀ j ≠ i, a j = b j := fun j hj ↦ by
    by_contra hne; have := Finset.sum_pair hj.symm (f := fun k ↦ (a k - b k).natAbs)
    have := Finset.sum_le_sum_of_subset (f := fun k ↦ (a k - b k).natAbs)
      (Finset.subset_univ ({i, j} : Finset (Fin d))); omega
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hoth j hj])
    (fun hm ↦ absurd (Finset.mem_univ i) hm)] at h
  exact ⟨i, b i - a i, by omega, funext fun j ↦ by
    rcases eq_or_ne j i with rfl | hj <;> simp [*, Pi.single_eq_of_ne]⟩

private theorem l1_single {d : ℕ} {a b : Fin d → ℤ} (i : Fin d) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (h : b - a = Pi.single i s) : ∑ k : Fin d, (a k - b k).natAbs = 1 := by
  have hk : ∀ k, a k - b k = -(Pi.single (M := fun _ ↦ ℤ) i s k) := fun k ↦ by
    have := congrFun h k; simp only [Pi.sub_apply] at this; omega
  simp_rw [hk]; rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
    (fun hm ↦ absurd (Finset.mem_univ i) hm)]; rcases hs with rfl | rfl <;> simp

private theorem basis_of_symm_gen {G : Type w} [CommGroup G]
    [Module.Free ℤ (Additive G)] {d : ℕ} (hd : d = Module.finrank ℤ (Additive G)) {S : Set G}
    (hSf : S.Finite) (hSle : S.ncard ≤ 2 * d) (h1n : (1 : G) ∉ S)
    (hSi : ∀ {σ : G}, σ ∈ S → σ⁻¹ ∈ S) (hgen : Subgroup.closure S = ⊤) :
    ∃ B : Module.Basis (Fin d) ℤ (Additive G), (∀ i, toMul (B i) ∈ S) ∧
      (∀ i, B.equivFun (B i) = Pi.single i 1) ∧ ∀ σ ∈ S, ∃ (i : Fin d) (s : ℤ),
        (s = 1 ∨ s = -1) ∧ B.equivFun (ofMul σ) = Pi.single i s := by
  classical
  have hSno2 : ∀ σ ∈ S, σ⁻¹ ≠ σ := fun σ hσ heq ↦ h1n <| by
    have h2 : (2 : ℤ) • ofMul σ = 0 := by
      rw [two_zsmul, ← ofMul_mul, show σ * σ = 1 by nth_rw 1 [← heq]; exact inv_mul_cancel σ]
      rfl
    exact (ofMul.injective ((smul_eq_zero.mp h2).resolve_left (by decide))) ▸ hσ
  let _ : Fintype ↥S := hSf.fintype; let idx := Fintype.equivFin ↥S
  let invf : ↥S → ↥S := fun x ↦ ⟨x.1⁻¹, hSi x.2⟩
  have hinvf : Function.Involutive invf := fun x ↦ Subtype.ext (_root_.inv_inv x.1)
  let Sp : Finset ↥S := Finset.univ.filter fun x ↦ idx x < idx (invf x)
  have hSpc : Spᶜ = Sp.image invf := Finset.ext fun x ↦ by
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
      Finset.mem_image, Sp]
    exact ⟨fun hle ↦ ⟨invf x, (hinvf x).symm ▸ lt_of_le_of_ne hle fun h ↦
        hSno2 x.1 x.2 (congrArg Subtype.val (idx.injective h)), hinvf x⟩,
      fun ⟨y, hy, hyx⟩ ↦ by subst hyx; rw [hinvf y]; exact hy.le⟩
  have h2Sp : 2 * Sp.card = Fintype.card ↥S := by
    have ht := Finset.card_add_card_compl Sp
    rw [hSpc, Finset.card_image_of_injective _ hinvf.injective] at ht; omega
  have := (Nat.card_eq_fintype_card (α := ↥S)).symm.trans (Nat.card_coe_set_eq S)
  have hS_sp : ∀ σ ∈ S, ∃ y ∈ Sp, σ = y.1 ∨ σ = y.1⁻¹ := fun σ hσ ↦
    if hm : (⟨σ, hσ⟩ : ↥S) ∈ Sp then ⟨_, hm, Or.inl rfl⟩ else
      let ⟨y, hy, hye⟩ := Finset.mem_image.mp (hSpc ▸ Finset.mem_compl.mpr hm)
      ⟨y, hy, Or.inr (congrArg Subtype.val hye.symm)⟩
  let b₀ : ↥Sp → Additive G := fun x ↦ ofMul x.1.1
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range b₀) := fun a _ ↦
    Subgroup.closure_induction (p := fun x _ ↦ ofMul x ∈ Submodule.span ℤ (Set.range b₀))
      (fun σ hσ ↦ let ⟨y, hy, hr⟩ := hS_sp σ hσ; hr.elim
        (fun h ↦ h ▸ Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩) fun h ↦ by
          rw [h, ofMul_inv]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩))
      (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _) (fun _ _ ↦ Submodule.neg_mem _)
      (hgen ▸ Subgroup.mem_top (toMul a))
  have hd_le : d ≤ Fintype.card ↥Sp := by
    have h1 := finrank_range_le_card (R := ℤ) b₀
    change Module.finrank ℤ ↥(Submodule.span ℤ (Set.range b₀)) ≤ Fintype.card ↥Sp at h1
    rwa [top_unique hspan, finrank_top, ← hd] at h1
  let eF : Fin d ≃ ↥Sp := (Fintype.equivOfCardEq
    ((le_antisymm (by rw [Fintype.card_coe]; omega) hd_le).trans (Fintype.card_fin d).symm)).symm
  let B : Module.Basis (Fin d) ℤ (Additive G) := basisOfTopLeSpanOfCardEqFinrank (b₀ ∘ eF)
    (by rwa [eF.surjective.range_comp b₀]) ((Fintype.card_fin d).trans hd)
  have hBs : ∀ i : Fin d, B.equivFun (B i) = Pi.single i 1 := fun i ↦ funext fun j ↦ by
    simp [B.equivFun_self, Pi.single_apply, eq_comm]
  have hBi : ∀ i : Fin d, B i = ofMul (eF i).1.1 := fun i ↦ by simp [B, b₀]
  refine ⟨B, fun i ↦ by rw [hBi i, toMul_ofMul]; exact (eF i).1.2, hBs, fun σ hσ ↦ ?_⟩
  obtain ⟨y, hy, hr⟩ := hS_sp σ hσ; let i := eF.symm ⟨y, hy⟩
  have hBy : ofMul y.1 = B i := by
    have := hBi i; simp only [i, Equiv.apply_symm_apply] at this; exact this.symm
  exact hr.elim (fun h ↦ ⟨i, 1, Or.inl rfl, by rw [h, hBy, hBs]⟩) fun h ↦
    ⟨i, -1, Or.inr rfl, by rw [h, ofMul_inv, map_neg, hBy, hBs, ← Pi.single_neg]⟩

namespace CrystalLattice
variable {G : Type w} [CommGroup G] [Group.FG G]

/-- Sufficient criterion (`ℕ`-form) for a free-group crystal lattice to be essentially Euclidean. -/
theorem isEssentiallyEuclidean_of_euler_eq (L : CrystalLattice.{u, v, w} G)
    [Module.Free ℤ (Additive G)] (heuler : 2 * L.dim + 2 * Nat.card ((MG L).quotient L.action).V =
      2 + Nat.card ((MG L).quotient L.action).E) : L.IsEssentiallyEuclidean := by
  classical
  let X := MG L; let X₀ := X.quotient L.action; let π := X.quotientProj L.action; let d := L.dim
  obtain ⟨Λ₀, hΛ₀⟩ := L.exists_fundamentalDomain
  have hΛf := hΛ₀.finite_of_quotient_isFinite L.quotient_isCrystal.2
  have hVc : Nat.card X₀.V = Λ₀.ncard := hΛ₀.natCard_eq.symm.trans (Nat.card_coe_set_eq Λ₀)
  have hΛp : 1 ≤ Λ₀.ncard := (Set.ncard_pos hΛf).mpr hΛ₀.2.1; let Ea : Set X.E := {e | X.o e ∈ Λ₀}
  have hEu : X.interiorEdges Λ₀ ∪ X.boundaryEdges Λ₀ = Ea := Set.ext fun e ↦
    ⟨fun h ↦ h.elim And.left And.left,
      fun h ↦ if ht : X.t e ∈ Λ₀ then Or.inl ⟨h, ht⟩ else Or.inr ⟨h, ht⟩⟩
  have hEd : Disjoint (X.interiorEdges Λ₀) (X.boundaryEdges Λ₀) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  let eEq : ↥Ea ≃ X₀.E := Equiv.ofBijective (fun e ↦ π.mapE e.1) ⟨fun e₁ e₂ h ↦ by
      obtain ⟨g, hg⟩ := (X.quotientProj_mapE_eq_iff L.action).mp h
      have hg1 := (hΛ₀.oc_eq.mpr ⟨_, e₂.2, by simpa using congrArg X.o hg⟩).symm.trans
        (hΛ₀.oc_one.mpr e₁.2)
      subst hg1; exact Subtype.ext (by simpa using hg.symm),
    fun e₀ ↦ let ⟨e', he'⟩ := Quotient.mk_surjective e₀
      ⟨⟨L.action (hΛ₀.orbitCoeff (X.o e'))⁻¹ • e', by
        change X.o _ ∈ Λ₀; rw [Aut.o_smul]; exact hΛ₀.inv_mem _⟩,
        (X.quotientProj_mapE_smul L.action _ e').trans he'⟩⟩
  have _ : Finite X₀.E := L.quotient_isCrystal.2.2
  have hEf : Ea.Finite := by have _ := Finite.of_equiv _ eEq.symm; exact Set.toFinite Ea
  have hIf := hEf.subset (hEu ▸ Set.subset_union_left)
  have hBf := hEf.subset (hEu ▸ Set.subset_union_right)
  have hEc : Nat.card X₀.E = (X.interiorEdges Λ₀).ncard + (X.boundaryEdges Λ₀).ncard := by
    rw [← Nat.card_congr eEq, Nat.card_coe_set_eq, ← hEu, Set.ncard_union_eq hEd hIf hBf]
  have hIlb := ncard_int_lb hΛf hΛ₀.2.1 hΛ₀.1 L.isStrictlySymmetric hIf
  have hsub := Nat.sub_add_cancel hΛp; rw [hVc, hEc] at heuler; dsimp only [X, d] at heuler ⊢
  let S : Set G := (fun e ↦ hΛ₀.orbitCoeff (X.t e)) '' X.boundaryEdges Λ₀
  have hSle : S.ncard ≤ 2 * d := (Set.ncard_image_le hBf).trans (by dsimp only [X, d]; omega)
  let step : X.E → G := fun e ↦ hΛ₀.orbitCoeff (X.t e) * (hΛ₀.orbitCoeff (X.o e))⁻¹
  have hstep0 : ∀ e : X.E, step e = 1 ∨ step e ∈ S := fun e ↦ by
    let e₀ := L.action (hΛ₀.orbitCoeff (X.o e))⁻¹ • e
    have ho₀ : X.o e₀ ∈ Λ₀ := by dsimp only [e₀]; rw [Aut.o_smul]; exact hΛ₀.inv_mem _
    have ht₀ : hΛ₀.orbitCoeff (X.t e₀) = step e := by
      dsimp only [e₀, step]; rw [Aut.t_smul, hΛ₀.oc_smul, mul_comm]
    exact if hm : X.t e₀ ∈ Λ₀ then Or.inl (ht₀ ▸ hΛ₀.oc_one.mpr hm)
      else Or.inr (ht₀ ▸ ⟨e₀, ⟨ho₀, hm⟩, rfl⟩)
  have hSi : ∀ {σ : G}, σ ∈ S → σ⁻¹ ∈ S := by
    rintro _ ⟨e, ⟨hoe, hte⟩, rfl⟩
    have hinv : step (X.inv e) = (hΛ₀.orbitCoeff (X.t e))⁻¹ := by simp [step, hΛ₀.oc_one.mpr hoe]
    exact (hinv ▸ hstep0 (X.inv e)).resolve_left fun h1 ↦ hte (hΛ₀.oc_one.mp (inv_eq_one.mp h1))
  have hpath : ∀ {a b : X.V}, X.Path a b →
      hΛ₀.orbitCoeff b * (hΛ₀.orbitCoeff a)⁻¹ ∈ Subgroup.closure S := by
    intro a b p; induction p with | nil => simp | cons e ho ht _ ih =>
      have he : hΛ₀.orbitCoeff (X.t e) * (hΛ₀.orbitCoeff (X.o e))⁻¹ ∈ Subgroup.closure S :=
        show step e ∈ _ from (hstep0 e).elim (fun h ↦ h.symm ▸ Subgroup.one_mem _)
          fun h ↦ Subgroup.subset_closure h
      have hm := Subgroup.mul_mem _ ih (ho ▸ ht ▸ he); rwa [mul_assoc, inv_mul_cancel_left] at hm
  obtain ⟨B, hBS, hBs, hBσ⟩ := basis_of_symm_gen (d := d) (S := S) L.dim_def (hBf.image _) hSle
    (fun ⟨_, he, h1⟩ ↦ he.2 (hΛ₀.oc_one.mp h1)) hSi (eq_top_iff.mpr fun g _ ↦ by
      obtain ⟨x₀, hx₀⟩ := hΛ₀.2.1; simpa [hΛ₀.oc_one.mpr hx₀, hΛ₀.oc_smul] using
        hpath (L.isConnected.2 x₀ (L.action g • x₀)).some)
  let φG : Multiplicative (Fin d → ℤ) ≃* G := MulEquiv.toAdditive.symm
    ((AddEquiv.additiveMultiplicative (Fin d → ℤ)).trans B.equivFun.symm.toAddEquiv)
  let C : BlockCoordinate L d :=
    { subgrp := ⊤, finiteIndex := inferInstance, fundDom := Λ₀
      isFundamentalDomain := ⟨hΛ₀.1, hΛ₀.2.1, fun x ↦ let ⟨g, hg, hu⟩ := hΛ₀.2.2 x
        ⟨⟨g, trivial⟩, hg, fun ⟨g', _⟩ hg' ↦ Subtype.ext (hu g' hg')⟩⟩
      basisEquiv := φG.trans Subgroup.topEquiv.symm }
  have hCc : ∀ x : X.V, C.coord x = B.equivFun (ofMul (hΛ₀.orbitCoeff x)) := fun x ↦ by
    rw [C.coord_def]
    have ho : (C.isFundamentalDomain.orbitCoeff x : G) = hΛ₀.orbitCoeff x :=
      (hΛ₀.oc_eq.mpr (C.isFundamentalDomain.2.2 x).choose_spec.1).symm
    change B.equivFun (ofMul (C.isFundamentalDomain.orbitCoeff x : G)) = _; rw [ho]
  refine ⟨C, fun v w ↦ le_antisymm ?_ ?_⟩
  · refine edist_le_one (M₁ := Euc d) (M₂ := C.blockMultigraph) id (fun e ↦ ?_) v w
    obtain ⟨i, s, hs, hdiff⟩ := eq_l1 e.2
    let σ : G := if s = 1 then toMul (B i) else (toMul (B i))⁻¹
    have hσS : σ ∈ S := hs.elim (fun h ↦ by simp [σ, h, hBS i]) fun h ↦ by simp [σ, h, hSi (hBS i)]
    obtain ⟨e₀, ⟨ho₀, _⟩, horb⟩ := hσS; dsimp only at horb
    have hct : C.coord (X.t e₀) = Pi.single i s := by
      rw [hCc, horb]; rcases hs with rfl | rfl
      · simp only [σ, ↓reduceIte, ofMul_toMul, hBs]
      · simp only [σ, (by decide : (-1 : ℤ) ≠ 1), ↓reduceIte, ofMul_inv, ofMul_toMul, map_neg,
          hBs, ← Pi.single_neg]
    let g₁ := C.basisEquiv (ofAdd e.1.1)
    exact C.blockMultigraph.edist_o_t_le_one ⟨(e.1.1, e.1.2), L.action g₁ • e₀, by
      rw [Aut.o_smul]; dsimp only [g₁]; rw [C.coord_smul_basisEquiv, C.coord_eq_zero_iff.mpr ho₀,
        add_zero], by rw [Aut.t_smul]; dsimp only [g₁]; rw [C.coord_smul_basisEquiv, hct, ← hdiff,
        add_sub_cancel]⟩
  · refine edist_le_one (M₁ := C.blockMultigraph) (M₂ := Euc d) id (fun eb ↦ ?_) v w
    obtain ⟨e, hoe, hte⟩ := eb.2
    have hdiff : eb.1.2 - eb.1.1 = B.equivFun (ofMul (step e)) := by
      rw [← hoe, ← hte, hCc, hCc]; dsimp only [step]
      rw [ofMul_mul, ofMul_inv, map_add, map_neg, sub_eq_add_neg]
    have hl1 : ∑ k : Fin d, (eb.1.1 k - eb.1.2 k).natAbs ≤ 1 := (hstep0 e).elim
      (fun h1 ↦ by
        have h0 : eb.1.2 - eb.1.1 = 0 := by rw [hdiff, h1, ofMul_one, map_zero]
        rw [(sub_eq_zero.mp h0).symm]; simp)
      fun hS' ↦ let ⟨i, s, hs, hB'⟩ := hBσ _ hS'; (l1_single i hs (hdiff.trans hB')).le
    change (Euc d).edist eb.1.1 eb.1.2 ≤ 1; rw [edist_euclideanMultigraph]; exact_mod_cast hl1

/-- Sufficient criterion (`ℝ`-form) for a free-group crystal lattice to be essentially Euclidean. -/
theorem isEssentiallyEuclidean_of_euler_eq_real (L : CrystalLattice.{u, v, w} G)
    [Module.Free ℤ (Additive G)]
    (heuler : (L.dim : ℝ) = 1 - (Nat.card ((MG L).quotient L.action).V : ℝ) +
      (Nat.card ((MG L).quotient L.action).E : ℝ) / 2) : L.IsEssentiallyEuclidean :=
  L.isEssentiallyEuclidean_of_euler_eq <| by
    exact_mod_cast (show (2 * L.dim + 2 * Nat.card ((MG L).quotient L.action).V : ℝ) =
      (2 + Nat.card ((MG L).quotient L.action).E : ℝ) by linarith)

end CrystalLattice
end Papers.arxiv_2208_14917
