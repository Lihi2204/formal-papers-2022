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
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2208_14917.BlockCoord

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic.Linarith

/-!
# Free-Part Splittings, Equivalent Locales, and Reduction to Essentially Euclidean Lattices

Formalizes the free-part/projection splitting of finitely generated abelian groups (`§4.1`),
equivalence of locales, edge-disjoint-union locales (`§4.2`),
comparison of crystal lattices sharing a vertex action, and the
construction of an equivalent essentially Euclidean crystal lattice
(`arXiv:2208.14917v1`).
-/

@[expose] public section
universe u v v' v'' w
namespace Papers.arxiv_2208_14917
open SymMultigraph Multiplicative Additive

/-! ### Free-part splitting and coordinate projection for finitely generated abelian groups -/

/-- A choice of finite-index free abelian subgroup `F ≤ G`, free basis `σ₁, …, σ_d` of `F`, and
projection `coordProj : G →* Multiplicative (Fin d → ℤ)` mapping torsion to `1`. -/
structure FreePartSplitting (G : Type w) [CommGroup G] [Group.FG G] where
  /-- Finite-index free abelian subgroup `F ≤ G`. -/
  freeSubgrp : Subgroup G
  /-- Finite-index witness for `freeSubgrp`. -/
  finiteIndex : freeSubgrp.FiniteIndex
  /-- Free generators `σ₁, …, σ_d` of `freeSubgrp`. -/
  gen : Fin (Module.finrank ℤ (Additive G)) → G
  /-- Each generator lies in `freeSubgrp`. -/
  gen_mem : ∀ j, gen j ∈ freeSubgrp
  /-- Group isomorphism `Multiplicative (Fin d → ℤ) ≃* freeSubgrp`. -/
  basisEquiv : Multiplicative (Fin (Module.finrank ℤ (Additive G)) → ℤ) ≃* freeSubgrp
  /-- `basisEquiv` sends the `j`-th standard unit vector to `gen j`. -/
  basisEquiv_single : ∀ j, basisEquiv (ofAdd (Pi.single j 1)) = ⟨gen j, gen_mem j⟩
  /-- Surjective projection `G →* Multiplicative (Fin d → ℤ)` splitting `basisEquiv`. -/
  coordProj : G →* Multiplicative (Fin (Module.finrank ℤ (Additive G)) → ℤ)
  /-- `coordProj` restricts to `basisEquiv.symm` on `freeSubgrp`. -/
  coordProj_coe_basisEquiv : ∀ v, coordProj (basisEquiv v : G) = v
  /-- Every element in `ker coordProj` has finite order. -/
  isOfFinOrder_of_coordProj_eq_one : ∀ {g : G}, coordProj g = 1 → IsOfFinOrder g

namespace FreePartSplitting
variable {G : Type w} [CommGroup G] [Group.FG G] (S : FreePartSplitting G)

/-- The `j`-th integer coordinate `n_j(g) : ℤ` of `g : G` under `S.coordProj`. -/
def coordInt (g : G) (j : Fin (Module.finrank ℤ (Additive G))) : ℤ := toAdd (S.coordProj g) j
/-- `S.coordProj` is surjective. -/
theorem coordProj_surjective : Function.Surjective S.coordProj := fun v ↦
  ⟨(S.basisEquiv v : G), S.coordProj_coe_basisEquiv v⟩
@[simp] theorem coordInt_mul (g h : G) (j : Fin (Module.finrank ℤ (Additive G))) :
    S.coordInt (g * h) j = S.coordInt g j + S.coordInt h j := by
  simp [coordInt, map_mul, toAdd_mul]
@[simp] theorem coordInt_one (j : Fin (Module.finrank ℤ (Additive G))) :
    S.coordInt 1 j = 0 := by simp [coordInt]
@[simp] theorem coordInt_inv (g : G) (j : Fin (Module.finrank ℤ (Additive G))) :
    S.coordInt g⁻¹ j = -S.coordInt g j := by simp [coordInt, map_inv, toAdd_inv]
@[simp] theorem coordInt_zpow (g : G) (k : ℤ) (j : Fin (Module.finrank ℤ (Additive G))) :
    S.coordInt (g ^ k) j = k * S.coordInt g j := by
  simp [coordInt, map_zpow, toAdd_zpow, Pi.smul_apply]
@[simp] theorem coordInt_gen (k j : Fin (Module.finrank ℤ (Additive G))) :
    S.coordInt (S.gen k) j = if j = k then 1 else 0 := by
  have hg : S.gen k = (S.basisEquiv (ofAdd (Pi.single k 1)) : G) :=
    congrArg Subtype.val (S.basisEquiv_single k).symm
  rw [hg, coordInt, S.coordProj_coe_basisEquiv, toAdd_ofAdd, Pi.single_apply]
/-- Every `g : G` decomposes as `t * (S.basisEquiv (S.coordProj g) : G)` with `t` torsion. -/
theorem exists_torsion_decomp (g : G) :
    ∃ t : G, IsOfFinOrder t ∧ S.coordProj t = 1 ∧ g = t * (S.basisEquiv (S.coordProj g) : G) := by
  let f : G := (S.basisEquiv (S.coordProj g) : G)
  have hf : S.coordProj f = S.coordProj g := S.coordProj_coe_basisEquiv (S.coordProj g)
  have ht : S.coordProj (g * f⁻¹) = 1 := by rw [map_mul, map_inv, hf, mul_inv_cancel]
  exact ⟨g * f⁻¹, S.isOfFinOrder_of_coordProj_eq_one ht, ht, (inv_mul_cancel_right g f).symm⟩
end FreePartSplitting

/-- Every finitely generated abelian group admits a `FreePartSplitting`. -/
theorem nonempty_freePartSplitting (G : Type w) [CommGroup G] [Group.FG G] :
    Nonempty (FreePartSplitting G) := by
  classical
  obtain ⟨ι, j, _, _, p, hp, e, ⟨φ₀⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  let d := Module.finrank ℤ (Additive G)
  let ej : j ≃ Fin (Fintype.card j) := Fintype.equivFin j
  let pjEq : (j → Multiplicative ℤ) ≃* (Fin (Fintype.card j) → Multiplicative ℤ) :=
    { toFun := fun f ↦ f ∘ ej.symm, invFun := fun g ↦ g ∘ ej
      left_inv := fun f ↦ funext fun x ↦ by simp, right_inv := fun g ↦ funext fun x ↦ by simp
      map_mul' := fun _ _ ↦ rfl }
  let φ₁ : G ≃* (Fin (Fintype.card j) → Multiplicative ℤ) ×
      ((i : ι) → Multiplicative (ZMod (p i ^ e i))) :=
    φ₀.trans (pjEq.prodCongr (MulEquiv.refl _))
  have hd : d = Fintype.card j := finrank_additive_eq_free_rank hp φ₁
  let ed : Fin d ≃ Fin (Fintype.card j) := finCongr hd
  let eF : Multiplicative (Fin d → ℤ) ≃* (Fin (Fintype.card j) → Multiplicative ℤ) :=
    { toFun := fun v i ↦ ofAdd ((toAdd v : Fin d → ℤ) (ed.symm i))
      invFun := fun w ↦ ofAdd (fun k : Fin d ↦ (toAdd (w (ed k)) : ℤ))
      left_inv := fun v ↦ toAdd.injective (funext fun k ↦ by simp)
      right_inv := fun w ↦ funext fun i ↦ by simp
      map_mul' := fun _ _ ↦ rfl }
  let ιF : Multiplicative (Fin d → ℤ) →* G :=
    φ₁.symm.toMonoidHom.comp ((MonoidHom.inl _ _).comp eF.toMonoidHom)
  have hιF_inj : Function.Injective ιF :=
    φ₁.symm.injective.comp fun a b hab ↦ eF.injective (congrArg Prod.fst hab)
  let F : Subgroup G := ιF.range
  let bEq : Multiplicative (Fin d → ℤ) ≃* F := MonoidHom.ofInjective hιF_inj
  have _ : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have hFinT : Finite ((i : ι) → Multiplicative (ZMod (p i ^ e i))) := inferInstance
  have hQuotSurj : Function.Surjective
      (fun t : (i : ι) → Multiplicative (ZMod (p i ^ e i)) ↦
        (QuotientGroup.mk (φ₁.symm (1, t)) : G ⧸ F)) := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨(φ₁ g).2, (QuotientGroup.eq).mpr ?_⟩
    refine ⟨eF.symm (φ₁ g).1, φ₁.injective ?_⟩
    change φ₁ (ιF (eF.symm (φ₁ g).1)) = φ₁ ((φ₁.symm (1, (φ₁ g).2))⁻¹ * g)
    simp only [ιF, MonoidHom.comp_apply, MonoidHom.inl_apply, map_mul, map_inv,
      MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, eF.apply_symm_apply]
    ext <;> simp
  have hFidx : F.FiniteIndex :=
    Subgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective _ hQuotSurj)
  let proj : G →* Multiplicative (Fin d → ℤ) :=
    eF.symm.toMonoidHom.comp ((MonoidHom.fst _ _).comp φ₁.toMonoidHom)
  refine ⟨⟨F, hFidx, fun k ↦ ιF (ofAdd (Pi.single k 1)), fun k ↦ ⟨_, rfl⟩, bEq,
    fun k ↦ Subtype.ext (MonoidHom.ofInjective_apply (f := ιF) hιF_inj),
    proj,
    fun v ↦ by
      have hcoe : ((bEq v : F) : G) = ιF v := MonoidHom.ofInjective_apply (f := ιF) hιF_inj
      change eF.symm (φ₁ (bEq v : F)).1 = v
      rw [hcoe]
      simp [ιF, eF],
    fun {g} hg ↦ by
      have h1 : (φ₁ g).1 = 1 := eF.symm.injective (hg.trans (map_one eF.symm).symm)
      have hord : IsOfFinOrder ((1, (φ₁ g).2) :
          (Fin (Fintype.card j) → Multiplicative ℤ) ×
            ((i : ι) → Multiplicative (ZMod (p i ^ e i)))) := by
        obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (φ₁ g).2)
        exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Prod.ext (one_pow n) hpow⟩
      have hge : φ₁.symm (1, (φ₁ g).2) = g := by rw [← h1, Prod.mk.eta, φ₁.symm_apply_apply]
      have hres := φ₁.symm.toMonoidHom.isOfFinOrder hord
      exact hge ▸ hres⟩⟩

/-! ### Equivalence of locales and disjoint-union locale -/

private lemma cast_cast_symm {V₁ V₂ : Type u} (h : V₁ = V₂) (x : V₁) : h.symm ▸ (h ▸ x) = x := by
  subst h; rfl
private lemma cast_symm_cast {V₁ V₂ : Type u} (h : V₁ = V₂) (y : V₂) : h ▸ (h.symm ▸ y) = y := by
  subst h; rfl

namespace SymMultigraph
/-- Two locales `X` and `X'` on the same vertex type (`hV : X.V = X'.V`) are equivalent if
their graph metrics are bi-Lipschitz equivalent. -/
def IsEquivalent (X : SymMultigraph.{u, v}) (X' : SymMultigraph.{u, v'})
    (hV : X.V = X'.V := by rfl) : Prop :=
  X.IsLocale ∧ X'.IsLocale ∧ ∃ C C' : ℝ, 1 ≤ C ∧ 1 ≤ C' ∧
    ∀ x y : X.V, (X.dist x y : ℝ) ≤ C * (X'.dist (hV ▸ x) (hV ▸ y) : ℝ) ∧
      (X'.dist (hV ▸ x) (hV ▸ y) : ℝ) ≤ C' * (X.dist x y : ℝ)

theorem isEquivalent_refl {X : SymMultigraph.{u, v}} (hX : X.IsLocale) :
    X.IsEquivalent X rfl :=
  ⟨hX, hX, 1, 1, le_rfl, le_rfl, fun x y ↦ ⟨by simp, by simp⟩⟩

theorem isEquivalent_symm {X : SymMultigraph.{u, v}} {X' : SymMultigraph.{u, v'}}
    {hV : X.V = X'.V} (h : X.IsEquivalent X' hV) : X'.IsEquivalent X hV.symm := by
  obtain ⟨hL, hL', C, C', hC, hC', hbd⟩ := h
  refine ⟨hL', hL, C', C, hC', hC, fun x' y' ↦ ?_⟩
  have hb := hbd (hV.symm ▸ x') (hV.symm ▸ y')
  rw [cast_symm_cast hV x', cast_symm_cast hV y'] at hb
  exact ⟨hb.2, hb.1⟩

private lemma eq_rec_trans {V₁ V₂ V₃ : Type u} (h₁ : V₁ = V₂) (h₂ : V₂ = V₃) (z : V₁) :
    (h₁.trans h₂) ▸ z = h₂ ▸ (h₁ ▸ z) := by
  cases h₁; cases h₂; rfl

theorem isEquivalent_trans {X : SymMultigraph.{u, v}} {X' : SymMultigraph.{u, v'}}
    {X'' : SymMultigraph.{u, v''}} {hV₁ : X.V = X'.V} {hV₂ : X'.V = X''.V}
    (h₁ : X.IsEquivalent X' hV₁) (h₂ : X'.IsEquivalent X'' hV₂) :
    X.IsEquivalent X'' (hV₁.trans hV₂) := by
  obtain ⟨hL, _, C₁, C₁', hC₁, hC₁', hb₁⟩ := h₁
  obtain ⟨_, hL'', C₂, C₂', hC₂, hC₂', hb₂⟩ := h₂
  refine ⟨hL, hL'', C₁ * C₂, C₂' * C₁', by nlinarith, by nlinarith, fun x y ↦ ?_⟩
  obtain ⟨a₁, b₁⟩ := hb₁ x y; obtain ⟨a₂, b₂⟩ := hb₂ (hV₁ ▸ x) (hV₁ ▸ y)
  rw [eq_rec_trans hV₁ hV₂ x, eq_rec_trans hV₁ hV₂ y]
  exact ⟨a₁.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left a₂ (by positivity)),
    b₂.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left b₁ (by positivity))⟩

theorem exists_nat_bounds_of_isEquivalent {X : SymMultigraph.{u, v}} {X' : SymMultigraph.{u, v'}}
    {hV : X.V = X'.V} (h : X.IsEquivalent X' hV) :
    ∃ K K' : ℕ, 1 ≤ K ∧ 1 ≤ K' ∧ ∀ x y : X.V,
      X.edist x y ≤ K * X'.edist (hV ▸ x) (hV ▸ y) ∧
      X'.edist (hV ▸ x) (hV ▸ y) ≤ K' * X.edist x y := by
  obtain ⟨⟨hc, _⟩, ⟨hc', _⟩, C, C', hC, hC', hb⟩ := h
  obtain ⟨K, hCK⟩ := exists_nat_ge C; obtain ⟨K', hC'K'⟩ := exists_nat_ge C'
  refine ⟨max K 1, max K' 1, le_max_right _ _, le_max_right _ _, fun x y ↦ ?_⟩
  obtain ⟨a, b⟩ := hb x y
  have hx : X.edist x y < ⊤ := edist_lt_top_of_isConnected hc x y
  have hy : X'.edist (hV ▸ x) (hV ▸ y) < ⊤ := edist_lt_top_of_isConnected hc' _ _
  have ha' : (X.dist x y : ℝ) ≤ ((max K 1 : ℕ) : ℝ) * (X'.dist (hV ▸ x) (hV ▸ y) : ℝ) :=
    a.trans (mul_le_mul_of_nonneg_right
      (hCK.trans (by exact_mod_cast le_max_left K 1)) (Nat.cast_nonneg _))
  have hb' : (X'.dist (hV ▸ x) (hV ▸ y) : ℝ) ≤ ((max K' 1 : ℕ) : ℝ) * (X.dist x y : ℝ) :=
    b.trans (mul_le_mul_of_nonneg_right
      (hC'K'.trans (by exact_mod_cast le_max_left K' 1)) (Nat.cast_nonneg _))
  have haN : X.dist x y ≤ max K 1 * X'.dist (hV ▸ x) (hV ▸ y) := by exact_mod_cast ha'
  have hbN : X'.dist (hV ▸ x) (hV ▸ y) ≤ max K' 1 * X.dist x y := by exact_mod_cast hb'
  rw [← coe_dist_eq_edist hx, ← coe_dist_eq_edist hy]
  exact ⟨by exact_mod_cast haN, by exact_mod_cast hbN⟩

theorem exists_diam_le_of_isEquivalent {X : SymMultigraph.{u, v}} {X' : SymMultigraph.{u, v'}}
    {hV : X.V = X'.V} (h : X.IsEquivalent X' hV) :
    ∃ K K' : ℕ, 1 ≤ K ∧ 1 ≤ K' ∧ ∀ Λ : Set X.V,
      X.diam Λ ≤ K * X'.diam ((fun x ↦ hV ▸ x) '' Λ) ∧
      X'.diam ((fun x ↦ hV ▸ x) '' Λ) ≤ K' * X.diam Λ := by
  obtain ⟨K, K', hK, hK', hbd⟩ := exists_nat_bounds_of_isEquivalent h
  refine ⟨K, K', hK, hK', fun Λ ↦ ⟨?_, ?_⟩⟩
  · rw [diam_def]; refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ (hbd x y).1.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (bot_le : (0 : ℕ∞) ≤ K)
    rw [diam_def]
    exact le_iSup₂_of_le (hV ▸ x) ⟨x, hx, rfl⟩ (le_iSup₂_of_le (hV ▸ y) ⟨y, hy, rfl⟩ le_rfl)
  · rw [diam_def]; refine iSup₂_le ?_; rintro _ ⟨x, hx, rfl⟩; refine iSup₂_le ?_
    rintro _ ⟨y, hy, rfl⟩
    refine (hbd x y).2.trans (mul_le_mul_of_nonneg_left ?_ (bot_le : (0 : ℕ∞) ≤ K'))
    rw [diam_def]; exact le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)

theorem exists_ball_subset_of_isEquivalent {X : SymMultigraph.{u, v}} {X' : SymMultigraph.{u, v'}}
    {hV : X.V = X'.V} (h : X.IsEquivalent X' hV) (R : ℕ) :
    ∃ R' : ℕ, ∀ x y : X.V, y ∈ X.ball x R → (hV ▸ y) ∈ X'.ball (hV ▸ x) R' := by
  obtain ⟨_, K', _, _, hbd⟩ := exists_nat_bounds_of_isEquivalent h
  refine ⟨K' * R, fun x y hy ↦ mem_ball.mpr <| (hbd x y).2.trans ?_⟩
  rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left (mem_ball.mp hy) (bot_le : (0 : ℕ∞) ≤ K')

/-- The edge-disjoint-union multigraph `X ∪_E X'` on the shared vertex set. -/
def edgeSum (X : SymMultigraph.{u, v}) (X' : SymMultigraph.{u, v'})
    (hV : X.V = X'.V := by rfl) : SymMultigraph.{u, max v v'} where
  V := X.V
  E := ULift.{v'} X.E ⊕ ULift.{v} X'.E
  o | .inl e => X.o e.down
    | .inr e => hV.symm ▸ X'.o e.down
  t | .inl e => X.t e.down
    | .inr e => hV.symm ▸ X'.t e.down
  inv | .inl e => .inl ⟨X.inv e.down⟩
      | .inr e => .inr ⟨X'.inv e.down⟩
  inv_inv | .inl e => by simp | .inr e => by simp
  o_inv | .inl e => by simp | .inr e => by simp
  t_inv | .inl e => by simp | .inr e => by simp

/-- Canonical inclusion `X → X.edgeSum X' hV`. -/
def edgeSumInl (X : SymMultigraph.{u, v}) (X' : SymMultigraph.{u, v'})
    (hV : X.V = X'.V := by rfl) : X.Hom (X.edgeSum X' hV) where
  mapV := id; mapE e := .inl ⟨e⟩; map_o _ := rfl; map_t _ := rfl; map_inv _ := rfl
/-- Canonical inclusion `X' → X.edgeSum X' hV`. -/
def edgeSumInr (X : SymMultigraph.{u, v}) (X' : SymMultigraph.{u, v'})
    (hV : X.V = X'.V := by rfl) : X'.Hom (X.edgeSum X' hV) where
  mapV x' := hV.symm ▸ x'; mapE e' := .inr ⟨e'⟩
  map_o _ := rfl; map_t _ := rfl; map_inv _ := rfl

/-- When `X` and `X'` are equivalent, `X.edgeSum X' hV` is a locale equivalent to both. -/
theorem isEquivalent_edgeSum {X : SymMultigraph.{u, v}} {X' : SymMultigraph.{u, v'}}
    {hV : X.V = X'.V} (h : X.IsEquivalent X' hV) :
    X.IsEquivalent (X.edgeSum X' hV) rfl ∧ (X.edgeSum X' hV).IsEquivalent X' hV := by
  let X'' := X.edgeSum X' hV
  have _ : Nonempty X.V := h.1.1.1
  have hc'' : X''.IsConnected := ⟨h.1.1.1, fun x y ↦
    let ⟨p⟩ := h.1.1.2 x y; ⟨(X.edgeSumInl X' hV).mapPath p⟩⟩
  have hlf'' : X''.IsLocallyFinite := fun x ↦ by
    have h1 : ((fun e : X.E ↦ (Sum.inl ⟨e⟩ : X''.E)) '' X.outEdges x).Finite :=
      (h.1.2 x).image _
    have h2 : ((fun e' : X'.E ↦ (Sum.inr ⟨e'⟩ : X''.E)) '' X'.outEdges (hV ▸ x)).Finite :=
      (h.2.1.2 (hV ▸ x)).image _
    refine (h1.union h2).subset fun e he ↦ ?_
    cases e with
    | inl e₀ => exact Or.inl ⟨e₀.down, he, rfl⟩
    | inr e₀ =>
        refine Or.inr ⟨e₀.down, ?_, rfl⟩
        change X'.o e₀.down = hV ▸ x
        have he' : hV.symm ▸ X'.o e₀.down = x := he
        rw [← he', cast_symm_cast]
  have hLoc'' : X''.IsLocale := ⟨hc'', hlf''⟩
  have hL : X.IsEquivalent X'' rfl := by
    obtain ⟨hLoc, hLoc', C, C', hC, _, hb⟩ := h
    refine ⟨hLoc, hLoc'', C, 1, hC, le_rfl, fun x y ↦ ?_⟩
    have hle : X''.dist x y ≤ X.dist x y := by
      have hX : X.edist x y < ⊤ := edist_lt_top_of_isConnected hLoc.1 x y
      have hX'' : X''.edist (x : X''.V) (y : X''.V) < ⊤ := edist_lt_top_of_isConnected hc'' x y
      have hle' := (X.edgeSumInl X' hV).edist_le x y
      change X''.edist (x : X''.V) (y : X''.V) ≤ X.edist x y at hle'
      rw [← coe_dist_eq_edist hX, ← coe_dist_eq_edist hX''] at hle'
      exact_mod_cast hle'
    have hge : (X.dist x y : ℝ) ≤ C * (X''.dist (x : X''.V) (y : X''.V) : ℝ) := by
      obtain ⟨p, hp⟩ := exists_path_length_eq_dist (edist_lt_top_of_isConnected hc'' x y)
      have hind : ∀ {a b : X''.V} (q : X''.Path a b),
          (X.dist (a : X.V) (b : X.V) : ℝ) ≤ C * (q.length : ℝ) := by
        intro a b q; induction q with
        | nil =>
            rename_i x₀
            rw [X.dist_self (x₀ : X.V)]; simp
        | @cons a m b e ho ht q ih =>
            have htri : X.dist a b ≤ X.dist a (X''.t e) + X.dist (X''.t e) b :=
              dist_triangle (edist_lt_top_of_isConnected hLoc.1 _ _)
                (edist_lt_top_of_isConnected hLoc.1 _ _)
            have he : (X.dist a (X''.t e) : ℝ) ≤ C := by
              cases e with
              | inl e₀ =>
                  have hd1 : X.dist (X.o e₀.down) (X.t e₀.down) ≤ 1 := dist_o_t_le_one e₀.down
                  have ha : X.o e₀.down = a := ho
                  have hb' : X.t e₀.down = X''.t (Sum.inl e₀) := rfl
                  rw [← ha, ← hb']
                  exact (Nat.cast_le.mpr hd1).trans (by simpa using hC)
              | inr e₀ =>
                  have h1 := (hb a (X''.t (Sum.inr e₀))).1
                  have hd' : X'.dist (hV ▸ a) (hV ▸ X''.t (Sum.inr e₀)) ≤ 1 := by
                    have ho' : X'.o e₀.down = hV ▸ a := by
                      have h' : hV.symm ▸ X'.o e₀.down = a := ho; rw [← h', cast_symm_cast]
                    have ht' : X'.t e₀.down = hV ▸ X''.t (Sum.inr e₀) :=
                      (cast_symm_cast hV (X'.t e₀.down)).symm
                    rw [← ho', ← ht']; exact dist_o_t_le_one e₀.down
                  exact h1.trans (by
                    calc C * (X'.dist (hV ▸ a) (hV ▸ X''.t (Sum.inr e₀)) : ℝ)
                        ≤ C * 1 := mul_le_mul_of_nonneg_left (by exact_mod_cast hd') (by positivity)
                      _ = C := mul_one C)
            calc (X.dist a b : ℝ)
                ≤ (X.dist a (X''.t e) : ℝ) + (X.dist (X''.t e) b : ℝ) := by exact_mod_cast htri
              _ ≤ C + C * (q.length : ℝ) := add_le_add he (ht ▸ ih)
              _ = C * ((q.length + 1 : ℕ) : ℝ) := by push_cast; ring
      simpa [hp] using hind p
    have hleR : (X''.dist (x : X''.V) (y : X''.V) : ℝ) ≤ 1 * (X.dist x y : ℝ) := by
      rw [one_mul]; exact_mod_cast hle
    exact ⟨hge, hleR⟩
  exact ⟨hL, isEquivalent_trans (isEquivalent_symm hL) h⟩
end SymMultigraph

/-! ### Comparison of crystal lattices and equivalent essentially Euclidean lattice -/

namespace CrystalLattice
variable {G : Type w} [CommGroup G] [Group.FG G]

private theorem dist_bound_of_same_group
    (A : CrystalLattice.{u, v, w} G) (B : CrystalLattice.{u, v', w} G)
    (hAB : A.toSymMultigraph.V = B.toSymMultigraph.V)
    (hsm : ∀ (g : G) (x : A.toSymMultigraph.V), hAB ▸ (A.action g • x) = B.action g • (hAB ▸ x)) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ x y : A.toSymMultigraph.V,
      B.toSymMultigraph.dist (hAB ▸ x) (hAB ▸ y) ≤ K * A.toSymMultigraph.dist x y := by
  classical
  let X := A.toSymMultigraph; let Y := B.toSymMultigraph
  obtain ⟨Λ₀, hΛ₀⟩ := A.exists_fundamentalDomain
  have hΛf := hΛ₀.finite_of_quotient_isFinite A.quotient_isCrystal.2
  have hEa : {e : X.E | X.o e ∈ Λ₀}.Finite :=
    (hΛf.biUnion fun x _ ↦ A.isLocallyFinite x).subset fun e he ↦
      Set.mem_biUnion he (mem_outEdges.mpr rfl)
  let K : ℕ := max 1 (hEa.toFinset.sup fun e ↦ Y.dist (hAB ▸ X.o e) (hAB ▸ X.t e))
  refine ⟨K, le_max_left _ _, fun x y ↦ ?_⟩
  obtain ⟨p, hp⟩ := exists_path_length_eq_dist (edist_lt_top_of_isConnected A.isConnected x y)
  have hlen : ∀ {a b : X.V} (q : X.Path a b), Y.dist (hAB ▸ a) (hAB ▸ b) ≤ K * q.length := by
    intro a b q; induction q with
    | nil => simp
    | @cons a m b e ho ht q ih =>
        let g := hΛ₀.orbitCoeff (X.o e)
        let e₀ := A.action g⁻¹ • e
        have he₀ : e₀ ∈ hEa.toFinset := hEa.mem_toFinset.mpr <| by
          change X.o (A.action g⁻¹ • e) ∈ Λ₀
          rw [Aut.o_smul]; obtain ⟨y₀, hy₀, hyg⟩ := (hΛ₀.2.2 (X.o e)).choose_spec.1
          have hy' : A.action g • y₀ = X.o e := hyg
          rwa [← hy', map_inv, inv_smul_smul]
        have ho' : X.o e = A.action g • X.o e₀ := by
          dsimp only [e₀]; rw [Aut.o_smul, ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
        have ht' : X.t e = A.action g • X.t e₀ := by
          dsimp only [e₀]; rw [Aut.t_smul, ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
        have heK : Y.dist (hAB ▸ X.o e) (hAB ▸ X.t e) ≤ K := by
          rw [ho', ht', hsm, hsm, Aut.dist_smul]
          exact (Finset.le_sup (f := fun d ↦ Y.dist (hAB ▸ X.o d) (hAB ▸ X.t d)) he₀).trans
            (le_max_right _ _)
        have htri : Y.dist (hAB ▸ a) (hAB ▸ b) ≤
            Y.dist (hAB ▸ a) (hAB ▸ X.t e) + Y.dist (hAB ▸ X.t e) (hAB ▸ b) :=
          dist_triangle (edist_lt_top_of_isConnected B.isConnected (hAB ▸ a) (hAB ▸ X.t e))
            (edist_lt_top_of_isConnected B.isConnected (hAB ▸ X.t e) (hAB ▸ b))
        calc Y.dist (hAB ▸ a) (hAB ▸ b)
            ≤ Y.dist (hAB ▸ a) (hAB ▸ X.t e) + Y.dist (hAB ▸ X.t e) (hAB ▸ b) := htri
          _ = Y.dist (hAB ▸ X.o e) (hAB ▸ X.t e) + Y.dist (hAB ▸ X.t e) (hAB ▸ b) := by rw [ho]
          _ ≤ K + K * q.length := add_le_add heK (ht ▸ ih)
          _ = K * (q.length + 1) := by ring
  simpa [hp] using hlen p

/-- Two crystal lattices for the same group `G` sharing the vertex set and vertex action are
equivalent as locales. -/
theorem isEquivalent_of_same_group (L : CrystalLattice.{u, v, w} G)
    (L' : CrystalLattice.{u, v', w} G) (hV : L.toSymMultigraph.V = L'.toSymMultigraph.V)
    (hact : ∀ (g : G) (x : L.toSymMultigraph.V),
      hV ▸ (L.action g • x) = L'.action g • (hV ▸ x)) :
    L.toSymMultigraph.IsEquivalent L'.toSymMultigraph hV := by
  obtain ⟨K', hK', hbd'⟩ := dist_bound_of_same_group L L' hV hact
  have hact' : ∀ (g : G) (x' : L'.toSymMultigraph.V),
      hV.symm ▸ (L'.action g • x') = L.action g • (hV.symm ▸ x') := fun g x' ↦ by
    have h := hact g (hV.symm ▸ x')
    rw [cast_symm_cast hV x'] at h
    have h2 := congrArg (fun z ↦ hV.symm ▸ z) h.symm
    rwa [cast_cast_symm] at h2
  obtain ⟨K, hK, hbd⟩ := dist_bound_of_same_group L' L hV.symm hact'
  refine ⟨L.isLocale, L'.isLocale, K, K', by exact_mod_cast hK, by exact_mod_cast hK', fun x y ↦ ?_⟩
  have ha := hbd (hV ▸ x) (hV ▸ y)
  rw [cast_cast_symm hV x, cast_cast_symm hV y] at ha
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hbd' x y⟩

/-- Every crystal lattice `L` over `G` with a `FreePartSplitting S` admits an equivalent
essentially Euclidean crystal lattice `L'` over `S.freeSubgrp` sharing the exact same vertices and
`S.freeSubgrp`-action. -/
theorem exists_essentiallyEuclidean_equivalent (L : CrystalLattice.{u, v, w} G)
    (S : FreePartSplitting G) :
    ∃ (L' : CrystalLattice.{u, u, w} S.freeSubgrp)
      (hV : L.toSymMultigraph.V = L'.toSymMultigraph.V),
      (∀ (g : S.freeSubgrp) (x : L.toSymMultigraph.V),
        hV ▸ (L.action g.1 • x) = L'.action g • (hV ▸ x)) ∧
      L'.dim = L.dim ∧ L'.IsEssentiallyEuclidean ∧
      L.toSymMultigraph.IsEquivalent L'.toSymMultigraph hV := by
  classical
  let F := S.freeSubgrp
  let _ : Group.FG F := inferInstance
  obtain ⟨ΛF, hΛF⟩ := exists_isFundamentalDomain (α := L.action.comp F.subtype) L.isConnected
    (fun g x h ↦ Subtype.ext (L.isFree g.1 x h))
    (L.restrictSubgroup F S.finiteIndex).quotient_isCrystal.1
  have hΛFfin : ΛF.Finite := hΛF.finite_of_quotient_isFinite
    (L.restrictSubgroup F S.finiteIndex).quotient_isCrystal.2
  let stepGen : Fin (Module.finrank ℤ (Additive G)) → ℤ → F :=
    fun j s ↦ S.basisEquiv (ofAdd (Pi.single j s))
  let E' : Set (L.toSymMultigraph.V × L.toSymMultigraph.V) := {p | p.1 ≠ p.2 ∧
    ((∃ τ : F, p.1 ∈ (fun y ↦ L.action τ.1 • y) '' ΛF ∧
        p.2 ∈ (fun y ↦ L.action τ.1 • y) '' ΛF) ∨
     (∃ (τ : F) (j : Fin (Module.finrank ℤ (Additive G))) (s : ℤ), (s = 1 ∨ s = -1) ∧
       p.1 ∈ (fun y ↦ L.action τ.1 • y) '' ΛF ∧
       p.2 ∈ (fun y ↦ L.action (τ * stepGen j s).1 • y) '' ΛF))}
  have hE'_symm : ∀ {a b : L.toSymMultigraph.V}, (a, b) ∈ E' → (b, a) ∈ E' := by
    rintro a b ⟨hne, (⟨τ, ha, hb⟩ | ⟨τ, j, s, hs, ha, hb⟩)⟩
    · exact ⟨hne.symm, Or.inl ⟨τ, hb, ha⟩⟩
    · refine ⟨hne.symm, Or.inr
        ⟨τ * stepGen j s, j, -s, by rcases hs with rfl | rfl <;> simp, hb, ?_⟩⟩
      have hinv : (τ * stepGen j s) * stepGen j (-s) = τ := by
        rw [mul_assoc, show stepGen j s * stepGen j (-s) = 1 by
          apply S.basisEquiv.symm.injective
          rw [map_mul, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, ← ofAdd_add,
            ← Pi.single_add, add_neg_cancel, Pi.single_zero, ofAdd_zero, map_one], mul_one]
      rwa [hinv]
  let X' : SymMultigraph.{u, u} :=
    { V := L.toSymMultigraph.V, E := ↥E', o p := p.1.1, t p := p.1.2
      inv p := ⟨(p.1.2, p.1.1), hE'_symm p.2⟩
      inv_inv _ := Subtype.ext (Prod.ext rfl rfl), o_inv _ := rfl, t_inv _ := rfl }
  have hE'_smul : ∀ (g : F) {a b : L.toSymMultigraph.V}, (a, b) ∈ E' →
      (L.action g.1 • a, L.action g.1 • b) ∈ E' := by
    rintro g a b ⟨hne, (⟨τ, ha, hb⟩ | ⟨τ, j, s, hs, ha, hb⟩)⟩
    · refine ⟨fun heq ↦ hne ((L.action g.1).equivV.injective heq), Or.inl ⟨g * τ, ?_, ?_⟩⟩
      · obtain ⟨y, hy, rfl⟩ := ha
        exact ⟨y, hy, by dsimp; rw [map_mul, mul_smul]⟩
      · obtain ⟨y, hy, rfl⟩ := hb
        exact ⟨y, hy, by dsimp; rw [map_mul, mul_smul]⟩
    · refine ⟨fun heq ↦ hne ((L.action g.1).equivV.injective heq),
        Or.inr ⟨g * τ, j, s, hs, ?_, ?_⟩⟩
      · obtain ⟨y, hy, rfl⟩ := ha
        exact ⟨y, hy, by dsimp; rw [map_mul, mul_smul]⟩
      · obtain ⟨y, hy, rfl⟩ := hb; refine ⟨y, hy, ?_⟩
        dsimp
        have hcoe : L.action (τ * stepGen j s).1 • y =
            L.action τ.1 • L.action (stepGen j s).1 • y := by
          rw [Subgroup.coe_mul, map_mul, mul_smul]
        have hgcoe : L.action (g * τ * stepGen j s).1 • y =
            L.action g.1 • L.action (τ * stepGen j s).1 • y := by
          rw [mul_assoc, Subgroup.coe_mul F g (τ * stepGen j s), map_mul, mul_smul]
        exact hgcoe
  let α' : F →* X'.Aut :=
    { toFun g :=
        { equivV := (L.action g.1).equivV
          equivE :=
            { toFun p := ⟨(L.action g.1 • p.1.1, L.action g.1 • p.1.2), hE'_smul g p.2⟩
              invFun p := ⟨(L.action g⁻¹.1 • p.1.1, L.action g⁻¹.1 • p.1.2), hE'_smul g⁻¹ p.2⟩
              left_inv p := Subtype.ext (Prod.ext
                (by change L.action g⁻¹.1 • (L.action g.1 • p.1.1) = p.1.1; simp)
                (by change L.action g⁻¹.1 • (L.action g.1 • p.1.2) = p.1.2; simp))
              right_inv p := Subtype.ext (Prod.ext
                (by change L.action g.1 • (L.action g⁻¹.1 • p.1.1) = p.1.1; simp)
                (by change L.action g.1 • (L.action g⁻¹.1 • p.1.2) = p.1.2; simp)) }
          map_o _ := rfl, map_t _ := rfl, map_inv _ := rfl }
      map_one' := Aut.ext (fun x ↦ by change (L.action (1 : F).1) • x = x; simp)
        (fun p ↦ Subtype.ext (Prod.ext
          (by change L.action (1 : F).1 • p.1.1 = p.1.1; simp)
          (by change L.action (1 : F).1 • p.1.2 = p.1.2; simp)))
      map_mul' g₁ g₂ := Aut.ext (fun x ↦ by
          change L.action (g₁ * g₂).1 • x = L.action g₁.1 • (L.action g₂.1 • x)
          rw [Subgroup.coe_mul, map_mul, mul_smul])
        (fun p ↦ Subtype.ext (Prod.ext
          (by change L.action (g₁ * g₂).1 • p.1.1 = L.action g₁.1 • (L.action g₂.1 • p.1.1)
              rw [Subgroup.coe_mul, map_mul, mul_smul])
          (by change L.action (g₁ * g₂).1 • p.1.2 = L.action g₁.1 • (L.action g₂.1 • p.1.2)
              rw [Subgroup.coe_mul, map_mul, mul_smul]))) }
  have hFree' : ∀ (g : F) (x : X'.V), α' g • x = x → g = 1 :=
    fun g x hx ↦ Subtype.ext (L.isFree g.1 x hx)
  obtain ⟨x₀, hx₀⟩ := hΛF.2.1
  have hIntra : ∀ {a b : L.toSymMultigraph.V} {τ : F},
      a ∈ (fun y ↦ L.action τ.1 • y) '' ΛF → b ∈ (fun y ↦ L.action τ.1 • y) '' ΛF →
      Nonempty (X'.Path a b) := by
    intro a b τ ha hb; by_cases hab : a = b
    · subst hab; exact ⟨.nil⟩
    · exact ⟨.cons ⟨(a, b), hab, Or.inl ⟨τ, ha, hb⟩⟩ rfl rfl .nil⟩
  have hStepNe : ∀ (τ : F) (j : Fin (Module.finrank ℤ (Additive G))) (s : ℤ), (s = 1 ∨ s = -1) →
      L.action τ.1 • x₀ ≠ L.action (τ * stepGen j s).1 • x₀ := by
    intro τ j s hs heq
    have hmul : L.action (τ⁻¹ * (τ * stepGen j s)).1 • x₀ = x₀ := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_smul]
      change (L.action τ.1)⁻¹ • (L.action (τ * stepGen j s).1 • x₀) = x₀
      rw [← heq, inv_smul_smul]
    have h1 : stepGen j s = 1 := by
      have hg1 : (τ⁻¹ * (τ * stepGen j s)).1 = (1 : F).1 :=
        L.isFree (τ⁻¹ * (τ * stepGen j s)).1 x₀ hmul
      have hfg : τ⁻¹ * (τ * stepGen j s) = 1 := Subtype.ext hg1
      rwa [inv_mul_cancel_left] at hfg
    have hv := congrArg (fun z ↦ toAdd (S.basisEquiv.symm z) j) h1
    rw [show stepGen j s = S.basisEquiv (ofAdd (Pi.single j s)) from rfl,
      MulEquiv.symm_apply_apply, toAdd_ofAdd, Pi.single_eq_same, map_one, toAdd_one,
      Pi.zero_apply] at hv
    rcases hs with rfl | rfl <;> omega
  have hWalk : ∀ (n : ℕ) (v : Fin (Module.finrank ℤ (Additive G)) → ℤ),
      ∑ j : Fin (Module.finrank ℤ (Additive G)), (v j).natAbs = n →
      Nonempty (X'.Path x₀ (L.action (S.basisEquiv (ofAdd v)).1 • x₀)) := by
    intro n; induction n with
    | zero =>
        intro v hv
        have hv0 : v = 0 := funext fun j ↦ by
          have := Finset.sum_eq_zero_iff.mp hv j (Finset.mem_univ j)
          exact Int.natAbs_eq_zero.mp this
        subst hv0; change Nonempty (X'.Path x₀ (L.action (S.basisEquiv 1).1 • x₀))
        simp only [map_one, OneMemClass.coe_one, one_smul]; exact ⟨.nil⟩
    | succ n ih =>
        intro v hv
        have hex : ∃ j : Fin (Module.finrank ℤ (Additive G)), v j ≠ 0 := by
          by_contra hall; push Not at hall
          have hz : ∑ j : Fin (Module.finrank ℤ (Additive G)), (v j).natAbs = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by simp [hall j]
          omega
        obtain ⟨j₀, hj₀⟩ := hex
        let s : ℤ := if 0 < v j₀ then 1 else -1
        have hs : s = 1 ∨ s = -1 := by dsimp only [s]; split_ifs <;> simp
        let v' : Fin (Module.finrank ℤ (Additive G)) → ℤ := Function.update v j₀ (v j₀ - s)
        have hv'sum : ∑ j : Fin (Module.finrank ℤ (Additive G)), (v' j).natAbs = n := by
          have h1 := Finset.add_sum_erase Finset.univ (fun j ↦ (v j).natAbs) (Finset.mem_univ j₀)
          have h2 := Finset.add_sum_erase Finset.univ (fun j ↦ (v' j).natAbs) (Finset.mem_univ j₀)
          have hrest : ∑ j ∈ Finset.univ.erase j₀, (v' j).natAbs =
              ∑ j ∈ Finset.univ.erase j₀, (v j).natAbs :=
            Finset.sum_congr rfl fun j hj ↦ by
              simp [v', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          have hdec : (v' j₀).natAbs + 1 = (v j₀).natAbs := by
            simp only [v', Function.update_self, s]; split_ifs <;> omega
          omega
        obtain ⟨p⟩ := ih v' hv'sum
        let τ' : F := S.basisEquiv (ofAdd v')
        have hτeq : τ' * stepGen j₀ s = S.basisEquiv (ofAdd v) := by
          apply S.basisEquiv.symm.injective; ext j
          simp only [τ', stepGen, map_mul, MulEquiv.symm_apply_apply, toAdd_mul, toAdd_ofAdd,
            Pi.add_apply]
          by_cases hj : j = j₀
          · subst hj; dsimp only [v']; rw [Function.update_self, Pi.single_eq_same]; omega
          · dsimp only [v']; rw [Function.update_of_ne hj, Pi.single_eq_of_ne hj, add_zero]
        have he : (L.action τ'.1 • x₀, L.action (τ' * stepGen j₀ s).1 • x₀) ∈ E' :=
          ⟨hStepNe τ' j₀ s hs, Or.inr ⟨τ', j₀, s, hs, ⟨x₀, hx₀, rfl⟩, ⟨x₀, hx₀, rfl⟩⟩⟩
        exact ⟨p.append (.cons ⟨_, he⟩ rfl (congrArg (fun g ↦ L.action g.1 • x₀) hτeq) .nil)⟩
  have hConn' : X'.IsConnected := ⟨⟨x₀⟩, fun a b ↦ by
    have toBase : ∀ z : L.toSymMultigraph.V, Nonempty (X'.Path x₀ z) := fun z ↦ by
      let τ := hΛF.orbitCoeff z
      let v : Fin (Module.finrank ℤ (Additive G)) → ℤ := toAdd (S.basisEquiv.symm τ)
      obtain ⟨p⟩ := hWalk (∑ j, (v j).natAbs) v rfl
      have hτv : S.basisEquiv (ofAdd v) = τ := S.basisEquiv.apply_symm_apply τ
      rw [hτv] at p
      have hτ_mem : (L.action τ.1 • x₀) ∈ (fun y ↦ L.action τ.1 • y) '' ΛF := ⟨x₀, hx₀, rfl⟩
      obtain ⟨q⟩ := hIntra hτ_mem (hΛF.2.2 z).choose_spec.1
      exact ⟨p.append q⟩
    obtain ⟨p₁⟩ := toBase a; obtain ⟨p₂⟩ := toBase b; exact ⟨p₁.reverse.append p₂⟩⟩
  have hLF' : X'.IsLocallyFinite := fun x ↦ by
    let τ := hΛF.orbitCoeff x
    let targetSet : Set L.toSymMultigraph.V := (fun y ↦ L.action τ.1 • y) '' ΛF ∪
      ⋃ (j : Fin (Module.finrank ℤ (Additive G))) (b : Bool),
        (fun y ↦ L.action (τ * stepGen j (if b then 1 else -1)).1 • y) '' ΛF
    have hTfin : targetSet.Finite := (hΛFfin.image _).union
      (Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦ hΛFfin.image _)
    have hinj : Set.InjOn (fun p : X'.E ↦ p.1.2) (X'.outEdges x) := fun p₁ hp₁ p₂ hp₂ heq ↦
      Subtype.ext (Prod.ext ((mem_outEdges.mp hp₁).trans (mem_outEdges.mp hp₂).symm) heq)
    refine (hTfin.subset ?_).of_finite_image hinj
    rintro _ ⟨p, hp, rfl⟩
    have hpx : p.1.1 = x := mem_outEdges.mp hp
    rcases p.2.2 with ⟨τ', hx', hy'⟩ | ⟨τ', j, s, hs, hx', hy'⟩
    · have hτ' : τ' = τ := (hΛF.2.2 x).choose_spec.2 τ' (hpx ▸ hx')
      exact Or.inl (hτ' ▸ hy')
    · have hτ' : τ' = τ := (hΛF.2.2 x).choose_spec.2 τ' (hpx ▸ hx')
      refine Or.inr (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨decide (s = 1), ?_⟩⟩)
      rcases hs with rfl | rfl <;> simpa [hτ'] using hy'
  have hQuot' : (X'.quotient α').IsCrystal := by
    refine ⟨fun e₀ he₀ ↦ ?_, (isFinite_iff_finite_V_of_isLocallyFinite ?_).mpr ?_⟩
    · obtain ⟨e, rfl⟩ := Quotient.mk_surjective e₀
      obtain ⟨g, hg⟩ := (X'.quotientProj_mapE_eq_iff α').mp he₀
      have h1 : α' g • X'.o e = X'.t e := by
        have h := congrArg X'.o hg
        simpa [Aut.o_smul] using h
      have h2 : α' g • X'.t e = X'.o e := by
        have h := congrArg X'.t hg
        simpa [Aut.t_smul] using h
      have hg2 : g * g = 1 := by
        apply hFree' _ e.1.1
        rw [map_mul, mul_smul]; exact (congrArg (α' g • ·) h1).trans h2
      have hadd2 : (2 : ℤ) • toAdd (S.basisEquiv.symm g) = 0 := by
        rw [two_zsmul, ← toAdd_mul, ← map_mul, hg2, map_one, toAdd_one]
      have hg1 : g = 1 := S.basisEquiv.symm.injective (toAdd.injective (by
        rw [map_one, toAdd_one]; exact (smul_eq_zero.mp hadd2).resolve_left (by decide)))
      subst hg1
      have h1' : e.1.1 = e.1.2 := by simpa using h1
      exact e.2.1 h1'
    · exact (isLocallyFinite_iff_of_isCovering (X'.isCovering_quotientProj α' hFree')).mp hLF'
    · have _ : Finite ↥ΛF := hΛFfin.to_subtype
      refine Finite.of_surjective (fun y : ↥ΛF ↦ (X'.quotientProj α').mapV y.1) fun q ↦ ?_
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
      obtain ⟨y, hy, hxy⟩ := (hΛF.2.2 x).choose_spec.1
      refine ⟨⟨y, hy⟩, (X'.quotientProj_mapV_eq_iff α').mpr ⟨(hΛF.2.2 x).choose⁻¹, ?_⟩⟩
      change L.action ((hΛF.2.2 x).choose⁻¹).1 • x = y
      have hxy' : L.action (hΛF.2.2 x).choose.1 • y = x := hxy
      rw [Subgroup.coe_inv, map_inv]
      exact (eq_inv_smul_iff.mpr hxy').symm
  have hrpos' : 0 < Module.finrank ℤ (Additive F) := by
    let eL : Additive F ≃ₗ[ℤ] (Fin (Module.finrank ℤ (Additive G)) → ℤ) :=
      ((MulEquiv.toAdditive S.basisEquiv.symm).trans
        (AddEquiv.additiveMultiplicative
          (Fin (Module.finrank ℤ (Additive G)) → ℤ))).toIntLinearEquiv
    rw [eL.finrank_eq, Module.finrank_pi, Fintype.card_fin]; exact L.rank_pos
  let L' : CrystalLattice.{u, u, w} F :=
    { toSymMultigraph := X', action := α', isConnected := hConn', isFree := hFree',
      rank_pos := hrpos', quotient_isCrystal := hQuot' }
  have hdim' : L'.dim = L.dim := by
    change Module.finrank ℤ (Additive F) = Module.finrank ℤ (Additive G)
    let eL : Additive F ≃ₗ[ℤ] (Fin (Module.finrank ℤ (Additive G)) → ℤ) :=
      ((MulEquiv.toAdditive S.basisEquiv.symm).trans
        (AddEquiv.additiveMultiplicative
          (Fin (Module.finrank ℤ (Additive G)) → ℤ))).toIntLinearEquiv
    rw [eL.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hEE' : L'.IsEssentiallyEuclidean := by
    rw [isEssentiallyEuclidean_def, hdim']
    have hConnS : X'.IsConnectedSubset ΛF := fun a ha b hb ↦ by
      by_cases hab : a = b
      · subst hab; exact ⟨.nil, fun _ h ↦ by cases h⟩
      · let e₀ : X'.E := ⟨(a, b), hab, Or.inl ⟨1,
          ⟨a, ha, by change L.action (1 : F).1 • a = a; simp⟩,
          ⟨b, hb, by change L.action (1 : F).1 • b = b; simp⟩⟩⟩
        refine ⟨.cons e₀ rfl rfl .nil, fun e he ↦ ?_⟩
        rcases List.mem_cons.mp he with rfl | hnil
        · exact ⟨ha, hb⟩
        · cases hnil
    have hFD' : IsFundamentalDomain X' (L'.action.comp (⊤ : Subgroup F).subtype) ΛF :=
      ⟨hConnS, ⟨x₀, hx₀⟩, fun x ↦ ⟨⟨(hΛF.2.2 x).choose, trivial⟩,
        (hΛF.2.2 x).choose_spec.1, fun τ' hτ' ↦ by
          rcases τ' with ⟨τ', _⟩
          exact Subtype.ext ((hΛF.2.2 x).choose_spec.2 τ' hτ')⟩⟩
    let C : BlockCoordinate L' (Module.finrank ℤ (Additive G)) :=
      { subgrp := ⊤, finiteIndex := inferInstance, fundDom := ΛF,
        isFundamentalDomain := hFD',
        basisEquiv := S.basisEquiv.trans Subgroup.topEquiv.symm }
    have hCc : ∀ x : X'.V, C.coord x = toAdd (S.basisEquiv.symm (hΛF.orbitCoeff x)) := fun x ↦ by
      rw [C.coord_def]
      have huniq' : x ∈ (fun y ↦ L.action (hFD'.orbitCoeff x : F).1 • y) '' ΛF :=
        (hFD'.2.2 x).choose_spec.1
      have ho : (hFD'.orbitCoeff x : F) = hΛF.orbitCoeff x :=
        (hΛF.2.2 x).choose_spec.2 (hFD'.orbitCoeff x : F) huniq'
      change toAdd (S.basisEquiv.symm (hFD'.orbitCoeff x : F)) =
        toAdd (S.basisEquiv.symm (hΛF.orbitCoeff x))
      rw [ho]
    have hStepEuc : ∀ {a b : Fin (Module.finrank ℤ (Additive G)) → ℤ},
        ∑ j : Fin (Module.finrank ℤ (Additive G)), (a j - b j).natAbs = 1 →
        C.blockMultigraph.edist a b ≤ 1 := by
      intro a b hab
      have hex : ∃ j : Fin (Module.finrank ℤ (Additive G)), a j ≠ b j := by
        by_contra hall; push Not at hall
        have hz : ∑ j : Fin (Module.finrank ℤ (Additive G)), (a j - b j).natAbs = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [hall j]
        omega
      obtain ⟨j, hj⟩ := hex
      have hoth : ∀ k ≠ j, a k = b k := fun k hk ↦ by
        by_contra hne
        have h1 := Finset.sum_pair hk.symm (f := fun i ↦ (a i - b i).natAbs)
        have h2 := Finset.sum_le_sum_of_subset (f := fun i ↦ (a i - b i).natAbs)
          (Finset.subset_univ ({j, k} : Finset (Fin (Module.finrank ℤ (Additive G)))))
        omega
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hoth k hk])
        (fun hm ↦ absurd (Finset.mem_univ j) hm)] at hab
      let s : ℤ := b j - a j
      have hs : s = 1 ∨ s = -1 := by dsimp only [s]; omega
      let τ := S.basisEquiv (ofAdd a)
      have hτb : τ * stepGen j s = S.basisEquiv (ofAdd b) := by
        apply S.basisEquiv.symm.injective; ext k
        simp only [τ, stepGen, map_mul, MulEquiv.symm_apply_apply, toAdd_mul, toAdd_ofAdd,
          Pi.add_apply]
        rcases eq_or_ne k j with rfl | hne
        · rw [Pi.single_eq_same]; omega
        · rw [Pi.single_eq_of_ne hne, add_zero, hoth k hne]
      have hne : L.action τ.1 • x₀ ≠ L.action (τ * stepGen j s).1 • x₀ := hStepNe τ j s hs
      let e : X'.E := ⟨(L.action τ.1 • x₀, L.action (τ * stepGen j s).1 • x₀),
        hne, Or.inr ⟨τ, j, s, hs, ⟨x₀, hx₀, rfl⟩, ⟨x₀, hx₀, rfl⟩⟩⟩
      have hco : C.coord (X'.o e) = a := by
        change C.coord (L.action τ.1 • x₀) = a
        rw [hCc, show hΛF.orbitCoeff (L.action τ.1 • x₀) = τ from
          ((hΛF.2.2 (L.action τ.1 • x₀)).choose_spec.2 τ ⟨x₀, hx₀, rfl⟩).symm]
        simp [τ]
      have hct : C.coord (X'.t e) = b := by
        change C.coord (L.action (τ * stepGen j s).1 • x₀) = b
        rw [hCc, hτb, show hΛF.orbitCoeff (L.action (S.basisEquiv (ofAdd b)).1 • x₀) =
            S.basisEquiv (ofAdd b) from
          ((hΛF.2.2 (L.action (S.basisEquiv (ofAdd b)).1 • x₀)).choose_spec.2
            (S.basisEquiv (ofAdd b)) ⟨x₀, hx₀, rfl⟩).symm]
        simp
      exact C.blockMultigraph.edist_o_t_le_one ⟨(a, b), e, hco, hct⟩
    have hLeEuc : ∀ {a b : (euclideanMultigraph (Module.finrank ℤ (Additive G))).V}
        (p : (euclideanMultigraph (Module.finrank ℤ (Additive G))).Path a b),
        C.blockMultigraph.edist a b ≤ p.length := by
      intro a b p; induction p with
      | nil => exact (edist_self _).le
      | cons eb ho ht q ih =>
          calc C.blockMultigraph.edist _ _
              ≤ C.blockMultigraph.edist _ ((euclideanMultigraph _).t eb) +
                  C.blockMultigraph.edist ((euclideanMultigraph _).t eb) _ :=
                edist_triangle _ _ _
            _ ≤ 1 + (q.length : ℕ∞) := add_le_add (ho ▸ hStepEuc eb.2) (ht ▸ ih)
            _ = ((Path.cons eb ho ht q).length : ℕ∞) := by
                rw [Path.length_cons]; push_cast; rw [add_comm]
    have hGeEuc : ∀ {a b : C.blockMultigraph.V} (p : C.blockMultigraph.Path a b),
        (euclideanMultigraph (Module.finrank ℤ (Additive G))).edist a b ≤ p.length := by
      intro a b p; induction p with
      | nil => exact (edist_self _).le
      | cons eb ho ht q ih =>
          have h1 : (euclideanMultigraph (Module.finrank ℤ (Additive G))).edist eb.1.1 eb.1.2 ≤
              1 := by
            obtain ⟨e, hoe, hte⟩ := eb.2
            change C.coord (X'.o e) = eb.1.1 at hoe
            change C.coord (X'.t e) = eb.1.2 at hte
            rw [← hoe, ← hte, hCc e.1.1, hCc e.1.2, edist_euclideanMultigraph]
            rcases e.2.2 with ⟨τ, hx, hy⟩ | ⟨τ, j, s, hs, hx, hy⟩
            · have hxτ : hΛF.orbitCoeff e.1.1 = τ := ((hΛF.2.2 e.1.1).choose_spec.2 τ hx).symm
              have hyτ : hΛF.orbitCoeff e.1.2 = τ := ((hΛF.2.2 e.1.2).choose_spec.2 τ hy).symm
              rw [hxτ, hyτ]; simp
            · have hxτ : hΛF.orbitCoeff e.1.1 = τ := ((hΛF.2.2 e.1.1).choose_spec.2 τ hx).symm
              have hyτ : hΛF.orbitCoeff e.1.2 = τ * stepGen j s :=
                ((hΛF.2.2 e.1.2).choose_spec.2 (τ * stepGen j s) hy).symm
              rw [hxτ, hyτ, map_mul, toAdd_mul, Finset.sum_eq_single j]
              · simp only [stepGen, MulEquiv.symm_apply_apply, toAdd_ofAdd, Pi.add_apply,
                  Pi.single_eq_same]
                rcases hs with rfl | rfl
                · norm_num
                · norm_num
              · intro k _ hk
                simp [stepGen, Pi.single_eq_of_ne hk]
              · intro hm; exact absurd (Finset.mem_univ j) hm
          calc (euclideanMultigraph _).edist _ _
              ≤ (euclideanMultigraph _).edist _ (C.blockMultigraph.t eb) +
                  (euclideanMultigraph _).edist (C.blockMultigraph.t eb) _ :=
                edist_triangle _ _ _
            _ ≤ 1 + (q.length : ℕ∞) := add_le_add (ho ▸ h1) (ht ▸ ih)
            _ = ((Path.cons eb ho ht q).length : ℕ∞) := by
                rw [Path.length_cons]; push_cast; rw [add_comm]
    refine ⟨C, fun v w ↦ le_antisymm ?_ ?_⟩
    · change C.blockMultigraph.edist v w ≤
        (euclideanMultigraph (Module.finrank ℤ (Additive G))).edist v w
      rw [(euclideanMultigraph (Module.finrank ℤ (Additive G))).edist_def v w]
      exact le_iInf fun p ↦ hLeEuc p
    · change (euclideanMultigraph (Module.finrank ℤ (Additive G))).edist v w ≤
        C.blockMultigraph.edist v w
      rw [C.blockMultigraph.edist_def v w]
      exact le_iInf fun p ↦ hGeEuc p
  exact ⟨L', rfl, fun _ _ ↦ rfl, hdim', hEE',
    isEquivalent_of_same_group (L.restrictSubgroup F S.finiteIndex) L' rfl fun _ _ ↦ rfl⟩

end CrystalLattice
end Papers.arxiv_2208_14917
