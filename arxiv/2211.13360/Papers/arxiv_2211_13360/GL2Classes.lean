module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Lopes, Manpreet Singh, "Constructing
   an infinite family of quandles from a quandle", arXiv:2211.13360,
   https://arxiv.org/abs/2211.13360. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13360.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CenterFinTwo

/-!
# Conjugation Equivalences, Orbit Components, and $\mathrm{GL}(2, \mathbb{C})$ Conjugacy Classes

Canonical sign-reversal and iteration equivalences for `Quandle.ConjN`, `Inn`-orbit connected
component invariants, conjugacy-class subquandles in groups, and $\mathrm{GL}(2, \mathbb{C})$
conjugacy-class classification and scaling isomorphisms for `arXiv:2211.13360`.
-/

public section

open scoped Quandles

namespace Papers.arxiv_2211_13360

/-! ### Conjugation Equivalences and Iterated-Action Formulas -/

section ConjugationEquivs

/-- Group inversion `g ↦ g⁻¹` induces a canonical quandle isomorphism
`Quandle.ConjN (-m) G ≃◃ Quandle.ConjN m G` intertwining $y^{-m} x y^m$ with $y^m x y^{-m}$. -/
def conjNNegEquiv (m : ℤ) (G : Type*) [Group G] :
    Quandle.ConjN (-m) G ≃◃ Quandle.ConjN m G where
  toFun x := Quandle.ConjN.ofVal x.val⁻¹
  invFun y := Quandle.ConjN.ofVal y.val⁻¹
  left_inv x := Quandle.ConjN.ext (inv_inv x.val)
  right_inv y := Quandle.ConjN.ext (inv_inv y.val)
  map_act' := Quandle.ConjN.ext <| by
    simp only [Quandle.ConjN.act_eq, Quandle.ConjN.val_ofVal, mul_inv_rev, inv_zpow, zpow_neg,
      inv_inv, mul_assoc]

@[simp, grind =] theorem conjNNegEquiv_apply {m : ℤ} {G : Type*} [Group G]
  (x : Quandle.ConjN (-m) G) :
    conjNNegEquiv m G x = Quandle.ConjN.ofVal x.val⁻¹ := by rfl

@[simp, grind =] theorem conjNNegEquiv_symm_apply {m : ℤ} {G : Type*} [Group G]
    (y : Quandle.ConjN m G) :
    (conjNNegEquiv m G).symm y = Quandle.ConjN.ofVal y.val⁻¹ := by rfl

/-- Canonical quandle isomorphism `Quandle.ConjN (-1) G ≃◃ Quandle.Conj G` sending `g` to `g⁻¹`,
reconciling right conjugation `x⁻¹ * y * x` with left conjugation `x * y * x⁻¹`. -/
def conjNNegOneEquivConj (G : Type*) [Group G] :
    Quandle.ConjN (-1) G ≃◃ Quandle.Conj G where
  toFun x := (x.val⁻¹ : G)
  invFun y := Quandle.ConjN.ofVal ((y : G)⁻¹)
  left_inv x := Quandle.ConjN.ext (inv_inv x.val)
  right_inv y := by change ((y : G)⁻¹)⁻¹ = (y : G); simp
  map_act' {x y} := by
    change (x.val ^ (-1 : ℤ) * y.val * x.val ^ (-(-1 : ℤ)))⁻¹ =
      (x.val⁻¹ : G) * (y.val⁻¹ : G) * (x.val⁻¹ : G)⁻¹
    simp only [zpow_neg_one, neg_neg, zpow_one]
    group

@[simp, grind =] theorem conjNNegOneEquivConj_apply {G : Type*} [Group G]
    (x : Quandle.ConjN (-1) G) :
    (conjNNegOneEquivConj G x : G) = x.val⁻¹ := by rfl

@[simp, grind =] theorem conjNNegOneEquivConj_symm_apply {G : Type*} [Group G]
    (y : Quandle.Conj G) :
    (conjNNegOneEquivConj G).symm y = Quandle.ConjN.ofVal ((y : G)⁻¹) := by rfl

/-- Canonical quandle isomorphism identifying `Quandle.Iter n (Quandle.ConjN (-1) G)` with
`Quandle.ConjN (-n) G`. -/
def conjNIterEquiv (n : ℤ) (G : Type*) [Group G] :
    Quandle.Iter n (Quandle.ConjN (-1) G) ≃◃ Quandle.ConjN (-n) G :=
  ((Quandle.Iter.mapEquiv n ((conjNNegEquiv 1 G).trans (Quandle.conjNOneEquivConj G))).trans
    (Quandle.Iter.conjEquivConjN n G)).trans (conjNNegEquiv n G).symm

@[simp, grind =] theorem conjNIterEquiv_apply {n : ℤ} {G : Type*} [Group G]
    (x : Quandle.Iter n (Quandle.ConjN (-1) G)) :
    conjNIterEquiv n G x = Quandle.ConjN.ofVal x.val.val :=
  Quandle.ConjN.ext (inv_inv x.val.val)

@[simp, grind =] theorem conjNIterEquiv_symm_apply {n : ℤ} {G : Type*} [Group G]
    (y : Quandle.ConjN (-n) G) :
    (conjNIterEquiv n G).symm y = Quandle.Iter.ofVal (Quandle.ConjN.ofVal y.val) :=
  Quandle.Iter.ext (Quandle.ConjN.ext (inv_inv y.val))

/-- Action formula in `Quandle.ConjN (-1) G`: `(x ◃ y).val = x.val⁻¹ * y.val * x.val`. -/
theorem conjNNegOne_act_val {G : Type*} [Group G] (x y : Quandle.ConjN (-1) G) :
    (x ◃ y).val = x.val⁻¹ * y.val * x.val := by
  simp [Quandle.ConjN.act_eq]

/-- Action formula in `Quandle.ConjN (-1) G` as an equality in `Quandle.ConjN (-1) G`. -/
theorem conjNNegOne_act {G : Type*} [Group G] (x y : Quandle.ConjN (-1) G) :
    x ◃ y = Quandle.ConjN.ofVal (x.val⁻¹ * y.val * x.val) :=
  Quandle.ConjN.ext (conjNNegOne_act_val x y)

/-- Equivalence `x ◃ y = z ↔ y.val * x.val = x.val * z.val` in `Quandle.ConjN (-1) G`. -/
theorem conjNNegOne_act_eq_iff {G : Type*} [Group G] {x y z : Quandle.ConjN (-1) G} :
    x ◃ y = z ↔ y.val * x.val = x.val * z.val := by
  rw [conjNNegOne_act, Quandle.ConjN.ext_iff, Quandle.ConjN.val_ofVal]
  constructor
  · intro h
    calc y.val * x.val = x.val * (x.val⁻¹ * y.val * x.val) := by group
      _ = x.val * z.val := by rw [h]
  · intro h
    calc x.val⁻¹ * y.val * x.val = x.val⁻¹ * (y.val * x.val) := by group
      _ = x.val⁻¹ * (x.val * z.val) := by rw [h]
      _ = z.val := by group

/-- Iterated inner automorphism formula in any subquandle `U : Subquandle (Quandle.ConjN m G)`. -/
theorem val_pow_innerAut_subquandle_conjN {m : ℤ} {G : Type*} [Group G]
    (U : Subquandle (Quandle.ConjN m G)) (x y : U) (k : ℕ) :
    (((Rack.innerAut x ^ k) y : U) : Quandle.ConjN m G).val =
      x.1.val ^ ((k : ℤ) * m) * y.1.val * x.1.val ^ (-((k : ℤ) * m)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ShelfEquiv.mul_apply, Rack.innerAut_apply, Subrack.coe_act,
      Quandle.ConjN.act_eq, Quandle.ConjN.val_ofVal, ih]
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm ((k : ℤ) * m) m,
      neg_add_rev, zpow_add]
    group

end ConjugationEquivs

/-! ### Connected-Component (`Inn`-Orbit) Subquandles and Invariants -/

section OrbitComponents

/-- Every quandle isomorphism `e : Q₁ ≃◃ Q₂` restricts to `U ≃◃ U.map e` on `U : Subquandle Q₁`. -/
def subquandleMapEquiv {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂] (e : Q₁ ≃◃ Q₂)
    (U : Subquandle Q₁) : U ≃◃ U.map e.toShelfHom where
  toFun u := ⟨e u.1, u.1, u.2, rfl⟩
  invFun v := ⟨e.symm v.1, by
    obtain ⟨u, hu, huv⟩ := v.2
    have heq : u = e.symm v.1 := by rw [← huv]; exact (e.symm_apply_apply u).symm
    exact heq ▸ hu⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.1)
  right_inv v := Subtype.ext (e.apply_symm_apply v.1)
  map_act' := Subtype.ext (e.map_act _ _)

@[simp, grind =] theorem subquandleMapEquiv_apply {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂]
    (e : Q₁ ≃◃ Q₂) (U : Subquandle Q₁) (u : U) :
    ((subquandleMapEquiv e U u : U.map e.toShelfHom) : Q₂) = e u.1 := by rfl

@[simp, grind =] theorem subquandleMapEquiv_symm_apply {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂]
    (e : Q₁ ≃◃ Q₂) (U : Subquandle Q₁) (v : U.map e.toShelfHom) :
    ((subquandleMapEquiv e U).symm v : Q₁) = e.symm v.1 := by rfl

/-- Mapping a subquandle along `e : Q₁ ≃◃ Q₂` and then `e.symm` recovers the subquandle. -/
theorem subquandle_map_symm {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂] (e : Q₁ ≃◃ Q₂)
    (U : Subquandle Q₁) : (U.map e.toShelfHom).map e.symm.toShelfHom = U := by
  ext x
  simp only [Subrack.mem_map, ShelfEquiv.coe_toShelfHom]
  refine ⟨fun ⟨_, ⟨u, hu, rfl⟩, hux⟩ ↦ ?_, fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  rw [e.symm_apply_apply] at hux
  exact hux ▸ hu

private lemma orbitSubquandle_map_le {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂] (f : Q₁ ≃◃ Q₂)
    (a : Q₁) : (orbitSubquandle a).map f.toShelfHom ≤ orbitSubquandle (f a) := by
  intro y hy
  rcases hy with ⟨z, hz, hyz⟩
  change z ∈ orbitSubquandle a at hz
  rw [mem_orbitSubquandle] at hz ⊢
  rcases hz with ⟨⟨g, hg⟩, hgx⟩
  obtain ⟨g', hg'm, hg'⟩ := Rack.exists_innerAutSubgroup_map f.toShelfHom hg
  have hga : g a = z := hgx
  refine ⟨⟨g', hg'm⟩, ?_⟩
  change g' (f.toShelfHom a) = y
  rw [← hg' a, hga]
  exact hyz

/-- Every quandle isomorphism sends the `Inn`-orbit subquandle of `x` to that of `e x`. -/
theorem orbitSubquandle_map {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂] (e : Q₁ ≃◃ Q₂) (x : Q₁) :
    (orbitSubquandle x).map e.toShelfHom = orbitSubquandle (e x) := by
  refine le_antisymm (orbitSubquandle_map_le e x) fun y hy ↦ ?_
  have hsymm := orbitSubquandle_map_le e.symm (e x)
  rw [e.symm_apply_apply] at hsymm
  exact ⟨e.symm y, hsymm ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩

/-- A quandle is a `1`-quandle if and only if it is a trivial shelf. -/
theorem isNQuandle_one_iff_isTrivial {Q : Type*} [Quandle Q] :
    Quandle.IsNQuandle 1 Q ↔ Shelf.IsTrivial Q := by
  rw [Quandle.isNQuandle_iff, Shelf.isTrivial_iff]
  simp only [pow_one, Rack.innerAut_apply]

/-- Trivial connected components coincide with `1`-quandle connected components. -/
theorem trivialComponents_eq_nQuandleComponents_one (Q : Type*) [Quandle Q] :
    trivialComponents Q = nQuandleComponents 1 Q := by
  ext C
  simp only [mem_trivialComponents, mem_nQuandleComponents, isNQuandle_one_iff_isTrivial]

/-- Every quandle isomorphism induces a bijection between sets of `k`-quandle connected
components. -/
def nQuandleComponentsEquiv (k : ℕ) {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂] (e : Q₁ ≃◃ Q₂) :
    nQuandleComponents k Q₁ ≃ nQuandleComponents k Q₂ where
  toFun C := ⟨C.1.map e.toShelfHom, by
    rw [mem_nQuandleComponents]
    obtain ⟨⟨x, hx⟩, hC⟩ := mem_nQuandleComponents.mp C.2
    exact ⟨⟨e x, by rw [← hx, orbitSubquandle_map]⟩,
      (Quandle.isNQuandle_congr (subquandleMapEquiv e _)).mp hC⟩⟩
  invFun D := ⟨D.1.map e.symm.toShelfHom, by
    rw [mem_nQuandleComponents]
    obtain ⟨⟨y, hy⟩, hD⟩ := mem_nQuandleComponents.mp D.2
    exact ⟨⟨e.symm y, by rw [← hy, orbitSubquandle_map]⟩,
      (Quandle.isNQuandle_congr (subquandleMapEquiv e.symm _)).mp hD⟩⟩
  left_inv C := Subtype.ext (subquandle_map_symm e C.1)
  right_inv D := Subtype.ext (subquandle_map_symm e.symm D.1)

/-- Every quandle isomorphism induces a bijection between sets of trivial connected components. -/
def trivialComponentsEquiv {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂] (e : Q₁ ≃◃ Q₂) :
    trivialComponents Q₁ ≃ trivialComponents Q₂ where
  toFun C := ⟨C.1.map e.toShelfHom, by
    rw [mem_trivialComponents]
    obtain ⟨⟨x, hx⟩, hC⟩ := mem_trivialComponents.mp C.2
    exact ⟨⟨e x, by rw [← hx, orbitSubquandle_map]⟩,
      (Shelf.isTrivial_congr (subquandleMapEquiv e _)).mp hC⟩⟩
  invFun D := ⟨D.1.map e.symm.toShelfHom, by
    rw [mem_trivialComponents]
    obtain ⟨⟨y, hy⟩, hD⟩ := mem_trivialComponents.mp D.2
    exact ⟨⟨e.symm y, by rw [← hy, orbitSubquandle_map]⟩,
      (Shelf.isTrivial_congr (subquandleMapEquiv e.symm _)).mp hD⟩⟩
  left_inv C := Subtype.ext (subquandle_map_symm e C.1)
  right_inv D := Subtype.ext (subquandle_map_symm e.symm D.1)

/-- If a subquandle `U : Subquandle Q` has infinite type, then `Q` also has infinite type. -/
theorem type_eq_top_of_subquandle {Q : Type*} [Quandle Q] (U : Subquandle Q)
    (hU : Quandle.type U = ⊤) : Quandle.type Q = ⊤ := by
  rw [Quandle.type_eq_top_iff] at hU ⊢
  intro n hn hQ
  refine hU n hn (Quandle.isNQuandle_iff.mpr fun x y ↦ Subtype.ext ?_)
  have hsub : ∀ (k : ℕ) (z : U),
      (((Rack.innerAut x ^ k) z : U) : Q) = (Rack.innerAut (x : Q) ^ k) (z : Q) := by
    intro k z
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', ShelfEquiv.mul_apply, ShelfEquiv.mul_apply,
        Rack.innerAut_apply, Rack.innerAut_apply, Subrack.coe_act, ih]
  rw [hsub n y, Quandle.isNQuandle_iff.mp hQ x.1 y.1]

end OrbitComponents

/-! ### Conjugacy-Class Subquandles of Groups -/

section GroupConjugacy

variable {G : Type*} [Group G]

/-- Two conjugacy-class subquandles in `Quandle.ConjN m G` coincide iff their representatives are
conjugate in `G`. -/
theorem conjClassSubquandle_eq_iff {m : ℤ} {g₁ g₂ : G} :
    conjClassSubquandle m g₁ = conjClassSubquandle m g₂ ↔ IsConj g₁ g₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ Subrack.ext fun _ ↦ ?_⟩
  · have hmem : Quandle.ConjN.ofVal g₁ ∈ conjClassSubquandle m g₁ :=
      self_mem_conjClassSubquandle m g₁
    rw [h] at hmem
    exact mem_conjClassSubquandle.mp hmem
  · simp only [mem_conjClassSubquandle]
    exact ⟨fun hx ↦ hx.trans h, fun hx ↦ hx.trans h.symm⟩

private lemma isConj_innerAutSubgroup_conjN {m : ℤ} {φ : Quandle.ConjN m G ≃◃ Quandle.ConjN m G}
    (hφ : φ ∈ Rack.innerAutSubgroup (Quandle.ConjN m G)) :
    ∀ z : Quandle.ConjN m G, IsConj (φ z).val z.val := by
  rw [Rack.innerAutSubgroup_def] at hφ
  induction hφ using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨a, rfl⟩ := hu
    exact fun z ↦ (isConj_iff.mpr ⟨a.val ^ m, by simp [zpow_neg]⟩).symm
  | one => exact fun z ↦ IsConj.refl z.val
  | mul _ _ _ _ ihu ihv => exact fun z ↦ (ihu _).trans (ihv z)
  | inv u _ ih => intro z; simpa only [ShelfEquiv.apply_inv_self] using (ih (u⁻¹ z)).symm

/-- Whenever every element of `G` admits an `m.natAbs`-th root, the `Inn`-orbit of `ConjN.ofVal g`
in `Quandle.ConjN m G` coincides with `conjClassSubquandle m g`. -/
theorem orbitSubquandle_conjN_eq_conjClassSubquandle {m : ℤ}
    (hroot : ∀ p : G, ∃ q : G, q ^ m.natAbs = p) (g : G) :
    orbitSubquandle (Quandle.ConjN.ofVal g : Quandle.ConjN m G) = conjClassSubquandle m g := by
  ext x
  simp only [mem_orbitSubquandle, MulAction.mem_orbit_iff, mem_conjClassSubquandle]
  refine ⟨?_, fun hconj ↦ ?_⟩
  · rintro ⟨⟨φ, hφ⟩, rfl⟩
    exact isConj_innerAutSubgroup_conjN hφ (Quandle.ConjN.ofVal g)
  · obtain ⟨c, hc⟩ := isConj_iff.mp hconj.symm
    rcases Int.natAbs_eq m with hm | hm
    · obtain ⟨q, hq⟩ := hroot c
      refine ⟨⟨Rack.innerAut (Quandle.ConjN.ofVal q), Rack.innerAut_mem_innerAutSubgroup _⟩,
        Quandle.ConjN.ext ?_⟩
      change q ^ m * g * q ^ (-m) = x.val
      rw [← hc, hm, zpow_neg, zpow_natCast, hq]
    · obtain ⟨q, hq⟩ := hroot c⁻¹
      have hm' : m = -(m.natAbs : ℤ) := hm
      refine ⟨⟨Rack.innerAut (Quandle.ConjN.ofVal q), Rack.innerAut_mem_innerAutSubgroup _⟩,
        Quandle.ConjN.ext ?_⟩
      change q ^ m * g * q ^ (-m) = x.val
      rw [← hc, hm', neg_neg, zpow_neg, zpow_natCast, hq, inv_inv]

/-- Conjugate elements define the same conjugacy-class subquandle. -/
theorem conjClass_eq_of_isConj {g h : G} (hgh : IsConj g h) : conjClass g = conjClass h := by
  rw [conjClass_def, conjClass_def, conjClassSubquandle_eq_iff]
  exact hgh

/-- The conjugacy-class subquandle `conjClass g` coincides with the `Inn`-orbit (connected
component) of `g` in `Quandle.ConjN (-1) G`. -/
theorem coe_conjClass_eq_orbit (g : G) :
    (conjClass g : Set (Quandle.ConjN (-1) G)) =
      MulAction.orbit (Rack.innerAutSubgroup (Quandle.ConjN (-1) G))
        (Quandle.ConjN.ofVal g) := by
  have horb := orbitSubquandle_conjN_eq_conjClassSubquandle (m := -1) (fun p ↦ ⟨p, pow_one p⟩) g
  rw [conjClass_def, ← orbitSubquandle_def]
  exact (congrArg SetLike.coe horb).symm

/-- Canonical quandle isomorphism `conjClass g ≃◃ conjClassConj g⁻¹` restricting
`conjNNegOneEquivConj G`. -/
def conjClassEquivConjClassConj (g : G) : conjClass g ≃◃ conjClassConj g⁻¹ where
  toFun x := ⟨conjNNegOneEquivConj G x.1, by
    rw [mem_conjClassConj_iff, conjNNegOneEquivConj_apply]
    obtain ⟨c, hc⟩ := isConj_iff.mp (mem_conjClass_iff.mp x.2)
    refine isConj_iff.mpr ⟨c, ?_⟩
    have hinv := congrArg Inv.inv hc
    simpa [mul_assoc] using hinv⟩
  invFun y := ⟨(conjNNegOneEquivConj G).symm y.1, by
    rw [mem_conjClass_iff, conjNNegOneEquivConj_symm_apply, Quandle.ConjN.val_ofVal]
    obtain ⟨c, hc⟩ := isConj_iff.mp (mem_conjClassConj_iff.mp y.2)
    refine isConj_iff.mpr ⟨c, ?_⟩
    have hinv := congrArg Inv.inv hc
    simpa [mul_assoc] using hinv⟩
  left_inv x := Subtype.ext ((conjNNegOneEquivConj G).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((conjNNegOneEquivConj G).apply_symm_apply y.1)
  map_act' {x y} := Subtype.ext ((conjNNegOneEquivConj G).map_act x.1 y.1)

@[simp, grind =] theorem conjClassEquivConjClassConj_apply (g : G) (x : conjClass g) :
    ((conjClassEquivConjClassConj g x).1 : G) = x.1.val⁻¹ := by rfl

@[simp, grind =] theorem conjClassEquivConjClassConj_symm_apply (g : G) (y : conjClassConj g⁻¹) :
    ((conjClassEquivConjClassConj g).symm y).1 = Quandle.ConjN.ofVal ((y.1 : G)⁻¹) := by rfl

end GroupConjugacy

/-! ### $\mathrm{GL}(2, \mathbb{C})$ Conjugacy Classes and Scaling Isomorphisms -/

section GL2Classes

@[simp, grind =] theorem lowerTriGL_apply_zero_zero (a d : ℂˣ) (c : ℂ) :
    (lowerTriGL a d c : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (a : ℂ) := by
  simp [lowerTriGL_def, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =] theorem lowerTriGL_apply_zero_one (a d : ℂˣ) (c : ℂ) :
    (lowerTriGL a d c : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
  simp [lowerTriGL_def, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =] theorem lowerTriGL_apply_one_zero (a d : ℂˣ) (c : ℂ) :
    (lowerTriGL a d c : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = c := by
  simp [lowerTriGL_def, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =] theorem lowerTriGL_apply_one_one (a d : ℂˣ) (c : ℂ) :
    (lowerTriGL a d c : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (d : ℂ) := by
  simp [lowerTriGL_def, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem trace_lowerTriGL (a d : ℂˣ) (c : ℂ) :
    (lowerTriGL a d c : Matrix (Fin 2) (Fin 2) ℂ).trace = (a : ℂ) + d := by
  rw [Matrix.trace_fin_two, lowerTriGL_apply_zero_zero, lowerTriGL_apply_one_one]

@[simp] theorem det_lowerTriGL (a d : ℂˣ) (c : ℂ) :
    (lowerTriGL a d c : Matrix (Fin 2) (Fin 2) ℂ).det = (a : ℂ) * d := by
  rw [Matrix.det_fin_two, lowerTriGL_apply_zero_zero, lowerTriGL_apply_zero_one,
    lowerTriGL_apply_one_zero, lowerTriGL_apply_one_one]
  ring

private lemma exists_sq_eq_complex (z : ℂ) : ∃ r : ℂ, r ^ 2 = z :=
  IsAlgClosed.exists_pow_nat_eq z zero_lt_two

private lemma trace_diagGL_pair (μ₁ μ₂ : ℂˣ) :
    (TauCeti.diagGL ![μ₁, μ₂] : Matrix (Fin 2) (Fin 2) ℂ).trace = (μ₁ : ℂ) + μ₂ := by
  rw [TauCeti.trace_diagGL, Fin.sum_univ_two]
  simp

private lemma det_diagGL_pair (μ₁ μ₂ : ℂˣ) :
    (TauCeti.diagGL ![μ₁, μ₂] : Matrix (Fin 2) (Fin 2) ℂ).det = (μ₁ : ℂ) * μ₂ := by
  rw [TauCeti.diagGL_coe, Matrix.det_diagonal, Fin.prod_univ_two]
  simp

private lemma det_jordanGL_one (μ : ℂˣ) :
    (TauCeti.jordanGL μ (1 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det = (μ : ℂ) * μ := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply, TauCeti.det_jordanGL, Units.val_pow_eq_pow_val]
  ring

private lemma det_val_eq_of_isConj {g h : GL (Fin 2) ℂ} (hgh : IsConj g h) :
    (g : Matrix (Fin 2) (Fin 2) ℂ).det = (h : Matrix (Fin 2) (Fin 2) ℂ).det := by
  have hd : Matrix.GeneralLinearGroup.det g = Matrix.GeneralLinearGroup.det h :=
    isConj_iff_eq.mp (Matrix.GeneralLinearGroup.det.map_isConj hgh)
  simpa only [Matrix.GeneralLinearGroup.val_det_apply] using congrArg Units.val hd

private lemma isConj_inv_iff {g h : GL (Fin 2) ℂ} : IsConj g⁻¹ h⁻¹ ↔ IsConj g h := by
  constructor
  · intro hgh
    obtain ⟨c, hc⟩ := isConj_iff.mp hgh
    refine isConj_iff.mpr ⟨c, ?_⟩
    have hinv := congrArg Inv.inv hc
    simpa [mul_assoc] using hinv
  · intro hgh
    obtain ⟨c, hc⟩ := isConj_iff.mp hgh
    refine isConj_iff.mpr ⟨c, ?_⟩
    have hinv := congrArg Inv.inv hc
    simpa [mul_assoc] using hinv

private lemma diagGL_pair_inv (μ₁ μ₂ : ℂˣ) :
    (TauCeti.diagGL ![μ₁, μ₂])⁻¹ = TauCeti.diagGL ![μ₁⁻¹, μ₂⁻¹] := by
  rw [← map_inv]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Every element of `GL (Fin 2) ℂ` is conjugate to a diagonal matrix with distinct eigenvalues,
to a non-semisimple Jordan block `TauCeti.jordanGL μ 1`, or equals a central scalar matrix. -/
theorem gl2_complex_conjugacy_classification (A : GL (Fin 2) ℂ) :
    (∃ μ₁ μ₂ : ℂˣ, μ₁ ≠ μ₂ ∧ IsConj A (TauCeti.diagGL ![μ₁, μ₂])) ∨
      (∃ μ : ℂˣ, IsConj A (TauCeti.jordanGL μ 1)) ∨
      (∃ μ : ℂˣ, A = Matrix.GeneralLinearGroup.scalar (Fin 2) μ) := by
  by_cases hsc : (A : Matrix (Fin 2) (Fin 2) ℂ) ∈ Set.range (Matrix.scalar (Fin 2))
  · refine Or.inr (Or.inr ?_)
    have hmem : A ∈ Subgroup.center (GL (Fin 2) ℂ) :=
      Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr hsc
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hmem
    obtain ⟨μ, hμ⟩ := MonoidHom.mem_range.mp hmem
    exact ⟨μ, hμ.symm⟩
  · set t : ℂ := (A : Matrix (Fin 2) (Fin 2) ℂ).trace with ht
    set d : ℂ := (A : Matrix (Fin 2) (Fin 2) ℂ).det with hd
    have hd0 : d ≠ 0 := by
      rw [hd, ← Matrix.GeneralLinearGroup.val_det_apply]
      exact (Matrix.GeneralLinearGroup.det A).ne_zero
    obtain ⟨r, hr⟩ := exists_sq_eq_complex (t ^ 2 - 4 * d)
    let a : ℂ := (t + r) / 2
    let b : ℂ := (t - r) / 2
    have hab_add : a + b = t := by dsimp [a, b]; ring
    have hab_mul : a * b = d := by
      dsimp [a, b]
      linear_combination -(1 / 4 : ℂ) * hr
    have ha0 : a ≠ 0 := fun h ↦ hd0 (by rw [← hab_mul, h, zero_mul])
    have hb0 : b ≠ 0 := fun h ↦ hd0 (by rw [← hab_mul, h, mul_zero])
    let μ₁ : ℂˣ := Units.mk0 a ha0
    let μ₂ : ℂˣ := Units.mk0 b hb0
    by_cases heq : μ₁ = μ₂
    · refine Or.inr (Or.inl ⟨μ₁, ?_⟩)
      have hab : a = b := congrArg Units.val heq
      refine TauCeti.isConj_jordanGL_one_of_trace_of_det hsc ?_ ?_
      · rw [← ht, ← hab_add, ← hab]; simp [μ₁]; ring
      · rw [← hd, ← hab_mul, ← hab]; simp [μ₁]
    · refine Or.inl ⟨μ₁, μ₂, heq, TauCeti.isConj_diagGL_of_trace_of_det heq ?_ ?_⟩
      · rw [← ht, ← hab_add]; rfl
      · rw [← hd, ← hab_mul]; rfl

@[simp]
theorem coe_glScalarSubquandle (m : ℤ) (a : ℂˣ) :
    (glScalarSubquandle m a : Set (Quandle.ConjN m (GL (Fin 2) ℂ))) =
      {Quandle.ConjN.ofVal (Matrix.GeneralLinearGroup.scalar (Fin 2) a)} := by
  ext x
  simp [SetLike.mem_coe, mem_glScalarSubquandle, Quandle.ConjN.ext_iff]

/-- Equality criterion for diagonal classes $M_{a, b} = M_{c, d}$ in `ConjN m (GL (Fin 2) ℂ)`. -/
theorem glDiagSubquandle_eq_iff (m : ℤ) (a b c d : ℂˣ) :
    glDiagSubquandle m a b = glDiagSubquandle m c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [glDiagSubquandle_def, glDiagSubquandle_def]
  exact conjClassSubquandle_eq_iff.trans (TauCeti.isConj_diagGL_iff a b c d)

/-- Equality criterion for Jordan classes $M_a = M_b$ in `ConjN m (GL (Fin 2) ℂ)`. -/
theorem glJordanSubquandle_eq_iff (m : ℤ) (a b : ℂˣ) :
    glJordanSubquandle m a = glJordanSubquandle m b ↔ a = b := by
  rw [glJordanSubquandle_def, glJordanSubquandle_def]
  exact conjClassSubquandle_eq_iff.trans (TauCeti.isConj_jordanGL_one_iff a b)

/-- Equality criterion for scalar singletons $\{a I\} = \{b I\}$ in `ConjN m (GL (Fin 2) ℂ)`. -/
theorem glScalarSubquandle_eq_iff (m : ℤ) (a b : ℂˣ) :
    glScalarSubquandle m a = glScalarSubquandle m b ↔ a = b := by
  rw [glScalarSubquandle_def, glScalarSubquandle_def]
  exact conjClassSubquandle_eq_iff.trans (TauCeti.isConj_scalar_iff a b)

/-- A diagonal class $M_{a, b}$ is never equal to a Jordan class $M_c$. -/
theorem glDiagSubquandle_ne_glJordanSubquandle (m : ℤ) (a b c : ℂˣ) :
    glDiagSubquandle m a b ≠ glJordanSubquandle m c := by
  rw [glDiagSubquandle_def, glJordanSubquandle_def]
  exact fun h ↦ TauCeti.not_isConj_diagGL_jordanGL_one a b c (conjClassSubquandle_eq_iff.mp h)

/-- A diagonal class $M_{a, b}$ with `a ≠ b` is never equal to a scalar singleton $\{c I\}$. -/
theorem glDiagSubquandle_ne_glScalarSubquandle (m : ℤ) {a b : ℂˣ} (hab : a ≠ b) (c : ℂˣ) :
    glDiagSubquandle m a b ≠ glScalarSubquandle m c := by
  rw [glDiagSubquandle_def, glScalarSubquandle_def]
  exact fun h ↦ TauCeti.not_isConj_scalar_diagGL c hab (conjClassSubquandle_eq_iff.mp h).symm

/-- A Jordan class $M_a$ is never equal to a scalar singleton $\{c I\}$. -/
theorem glJordanSubquandle_ne_glScalarSubquandle (m : ℤ) (a c : ℂˣ) :
    glJordanSubquandle m a ≠ glScalarSubquandle m c := by
  rw [glJordanSubquandle_def, glScalarSubquandle_def]
  exact fun h ↦ TauCeti.not_isConj_scalar_jordanGL_one c a (conjClassSubquandle_eq_iff.mp h).symm

/-- Symmetry of eigenvalue order: `diagClass μ₁ μ₂ = diagClass μ₂ μ₁`. -/
theorem diagClass_comm (μ₁ μ₂ : ℂˣ) : diagClass μ₁ μ₂ = diagClass μ₂ μ₁ := by
  rw [diagClass_def, diagClass_def]
  exact (glDiagSubquandle_eq_iff (-1) μ₁ μ₂ μ₂ μ₁).mpr (Or.inr ⟨rfl, rfl⟩)

/-- `TauCeti.diagGL ![μ₂, μ₁]` belongs to `diagClass μ₁ μ₂`. -/
theorem diagGL_swap_mem_diagClass (μ₁ μ₂ : ℂˣ) :
    Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₂, μ₁]) ∈ diagClass μ₁ μ₂ := by
  rw [diagClass_comm]
  exact mem_diagClass_self μ₂ μ₁

/-- Every Jordan block `TauCeti.jordanGL μ α` with nonzero upper-right entry `α : ℂˣ` belongs to
`jordanClass μ`. -/
theorem jordanGL_mem_jordanClass (μ α : ℂˣ) :
    Quandle.ConjN.ofVal (TauCeti.jordanGL μ (α : ℂ)) ∈ jordanClass μ :=
  mem_jordanClass_iff.mpr (TauCeti.isConj_jordanGL μ α)

/-- When the two eigenvalues coincide, `diagClass μ μ` is the singleton of the scalar matrix `μ`. -/
theorem diagClass_eq_singleton_of_eq (μ : ℂˣ) :
    (diagClass μ μ : Set (Quandle.ConjN (-1) (GL (Fin 2) ℂ))) =
      {Quandle.ConjN.ofVal (Matrix.GeneralLinearGroup.scalar (Fin 2) μ)} := by
  have hdiag : TauCeti.diagGL ![μ, μ] = Matrix.GeneralLinearGroup.scalar (Fin 2) μ := by
    have hconst : ![μ, μ] = fun _ : Fin 2 ↦ μ := by funext i; fin_cases i <;> rfl
    rw [hconst, TauCeti.diagGL_const]
  ext x
  simp only [SetLike.mem_coe, mem_diagClass_iff, hdiag, Set.mem_singleton_iff]
  constructor
  · intro hx
    have heq : Matrix.GeneralLinearGroup.scalar (Fin 2) μ = x.val :=
      TauCeti.eq_of_mem_range_scalar_of_isConj ⟨(μ : ℂ), rfl⟩ hx.symm
    exact Quandle.ConjN.ext heq.symm
  · rintro rfl
    exact IsConj.refl _

/-- For equal eigenvalues, `diagClass μ μ` is a subsingleton. -/
theorem subsingleton_diagClass_self (μ : ℂˣ) : Subsingleton (diagClass μ μ) := by
  refine ⟨fun x y ↦ Subtype.ext ?_⟩
  have hx : x.1 ∈ (diagClass μ μ : Set _) := x.2
  have hy : y.1 ∈ (diagClass μ μ : Set _) := y.2
  rw [diagClass_eq_singleton_of_eq] at hx hy
  rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]

/-- For equal eigenvalues, `diagClass μ μ` is a trivial quandle. -/
theorem isTrivial_diagClass_self (μ : ℂˣ) : Shelf.IsTrivial (diagClass μ μ) := by
  have _ : Subsingleton (diagClass μ μ) := subsingleton_diagClass_self μ
  intro _ _
  exact Subsingleton.elim _ _

/-- Trace-and-determinant characterization of `diagClass μ₁ μ₂` when `μ₁ ≠ μ₂`. -/
theorem mem_diagClass_iff_trace_det {μ₁ μ₂ : ℂˣ} (hne : μ₁ ≠ μ₂)
    {x : Quandle.ConjN (-1) (GL (Fin 2) ℂ)} :
    x ∈ diagClass μ₁ μ₂ ↔
      (x.val : Matrix (Fin 2) (Fin 2) ℂ).trace = (μ₁ : ℂ) + μ₂ ∧
        (x.val : Matrix (Fin 2) (Fin 2) ℂ).det = (μ₁ : ℂ) * μ₂ := by
  constructor
  · intro hx
    rw [mem_diagClass_iff] at hx
    exact ⟨(TauCeti.trace_val_eq_of_isConj hx).trans (trace_diagGL_pair μ₁ μ₂),
      (det_val_eq_of_isConj hx).trans (det_diagGL_pair μ₁ μ₂)⟩
  · rintro ⟨htr, hdet⟩
    exact mem_diagClass_iff.mpr (TauCeti.isConj_diagGL_of_trace_of_det hne htr hdet)

/-- Non-scalar, trace, and determinant characterization of `jordanClass μ`. -/
theorem mem_jordanClass_iff_trace_det {μ : ℂˣ} {x : Quandle.ConjN (-1) (GL (Fin 2) ℂ)} :
    x ∈ jordanClass μ ↔
      (x.val : Matrix (Fin 2) (Fin 2) ℂ) ∉ Set.range (Matrix.scalar (Fin 2)) ∧
        (x.val : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 * (μ : ℂ) ∧
        (x.val : Matrix (Fin 2) (Fin 2) ℂ).det = (μ : ℂ) * μ := by
  constructor
  · intro hx
    rw [mem_jordanClass_iff] at hx
    have hns : (x.val : Matrix (Fin 2) (Fin 2) ℂ) ∉ Set.range (Matrix.scalar (Fin 2)) := by
      intro hsc
      exact TauCeti.not_isConj_of_mem_range_scalar hsc
        (TauCeti.notMem_range_scalar_jordanGL one_ne_zero) hx
    exact ⟨hns, (TauCeti.trace_val_eq_of_isConj hx).trans (TauCeti.trace_jordanGL μ 1),
      (det_val_eq_of_isConj hx).trans (det_jordanGL_one μ)⟩
  · rintro ⟨hns, htr, hdet⟩
    exact mem_jordanClass_iff.mpr (TauCeti.isConj_jordanGL_one_of_trace_of_det hns htr hdet)

/-- Inversion maps `diagClass μ₁ μ₂` bijectively onto `diagClass μ₁⁻¹ μ₂⁻¹`. -/
theorem inv_mem_diagClass_iff {μ₁ μ₂ : ℂˣ} {X : GL (Fin 2) ℂ} :
    Quandle.ConjN.ofVal X⁻¹ ∈ diagClass μ₁⁻¹ μ₂⁻¹ ↔ Quandle.ConjN.ofVal X ∈ diagClass μ₁ μ₂ := by
  simp only [mem_diagClass_iff, ← diagGL_pair_inv]
  exact isConj_inv_iff

/-- Inversion maps `jordanClass μ` bijectively onto `jordanClass μ⁻¹`. -/
theorem inv_mem_jordanClass_iff {μ : ℂˣ} {X : GL (Fin 2) ℂ} :
    Quandle.ConjN.ofVal X⁻¹ ∈ jordanClass μ⁻¹ ↔ Quandle.ConjN.ofVal X ∈ jordanClass μ := by
  have hinv_conj : IsConj (TauCeti.jordanGL μ (1 : ℂ))⁻¹ (TauCeti.jordanGL μ⁻¹ (1 : ℂ)) := by
    have hmul : (TauCeti.jordanGL μ (1 : ℂ))⁻¹ =
        TauCeti.jordanGL μ⁻¹ (-((μ⁻¹ : ℂˣ) : ℂ) ^ 2) := by
      apply mul_left_cancel (a := TauCeti.jordanGL μ (1 : ℂ))
      rw [mul_inv_cancel]
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, pow_two]
    rw [hmul]
    have hne : -((μ⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 (μ⁻¹).ne_zero)
    simpa [Units.val_mk0] using TauCeti.isConj_jordanGL μ⁻¹ (Units.mk0 _ hne)
  simp only [mem_jordanClass_iff]
  exact ⟨fun h ↦ isConj_inv_iff.mp (h.trans hinv_conj.symm),
    fun h ↦ (isConj_inv_iff.mpr h).trans hinv_conj⟩

/-- Every upper-triangular Borel matrix with distinct diagonal entries `μ₁ ≠ μ₂` belongs to
`diagClass μ₁ μ₂`. -/
theorem borel_mem_diagClass {μ₁ μ₂ : ℂˣ} (hne : μ₁ ≠ μ₂) (b : ℂ) :
    Quandle.ConjN.ofVal (TauCeti.GL2Borel.mk μ₁ μ₂ b) ∈ diagClass μ₁ μ₂ := by
  rw [mem_diagClass_iff_trace_det hne]
  exact ⟨by simp [Matrix.trace_fin_two], by simp [Matrix.det_fin_two]⟩

/-- Every lower-triangular matrix with distinct diagonal entries `μ₁ ≠ μ₂` belongs to
`diagClass μ₁ μ₂`. -/
theorem lowerTri_mem_diagClass {μ₁ μ₂ : ℂˣ} (hne : μ₁ ≠ μ₂) (c : ℂ) :
    Quandle.ConjN.ofVal (lowerTriGL μ₁ μ₂ c) ∈ diagClass μ₁ μ₂ := by
  rw [mem_diagClass_iff_trace_det hne]
  exact ⟨trace_lowerTriGL μ₁ μ₂ c, det_lowerTriGL μ₁ μ₂ c⟩

/-- The lower Jordan block `lowerTriGL μ μ 1` belongs to `jordanClass μ`. -/
theorem lowerJordan_mem_jordanClass (μ : ℂˣ) :
    Quandle.ConjN.ofVal (lowerTriGL μ μ 1) ∈ jordanClass μ := by
  rw [mem_jordanClass_iff, Quandle.ConjN.val_ofVal, lowerTriGL_def]
  rw [isConj_iff]
  refine ⟨TauCeti.GL2WeylElement ℂ, ?_⟩
  rw [TauCeti.gl2WeylElement_inv]
  simp only [mul_assoc, TauCeti.gl2WeylElement_mul_self, mul_one]
  rw [← mul_assoc, TauCeti.gl2WeylElement_mul_self, one_mul]
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma scalar_mul_diagGL (k μ₁ μ₂ : ℂˣ) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) k * TauCeti.diagGL ![μ₁, μ₂] =
      TauCeti.diagGL ![k * μ₁, k * μ₂] := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply]

private lemma scalar_mul_isConj {k : ℂˣ} {g h : GL (Fin 2) ℂ} (hgh : IsConj g h) :
    IsConj (Matrix.GeneralLinearGroup.scalar (Fin 2) k * g)
      (Matrix.GeneralLinearGroup.scalar (Fin 2) k * h) := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hgh
  refine isConj_iff.mpr ⟨c, ?_⟩
  have hcomm : Matrix.GeneralLinearGroup.scalar (Fin 2) k * c =
      c * Matrix.GeneralLinearGroup.scalar (Fin 2) k :=
    Matrix.GeneralLinearGroup.scalar_commute (n := Fin 2) k c
  calc c * (Matrix.GeneralLinearGroup.scalar (Fin 2) k * g) * c⁻¹
      = (c * Matrix.GeneralLinearGroup.scalar (Fin 2) k) * g * c⁻¹ := by group
    _ = (Matrix.GeneralLinearGroup.scalar (Fin 2) k * c) * g * c⁻¹ := by rw [hcomm]
    _ = Matrix.GeneralLinearGroup.scalar (Fin 2) k * (c * g * c⁻¹) := by group
    _ = Matrix.GeneralLinearGroup.scalar (Fin 2) k * h := by rw [hc]

private lemma scalar_conj_act (k : ℂˣ) (A B : GL (Fin 2) ℂ) :
    (Matrix.GeneralLinearGroup.scalar (Fin 2) k * B)⁻¹ *
        (Matrix.GeneralLinearGroup.scalar (Fin 2) k * A) *
        (Matrix.GeneralLinearGroup.scalar (Fin 2) k * B) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) k * (B⁻¹ * A * B) := by
  have h1 : Matrix.GeneralLinearGroup.scalar (Fin 2) k * B⁻¹ =
      B⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) k :=
    Matrix.GeneralLinearGroup.scalar_commute (n := Fin 2) k B⁻¹
  have h2 : Matrix.GeneralLinearGroup.scalar (Fin 2) k * A =
      A * Matrix.GeneralLinearGroup.scalar (Fin 2) k :=
    Matrix.GeneralLinearGroup.scalar_commute (n := Fin 2) k A
  rw [mul_inv_rev, ← map_inv]
  calc B⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) k⁻¹ *
        (Matrix.GeneralLinearGroup.scalar (Fin 2) k * A) *
        (Matrix.GeneralLinearGroup.scalar (Fin 2) k * B)
      = B⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) k⁻¹ *
          Matrix.GeneralLinearGroup.scalar (Fin 2) k) * A *
          (Matrix.GeneralLinearGroup.scalar (Fin 2) k * B) := by group
    _ = B⁻¹ * A * (Matrix.GeneralLinearGroup.scalar (Fin 2) k * B) := by
          rw [← map_mul, inv_mul_cancel, map_one, mul_one]
    _ = B⁻¹ * (A * Matrix.GeneralLinearGroup.scalar (Fin 2) k) * B := by group
    _ = B⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) k * A) * B := by rw [← h2]
    _ = (B⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) k) * A * B := by group
    _ = (Matrix.GeneralLinearGroup.scalar (Fin 2) k * B⁻¹) * A * B := by rw [← h1]
    _ = Matrix.GeneralLinearGroup.scalar (Fin 2) k * (B⁻¹ * A * B) := by group

/-- Scalar multiplication by `k : ℂˣ` induces a quandle isomorphism
`diagClass μ₁ μ₂ ≃◃ diagClass (k * μ₁) (k * μ₂)`. -/
def diagClassScaleEquiv (μ₁ μ₂ k : ℂˣ) : diagClass μ₁ μ₂ ≃◃ diagClass (k * μ₁) (k * μ₂) where
  toFun x := ⟨Quandle.ConjN.ofVal (Matrix.GeneralLinearGroup.scalar (Fin 2) k * x.1.val), by
    rw [mem_diagClass_iff, Quandle.ConjN.val_ofVal, ← scalar_mul_diagGL]
    exact scalar_mul_isConj (mem_diagClass_iff.mp x.2)⟩
  invFun y := ⟨Quandle.ConjN.ofVal (Matrix.GeneralLinearGroup.scalar (Fin 2) k⁻¹ * y.1.val), by
    rw [mem_diagClass_iff, Quandle.ConjN.val_ofVal]
    have h := scalar_mul_isConj (k := k⁻¹) (mem_diagClass_iff.mp y.2)
    rwa [← scalar_mul_diagGL, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at h⟩
  left_inv x := Subtype.ext <| Quandle.ConjN.ext <| by
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  right_inv y := Subtype.ext <| Quandle.ConjN.ext <| by
    simp only [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  map_act' {x y} := Subtype.ext <| Quandle.ConjN.ext <| by
    simp only [Subrack.coe_act, conjNNegOne_act, Quandle.ConjN.val_ofVal]
    exact (scalar_conj_act k y.1.val x.1.val).symm

@[simp, grind =] theorem diagClassScaleEquiv_apply (μ₁ μ₂ k : ℂˣ) (x : diagClass μ₁ μ₂) :
    (diagClassScaleEquiv μ₁ μ₂ k x).1 =
      Quandle.ConjN.ofVal (Matrix.GeneralLinearGroup.scalar (Fin 2) k * x.1.val) := by rfl

@[simp, grind =] theorem diagClassScaleEquiv_symm_apply (μ₁ μ₂ k : ℂˣ)
    (y : diagClass (k * μ₁) (k * μ₂)) :
    ((diagClassScaleEquiv μ₁ μ₂ k).symm y).1 =
      Quandle.ConjN.ofVal (Matrix.GeneralLinearGroup.scalar (Fin 2) k⁻¹ * y.1.val) := by rfl

/-- Transport equivalence `diagClass a₁ a₂ ≃◃ diagClass b₁ b₂` along eigenvalue equalities. -/
def diagClassCastEquiv {a₁ a₂ b₁ b₂ : ℂˣ} (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) :
    diagClass a₁ a₂ ≃◃ diagClass b₁ b₂ :=
  h₁ ▸ h₂ ▸ ShelfEquiv.refl (diagClass a₁ a₂)

@[simp] theorem diagClassCastEquiv_val {a₁ a₂ b₁ b₂ : ℂˣ} (h₁ : a₁ = b₁) (h₂ : a₂ = b₂)
    (x : diagClass a₁ a₂) : (diagClassCastEquiv h₁ h₂ x).1 = x.1 := by
  subst h₁; subst h₂; rfl

private lemma scalar_mul_jordanGL_isConj (k μ : ℂˣ) :
    IsConj (Matrix.GeneralLinearGroup.scalar (Fin 2) k * TauCeti.jordanGL μ 1)
      (TauCeti.jordanGL (k * μ) 1) := by
  have heq : Matrix.GeneralLinearGroup.scalar (Fin 2) k * TauCeti.jordanGL μ 1 =
      TauCeti.jordanGL (k * μ) (k : ℂ) := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply]
  rw [heq]
  exact TauCeti.isConj_jordanGL (k * μ) k

/-- Scalar multiplication by `k : ℂˣ` induces a quandle isomorphism
`jordanClass μ ≃◃ jordanClass (k * μ)`. -/
def jordanClassScaleEquiv (μ k : ℂˣ) : jordanClass μ ≃◃ jordanClass (k * μ) where
  toFun x := ⟨Quandle.ConjN.ofVal (Matrix.GeneralLinearGroup.scalar (Fin 2) k * x.1.val), by
    rw [mem_jordanClass_iff, Quandle.ConjN.val_ofVal]
    exact (scalar_mul_isConj (mem_jordanClass_iff.mp x.2)).trans (scalar_mul_jordanGL_isConj k μ)⟩
  invFun y := ⟨Quandle.ConjN.ofVal (Matrix.GeneralLinearGroup.scalar (Fin 2) k⁻¹ * y.1.val), by
    rw [mem_jordanClass_iff, Quandle.ConjN.val_ofVal]
    have h := (scalar_mul_isConj (k := k⁻¹) (mem_jordanClass_iff.mp y.2)).trans
      (scalar_mul_jordanGL_isConj k⁻¹ (k * μ))
    simpa [← mul_assoc] using h⟩
  left_inv x := Subtype.ext <| Quandle.ConjN.ext <| by
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  right_inv y := Subtype.ext <| Quandle.ConjN.ext <| by
    simp only [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  map_act' {x y} := Subtype.ext <| Quandle.ConjN.ext <| by
    simp only [Subrack.coe_act, conjNNegOne_act, Quandle.ConjN.val_ofVal]
    exact (scalar_conj_act k y.1.val x.1.val).symm

@[simp, grind =] theorem jordanClassScaleEquiv_apply (μ k : ℂˣ) (x : jordanClass μ) :
    (jordanClassScaleEquiv μ k x).1 =
      Quandle.ConjN.ofVal (Matrix.GeneralLinearGroup.scalar (Fin 2) k * x.1.val) := by rfl

@[simp, grind =] theorem jordanClassScaleEquiv_symm_apply (μ k : ℂˣ) (y : jordanClass (k * μ)) :
    ((jordanClassScaleEquiv μ k).symm y).1 =
      Quandle.ConjN.ofVal (Matrix.GeneralLinearGroup.scalar (Fin 2) k⁻¹ * y.1.val) := by rfl

end GL2Classes

end Papers.arxiv_2211_13360
