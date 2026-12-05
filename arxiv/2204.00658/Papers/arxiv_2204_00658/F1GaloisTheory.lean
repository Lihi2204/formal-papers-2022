module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Caruso, Agnès David, Ariane Mézard,
   "Can we dream of a 1-adic Langlands correspondence?", arXiv:2204.00658,
   https://arxiv.org/abs/2204.00658. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Papers.arxiv_2204_00658.Defs

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.TypeStar

/-!
# Galois Theory over $\mathbb{F}_1$ and $\mathbb{F}_{1^n}$

Formalization of Sections 1--3 of the $\mathbb{F}_1$-Galois theory appendix (`app:f1-galois`) of
Xavier Caruso, Agnès David, and Ariane Mézard, *Can we dream of a 1-adic Langlands correspondence?*
(`arXiv:2204.00658`), proved under standard Lean axioms. For Section 4 ($\overline{\mathbb{F}}_1$
and $\hat{\mathbb{Z}}$ Galois groups), see `Papers.arxiv_2204_00658.F1BarGaloisTheory`.

## Main declarations

- `aResScalarExtAdjunction`, `scalarExtProdResAdjunction`, `totalScalarExtMResEquiv`,
  `mRes_hom_card_counterexample`, `not_scalarExt_mRes_adjunction`: adjunctions between scalar
  extension and restriction functors, together with the partial-function counterexample for `mRes`.
- `prop_F1n_galois`, `prop_F1n_galois_frob`, `prop_F1n_galois_generated_by_frob`,
  `prop_F1n_galois_aut`, `prop_F1n_galois_aut_frob`, `prop_F1n_galois_aut_generated_by_frob`:
  Proposition A.2 (`prop:F1n-galois`) and Frobenius generator evaluations.
- `subsingleton_aut_mRes_point`, `mResFrob_not_natural_on_vectF1Pow`,
  `subsingleton_aut_mRes_vectF1Pow`, `aResFrob_not_natural_on_vectF1Pow`,
  `subsingleton_aut_aRes_vectF1Pow`, `autFrob_mResExt_mulEquiv`, `autFrob_aResExt_mulEquiv`:
  naturality obstructions on full `VectF1Pow` and Frobenius-commuting functor automorphisms on
  $\mathbb{F}_1$-linear morphisms, with explicit component formulas for Frobenius automorphisms.

## Source correspondence

- `dream-arxiv.tex` (`arXiv:2204.00658`):
  Appendix A.2 (`app:f1-galois`, `prop:F1n-galois`, lines 1262--1307).

## Formalization notes

Documents and resolves two technical discrepancies in Appendix A.2 (right adjoint of `scalarExt`
on partial functions, and naturality domain for Frobenius centralizers); see
`Papers/arxiv_2204_00658/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2204_00658

open CategoryTheory

universe u v

/-! ### 1. Adjunctions and the multiplicative restriction counterexample -/

/-- Additive restriction `aRes n` is left adjoint to scalar extension `scalarExt n`. -/
def aResScalarExtAdjunction (n : ℕ) [NeZero n] : aRes.{u} n ⊣ scalarExt.{u} n :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦ ⟨fun f ↦ ⟨fun i x ↦ f.toFun (i, x)⟩,
        fun g ↦ ⟨fun p ↦ g.component p.1 p.2⟩,
        fun _ ↦ VectF1.hom_ext rfl, fun _ ↦ VectF1Pow.hom_ext rfl⟩
      homEquiv_naturality_left_symm := fun _ _ ↦
        VectF1.hom_ext <| funext fun ⟨i, _⟩ ↦ Part.ext fun _ ↦ Part.mem_bind_iff.trans
          ⟨fun ⟨z, hz, hy⟩ ↦ Part.mem_bind_iff.mpr
              ⟨(i, z), (Part.mem_map_iff _).mpr ⟨z, hz, rfl⟩, hy⟩,
           fun h ↦ by
            obtain ⟨_, hp, hy⟩ := Part.mem_bind_iff.mp h
            obtain ⟨z, hz, rfl⟩ := (Part.mem_map_iff _).mp hp; exact ⟨z, hz, hy⟩⟩
      homEquiv_naturality_right := fun _ _ ↦ VectF1Pow.hom_ext rfl }

/-- Scalar extension `scalarExt n` is left adjoint to product restriction `prodRes n`. -/
def scalarExtProdResAdjunction (n : ℕ) [NeZero n] : scalarExt.{u} n ⊣ prodRes.{u} n :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := fun f ↦ ⟨fun w ↦ ⟨∃ i : ZMod n, (f.component i w).Dom,
            fun h ↦ ⟨fun i ↦ f.component i w, h⟩⟩⟩
          invFun := fun g ↦ ⟨fun i w ↦ (g.toFun w).bind (fun t ↦ t.1 i)⟩
          left_inv := fun f ↦ VectF1Pow.hom_ext <| funext fun i ↦ funext fun w ↦ Part.ext fun v ↦
            Part.mem_bind_iff.trans ⟨fun ⟨_, ⟨_, rfl⟩, hv⟩ ↦ hv, fun hv ↦
              let h : ∃ j, (f.component j w).Dom := ⟨i, Part.dom_iff_mem.mpr ⟨v, hv⟩⟩
              ⟨⟨fun j ↦ f.component j w, h⟩, ⟨h, rfl⟩, hv⟩⟩
          right_inv := fun g ↦ VectF1.hom_ext <| funext fun w ↦ Part.ext fun t ↦ by
            have hbind : ∀ s ∈ g.toFun w, ∀ i : ZMod n,
                (g.toFun w).bind (fun u ↦ u.1 i) = s.1 i := fun s hs i ↦
              Part.ext fun _ ↦ Part.mem_bind_iff.trans
                ⟨fun ⟨_, hu, hv⟩ ↦ Part.mem_unique hu hs ▸ hv, fun hv ↦ ⟨s, hs, hv⟩⟩
            refine ⟨fun ⟨⟨_, hi₀⟩, ht⟩ ↦
              (ht.symm.trans (Subtype.ext (funext (hbind _ (Part.get_mem hi₀.1))))).symm ▸
                Part.get_mem hi₀.1, fun ht ↦ ?_⟩
            rcases t.2 with ⟨i, hi⟩
            exact ⟨⟨i, by change ((g.toFun w).bind (fun u ↦ u.1 i)).Dom
                          rw [hbind t ht i]; exact hi⟩, Subtype.ext (funext (hbind t ht))⟩ }
      homEquiv_naturality_left_symm := fun f g ↦
        VectF1Pow.hom_ext <| funext fun i ↦ funext fun w ↦
          Part.bind_assoc (f.toFun w) g.toFun (fun t ↦ t.1 i)
      homEquiv_naturality_right := fun {W _ V'} f g ↦
        VectF1.hom_ext <| funext fun (w : ((scalarExt n).obj W).carrier) ↦ Part.ext fun s ↦
          ⟨fun ⟨⟨i₀, hi₀⟩, hs⟩ ↦ Part.mem_bind_iff.mpr
              ⟨⟨fun i ↦ f.component i w, ⟨i₀, hi₀.1⟩⟩, ⟨⟨i₀, hi₀.1⟩, rfl⟩,
                (mem_prodRes_map_toFun n g _ s).mpr fun i ↦
                  congrArg (fun u : ((prodRes n).obj V').carrier ↦ u.1 i) hs⟩,
            fun h ↦ by
              rcases Part.mem_bind_iff.mp h with ⟨_, ⟨_, rfl⟩, hs⟩
              have hs' : ∀ i : ZMod n, (f.component i w).bind (g.component i) = s.1 i :=
                (mem_prodRes_map_toFun n g _ s).mp hs
              rcases s.2 with ⟨i, hi⟩
              exact ⟨⟨i, by change ((f.component i w).bind (g.component i)).Dom
                            rw [hs' i]; exact hi⟩, Subtype.ext (funext hs')⟩⟩ }

/-- Cardinality discrepancy ($4$ vs $2$) refuting `scalarExt 2 ⊣ mRes 2` in `VectF1`. -/
theorem mRes_hom_card_counterexample :
    Nat.card ((scalarExt.{0} 2).obj (VectF1.stdSpace 1) ⟶ VectF1Pow.stdSpace 2 1) = 4 ∧
      Nat.card (VectF1.stdSpace 1 ⟶ (mRes.{0} 2).obj (VectF1Pow.stdSpace 2 1)) = 2 := by
  have e₁ : ((scalarExt.{0} 2).obj (VectF1.stdSpace 1) ⟶ VectF1Pow.stdSpace 2 1) ≃
      (ZMod 2 → Fin 1 → Option (Fin 1)) :=
    ⟨fun f i x ↦ Part.equivOption (f.component i x),
      fun f ↦ ⟨fun i x ↦ Part.equivOption.symm (f i x)⟩,
      fun _ ↦ VectF1Pow.hom_ext <| funext fun _ ↦ funext fun _ ↦
        Part.equivOption.symm_apply_apply _,
      fun _ ↦ funext fun _ ↦ funext fun _ ↦ Part.equivOption.apply_symm_apply _⟩
  have e₂ : (VectF1.stdSpace 1 ⟶ (mRes.{0} 2).obj (VectF1Pow.stdSpace 2 1)) ≃
      (Fin 1 → Option (ZMod 2 → Fin 1)) :=
    ⟨fun f x ↦ Part.equivOption (f.toFun x), fun f ↦ ⟨fun x ↦ Part.equivOption.symm (f x)⟩,
      fun _ ↦ VectF1.hom_ext <| funext fun _ ↦ Part.equivOption.symm_apply_apply _,
      fun _ ↦ funext fun _ ↦ Part.equivOption.apply_symm_apply _⟩
  exact ⟨by rw [Nat.card_congr e₁, Nat.card_eq_fintype_card]; simp [Fintype.card_pi, ZMod.card],
    by rw [Nat.card_congr e₂, Nat.card_eq_fintype_card]; simp [Fintype.card_pi]⟩

/-- Scalar extension `scalarExt 2` is not left adjoint to `mRes 2` on partial functions. -/
theorem not_scalarExt_mRes_adjunction : ¬ Nonempty (scalarExt.{0} 2 ⊣ mRes.{0} 2) := by
  rintro ⟨adj⟩
  have hcard := Nat.card_congr (adj.homEquiv (VectF1.stdSpace 1) (VectF1Pow.stdSpace 2 1))
  obtain ⟨h₁, h₂⟩ := mRes_hom_card_counterexample; omega

/-- On total functions, the `scalarExt n`/`mRes n` bijection holds via currying. -/
def totalScalarExtMResEquiv (n : ℕ) (W V : Type u) :
    (ZMod n → (W → V)) ≃ (W → (ZMod n → V)) :=
  ⟨fun f w i ↦ f i w, fun g i w ↦ g w i, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation formula for `totalScalarExtMResEquiv`. -/
@[simp] theorem totalScalarExtMResEquiv_apply (n : ℕ) (W V : Type u)
    (f : ZMod n → (W → V)) (w : W) (i : ZMod n) :
    totalScalarExtMResEquiv n W V f w i = f i w := by rfl

/-- Inverse evaluation formula for `totalScalarExtMResEquiv`. -/
@[simp] theorem totalScalarExtMResEquiv_symm_apply (n : ℕ) (W V : Type u)
    (g : W → (ZMod n → V)) (i : ZMod n) (w : W) :
    (totalScalarExtMResEquiv n W V).symm g i w = g w i := by rfl

/-! ### Automorphisms in $\mathbb{F}_1\text{-}\mathbf{Vect}$ and Frobenius centralizers -/

private theorem mem_ofFun_toFun {V W : VectF1.{u}} (f : V.carrier → W.carrier)
    (x : V.carrier) (y : W.carrier) : y ∈ (VectF1.ofFun f).toFun x ↔ y = f x := by
  rw [VectF1.ofFun_toFun]; exact Part.mem_some_iff

private theorem mem_comp_ofFun_left {U V W : VectF1.{u}} (f : U.carrier → V.carrier)
    (g : V ⟶ W) (x : U.carrier) (z : W.carrier) :
    z ∈ (VectF1.ofFun f ≫ g).toFun x ↔ z ∈ g.toFun (f x) := by
  rw [VectF1.comp_toFun, PFun.comp_apply, VectF1.ofFun_toFun]
  exact Part.mem_bind_iff.trans
    ⟨fun ⟨_, hy, hz⟩ ↦ (Part.mem_some_iff.mp hy) ▸ hz, fun hz ↦ ⟨f x, Part.mem_some _, hz⟩⟩

private theorem mem_comp_ofFun_right {U V W : VectF1.{u}} (f : U ⟶ V)
    (g : V.carrier → W.carrier) (x : U.carrier) (z : W.carrier) :
    z ∈ (f ≫ VectF1.ofFun g).toFun x ↔ ∃ y ∈ f.toFun x, z = g y := by
  rw [VectF1.comp_toFun, PFun.comp_apply, VectF1.ofFun_toFun]
  exact Part.mem_bind_iff.trans (exists_congr fun _ ↦ and_congr_right fun _ ↦ Part.mem_some_iff)

private noncomputable def natAutPerm {C : Type*} [Category C] {F : C ⥤ VectF1.{u}} (X : C) :
    CategoryTheory.Aut F →* Equiv.Perm (F.obj X).carrier :=
  ⟨⟨fun η ↦ vectF1_autMulEquiv (F.obj X) (CategoryTheory.Aut.of (η.asIso.app X)),
    map_one (vectF1_autMulEquiv (F.obj X))⟩, fun η₁ η₂ ↦ map_mul (vectF1_autMulEquiv (F.obj X))
      (CategoryTheory.Aut.of (η₁.asIso.app X)) (CategoryTheory.Aut.of (η₂.asIso.app X))⟩

private theorem natAutPerm_one {C : Type*} [Category C] {F : C ⥤ VectF1.{u}} (X : C)
    (x : (F.obj X).carrier) : natAutPerm X (1 : CategoryTheory.Aut F) x = x := by
  rw [map_one, Equiv.Perm.coe_one, id_eq]

private theorem natAut_ext {C : Type*} [Category C] {F : C ⥤ VectF1.{u}}
    {η₁ η₂ : CategoryTheory.Aut F} (h : ∀ X, natAutPerm X η₁ = natAutPerm X η₂) : η₁ = η₂ := by
  apply CategoryTheory.Aut.ext; apply Iso.ext; ext X : 2
  exact congrArg (fun a : CategoryTheory.Aut (F.obj X) ↦ a.asIso.hom)
    ((vectF1_autMulEquiv (F.obj X)).injective (h X))

private noncomputable def natAutOfPerm {C : Type*} [Category C] {F : C ⥤ VectF1.{u}}
    (p : ∀ X, Equiv.Perm (F.obj X).carrier)
    (hfwd : ∀ {X Y} (f : X ⟶ Y) x y,
      y ∈ (F.map f).toFun x → p Y y ∈ (F.map f).toFun (p X x))
    (hbwd : ∀ {X Y} (f : X ⟶ Y) x y, y ∈ (F.map f).toFun x →
      (p Y).symm y ∈ (F.map f).toFun ((p X).symm x)) : CategoryTheory.Aut F :=
  CategoryTheory.Aut.of <| NatIso.ofComponents
    (fun X ↦ ((vectF1_autMulEquiv (F.obj X)).symm (p X)).asIso) fun {X Y} f ↦
      VectF1.hom_ext <| PFun.ext fun x y ↦ by
        simp only [vectF1_autMulEquiv_symm_hom]
        exact (mem_comp_ofFun_right _ _ _ _).trans <| Iff.trans
          ⟨fun ⟨z, hz, hy⟩ ↦ hy.symm ▸ hfwd f x z hz,
           fun hy ↦ ⟨(p Y).symm y,
             by have h := hbwd f (p X x) y hy; rwa [(p X).symm_apply_apply] at h,
             ((p Y).apply_symm_apply y).symm⟩⟩
          (mem_comp_ofFun_left _ _ _ _).symm

private theorem natAutPerm_ofPerm {C : Type*} [Category C] {F : C ⥤ VectF1.{u}}
    (p : ∀ X, Equiv.Perm (F.obj X).carrier) (hfwd hbwd) (X : C) :
    natAutPerm X (natAutOfPerm p hfwd hbwd) = p X :=
  (vectF1_autMulEquiv (F.obj X)).apply_symm_apply _

private theorem natAutPerm_naturality_mem {C : Type*} [Category C] {F : C ⥤ VectF1.{u}}
    (η : CategoryTheory.Aut F) {X Y : C} (f : X ⟶ Y) {x : (F.obj X).carrier}
    {y : (F.obj Y).carrier} (hxy : y ∈ (F.map f).toFun x) :
    natAutPerm Y η y ∈ (F.map f).toFun (natAutPerm X η x) := by
  have happ : ∀ Z, η.asIso.hom.app Z = VectF1.ofFun (natAutPerm Z η) := fun Z ↦ by
    have h := congrArg (fun a ↦ a.asIso.hom)
      ((vectF1_autMulEquiv (F.obj Z)).symm_apply_apply (CategoryTheory.Aut.of (η.asIso.app Z)))
    rw [vectF1_autMulEquiv_symm_hom] at h
    exact h.symm
  have hnat := congrArg (fun m ↦ m.toFun x) (η.asIso.hom.naturality f)
  rw [happ X, happ Y] at hnat
  have hL : natAutPerm Y η y ∈ (F.map f ≫ VectF1.ofFun (natAutPerm Y η)).toFun x :=
    (mem_comp_ofFun_right _ _ _ _).mpr ⟨y, hxy, rfl⟩
  rwa [hnat, mem_comp_ofFun_left] at hL

private def centralizerSubgroup {G : Type*} [Group G] (φ : G) : Subgroup G where
  carrier := { f | Commute f φ }
  one_mem' := Commute.one_left φ
  mul_mem' hf hg := hf.mul_left hg
  inv_mem' hf := hf.inv_left

/-- Subgroup of permutations of $\alpha$ commuting with $\varphi$. -/
def AutFrobPerm (α : Type u) (φ : Equiv.Perm α) : Subgroup (Equiv.Perm α) :=
  centralizerSubgroup φ

/-- Membership characterization for `AutFrobPerm`. -/
@[simp] theorem mem_AutFrobPerm {α : Type u} {φ f : Equiv.Perm α} :
    f ∈ AutFrobPerm α φ ↔ Commute f φ := by rfl

/-- Pointwise membership characterization for `AutFrobPerm`. -/
theorem mem_AutFrobPerm_iff_forall {α : Type u} {φ f : Equiv.Perm α} :
    f ∈ AutFrobPerm α φ ↔ ∀ x, f (φ x) = φ (f x) :=
  ⟨fun h x ↦ congrArg (fun g : Equiv.Perm α ↦ g x) h, fun h ↦ Equiv.ext h⟩

/-- Subgroup of categorical automorphisms of $X$ commuting with $\varphi$. -/
def AutFrob {C : Type*} [Category C] {X : C} (φ : CategoryTheory.Aut X) :
    Subgroup (CategoryTheory.Aut X) := centralizerSubgroup φ

/-- Membership characterization for `AutFrob`. -/
@[simp] theorem mem_AutFrob {C : Type*} [Category C] {X : C} {φ f : CategoryTheory.Aut X} :
    f ∈ AutFrob φ ↔ Commute f φ := by rfl

private theorem commute_iff_map {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {x y : G} {z : H} (hz : e y = z) : Commute x y ↔ Commute (e x) z := by
  rw [← hz]; exact ⟨fun h ↦ h.map e, fun h ↦ e.injective (by rw [map_mul, map_mul]; exact h)⟩

private def subgroupEquivOfMulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {S : Subgroup G} {T : Subgroup H} (h : ∀ g, g ∈ S ↔ e g ∈ T) : S ≃* T :=
  ⟨⟨fun g ↦ ⟨e g.1, (h g.1).mp g.2⟩,
    fun t ↦ ⟨e.symm t.1, (h (e.symm t.1)).mpr (by rw [e.apply_symm_apply]; exact t.2)⟩,
    fun g ↦ Subtype.ext (e.symm_apply_apply g.1), fun t ↦ Subtype.ext (e.apply_symm_apply t.1)⟩,
    fun g₁ g₂ ↦ Subtype.ext (map_mul e g₁.1 g₂.1)⟩

private theorem subgroup_eq_zpowers_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {S : Subgroup G} (T : Subgroup H) {g : G}
    (hST : ∀ x, x ∈ S ↔ e x ∈ T) (hT : T = Subgroup.zpowers (e g)) : S = Subgroup.zpowers g := by
  ext x; rw [hST, hT, Subgroup.mem_zpowers_iff, Subgroup.mem_zpowers_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, e.injective (by rw [map_zpow, hk])⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by rw [← map_zpow, hk]⟩⟩

private def autFrobEquivOfMulEquiv {C : Type*} [Category C] {X : C} {α : Type u}
    (e : CategoryTheory.Aut X ≃* Equiv.Perm α) {φ : CategoryTheory.Aut X} {ψ : Equiv.Perm α}
    (h : e φ = ψ) : AutFrob φ ≃* AutFrobPerm α ψ :=
  subgroupEquivOfMulEquiv e fun _ ↦ commute_iff_map e h

private theorem autFrob_eq_zpowers_of_mulEquiv {C : Type*} [Category C] {X : C} {α : Type u}
    (e : CategoryTheory.Aut X ≃* Equiv.Perm α) {φ : CategoryTheory.Aut X} {ψ : Equiv.Perm α}
    (h : e φ = ψ) (hz : AutFrobPerm α ψ = Subgroup.zpowers ψ) : AutFrob φ = Subgroup.zpowers φ :=
  subgroup_eq_zpowers_of_mulEquiv e (AutFrobPerm α ψ) (fun _ ↦ commute_iff_map e h) (h.symm ▸ hz)

/-! ### 2. Cyclic Galois group of $\mathbb{F}_{1^n}/\mathbb{F}_1$ -/

private theorem zmod_commute_add_one {n : ℕ} [NeZero n] {f : ZMod n → ZMod n}
    (hf : ∀ i : ZMod n, f (i + 1) = f i + 1) (i : ZMod n) : f i = i + f 0 := by
  have hnat : ∀ k : ℕ, f (k : ZMod n) = (k : ZMod n) + f 0 := fun k ↦ by
    induction k with | zero => simp | succ k ih => rw [Nat.cast_succ, hf, ih]; ring
  simpa [ZMod.natCast_zmod_val] using hnat i.val

private def autFrobPerm_zMod_addRight (n : ℕ) [NeZero n] :
    AutFrobPerm (ZMod n) (Equiv.addRight (1 : ZMod n)) ≃* Multiplicative (ZMod n) :=
  ⟨⟨fun f ↦ Multiplicative.ofAdd (f.1 0),
    fun a ↦ ⟨Equiv.addRight a.toAdd,
      mem_AutFrobPerm_iff_forall.mpr fun _ ↦ by simp [add_right_comm]⟩,
    fun f ↦ Subtype.ext <| Equiv.ext fun i ↦
      (zmod_commute_add_one (mem_AutFrobPerm_iff_forall.mp f.2) i).symm, fun _ ↦ by simp⟩,
    fun f g ↦ by
      change Multiplicative.ofAdd (f.1 (g.1 0)) = Multiplicative.ofAdd (f.1 0 + g.1 0)
      rw [zmod_commute_add_one (mem_AutFrobPerm_iff_forall.mp f.2) (g.1 0), add_comm]⟩

private theorem autFrobPerm_zMod_addRight_zpowers (n : ℕ) [NeZero n] :
    AutFrobPerm (ZMod n) (Equiv.addRight (1 : ZMod n)) =
      Subgroup.zpowers (Equiv.addRight (1 : ZMod n)) := by
  have hpow : ∀ (k : ℕ) (i : ZMod n),
      ((Equiv.addRight (1 : ZMod n)) ^ k) i = i + k := fun k ↦ by
    induction k with
    | zero => intro i; simp
    | succ k _ => intro i; simp [pow_succ', Equiv.Perm.mul_apply, Nat.cast_succ, add_assoc]
  refine le_antisymm (fun f hf ↦ ⟨((f 0).val : ℤ), Equiv.ext fun i ↦ ?_⟩)
    (Subgroup.zpowers_le.mpr (mem_AutFrobPerm.mpr (Commute.refl _)))
  dsimp only; rw [zpow_natCast, hpow, ZMod.natCast_zmod_val,
    zmod_commute_add_one (mem_AutFrobPerm_iff_forall.mp hf) i]

private def permProdFinOneEquiv (n : ℕ) :
    Equiv.Perm (ZMod n × Fin 1) ≃* Equiv.Perm (ZMod n) :=
  ⟨(Equiv.prodUnique (ZMod n) (Fin 1)).permCongr,
    fun _ _ ↦ Equiv.ext fun _ ↦ by simp [Equiv.permCongr_apply]⟩

private theorem permProdFinOneEquiv_aResFrob (n : ℕ) [NeZero n] :
    permProdFinOneEquiv n (aResFrob n (VectF1Pow.stdSpace n 1)) = Equiv.addRight (1 : ZMod n) :=
  Equiv.ext fun i ↦
    congrArg Prod.fst (aResFrob_apply n (VectF1Pow.stdSpace n 1) (i, (0 : Fin 1)))

/-- Frobenius-commuting permutations of `aRes n (stdSpace n 1)` are isomorphic to `ZMod n`. -/
def prop_F1n_galois (n : ℕ) [NeZero n] :
    AutFrobPerm (ZMod n × Fin 1) (aResFrob n (VectF1Pow.stdSpace n 1)) ≃*
      Multiplicative (ZMod n) :=
  (subgroupEquivOfMulEquiv (permProdFinOneEquiv n) fun _ ↦
    commute_iff_map (permProdFinOneEquiv n) (permProdFinOneEquiv_aResFrob n)).trans
    (autFrobPerm_zMod_addRight n)

/-- `prop_F1n_galois` maps the Frobenius permutation to the canonical generator `1` of `ZMod n`. -/
theorem prop_F1n_galois_frob (n : ℕ) [NeZero n] :
    prop_F1n_galois n ⟨aResFrob n (VectF1Pow.stdSpace n 1), mem_AutFrobPerm.mpr (Commute.refl _)⟩ =
      Multiplicative.ofAdd 1 := by
  change Multiplicative.ofAdd
    (permProdFinOneEquiv n (aResFrob n (VectF1Pow.stdSpace n 1)) 0) = _
  rw [permProdFinOneEquiv_aResFrob]
  simp

/-- Frobenius-commuting permutations of `aRes n (stdSpace n 1)` are generated by Frobenius. -/
theorem prop_F1n_galois_generated_by_frob (n : ℕ) [NeZero n] :
    AutFrobPerm (ZMod n × Fin 1) (aResFrob n (VectF1Pow.stdSpace n 1)) =
      Subgroup.zpowers (aResFrob n (VectF1Pow.stdSpace n 1)) :=
  subgroup_eq_zpowers_of_mulEquiv (permProdFinOneEquiv n) (AutFrobPerm (ZMod n) (Equiv.addRight 1))
    (fun _ ↦ commute_iff_map (permProdFinOneEquiv n) (permProdFinOneEquiv_aResFrob n))
    (by rw [permProdFinOneEquiv_aResFrob, autFrobPerm_zMod_addRight_zpowers])

/-- The Frobenius-commuting permutation group of `aRes n (stdSpace n 1)` has order $n$. -/
theorem prop_F1n_galois_card (n : ℕ) [NeZero n] :
    Nat.card (AutFrobPerm (ZMod n × Fin 1) (aResFrob n (VectF1Pow.stdSpace n 1))) = n := by
  rw [Nat.card_congr (prop_F1n_galois n).toEquiv, Nat.card_congr Multiplicative.toAdd,
    Nat.card_eq_fintype_card]; exact ZMod.card n

/-- Categorical Frobenius automorphism of `(aRes n).obj V`. -/
noncomputable def aResFrobAut (n : ℕ) [NeZero n] (V : VectF1Pow.{u} n) :
    CategoryTheory.Aut ((aRes.{u} n).obj V) :=
  (vectF1_autMulEquiv ((aRes.{u} n).obj V)).symm (aResFrob n V)

/-- Forward morphism of `aResFrobAut` is `VectF1.ofFun (aResFrob n V)`. -/
@[simp]
theorem aResFrobAut_hom (n : ℕ) [NeZero n] (V : VectF1Pow.{u} n) :
    (aResFrobAut.{u} n V).asIso.hom = VectF1.ofFun (aResFrob n V) :=
  vectF1_autMulEquiv_symm_hom (aResFrob n V)

/-- Inverse morphism of `aResFrobAut` is `VectF1.ofFun (aResFrob n V).symm`. -/
@[simp]
theorem aResFrobAut_inv (n : ℕ) [NeZero n] (V : VectF1Pow.{u} n) :
    (aResFrobAut.{u} n V).asIso.inv = VectF1.ofFun (aResFrob n V).symm :=
  vectF1_autMulEquiv_symm_inv (aResFrob n V)

private theorem vectF1_autMulEquiv_aResFrobAut (n : ℕ) [NeZero n] (V : VectF1Pow.{u} n) :
    vectF1_autMulEquiv ((aRes.{u} n).obj V) (aResFrobAut.{u} n V) = aResFrob n V :=
  (vectF1_autMulEquiv ((aRes.{u} n).obj V)).apply_symm_apply (aResFrob n V)

/-- Frobenius-commuting categorical automorphisms of `(aRes n).obj (stdSpace n 1)` ≃* `ZMod n`. -/
noncomputable def prop_F1n_galois_aut (n : ℕ) [NeZero n] :
    AutFrob (aResFrobAut.{0} n (VectF1Pow.stdSpace n 1)) ≃* Multiplicative (ZMod n) :=
  let e : CategoryTheory.Aut ((aRes.{0} n).obj (VectF1Pow.stdSpace n 1)) ≃*
      Equiv.Perm (ZMod n × Fin 1) := vectF1_autMulEquiv _
  (autFrobEquivOfMulEquiv e (e.apply_symm_apply _)).trans (prop_F1n_galois n)

/-- `prop_F1n_galois_aut` maps `aResFrobAut` to the canonical generator `1` of `ZMod n`. -/
theorem prop_F1n_galois_aut_frob (n : ℕ) [NeZero n] :
    prop_F1n_galois_aut n
      ⟨aResFrobAut.{0} n (VectF1Pow.stdSpace n 1), mem_AutFrob.mpr (Commute.refl _)⟩ =
      Multiplicative.ofAdd 1 := by
  have h : (⟨vectF1_autMulEquiv ((aRes.{0} n).obj (VectF1Pow.stdSpace n 1))
        (aResFrobAut.{0} n (VectF1Pow.stdSpace n 1)),
      mem_AutFrobPerm.mpr
        (vectF1_autMulEquiv_aResFrobAut n (VectF1Pow.stdSpace n 1) ▸ Commute.refl _)⟩ :
      AutFrobPerm (ZMod n × Fin 1) (aResFrob n (VectF1Pow.stdSpace n 1))) =
      ⟨aResFrob n (VectF1Pow.stdSpace n 1), mem_AutFrobPerm.mpr (Commute.refl _)⟩ :=
    Subtype.ext (vectF1_autMulEquiv_aResFrobAut n (VectF1Pow.stdSpace n 1))
  exact (congrArg (prop_F1n_galois n) h).trans (prop_F1n_galois_frob n)

/-- Frobenius-commuting categorical automorphisms of `(aRes n).obj (stdSpace n 1)` are cyclic. -/
theorem prop_F1n_galois_aut_generated_by_frob (n : ℕ) [NeZero n] :
    AutFrob (aResFrobAut.{0} n (VectF1Pow.stdSpace n 1)) =
      Subgroup.zpowers (aResFrobAut.{0} n (VectF1Pow.stdSpace n 1)) :=
  let e : CategoryTheory.Aut ((aRes.{0} n).obj (VectF1Pow.stdSpace n 1)) ≃*
      Equiv.Perm (ZMod n × Fin 1) := vectF1_autMulEquiv _
  autFrob_eq_zpowers_of_mulEquiv e (e.apply_symm_apply _) (prop_F1n_galois_generated_by_frob n)

/-! ### 3. Automorphisms of `mRes` and `aRes` as functors -/

/-- The categorical automorphism group of `(mRes n).obj (stdSpace n 1)` is trivial. -/
theorem subsingleton_aut_mRes_point (n : ℕ) [NeZero n] :
    Subsingleton (CategoryTheory.Aut ((mRes.{0} n).obj (VectF1Pow.stdSpace n 1))) :=
  let e : CategoryTheory.Aut ((mRes.{0} n).obj (VectF1Pow.stdSpace n 1)) ≃*
      Equiv.Perm (ZMod n → Fin 1) := vectF1_autMulEquiv _
  e.injective.subsingleton

/-- Frobenius on `mRes 2` fails naturality with respect to arbitrary `VectF1Pow 2` morphisms. -/
theorem mResFrob_not_natural_on_vectF1Pow :
    ∃ (V : VectF1Pow.{0} 2) (f : V ⟶ V),
      (mRes.{0} 2).map f ≫
          VectF1.ofFun (V := (mRes.{0} 2).obj V) (W := (mRes.{0} 2).obj V) (mResFrob 2 V) ≠
        VectF1.ofFun (V := (mRes.{0} 2).obj V) (W := (mRes.{0} 2).obj V) (mResFrob 2 V) ≫
          (mRes.{0} 2).map f := by
  let V : VectF1Pow.{0} 2 := VectF1Pow.stdSpace 2 2
  let f : V ⟶ V := ⟨fun i ↦ if i = 0 then PFun.lift (fun _ : Fin 2 ↦ (0 : Fin 2))
    else PFun.lift (fun _ : Fin 2 ↦ (1 : Fin 2))⟩
  refine ⟨V, f, fun h ↦ ?_⟩
  let x : ZMod 2 → Fin 2 := fun _ ↦ 0; let y : ZMod 2 → Fin 2 := fun i ↦ if i = 0 then 0 else 1
  have hfx : y ∈ ((mRes.{0} 2).map f).toFun x :=
    (mem_mRes_map_toFun 2 f x y).mpr fun i ↦ by by_cases hi : i = 0 <;> simp [f, y, hi]
  have hmem : mResFrob 2 V y ∈ ((mRes.{0} 2).map f).toFun (mResFrob 2 V x) :=
    (mem_comp_ofFun_left (U := (mRes.{0} 2).obj V) (V := (mRes.{0} 2).obj V)
      (W := (mRes.{0} 2).obj V) (mResFrob 2 V) ((mRes.{0} 2).map f) x _).mp
      (h ▸ (mem_comp_ofFun_right _ _ _ _).mpr ⟨y, hfx, rfl⟩)
  have h0 := (mem_mRes_map_toFun 2 f (mResFrob 2 V x) (mResFrob 2 V y)).mp hmem 0
  change mResFrob 2 V y 0 ∈ Part.some (0 : Fin 2) at h0
  rw [Part.mem_some_iff, mResFrob_apply, zero_add] at h0
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  simp [y, hne] at h0

/-- Every natural automorphism of `mRes n` on all of `VectF1Pow n` is trivial. -/
theorem subsingleton_aut_mRes_vectF1Pow (n : ℕ) [NeZero n] :
    Subsingleton (CategoryTheory.Aut (mRes.{u} n)) := by
  have hid : ∀ η : CategoryTheory.Aut (mRes.{u} n), η = 1 := fun η ↦
    natAut_ext fun W ↦ Equiv.ext fun y ↦ by
      let y' : ZMod n → W.carrier := y
      let P : VectF1Pow.{u} n := VectF1Pow.of n PUnit.{u + 1}
      let f : P ⟶ W := ⟨fun i ↦ PFun.lift (fun _ ↦ y' i)⟩
      let pt : ((mRes.{u} n).obj P).carrier := fun _ ↦ PUnit.unit
      have hxy : y' ∈ ((mRes.{u} n).map f).toFun pt :=
        (mem_mRes_map_toFun n f pt y').mpr fun _ ↦ Part.mem_some _
      have hmem := natAutPerm_naturality_mem η f hxy
      rw [(funext fun _ ↦ Subsingleton.elim _ _ : natAutPerm P η pt = pt)] at hmem
      exact (Part.mem_unique hmem hxy).trans (natAutPerm_one W y).symm
  exact ⟨fun η₁ η₂ ↦ by rw [hid η₁, hid η₂]⟩

private theorem mem_aRes_map_toFun (n : ℕ) [NeZero n] {V W : VectF1Pow.{u} n}
    (f : V ⟶ W) (p : ZMod n × V.carrier) (q : ZMod n × W.carrier) :
    q ∈ ((aRes.{u} n).map f).toFun p ↔ ∃ y ∈ f.component p.1 p.2, (p.1, y) = q := by
  change q ∈ (f.component p.1 p.2).map (fun y ↦ (p.1, y)) ↔ _
  exact Part.mem_map_iff _

/-- Frobenius on `aRes 2` fails naturality with respect to arbitrary `VectF1Pow 2` morphisms. -/
theorem aResFrob_not_natural_on_vectF1Pow :
    ∃ (V : VectF1Pow.{0} 2) (f : V ⟶ V),
      (aRes.{0} 2).map f ≫
          VectF1.ofFun (V := (aRes.{0} 2).obj V) (W := (aRes.{0} 2).obj V) (aResFrob 2 V) ≠
        VectF1.ofFun (V := (aRes.{0} 2).obj V) (W := (aRes.{0} 2).obj V) (aResFrob 2 V) ≫
          (aRes.{0} 2).map f := by
  let V : VectF1Pow.{0} 2 := VectF1Pow.stdSpace 2 2
  let f : V ⟶ V := ⟨fun i ↦ if i = 0 then PFun.lift (fun _ : Fin 2 ↦ (0 : Fin 2))
    else PFun.lift (fun _ : Fin 2 ↦ (1 : Fin 2))⟩
  refine ⟨V, f, fun h ↦ ?_⟩
  have hfx : ((0 : ZMod 2), (0 : Fin 2)) ∈ ((aRes.{0} 2).map f).toFun (0, 0) :=
    (mem_aRes_map_toFun 2 f (0, 0) (0, 0)).mpr ⟨0, by simp [f], rfl⟩
  have hmem : aResFrob 2 V (0, 0) ∈ ((aRes.{0} 2).map f).toFun (aResFrob 2 V (0, 0)) :=
    (mem_comp_ofFun_left (U := (aRes.{0} 2).obj V) (V := (aRes.{0} 2).obj V)
      (W := (aRes.{0} 2).obj V) (aResFrob 2 V) ((aRes.{0} 2).map f) (0, 0) _).mp
      (h ▸ (mem_comp_ofFun_right _ _ _ _).mpr ⟨(0, 0), hfx, rfl⟩)
  rcases (mem_aRes_map_toFun 2 f (aResFrob 2 V (0, 0)) (aResFrob 2 V (0, 0))).mp hmem with
    ⟨y, hy, heq⟩
  rw [aResFrob_apply, zero_add] at hy heq
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  simp only [f, hne, ↓reduceIte] at hy
  have hy1 : y = 1 := Part.mem_some_iff.mp hy
  have h01 : (1 : Fin 2) = 0 := hy1 ▸ congrArg Prod.snd heq
  exact absurd h01 (by decide)

/-- Every natural automorphism of `aRes n` on all of `VectF1Pow n` is trivial. -/
theorem subsingleton_aut_aRes_vectF1Pow (n : ℕ) [NeZero n] :
    Subsingleton (CategoryTheory.Aut (aRes.{u} n)) := by
  have hid : ∀ η : CategoryTheory.Aut (aRes.{u} n), η = 1 := fun η ↦
    natAut_ext fun W ↦ Equiv.ext fun p ↦ by
      have hp : p = (p.1, p.2) := Prod.eta p
      let i := p.1; let x := p.2
      let P : VectF1Pow.{u} n := VectF1Pow.of n (ULift.{u} (Fin 1))
      let f : P ⟶ W := ⟨fun j ↦ if j = i then PFun.lift (fun _ ↦ x) else fun _ ↦ Part.none⟩
      let pt : ZMod n × ULift.{u} (Fin 1) := (i, ULift.up 0)
      have hxy : ((i, x) : ZMod n × W.carrier) ∈ ((aRes.{u} n).map f).toFun pt :=
        (mem_aRes_map_toFun n f pt (i, x)).mpr ⟨x, by simp [f, pt], rfl⟩
      have hmem := natAutPerm_naturality_mem η f hxy
      rcases (mem_aRes_map_toFun n f _ _).mp hmem with ⟨y, hy, heq⟩
      by_cases h1 : (natAutPerm P η pt).1 = i
      · simp only [f, h1, ↓reduceIte] at hy
        have hyx : y = x := Part.mem_some_iff.mp hy
        have hpair : natAutPerm W η p = p := by
          rw [hp]; exact heq.symm.trans (Prod.ext h1 hyx)
        exact hpair.trans (natAutPerm_one W p).symm
      · simp only [f, h1, ↓reduceIte] at hy
        exact absurd hy (Part.notMem_none _)
  exact ⟨fun η₁ η₂ ↦ by rw [hid η₁, hid η₂]⟩

private noncomputable def mResExtPerm (n : ℕ) [NeZero n] (V : VectF1.{u}) :
    CategoryTheory.Aut (scalarExt.{u} n ⋙ mRes.{u} n) →* Equiv.Perm (ZMod n → V.carrier) :=
  natAutPerm V

private noncomputable def mResExtAct (n : ℕ) [NeZero n]
    (η : CategoryTheory.Aut (scalarExt.{u} n ⋙ mRes.{u} n)) (i : ZMod n) : ZMod n :=
  (mResExtPerm n (VectF1.of (ULift.{u} (ZMod n))) η (fun j ↦ ULift.up j) i).down

private theorem mResExt_act {n : ℕ} [NeZero n]
    (η : CategoryTheory.Aut (scalarExt.{u} n ⋙ mRes.{u} n)) (W : VectF1.{u})
    (y : ZMod n → W.carrier) : mResExtPerm n W η y = fun i ↦ y (mResExtAct n η i) := by
  let U : VectF1.{u} := VectF1.of (ULift.{u} (ZMod n))
  let f : U ⟶ W := VectF1.ofFun (fun z ↦ y z.down)
  have hxy : y ∈ ((scalarExt.{u} n ⋙ mRes.{u} n).map f).toFun (fun j ↦ ULift.up j) :=
    (mem_mRes_map_toFun n ((scalarExt.{u} n).map f) _ y).mpr
      fun _ ↦ (mem_ofFun_toFun _ _ _).mpr rfl
  have hRHS : (fun i ↦ y (mResExtAct n η i)) ∈ ((scalarExt.{u} n ⋙ mRes.{u} n).map f).toFun
      (mResExtPerm n U η (fun j ↦ ULift.up j)) :=
    (mem_mRes_map_toFun n ((scalarExt.{u} n).map f) _ _).mpr
      fun _ ↦ (mem_ofFun_toFun _ _ _).mpr rfl
  exact Part.mem_unique (natAutPerm_naturality_mem η f hxy) hRHS

private theorem mResExtAct_mul {n : ℕ} [NeZero n]
    (η₁ η₂ : CategoryTheory.Aut (scalarExt.{u} n ⋙ mRes.{u} n)) (i : ZMod n) :
    mResExtAct n (η₁ * η₂) i = mResExtAct n η₂ (mResExtAct n η₁ i) := by
  rw [mResExtAct, map_mul, Equiv.Perm.mul_apply, mResExt_act]; rfl

private def mResExtPermOf (n : ℕ) [NeZero n] (σ : Equiv.Perm (ZMod n)) (V : VectF1.{u}) :
    Equiv.Perm ((scalarExt.{u} n ⋙ mRes.{u} n).obj V).carrier :=
  ⟨fun (x : ZMod n → V.carrier) i ↦ x (-(σ.symm (-i))), fun x i ↦ x (-(σ (-i))),
    fun (x : ZMod n → V.carrier) ↦ funext fun i ↦ congrArg x (by simp),
    fun (x : ZMod n → V.carrier) ↦ funext fun i ↦ congrArg x (by simp)⟩

private noncomputable def mResExtToPerm (n : ℕ) [NeZero n]
    (η : CategoryTheory.Aut (scalarExt.{u} n ⋙ mRes.{u} n)) : Equiv.Perm (ZMod n) :=
  ⟨fun i ↦ -(mResExtAct n η⁻¹ (-i)), fun i ↦ -(mResExtAct n η (-i)),
    fun i ↦ by dsimp; rw [neg_neg, ← mResExtAct_mul, inv_mul_cancel, mResExtAct, map_one]; simp,
    fun i ↦ by dsimp; rw [neg_neg, ← mResExtAct_mul, mul_inv_cancel, mResExtAct, map_one]; simp⟩

private noncomputable def mResExtAutEquivPerm (n : ℕ) [NeZero n] :
    CategoryTheory.Aut (scalarExt.{u} n ⋙ mRes.{u} n) ≃* Equiv.Perm (ZMod n) where
  toFun := mResExtToPerm.{u} n
  invFun σ := natAutOfPerm (mResExtPermOf n σ)
    (fun f x y h ↦ (mem_mRes_map_toFun n ((scalarExt.{u} n).map f) _ _).mpr fun i ↦
      (mem_mRes_map_toFun n ((scalarExt.{u} n).map f) x y).mp h (-(σ.symm (-i))))
    (fun f x y h ↦ (mem_mRes_map_toFun n ((scalarExt.{u} n).map f) _ _).mpr fun i ↦
      (mem_mRes_map_toFun n ((scalarExt.{u} n).map f) x y).mp h (-(σ (-i))))
  left_inv η :=
    natAut_ext fun W ↦ Equiv.ext fun (y : ZMod n → W.carrier) ↦ funext fun i ↦ by
      dsimp only; rw [natAutPerm_ofPerm]
      change y (-(mResExtToPerm.{u} n η).symm (-i)) = mResExtPerm n W η y i
      simp [mResExtToPerm, mResExt_act]
  right_inv σ := Equiv.ext fun i ↦ by
    change -(natAutPerm (VectF1.of (ULift.{u} (ZMod n)))
      (natAutOfPerm (mResExtPermOf n σ) _ _)⁻¹ (fun j ↦ ULift.up j) (-i)).down = σ i
    rw [map_inv, natAutPerm_ofPerm, Equiv.Perm.inv_def]; change -(-σ (-(-i))) = σ i; simp
  map_mul' η₁ η₂ := Equiv.ext fun i ↦ by
    change -(mResExtAct n (η₁ * η₂)⁻¹ (-i)) =
      -(mResExtAct n η₁⁻¹ (-(-(mResExtAct n η₂⁻¹ (-i)))))
    rw [mul_inv_rev, mResExtAct_mul, neg_neg]

/-- Canonical Frobenius natural automorphism of `scalarExt n ⋙ mRes n`. -/
noncomputable def mResExtFrobIso (n : ℕ) [NeZero n] :
    CategoryTheory.Aut (scalarExt.{u} n ⋙ mRes.{u} n) :=
  (mResExtAutEquivPerm.{u} n).symm (Equiv.addRight 1)

private theorem mResExtPermOf_addRight_one (n : ℕ) [NeZero n] (V : VectF1.{u}) :
    mResExtPermOf.{u} n (Equiv.addRight 1) V = mResFrob n ((scalarExt.{u} n).obj V) :=
  Equiv.ext fun x ↦ funext fun i ↦
    (congrArg x (by change -((-i) + -1) = i + 1; ring)).trans
      (mResFrob_apply n ((scalarExt.{u} n).obj V) x i).symm

/-- Forward component of `mResExtFrobIso` is `VectF1.ofFun (mResFrob n ((scalarExt n).obj V))`. -/
theorem mResExtFrobIso_app_hom (n : ℕ) [NeZero n] (V : VectF1.{u}) :
    ((mResExtFrobIso.{u} n).asIso.app V).hom =
      VectF1.ofFun (mResFrob n ((scalarExt.{u} n).obj V)) := by
  rw [← mResExtPermOf_addRight_one]
  exact vectF1_autMulEquiv_symm_hom (mResExtPermOf.{u} n (Equiv.addRight 1) V)

/-- Inverse component of `mResExtFrobIso` is `VectF1.ofFun (mResFrob n _).symm`. -/
theorem mResExtFrobIso_app_inv (n : ℕ) [NeZero n] (V : VectF1.{u}) :
    ((mResExtFrobIso.{u} n).asIso.app V).inv =
      VectF1.ofFun (mResFrob n ((scalarExt.{u} n).obj V)).symm := by
  rw [← mResExtPermOf_addRight_one]
  exact vectF1_autMulEquiv_symm_inv (mResExtPermOf.{u} n (Equiv.addRight 1) V)

/-- Frobenius-commuting natural automorphisms of `scalarExt n ⋙ mRes n` ≃* `ZMod n`. -/
noncomputable def autFrob_mResExt_mulEquiv (n : ℕ) [NeZero n] :
    AutFrob (mResExtFrobIso.{u} n) ≃* Multiplicative (ZMod n) :=
  (autFrobEquivOfMulEquiv (mResExtAutEquivPerm.{u} n)
    ((mResExtAutEquivPerm.{u} n).apply_symm_apply _)).trans (autFrobPerm_zMod_addRight n)

/-- `autFrob_mResExt_mulEquiv` maps `mResExtFrobIso` to the canonical generator `1` of `ZMod n`. -/
theorem autFrob_mResExt_mulEquiv_frob (n : ℕ) [NeZero n] :
    autFrob_mResExt_mulEquiv.{u} n ⟨mResExtFrobIso.{u} n, mem_AutFrob.mpr (Commute.refl _)⟩ =
      Multiplicative.ofAdd 1 := by
  change Multiplicative.ofAdd ((mResExtAutEquivPerm.{u} n) (mResExtFrobIso.{u} n) 0) = _
  rw [mResExtFrobIso, (mResExtAutEquivPerm.{u} n).apply_symm_apply]
  simp

/-- Frobenius-commuting natural automorphisms of `scalarExt n ⋙ mRes n` are generated by Frobenius.
-/
theorem autFrob_mResExt_generated_by_frob (n : ℕ) [NeZero n] :
    AutFrob (mResExtFrobIso.{u} n) = Subgroup.zpowers (mResExtFrobIso.{u} n) :=
  autFrob_eq_zpowers_of_mulEquiv (mResExtAutEquivPerm.{u} n)
    ((mResExtAutEquivPerm.{u} n).apply_symm_apply _) (autFrobPerm_zMod_addRight_zpowers n)

/-! #### Constant-product functor `V ↦ G × V` and `aResExt` -/

private def prodConstFunctor (G : Type v) : VectF1.{max u v} ⥤ VectF1.{max u v} where
  obj V := VectF1.of (G × V.carrier)
  map f := ⟨fun p ↦ (f.toFun p.2).map (fun y ↦ (p.1, y))⟩
  map_id _ := VectF1.hom_ext <| PFun.ext fun ⟨_, _⟩ ⟨_, _⟩ ↦ by simp
  map_comp f g :=
    VectF1.hom_ext <| funext fun ⟨a, x⟩ ↦ Part.ext fun ⟨b, y⟩ ↦ by
      change (b, y) ∈ ((f.toFun x).bind fun z ↦ g.toFun z).map (fun w ↦ (a, w)) ↔
        (b, y) ∈ ((f.toFun x).map (fun z ↦ (a, z))).bind
          (fun p ↦ (g.toFun p.2).map (fun w ↦ (p.1, w)))
      simp only [Part.mem_map_iff, Part.mem_bind_iff]
      exact ⟨fun ⟨w, ⟨z, hz, hw⟩, h⟩ ↦ ⟨(a, z), ⟨z, hz, rfl⟩, w, hw, h⟩,
        fun ⟨⟨_, _⟩, ⟨z, hz, h1⟩, w, hw, h2⟩ ↦ by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; exact ⟨w, ⟨z, hz, hw⟩, h2⟩⟩

private noncomputable def prodConstToPerm (G : Type v)
    (η : CategoryTheory.Aut (prodConstFunctor.{u, v} G)) : Equiv.Perm G :=
  let P : VectF1.{max u v} := VectF1.of PUnit.{max u v + 1}
  ⟨fun g ↦ (natAutPerm P η (g, PUnit.unit)).1,
    fun g ↦ ((natAutPerm P η).symm (g, PUnit.unit)).1,
    fun g ↦ congrArg Prod.fst ((natAutPerm P η).symm_apply_apply (g, PUnit.unit)),
    fun g ↦ congrArg Prod.fst ((natAutPerm P η).apply_symm_apply (g, PUnit.unit))⟩

private def prodConstPerm {G : Type v} (σ : Equiv.Perm G) (W : VectF1.{max u v}) :
    Equiv.Perm ((prodConstFunctor.{u, v} G).obj W).carrier :=
  Equiv.prodCongr σ (Equiv.refl W.carrier)

private noncomputable def prodConstAutEquivPerm (G : Type v) :
    CategoryTheory.Aut (prodConstFunctor.{u, v} G) ≃* Equiv.Perm G where
  toFun := prodConstToPerm.{u, v} G
  invFun σ := natAutOfPerm (prodConstPerm.{u, v} σ)
    (fun _ ⟨_, _⟩ ⟨_, _⟩ hm ↦ by
      obtain ⟨w, hw, e⟩ := (Part.mem_map_iff _).mp hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact (Part.mem_map_iff _).mpr ⟨w, hw, rfl⟩)
    (fun _ ⟨_, _⟩ ⟨_, _⟩ hm ↦ by
      obtain ⟨w, hw, e⟩ := (Part.mem_map_iff _).mp hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact (Part.mem_map_iff _).mpr ⟨w, hw, rfl⟩)
  left_inv η := natAut_ext fun W ↦ Equiv.ext fun ⟨g, x⟩ ↦ by
    dsimp only; rw [natAutPerm_ofPerm]
    let P : VectF1.{max u v} := VectF1.of PUnit.{max u v + 1}
    let f : P ⟶ W := VectF1.ofFun (fun _ ↦ x)
    have hxy : (g, x) ∈ ((prodConstFunctor.{u, v} G).map f).toFun (g, PUnit.unit) :=
      (Part.mem_map_iff _).mpr ⟨x, (mem_ofFun_toFun _ _ _).mpr rfl, rfl⟩
    have hRHS : (prodConstToPerm.{u, v} G η g, x) ∈
        ((prodConstFunctor.{u, v} G).map f).toFun (natAutPerm P η (g, PUnit.unit)) :=
      (Part.mem_map_iff _).mpr ⟨x, (mem_ofFun_toFun _ _ _).mpr rfl, rfl⟩
    exact (Part.mem_unique (natAutPerm_naturality_mem η f hxy) hRHS).symm
  right_inv σ := Equiv.ext fun g ↦ by
    change (natAutPerm (VectF1.of PUnit.{max u v + 1})
      (natAutOfPerm (prodConstPerm.{u, v} σ) _ _) (g, PUnit.unit)).1 = σ g
    rw [natAutPerm_ofPerm]; rfl
  map_mul' η₁ η₂ := Equiv.ext fun g ↦ by
    change (natAutPerm (VectF1.of PUnit.{max u v + 1}) (η₁ * η₂) (g, PUnit.unit)).1 = _
    rw [map_mul, Equiv.Perm.mul_apply]; rfl

private noncomputable def aResExtAutEquivPerm (n : ℕ) [NeZero n] :
    CategoryTheory.Aut (scalarExt.{u} n ⋙ aRes.{u} n) ≃* Equiv.Perm (ZMod n) :=
  (CategoryTheory.Aut.autMulEquivOfIso <|
    NatIso.ofComponents (F := scalarExt.{u} n ⋙ aRes.{u} n)
      (G := prodConstFunctor.{u, 0} (ZMod n)) (fun _ ↦ Iso.refl _)
      fun _ ↦ VectF1.hom_ext <| (PFun.id_comp _).trans (PFun.comp_id _).symm).trans
    (prodConstAutEquivPerm.{u, 0} (ZMod n))

private theorem aResExtAutEquivPerm_symm_app_hom (n : ℕ) [NeZero n]
    (σ : Equiv.Perm (ZMod n)) (V : VectF1.{u}) :
    ((aResExtAutEquivPerm.{u} n |>.symm σ).asIso.app V).hom =
      VectF1.ofFun (Equiv.prodCongr σ (Equiv.refl V.carrier)) := by
  change 𝟙 _ ≫ ((vectF1_autMulEquiv _).symm (prodConstPerm.{u, 0} σ V)).asIso.hom ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id, vectF1_autMulEquiv_symm_hom]; rfl

private theorem aResExtAutEquivPerm_symm_app_inv (n : ℕ) [NeZero n]
    (σ : Equiv.Perm (ZMod n)) (V : VectF1.{u}) :
    ((aResExtAutEquivPerm.{u} n |>.symm σ).asIso.app V).inv =
      VectF1.ofFun (Equiv.prodCongr σ (Equiv.refl V.carrier)).symm := by
  have h1 : (aResExtAutEquivPerm.{u} n |>.symm σ)⁻¹ =
      (aResExtAutEquivPerm.{u} n |>.symm σ⁻¹) := (map_inv _ σ).symm
  have h2 : (((aResExtAutEquivPerm.{u} n |>.symm σ)⁻¹).asIso.app V).hom =
      ((aResExtAutEquivPerm.{u} n |>.symm σ).asIso.app V).inv := rfl
  rw [← h2, h1, aResExtAutEquivPerm_symm_app_hom n σ⁻¹ V]
  rfl

/-- Canonical Frobenius natural automorphism of `scalarExt n ⋙ aRes n`. -/
noncomputable def aResExtFrobIso (n : ℕ) [NeZero n] :
    CategoryTheory.Aut (scalarExt.{u} n ⋙ aRes.{u} n) :=
  (aResExtAutEquivPerm.{u} n).symm (Equiv.addRight 1)

private theorem prodConstPerm_zMod_addRight_one (n : ℕ) [NeZero n] (V : VectF1.{u}) :
    prodConstPerm.{u, 0} (Equiv.addRight (1 : ZMod n)) V =
      aResFrob n ((scalarExt.{u} n).obj V) :=
  Equiv.ext fun p ↦ (aResFrob_apply n ((scalarExt.{u} n).obj V) p).symm

/-- Forward component of `aResExtFrobIso` is
`VectF1.ofFun (aResFrob n ((scalarExt n).obj V))`. -/
theorem aResExtFrobIso_app_hom (n : ℕ) [NeZero n] (V : VectF1.{u}) :
    ((aResExtFrobIso.{u} n).asIso.app V).hom =
      VectF1.ofFun (aResFrob n ((scalarExt.{u} n).obj V)) := by
  rw [aResExtFrobIso, aResExtAutEquivPerm_symm_app_hom]
  congr 1
  exact congrArg DFunLike.coe (prodConstPerm_zMod_addRight_one n V)

/-- Inverse component of `aResExtFrobIso` is `VectF1.ofFun (aResFrob n _).symm`. -/
theorem aResExtFrobIso_app_inv (n : ℕ) [NeZero n] (V : VectF1.{u}) :
    ((aResExtFrobIso.{u} n).asIso.app V).inv =
      VectF1.ofFun (aResFrob n ((scalarExt.{u} n).obj V)).symm := by
  rw [aResExtFrobIso, aResExtAutEquivPerm_symm_app_inv]
  congr 1
  exact congrArg (fun e : Equiv.Perm _ ↦ ⇑e.symm) (prodConstPerm_zMod_addRight_one n V)

/-- Frobenius-commuting natural automorphisms of `scalarExt n ⋙ aRes n` ≃* `ZMod n`. -/
noncomputable def autFrob_aResExt_mulEquiv (n : ℕ) [NeZero n] :
    AutFrob (aResExtFrobIso.{u} n) ≃* Multiplicative (ZMod n) :=
  (autFrobEquivOfMulEquiv (aResExtAutEquivPerm.{u} n)
    ((aResExtAutEquivPerm.{u} n).apply_symm_apply _)).trans (autFrobPerm_zMod_addRight n)

/-- `autFrob_aResExt_mulEquiv` maps `aResExtFrobIso` to the canonical generator `1` of `ZMod n`. -/
theorem autFrob_aResExt_mulEquiv_frob (n : ℕ) [NeZero n] :
    autFrob_aResExt_mulEquiv.{u} n ⟨aResExtFrobIso.{u} n, mem_AutFrob.mpr (Commute.refl _)⟩ =
      Multiplicative.ofAdd 1 := by
  change Multiplicative.ofAdd ((aResExtAutEquivPerm.{u} n) (aResExtFrobIso.{u} n) 0) = _
  rw [aResExtFrobIso, (aResExtAutEquivPerm.{u} n).apply_symm_apply]
  simp

/-- Frobenius-commuting natural automorphisms of `scalarExt n ⋙ aRes n` are generated by Frobenius.
-/
theorem autFrob_aResExt_generated_by_frob (n : ℕ) [NeZero n] :
    AutFrob (aResExtFrobIso.{u} n) = Subgroup.zpowers (aResExtFrobIso.{u} n) :=
  autFrob_eq_zpowers_of_mulEquiv (aResExtAutEquivPerm.{u} n)
    ((aResExtAutEquivPerm.{u} n).apply_symm_apply _) (autFrobPerm_zMod_addRight_zpowers n)

private def vectF1Pow_autEquiv {n : ℕ} [NeZero n] (V : VectF1Pow.{u} n) :
    CategoryTheory.Aut V ≃ (ZMod n → Equiv.Perm V.carrier) where
  toFun e i := vectF1_isoEquiv (VectF1.of V.carrier) (VectF1.of V.carrier)
    { hom := ⟨e.asIso.hom.component i⟩
      inv := ⟨e.asIso.inv.component i⟩
      hom_inv_id := VectF1.hom_ext
        (congrFun (congrArg VectF1Pow.Hom.component e.asIso.hom_inv_id) i)
      inv_hom_id := VectF1.hom_ext
        (congrFun (congrArg VectF1Pow.Hom.component e.asIso.inv_hom_id) i) }
  invFun σ :=
    let iso := fun i ↦
      (vectF1_isoEquiv (VectF1.of V.carrier) (VectF1.of V.carrier)).symm (σ i)
    CategoryTheory.Aut.of
      { hom := ⟨fun i ↦ (iso i).hom.toFun⟩
        inv := ⟨fun i ↦ (iso i).inv.toFun⟩
        hom_inv_id := VectF1Pow.hom_ext <| funext fun i ↦
          congrArg VectF1.Hom.toFun (iso i).hom_inv_id
        inv_hom_id := VectF1Pow.hom_ext <| funext fun i ↦
          congrArg VectF1.Hom.toFun (iso i).inv_hom_id }
  left_inv e := CategoryTheory.Aut.ext <| Iso.ext <| VectF1Pow.hom_ext <| funext fun i ↦
    congrArg (fun x : VectF1.of V.carrier ≅ VectF1.of V.carrier ↦ x.hom.toFun) <|
      (vectF1_isoEquiv (VectF1.of V.carrier) (VectF1.of V.carrier)).left_inv
        { hom := ⟨e.asIso.hom.component i⟩
          inv := ⟨e.asIso.inv.component i⟩
          hom_inv_id := VectF1.hom_ext
            (congrFun (congrArg VectF1Pow.Hom.component e.asIso.hom_inv_id) i)
          inv_hom_id := VectF1.hom_ext
            (congrFun (congrArg VectF1Pow.Hom.component e.asIso.inv_hom_id) i) }
  right_inv σ := funext fun i ↦
    (vectF1_isoEquiv (VectF1.of V.carrier) (VectF1.of V.carrier)).right_inv (σ i)

/-- Unconditional non-degenerate witness for the $\mathbb{F}_{1^n}$-Galois theory constructions
at $n = 3$, $V = \mathbb{F}_{1^3}^2$, and $W = \mathbb{F}_1^2$:
$|\mathrm{Aut}_\varphi(\mathrm{aRes} \circ \mathrm{Ext})| = 3$, $|\mathrm{Aut}(V)| = 8$,
$|\mathrm{aRes}(V)| = 6$, and $|\mathrm{Ext}(W)| = 2$. -/
theorem f1Galois_nonvacuity :
    ∃ (V : VectF1Pow.{0} 3) (W : VectF1.{0}),
      V = VectF1Pow.stdSpace 3 2 ∧
      W = VectF1.stdSpace 2 ∧
      Nat.card (AutFrob (aResExtFrobIso.{0} 3)) = 3 ∧
      Nat.card (CategoryTheory.Aut V) = 8 ∧
      Nat.card (((aRes.{0} 3).obj V).carrier) = 6 ∧
      Nat.card (((scalarExt.{0} 3).obj W).carrier) = 2 := by
  refine ⟨VectF1Pow.stdSpace 3 2, VectF1.stdSpace 2, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_congr (autFrob_aResExt_mulEquiv.{0} 3).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
  · rw [Nat.card_congr (vectF1Pow_autEquiv (VectF1Pow.stdSpace 3 2)), Nat.card_fun,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin,
      ZMod.card]
    rfl
  · rw [aRes_obj_carrier, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card,
      Fintype.card_fin]
  · rw [scalarExt_obj_carrier, Nat.card_eq_fintype_card, Fintype.card_fin]

end Papers.arxiv_2204_00658
