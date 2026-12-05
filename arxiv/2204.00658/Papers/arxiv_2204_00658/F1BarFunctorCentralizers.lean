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

public import Papers.arxiv_2204_00658.F1BarDefs
public import Papers.arxiv_2204_00658.F1GaloisTheory

import Mathlib.Tactic.TypeStar
import Papers.arxiv_2204_00658.F1BarGaloisTheory

/-!
# Functor Centralizers and Naturality Obstructions over $\overline{\mathbb{F}}_1$

Continuation of `Papers.arxiv_2204_00658.F1BarGaloisTheory` formalizing functor-level
$\hat{\mathbb{Z}}$ centralizers (`mResBarExtFrobIso`, `autFrob_mResBarExt_mulEquiv`,
`aResBarExtAutEquivPerm`, `aResBarExtFrobIso`, `ContAutFrobAResBarExt`,
`autFrob_aResBarExt_mulEquiv`, `not_nonempty_mulEquiv_autFrob_aResBarExt`) and naturality
obstructions (`aResBarFrob_not_natural_on_vectF1Bar`, `subsingleton_aut_aResBar`,
`mResBarFrob_not_natural_on_vectF1Bar`, `subsingleton_aut_mResBar`) from Appendix A.2
(`app:f1-galois`, lines 1320--1352) of Xavier Caruso, Agnès David, and Ariane Mézard,
*Can we dream of a 1-adic Langlands correspondence?* (`arXiv:2204.00658`), under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2204_00658

open CategoryTheory

universe u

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

private theorem ofFun_not_natural_of_mem {C : Type*} [Category C] (F : C ⥤ VectF1.{u})
    {V : C} (f : V ⟶ V) (φ : Equiv.Perm (F.obj V).carrier) {x y : (F.obj V).carrier}
    (hxy : y ∈ (F.map f).toFun x) (hnot : φ y ∉ (F.map f).toFun (φ x)) :
    F.map f ≫ VectF1.ofFun φ ≠ VectF1.ofFun φ ≫ F.map f := fun h ↦
  hnot ((mem_comp_ofFun_left φ (F.map f) x (φ y)).mp
    (h ▸ (mem_comp_ofFun_right (F.map f) φ x (φ y)).mpr ⟨y, hxy, rfl⟩))

private noncomputable def natAutPerm {C : Type*} [Category C] {F : C ⥤ VectF1.{u}} (X : C) :
    Aut F →* Equiv.Perm (F.obj X).carrier :=
  ⟨⟨fun η ↦ vectF1_autMulEquiv (F.obj X) (Aut.of (η.asIso.app X)),
    map_one (vectF1_autMulEquiv (F.obj X))⟩, fun η₁ η₂ ↦ map_mul
      (vectF1_autMulEquiv (F.obj X)) (Aut.of (η₁.asIso.app X)) (Aut.of (η₂.asIso.app X))⟩

private theorem natAut_ext {C : Type*} [Category C] {F : C ⥤ VectF1.{u}}
    {η₁ η₂ : Aut F} (h : ∀ X, natAutPerm X η₁ = natAutPerm X η₂) : η₁ = η₂ := by
  apply Aut.ext; apply Iso.ext; ext X : 2
  exact congrArg (fun a : Aut (F.obj X) ↦ a.asIso.hom)
    ((vectF1_autMulEquiv (F.obj X)).injective (h X))

private noncomputable def natAutOfPerm {C : Type*} [Category C] {F : C ⥤ VectF1.{u}}
    (p : ∀ X, Equiv.Perm (F.obj X).carrier)
    (hfwd : ∀ {X Y} (f : X ⟶ Y) x y, y ∈ (F.map f).toFun x → p Y y ∈ (F.map f).toFun (p X x))
    (hbwd : ∀ {X Y} (f : X ⟶ Y) x y, y ∈ (F.map f).toFun x →
      (p Y).symm y ∈ (F.map f).toFun ((p X).symm x)) : Aut F :=
  Aut.of <| NatIso.ofComponents (fun X ↦ ((vectF1_autMulEquiv (F.obj X)).symm (p X)).asIso)
    fun {X Y} f ↦ VectF1.hom_ext <| PFun.ext fun x y ↦ by
      simp only [vectF1_autMulEquiv_symm_hom]
      exact (mem_comp_ofFun_right _ _ _ _).trans <| Iff.trans
        ⟨fun ⟨z, hz, hy⟩ ↦ hy.symm ▸ hfwd f x z hz,
         fun hy ↦ ⟨(p Y).symm y, by simpa using hbwd f (p X x) y hy,
           ((p Y).apply_symm_apply y).symm⟩⟩ (mem_comp_ofFun_left _ _ _ _).symm

private theorem natAutPerm_ofPerm {C : Type*} [Category C] {F : C ⥤ VectF1.{u}}
    (p : ∀ X, Equiv.Perm (F.obj X).carrier) (hfwd hbwd) (X : C) :
    natAutPerm X (natAutOfPerm p hfwd hbwd) = p X :=
  (vectF1_autMulEquiv (F.obj X)).apply_symm_apply _

private theorem natAutPerm_naturality_mem {C : Type*} [Category C] {F : C ⥤ VectF1.{u}}
    (η : Aut F) {X Y : C} (f : X ⟶ Y) {x : (F.obj X).carrier} {y : (F.obj Y).carrier}
    (hxy : y ∈ (F.map f).toFun x) : natAutPerm Y η y ∈ (F.map f).toFun (natAutPerm X η x) := by
  have happ (Z : C) : η.asIso.hom.app Z = VectF1.ofFun (natAutPerm Z η) := by
    have h := congrArg (fun a ↦ a.asIso.hom)
      ((vectF1_autMulEquiv (F.obj Z)).symm_apply_apply (Aut.of (η.asIso.app Z)))
    rw [vectF1_autMulEquiv_symm_hom] at h; exact h.symm
  have hnat := congrArg (fun m ↦ m.toFun x) (η.asIso.hom.naturality f)
  rw [happ X, happ Y] at hnat
  exact (mem_comp_ofFun_left _ _ _ _).mp <| hnat ▸
    (mem_comp_ofFun_right _ _ _ _).mpr ⟨y, hxy, rfl⟩

private theorem commute_iff_map {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {x y : G} {z : H} (hz : e y = z) : Commute x y ↔ Commute (e x) z :=
  hz ▸ ⟨fun h ↦ h.map e, fun h ↦ e.injective (by rw [map_mul, map_mul]; exact h)⟩

private def subgroupEquivOfMulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {S : Subgroup G} {T : Subgroup H} (h : ∀ g, g ∈ S ↔ e g ∈ T) : S ≃* T :=
  ⟨⟨fun g ↦ ⟨e g.1, (h g.1).mp g.2⟩, fun t ↦ ⟨e.symm t.1, (h (e.symm t.1)).mpr
      (by rw [e.apply_symm_apply]; exact t.2)⟩,
    fun g ↦ Subtype.ext (e.symm_apply_apply g.1), fun t ↦ Subtype.ext (e.apply_symm_apply t.1)⟩,
    fun g₁ g₂ ↦ Subtype.ext (map_mul e g₁.1 g₂.1)⟩

private def autFrobEquivOfMulEquiv {C : Type*} [Category C] {X : C} {α : Type u}
    (e : Aut X ≃* Equiv.Perm α) {φ : Aut X} {ψ : Equiv.Perm α} (h : e φ = ψ) :
    AutFrob φ ≃* AutFrobPerm α ψ :=
  subgroupEquivOfMulEquiv e fun _ ↦
    (mem_AutFrob.trans (commute_iff_map e h)).trans mem_AutFrobPerm.symm

private theorem evalPeriodic_add {α : Type*} {s : ℕ → α}
    (hs : ∃ T, 0 < T ∧ Function.Periodic s T) {T : ℕ+} (hT : Function.Periodic s T)
    (a : Additive TauCeti.zHat.{u}) (i : ℕ) :
    evalPeriodicAtZHat s hs ((i : Additive TauCeti.zHat.{u}) + a) =
      s (i + (TauCeti.zHat.toZMod T a).val) := by
  rw [evalPeriodicAtZHat_eq _ _ _ (T := T) hT]
  have h : TauCeti.zHat.toZMod T ((i : Additive TauCeti.zHat.{u}) + a) =
      ((i + (TauCeti.zHat.toZMod T a).val : ℕ) : ZMod T) := by simp [map_add, map_natCast]
  rw [h, ZMod.val_natCast]; exact hT.map_mod_nat _

private noncomputable def periodicSeqShift {X : Type u} (a : Additive TauCeti.zHat.{u})
    (s : PeriodicSeq X) : PeriodicSeq X :=
  ⟨fun i ↦ evalPeriodicAtZHat s.toFun s.periodic' ((i : Additive TauCeti.zHat.{u}) + a), by
    obtain ⟨T, hT, hper⟩ := s.periodic'; refine ⟨T, hT, fun i ↦ ?_⟩; dsimp only
    rw [evalPeriodic_add _ (T := ⟨T, hT⟩) hper, evalPeriodic_add _ (T := ⟨T, hT⟩) hper]
    simpa [Nat.add_right_comm] using hper (i + (TauCeti.zHat.toZMod ⟨T, hT⟩ a).val)⟩

private theorem periodicSeqShift_toFun_eq {X : Type u} (a : Additive TauCeti.zHat.{u})
    (s : PeriodicSeq X) {T : ℕ+} (hT : Function.Periodic s.toFun T) (i : ℕ) :
    (periodicSeqShift a s).toFun i = s.toFun (i + (TauCeti.zHat.toZMod T a).val) :=
  evalPeriodic_add s.periodic' hT a i

private theorem periodicSeqShift_zero {X : Type u} (s : PeriodicSeq X) :
    periodicSeqShift 0 s = s := by
  obtain ⟨T, hT, hper⟩ := s.periodic'
  exact PeriodicSeq.ext <| funext fun i ↦ by
    rw [periodicSeqShift_toFun_eq 0 s (T := ⟨T, hT⟩) hper, map_zero, ZMod.val_zero, add_zero]

private theorem periodicSeqShift_add {X : Type u} (a b : Additive TauCeti.zHat.{u})
    (s : PeriodicSeq X) : periodicSeqShift a (periodicSeqShift b s) =
      periodicSeqShift (a + b) s := by
  obtain ⟨T, hT, hper⟩ := s.periodic'; let Tp : ℕ+ := ⟨T, hT⟩
  have hperTp : Function.Periodic s.toFun Tp := hper
  have hperb : Function.Periodic (periodicSeqShift b s).toFun Tp := fun j ↦ by
    rw [periodicSeqShift_toFun_eq b s hperTp, periodicSeqShift_toFun_eq b s hperTp]
    simpa [Nat.add_right_comm] using hperTp (j + (TauCeti.zHat.toZMod Tp b).val)
  refine PeriodicSeq.ext <| funext fun i ↦ ?_
  rw [periodicSeqShift_toFun_eq a _ hperb, periodicSeqShift_toFun_eq b s hperTp,
    periodicSeqShift_toFun_eq (a + b) s hperTp, ← hperTp.map_mod_nat,
    ← hperTp.map_mod_nat (i + (TauCeti.zHat.toZMod Tp (a + b)).val)]
  congr 1; rw [← ZMod.val_natCast (n := Tp), ← ZMod.val_natCast (n := Tp)]
  congr 1; simp [map_add, Nat.cast_add, add_assoc]

private noncomputable def periodicSeqShiftEquiv {X : Type u} (a : Additive TauCeti.zHat.{u}) :
    Equiv.Perm (PeriodicSeq X) :=
  ⟨periodicSeqShift a, periodicSeqShift (-a),
    fun s ↦ (periodicSeqShift_add (-a) a s).trans <| by rw [neg_add_cancel, periodicSeqShift_zero],
    fun s ↦ (periodicSeqShift_add a (-a) s).trans <| by rw [add_neg_cancel, periodicSeqShift_zero]⟩

private theorem periodicSeqShift_map_mem {V W : VectF1.{u}} (f : V ⟶ W)
    (c : Additive TauCeti.zHat.{u}) (s : PeriodicSeq (scalarExtBar.{u}.obj V).carrier)
    (u : PeriodicSeq (scalarExtBar.{u}.obj W).carrier)
    (hu : u ∈ (mResBar.{u}.map (scalarExtBar.{u}.map f)).toFun s) :
    periodicSeqShift c u ∈
      (mResBar.{u}.map (scalarExtBar.{u}.map f)).toFun (periodicSeqShift c s) := by
  obtain ⟨T₁, hT₁, hper₁⟩ := s.periodic'; obtain ⟨T₂, hT₂, hper₂⟩ := u.periodic'
  let M : ℕ+ := ⟨T₁ * T₂, Nat.mul_pos hT₁ hT₂⟩
  have hM₁ : Function.Periodic s.toFun M := fun j ↦ by
    simpa [M, nsmul_eq_mul, mul_comm] using hper₁.nsmul T₂ j
  have hM₂ : Function.Periodic u.toFun M := fun j ↦ by
    simpa [M, nsmul_eq_mul] using hper₂.nsmul T₁ j
  refine (mem_mResBar_map_toFun (scalarExtBar.{u}.map f) _ _).mpr fun i ↦ ?_
  rw [periodicSeqShift_toFun_eq c u hM₂, periodicSeqShift_toFun_eq c s hM₁]
  exact (mem_mResBar_map_toFun (scalarExtBar.{u}.map f) s u).mp hu _

private noncomputable def mResBarExtShift (a : Additive TauCeti.zHat.{u}) :
    Aut (scalarExtBar.{u} ⋙ mResBar.{u}) :=
  natAutOfPerm (fun _ ↦ periodicSeqShiftEquiv a)
    (fun f _ _ hu ↦ periodicSeqShift_map_mem f a _ _ hu)
    (fun f _ _ hu ↦ periodicSeqShift_map_mem f (-a) _ _ hu)

private theorem mResBarExtPerm_shift (V : VectF1.{u}) (a : Additive TauCeti.zHat.{u})
    (s : PeriodicSeq V.carrier) :
    natAutPerm (F :=
      scalarExtBar.{u} ⋙ mResBar.{u}) V (mResBarExtShift a) s = periodicSeqShift a s :=
  congrArg (fun g : Equiv.Perm ((scalarExtBar.{u} ⋙ mResBar.{u}).obj V).carrier ↦ g s)
    (natAutPerm_ofPerm _ _ _ V)

/-- Canonical Frobenius natural automorphism of `scalarExtBar ⋙ mResBar`. -/
noncomputable def mResBarExtFrobIso : Aut (scalarExtBar.{u} ⋙ mResBar.{u}) :=
  mResBarExtShift.{u} 1

private theorem periodicSeqShift_one_eq_mResBarFrob (V : VectF1.{u}) :
    periodicSeqShiftEquiv (X := V.carrier) 1 = mResBarFrob (scalarExtBar.{u}.obj V) :=
  Equiv.ext fun s ↦ PeriodicSeq.ext <| funext fun i ↦ by
    have h1 : ((i + 1 : ℕ) : Additive TauCeti.zHat.{u}) = (i : Additive TauCeti.zHat.{u}) + 1 := by
      push_cast; rfl
    exact ((congrArg (evalPeriodicAtZHat s.toFun s.periodic') h1.symm).trans
      (evalPeriodicAtZHat_natCast s.toFun s.periodic' (i + 1))).trans
      (mResBarFrob_apply_toFun (scalarExtBar.{u}.obj V) s i).symm

/-- Forward component of `mResBarExtFrobIso` is `VectF1.ofFun (mResBarFrob _)`. -/
theorem mResBarExtFrobIso_app_hom (V : VectF1.{u}) :
    (mResBarExtFrobIso.{u}.asIso.app V).hom =
      VectF1.ofFun (mResBarFrob (scalarExtBar.{u}.obj V)) := by
  rw [← periodicSeqShift_one_eq_mResBarFrob]; exact vectF1_autMulEquiv_symm_hom _

/-- Inverse component of `mResBarExtFrobIso` is `VectF1.ofFun (mResBarFrob _).symm`. -/
theorem mResBarExtFrobIso_app_inv (V : VectF1.{u}) :
    (mResBarExtFrobIso.{u}.asIso.app V).inv =
      VectF1.ofFun (mResBarFrob (scalarExtBar.{u}.obj V)).symm := by
  rw [← periodicSeqShift_one_eq_mResBarFrob]; exact vectF1_autMulEquiv_symm_inv _

private theorem mResBarExtShift_mul (a b : Additive TauCeti.zHat.{u}) :
    mResBarExtShift.{u} a * mResBarExtShift.{u} b = mResBarExtShift.{u} (a + b) :=
  natAut_ext fun V ↦ Equiv.ext fun s ↦ by
    have h1 : natAutPerm (F := scalarExtBar.{u} ⋙ mResBar.{u}) V
        (mResBarExtShift a * mResBarExtShift b) s =
        natAutPerm (F := scalarExtBar.{u} ⋙ mResBar.{u}) V (mResBarExtShift a)
          (natAutPerm (F := scalarExtBar.{u} ⋙ mResBar.{u}) V (mResBarExtShift b) s) := by
      rw [map_mul]; rfl
    exact h1.trans <| (congrArg _ (mResBarExtPerm_shift V b s)).trans <|
      (mResBarExtPerm_shift V a _).trans <| (periodicSeqShift_add a b s).trans
        (mResBarExtPerm_shift V (a + b) s).symm

private theorem mResBarExt_nat_eval {V W : VectF1.{u}}
    (η : Aut (scalarExtBar.{u} ⋙ mResBar.{u})) (f : V.carrier → W.carrier)
    (s : PeriodicSeq V.carrier) (t : PeriodicSeq W.carrier) (hst : ∀ i, t.toFun i = f (s.toFun i))
    (i : ℕ) :
    (natAutPerm (F := scalarExtBar.{u} ⋙ mResBar.{u}) W η t).toFun i =
      f ((natAutPerm (F := scalarExtBar.{u} ⋙ mResBar.{u}) V η s).toFun i) := by
  have hxy : t ∈ ((scalarExtBar.{u} ⋙ mResBar.{u}).map (VectF1.ofFun f)).toFun s :=
    (mem_mResBar_map_toFun (scalarExtBar.{u}.map (VectF1.ofFun f)) s t).mpr fun j ↦ by
      rw [scalarExtBar_map_component, VectF1.ofFun_toFun]; exact Part.mem_some_iff.mpr (hst j)
  let r : PeriodicSeq W.carrier :=
    ⟨fun j ↦ f ((natAutPerm (F := scalarExtBar.{u} ⋙ mResBar.{u}) V η s).toFun j),
      let ⟨T, hT, hper⟩ := (natAutPerm (F := scalarExtBar.{u} ⋙ mResBar.{u}) V η s).periodic'
      ⟨T, hT, fun j ↦ congrArg f (hper j)⟩⟩
  have hr : r ∈ ((scalarExtBar.{u} ⋙ mResBar.{u}).map (VectF1.ofFun f)).toFun
      (natAutPerm (F := scalarExtBar.{u} ⋙ mResBar.{u}) V η s) :=
    (mem_mResBar_map_toFun (scalarExtBar.{u}.map (VectF1.ofFun f)) _ r).mpr fun j ↦ by
      rw [scalarExtBar_map_component, VectF1.ofFun_toFun]; exact Part.mem_some _
  exact congrArg (fun q : PeriodicSeq W.carrier ↦ q.toFun i)
    (Part.mem_unique (natAutPerm_naturality_mem η (VectF1.ofFun f) hxy) hr)

/-- Frobenius-commuting natural automorphisms of `scalarExtBar ⋙ mResBar` ≃* $\hat{\mathbb{Z}}$
(with no extra continuity hypothesis required). -/
noncomputable def autFrob_mResBarExt_mulEquiv :
    AutFrob mResBarExtFrobIso.{u} ≃* TauCeti.zHat.{u} :=
  let perm := natAutPerm (F := scalarExtBar.{u} ⋙ mResBar.{u})
  let φ : TauCeti.zHat.{u} →* AutFrob mResBarExtFrobIso.{u} :=
    ⟨⟨fun a ↦ ⟨mResBarExtShift.{u} (Additive.ofMul a), mem_AutFrob.mpr <|
        (mResBarExtShift_mul _ 1).trans ((congrArg mResBarExtShift (add_comm _ 1)).trans
          (mResBarExtShift_mul 1 _).symm)⟩,
      Subtype.ext <| natAut_ext fun V ↦ Equiv.ext fun s ↦
        (congrArg (fun c ↦ perm V (mResBarExtShift c) s) ofMul_one).trans <|
          (mResBarExtPerm_shift V 0 s).trans <| (periodicSeqShift_zero s).trans <|
            congrFun (congrArg DFunLike.coe (map_one (perm V)).symm) s⟩,
      fun a b ↦ Subtype.ext (mResBarExtShift_mul (Additive.ofMul a) (Additive.ofMul b)).symm⟩
  (MulEquiv.ofBijective φ <| by
    let U (n : ℕ+) : VectF1.{u} := VectF1.of (ULift.{u} (ZMod n))
    let e (n : ℕ+) : PeriodicSeq (ULift.{u} (ZMod n)) :=
      ⟨fun i ↦ ULift.up (i : ZMod n), ⟨n, n.pos, fun _ ↦ by simp [Nat.cast_add]⟩⟩
    refine ⟨fun a b hab ↦ ?_, fun ⟨η, hcomm⟩ ↦ ?_⟩
    · apply Additive.ofMul.injective; refine TauCeti.zHat.ext_of_toZMod fun n ↦ ?_
      have happ := congrArg (fun α : AutFrob mResBarExtFrobIso.{u} ↦
        ((perm (U n) α.1 (e n)).toFun 0).down) hab
      have hsh (c : Additive TauCeti.zHat.{u}) :
          ((perm (U n) (mResBarExtShift c) (e n)).toFun 0).down = TauCeti.zHat.toZMod n c := by
        rw [congrArg (fun s : PeriodicSeq _ ↦ (s.toFun 0).down)
            (mResBarExtPerm_shift (U n) c (e n)),
          periodicSeqShift_toFun_eq c (e n) (T := n) (fun _ ↦ by simp [e, Nat.cast_add])]
        simp [e]
      exact (hsh _).symm.trans (happ.trans (hsh _))
    · let aSeq (n : ℕ+) : ZMod n := ((perm (U n) η (e n)).toFun 0).down
      obtain ⟨a, ha, _⟩ := TauCeti.zHat.existsUnique_forall_toZMod_eq aSeq fun m n h ↦
        (congrArg ULift.down (mResBarExt_nat_eval η (V := U n) (W := U m)
          (fun z ↦ ULift.up (ZMod.castHom h (ZMod m) z.down)) (e n) (e m)
          (fun _ ↦ by simp [e, map_natCast]) 0)).symm
      have he_act : ∀ (n : ℕ+) (i : ℕ),
          ((perm (U n) η (e n)).toFun i).down = (i : ZMod n) + aSeq n := fun n i ↦ by
        have hfrob_one (s : PeriodicSeq (ULift.{u} (ZMod n))) (k : ℕ) :
            (periodicSeqShift 1 s).toFun k = s.toFun (k + 1) := by
          simpa [periodicSeqShift, Nat.cast_add] using
            evalPeriodicAtZHat_natCast s.toFun s.periodic' (k + 1)
        induction i with
        | zero => simp [aSeq]
        | succ i ih =>
          have hnat_d := congrArg ULift.down (mResBarExt_nat_eval η (V := U n) (W := U n)
            (fun z ↦ ULift.up (z.down + 1)) (e n) (periodicSeqShift 1 (e n))
            (fun k ↦ by rw [hfrob_one]; simp [e, Nat.cast_add]) i)
          have hcomm_e := congrArg (fun g : Equiv.Perm ((scalarExtBar.{u} ⋙ mResBar.{u}).obj
            (U n)).carrier ↦ g (e n)) ((map_mul (perm (U n)) η mResBarExtFrobIso).symm.trans <|
              (congrArg (perm (U n)) (mem_AutFrob.mp hcomm)).trans
                (map_mul (perm (U n)) mResBarExtFrobIso η))
          have hf1 (s : PeriodicSeq (ULift.{u} (ZMod n))) :
              perm (U n) mResBarExtFrobIso s = periodicSeqShift 1 s :=
            mResBarExtPerm_shift (U n) 1 s
          have h1 : perm (U n) η (periodicSeqShift 1 (e n)) =
              periodicSeqShift 1 (perm (U n) η (e n)) :=
            (congrArg (perm (U n) η) (hf1 (e n))).symm.trans (hcomm_e.trans (hf1 _))
          have h2 := (congrArg (fun s : PeriodicSeq (ULift.{u} (ZMod n)) ↦
            (s.toFun i).down) h1).trans (congrArg ULift.down (hfrob_one (perm (U n) η (e n)) i))
          exact h2.symm.trans <| hnat_d.trans <| by rw [ih, Nat.cast_succ]; ring
      refine ⟨a.toMul, Subtype.ext <| natAut_ext fun W ↦ Equiv.ext fun s ↦ ?_⟩
      let sw : PeriodicSeq W.carrier := s
      obtain ⟨T, hT, hper⟩ := sw.periodic'; let n : ℕ+ := ⟨T, hT⟩
      have hper' : Function.Periodic sw.toFun n := hper
      have hstep := mResBarExt_nat_eval η (V := U n) (W := W) (fun z ↦ sw.toFun z.down.val)
        (e n) sw (fun k ↦ (ZMod.val_natCast (n := n) k).symm ▸ (hper'.map_mod_nat k).symm)
      refine (mResBarExtPerm_shift W a sw).trans (PeriodicSeq.ext <| funext fun i ↦ ?_)
      rw [periodicSeqShift_toFun_eq a sw hper' i, hstep i, he_act n i, ← ha n]
      have hval : ((i : ZMod n) + TauCeti.zHat.toZMod n a).val =
          (i + (TauCeti.zHat.toZMod n a).val) % (n : ℕ) := by
        rw [← ZMod.val_natCast (n := n)]; congr 1; simp [Nat.cast_add]
      rw [hval, hper'.map_mod_nat]).symm

/-- `autFrob_mResBarExt_mulEquiv` maps `mResBarExtFrobIso` to `TauCeti.zHat.gen`. -/
theorem autFrob_mResBarExt_mulEquiv_frob :
    autFrob_mResBarExt_mulEquiv.{u}
      ⟨mResBarExtFrobIso.{u}, mem_AutFrob.mpr (Commute.refl _)⟩ = TauCeti.zHat.gen :=
  ((autFrob_mResBarExt_mulEquiv.{u}).toEquiv.eq_symm_apply).mp <| Subtype.ext <| by
    change mResBarExtShift.{u} 1 = mResBarExtShift.{u} (Additive.ofMul TauCeti.zHat.gen)
    rw [TauCeti.zHat.ofMul_gen]

private theorem mem_aResBar_scalarExtBar_map {W₁ W₂ : VectF1.{u}} (f : W₁ ⟶ W₂)
    {a b : Additive TauCeti.zHat.{u}} {x : W₁.carrier} {y : W₂.carrier} :
    ((b, y) : ((scalarExtBar.{u} ⋙ aResBar.{u}).obj W₂).carrier) ∈
      ((scalarExtBar.{u} ⋙ aResBar.{u}).map f).toFun (a, x) ↔ a = b ∧ y ∈ f.toFun x := by
  have hev : evalPeriodicAtZHat (fun _ : ℕ ↦ f.toFun x)
      ((scalarExtBar.{u}.map f).periodic' x) a = f.toFun x :=
    evalPeriodicAtZHat_eq (fun _ : ℕ ↦ f.toFun x) _ a (T := 1) fun _ ↦ rfl
  change (b, y) ∈ (evalPeriodicAtZHat (fun _ : ℕ ↦ f.toFun x)
    ((scalarExtBar.{u}.map f).periodic' x) a).map (fun w : W₂.carrier ↦ (a, w)) ↔ _
  rw [hev]
  exact (Part.mem_map_iff _).trans
    ⟨fun ⟨w, hw, e⟩ ↦ ⟨(Prod.mk.inj e).1, (Prod.mk.inj e).2 ▸ hw⟩,
      fun ⟨h1, h2⟩ ↦ ⟨y, h2, Prod.ext h1 rfl⟩⟩

private def aResBarExtPermOf (σ : Equiv.Perm (Additive TauCeti.zHat.{u})) (W : VectF1.{u}) :
    Equiv.Perm ((scalarExtBar.{u} ⋙ aResBar.{u}).obj W).carrier :=
  Equiv.prodCongr σ (Equiv.refl W.carrier)

private theorem aResBarExtPermOf_fwd {W₁ W₂ : VectF1.{u}}
    (σ : Equiv.Perm (Additive TauCeti.zHat.{u}))
    (f : W₁ ⟶ W₂) (x y) (hm : y ∈ ((scalarExtBar.{u} ⋙ aResBar.{u}).map f).toFun x) :
    aResBarExtPermOf σ W₂ y ∈
      ((scalarExtBar.{u} ⋙ aResBar.{u}).map f).toFun (aResBarExtPermOf σ W₁ x) :=
  let ⟨h1, h2⟩ := (mem_aResBar_scalarExtBar_map f).mp hm
  (mem_aResBar_scalarExtBar_map f).mpr ⟨congrArg σ h1, h2⟩

private theorem aResBarExtPermOf_bwd {W₁ W₂ : VectF1.{u}}
    (σ : Equiv.Perm (Additive TauCeti.zHat.{u}))
    (f : W₁ ⟶ W₂) (x y) (hm : y ∈ ((scalarExtBar.{u} ⋙ aResBar.{u}).map f).toFun x) :
    (aResBarExtPermOf σ W₂).symm y ∈
      ((scalarExtBar.{u} ⋙ aResBar.{u}).map f).toFun ((aResBarExtPermOf σ W₁).symm x) :=
  let ⟨h1, h2⟩ := (mem_aResBar_scalarExtBar_map f).mp hm
  (mem_aResBar_scalarExtBar_map f).mpr ⟨congrArg σ.symm h1, h2⟩

/-- Evaluation isomorphism `Aut (scalarExtBar ⋙ aResBar) ≃* Equiv.Perm (Additive zHat)`. -/
noncomputable def aResBarExtAutEquivPerm :
    Aut (scalarExtBar.{u} ⋙ aResBar.{u}) ≃* Equiv.Perm (Additive TauCeti.zHat.{u}) :=
  let P : VectF1.{u} := VectF1.of PUnit.{u + 1}
  let toPerm (η : Aut (scalarExtBar.{u} ⋙ aResBar.{u})) : Equiv.Perm (Additive TauCeti.zHat.{u}) :=
    ⟨fun a ↦ (natAutPerm P η (a, PUnit.unit)).1, fun a ↦ ((natAutPerm P η).symm (a, PUnit.unit)).1,
      fun a ↦ congrArg Prod.fst ((natAutPerm P η).symm_apply_apply (a, PUnit.unit)),
      fun a ↦ congrArg Prod.fst ((natAutPerm P η).apply_symm_apply (a, PUnit.unit))⟩
  { toFun := toPerm
    invFun := fun σ ↦
      natAutOfPerm (aResBarExtPermOf σ) (aResBarExtPermOf_fwd σ) (aResBarExtPermOf_bwd σ)
    left_inv := fun η ↦ natAut_ext fun W ↦ Equiv.ext
      fun (p : Additive TauCeti.zHat.{u} × W.carrier) ↦ by
        rcases p with ⟨a, x⟩; let f : P ⟶ W := VectF1.ofFun (fun _ ↦ x)
        have hfx (u : PUnit.{u + 1}) : x ∈ f.toFun u :=
          (VectF1.ofFun_toFun (fun _ ↦ x)).symm ▸ Part.mem_some x
        have hxy : ((a, x) : ((scalarExtBar.{u} ⋙ aResBar.{u}).obj W).carrier) ∈
            ((scalarExtBar.{u} ⋙ aResBar.{u}).map f).toFun (a, PUnit.unit) :=
          (mem_aResBar_scalarExtBar_map f).mpr ⟨rfl, hfx _⟩
        have hRHS : ((toPerm η a, x) : ((scalarExtBar.{u} ⋙ aResBar.{u}).obj W).carrier) ∈
            ((scalarExtBar.{u} ⋙ aResBar.{u}).map f).toFun (natAutPerm P η (a, PUnit.unit)) :=
          (mem_aResBar_scalarExtBar_map f).mpr ⟨rfl, hfx _⟩
        have h2 := congrFun (congrArg DFunLike.coe (natAutPerm_ofPerm
          (aResBarExtPermOf (toPerm η)) (aResBarExtPermOf_fwd (toPerm η))
          (aResBarExtPermOf_bwd (toPerm η)) W)) (a, x)
        exact h2.trans (Part.mem_unique (natAutPerm_naturality_mem η f hxy) hRHS).symm
    right_inv := fun σ ↦ Equiv.ext fun a ↦ by
      change (natAutPerm P (natAutOfPerm (aResBarExtPermOf σ)
        (aResBarExtPermOf_fwd σ) (aResBarExtPermOf_bwd σ)) (a, PUnit.unit)).1 = σ a
      rw [natAutPerm_ofPerm]; rfl
    map_mul' := fun η₁ η₂ ↦ Equiv.ext fun a ↦ by
      change (natAutPerm (F := scalarExtBar.{u} ⋙ aResBar.{u}) P (η₁ * η₂) (a, PUnit.unit)).1 = _
      rw [map_mul, Equiv.Perm.mul_apply]; rfl }

/-- Component formula for `aResBarExtAutEquivPerm` on arbitrary natural automorphisms. -/
theorem aResBarExtAutEquivPerm_app_hom
    (η : Aut (scalarExtBar.{u} ⋙ aResBar.{u})) (V : VectF1.{u}) :
    (η.asIso.app V).hom =
      VectF1.ofFun (Equiv.prodCongr (aResBarExtAutEquivPerm.{u} η) (Equiv.refl V.carrier)) := by
  conv_lhs => rw [← aResBarExtAutEquivPerm.{u}.symm_apply_apply η]
  exact vectF1_autMulEquiv_symm_hom (V := (scalarExtBar.{u} ⋙ aResBar.{u}).obj V)
    (aResBarExtPermOf (aResBarExtAutEquivPerm.{u} η) V)

/-- Canonical Frobenius natural automorphism of `scalarExtBar ⋙ aResBar`. -/
noncomputable def aResBarExtFrobIso : Aut (scalarExtBar.{u} ⋙ aResBar.{u}) :=
  aResBarExtAutEquivPerm.{u}.symm (Equiv.addRight 1)

private theorem prodConstPerm_zHat_addRight_one (V : VectF1.{u}) :
    Equiv.prodCongr (Equiv.addRight (1 : Additive TauCeti.zHat.{u})) (Equiv.refl V.carrier) =
      aResBarFrob (scalarExtBar.{u}.obj V) :=
  Equiv.ext fun p ↦ (aResBarFrob_apply (scalarExtBar.{u}.obj V) p).symm

/-- Forward component of `aResBarExtFrobIso` is `VectF1.ofFun (aResBarFrob _)`. -/
theorem aResBarExtFrobIso_app_hom (V : VectF1.{u}) :
    (aResBarExtFrobIso.{u}.asIso.app V).hom =
      VectF1.ofFun (aResBarFrob (scalarExtBar.{u}.obj V)) := by
  rw [aResBarExtFrobIso, aResBarExtAutEquivPerm_app_hom,
    aResBarExtAutEquivPerm.{u}.apply_symm_apply]
  congr 1; exact congrArg DFunLike.coe (prodConstPerm_zHat_addRight_one V)

/-- Inverse component of `aResBarExtFrobIso` is `VectF1.ofFun (aResBarFrob _).symm`. -/
theorem aResBarExtFrobIso_app_inv (V : VectF1.{u}) :
    (aResBarExtFrobIso.{u}.asIso.app V).inv =
      VectF1.ofFun (aResBarFrob (scalarExtBar.{u}.obj V)).symm :=
  (vectF1_autMulEquiv_symm_inv (V := (scalarExtBar.{u} ⋙ aResBar.{u}).obj V)
    (aResBarExtPermOf (Equiv.addRight 1) V)).trans
    (congrArg (fun e : Equiv.Perm _ ↦ VectF1.ofFun ⇑e.symm)
      (prodConstPerm_zHat_addRight_one V))

/-- Subgroup of Frobenius-commuting natural automorphisms of `scalarExtBar ⋙ aResBar` whose
one-point component is a homeomorphism of $\hat{\mathbb{Z}}$. -/
noncomputable def ContAutFrobAResBarExt :
    Subgroup (Aut (scalarExtBar.{u} ⋙ aResBar.{u})) :=
  ContAutFrobZHat.{u}.comap aResBarExtAutEquivPerm.{u}.toMonoidHom

/-- Membership in `ContAutFrobAResBarExt` in terms of Frobenius commutation and continuity. -/
theorem mem_ContAutFrobAResBarExt {η : Aut (scalarExtBar.{u} ⋙ aResBar.{u})} :
    η ∈ ContAutFrobAResBarExt.{u} ↔ Commute η aResBarExtFrobIso.{u} ∧
      Continuous (aResBarExtAutEquivPerm.{u} η) ∧
      Continuous (aResBarExtAutEquivPerm.{u} η).symm := by
  have hcomm : Commute η aResBarExtFrobIso.{u} ↔
      ∀ x, aResBarExtAutEquivPerm.{u} η (x + 1) = aResBarExtAutEquivPerm.{u} η x + 1 :=
    (commute_iff_map aResBarExtAutEquivPerm.{u}
      (aResBarExtAutEquivPerm.{u}.apply_symm_apply _)).trans
      (mem_AutFrobPerm.symm.trans mem_AutFrobPerm_iff_forall)
  exact ⟨fun h ↦ let ⟨c1, c2, hf⟩ := mem_ContAutFrobZHat.mp h; ⟨hcomm.mpr hf, c1, c2⟩,
    fun ⟨hf, c1, c2⟩ ↦ mem_ContAutFrobZHat.mpr ⟨c1, c2, hcomm.mp hf⟩⟩

/-- `aResBarExtFrobIso` lies in `ContAutFrobAResBarExt`. -/
theorem aResBarExtFrobIso_mem_ContAutFrobAResBarExt :
    aResBarExtFrobIso.{u} ∈ ContAutFrobAResBarExt.{u} := by
  have h1 : aResBarExtAutEquivPerm.{u} aResBarExtFrobIso.{u} = Equiv.addRight 1 :=
    aResBarExtAutEquivPerm.{u}.apply_symm_apply _
  exact mem_ContAutFrobAResBarExt.mpr ⟨Commute.refl _,
    h1 ▸ continuous_id.add continuous_const, h1 ▸ continuous_id.add continuous_const⟩

/-- Continuous Frobenius-commuting natural automorphisms of `scalarExtBar ⋙ aResBar` ≃*
$\hat{\mathbb{Z}}$. -/
noncomputable def autFrob_aResBarExt_mulEquiv : ContAutFrobAResBarExt.{u} ≃* TauCeti.zHat.{u} :=
  (subgroupEquivOfMulEquiv aResBarExtAutEquivPerm.{u} fun _ ↦ Iff.rfl).trans
    autFrobContinuous_zHat_mulEquiv.{u}

/-- `autFrob_aResBarExt_mulEquiv` maps `aResBarExtFrobIso` to `TauCeti.zHat.gen`. -/
theorem autFrob_aResBarExt_mulEquiv_frob :
    autFrob_aResBarExt_mulEquiv.{u} ⟨_, aResBarExtFrobIso_mem_ContAutFrobAResBarExt.{u}⟩ =
      TauCeti.zHat.gen :=
  (congrArg autFrobContinuous_zHat_mulEquiv.{u}
    (Subtype.ext (aResBarExtAutEquivPerm.{u}.apply_symm_apply _))).trans
    autFrobContinuous_zHat_mulEquiv_addRight_one

/-- Without continuity, `AutFrob aResBarExtFrobIso` is not isomorphic to $\hat{\mathbb{Z}}$. -/
theorem not_nonempty_mulEquiv_autFrob_aResBarExt :
    ¬ Nonempty (AutFrob aResBarExtFrobIso.{0} ≃* TauCeti.zHat.{0}) := fun ⟨e⟩ ↦
  not_nonempty_mulEquiv_autFrobPerm_zHat ⟨(autFrobEquivOfMulEquiv
    aResBarExtAutEquivPerm.{0} (aResBarExtAutEquivPerm.{0}.apply_symm_apply _)).symm.trans e⟩

private theorem mem_aResBar_map_toFun {V W : VectF1Bar.{u}} (f : V ⟶ W)
    (p : Additive TauCeti.zHat.{u} × V.carrier) (q : Additive TauCeti.zHat.{u} × W.carrier) :
    q ∈ (aResBar.{u}.map f).toFun p ↔
      ∃ y ∈ evalPeriodicAtZHat (fun i ↦ f.component i p.2) (f.periodic' p.2) p.1, (p.1, y) = q :=
  Part.mem_map_iff _

private def modTwoStepEndo : VectF1Bar.stdSpace 2 ⟶ VectF1Bar.stdSpace 2 :=
  ⟨fun k ↦ if (k : ZMod 2) = 0 then PFun.lift (fun _ : Fin 2 ↦ (0 : Fin 2))
    else PFun.lift (fun _ : Fin 2 ↦ (1 : Fin 2)), fun _ ↦ ⟨2, by decide, fun k ↦ by
      have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
      dsimp only; rw [Nat.cast_add, h2, add_zero]⟩⟩

/-- Frobenius on `aResBar` fails naturality with respect to arbitrary `VectF1Bar` morphisms. -/
theorem aResBarFrob_not_natural_on_vectF1Bar :
    ∃ (V : VectF1Bar.{0}) (f : V ⟶ V),
      aResBar.{0}.map f ≫
          VectF1.ofFun (V := aResBar.{0}.obj V) (W := aResBar.{0}.obj V) (aResBarFrob V) ≠
        VectF1.ofFun (V := aResBar.{0}.obj V) (W := aResBar.{0}.obj V) (aResBarFrob V) ≫
          aResBar.{0}.map f := by
  let V : VectF1Bar.{0} := VectF1Bar.stdSpace 2
  let p0 : Additive TauCeti.zHat.{0} × Fin 2 := (0, 0)
  have hev (a : Additive TauCeti.zHat.{0}) (k : ℕ) (ha : a = k) :
      evalPeriodicAtZHat (fun i ↦ modTwoStepEndo.component i 0)
        (modTwoStepEndo.periodic' 0) a = modTwoStepEndo.component k 0 := by
    subst ha; exact evalPeriodicAtZHat_natCast _ _ k
  have hfx : (p0 : (aResBar.{0}.obj V).carrier) ∈ (aResBar.{0}.map modTwoStepEndo).toFun p0 :=
    (mem_aResBar_map_toFun modTwoStepEndo p0 p0).mpr
      ⟨0, by rw [hev 0 0 (Nat.cast_zero.symm)]; simp [modTwoStepEndo], rfl⟩
  refine ⟨V, modTwoStepEndo, ofFun_not_natural_of_mem aResBar.{0} modTwoStepEndo
    (aResBarFrob V) hfx fun hmem ↦ ?_⟩
  rcases (mem_aResBar_map_toFun modTwoStepEndo (aResBarFrob V p0) (aResBarFrob V p0)).mp hmem with
    ⟨y, hy, heq⟩
  rw [aResBarFrob_apply, zero_add] at hy heq; rw [hev 1 1 (Nat.cast_one.symm)] at hy
  have hne : ((1 : ℕ) : ZMod 2) ≠ 0 := by decide
  change y ∈ (if ((1 : ℕ) : ZMod 2) = 0 then PFun.lift (fun _ : Fin 2 ↦ (0 : Fin 2))
    else PFun.lift (fun _ : Fin 2 ↦ (1 : Fin 2))) 0 at hy
  rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne)] at hy
  exact absurd ((Part.mem_some_iff.mp hy).symm.trans (congrArg Prod.snd heq)) (by decide)

/-- Every natural automorphism of `aResBar` on all of `VectF1Bar` is trivial. -/
theorem subsingleton_aut_aResBar : Subsingleton (Aut aResBar.{u}) := by
  refine ⟨fun η₁ η₂ ↦ ?_⟩
  suffices hid : ∀ η : Aut aResBar.{u}, η = 1 by rw [hid η₁, hid η₂]
  intro η; let P : VectF1Bar.{u} := VectF1Bar.of (ULift.{u} (Fin 1))
  have hP (a : Additive TauCeti.zHat.{u}) : natAutPerm P η (a, ULift.up 0) = (a, ULift.up 0) :=
    Prod.ext (TauCeti.zHat.ext_of_toZMod fun n ↦ by
      let r : ZMod n := TauCeti.zHat.toZMod n a
      let f : P ⟶ P := ⟨fun k ↦ if (k : ZMod n) = r then PFun.lift (fun _ ↦ ULift.up 0)
        else fun _ ↦ Part.none, fun _ ↦ ⟨n, n.pos, fun k ↦ by
          dsimp only; rw [Nat.cast_add, ZMod.natCast_self, add_zero]⟩⟩
      have hper : Function.Periodic (fun k ↦ f.component k (ULift.up 0)) n := fun k ↦ by
        dsimp only [f]; rw [Nat.cast_add, ZMod.natCast_self, add_zero]
      have hxy : ((a, ULift.up 0) : Additive TauCeti.zHat.{u} × ULift.{u} (Fin 1)) ∈
          (aResBar.{u}.map f).toFun (a, ULift.up 0) :=
        (mem_aResBar_map_toFun f (a, ULift.up 0) (a, ULift.up 0)).mpr
          ⟨ULift.up 0, by rw [evalPeriodicAtZHat_eq _ _ a (T := n) hper]; simp [f, r], rfl⟩
      rcases (mem_aResBar_map_toFun f _ _).mp (natAutPerm_naturality_mem η f hxy) with ⟨y, hy, _⟩
      have hsub : (natAutPerm P η (a, ULift.up 0)).2 = ULift.up 0 := Subsingleton.elim _ _
      rw [hsub, evalPeriodicAtZHat_eq _ _ _ (T := n) hper] at hy
      by_cases h1 : TauCeti.zHat.toZMod n (natAutPerm P η (a, ULift.up 0)).1 = r
      · exact h1
      · simp only [f, ZMod.natCast_zmod_val, h1, ↓reduceIte] at hy
        exact absurd hy (Part.notMem_none _)) (Subsingleton.elim _ _)
  refine natAut_ext fun W ↦ Equiv.ext fun (p : Additive TauCeti.zHat.{u} × W.carrier) ↦ ?_
  rcases p with ⟨a, x⟩
  let g : P ⟶ W := ⟨fun _ ↦ PFun.lift (fun _ ↦ x), fun _ ↦ ⟨1, Nat.one_pos, fun _ ↦ rfl⟩⟩
  have hxy : ((a, x) : Additive TauCeti.zHat.{u} × W.carrier) ∈
      (aResBar.{u}.map g).toFun (a, ULift.up 0) :=
    (mem_aResBar_map_toFun g (a, ULift.up 0) (a, x)).mpr
      ⟨x, by rw [evalPeriodicAtZHat_eq _ _ a (T := 1) (fun _ ↦ rfl)]; simp [g], rfl⟩
  have hmem := natAutPerm_naturality_mem η g hxy
  change natAutPerm W η (a, x) ∈ (aResBar.{u}.map g).toFun (natAutPerm P η (a, ULift.up 0))
    at hmem
  rw [hP a] at hmem
  exact (Part.mem_unique hmem hxy).trans
    (congrFun (congrArg DFunLike.coe (map_one (natAutPerm (F := aResBar.{u}) W)).symm) (a, x))

/-- Frobenius on `mResBar` fails naturality with respect to arbitrary `VectF1Bar` morphisms. -/
theorem mResBarFrob_not_natural_on_vectF1Bar :
    ∃ (V : VectF1Bar.{0}) (f : V ⟶ V),
      mResBar.{0}.map f ≫
          VectF1.ofFun (V := mResBar.{0}.obj V) (W := mResBar.{0}.obj V) (mResBarFrob V) ≠
        VectF1.ofFun (V := mResBar.{0}.obj V) (W := mResBar.{0}.obj V) (mResBarFrob V) ≫
          mResBar.{0}.map f := by
  let V : VectF1Bar.{0} := VectF1Bar.stdSpace 2
  let x : PeriodicSeq (Fin 2) := ⟨fun _ ↦ 0, ⟨1, Nat.one_pos, fun _ ↦ rfl⟩⟩
  let y : PeriodicSeq (Fin 2) := ⟨fun k ↦ if (k : ZMod 2) = 0 then 0 else 1, ⟨2, by decide,
    fun k ↦ by have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
               dsimp only; rw [Nat.cast_add, h2, add_zero]⟩⟩
  have hfx : y ∈ (mResBar.{0}.map modTwoStepEndo).toFun x :=
    (mem_mResBar_map_toFun modTwoStepEndo x y).mpr fun k ↦ by
      by_cases hk : (k : ZMod 2) = 0 <;> simp [modTwoStepEndo, y, hk]
  refine ⟨V, modTwoStepEndo, ofFun_not_natural_of_mem mResBar.{0} modTwoStepEndo
    (mResBarFrob V) hfx fun hmem ↦ ?_⟩
  have h0 := (mem_mResBar_map_toFun modTwoStepEndo (mResBarFrob V x) (mResBarFrob V y)).mp hmem 0
  change (mResBarFrob V y).toFun 0 ∈ Part.some (0 : Fin 2) at h0
  rw [Part.mem_some_iff, mResBarFrob_apply_toFun] at h0; simp [y] at h0

/-- Every natural automorphism of `mResBar` on all of `VectF1Bar` is trivial. -/
theorem subsingleton_aut_mResBar : Subsingleton (Aut mResBar.{u}) := by
  refine ⟨fun η₁ η₂ ↦ ?_⟩
  suffices hid : ∀ η : Aut mResBar.{u}, η = 1 by rw [hid η₁, hid η₂]
  intro η; refine natAut_ext fun W ↦ Equiv.ext fun (y : PeriodicSeq W.carrier) ↦ ?_
  let P : VectF1Bar.{u} := VectF1Bar.of (ULift.{u} (Fin 1))
  let f : P ⟶ W := ⟨fun i ↦ PFun.lift (fun _ ↦ y.toFun i),
    fun _ ↦ let ⟨T, hT, hper⟩ := y.periodic'; ⟨T, hT, fun i ↦ by dsimp only; rw [hper i]⟩⟩
  let pt : PeriodicSeq (ULift.{u} (Fin 1)) := ⟨fun _ ↦ ULift.up 0, ⟨1, Nat.one_pos, fun _ ↦ rfl⟩⟩
  have hxy : y ∈ (mResBar.{u}.map f).toFun pt :=
    (mem_mResBar_map_toFun f pt y).mpr fun _ ↦ Part.mem_some _
  have hmem := natAutPerm_naturality_mem η f hxy
  rw [show natAutPerm P η pt = pt from PeriodicSeq.ext (funext fun _ ↦ Subsingleton.elim _ _)]
    at hmem
  exact (Part.mem_unique hmem hxy).trans
    (congrFun (congrArg DFunLike.coe (map_one (natAutPerm (F := mResBar.{u}) W)).symm) y)

end Papers.arxiv_2204_00658
