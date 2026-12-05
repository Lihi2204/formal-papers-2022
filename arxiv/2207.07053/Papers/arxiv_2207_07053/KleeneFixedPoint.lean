module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Azevedo de Amorim, "On Pitts'
   Relational Properties of Domains", arXiv:2207.07053, https://arxiv.org/abs/2207.07053.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Papers.arxiv_2207_07053.InverseLimit

/-!
# Kleene Fixed Point, Slice Preorders, and Canonical Embeddings

This module formalizes Section 4 (`sec:kleene`, `main.tex:759-869`) and the canonical-embedding
CPO construction (`main.tex:1124-1186`) of Arthur Azevedo de Amorim, *"On Pitts' Relational
Properties of Domains"* (`arXiv:2207.07053`):

- Theorem `thm:kleene` (`main.tex:764-769`): `kleene_fixedPoint`, recalling Mathlib's
  `OmegaCompletePartialOrder.fixedPoints` to establish that every continuous endomap of a pointed
  `ω`-CPO has a least fixed point given by `ωSup_n f^[n] ⊥`.
- Slice category `CEmbOver D` (`\mathcal{C}^e / D`) and pullback category `RelEmbOver ℛ D`
  (`\mathcal{R}(\mathcal{C}^e / D)`), proved thin (`Subsingleton` hom-sets, `main.tex:779-806`).
- The idempotent partial order (`main.tex:1124-1133`) and canonical embeddings `CanonicalEmb D`
  (`\mathcal{E}_D`, `main.tex:1135-1141`), proved to form a pointed `ω`-CPO with continuous
  inclusion into `D ⟶ D` (`lem:embeddings-are-a-cpo`, `main.tex:1143-1183`).
- Relational canonical embeddings `CanonicalRelEmb ℛ D`, forming a pointed `ω`-CPO over
  `CanonicalEmb D`, together with continuous operators `canonicalEmbOp` and `canonicalRelEmbOp`
  yielding Proof 4 of Theorem `thm:minimal-invariant-relations` via Kleene's fixed-point theorem
  (`main.tex:824-852`).
-/

public section

universe u v w

open CategoryTheory CategoryTheory.Limits OmegaCompletePartialOrder

namespace Papers.arxiv_2207_07053

/-! ### Theorem `thm:kleene` (Kleene Fixed Point Theorem, `main.tex:764-769`) -/

/-- Theorem `thm:kleene` (`main.tex:764-769`): every `ω`-Scott continuous endomap `f : X →𝒄 X`
on a pointed `ω`-CPO `X` has a least fixed point, given by the supremum of the chain
`⊥ ≤ f ⊥ ≤ f^[2] ⊥ ≤ ⋯`. -/
theorem kleene_fixedPoint {X : Type u} [OmegaCompletePartialOrder X] [OrderBot X] (f : X →𝒄 X) :
    let x := ωSup (fixedPoints.iterateChain f.toOrderHom ⊥ bot_le)
    f x = x ∧ ∀ y : X, f y = y → x ≤ y := by
  refine ⟨?_, fun y hy ↦ ?_⟩
  · exact fixedPoints.ωSup_iterate_mem_fixedPoint f ⊥ bot_le
  · exact fixedPoints.ωSup_iterate_le_fixedPoint f ⊥ bot_le hy bot_le

/-! ### Thin Slice Categories `\mathcal{C}^e / D` and `\mathcal{R}(\mathcal{C}^e / D)` -/

section CEmbOverSlice

variable {C : Type u} [Category.{v} C] [CpoCategory C]

/-- The slice category `\mathcal{C}^e / D` of embeddings into `D` (`main.tex:779-789`). -/
abbrev CEmbOver (D : C) :=
  Over (CEmb.mk D)

/-- Since embeddings are monomorphisms, `\mathcal{C}^e / D` has at most one morphism between any
two objects (`main.tex:788-789`). -/
instance instSubsingletonHomCEmbOver {D : C} (X Y : CEmbOver D) : Subsingleton (X ⟶ Y) where
  allEq f g := by
    apply Over.OverMorphism.ext
    apply EPPair.ext_e
    have hm : Mono Y.hom.e := EPPair.mono_e Y.hom
    have hf : f.left.e ≫ Y.hom.e = X.hom.e := congrArg EPPair.e f.w
    have hg : g.left.e ≫ Y.hom.e = X.hom.e := congrArg EPPair.e g.w
    exact (cancel_mono Y.hom.e).1 (hf.trans hg.symm)

end CEmbOverSlice

section RelEmbOverSlice

variable {C : Type u} [Category.{v} C] [PointedCpoCategory C]
variable (ℛ : RelationalStructure.{u, v, w} C) [IsAdmissible ℛ]

/-- Objects of the pullback category `\mathcal{R}(\mathcal{C}^e / D)` (`main.tex:790-805`):
triples `(|X|, e_X : |X| ⟶ D, R_X ∈ ℛ_{|X|})` where `e_X` is an embedding. -/
structure RelEmbOver (D : C) where
  /-- The underlying object `|X|` in `C`. -/
  obj : C
  /-- The embedding `e_X : |X| ⟶ D`. -/
  emb : EPPair obj D
  /-- The relation `R_X ∈ ℛ_{|X|}`. -/
  rel : ℛ.obj (Opposite.op obj)

/-- Morphisms in `\mathcal{R}(\mathcal{C}^e / D)` (`main.tex:802-804`): embeddings
`f : X.obj ⟶ Y.obj` commuting with embeddings into `D` and lifting to e-p pairs in `RelCat ℛ`. -/
@[ext]
structure RelEmbOverHom {D : C} (X Y : RelEmbOver ℛ D) where
  /-- The underlying embedding-projection pair `X.obj ⟶ Y.obj`. -/
  ep : EPPair X.obj Y.obj
  /-- Commutativity of the slice triangle `ep.e ≫ Y.emb.e = X.emb.e`. -/
  w : ep.e ≫ Y.emb.e = X.emb.e
  /-- The embedding preserves relations: `ep.e : X.rel → Y.rel`. -/
  e_isRel : IsRelHom ℛ ep.e X.rel Y.rel
  /-- The projection preserves relations: `ep.p : Y.rel → X.rel`. -/
  p_isRel : IsRelHom ℛ ep.p Y.rel X.rel

instance instCategoryRelEmbOver (D : C) : Category.{v} (RelEmbOver ℛ D) where
  Hom X Y := RelEmbOverHom ℛ X Y
  id X :=
    { ep := EPPair.id X.obj
      w := Category.id_comp _
      e_isRel := (isRelHom_id_iff ℛ).2 le_rfl
      p_isRel := (isRelHom_id_iff ℛ).2 le_rfl }
  comp f g :=
    { ep := f.ep.comp g.ep
      w := by rw [EPPair.comp_e, Category.assoc, g.w, f.w]
      e_isRel := isRelHom_comp ℛ f.e_isRel g.e_isRel
      p_isRel := isRelHom_comp ℛ g.p_isRel f.p_isRel }
  id_comp _ := RelEmbOverHom.ext (EPPair.ext_e (Category.id_comp _))
  comp_id _ := RelEmbOverHom.ext (EPPair.ext_e (Category.comp_id _))
  assoc _ _ _ := RelEmbOverHom.ext (EPPair.ext_e (Category.assoc _ _ _))

/-- `\mathcal{R}(\mathcal{C}^e / D)` has at most one morphism between any two objects
(`main.tex:804-805`). -/
instance instSubsingletonHomRelEmbOver {D : C} (X Y : RelEmbOver ℛ D) : Subsingleton (X ⟶ Y) where
  allEq f g := by
    apply RelEmbOverHom.ext
    apply EPPair.ext_e
    have hm : Mono Y.emb.e := EPPair.mono_e Y.emb
    exact (cancel_mono Y.emb.e).1 (f.w.trans g.w.symm)

/-- Projection functor `\mathcal{R}(\mathcal{C}^e / D) ⥤ \mathcal{C}^e / D` (`main.tex:794`). -/
@[expose]
def relEmbOverProj (D : C) : RelEmbOver ℛ D ⥤ CEmbOver D where
  obj X := Over.mk (X := CEmb.mk D) (Y := CEmb.mk X.obj) X.emb
  map f := Over.homMk f.ep (EPPair.ext_e f.w)

/-- Forgetful functor `\mathcal{R}(\mathcal{C}^e / D) ⥤ \mathcal{R}^e` (`main.tex:794`). -/
@[expose]
def relEmbOverToRelEmb (D : C) : RelEmbOver ℛ D ⥤ CEmb (RelCat ℛ) where
  obj X := ⟨⟨X.obj, X.rel⟩⟩
  map f :=
    { e := ⟨f.ep.e, f.e_isRel⟩
      p := ⟨f.ep.p, f.p_isRel⟩
      e_comp_p := RelHom.ext f.ep.e_comp_p
      p_comp_e := f.ep.p_comp_e }

/-- The pullback square (`main.tex:793-798`) commutes strictly:
`relEmbOverToRelEmb ⋙ relEmbForget = relEmbOverProj ⋙ Over.forget`. -/
theorem relEmbOver_pullback_comm (D : C) :
    relEmbOverToRelEmb ℛ D ⋙ relEmbForget ℛ =
      relEmbOverProj ℛ D ⋙ Over.forget (CEmb.mk D) :=
  rfl

end RelEmbOverSlice

/-! ### Idempotent Order and Canonical Embeddings `\mathcal{E}_D` (`main.tex:1124-1186`) -/

section CanonicalEmbeddings

variable {C : Type u} [Category.{v} C] [CpoCategory C]

omit [CpoCategory C] in
/-- Equivalence of the two characterizations of the partial order on idempotents
(`def:idempotent-order`, `main.tex:1124-1133`): for idempotents `p, q : D ⟶ D`,
`(p = q ≫ p ∧ p = p ≫ q) ↔ p = q ≫ p ≫ q`. -/
theorem idempotent_order_equiv {D : C} {p q : D ⟶ D} (hq : q ≫ q = q) :
    (p = q ≫ p ∧ p = p ≫ q) ↔ p = q ≫ p ≫ q := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [← h2, ← h1]
  · intro h
    constructor
    · calc
        p = q ≫ p ≫ q := h
        _ = (q ≫ q) ≫ p ≫ q := by rw [hq]
        _ = q ≫ (q ≫ p ≫ q) := by simp only [Category.assoc]
        _ = q ≫ p := by rw [← h]
    · calc
        p = q ≫ p ≫ q := h
        _ = q ≫ p ≫ (q ≫ q) := by rw [hq]
        _ = (q ≫ p ≫ q) ≫ q := by simp only [Category.assoc]
        _ = p ≫ q := by rw [← h]

/-- Canonical embeddings `\mathcal{E}_D = { p : D ⟶ D | p ≫ p = p ∧ p ≤ 𝟙 D }`
(`def:canonical-embeddings`, `main.tex:1135-1141`). -/
@[ext]
structure CanonicalEmb (D : C) where
  /-- The underlying idempotent endomorphism `p : D ⟶ D`. -/
  val : D ⟶ D
  /-- Idempotence `p ≫ p = p`. -/
  idem : val ≫ val = val
  /-- Deflation `p ≤ 𝟙 D`. -/
  le_id : val ≤ 𝟙 D

namespace CanonicalEmb

/-- The idempotent partial order on `\mathcal{E}_D` (`def:idempotent-order`, `main.tex:1124-1141`):
`p ≤ q` iff `p = q ≫ p ≫ q`. -/
instance instPartialOrder (D : C) : PartialOrder (CanonicalEmb D) where
  le p q := p.val = q.val ≫ p.val ≫ q.val
  le_refl p := by rw [p.idem, p.idem]
  le_trans p q r hpq hqr := by
    have hpq' := (idempotent_order_equiv q.idem).2 hpq
    have hqr' := (idempotent_order_equiv r.idem).2 hqr
    calc
      p.val = q.val ≫ p.val ≫ q.val := hpq
      _ = (r.val ≫ q.val) ≫ p.val ≫ (q.val ≫ r.val) := by rw [← hqr'.1, ← hqr'.2]
      _ = r.val ≫ (q.val ≫ p.val ≫ q.val) ≫ r.val := by simp only [Category.assoc]
      _ = r.val ≫ p.val ≫ r.val := by rw [← hpq]
  le_antisymm p q hpq hqp := by
    have hpq' := (idempotent_order_equiv q.idem).2 hpq
    have hqp' := (idempotent_order_equiv p.idem).2 hqp
    apply CanonicalEmb.ext
    rw [hpq'.2, ← hqp'.1]

/-- Characterization of `p ≤ q` in `CanonicalEmb D` via `p = q ≫ p ≫ q`. -/
theorem le_iff {D : C} {p q : CanonicalEmb D} :
    p ≤ q ↔ p.val = q.val ≫ p.val ≫ q.val :=
  Iff.rfl

/-- Characterization of `p ≤ q` in `CanonicalEmb D` via `p = q ≫ p ∧ p = p ≫ q`. -/
theorem le_iff_comm {D : C} {p q : CanonicalEmb D} :
    p ≤ q ↔ p.val = q.val ≫ p.val ∧ p.val = p.val ≫ q.val :=
  (idempotent_order_equiv q.idem).symm

/-- Inclusion `\mathcal{E}_D ↪ (D ⟶ D)` is monotone (`main.tex:1151-1152`). -/
theorem val_mono {D : C} : Monotone (CanonicalEmb.val : CanonicalEmb D → (D ⟶ D)) := by
  intro p q hpq
  have h := (le_iff_comm.1 hpq).2
  calc
    p.val = p.val ≫ q.val := h
    _ ≤ 𝟙 D ≫ q.val := comp_le_comp p.le_id le_rfl
    _ = q.val := Category.id_comp _

/-- The inclusion `\mathcal{E}_D ↪ (D ⟶ D)` as an order homomorphism. -/
@[expose]
def valOrderHom (D : C) : CanonicalEmb D →o (D ⟶ D) where
  toFun := CanonicalEmb.val
  monotone' := val_mono

/-- Lemma `lem:embeddings-are-a-cpo` (part 1, `main.tex:1143-1176`): `\mathcal{E}_D` is an
`ω`-CPO whose chain suprema are computed in `D ⟶ D`. -/
instance instOmegaCompletePartialOrder (D : C) : OmegaCompletePartialOrder (CanonicalEmb D) where
  ωSup c :=
    { val := ωSup (c.map (valOrderHom D))
      idem := by
        rw [ωSup_comp_ωSup]
        congr 1
        ext n
        exact (c n).idem
      le_id := ωSup_le _ _ fun n ↦ (c n).le_id }
  le_ωSup c n := by
    change (c n).val = ωSup (c.map (valOrderHom D)) ≫ (c n).val ≫ ωSup (c.map (valOrderHom D))
    rw [comp_ωSup, ωSup_comp_ωSup]
    symm
    apply ωSup_eq_of_eventually_const _ (c n).val (N := n)
    intro j hnj
    exact (c.monotone hnj).symm
  ωSup_le c q hq := by
    change ωSup (c.map (valOrderHom D)) =
      q.val ≫ ωSup (c.map (valOrderHom D)) ≫ q.val
    rw [ωSup_comp, comp_ωSup]
    congr 1
    ext n
    exact hq n

/-- Evaluation of `(ωSup c).val` in `CanonicalEmb D`. -/
@[simp]
theorem val_ωSup {D : C} (c : Chain (CanonicalEmb D)) :
    (ωSup c).val = ωSup (c.map (valOrderHom D)) :=
  rfl

/-- Lemma `lem:embeddings-are-a-cpo` (part 2, `main.tex:1145-1146`, `1173-1175`):
the inclusion `\mathcal{E}_D ↪ (D ⟶ D)` is `ω`-Scott continuous. -/
@[fun_prop]
theorem val_ωScottContinuous (D : C) :
    ωScottContinuous (CanonicalEmb.val : CanonicalEmb D → (D ⟶ D)) :=
  ωScottContinuous.of_monotone_map_ωSup ⟨val_mono, fun _ ↦ rfl⟩

/-- Lemma `lem:embeddings-are-a-cpo` (part 3, `main.tex:1146-1147`, `1177-1183`):
if `D` is pointed, then `\mathcal{E}_D` is a pointed `ω`-CPO with least element `⊥`. -/
instance instOrderBot (D : C) [PointedObj D] : OrderBot (CanonicalEmb D) where
  bot := ⟨⊥, comp_bot_eq ⊥, bot_le⟩
  bot_le q := by
    change (⊥ : D ⟶ D) = q.val ≫ (⊥ : D ⟶ D) ≫ q.val
    rw [bot_comp_eq_of_le_id q.le_id, comp_bot_eq]

/-- The underlying morphism of `⊥ : CanonicalEmb D` is `⊥ : D ⟶ D`. -/
@[simp]
theorem val_bot (D : C) [PointedObj D] : (⊥ : CanonicalEmb D).val = ⊥ :=
  rfl

/-- The top canonical embedding `𝟙 D ∈ \mathcal{E}_D`. -/
@[expose]
def top (D : C) : CanonicalEmb D where
  val := 𝟙 D
  idem := Category.id_comp _
  le_id := le_rfl

/-- Every canonical embedding lies below `CanonicalEmb.top D`. -/
theorem le_top {D : C} (p : CanonicalEmb D) : p ≤ top D := by
  change p.val = 𝟙 D ≫ p.val ≫ 𝟙 D
  rw [Category.id_comp, Category.comp_id]

end CanonicalEmb

end CanonicalEmbeddings

/-! ### Relational Canonical Embeddings and Kleene Fixed-Point Proof (`main.tex:817-852`) -/

section KleeneProof

variable {C : Type u} [Category.{v} C] [PointedCpoCategory C]
variable (ℛ : RelationalStructure.{u, v, w} C) [IsAdmissible ℛ]

/-- Skeletal canonical representatives for `\mathcal{R}(\mathcal{C}^e / D)` (`main.tex:807-822`):
pairs `(p, S)` with `p ∈ \mathcal{E}_D` and `S ∈ ℛ_D` fixed by `p*` (`p* S = S`). -/
@[ext]
structure CanonicalRelEmb (D : C) where
  /-- The canonical embedding `p ∈ \mathcal{E}_D`. -/
  emb : CanonicalEmb D
  /-- The relation `S ∈ ℛ_D` in the image of `p*`. -/
  rel : ℛ.obj (Opposite.op D)
  /-- Fixed-point invariant `p* S = S`. -/
  pullback_eq : pullbackHom ℛ emb.val rel = rel

namespace CanonicalRelEmb

/-- The partial order on `CanonicalRelEmb ℛ D` matching the preorder on
`\mathcal{R}(\mathcal{C}^e / D)`: `(p, S) ≤ (q, T)` iff `p ≤ q`, `T ≤ S`, and `p* T = S`. -/
instance instPartialOrder (D : C) : PartialOrder (CanonicalRelEmb ℛ D) where
  le x y := x.emb ≤ y.emb ∧ y.rel ≤ x.rel ∧ pullbackHom ℛ x.emb.val y.rel = x.rel
  le_refl x := ⟨le_rfl, le_rfl, x.pullback_eq⟩
  le_trans x y z hxy hyz := by
    refine ⟨le_trans hxy.1 hyz.1, le_trans hyz.2.1 hxy.2.1, ?_⟩
    have hcomm := (CanonicalEmb.le_iff_comm.1 hxy.1).2
    calc
      pullbackHom ℛ x.emb.val z.rel
          = pullbackHom ℛ (x.emb.val ≫ y.emb.val) z.rel := by rw [← hcomm]
      _ = pullbackHom ℛ x.emb.val (pullbackHom ℛ y.emb.val z.rel) := pullbackHom_comp ℛ _ _ _
      _ = pullbackHom ℛ x.emb.val y.rel := by rw [hyz.2.2]
      _ = x.rel := hxy.2.2
  le_antisymm x y hxy hyx :=
    CanonicalRelEmb.ext (le_antisymm hxy.1 hyx.1) (le_antisymm hyx.2.1 hxy.2.1)

/-- Projection `CanonicalRelEmb ℛ D →o CanonicalEmb D`. -/
@[expose]
def embOrderHom (D : C) : CanonicalRelEmb ℛ D →o CanonicalEmb D where
  toFun x := x.emb
  monotone' _ _ h := h.1

/-- `CanonicalRelEmb ℛ D` is an `ω`-CPO (`main.tex:817-820`), with supremum
`(ωSup_n p_n, ⨅ n, S_n)`. -/
instance instOmegaCompletePartialOrder (D : C) :
    OmegaCompletePartialOrder (CanonicalRelEmb ℛ D) where
  ωSup c :=
    { emb := ωSup (c.map (embOrderHom ℛ D))
      rel := ⨅ n : ℕ, (c n).rel
      pullback_eq := by
        let pInf : CanonicalEmb D := ωSup (c.map (embOrderHom ℛ D))
        have hpInf_le : ∀ k : ℕ, (c k).emb ≤ pInf := fun k ↦ le_ωSup (c.map (embOrderHom ℛ D)) k
        rw [pullbackHom_iInf]
        congr 1
        funext k
        have hcomm : (c k).emb.val = pInf.val ≫ (c k).emb.val :=
          (CanonicalEmb.le_iff_comm.1 (hpInf_le k)).1
        calc
          pullbackHom ℛ pInf.val (c k).rel
              = pullbackHom ℛ pInf.val (pullbackHom ℛ (c k).emb.val (c k).rel) := by
                rw [(c k).pullback_eq]
          _ = pullbackHom ℛ (pInf.val ≫ (c k).emb.val) (c k).rel :=
                (pullbackHom_comp ℛ _ _ _).symm
          _ = pullbackHom ℛ (c k).emb.val (c k).rel := by rw [← hcomm]
          _ = (c k).rel := (c k).pullback_eq }
  le_ωSup c k := by
    refine ⟨le_ωSup (c.map (embOrderHom ℛ D)) k, iInf_le (fun n ↦ (c n).rel) k, ?_⟩
    change pullbackHom ℛ (c k).emb.val (⨅ n, (c n).rel) = (c k).rel
    have htail : (⨅ n, (c n).rel) = ⨅ j : { j : ℕ // k ≤ j }, (c j.1).rel := by
      apply le_antisymm
      · exact le_iInf fun j ↦ iInf_le (fun t ↦ (c t).rel) j.1
      · refine le_iInf fun j ↦ ?_
        rcases le_total k j with hkj | hjk
        · exact iInf_le (fun t : { t : ℕ // k ≤ t } ↦ (c t.1).rel) ⟨j, hkj⟩
        · have hle : c j ≤ c k := c.monotone hjk
          exact le_trans
            (iInf_le (fun t : { t : ℕ // k ≤ t } ↦ (c t.1).rel) ⟨k, le_rfl⟩)
            hle.2.1
    rw [htail, pullbackHom_iInf]
    apply le_antisymm
    · exact le_trans (iInf_le _ ⟨k, le_rfl⟩) (le_of_eq (c k).pullback_eq)
    · refine le_iInf fun j ↦ ?_
      have hcj : c k ≤ c j.1 := c.monotone j.2
      rw [hcj.2.2]
  ωSup_le c y hy := by
    refine ⟨ωSup_le _ _ fun n ↦ (hy n).1, le_iInf fun n ↦ (hy n).2.1, ?_⟩
    change pullbackHom ℛ (ωSup (c.map (embOrderHom ℛ D))).val y.rel = ⨅ n, (c n).rel
    apply le_antisymm
    · have hle : y.rel ≤ ⨅ n, (c n).rel := le_iInf fun n ↦ (hy n).2.1
      have hfix : pullbackHom ℛ (ωSup (c.map (embOrderHom ℛ D))).val (⨅ n, (c n).rel) =
          ⨅ n, (c n).rel := by
        let pInf : CanonicalEmb D := ωSup (c.map (embOrderHom ℛ D))
        rw [pullbackHom_iInf]
        congr 1
        funext k
        have hcomm : (c k).emb.val = pInf.val ≫ (c k).emb.val :=
          (CanonicalEmb.le_iff_comm.1 (le_ωSup (c.map (embOrderHom ℛ D)) k)).1
        calc
          pullbackHom ℛ pInf.val (c k).rel
              = pullbackHom ℛ pInf.val (pullbackHom ℛ (c k).emb.val (c k).rel) := by
                rw [(c k).pullback_eq]
          _ = pullbackHom ℛ (pInf.val ≫ (c k).emb.val) (c k).rel :=
                (pullbackHom_comp ℛ _ _ _).symm
          _ = pullbackHom ℛ (c k).emb.val (c k).rel := by rw [← hcomm]
          _ = (c k).rel := (c k).pullback_eq
      calc
        pullbackHom ℛ (ωSup (c.map (embOrderHom ℛ D))).val y.rel
            ≤ pullbackHom ℛ (ωSup (c.map (embOrderHom ℛ D))).val (⨅ n, (c n).rel) :=
              pullbackHom_mono ℛ _ hle
        _ = ⨅ n, (c n).rel := hfix
    · have hrel : ∀ n : ℕ, IsRelHom ℛ (c n).emb.val (⨅ m, (c m).rel) y.rel := fun n ↦ by
        rw [isRelHom_iff, (hy n).2.2]
        exact iInf_le (fun m ↦ (c m).rel) n
      exact (isRelHom_iff ℛ).1
        (isRelHom_ωSup ℛ ((c.map (embOrderHom ℛ D)).map (CanonicalEmb.valOrderHom D)) hrel)

/-- `CanonicalRelEmb ℛ D` is pointed with least element `(⊥, ⊤)` (`main.tex:820-822`). -/
instance instOrderBot (D : C) : OrderBot (CanonicalRelEmb ℛ D) where
  bot := ⟨⊥, ⊤, pullbackHom_bot ℛ ⊤⟩
  bot_le y := ⟨bot_le, le_top, pullbackHom_bot ℛ y.rel⟩

/-- The projection `p : CanonicalRelEmb ℛ D →𝒄 CanonicalEmb D` (`main.tex:848`). -/
@[expose]
def projCont (D : C) : CanonicalRelEmb ℛ D →𝒄 CanonicalEmb D where
  toFun x := x.emb
  monotone' _ _ h := h.1
  map_ωSup' _ := rfl

end CanonicalRelEmb

/-- The continuous endomap `f : \mathcal{E}_D →𝒄 \mathcal{E}_D` induced by `F^e`
(`main.tex:841-843`), sending `p` to `Φ(p) = i.inv ≫ F.map (p.op, p) ≫ i.hom`. -/
@[expose]
def canonicalEmbOp (F : Cᵒᵖ × C ⥤ C) [CpoFunctor F] (D : C)
    (i : F.obj (Opposite.op D, D) ≅ D) : CanonicalEmb D →𝒄 CanonicalEmb D :=
  let toOrd : CanonicalEmb D →o CanonicalEmb D :=
    { toFun := fun p ↦
        { val := projStep F D i p.val
          idem := by
            rw [projStep_eq]
            simp only [Category.assoc]
            congr 1
            rw [i.hom_inv_id_assoc, ← Category.assoc]
            have hcomp :
                F.map ((p.val.op, p.val) : (Opposite.op D, D) ⟶ (Opposite.op D, D)) ≫
                  F.map ((p.val.op, p.val) : (Opposite.op D, D) ⟶ (Opposite.op D, D)) =
                F.map (((p.val ≫ p.val).op, p.val ≫ p.val) :
                  (Opposite.op D, D) ⟶ (Opposite.op D, D)) := by
              rw [← F.map_comp]
              rfl
            rw [hcomp, p.idem]
          le_id := by
            rw [← projStep_id F D i]
            exact projStep_mono F D i p.le_id }
      monotone' := fun p q hpq ↦ by
        change projStep F D i p.val =
          projStep F D i q.val ≫ projStep F D i p.val ≫ projStep F D i q.val
        have hcomp_step : ∀ a b : D ⟶ D,
            projStep F D i a ≫ projStep F D i b =
              i.inv ≫ F.map ((b ≫ a).op, a ≫ b) ≫ i.hom := fun a b ↦ by
          rw [projStep_eq, projStep_eq]
          simp only [Category.assoc]
          congr 1
          rw [i.hom_inv_id_assoc, ← Category.assoc]
          have hfc :
              F.map ((a.op, a) : (Opposite.op D, D) ⟶ (Opposite.op D, D)) ≫
                F.map ((b.op, b) : (Opposite.op D, D) ⟶ (Opposite.op D, D)) =
              F.map (((b ≫ a).op, a ≫ b) : (Opposite.op D, D) ⟶ (Opposite.op D, D)) := by
            rw [← F.map_comp]
            rfl
          rw [hfc]
        have h1 : projStep F D i p.val ≫ projStep F D i q.val =
            projStep F D i p.val := by
          have hcomm := (CanonicalEmb.le_iff_comm.1 hpq).1
          have hcomm2 := (CanonicalEmb.le_iff_comm.1 hpq).2
          rw [hcomp_step, ← hcomm, ← hcomm2, ← projStep_eq]
        rw [h1, hcomp_step]
        have hcomm := (CanonicalEmb.le_iff_comm.1 hpq).1
        have hcomm2 := (CanonicalEmb.le_iff_comm.1 hpq).2
        rw [← hcomm, ← hcomm2, ← projStep_eq] }
  { toFun := toOrd
    monotone' := toOrd.monotone
    map_ωSup' := fun c ↦ by
      apply CanonicalEmb.ext
      exact (projStep_ωScottContinuous F D i).map_ωSup (c.map (CanonicalEmb.valOrderHom D)) }

/-- The underlying morphism of `canonicalEmbOp F D i p` is `projStep F D i p.val`. -/
@[simp]
theorem canonicalEmbOp_val (F : Cᵒᵖ × C ⥤ C) [CpoFunctor F] (D : C)
    (i : F.obj (Opposite.op D, D) ≅ D) (p : CanonicalEmb D) :
    (canonicalEmbOp F D i p).val = projStep F D i p.val :=
  rfl

/-- Idempotence of `projStep F D i p.val` for `p : CanonicalEmb D`. -/
theorem projStep_idem_of_canonicalEmb (F : Cᵒᵖ × C ⥤ C) [CpoFunctor F] (D : C)
    (i : F.obj (Opposite.op D, D) ≅ D) (p : CanonicalEmb D) :
    projStep F D i p.val ≫ projStep F D i p.val = projStep F D i p.val :=
  (canonicalEmbOp F D i p).idem

/-- The continuous endomap `f_ℛ : CanonicalRelEmb ℛ D →𝒄 CanonicalRelEmb ℛ D` induced by
`F_ℛ^e` (`main.tex:843-844`), sending `(p, S)` to `(Φ(p), Φ(p)* ((i⁻¹)* F(S, S)))`. -/
@[expose]
def canonicalRelEmbOp (F : Cᵒᵖ × C ⥤ C) [CpoFunctor F] (actF : RelationalAction F ℛ)
    (D : C) (i : F.obj (Opposite.op D, D) ≅ D) :
    CanonicalRelEmb ℛ D →𝒄 CanonicalRelEmb ℛ D :=
  let toOrd : CanonicalRelEmb ℛ D →o CanonicalRelEmb ℛ D :=
    { toFun := fun x ↦
        { emb := canonicalEmbOp F D i x.emb
          rel := pullbackHom ℛ (projStep F D i x.emb.val)
            (pullbackHom ℛ i.inv (actF.act x.rel x.rel))
          pullback_eq := by
            change pullbackHom ℛ (projStep F D i x.emb.val)
                (pullbackHom ℛ (projStep F D i x.emb.val) _) = _
            rw [← pullbackHom_comp, projStep_idem_of_canonicalEmb] }
      monotone' := fun x y hxy ↦ by
        have hp_xy : IsRelHom ℛ x.emb.val x.rel y.rel := by
          rw [isRelHom_iff, hxy.2.2]
        have hp_yx : IsRelHom ℛ x.emb.val y.rel x.rel := by
          rw [isRelHom_iff, x.pullback_eq]
          exact hxy.2.1
        have hstep_rel : ∀ {A B : ℛ.obj (Opposite.op D)},
            IsRelHom ℛ x.emb.val A B → IsRelHom ℛ x.emb.val B A →
            IsRelHom ℛ (projStep F D i x.emb.val)
              (pullbackHom ℛ i.inv (actF.act A A))
              (pullbackHom ℛ i.inv (actF.act B B)) := fun {A B} hAB hBA ↦ by
          rw [projStep_eq]
          have h1 := isRelHom_pullback ℛ i.inv (actF.act A A)
          have h2 := actF.map_rel hBA hAB
          have h3 : IsRelHom ℛ i.hom (actF.act B B) (pullbackHom ℛ i.inv (actF.act B B)) := by
            rw [← isRelHom_comp_iff, i.hom_inv_id, isRelHom_id_iff]
          exact isRelHom_comp ℛ h1 (isRelHom_comp ℛ h2 h3)
        have hpull_eq :
            pullbackHom ℛ (projStep F D i x.emb.val)
              (pullbackHom ℛ i.inv (actF.act x.rel x.rel)) =
            pullbackHom ℛ (projStep F D i x.emb.val)
              (pullbackHom ℛ i.inv (actF.act y.rel y.rel)) := by
          apply le_antisymm
          · calc
              pullbackHom ℛ (projStep F D i x.emb.val)
                  (pullbackHom ℛ i.inv (actF.act x.rel x.rel))
                  ≤ pullbackHom ℛ (projStep F D i x.emb.val)
                      (pullbackHom ℛ (projStep F D i x.emb.val)
                        (pullbackHom ℛ i.inv (actF.act y.rel y.rel))) :=
                    pullbackHom_mono ℛ _ ((isRelHom_iff ℛ).1 (hstep_rel hp_xy hp_yx))
              _ = pullbackHom ℛ (projStep F D i x.emb.val)
                    (pullbackHom ℛ i.inv (actF.act y.rel y.rel)) := by
                    rw [← pullbackHom_comp, projStep_idem_of_canonicalEmb]
          · calc
              pullbackHom ℛ (projStep F D i x.emb.val)
                  (pullbackHom ℛ i.inv (actF.act y.rel y.rel))
                  ≤ pullbackHom ℛ (projStep F D i x.emb.val)
                      (pullbackHom ℛ (projStep F D i x.emb.val)
                        (pullbackHom ℛ i.inv (actF.act x.rel x.rel))) :=
                    pullbackHom_mono ℛ _ ((isRelHom_iff ℛ).1 (hstep_rel hp_yx hp_xy))
              _ = pullbackHom ℛ (projStep F D i x.emb.val)
                    (pullbackHom ℛ i.inv (actF.act x.rel x.rel)) := by
                    rw [← pullbackHom_comp, projStep_idem_of_canonicalEmb]
        have hle_emb : canonicalEmbOp F D i x.emb ≤ canonicalEmbOp F D i y.emb :=
          (canonicalEmbOp F D i).monotone hxy.1
        have hcomm1 : projStep F D i x.emb.val =
            projStep F D i y.emb.val ≫ projStep F D i x.emb.val :=
          (CanonicalEmb.le_iff_comm.1 hle_emb).1
        have hcomm2 : projStep F D i x.emb.val =
            projStep F D i x.emb.val ≫ projStep F D i y.emb.val :=
          (CanonicalEmb.le_iff_comm.1 hle_emb).2
        refine ⟨hle_emb, ?_, ?_⟩
        · have hp_yy : IsRelHom ℛ x.emb.val y.rel y.rel := by
            rw [isRelHom_iff, hxy.2.2]
            exact hxy.2.1
          have hself := (isRelHom_iff ℛ).1 (hstep_rel hp_yy hp_yy)
          calc
            pullbackHom ℛ (projStep F D i y.emb.val) (pullbackHom ℛ i.inv (actF.act y.rel y.rel))
                ≤ pullbackHom ℛ (projStep F D i y.emb.val)
                    (pullbackHom ℛ (projStep F D i x.emb.val)
                      (pullbackHom ℛ i.inv (actF.act y.rel y.rel))) :=
                  pullbackHom_mono ℛ _ hself
            _ = pullbackHom ℛ (projStep F D i y.emb.val ≫ projStep F D i x.emb.val)
                  (pullbackHom ℛ i.inv (actF.act y.rel y.rel)) := (pullbackHom_comp ℛ _ _ _).symm
            _ = pullbackHom ℛ (projStep F D i x.emb.val)
                  (pullbackHom ℛ i.inv (actF.act y.rel y.rel)) := by rw [← hcomm1]
            _ = pullbackHom ℛ (projStep F D i x.emb.val)
                  (pullbackHom ℛ i.inv (actF.act x.rel x.rel)) := hpull_eq.symm
        · calc
            pullbackHom ℛ (projStep F D i x.emb.val)
                (pullbackHom ℛ (projStep F D i y.emb.val)
                  (pullbackHom ℛ i.inv (actF.act y.rel y.rel)))
                = pullbackHom ℛ (projStep F D i x.emb.val ≫ projStep F D i y.emb.val)
                    (pullbackHom ℛ i.inv (actF.act y.rel y.rel)) := (pullbackHom_comp ℛ _ _ _).symm
            _ = pullbackHom ℛ (projStep F D i x.emb.val)
                  (pullbackHom ℛ i.inv (actF.act y.rel y.rel)) := by rw [← hcomm2]
            _ = pullbackHom ℛ (projStep F D i x.emb.val)
                  (pullbackHom ℛ i.inv (actF.act x.rel x.rel)) := hpull_eq.symm }
  { toFun := toOrd
    monotone' := toOrd.monotone
    map_ωSup' := fun c ↦ by
      apply CanonicalRelEmb.ext
      · exact (canonicalEmbOp F D i).continuous (c.map (CanonicalRelEmb.embOrderHom ℛ D))
      · let y := ωSup c
        let U : ℛ.obj (Opposite.op D) := pullbackHom ℛ i.inv (actF.act y.rel y.rel)
        apply le_antisymm
        · refine le_iInf fun n ↦ ?_
          have hle : (c n) ≤ y := le_ωSup c n
          have hmon : canonicalEmbOp F D i (c n).emb ≤ canonicalEmbOp F D i y.emb :=
            (canonicalEmbOp F D i).monotone hle.1
          have hp_yy : IsRelHom ℛ (c n).emb.val y.rel y.rel := by
            rw [isRelHom_iff, hle.2.2]
            exact hle.2.1
          have hstep_yy : IsRelHom ℛ (projStep F D i (c n).emb.val) U U := by
            rw [projStep_eq]
            have h1 := isRelHom_pullback ℛ i.inv (actF.act y.rel y.rel)
            have h2 := actF.map_rel hp_yy hp_yy
            have h3 : IsRelHom ℛ i.hom (actF.act y.rel y.rel) U := by
              rw [← isRelHom_comp_iff, i.hom_inv_id, isRelHom_id_iff]
            exact isRelHom_comp ℛ h1 (isRelHom_comp ℛ h2 h3)
          have hcomm1 : projStep F D i (c n).emb.val =
              projStep F D i y.emb.val ≫ projStep F D i (c n).emb.val :=
            (CanonicalEmb.le_iff_comm.1 hmon).1
          have hp_xy : IsRelHom ℛ (c n).emb.val (c n).rel y.rel := by
            rw [isRelHom_iff, hle.2.2]
          have hp_yx : IsRelHom ℛ (c n).emb.val y.rel (c n).rel := by
            rw [isRelHom_iff, (c n).pullback_eq]
            exact hle.2.1
          have hstep_yx : IsRelHom ℛ (projStep F D i (c n).emb.val) U
              (pullbackHom ℛ i.inv (actF.act (c n).rel (c n).rel)) := by
            rw [projStep_eq]
            have h1 := isRelHom_pullback ℛ i.inv (actF.act y.rel y.rel)
            have h2 := actF.map_rel hp_xy hp_yx
            have h3 : IsRelHom ℛ i.hom (actF.act (c n).rel (c n).rel)
                (pullbackHom ℛ i.inv (actF.act (c n).rel (c n).rel)) := by
              rw [← isRelHom_comp_iff, i.hom_inv_id, isRelHom_id_iff]
            exact isRelHom_comp ℛ h1 (isRelHom_comp ℛ h2 h3)
          calc
            pullbackHom ℛ (projStep F D i y.emb.val) U
                ≤ pullbackHom ℛ (projStep F D i y.emb.val)
                    (pullbackHom ℛ (projStep F D i (c n).emb.val) U) :=
                  pullbackHom_mono ℛ _ ((isRelHom_iff ℛ).1 hstep_yy)
            _ = pullbackHom ℛ (projStep F D i (c n).emb.val) U := by
                  rw [← pullbackHom_comp, ← hcomm1]
            _ ≤ pullbackHom ℛ (projStep F D i (c n).emb.val)
                  (pullbackHom ℛ (projStep F D i (c n).emb.val)
                    (pullbackHom ℛ i.inv (actF.act (c n).rel (c n).rel))) :=
                  pullbackHom_mono ℛ _ ((isRelHom_iff ℛ).1 hstep_yx)
            _ = pullbackHom ℛ (projStep F D i (c n).emb.val)
                  (pullbackHom ℛ i.inv (actF.act (c n).rel (c n).rel)) := by
                  rw [← pullbackHom_comp, projStep_idem_of_canonicalEmb]
        · have hch_eq : projStep F D i y.emb.val =
              ωSup ((c.map (CanonicalRelEmb.embOrderHom ℛ D)).map
                ⟨fun p ↦ projStep F D i p.val,
                  (projStep_ωScottContinuous F D i).monotone.comp CanonicalEmb.val_mono⟩) :=
            (projStep_ωScottContinuous F D i).map_ωSup
              ((c.map (CanonicalRelEmb.embOrderHom ℛ D)).map (CanonicalEmb.valOrderHom D))
          change (⨅ n, _) ≤ pullbackHom ℛ (projStep F D i y.emb.val) U
          rw [hch_eq]
          refine (isRelHom_iff ℛ).1 (isRelHom_ωSup ℛ _ fun n ↦ ?_)
          have hle : (c n) ≤ y := le_ωSup c n
          have hp_xy : IsRelHom ℛ (c n).emb.val (c n).rel y.rel := by
            rw [isRelHom_iff, hle.2.2]
          have hp_yx : IsRelHom ℛ (c n).emb.val y.rel (c n).rel := by
            rw [isRelHom_iff, (c n).pullback_eq]
            exact hle.2.1
          have hstep_xy : IsRelHom ℛ (projStep F D i (c n).emb.val)
              (pullbackHom ℛ i.inv (actF.act (c n).rel (c n).rel)) U := by
            rw [projStep_eq]
            have h1 := isRelHom_pullback ℛ i.inv (actF.act (c n).rel (c n).rel)
            have h2 := actF.map_rel hp_yx hp_xy
            have h3 : IsRelHom ℛ i.hom (actF.act y.rel y.rel) U := by
              rw [← isRelHom_comp_iff, i.hom_inv_id, isRelHom_id_iff]
            exact isRelHom_comp ℛ h1 (isRelHom_comp ℛ h2 h3)
          refine isRelHom_of_le_left ℛ (iInf_le _ n) ?_
          rw [isRelHom_iff]
          calc
            pullbackHom ℛ (projStep F D i (c n).emb.val)
                (pullbackHom ℛ i.inv (actF.act (c n).rel (c n).rel))
                ≤ pullbackHom ℛ (projStep F D i (c n).emb.val)
                    (pullbackHom ℛ (projStep F D i (c n).emb.val) U) :=
                  pullbackHom_mono ℛ _ ((isRelHom_iff ℛ).1 hstep_xy)
            _ = pullbackHom ℛ (projStep F D i (c n).emb.val) U := by
                  rw [← pullbackHom_comp, projStep_idem_of_canonicalEmb] }

/-- The projection `CanonicalRelEmb.projCont` intertwines `canonicalRelEmbOp` and
`canonicalEmbOp` (`main.tex:834-848`). -/
theorem canonicalRelEmbOp_comm_proj (F : Cᵒᵖ × C ⥤ C) [CpoFunctor F]
    (actF : RelationalAction F ℛ) (D : C) (i : F.obj (Opposite.op D, D) ≅ D)
    (x : CanonicalRelEmb ℛ D) :
    CanonicalRelEmb.projCont ℛ D (canonicalRelEmbOp ℛ F actF D i x) =
      canonicalEmbOp F D i (CanonicalRelEmb.projCont ℛ D x) :=
  rfl

/-- Proof 4 of Theorem `thm:minimal-invariant-relations` via Kleene's Fixed Point Theorem
(`main.tex:824-852`): applying `kleene_fixedPoint` to `canonicalRelEmbOp` produces a least fixed
point whose projection onto `CanonicalEmb D` is `𝟙 D` (by the minimal invariant property), so
its relation component satisfies `R_D = (i⁻¹)* F(R_D, R_D)`. -/
theorem minimal_invariant_relations_via_kleene (F : Cᵒᵖ × C ⥤ C) [CpoFunctor F]
    (actF : RelationalAction F ℛ) (D : C) (i : F.obj (Opposite.op D, D) ≅ D)
    (hmin : IsMinimalInvariant F D i) :
    ∃ R_D : ℛ.obj (Opposite.op D),
      R_D = pullbackHom ℛ i.inv (actF.act R_D R_D) := by
  let fR := canonicalRelEmbOp ℛ F actF D i
  let fixR := ωSup (fixedPoints.iterateChain fR.toOrderHom ⊥ bot_le)
  have hfix : fR fixR = fixR := (kleene_fixedPoint fR).1
  have hiter_emb : ∀ n : ℕ, ((fR^[n] ⊥).emb).val = projChain F D i n := by
    intro n
    induction n with
    | zero =>
      rw [projChain_zero]
      rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', projChain_succ]
      change projStep F D i ((fR^[n] ⊥).emb).val = projStep F D i (projChain F D i n)
      rw [ih]
  have hemb_id : fixR.emb.val = 𝟙 D := by
    change ωSup _ = 𝟙 D
    rw [← hmin.ωSup_projChain_eq_id]
    congr 1
    ext n
    exact hiter_emb n
  refine ⟨fixR.rel, ?_⟩
  have hrel_eq : (fR fixR).rel = fixR.rel := congrArg CanonicalRelEmb.rel hfix
  change pullbackHom ℛ (projStep F D i fixR.emb.val)
      (pullbackHom ℛ i.inv (actF.act fixR.rel fixR.rel)) = fixR.rel at hrel_eq
  rw [hemb_id, projStep_id, pullbackHom_id] at hrel_eq
  exact hrel_eq.symm

end KleeneProof

end Papers.arxiv_2207_07053
