module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sławomir Solecki, "Finite Ramsey Theory
   through Category Theory", arXiv:2205.10446, https://arxiv.org/abs/2205.10446. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10446.Basic
public import Papers.arxiv_2205_10446.ConditionFP
public import Papers.arxiv_2205_10446.Products
import Mathlib.Data.Fintype.Card

/-!
# Product of the Subset Category and the Product Ramsey Theorem

This module formalizes the finitely supported product of the finite-subset category `CatR` and its
truncation endofunctor `partialR`, together with the derivation of the product Ramsey theorem, from
Sławomir Solecki, *Finite Ramsey theory through category theory* (`arXiv:2205.10446v1`), proved
under standard Lean axioms:

1. **Product category `⨂_ℕ CatR` and product functor `⊗_ℕ partialR`**: frankness
   (`isFrank_finSuppProd_partialR`), Condition (P) (`fulfillsP_finSuppProd_partialR`), pairwise
   Ramsey degree bound `ramseyDegreePair a b ≤ 1` (`ramseyDegreePair_finSuppProd_catR_le_one`), and
   the Ramsey property for `FinSuppProdConst ℕ CatR` (`isRamseyCategory_finSuppProd_catR`).
2. **Product Ramsey theorem**: exact interval formulation (`product_ramsey`) and general `Finset`
   formulation with positive lower bounds `max (p i) 1 ≤ q i` (`product_ramsey_finset_pos`).

## Main declarations

- `Papers.«arxiv-2205.10446».isFrank_finSuppProd_partialR`
- `Papers.«arxiv-2205.10446».fulfillsP_finSuppProd_partialR`
- `Papers.«arxiv-2205.10446».ramseyDegreePair_finSuppProd_catR_le_one`
- `Papers.«arxiv-2205.10446».isRamseyCategory_finSuppProd_catR`
- `Papers.«arxiv-2205.10446».product_ramsey`
- `Papers.«arxiv-2205.10446».product_ramsey_finset_pos`

## Source correspondence

- Section 4.3, Corollary 23 (`\label{C:prodram}`, `main.tex:1450–1468`):
  `isFrank_finSuppProd_partialR`, `fulfillsP_finSuppProd_partialR`,
  `ramseyDegreePair_finSuppProd_catR_le_one`, `isRamseyCategory_finSuppProd_catR`,
  `product_ramsey`.
- Section 4.4 (`main.tex:1629–1661`): `product_ramsey_finset_pos`.
-/

@[expose] public section

namespace Papers.arxiv_2205_10446

open CategoryTheory

universe u

/-! ### 1. Finitely Supported Product of `CatR` and `partialR` -/

section ProductCatR

/-- The finitely supported product functor `⊗_ℕ ∂_R` on `⨂_ℕ R` is frank. -/
theorem isFrank_finSuppProd_partialR : IsFrank (finSuppProdConstFunctor ℕ partialR) := by
  have : Nonempty CatR := ⟨⟨0⟩⟩
  exact IsFrank.finSuppProdConst ℕ isFrank_partialR

/-- The finitely supported product functor `⊗_ℕ ∂_R` on `⨂_ℕ R` fulfills Condition (P). -/
theorem fulfillsP_finSuppProd_partialR : FulfillsP (finSuppProdConstFunctor ℕ partialR) :=
  FulfillsP.finSuppProdConst ℕ isFrank_partialR fulfillsP_partialR

private lemma partialR_iter_obj (n : ℕ) (x : CatR) :
    (functorIter partialR n).obj x = ⟨x.val - n⟩ := by
  induction n with
  | zero => ext; simp
  | succ n ih =>
    rw [functorIter_succ_obj, ih, partialR_obj]
    ext; dsimp; omega

private lemma subsingleton_catR_hom_of_zero {u d : CatR} (hu : u.val = 0) :
    Subsingleton (u ⟶ d) :=
  ⟨fun f₁ f₂ ↦ CatRHom.ext <| (Finset.card_eq_zero.mp (f₁.card_eq.trans hu)).trans
    (Finset.card_eq_zero.mp (f₂.card_eq.trans hu)).symm⟩

/-- Every pair of objects `(a, b)` in `FinSuppProdConst ℕ CatR` has Ramsey degree bounded by `1`. -/
theorem ramseyDegreePair_finSuppProd_catR_le_one (a b : FinSuppProdConst ℕ CatR) :
    ramseyDegreePair a b ≤ 1 := by
  let δ : FinSuppProdConst ℕ CatR ⥤ FinSuppProdConst ℕ CatR :=
    finSuppProdConstFunctor ℕ partialR
  have hsem := ramseyDegreePair_le_sInf_semigroup (Δ := {δ})
    (by rintro _ rfl; exact isFrank_finSuppProd_partialR)
    (by rintro _ rfl; exact fulfillsP_finSuppProd_partialR) a b
  let N : ℕ := 1 + a.supp.attach.sup (fun s ↦ (a.obj s.1 s.2).val)
  have hN_pos : 1 ≤ N := Nat.le_add_right 1 _
  have hmem : functorIter δ N ∈ endofunctorSemigroup ({δ} : Set _) :=
    pow_mem_endofunctorSemigroup rfl hN_pos
  refine hsem.trans ((biInf_le (fun F ↦ (functorHomImage F a b).encard) hmem).trans ?_)
  dsimp only [δ]
  rw [finSuppProdConstFunctor_iter]
  refine functorHomImage_finSuppProd_encard_le_one (fun _ ↦ functorIter partialR N) a b
    fun i ha hb ↦ ?_
  have hle : (a.obj i ha).val ≤ N := by
    have hsup : (a.obj i ha).val ≤ a.supp.attach.sup (fun s ↦ (a.obj s.1 s.2).val) :=
      Finset.le_sup (f := fun s : { j // j ∈ a.supp } ↦ (a.obj s.1 s.2).val)
        (Finset.mem_attach a.supp ⟨i, ha⟩)
    omega
  have hzero : ((functorIter partialR N).obj (a.obj i ha)).val = 0 := by
    rw [partialR_iter_obj]; dsimp; omega
  have := subsingleton_catR_hom_of_zero
    (d := (functorIter partialR N).obj (b.obj i hb)) hzero
  exact Set.encard_le_one_iff.mpr fun h₁ h₂ _ _ ↦ Subsingleton.elim h₁ h₂

/-- The finitely supported product category `FinSuppProdConst ℕ CatR` is a Ramsey category. -/
theorem isRamseyCategory_finSuppProd_catR : IsRamseyCategory (FinSuppProdConst ℕ CatR) := by
  rw [isRamseyCategory_iff_forall_ramseyDegree_eq_one]
  refine fun a ↦ le_antisymm ?_ (one_le_ramseyDegree a)
  rw [ramseyDegree_def]
  exact iSup_le fun b ↦ ramseyDegreePair_finSuppProd_catR_le_one a b

end ProductCatR

/-! ### 2. Product Ramsey Theorem -/

section ProductRamsey

/-- Categorical pullback of a subset `s ⊆ y.set` of cardinality `u.val` along a morphism
`y : m ⟶ d` in `CatR`. -/
private lemma exists_catR_hom_comp_set_eq {u m d : CatR} (y : m ⟶ d) {s : Finset ℤ}
    (hs_sub : s ⊆ y.set) (hs_card : s.card = u.val) :
    ∃ x : u ⟶ m, (x ≫ y).set = s := by
  have himg_full : (finsetNatInterval m.val).image y.orderFun = y.set := by
    simpa only [catR_comp_set, catR_id_set] using congrArg CatRHom.set (Category.id_comp y)
  have hinj : Set.InjOn y.orderFun (↑(finsetNatInterval m.val) : Set ℤ) :=
    Finset.injOn_of_card_image_eq (by rw [himg_full, y.card_eq, card_finsetNatInterval])
  let t : Finset ℤ := (finsetNatInterval m.val).filter (fun z ↦ y.orderFun z ∈ s)
  have ht_img : t.image y.orderFun = s := by
    ext w; simp only [t, Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨_, ⟨_, hws⟩, hweq⟩ ↦ hweq ▸ hws, fun hws ↦ ?_⟩
    have hwy : w ∈ (finsetNatInterval m.val).image y.orderFun := himg_full ▸ hs_sub hws
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hwy
    exact ⟨z, ⟨hz, hws⟩, rfl⟩
  have ht_sub : (↑t : Set ℤ) ⊆ natInterval m.val := by
    rw [← coe_finsetNatInterval, Finset.coe_subset]
    exact Finset.filter_subset _ _
  have ht_card : t.card = u.val := by
    have hinj_t : Set.InjOn y.orderFun (↑t : Set ℤ) :=
      hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    rw [← Finset.card_image_of_injOn hinj_t, ht_img, hs_card]
  exact ⟨⟨t, ht_sub, ht_card⟩, ht_img⟩

/-- Product Ramsey theorem: for every `r, l : ℕ` and tuples `k, p : Fin l → ℕ`, there exists a tuple
`q : Fin l → ℕ` such that for every `r`-coloring `χ` of
`{ (a_1, …, a_l) | a_i ⊆ [q_i], |a_i| = k_i }`, there exist subsets `b_i ⊆ [q_i]` with `|b_i| = p_i`
making `{ (a_1, …, a_l) | a_i ⊆ b_i, |a_i| = k_i }` monochromatic under `χ`. -/
theorem product_ramsey (r l : ℕ) (k p : Fin l → ℕ) :
    ∃ q : Fin l → ℕ,
      ∀ χ : { a : Fin l → Finset ℤ //
          ∀ i : Fin l, (↑(a i) : Set ℤ) ⊆ natInterval (q i) ∧ (a i).card = k i } → Fin r,
        ∃ b : Fin l → Finset ℤ,
          (∀ i : Fin l, (↑(b i) : Set ℤ) ⊆ natInterval (q i) ∧ (b i).card = p i) ∧
          ∀ (a₁ a₂ : { a : Fin l → Finset ℤ //
              ∀ i : Fin l, (↑(a i) : Set ℤ) ⊆ natInterval (q i) ∧ (a i).card = k i }),
            (∀ i : Fin l, a₁.1 i ⊆ b i) →
            (∀ i : Fin l, a₂.1 i ⊆ b i) →
            χ a₁ = χ a₂ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · exact ⟨p, fun χ ↦ ⟨fun i ↦ finsetNatInterval (p i),
      fun i ↦ ⟨by rw [coe_finsetNatInterval], card_finsetNatInterval (p i)⟩,
      fun a₁ _ _ _ ↦ Fin.elim0 (χ a₁)⟩⟩
  · let aObj : FinSuppProdConst ℕ CatR :=
      { supp := Finset.range l, obj := fun i hi ↦ ⟨k ⟨i, Finset.mem_range.mp hi⟩⟩ }
    let bObj : FinSuppProdConst ℕ CatR :=
      { supp := Finset.range l, obj := fun i hi ↦ ⟨p ⟨i, Finset.mem_range.mp hi⟩⟩ }
    have hRP : HasRamseyProperty aObj :=
      isRamseyCategory_iff.mp isRamseyCategory_finSuppProd_catR aObj
    obtain ⟨cObj, hc⟩ := hasRamseyProperty_iff.mp hRP bObj r
    obtain ⟨g₀, -⟩ := hc (fun _ ↦ ⟨0, hr_pos⟩)
    have hc_mem : ∀ i : Fin l, i.1 ∈ cObj.supp :=
      fun i ↦ g₀.supp_eq ▸ Finset.mem_range.mpr i.2
    let q : Fin l → ℕ := fun i ↦ (cObj.obj i.1 (hc_mem i)).val
    refine ⟨q, fun χ ↦ ?_⟩
    let toTuple (u : aObj ⟶ cObj) :
        { a : Fin l → Finset ℤ //
          ∀ i : Fin l, (↑(a i) : Set ℤ) ⊆ natInterval (q i) ∧ (a i).card = k i } :=
      ⟨fun i ↦ (u.mor i.1 (Finset.mem_range.mpr i.2) (hc_mem i)).set,
        fun i ↦ ⟨(u.mor i.1 (Finset.mem_range.mpr i.2) (hc_mem i)).subset_interval,
          (u.mor i.1 (Finset.mem_range.mpr i.2) (hc_mem i)).card_eq⟩⟩
    obtain ⟨g, hg⟩ := hc (fun u ↦ χ (toTuple u))
    let b : Fin l → Finset ℤ :=
      fun i ↦ (g.mor i.1 (Finset.mem_range.mpr i.2) (hc_mem i)).set
    refine ⟨b, fun i ↦ ⟨(g.mor i.1 (Finset.mem_range.mpr i.2) (hc_mem i)).subset_interval,
      (g.mor i.1 (Finset.mem_range.mpr i.2) (hc_mem i)).card_eq⟩,
      fun a₁ a₂ ha₁ ha₂ ↦ ?_⟩
    have hlift : ∀ (a : { a : Fin l → Finset ℤ //
          ∀ i : Fin l, (↑(a i) : Set ℤ) ⊆ natInterval (q i) ∧ (a i).card = k i }),
        (∀ i : Fin l, a.1 i ⊆ b i) →
        ∃ f : aObj ⟶ bObj, toTuple (f ≫ g) = a := by
      intro a ha_sub
      choose f_mor hf_mor using fun (i : ℕ) (ha_i : i ∈ aObj.supp) (hb_i : i ∈ bObj.supp) ↦
        exists_catR_hom_comp_set_eq
          (u := aObj.obj i ha_i)
          (g.mor i hb_i (g₀.supp_eq ▸ hb_i))
          (ha_sub ⟨i, Finset.mem_range.mp ha_i⟩)
          (a.2 ⟨i, Finset.mem_range.mp ha_i⟩).2
      refine ⟨{ supp_eq := rfl, mor := f_mor }, Subtype.ext (funext fun i ↦ ?_)⟩
      dsimp only [toTuple]
      rw [FinSuppProdCat.comp_mor' _ g i.1 (Finset.mem_range.mpr i.2)]
      exact hf_mor i.1 (Finset.mem_range.mpr i.2) (Finset.mem_range.mpr i.2)
    obtain ⟨f₁, hf₁⟩ := hlift a₁ ha₁
    obtain ⟨f₂, hf₂⟩ := hlift a₂ ha₂
    simpa only [hf₁, hf₂] using hg f₁ f₂

private lemma product_ramsey_natInterval_pos (r l : ℕ) (k p : Fin l → ℕ) :
    ∃ q : Fin l → ℕ,
      (∀ i : Fin l, max (p i) 1 ≤ q i) ∧
      ∀ χ : { a : Fin l → Finset ℤ //
          ∀ i : Fin l, (↑(a i) : Set ℤ) ⊆ natInterval (q i) ∧ (a i).card = k i } → Fin r,
        ∃ b : Fin l → Finset ℤ,
          (∀ i : Fin l, (↑(b i) : Set ℤ) ⊆ natInterval (q i) ∧ (b i).card = p i) ∧
          ∀ (a₁ a₂ : { a : Fin l → Finset ℤ //
              ∀ i : Fin l, (↑(a i) : Set ℤ) ⊆ natInterval (q i) ∧ (a i).card = k i }),
            (∀ i : Fin l, a₁.1 i ⊆ b i) →
            (∀ i : Fin l, a₂.1 i ⊆ b i) →
            χ a₁ = χ a₂ := by
  obtain ⟨q₀, hq₀⟩ := product_ramsey r l k p
  let q : Fin l → ℕ := fun i ↦ max (q₀ i) (max (p i) 1)
  have hsub : ∀ i : Fin l, natInterval (q₀ i) ⊆ natInterval (q i) := fun i x hx ↦ by
    rw [mem_natInterval] at hx ⊢
    have hle : q₀ i ≤ q i := le_max_left _ _
    omega
  refine ⟨q, fun i ↦ le_max_right _ _, fun χ ↦ ?_⟩
  obtain ⟨b, hb, hmono⟩ := hq₀ (fun a ↦
    χ ⟨a.1, fun i ↦ ⟨(a.2 i).1.trans (hsub i), (a.2 i).2⟩⟩)
  refine ⟨b, fun i ↦ ⟨(hb i).1.trans (hsub i), (hb i).2⟩, fun a₁ a₂ ha₁ ha₂ ↦ ?_⟩
  exact hmono
    ⟨a₁.1, fun i ↦ ⟨(Finset.coe_subset.mpr (ha₁ i)).trans (hb i).1, (a₁.2 i).2⟩⟩
    ⟨a₂.1, fun i ↦ ⟨(Finset.coe_subset.mpr (ha₂ i)).trans (hb i).1, (a₂.2 i).2⟩⟩
    ha₁ ha₂

private noncomputable def mapFinsetSubset {β α : Type*} [DecidableEq β]
    {S : Finset β} {T : Finset α} (e : ↥S ≃ ↥T) (s : Finset β) : Finset α :=
  (S.attach.filter (fun x ↦ x.1 ∈ s)).map (e.toEmbedding.trans (Function.Embedding.subtype _))

private lemma mapFinsetSubset_subset {β α : Type*} [DecidableEq β]
    {S : Finset β} {T : Finset α} (e : ↥S ≃ ↥T) (s : Finset β) :
    mapFinsetSubset e s ⊆ T := by
  intro y hy
  simp only [mapFinsetSubset, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype,
    Subtype.exists] at hy
  obtain ⟨x, hx, -, rfl⟩ := hy
  exact (e ⟨x, hx⟩).2

private lemma card_mapFinsetSubset {β α : Type*} [DecidableEq β]
    {S : Finset β} {T : Finset α} (e : ↥S ≃ ↥T) {s : Finset β} (hs : s ⊆ S) :
    (mapFinsetSubset e s).card = s.card := by
  rw [mapFinsetSubset, Finset.card_map]
  have hmap : (S.attach.filter (fun x ↦ x.1 ∈ s)).map (Function.Embedding.subtype _) = s := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coe_subtype, Subtype.exists]
    exact ⟨by rintro ⟨_, _, hxs, rfl⟩; exact hxs, fun hxs ↦ ⟨x, hs hxs, hxs, rfl⟩⟩
  simpa using congrArg Finset.card hmap

private lemma mapFinsetSubset_mono {β α : Type*} [DecidableEq β]
    {S : Finset β} {T : Finset α} (e : ↥S ≃ ↥T) {s₁ s₂ : Finset β} (h : s₁ ⊆ s₂) :
    mapFinsetSubset e s₁ ⊆ mapFinsetSubset e s₂ := by
  intro y hy
  rw [mapFinsetSubset, Finset.mem_map] at hy ⊢
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨x, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, h (Finset.mem_filter.mp hx).2⟩,
    rfl⟩

private lemma mapFinsetSubset_symm_apply {β α : Type*} [DecidableEq β] [DecidableEq α]
    {S : Finset β} {T : Finset α} (e : ↥S ≃ ↥T) {t : Finset α} (ht : t ⊆ T) :
    mapFinsetSubset e (mapFinsetSubset e.symm t) = t := by
  ext y
  simp only [mapFinsetSubset, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype,
    Subtype.exists]
  constructor
  · rintro ⟨a, ha, ⟨b, hb, hbt, hba⟩, rfl⟩
    have heq : e.symm ⟨b, hb⟩ = ⟨a, ha⟩ := Subtype.ext hba
    have hbe : (e ⟨a, ha⟩ : α) = b := congrArg Subtype.val ((Equiv.symm_apply_eq e).mp heq).symm
    exact hbe ▸ hbt
  · intro hyt
    have hyT : y ∈ T := ht hyt
    let x := e.symm ⟨y, hyT⟩
    exact ⟨x.1, x.2, ⟨y, hyT, hyt, rfl⟩,
      congrArg Subtype.val (e.apply_symm_apply ⟨y, hyT⟩)⟩

/-- Product Ramsey theorem for arbitrary finite sets with positive lower bounds: for every
`r, l : ℕ` and tuples `k, p : Fin l → ℕ`, there exists `q : Fin l → ℕ` with
`∀ i, max (p i) 1 ≤ q i` such that for any family of finite sets `Q : Fin l → Finset α` with
`(Q i).card = q i` and any `r`-coloring `χ` of tuples `a` of subsets `a_i ⊆ Q i` with
`|a_i| = k_i`, there exists a tuple `b` of subsets `b_i ⊆ Q i` with `|b_i| = p_i` making
`{ a | ∀ i, a_i ⊆ b_i }` monochromatic under `χ`. -/
theorem product_ramsey_finset_pos (r l : ℕ) (k p : Fin l → ℕ) :
    ∃ q : Fin l → ℕ,
      (∀ i : Fin l, max (p i) 1 ≤ q i) ∧
      ∀ {α : Type u} (Q : Fin l → Finset α),
        (∀ i : Fin l, (Q i).card = q i) →
        ∀ χ : (∀ i : Fin l, { s : Finset α // s ⊆ Q i ∧ s.card = k i }) → Fin r,
          ∃ b : ∀ i : Fin l, { s : Finset α // s ⊆ Q i ∧ s.card = p i },
            ∀ a₁ a₂ : ∀ i : Fin l, { s : Finset α // s ⊆ Q i ∧ s.card = k i },
              (∀ i : Fin l, (a₁ i).1 ⊆ (b i).1) →
              (∀ i : Fin l, (a₂ i).1 ⊆ (b i).1) →
              χ a₁ = χ a₂ := by
  obtain ⟨q, hq_pos, hq⟩ := product_ramsey_natInterval_pos r l k p
  refine ⟨q, hq_pos, fun {α} Q hQ χ ↦ ?_⟩
  classical
  let e : ∀ i : Fin l, ↥(finsetNatInterval (q i)) ≃ ↥(Q i) := fun i ↦
    Finset.equivOfCardEq ((card_finsetNatInterval (q i)).trans (hQ i).symm)
  have hsub_iff : ∀ (i : Fin l) (s : Finset ℤ),
      (↑s : Set ℤ) ⊆ natInterval (q i) ↔ s ⊆ finsetNatInterval (q i) := fun i s ↦ by
    rw [← coe_finsetNatInterval, Finset.coe_subset]
  let toFinsetTuple : { a : Fin l → Finset ℤ //
      ∀ i : Fin l, (↑(a i) : Set ℤ) ⊆ natInterval (q i) ∧ (a i).card = k i } →
      (∀ i : Fin l, { s : Finset α // s ⊆ Q i ∧ s.card = k i }) :=
    fun a i ↦ ⟨mapFinsetSubset (e i) (a.1 i), mapFinsetSubset_subset (e i) (a.1 i),
      (card_mapFinsetSubset (e i) ((hsub_iff i (a.1 i)).mp (a.2 i).1)).trans (a.2 i).2⟩
  obtain ⟨bZ, hbZ, hmonoZ⟩ := hq (fun a ↦ χ (toFinsetTuple a))
  let b : ∀ i : Fin l, { s : Finset α // s ⊆ Q i ∧ s.card = p i } :=
    fun i ↦ ⟨mapFinsetSubset (e i) (bZ i), mapFinsetSubset_subset (e i) (bZ i),
      (card_mapFinsetSubset (e i) ((hsub_iff i (bZ i)).mp (hbZ i).1)).trans (hbZ i).2⟩
  refine ⟨b, fun a₁ a₂ ha₁ ha₂ ↦ ?_⟩
  let fromFinsetTuple : (∀ i : Fin l, { s : Finset α // s ⊆ Q i ∧ s.card = k i }) →
      { a : Fin l → Finset ℤ //
        ∀ i : Fin l, (↑(a i) : Set ℤ) ⊆ natInterval (q i) ∧ (a i).card = k i } :=
    fun a ↦ ⟨fun i ↦ mapFinsetSubset (e i).symm (a i).1, fun i ↦
      ⟨(hsub_iff i _).mpr (mapFinsetSubset_subset (e i).symm (a i).1),
        (card_mapFinsetSubset (e i).symm (a i).2.1).trans (a i).2.2⟩⟩
  have hpull_sub : ∀ (a : ∀ i : Fin l, { s : Finset α // s ⊆ Q i ∧ s.card = k i }),
      (∀ i : Fin l, (a i).1 ⊆ (b i).1) →
      ∀ i : Fin l, (fromFinsetTuple a).1 i ⊆ bZ i := fun a ha i ↦ by
    have hmono := mapFinsetSubset_mono (e i).symm (ha i)
    have hsymm := mapFinsetSubset_symm_apply (e i).symm ((hsub_iff i (bZ i)).mp (hbZ i).1)
    exact hmono.trans (by simpa using hsymm.subset)
  have hround : ∀ a : ∀ i : Fin l, { s : Finset α // s ⊆ Q i ∧ s.card = k i },
      toFinsetTuple (fromFinsetTuple a) = a := fun a ↦
    funext fun i ↦ Subtype.ext (mapFinsetSubset_symm_apply (e i) (a i).2.1)
  have h12 := hmonoZ (fromFinsetTuple a₁) (fromFinsetTuple a₂)
    (hpull_sub a₁ ha₁) (hpull_sub a₂ ha₂)
  simpa only [hround] using h12

end ProductRamsey

end Papers.arxiv_2205_10446
