module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "Univalent typoids",
   arXiv:2205.06651v1, https://arxiv.org/abs/2205.06651. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06651.Product
public import Papers.arxiv_2205_06651.Univalent

/-!
# Univalence of Product Typoids

This module formalizes the product-univalence theorems of Section 4 of Iosif Petrakis,
*Univalent typoids* (`arXiv:2205.06651v1`): Theorem 4.7 (the product of univalent
typoids is univalent) and Proposition 4.8 (if a product typoid `𝒜 × ℬ` is univalent
and one factor is pointed, then the other factor is univalent).

## Main declarations

- `IsUnivalent.prod`: Theorem 4.7, constructing a univalence structure on `𝒜 × ℬ`
  from univalence structures on `𝒜` and `ℬ` via `Typoid.prodIdtoEqv`, `prodUpsilon`, and
  `pairEq`.
- `IsUnivalent.prod_isStrict`: strictness of `IsUnivalent.prod` when both factors are
  strictly univalent.
- `IsUnivalent.ofProdLeft`: Proposition 4.8 (first part), extracting univalence of
  `𝒜` from univalence of `𝒜 × ℬ` and a basepoint `b : B`.
- `IsUnivalent.ofProdRight`: Proposition 4.8 (second part), extracting univalence
  of `ℬ` from univalence of `𝒜 × ℬ` and a basepoint `a : A`.

## Source correspondence

- `main.tex` (`arXiv:2205.06651v1`), Section 4:
  Theorem 4.7, Proposition 4.8.
-/

@[expose] public section

namespace Papers.arxiv_2205_06651

open CategoryTheory

universe u₁ v₁ w₁ w₁' u₂ v₂ w₂ w₂'

namespace IsUnivalent

variable {A : Type u₁} [Groupoid.{v₁} A] {B : Type u₂} [Groupoid.{v₂} B]
variable {𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A} {ℬ : Typoid.{u₂, v₂, w₂, w₂'} B}

/-- Theorem 4.7: if `𝒜` and `ℬ` are univalent typoids, then their product
`𝒜 × ℬ` is a univalent typoid. -/
def prod (hA : IsUnivalent 𝒜) (hB : IsUnivalent ℬ) :
    IsUnivalent (𝒜.prod ℬ) where
  idtoEqv :=
    Typoid.prodIdtoEqv 𝒜 ℬ hA.idtoEqv hA.idtoEqv_strict hB.idtoEqv hB.idtoEqv_strict
  idtoEqv_strict :=
    Typoid.prodIdtoEqv_isStrict 𝒜 ℬ hA.idtoEqv hA.idtoEqv_strict hB.idtoEqv hB.idtoEqv_strict
  ua z w e :=
    let e' := prodUpsilon (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) z w e
    pairEq (hA.ua z.1 w.1 e'.1, hB.ua z.2 w.2 e'.2)
  ua₂ {z w e d} i := by
    change pairEq (hA.ua z.1 w.1 e.1, hB.ua z.2 w.2 e.2) =
      pairEq (hA.ua z.1 w.1 d.1, hB.ua z.2 w.2 d.2)
    exact congrArg pairEq (Prod.ext (hA.ua₂ i.1) (hB.ua₂ i.2))
  ua_idtoEqv z w p := by
    have h1 :
        hA.ua z.1 w.1
          (prodUpsilon (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) z w
            (prodT (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) z w
              (hA.idtoEqv.phi z.1 w.1 (eqPair p).1)
              (hB.idtoEqv.phi z.2 w.2 (eqPair p).2))).1 =
          (eqPair p).1 := by
      rw [prodUpsilon_prodT_fst]
      exact hA.ua_idtoEqv z.1 w.1 (eqPair p).1
    have h2 :
        hB.ua z.2 w.2
          (prodUpsilon (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) z w
            (prodT (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) z w
              (hA.idtoEqv.phi z.1 w.1 (eqPair p).1)
              (hB.idtoEqv.phi z.2 w.2 (eqPair p).2))).2 =
          (eqPair p).2 := by
      rw [prodUpsilon_prodT_snd]
      exact hB.ua_idtoEqv z.2 w.2 (eqPair p).2
    change pairEq _ = p
    rw [Typoid.prodIdtoEqv_phi, h1, h2]
    exact pairEq_eqPair p
  idtoEqv_ua z w e := by
    let e' := prodUpsilon (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) z w e
    have hc₁ : 𝒜.Cong (hA.idtoEqv.phi z.1 w.1 (hA.ua z.1 w.1 e'.1)) e'.1 :=
      hA.idtoEqv_ua z.1 w.1 e'.1
    have hc₂ : ℬ.Cong (hB.idtoEqv.phi z.2 w.2 (hB.ua z.2 w.2 e'.2)) e'.2 :=
      hB.idtoEqv_ua z.2 w.2 e'.2
    have hT := 𝒜.prodT_cong ℬ hc₁ hc₂
    exact (𝒜.prod ℬ).congTrans hT (𝒜.prodT_eta_cong ℬ z w e)

/-- Evaluation of `ua` on the product univalent typoid. -/
@[simp]
theorem prod_ua (hA : IsUnivalent 𝒜) (hB : IsUnivalent ℬ)
    (z w : A × B) (e : (𝒜.prod ℬ).Rel z w) :
    (hA.prod hB).ua z w e =
      pairEq (hA.ua z.1 w.1 (prodUpsilon (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) z w e).1,
        hB.ua z.2 w.2 (prodUpsilon (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) z w e).2) :=
  rfl

/-- Strictness of the product univalent typoid when both factors are strictly univalent. -/
theorem prod_isStrict (hA : IsUnivalent 𝒜) (hB : IsUnivalent ℬ)
    (hsA : hA.IsStrict) (hsB : hB.IsStrict) :
    (hA.prod hB).IsStrict := by
  intro z
  change pairEq (hA.ua z.1 z.1 (𝒜.eqv z.1), hB.ua z.2 z.2 (ℬ.eqv z.2)) = 𝟙 z
  rw [hsA z.1, hsB z.2]
  exact pairEq_id z

/-- Proposition 4.8 (first part): if `𝒜 × ℬ` is univalent and `B` is pointed
by `b : B`, then `𝒜` is univalent. -/
def ofProdLeft (hAB : IsUnivalent (𝒜.prod ℬ)) (b : B) : IsUnivalent 𝒜 where
  idtoEqv := 𝒜.idtoEqv
  idtoEqv_strict := 𝒜.idtoEqv_isStrict
  ua x x' e :=
    (eqPair (hAB.ua (x, b) (x', b)
      (prodT (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) (x, b) (x', b) e (ℬ.eqv b)))).1
  ua₂ {x x' e d} i := by
    have hcong : (𝒜.prod ℬ).Cong
        (prodT (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) (x, b) (x', b) e (ℬ.eqv b))
        (prodT (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) (x, b) (x', b) d (ℬ.eqv b)) :=
      𝒜.prodT_cong ℬ i (ℬ.congRefl (ℬ.eqv b))
    exact congrArg (fun r ↦ (eqPair r).1) (hAB.ua₂ hcong)
  ua_idtoEqv x x' p := by
    let p' : (x, b) ⟶ (x', b) := pairEq (p, 𝟙 b)
    have hprodId :
        hAB.idtoEqv.phi (x, b) (x', b) p' =
          prodT (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) (x, b) (x', b)
            (𝒜.idtoEqv.phi x x' p) (ℬ.eqv b) := by
      have h1 := hAB.idtoEqv_phi_eq (x, b) (x', b) p'
      have h2 := Typoid.prodIdtoEqv_phi_eq_idtoEqv 𝒜 ℬ 𝒜.idtoEqv 𝒜.idtoEqv_isStrict
        ℬ.idtoEqv ℬ.idtoEqv_isStrict (x, b) (x', b) p'
      rw [h1, ← h2, Typoid.prodIdtoEqv_phi]
      have hb : ℬ.idtoEqv.phi b b (eqPair p').2 = ℬ.eqv b := by
        simpa only [p', eqPair_pairEq, Typoid.eq_eqv, Functor.id_obj] using ℬ.idtoEqv_isStrict b
      have ha : 𝒜.idtoEqv.phi x x' (eqPair p').1 = 𝒜.idtoEqv.phi x x' p := rfl
      rw [ha, hb]
    have hua := hAB.ua_idtoEqv (x, b) (x', b) p'
    rw [hprodId] at hua
    exact congrArg (fun r ↦ (eqPair r).1) hua
  idtoEqv_ua x x' e := by
    let e' : (𝒜.prod ℬ).Rel (x, b) (x', b) :=
      prodT (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) (x, b) (x', b) e (ℬ.eqv b)
    let r : (x, b) ⟶ (x', b) := hAB.ua (x, b) (x', b) e'
    have h1 := hAB.idtoEqv_ua (x, b) (x', b) e'
    have h2 :
        hAB.idtoEqv.phi (x, b) (x', b) r =
          prodT (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) (x, b) (x', b)
            (𝒜.idtoEqv.phi x x' (eqPair r).1) (ℬ.idtoEqv.phi b b (eqPair r).2) := by
      rw [hAB.idtoEqv_phi_eq,
        ← Typoid.prodIdtoEqv_phi_eq_idtoEqv 𝒜 ℬ 𝒜.idtoEqv 𝒜.idtoEqv_isStrict
            ℬ.idtoEqv ℬ.idtoEqv_isStrict,
        Typoid.prodIdtoEqv_phi]
    rw [h2] at h1
    exact h1.1

/-- Proposition 4.8 (second part): if `𝒜 × ℬ` is univalent and `A` is pointed
by `a : A`, then `ℬ` is univalent. -/
def ofProdRight (hAB : IsUnivalent (𝒜.prod ℬ)) (a : A) : IsUnivalent ℬ where
  idtoEqv := ℬ.idtoEqv
  idtoEqv_strict := ℬ.idtoEqv_isStrict
  ua y y' e :=
    (eqPair (hAB.ua (a, y) (a, y')
      (prodT (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) (a, y) (a, y') (𝒜.eqv a) e))).2
  ua₂ {y y' e d} i := by
    have hcong : (𝒜.prod ℬ).Cong
        (prodT (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) (a, y) (a, y') (𝒜.eqv a) e)
        (prodT (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) (a, y) (a, y') (𝒜.eqv a) d) :=
      𝒜.prodT_cong ℬ (𝒜.congRefl (𝒜.eqv a)) i
    exact congrArg (fun r ↦ (eqPair r).2) (hAB.ua₂ hcong)
  ua_idtoEqv y y' q := by
    let q' : (a, y) ⟶ (a, y') := pairEq (𝟙 a, q)
    have hprodId :
        hAB.idtoEqv.phi (a, y) (a, y') q' =
          prodT (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) (a, y) (a, y')
            (𝒜.eqv a) (ℬ.idtoEqv.phi y y' q) := by
      have h1 := hAB.idtoEqv_phi_eq (a, y) (a, y') q'
      have h2 := Typoid.prodIdtoEqv_phi_eq_idtoEqv 𝒜 ℬ 𝒜.idtoEqv 𝒜.idtoEqv_isStrict
        ℬ.idtoEqv ℬ.idtoEqv_isStrict (a, y) (a, y') q'
      rw [h1, ← h2, Typoid.prodIdtoEqv_phi]
      have ha : 𝒜.idtoEqv.phi a a (eqPair q').1 = 𝒜.eqv a := by
        simpa only [q', eqPair_pairEq, Typoid.eq_eqv, Functor.id_obj] using 𝒜.idtoEqv_isStrict a
      have hb : ℬ.idtoEqv.phi y y' (eqPair q').2 = ℬ.idtoEqv.phi y y' q := rfl
      rw [ha, hb]
    have hua := hAB.ua_idtoEqv (a, y) (a, y') q'
    rw [hprodId] at hua
    exact congrArg (fun r ↦ (eqPair r).2) hua
  idtoEqv_ua y y' e := by
    let e' : (𝒜.prod ℬ).Rel (a, y) (a, y') :=
      prodT (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) (a, y) (a, y') (𝒜.eqv a) e
    let r : (a, y) ⟶ (a, y') := hAB.ua (a, y) (a, y') e'
    have h1 := hAB.idtoEqv_ua (a, y) (a, y') e'
    have h2 :
        hAB.idtoEqv.phi (a, y) (a, y') r =
          prodT (𝒮₁ := 𝒜.toSetoid₁) (𝒮₂ := ℬ.toSetoid₁) (a, y) (a, y')
            (𝒜.idtoEqv.phi a a (eqPair r).1) (ℬ.idtoEqv.phi y y' (eqPair r).2) := by
      rw [hAB.idtoEqv_phi_eq,
        ← Typoid.prodIdtoEqv_phi_eq_idtoEqv 𝒜 ℬ 𝒜.idtoEqv 𝒜.idtoEqv_isStrict
            ℬ.idtoEqv ℬ.idtoEqv_isStrict,
        Typoid.prodIdtoEqv_phi]
    rw [h2] at h1
    exact h1.2

end IsUnivalent

end Papers.arxiv_2205_06651
