module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Winter, "Poset Ramsey number
   $R(P,Q_n)$. I. Complete multipartite posets", arXiv:2204.03010,
   https://arxiv.org/abs/2204.03010. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.GluedOrdinalSum
public import Papers.arxiv_2204_03010.Defs

/-!
# Alternating Multipartite Auxiliary Posets

This module defines the alternating $(2\ell + 1)$-partite auxiliary posets
$K_{1, T, 1, T, \dots, 1, T, 1}$ used in the poset-gluing upper bound in Christian Winter,
*Poset Ramsey number $R(P, Q_n)$. I. Complete multipartite posets* (`arXiv:2204.03010v1`),
together with their bounded-order structure, embedding of arbitrary complete $\ell$-partite posets
with layer sizes at most $T$, identification with $D_T$ at $\ell = 1$, and recursive glued
ordinal-sum decomposition $D_T \between K_{1, T, \dots, 1, T, 1} \simeq_o
K_{1, T, 1, T, \dots, 1, T, 1}$.

## Main declarations

- `Papers.arxiv_2204_03010.altMultipartiteSizes`,
  `Papers.arxiv_2204_03010.AltMultipartitePoset`: layer-size profile and alternating
  $(2\ell + 1)$-partite poset $K_{1, T, 1, T, \dots, 1, T, 1}$.
- `Papers.arxiv_2204_03010.AltMultipartitePoset.orderIsoCompleteMultipartite`,
  `Papers.arxiv_2204_03010.AltMultipartitePoset.orderIsoDiamondPoset`: tautological
  identification with `CompleteMultipartitePoset` and the $\ell = 1$ isomorphism with
  `Order.DiamondPoset T`.
- `Papers.arxiv_2204_03010.CompleteMultipartitePoset.toAltMultipartitePoset`: induced-subposet
  embedding of `CompleteMultipartitePoset t` into `AltMultipartitePoset ℓ T` when `∀ i, t i ≤ T`.
- `Papers.arxiv_2204_03010.AltMultipartitePoset.ordinalSumOrderIso`: recursive glued
  ordinal-sum order isomorphism
  `OrdinalSum (DiamondPoset T) (AltMultipartitePoset ℓ T) ≃o AltMultipartitePoset (ℓ + 1) T`.

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_03010

open Order

/-! ### Alternating `(2 * ℓ + 1)`-Partite Auxiliary Poset -/

section AltMultipartite

/-- Layer sizes `(1, T, 1, T, …, 1, T, 1)` of the alternating `(2 * ℓ + 1)`-partite auxiliary poset
$K_{1, T, 1, T, \dots, 1, T, 1}$: singleton layers at even indices and `T`-element layers at odd
indices. -/
def altMultipartiteSizes (ℓ T : ℕ) : Fin (2 * ℓ + 1) → ℕ :=
  fun k ↦ if k.val % 2 = 0 then 1 else T

theorem altMultipartiteSizes_def (ℓ T : ℕ) (k : Fin (2 * ℓ + 1)) :
    altMultipartiteSizes ℓ T k = if k.val % 2 = 0 then 1 else T := by rfl
@[simp, grind =] theorem altMultipartiteSizes_of_mod_two_eq_zero {ℓ T : ℕ} {k : Fin (2 * ℓ + 1)}
    (hk : k.val % 2 = 0) : altMultipartiteSizes ℓ T k = 1 := by simp [altMultipartiteSizes, hk]
@[simp, grind =] theorem altMultipartiteSizes_of_mod_two_eq_one {ℓ T : ℕ} {k : Fin (2 * ℓ + 1)}
    (hk : k.val % 2 = 1) : altMultipartiteSizes ℓ T k = T := by
  have hne : k.val % 2 ≠ 0 := by omega
  simp [altMultipartiteSizes, hne]
@[simp] theorem altMultipartiteSizes_zero (ℓ T : ℕ) : altMultipartiteSizes ℓ T 0 = 1 := by rfl
theorem altMultipartiteSizes_last (ℓ T : ℕ) :
    altMultipartiteSizes ℓ T (Fin.last (2 * ℓ)) = 1 :=
  altMultipartiteSizes_of_mod_two_eq_zero (by simp)

/-- Alternating `(2 * ℓ + 1)`-partite auxiliary poset $K_{1, T, 1, T, \dots, 1, T, 1}$ with
singleton even layers and `T`-element odd layers. -/
@[expose] def AltMultipartitePoset (ℓ T : ℕ) : Type :=
  CompleteMultipartitePoset (altMultipartiteSizes ℓ T)

namespace AltMultipartitePoset

/-- Partial order on `AltMultipartitePoset ℓ T`. -/
instance instPartialOrder (ℓ T : ℕ) : PartialOrder (AltMultipartitePoset ℓ T) :=
  inferInstanceAs (PartialOrder (CompleteMultipartitePoset (altMultipartiteSizes ℓ T)))
/-- Decidable equality on `AltMultipartitePoset ℓ T`. -/
instance instDecidableEq (ℓ T : ℕ) : DecidableEq (AltMultipartitePoset ℓ T) :=
  inferInstanceAs (DecidableEq (CompleteMultipartitePoset (altMultipartiteSizes ℓ T)))
/-- Decidable `(· ≤ ·)` on `AltMultipartitePoset ℓ T`. -/
instance instDecidableLE (ℓ T : ℕ) : DecidableLE (AltMultipartitePoset ℓ T) :=
  inferInstanceAs (DecidableLE (CompleteMultipartitePoset (altMultipartiteSizes ℓ T)))
/-- Decidable `(· < ·)` on `AltMultipartitePoset ℓ T`. -/
instance instDecidableLT (ℓ T : ℕ) : DecidableLT (AltMultipartitePoset ℓ T) :=
  inferInstanceAs (DecidableLT (CompleteMultipartitePoset (altMultipartiteSizes ℓ T)))
/-- `Fintype` instance on `AltMultipartitePoset ℓ T`. -/
instance instFintype (ℓ T : ℕ) : Fintype (AltMultipartitePoset ℓ T) :=
  inferInstanceAs (Fintype (CompleteMultipartitePoset (altMultipartiteSizes ℓ T)))
/-- `Finite` instance on `AltMultipartitePoset ℓ T`. -/
instance instFinite (ℓ T : ℕ) : Finite (AltMultipartitePoset ℓ T) :=
  inferInstanceAs (Finite (CompleteMultipartitePoset (altMultipartiteSizes ℓ T)))

/-- Order characterization on `AltMultipartitePoset ℓ T` in terms of `layer`. -/
theorem le_iff {ℓ T : ℕ} {x y : AltMultipartitePoset ℓ T} :
    x ≤ y ↔ x = y ∨ x.layer < y.layer := CompleteMultipartitePoset.le_iff
/-- Strict-order characterization on `AltMultipartitePoset ℓ T` in terms of `layer`. -/
theorem lt_iff {ℓ T : ℕ} {x y : AltMultipartitePoset ℓ T} :
    x < y ↔ x.layer < y.layer := CompleteMultipartitePoset.lt_iff
/-- Equality of vertices in `AltMultipartitePoset ℓ T` from layer and index-value equalities. -/
theorem ext_layer_idx {ℓ T : ℕ} {x y : AltMultipartitePoset ℓ T}
    (hl : x.layer = y.layer) (hi : x.idx.val = y.idx.val) : x = y :=
  CompleteMultipartitePoset.ext_layer_idx hl hi
/-- Equality of vertices in `AltMultipartitePoset ℓ T` from `ℕ`-valued layer and index equalities.
-/
theorem ext_val {ℓ T : ℕ} {x y : AltMultipartitePoset ℓ T}
    (hl : x.layer.val = y.layer.val) (hi : x.idx.val = y.idx.val) : x = y :=
  CompleteMultipartitePoset.ext_val hl hi

/-- Unique bottom element on layer `0` of `AltMultipartitePoset ℓ T`. -/
instance instOrderBot (ℓ T : ℕ) : OrderBot (AltMultipartitePoset ℓ T) where
  bot := (⟨0, ⟨0, by simp⟩⟩ : CompleteMultipartitePoset (altMultipartiteSizes ℓ T))
  bot_le x := by
    let b : AltMultipartitePoset ℓ T := ⟨0, ⟨0, by simp⟩⟩
    change b ≤ x
    rw [le_iff]
    by_cases hk : x.layer = 0
    · exact Or.inl (ext_layer_idx hk.symm
        (Nat.lt_one_iff.mp (x.idx.isLt.trans_eq (by simp [hk]))).symm)
    · exact Or.inr (Fin.pos_iff_ne_zero.mpr hk)

/-- Unique top element on layer `2 * ℓ` of `AltMultipartitePoset ℓ T`. -/
instance instOrderTop (ℓ T : ℕ) : OrderTop (AltMultipartitePoset ℓ T) where
  top := (⟨Fin.last (2 * ℓ), ⟨0, by simp⟩⟩ : CompleteMultipartitePoset (altMultipartiteSizes ℓ T))
  le_top x := by
    let topV : AltMultipartitePoset ℓ T := ⟨Fin.last (2 * ℓ), ⟨0, by simp⟩⟩
    change x ≤ topV
    rw [le_iff]
    by_cases hk : x.layer = Fin.last (2 * ℓ)
    · exact Or.inl (ext_layer_idx hk (Nat.lt_one_iff.mp (x.idx.isLt.trans_eq (by simp [hk]))))
    · exact Or.inr (lt_of_le_of_ne (Fin.le_last x.layer) hk)

/-- Bounded order on `AltMultipartitePoset ℓ T`. -/
instance instBoundedOrder (ℓ T : ℕ) : BoundedOrder (AltMultipartitePoset ℓ T) where
  __ := instOrderBot ℓ T
  __ := instOrderTop ℓ T

/-- Tautological order isomorphism identifying `AltMultipartitePoset ℓ T` with
`CompleteMultipartitePoset (altMultipartiteSizes ℓ T)`. -/
def orderIsoCompleteMultipartite (ℓ T : ℕ) :
    AltMultipartitePoset ℓ T ≃o CompleteMultipartitePoset (altMultipartiteSizes ℓ T) :=
  OrderIso.refl (CompleteMultipartitePoset (altMultipartiteSizes ℓ T))

@[simp] theorem bot_layer (ℓ T : ℕ) :
    ((⊥ : AltMultipartitePoset ℓ T) : CompleteMultipartitePoset _).layer = 0 := by rfl
@[simp] theorem top_layer (ℓ T : ℕ) :
    ((⊤ : AltMultipartitePoset ℓ T) : CompleteMultipartitePoset _).layer = Fin.last (2 * ℓ) := by
  rfl

/-- Middle-layer vertex `j : Fin T` of `AltMultipartitePoset 1 T`. -/
def midOne {T : ℕ} (j : Fin T) : AltMultipartitePoset 1 T :=
  ⟨1, ⟨j.val, j.isLt.trans_eq (by simp [altMultipartiteSizes])⟩⟩

/-- Canonical bijection between `AltMultipartitePoset 1 T` and `DiamondPoset T`. -/
def equivDiamondPoset (T : ℕ) : AltMultipartitePoset 1 T ≃ DiamondPoset T where
  toFun x :=
    if h0 : x.layer.val = 0 then .bot
    else if h1 : x.layer.val = 1 then
      .mid ⟨x.idx.val, x.idx.isLt.trans_eq (altMultipartiteSizes_of_mod_two_eq_one (by omega))⟩
    else .top
  invFun | .bot => ⊥ | .mid j => midOne j | .top => ⊤
  left_inv x := by
    by_cases h0 : x.layer.val = 0
    · simp only [h0, ↓reduceDIte]
      exact ext_val h0.symm (Nat.lt_one_iff.mp (x.idx.isLt.trans_eq
        (altMultipartiteSizes_of_mod_two_eq_zero (by omega)))).symm
    · by_cases h1 : x.layer.val = 1
      · simp only [h1, ↓reduceDIte]; exact ext_val h1.symm rfl
      · have h2 : x.layer.val = 2 := by have := x.layer.isLt; omega
        simp only [h0, h1, ↓reduceDIte]
        exact ext_val h2.symm (Nat.lt_one_iff.mp (x.idx.isLt.trans_eq
          (altMultipartiteSizes_of_mod_two_eq_zero (by omega)))).symm
  right_inv y := by cases y <;> rfl

/-- Canonical order isomorphism `AltMultipartitePoset 1 T ≃o DiamondPoset T` witnessing that at
`ℓ = 1`, the alternating `3`-partite poset $K_{1, T, 1}$ is the `T`-diamond poset $D_T$. -/
def orderIsoDiamondPoset (T : ℕ) : AltMultipartitePoset 1 T ≃o DiamondPoset T where
  toEquiv := equivDiamondPoset T
  map_rel_iff' := by
    suffices ∀ b₁ b₂, b₁ ≤ b₂ ↔ (equivDiamondPoset T).symm b₁ ≤ (equivDiamondPoset T).symm b₂ by
      intro x y; rw [this, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    intro b₁ b₂; cases b₁ <;> cases b₂
    · exact iff_of_true le_rfl le_rfl
    · exact iff_of_true (DiamondPoset.bot_le_ctor _) bot_le
    · exact iff_of_true (DiamondPoset.bot_le_ctor _) bot_le
    · refine iff_of_false (DiamondPoset.not_mid_le_bot _) ?_
      change ¬ midOne _ ≤ ⊥; rw [le_bot_iff]
      intro h
      exact absurd (congrArg CompleteMultipartitePoset.layer h) (show (1 : Fin 3) ≠ 0 by decide)
    · rw [DiamondPoset.mid_le_mid_iff]
      rename_i j₁ j₂; change j₁ = j₂ ↔ midOne j₁ ≤ midOne j₂; rw [le_iff]
      exact ⟨fun h ↦ Or.inl (congrArg midOne h), fun h ↦ h.elim (fun heq ↦ Fin.ext
        (congrArg (fun z : AltMultipartitePoset 1 T ↦ z.idx.val) heq))
        (fun hlt ↦ (lt_irrefl (1 : Fin 3) hlt).elim)⟩
    · exact iff_of_true (DiamondPoset.le_top_ctor _) le_top
    · refine iff_of_false (DiamondPoset.not_top_le_bot T) ?_
      change ¬ (⊤ : AltMultipartitePoset 1 T) ≤ ⊥; rw [le_bot_iff]
      intro h
      exact absurd (congrArg CompleteMultipartitePoset.layer h) (show (2 : Fin 3) ≠ 0 by decide)
    · refine iff_of_false (DiamondPoset.not_top_le_mid _) ?_
      rename_i j₂; change ¬ (⊤ : AltMultipartitePoset 1 T) ≤ midOne j₂
      rw [le_iff]; rintro (heq | hlt)
      exacts [absurd (congrArg CompleteMultipartitePoset.layer heq)
        (show (2 : Fin 3) ≠ 1 by decide), absurd hlt (show ¬ (2 : Fin 3) < 1 by decide)]
    · exact iff_of_true le_rfl le_rfl

@[grind =] theorem orderIsoDiamondPoset_bot (T : ℕ) :
    orderIsoDiamondPoset T ⊥ = .bot := by rfl
@[grind =] theorem orderIsoDiamondPoset_top (T : ℕ) :
    orderIsoDiamondPoset T ⊤ = .top := by rfl
@[simp, grind =] theorem orderIsoDiamondPoset_symm_bot (T : ℕ) :
    (orderIsoDiamondPoset T).symm .bot = ⊥ := by rfl
@[simp, grind =] theorem orderIsoDiamondPoset_symm_top (T : ℕ) :
    (orderIsoDiamondPoset T).symm .top = ⊤ := by rfl

end AltMultipartitePoset

/-- Canonical induced-subposet order embedding of `CompleteMultipartitePoset t` into
`AltMultipartitePoset ℓ T` when `∀ i, t i ≤ T`, sending layer `i : Fin ℓ` to odd layer
`2 * i + 1 : Fin (2 * ℓ + 1)`. -/
def CompleteMultipartitePoset.toAltMultipartitePoset {ℓ T : ℕ} {t : Fin ℓ → ℕ}
    (ht : ∀ i, t i ≤ T) : CompleteMultipartitePoset t ↪o AltMultipartitePoset ℓ T :=
  let g : Fin ℓ ↪o Fin (2 * ℓ + 1) :=
    OrderEmbedding.ofStrictMono (fun i ↦ ⟨2 * i.val + 1, by omega⟩)
      (fun i j hij ↦ Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; dsimp; omega))
  CompleteMultipartitePoset.mapLayers g fun i ↦ by
    have hg : (g i).val = 2 * i.val + 1 := rfl
    rw [altMultipartiteSizes_of_mod_two_eq_one (by rw [hg]; omega)]
    exact ht i

@[simp, grind =] theorem CompleteMultipartitePoset.toAltMultipartitePoset_layer
    {ℓ T : ℕ} {t : Fin ℓ → ℕ} (ht : ∀ i, t i ≤ T) (x : CompleteMultipartitePoset t) :
    ((x.toAltMultipartitePoset ht : AltMultipartitePoset ℓ T) :
      CompleteMultipartitePoset _).layer = ⟨2 * x.layer.val + 1, by omega⟩ := by
  erw [CompleteMultipartitePoset.mapLayers_apply]; rfl

@[simp, grind =] theorem CompleteMultipartitePoset.toAltMultipartitePoset_idx_val
    {ℓ T : ℕ} {t : Fin ℓ → ℕ} (ht : ∀ i, t i ≤ T) (x : CompleteMultipartitePoset t) :
    ((x.toAltMultipartitePoset ht : AltMultipartitePoset ℓ T) :
      CompleteMultipartitePoset _).idx.val = x.idx.val := by
  erw [CompleteMultipartitePoset.mapLayers_apply]; rfl

namespace AltMultipartitePoset

/-- Embedding `DiamondPoset T` onto layers `0, 1, 2` of `AltMultipartitePoset (ℓ + 1) T`. -/
def diamondLowerMap (ℓ T : ℕ) : DiamondPoset T → AltMultipartitePoset (ℓ + 1) T
  | .bot => ⊥
  | .mid j => ⟨⟨1, by omega⟩, ⟨j.val, j.isLt.trans_eq
      (altMultipartiteSizes_of_mod_two_eq_one (k := ⟨1, by omega⟩)
        (by change 1 % 2 = 1; rfl)).symm⟩⟩
  | .top => ⟨⟨2, by omega⟩, ⟨0, Nat.zero_lt_one.trans_eq
      (altMultipartiteSizes_of_mod_two_eq_zero (k := ⟨2, by omega⟩)
        (by change 2 % 2 = 0; rfl)).symm⟩⟩

/-- Shifting `AltMultipartitePoset ℓ T` upward by `+ 2` layers into
`AltMultipartitePoset (ℓ + 1) T`. -/
def shiftAddTwo (ℓ T : ℕ) (y : AltMultipartitePoset ℓ T) : AltMultipartitePoset (ℓ + 1) T :=
  ⟨⟨y.layer.val + 2, by have := y.layer.isLt; omega⟩,
    ⟨y.idx.val, by
      have hpar : (y.layer.val + 2) % 2 = y.layer.val % 2 := Nat.add_mod_right y.layer.val 2
      have hsz : altMultipartiteSizes (ℓ + 1) T ⟨y.layer.val + 2, by have := y.layer.isLt; omega⟩ =
          altMultipartiteSizes ℓ T y.layer := by simp only [altMultipartiteSizes, hpar]
      exact y.idx.isLt.trans_eq hsz.symm⟩⟩

private lemma diamondLowerMap_top_eq_shiftAddTwo_bot (ℓ T : ℕ) :
    diamondLowerMap ℓ T .top = shiftAddTwo ℓ T ⊥ := rfl

/-- Forward map of `AltMultipartitePoset.ordinalSumOrderIso`. -/
def ordinalSumToFun (ℓ T : ℕ) :
    OrdinalSum (DiamondPoset T) (AltMultipartitePoset ℓ T) → AltMultipartitePoset (ℓ + 1) T :=
  Quotient.lift
    (fun s ↦ match s with
      | Sum.inl d => diamondLowerMap ℓ T d
      | Sum.inr y => shiftAddTwo ℓ T y)
    (by
      rintro (d₁ | y₁) (d₂ | y₂) h
      · simp only [OrdinalSum.glueSetoid_rel, OrdinalSum.glueRel_inl_inl] at h
        exact congrArg (diamondLowerMap ℓ T) h
      · simp only [OrdinalSum.glueSetoid_rel, OrdinalSum.glueRel_inl_inr] at h
        obtain ⟨rfl, rfl⟩ := h; exact diamondLowerMap_top_eq_shiftAddTwo_bot ℓ T
      · simp only [OrdinalSum.glueSetoid_rel, OrdinalSum.glueRel_inr_inl] at h
        obtain ⟨rfl, rfl⟩ := h; exact (diamondLowerMap_top_eq_shiftAddTwo_bot ℓ T).symm
      · simp only [OrdinalSum.glueSetoid_rel, OrdinalSum.glueRel_inr_inr] at h
        exact congrArg (shiftAddTwo ℓ T) h)

/-- Inverse map of `AltMultipartitePoset.ordinalSumOrderIso`. -/
def ordinalSumInvFun (ℓ T : ℕ) (z : AltMultipartitePoset (ℓ + 1) T) :
    OrdinalSum (DiamondPoset T) (AltMultipartitePoset ℓ T) :=
  if hk0 : z.layer.val = 0 then
    OrdinalSum.inl .bot
  else if hk1 : z.layer.val = 1 then
    OrdinalSum.inl (.mid ⟨z.idx.val,
      z.idx.isLt.trans_eq (altMultipartiteSizes_of_mod_two_eq_one (by omega))⟩)
  else
    OrdinalSum.inr (⟨⟨z.layer.val - 2, by have := z.layer.isLt; omega⟩,
      ⟨z.idx.val, by
        have hpar : (z.layer.val - 2) % 2 = z.layer.val % 2 := by omega
        have hsz : altMultipartiteSizes ℓ T ⟨z.layer.val - 2, by have := z.layer.isLt; omega⟩ =
            altMultipartiteSizes (ℓ + 1) T z.layer := by simp only [altMultipartiteSizes, hpar]
        exact z.idx.isLt.trans_eq hsz.symm⟩⟩ : AltMultipartitePoset ℓ T)

private lemma shiftAddTwo_le_iff {ℓ T : ℕ} {y₁ y₂ : AltMultipartitePoset ℓ T} :
    shiftAddTwo ℓ T y₁ ≤ shiftAddTwo ℓ T y₂ ↔ y₁ ≤ y₂ := by
  rw [le_iff, le_iff]
  constructor
  · rintro (heq | hlt)
    · left
      have hv := congrArg (fun x : AltMultipartitePoset (ℓ + 1) T ↦ x.layer.val) heq
      have hi := congrArg (fun x : AltMultipartitePoset (ℓ + 1) T ↦ x.idx.val) heq
      dsimp [shiftAddTwo] at hv hi
      exact ext_val (by omega) hi
    · right
      have hlt' := Fin.lt_def.mp hlt
      dsimp [shiftAddTwo] at hlt'
      exact Fin.lt_def.mpr (by omega)
  · rintro (rfl | hlt)
    · exact Or.inl rfl
    · right
      have hlt' := Fin.lt_def.mp hlt
      exact Fin.lt_def.mpr (by dsimp [shiftAddTwo]; omega)

/-- Canonical bijection between `OrdinalSum (DiamondPoset T) (AltMultipartitePoset ℓ T)` and
`AltMultipartitePoset (ℓ + 1) T`. -/
def ordinalSumEquiv (ℓ T : ℕ) :
    OrdinalSum (DiamondPoset T) (AltMultipartitePoset ℓ T) ≃ AltMultipartitePoset (ℓ + 1) T where
  toFun := ordinalSumToFun ℓ T
  invFun := ordinalSumInvFun ℓ T
  left_inv u := by
    rcases OrdinalSum.eq_inl_or_eq_inr u with ⟨d, rfl⟩ | ⟨y, rfl⟩
    · cases d with
      | bot => rfl
      | mid _ => rfl
      | top => exact OrdinalSum.inl_top_eq_inr_bot.symm
    · have hne0 : y.layer.val + 2 ≠ 0 := by omega
      have hne1 : y.layer.val + 2 ≠ 1 := by omega
      have hsub : y.layer.val + 2 - 2 = y.layer.val := by omega
      change ordinalSumInvFun ℓ T (shiftAddTwo ℓ T y) = OrdinalSum.inr y
      simp only [ordinalSumInvFun, shiftAddTwo, hne0, hne1, ↓reduceDIte]
      exact congrArg OrdinalSum.inr (ext_val hsub rfl)
  right_inv z := by
    by_cases hk0 : z.layer.val = 0
    · simp only [ordinalSumInvFun, hk0, ↓reduceDIte]
      exact ext_val hk0.symm (Nat.lt_one_iff.mp (z.idx.isLt.trans_eq
        (altMultipartiteSizes_of_mod_two_eq_zero (by omega)))).symm
    · by_cases hk1 : z.layer.val = 1
      · simp only [ordinalSumInvFun, hk1, ↓reduceDIte]; exact ext_val hk1.symm rfl
      · simp only [ordinalSumInvFun, hk0, hk1, ↓reduceDIte]
        exact ext_val (by change z.layer.val - 2 + 2 = z.layer.val; omega) rfl

/-- Canonical glued ordinal-sum order isomorphism
`OrdinalSum (DiamondPoset T) (AltMultipartitePoset ℓ T) ≃o AltMultipartitePoset (ℓ + 1) T`
witnessing $D_T \between K_{1, T, \dots, 1, T, 1} \simeq_o K_{1, T, 1, T, \dots, 1, T, 1}$ by
identifying `DiamondPoset.top` on layer `2` with `⊥ : AltMultipartitePoset ℓ T` on layer `2`. -/
def ordinalSumOrderIso (ℓ T : ℕ) :
    OrdinalSum (DiamondPoset T) (AltMultipartitePoset ℓ T) ≃o AltMultipartitePoset (ℓ + 1) T where
  toEquiv := ordinalSumEquiv ℓ T
  map_rel_iff' {u₁ u₂} := by
    rcases OrdinalSum.eq_inl_or_eq_inr u₁ with ⟨d₁, rfl⟩ | ⟨y₁, rfl⟩ <;>
      rcases OrdinalSum.eq_inl_or_eq_inr u₂ with ⟨d₂, rfl⟩ | ⟨y₂, rfl⟩
    · change diamondLowerMap ℓ T d₁ ≤ diamondLowerMap ℓ T d₂ ↔
        OrdinalSum.inl d₁ ≤ OrdinalSum.inl d₂
      rw [OrdinalSum.inl_le_inl]
      cases d₁ <;> cases d₂
      · exact iff_of_true le_rfl le_rfl
      · exact iff_of_true bot_le (DiamondPoset.bot_le_ctor _)
      · exact iff_of_true bot_le (DiamondPoset.bot_le_ctor _)
      · refine iff_of_false ?_ (DiamondPoset.not_mid_le_bot _)
        rw [le_iff]; rintro (heq | hlt)
        · have hv := congrArg (fun x : AltMultipartitePoset (ℓ + 1) T ↦ x.layer.val) heq
          change 1 = 0 at hv; omega
        · have hv := Fin.lt_def.mp hlt; change 1 < 0 at hv; omega
      · rw [DiamondPoset.mid_le_mid_iff, le_iff]
        refine ⟨fun h ↦ h.elim (fun heq ↦ Fin.ext
          (congrArg (fun x : AltMultipartitePoset (ℓ + 1) T ↦ x.idx.val) heq))
          (fun hlt ↦ absurd (Fin.lt_def.mp hlt) (lt_irrefl 1)),
          fun h ↦ Or.inl (congrArg (fun j ↦ diamondLowerMap ℓ T (.mid j)) h)⟩
      · refine iff_of_true ?_ (DiamondPoset.le_top_ctor _)
        exact le_iff.mpr (Or.inr (Fin.lt_def.mpr (by change 1 < 2; omega)))
      · refine iff_of_false ?_ (DiamondPoset.not_top_le_bot T)
        rw [le_iff]; rintro (heq | hlt)
        · have hv := congrArg (fun x : AltMultipartitePoset (ℓ + 1) T ↦ x.layer.val) heq
          change 2 = 0 at hv; omega
        · have hv := Fin.lt_def.mp hlt; change 2 < 0 at hv; omega
      · refine iff_of_false ?_ (DiamondPoset.not_top_le_mid _)
        rw [le_iff]; rintro (heq | hlt)
        · have hv := congrArg (fun x : AltMultipartitePoset (ℓ + 1) T ↦ x.layer.val) heq
          change 2 = 1 at hv; omega
        · have hv := Fin.lt_def.mp hlt; change 2 < 1 at hv; omega
      · exact iff_of_true le_rfl le_rfl
    · change diamondLowerMap ℓ T d₁ ≤ shiftAddTwo ℓ T y₂ ↔
        OrdinalSum.inl d₁ ≤ OrdinalSum.inr y₂
      refine iff_of_true ?_ (OrdinalSum.inl_le_inr d₁ y₂)
      cases d₁ with
      | bot => exact bot_le
      | mid _ =>
        exact le_iff.mpr (Or.inr (Fin.lt_def.mpr (by change 1 < y₂.layer.val + 2; omega)))
      | top =>
        rw [diamondLowerMap_top_eq_shiftAddTwo_bot]
        exact shiftAddTwo_le_iff.mpr bot_le
    · change shiftAddTwo ℓ T y₁ ≤ diamondLowerMap ℓ T d₂ ↔
        OrdinalSum.inr y₁ ≤ OrdinalSum.inl d₂
      rw [OrdinalSum.inr_le_inl_iff]
      cases d₂ with
      | bot =>
        refine iff_of_false ?_ (fun h ↦ by cases h.2)
        rw [le_iff]; rintro (heq | hlt)
        · have hv := congrArg (fun x : AltMultipartitePoset (ℓ + 1) T ↦ x.layer.val) heq
          change y₁.layer.val + 2 = 0 at hv; omega
        · have hv := Fin.lt_def.mp hlt; change y₁.layer.val + 2 < 0 at hv; omega
      | mid _ =>
        refine iff_of_false ?_ (fun h ↦ by cases h.2)
        rw [le_iff]; rintro (heq | hlt)
        · have hv := congrArg (fun x : AltMultipartitePoset (ℓ + 1) T ↦ x.layer.val) heq
          change y₁.layer.val + 2 = 1 at hv; omega
        · have hv := Fin.lt_def.mp hlt; change y₁.layer.val + 2 < 1 at hv; omega
      | top =>
        rw [diamondLowerMap_top_eq_shiftAddTwo_bot, shiftAddTwo_le_iff]
        exact le_bot_iff.trans ⟨fun h ↦ ⟨h, rfl⟩, And.left⟩
    · change shiftAddTwo ℓ T y₁ ≤ shiftAddTwo ℓ T y₂ ↔
        OrdinalSum.inr y₁ ≤ OrdinalSum.inr y₂
      exact shiftAddTwo_le_iff.trans OrdinalSum.inr_le_inr.symm

@[simp, grind =] theorem ordinalSumOrderIso_inl_bot (ℓ T : ℕ) :
    ordinalSumOrderIso ℓ T (OrdinalSum.inl .bot) = ⊥ := by rfl
@[simp, grind =] theorem ordinalSumOrderIso_inr_top (ℓ T : ℕ) :
    ordinalSumOrderIso ℓ T (OrdinalSum.inr ⊤) = ⊤ :=
  ext_val (by change 2 * ℓ + 2 = 2 * (ℓ + 1); omega) rfl
@[grind =] theorem ordinalSumOrderIso_symm_bot (ℓ T : ℕ) :
    (ordinalSumOrderIso ℓ T).symm ⊥ = OrdinalSum.inl .bot := by rfl
@[grind =] theorem ordinalSumOrderIso_symm_top (ℓ T : ℕ) :
    (ordinalSumOrderIso ℓ T).symm ⊤ = OrdinalSum.inr ⊤ :=
  (ordinalSumOrderIso ℓ T).symm_apply_eq.mpr (ordinalSumOrderIso_inr_top ℓ T).symm

end AltMultipartitePoset

end AltMultipartite

end Papers.arxiv_2204_03010
