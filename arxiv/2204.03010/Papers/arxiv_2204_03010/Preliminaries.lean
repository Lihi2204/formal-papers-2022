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

public import PaperLib.Combinatorics.Ramsey.PosetGluing

/-!
# Preliminaries on Prefix Chains and Unique-Extremal Poset Gluing

Preliminary machinery on prefix-chain embeddings and unique-extremal poset gluing for Christian
Winter, *Poset Ramsey number $R(P, Q_n)$. I. Complete multipartite posets* (`arXiv:2204.03010v1`):

1. **Bundled prefix-chain embeddings and the red-cube vs blue-chain dichotomy (Section 2.1,
   Lemma 4)**: bundled prefix chains (`Papers.arxiv_2204_03010.prefixChainOrderEmbedding`) and
   the red-$Q_n$ versus blue-prefix-chain dichotomy
   (`Papers.arxiv_2204_03010.exists_red_cube_or_blue_prefixChainEmbedding`).
2. **Unique-extremal poset gluing and poset Ramsey gluing bounds (Section 2.2, Lemma 5,
   Corollary 6)**: unique maximal/minimal element extractors
   (`Papers.arxiv_2204_03010.uniqueMaximalElem`, `Papers.arxiv_2204_03010.uniqueMinimalElem`),
   unique-extremal poset gluing $P_1 \between P_2$
   (`Papers.arxiv_2204_03010.GluedUniqueExtremalPoset`), its five-case strict-order
   characterization (`Papers.arxiv_2204_03010.GluedUniqueExtremalPoset.lt_iff_cases`), and the
   recursive and submultiplicative poset Ramsey gluing bounds
   (`Papers.arxiv_2204_03010.posetRamsey₂_gluedUniqueExtremalPoset_le`,
   `Papers.arxiv_2204_03010.posetRamsey₂_gluedUniqueExtremalPoset_le_mul`).

## Main declarations

- `Papers.arxiv_2204_03010.prefixChainOrderEmbedding`,
  `Papers.arxiv_2204_03010.exists_red_cube_or_blue_prefixChainEmbedding`.
- `Papers.arxiv_2204_03010.uniqueMaximalElem`, `Papers.arxiv_2204_03010.uniqueMinimalElem`,
  `Papers.arxiv_2204_03010.orderTopOfUniqueMaximal`,
  `Papers.arxiv_2204_03010.orderBotOfUniqueMinimal`,
  `Papers.arxiv_2204_03010.GluedUniqueExtremalPoset`,
  `Papers.arxiv_2204_03010.GluedUniqueExtremalPoset.lt_iff_cases`,
  `Papers.arxiv_2204_03010.GluedUniqueExtremalPoset.orderIsoOrdinalSum`,
  `Papers.arxiv_2204_03010.posetRamsey₂_gluedUniqueExtremalPoset_le`,
  `Papers.arxiv_2204_03010.posetRamsey₂_gluedUniqueExtremalPoset_le_mul`.
- `Papers.arxiv_2204_03010.gluedUniqueExtremalPoset_diamond_two_witness`,
  `Papers.arxiv_2204_03010.gluedUniqueExtremalPoset_fin_three_fin_two_witness`.

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_03010

open Order

/-! ### 1. Bundled Prefix-Chain Embedding and Red-Cube vs Blue-Chain Dichotomy -/

section PrefixChainEmbedding

variable {α : Type*} [DecidableEq α] {X Y : Finset α} {k : ℕ}

/-- Bundled `(k + 1)`-element prefix-chain order embedding `Fin (k + 1) ↪o Set.Iic (X ∪ Y)`
associated to disjoint `X, Y : Finset α`, a linear ordering `π : Fin k ≃ {y : α // y ∈ Y}`, and a
monotone sequence `Xs : Fin (k + 1) → Set.Iic X`. -/
def prefixChainOrderEmbedding (hXY : Disjoint X Y) (π : Fin k ≃ {y : α // y ∈ Y})
    (Xs : Fin (k + 1) → Set.Iic X) (hmono : Monotone Xs) : Fin (k + 1) ↪o Set.Iic (X ∪ Y) :=
  OrderEmbedding.ofMapLEIff
    (fun i ↦ (finsetIicProdOrderIso hXY).symm
      (Xs i, ⟨prefixFinset π i, Set.mem_Iic.mpr (prefixFinset_subset π i)⟩))
    fun i₁ i₂ ↦ by
      rw [(finsetIicProdOrderIso hXY).symm.map_rel_iff, Prod.mk_le_mk]
      change Xs i₁ ≤ Xs i₂ ∧ prefixFinset π i₁ ≤ prefixFinset π i₂ ↔ i₁ ≤ i₂
      rw [(prefixFinset_strictMono π).le_iff_le]
      exact ⟨And.right, fun h ↦ ⟨hmono h, h⟩⟩

theorem prefixChainOrderEmbedding_def (hXY : Disjoint X Y) (π : Fin k ≃ {y : α // y ∈ Y})
    (Xs : Fin (k + 1) → Set.Iic X) (hmono : Monotone Xs) :
    ⇑(prefixChainOrderEmbedding hXY π Xs hmono) =
      fun i ↦ (finsetIicProdOrderIso hXY).symm
        (Xs i, ⟨prefixFinset π i, Set.mem_Iic.mpr (prefixFinset_subset π i)⟩) := by rfl

@[simp, grind =] theorem prefixChainOrderEmbedding_apply (hXY : Disjoint X Y)
    (π : Fin k ≃ {y : α // y ∈ Y}) (Xs : Fin (k + 1) → Set.Iic X) (hmono : Monotone Xs)
    (i : Fin (k + 1)) :
    prefixChainOrderEmbedding hXY π Xs hmono i =
      (finsetIicProdOrderIso hXY).symm
        (Xs i, ⟨prefixFinset π i, Set.mem_Iic.mpr (prefixFinset_subset π i)⟩) := by rfl

@[grind =] theorem val_prefixChainOrderEmbedding_apply (hXY : Disjoint X Y)
    (π : Fin k ≃ {y : α // y ∈ Y}) (Xs : Fin (k + 1) → Set.Iic X) (hmono : Monotone Xs)
    (i : Fin (k + 1)) :
    (prefixChainOrderEmbedding hXY π Xs hmono i).1 = (Xs i).1 ∪ prefixFinset π i := by rfl

/-- Red-cube versus blue-prefix-chain dichotomy in the Boolean lattice `Set.Iic (X ∪ Y)` for
disjoint `X` (`X.card = n`) and `Y` ordered by `π : Fin k ≃ {y : α // y ∈ Y}`: every two-coloring
`χ : Set.Iic (X ∪ Y) → Bool` yields either a monochromatic `true`-copy of `Finset (Fin n)` or a
monotone `X`-part family `Xs : Fin (k + 1) → Set.Iic X` whose bundled `(k + 1)`-element prefix
chain `prefixChainOrderEmbedding hXY π Xs hmono` is monochromatically `false`. -/
theorem exists_red_cube_or_blue_prefixChainEmbedding {n : ℕ} (hXY : Disjoint X Y) (hX : X.card = n)
    (π : Fin k ≃ {y : α // y ∈ Y}) (χ : Set.Iic (X ∪ Y) → Bool) :
    HasMonoPosetCopy (Finset (Fin n)) χ true ∨
      ∃ (Xs : Fin (k + 1) → Set.Iic X) (hmono : Monotone Xs),
        ∀ i : Fin (k + 1), χ (prefixChainOrderEmbedding hXY π Xs hmono i) = false := by
  rcases exists_red_finset_or_blue_prefixChain hXY hX π χ with hred | ⟨Xs, hmono, hcol⟩
  · exact Or.inl hred
  · exact Or.inr ⟨Xs, hmono, fun i ↦ hcol i⟩

end PrefixChainEmbedding

/-! ### 2. Unique-Extremal Poset Gluing and Off-Diagonal Poset Ramsey Gluing Bounds -/

section UniqueExtremalElements

/-- Distinguished unique maximal element of `P₁`. -/
noncomputable def uniqueMaximalElem {P₁ : Type*} [LE P₁]
    (hmax : ∃! z : P₁, Maximal (fun _ : P₁ ↦ True) z) : P₁ := hmax.choose

theorem uniqueMaximalElem_def {P₁ : Type*} [LE P₁]
    (hmax : ∃! z : P₁, Maximal (fun _ : P₁ ↦ True) z) :
    uniqueMaximalElem hmax = hmax.choose := by rfl

/-- `uniqueMaximalElem hmax` is maximal in `P₁`. -/
theorem uniqueMaximalElem_maximal {P₁ : Type*} [LE P₁]
    (hmax : ∃! z : P₁, Maximal (fun _ : P₁ ↦ True) z) :
    Maximal (fun _ : P₁ ↦ True) (uniqueMaximalElem hmax) := hmax.choose_spec.1

/-- Any maximal element of `P₁` equals `uniqueMaximalElem hmax`. -/
theorem eq_uniqueMaximalElem_of_maximal {P₁ : Type*} [LE P₁]
    (hmax : ∃! z : P₁, Maximal (fun _ : P₁ ↦ True) z) {z : P₁}
    (hz : Maximal (fun _ : P₁ ↦ True) z) : z = uniqueMaximalElem hmax := hmax.choose_spec.2 z hz

/-- In a finite partial order `P₁`, `uniqueMaximalElem hmax` lies above every element of `P₁`. -/
theorem uniqueMaximalElem_spec {P₁ : Type*} [PartialOrder P₁] [Finite P₁]
    (hmax : ∃! z : P₁, Maximal (fun _ : P₁ ↦ True) z) (x : P₁) : x ≤ uniqueMaximalElem hmax := by
  obtain ⟨m, hxm, hm⟩ := exists_maximal_ge_of_wellFoundedGT (fun _ : P₁ ↦ True) x trivial
  exact eq_uniqueMaximalElem_of_maximal hmax hm ▸ hxm

/-- Canonical `OrderTop` structure on a finite partial order `P₁` with a unique maximal element. -/
@[expose, instance_reducible] noncomputable def orderTopOfUniqueMaximal {P₁ : Type*}
    [PartialOrder P₁] [Finite P₁] (hmax : ∃! z : P₁, Maximal (fun _ : P₁ ↦ True) z) :
    OrderTop P₁ :=
  { top := uniqueMaximalElem hmax, le_top := uniqueMaximalElem_spec hmax }

/-- Distinguished unique minimal element of `P₂`. -/
noncomputable def uniqueMinimalElem {P₂ : Type*} [LE P₂]
    (hmin : ∃! z : P₂, Minimal (fun _ : P₂ ↦ True) z) : P₂ := hmin.choose

theorem uniqueMinimalElem_def {P₂ : Type*} [LE P₂]
    (hmin : ∃! z : P₂, Minimal (fun _ : P₂ ↦ True) z) :
    uniqueMinimalElem hmin = hmin.choose := by rfl

/-- `uniqueMinimalElem hmin` is minimal in `P₂`. -/
theorem uniqueMinimalElem_minimal {P₂ : Type*} [LE P₂]
    (hmin : ∃! z : P₂, Minimal (fun _ : P₂ ↦ True) z) :
    Minimal (fun _ : P₂ ↦ True) (uniqueMinimalElem hmin) := hmin.choose_spec.1

/-- Any minimal element of `P₂` equals `uniqueMinimalElem hmin`. -/
theorem eq_uniqueMinimalElem_of_minimal {P₂ : Type*} [LE P₂]
    (hmin : ∃! z : P₂, Minimal (fun _ : P₂ ↦ True) z) {z : P₂}
    (hz : Minimal (fun _ : P₂ ↦ True) z) : z = uniqueMinimalElem hmin := hmin.choose_spec.2 z hz

/-- In a finite partial order `P₂`, `uniqueMinimalElem hmin` lies below every element of `P₂`. -/
theorem uniqueMinimalElem_spec {P₂ : Type*} [PartialOrder P₂] [Finite P₂]
    (hmin : ∃! z : P₂, Minimal (fun _ : P₂ ↦ True) z) (y : P₂) : uniqueMinimalElem hmin ≤ y := by
  obtain ⟨m, hmy, hm⟩ := exists_minimal_le_of_wellFoundedLT (fun _ : P₂ ↦ True) y trivial
  exact eq_uniqueMinimalElem_of_minimal hmin hm ▸ hmy

/-- Canonical `OrderBot` structure on a finite partial order `P₂` with a unique minimal element. -/
@[expose, instance_reducible] noncomputable def orderBotOfUniqueMinimal {P₂ : Type*}
    [PartialOrder P₂] [Finite P₂] (hmin : ∃! z : P₂, Minimal (fun _ : P₂ ↦ True) z) :
    OrderBot P₂ :=
  { bot := uniqueMinimalElem hmin, bot_le := uniqueMinimalElem_spec hmin }

/-- Every partial order with a top element has a unique maximal element. -/
theorem existsUnique_maximal_of_orderTop (P : Type*) [PartialOrder P] [OrderTop P] :
    ∃! z : P, Maximal (fun _ : P ↦ True) z :=
  ⟨⊤, ⟨trivial, fun _ _ _ ↦ le_top⟩, fun _ hz ↦ le_antisymm le_top (hz.2 trivial le_top)⟩

/-- Every partial order with a bottom element has a unique minimal element. -/
theorem existsUnique_minimal_of_orderBot (P : Type*) [PartialOrder P] [OrderBot P] :
    ∃! z : P, Minimal (fun _ : P ↦ True) z :=
  ⟨⊥, ⟨trivial, fun _ _ _ ↦ bot_le⟩, fun _ hz ↦ le_antisymm (hz.2 trivial bot_le) bot_le⟩

@[simp] theorem uniqueMaximalElem_eq_top {P : Type*} [PartialOrder P] [OrderTop P]
    (hmax : ∃! z : P, Maximal (fun _ : P ↦ True) z) : uniqueMaximalElem hmax = ⊤ :=
  (eq_uniqueMaximalElem_of_maximal hmax ⟨trivial, fun _ _ _ ↦ le_top⟩).symm

@[simp] theorem uniqueMinimalElem_eq_bot {P : Type*} [PartialOrder P] [OrderBot P]
    (hmin : ∃! z : P, Minimal (fun _ : P ↦ True) z) : uniqueMinimalElem hmin = ⊥ :=
  (eq_uniqueMinimalElem_of_minimal hmin ⟨trivial, fun _ _ _ ↦ bot_le⟩).symm

end UniqueExtremalElements

/-- Glued poset $P_1 \between P_2$ of a finite partial order `P₁` with a unique maximal element and
a finite partial order `P₂` with a unique minimal element, formed by placing `P₂` above `P₁` and
identifying `uniqueMaximalElem hmax` with `uniqueMinimalElem hmin`. -/
@[expose] def GluedUniqueExtremalPoset {P₁ P₂ : Type*} [PartialOrder P₁] [Finite P₁]
    [PartialOrder P₂] [Finite P₂] (hmax : ∃! z : P₁, Maximal (fun _ : P₁ ↦ True) z)
    (hmin : ∃! z : P₂, Minimal (fun _ : P₂ ↦ True) z) : Type _ :=
  @OrdinalSum P₁ P₂ _ (orderTopOfUniqueMaximal hmax) _ (orderBotOfUniqueMinimal hmin)

namespace GluedUniqueExtremalPoset

section Basic

variable {P₁ P₂ : Type*} [PartialOrder P₁] [Finite P₁] [PartialOrder P₂] [Finite P₂]
  {hmax : ∃! z : P₁, Maximal (fun _ : P₁ ↦ True) z}
  {hmin : ∃! z : P₂, Minimal (fun _ : P₂ ↦ True) z}

/-- Partial order on `GluedUniqueExtremalPoset hmax hmin`. -/
noncomputable instance instPartialOrder : PartialOrder (GluedUniqueExtremalPoset hmax hmin) :=
  @OrdinalSum.instPartialOrder P₁ P₂ _ (orderTopOfUniqueMaximal hmax) _
    (orderBotOfUniqueMinimal hmin)

/-- `GluedUniqueExtremalPoset hmax hmin` is finite when `P₁` and `P₂` are finite. -/
instance instFinite : Finite (GluedUniqueExtremalPoset hmax hmin) :=
  @OrdinalSum.instFinite P₁ P₂ _ (orderTopOfUniqueMaximal hmax) _
    (orderBotOfUniqueMinimal hmin) _ _

/-- Canonical order embedding of `P₁` into `GluedUniqueExtremalPoset hmax hmin`. -/
noncomputable def inl : P₁ ↪o GluedUniqueExtremalPoset hmax hmin :=
  @OrdinalSum.inlOrderEmbedding P₁ P₂ _ (orderTopOfUniqueMaximal hmax) _
    (orderBotOfUniqueMinimal hmin)

/-- Canonical order embedding of `P₂` into `GluedUniqueExtremalPoset hmax hmin`. -/
noncomputable def inr : P₂ ↪o GluedUniqueExtremalPoset hmax hmin :=
  @OrdinalSum.inrOrderEmbedding P₁ P₂ _ (orderTopOfUniqueMaximal hmax) _
    (orderBotOfUniqueMinimal hmin)

/-- In `GluedUniqueExtremalPoset hmax hmin`, `uniqueMaximalElem hmax` and `uniqueMinimalElem hmin`
are identified. -/
@[simp, grind =] theorem inl_uniqueMaximal_eq_inr_uniqueMinimal :
    (inl (uniqueMaximalElem hmax) : GluedUniqueExtremalPoset hmax hmin) =
      inr (uniqueMinimalElem hmin) :=
  @OrdinalSum.inl_top_eq_inr_bot P₁ P₂ _ (orderTopOfUniqueMaximal hmax) _
    (orderBotOfUniqueMinimal hmin)

/-- Every vertex of `GluedUniqueExtremalPoset hmax hmin` lies in the image of `inl` or `inr`. -/
theorem eq_inl_or_eq_inr (z : GluedUniqueExtremalPoset hmax hmin) :
    (∃ a : P₁, z = inl a) ∨ (∃ b : P₂, z = inr b) :=
  @OrdinalSum.eq_inl_or_eq_inr P₁ P₂ _ (orderTopOfUniqueMaximal hmax) _
    (orderBotOfUniqueMinimal hmin) z

@[simp] theorem inl_le_inr (a : P₁) (b : P₂) :
    (inl a : GluedUniqueExtremalPoset hmax hmin) ≤ inr b :=
  @OrdinalSum.inl_le_inr P₁ P₂ _ (orderTopOfUniqueMaximal hmax) _
    (orderBotOfUniqueMinimal hmin) a b

@[simp, grind =] theorem inr_le_inl_iff {a : P₁} {b : P₂} :
    (inr b : GluedUniqueExtremalPoset hmax hmin) ≤ inl a ↔
      b = uniqueMinimalElem hmin ∧ a = uniqueMaximalElem hmax :=
  @OrdinalSum.inr_le_inl_iff P₁ P₂ _ (orderTopOfUniqueMaximal hmax) _
    (orderBotOfUniqueMinimal hmin) a b

@[simp, grind =] theorem inl_eq_inr_iff {a : P₁} {b : P₂} :
    (inl a : GluedUniqueExtremalPoset hmax hmin) = inr b ↔
      a = uniqueMaximalElem hmax ∧ b = uniqueMinimalElem hmin :=
  @OrdinalSum.inl_eq_inr_iff P₁ P₂ _ (orderTopOfUniqueMaximal hmax) _
    (orderBotOfUniqueMinimal hmin) a b

/-- Explicit five-case characterization of strict inequality `x < y` on
`GluedUniqueExtremalPoset hmax hmin`. -/
theorem lt_iff_cases {x y : GluedUniqueExtremalPoset hmax hmin} :
    x < y ↔
      (∃ a₁ a₂ : P₁, a₁ ≠ uniqueMaximalElem hmax ∧ a₂ ≠ uniqueMaximalElem hmax ∧
        x = inl a₁ ∧ y = inl a₂ ∧ a₁ < a₂) ∨
      (∃ b₁ b₂ : P₂, b₁ ≠ uniqueMinimalElem hmin ∧ b₂ ≠ uniqueMinimalElem hmin ∧
        x = inr b₁ ∧ y = inr b₂ ∧ b₁ < b₂) ∨
      (∃ (a : P₁) (b : P₂), a ≠ uniqueMaximalElem hmax ∧ b ≠ uniqueMinimalElem hmin ∧
        x = inl a ∧ y = inr b) ∨
      (∃ a : P₁, a ≠ uniqueMaximalElem hmax ∧
        x = inl a ∧ y = inl (uniqueMaximalElem hmax)) ∨
      (∃ b : P₂, b ≠ uniqueMinimalElem hmin ∧
        x = inr (uniqueMinimalElem hmin) ∧ y = inr b) :=
  @OrdinalSum.lt_iff_cases P₁ P₂ _ (orderTopOfUniqueMaximal hmax) _
    (orderBotOfUniqueMinimal hmin) x y

end Basic

section Card

variable {P₁ P₂ : Type*} [PartialOrder P₁] [Fintype P₁] [PartialOrder P₂] [Fintype P₂]
  {hmax : ∃! z : P₁, Maximal (fun _ : P₁ ↦ True) z}
  {hmin : ∃! z : P₂, Minimal (fun _ : P₂ ↦ True) z}

/-- `Fintype` instance on `GluedUniqueExtremalPoset hmax hmin` when `P₁` and `P₂` are `Fintype`s. -/
noncomputable instance instFintype : Fintype (GluedUniqueExtremalPoset hmax hmin) :=
  Fintype.ofFinite (GluedUniqueExtremalPoset hmax hmin)

/-- Additive cardinality identity `#(P₁ ≬ P₂) + 1 = #P₁ + #P₂`. -/
theorem card_add_one : Fintype.card (GluedUniqueExtremalPoset hmax hmin) + 1 =
    Fintype.card P₁ + Fintype.card P₂ := by
  let e : GluedUniqueExtremalPoset hmax hmin ⊕ Unit ≃ P₁ ⊕ P₂ :=
    @OrdinalSum.sumUnitEquiv P₁ P₂ _ (orderTopOfUniqueMaximal hmax) _
      (orderBotOfUniqueMinimal hmin)
  simpa [Fintype.card_sum] using Fintype.card_congr e

/-- `GluedUniqueExtremalPoset hmax hmin` has `Fintype.card P₁ + Fintype.card P₂ - 1` vertices. -/
@[simp] theorem card : Fintype.card (GluedUniqueExtremalPoset hmax hmin) =
    Fintype.card P₁ + Fintype.card P₂ - 1 := by
  have h := card_add_one (hmax := hmax) (hmin := hmin); omega

end Card

section BoundedBridge

variable {P₁ P₂ : Type*} [PartialOrder P₁] [Finite P₁] [OrderTop P₁]
  [PartialOrder P₂] [Finite P₂] [OrderBot P₂]
  (hmax : ∃! z : P₁, Maximal (fun _ : P₁ ↦ True) z)
  (hmin : ∃! z : P₂, Minimal (fun _ : P₂ ↦ True) z)

/-- When `P₁` has an `OrderTop` and `P₂` has an `OrderBot`, `GluedUniqueExtremalPoset hmax hmin` is
canonically order-isomorphic to `OrdinalSum P₁ P₂`. -/
noncomputable def orderIsoOrdinalSum : GluedUniqueExtremalPoset hmax hmin ≃o OrdinalSum P₁ P₂ :=
  let f : GluedUniqueExtremalPoset hmax hmin ↪o OrdinalSum P₁ P₂ :=
    @OrdinalSum.glueOrderEmbedding P₁ P₂ _ (orderTopOfUniqueMaximal hmax) _
      (orderBotOfUniqueMinimal hmin) (OrdinalSum P₁ P₂) _
      OrdinalSum.inlOrderEmbedding OrdinalSum.inrOrderEmbedding (by
        change OrdinalSum.inl (uniqueMaximalElem hmax) = OrdinalSum.inr (uniqueMinimalElem hmin)
        rw [uniqueMaximalElem_eq_top, uniqueMinimalElem_eq_bot, OrdinalSum.inl_top_eq_inr_bot])
  let g : OrdinalSum P₁ P₂ ↪o GluedUniqueExtremalPoset hmax hmin :=
    OrdinalSum.glueOrderEmbedding inl inr (by
      rw [← uniqueMaximalElem_eq_top hmax, ← uniqueMinimalElem_eq_bot hmin]
      exact inl_uniqueMaximal_eq_inr_uniqueMinimal)
  { toFun := f, invFun := g
    left_inv := fun z ↦ by rcases eq_inl_or_eq_inr z with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    right_inv := fun w ↦ by rcases OrdinalSum.eq_inl_or_eq_inr w with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    map_rel_iff' := f.map_rel_iff }

@[simp, grind =] theorem orderIsoOrdinalSum_inl (a : P₁) :
    orderIsoOrdinalSum hmax hmin (inl a) = OrdinalSum.inl a := by rfl

@[simp, grind =] theorem orderIsoOrdinalSum_inr (b : P₂) :
    orderIsoOrdinalSum hmax hmin (inr b) = OrdinalSum.inr b := by rfl

@[simp, grind =] theorem orderIsoOrdinalSum_symm_inl (a : P₁) :
    (orderIsoOrdinalSum hmax hmin).symm (OrdinalSum.inl a) = inl a := by rfl

@[simp, grind =] theorem orderIsoOrdinalSum_symm_inr (b : P₂) :
    (orderIsoOrdinalSum hmax hmin).symm (OrdinalSum.inr b) = inr b := by rfl

end BoundedBridge

end GluedUniqueExtremalPoset

section UniqueExtremalGluingBounds

/-- Off-diagonal poset-gluing inequality for finite partial orders `P₁` with a unique maximal
element and `P₂` with a unique minimal element:
$R(P_1 \between P_2, Q_n) \le R(P_1, Q_{R(P_2, Q_n)})$. -/
theorem posetRamsey₂_gluedUniqueExtremalPoset_le {P₁ P₂ : Type*}
    [PartialOrder P₁] [Finite P₁] [PartialOrder P₂] [Finite P₂]
    (hmax : ∃! z : P₁, Maximal (fun _ ↦ True) z)
    (hmin : ∃! z : P₂, Minimal (fun _ ↦ True) z) (n : ℕ) :
    posetRamsey₂ (GluedUniqueExtremalPoset hmax hmin) (Finset (Fin n)) ≤
      posetRamsey₂ P₁ (Finset (Fin (posetRamsey₂ P₂ (Finset (Fin n))))) :=
  @posetRamsey₂_ordinalSum_le P₁ P₂ _ _ (orderTopOfUniqueMaximal hmax) _ _
    (orderBotOfUniqueMinimal hmin) n

/-- Submultiplicative poset-gluing bound for finite partial orders `P₁` with a unique maximal
element and `P₂` with a unique minimal element: if $R(P_1, Q_n) \le f_1(n) n$ and
$R(P_2, Q_n) \le f_2(n) n$ for all `n ≥ 1` with `f₁` antitone on `Set.Ici 1`, then
$R(P_1 \between P_2, Q_n) \le f_1(n) f_2(n) n$ for every `n ≥ 1`. -/
theorem posetRamsey₂_gluedUniqueExtremalPoset_le_mul {P₁ P₂ : Type*}
    [PartialOrder P₁] [Finite P₁] [PartialOrder P₂] [Finite P₂]
    (hmax : ∃! z : P₁, Maximal (fun _ ↦ True) z)
    (hmin : ∃! z : P₂, Minimal (fun _ : P₂ ↦ True) z) {f₁ f₂ : ℕ → ℝ}
    (hf₁ : ∀ n ≥ 1, (posetRamsey₂ P₁ (Finset (Fin n)) : ℝ) ≤ f₁ n * n)
    (hf₂ : ∀ n ≥ 1, (posetRamsey₂ P₂ (Finset (Fin n)) : ℝ) ≤ f₂ n * n)
    (hanti : AntitoneOn f₁ (Set.Ici 1)) {n : ℕ} (hn : 1 ≤ n) :
    (posetRamsey₂ (GluedUniqueExtremalPoset hmax hmin) (Finset (Fin n)) : ℝ) ≤
      f₁ n * f₂ n * n :=
  @posetRamsey₂_ordinalSum_le_mul P₁ P₂ _ _ (orderTopOfUniqueMaximal hmax) _ _
    (orderBotOfUniqueMinimal hmin) f₁ f₂ hf₁ hf₂ hanti n hn

end UniqueExtremalGluingBounds

/-! ### 3. Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

/-- Non-degenerate witness for `GluedUniqueExtremalPoset`, its cardinality, and the recursive
gluing bound `posetRamsey₂_gluedUniqueExtremalPoset_le` on two copies of `DiamondPoset 2`. -/
theorem gluedUniqueExtremalPoset_diamond_two_witness :
    let hmax := existsUnique_maximal_of_orderTop (DiamondPoset 2)
    let hmin := existsUnique_minimal_of_orderBot (DiamondPoset 2)
    Fintype.card (GluedUniqueExtremalPoset hmax hmin) = 7 ∧
      ∀ n : ℕ,
        posetRamsey₂ (GluedUniqueExtremalPoset hmax hmin) (Finset (Fin n)) ≤
          posetRamsey₂ (DiamondPoset 2)
            (Finset (Fin (posetRamsey₂ (DiamondPoset 2) (Finset (Fin n))))) := by
  intro hmax hmin
  refine ⟨?_, fun n ↦ posetRamsey₂_gluedUniqueExtremalPoset_le hmax hmin n⟩
  simp [DiamondPoset.card]

/-- Non-degenerate witness for `GluedUniqueExtremalPoset`, its cardinality, and the
submultiplicative gluing bound `posetRamsey₂_gluedUniqueExtremalPoset_le_mul` on `Fin 3` and
`Fin 2`. -/
theorem gluedUniqueExtremalPoset_fin_three_fin_two_witness :
    let hmax := existsUnique_maximal_of_orderTop (Fin 3)
    let hmin := existsUnique_minimal_of_orderBot (Fin 2)
    Fintype.card (GluedUniqueExtremalPoset hmax hmin) = 4 ∧
      ∀ n : ℕ, 1 ≤ n →
        (posetRamsey₂ (GluedUniqueExtremalPoset hmax hmin) (Finset (Fin n)) : ℝ) ≤
          (3 : ℝ) * (2 : ℝ) * n := by
  intro hmax hmin
  refine ⟨by simp, fun n hn ↦ ?_⟩
  refine posetRamsey₂_gluedUniqueExtremalPoset_le_mul hmax hmin
    (f₁ := fun _ ↦ (3 : ℝ)) (f₂ := fun _ ↦ (2 : ℝ)) ?_ ?_ antitoneOn_const hn
  · intro m hm
    rw [posetRamsey₂_fin_succ_finset_fin 2 m]
    exact_mod_cast (show m + 2 ≤ 3 * m by omega)
  · intro m hm
    rw [posetRamsey₂_fin_succ_finset_fin 1 m]
    exact_mod_cast (show m + 1 ≤ 2 * m by omega)

end Witnesses

end Papers.arxiv_2204_03010
