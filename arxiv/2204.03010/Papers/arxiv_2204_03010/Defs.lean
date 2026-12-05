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

public import PaperLib.Combinatorics.Ramsey.BinaryPosetRamsey
public import PaperLib.Combinatorics.Ramsey.PosetRamsey
public import PaperLib.Order.Hom.SigmaLex
public import PaperLib.Order.PartialOrder.SeriesParallel.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases

/-!
# Complete Multipartite Posets

This module defines the complete $\ell$-partite posets $K_{t_1, \dots, t_\ell}$ studied in
Christian Winter, *Poset Ramsey number $R(P, Q_n)$. I. Complete multipartite posets*
(`arXiv:2204.03010v1`), together with their basic order-theoretic API, lexicographic chain blow-up
isomorphism, layerwise functoriality, non-triviality dichotomy, and canonical order isomorphisms
with chains, antichains, diamonds, $Q_2$, fans (`Order.FanPoset`), and $s$-forks / co-fans
(`Order.CoFanPoset`). All proofs rely only on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_03010.CompleteMultipartitePoset`,
  `Papers.arxiv_2204_03010.CompleteMultipartitePoset.equivSigma`,
  `Papers.arxiv_2204_03010.CompleteMultipartitePoset.card`,
  `Papers.arxiv_2204_03010.CompleteMultipartitePoset.orderIsoSigmaLex`,
  `Papers.arxiv_2204_03010.CompleteMultipartitePoset.mapLayers`: complete $\ell$-partite poset
  $K_{t_1, \dots, t_\ell}$, lexicographic chain blow-up isomorphism, and layerwise functoriality.
- `Papers.arxiv_2204_03010.CompleteMultipartitePoset.IsNontrivial`,
  `Papers.arxiv_2204_03010.CompleteMultipartitePoset.nonempty_embedding_one_two_or_two_one`:
  non-triviality dichotomy forcing an induced copy of $K_{1, 2}$ or $K_{2, 1}$.
- `Papers.arxiv_2204_03010.CompleteMultipartitePoset.orderIsoDiamondPoset`,
  `Papers.arxiv_2204_03010.CompleteMultipartitePoset.orderIsoDiamondTwo`,
  `Papers.arxiv_2204_03010.CompleteMultipartitePoset.orderIsoFinsetFinTwo`,
  `Papers.arxiv_2204_03010.CompleteMultipartitePoset.orderIsoFin`,
  `Papers.arxiv_2204_03010.CompleteMultipartitePoset.orderIsoAntichainPoset`,
  `Papers.arxiv_2204_03010.CompleteMultipartitePoset.orderIsoFanPoset`,
  `Papers.arxiv_2204_03010.CompleteMultipartitePoset.orderIsoCoFanPoset`: concrete order
  isomorphisms with `Order.DiamondPoset`, `Finset (Fin 2)`, `Fin`, `Order.AntichainPoset`,
  `Order.FanPoset`, and `Order.CoFanPoset`.

## Source correspondence

Corresponds to `Ramsey_multipartite-preprint.tex`:
- Section 1 (pp. 2–4, lines 180–253): definition of $K_{t_1, \dots, t_\ell}$, non-trivial complete
  multipartite posets ($K_{1,2}$ and $K_{2,1}$ containment), and specializations to chains,
  antichains, diamonds $D_s = K_{1, s, 1}$, fans $F_s = K_{s, 1}$, and forks $V_s = K_{1, s}$
  (modeled by `Order.CoFanPoset`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_03010

open Order
open PaperLib.Order (AntichainPoset)

/-! ### Complete Multipartite Posets -/

/-- Complete `ℓ`-partite poset $K_{t_1, \dots, t_\ell}$ with layer sizes `t : Fin ℓ → ℕ`, consisting
of `ℓ` pairwise disjoint antichain layers stacked strictly above one another in the order of their
layer index. -/
@[ext]
structure CompleteMultipartitePoset {ℓ : ℕ} (t : Fin ℓ → ℕ) : Type where
  /-- Layer index in `Fin ℓ`. -/
  layer : Fin ℓ
  /-- Vertex index within layer `layer`. -/
  idx : Fin (t layer)
  deriving DecidableEq

namespace CompleteMultipartitePoset

section Basic

variable {ℓ : ℕ} {t : Fin ℓ → ℕ}

/-- Equality of vertices in `CompleteMultipartitePoset t` from layer equality and index-value
equality. -/
theorem ext_layer_idx {x y : CompleteMultipartitePoset t}
    (hl : x.layer = y.layer) (hi : x.idx.val = y.idx.val) : x = y := by
  rcases x with ⟨l₁, a₁⟩
  rcases y with ⟨l₂, a₂⟩
  dsimp at hl hi
  subst hl
  exact congrArg (mk l₁) (Fin.ext hi)

/-- Equality of vertices in `CompleteMultipartitePoset t` from `ℕ`-valued layer and index
equalities. -/
theorem ext_val {x y : CompleteMultipartitePoset t}
    (hl : x.layer.val = y.layer.val) (hi : x.idx.val = y.idx.val) : x = y :=
  ext_layer_idx (Fin.ext hl) hi

/-- Partial order on `CompleteMultipartitePoset t`: `x ≤ y` iff `x = y` or `x.layer < y.layer`, and
`x < y` iff `x.layer < y.layer`. -/
instance instPartialOrder : PartialOrder (CompleteMultipartitePoset t) where
  le x y := x = y ∨ x.layer < y.layer
  lt x y := x.layer < y.layer
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | hxy
    · exact hyz
    · rcases hyz with rfl | hyz
      · exact Or.inr hxy
      · exact Or.inr (hxy.trans hyz)
  lt_iff_le_not_ge _ _ :=
    ⟨fun h ↦ ⟨Or.inr h, fun hyx ↦ hyx.elim (fun e ↦ lt_irrefl _ (e ▸ h)) (lt_asymm h)⟩,
      fun ⟨hxy, hnyx⟩ ↦ hxy.elim (fun e ↦ (hnyx (Or.inl e.symm)).elim) id⟩
  le_antisymm _ _ hxy hyx := by
    rcases hxy with rfl | hxy
    · rfl
    · rcases hyx with rfl | hyx
      · rfl
      · exact (lt_asymm hxy hyx).elim

/-- Decidability of `(· ≤ ·)` on `CompleteMultipartitePoset t`. -/
instance instDecidableLE : DecidableLE (CompleteMultipartitePoset t) :=
  fun x y ↦ inferInstanceAs (Decidable (x = y ∨ x.layer < y.layer))

/-- Decidability of `(· < ·)` on `CompleteMultipartitePoset t`. -/
instance instDecidableLT : DecidableLT (CompleteMultipartitePoset t) :=
  fun x y ↦ inferInstanceAs (Decidable (x.layer < y.layer))

@[grind =] theorem le_iff {x y : CompleteMultipartitePoset t} :
    x ≤ y ↔ x = y ∨ x.layer < y.layer := Iff.rfl

@[simp, grind =] theorem lt_iff {x y : CompleteMultipartitePoset t} :
    x < y ↔ x.layer < y.layer := Iff.rfl

/-- Constructor order characterization on `CompleteMultipartitePoset t`. -/
theorem mk_le_mk_iff {i₁ i₂ : Fin ℓ} {a₁ : Fin (t i₁)} {a₂ : Fin (t i₂)} :
    (⟨i₁, a₁⟩ : CompleteMultipartitePoset t) ≤ ⟨i₂, a₂⟩ ↔
      (⟨i₁, a₁⟩ : CompleteMultipartitePoset t) = ⟨i₂, a₂⟩ ∨ i₁ < i₂ := Iff.rfl

/-- Constructor strict-order characterization on `CompleteMultipartitePoset t`. -/
theorem mk_lt_mk_iff {i₁ i₂ : Fin ℓ} {a₁ : Fin (t i₁)} {a₂ : Fin (t i₂)} :
    (⟨i₁, a₁⟩ : CompleteMultipartitePoset t) < ⟨i₂, a₂⟩ ↔ i₁ < i₂ := Iff.rfl

@[simp, grind =] theorem mk_le_mk_same_iff {i : Fin ℓ} {a₁ a₂ : Fin (t i)} :
    (⟨i, a₁⟩ : CompleteMultipartitePoset t) ≤ ⟨i, a₂⟩ ↔ a₁ = a₂ := by
  simp [le_iff]

/-- The layer projection `CompleteMultipartitePoset.layer` is monotone. -/
theorem layer_le_layer_of_le {x y : CompleteMultipartitePoset t} (h : x ≤ y) :
    x.layer ≤ y.layer :=
  h.elim (fun e ↦ (congrArg layer e).le) le_of_lt

/-- Each layer `{x : CompleteMultipartitePoset t | x.layer = i}` is an antichain. -/
theorem isAntichain_layer_fiber (t : Fin ℓ → ℕ) (i : Fin ℓ) :
    IsAntichain (· ≤ ·) {x : CompleteMultipartitePoset t | x.layer = i} :=
  fun _ hx _ hy hne hle ↦
    (le_iff.mp hle).elim hne fun hlt ↦ absurd (Eq.trans hx (Eq.symm hy)) (ne_of_lt hlt)

/-- Canonical bijection between `CompleteMultipartitePoset t` and `Σ i : Fin ℓ, Fin (t i)`. -/
def equivSigma (t : Fin ℓ → ℕ) : CompleteMultipartitePoset t ≃ Σ i : Fin ℓ, Fin (t i) where
  toFun x := ⟨x.layer, x.idx⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

theorem equivSigma_def (t : Fin ℓ → ℕ) :
    equivSigma t = ⟨fun x ↦ ⟨x.layer, x.idx⟩, fun p ↦ ⟨p.1, p.2⟩,
      fun x ↦ by cases x; rfl, fun p ↦ by cases p; rfl⟩ := by rfl

@[simp, grind =] theorem equivSigma_apply (x : CompleteMultipartitePoset t) :
    equivSigma t x = ⟨x.layer, x.idx⟩ := by rfl

@[simp, grind =] theorem equivSigma_symm_apply (p : Σ i : Fin ℓ, Fin (t i)) :
    (equivSigma t).symm p = ⟨p.1, p.2⟩ := by rfl

/-- `Fintype` instance on `CompleteMultipartitePoset t` inherited from `Σ i : Fin ℓ, Fin (t i)`. -/
instance instFintype (t : Fin ℓ → ℕ) : Fintype (CompleteMultipartitePoset t) :=
  Fintype.ofEquiv (Σ i : Fin ℓ, Fin (t i)) (equivSigma t).symm

/-- `Finite` instance on `CompleteMultipartitePoset t`. -/
instance instFinite (t : Fin ℓ → ℕ) : Finite (CompleteMultipartitePoset t) :=
  Finite.of_fintype (CompleteMultipartitePoset t)

/-- `CompleteMultipartitePoset t` has `∑ i : Fin ℓ, t i` vertices. -/
@[simp] theorem card (t : Fin ℓ → ℕ) :
    Fintype.card (CompleteMultipartitePoset t) = ∑ i : Fin ℓ, t i := by
  rw [Fintype.card_congr (equivSigma t), Fintype.card_sigma]; simp

/-- `CompleteMultipartitePoset t` is nonempty iff at least one layer has positive size. -/
theorem nonempty_iff {t : Fin ℓ → ℕ} :
    Nonempty (CompleteMultipartitePoset t) ↔ ∃ i : Fin ℓ, 0 < t i :=
  ⟨fun ⟨⟨i, a⟩⟩ ↦ ⟨i, a.pos⟩, fun ⟨i, hi⟩ ↦ ⟨⟨i, ⟨0, hi⟩⟩⟩⟩

/-- `CompleteMultipartitePoset t` is empty iff every layer has size `0`. -/
theorem isEmpty_iff {t : Fin ℓ → ℕ} :
    IsEmpty (CompleteMultipartitePoset t) ↔ ∀ i : Fin ℓ, t i = 0 := by
  rw [← not_nonempty_iff, nonempty_iff]; push Not; simp

/-- Canonical order isomorphism identifying `CompleteMultipartitePoset t` with the lexicographic
dependent sum `Σₗ i : Fin ℓ, AntichainPoset (Fin (t i))` (chain blow-up by antichains). -/
def orderIsoSigmaLex {ℓ : ℕ} (t : Fin ℓ → ℕ) :
    CompleteMultipartitePoset t ≃o Σₗ i : Fin ℓ, AntichainPoset (Fin (t i)) where
  toFun x := toLex ⟨x.layer, AntichainPoset.ofDiscrete x.idx⟩
  invFun p := ⟨(ofLex p).1, (ofLex p).2.toDiscrete⟩
  left_inv x := by cases x; rfl
  right_inv p := by
    induction p using Lex.rec with | h p =>
    rcases p with ⟨i, a⟩
    exact congrArg
      (fun b : AntichainPoset (Fin (t i)) ↦ (toLex ⟨i, b⟩ : Σₗ j, AntichainPoset (Fin (t j))))
      (AntichainPoset.ext rfl)
  map_rel_iff' {x y} := by
    rcases x with ⟨i₁, a₁⟩; rcases y with ⟨i₂, a₂⟩
    simp only [Equiv.coe_fn_mk, Sigma.Lex.le_def]
    by_cases hi : i₁ = i₂
    · subst hi; rw [mk_le_mk_same_iff]
      refine ⟨?_, fun h ↦ Or.inr ⟨rfl, h ▸ le_rfl⟩⟩
      rintro (hlt | ⟨heq, hle⟩)
      · exact (lt_irrefl _ hlt).elim
      · cases heq; exact congrArg AntichainPoset.toDiscrete (AntichainPoset.le_iff.mp hle)
    · exact ⟨fun h ↦ h.elim Or.inr fun ⟨heq, _⟩ ↦ (hi heq).elim,
        fun h ↦ h.elim (fun e ↦ (hi (congrArg layer e)).elim) Or.inl⟩

@[simp, grind =] theorem orderIsoSigmaLex_apply {ℓ : ℕ} (t : Fin ℓ → ℕ)
    (x : CompleteMultipartitePoset t) :
    orderIsoSigmaLex t x = toLex ⟨x.layer, AntichainPoset.ofDiscrete x.idx⟩ := by rfl

@[simp, grind =] theorem orderIsoSigmaLex_symm_apply {ℓ : ℕ} (t : Fin ℓ → ℕ)
    (p : Σₗ i : Fin ℓ, AntichainPoset (Fin (t i))) :
    (orderIsoSigmaLex t).symm p = ⟨(ofLex p).1, (ofLex p).2.toDiscrete⟩ := by rfl

/-- Induced subposet order embedding between complete multipartite posets along a layer order
embedding `g : Fin ℓ₁ ↪o Fin ℓ₂` satisfying `∀ i, t₁ i ≤ t₂ (g i)`. -/
def mapLayers {ℓ₁ ℓ₂ : ℕ} {t₁ : Fin ℓ₁ → ℕ} {t₂ : Fin ℓ₂ → ℕ}
    (g : Fin ℓ₁ ↪o Fin ℓ₂) (h : ∀ i, t₁ i ≤ t₂ (g i)) :
    CompleteMultipartitePoset t₁ ↪o CompleteMultipartitePoset t₂ :=
  OrderEmbedding.ofMapLEIff (fun x ↦ ⟨g x.layer, Fin.castLE (h x.layer) x.idx⟩) fun x y ↦ by
    rcases x with ⟨i₁, a₁⟩
    rcases y with ⟨i₂, a₂⟩
    by_cases hi : i₁ = i₂
    · subst hi
      rw [mk_le_mk_same_iff, mk_le_mk_same_iff]
      exact (Fin.castLE_injective (h i₁)).eq_iff
    · have hgi : g i₁ ≠ g i₂ := g.injective.ne hi
      rw [le_iff, le_iff]
      exact ⟨fun hle ↦ hle.elim (fun e ↦ (hgi (congrArg layer e)).elim)
        (fun hlt ↦ Or.inr (g.lt_iff_lt.mp hlt)),
        fun hle ↦ hle.elim (fun e ↦ (hi (congrArg layer e)).elim)
        (fun hlt ↦ Or.inr (g.lt_iff_lt.mpr hlt))⟩

theorem mapLayers_def {ℓ₁ ℓ₂ : ℕ} {t₁ : Fin ℓ₁ → ℕ} {t₂ : Fin ℓ₂ → ℕ}
    (g : Fin ℓ₁ ↪o Fin ℓ₂) (h : ∀ i, t₁ i ≤ t₂ (g i)) :
    ⇑(mapLayers g h) = fun x ↦ ⟨g x.layer, Fin.castLE (h x.layer) x.idx⟩ := by rfl

@[simp, grind =] theorem mapLayers_apply {ℓ₁ ℓ₂ : ℕ} {t₁ : Fin ℓ₁ → ℕ} {t₂ : Fin ℓ₂ → ℕ}
    (g : Fin ℓ₁ ↪o Fin ℓ₂) (h : ∀ i, t₁ i ≤ t₂ (g i)) (x : CompleteMultipartitePoset t₁) :
    mapLayers g h x = ⟨g x.layer, Fin.castLE (h x.layer) x.idx⟩ := by rfl

/-- A complete `ℓ`-partite poset with layer sizes `t` is *non-trivial* if it has at least two
layers (`2 ≤ ℓ`) and at least one layer of size at least `2` (`∃ i, 2 ≤ t i`). -/
def IsNontrivial {ℓ : ℕ} (t : Fin ℓ → ℕ) : Prop :=
  2 ≤ ℓ ∧ ∃ i : Fin ℓ, 2 ≤ t i

theorem isNontrivial_def {ℓ : ℕ} (t : Fin ℓ → ℕ) :
    IsNontrivial t = (2 ≤ ℓ ∧ ∃ i : Fin ℓ, 2 ≤ t i) := by rfl

@[simp, grind =] theorem isNontrivial_iff {ℓ : ℕ} {t : Fin ℓ → ℕ} :
    IsNontrivial t ↔ 2 ≤ ℓ ∧ ∃ i : Fin ℓ, 2 ≤ t i := by rfl

/-- Every non-trivial complete multipartite poset with non-empty layers (`∀ i, 1 ≤ t i`) contains
an induced copy of either $K_{1, 2}$ or $K_{2, 1}$. -/
theorem nonempty_embedding_one_two_or_two_one {ℓ : ℕ} {t : Fin ℓ → ℕ}
    (ht : IsNontrivial t) (hpos : ∀ i, 1 ≤ t i) :
    Nonempty (CompleteMultipartitePoset ![1, 2] ↪o CompleteMultipartitePoset t) ∨
      Nonempty (CompleteMultipartitePoset ![2, 1] ↪o CompleteMultipartitePoset t) := by
  obtain ⟨hℓ, i, hi⟩ := isNontrivial_iff.mp ht
  by_cases hi0 : i.val = 0
  · right
    let i₁ : Fin ℓ := ⟨1, by omega⟩
    let g : Fin 2 ↪o Fin ℓ :=
      OrderEmbedding.ofStrictMono (fun | 0 => i | 1 => i₁) fun a b hab ↦ by
        fin_cases a <;> fin_cases b
        exacts [(lt_irrefl _ hab).elim, Fin.lt_def.mpr (by dsimp [i₁]; omega),
          (Nat.not_lt_zero _ hab).elim, (lt_irrefl _ hab).elim]
    exact ⟨mapLayers g fun a ↦ by fin_cases a; exacts [hi, hpos i₁]⟩
  · left
    let i₀ : Fin ℓ := ⟨0, by omega⟩
    let g : Fin 2 ↪o Fin ℓ :=
      OrderEmbedding.ofStrictMono (fun | 0 => i₀ | 1 => i) fun a b hab ↦ by
        fin_cases a <;> fin_cases b
        exacts [(lt_irrefl _ hab).elim, Fin.lt_def.mpr (by dsimp [i₀]; omega),
          (Nat.not_lt_zero _ hab).elim, (lt_irrefl _ hab).elim]
    exact ⟨mapLayers g fun a ↦ by fin_cases a; exacts [hpos i₀, hi]⟩

/-- Canonical bijection between `CompleteMultipartitePoset ![1, s, 1]` and `DiamondPoset s`. -/
def equivDiamondPoset (s : ℕ) : CompleteMultipartitePoset ![1, s, 1] ≃ DiamondPoset s where
  toFun x :=
    if x.layer.val = 0 then .bot
    else if hx1 : x.layer.val = 1 then
      .mid ⟨x.idx.val, x.idx.isLt.trans_eq (by have hl : x.layer = 1 := Fin.ext hx1; simp [hl])⟩
    else .top
  invFun
    | .bot => ⟨0, ⟨0, Nat.zero_lt_one⟩⟩
    | .mid j => ⟨1, j⟩
    | .top => ⟨2, ⟨0, Nat.zero_lt_one⟩⟩
  left_inv x := by
    rcases x with ⟨l, a⟩; fin_cases l
    exacts [ext_val rfl (Nat.lt_one_iff.mp (by simpa using a.isLt)).symm, ext_val rfl rfl,
      ext_val rfl (Nat.lt_one_iff.mp (by simpa using a.isLt)).symm]
  right_inv y := by cases y <;> rfl

/-- Canonical order isomorphism `CompleteMultipartitePoset ![1, s, 1] ≃o DiamondPoset s`
identifying $K_{1, s, 1}$ with the $s$-diamond poset $D_s$. -/
def orderIsoDiamondPoset (s : ℕ) : CompleteMultipartitePoset ![1, s, 1] ≃o DiamondPoset s where
  toEquiv := equivDiamondPoset s
  map_rel_iff' := by
    suffices ∀ b₁ b₂, b₁ ≤ b₂ ↔ (equivDiamondPoset s).symm b₁ ≤ (equivDiamondPoset s).symm b₂ by
      intro x y; rw [this, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    intro b₁ b₂
    (cases b₁ <;> cases b₂) <;> dsimp only [equivDiamondPoset, Equiv.coe_fn_symm_mk]
    · exact iff_of_true le_rfl le_rfl
    · exact iff_of_true (DiamondPoset.bot_le_ctor _) (Or.inr (show (0 : Fin 3) < 1 by decide))
    · exact iff_of_true (DiamondPoset.bot_le_ctor _) (Or.inr (show (0 : Fin 3) < 2 by decide))
    · refine iff_of_false (DiamondPoset.not_mid_le_bot _) ?_; rw [le_iff]; rintro (heq | hlt)
      exacts [absurd (congrArg layer heq) (show (1 : Fin 3) ≠ 0 by decide),
        absurd hlt (show ¬ (1 : Fin 3) < 0 by decide)]
    · rw [DiamondPoset.mid_le_mid_iff]; exact (mk_le_mk_same_iff (t := ![1, s, 1]) (i := 1)).symm
    · exact iff_of_true (DiamondPoset.le_top_ctor _) (Or.inr (show (1 : Fin 3) < 2 by decide))
    · refine iff_of_false (DiamondPoset.not_top_le_bot s) ?_; rw [le_iff]; rintro (heq | hlt)
      exacts [absurd (congrArg layer heq) (show (2 : Fin 3) ≠ 0 by decide),
        absurd hlt (show ¬ (2 : Fin 3) < 0 by decide)]
    · refine iff_of_false (DiamondPoset.not_top_le_mid _) ?_; rw [le_iff]; rintro (heq | hlt)
      exacts [absurd (congrArg layer heq) (show (2 : Fin 3) ≠ 1 by decide),
        absurd hlt (show ¬ (2 : Fin 3) < 1 by decide)]
    · exact iff_of_true le_rfl le_rfl

@[simp, grind =] theorem orderIsoDiamondPoset_symm_bot (s : ℕ) :
    (orderIsoDiamondPoset s).symm .bot = ⟨0, ⟨0, Nat.zero_lt_one⟩⟩ := by rfl

@[simp, grind =] theorem orderIsoDiamondPoset_symm_mid (s : ℕ) (j : Fin s) :
    (orderIsoDiamondPoset s).symm (.mid j) = ⟨1, j⟩ := by rfl

@[simp, grind =] theorem orderIsoDiamondPoset_symm_top (s : ℕ) :
    (orderIsoDiamondPoset s).symm .top = ⟨2, ⟨0, Nat.zero_lt_one⟩⟩ := by rfl

/-- Canonical order isomorphism `CompleteMultipartitePoset ![1, 2, 1] ≃o DiamondPoset 2`. -/
def orderIsoDiamondTwo : CompleteMultipartitePoset ![1, 2, 1] ≃o DiamondPoset 2 :=
  orderIsoDiamondPoset 2

@[simp, grind =] theorem orderIsoDiamondTwo_symm_bot :
    orderIsoDiamondTwo.symm .bot = ⟨0, ⟨0, Nat.zero_lt_one⟩⟩ := by rfl

@[simp, grind =] theorem orderIsoDiamondTwo_symm_mid (j : Fin 2) :
    orderIsoDiamondTwo.symm (.mid j) = ⟨1, j⟩ := by rfl

@[simp, grind =] theorem orderIsoDiamondTwo_symm_top :
    orderIsoDiamondTwo.symm .top = ⟨2, ⟨0, Nat.zero_lt_one⟩⟩ := by rfl

/-- Canonical order isomorphism `CompleteMultipartitePoset ![1, 2, 1] ≃o Finset (Fin 2)`
witnessing $K_{1, 2, 1} \simeq_o Q_2$. -/
def orderIsoFinsetFinTwo : CompleteMultipartitePoset ![1, 2, 1] ≃o Finset (Fin 2) :=
  orderIsoDiamondTwo.trans DiamondPoset.orderIsoFinsetFinTwo

/-- Canonical order isomorphism `CompleteMultipartitePoset (fun _ : Fin ℓ ↦ 1) ≃o Fin ℓ`
witnessing that a complete `ℓ`-partite poset with singleton layers is an `ℓ`-element chain. -/
def orderIsoFin (ℓ : ℕ) : CompleteMultipartitePoset (fun _ : Fin ℓ ↦ 1) ≃o Fin ℓ where
  toFun x := x.layer
  invFun i := ⟨i, ⟨0, Nat.zero_lt_one⟩⟩
  left_inv x := ext_layer_idx rfl (Nat.lt_one_iff.mp x.idx.isLt).symm
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, le_iff]
    refine ⟨fun hle ↦ (lt_or_eq_of_le hle).elim Or.inr fun hl ↦ Or.inl ?_,
      fun h ↦ h.elim (fun e ↦ (congrArg layer e).le) le_of_lt⟩
    exact ext_layer_idx hl
      ((Nat.lt_one_iff.mp x.idx.isLt).trans (Nat.lt_one_iff.mp y.idx.isLt).symm)

@[simp, grind =] theorem orderIsoFin_apply (ℓ : ℕ)
    (x : CompleteMultipartitePoset (fun _ : Fin ℓ ↦ 1)) : orderIsoFin ℓ x = x.layer := by rfl

@[simp, grind =] theorem orderIsoFin_symm_apply (ℓ : ℕ) (i : Fin ℓ) :
    (orderIsoFin ℓ).symm i = ⟨i, ⟨0, Nat.zero_lt_one⟩⟩ := by rfl

/-- Canonical order isomorphism `CompleteMultipartitePoset ![s] ≃o AntichainPoset (Fin s)`
witnessing that a `1`-partite poset of layer size `s` is an `s`-element antichain. -/
def orderIsoAntichainPoset (s : ℕ) :
    CompleteMultipartitePoset ![s] ≃o AntichainPoset (Fin s) where
  toFun x := AntichainPoset.ofDiscrete ⟨x.idx.val, by
    have hl : x.layer = 0 := Subsingleton.elim _ _
    exact x.idx.isLt.trans_eq (by simp [hl])⟩
  invFun z := ⟨0, z.toDiscrete⟩
  left_inv x := ext_layer_idx (Subsingleton.elim _ _) rfl
  right_inv _ := AntichainPoset.ext rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨l₁, a₁⟩; rcases y with ⟨l₂, a₂⟩
    obtain rfl : l₁ = 0 := Subsingleton.elim _ _
    obtain rfl : l₂ = 0 := Subsingleton.elim _ _
    simp only [Equiv.coe_fn_mk, AntichainPoset.le_iff, AntichainPoset.ext_iff, mk_le_mk_same_iff]
    exact Fin.ext_iff.trans Fin.ext_iff.symm

@[simp, grind =] theorem orderIsoAntichainPoset_symm_apply (s : ℕ) (z : AntichainPoset (Fin s)) :
    (orderIsoAntichainPoset s).symm z = ⟨0, z.toDiscrete⟩ := by rfl

@[simp, grind =] theorem orderIsoAntichainPoset_mk_zero (s : ℕ) (i : Fin s) :
    orderIsoAntichainPoset s ⟨0, i⟩ = AntichainPoset.ofDiscrete i := by rfl

/-- Canonical bijection between `CompleteMultipartitePoset ![s, 1]` and `FanPoset s`. -/
def equivFanPoset (s : ℕ) : CompleteMultipartitePoset ![s, 1] ≃ FanPoset s where
  toFun x :=
    if hx0 : x.layer.val = 0 then
      .leaf ⟨x.idx.val, x.idx.isLt.trans_eq (by have hl : x.layer = 0 := Fin.ext hx0; simp [hl])⟩
    else .top
  invFun
    | .leaf i => ⟨0, i⟩
    | .top => ⟨1, ⟨0, Nat.zero_lt_one⟩⟩
  left_inv x := by
    rcases x with ⟨l, a⟩; fin_cases l
    exacts [ext_val rfl rfl, ext_val rfl (Nat.lt_one_iff.mp (by simpa using a.isLt)).symm]
  right_inv y := by cases y <;> rfl

/-- Canonical order isomorphism `CompleteMultipartitePoset ![s, 1] ≃o FanPoset s` identifying
$K_{s, 1}$ with the $s$-fan poset $F_s$. -/
def orderIsoFanPoset (s : ℕ) : CompleteMultipartitePoset ![s, 1] ≃o FanPoset s where
  toEquiv := equivFanPoset s
  map_rel_iff' := by
    suffices ∀ b₁ b₂, b₁ ≤ b₂ ↔ (equivFanPoset s).symm b₁ ≤ (equivFanPoset s).symm b₂ by
      intro x y; rw [this, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    intro b₁ b₂
    (cases b₁ <;> cases b₂) <;> dsimp only [equivFanPoset, Equiv.coe_fn_symm_mk]
    · rw [FanPoset.leaf_le_leaf_iff]; exact (mk_le_mk_same_iff (t := ![s, 1]) (i := 0)).symm
    · exact iff_of_true (FanPoset.le_top_ctor _) (Or.inr (show (0 : Fin 2) < 1 by decide))
    · refine iff_of_false (FanPoset.not_top_le_leaf _) ?_; rw [le_iff]; rintro (heq | hlt)
      exacts [absurd (congrArg layer heq) (show (1 : Fin 2) ≠ 0 by decide),
        absurd hlt (show ¬ (1 : Fin 2) < 0 by decide)]
    · exact iff_of_true le_rfl le_rfl

@[simp, grind =] theorem orderIsoFanPoset_symm_leaf (s : ℕ) (i : Fin s) :
    (orderIsoFanPoset s).symm (.leaf i) = ⟨0, i⟩ := by rfl

@[simp, grind =] theorem orderIsoFanPoset_symm_top (s : ℕ) :
    (orderIsoFanPoset s).symm .top = ⟨1, ⟨0, Nat.zero_lt_one⟩⟩ := by rfl

@[simp, grind =] theorem orderIsoFanPoset_mk_zero (s : ℕ) (i : Fin s) :
    orderIsoFanPoset s ⟨0, i⟩ = .leaf i := by rfl

@[simp, grind =] theorem orderIsoFanPoset_mk_one (s : ℕ) (a : Fin 1) :
    orderIsoFanPoset s ⟨1, a⟩ = .top := by rfl

/-- Canonical bijection between `CompleteMultipartitePoset ![1, s]` and `CoFanPoset s`. -/
def equivCoFanPoset (s : ℕ) : CompleteMultipartitePoset ![1, s] ≃ CoFanPoset s where
  toFun x :=
    if hx0 : x.layer.val = 0 then .bot
    else .leaf ⟨x.idx.val, by
      have hlt : x.layer.val < 2 := x.layer.isLt
      have hl : x.layer = 1 := Fin.ext (by change x.layer.val = 1; omega)
      exact x.idx.isLt.trans_eq (by simp [hl])⟩
  invFun
    | .bot => ⟨0, ⟨0, Nat.zero_lt_one⟩⟩
    | .leaf j => ⟨1, j⟩
  left_inv x := by
    rcases x with ⟨l, a⟩; fin_cases l
    exacts [ext_val rfl (Nat.lt_one_iff.mp (by simpa using a.isLt)).symm, ext_val rfl rfl]
  right_inv y := by cases y <;> rfl

/-- Canonical order isomorphism `CompleteMultipartitePoset ![1, s] ≃o CoFanPoset s` identifying
$K_{1, s}$ with the $s$-fork (co-fan) poset $V_s$. -/
def orderIsoCoFanPoset (s : ℕ) : CompleteMultipartitePoset ![1, s] ≃o CoFanPoset s where
  toEquiv := equivCoFanPoset s
  map_rel_iff' := by
    suffices ∀ b₁ b₂, b₁ ≤ b₂ ↔ (equivCoFanPoset s).symm b₁ ≤ (equivCoFanPoset s).symm b₂ by
      intro x y; rw [this, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    intro b₁ b₂
    (cases b₁ <;> cases b₂) <;> dsimp only [equivCoFanPoset, Equiv.coe_fn_symm_mk]
    · exact iff_of_true le_rfl le_rfl
    · exact iff_of_true (CoFanPoset.bot_le_ctor _) (Or.inr (show (0 : Fin 2) < 1 by decide))
    · refine iff_of_false (CoFanPoset.not_leaf_le_bot _) ?_; rw [le_iff]; rintro (heq | hlt)
      exacts [absurd (congrArg layer heq) (show (1 : Fin 2) ≠ 0 by decide),
        absurd hlt (show ¬ (1 : Fin 2) < 0 by decide)]
    · rw [CoFanPoset.leaf_le_leaf_iff]; exact (mk_le_mk_same_iff (t := ![1, s]) (i := 1)).symm

@[simp, grind =] theorem orderIsoCoFanPoset_symm_bot (s : ℕ) :
    (orderIsoCoFanPoset s).symm .bot = ⟨0, ⟨0, Nat.zero_lt_one⟩⟩ := by rfl

@[simp, grind =] theorem orderIsoCoFanPoset_symm_leaf (s : ℕ) (j : Fin s) :
    (orderIsoCoFanPoset s).symm (.leaf j) = ⟨1, j⟩ := by rfl

@[simp, grind =] theorem orderIsoCoFanPoset_mk_zero (s : ℕ) (a : Fin 1) :
    orderIsoCoFanPoset s ⟨0, a⟩ = .bot := by rfl

@[simp, grind =] theorem orderIsoCoFanPoset_mk_one (s : ℕ) (j : Fin s) :
    orderIsoCoFanPoset s ⟨1, j⟩ = .leaf j := by rfl

end Basic

end CompleteMultipartitePoset

end Papers.arxiv_2204_03010
