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

public import Papers.arxiv_2204_03010.Defs

import Mathlib.Tactic.FinCases

/-!
# Spindle Posets

This module defines the $(r, s, t)$-spindle posets $S_{r, s, t}$ studied in Christian Winter,
*Poset Ramsey number $R(P, Q_n)$. I. Complete multipartite posets* (`arXiv:2204.03010v1`),
together with their constructor calculus, induced-embedding characterization into arbitrary partial
orders, and canonical order isomorphisms with chains, antichains, diamonds (`Order.DiamondPoset`),
and $s$-forks / co-fans (`Order.CoFanPoset`). All proofs rely only on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_03010.spindleSizes`, `Papers.arxiv_2204_03010.SpindlePoset`: layer sizes
  $(1, \dots, 1, s, 1, \dots, 1)$ and the complete $(r + 1 + t)$-partite spindle poset
  $S_{r, s, t}$.
- `Papers.arxiv_2204_03010.SpindlePoset.botChain`,
  `Papers.arxiv_2204_03010.SpindlePoset.mid`,
  `Papers.arxiv_2204_03010.SpindlePoset.topChain`,
  `Papers.arxiv_2204_03010.SpindlePoset.cases`,
  `Papers.arxiv_2204_03010.SpindlePoset.equivSum`,
  `Papers.arxiv_2204_03010.SpindlePoset.card`: vertex constructors, elimination principle, and
  cardinality `r + s + t`.
- `Papers.arxiv_2204_03010.SpindlePoset.nonempty_orderEmbedding_iff`,
  `Papers.arxiv_2204_03010.SpindlePoset.hasPosetPattern_iff`: induced-embedding characterization
  of $S_{r, s, t}$ into an arbitrary partial order.
- `Papers.arxiv_2204_03010.SpindlePoset.orderIsoFin`,
  `Papers.arxiv_2204_03010.SpindlePoset.orderIsoAntichainPoset`,
  `Papers.arxiv_2204_03010.SpindlePoset.orderIsoDiamondPoset`,
  `Papers.arxiv_2204_03010.SpindlePoset.orderIsoCoFanPoset`: specializations to chains
  ($S_{r, 1, t} \simeq_o \mathrm{Fin}\,(r + 1 + t)$), antichains ($S_{0, s, 0}$), diamonds
  ($S_{1, s, 1} \simeq_o D_s$), and $s$-forks ($S_{1, s, 0} \simeq_o V_s$, modeled by
  `Order.CoFanPoset`).

## Source correspondence

Corresponds to `Ramsey_multipartite-preprint.tex`:
- Section 1 (pp. 2–4, lines 180–253): definitions of spindles $S_{r, s, t}$, diamonds
  $D_s = S_{1, s, 1}$, and forks $V_s = S_{1, s, 0}$ (modeled by `Order.CoFanPoset`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_03010

open Order
open PaperLib.Order (AntichainPoset)

/-! ### Spindles -/

/-- Layer sizes `(1, …, 1, s, 1, …, 1)` of the `(r, s, t)`-spindle poset $S_{r, s, t}$ across its
`r + 1 + t` layers: `r` singleton layers below an `s`-element middle layer and `t` singleton layers
above it. -/
def spindleSizes (r s t : ℕ) : Fin (r + 1 + t) → ℕ :=
  fun i ↦ if i.val < r then 1 else if i.val = r then s else 1

theorem spindleSizes_def (r s t : ℕ) (i : Fin (r + 1 + t)) :
    spindleSizes r s t i = if i.val < r then 1 else if i.val = r then s else 1 := by rfl

@[simp, grind =] theorem spindleSizes_of_lt {r s t : ℕ} {i : Fin (r + 1 + t)} (hi : i.val < r) :
    spindleSizes r s t i = 1 := by simp [spindleSizes, hi]

@[simp, grind =] theorem spindleSizes_of_eq {r s t : ℕ} {i : Fin (r + 1 + t)} (hi : i.val = r) :
    spindleSizes r s t i = s := by simp [spindleSizes, hi]

@[simp, grind =] theorem spindleSizes_of_gt {r s t : ℕ} {i : Fin (r + 1 + t)} (hi : r < i.val) :
    spindleSizes r s t i = 1 := by
  have hlt : ¬ i.val < r := by omega
  have heq : ¬ i.val = r := by omega
  simp [spindleSizes, hlt, heq]

/-- At middle size `1`, every layer of `spindleSizes r 1 t` has size `1`. -/
@[simp] theorem spindleSizes_one_eq_one (r t : ℕ) (i : Fin (r + 1 + t)) :
    spindleSizes r 1 t i = 1 := by
  rcases lt_trichotomy i.val r with h | h | h
  exacts [spindleSizes_of_lt h, spindleSizes_of_eq h, spindleSizes_of_gt h]

/-- The `(r, s, t)`-spindle poset $S_{r, s, t}$: the complete `(r + 1 + t)`-partite poset formed by
an `r`-element bottom chain, an `s`-element middle antichain, and a `t`-element top chain. -/
@[expose]
def SpindlePoset (r s t : ℕ) : Type :=
  CompleteMultipartitePoset (spindleSizes r s t)

namespace SpindlePoset

/-- Partial order on `SpindlePoset r s t`. -/
instance instPartialOrder (r s t : ℕ) : PartialOrder (SpindlePoset r s t) :=
  inferInstanceAs (PartialOrder (CompleteMultipartitePoset (spindleSizes r s t)))

/-- Decidable equality on `SpindlePoset r s t`. -/
instance instDecidableEq (r s t : ℕ) : DecidableEq (SpindlePoset r s t) :=
  inferInstanceAs (DecidableEq (CompleteMultipartitePoset (spindleSizes r s t)))

/-- Decidable `(· ≤ ·)` on `SpindlePoset r s t`. -/
instance instDecidableLE (r s t : ℕ) : DecidableLE (SpindlePoset r s t) :=
  inferInstanceAs (DecidableLE (CompleteMultipartitePoset (spindleSizes r s t)))

/-- Decidable `(· < ·)` on `SpindlePoset r s t`. -/
instance instDecidableLT (r s t : ℕ) : DecidableLT (SpindlePoset r s t) :=
  inferInstanceAs (DecidableLT (CompleteMultipartitePoset (spindleSizes r s t)))

/-- `Fintype` instance on `SpindlePoset r s t`. -/
instance instFintype (r s t : ℕ) : Fintype (SpindlePoset r s t) :=
  inferInstanceAs (Fintype (CompleteMultipartitePoset (spindleSizes r s t)))

/-- `Finite` instance on `SpindlePoset r s t`. -/
instance instFinite (r s t : ℕ) : Finite (SpindlePoset r s t) :=
  inferInstanceAs (Finite (CompleteMultipartitePoset (spindleSizes r s t)))

/-- Order characterization on `SpindlePoset r s t` in terms of `layer`. -/
theorem le_iff {r s t : ℕ} {x y : SpindlePoset r s t} :
    x ≤ y ↔ x = y ∨ x.layer < y.layer := Iff.rfl

/-- Strict-order characterization on `SpindlePoset r s t` in terms of `layer`. -/
theorem lt_iff {r s t : ℕ} {x y : SpindlePoset r s t} :
    x < y ↔ x.layer < y.layer := Iff.rfl

/-- Equality of vertices in `SpindlePoset r s t` from `ℕ`-valued layer and index equalities. -/
theorem ext_val {r s t : ℕ} {x y : SpindlePoset r s t}
    (hl : x.layer.val = y.layer.val) (hi : x.idx.val = y.idx.val) : x = y :=
  CompleteMultipartitePoset.ext_val hl hi

/-- Tautological order isomorphism identifying `SpindlePoset r s t` with
`CompleteMultipartitePoset (spindleSizes r s t)`. -/
def orderIsoCompleteMultipartite (r s t : ℕ) :
    SpindlePoset r s t ≃o CompleteMultipartitePoset (spindleSizes r s t) :=
  OrderIso.refl (CompleteMultipartitePoset (spindleSizes r s t))

/-- The `i`-th vertex of the `r`-element bottom chain of `SpindlePoset r s t`. -/
def botChain {r s t : ℕ} (i : Fin r) : SpindlePoset r s t :=
  ⟨⟨i.val, by omega⟩,
    ⟨0, Nat.zero_lt_one.trans_eq (spindleSizes_of_lt (i := ⟨i.val, by omega⟩) i.isLt).symm⟩⟩

/-- The `j`-th vertex of the `s`-element middle antichain of `SpindlePoset r s t`. -/
def mid {r s t : ℕ} (j : Fin s) : SpindlePoset r s t :=
  ⟨⟨r, by omega⟩,
    ⟨j.val, j.isLt.trans_eq (spindleSizes_of_eq (i := ⟨r, by omega⟩) rfl).symm⟩⟩

/-- The `k`-th vertex of the `t`-element top chain of `SpindlePoset r s t`. -/
def topChain {r s t : ℕ} (k : Fin t) : SpindlePoset r s t :=
  ⟨⟨r + 1 + k.val, by omega⟩,
    ⟨0, Nat.zero_lt_one.trans_eq
      (spindleSizes_of_gt (i := ⟨r + 1 + k.val, by omega⟩) (by dsimp; omega)).symm⟩⟩

@[simp] theorem botChain_layer_val {r s t : ℕ} (i : Fin r) :
    (botChain i : SpindlePoset r s t).layer.val = i.val := by rfl

@[simp] theorem botChain_idx_val {r s t : ℕ} (i : Fin r) :
    (botChain i : SpindlePoset r s t).idx.val = 0 := by rfl

@[simp] theorem mid_layer_val {r s t : ℕ} (j : Fin s) :
    (mid j : SpindlePoset r s t).layer.val = r := by rfl

@[simp] theorem mid_idx_val {r s t : ℕ} (j : Fin s) :
    (mid j : SpindlePoset r s t).idx.val = j.val := by rfl

@[simp] theorem topChain_layer_val {r s t : ℕ} (k : Fin t) :
    (topChain k : SpindlePoset r s t).layer.val = r + 1 + k.val := by rfl

@[simp] theorem topChain_idx_val {r s t : ℕ} (k : Fin t) :
    (topChain k : SpindlePoset r s t).idx.val = 0 := by rfl

/-- `SpindlePoset r s t` is nonempty whenever `1 ≤ s`. -/
theorem nonempty_of_pos {r s t : ℕ} (hs : 1 ≤ s) : Nonempty (SpindlePoset r s t) :=
  ⟨mid ⟨0, hs⟩⟩

/-- Every vertex of `SpindlePoset r s t` belongs to `botChain`, `mid`, or `topChain`. -/
theorem eq_botChain_or_mid_or_topChain {r s t : ℕ} (x : SpindlePoset r s t) :
    (∃ i : Fin r, x = botChain i) ∨
      (∃ j : Fin s, x = mid j) ∨
      (∃ k : Fin t, x = topChain k) := by
  by_cases hlt : x.layer.val < r
  · exact Or.inl ⟨⟨x.layer.val, hlt⟩, ext_val rfl
      (Nat.lt_one_iff.mp (x.idx.isLt.trans_eq (spindleSizes_of_lt hlt)))⟩
  · by_cases heq : x.layer.val = r
    · exact Or.inr (Or.inl ⟨⟨x.idx.val, x.idx.isLt.trans_eq (spindleSizes_of_eq heq)⟩,
        ext_val heq rfl⟩)
    · have hgt : r < x.layer.val := by omega
      have hlayer : x.layer.val < r + 1 + t := x.layer.isLt
      exact Or.inr (Or.inr ⟨⟨x.layer.val - (r + 1), by omega⟩,
        ext_val (by dsimp [topChain]; omega)
          (Nat.lt_one_iff.mp (x.idx.isLt.trans_eq (spindleSizes_of_gt hgt)))⟩)

/-- Case analysis on a vertex of `SpindlePoset r s t` into `botChain i`, `mid j`, or `topChain k`.
-/
theorem cases {r s t : ℕ} {motive : SpindlePoset r s t → Prop}
    (hbot : ∀ i : Fin r, motive (botChain i))
    (hmid : ∀ j : Fin s, motive (mid j))
    (htop : ∀ k : Fin t, motive (topChain k))
    (x : SpindlePoset r s t) : motive x := by
  rcases eq_botChain_or_mid_or_topChain x with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
  exacts [hbot i, hmid j, htop k]

/-- Canonical bijection between `(Fin r ⊕ Fin s) ⊕ Fin t` and `SpindlePoset r s t`. -/
def equivSum (r s t : ℕ) : (Fin r ⊕ Fin s) ⊕ Fin t ≃ SpindlePoset r s t where
  toFun
    | Sum.inl (Sum.inl i) => botChain i
    | Sum.inl (Sum.inr j) => mid j
    | Sum.inr k => topChain k
  invFun x :=
    if hl : x.layer.val < r then Sum.inl (Sum.inl ⟨x.layer.val, hl⟩)
    else if heq : x.layer.val = r then
      Sum.inl (Sum.inr ⟨x.idx.val, x.idx.isLt.trans_eq (spindleSizes_of_eq heq)⟩)
    else Sum.inr ⟨x.layer.val - (r + 1), by have := x.layer.isLt; omega⟩
  left_inv u := by
    rcases u with (i | j) | k
    · simp [botChain, i.isLt]
    · simp [mid]
    · have h1 : ¬ (r + 1 + k.val < r) := by omega
      have h2 : ¬ (r + 1 + k.val = r) := by omega
      have h3 : r + 1 + k.val - (r + 1) = k.val := by omega
      simp [topChain, h1, h2, h3]
  right_inv x := by
    induction x using SpindlePoset.cases with
    | hbot i =>
      have hl : (botChain i : SpindlePoset r s t).layer.val < r := i.isLt
      simp only [hl, ↓reduceDIte]; rfl
    | hmid j =>
      have heq : (mid j : SpindlePoset r s t).layer.val = r := rfl
      simp only [heq, lt_irrefl, ↓reduceDIte]; rfl
    | htop k =>
      have h1 : ¬ (topChain k : SpindlePoset r s t).layer.val < r := by dsimp [topChain]; omega
      have h2 : ¬ (topChain k : SpindlePoset r s t).layer.val = r := by dsimp [topChain]; omega
      simp only [h1, h2, ↓reduceDIte]; exact ext_val (by dsimp [topChain]; omega) rfl

/-- The `(r, s, t)`-spindle poset `SpindlePoset r s t` has `r + s + t` vertices. -/
@[simp] theorem card (r s t : ℕ) : Fintype.card (SpindlePoset r s t) = r + s + t := by
  rw [← Fintype.card_congr (equivSum r s t), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]

@[simp, grind =] theorem botChain_inj {r s t : ℕ} {i₁ i₂ : Fin r} :
    (botChain i₁ : SpindlePoset r s t) = botChain i₂ ↔ i₁ = i₂ :=
  ⟨fun h ↦ Fin.ext (congrArg (fun x : SpindlePoset r s t ↦ x.layer.val) h), congrArg botChain⟩

@[simp, grind =] theorem mid_inj {r s t : ℕ} {j₁ j₂ : Fin s} :
    (mid j₁ : SpindlePoset r s t) = mid j₂ ↔ j₁ = j₂ :=
  ⟨fun h ↦ Fin.ext (congrArg (fun x : SpindlePoset r s t ↦ x.idx.val) h), congrArg mid⟩

@[simp, grind =] theorem topChain_inj {r s t : ℕ} {k₁ k₂ : Fin t} :
    (topChain k₁ : SpindlePoset r s t) = topChain k₂ ↔ k₁ = k₂ := by
  refine ⟨fun h ↦ ?_, congrArg topChain⟩
  have hv := congrArg (fun x : SpindlePoset r s t ↦ x.layer.val) h
  dsimp [topChain] at hv; exact Fin.ext (by omega)

@[simp] theorem botChain_ne_mid {r s t : ℕ} (i : Fin r) (j : Fin s) :
    (botChain i : SpindlePoset r s t) ≠ mid j := fun h ↦
  Nat.ne_of_lt i.isLt (congrArg (fun x : SpindlePoset r s t ↦ x.layer.val) h)

@[simp] theorem mid_ne_botChain {r s t : ℕ} (j : Fin s) (i : Fin r) :
    (mid j : SpindlePoset r s t) ≠ botChain i := (botChain_ne_mid i j).symm

@[simp] theorem botChain_ne_topChain {r s t : ℕ} (i : Fin r) (k : Fin t) :
    (botChain i : SpindlePoset r s t) ≠ topChain k := by
  intro h; have hv := congrArg (fun x : SpindlePoset r s t ↦ x.layer.val) h
  dsimp [botChain, topChain] at hv; have := i.isLt; omega

@[simp] theorem topChain_ne_botChain {r s t : ℕ} (k : Fin t) (i : Fin r) :
    (topChain k : SpindlePoset r s t) ≠ botChain i := (botChain_ne_topChain i k).symm

@[simp] theorem mid_ne_topChain {r s t : ℕ} (j : Fin s) (k : Fin t) :
    (mid j : SpindlePoset r s t) ≠ topChain k := by
  intro h; have hv := congrArg (fun x : SpindlePoset r s t ↦ x.layer.val) h
  dsimp [mid, topChain] at hv; omega

@[simp] theorem topChain_ne_mid {r s t : ℕ} (k : Fin t) (j : Fin s) :
    (topChain k : SpindlePoset r s t) ≠ mid j := (mid_ne_topChain j k).symm

@[simp, grind =] theorem botChain_lt_botChain_iff {r s t : ℕ} {i₁ i₂ : Fin r} :
    (botChain i₁ : SpindlePoset r s t) < botChain i₂ ↔ i₁ < i₂ := by
  rw [lt_iff, Fin.lt_def, Fin.lt_def]; rfl

@[simp] theorem botChain_lt_mid {r s t : ℕ} (i : Fin r) (j : Fin s) :
    (botChain i : SpindlePoset r s t) < mid j := by
  rw [lt_iff, Fin.lt_def]; exact i.isLt

@[simp] theorem botChain_lt_topChain {r s t : ℕ} (i : Fin r) (k : Fin t) :
    (botChain i : SpindlePoset r s t) < topChain k := by
  rw [lt_iff, Fin.lt_def]; dsimp [botChain, topChain]; have := i.isLt; omega

@[simp] theorem not_mid_lt_botChain {r s t : ℕ} (j : Fin s) (i : Fin r) :
    ¬ (mid j : SpindlePoset r s t) < botChain i := lt_asymm (botChain_lt_mid i j)

@[simp] theorem not_mid_lt_mid {r s t : ℕ} (j₁ j₂ : Fin s) :
    ¬ (mid j₁ : SpindlePoset r s t) < mid j₂ := by
  rw [lt_iff, Fin.lt_def]; exact lt_irrefl r

@[simp] theorem mid_lt_topChain {r s t : ℕ} (j : Fin s) (k : Fin t) :
    (mid j : SpindlePoset r s t) < topChain k := by
  rw [lt_iff, Fin.lt_def]; dsimp [mid, topChain]; omega

@[simp] theorem not_topChain_lt_botChain {r s t : ℕ} (k : Fin t) (i : Fin r) :
    ¬ (topChain k : SpindlePoset r s t) < botChain i := lt_asymm (botChain_lt_topChain i k)

@[simp] theorem not_topChain_lt_mid {r s t : ℕ} (k : Fin t) (j : Fin s) :
    ¬ (topChain k : SpindlePoset r s t) < mid j := lt_asymm (mid_lt_topChain j k)

@[simp, grind =] theorem topChain_lt_topChain_iff {r s t : ℕ} {k₁ k₂ : Fin t} :
    (topChain k₁ : SpindlePoset r s t) < topChain k₂ ↔ k₁ < k₂ := by
  rw [lt_iff, Fin.lt_def, Fin.lt_def]; dsimp [topChain]; omega

@[simp, grind =] theorem botChain_le_botChain_iff {r s t : ℕ} {i₁ i₂ : Fin r} :
    (botChain i₁ : SpindlePoset r s t) ≤ botChain i₂ ↔ i₁ ≤ i₂ := by
  rw [le_iff_eq_or_lt, botChain_inj, botChain_lt_botChain_iff, le_iff_eq_or_lt]

@[simp] theorem botChain_le_mid {r s t : ℕ} (i : Fin r) (j : Fin s) :
    (botChain i : SpindlePoset r s t) ≤ mid j := (botChain_lt_mid i j).le

@[simp] theorem botChain_le_topChain {r s t : ℕ} (i : Fin r) (k : Fin t) :
    (botChain i : SpindlePoset r s t) ≤ topChain k := (botChain_lt_topChain i k).le

@[simp] theorem not_mid_le_botChain {r s t : ℕ} (j : Fin s) (i : Fin r) :
    ¬ (mid j : SpindlePoset r s t) ≤ botChain i := not_le_of_gt (botChain_lt_mid i j)

@[simp, grind =] theorem mid_le_mid_iff {r s t : ℕ} {j₁ j₂ : Fin s} :
    (mid j₁ : SpindlePoset r s t) ≤ mid j₂ ↔ j₁ = j₂ := by
  rw [le_iff_eq_or_lt, mid_inj, iff_iff_eq]; simp

@[simp] theorem mid_le_topChain {r s t : ℕ} (j : Fin s) (k : Fin t) :
    (mid j : SpindlePoset r s t) ≤ topChain k := (mid_lt_topChain j k).le

@[simp] theorem not_topChain_le_botChain {r s t : ℕ} (k : Fin t) (i : Fin r) :
    ¬ (topChain k : SpindlePoset r s t) ≤ botChain i := not_le_of_gt (botChain_lt_topChain i k)

@[simp] theorem not_topChain_le_mid {r s t : ℕ} (k : Fin t) (j : Fin s) :
    ¬ (topChain k : SpindlePoset r s t) ≤ mid j := not_le_of_gt (mid_lt_topChain j k)

@[simp, grind =] theorem topChain_le_topChain_iff {r s t : ℕ} {k₁ k₂ : Fin t} :
    (topChain k₁ : SpindlePoset r s t) ≤ topChain k₂ ↔ k₁ ≤ k₂ := by
  rw [le_iff_eq_or_lt, topChain_inj, topChain_lt_topChain_iff, le_iff_eq_or_lt]

/-- The middle layer `Set.range SpindlePoset.mid` of `SpindlePoset r s t` is an antichain. -/
theorem isAntichain_mids (r s t : ℕ) :
    IsAntichain (· ≤ ·) (Set.range (mid : Fin s → SpindlePoset r s t)) := by
  rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩ hne hle
  exact hne (congrArg mid (mid_le_mid_iff.mp hle))

/-- Order embeddings `SpindlePoset r s t ↪o P` into a partial order `P` correspond to an
`r`-element bottom chain `botC : Fin r ↪o P`, an `s`-element antichain `A : Finset P`, and a
`t`-element top chain `topC : Fin t ↪o P` with `botC i < a < topC k` and `botC i < topC k`. -/
theorem nonempty_orderEmbedding_iff {r s t : ℕ} {P : Type*} [PartialOrder P] :
    Nonempty (SpindlePoset r s t ↪o P) ↔
      ∃ (botC : Fin r ↪o P) (A : Finset P) (topC : Fin t ↪o P),
        A.card = s ∧ IsAntichain (· ≤ ·) (A : Set P) ∧
          (∀ i, ∀ a ∈ A, botC i < a) ∧
          (∀ a ∈ A, ∀ k, a < topC k) ∧
          (∀ i k, botC i < topC k) := by
  classical
  constructor
  · rintro ⟨f⟩
    let botC : Fin r ↪o P :=
      OrderEmbedding.ofMapLEIff (fun i ↦ f (botChain i)) (fun i₁ i₂ ↦ by simp)
    let topC : Fin t ↪o P :=
      OrderEmbedding.ofMapLEIff (fun k ↦ f (topChain k)) (fun k₁ k₂ ↦ by simp)
    refine ⟨botC, Finset.univ.image (fun j : Fin s ↦ f (mid j)), topC, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ mid_inj.mp (f.injective h)),
        Finset.card_univ, Fintype.card_fin]
    · rintro a ha b hb hne hle
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
      obtain ⟨j₁, rfl⟩ := ha; obtain ⟨j₂, rfl⟩ := hb
      exact hne (congrArg (fun j ↦ f (mid j)) (mid_le_mid_iff.mp (f.le_iff_le.mp hle)))
    · intro i a ha
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha
      obtain ⟨j, rfl⟩ := ha; exact f.lt_iff_lt.mpr (botChain_lt_mid i j)
    · intro a ha k
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha
      obtain ⟨j, rfl⟩ := ha; exact f.lt_iff_lt.mpr (mid_lt_topChain j k)
    · intro i k; exact f.lt_iff_lt.mpr (botChain_lt_topChain i k)
  · rintro ⟨botC, A, topC, hcard, hanti, hbotA, hAtop, hbottop⟩
    let e : Fin s ≃ A := (A.equivFinOfCardEq hcard).symm
    let g : SpindlePoset r s t → P := fun x ↦
      if hl : x.layer.val < r then botC ⟨x.layer.val, hl⟩
      else if heq : x.layer.val = r then
        (e ⟨x.idx.val, x.idx.isLt.trans_eq (spindleSizes_of_eq heq)⟩ : P)
      else topC ⟨x.layer.val - (r + 1), by have := x.layer.isLt; omega⟩
    have hg_bot : ∀ i : Fin r, g (botChain i) = botC i := fun i ↦ by simp [g, botChain, i.isLt]
    have hg_mid : ∀ j : Fin s, g (mid j) = (e j : P) := fun j ↦ by simp [g, mid]
    have hg_top : ∀ k : Fin t, g (topChain k) = topC k := fun k ↦ by
      have hnot1 : ¬ (r + 1 + k.val < r) := by omega
      have hnot2 : ¬ (r + 1 + k.val = r) := by omega
      have hsub : r + 1 + k.val - (r + 1) = k.val := by omega
      simp [g, topChain, hnot1, hnot2, hsub]
    refine ⟨OrderEmbedding.ofMapLEIff g fun x y ↦ ?_⟩
    induction x using SpindlePoset.cases <;> induction y using SpindlePoset.cases
    · rw [hg_bot, hg_bot, botC.le_iff_le, botChain_le_botChain_iff]
    · rw [hg_bot, hg_mid]; exact iff_of_true (hbotA _ _ (e _).2).le (botChain_le_mid _ _)
    · rw [hg_bot, hg_top]; exact iff_of_true (hbottop _ _).le (botChain_le_topChain _ _)
    · rw [hg_mid, hg_bot]; exact iff_of_false (hbotA _ _ (e _).2).not_ge (not_mid_le_botChain _ _)
    · rw [hg_mid, hg_mid, mid_le_mid_iff]
      exact ⟨fun hle ↦ by_contra fun hne ↦ hanti (e _).2 (e _).2
        (fun h ↦ hne (e.injective (Subtype.ext h))) hle, fun h ↦ h ▸ le_rfl⟩
    · rw [hg_mid, hg_top]; exact iff_of_true (hAtop _ (e _).2 _).le (mid_le_topChain _ _)
    · rw [hg_top, hg_bot]; exact iff_of_false (hbottop _ _).not_ge (not_topChain_le_botChain _ _)
    · rw [hg_top, hg_mid]; exact iff_of_false (hAtop _ (e _).2 _).not_ge (not_topChain_le_mid _ _)
    · rw [hg_top, hg_top, topC.le_iff_le, topChain_le_topChain_iff]

/-- A partial order `P` contains an induced `SpindlePoset r s t`-pattern iff `P` contains an
`r`-element chain strictly below an `s`-element antichain strictly below a `t`-element chain (with
the bottom chain strictly below the top chain). -/
theorem hasPosetPattern_iff {r s t : ℕ} {P : Type*} [PartialOrder P] :
    HasPosetPattern (SpindlePoset r s t) P ↔
      ∃ (botC : Fin r ↪o P) (A : Finset P) (topC : Fin t ↪o P),
        A.card = s ∧ IsAntichain (· ≤ ·) (A : Set P) ∧
          (∀ i, ∀ a ∈ A, botC i < a) ∧
          (∀ a ∈ A, ∀ k, a < topC k) ∧
          (∀ i k, botC i < topC k) :=
  hasPosetPattern_iff_nonempty_orderEmbedding.trans nonempty_orderEmbedding_iff

/-- Canonical order isomorphism `SpindlePoset r 1 t ≃o Fin (r + 1 + t)` witnessing that a spindle
with middle layer size `1` is a chain on `r + 1 + t` vertices. -/
def orderIsoFin (r t : ℕ) : SpindlePoset r 1 t ≃o Fin (r + 1 + t) where
  toFun x := x.layer
  invFun i := ⟨i, ⟨0, Nat.zero_lt_one.trans_eq (spindleSizes_one_eq_one r t i).symm⟩⟩
  left_inv x := CompleteMultipartitePoset.ext_layer_idx rfl
    (Nat.lt_one_iff.mp (x.idx.isLt.trans_eq (spindleSizes_one_eq_one r t x.layer))).symm
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    simp only [le_iff]
    refine ⟨fun hle ↦ (lt_or_eq_of_le hle).elim Or.inr fun hl ↦ Or.inl ?_,
      fun h ↦ h.elim (fun e ↦ (congrArg CompleteMultipartitePoset.layer e).le) le_of_lt⟩
    exact CompleteMultipartitePoset.ext_layer_idx hl
      ((Nat.lt_one_iff.mp (x.idx.isLt.trans_eq (spindleSizes_one_eq_one r t x.layer))).trans
        (Nat.lt_one_iff.mp (y.idx.isLt.trans_eq (spindleSizes_one_eq_one r t y.layer))).symm)

@[simp, grind =] theorem orderIsoFin_apply (r t : ℕ) (x : SpindlePoset r 1 t) :
    orderIsoFin r t x = x.layer := by rfl

@[simp, grind =] theorem orderIsoFin_symm_apply (r t : ℕ) (i : Fin (r + 1 + t)) :
    (orderIsoFin r t).symm i =
      ⟨i, ⟨0, Nat.zero_lt_one.trans_eq (spindleSizes_one_eq_one r t i).symm⟩⟩ := by rfl

/-- Canonical order isomorphism `SpindlePoset 0 s 0 ≃o AntichainPoset (Fin s)` witnessing that
$S_{0, s, 0}$ is an `s`-element antichain. -/
def orderIsoAntichainPoset (s : ℕ) : SpindlePoset 0 s 0 ≃o AntichainPoset (Fin s) where
  toFun x := AntichainPoset.ofDiscrete ⟨x.idx.val, by
    have hl : x.layer.val = 0 := Nat.lt_one_iff.mp x.layer.isLt
    exact x.idx.isLt.trans_eq (spindleSizes_of_eq hl)⟩
  invFun z := mid z.toDiscrete
  left_inv x := by
    induction x using SpindlePoset.cases with
    | hbot i => exact i.elim0
    | hmid _ => rfl
    | htop k => exact k.elim0
  right_inv _ := AntichainPoset.ext rfl
  map_rel_iff' {x y} := by
    induction x using SpindlePoset.cases with
    | hbot i => exact i.elim0
    | htop k => exact k.elim0
    | hmid j₁ =>
      induction y using SpindlePoset.cases with
      | hbot i => exact i.elim0
      | htop k => exact k.elim0
      | hmid j₂ =>
        simp only [Equiv.coe_fn_mk, AntichainPoset.le_iff, AntichainPoset.ext_iff, mid_le_mid_iff]
        exact Fin.ext_iff.trans Fin.ext_iff.symm

@[simp, grind =] theorem orderIsoAntichainPoset_mid (s : ℕ) (j : Fin s) :
    orderIsoAntichainPoset s (mid j) = AntichainPoset.ofDiscrete j := by rfl

@[simp, grind =] theorem orderIsoAntichainPoset_symm_apply (s : ℕ) (z : AntichainPoset (Fin s)) :
    (orderIsoAntichainPoset s).symm z = mid z.toDiscrete := by rfl

/-- Canonical bijection between `SpindlePoset 1 s 1` and `DiamondPoset s`. -/
def equivDiamondPoset (s : ℕ) : SpindlePoset 1 s 1 ≃ DiamondPoset s where
  toFun x :=
    if x.layer.val = 0 then .bot
    else if heq : x.layer.val = 1 then
      .mid ⟨x.idx.val, x.idx.isLt.trans_eq (spindleSizes_of_eq heq)⟩
    else .top
  invFun
    | .bot => botChain 0
    | .mid j => mid j
    | .top => topChain 0
  left_inv x := by
    induction x using SpindlePoset.cases with
    | hbot i => fin_cases i; rfl
    | hmid _ => rfl
    | htop k => fin_cases k; rfl
  right_inv y := by cases y <;> rfl

/-- Canonical order isomorphism `SpindlePoset 1 s 1 ≃o DiamondPoset s` witnessing
$S_{1, s, 1} \simeq_o D_s$. -/
def orderIsoDiamondPoset (s : ℕ) : SpindlePoset 1 s 1 ≃o DiamondPoset s where
  toEquiv := equivDiamondPoset s
  map_rel_iff' := by
    suffices ∀ b₁ b₂, b₁ ≤ b₂ ↔ (equivDiamondPoset s).symm b₁ ≤ (equivDiamondPoset s).symm b₂ by
      intro x y; rw [this, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    intro b₁ b₂; cases b₁ <;> cases b₂ <;> simp [equivDiamondPoset, DiamondPoset.le_iff]

@[simp, grind =] theorem orderIsoDiamondPoset_botChain (s : ℕ) :
    orderIsoDiamondPoset s (botChain 0) = .bot := by rfl

@[simp, grind =] theorem orderIsoDiamondPoset_mid (s : ℕ) (j : Fin s) :
    orderIsoDiamondPoset s (mid j) = .mid j := by rfl

@[simp, grind =] theorem orderIsoDiamondPoset_topChain (s : ℕ) :
    orderIsoDiamondPoset s (topChain 0) = .top := by rfl

@[simp, grind =] theorem orderIsoDiamondPoset_symm_bot (s : ℕ) :
    (orderIsoDiamondPoset s).symm .bot = botChain 0 := by rfl

@[simp, grind =] theorem orderIsoDiamondPoset_symm_mid (s : ℕ) (j : Fin s) :
    (orderIsoDiamondPoset s).symm (.mid j) = mid j := by rfl

@[simp, grind =] theorem orderIsoDiamondPoset_symm_top (s : ℕ) :
    (orderIsoDiamondPoset s).symm .top = topChain 0 := by rfl

/-- Canonical bijection between `SpindlePoset 1 s 0` and `CoFanPoset s`. -/
def equivCoFanPoset (s : ℕ) : SpindlePoset 1 s 0 ≃ CoFanPoset s where
  toFun x :=
    if hx0 : x.layer.val = 0 then .bot
    else .leaf ⟨x.idx.val, by
      have hl : x.layer.val = 1 := by have := x.layer.isLt; omega
      exact x.idx.isLt.trans_eq (spindleSizes_of_eq hl)⟩
  invFun
    | .bot => botChain 0
    | .leaf j => mid j
  left_inv x := by
    induction x using SpindlePoset.cases with
    | hbot i => fin_cases i; rfl
    | hmid _ => rfl
    | htop k => exact k.elim0
  right_inv y := by cases y <;> rfl

/-- Canonical order isomorphism `SpindlePoset 1 s 0 ≃o CoFanPoset s` witnessing
$S_{1, s, 0} \simeq_o V_s$. -/
def orderIsoCoFanPoset (s : ℕ) : SpindlePoset 1 s 0 ≃o CoFanPoset s where
  toEquiv := equivCoFanPoset s
  map_rel_iff' := by
    suffices ∀ b₁ b₂, b₁ ≤ b₂ ↔ (equivCoFanPoset s).symm b₁ ≤ (equivCoFanPoset s).symm b₂ by
      intro x y; rw [this, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    intro b₁ b₂
    cases b₁ <;> cases b₂ <;> simp [equivCoFanPoset, CoFanPoset.le_iff]

@[simp, grind =] theorem orderIsoCoFanPoset_botChain (s : ℕ) :
    orderIsoCoFanPoset s (botChain 0) = .bot := by rfl

@[simp, grind =] theorem orderIsoCoFanPoset_mid (s : ℕ) (j : Fin s) :
    orderIsoCoFanPoset s (mid j) = .leaf j := by rfl

@[simp, grind =] theorem orderIsoCoFanPoset_symm_bot (s : ℕ) :
    (orderIsoCoFanPoset s).symm .bot = botChain 0 := by rfl

@[simp, grind =] theorem orderIsoCoFanPoset_symm_leaf (s : ℕ) (j : Fin s) :
    (orderIsoCoFanPoset s).symm (.leaf j) = mid j := by rfl

end SpindlePoset

end Papers.arxiv_2204_03010
