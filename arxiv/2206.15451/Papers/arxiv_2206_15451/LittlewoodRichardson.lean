module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nohra Hage, "A super
   Robinson-Schensted-Knuth correspondence with symmetry and the super Littlewood-Richardson
   rule", arXiv:2206.15451, https://arxiv.org/abs/2206.15451v3, DOI:
   https://doi.org/10.1007/s10801-026-01524-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2206_15451.LeftInsertion

import Mathlib.Order.Sum.Order

/-!
# The Super Littlewood--Richardson Rule

Formalization of Sections 4.1--4.2 (`SS:SuperLittlewoodRichardsonCoefficients` and
`SS:SuperLittlewoodRichardsonRule`) of Nohra Hage, "A super Robinson-Schensted-Knuth
correspondence with symmetry and the super Littlewood-Richardson rule" (`arXiv:2206.15451`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Super Littlewood--Richardson fibers and bijection (`LittlewoodRichardsonFibers`)**:
   `lrMulFiber` ($\mathbf{Yt}(\Sigma, \lambda, \mu, \dashv t)$), `lrSkewFiber`
   ($\mathbf{St}(\Sigma, \nu/\lambda, \dashv T)$), the explicit bijection `lrFiberEquiv`
   constructed via `rskSkewInsertS`, `superRSKSuperJeuDeTaquin`, and `superRSKEquiv`, the
   coefficient `superLRCoeff`, and `lrCoeff_independent` (`C:SuperLittlewoodRichardsonRule`).
2. **Super plactic $\mathbb{Z}$-algebra $R_\Sigma$, super Schur polynomials, and LR rule
   (`SuperPlacticAlgebraAndRule`)**: `tableauToPlactic`, the canonical $\mathbb{Z}$-algebra
   homomorphism `placticToMvPolynomial : MonoidAlgebra ℤ (SuperPlacticMonoid ε) →ₐ[ℤ]
   MvPolynomial α ℤ`, `superSchurPlactic` ($S_\lambda$), `superSkewSchurPlactic`
   ($S_{\nu/\lambda}$), `superSchurPoly` ($s_\lambda$), `superSkewSchurPoly` ($s_{\nu/\lambda}$),
   and `superLittlewoodRichardsonRule` (`T:SuperLittlewoodRichardsonRule`,
   `Eq:SuperLittlewoodRichardsonRule`).
3. **Worked verification and source erratum (`WorkedVerificationAndErrata`)**:
   explicit computation `exLR_coeff_eq_one` and counterexample
   `errata_non_hook_outer_lr_mismatch` witnessing the necessity of nonemptiness of
   `SuperTableau ε ν` in the skew Littlewood--Richardson rule and independence corollary.

## Main declarations

- `Papers.arxiv_2206_15451.lrMulFiber`, `Papers.arxiv_2206_15451.lrSkewFiber`,
  `Papers.arxiv_2206_15451.lrFiberEquiv`, `Papers.arxiv_2206_15451.superLRCoeff`,
  `Papers.arxiv_2206_15451.card_lrMulFiber`, `Papers.arxiv_2206_15451.card_lrSkewFiber`,
  `Papers.arxiv_2206_15451.lrCoeff_independent`
- `Papers.arxiv_2206_15451.tableauToPlactic`,
  `Papers.arxiv_2206_15451.placticToMvPolynomial`,
  `Papers.arxiv_2206_15451.superSchurPlactic`,
  `Papers.arxiv_2206_15451.superSkewSchurPlactic`,
  `Papers.arxiv_2206_15451.superSchurPoly`, `Papers.arxiv_2206_15451.superSkewSchurPoly`,
  `Papers.arxiv_2206_15451.superSchurPlactic_mul`,
  `Papers.arxiv_2206_15451.superSkewSchurPlactic_eq`,
  `Papers.arxiv_2206_15451.superSchurPoly_mul`,
  `Papers.arxiv_2206_15451.superSkewSchurPoly_eq`,
  `Papers.arxiv_2206_15451.superLittlewoodRichardsonRule`
- `Papers.arxiv_2206_15451.exLR_coeff_eq_one`,
  `Papers.arxiv_2206_15451.errata_non_hook_outer_lr_mismatch`

## Source correspondence

- `SuperRSK.tex`: Section 4 (`S:SuperLittelwoodRichardsonRule`),
  Section 4.1 (`SS:SuperLittlewoodRichardsonCoefficients`, `C:SuperLittlewoodRichardsonRule`),
  and Section 4.2 (`SS:SuperLittlewoodRichardsonRule`, `T:SuperLittlewoodRichardsonRule`,
  `Eq:SuperLittlewoodRichardsonRule`).

## Formalization Notes

- In `SuperRSK.tex:3630-3643, 3678-3681` (`T:SuperLittlewoodRichardsonRule` and
  `C:SuperLittlewoodRichardsonRule`), the skew identity
  $S_{\nu/\lambda} = \sum_\mu c_{\lambda,\mu}^\nu S_\mu$ and the skew-fiber equality
  $\#\mathbf{St}(\Sigma, \nu/\lambda, \dashv T) = c_{\lambda,\mu}^\nu$ require that the outer
  shape $\nu$ admits at least one super tableau over $\Sigma$ (`Nonempty (SuperTableau ε ν)`).
  Without this condition (for example, when $\Sigma$ is the $(1 \mid 0)$-hook alphabet `Fin 1`,
  $\lambda = (1, 1)$, $\nu = (2, 1)$, and $\mu = (1)$), $\mathbf{Yt}(\Sigma, \nu)$ is empty
  so $c_{\lambda,\mu}^\nu = 0$, whereas $S_{\nu/\lambda} = S_\mu \neq 0$ and
  $\#\mathbf{St}(\Sigma, \nu/\lambda, \dashv T) = 1$ (`errata_non_hook_outer_lr_mismatch`).
-/

public section

namespace Papers.arxiv_2206_15451

open SuperPlactic TauCeti List

section PrivateSkewAndRSKHelpers

private def rowIndexTableau (μ : YoungDiagram) :
    SuperTableau (fun _ : ℕ ↦ (0 : ZMod 2)) μ where
  entry i j := if (i, j) ∈ μ then some i else none
  isSome' h := by simp [h]
  zeros' h := by simp [h]
  row_rel' {i j₁ j₂ x y} hj h₂ hx hy := by
    rw [ite_eq_left (μ.up_left_mem le_rfl hj.le h₂)] at hx; rw [ite_eq_left h₂] at hy
    cases hx; cases hy; exact (superRowRel_refl_iff _ _).mpr rfl
  col_rel' {i₁ i₂ j x y} hi h₂ hx hy := by
    rw [ite_eq_left (μ.up_left_mem hi.le le_rfl h₂)] at hx; rw [ite_eq_left h₂] at hy
    cases hx; cases hy; exact superColRel_of_lt hi

private theorem rowIndexTableau_apply (μ : YoungDiagram) (i j : ℕ) :
    rowIndexTableau μ i j = if (i, j) ∈ μ then some i else none := rfl

private def sumLexParity {α₁ : Type*} (ε₁ : α₁ → ZMod 2) : ℕ ⊕ₗ α₁ → ZMod 2
  | Sum.inlₗ _ => 0 | Sum.inrₗ x => ε₁ x

private def inlLexEmb (α₁ : Type*) [LinearOrder α₁] : ℕ ↪o (ℕ ⊕ₗ α₁) where
  toFun := Sum.inlₗ
  inj' _ _ h := by cases h; rfl
  map_rel_iff' := Sum.Lex.inl_le_inl_iff

private def inrLexEmb (α₁ : Type*) [LinearOrder α₁] : α₁ ↪o (ℕ ⊕ₗ α₁) where
  toFun := Sum.inrₗ
  inj' _ _ h := by cases h; rfl
  map_rel_iff' := Sum.Lex.inr_le_inr_iff

private def sumToOpt {α₁ : Type*} (x : ℕ ⊕ₗ α₁) : Option α₁ :=
  match ofLex x with | Sum.inl _ => none | Sum.inr a => some a

private theorem sumToOpt_inl {α₁ : Type*} (n : ℕ) : sumToOpt (α₁ := α₁) (Sum.inlₗ n) = none :=
  rfl
private theorem sumToOpt_inr {α₁ : Type*} (a : α₁) : sumToOpt (Sum.inrₗ a) = some a := rfl

private def optFstInl {α₁ α₂ : Type*} (p : (ℕ ⊕ₗ α₁) × α₂) : Option (ℕ × α₂) :=
  match ofLex p.1 with | Sum.inl n => some (n, p.2) | Sum.inr _ => none

private def optFstInr {α₁ α₂ : Type*} (p : (ℕ ⊕ₗ α₁) × α₂) : Option (α₁ × α₂) :=
  match ofLex p.1 with | Sum.inl _ => none | Sum.inr a => some (a, p.2)

private theorem appendToRow_map {γ δ : Type*} (f : γ → δ) (a : γ) (k : ℕ)
    (rows : List (List γ)) :
    (appendToRow a k rows).map (List.map f) =
      appendToRow (f a) k (rows.map (List.map f)) := by
  induction rows generalizing k with
  | nil => simp | cons _ _ ih => cases k <;> simp [ih]

private theorem bind_getElem?_appendToRow {γ : Type*} (x : γ) {k : ℕ} {q : List (List γ)}
    (hk : k ≤ q.length) (i j : ℕ) :
    (appendToRow x k q)[i]?.bind (·[j]?) =
      if i = k ∧ j = (q.getD k []).length then some x else q[i]?.bind (·[j]?) := by
  induction q generalizing k i with
  | nil => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; cases i <;> cases j <;> simp
  | cons row q ih =>
    cases k with
    | zero =>
      cases i with
      | zero =>
        simp only [appendToRow_zero_cons, getElem?_cons_zero, Option.bind_some,
          getD_cons_zero, true_and]
        rcases lt_trichotomy j row.length with hj | rfl | hj
        · simp [hj.ne, List.getElem?_append_left hj]
        · simp
        · rw [List.getElem?_append_right hj.le, List.getElem?_singleton,
            ite_eq_right (by omega), List.getElem?_eq_none hj.le, ite_eq_right hj.ne']
      | succ i => simp [appendToRow_zero_cons]
    | succ k =>
      cases i with
      | zero => simp [appendToRow_succ_cons]
      | succ i =>
        simpa [appendToRow_succ_cons, getD_cons_succ] using ih (Nat.succ_le_succ_iff.mp hk) i

private theorem bind_getElem?_map_map {γ δ : Type*} (f : γ → δ) (L : List (List γ))
    (i j : ℕ) :
    (L.map (List.map f))[i]?.bind (·[j]?) = (L[i]?.bind (·[j]?)).map f := by
  rw [List.getElem?_map]; cases L[i]? with | none => rfl | some row => simp [List.getElem?_map]

private theorem superRowRel_map_orderEmbedding {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪o β) (ε : β → ZMod 2) (x y : α) :
    superRowRel (ε ∘ f) x y ↔ superRowRel ε (f x) (f y) := by
  rw [superRowRel_def, superRowRel_def]
  simp only [Function.comp_apply, f.lt_iff_lt, f.injective.eq_iff]

private theorem superColRel_map_orderEmbedding {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪o β) (ε : β → ZMod 2) (x y : α) :
    superColRel (ε ∘ f) x y ↔ superColRel ε (f x) (f y) := by
  rw [superColRel_def, superColRel_def]
  simp only [Function.comp_apply, f.lt_iff_lt, f.injective.eq_iff]

private theorem signedProdParity_map_fst {β₁ γ₁ β₂ : Type*} (f : β₁ → γ₁)
    (ε₁ : γ₁ → ZMod 2) (ε₂ : β₂ → ZMod 2) (x : β₁) (y : β₂) :
    signedProdParity ε₁ ε₂ (f x, y) = signedProdParity (ε₁ ∘ f) ε₂ (x, y) := rfl

private theorem isSignedTwoRowed_map_prod_fst_iff {β₁ γ₁ β₂ : Type*}
    [LinearOrder β₁] [LinearOrder γ₁] [LinearOrder β₂]
    (f : β₁ ↪o γ₁) (ε₁ : γ₁ → ZMod 2) (ε₂ : β₂ → ZMod 2) (u : List (β₁ × β₂)) :
    IsSignedTwoRowed ε₁ ε₂ (u.map (Prod.map f id)) ↔ IsSignedTwoRowed (ε₁ ∘ f) ε₂ u := by
  rw [isSignedTwoRowed_def, isSignedTwoRowed_def, pairwise_map]
  refine ⟨fun h ↦ h.imp fun {p q} hpq ↦ ?_, fun h ↦ h.imp fun {p q} hpq ↦ ?_⟩
  all_goals
    rcases p with ⟨x₁, y₁⟩; rcases q with ⟨x₂, y₂⟩
    rw [signedProdRowRel_def, signedProdLT_def] at hpq ⊢
    simpa [Prod.map, f.lt_iff_lt, f.injective.eq_iff, signedProdParity_map_fst] using hpq

private theorem signedProdRowRel_inr_inl_false {α₁ α₂ : Type*} [LinearOrder α₁] [LinearOrder α₂]
    (ε₁ : ℕ ⊕ₗ α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) {a : α₁} {n : ℕ} {b₁ b₂ : α₂}
    (h : signedProdRowRel ε₁ ε₂ (Sum.inrₗ a, b₁) (Sum.inlₗ n, b₂)) : False := by
  rw [signedProdRowRel_def, signedProdLT_def] at h
  rcases h with (hlt | ⟨heq, _⟩) | ⟨heq, _⟩
  · exact Sum.Lex.not_inr_le_inl hlt.le
  · cases congrArg ofLex heq
  · cases congrArg ofLex (congrArg Prod.fst heq)

private theorem split_signedTwoRowed_sumLex {α₁ α₂ : Type*} [LinearOrder α₁] [LinearOrder α₂]
    {ε₁ : ℕ ⊕ₗ α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2} {W : List ((ℕ ⊕ₗ α₁) × α₂)}
    (hW : IsSignedTwoRowed ε₁ ε₂ W) :
    W = (W.filterMap optFstInl).map (Prod.map Sum.inlₗ id) ++
      (W.filterMap optFstInr).map (Prod.map Sum.inrₗ id) := by
  induction W with
  | nil => rfl
  | cons p W ih =>
    rw [isSignedTwoRowed_def, pairwise_cons] at hW
    have ih' := ih ((isSignedTwoRowed_def _ _ _).mpr hW.2)
    cases hp : ofLex p.1 with
    | inl n =>
      have hp' : p.1 = Sum.inlₗ n := ofLex.injective hp
      have h1 : (p :: W).filterMap optFstInl = (n, p.2) :: W.filterMap optFstInl := by
        simp [optFstInl, hp]
      have h2 : (p :: W).filterMap optFstInr = W.filterMap optFstInr := by
        simp [optFstInr, hp]
      rw [h1, h2, map_cons, cons_append]
      exact congrArg₂ (· :: ·) (Prod.ext hp' rfl) ih'
    | inr a =>
      have hp' : p.1 = Sum.inrₗ a := ofLex.injective hp
      have hnil : W.filterMap optFstInl = [] := by
        rw [filterMap_eq_nil_iff]; intro q hq
        cases hq1 : ofLex q.1 with
        | inl n =>
          exfalso; have hrel := hW.1 q hq
          rw [show p = (Sum.inrₗ a, p.2) from Prod.ext hp' rfl,
            show q = (Sum.inlₗ n, q.2) from Prod.ext (ofLex.injective hq1) rfl] at hrel
          exact signedProdRowRel_inr_inl_false ε₁ ε₂ hrel
        | inr _ => simp [optFstInl, hq1]
      have h1 : (p :: W).filterMap optFstInl = W.filterMap optFstInl := by
        simp [optFstInl, hp]
      have h2 : (p :: W).filterMap optFstInr = (a, p.2) :: W.filterMap optFstInr := by
        simp [optFstInr, hp]
      rw [h1, h2, hnil, map_nil, nil_append, map_cons]
      exact congrArg₂ (· :: ·) (Prod.ext hp' rfl) (by simpa [hnil] using ih')

private def combWords {α₁ α₂ : Type*} (u : List (ℕ × α₂)) (v : List (α₁ × α₂)) :
    List ((ℕ ⊕ₗ α₁) × α₂) :=
  u.map (Prod.map Sum.inlₗ id) ++ v.map (Prod.map Sum.inrₗ id)

private theorem filterMap_combWords {α₁ α₂ : Type*}
    (u : List (ℕ × α₂)) (v : List (α₁ × α₂)) :
    (combWords u v).filterMap optFstInl = u ∧ (combWords u v).filterMap optFstInr = v := by
  rw [combWords, filterMap_append, filterMap_append, filterMap_map, filterMap_map,
    filterMap_map, filterMap_map]
  have h1 : u.filterMap (optFstInl (α₁ := α₁) ∘ Prod.map Sum.inlₗ id) = u := by
    induction u with | nil => rfl | cons p u ih => simpa [optFstInl] using ih
  have h4 : v.filterMap (optFstInr (α₁ := α₁) ∘ Prod.map Sum.inrₗ id) = v := by
    induction v with | nil => rfl | cons p v ih => simpa [optFstInr] using ih
  have h2 : v.filterMap (optFstInl (α₁ := α₁) ∘ Prod.map Sum.inrₗ id) = [] :=
    filterMap_eq_nil_iff.mpr fun p _ ↦ by simp [optFstInl]
  have h3 : u.filterMap (optFstInr (α₁ := α₁) ∘ Prod.map Sum.inlₗ id) = [] :=
    filterMap_eq_nil_iff.mpr fun p _ ↦ by simp [optFstInr]
  exact ⟨by rw [h1, h2, append_nil], by rw [h3, h4, nil_append]⟩

private theorem superRSKRows_map_prod_fst {γ₁ γ₂ δ : Type*} [LinearOrder δ]
    (f : γ₁ → γ₂) (ε₂ : δ → ZMod 2) (u : List (γ₁ × δ)) :
    (superRSKRows ε₂ (u.map (Prod.map f id))).1 = (superRSKRows ε₂ u).1 ∧
      (superRSKRows ε₂ (u.map (Prod.map f id))).2 =
        (superRSKRows ε₂ u).2.map (List.map f) := by
  induction u using reverseRecOn with
  | nil => simp
  | append_singleton u xy ih =>
    rw [map_append, map_singleton, superRSKRows_append_singleton,
      superRSKRows_append_singleton, ih.1, ih.2]
    exact ⟨rfl, (appendToRow_map f xy.1 _ _).symm⟩

private theorem superRSKRows_append {γ₁ γ₂ : Type*} [LinearOrder γ₂]
    (ε₂ : γ₂ → ZMod 2) (u v : List (γ₁ × γ₂)) :
    superRSKRows ε₂ (u ++ v) = v.foldl (fun p xy ↦
      (superRowInsert ε₂ xy.2 p.1, appendToRow xy.1 (superRowInsertIndex ε₂ xy.2 p.1) p.2))
      (superRSKRows ε₂ u) := by
  rw [superRSKRows_def, superRSKRows_def, foldl_append]

private theorem superRSKRows_combWords_inl_iff {α₁ α₂ : Type*} [LinearOrder α₂]
    (ε₂ : α₂ → ZMod 2) (u : List (ℕ × α₂)) (v : List (α₁ × α₂)) (i j n : ℕ) :
    (superRSKRows ε₂ (combWords u v)).2[i]?.bind (·[j]?) = some (Sum.inlₗ n) ↔
      (superRSKRows ε₂ u).2[i]?.bind (·[j]?) = some n := by
  induction v using reverseRecOn with
  | nil =>
    rw [combWords, map_nil, append_nil, (superRSKRows_map_prod_fst _ ε₂ u).2,
      bind_getElem?_map_map]
    cases (superRSKRows ε₂ u).2[i]?.bind (·[j]?) with
    | none => simp
    | some k =>
      simp only [Option.map_some, Option.some.injEq]
      exact ⟨fun h ↦ by cases congrArg ofLex h; rfl, fun h ↦ h ▸ rfl⟩
  | append_singleton v xy ih =>
    rw [combWords, map_append, map_singleton, ← append_assoc]
    change (superRSKRows ε₂ (combWords u v ++ [(Sum.inrₗ xy.1, xy.2)])).2[i]?.bind (·[j]?) =
      some (Sum.inlₗ n) ↔ _
    rw [superRSKRows_append_singleton]
    have hk : superRowInsertIndex ε₂ xy.2 (superRSKRows ε₂ (combWords u v)).1 ≤
        (superRSKRows ε₂ (combWords u v)).2.length := by
      rw [length_superRSKRows_snd]; exact superRowInsertIndex_le_length _ _ _
    rw [bind_getElem?_appendToRow _ hk i j]
    split_ifs with h
    · constructor
      · intro heq; cases congrArg ofLex (Option.some.inj heq)
      · intro hu
        have ih' := ih.mpr hu
        have hnone : (superRSKRows ε₂ (combWords u v)).2[i]?.bind (·[j]?) = none := by
          rcases h with ⟨rfl, rfl⟩
          set k := superRowInsertIndex ε₂ xy.2 (superRSKRows ε₂ (combWords u v)).1
          rw [List.getD_eq_getElem?_getD]
          cases (superRSKRows ε₂ (combWords u v)).2[k]? with
          | none => rfl | some row => simp
        rw [hnone] at ih'; cases ih'
    · exact ih

private theorem foldl_skew_eq_map_sumToOpt {α₁ α₂ : Type*} [LinearOrder α₂] {ε₂ : α₂ → ZMod 2}
    (v : List (α₁ × α₂)) (t₀ : List (List α₂)) (q₀ : List (List (ℕ ⊕ₗ α₁))) :
    let stepSum := fun (p : List (List α₂) × List (List (ℕ ⊕ₗ α₁))) (xy : α₁ × α₂) ↦
      (superRowInsert ε₂ xy.2 p.1,
        appendToRow (Sum.inrₗ xy.1) (superRowInsertIndex ε₂ xy.2 p.1) p.2)
    let stepOpt := fun (p : List (List α₂) × List (List (Option α₁))) (xy : α₁ × α₂) ↦
      (superRowInsert ε₂ xy.2 p.1,
        appendToRow (some xy.1) (superRowInsertIndex ε₂ xy.2 p.1) p.2)
    (v.foldl stepOpt (t₀, q₀.map (List.map sumToOpt))).1 = (v.foldl stepSum (t₀, q₀)).1 ∧
      (v.foldl stepOpt (t₀, q₀.map (List.map sumToOpt))).2 =
        (v.foldl stepSum (t₀, q₀)).2.map (List.map sumToOpt) := by
  induction v using reverseRecOn with
  | nil => exact ⟨rfl, rfl⟩
  | append_singleton v xy ih =>
    simp only [foldl_append, foldl_cons, foldl_nil]
    have hsum : (some xy.1 : Option α₁) = sumToOpt (Sum.inrₗ xy.1) := rfl
    rw [ih.1, ih.2, hsum, ← appendToRow_map (sumToOpt (α₁ := α₁)) (Sum.inrₗ xy.1)]
    exact ⟨rfl, rfl⟩

private theorem sigma_pair_toRows {β₁ β₂ : Type*} [LinearOrder β₁] [LinearOrder β₂]
    {δ₁ : β₁ → ZMod 2} {δ₂ : β₂ → ZMod 2} {μ₁ μ₂ : YoungDiagram}
    {T₁ : SuperTableau δ₂ μ₁} {Q₁ : SuperTableau δ₁ μ₁}
    {T₂ : SuperTableau δ₂ μ₂} {Q₂ : SuperTableau δ₁ μ₂}
    (h : (⟨μ₁, T₁, Q₁⟩ : Σ μ : YoungDiagram, SuperTableau δ₂ μ × SuperTableau δ₁ μ) =
      ⟨μ₂, T₂, Q₂⟩) : T₁.toRows = T₂.toRows ∧ Q₁.toRows = Q₂.toRows := by
  obtain ⟨hμ, hp⟩ := Sigma.ext_iff.mp h; subst hμ
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hp); exact ⟨rfl, rfl⟩

private theorem sigma_pair_mk_ext {β₁ β₂ : Type*} [LinearOrder β₁] [LinearOrder β₂]
    {δ₁ : β₁ → ZMod 2} {δ₂ : β₂ → ZMod 2} {μ₁ μ₂ : YoungDiagram}
    {T₁ : SuperTableau δ₂ μ₁} {Q₁ : SuperTableau δ₁ μ₁}
    {T₂ : SuperTableau δ₂ μ₂} {Q₂ : SuperTableau δ₁ μ₂}
    (hμ : μ₁ = μ₂) (hT : T₁.toRows = T₂.toRows) (hQ : ∀ i j, Q₁ i j = Q₂ i j) :
    (⟨μ₁, T₁, Q₁⟩ : Σ μ : YoungDiagram, SuperTableau δ₂ μ × SuperTableau δ₁ μ) =
      ⟨μ₂, T₂, Q₂⟩ := by
  subst hμ
  exact congrArg (fun p ↦ (⟨μ₁, p⟩ : Σ μ, SuperTableau δ₂ μ × SuperTableau δ₁ μ))
    (Prod.ext (SuperTableau.toRows_injective hT) (SuperTableau.ext hQ))

private theorem toRows_bind_getElem?_eq {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {μ : YoungDiagram} (T : SuperTableau ε μ) (i j : ℕ) :
    T.toRows[i]?.bind (·[j]?) = T i j := by
  have h := SuperTableau.toRows_injective
    (SuperTableau.toRows_ofRows T.isSuperTableauRows_toRows T.map_length_toRows)
  exact (SuperTableau.ofRows_apply T.isSuperTableauRows_toRows T.map_length_toRows i j).symm.trans
    (congrArg (fun (U : SuperTableau ε μ) ↦ U i j) h)

private def skewPreArray {α₂ : Type*} [LinearOrder α₂] (ε₂ : α₂ → ZMod 2)
    {μ : YoungDiagram} (t : SuperTableau ε₂ μ) :
    { w' : List (ℕ × α₂) // IsSignedTwoRowed (fun _ : ℕ ↦ (0 : ZMod 2)) ε₂ w' } :=
  (superRSKEquiv (fun _ : ℕ ↦ (0 : ZMod 2)) ε₂).symm ⟨μ, t, rowIndexTableau μ⟩

private theorem superRSKRows_skewPreArray {α₂ : Type*} [LinearOrder α₂] (ε₂ : α₂ → ZMod 2)
    {μ : YoungDiagram} (t : SuperTableau ε₂ μ) :
    superRSKRows ε₂ (skewPreArray ε₂ t).1 = (t.toRows, (rowIndexTableau μ).toRows) := by
  have h := (superRSKEquiv (fun _ : ℕ ↦ (0 : ZMod 2)) ε₂).apply_symm_apply
    ⟨μ, t, rowIndexTableau μ⟩
  change superRSKEquiv (fun _ ↦ 0) ε₂ (skewPreArray ε₂ t) = ⟨μ, t, rowIndexTableau μ⟩ at h
  rw [superRSKEquiv_apply] at h; obtain ⟨hT, hQ⟩ := sigma_pair_toRows h
  rw [toRows_superRSK_T] at hT; rw [toRows_superRSK_Q] at hQ; exact Prod.ext hT hQ

private theorem skewPreArray_Q_entry {α₂ : Type*} [LinearOrder α₂] (ε₂ : α₂ → ZMod 2)
    {μ : YoungDiagram} (t : SuperTableau ε₂ μ) (i j : ℕ) :
    (superRSKRows ε₂ (skewPreArray ε₂ t).1).2[i]?.bind (·[j]?) = rowIndexTableau μ i j := by
  rw [congrArg Prod.snd (superRSKRows_skewPreArray ε₂ t), toRows_bind_getElem?_eq]

private def skewCombinedWord {α₁ α₂ : Type*} [LinearOrder α₂] (ε₂ : α₂ → ZMod 2)
    {μ : YoungDiagram} (t : SuperTableau ε₂ μ) (w : List (α₁ × α₂)) :
    List ((ℕ ⊕ₗ α₁) × α₂) := combWords (skewPreArray ε₂ t).1 w

private theorem isSignedTwoRowed_skewCombinedWord {α₁ α₂ : Type*}
    [LinearOrder α₁] [LinearOrder α₂] {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2}
    {μ : YoungDiagram} (t : SuperTableau ε₂ μ) {w : List (α₁ × α₂)}
    (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    IsSignedTwoRowed (sumLexParity ε₁) ε₂ (skewCombinedWord ε₂ t w) := by
  rw [skewCombinedWord, combWords, isSignedTwoRowed_def, pairwise_append]
  refine ⟨(isSignedTwoRowed_map_prod_fst_iff (inlLexEmb α₁) (sumLexParity ε₁) ε₂
      (skewPreArray ε₂ t).1).mpr (skewPreArray ε₂ t).2,
    (isSignedTwoRowed_map_prod_fst_iff (inrLexEmb α₁) (sumLexParity ε₁) ε₂ w).mpr hw,
    fun p hp q hq ↦ ?_⟩
  obtain ⟨p', _, rfl⟩ := mem_map.mp hp; obtain ⟨q', _, rfl⟩ := mem_map.mp hq
  exact Or.inl (Or.inl (Sum.Lex.inl_lt_inr p'.1 q'.1))

private theorem superRSKRows_skewCombinedWord {α₁ α₂ : Type*} [LinearOrder α₂]
    (ε₂ : α₂ → ZMod 2) {μ : YoungDiagram} (t : SuperTableau ε₂ μ) (w : List (α₁ × α₂)) :
    (superRSKRows ε₂ (skewCombinedWord ε₂ t w)).1 = (rskSkewInsertRows ε₂ w t.toRows).1 ∧
      (rskSkewInsertRows ε₂ w t.toRows).2 =
        (superRSKRows ε₂ (skewCombinedWord ε₂ t w)).2.map (List.map sumToOpt) := by
  have hpre := superRSKRows_map_prod_fst (Sum.inlₗ : ℕ → ℕ ⊕ₗ α₁) ε₂ (skewPreArray ε₂ t).1
  rw [superRSKRows_skewPreArray] at hpre; dsimp only at hpre
  have hfold := foldl_skew_eq_map_sumToOpt (ε₂ := ε₂) w t.toRows
    ((rowIndexTableau μ).toRows.map (List.map (Sum.inlₗ (β := α₁))))
  have hmap_none : ((rowIndexTableau μ).toRows.map (List.map (Sum.inlₗ (β := α₁)))).map
      (List.map (sumToOpt (α₁ := α₁))) = t.toRows.map (List.map fun _ ↦ (none : Option α₁)) := by
    rw [map_map]; refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
    exact List.ext_getElem (by simp) fun j _ _ ↦ by simp [sumToOpt_inl]
  have hpre' : superRSKRows ε₂ ((skewPreArray ε₂ t).1.map (Prod.map Sum.inlₗ id)) =
      (t.toRows, (rowIndexTableau μ).toRows.map (List.map (Sum.inlₗ (β := α₁)))) :=
    Prod.ext hpre.1 hpre.2
  have hcomb : superRSKRows ε₂ (skewCombinedWord ε₂ t w) =
      w.foldl (fun p xy ↦ (superRowInsert ε₂ xy.2 p.1,
        appendToRow (Sum.inrₗ xy.1) (superRowInsertIndex ε₂ xy.2 p.1) p.2))
        (t.toRows, (rowIndexTableau μ).toRows.map (List.map (Sum.inlₗ (β := α₁)))) := by
    rw [skewCombinedWord, combWords, superRSKRows_append, foldl_map, hpre']; rfl
  rw [rskSkewInsertRows_def, ← hmap_none, hcomb]; exact ⟨hfold.1.symm, hfold.2⟩

private theorem rskSkewInsertRows_fst_eq_foldl {α₁ α₂ : Type*} [LinearOrder α₂]
    (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) (tRows : List (List α₂)) :
    (rskSkewInsertRows ε₂ w tRows).1 =
      (w.map Prod.snd).foldl (fun rows y ↦ superRowInsert ε₂ y rows) tRows := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w xy ih => simp [rskSkewInsertRows_append_singleton, ih]

private theorem superRS_fst_append {α : Type*} [LinearOrder α] (ε : α → ZMod 2) (u v : List α) :
    (superRS ε (u ++ v)).1 = v.foldl (fun r x ↦ superRowInsert ε x r) (superRS ε u).1 := by
  induction v using reverseRecOn with
  | nil => simp
  | append_singleton v x ih =>
    rw [← append_assoc, superRS_append_singleton, foldl_append, foldl_cons, foldl_nil, ih]

private theorem rskSkewInsertT_eq_tableauStar {α : Type*} [LinearOrder α] (ε : α → ZMod 2)
    {lam μ : YoungDiagram} (t' : SuperTableau ε lam) (t'' : SuperTableau ε μ)
    {w : List (α × α)} (hwT : (superRSK_T ε w).toRows = t''.toRows) :
    (⟨rskSkewInsertShape ε w t', rskSkewInsertT ε w t'⟩ : Σ κ, SuperTableau ε κ) =
      tableauStar ⟨lam, t'⟩ ⟨μ, t''⟩ := by
  rw [sigma_superTableau_eq_iff_toRows, toRows_rskSkewInsertT, rskSkewInsertRows_fst_eq_foldl,
    toRows_tableauStar, superRS_fst_append, SuperTableau.superRS_fst_colReading]
  have hrel : SuperPlacticRel ε (w.map Prod.snd) t''.colReading := by
    rw [crossSectionProperty_rows, ← superRSKRows_fst_eq_superRS, ← toRows_superRSK_T, hwT,
      SuperTableau.superRS_fst_colReading]
  have hrows := superRS_fst_eq_of_superPlacticRel (hrel.append_left t'.colReading)
  rw [superRS_fst_append, superRS_fst_append, SuperTableau.superRS_fst_colReading] at hrows
  exact hrows

private theorem le_of_tableauStar {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {lam μ ν : YoungDiagram} {t' : SuperTableau ε lam} {t'' : SuperTableau ε μ}
    {t : SuperTableau ε ν} (h : tableauStar ⟨lam, t'⟩ ⟨μ, t''⟩ = ⟨ν, t⟩) : lam ≤ ν := by
  let w := (superRSKEquiv ε ε).symm ⟨μ, t'', t''⟩
  have hw := (superRSKEquiv ε ε).apply_symm_apply ⟨μ, t'', t''⟩
  rw [superRSKEquiv_apply] at hw; obtain ⟨hwT, _⟩ := sigma_pair_toRows hw
  have hst := rskSkewInsertT_eq_tableauStar ε t' t'' hwT; rw [h] at hst
  have hsh : rskSkewInsertShape ε w.1 t' = ν := congrArg Sigma.fst hst
  exact hsh ▸ (rskSkewInsertS ε ε w.1 t' w.2).le

private theorem card_of_tableauStar {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {lam μ : YoungDiagram} (t' : SuperTableau ε lam) (t'' : SuperTableau ε μ) :
    (tableauStar ⟨lam, t'⟩ ⟨μ, t''⟩).1.card = lam.card + μ.card := by
  rw [tableauStar_def, SuperTableau.card_wordShape, length_append,
    SuperTableau.length_colReading, SuperTableau.length_colReading]

private def combineWithRowIndex {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {lam ν : YoungDiagram} (hle : lam ≤ ν) (S : SuperSkewTableau ε lam ν) :
    SuperTableau (sumLexParity ε) ν where
  entry i j := if (i, j) ∈ lam then some (Sum.inlₗ i) else (S i j).map Sum.inrₗ
  isSome' {i j} hν := by
    by_cases hlam : (i, j) ∈ lam
    · simp [hlam]
    · simp [hlam, S.isSome hlam hν]
  zeros' {i j} hν := by
    rw [ite_eq_right (fun hc ↦ hν (hle hc)), S.none_of_notMem_outer hν, Option.map_none]
  row_rel' {i j₁ j₂ x y} hj h₂ hx hy := by
    by_cases h1 : (i, j₁) ∈ lam <;> by_cases h2 : (i, j₂) ∈ lam
    · rw [ite_eq_left h1] at hx; rw [ite_eq_left h2] at hy
      cases hx; cases hy; exact (superRowRel_refl_iff _ _).mpr rfl
    · rw [ite_eq_left h1] at hx; rw [ite_eq_right h2] at hy; cases hx
      obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp hy
      exact superRowRel_of_lt (Sum.Lex.inl_lt_inr i b)
    · exact absurd (lam.up_left_mem le_rfl hj.le h2) h1
    · rw [ite_eq_right h1] at hx; rw [ite_eq_right h2] at hy
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hy
      exact (superRowRel_map_orderEmbedding (inrLexEmb α) (sumLexParity ε) a b).mp
        (S.row_rel' hj h1 h₂ ha hb)
  col_rel' {i₁ i₂ j x y} hi h₂ hx hy := by
    by_cases h1 : (i₁, j) ∈ lam <;> by_cases h2 : (i₂, j) ∈ lam
    · rw [ite_eq_left h1] at hx; rw [ite_eq_left h2] at hy
      cases hx; cases hy; exact superColRel_of_lt (Sum.Lex.inl_lt_inl_iff.mpr hi)
    · rw [ite_eq_left h1] at hx; rw [ite_eq_right h2] at hy; cases hx
      obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp hy
      exact superColRel_of_lt (Sum.Lex.inl_lt_inr i₁ b)
    · exact absurd (lam.up_left_mem hi.le le_rfl h2) h1
    · rw [ite_eq_right h1] at hx; rw [ite_eq_right h2] at hy
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hy
      exact (superColRel_map_orderEmbedding (inrLexEmb α) (sumLexParity ε) a b).mp
        (S.col_rel' hi h1 h₂ ha hb)

private theorem combineWithRowIndex_apply {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {lam ν : YoungDiagram} (hle : lam ≤ ν) (S : SuperSkewTableau ε lam ν) (i j : ℕ) :
    combineWithRowIndex hle S i j =
      if (i, j) ∈ lam then some (Sum.inlₗ i) else (S i j).map Sum.inrₗ := rfl

private theorem superTableau_cast_toRows {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {μ₁ μ₂ : YoungDiagram} (h : μ₁ = μ₂) (t : SuperTableau ε μ₁) :
    (h ▸ t : SuperTableau ε μ₂).toRows = t.toRows := by subst h; rfl

private theorem superTableau_cast_apply {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {μ₁ μ₂ : YoungDiagram} (h : μ₁ = μ₂) (t : SuperTableau ε μ₁) (i j : ℕ) :
    (h ▸ t : SuperTableau ε μ₂) i j = t i j := by subst h; rfl

private theorem superTableau_sigma_cast {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {μ₁ μ₂ : YoungDiagram} (h : μ₁ = μ₂) (t : SuperTableau ε μ₁) :
    (⟨μ₂, h ▸ t⟩ : Σ κ, SuperTableau ε κ) = ⟨μ₁, t⟩ := by subst h; rfl

private theorem superTableau_sigma_cast_pair {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    (p : Σ κ, SuperTableau ε κ) {μ₂ : YoungDiagram} (h : p.1 = μ₂) :
    (⟨μ₂, h ▸ p.2⟩ : Σ κ, SuperTableau ε κ) = p := by
  rcases p with ⟨μ₁, t⟩; dsimp only at h; subst h; rfl

private theorem superSkewTableau_cast_apply {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {lam ν₁ ν₂ : YoungDiagram} (h : ν₁ = ν₂) (S : SuperSkewTableau ε lam ν₁) (i j : ℕ) :
    (h ▸ S : SuperSkewTableau ε lam ν₂) i j = S i j := by subst h; rfl

private theorem rectify_cast_outer {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {lam ν₁ ν₂ : YoungDiagram} (h : ν₁ = ν₂) (S : SuperSkewTableau ε lam ν₁) :
    rectify (h ▸ S : SuperSkewTableau ε lam ν₂) = rectify S := by subst h; rfl

private theorem eq_of_sigma_superTableau_eq {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {μ ν : YoungDiagram} {t₁ : SuperTableau ε μ} {t₂ : SuperTableau ε ν}
    (h : (⟨μ, t₁⟩ : Σ κ, SuperTableau ε κ) = ⟨ν, t₂⟩) :
    ∃ hμ : μ = ν, hμ ▸ t₁ = t₂ := by
  refine ⟨congrArg Sigma.fst h, SuperTableau.toRows_injective ?_⟩
  rw [superTableau_cast_toRows, ← sigma_superTableau_eq_iff_toRows]; exact h

private theorem card_rectify {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {lam ν : YoungDiagram} (S : SuperSkewTableau ε lam ν) :
    (rectify S).1.card = ν.card - lam.card := by
  rw [← SuperTableau.length_colReading (rectify S).2,
    ← (colReading_rectify_rel S).length_eq, SuperSkewTableau.length_colReading]

private theorem rskSkewInsertS_entry_eq_bind {α₁ α₂ : Type*} [LinearOrder α₁] [LinearOrder α₂]
    {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2} (w : List (α₁ × α₂)) {μ : YoungDiagram}
    (t : SuperTableau ε₂ μ) (hw : IsSignedTwoRowed ε₁ ε₂ w) (i j : ℕ) :
    rskSkewInsertS ε₁ ε₂ w t hw i j =
      (superRSK_Q (sumLexParity ε₁) ε₂ (skewCombinedWord ε₂ t w)
        (isSignedTwoRowed_skewCombinedWord t hw) i j).bind sumToOpt := by
  rw [rskSkewInsertS_apply, superRSK_Q_apply, (superRSKRows_skewCombinedWord ε₂ t w).2,
    getElem?_map]
  cases (superRSKRows ε₂ (skewCombinedWord ε₂ t w)).2[i]? with
  | none => rfl
  | some row => simp only [Option.map_some, Option.bind_some, getElem?_map]; cases row[j]? <;> rfl

end PrivateSkewAndRSKHelpers

/-! ### Section 4.1: Super Littlewood--Richardson Fibers and Bijection -/

section LittlewoodRichardsonFibers

variable {α : Type*} [LinearOrder α]

/-- The **product Littlewood--Richardson fiber** $\mathbf{Yt}(\Sigma, \lambda, \mu, \dashv t)$
(`SuperRSK.tex:3580`): pairs `(t', t'')` of super tableaux of shapes `lam` and `μ` whose internal
product `t' ⋆ t''` equals `t`. -/
def lrMulFiber (ε : α → ZMod 2) (lam μ : YoungDiagram) {ν : YoungDiagram}
    (t : SuperTableau ε ν) : Set (SuperTableau ε lam × SuperTableau ε μ) :=
  { p | tableauStar ⟨lam, p.1⟩ ⟨μ, p.2⟩ = ⟨ν, t⟩ }

/-- Explicit unfolding of `lrMulFiber`. -/
theorem lrMulFiber_def (ε : α → ZMod 2) (lam μ : YoungDiagram) {ν : YoungDiagram}
    (t : SuperTableau ε ν) :
    lrMulFiber ε lam μ t = { p | tableauStar ⟨lam, p.1⟩ ⟨μ, p.2⟩ = ⟨ν, t⟩ } := by
  unfold lrMulFiber; rfl

@[simp]
theorem mem_lrMulFiber {ε : α → ZMod 2} {lam μ ν : YoungDiagram} {t : SuperTableau ε ν}
    {p : SuperTableau ε lam × SuperTableau ε μ} :
    p ∈ lrMulFiber ε lam μ t ↔ tableauStar ⟨lam, p.1⟩ ⟨μ, p.2⟩ = ⟨ν, t⟩ := Iff.rfl

/-- The **skew Littlewood--Richardson fiber** $\mathbf{St}(\Sigma, \nu/\lambda, \dashv T)$
(`SuperRSK.tex:3603`): super skew tableaux of shape `ν / lam` whose rectification equals `T`. -/
def lrSkewFiber (ε : α → ZMod 2) (lam ν : YoungDiagram) {μ : YoungDiagram}
    (T : SuperTableau ε μ) : Set (SuperSkewTableau ε lam ν) :=
  { S | rectify S = ⟨μ, T⟩ }

/-- Explicit unfolding of `lrSkewFiber`. -/
theorem lrSkewFiber_def (ε : α → ZMod 2) (lam ν : YoungDiagram) {μ : YoungDiagram}
    (T : SuperTableau ε μ) :
    lrSkewFiber ε lam ν T = { S | rectify S = ⟨μ, T⟩ } := by unfold lrSkewFiber; rfl

@[simp]
theorem mem_lrSkewFiber {ε : α → ZMod 2} {lam ν μ : YoungDiagram} {T : SuperTableau ε μ}
    {S : SuperSkewTableau ε lam ν} :
    S ∈ lrSkewFiber ε lam ν T ↔ rectify S = ⟨μ, T⟩ := Iff.rfl

private def lrFiberFwd (ε : α → ZMod 2) {lam μ ν : YoungDiagram}
    (t : SuperTableau ε ν) (T : SuperTableau ε μ) (p : lrMulFiber ε lam μ t) :
    lrSkewFiber ε lam ν T :=
  let w := (superRSKEquiv ε ε).symm ⟨μ, p.1.2, T⟩
  have hw := (superRSKEquiv ε ε).apply_symm_apply ⟨μ, p.1.2, T⟩
  have hsh : rskSkewInsertShape ε w.1 p.1.1 = ν := by
    rw [superRSKEquiv_apply] at hw; obtain ⟨hwT, _⟩ := sigma_pair_toRows hw
    have hst := rskSkewInsertT_eq_tableauStar ε p.1.1 p.1.2 hwT
    rw [mem_lrMulFiber.mp p.2] at hst; exact congrArg Sigma.fst hst
  have hrec : rectify (hsh ▸ rskSkewInsertS ε ε w.1 p.1.1 w.2 : SuperSkewTableau ε lam ν) =
      ⟨μ, T⟩ := by
    rw [rectify_cast_outer, superRSKSuperJeuDeTaquin]
    rw [superRSKEquiv_apply] at hw; obtain ⟨_, hwQ⟩ := sigma_pair_toRows hw
    exact sigma_superTableau_eq_iff_toRows.mpr hwQ
  ⟨hsh ▸ rskSkewInsertS ε ε w.1 p.1.1 w.2, hrec⟩

private theorem comb_Q_eq (ε : α → ZMod 2) {lam ν : YoungDiagram}
    (hle : lam ≤ ν) (t : SuperTableau ε ν) (S : SuperSkewTableau ε lam ν) :
    let W := (superRSKEquiv (sumLexParity ε) ε).symm ⟨ν, t, combineWithRowIndex hle S⟩
    let w' := W.1.filterMap optFstInl
    let w := W.1.filterMap optFstInr
    W.1 = combWords w' w ∧ (superRSKRows ε W.1).1 = t.toRows ∧
      ∀ i j, (superRSKRows ε (combWords w' w)).2[i]?.bind (·[j]?) =
        combineWithRowIndex hle S i j := by
  intro W w' w
  have hW_eq := (superRSKEquiv (sumLexParity ε) ε).apply_symm_apply
    ⟨ν, t, combineWithRowIndex hle S⟩
  change superRSKEquiv (sumLexParity ε) ε W = ⟨ν, t, combineWithRowIndex hle S⟩ at hW_eq
  rw [superRSKEquiv_apply] at hW_eq; obtain ⟨hWT, hWQ⟩ := sigma_pair_toRows hW_eq
  have hsplit : W.1 = combWords w' w := split_signedTwoRowed_sumLex W.2
  refine ⟨hsplit, by rwa [← toRows_superRSK_T], fun i j ↦ ?_⟩
  rw [← hsplit, ← toRows_superRSK_Q (sumLexParity ε) ε W.1 W.2, hWQ, toRows_bind_getElem?_eq]

private theorem lrFiberInv_aux (ε : α → ZMod 2) {lam μ ν : YoungDiagram}
    (hle : lam ≤ ν) (t : SuperTableau ε ν) (T : SuperTableau ε μ)
    (S : lrSkewFiber ε lam ν T) :
    let W := (superRSKEquiv (sumLexParity ε) ε).symm ⟨ν, t, combineWithRowIndex hle S.1⟩
    let w' := W.1.filterMap optFstInl
    let w := W.1.filterMap optFstInr
    ∃ (hw' : IsSignedTwoRowed (fun _ : ℕ ↦ (0 : ZMod 2)) ε w')
      (hw : IsSignedTwoRowed ε ε w) (hlam : superRSKShape ε w' = lam)
      (hμ : superRSKShape ε w = μ),
      W.1 = combWords w' w ∧
      (⟨w', hw'⟩ : { u // IsSignedTwoRowed (fun _ : ℕ ↦ 0) ε u }) =
        skewPreArray ε (hlam ▸ superRSK_T ε w') ∧
      (⟨w, hw⟩ : { u // IsSignedTwoRowed ε ε u }) =
        (superRSKEquiv ε ε).symm ⟨μ, hμ ▸ superRSK_T ε w, T⟩ ∧
      tableauStar ⟨lam, hlam ▸ superRSK_T ε w'⟩ ⟨μ, hμ ▸ superRSK_T ε w⟩ = ⟨ν, t⟩ := by
  intro W w' w
  obtain ⟨hsplit, hWT, hcomb_Q⟩ := comb_Q_eq ε hle t S.1
  have hw' : IsSignedTwoRowed (fun _ : ℕ ↦ (0 : ZMod 2)) ε w' :=
    (isSignedTwoRowed_map_prod_fst_iff (inlLexEmb α) (sumLexParity ε) ε w').mp
      (W.2.sublist (hsplit ▸ List.sublist_append_left _ _))
  have hw : IsSignedTwoRowed ε ε w :=
    (isSignedTwoRowed_map_prod_fst_iff (inrLexEmb α) (sumLexParity ε) ε w).mp
      (W.2.sublist (hsplit ▸ List.sublist_append_right _ _))
  have hQ'_entry : ∀ i j,
      superRSK_Q (fun _ : ℕ ↦ (0 : ZMod 2)) ε w' hw' i j = rowIndexTableau lam i j := by
    intro i j; rw [superRSK_Q_apply, rowIndexTableau_apply]
    by_cases hmem : (i, j) ∈ lam
    · rw [ite_eq_left hmem, ← superRSKRows_combWords_inl_iff ε w' w i j i, hcomb_Q i j,
        combineWithRowIndex_apply, ite_eq_left hmem]
    · rw [ite_eq_right hmem]
      cases hval : (superRSKRows ε w').2[i]?.bind (·[j]?) with
      | none => rfl
      | some n =>
        exfalso; have hbad := (superRSKRows_combWords_inl_iff ε w' w i j n).mpr hval
        rw [hcomb_Q i j, combineWithRowIndex_apply, ite_eq_right hmem] at hbad
        cases hmap : S.1 i j with
        | none => simp [hmap] at hbad
        | some a =>
          simp only [hmap, Option.map_some, Option.some.injEq] at hbad; cases congrArg ofLex hbad
  have hlam : superRSKShape ε w' = lam := by
    apply SetLike.ext; intro ⟨i, j⟩
    rw [← SuperTableau.isSome_iff (superRSK_Q (fun _ ↦ 0) ε w' hw'), hQ'_entry i j,
      rowIndexTableau_apply]
    by_cases hmem : (i, j) ∈ lam <;> simp [hmem]
  let t' : SuperTableau ε lam := hlam ▸ superRSK_T ε w'
  have hw'_pre : (⟨w', hw'⟩ : { u // IsSignedTwoRowed (fun _ : ℕ ↦ 0) ε u }) =
      skewPreArray ε t' := by
    apply (superRSKEquiv (fun _ : ℕ ↦ (0 : ZMod 2)) ε).injective
    rw [superRSKEquiv_apply, skewPreArray,
      (superRSKEquiv (fun _ : ℕ ↦ (0 : ZMod 2)) ε).apply_symm_apply]
    exact sigma_pair_mk_ext hlam (superTableau_cast_toRows hlam _).symm hQ'_entry
  have hW_comb : W.1 = skewCombinedWord ε t' w := by
    rw [hsplit, skewCombinedWord, ← congrArg Subtype.val hw'_pre]
  have hS_eq : ∀ i j, rskSkewInsertS ε ε w t' hw i j = S.1 i j := by
    intro i j
    rw [rskSkewInsertS_entry_eq_bind, superRSK_Q_apply, ← hW_comb, hsplit, hcomb_Q i j,
      combineWithRowIndex_apply]
    by_cases hmem : (i, j) ∈ lam
    · rw [ite_eq_left hmem, Option.bind_some, sumToOpt_inl, S.1.none_of_mem_inner hmem]
    · rw [ite_eq_right hmem]
      cases hval : S.1 i j with | none => rfl | some a => simp [sumToOpt_inr]
  have hsh_ins : (⟨rskSkewInsertShape ε w t', rskSkewInsertT ε w t'⟩ :
      Σ κ, SuperTableau ε κ) = ⟨ν, t⟩ := by
    rw [sigma_superTableau_eq_iff_toRows, toRows_rskSkewInsertT,
      ← (superRSKRows_skewCombinedWord ε t' w).1, ← hW_comb, hWT]
  have hν_ins : rskSkewInsertShape ε w t' = ν := congrArg Sigma.fst hsh_ins
  have hS_cast : hν_ins ▸ rskSkewInsertS ε ε w t' hw = S.1 :=
    SuperSkewTableau.ext fun i j ↦ by rw [superSkewTableau_cast_apply, hS_eq]
  have hrec_w : (⟨superRSKShape ε w, superRSK_Q ε ε w hw⟩ : Σ κ, SuperTableau ε κ) = ⟨μ, T⟩ := by
    rw [← superRSKSuperJeuDeTaquin ε ε w t' hw, ← rectify_cast_outer hν_ins, hS_cast,
      mem_lrSkewFiber.mp S.2]
  have hμ : superRSKShape ε w = μ := congrArg Sigma.fst hrec_w
  let t'' : SuperTableau ε μ := hμ ▸ superRSK_T ε w
  have hw_symm : (⟨w, hw⟩ : { u // IsSignedTwoRowed ε ε u }) =
      (superRSKEquiv ε ε).symm ⟨μ, t'', T⟩ := by
    apply (superRSKEquiv ε ε).injective
    rw [superRSKEquiv_apply, (superRSKEquiv ε ε).apply_symm_apply]
    obtain ⟨_, hQ_eq⟩ := eq_of_sigma_superTableau_eq hrec_w
    exact sigma_pair_mk_ext hμ (superTableau_cast_toRows hμ _).symm fun i j ↦ by
      rw [← hQ_eq, superTableau_cast_apply]
  have hstar : tableauStar ⟨lam, t'⟩ ⟨μ, t''⟩ = ⟨ν, t⟩ := by
    rw [superTableau_sigma_cast hμ _, ← rskSkewInsertT_eq_tableauStar ε t' (superRSK_T ε w) rfl,
      hsh_ins]
  exact ⟨hw', hw, hlam, hμ, hsplit, hw'_pre, hw_symm, hstar⟩

private noncomputable def lrFiberInv (ε : α → ZMod 2) {lam μ ν : YoungDiagram}
    (hle : lam ≤ ν) (t : SuperTableau ε ν) (T : SuperTableau ε μ)
    (S : lrSkewFiber ε lam ν T) : lrMulFiber ε lam μ t :=
  let h := lrFiberInv_aux ε hle t T S
  let W := (superRSKEquiv (sumLexParity ε) ε).symm ⟨ν, t, combineWithRowIndex hle S.1⟩
  ⟨(h.choose_spec.choose_spec.choose ▸ superRSK_T ε (W.1.filterMap optFstInl),
    h.choose_spec.choose_spec.choose_spec.choose ▸ superRSK_T ε (W.1.filterMap optFstInr)),
    mem_lrMulFiber.mpr h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2⟩

private theorem lrFiberFwd_inv (ε : α → ZMod 2) {lam μ ν : YoungDiagram}
    (hle : lam ≤ ν) (t : SuperTableau ε ν) (T : SuperTableau ε μ)
    (S : lrSkewFiber ε lam ν T) :
    lrFiberFwd ε t T (lrFiberInv ε hle t T S) = S := by
  have haux := lrFiberInv_aux ε hle t T S
  set W := (superRSKEquiv (sumLexParity ε) ε).symm ⟨ν, t, combineWithRowIndex hle S.1⟩
  set w' := W.1.filterMap optFstInl; set w := W.1.filterMap optFstInr
  obtain ⟨hsplit, hw'_pre, hw_symm, _⟩ :=
    haux.choose_spec.choose_spec.choose_spec.choose_spec
  have hW_comb : W.1 = skewCombinedWord ε
      (haux.choose_spec.choose_spec.choose ▸ superRSK_T ε w') w :=
    hsplit.trans (congrArg (fun u ↦ combWords u w) (congrArg Subtype.val hw'_pre))
  obtain ⟨_, _, hcomb_Q⟩ := comb_Q_eq ε hle t S.1
  apply Subtype.ext; apply SuperSkewTableau.ext; intro i j
  dsimp only [lrFiberFwd, lrFiberInv]; rw [superSkewTableau_cast_apply]
  have hcast_eq : ∀ {w₁ w₂ : { u // IsSignedTwoRowed ε ε u }} (he : w₁ = w₂)
      {u₁ u₂ : YoungDiagram} (hu : u₁ = u₂) (t₀ : SuperTableau ε u₁),
      rskSkewInsertS ε ε w₁.1 (hu ▸ t₀) w₁.2 i j =
        rskSkewInsertS ε ε w₂.1 (hu ▸ t₀) w₂.2 i j := by
    intro w₁ w₂ he u₁ u₂ hu t₀; subst he; rfl
  rw [hcast_eq hw_symm.symm haux.choose_spec.choose_spec.choose (superRSK_T ε w'),
    rskSkewInsertS_entry_eq_bind, superRSK_Q_apply, ← hW_comb, hsplit, hcomb_Q i j,
    combineWithRowIndex_apply]
  by_cases hmem : (i, j) ∈ lam
  · rw [ite_eq_left hmem, Option.bind_some, sumToOpt_inl, S.1.none_of_mem_inner hmem]
  · rw [ite_eq_right hmem]
    cases hval : S.1 i j with | none => rfl | some _ => simp [sumToOpt_inr]

private theorem lrFiberInv_fwd (ε : α → ZMod 2) {lam μ ν : YoungDiagram}
    (hle : lam ≤ ν) (t : SuperTableau ε ν) (T : SuperTableau ε μ)
    (p : lrMulFiber ε lam μ t) :
    lrFiberInv ε hle t T (lrFiberFwd ε t T p) = p := by
  let S := lrFiberFwd ε t T p
  let w := (superRSKEquiv ε ε).symm ⟨μ, p.1.2, T⟩
  let W₀ := skewCombinedWord ε p.1.1 w.1
  have hW₀ : IsSignedTwoRowed (sumLexParity ε) ε W₀ :=
    isSignedTwoRowed_skewCombinedWord p.1.1 w.2
  have hw := (superRSKEquiv ε ε).apply_symm_apply ⟨μ, p.1.2, T⟩
  rw [superRSKEquiv_apply] at hw; obtain ⟨hwT, _⟩ := sigma_pair_toRows hw
  have hst := rskSkewInsertT_eq_tableauStar ε p.1.1 p.1.2 hwT
  rw [mem_lrMulFiber.mp p.2] at hst
  have hsh : rskSkewInsertShape ε w.1 p.1.1 = ν := congrArg Sigma.fst hst
  have hT_eq : (superRSK_T ε W₀).toRows = t.toRows := by
    rw [toRows_superRSK_T, (superRSKRows_skewCombinedWord ε p.1.1 w.1).1, ← toRows_rskSkewInsertT,
      ← sigma_superTableau_eq_iff_toRows]
    exact hst
  have hQ_eq : ∀ i j,
      superRSK_Q (sumLexParity ε) ε W₀ hW₀ i j = combineWithRowIndex hle S.1 i j := by
    intro i j; rw [combineWithRowIndex_apply]
    by_cases hmem : (i, j) ∈ lam
    · rw [ite_eq_left hmem, superRSK_Q_apply]
      dsimp only [W₀]; rw [skewCombinedWord,
        (superRSKRows_combWords_inl_iff ε (skewPreArray ε p.1.1).1 w.1 i j i).mpr
          (by rw [skewPreArray_Q_entry, rowIndexTableau_apply, ite_eq_left hmem])]
    · rw [ite_eq_right hmem]
      have hS_entry : S.1 i j = (superRSK_Q (sumLexParity ε) ε W₀ hW₀ i j).bind sumToOpt := by
        change (hsh ▸ rskSkewInsertS ε ε w.1 p.1.1 w.2 : SuperSkewTableau ε lam ν) i j = _
        rw [superSkewTableau_cast_apply, rskSkewInsertS_entry_eq_bind]
      rw [hS_entry]
      cases hq : superRSK_Q (sumLexParity ε) ε W₀ hW₀ i j with
      | none => rfl
      | some v =>
        cases hv : ofLex v with
        | inl n =>
          exfalso; have hv' : v = Sum.inlₗ n := ofLex.injective hv
          rw [hv', superRSK_Q_apply] at hq
          have hpre := (superRSKRows_combWords_inl_iff ε (skewPreArray ε p.1.1).1 w.1 i j n).mp hq
          rw [skewPreArray_Q_entry, rowIndexTableau_apply, ite_eq_right hmem] at hpre; cases hpre
        | inr a => have hv' : v = Sum.inrₗ a := ofLex.injective hv; subst hv'; simp [sumToOpt_inr]
  have hsh_W₀ : superRSKShape ε W₀ = ν := by
    apply YoungDiagram.rowLen_injective; ext i
    rw [rowLen_superRSKShape, ← toRows_superRSK_T, hT_eq, length_getD_toRows]
  have hW_symm : (superRSKEquiv (sumLexParity ε) ε).symm ⟨ν, t, combineWithRowIndex hle S.1⟩ =
      ⟨W₀, hW₀⟩ := by
    apply (superRSKEquiv (sumLexParity ε) ε).injective
    rw [(superRSKEquiv (sumLexParity ε) ε).apply_symm_apply, superRSKEquiv_apply]
    exact (sigma_pair_mk_ext hsh_W₀ hT_eq hQ_eq).symm
  have hfilt := filterMap_combWords (skewPreArray ε p.1.1).1 w.1
  have hW1 : ((superRSKEquiv (sumLexParity ε) ε).symm
      ⟨ν, t, combineWithRowIndex hle S.1⟩).1.filterMap optFstInl = (skewPreArray ε p.1.1).1 :=
    (congrArg (fun u ↦ u.1.filterMap optFstInl) hW_symm).trans hfilt.1
  have hW2 : ((superRSKEquiv (sumLexParity ε) ε).symm
      ⟨ν, t, combineWithRowIndex hle S.1⟩).1.filterMap optFstInr = w.1 :=
    (congrArg (fun u ↦ u.1.filterMap optFstInr) hW_symm).trans hfilt.2
  have h1 : (⟨lam, (lrFiberInv ε hle t T S).1.1⟩ : Σ κ, SuperTableau ε κ) =
      ⟨lam, p.1.1⟩ := by
    dsimp only [lrFiberInv]
    rw [superTableau_sigma_cast, sigma_superTableau_eq_iff_toRows, toRows_superRSK_T, hW1,
      congrArg Prod.fst (superRSKRows_skewPreArray ε p.1.1)]
  have h2 : (⟨μ, (lrFiberInv ε hle t T S).1.2⟩ : Σ κ, SuperTableau ε κ) = ⟨μ, p.1.2⟩ := by
    dsimp only [lrFiberInv]
    rw [superTableau_sigma_cast, sigma_superTableau_eq_iff_toRows, toRows_superRSK_T, hW2,
      ← toRows_superRSK_T, hwT]
  exact Subtype.ext (Prod.ext (eq_of_sigma_superTableau_eq h1).2
    (eq_of_sigma_superTableau_eq h2).2)

/-- **Explicit super Littlewood--Richardson bijection (`T:SuperLittlewoodRichardsonRule`,
`SuperRSK.tex:3647-3673`)**: for `lam ≤ ν`, `t : SuperTableau ε ν`, and `T : SuperTableau ε μ`,
an explicit equivalence between `lrMulFiber ε lam μ t` and `lrSkewFiber ε lam ν T`. -/
noncomputable def lrFiberEquiv (ε : α → ZMod 2) {lam μ ν : YoungDiagram}
    (hle : lam ≤ ν) (t : SuperTableau ε ν) (T : SuperTableau ε μ) :
    lrMulFiber ε lam μ t ≃ lrSkewFiber ε lam ν T where
  toFun := lrFiberFwd ε t T
  invFun := lrFiberInv ε hle t T
  left_inv := lrFiberInv_fwd ε hle t T
  right_inv := lrFiberFwd_inv ε hle t T

/-- Explicit entrywise formula for the forward map of `lrFiberEquiv`. -/
@[simp]
theorem lrFiberEquiv_apply_entry (ε : α → ZMod 2) {lam μ ν : YoungDiagram}
    (hle : lam ≤ ν) (t : SuperTableau ε ν) (T : SuperTableau ε μ)
    (p : lrMulFiber ε lam μ t) (i j : ℕ) :
    (lrFiberEquiv ε hle t T p : SuperSkewTableau ε lam ν) i j =
      rskSkewInsertS ε ε ((superRSKEquiv ε ε).symm ⟨μ, p.1.2, T⟩).1 p.1.1
        ((superRSKEquiv ε ε).symm ⟨μ, p.1.2, T⟩).2 i j := by
  change (lrFiberFwd ε t T p).1 i j = _; dsimp only [lrFiberFwd]
  exact superSkewTableau_cast_apply _ _ i j

/-- The **super Littlewood--Richardson coefficient** $c_{\lambda,\mu}^\nu$
(`SuperRSK.tex:3582-3586`). When `SuperTableau ε ν` is empty, it evaluates to `0`. -/
noncomputable def superLRCoeff (ε : α → ZMod 2) (lam μ ν : YoungDiagram) : ℕ :=
  @dite ℕ (Nonempty (SuperTableau ε ν)) (Classical.propDecidable _)
    (fun h ↦ Nat.card (lrMulFiber ε lam μ h.some)) (fun _ ↦ 0)

/-- Explicit unfolding of `superLRCoeff`. -/
theorem superLRCoeff_def (ε : α → ZMod 2) (lam μ ν : YoungDiagram) :
    superLRCoeff ε lam μ ν =
      @dite ℕ (Nonempty (SuperTableau ε ν)) (Classical.propDecidable _)
        (fun h ↦ Nat.card (lrMulFiber ε lam μ h.some)) (fun _ ↦ 0) := by
  unfold superLRCoeff; rfl

theorem superLRCoeff_eq_zero_of_isEmpty (ε : α → ZMod 2) (lam μ ν : YoungDiagram)
    (h : IsEmpty (SuperTableau ε ν)) : superLRCoeff ε lam μ ν = 0 := by
  rw [superLRCoeff_def, dite_eq_right (not_nonempty_iff.mpr h)]

theorem superLRCoeff_of_nonempty (ε : α → ZMod 2) (lam μ ν : YoungDiagram)
    (h : Nonempty (SuperTableau ε ν)) :
    superLRCoeff ε lam μ ν = Nat.card (lrMulFiber ε lam μ h.some) := by
  rw [superLRCoeff_def, dite_eq_left h]

/-- Independence of `Nat.card (lrMulFiber ε lam μ t)` on the choice of `t : SuperTableau ε ν`
(`C:SuperLittlewoodRichardsonRule`, first claim). -/
theorem card_lrMulFiber (ε : α → ZMod 2) (lam μ : YoungDiagram) {ν : YoungDiagram}
    (t : SuperTableau ε ν) :
    Nat.card (lrMulFiber ε lam μ t) = superLRCoeff ε lam μ ν := by
  have hν : Nonempty (SuperTableau ε ν) := ⟨t⟩
  rw [superLRCoeff_of_nonempty ε lam μ ν hν]
  set t₀ := hν.some
  by_cases hμ : Nonempty (SuperTableau ε μ)
  · obtain ⟨T⟩ := hμ
    by_cases hle : lam ≤ ν
    · exact Nat.card_congr ((lrFiberEquiv ε hle t T).trans (lrFiberEquiv ε hle t₀ T).symm)
    · exact (@Nat.card_of_isEmpty _
        ⟨fun ⟨_, hp⟩ ↦ hle (le_of_tableauStar (mem_lrMulFiber.mp hp))⟩).trans
        (@Nat.card_of_isEmpty _
          ⟨fun ⟨_, hp⟩ ↦ hle (le_of_tableauStar (mem_lrMulFiber.mp hp))⟩).symm
  · exact (@Nat.card_of_isEmpty _ ⟨fun ⟨⟨_, t''⟩, _⟩ ↦ hμ ⟨t''⟩⟩).trans
      (@Nat.card_of_isEmpty _ ⟨fun ⟨⟨_, t''⟩, _⟩ ↦ hμ ⟨t''⟩⟩).symm

/-- Independence of `Nat.card (lrSkewFiber ε lam ν T)` on `T : SuperTableau ε μ` when
`lam ≤ ν` and `Nonempty (SuperTableau ε ν)` (`C:SuperLittlewoodRichardsonRule`, second claim). -/
theorem card_lrSkewFiber (ε : α → ZMod 2) {lam μ ν : YoungDiagram}
    (hle : lam ≤ ν) (hν : Nonempty (SuperTableau ε ν)) (T : SuperTableau ε μ) :
    Nat.card (lrSkewFiber ε lam ν T) = superLRCoeff ε lam μ ν := by
  rw [← card_lrMulFiber ε lam μ hν.some]
  exact Nat.card_congr (lrFiberEquiv ε hle hν.some T).symm

/-- **Corollary `C:SuperLittlewoodRichardsonRule` (`SuperRSK.tex:3678-3681`)**:
the cardinality of `lrMulFiber ε lam μ t` equals `superLRCoeff ε lam μ ν` independently of `t`,
and when `lam ≤ ν` and `Nonempty (SuperTableau ε ν)`, the cardinality of `lrSkewFiber ε lam ν T`
equals `superLRCoeff ε lam μ ν` independently of `T`. -/
theorem lrCoeff_independent (ε : α → ZMod 2) (lam μ ν : YoungDiagram) :
    (∀ t : SuperTableau ε ν, Nat.card (lrMulFiber ε lam μ t) = superLRCoeff ε lam μ ν) ∧
      (lam ≤ ν → Nonempty (SuperTableau ε ν) →
        ∀ T : SuperTableau ε μ, Nat.card (lrSkewFiber ε lam ν T) = superLRCoeff ε lam μ ν) :=
  ⟨fun t ↦ card_lrMulFiber ε lam μ t, fun hle hν T ↦ card_lrSkewFiber ε hle hν T⟩

theorem superLRCoeff_eq_zero_of_not_le (ε : α → ZMod 2) {lam μ ν : YoungDiagram}
    (h : ¬ lam ≤ ν) : superLRCoeff ε lam μ ν = 0 := by
  by_cases hν : Nonempty (SuperTableau ε ν)
  · rw [← card_lrMulFiber ε lam μ hν.some]
    exact @Nat.card_of_isEmpty _ ⟨fun ⟨_, hp⟩ ↦ h (le_of_tableauStar (mem_lrMulFiber.mp hp))⟩
  · exact superLRCoeff_eq_zero_of_isEmpty ε lam μ ν (not_nonempty_iff.mp hν)

theorem superLRCoeff_eq_zero_of_card_ne (ε : α → ZMod 2) {lam μ ν : YoungDiagram}
    (h : ν.card ≠ lam.card + μ.card) : superLRCoeff ε lam μ ν = 0 := by
  by_cases hν : Nonempty (SuperTableau ε ν)
  · rw [← card_lrMulFiber ε lam μ hν.some]
    exact @Nat.card_of_isEmpty _ ⟨fun ⟨⟨_, _⟩, hp⟩ ↦ by
      have hc := congrArg (fun p : Σ κ, SuperTableau ε κ ↦ p.1.card) (mem_lrMulFiber.mp hp)
      rw [card_of_tableauStar] at hc; exact h hc.symm⟩
  · exact superLRCoeff_eq_zero_of_isEmpty ε lam μ ν (not_nonempty_iff.mp hν)

end LittlewoodRichardsonFibers

/-! ### Section 4.2: Super Plactic Algebra $R_\Sigma$, Super Schur Polynomials, and LR Rule -/

section SuperPlacticAlgebraAndRule

section PlacticAndMvPoly

private theorem prod_map_X_eq_prod_toFinset_pow {α : Type*} [DecidableEq α] (m : Multiset α) :
    (m.map (MvPolynomial.X (R := ℤ))).prod =
      ∏ a ∈ m.toFinset, MvPolynomial.X a ^ m.count a := by
  have aux : ∀ s : Finset α, (∀ a ∈ m, a ∈ s) →
      (m.map (MvPolynomial.X (R := ℤ))).prod = ∏ a ∈ s, MvPolynomial.X a ^ m.count a := by
    intro s hs
    induction m using Multiset.induction_on with
    | empty => simp
    | cons b m ih =>
      have hb : b ∈ s := hs b (Multiset.mem_cons_self _ _)
      have hm : ∀ a ∈ m, a ∈ s := fun a ha ↦ hs a (Multiset.mem_cons_of_mem ha)
      rw [Multiset.map_cons, Multiset.prod_cons, ih hm, ← Finset.mul_prod_erase s _ hb,
        ← mul_assoc, ← pow_succ']
      have hprod : (∏ a ∈ s.erase b, MvPolynomial.X (R := ℤ) a ^ (b ::ₘ m).count a) =
          ∏ a ∈ s.erase b, MvPolynomial.X (R := ℤ) a ^ m.count a :=
        Finset.prod_congr rfl fun a ha ↦ by
          rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase ha)]
      rw [← Multiset.count_cons_self b m, ← hprod,
        Finset.mul_prod_erase s (fun a ↦ MvPolynomial.X (R := ℤ) a ^ (b ::ₘ m).count a) hb]
  exact aux m.toFinset fun a ha ↦ Multiset.mem_toFinset.mpr ha

variable {α : Type*} [LinearOrder α]

/-- Embed a straight super tableau `T` into `SuperPlacticMonoid ε` via its column reading word. -/
def tableauToPlactic {ε : α → ZMod 2} {μ : YoungDiagram} (T : SuperTableau ε μ) :
    SuperPlacticMonoid ε := SuperPlacticMonoid.mk ε T.colReading

/-- Explicit unfolding of `tableauToPlactic`. -/
theorem tableauToPlactic_def {ε : α → ZMod 2} {μ : YoungDiagram} (T : SuperTableau ε μ) :
    tableauToPlactic T = SuperPlacticMonoid.mk ε T.colReading := by unfold tableauToPlactic; rfl

/-- Injectivity of `tableauToPlactic` across all shapes (`P:CrossSectionProperty`). -/
theorem sigma_tableauToPlactic_injective (ε : α → ZMod 2) :
    Function.Injective (fun p : Σ μ : YoungDiagram, SuperTableau ε μ ↦ tableauToPlactic p.2) := by
  intro p₁ p₂ h
  apply (tableauMonoidEquiv ε).injective
  rw [tableauMonoidEquiv_apply, tableauMonoidEquiv_apply]
  simpa only [tableauToPlactic_def] using h

/-- Injectivity of `tableauToPlactic` on a fixed shape `μ`. -/
theorem tableauToPlactic_injective {ε : α → ZMod 2} {μ : YoungDiagram} :
    Function.Injective (tableauToPlactic (ε := ε) (μ := μ)) := fun _ _ h ↦
  (eq_of_sigma_superTableau_eq (sigma_tableauToPlactic_injective ε h)).2

/-- Multiplication of `tableauToPlactic` images agrees with `tableauStar`. -/
theorem tableauToPlactic_mul {ε : α → ZMod 2} {μ₁ μ₂ : YoungDiagram}
    (t₁ : SuperTableau ε μ₁) (t₂ : SuperTableau ε μ₂) :
    tableauToPlactic t₁ * tableauToPlactic t₂ =
      tableauToPlactic (tableauStar ⟨μ₁, t₁⟩ ⟨μ₂, t₂⟩).2 := by
  rw [tableauToPlactic_def, tableauToPlactic_def, tableauToPlactic_def,
    ← tableauMonoidEquiv_apply ε ⟨μ₁, t₁⟩, ← tableauMonoidEquiv_apply ε ⟨μ₂, t₂⟩,
    ← (tableauMonoidEquiv ε).map_mul, sigma_mul_def, tableauMonoidEquiv_apply]

/-- The empty tableau maps to `1` in `SuperPlacticMonoid ε`. -/
@[simp]
theorem tableauToPlactic_empty (ε : α → ZMod 2) :
    tableauToPlactic (emptyTableau ε) = 1 := by
  rw [tableauToPlactic_def, ← tableauMonoidEquiv_apply ε ⟨⊥, emptyTableau ε⟩,
    ← sigma_one_def, (tableauMonoidEquiv ε).map_one]

private noncomputable def wordToMvMonoidHom (ε : α → ZMod 2) :
    SuperPlacticMonoid ε →* MvPolynomial α ℤ where
  toFun := SuperPlacticMonoid.lift (fun w ↦ (w.map MvPolynomial.X).prod)
    fun _ _ h ↦ (h.perm.map MvPolynomial.X).prod_eq
  map_one' := by
    rw [SuperPlacticMonoid.one_def, SuperPlacticMonoid.lift_mk, List.map_nil, List.prod_nil]
  map_mul' x y := by
    induction x using SuperPlacticMonoid.ind with | h u =>
    induction y using SuperPlacticMonoid.ind with | h v =>
    rw [SuperPlacticMonoid.mul_def, SuperPlacticMonoid.lift_mk, SuperPlacticMonoid.lift_mk,
      SuperPlacticMonoid.lift_mk, List.map_append, List.prod_append]

/-- Canonical $\mathbb{Z}$-algebra homomorphism from the super plactic algebra
$R_\Sigma = \mathbb{Z}[\mathbf{P}(\Sigma)]$ to $\mathbb{Z}[X]$ (`SuperRSK.tex:3614-3625`),
mapping each tableau class `[t]` to its content monomial $\prod_a X_a^{\mathrm{occ}(a, t)}$. -/
noncomputable def placticToMvPolynomial (ε : α → ZMod 2) :
    MonoidAlgebra ℤ (SuperPlacticMonoid ε) →ₐ[ℤ] MvPolynomial α ℤ :=
  MonoidAlgebra.lift ℤ (MvPolynomial α ℤ) (SuperPlacticMonoid ε) (wordToMvMonoidHom ε)

@[simp]
theorem placticToMvPolynomial_single_mk (ε : α → ZMod 2) (w : List α) :
    placticToMvPolynomial ε (MonoidAlgebra.single (SuperPlacticMonoid.mk ε w) 1) =
      (w.map MvPolynomial.X).prod := by
  rw [placticToMvPolynomial, MonoidAlgebra.lift_single, one_smul]
  exact SuperPlacticMonoid.lift_mk _ _ w

@[simp]
theorem placticToMvPolynomial_tableauToPlactic (ε : α → ZMod 2) {μ : YoungDiagram}
    (T : SuperTableau ε μ) :
    placticToMvPolynomial ε (MonoidAlgebra.single (tableauToPlactic T) 1) =
      ∏ a ∈ T.content.toFinset, MvPolynomial.X a ^ T.content.count a := by
  rw [tableauToPlactic_def, placticToMvPolynomial_single_mk, ← SuperTableau.coe_colReading,
    ← Multiset.prod_coe, ← Multiset.map_coe]
  exact prod_map_X_eq_prod_toFinset_pow (T.colReading : Multiset α)

theorem placticToMvPolynomial_tableauToPlactic_fintype [Fintype α] (ε : α → ZMod 2)
    {μ : YoungDiagram} (T : SuperTableau ε μ) :
    placticToMvPolynomial ε (MonoidAlgebra.single (tableauToPlactic T) 1) =
      ∏ a : α, MvPolynomial.X a ^ T.content.count a := by
  rw [placticToMvPolynomial_tableauToPlactic]
  refine Finset.prod_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
  simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr ha)]

end PlacticAndMvPoly

section SchurElementsAndLRRule

variable {α : Type*} [LinearOrder α] [Fintype α]

/-- The element $S_\lambda \in R_\Sigma$ (`SuperRSK.tex:3626`): sum in
`MonoidAlgebra ℤ (SuperPlacticMonoid ε)` over all straight super tableaux of shape `lam`. -/
noncomputable def superSchurPlactic (ε : α → ZMod 2) (lam : YoungDiagram) :
    MonoidAlgebra ℤ (SuperPlacticMonoid ε) :=
  ∑ T : SuperTableau ε lam, MonoidAlgebra.single (tableauToPlactic T) 1

/-- Explicit unfolding of `superSchurPlactic`. -/
theorem superSchurPlactic_def (ε : α → ZMod 2) (lam : YoungDiagram) :
    superSchurPlactic ε lam =
      ∑ T : SuperTableau ε lam, MonoidAlgebra.single (tableauToPlactic T) 1 := by
  unfold superSchurPlactic; rfl

theorem superSchurPlactic_eq_zero_of_isEmpty (ε : α → ZMod 2) {lam : YoungDiagram}
    (h : IsEmpty (SuperTableau ε lam)) : superSchurPlactic ε lam = 0 := by
  rw [superSchurPlactic_def, Finset.univ_eq_empty_iff.mpr h, Finset.sum_empty]

/-- The skew element $S_{\nu/\lambda} \in R_\Sigma$ (`SuperRSK.tex:3626`): sum in
`MonoidAlgebra ℤ (SuperPlacticMonoid ε)` over all super skew tableaux of shape `ν / lam`. -/
noncomputable def superSkewSchurPlactic (ε : α → ZMod 2) (lam ν : YoungDiagram) :
    MonoidAlgebra ℤ (SuperPlacticMonoid ε) :=
  ∑ S : SuperSkewTableau ε lam ν, MonoidAlgebra.single (SuperPlacticMonoid.mk ε S.colReading) 1

/-- Explicit unfolding of `superSkewSchurPlactic`. -/
theorem superSkewSchurPlactic_def (ε : α → ZMod 2) (lam ν : YoungDiagram) :
    superSkewSchurPlactic ε lam ν =
      ∑ S : SuperSkewTableau ε lam ν,
        MonoidAlgebra.single (SuperPlacticMonoid.mk ε S.colReading) 1 := by
  unfold superSkewSchurPlactic; rfl

theorem superSkewSchurPlactic_eq_zero_of_not_le (ε : α → ZMod 2) {lam ν : YoungDiagram}
    (h : ¬ lam ≤ ν) : superSkewSchurPlactic ε lam ν = 0 := by
  have hempty : IsEmpty (SuperSkewTableau ε lam ν) := SuperSkewTableau.isEmpty_of_not_le h
  rw [superSkewSchurPlactic_def, Finset.univ_eq_empty_iff.mpr hempty, Finset.sum_empty]

/-- The **super Schur polynomial** $s_\lambda(X) \in \mathbb{Z}[X]$ (`SuperRSK.tex:3627`). -/
noncomputable def superSchurPoly (ε : α → ZMod 2) (lam : YoungDiagram) : MvPolynomial α ℤ :=
  placticToMvPolynomial ε (superSchurPlactic ε lam)

/-- Explicit unfolding of `superSchurPoly`. -/
theorem superSchurPoly_def (ε : α → ZMod 2) (lam : YoungDiagram) :
    superSchurPoly ε lam = placticToMvPolynomial ε (superSchurPlactic ε lam) := by
  unfold superSchurPoly; rfl

theorem superSchurPoly_eq_sum (ε : α → ZMod 2) (lam : YoungDiagram) :
    superSchurPoly ε lam =
      ∑ T : SuperTableau ε lam,
        ∏ a ∈ T.content.toFinset, MvPolynomial.X a ^ T.content.count a := by
  rw [superSchurPoly_def, superSchurPlactic_def, map_sum]
  exact Finset.sum_congr rfl fun T _ ↦ placticToMvPolynomial_tableauToPlactic ε T

theorem superSchurPoly_eq_sum_fintype (ε : α → ZMod 2) (lam : YoungDiagram) :
    superSchurPoly ε lam =
      ∑ T : SuperTableau ε lam, ∏ a : α, MvPolynomial.X a ^ T.content.count a := by
  rw [superSchurPoly_def, superSchurPlactic_def, map_sum]
  exact Finset.sum_congr rfl fun T _ ↦ placticToMvPolynomial_tableauToPlactic_fintype ε T

/-- The **super skew Schur polynomial** $s_{\nu/\lambda}(X) \in \mathbb{Z}[X]$
(`SuperRSK.tex:3627`). -/
noncomputable def superSkewSchurPoly (ε : α → ZMod 2) (lam ν : YoungDiagram) :
    MvPolynomial α ℤ := placticToMvPolynomial ε (superSkewSchurPlactic ε lam ν)

/-- Explicit unfolding of `superSkewSchurPoly`. -/
theorem superSkewSchurPoly_def (ε : α → ZMod 2) (lam ν : YoungDiagram) :
    superSkewSchurPoly ε lam ν = placticToMvPolynomial ε (superSkewSchurPlactic ε lam ν) := by
  unfold superSkewSchurPoly; rfl

theorem superSkewSchurPoly_eq_sum (ε : α → ZMod 2) (lam ν : YoungDiagram) :
    superSkewSchurPoly ε lam ν =
      ∑ S : SuperSkewTableau ε lam ν,
        ∏ a ∈ S.content.toFinset, MvPolynomial.X a ^ S.content.count a := by
  rw [superSkewSchurPoly_def, superSkewSchurPlactic_def, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [placticToMvPolynomial_single_mk, ← SuperSkewTableau.coe_colReading,
    ← Multiset.prod_coe, ← Multiset.map_coe]
  exact prod_map_X_eq_prod_toFinset_pow (S.colReading : Multiset α)

theorem superSkewSchurPoly_eq_sum_fintype (ε : α → ZMod 2) (lam ν : YoungDiagram) :
    superSkewSchurPoly ε lam ν =
      ∑ S : SuperSkewTableau ε lam ν, ∏ a : α, MvPolynomial.X a ^ S.content.count a := by
  rw [superSkewSchurPoly_eq_sum]
  refine Finset.sum_congr rfl fun S _ ↦ Finset.prod_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
  simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr ha)]

private theorem sum_single_tableauToPlactic_fiberwise {ι : Type*} [Fintype ι]
    (ε : α → ZMod 2) (n : ℕ)
    (f : ι → Σ κ : n.Partition, SuperTableau ε (YoungDiagram.ofPartition κ))
    (c : n.Partition → ℕ) (hcard : ∀ q, Nat.card { x : ι // f x = q } = c q.1) :
    ∑ x : ι, MonoidAlgebra.single (tableauToPlactic (f x).2) (1 : ℤ) =
      ∑ κ : n.Partition, (c κ : ℤ) • superSchurPlactic ε (YoungDiagram.ofPartition κ) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ f]
  have h1 : ∀ q : Σ κ : n.Partition, SuperTableau ε (YoungDiagram.ofPartition κ),
      ∑ x ∈ Finset.univ.filter (fun x ↦ f x = q),
        MonoidAlgebra.single (tableauToPlactic (f x).2) (1 : ℤ) =
        (c q.1 : ℤ) • MonoidAlgebra.single (tableauToPlactic q.2) (1 : ℤ) := fun q ↦ by
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℤ, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hcard q]
  rw [Finset.sum_congr rfl fun q _ ↦ h1 q, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun κ _ ↦ by rw [superSchurPlactic_def, Finset.smul_sum]

/-- **Product Littlewood--Richardson rule in $R_\Sigma$ (`T:SuperLittlewoodRichardsonRule`,
`Eq:SuperLittlewoodRichardsonRule`)**:
`S_lam * S_μ = ∑ ν : (lam.card + μ.card).Partition, c_{lam,μ}^ν • S_ν`. -/
theorem superSchurPlactic_mul (ε : α → ZMod 2) (lam μ : YoungDiagram) :
    superSchurPlactic ε lam * superSchurPlactic ε μ =
      ∑ ν : (lam.card + μ.card).Partition,
        (superLRCoeff ε lam μ (YoungDiagram.ofPartition ν) : ℤ) •
          superSchurPlactic ε (YoungDiagram.ofPartition ν) := by
  let f : SuperTableau ε lam × SuperTableau ε μ →
      Σ ν : (lam.card + μ.card).Partition,
        SuperTableau ε (YoungDiagram.ofPartition ν) := fun p ↦
    let res := tableauStar ⟨lam, p.1⟩ ⟨μ, p.2⟩
    let hc : res.1.card = lam.card + μ.card := card_of_tableauStar p.1 p.2
    ⟨res.1.toPartition hc, (YoungDiagram.ofPartition_toPartition hc).symm ▸ res.2⟩
  have hf_eq : ∀ p : SuperTableau ε lam × SuperTableau ε μ,
      (⟨YoungDiagram.ofPartition (f p).1, (f p).2⟩ : Σ κ, SuperTableau ε κ) =
        tableauStar ⟨lam, p.1⟩ ⟨μ, p.2⟩ := fun p ↦
    superTableau_sigma_cast_pair (tableauStar ⟨lam, p.1⟩ ⟨μ, p.2⟩)
      (YoungDiagram.ofPartition_toPartition _).symm
  have hf_fib : ∀ (q : Σ ν : (lam.card + μ.card).Partition,
      SuperTableau ε (YoungDiagram.ofPartition ν)) (p : SuperTableau ε lam × SuperTableau ε μ),
      f p = q ↔ p ∈ lrMulFiber ε lam μ q.2 := by
    intro ⟨ν, t⟩ p; rw [mem_lrMulFiber, ← hf_eq p]
    refine ⟨fun hp ↦ by rw [hp], fun h ↦ ?_⟩
    exact Sigma.ext (YoungDiagram.ofPartition_injective (congrArg Sigma.fst h))
      (Sigma.ext_iff.mp h).2
  have hcard : ∀ q : Σ ν : (lam.card + μ.card).Partition,
      SuperTableau ε (YoungDiagram.ofPartition ν),
      Nat.card { p // f p = q } = superLRCoeff ε lam μ (YoungDiagram.ofPartition q.1) := by
    intro ⟨ν, t⟩; rw [← card_lrMulFiber ε lam μ t]
    exact Nat.card_congr ⟨fun ⟨p, hp⟩ ↦ ⟨p, (hf_fib ⟨ν, t⟩ p).mp hp⟩,
      fun ⟨p, hp⟩ ↦ ⟨p, (hf_fib ⟨ν, t⟩ p).mpr hp⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← sum_single_tableauToPlactic_fiberwise ε (lam.card + μ.card) f
    (fun ν ↦ superLRCoeff ε lam μ (YoungDiagram.ofPartition ν)) hcard,
    superSchurPlactic_def, superSchurPlactic_def, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
  rw [MonoidAlgebra.single_mul_single, mul_one, tableauToPlactic_mul, tableauToPlactic_def,
    tableauToPlactic_def]
  congr 1; rw [SuperPlacticMonoid.mk_eq_mk, crossSectionProperty_rows,
    SuperTableau.superRS_fst_colReading, SuperTableau.superRS_fst_colReading,
    (sigma_superTableau_eq_iff_toRows.mp (hf_eq (t₁, t₂))).symm]

/-- **Skew Littlewood--Richardson rule in $R_\Sigma$ (`T:SuperLittlewoodRichardsonRule`,
`Eq:SuperLittlewoodRichardsonRule`)**: under `lam ≤ ν` and `Nonempty (SuperTableau ε ν)`,
`S_{ν/lam} = ∑ μ : (ν.card - lam.card).Partition, c_{lam,μ}^ν • S_μ`. -/
theorem superSkewSchurPlactic_eq (ε : α → ZMod 2) {lam ν : YoungDiagram}
    (hle : lam ≤ ν) (hν : Nonempty (SuperTableau ε ν)) :
    superSkewSchurPlactic ε lam ν =
      ∑ μ : (ν.card - lam.card).Partition,
        (superLRCoeff ε lam (YoungDiagram.ofPartition μ) ν : ℤ) •
          superSchurPlactic ε (YoungDiagram.ofPartition μ) := by
  let g : SuperSkewTableau ε lam ν →
      Σ μ : (ν.card - lam.card).Partition,
        SuperTableau ε (YoungDiagram.ofPartition μ) := fun S ↦
    let rt := rectify S
    let hc : rt.1.card = ν.card - lam.card := card_rectify S
    ⟨rt.1.toPartition hc, (YoungDiagram.ofPartition_toPartition hc).symm ▸ rt.2⟩
  have hg_eq : ∀ S : SuperSkewTableau ε lam ν,
      (⟨YoungDiagram.ofPartition (g S).1, (g S).2⟩ : Σ κ, SuperTableau ε κ) = rectify S :=
    fun S ↦ superTableau_sigma_cast_pair (rectify S) (YoungDiagram.ofPartition_toPartition _).symm
  have hg_plactic : ∀ S : SuperSkewTableau ε lam ν,
      SuperPlacticMonoid.mk ε S.colReading = tableauToPlactic (g S).2 := by
    intro S
    rw [tableauToPlactic_def, SuperPlacticMonoid.mk_eq_mk, crossSectionProperty_rows,
      (crossSectionProperty_rows ε _ _).mp (colReading_rectify_rel S),
      SuperTableau.superRS_fst_colReading, SuperTableau.superRS_fst_colReading,
      (sigma_superTableau_eq_iff_toRows.mp (hg_eq S)).symm]
  have hg_fib : ∀ (q : Σ μ : (ν.card - lam.card).Partition,
      SuperTableau ε (YoungDiagram.ofPartition μ)) (S : SuperSkewTableau ε lam ν),
      g S = q ↔ S ∈ lrSkewFiber ε lam ν q.2 := by
    intro ⟨μ, T⟩ S; rw [mem_lrSkewFiber, ← hg_eq S]
    refine ⟨fun hS ↦ by rw [hS], fun h ↦ ?_⟩
    exact Sigma.ext (YoungDiagram.ofPartition_injective (congrArg Sigma.fst h))
      (Sigma.ext_iff.mp h).2
  have hcard : ∀ q : Σ μ : (ν.card - lam.card).Partition,
      SuperTableau ε (YoungDiagram.ofPartition μ),
      Nat.card { S // g S = q } = superLRCoeff ε lam (YoungDiagram.ofPartition q.1) ν := by
    intro ⟨μ, T⟩; rw [← card_lrSkewFiber ε hle hν T]
    exact Nat.card_congr ⟨fun ⟨S, hS⟩ ↦ ⟨S, (hg_fib ⟨μ, T⟩ S).mp hS⟩,
      fun ⟨S, hS⟩ ↦ ⟨S, (hg_fib ⟨μ, T⟩ S).mpr hS⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← sum_single_tableauToPlactic_fiberwise ε (ν.card - lam.card) g
    (fun μ ↦ superLRCoeff ε lam (YoungDiagram.ofPartition μ) ν) hcard,
    superSkewSchurPlactic_def]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [hg_plactic S]

/-- **Product Littlewood--Richardson rule for super Schur polynomials** in `MvPolynomial α ℤ`. -/
theorem superSchurPoly_mul (ε : α → ZMod 2) (lam μ : YoungDiagram) :
    superSchurPoly ε lam * superSchurPoly ε μ =
      ∑ ν : (lam.card + μ.card).Partition,
        (superLRCoeff ε lam μ (YoungDiagram.ofPartition ν) : ℤ) •
          superSchurPoly ε (YoungDiagram.ofPartition ν) := by
  simp only [superSchurPoly_def, ← map_mul, superSchurPlactic_mul, map_sum, map_zsmul]

/-- **Skew Littlewood--Richardson rule for super skew Schur polynomials** in
`MvPolynomial α ℤ`. -/
theorem superSkewSchurPoly_eq (ε : α → ZMod 2) {lam ν : YoungDiagram}
    (hle : lam ≤ ν) (hν : Nonempty (SuperTableau ε ν)) :
    superSkewSchurPoly ε lam ν =
      ∑ μ : (ν.card - lam.card).Partition,
        (superLRCoeff ε lam (YoungDiagram.ofPartition μ) ν : ℤ) •
          superSchurPoly ε (YoungDiagram.ofPartition μ) := by
  simp only [superSkewSchurPoly_def, superSchurPoly_def, superSkewSchurPlactic_eq ε hle hν,
    map_sum, map_zsmul]

/-- **Theorem `T:SuperLittlewoodRichardsonRule` (`Eq:SuperLittlewoodRichardsonRule`,
`SuperRSK.tex:3630-3643`)**: both the product and skew Littlewood--Richardson identities hold
in the super plactic algebra $R_\Sigma$ and in $\mathbb{Z}[X]$ (with `Nonempty (SuperTableau ε ν)`
on the outer shape $\nu$ in the skew rule). -/
theorem superLittlewoodRichardsonRule (ε : α → ZMod 2) (lam μ ν : YoungDiagram) :
    (superSchurPlactic ε lam * superSchurPlactic ε μ =
      ∑ κ : (lam.card + μ.card).Partition,
        (superLRCoeff ε lam μ (YoungDiagram.ofPartition κ) : ℤ) •
          superSchurPlactic ε (YoungDiagram.ofPartition κ)) ∧
    (lam ≤ ν → Nonempty (SuperTableau ε ν) →
      superSkewSchurPlactic ε lam ν =
        ∑ κ : (ν.card - lam.card).Partition,
          (superLRCoeff ε lam (YoungDiagram.ofPartition κ) ν : ℤ) •
            superSchurPlactic ε (YoungDiagram.ofPartition κ)) ∧
    (superSchurPoly ε lam * superSchurPoly ε μ =
      ∑ κ : (lam.card + μ.card).Partition,
        (superLRCoeff ε lam μ (YoungDiagram.ofPartition κ) : ℤ) •
          superSchurPoly ε (YoungDiagram.ofPartition κ)) ∧
    (lam ≤ ν → Nonempty (SuperTableau ε ν) →
      superSkewSchurPoly ε lam ν =
        ∑ κ : (ν.card - lam.card).Partition,
          (superLRCoeff ε lam (YoungDiagram.ofPartition κ) ν : ℤ) •
            superSchurPoly ε (YoungDiagram.ofPartition κ)) :=
  ⟨superSchurPlactic_mul ε lam μ, fun hle hν ↦ superSkewSchurPlactic_eq ε hle hν,
    superSchurPoly_mul ε lam μ, fun hle hν ↦ superSkewSchurPoly_eq ε hle hν⟩

end SchurElementsAndLRRule

end SuperPlacticAlgebraAndRule

/-! ### Section 4.1--4.2 Worked Verification and Source Erratum Witness -/

section WorkedVerificationAndErrata

/-- Single-box Young diagram `(1)`. -/
def exLRBox1 : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)
/-- Two-box horizontal Young diagram `(2)`. -/
def exLRRow2 : YoungDiagram := YoungDiagram.ofRowLens [2] (by decide)
/-- Two-box vertical Young diagram `(1, 1)`. -/
def exLRCol2 : YoungDiagram := YoungDiagram.ofRowLens [1, 1] (by decide)
/-- Three-box hook Young diagram `(2, 1)`. -/
def exLRHook21 : YoungDiagram := YoungDiagram.ofRowLens [2, 1] (by decide)

theorem exLRBox1_def : exLRBox1 = YoungDiagram.ofRowLens [1] (by decide) := by
  unfold exLRBox1; rfl
theorem exLRRow2_def : exLRRow2 = YoungDiagram.ofRowLens [2] (by decide) := by
  unfold exLRRow2; rfl
theorem exLRCol2_def : exLRCol2 = YoungDiagram.ofRowLens [1, 1] (by decide) := by
  unfold exLRCol2; rfl
theorem exLRHook21_def : exLRHook21 = YoungDiagram.ofRowLens [2, 1] (by decide) := by
  unfold exLRHook21; rfl

private theorem isSuperTableauRows_singleton {α : Type*} [LinearOrder α] (ε : α → ZMod 2)
    (a : α) : ([[a]] : List (List α)).IsSuperTableauRows ε :=
  isSuperTableauRows_cons.mpr ⟨by simp, isSuperRow_singleton ε a,
    isSuperRowAbove_nil ε [a], isSuperTableauRows_nil ε⟩

private theorem isSuperTableauRows_row2 (a b : Fin 2) (hab : superRowRel (hookParity 1 1) a b) :
    ([[a, b]] : List (List (Fin 2))).IsSuperTableauRows (hookParity 1 1) :=
  isSuperTableauRows_cons.mpr ⟨by simp, isSuperRow_cons.mpr ⟨fun _ h ↦ by
    rw [List.mem_singleton.mp h]; exact hab, isSuperRow_singleton _ _⟩,
    isSuperRowAbove_nil _ _, isSuperTableauRows_nil _⟩

/-- Single-box super tableau containing `a`. -/
def exLRBox1Tab {α : Type*} [LinearOrder α] (ε : α → ZMod 2) (a : α) :
    SuperTableau ε exLRBox1 :=
  SuperTableau.ofRows (isSuperTableauRows_singleton ε a) (by
    rw [exLRBox1_def, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]; rfl)

@[simp]
theorem toRows_exLRBox1Tab {α : Type*} [LinearOrder α] (ε : α → ZMod 2) (a : α) :
    (exLRBox1Tab ε a).toRows = [[a]] := by
  unfold exLRBox1Tab; exact SuperTableau.toRows_ofRows _ _

private def mkRow2Tab00 : SuperTableau (hookParity 1 1) exLRRow2 :=
  SuperTableau.ofRows (isSuperTableauRows_row2 0 0 (by decide)) (by
    rw [exLRRow2_def, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]; rfl)

private theorem toRows_box1_eq {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    (t : SuperTableau ε exLRBox1) : ∃ a : α, t.toRows = [[a]] := by
  have hlen : t.toRows.map List.length = [1] := by
    rw [t.map_length_toRows, exLRBox1_def, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
  rcases hrows : t.toRows with _ | ⟨_ | ⟨a, _ | _⟩, _ | _⟩ <;> simp [hrows] at hlen
  exact ⟨a, rfl⟩

private theorem colReading_of_toRows_singleton {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {t : SuperTableau ε exLRBox1} {a : α} (ht : t.toRows = [[a]]) : t.colReading = [a] := by
  have hrel := superPlacticRel_colReading_rowReading t; rw [ht] at hrel
  exact List.perm_singleton.mp hrel.perm

/-- Concrete nonzero super Littlewood--Richardson coefficient check: over
`(Fin 2, hookParity 1 1)`, $c_{(1), (1)}^{(2)} = 1$ (realized via both fibers). -/
theorem exLR_coeff_eq_one :
    superLRCoeff (hookParity 1 1) exLRBox1 exLRBox1 exLRRow2 = 1 ∧
      Nat.card (lrSkewFiber (hookParity 1 1) exLRBox1 exLRRow2
        (exLRBox1Tab (hookParity 1 1) 0)) = 1 := by
  have hle : exLRBox1 ≤ exLRRow2 := by
    rintro ⟨i, j⟩ hij; rw [exLRBox1_def, YoungDiagram.mem_ofRowLens] at hij
    rcases hij with ⟨hi, hj⟩; have hi0 : i = 0 := by simp at hi; omega
    subst hi0; rw [exLRRow2_def, YoungDiagram.mem_ofRowLens]
    exact ⟨by simp, by simp at hj ⊢; omega⟩
  have hmul : superLRCoeff (hookParity 1 1) exLRBox1 exLRBox1 exLRRow2 = 1 := by
    rw [← card_lrMulFiber (hookParity 1 1) exLRBox1 exLRBox1 mkRow2Tab00]
    have huniq : ∀ p : SuperTableau (hookParity 1 1) exLRBox1 ×
        SuperTableau (hookParity 1 1) exLRBox1,
        p ∈ lrMulFiber (hookParity 1 1) exLRBox1 exLRBox1 mkRow2Tab00 ↔
          p = (exLRBox1Tab (hookParity 1 1) 0, exLRBox1Tab (hookParity 1 1) 0) := by
      rintro ⟨t₁, t₂⟩; rw [mem_lrMulFiber, sigma_superTableau_eq_iff_toRows, toRows_tableauStar]
      obtain ⟨a, ha⟩ := toRows_box1_eq t₁; obtain ⟨b, hb⟩ := toRows_box1_eq t₂
      rw [colReading_of_toRows_singleton ha, colReading_of_toRows_singleton hb]
      change (superRS (hookParity 1 1) [a, b]).1 = mkRow2Tab00.toRows ↔ _
      have hmk : mkRow2Tab00.toRows = [[(0 : Fin 2), 0]] := by
        unfold mkRow2Tab00; exact SuperTableau.toRows_ofRows _ _
      have h1 : t₁ = exLRBox1Tab (hookParity 1 1) 0 ↔ a = 0 := by
        rw [← SuperTableau.toRows_injective.eq_iff, ha, toRows_exLRBox1Tab]; simp
      have h2 : t₂ = exLRBox1Tab (hookParity 1 1) 0 ↔ b = 0 := by
        rw [← SuperTableau.toRows_injective.eq_iff, hb, toRows_exLRBox1Tab]; simp
      rw [hmk, Prod.ext_iff, h1, h2]; fin_cases a <;> fin_cases b <;> decide
    have heq : lrMulFiber (hookParity 1 1) exLRBox1 exLRBox1 mkRow2Tab00 ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ ⟨(exLRBox1Tab (hookParity 1 1) 0, exLRBox1Tab (hookParity 1 1) 0),
        (huniq _).mpr rfl⟩, fun ⟨p, hp⟩ ↦ Subtype.ext ((huniq p).mp hp).symm, fun _ ↦ rfl⟩
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_unit]
  refine ⟨hmul, ?_⟩
  rw [card_lrSkewFiber (hookParity 1 1) hle ⟨mkRow2Tab00⟩ (exLRBox1Tab (hookParity 1 1) 0), hmul]

private theorem mem_hook21_sdiff_iff (i j : ℕ) :
    ((i, j) ∈ exLRHook21 ∧ (i, j) ∉ exLRCol2) ↔ i = 0 ∧ j = 1 := by
  rw [exLRHook21_def, exLRCol2_def, YoungDiagram.mem_ofRowLens, YoungDiagram.mem_ofRowLens]
  constructor
  · rintro ⟨⟨hi, hj⟩, hnot⟩; simp only [List.length_cons, List.length_nil] at hi
    by_contra hbad; apply hnot; refine ⟨by simp; omega, ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp at hj ⊢ <;> omega
  · rintro ⟨rfl, rfl⟩; exact ⟨by decide, fun ⟨_, hj⟩ ↦ by simp at hj⟩

/-- **Erratum witness for Sections 4.1--4.2 (`SuperRSK.tex:3630-3643, 3678-3681`)**:
over `(Fin 1, hookParity 1 0)` (`m = 1, n = 0`), taking `lam = (1, 1)`, `ν = (2, 1)`, `μ = (1)`:
1. `lam ≤ ν` (`ν / lam` is the single cell `(0, 1)`),
2. `IsEmpty (SuperTableau (hookParity 1 0) ν)` (since `ν` is not a `(1 | 0)`-hook partition),
3. `superSkewSchurPlactic (hookParity 1 0) lam ν = superSchurPlactic (hookParity 1 0) μ ≠ 0`
   and `superSkewSchurPoly (hookParity 1 0) lam ν = MvPolynomial.X 0 ≠ 0`,
4. yet `∀ κ, superLRCoeff (hookParity 1 0) lam κ ν = 0`, so both the skew LR expansion sum
   vanishes and `Nat.card (lrSkewFiber (hookParity 1 0) lam ν T0) = 1 ≠ 0 = superLRCoeff ...`. -/
theorem errata_non_hook_outer_lr_mismatch :
    exLRCol2 ≤ exLRHook21 ∧
      IsEmpty (SuperTableau (hookParity 1 0) exLRHook21) ∧
      superSkewSchurPlactic (hookParity 1 0) exLRCol2 exLRHook21 =
        superSchurPlactic (hookParity 1 0) exLRBox1 ∧
      superSkewSchurPlactic (hookParity 1 0) exLRCol2 exLRHook21 ≠ 0 ∧
      superSkewSchurPoly (hookParity 1 0) exLRCol2 exLRHook21 = MvPolynomial.X 0 ∧
      (∀ κ : YoungDiagram, superLRCoeff (hookParity 1 0) exLRCol2 κ exLRHook21 = 0) ∧
      Nat.card (lrSkewFiber (hookParity 1 0) exLRCol2 exLRHook21
        (exLRBox1Tab (hookParity 1 0) 0)) = 1 := by
  have hle : exLRCol2 ≤ exLRHook21 := by
    rintro ⟨i, j⟩ hij; rw [exLRCol2_def, YoungDiagram.mem_ofRowLens] at hij
    rcases hij with ⟨hi, hj⟩; simp only [List.length_cons, List.length_nil] at hi
    rw [exLRHook21_def, YoungDiagram.mem_ofRowLens]; refine ⟨by simp; omega, ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp at hj ⊢ <;> omega
  have hempty : IsEmpty (SuperTableau (hookParity 1 0) exLRHook21) := ⟨fun T ↦ by
    have h00 : (0, 0) ∈ exLRHook21 := by rw [exLRHook21_def, YoungDiagram.mem_ofRowLens]; decide
    have h10 : (1, 0) ∈ exLRHook21 := by rw [exLRHook21_def, YoungDiagram.mem_ofRowLens]; decide
    have hc := T.colRel (by omega : 0 < 1) h10
    rw [Fin.eq_zero (T.get 0 0 h00), Fin.eq_zero (T.get 1 0 h10), superColRel_refl_iff] at hc
    revert hc; decide⟩
  have hcard_box1 : ∀ T : SuperTableau (hookParity 1 0) exLRBox1,
      T = exLRBox1Tab (hookParity 1 0) 0 := fun T ↦ by
    obtain ⟨a, ha⟩ := toRows_box1_eq T; obtain rfl : a = 0 := Fin.eq_zero a
    exact SuperTableau.toRows_injective (ha.trans (toRows_exLRBox1Tab _ _).symm)
  have hschur_eq : superSchurPlactic (hookParity 1 0) exLRBox1 =
      MonoidAlgebra.single (SuperPlacticMonoid.mk (hookParity 1 0) [0]) 1 := by
    rw [superSchurPlactic_def, show (Finset.univ :
        Finset (SuperTableau (hookParity 1 0) exLRBox1)) = {exLRBox1Tab (hookParity 1 0) 0} by
          ext T; simp [hcard_box1 T], Finset.sum_singleton, tableauToPlactic_def,
      colReading_of_toRows_singleton (toRows_exLRBox1Tab _ _)]
  let S0 : SuperSkewTableau (hookParity 1 0) exLRCol2 exLRHook21 :=
    { entry := fun i j ↦ if i = 0 ∧ j = 1 then some 0 else none, le := hle
      isSome' := fun hin hout ↦ by
        obtain ⟨rfl, rfl⟩ := (mem_hook21_sdiff_iff _ _).mp ⟨hout, hin⟩; simp
      none_inner' := fun hin ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ by
        subst h1; subst h2; exact absurd hin ((mem_hook21_sdiff_iff 0 1).mpr ⟨rfl, rfl⟩).2
      none_outer' := fun hout ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ by
        subst h1; subst h2; exact absurd ((mem_hook21_sdiff_iff 0 1).mpr ⟨rfl, rfl⟩).1 hout
      row_rel' := fun {i j₁ j₂ x y} _ _ _ hx hy ↦ by
        have h1 : i = 0 ∧ j₁ = 1 := by by_contra h; rw [ite_eq_right h] at hx; cases hx
        have h2 : i = 0 ∧ j₂ = 1 := by by_contra h; rw [ite_eq_right h] at hy; cases hy
        omega
      col_rel' := fun {i₁ i₂ j x y} _ _ _ hx hy ↦ by
        have h1 : i₁ = 0 ∧ j = 1 := by by_contra h; rw [ite_eq_right h] at hx; cases hx
        have h2 : i₂ = 0 ∧ j = 1 := by by_contra h; rw [ite_eq_right h] at hy; cases hy
        omega }
  have hS_uniq : ∀ S : SuperSkewTableau (hookParity 1 0) exLRCol2 exLRHook21, S = S0 := by
    intro S; apply SuperSkewTableau.ext; intro i j
    by_cases hmem : (i, j) ∈ exLRHook21 ∧ (i, j) ∉ exLRCol2
    · obtain ⟨rfl, rfl⟩ := (mem_hook21_sdiff_iff i j).mp hmem
      rw [S.eq_some_get hmem.2 hmem.1, S0.eq_some_get hmem.2 hmem.1,
        Fin.eq_zero (S.get 0 1 hmem.2 hmem.1), Fin.eq_zero (S0.get 0 1 hmem.2 hmem.1)]
    · rw [S.none_of_notMem_sdiff (by simpa [Finset.mem_sdiff] using hmem),
        S0.none_of_notMem_sdiff (by simpa [Finset.mem_sdiff] using hmem)]
  have hS0_col : S0.colReading = [0] := by
    have hlen : S0.colReading.length = 1 := by
      have hc1 : exLRHook21.card = 3 := by
        rw [← YoungDiagram.sum_rowLens_eq_card, exLRHook21_def,
          YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]; decide
      have hc2 : exLRCol2.card = 2 := by
        rw [← YoungDiagram.sum_rowLens_eq_card, exLRCol2_def,
          YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]; decide
      rw [SuperSkewTableau.length_colReading, hc1, hc2]
    rcases hcr : S0.colReading with _ | ⟨x, _ | _⟩ <;> simp [hcr] at hlen
    rw [Fin.eq_zero x]
  have hskew_eq : superSkewSchurPlactic (hookParity 1 0) exLRCol2 exLRHook21 =
      MonoidAlgebra.single (SuperPlacticMonoid.mk (hookParity 1 0) [0]) 1 := by
    rw [superSkewSchurPlactic_def, show (Finset.univ :
        Finset (SuperSkewTableau (hookParity 1 0) exLRCol2 exLRHook21)) = {S0} by
          ext S; simp [hS_uniq S], Finset.sum_singleton, hS0_col]
  have hpoly_eq : superSkewSchurPoly (hookParity 1 0) exLRCol2 exLRHook21 = MvPolynomial.X 0 := by
    rw [superSkewSchurPoly_def, hskew_eq, placticToMvPolynomial_single_mk]; simp
  have hskew_ne : superSkewSchurPlactic (hookParity 1 0) exLRCol2 exLRHook21 ≠ 0 := fun h0 ↦
    MvPolynomial.X_ne_zero (0 : Fin (1 + 0))
      (by rw [← hpoly_eq, superSkewSchurPoly_def, h0, map_zero])
  have hfib : Nat.card (lrSkewFiber (hookParity 1 0) exLRCol2 exLRHook21
      (exLRBox1Tab (hookParity 1 0) 0)) = 1 := by
    have hrec0 : rectify S0 = ⟨exLRBox1, exLRBox1Tab (hookParity 1 0) 0⟩ := by
      rw [rectify_eq_ofWord, hS0_col, sigma_superTableau_eq_iff_toRows,
        SuperTableau.toRows_ofWord, toRows_exLRBox1Tab]; decide
    have heq : lrSkewFiber (hookParity 1 0) exLRCol2 exLRHook21
        (exLRBox1Tab (hookParity 1 0) 0) ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ ⟨S0, mem_lrSkewFiber.mpr hrec0⟩,
        fun ⟨S, _⟩ ↦ Subtype.ext (hS_uniq S).symm, fun _ ↦ rfl⟩
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_unit]
  exact ⟨hle, hempty, hskew_eq.trans hschur_eq.symm, hskew_ne, hpoly_eq,
    fun κ ↦ superLRCoeff_eq_zero_of_isEmpty _ _ _ _ hempty, hfib⟩

end WorkedVerificationAndErrata

end Papers.arxiv_2206_15451
end
