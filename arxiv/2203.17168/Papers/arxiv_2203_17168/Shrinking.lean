module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikos Leonardos, "Lower bounds for uniform
   read-once threshold formulae in the randomized decision tree model", arXiv:2203.17168,
   https://arxiv.org/abs/2203.17168. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_17168.LayerBounds
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized-cost single-gate tree shrinking (Section 3.2)

This module formalizes the single-gate shrinking method of Section 3.2 of `arXiv:2203.17168`:
monadic tree substitution, single-leaf expansion into a `T^n_k` threshold gate, exact product
factorization of the recursive top-down (Saks–Wigderson) reluctant distribution, the shrinking
construction on deterministic and randomized decision trees, Fact 2 (`obs.randq`), the auxiliary
cost function `ψ` from Equation (3) (`equ.psistar`), Proposition 1 (`prop:costdiff`), and the
single-gate shrinking inequality (`arxiv.tex:578-587`). Iterated whole-level shrinking and the
flat-uniform counterexample are formalized in `ShrinkingIter.lean`.

## Main definitions

* `Papers.arxiv_2203_17168.ThresholdTree.subst`, `ThresholdTree.expandAt`: monadic substitution
  of threshold trees at leaves and single-leaf expansion into a `T^n_k` gate.
* `Papers.arxiv_2203_17168.shrinkDetTree`, `shrinkRandTree`: the shrinking construction turning
  a (deterministic or randomized) decision tree for `T = T'.expandAt u (m + 1) k` into one for
  `T'`.
* `Papers.arxiv_2203_17168.shrinkCostFn`: the auxiliary cost function `ψ` from Equation (3)
  (`equ.psistar`).

## Main results

* `Papers.arxiv_2203_17168.ThresholdTree.reluctantWeight_subst`, `reluctantWeight_expandAt`:
  exact factorization of the recursive top-down reluctant distribution.
* `Papers.arxiv_2203_17168.shrinkRandTree_computes`: Fact 2 (`obs.randq`).
* `Papers.arxiv_2203_17168.expGenCost_shrinkRandTree`: Proposition 1 (`prop:costdiff`).
-/

public section

namespace Papers.arxiv_2203_17168

open Cslib Convexity Finset
open scoped BigOperators

/-! ### Tree substitution and single-gate expansion -/

namespace ThresholdTree

/-- Substitute each leaf `w : T'.Leaf` with a threshold tree `f w`. -/
@[expose] def subst : (T' : ThresholdTree) → (T'.Leaf → ThresholdTree) → ThresholdTree
  | .leaf, f => f ()
  | .gate m l children, f => .gate m l fun j ↦ (children j).subst fun w ↦ f ⟨j, w⟩

@[simp]
theorem subst_leaf (f : Leaf .leaf → ThresholdTree) :
    ThresholdTree.subst .leaf f = f () := rfl

theorem subst_gate (m l : ℕ) (children : Fin m → ThresholdTree)
    (f : Leaf (.gate m l children) → ThresholdTree) :
    ThresholdTree.subst (.gate m l children) f =
      .gate m l fun j ↦ (children j).subst fun w ↦ f ⟨j, w⟩ := rfl

/-- Canonical leaf equivalence `(T'.subst f).Leaf ≃ (w : T'.Leaf) × (f w).Leaf`. -/
def substLeafEquiv :
    (T' : ThresholdTree) → (f : T'.Leaf → ThresholdTree) →
      (T'.subst f).Leaf ≃ (w : T'.Leaf) × (f w).Leaf
  | .leaf, f =>
    { toFun := fun l ↦ ⟨(), l⟩
      invFun := fun ⟨(), l⟩ ↦ l
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨(), _⟩ ↦ rfl }
  | .gate m l children, f =>
    { toFun := fun ⟨j, p⟩ ↦
        let q := substLeafEquiv (children j) (fun w ↦ f ⟨j, w⟩) p
        ⟨⟨j, q.1⟩, q.2⟩
      invFun := fun ⟨⟨j, w⟩, r⟩ ↦
        ⟨j, (substLeafEquiv (children j) (fun w' ↦ f ⟨j, w'⟩)).symm ⟨w, r⟩⟩
      left_inv := fun ⟨j, p⟩ ↦ by
        simp only [Sigma.eta, Equiv.symm_apply_apply]
        rfl
      right_inv := fun ⟨⟨j, w⟩, r⟩ ↦ by
        dsimp only
        rw [Equiv.apply_symm_apply] }

theorem subst_leaf_id : ∀ T : ThresholdTree, T.subst (fun _ ↦ .leaf) = T
  | .leaf => rfl
  | .gate m l children => by
    simp only [subst]
    congr 1
    funext j
    exact subst_leaf_id (children j)

theorem subst_subst :
    ∀ (T' : ThresholdTree) (f : T'.Leaf → ThresholdTree)
      (g : (T'.subst f).Leaf → ThresholdTree),
      (T'.subst f).subst g =
        T'.subst fun w ↦ (f w).subst fun r ↦ g ((substLeafEquiv T' f).symm ⟨w, r⟩)
  | .leaf, _, _ => rfl
  | .gate _ _ children, f, g => by
    simp only [subst]
    congr 1
    funext j
    exact subst_subst (children j) (fun w ↦ f ⟨j, w⟩) (fun p ↦ g ⟨j, p⟩)

private theorem gate_cast_sigma {m' l' : ℕ} {A B : Fin m' → ThresholdTree}
    (hAB : A = B) (j₀ : Fin m') (x : (B j₀).Leaf) :
    ((congrArg (ThresholdTree.gate m' l') hAB).symm ▸ (⟨j₀, x⟩ :
      (ThresholdTree.gate m' l' B).Leaf) :
      (ThresholdTree.gate m' l' A).Leaf) =
    ⟨j₀, (congrFun hAB j₀).symm ▸ x⟩ := by
  subst hAB; rfl

/-- Under an equality `R.subst f₂ = (R.subst f₁).subst g₁`, the `R.Leaf` coordinate of a leaf in
`R.subst f₂` agrees with the `R.Leaf` coordinate of its ancestor in `R.subst f₁`. -/
theorem substLeafEquiv_comp_fst :
    ∀ (R : ThresholdTree) (f₁ : R.Leaf → ThresholdTree)
      (g₁ : (R.subst f₁).Leaf → ThresholdTree)
      (f₂ : R.Leaf → ThresholdTree)
      (heq : R.subst f₂ = (R.subst f₁).subst g₁)
      (p : (R.subst f₁).Leaf) (r : (g₁ p).Leaf),
      (substLeafEquiv R f₂
        (heq.symm ▸ (substLeafEquiv (R.subst f₁) g₁).symm ⟨p, r⟩)).1 =
      (substLeafEquiv R f₁ p).1
  | .leaf, _, _, _, _, _, _ => rfl
  | .gate m' l' ch, f₁, g₁, f₂, heq, ⟨j, pj⟩, r => by
    have hch_fun : (fun j' ↦ (ch j').subst (fun w ↦ f₂ ⟨j', w⟩)) =
        (fun j' ↦ ((ch j').subst (fun w ↦ f₁ ⟨j', w⟩)).subst (fun q ↦ g₁ ⟨j', q⟩)) :=
      eq_of_heq (ThresholdTree.gate.inj heq).2.2
    have hch_eq (j' : Fin m') : (ch j').subst (fun w ↦ f₂ ⟨j', w⟩) =
        ((ch j').subst (fun w ↦ f₁ ⟨j', w⟩)).subst (fun q ↦ g₁ ⟨j', q⟩) :=
      congrFun hch_fun j'
    have htr :
        (heq.symm ▸ (substLeafEquiv ((gate m' l' ch).subst f₁) g₁).symm ⟨⟨j, pj⟩, r⟩ :
          ((gate m' l' ch).subst f₂).Leaf) =
        (⟨j, (hch_eq j).symm ▸
          (substLeafEquiv ((ch j).subst (fun w ↦ f₁ ⟨j, w⟩))
            (fun q ↦ g₁ ⟨j, q⟩)).symm ⟨pj, r⟩⟩ :
          (j' : Fin m') × ((ch j').subst fun w ↦ f₂ ⟨j', w⟩).Leaf) :=
      gate_cast_sigma hch_fun j _
    rw [htr]
    have hsub := substLeafEquiv_comp_fst (ch j) (fun w ↦ f₁ ⟨j, w⟩) (fun q ↦ g₁ ⟨j, q⟩)
      (fun w ↦ f₂ ⟨j, w⟩) (hch_eq j) pj r
    exact Sigma.ext rfl (heq_of_eq hsub)

theorem valid_subst :
    ∀ {T' : ThresholdTree} {f : T'.Leaf → ThresholdTree},
      T'.Valid → (∀ w, (f w).Valid) → (T'.subst f).Valid
  | .leaf, _, _, hf => hf ()
  | .gate _ _ _, _, ⟨hl1, hlm, hch⟩, hf =>
    ⟨hl1, hlm, fun j ↦ valid_subst (hch j) fun w ↦ hf ⟨j, w⟩⟩

theorem eval_subst :
    ∀ (T' : ThresholdTree) (f : T'.Leaf → ThresholdTree) (x : (T'.subst f).Leaf → Bool),
      (T'.subst f).eval x =
        T'.eval fun w ↦ (f w).eval fun r ↦ x ((substLeafEquiv T' f).symm ⟨w, r⟩)
  | .leaf, _, _ => by
    dsimp only [subst]
    rw [eval_leaf]
    rfl
  | .gate n k children, f, x => by
    let f' : (j : Fin n) → (children j).Leaf → ThresholdTree := fun j w ↦ f ⟨j, w⟩
    let x' : (gate n k fun j ↦ (children j).subst (f' j)).Leaf → Bool := x
    change (gate n k fun j ↦ (children j).subst (f' j)).eval x' =
      (gate n k children).eval fun w ↦ (f w).eval fun r ↦ x ((substLeafEquiv _ f).symm ⟨w, r⟩)
    rw [eval_gate, eval_gate]
    congr 1
    funext j
    exact eval_subst (children j) (f' j) (fun p ↦ x' ⟨j, p⟩)

/-- Exact product factorization of the recursive top-down reluctant distribution under tree
substitution. -/
theorem reluctantWeight_subst :
    ∀ {T' : ThresholdTree} {f : T'.Leaf → ThresholdTree},
      T'.Valid → (∀ w, (f w).Valid) → ∀ (b : Bool) (x : (T'.subst f).Leaf → Bool),
        let xw : (w : T'.Leaf) → (f w).Leaf → Bool :=
          fun w r ↦ x ((substLeafEquiv T' f).symm ⟨w, r⟩)
        let v : T'.Leaf → Bool := fun w ↦ (f w).eval (xw w)
        (T'.subst f).reluctantWeight b x =
          T'.reluctantWeight b v * ∏ w : T'.Leaf, (f w).reluctantWeight (v w) (xw w)
  | .leaf, f, _, hf, b, x => by
    dsimp only
    let u0 : ThresholdTree.leaf.Leaf := ()
    have hprod :
        (∏ w : ThresholdTree.leaf.Leaf,
          (f w).reluctantWeight
            ((f w).eval fun r ↦ x ((substLeafEquiv .leaf f).symm ⟨w, r⟩))
            (fun r ↦ x ((substLeafEquiv .leaf f).symm ⟨w, r⟩))) =
        (f u0).reluctantWeight ((f u0).eval x) x := by
      rw [Finset.prod_eq_single u0]
      · rfl
      · intro ⟨⟩ _ hw; exact (hw rfl).elim
      · intro h; exact (h (Finset.mem_univ u0)).elim
    rw [hprod, reluctantWeight_leaf]
    have hev_eq : (f u0).eval (fun r ↦ x ((substLeafEquiv .leaf f).symm ⟨u0, r⟩)) =
        (f u0).eval x := rfl
    change (f u0).reluctantWeight b x =
      (if (f u0).eval (fun r ↦ x ((substLeafEquiv .leaf f).symm ⟨u0, r⟩)) = b then 1 else 0) *
        (f u0).reluctantWeight ((f u0).eval x) x
    rw [hev_eq]
    by_cases hev : (f u0).eval x = b
    · simp only [hev, ↓reduceIte, one_mul]
    · simp only [hev, ↓reduceIte, zero_mul]
      exact reluctantWeight_eq_zero_of_eval_ne (hf u0) hev
  | .gate m l children, f, ⟨_, _, hch⟩, hf, b, x => by
    dsimp only
    let f' : (j : Fin m) → (children j).Leaf → ThresholdTree := fun j w ↦ f ⟨j, w⟩
    let x' : (gate m l fun j ↦ (children j).subst (f' j)).Leaf → Bool := x
    let xw : (w : (gate m l children).Leaf) → (f w).Leaf → Bool :=
      fun w r ↦ x ((substLeafEquiv (gate m l children) f).symm ⟨w, r⟩)
    let v : (gate m l children).Leaf → Bool := fun w ↦ (f w).eval (xw w)
    let vc : Fin m → Bool := fun j ↦ (children j).eval fun w ↦ v ⟨j, w⟩
    have hev_child (j : Fin m) :
        ((children j).subst (f' j)).eval (fun p ↦ x' ⟨j, p⟩) = vc j :=
      eval_subst (children j) (f' j) (fun p ↦ x' ⟨j, p⟩)
    change (gate m l fun j ↦ (children j).subst (f' j)).reluctantWeight b x' =
      (gate m l children).reluctantWeight b v *
        ∏ w : (gate m l children).Leaf, (f w).reluctantWeight (v w) (xw w)
    rw [reluctantWeight_gate, reluctantWeight_gate]
    dsimp only
    simp_rw [hev_child]
    have hvc : (fun j ↦ (children j).eval fun w ↦ v ⟨j, w⟩) = vc := rfl
    change (if BitString.weight vc = if b = true then l else l - 1 then
        (↑(m.choose (if b = true then l else l - 1)))⁻¹ *
          ∏ j, ((children j).subst (f' j)).reluctantWeight (vc j) fun p ↦ x' ⟨j, p⟩
      else 0) =
      (if BitString.weight vc = if b = true then l else l - 1 then
        (↑(m.choose (if b = true then l else l - 1)))⁻¹ *
          ∏ j, (children j).reluctantWeight (vc j) fun w ↦ v ⟨j, w⟩
      else 0) * ∏ w, (f w).reluctantWeight (v w) (xw w)
    by_cases hw : BitString.weight vc = (if b then l else l - 1)
    · simp only [hw, ↓reduceIte]
      have hih (j : Fin m) :
          ((children j).subst (f' j)).reluctantWeight (vc j) (fun p ↦ x' ⟨j, p⟩) =
            (children j).reluctantWeight (vc j) (fun w ↦ v ⟨j, w⟩) *
              ∏ w : (children j).Leaf, (f ⟨j, w⟩).reluctantWeight (v ⟨j, w⟩) (xw ⟨j, w⟩) :=
        reluctantWeight_subst (hch j) (fun w ↦ hf ⟨j, w⟩) (vc j) (fun p ↦ x' ⟨j, p⟩)
      simp_rw [hih, Finset.prod_mul_distrib]
      have hsigma :
          (∏ w : (gate m l children).Leaf, (f w).reluctantWeight (v w) (xw w)) =
            ∏ j : Fin m, ∏ w : (children j).Leaf,
              (f ⟨j, w⟩).reluctantWeight (v ⟨j, w⟩) (xw ⟨j, w⟩) :=
        Fintype.prod_sigma (fun p : (j : Fin m) × (children j).Leaf ↦
          (f p).reluctantWeight (v p) (xw p))
      rw [hsigma]
      ring
    · simp only [hw, ↓reduceIte, zero_mul]

/-- A single depth-1 threshold gate `T^n_k` whose `n` children are leaves. -/
@[expose] def unitGate (n k : ℕ) : ThresholdTree := .gate n k fun _ ↦ .leaf

theorem valid_unitGate {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : (unitGate n k).Valid :=
  ⟨hk1, hkn, fun _ ↦ trivial⟩

/-- Expand a single leaf `u : T'.Leaf` into a threshold gate `T^n_k` with `n` fresh leaves. -/
@[expose] def expandAt (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ) : ThresholdTree :=
  T'.subst fun w ↦ if w = u then unitGate n k else .leaf

theorem expandAt_eq_subst (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ) :
    T'.expandAt u n k = T'.subst fun w ↦ if w = u then unitGate n k else .leaf := rfl

theorem valid_expandAt {T' : ThresholdTree} (hT' : T'.Valid) (u : T'.Leaf)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : (T'.expandAt u n k).Valid :=
  valid_subst hT' fun w ↦ by
    split_ifs
    · exact valid_unitGate hk1 hkn
    · exact trivial

/-- Canonical decomposition of `(T'.expandAt u n k).Leaf` into the non-`u` leaves of `T'` and the
`n` fresh leaves of the new gate `T^n_k`. -/
def expandLeafEquiv (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ) :
    (T'.expandAt u n k).Leaf ≃ { w : T'.Leaf // w ≠ u } ⊕ Fin n :=
  (substLeafEquiv T' (fun w ↦ if w = u then unitGate n k else .leaf)).trans
    { toFun := fun ⟨w, l⟩ ↦
        if h : w = u then
          let l' : (unitGate n k).Leaf :=
            cast (show (if w = u then unitGate n k else .leaf).Leaf = (unitGate n k).Leaf by
              simp [h]) l
          Sum.inr l'.1
        else Sum.inl ⟨w, h⟩
      invFun := fun
        | .inl ⟨w, hw⟩ =>
          ⟨w, cast (show Unit = (if w = u then unitGate n k else .leaf).Leaf by
            simp [hw, leaf_leaf]) ()⟩
        | .inr j =>
          ⟨u, cast (show (unitGate n k).Leaf = (if u = u then unitGate n k else .leaf).Leaf by
            simp) (⟨j, ()⟩ : (unitGate n k).Leaf)⟩
      left_inv := fun ⟨w, l⟩ ↦ by
        by_cases h : w = u
        · subst h
          simp only [↓reduceDIte]
          ext
          · rfl
          · refine heq_of_eq ?_
            have hl : cast (show (if w = w then unitGate n k else .leaf).Leaf =
                (unitGate n k).Leaf by simp) l =
                ⟨(cast (show (if w = w then unitGate n k else .leaf).Leaf =
                  (unitGate n k).Leaf by simp) l).1, ()⟩ := by
              rcases (cast (show (if w = w then unitGate n k else .leaf).Leaf =
                (unitGate n k).Leaf by simp) l) with ⟨j, ⟨⟩⟩
              rfl
            have hcast : ∀ {α β : Type} (heq : α = β) (a : α),
                cast heq.symm (cast heq a) = a := fun heq a ↦ by subst heq; rfl
            rw [← hl, hcast]
        · simp only [h, ↓reduceDIte]
          ext
          · rfl
          · refine heq_of_eq ?_
            have hsub : Subsingleton (if w = u then unitGate n k else .leaf).Leaf := by
              simp only [h, ↓reduceIte, leaf_leaf]
              infer_instance
            exact Subsingleton.elim _ _
      right_inv := fun
        | .inl ⟨w, hw⟩ => by simp [hw]
        | .inr j => by
          simp only [↓reduceDIte]
          congr 1
          have hcast : ∀ {α β : Type} (heq : α = β) (b : β),
              cast heq (cast heq.symm b) = b := fun heq b ↦ by subst heq; rfl
          simpa using congrArg Sigma.fst (hcast
            (show (if u = u then unitGate n k else .leaf).Leaf = (unitGate n k).Leaf by simp)
            (⟨j, ()⟩ : (unitGate n k).Leaf)) }

/-- Embed a leaf `w ≠ u` of `T'` into `(T'.expandAt u n k).Leaf`. -/
@[expose] def liftOff (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ) (w : T'.Leaf) (hw : w ≠ u) :
    (T'.expandAt u n k).Leaf :=
  (expandLeafEquiv T' u n k).symm (Sum.inl ⟨w, hw⟩)

/-- Embed a gate leaf `j : Fin n` of the expanded node `u` into `(T'.expandAt u n k).Leaf`. -/
@[expose] def liftGate (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ) (j : Fin n) :
    (T'.expandAt u n k).Leaf :=
  (expandLeafEquiv T' u n k).symm (Sum.inr j)

theorem liftOff_eq_substLeafEquiv_symm (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ)
    (w : T'.Leaf) (hw : w ≠ u) :
    liftOff T' u n k w hw =
      (substLeafEquiv T' (fun w' ↦ if w' = u then unitGate n k else .leaf)).symm
        ⟨w, cast (show Unit = (if w = u then unitGate n k else .leaf).Leaf by
          simp [hw, leaf_leaf]) ()⟩ := by
  rfl

theorem liftGate_eq_substLeafEquiv_symm (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ)
    (j : Fin n) :
    liftGate T' u n k j =
      (substLeafEquiv T' (fun w' ↦ if w' = u then unitGate n k else .leaf)).symm
        ⟨u, cast (show (unitGate n k).Leaf = (if u = u then unitGate n k else .leaf).Leaf by
          simp) (⟨j, ()⟩ : (unitGate n k).Leaf)⟩ := by
  rfl

@[simp]
theorem expandLeafEquiv_liftOff (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ)
    (w : T'.Leaf) (hw : w ≠ u) :
    expandLeafEquiv T' u n k (liftOff T' u n k w hw) = Sum.inl ⟨w, hw⟩ :=
  (expandLeafEquiv T' u n k).apply_symm_apply _

@[simp]
theorem expandLeafEquiv_liftGate (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ) (j : Fin n) :
    expandLeafEquiv T' u n k (liftGate T' u n k j) = Sum.inr j :=
  (expandLeafEquiv T' u n k).apply_symm_apply _

theorem eq_liftOff_of_expandLeafEquiv {T' : ThresholdTree} {u : T'.Leaf} {n k : ℕ}
    {l : (T'.expandAt u n k).Leaf} {w : T'.Leaf} {hw : w ≠ u}
    (h : expandLeafEquiv T' u n k l = Sum.inl ⟨w, hw⟩) :
    l = liftOff T' u n k w hw := by
  rw [liftOff, ← h, Equiv.symm_apply_apply]

theorem eq_liftGate_of_expandLeafEquiv {T' : ThresholdTree} {u : T'.Leaf} {n k : ℕ}
    {l : (T'.expandAt u n k).Leaf} {j : Fin n}
    (h : expandLeafEquiv T' u n k l = Sum.inr j) :
    l = liftGate T' u n k j := by
  rw [liftGate, ← h, Equiv.symm_apply_apply]

/-- Combine an assignment `σ'` on `T'` (ignoring `σ' u`) with a gate assignment `y : Fin n → Bool`
into an assignment on `T'.expandAt u n k`. -/
@[expose] def mergeAssign (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ)
    (σ' : T'.Leaf → Bool) (y : Fin n → Bool) : (T'.expandAt u n k).Leaf → Bool :=
  fun l ↦ match expandLeafEquiv T' u n k l with
    | .inl ⟨w, _⟩ => σ' w
    | .inr j => y j

@[simp]
theorem mergeAssign_liftOff (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ)
    (σ' : T'.Leaf → Bool) (y : Fin n → Bool) (w : T'.Leaf) (hw : w ≠ u) :
    mergeAssign T' u n k σ' y (liftOff T' u n k w hw) = σ' w := by
  simp [mergeAssign]

@[simp]
theorem mergeAssign_liftGate (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ)
    (σ' : T'.Leaf → Bool) (y : Fin n → Bool) (j : Fin n) :
    mergeAssign T' u n k σ' y (liftGate T' u n k j) = y j := by
  simp [mergeAssign]

/-- Extract the `n`-bit gate input from an assignment `σ` on `T'.expandAt u n k`. -/
@[expose] def gateBits (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ)
    (σ : (T'.expandAt u n k).Leaf → Bool) : Fin n → Bool :=
  fun j ↦ σ (liftGate T' u n k j)

/-- Output bit `b = T^n_k(σ_{v_1}, …, σ_{v_n})` of the expanded gate at `u`. -/
@[expose] def gateVal (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ)
    (σ : (T'.expandAt u n k).Leaf → Bool) : Bool :=
  Cslib.threshold n k (gateBits T' u n k σ)

/-- Project an assignment `σ` on `T'.expandAt u n k` to an assignment on `T'` by evaluating the
expanded gate at `u`. -/
@[expose] def projectAssign (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ)
    (σ : (T'.expandAt u n k).Leaf → Bool) : T'.Leaf → Bool :=
  fun w ↦ if hw : w = u then gateVal T' u n k σ else σ (liftOff T' u n k w hw)

theorem gateVal_eq_threshold (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ)
    (σ : (T'.expandAt u n k).Leaf → Bool) :
    gateVal T' u n k σ = Cslib.threshold n k (gateBits T' u n k σ) := rfl

@[simp]
theorem projectAssign_self (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ)
    (σ : (T'.expandAt u n k).Leaf → Bool) :
    projectAssign T' u n k σ u = gateVal T' u n k σ := by
  simp [projectAssign]

theorem projectAssign_ne (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ)
    (σ : (T'.expandAt u n k).Leaf → Bool) {w : T'.Leaf} (hw : w ≠ u) :
    projectAssign T' u n k σ w = σ (liftOff T' u n k w hw) := by
  simp [projectAssign, hw]

@[simp]
theorem gateBits_mergeAssign (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ)
    (σ' : T'.Leaf → Bool) (y : Fin n → Bool) :
    gateBits T' u n k (mergeAssign T' u n k σ' y) = y := by
  funext j
  simp [gateBits]

@[simp]
theorem gateVal_mergeAssign (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ)
    (σ' : T'.Leaf → Bool) (y : Fin n → Bool) :
    gateVal T' u n k (mergeAssign T' u n k σ' y) = Cslib.threshold n k y := by
  simp [gateVal]

theorem projectAssign_mergeAssign (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ)
    (σ' : T'.Leaf → Bool) (y : Fin n → Bool) (hy : Cslib.threshold n k y = σ' u) :
    projectAssign T' u n k (mergeAssign T' u n k σ' y) = σ' := by
  funext w
  by_cases hw : w = u
  · subst hw
    simp [hy]
  · simp [projectAssign, hw]

theorem mergeAssign_projectAssign_gateBits (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ)
    (σ : (T'.expandAt u n k).Leaf → Bool) :
    mergeAssign T' u n k (projectAssign T' u n k σ) (gateBits T' u n k σ) = σ := by
  funext l
  dsimp only [mergeAssign]
  cases h : expandLeafEquiv T' u n k l with
  | inl p =>
    rcases p with ⟨w, hw⟩
    have hl : l = liftOff T' u n k w hw := by
      rw [liftOff, ← h, Equiv.symm_apply_apply]
    simp [projectAssign, hw, hl]
  | inr j =>
    have hl : l = liftGate T' u n k j := by
      rw [liftGate, ← h, Equiv.symm_apply_apply]
    simp [gateBits, hl]

private theorem eval_cast_eq {T₁ T₂ : ThresholdTree} (h : T₁ = T₂) (x : T₁.Leaf → Bool) :
    T₁.eval x = T₂.eval (fun r ↦ x (cast (congrArg Leaf h.symm) r)) := by
  subst h; rfl

private theorem reluctantWeight_cast_eq {T₁ T₂ : ThresholdTree} (h : T₁ = T₂) (b : Bool)
    (x : T₁.Leaf → Bool) :
    T₁.reluctantWeight b x = T₂.reluctantWeight b (fun r ↦ x (cast (congrArg Leaf h.symm) r)) := by
  subst h; rfl

private theorem eval_subst_unitGate_aux (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ)
    (σ : (T'.expandAt u n k).Leaf → Bool) (w : T'.Leaf) :
    (if w = u then unitGate n k else .leaf).eval
      (fun r ↦ σ ((substLeafEquiv T' (fun w' ↦ if w' = u then unitGate n k else .leaf)).symm
        ⟨w, r⟩)) = projectAssign T' u n k σ w := by
  by_cases hw : w = u
  · subst hw
    have hif : (if w = w then unitGate n k else .leaf) = unitGate n k := by simp
    rw [eval_cast_eq hif]
    dsimp only [unitGate]
    rw [eval_gate]
    simp only [eval_leaf, projectAssign, ↓reduceDIte, gateVal]
    congr 1
  · have hif : (if w = u then unitGate n k else .leaf) = .leaf := by simp [hw]
    rw [eval_cast_eq hif, eval_leaf]
    simp only [projectAssign, hw, ↓reduceDIte]
    rfl

theorem eval_expandAt (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ)
    (σ : (T'.expandAt u n k).Leaf → Bool) :
    (T'.expandAt u n k).eval σ = T'.eval (projectAssign T' u n k σ) := by
  have hev := eval_subst T' (fun w ↦ if w = u then unitGate n k else .leaf) σ
  rw [show (T'.expandAt u n k).eval σ =
      (T'.subst fun w ↦ if w = u then unitGate n k else .leaf).eval σ from rfl, hev]
  congr 1
  funext w
  exact eval_subst_unitGate_aux T' u n k σ w

/-- Factorization of `reluctantWeight` on `T'.expandAt u n k`: the weight of `σ` equals the
weight of its projection `projectAssign σ` on `T'` multiplied by the uniform weight on the gate
layer `X_{k,n}` (if `gateVal σ = true`) or `X_{k - 1,n}` (if `gateVal σ = false`). -/
theorem reluctantWeight_expandAt {T' : ThresholdTree} (hT' : T'.Valid) (u : T'.Leaf)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (b : Bool)
    (σ : (T'.expandAt u n k).Leaf → Bool) :
    (T'.expandAt u n k).reluctantWeight b σ =
      T'.reluctantWeight b (projectAssign T' u n k σ) *
        let y := gateBits T' u n k σ
        let r := if gateVal T' u n k σ then k else k - 1
        if BitString.weight y = r then ((n.choose r : ℝ))⁻¹ else 0 := by
  have hf : ∀ w : T'.Leaf, (if w = u then unitGate n k else .leaf).Valid := fun w ↦ by
    split_ifs
    · exact valid_unitGate hk1 hkn
    · exact trivial
  have hsub := reluctantWeight_subst hT' hf b σ
  dsimp only at hsub
  rw [show (T'.expandAt u n k).reluctantWeight b σ =
      (T'.subst fun w ↦ if w = u then unitGate n k else .leaf).reluctantWeight b σ from rfl, hsub]
  simp_rw [eval_subst_unitGate_aux T' u n k σ]
  congr 1
  rw [Finset.prod_eq_single u]
  · have hif : (if u = u then unitGate n k else .leaf) = unitGate n k := by simp
    have hproj_u : projectAssign T' u n k σ u = gateVal T' u n k σ :=
      projectAssign_self T' u n k σ
    rw [hproj_u, reluctantWeight_cast_eq hif]
    dsimp only [unitGate]
    rw [reluctantWeight_gate]
    simp only [eval_leaf, reluctantWeight_leaf, ↓reduceIte, Finset.prod_const_one, mul_one]
    rfl
  · intro w _ hwu
    have hif : (if w = u then unitGate n k else .leaf) = .leaf := by simp [hwu]
    rw [reluctantWeight_cast_eq hif, reluctantWeight_leaf]
    have hval : σ ((substLeafEquiv T' (fun w' ↦ if w' = u then unitGate n k else .leaf)).symm
        ⟨w, cast (congrArg Leaf hif.symm) (() : Leaf .leaf)⟩) = projectAssign T' u n k σ w := by
      simp only [projectAssign, hwu, ↓reduceDIte]
      rfl
    rw [hval]
    simp
  · intro h
    exact (h (Finset.mem_univ u)).elim

/-- Exact weight of `mergeAssign σ' y` under `reluctantDist (T'.expandAt u n k) _ p`. -/
theorem weights_reluctantDist_expandAt_merge {T' : ThresholdTree} (hT' : T'.Valid) (u : T'.Leaf)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (p : StdSimplex ℝ Bool)
    (σ' : T'.Leaf → Bool) (y : Fin n → Bool)
    (hy : BitString.weight y = if σ' u then k else k - 1) :
    ((T'.expandAt u n k).reluctantDist (valid_expandAt hT' u hk1 hkn) p).weights
        (mergeAssign T' u n k σ' y) =
      (T'.reluctantDist hT' p).weights σ' *
        ((n.choose (if σ' u then k else k - 1) : ℝ))⁻¹ := by
  have hthr : Cslib.threshold n k y = σ' u := by
    cases hbu : σ' u with
    | true =>
      simp only [hbu, ↓reduceIte] at hy
      rw [Cslib.threshold_eq_true_iff]
      omega
    | false =>
      simp only [hbu, Bool.false_eq_true, ↓reduceIte] at hy
      rw [Bool.eq_false_iff, ne_eq, Cslib.threshold_eq_true_iff]
      omega
  have hproj := projectAssign_mergeAssign T' u n k σ' y hthr
  have hgv : gateVal T' u n k (mergeAssign T' u n k σ' y) = σ' u := by
    simp [hthr]
  simp only [weights_reluctantDist, reluctantWeight_expandAt hT' u hk1 hkn, hproj,
    gateBits_mergeAssign, hgv, hy, ↓reduceIte]
  ring

end ThresholdTree

/-! ### Shrinking decision trees and Fact 2 (`obs.randq`) -/

/-- Shrink a deterministic decision tree `Q` for `T'.expandAt u (m + 1) k` to a deterministic
decision tree for `T'`, parameterized by `x : Fin m → Bool` and insertion index `i : Fin (m + 1)`
(Section 3.2 of `arXiv:2203.17168`). -/
def shrinkDetTree (T' : ThresholdTree) (u : T'.Leaf) (m k : ℕ) {β : Type*}
    (x : Fin m → Bool) (i : Fin (m + 1)) :
    DecisionTree (T'.expandAt u (m + 1) k).Leaf β → DecisionTree T'.Leaf β
  | .leaf v => .leaf v
  | .node l t₀ t₁ =>
    match ThresholdTree.expandLeafEquiv T' u (m + 1) k l with
    | .inl ⟨w, _⟩ => .node w (shrinkDetTree T' u m k x i t₀) (shrinkDetTree T' u m k x i t₁)
    | .inr j =>
      if hj : j = i then
        .node u (shrinkDetTree T' u m k x i t₀) (shrinkDetTree T' u m k x i t₁)
      else
        cond (x (dropIdx i j hj))
          (shrinkDetTree T' u m k x i t₁) (shrinkDetTree T' u m k x i t₀)

theorem eval_shrinkDetTree (T' : ThresholdTree) (u : T'.Leaf) (m k : ℕ) {β : Type*}
    (x : Fin m → Bool) (i : Fin (m + 1)) (σ' : T'.Leaf → Bool) :
    ∀ Q : DecisionTree (T'.expandAt u (m + 1) k).Leaf β,
      (shrinkDetTree T' u m k x i Q).eval σ' =
        Q.eval (ThresholdTree.mergeAssign T' u (m + 1) k σ'
          (Fin.insertNth (α := fun _ ↦ Bool) i (σ' u) x))
  | .leaf v => rfl
  | .node l t₀ t₁ => by
    simp only [shrinkDetTree, DecisionTree.eval]
    have hval : ThresholdTree.mergeAssign T' u (m + 1) k σ'
        (Fin.insertNth (α := fun _ ↦ Bool) i (σ' u) x) l =
        match ThresholdTree.expandLeafEquiv T' u (m + 1) k l with
        | .inl ⟨w, _⟩ => σ' w
        | .inr j => Fin.insertNth (α := fun _ ↦ Bool) i (σ' u) x j := by
      dsimp only [ThresholdTree.mergeAssign]
      cases ThresholdTree.expandLeafEquiv T' u (m + 1) k l <;> rfl
    rw [hval]
    cases ThresholdTree.expandLeafEquiv T' u (m + 1) k l with
    | inl p =>
      rcases p with ⟨w, _⟩
      cases σ' w <;> simp [DecisionTree.eval, eval_shrinkDetTree]
    | inr j =>
      by_cases hj : j = i
      · subst hj
        simp only [↓reduceDIte, Fin.insertNth_apply_same, DecisionTree.eval]
        cases hbu : σ' u <;> simp [hbu, eval_shrinkDetTree]
      · simp only [hj, ↓reduceDIte]
        have hins : Fin.insertNth (α := fun _ ↦ Bool) i (σ' u) x j = x (dropIdx i j hj) := by
          conv_lhs => rw [← succAbove_dropIdx i j hj]
          exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) i (σ' u) x (dropIdx i j hj)
        rw [hins]
        cases x (dropIdx i j hj) <;> simp [eval_shrinkDetTree]

/-- Exact query characterization for `shrinkDetTree`: a leaf `w ≠ u` is queried by the shrunk tree
iff `liftOff w` is queried by `Q`, and `u` is queried by the shrunk tree iff `liftGate i` is
queried by `Q`. -/
theorem mem_queries_shrinkDetTree (T' : ThresholdTree) (u : T'.Leaf) (m k : ℕ) {β : Type*}
    (x : Fin m → Bool) (i : Fin (m + 1)) (σ' : T'.Leaf → Bool) :
    ∀ (Q : DecisionTree (T'.expandAt u (m + 1) k).Leaf β) (w : T'.Leaf),
      let σ := ThresholdTree.mergeAssign T' u (m + 1) k σ'
        (Fin.insertNth (α := fun _ ↦ Bool) i (σ' u) x)
      w ∈ (shrinkDetTree T' u m k x i Q).queries σ' ↔
        (if hw : w = u then ThresholdTree.liftGate T' u (m + 1) k i
          else ThresholdTree.liftOff T' u (m + 1) k w hw) ∈ Q.queries σ
  | .leaf _, w => by simp [shrinkDetTree]
  | .node l t₀ t₁, w => by
    dsimp only
    set σ := ThresholdTree.mergeAssign T' u (m + 1) k σ'
      (Fin.insertNth (α := fun _ ↦ Bool) i (σ' u) x)
    have hval : σ l =
        match ThresholdTree.expandLeafEquiv T' u (m + 1) k l with
        | .inl ⟨w', _⟩ => σ' w'
        | .inr j => Fin.insertNth (α := fun _ ↦ Bool) i (σ' u) x j := by
      dsimp only [σ, ThresholdTree.mergeAssign]
      cases ThresholdTree.expandLeafEquiv T' u (m + 1) k l <;> rfl
    simp only [shrinkDetTree, DecisionTree.queries_node]
    rw [hval]
    cases h : ThresholdTree.expandLeafEquiv T' u (m + 1) k l with
    | inl p =>
      rcases p with ⟨w', hw'⟩
      have hl : l = ThresholdTree.liftOff T' u (m + 1) k w' hw' := by
        rw [ThresholdTree.liftOff, ← h, Equiv.symm_apply_apply]
      have hne_eq : w = w' ↔
          (if hw : w = u then ThresholdTree.liftGate T' u (m + 1) k i
            else ThresholdTree.liftOff T' u (m + 1) k w hw) = l := by
        rw [hl]
        by_cases hw : w = u
        · subst hw
          simp only [↓reduceDIte, hw'.symm, false_iff]
          intro heq
          have := congrArg (ThresholdTree.expandLeafEquiv T' w (m + 1) k) heq
          simp at this
        · simp only [hw, ↓reduceDIte]
          constructor
          · intro heq; subst heq; rfl
          · intro heq
            have := congrArg (ThresholdTree.expandLeafEquiv T' u (m + 1) k) heq
            simpa using this
      simp only [DecisionTree.queries_node, Finset.mem_insert]
      cases σ' w' with
      | false =>
        simp only [Bool.cond_false]
        exact or_congr hne_eq (mem_queries_shrinkDetTree T' u m k x i σ' t₀ w)
      | true =>
        simp only [Bool.cond_true]
        exact or_congr hne_eq (mem_queries_shrinkDetTree T' u m k x i σ' t₁ w)
    | inr j =>
      have hl : l = ThresholdTree.liftGate T' u (m + 1) k j := by
        rw [ThresholdTree.liftGate, ← h, Equiv.symm_apply_apply]
      by_cases hj : j = i
      · subst hj
        simp only [↓reduceDIte, Fin.insertNth_apply_same, DecisionTree.queries_node,
          Finset.mem_insert]
        have heq_u : w = u ↔
            (if hw : w = u then ThresholdTree.liftGate T' u (m + 1) k j
              else ThresholdTree.liftOff T' u (m + 1) k w hw) = l := by
          rw [hl]
          by_cases hw : w = u
          · simp [hw]
          · simp only [hw, ↓reduceDIte, false_iff]
            intro heq
            have := congrArg (ThresholdTree.expandLeafEquiv T' u (m + 1) k) heq
            simp at this
        cases σ' u with
        | false =>
          simp only [Bool.cond_false]
          exact or_congr heq_u (mem_queries_shrinkDetTree T' u m k x j σ' t₀ w)
        | true =>
          simp only [Bool.cond_true]
          exact or_congr heq_u (mem_queries_shrinkDetTree T' u m k x j σ' t₁ w)
      · simp only [hj, ↓reduceDIte]
        have hins : Fin.insertNth (α := fun _ ↦ Bool) i (σ' u) x j = x (dropIdx i j hj) := by
          conv_lhs => rw [← succAbove_dropIdx i j hj]
          exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) i (σ' u) x (dropIdx i j hj)
        have hnot_eq :
            (if hw : w = u then ThresholdTree.liftGate T' u (m + 1) k i
              else ThresholdTree.liftOff T' u (m + 1) k w hw) ≠ l := by
          rw [hl]
          intro heq
          have h1 := congrArg (ThresholdTree.expandLeafEquiv T' u (m + 1) k) heq
          by_cases hw : w = u
          · simp only [hw, ↓reduceDIte, ThresholdTree.expandLeafEquiv_liftGate,
              Sum.inr.injEq] at h1
            exact hj h1.symm
          · simp [hw] at h1
        rw [hins, Finset.mem_insert]
        simp only [hnot_eq, false_or]
        cases x (dropIdx i j hj) with
        | false =>
          simp only [Bool.cond_false]
          exact mem_queries_shrinkDetTree T' u m k x i σ' t₀ w
        | true =>
          simp only [Bool.cond_true]
          exact mem_queries_shrinkDetTree T' u m k x i σ' t₁ w

private theorem finsupp_finset_sum_apply {α β γ : Type*} [AddCommMonoid β]
    (s : Finset γ) (f : γ → α →₀ β) (a : α) :
    (∑ x ∈ s, f x) a = ∑ x ∈ s, f x a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finsupp.add_apply, ih, Finset.sum_insert hx]

private theorem finsupp_sum_finset_sum_index {α β γ δ : Type*}
    [AddCommMonoid β] [AddCommMonoid δ]
    (s : Finset γ) (f : γ → α →₀ β) (g : α → β → δ)
    (h0 : ∀ a, g a 0 = 0) (hadd : ∀ a b₁ b₂, g a (b₁ + b₂) = g a b₁ + g a b₂) :
    (∑ x ∈ s, f x).sum g = ∑ x ∈ s, (f x).sum g := by
  classical
  induction s using Finset.induction with
  | empty => simp [Finsupp.sum_zero_index]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finsupp.sum_add_index' h0 hadd, ih, Finset.sum_insert hx]

/-- Raw weight `Finsupp` of the shrunk randomized decision tree `Q'`. -/
private noncomputable def shrinkRandWeights (T' : ThresholdTree) (u : T'.Leaf) (m k : ℕ)
    {β : Type*} (Q : RandomizedDecisionTree (T'.expandAt u (m + 1) k).Leaf β) :
    DecisionTree T'.Leaf β →₀ ℝ :=
  Q.weights.sum fun t w ↦
    ∑ x ∈ BitString.weightLayer m (k - 1), ∑ i : Fin (m + 1),
      Finsupp.single (shrinkDetTree T' u m k x i t)
        (w * (((m.choose (k - 1) : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹))

/-- The shrunk randomized decision tree `Q'` of Section 3.2: sample `t ~ Q`, uniformly sample
`x ∈ X_{k - 1, m}` and `i ∈ Fin (m + 1)`, and run `shrinkDetTree T' u m k x i t`. -/
noncomputable def shrinkRandTree (T' : ThresholdTree) (u : T'.Leaf) (m k : ℕ)
    (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) {β : Type*}
    (Q : RandomizedDecisionTree (T'.expandAt u (m + 1) k).Leaf β) :
    RandomizedDecisionTree T'.Leaf β where
  weights := shrinkRandWeights T' u m k Q
  nonneg t' := by
    classical
    dsimp only [shrinkRandWeights]
    rw [Finsupp.sum_apply]
    refine Finset.sum_nonneg fun t _ ↦ ?_
    dsimp only
    rw [finsupp_finset_sum_apply]
    refine Finset.sum_nonneg fun x _ ↦ ?_
    rw [finsupp_finset_sum_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [Finsupp.single_apply]
    split_ifs
    · exact mul_nonneg (Q.weights_nonneg t) (inv_nonneg.mpr (by positivity))
    · exact le_rfl
  total := by
    have hlin : ∀ (f : DecisionTree T'.Leaf β → ℝ),
        (shrinkRandWeights T' u m k Q).sum (fun t' v ↦ v * f t') =
          Q.weights.sum fun t w ↦
            w * ((((m.choose (k - 1) : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹) *
              ∑ x ∈ BitString.weightLayer m (k - 1), ∑ i : Fin (m + 1),
                f (shrinkDetTree T' u m k x i t)) := by
      intro f
      dsimp only [shrinkRandWeights]
      rw [Finsupp.sum_sum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp only
      rw [finsupp_sum_finset_sum_index _ _ _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [finsupp_sum_finset_sum_index _ _ _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_single_index (zero_mul _)]
      ring
    have h1 := hlin (fun _ ↦ 1)
    simp only [mul_one] at h1
    rw [h1]
    have hconst :
        ((((m.choose (k - 1) : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹) *
          ∑ _x ∈ BitString.weightLayer m (k - 1), ∑ _i : Fin (m + 1), (1 : ℝ)) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, BitString.card_weightLayer,
        nsmul_eq_mul, mul_one]
      have hpos : (0 : ℝ) < (m.choose (k - 1) : ℝ) * ((m + 1 : ℕ) : ℝ) :=
        mul_pos (by exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ m)) (by positivity)
      exact inv_mul_cancel₀ hpos.ne'
    simp_rw [hconst, mul_one]
    exact Q.total

theorem sum_shrinkRandTree (T' : ThresholdTree) (u : T'.Leaf) (m k : ℕ)
    (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) {β : Type*}
    (Q : RandomizedDecisionTree (T'.expandAt u (m + 1) k).Leaf β)
    (f : DecisionTree T'.Leaf β → ℝ) :
    (shrinkRandTree T' u m k hk1 hkm Q).weights.sum (fun t' v ↦ v * f t') =
      Q.weights.sum fun t w ↦
        w * ((((m.choose (k - 1) : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹) *
          ∑ x ∈ BitString.weightLayer m (k - 1), ∑ i : Fin (m + 1),
            f (shrinkDetTree T' u m k x i t)) := by
  dsimp only [shrinkRandTree, shrinkRandWeights]
  rw [Finsupp.sum_sum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp only
  rw [finsupp_sum_finset_sum_index _ _ _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [finsupp_sum_finset_sum_index _ _ _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_single_index (zero_mul _)]
  ring

theorem exists_of_mem_support_shrinkRandTree {T' : ThresholdTree} {u : T'.Leaf} {m k : ℕ}
    {hk1 : 1 ≤ k} {hkm : k ≤ m + 1} {β : Type*}
    {Q : RandomizedDecisionTree (T'.expandAt u (m + 1) k).Leaf β}
    {t' : DecisionTree T'.Leaf β}
    (ht' : t' ∈ (shrinkRandTree T' u m k hk1 hkm Q).weights.support) :
    ∃ t ∈ Q.weights.support, ∃ x ∈ BitString.weightLayer m (k - 1), ∃ i : Fin (m + 1),
      shrinkDetTree T' u m k x i t = t' := by
  classical
  rw [Finsupp.mem_support_iff] at ht'
  dsimp only [shrinkRandTree, shrinkRandWeights] at ht'
  rw [Finsupp.sum_apply] at ht'
  obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht'
  dsimp only at hne
  rw [finsupp_finset_sum_apply] at hne
  obtain ⟨x, hx, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [finsupp_finset_sum_apply] at hne'
  obtain ⟨i, _, hne''⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
  rw [Finsupp.single_apply] at hne''
  split_ifs at hne'' with heq
  · exact ⟨t, ht, x, hx, i, heq⟩
  · exact (hne'' rfl).elim

/-- **Fact 2 (`obs.randq`, `arxiv.tex:476-479`)**: if `Q` is a zero-error randomized decision tree
computing `T = T'.expandAt u (m + 1) k`, then `shrinkRandTree T' u m k hk1 hkm Q` is a zero-error
randomized decision tree computing `T'`. -/
theorem shrinkRandTree_computes {T' : ThresholdTree} {u : T'.Leaf} {m k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m + 1)
    {Q : RandomizedDecisionTree (T'.expandAt u (m + 1) k).Leaf Bool}
    (hQ : Q.Computes 0 (T'.expandAt u (m + 1) k).eval) :
    (shrinkRandTree T' u m k hk1 hkm Q).Computes 0 T'.eval := by
  rw [RandomizedDecisionTree.computes_zero_iff] at hQ ⊢
  intro t' ht' σ'
  obtain ⟨t, ht, x, hx, i, rfl⟩ := exists_of_mem_support_shrinkRandTree ht'
  rw [eval_shrinkDetTree, hQ t ht, ThresholdTree.eval_expandAt]
  rw [BitString.mem_weightLayer] at hx
  have hy : Cslib.threshold (m + 1) k (Fin.insertNth (α := fun _ ↦ Bool) i (σ' u) x) = σ' u := by
    have hw := weight_insertNth i (σ' u) x
    rw [hx] at hw
    cases hbu : σ' u with
    | true =>
      rw [hbu] at hw
      rw [Cslib.threshold_eq_true_iff, hw, Bool.toNat_true]
      omega
    | false =>
      rw [hbu] at hw
      rw [Bool.eq_false_iff, ne_eq, Cslib.threshold_eq_true_iff, hw, Bool.toNat_false]
      omega
  rw [ThresholdTree.projectAssign_mergeAssign T' u (m + 1) k σ' _ hy]

/-! ### Auxiliary cost function `ψ` and Proposition 1 (`prop:costdiff`) -/

/-- Auxiliary cost function `ψ` from Equation (3) (`equ.psistar`, `arxiv.tex:494-505`) associated
to a local cost function `c' = (c'₀, c'₁)` on `T'`. -/
@[expose] noncomputable def shrinkCostFn (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ)
    (c'₀ c'₁ : T'.Leaf → ℝ) : CostFunction (T'.expandAt u n k).Leaf :=
  fun σ l ↦
    match ThresholdTree.expandLeafEquiv T' u n k l with
    | .inl ⟨w, _⟩ => cond (σ l) (c'₁ w) (c'₀ w)
    | .inr _ =>
      let b := ThresholdTree.gateVal T' u n k σ
      if σ l = b then
        if b then c'₁ u / (k : ℝ) else c'₀ u / ((n - k + 1 : ℕ) : ℝ)
      else 0

@[simp]
theorem shrinkCostFn_liftOff (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ)
    (c'₀ c'₁ : T'.Leaf → ℝ) (σ : (T'.expandAt u n k).Leaf → Bool)
    (w : T'.Leaf) (hw : w ≠ u) :
    shrinkCostFn T' u n k c'₀ c'₁ σ (ThresholdTree.liftOff T' u n k w hw) =
      cond (σ (ThresholdTree.liftOff T' u n k w hw)) (c'₁ w) (c'₀ w) := by
  simp [shrinkCostFn]

theorem shrinkCostFn_liftGate (T' : ThresholdTree) (u : T'.Leaf) (n k : ℕ)
    (c'₀ c'₁ : T'.Leaf → ℝ) (σ : (T'.expandAt u n k).Leaf → Bool) (j : Fin n) :
    shrinkCostFn T' u n k c'₀ c'₁ σ (ThresholdTree.liftGate T' u n k j) =
      let b := ThresholdTree.gateVal T' u n k σ
      if σ (ThresholdTree.liftGate T' u n k j) = b then
        if b then c'₁ u / (k : ℝ) else c'₀ u / ((n - k + 1 : ℕ) : ℝ)
      else 0 := by
  simp [shrinkCostFn]

private theorem sum_detGenCost_shrink_det (T' : ThresholdTree) (u : T'.Leaf) (m k : ℕ)
    (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) (c'₀ c'₁ : T'.Leaf → ℝ)
    (t : DecisionTree (T'.expandAt u (m + 1) k).Leaf Bool) (σ' : T'.Leaf → Bool) :
    (((m.choose (k - 1) : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹) *
        ∑ x ∈ BitString.weightLayer m (k - 1), ∑ i : Fin (m + 1),
          detGenCost (shrinkDetTree T' u m k x i t) (localCost c'₀ c'₁) σ' =
      (((m + 1).choose (if σ' u then k else k - 1) : ℝ))⁻¹ *
        ∑ y ∈ BitString.weightLayer (m + 1) (if σ' u then k else k - 1),
          detGenCost t (shrinkCostFn T' u (m + 1) k c'₀ c'₁)
            (ThresholdTree.mergeAssign T' u (m + 1) k σ' y) := by
  classical
  let bu : Bool := σ' u
  let r : ℕ := if bu then k else k - 1
  let d : ℕ := if bu then k else m + 1 - k + 1
  have hr_le : r ≤ m + 1 := by
    cases hbu : bu <;> simp only [r, hbu, ↓reduceIte, Bool.false_eq_true] <;> omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    cases hbu : bu <;> simp only [d, hbu, ↓reduceIte, Bool.false_eq_true] <;>
      exact_mod_cast (by omega : 0 < _)
  have hcr_pos : (0 : ℝ) < ((m + 1).choose r : ℝ) := by
    exact_mod_cast Nat.choose_pos hr_le
  have hcm_pos : (0 : ℝ) < (m.choose (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ m)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  -- Key binomial identity: `d * (m + 1).choose r = (m + 1) * m.choose (k - 1)`
  have hbinom : d * (m + 1).choose r = (m + 1) * m.choose (k - 1) := by
    cases hbu : bu with
    | true =>
      dsimp only [d, r]; rw [hbu]; simp only [↓reduceIte]
      have h2 := Nat.add_one_mul_choose_eq m (k - 1)
      have hksub : k - 1 + 1 = k := by omega
      rw [hksub] at h2
      rw [Nat.mul_comm]
      exact h2.symm
    | false =>
      dsimp only [d, r]; rw [hbu]; simp only [Bool.false_eq_true, ↓reduceIte]
      have h2 := Nat.add_one_mul_choose_eq m (m - (k - 1))
      have hsym1 : m.choose (m - (k - 1)) = m.choose (k - 1) := Nat.choose_symm (by omega)
      have hsym2 : (m + 1).choose (m + 1 - (k - 1)) = (m + 1).choose (k - 1) :=
        Nat.choose_symm (by omega)
      have hsub1 : m - (k - 1) + 1 = m + 1 - (k - 1) := by omega
      have hsub2 : m + 1 - (k - 1) = m + 1 - k + 1 := by omega
      rw [hsub1, hsym1, hsym2, hsub2] at h2
      rw [Nat.mul_comm]
      exact h2.symm
  have hbinomR : (d : ℝ) * ((m + 1).choose r : ℝ) =
      ((m + 1 : ℕ) : ℝ) * (m.choose (k - 1) : ℝ) := by exact_mod_cast hbinom
  -- Reindex `(x ∈ weightLayer m (k - 1), i : Fin (m + 1))` to
  -- `(y ∈ weightLayer (m + 1) r, i : Fin (m + 1) with y i = bu)`
  have hbij :
      ∑ x ∈ BitString.weightLayer m (k - 1), ∑ i : Fin (m + 1),
        detGenCost (shrinkDetTree T' u m k x i t) (localCost c'₀ c'₁) σ' =
      ∑ y ∈ BitString.weightLayer (m + 1) r,
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ y i = bu),
          detGenCost (shrinkDetTree T' u m k (i.removeNth y) i t) (localCost c'₀ c'₁) σ' := by
    rw [Finset.sum_comm]
    have hstep (i : Fin (m + 1)) :
        ∑ x ∈ BitString.weightLayer m (k - 1),
          detGenCost (shrinkDetTree T' u m k x i t) (localCost c'₀ c'₁) σ' =
        ∑ y ∈ (BitString.weightLayer (m + 1) r).filter (fun y ↦ y i = bu),
          detGenCost (shrinkDetTree T' u m k (i.removeNth y) i t) (localCost c'₀ c'₁) σ' := by
      refine Finset.sum_bij (fun x _ ↦ Fin.insertNth (α := fun _ ↦ Bool) i bu x) ?_ ?_ ?_ ?_
      · intro x hx
        rw [BitString.mem_weightLayer] at hx
        rw [Finset.mem_filter, BitString.mem_weightLayer]
        refine ⟨?_, Fin.insertNth_apply_same (α := fun _ ↦ Bool) i bu x⟩
        rw [weight_insertNth, hx]
        cases hbu : bu <;> simp [r, hbu]
        omega
      · intro x₁ _ x₂ _ heq
        have := congrArg i.removeNth heq
        simpa [Fin.removeNth_insertNth] using this
      · intro y hy
        rw [Finset.mem_filter, BitString.mem_weightLayer] at hy
        have hins : Fin.insertNth (α := fun _ ↦ Bool) i bu (i.removeNth y) = y := by
          ext j
          by_cases hj : j = i
          · subst hj; simp [hy.2]
          · rw [← succAbove_dropIdx i j hj, Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
        refine ⟨i.removeNth y, ?_, hins⟩
        rw [BitString.mem_weightLayer]
        have hw := weight_insertNth i bu (i.removeNth y)
        rw [hins, hy.1] at hw
        cases hbu : bu <;> simp only [r, hbu, ↓reduceIte, Bool.false_eq_true, Bool.toNat_true,
          Bool.toNat_false] at hw <;> omega
      · intro x _
        rw [Fin.removeNth_insertNth (α := fun _ ↦ Bool)]
    simp_rw [hstep, Finset.sum_filter]
    rw [Finset.sum_comm]
  -- Evaluate the inner sum over `{i | y i = bu}` for a fixed `y ∈ weightLayer (m + 1) r`
  have hinner (y : Fin (m + 1) → Bool) (hy : y ∈ BitString.weightLayer (m + 1) r) :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ y i = bu),
        detGenCost (shrinkDetTree T' u m k (i.removeNth y) i t) (localCost c'₀ c'₁) σ' =
      (d : ℝ) * detGenCost t (shrinkCostFn T' u (m + 1) k c'₀ c'₁)
        (ThresholdTree.mergeAssign T' u (m + 1) k σ' y) := by
    rw [BitString.mem_weightLayer] at hy
    set σ := ThresholdTree.mergeAssign T' u (m + 1) k σ' y
    have hthr : ThresholdTree.gateVal T' u (m + 1) k σ = bu := by
      dsimp only [ThresholdTree.gateVal, σ]
      rw [ThresholdTree.gateBits_mergeAssign]
      cases hbu : bu with
      | true =>
        simp only [r, hbu, ↓reduceIte] at hy
        rw [Cslib.threshold_eq_true_iff]; omega
      | false =>
        simp only [r, hbu, Bool.false_eq_true, ↓reduceIte] at hy
        rw [Bool.eq_false_iff, ne_eq, Cslib.threshold_eq_true_iff]; omega
    have hcard_I : (Finset.univ.filter fun i : Fin (m + 1) ↦ y i = bu).card = d := by
      cases hbu : bu with
      | true =>
        simp only [r, d, hbu, ↓reduceIte] at hy ⊢
        exact hy
      | false =>
        simp only [r, d, hbu, Bool.false_eq_true, ↓reduceIte] at hy ⊢
        rw [BitString.card_filter_eq_false_eq_card_sub_weight, Fintype.card_fin, hy]
        omega
    -- Rewrite `detGenCost (shrinkDetTree ...)` using `mem_queries_shrinkDetTree`
    have hdet (i : Fin (m + 1)) (hi : y i = bu) :
        detGenCost (shrinkDetTree T' u m k (i.removeNth y) i t) (localCost c'₀ c'₁) σ' =
          (∑ w ∈ Finset.univ.erase u,
              if w ∈ (shrinkDetTree T' u m k (i.removeNth y) i t).queries σ' then
                localCost c'₀ c'₁ σ' w else 0) +
            (if u ∈ (shrinkDetTree T' u m k (i.removeNth y) i t).queries σ' then
              localCost c'₀ c'₁ σ' u else 0) := by
      rw [detGenCost_eq_sum]
      have hfull :
          ∑ w ∈ (shrinkDetTree T' u m k (i.removeNth y) i t).queries σ', localCost c'₀ c'₁ σ' w =
            ∑ w : T'.Leaf,
              if w ∈ (shrinkDetTree T' u m k (i.removeNth y) i t).queries σ' then
                localCost c'₀ c'₁ σ' w else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hfull, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), add_comm]
    have hdet2 (i : Fin (m + 1)) (hi : y i = bu) :
        detGenCost (shrinkDetTree T' u m k (i.removeNth y) i t) (localCost c'₀ c'₁) σ' =
          (∑ w : { w : T'.Leaf // w ≠ u },
              if ThresholdTree.liftOff T' u (m + 1) k w.1 w.2 ∈ t.queries σ then
                cond (σ' w.1) (c'₁ w.1) (c'₀ w.1) else 0) +
            (if ThresholdTree.liftGate T' u (m + 1) k i ∈ t.queries σ then
              cond bu (c'₁ u) (c'₀ u) else 0) := by
      rw [hdet i hi]
      have hins : Fin.insertNth (α := fun _ ↦ Bool) i (σ' u) (i.removeNth y) = y := by
        ext j
        by_cases hj : j = i
        · subst hj; simpa [bu] using hi.symm
        · rw [← succAbove_dropIdx i j hj, Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
      have hmem := mem_queries_shrinkDetTree T' u m k (i.removeNth y) i σ' t
      simp only [hins] at hmem
      congr 1
      · refine Finset.sum_bij (fun w hw ↦ ⟨w, (Finset.mem_erase.mp hw).1⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ heq ↦ congrArg Subtype.val heq)
          (fun p _ ↦ ⟨p.1, Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩, rfl⟩)
          fun w hw ↦ ?_
        have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
        have hiff := hmem w
        simp only [hwu, ↓reduceDIte] at hiff
        simp only [hiff, localCost_apply, σ]
      · have hiff := hmem u
        simp only [↓reduceDIte] at hiff
        simp only [hiff, localCost_apply, σ, bu]
    -- Sum `hdet2` over `i` with `y i = bu`
    rw [Finset.sum_congr rfl fun i hi ↦ hdet2 i (Finset.mem_filter.mp hi).2,
      Finset.sum_add_distrib, Finset.sum_const, hcard_I, nsmul_eq_mul]
    -- Rewrite RHS `d * detGenCost t ψ σ` by splitting `t.queries σ` via `expandLeafEquiv`
    have hrhs :
        detGenCost t (shrinkCostFn T' u (m + 1) k c'₀ c'₁) σ =
          (∑ w : { w : T'.Leaf // w ≠ u },
              if ThresholdTree.liftOff T' u (m + 1) k w.1 w.2 ∈ t.queries σ then
                cond (σ' w.1) (c'₁ w.1) (c'₀ w.1) else 0) +
            ∑ j : Fin (m + 1),
              if ThresholdTree.liftGate T' u (m + 1) k j ∈ t.queries σ then
                (if y j = bu then cond bu (c'₁ u) (c'₀ u) / (d : ℝ) else 0) else 0 := by
      rw [detGenCost_eq_sum]
      have hfull :
          ∑ l ∈ t.queries σ, shrinkCostFn T' u (m + 1) k c'₀ c'₁ σ l =
            ∑ l : (T'.expandAt u (m + 1) k).Leaf,
              if l ∈ t.queries σ then shrinkCostFn T' u (m + 1) k c'₀ c'₁ σ l else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hfull, ← Equiv.sum_comp (ThresholdTree.expandLeafEquiv T' u (m + 1) k).symm,
        Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun w _ ↦ ?_
        change (if ThresholdTree.liftOff T' u (m + 1) k w.1 w.2 ∈ t.queries σ then
            shrinkCostFn T' u (m + 1) k c'₀ c'₁ σ (ThresholdTree.liftOff T' u (m + 1) k w.1 w.2)
          else 0) = _
        simp only [shrinkCostFn, ThresholdTree.expandLeafEquiv_liftOff, σ,
          ThresholdTree.mergeAssign_liftOff]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (if ThresholdTree.liftGate T' u (m + 1) k j ∈ t.queries σ then
            shrinkCostFn T' u (m + 1) k c'₀ c'₁ σ (ThresholdTree.liftGate T' u (m + 1) k j)
          else 0) = _
        by_cases hmem : ThresholdTree.liftGate T' u (m + 1) k j ∈ t.queries σ
        · simp only [hmem, ↓reduceIte, shrinkCostFn, ThresholdTree.expandLeafEquiv_liftGate,
            hthr, σ, ThresholdTree.mergeAssign_liftGate]
          by_cases hyj : y j = bu
          · cases hbu : bu <;> simp [d, hbu, hyj]
          · simp [hyj]
        · simp [hmem]
    rw [hrhs, mul_add]
    congr 1
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hyj : y j = bu
    · simp only [hyj, ↓reduceIte]
      by_cases hmem : ThresholdTree.liftGate T' u (m + 1) k j ∈ t.queries σ
      · simp only [hmem, ↓reduceIte]
        field_simp [hd_pos.ne']
      · simp [hmem]
    · simp [hyj]
  -- Combine `hbij` and `hinner`
  rw [hbij, Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← mul_assoc]
  congr 1
  change (((m.choose (k - 1) : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹) * (d : ℝ) =
    (((m + 1).choose r : ℝ))⁻¹
  field_simp [hcm_pos.ne', hm1_pos.ne', hcr_pos.ne']
  linarith [hbinomR]

/-- Fubini swap on finite input types with inner `Fintype` sum over all Boolean assignments. -/
theorem expGenCost_eq_sum_trees_fin {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (Q : RandomizedDecisionTree ι β) (φ : CostFunction ι) (μ : StdSimplex ℝ (ι → Bool)) :
    expGenCost Q φ μ =
      Q.weights.sum fun t wt ↦ wt * ∑ σ : ι → Bool, μ.weights σ * detGenCost t φ σ := by
  rw [expGenCost_eq_sum_trees]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp only
  congr 1
  exact Finsupp.sum_fintype μ.weights (fun σ wσ ↦ wσ * detGenCost t φ σ) fun _ ↦ zero_mul _

/-- **Proposition 1 (`prop:costdiff`, `arxiv.tex:507-518`)**: under the recursive top-down
(Saks–Wigderson) reluctant distribution `reluctantDist` with arbitrary root law `p`,
`cost_{μ'}(Q'; c') = cost_μ(Q; ψ)`. -/
theorem expGenCost_shrinkRandTree {T' : ThresholdTree} (hT' : T'.Valid) (u : T'.Leaf)
    {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) (p : StdSimplex ℝ Bool)
    (c'₀ c'₁ : T'.Leaf → ℝ)
    (Q : RandomizedDecisionTree (T'.expandAt u (m + 1) k).Leaf Bool) :
    expGenCost (shrinkRandTree T' u m k hk1 hkm Q) (localCost c'₀ c'₁) (T'.reluctantDist hT' p) =
      expGenCost Q (shrinkCostFn T' u (m + 1) k c'₀ c'₁)
        ((T'.expandAt u (m + 1) k).reluctantDist
          (ThresholdTree.valid_expandAt hT' u hk1 hkm) p) := by
  classical
  rw [expGenCost_eq_sum_trees_fin, expGenCost_eq_sum_trees_fin]
  -- Swap `shrinkRandTree` outer sum to `Q.weights.sum`
  have hlhs :
      (shrinkRandTree T' u m k hk1 hkm Q).weights.sum (fun t' w ↦
        w * ∑ σ' : T'.Leaf → Bool, (T'.reluctantDist hT' p).weights σ' *
          detGenCost t' (localCost c'₀ c'₁) σ') =
      Q.weights.sum fun t w ↦
        w * ∑ σ' : T'.Leaf → Bool, (T'.reluctantDist hT' p).weights σ' *
          ((((m.choose (k - 1) : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹) *
            ∑ x ∈ BitString.weightLayer m (k - 1), ∑ i : Fin (m + 1),
              detGenCost (shrinkDetTree T' u m k x i t) (localCost c'₀ c'₁) σ') := by
    rw [sum_shrinkRandTree]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp only
    congr 1
    calc _ = (((m.choose (k - 1) : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹) *
          ∑ x ∈ BitString.weightLayer m (k - 1), ∑ σ' : T'.Leaf → Bool,
            ∑ i : Fin (m + 1), (T'.reluctantDist hT' p).weights σ' *
              detGenCost (shrinkDetTree T' u m k x i t) (localCost c'₀ c'₁) σ' := by
            congr 1
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_comm]
      _ = (((m.choose (k - 1) : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹) *
          ∑ σ' : T'.Leaf → Bool, ∑ x ∈ BitString.weightLayer m (k - 1),
            ∑ i : Fin (m + 1), (T'.reluctantDist hT' p).weights σ' *
              detGenCost (shrinkDetTree T' u m k x i t) (localCost c'₀ c'₁) σ' := by
            rw [Finset.sum_comm]
      _ = ∑ σ' : T'.Leaf → Bool, (T'.reluctantDist hT' p).weights σ' *
          ((((m.choose (k - 1) : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹) *
            ∑ x ∈ BitString.weightLayer m (k - 1), ∑ i : Fin (m + 1),
              detGenCost (shrinkDetTree T' u m k x i t) (localCost c'₀ c'₁) σ') := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ' _ ↦ ?_
            simp_rw [← Finset.mul_sum]
            ring
  rw [hlhs]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp only
  congr 1
  simp_rw [sum_detGenCost_shrink_det T' u m k hk1 hkm c'₀ c'₁ t]
  -- Match fiberwise sum over `(σ', y ∈ weightLayer (m+1) r)` with full sum over `σ`
  have hT := ThresholdTree.valid_expandAt hT' u hk1 hkm
  let f : ((T'.expandAt u (m + 1) k).Leaf → Bool) → ℝ := fun σ ↦
    ((T'.expandAt u (m + 1) k).reluctantDist hT p).weights σ *
      detGenCost t (shrinkCostFn T' u (m + 1) k c'₀ c'₁) σ
  change ∑ σ' : T'.Leaf → Bool, (T'.reluctantDist hT' p).weights σ' *
      ((((m + 1).choose (if σ' u then k else k - 1) : ℝ))⁻¹ *
        ∑ y ∈ BitString.weightLayer (m + 1) (if σ' u then k else k - 1),
          detGenCost t (shrinkCostFn T' u (m + 1) k c'₀ c'₁)
            (ThresholdTree.mergeAssign T' u (m + 1) k σ' y)) =
    ∑ σ : (T'.expandAt u (m + 1) k).Leaf → Bool, f σ
  -- Partition `σ` by `projectAssign σ`
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := ThresholdTree.projectAssign T' u (m + 1) k) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun σ' _ ↦ ?_
  -- On fiber `projectAssign σ = σ'`, `f σ` vanishes unless `gateBits σ ∈ weightLayer (m+1) r`
  have hfib_sub :
      ∑ σ ∈ Finset.univ.filter (fun σ ↦ ThresholdTree.projectAssign T' u (m + 1) k σ = σ'), f σ =
      ∑ y ∈ BitString.weightLayer (m + 1) (if σ' u then k else k - 1),
        f (ThresholdTree.mergeAssign T' u (m + 1) k σ' y) := by
    symm
    refine Finset.sum_bij_ne_zero (fun y _ _ ↦ ThresholdTree.mergeAssign T' u (m + 1) k σ' y)
      ?_ ?_ ?_ ?_
    · intro y hy _
      rw [BitString.mem_weightLayer] at hy
      have hthr : Cslib.threshold (m + 1) k y = σ' u := by
        cases hbu : σ' u with
        | true =>
          simp only [hbu, ↓reduceIte] at hy
          rw [Cslib.threshold_eq_true_iff]; omega
        | false =>
          simp only [hbu, Bool.false_eq_true, ↓reduceIte] at hy
          rw [Bool.eq_false_iff, ne_eq, Cslib.threshold_eq_true_iff]; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ThresholdTree.projectAssign_mergeAssign T' u (m + 1) k σ' y hthr⟩
    · intro y₁ _ _ y₂ _ _ heq
      have := congrArg (ThresholdTree.gateBits T' u (m + 1) k) heq
      simpa [ThresholdTree.gateBits_mergeAssign] using this
    · intro σ hσ hne
      have hproj : ThresholdTree.projectAssign T' u (m + 1) k σ = σ' :=
        (Finset.mem_filter.mp hσ).2
      have hgv : ThresholdTree.gateVal T' u (m + 1) k σ = σ' u := by
        have := congrFun hproj u
        simpa [ThresholdTree.projectAssign] using this
      have hwt_ne : ((T'.expandAt u (m + 1) k).reluctantDist hT p).weights σ ≠ 0 := by
        intro h0
        apply hne
        dsimp only [f]
        rw [h0, zero_mul]
      have hlayer : ThresholdTree.gateBits T' u (m + 1) k σ ∈
          BitString.weightLayer (m + 1) (if σ' u then k else k - 1) := by
        rw [BitString.mem_weightLayer]
        by_contra hnw
        apply hwt_ne
        simp only [ThresholdTree.weights_reluctantDist,
          ThresholdTree.reluctantWeight_expandAt hT' u hk1 hkm, hgv, hnw, ↓reduceIte, mul_zero,
          add_zero]
      refine ⟨ThresholdTree.gateBits T' u (m + 1) k σ, hlayer, ?_, ?_⟩
      · rw [← hproj, ThresholdTree.mergeAssign_projectAssign_gateBits]; exact hne
      · rw [← hproj, ThresholdTree.mergeAssign_projectAssign_gateBits]
    · intro _ _ _; rfl
  rw [hfib_sub, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [BitString.mem_weightLayer] at hy
  dsimp only [f]
  rw [ThresholdTree.weights_reluctantDist_expandAt_merge hT' u hk1 hkm p σ' y hy]
  ring

end Papers.arxiv_2203_17168
