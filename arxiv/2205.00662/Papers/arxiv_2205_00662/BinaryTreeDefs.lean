module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonatan Carlos Carranza Alarcón, Sébastien
   Destercke, "Skeptical binary inferences in multi-label problems with sets of probabilities",
   arXiv:2205.00662 (v1), https://arxiv.org/abs/2205.00662. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00662.Defs

import Mathlib.Data.Fin.VecNotation

/-!
# Imprecise Probabilistic Binary Trees and Iterated Expectations

This module formalizes depth-indexed imprecise probabilistic binary trees over Boolean label
spaces $\mathcal{Y} = \{0, 1\}^m$, their induced convex credal sets, the decomposition of finite
expectations into iterated conditional expectations along the label chain (Section 4.1,
`\label{eq:glob_lower_ex}`), and the backward dynamic-programming recursion for lower expectations
(`\label{eq:recinfexp}`) of `arXiv:2205.00662v1` under standard Lean axioms.

## Main declarations

- `ImpreciseBinaryTree`, `ImpreciseBinaryTree.Valid`, `ImpreciseBinaryTree.toCredal`,
  `ImpreciseBinaryTree.isProbDist_of_mem_toCredal`, `ImpreciseBinaryTree.convex_toCredal`,
  `ImpreciseBinaryTree.preciseBranch`, `ImpreciseBinaryTree.IsPrecise`,
  `ImpreciseBinaryTree.pathProb`, `ImpreciseBinaryTree.toCredal_eq_singleton_pathProb`:
  depth-indexed imprecise binary probability trees, credal-set convexity, and singleton
  path-product distributions for precise trees.
- `ImpreciseBinaryTree.treeLowerExp`, `ImpreciseBinaryTree.sInf_affine_Icc`,
  `ImpreciseBinaryTree.treeLowerExp_branch_eq_sInf`,
  `ImpreciseBinaryTree.exists_mem_toCredal_expectation_eq_treeLowerExp`,
  `ImpreciseBinaryTree.treeLowerExp_le_expectation_of_mem_toCredal`,
  `ImpreciseBinaryTree.lowerExp_toCredal_eq_treeLowerExp`: backward-recursive lower expectation and
  exactness of iterated lower expectations over tree credal sets.
- `condTail`, `isProbDist_condTail`, `iteratedCondExp`, `expectedLoss_eq_iteratedCondExp`:
  conditional tail distributions given the first Boolean coordinate and the law of iterated
  conditional expectations along `Fin m → Bool`.

## Source correspondence

- `ML_BR_optimal.tex`, `\label{sec:inferencemultilabel}`, `\label{eq:glob_lower_ex}`,
  `\label{eq:recinfexp}` (lines 537–561): `ImpreciseBinaryTree`, `ImpreciseBinaryTree.Valid`,
  `ImpreciseBinaryTree.toCredal`, `ImpreciseBinaryTree.convex_toCredal`,
  `ImpreciseBinaryTree.preciseBranch`, `ImpreciseBinaryTree.toCredal_eq_singleton_pathProb`,
  `ImpreciseBinaryTree.treeLowerExp`, `ImpreciseBinaryTree.sInf_affine_Icc`,
  `ImpreciseBinaryTree.treeLowerExp_branch_eq_sInf`,
  `ImpreciseBinaryTree.exists_mem_toCredal_expectation_eq_treeLowerExp`,
  `ImpreciseBinaryTree.lowerExp_toCredal_eq_treeLowerExp`, `condTail`, `isProbDist_condTail`,
  `iteratedCondExp`, `expectedLoss_eq_iteratedCondExp`.
-/

@[expose] public section

namespace Papers.arxiv_2205_00662

open ProbabilityTheory Set
open scoped BigOperators

/-! ### Imprecise probabilistic binary trees and induced credal sets -/

/-- Depth-indexed imprecise probabilistic binary tree over Boolean label vectors `Fin m → Bool`.
At a branching node for coordinate `0 : Fin (m + 1)`, the probability of `true` lies in
`[pLow, pHigh]`, `left` is the conditional subtree given `false`, and `right` is the conditional
subtree given `true`. -/
inductive ImpreciseBinaryTree : ℕ → Type
  /-- Terminal leaf node over the empty label tuple `Fin 0 → Bool`. -/
  | leaf : ImpreciseBinaryTree 0
  /-- Branching node with probability interval `[pLow, pHigh]` for `y 0 = true`, conditional
  subtree `left` given `y 0 = false`, and conditional subtree `right` given `y 0 = true`. -/
  | branch {m : ℕ} (pLow pHigh : ℝ) (left right : ImpreciseBinaryTree m) :
      ImpreciseBinaryTree (m + 1)

namespace ImpreciseBinaryTree

private lemma eq_elim0 (y : Fin 0 → Bool) : y = Fin.elim0 :=
  funext fun i ↦ Fin.elim0 i

/-- Sum over the empty Boolean tuple space `Fin 0 → Bool` evaluates at `Fin.elim0`. -/
lemma sum_fin0_bool (f : (Fin 0 → Bool) → ℝ) :
    (∑ y : Fin 0 → Bool, f y) = f Fin.elim0 := by
  have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
    ext y
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact eq_elim0 y
  rw [huniv, Finset.sum_singleton]

/-- Sum over `Fin (m + 1) → Bool` splits into `Fin.cons true` and `Fin.cons false` slices. -/
lemma sum_finSucc_bool {m : ℕ} (f : (Fin (m + 1) → Bool) → ℝ) :
    (∑ y : Fin (m + 1) → Bool, f y) =
      (∑ z : Fin m → Bool, f (Fin.cons true z)) +
        (∑ z : Fin m → Bool, f (Fin.cons false z)) := by
  let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
    { toFun := fun y ↦ (y 0, Fin.tail y)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun y ↦ Fin.cons_self_tail y
      right_inv := fun ⟨_, _⟩ ↦ by simp }
  have heq : (∑ y : Fin (m + 1) → Bool, f y) =
      ∑ p : Bool × (Fin m → Bool), f (Fin.cons p.1 p.2) :=
    Fintype.sum_equiv e f (fun p ↦ f (Fin.cons p.1 p.2)) fun y ↦ by simp [e, Fin.cons_self_tail]
  rw [heq, Fintype.sum_prod_type, Fintype.sum_bool]

/-- Well-formedness of an imprecise binary probability tree: every branching node satisfies
`0 ≤ pLow ≤ pHigh ≤ 1`, and both conditional subtrees are recursively valid. -/
def Valid {m : ℕ} : ImpreciseBinaryTree m → Prop
  | .leaf => True
  | .branch pLow pHigh left right =>
      0 ≤ pLow ∧ pLow ≤ pHigh ∧ pHigh ≤ 1 ∧ left.Valid ∧ right.Valid

@[simp]
lemma valid_leaf : (leaf : ImpreciseBinaryTree 0).Valid := trivial

@[simp]
lemma valid_branch {m : ℕ} {pLow pHigh : ℝ} {left right : ImpreciseBinaryTree m} :
    (branch pLow pHigh left right).Valid ↔
      0 ≤ pLow ∧ pLow ≤ pHigh ∧ pHigh ≤ 1 ∧ left.Valid ∧ right.Valid := Iff.rfl

/-- Credal set $\mathcal{P} \subseteq \Delta(\{0, 1\}^m)$ of joint distributions induced by an
imprecise binary probability tree: at a leaf, the singleton unit mass on `Fin 0 → Bool`; at a
branching node, all joint distributions formed by selecting $p \in [p_{\mathrm{low}},
p_{\mathrm{high}}]$ and conditional distributions $P_0 \in \mathrm{left}.\mathrm{toCredal}$ and
$P_1 \in \mathrm{right}.\mathrm{toCredal}$. -/
def toCredal {m : ℕ} : ImpreciseBinaryTree m → Set ((Fin m → Bool) → ℝ)
  | .leaf => {fun _ ↦ 1}
  | .branch pLow pHigh left right =>
      {P | ∃ p ∈ Icc pLow pHigh, ∃ P₀ ∈ left.toCredal, ∃ P₁ ∈ right.toCredal,
        ∀ y : Fin (_ + 1) → Bool,
          P y = if y 0 then p * P₁ (Fin.tail y) else (1 - p) * P₀ (Fin.tail y)}

@[simp]
lemma toCredal_leaf : (leaf : ImpreciseBinaryTree 0).toCredal = {fun _ ↦ 1} := rfl

lemma toCredal_branch {m : ℕ} (pLow pHigh : ℝ) (left right : ImpreciseBinaryTree m) :
    (branch pLow pHigh left right).toCredal =
      {P | ∃ p ∈ Icc pLow pHigh, ∃ P₀ ∈ left.toCredal, ∃ P₁ ∈ right.toCredal,
        ∀ y : Fin (m + 1) → Bool,
          P y = if y 0 then p * P₁ (Fin.tail y) else (1 - p) * P₀ (Fin.tail y)} := rfl

@[simp]
lemma mem_toCredal_branch_iff {m : ℕ} {pLow pHigh : ℝ} {left right : ImpreciseBinaryTree m}
    {P : (Fin (m + 1) → Bool) → ℝ} :
    P ∈ (branch pLow pHigh left right).toCredal ↔
      ∃ p ∈ Icc pLow pHigh, ∃ P₀ ∈ left.toCredal, ∃ P₁ ∈ right.toCredal,
        ∀ y : Fin (m + 1) → Bool,
          P y = if y 0 then p * P₁ (Fin.tail y) else (1 - p) * P₀ (Fin.tail y) := Iff.rfl

private lemma sum_branch_mul {m : ℕ} {p : ℝ} {P₀ P₁ : (Fin m → Bool) → ℝ}
    {P : (Fin (m + 1) → Bool) → ℝ}
    (hPy : ∀ y : Fin (m + 1) → Bool,
      P y = if y 0 then p * P₁ (Fin.tail y) else (1 - p) * P₀ (Fin.tail y))
    (g : (Fin (m + 1) → Bool) → ℝ) :
    (∑ y : Fin (m + 1) → Bool, P y * g y) =
      p * (∑ z : Fin m → Bool, P₁ z * g (Fin.cons true z)) +
        (1 - p) * (∑ z : Fin m → Bool, P₀ z * g (Fin.cons false z)) := by
  rw [sum_finSucc_bool, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hPy (Fin.cons true z)]; simp [mul_assoc]
  · refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hPy (Fin.cons false z)]; simp [mul_assoc]

/-- Every valid imprecise binary probability tree induces a nonempty credal set. -/
theorem toCredal_nonempty {m : ℕ} {T : ImpreciseBinaryTree m} (hT : T.Valid) :
    T.toCredal.Nonempty := by
  induction T with
  | leaf => exact ⟨fun _ ↦ 1, by simp⟩
  | branch pLow pHigh left right ih₀ ih₁ =>
    rcases hT with ⟨_, hLH, _, hT₀, hT₁⟩
    obtain ⟨P₀, hP₀⟩ := ih₀ hT₀
    obtain ⟨P₁, hP₁⟩ := ih₁ hT₁
    refine ⟨fun y ↦ if y 0 then pLow * P₁ (Fin.tail y) else (1 - pLow) * P₀ (Fin.tail y), ?_⟩
    exact ⟨pLow, left_mem_Icc.mpr hLH, P₀, hP₀, P₁, hP₁, fun _ ↦ rfl⟩

/-- Every distribution in the credal set of a valid imprecise binary probability tree is a valid
probability mass function on `Fin m → Bool`. -/
theorem isProbDist_of_mem_toCredal {m : ℕ} {T : ImpreciseBinaryTree m} (hT : T.Valid)
    {P : (Fin m → Bool) → ℝ} (hP : P ∈ T.toCredal) : IsProbDist P := by
  induction T with
  | leaf =>
    rw [toCredal_leaf, mem_singleton_iff] at hP; subst hP
    exact ⟨fun _ ↦ zero_le_one, by rw [sum_fin0_bool]⟩
  | branch pLow pHigh left right ih₀ ih₁ =>
    rcases hT with ⟨hp0, _, hp1, hT₀, hT₁⟩
    rcases hP with ⟨p, hp, P₀, hP₀, P₁, hP₁, hPy⟩
    have hd₀ := ih₀ hT₀ hP₀
    have hd₁ := ih₁ hT₁ hP₁
    refine ⟨fun y ↦ ?_, ?_⟩
    · rw [hPy y]
      cases y 0 <;> [exact mul_nonneg (by linarith [hp.2, hp1]) (hd₀.nonneg _);
        exact mul_nonneg (hp0.trans hp.1) (hd₁.nonneg _)]
    · have h1 := sum_branch_mul hPy (fun _ ↦ 1)
      simp only [mul_one, hd₁.sum_eq_one, hd₀.sum_eq_one] at h1; linarith

private lemma exists_convex_combo_scale {α : Type*} {S : Set (α → ℝ)} (hne : S.Nonempty)
    (hconv : Convex ℝ S) {P Q : α → ℝ} (hP : P ∈ S) (hQ : Q ∈ S) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ R ∈ S, ∀ z : α, (u + v) * R z = u * P z + v * Q z := by
  by_cases huv : 0 < u + v
  · let w₁ : ℝ := u / (u + v)
    let w₂ : ℝ := v / (u + v)
    have hw : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; rw [← add_div, div_self huv.ne']
    refine ⟨w₁ • P + w₂ • Q, hconv hP hQ (div_nonneg hu huv.le) (div_nonneg hv huv.le) hw,
      fun z ↦ ?_⟩
    change (u + v) * (w₁ * P z + w₂ * Q z) = u * P z + v * Q z
    dsimp only [w₁, w₂]
    calc (u + v) * (u / (u + v) * P z + v / (u + v) * Q z)
        = (u + v) * (u / (u + v)) * P z + (u + v) * (v / (u + v)) * Q z := by ring
      _ = u * P z + v * Q z := by rw [mul_div_cancel₀ _ huv.ne', mul_div_cancel₀ _ huv.ne']
  · obtain ⟨R, hR⟩ := hne
    have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    exact ⟨R, hR, fun z ↦ by simp [hu0, hv0]⟩

/-- The credal set `T.toCredal` induced by any valid imprecise binary probability tree is convex. -/
theorem convex_toCredal {m : ℕ} {T : ImpreciseBinaryTree m} (hT : T.Valid) :
    Convex ℝ T.toCredal := by
  induction T with
  | leaf => exact convex_singleton _
  | branch pLow pHigh left right ih₀ ih₁ =>
    rcases hT with ⟨hp0, _, hp1, hT₀, hT₁⟩
    intro P hP Q hQ a b ha hb hab
    rcases hP with ⟨p, hp, P₀, hP₀, P₁, hP₁, hPy⟩
    rcases hQ with ⟨q, hq, Q₀, hQ₀, Q₁, hQ₁, hQy⟩
    let r : ℝ := a * p + b * q
    obtain ⟨R₁, hR₁, hR₁_eq⟩ := exists_convex_combo_scale (toCredal_nonempty hT₁) (ih₁ hT₁)
      hP₁ hQ₁ (mul_nonneg ha (hp0.trans hp.1)) (mul_nonneg hb (hp0.trans hq.1))
    obtain ⟨R₀, hR₀, hR₀_eq⟩ := exists_convex_combo_scale (toCredal_nonempty hT₀) (ih₀ hT₀)
      hP₀ hQ₀ (mul_nonneg ha (sub_nonneg.mpr (hp.2.trans hp1)))
      (mul_nonneg hb (sub_nonneg.mpr (hq.2.trans hp1)))
    refine ⟨r, (convex_Icc pLow pHigh) hp hq ha hb hab, R₀, hR₀, R₁, hR₁, fun y ↦ ?_⟩
    change a * P y + b * Q y = _; rw [hPy y, hQy y]
    cases hy : y 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1r : 1 - r = a * (1 - p) + b * (1 - q) := by dsimp only [r]; linarith
      rw [h1r, hR₀_eq (Fin.tail y)]; ring
    · simp only [↓reduceIte]
      have hr' : r = a * p + b * q := rfl
      rw [hr', hR₁_eq (Fin.tail y)]; ring

/-- Branching node with degenerate singleton probability interval `[p, p]` representing a precise
conditional probability $P(Y_1 = 1) = p$. -/
def preciseBranch {m : ℕ} (p : ℝ) (left right : ImpreciseBinaryTree m) :
    ImpreciseBinaryTree (m + 1) := branch p p left right

@[simp]
lemma valid_preciseBranch {m : ℕ} {p : ℝ} {left right : ImpreciseBinaryTree m} :
    (preciseBranch p left right).Valid ↔ 0 ≤ p ∧ p ≤ 1 ∧ left.Valid ∧ right.Valid := by
  simp [preciseBranch]

/-- Predicate characterizing binary probability trees whose branch intervals `[pLow, pHigh]` are
degenerate singletons (`pLow = pHigh`) at every node. -/
def IsPrecise {m : ℕ} : ImpreciseBinaryTree m → Prop
  | .leaf => True
  | .branch pLow pHigh left right => pLow = pHigh ∧ left.IsPrecise ∧ right.IsPrecise

@[simp]
lemma isPrecise_leaf : (leaf : ImpreciseBinaryTree 0).IsPrecise := trivial

@[simp]
lemma isPrecise_branch {m : ℕ} {pLow pHigh : ℝ} {left right : ImpreciseBinaryTree m} :
    (branch pLow pHigh left right).IsPrecise ↔
      pLow = pHigh ∧ left.IsPrecise ∧ right.IsPrecise := Iff.rfl

@[simp]
lemma isPrecise_preciseBranch {m : ℕ} {p : ℝ} {left right : ImpreciseBinaryTree m} :
    (preciseBranch p left right).IsPrecise ↔ left.IsPrecise ∧ right.IsPrecise := by
  simp [preciseBranch]

/-- Joint mass function obtained by multiplying the lower branch probabilities along the
root-to-leaf path of each Boolean vector `y : Fin m → Bool`. -/
def pathProb {m : ℕ} : ImpreciseBinaryTree m → (Fin m → Bool) → ℝ
  | .leaf, _ => 1
  | .branch pLow _ left right, y =>
      if y 0 then pLow * right.pathProb (Fin.tail y) else (1 - pLow) * left.pathProb (Fin.tail y)

@[simp]
lemma pathProb_leaf (y : Fin 0 → Bool) : (leaf : ImpreciseBinaryTree 0).pathProb y = 1 := rfl

@[simp]
lemma pathProb_branch {m : ℕ} (pLow pHigh : ℝ) (left right : ImpreciseBinaryTree m)
    (y : Fin (m + 1) → Bool) :
    (branch pLow pHigh left right).pathProb y =
      if y 0 then pLow * right.pathProb (Fin.tail y)
      else (1 - pLow) * left.pathProb (Fin.tail y) := rfl

/-- For a precise binary probability tree (`T.IsPrecise`), the induced credal set is the singleton
`{T.pathProb}` whose mass on every vector is the product of probabilities along its path. -/
theorem toCredal_eq_singleton_pathProb {m : ℕ} {T : ImpreciseBinaryTree m} (hprec : T.IsPrecise) :
    T.toCredal = {T.pathProb} := by
  induction T with
  | leaf => rfl
  | branch pLow pHigh left right ih₀ ih₁ =>
    rcases hprec with ⟨rfl, hprec₀, hprec₁⟩; ext P
    simp only [mem_toCredal_branch_iff, Icc_self, mem_singleton_iff, ih₀ hprec₀, ih₁ hprec₁,
      exists_eq_left]
    exact ⟨fun h ↦ funext h, fun h y ↦ congrFun h y⟩

/-! ### Backward dynamic programming and the law of iterated lower expectations -/

/-- Backward-recursive lower expectation on an imprecise binary probability tree, propagating local
endpoint minima from the leaves up to the root. -/
noncomputable def treeLowerExp {m : ℕ} : ImpreciseBinaryTree m → ((Fin m → Bool) → ℝ) → ℝ
  | .leaf, g => g Fin.elim0
  | .branch pLow pHigh left right, g =>
      min
        (pLow * right.treeLowerExp (fun y ↦ g (Fin.cons true y)) +
          (1 - pLow) * left.treeLowerExp (fun y ↦ g (Fin.cons false y)))
        (pHigh * right.treeLowerExp (fun y ↦ g (Fin.cons true y)) +
          (1 - pHigh) * left.treeLowerExp (fun y ↦ g (Fin.cons false y)))

@[simp]
lemma treeLowerExp_leaf (g : (Fin 0 → Bool) → ℝ) : leaf.treeLowerExp g = g Fin.elim0 := rfl

@[simp]
lemma treeLowerExp_branch {m : ℕ} (pLow pHigh : ℝ) (left right : ImpreciseBinaryTree m)
    (g : (Fin (m + 1) → Bool) → ℝ) :
    (branch pLow pHigh left right).treeLowerExp g =
      min
        (pLow * right.treeLowerExp (fun y ↦ g (Fin.cons true y)) +
          (1 - pLow) * left.treeLowerExp (fun y ↦ g (Fin.cons false y)))
        (pHigh * right.treeLowerExp (fun y ↦ g (Fin.cons true y)) +
          (1 - pHigh) * left.treeLowerExp (fun y ↦ g (Fin.cons false y))) := rfl

@[simp]
lemma treeLowerExp_preciseBranch {m : ℕ} (p : ℝ) (left right : ImpreciseBinaryTree m)
    (g : (Fin (m + 1) → Bool) → ℝ) :
    (preciseBranch p left right).treeLowerExp g =
      p * right.treeLowerExp (fun y ↦ g (Fin.cons true y)) +
        (1 - p) * left.treeLowerExp (fun y ↦ g (Fin.cons false y)) := by simp [preciseBranch]

private lemma min_endpoint_le_affine {pLow pHigh p : ℝ} (hp : p ∈ Icc pLow pHigh) (v₀ v₁ : ℝ) :
    min (pLow * v₁ + (1 - pLow) * v₀) (pHigh * v₁ + (1 - pHigh) * v₀) ≤ p * v₁ + (1 - p) * v₀ := by
  rcases le_total v₀ v₁ with hv | hv
  · exact (min_le_left _ _).trans (by nlinarith [hp.1])
  · exact (min_le_right _ _).trans (by nlinarith [hp.2])

/-- Over any nonempty closed interval `[pLow, pHigh]` (`pLow ≤ pHigh`), the infimum of the affine
combination `p * v₁ + (1 - p) * v₀` equals its minimum over the two endpoints `pLow` and
`pHigh`. -/
theorem sInf_affine_Icc {pLow pHigh : ℝ} (hLH : pLow ≤ pHigh) (v₀ v₁ : ℝ) :
    sInf ((fun p : ℝ ↦ p * v₁ + (1 - p) * v₀) '' Icc pLow pHigh) =
      min (pLow * v₁ + (1 - pLow) * v₀) (pHigh * v₁ + (1 - pHigh) * v₀) := by
  have hb : BddBelow ((fun p : ℝ ↦ p * v₁ + (1 - p) * v₀) '' Icc pLow pHigh) :=
    ⟨min (pLow * v₁ + (1 - pLow) * v₀) (pHigh * v₁ + (1 - pHigh) * v₀),
      by rintro _ ⟨p, hp, rfl⟩; exact min_endpoint_le_affine hp v₀ v₁⟩
  apply le_antisymm
  · rcases le_total (pLow * v₁ + (1 - pLow) * v₀) (pHigh * v₁ + (1 - pHigh) * v₀) with h | h
    · rw [min_eq_left h]; exact csInf_le hb ⟨pLow, left_mem_Icc.mpr hLH, rfl⟩
    · rw [min_eq_right h]; exact csInf_le hb ⟨pHigh, right_mem_Icc.mpr hLH, rfl⟩
  · refine le_csInf ((nonempty_Icc.mpr hLH).image _) ?_
    rintro _ ⟨p, hp, rfl⟩; exact min_endpoint_le_affine hp v₀ v₁

/-- At any branching node with `pLow ≤ pHigh`, `treeLowerExp` equals the local lower expectation of
the recursively computed child lower expectations across `p ∈ Icc pLow pHigh`. -/
theorem treeLowerExp_branch_eq_sInf {m : ℕ} {pLow pHigh : ℝ} (hLH : pLow ≤ pHigh)
    (left right : ImpreciseBinaryTree m) (g : (Fin (m + 1) → Bool) → ℝ) :
    (branch pLow pHigh left right).treeLowerExp g =
      sInf ((fun p : ℝ ↦
        p * right.treeLowerExp (fun y ↦ g (Fin.cons true y)) +
          (1 - p) * left.treeLowerExp (fun y ↦ g (Fin.cons false y))) '' Icc pLow pHigh) :=
  (sInf_affine_Icc hLH _ _).symm

/-- For every valid imprecise binary probability tree `T` and payoff `g`, there exists an extreme
joint distribution `P ∈ T.toCredal` attaining `T.treeLowerExp g`. -/
theorem exists_mem_toCredal_expectation_eq_treeLowerExp {m : ℕ} {T : ImpreciseBinaryTree m}
    (hT : T.Valid) (g : (Fin m → Bool) → ℝ) :
    ∃ P ∈ T.toCredal, (∑ y : Fin m → Bool, P y * g y) = T.treeLowerExp g := by
  induction T with
  | leaf => exact ⟨fun _ ↦ 1, by simp, by rw [sum_fin0_bool, one_mul, treeLowerExp_leaf]⟩
  | branch pLow pHigh left right ih₀ ih₁ =>
    rcases hT with ⟨_, hLH, _, hT₀, hT₁⟩
    obtain ⟨P₀, hP₀, hE₀⟩ := ih₀ hT₀ (fun y ↦ g (Fin.cons false y))
    obtain ⟨P₁, hP₁, hE₁⟩ := ih₁ hT₁ (fun y ↦ g (Fin.cons true y))
    let v₀ : ℝ := left.treeLowerExp (fun y ↦ g (Fin.cons false y))
    let v₁ : ℝ := right.treeLowerExp (fun y ↦ g (Fin.cons true y))
    rcases le_total (pLow * v₁ + (1 - pLow) * v₀) (pHigh * v₁ + (1 - pHigh) * v₀) with hmin | hmin
    · refine ⟨fun y ↦ if y 0 then pLow * P₁ (Fin.tail y) else (1 - pLow) * P₀ (Fin.tail y),
        ⟨pLow, left_mem_Icc.mpr hLH, P₀, hP₀, P₁, hP₁, fun _ ↦ rfl⟩, ?_⟩
      rw [sum_branch_mul (fun _ ↦ rfl) g, hE₁, hE₀, treeLowerExp_branch, min_eq_left hmin]
    · refine ⟨fun y ↦ if y 0 then pHigh * P₁ (Fin.tail y) else (1 - pHigh) * P₀ (Fin.tail y),
        ⟨pHigh, right_mem_Icc.mpr hLH, P₀, hP₀, P₁, hP₁, fun _ ↦ rfl⟩, ?_⟩
      rw [sum_branch_mul (fun _ ↦ rfl) g, hE₁, hE₀, treeLowerExp_branch, min_eq_right hmin]

/-- Every joint distribution `P ∈ T.toCredal` of a valid imprecise binary probability tree has
expectation at least `T.treeLowerExp g`. -/
theorem treeLowerExp_le_expectation_of_mem_toCredal {m : ℕ} {T : ImpreciseBinaryTree m}
    (hT : T.Valid) {P : (Fin m → Bool) → ℝ} (hP : P ∈ T.toCredal) (g : (Fin m → Bool) → ℝ) :
    T.treeLowerExp g ≤ ∑ y : Fin m → Bool, P y * g y := by
  induction T with
  | leaf =>
    rw [toCredal_leaf, mem_singleton_iff] at hP; subst hP
    rw [sum_fin0_bool, one_mul, treeLowerExp_leaf]
  | branch pLow pHigh left right ih₀ ih₁ =>
    rcases hT with ⟨hp0, _, hp1, hT₀, hT₁⟩
    rcases hP with ⟨p, hp, P₀, hP₀, P₁, hP₁, hPy⟩
    have h₀ := ih₀ hT₀ hP₀ (fun y ↦ g (Fin.cons false y))
    have h₁ := ih₁ hT₁ hP₁ (fun y ↦ g (Fin.cons true y))
    rw [sum_branch_mul hPy g, treeLowerExp_branch]
    exact (min_endpoint_le_affine hp _ _).trans (add_le_add
      (mul_le_mul_of_nonneg_left h₁ (hp0.trans hp.1))
      (mul_le_mul_of_nonneg_left h₀ (by linarith [hp.2, hp1])))

/-- Law of iterated lower expectations on an imprecise binary probability tree: the global credal
lower expectation $\underline{\mathbb{E}}_{\mathcal{P}}[g]$ over `T.toCredal` coincides with the
backward-recursive dynamic-programming value `T.treeLowerExp g`. -/
theorem lowerExp_toCredal_eq_treeLowerExp {m : ℕ} {T : ImpreciseBinaryTree m} (hT : T.Valid)
    (g : (Fin m → Bool) → ℝ) : lowerExp T.toCredal g = T.treeLowerExp g := by
  apply le_antisymm
  · obtain ⟨P, hP, hE⟩ := exists_mem_toCredal_expectation_eq_treeLowerExp hT g
    exact hE ▸ lowerExp_le_of_mem (fun _ hp ↦ isProbDist_of_mem_toCredal hT hp) hP g
  · rw [lowerExp_def]
    refine le_csInf ((toCredal_nonempty hT).image _) ?_
    rintro _ ⟨P, hP, rfl⟩; exact treeLowerExp_le_expectation_of_mem_toCredal hT hP g

end ImpreciseBinaryTree

/-! ### Iterated conditional expectations along the Boolean label chain -/

/-- Conditional distribution on `Fin m → Bool` obtained by conditioning a joint distribution
`P : (Fin (m + 1) → Bool) → ℝ` on the first coordinate taking value `b : Bool`. When the marginal
mass $P(Y_1 = b)$ vanishes, `condTail` defaults to the point mass at the all-`false` tuple. -/
noncomputable def condTail {m : ℕ} (P : (Fin (m + 1) → Bool) → ℝ) (b : Bool) :
    (Fin m → Bool) → ℝ :=
  let pb : ℝ := ∑ z : Fin m → Bool, P (Fin.cons b z)
  if pb = 0 then (fun z ↦ if z = fun _ ↦ false then 1 else 0)
  else fun z ↦ P (Fin.cons b z) / pb

lemma condTail_def {m : ℕ} (P : (Fin (m + 1) → Bool) → ℝ) (b : Bool) :
    condTail P b =
      let pb : ℝ := ∑ z : Fin m → Bool, P (Fin.cons b z)
      if pb = 0 then (fun z ↦ if z = fun _ ↦ false then 1 else 0)
      else fun z ↦ P (Fin.cons b z) / pb := rfl

@[simp]
lemma condTail_apply {m : ℕ} (P : (Fin (m + 1) → Bool) → ℝ) (b : Bool) (z : Fin m → Bool) :
    condTail P b z =
      let pb : ℝ := ∑ z' : Fin m → Bool, P (Fin.cons b z')
      if pb = 0 then (if z = fun _ ↦ false then 1 else 0) else P (Fin.cons b z) / pb := by
  dsimp only [condTail]
  by_cases hpb : (∑ z' : Fin m → Bool, P (Fin.cons b z')) = 0
  · simp [hpb]
  · simp [hpb]

/-- Conditioning a probability distribution `P` on `Fin (m + 1) → Bool` on its first coordinate
taking value `b : Bool` yields a valid probability distribution on `Fin m → Bool`. -/
theorem isProbDist_condTail {m : ℕ} {P : (Fin (m + 1) → Bool) → ℝ} (hP : IsProbDist P)
    (b : Bool) : IsProbDist (condTail P b) := by
  dsimp only [condTail]
  set pb : ℝ := ∑ z : Fin m → Bool, P (Fin.cons b z)
  split_ifs with hpb
  · exact isProbDist_ite_eq (fun _ ↦ false)
  · have hpb_nonneg : 0 ≤ pb := Finset.sum_nonneg fun z _ ↦ hP.nonneg (Fin.cons b z)
    rw [isProbDist_iff]
    refine ⟨fun z ↦ div_nonneg (hP.nonneg (Fin.cons b z)) hpb_nonneg, ?_⟩
    rw [← Finset.sum_div]
    exact div_self hpb

/-- Iterated conditional expectation
$\mathbb{E}_{Y_1}[\mathbb{E}_{Y_2}[\dots \mathbb{E}_{Y_m}[g(\bm{Y}) \mid Y_1, \dots,
Y_{m-1}] \dots]]$ computed recursively along the Boolean coordinate chain. -/
noncomputable def iteratedCondExp :
    {m : ℕ} → ((Fin m → Bool) → ℝ) → ((Fin m → Bool) → ℝ) → ℝ
  | 0, _, g => g Fin.elim0
  | _ + 1, P, g =>
      (∑ z, P (Fin.cons true z)) * iteratedCondExp (condTail P true) (fun z ↦ g (Fin.cons true z)) +
        (∑ z, P (Fin.cons false z)) *
          iteratedCondExp (condTail P false) (fun z ↦ g (Fin.cons false z))

@[simp]
lemma iteratedCondExp_zero (P : (Fin 0 → Bool) → ℝ) (g : (Fin 0 → Bool) → ℝ) :
    iteratedCondExp P g = g Fin.elim0 := rfl

@[simp]
lemma iteratedCondExp_succ {m : ℕ} (P : (Fin (m + 1) → Bool) → ℝ)
    (g : (Fin (m + 1) → Bool) → ℝ) :
    iteratedCondExp P g =
      (∑ z, P (Fin.cons true z)) * iteratedCondExp (condTail P true) (fun z ↦ g (Fin.cons true z)) +
        (∑ z, P (Fin.cons false z)) *
          iteratedCondExp (condTail P false) (fun z ↦ g (Fin.cons false z)) := rfl

private lemma sum_cons_mul_eq_marginal_mul_condTail {m : ℕ} {P : (Fin (m + 1) → Bool) → ℝ}
    (hP : IsProbDist P) (b : Bool) (g : (Fin (m + 1) → Bool) → ℝ) :
    (∑ z : Fin m → Bool, P (Fin.cons b z) * g (Fin.cons b z)) =
      (∑ z : Fin m → Bool, P (Fin.cons b z)) *
        (∑ z : Fin m → Bool, condTail P b z * g (Fin.cons b z)) := by
  dsimp only [condTail]
  set pb : ℝ := ∑ z : Fin m → Bool, P (Fin.cons b z)
  split_ifs with hpb
  · have hzero : ∀ z ∈ (Finset.univ : Finset (Fin m → Bool)), P (Fin.cons b z) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hP.nonneg (Fin.cons b z)).mp hpb
    have hlhs : (∑ z : Fin m → Bool, P (Fin.cons b z) * g (Fin.cons b z)) = 0 :=
      Finset.sum_eq_zero fun z hz ↦ by rw [hzero z hz, zero_mul]
    rw [hlhs, hpb, zero_mul]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← mul_assoc, mul_div_cancel₀ _ hpb]

/-- Law of iterated expectations (Eq. (15), `\label{eq:glob_lower_ex}`): for any probability
distribution `P` on `Fin m → Bool` and payoff `g`, the joint expectation
$\sum_{\bm{y}} P(\bm{y})\,g(\bm{y})$ equals `iteratedCondExp P g`. -/
theorem expectedLoss_eq_iteratedCondExp {m : ℕ} {P : (Fin m → Bool) → ℝ} (hP : IsProbDist P)
    (g : (Fin m → Bool) → ℝ) :
    (∑ y : Fin m → Bool, P y * g y) = iteratedCondExp P g := by
  induction m with
  | zero =>
    rw [ImpreciseBinaryTree.sum_fin0_bool, iteratedCondExp_zero]
    have hP0 : P Fin.elim0 = 1 := by
      have h1 := hP.sum_eq_one
      rwa [ImpreciseBinaryTree.sum_fin0_bool] at h1
    rw [hP0, one_mul]
  | succ m ih =>
    rw [ImpreciseBinaryTree.sum_finSucc_bool, iteratedCondExp_succ,
      sum_cons_mul_eq_marginal_mul_condTail hP true g,
      sum_cons_mul_eq_marginal_mul_condTail hP false g,
      ih (isProbDist_condTail hP true) (fun z ↦ g (Fin.cons true z)),
      ih (isProbDist_condTail hP false) (fun z ↦ g (Fin.cons false z))]

end Papers.arxiv_2205_00662
