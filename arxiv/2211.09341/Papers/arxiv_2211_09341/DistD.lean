module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Minzer, Kai Zheng, "Approaching the
   Soundness Barrier: A Near Optimal Analysis of the Cube versus Cube Test", arXiv:2211.09341,
   https://arxiv.org/abs/2211.09341. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09341.Defs
public import Papers.arxiv_2211_09341.Grassmann
public import Papers.arxiv_2211_09341.MeasureBumps

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tuple Distribution $\mathcal{D}$ and Its Symmetries (`lm: D symmetry`)

Formalizes the auxiliary uniform distribution $\mathcal{D}$ of Section 3.2 of `arXiv:2211.09341`
unconditionally under standard Lean axioms:

1. `ValidTuple` and `distDProb`: the uniform distribution over tuples $(x, C_1, y, C_2)$ where
   $(C_1, C_2)$ is an ordered edge of `AffGras(3, 2)` and $x \neq y$ are distinct points in
   $C_1 \cap C_2$.
2. **Lemma `lm: D symmetry`** (`distD_symmetry`): all three involutions swapping `C₁ ↔ C₂`,
   `x ↔ y`, and `(x, C₁) ↔ (y, C₂)` preserve `distDProb` and transport passing tuples.
3. Exact marginals over edges `(C₁, C₂)` (`distDProb_edge_marginal`, `distDProb_passes`), over
   `(x, C₁, C₂)` (`distDProb_eq_avg_x`), and over pairs `(x, y)` (`distDProb_eq_avg_xy`).

## Main definitions

- `Papers.arxiv_2211_09341.ValidTuple`: tuples `(x, C₁, y, C₂)` in the support of $\mathcal{D}$.
- `Papers.arxiv_2211_09341.distDProb`: probability under the uniform distribution $\mathcal{D}$.

## Main results

- `Papers.arxiv_2211_09341.distD_symmetry` (Lemma `lm: D symmetry`)
- `Papers.arxiv_2211_09341.distDProb_edge_marginal`, `Papers.arxiv_2211_09341.distDProb_passes`
- `Papers.arxiv_2211_09341.distDProb_eq_avg_x`, `Papers.arxiv_2211_09341.distDProb_eq_avg_xy`
-/

public section

namespace Papers.arxiv_2211_09341

open Finset Module

/-- Support of the distribution $\mathcal{D}$ (`main4.tex:578-586`): tuples `(x, C₁, y, C₂)` where
`(C₁, C₂)` is an ordered edge of `AffGras(3, 2)` and `x ≠ y` are distinct points of `C₁ ∩ C₂`. -/
@[ext]
structure ValidTuple (F : Type*) [Field F] (n : ℕ) where
  /-- First basepoint `x ∈ C₁ ∩ C₂`. -/
  x : Fin n → F
  /-- First affine 3-cube `C₁`. -/
  C₁ : AffSubspace F (Fin n → F) 3
  /-- Second basepoint `y ∈ C₁ ∩ C₂`. -/
  y : Fin n → F
  /-- Second affine 3-cube `C₂`. -/
  C₂ : AffSubspace F (Fin n → F) 3
  /-- `(C₁, C₂)` is an edge of `AffGras(3, 2)`. -/
  adj : (affineGrassmannGraph F (Fin n → F) 3 2).Adj C₁ C₂
  /-- `x ∈ C₁`. -/
  hx₁ : x ∈ C₁.carrier
  /-- `x ∈ C₂`. -/
  hx₂ : x ∈ C₂.carrier
  /-- `y ∈ C₁`. -/
  hy₁ : y ∈ C₁.carrier
  /-- `y ∈ C₂`. -/
  hy₂ : y ∈ C₂.carrier
  /-- `x` and `y` are distinct. -/
  hne : x ≠ y

variable {F : Type*} [Field F]

instance instFiniteValidTuple [Finite F] (n : ℕ) : Finite (ValidTuple F n) :=
  Finite.of_injective
    (fun t : ValidTuple F n ↦ (t.x, t.C₁, t.y, t.C₂))
    (fun t₁ t₂ h ↦ by
      cases t₁; cases t₂
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      rfl)

noncomputable instance instFintypeValidTuple [Finite F] (n : ℕ) : Fintype (ValidTuple F n) :=
  Fintype.ofFinite _

/-- The value `σ = T(C₁)(x)` attached to a tuple `t : ValidTuple F n`. -/
def ValidTuple.sigma {n d : ℕ} (T : CubesTable F n d) (t : ValidTuple F n) : F :=
  T.fn t.C₁ ⟨t.x, t.hx₁⟩

/-- Semantic formula for `ValidTuple.sigma`. -/
theorem ValidTuple.sigma_eq {n d : ℕ} (T : CubesTable F n d) (t : ValidTuple F n) :
    t.sigma T = T.fn t.C₁ ⟨t.x, t.hx₁⟩ := by
  rfl

/-- The value `τ = T(C₂)(y)` attached to a tuple `t : ValidTuple F n`. -/
def ValidTuple.tau {n d : ℕ} (T : CubesTable F n d) (t : ValidTuple F n) : F :=
  T.fn t.C₂ ⟨t.y, t.hy₂⟩

/-- Semantic formula for `ValidTuple.tau`. -/
theorem ValidTuple.tau_eq {n d : ℕ} (T : CubesTable F n d) (t : ValidTuple F n) :
    t.tau T = T.fn t.C₂ ⟨t.y, t.hy₂⟩ := by
  rfl

/-- Predicate that the pair `(C₁, C₂)` passes the cube-vs-cube test: `(C₁, C₂) ∈ S`. -/
def ValidTuple.passes {n d : ℕ} (T : CubesTable F n d) (t : ValidTuple F n) : Prop :=
  T.agreeOn t.C₁ t.C₂

/-- Semantic characterization of `ValidTuple.passes`. -/
theorem ValidTuple.passes_iff {n d : ℕ} (T : CubesTable F n d) (t : ValidTuple F n) :
    t.passes T ↔ T.agreeOn t.C₁ t.C₂ := by
  rfl

/-- Probability of an event `P : ValidTuple F n → Prop` under the uniform distribution
$\mathcal{D}$. -/
noncomputable def distDProb [Fintype F] {n : ℕ} (P : ValidTuple F n → Prop) : ℝ := by
  classical
  exact (#(Finset.univ.filter fun t : ValidTuple F n ↦ P t) : ℝ) /
    (Fintype.card (ValidTuple F n) : ℝ)

/-- Formula for `distDProb P`. -/
theorem distDProb_eq [Fintype F] {n : ℕ} (P : ValidTuple F n → Prop) [DecidablePred P] :
    distDProb P = (#(Finset.univ.filter fun t : ValidTuple F n ↦ P t) : ℝ) /
      (Fintype.card (ValidTuple F n) : ℝ) := by
  classical
  unfold distDProb
  convert rfl

/-- `distDProb` is monotone under implication. -/
theorem distDProb_mono [Fintype F] {n : ℕ} {P Q : ValidTuple F n → Prop}
    (h : ∀ t, P t → Q t) : distDProb P ≤ distDProb Q := by
  classical
  rw [distDProb_eq, distDProb_eq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun t ht ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact h t ht

/-- Finite union bound for `distDProb`. -/
theorem distDProb_or_le [Fintype F] {n : ℕ} (P Q : ValidTuple F n → Prop) :
    distDProb (fun t ↦ P t ∨ Q t) ≤ distDProb P + distDProb Q := by
  classical
  rw [distDProb_eq, distDProb_eq, distDProb_eq, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : (Finset.univ.filter fun t : ValidTuple F n ↦ P t ∨ Q t) ⊆
      (Finset.univ.filter fun t : ValidTuple F n ↦ P t) ∪
      (Finset.univ.filter fun t : ValidTuple F n ↦ Q t) := by
    intro t ht; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ht
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h1 : (#(Finset.univ.filter fun t : ValidTuple F n ↦ P t ∨ Q t) : ℝ) ≤
      (#(Finset.univ.filter fun t : ValidTuple F n ↦ P t) : ℝ) +
      (#(Finset.univ.filter fun t : ValidTuple F n ↦ Q t) : ℝ) := by
    have hcast : ((#(Finset.univ.filter fun t : ValidTuple F n ↦ P t ∨ Q t) : ℕ) : ℝ) ≤
        ((#(Finset.univ.filter fun t : ValidTuple F n ↦ P t) +
          #(Finset.univ.filter fun t : ValidTuple F n ↦ Q t) : ℕ) : ℝ) := by exact_mod_cast hle
    simpa [Nat.cast_add] using hcast
  convert h1

/-- Involution swapping the two cubes `C₁ ↔ C₂`. -/
@[expose] def ValidTuple.swapCubes {n : ℕ} (t : ValidTuple F n) : ValidTuple F n where
  x := t.x
  C₁ := t.C₂
  y := t.y
  C₂ := t.C₁
  adj := t.adj.symm
  hx₁ := t.hx₂
  hx₂ := t.hx₁
  hy₁ := t.hy₂
  hy₂ := t.hy₁
  hne := t.hne

/-- Involution swapping the two points `x ↔ y`. -/
@[expose] def ValidTuple.swapPoints {n : ℕ} (t : ValidTuple F n) : ValidTuple F n where
  x := t.y
  C₁ := t.C₁
  y := t.x
  C₂ := t.C₂
  adj := t.adj
  hx₁ := t.hy₁
  hx₂ := t.hy₂
  hy₁ := t.hx₁
  hy₂ := t.hx₂
  hne := t.hne.symm

/-- Involution swapping both `(x, C₁) ↔ (y, C₂)`. -/
@[expose] def ValidTuple.swapBoth {n : ℕ} (t : ValidTuple F n) : ValidTuple F n :=
  t.swapCubes.swapPoints

/-- **Lemma `lm: D symmetry` (`main4.tex:695-703`)**:
all three involutions `swapCubes`, `swapPoints`, `swapBoth` preserve `distDProb` and `t.passes T`,
and on passing tuples preserve `(σ, τ)` under `swapCubes` and swap `(σ, τ)` under `swapPoints` and
`swapBoth`. -/
theorem distD_symmetry [Fintype F] {n d : ℕ} (T : CubesTable F n d) (P : ValidTuple F n → Prop) :
    distDProb (fun t ↦ P t.swapCubes) = distDProb P ∧
    distDProb (fun t ↦ P t.swapPoints) = distDProb P ∧
    distDProb (fun t ↦ P t.swapBoth) = distDProb P ∧
    (∀ t : ValidTuple F n, t.passes T →
      t.swapCubes.passes T ∧ t.swapPoints.passes T ∧ t.swapBoth.passes T ∧
      t.swapCubes.sigma T = t.sigma T ∧ t.swapCubes.tau T = t.tau T ∧
      t.swapPoints.sigma T = t.tau T ∧ t.swapPoints.tau T = t.sigma T ∧
      t.swapBoth.sigma T = t.tau T ∧ t.swapBoth.tau T = t.sigma T) := by
  classical
  have hpres : ∀ (f : ValidTuple F n → ValidTuple F n), Function.Involutive f →
      distDProb (fun t ↦ P (f t)) = distDProb P := by
    intro f hinv
    rw [distDProb_eq, distDProb_eq]
    congr 1
    exact_mod_cast Finset.card_bij (fun t _ ↦ f t)
      (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)
      (fun _ _ _ _ h ↦ hinv.injective h)
      (fun t ht ↦ ⟨f t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [hinv t] using (Finset.mem_filter.mp ht).2⟩, hinv t⟩)
  refine ⟨hpres ValidTuple.swapCubes (fun t ↦ by ext <;> rfl),
    hpres ValidTuple.swapPoints (fun t ↦ by ext <;> rfl),
    hpres ValidTuple.swapBoth (fun t ↦ by ext <;> rfl), fun t hpass ↦ ?_⟩
  have hpass' := (agreeOn_iff T t.C₁ t.C₂).mp hpass
  have hpassC : t.swapCubes.passes T :=
    (agreeOn_iff T t.C₂ t.C₁).mpr fun z h₂ h₁ ↦ (hpass' z h₁ h₂).symm
  refine ⟨hpassC, hpass, hpassC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hpass' t.x t.hx₁ t.hx₂).symm
  · exact hpass' t.y t.hy₁ t.hy₂
  · exact hpass' t.y t.hy₁ t.hy₂
  · exact (hpass' t.x t.hx₁ t.hx₂).symm
  · rfl
  · rfl

/-- Helper: every edge `(C₁, C₂)` of `AffGras(3, 2)` has exactly `q^2 * (q^2 - 1)` ordered
distinct pairs `(x, y)` in `C₁ ∩ C₂`. -/
private lemma card_distinct_pairs_in_inter [Fintype F] {n : ℕ}
    {C₁ C₂ : AffSubspace F (Fin n → F) 3}
    (hadj : (affineGrassmannGraph F (Fin n → F) 3 2).Adj C₁ C₂)
    [Fintype {p : (Fin n → F) × (Fin n → F) //
      p.1 ∈ C₁.carrier ∧ p.1 ∈ C₂.carrier ∧
      p.2 ∈ C₁.carrier ∧ p.2 ∈ C₂.carrier ∧ p.1 ≠ p.2}] :
    Fintype.card {p : (Fin n → F) × (Fin n → F) //
      p.1 ∈ C₁.carrier ∧ p.1 ∈ C₂.carrier ∧ p.2 ∈ C₁.carrier ∧ p.2 ∈ C₂.carrier ∧ p.1 ≠ p.2} =
      Fintype.card F ^ 2 * (Fintype.card F ^ 2 - 1) := by
  classical
  have hadj' := (affineGrassmannGraph_adj C₁ C₂).mp hadj
  let P : AffSubspace F (Fin n → F) 2 := ⟨C₁.carrier ⊓ C₂.carrier, hadj'.2.1, hadj'.2.2⟩
  have hcardP : Fintype.card P.carrier = Fintype.card F ^ 2 := by
    simpa [Nat.card_eq_fintype_card] using natCard_affSubspace_points P
  let e : {p : (Fin n → F) × (Fin n → F) //
        p.1 ∈ C₁.carrier ∧ p.1 ∈ C₂.carrier ∧ p.2 ∈ C₁.carrier ∧ p.2 ∈ C₂.carrier ∧ p.1 ≠ p.2} ≃
      {p : P.carrier × P.carrier // p.1 ≠ p.2} :=
    { toFun := fun p ↦ ⟨(⟨p.1.1, p.2.1, p.2.2.1⟩, ⟨p.1.2, p.2.2.2.1, p.2.2.2.2.1⟩),
        fun h ↦ p.2.2.2.2.2 (congrArg Subtype.val h)⟩
      invFun := fun p ↦ ⟨(p.1.1.1, p.1.2.1), p.1.1.2.1, p.1.1.2.2, p.1.2.2.1, p.1.2.2.2,
        fun h ↦ p.2 (Subtype.ext h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e]
  have hc := Fintype.card_subtype_compl (fun p : P.carrier × P.carrier ↦ p.1 = p.2)
  have hdiag : Fintype.card {p : P.carrier × P.carrier // p.1 = p.2} = Fintype.card P.carrier :=
    Fintype.card_congr
      { toFun := fun p ↦ p.1.1
        invFun := fun a ↦ ⟨(a, a), rfl⟩
        left_inv := fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl h)
        right_inv := fun _ ↦ rfl }
  rw [hc, Fintype.card_prod, hdiag, hcardP, Nat.mul_sub_left_distrib, mul_one]

/-- Exact marginal over `(C₁, C₂)`: for any predicate `Q` depending only on `(C₁, C₂)`,
`distDProb (fun t ↦ Q t.C₁ t.C₂)` equals the uniform probability over edges of `AffGras(3, 2)`. -/
theorem distDProb_edge_marginal [Fintype F] {n : ℕ}
    (Q : AffSubspace F (Fin n → F) 3 → AffSubspace F (Fin n → F) 3 → Prop)
    [DecidableRel (affineGrassmannGraph F (Fin n → F) 3 2).Adj] [DecidableRel Q] :
    distDProb (fun t : ValidTuple F n ↦ Q t.C₁ t.C₂) =
      (#(Finset.univ.filter fun p : AffSubspace F (Fin n → F) 3 × AffSubspace F (Fin n → F) 3 ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2 ∧ Q p.1 p.2) : ℝ) /
        (#(Finset.univ.filter fun p : AffSubspace F (Fin n → F) 3 × AffSubspace F (Fin n → F) 3 ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2) : ℝ) := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hfac_pos : 0 < q ^ 2 * (q ^ 2 - 1) :=
    Nat.mul_pos (pow_pos (by omega) 2) (Nat.sub_pos_of_lt (by nlinarith))
  have hcount : ∀ (R : AffSubspace F (Fin n → F) 3 → AffSubspace F (Fin n → F) 3 → Prop),
      #(Finset.univ.filter fun t : ValidTuple F n ↦ R t.C₁ t.C₂) =
        #(Finset.univ.filter fun p : AffSubspace F (Fin n → F) 3 × AffSubspace F (Fin n → F) 3 ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2 ∧ R p.1 p.2) *
          (q ^ 2 * (q ^ 2 - 1)) := by
    intro R
    let e : {t : ValidTuple F n // R t.C₁ t.C₂} ≃
        Σ p : {p : AffSubspace F (Fin n → F) 3 × AffSubspace F (Fin n → F) 3 //
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2 ∧ R p.1 p.2},
        {xy : (Fin n → F) × (Fin n → F) //
          xy.1 ∈ p.1.1.carrier ∧ xy.1 ∈ p.1.2.carrier ∧
          xy.2 ∈ p.1.1.carrier ∧ xy.2 ∈ p.1.2.carrier ∧ xy.1 ≠ xy.2} :=
      { toFun := fun t ↦ ⟨⟨(t.1.C₁, t.1.C₂), t.1.adj, t.2⟩,
          ⟨(t.1.x, t.1.y), t.1.hx₁, t.1.hx₂, t.1.hy₁, t.1.hy₂, t.1.hne⟩⟩
        invFun := fun ⟨p, xy⟩ ↦
          ⟨⟨xy.1.1, p.1.1, xy.1.2, p.1.2, p.2.1, xy.2.1, xy.2.2.1, xy.2.2.2.1, xy.2.2.2.2.1,
            xy.2.2.2.2.2⟩, p.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_sigma]
    rw [Finset.sum_congr rfl fun p _ ↦ card_distinct_pairs_in_inter p.2.1,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_subtype]
  have htot := hcount (fun _ _ ↦ True)
  simp only [and_true, Finset.filter_true, Finset.card_univ] at htot
  rw [distDProb_eq]
  have h1 : #(Finset.univ.filter fun t : ValidTuple F n ↦ Q t.C₁ t.C₂) =
      #(Finset.univ.filter fun p : AffSubspace F (Fin n → F) 3 × AffSubspace F (Fin n → F) 3 ↦
        (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2 ∧ Q p.1 p.2) *
        (q ^ 2 * (q ^ 2 - 1)) := by convert hcount Q
  have h2 : Fintype.card (ValidTuple F n) =
      #(Finset.univ.filter fun p : AffSubspace F (Fin n → F) 3 × AffSubspace F (Fin n → F) 3 ↦
        (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2) *
        (q ^ 2 * (q ^ 2 - 1)) := by convert htot
  rw [h1, h2]
  push_cast
  have hfacR : ((q : ℝ) ^ 2 * ((q ^ 2 - 1 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hfac_pos
  exact mul_div_mul_right _ _ hfacR

/-- **Equation `(eq:prune1)` (`main4.tex:593`)**:
`distDProb (fun t ↦ t.passes T) = cubeTestPassProb T`. -/
theorem distDProb_passes [Fintype F] {n d : ℕ} (T : CubesTable F n d) :
    distDProb (fun t : ValidTuple F n ↦ t.passes T) = cubeTestPassProb T := by
  classical
  have heq : (fun t : ValidTuple F n ↦ t.passes T) = (fun t ↦ T.agreeOn t.C₁ t.C₂) := rfl
  rw [heq, distDProb_edge_marginal (fun C₁ C₂ ↦ T.agreeOn C₁ C₂), cubeTestPassProb_eq]

/-- **Marginal over `(x, C₁, C₂)`**: for any predicate `Q x C₁ C₂` on a basepoint `x` and two
cubes containing `x`, `distDProb (fun t ↦ Q t.x ⟨t.C₁, t.hx₁⟩ ⟨t.C₂, t.hx₂⟩)` equals the average
over `x ∈ F^n` and ordered edges `(C₁, C₂)` of `G_x ≅ Gr(n, 3)`. -/
theorem distDProb_eq_avg_x [Fintype F] {n : ℕ} (hn : 4 ≤ n)
    (Q : (x : Fin n → F) → cubesThrough F x → cubesThrough F x → Prop)
    [∀ x : Fin n → F, Fintype (cubesThrough F x)]
    [DecidableRel (affineGrassmannGraph F (Fin n → F) 3 2).Adj]
    [∀ (x : Fin n → F) (p : cubesThrough F x × cubesThrough F x), Decidable (Q x p.1 p.2)] :
    let D3 := Fintype.card F * qNum (Fintype.card F) 3 * qNum (Fintype.card F) (n - 3)
    distDProb (fun t : ValidTuple F n ↦ Q t.x ⟨t.C₁, t.hx₁⟩ ⟨t.C₂, t.hx₂⟩) =
      (∑ x : Fin n → F,
        (#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧ Q x p.1 p.2) : ℝ) /
          ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ))) /
        (Fintype.card F : ℝ) ^ n := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set D3 := q * qNum q 3 * qNum q (n - 3)
  set NC := Fintype.card (LinSubspace F (Fin n → F) 3)
  have hcard_x : ∀ x : Fin n → F, Fintype.card (cubesThrough F x) = NC := fun x ↦
    card_cubesThrough x
  have hq2m1_pos : 0 < q ^ 2 - 1 := Nat.sub_pos_of_lt (by nlinarith)
  have hfib_y : ∀ (x : Fin n → F) (C₁ C₂ : cubesThrough F x),
      (affineGrassmannGraph F (Fin n → F) 3 2).Adj C₁.1 C₂.1 →
      Fintype.card {y : Fin n → F // y ∈ C₁.1.carrier ∧ y ∈ C₂.1.carrier ∧ x ≠ y} = q ^ 2 - 1 := by
    intro x C₁ C₂ hadj
    have hadj' := (affineGrassmannGraph_adj C₁.1 C₂.1).mp hadj
    let P : AffSubspace F (Fin n → F) 2 := ⟨C₁.1.carrier ⊓ C₂.1.carrier, hadj'.2.1, hadj'.2.2⟩
    have hcardP : Fintype.card P.carrier = q ^ 2 := by
      simpa [Nat.card_eq_fintype_card] using natCard_affSubspace_points P
    let e : {y : Fin n → F // y ∈ C₁.1.carrier ∧ y ∈ C₂.1.carrier ∧ x ≠ y} ≃
        {y : P.carrier // y.1 ≠ x} :=
      { toFun := fun y ↦ ⟨⟨y.1, y.2.1, y.2.2.1⟩, y.2.2.2.symm⟩
        invFun := fun y ↦ ⟨y.1.1, y.1.2.1, y.1.2.2, y.2.symm⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e]
    have hc := Fintype.card_subtype_compl (fun y : P.carrier ↦ y.1 = x)
    have hsing : Fintype.card {y : P.carrier // y.1 = x} = 1 :=
      Fintype.card_eq_one_iff.mpr
        ⟨⟨⟨x, C₁.2, C₂.2⟩, rfl⟩, fun ⟨⟨_, _⟩, hy⟩ ↦ Subtype.ext (Subtype.ext hy)⟩
    rw [hc, hcardP, hsing]
  have hcount : ∀ (R : (x : Fin n → F) → cubesThrough F x → cubesThrough F x → Prop),
      #(Finset.univ.filter fun t : ValidTuple F n ↦ R t.x ⟨t.C₁, t.hx₁⟩ ⟨t.C₂, t.hx₂⟩) =
        (∑ x : Fin n → F,
          #(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧ R x p.1 p.2)) *
          (q ^ 2 - 1) := by
    intro R
    let e : {t : ValidTuple F n // R t.x ⟨t.C₁, t.hx₁⟩ ⟨t.C₂, t.hx₂⟩} ≃
        Σ x : Fin n → F,
          Σ p : {p : cubesThrough F x × cubesThrough F x //
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧ R x p.1 p.2},
          {y : Fin n → F // y ∈ p.1.1.1.carrier ∧ y ∈ p.1.2.1.carrier ∧ x ≠ y} :=
      { toFun := fun t ↦ ⟨t.1.x, ⟨(⟨t.1.C₁, t.1.hx₁⟩, ⟨t.1.C₂, t.1.hx₂⟩), t.1.adj, t.2⟩,
          ⟨t.1.y, t.1.hy₁, t.1.hy₂, t.1.hne⟩⟩
        invFun := fun ⟨x, p, y⟩ ↦
          ⟨⟨x, p.1.1.1, y.1, p.1.2.1, p.2.1, p.1.1.2, p.1.2.2, y.2.1, y.2.2.1, y.2.2.2⟩, p.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_sigma, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.card_sigma]
    rw [Finset.sum_congr rfl fun p _ ↦ hfib_y x p.1.1 p.1.2 p.2.1,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_subtype]
  have htot_edges_x : ∀ x : Fin n → F,
      #(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
        (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1) = NC * D3 := fun x ↦ by
    let eC := affThroughEquivLin (F := F) (V := Fin n → F) x 3
    have hbij : #(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1) =
        #(Finset.univ.filter fun p : LinSubspace F (Fin n → F) 3 × LinSubspace F (Fin n → F) 3 ↦
          (grassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2) := by
      refine Finset.card_bij (fun p _ ↦ (eC p.1, eC p.2))
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (affineGrassmannGraph_through_adj_iff p.1 p.2).mp (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h ↦ Prod.ext (eC.injective (congrArg Prod.fst h))
          (eC.injective (congrArg Prod.snd h)))
        (fun p hp ↦ ⟨(eC.symm p.1, eC.symm p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (affineGrassmannGraph_through_adj_iff _ _).mpr (by
            change (grassmannGraph F (Fin n → F) 3 2).Adj (eC (eC.symm p.1)) (eC (eC.symm p.2))
            rw [eC.apply_symm_apply, eC.apply_symm_apply]
            exact (Finset.mem_filter.mp hp).2)⟩,
          Prod.ext (eC.apply_symm_apply p.1) (eC.apply_symm_apply p.2)⟩)
    rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
    have hdeg : ∀ W : LinSubspace F (Fin n → F) 3,
        (∑ W' : LinSubspace F (Fin n → F) 3,
          if (grassmannGraph F (Fin n → F) 3 2).Adj W W' then 1 else 0) = D3 := fun W ↦ by
      rw [← Finset.card_filter]
      simpa [D3, Module.finrank_fin_fun] using grassmannGraph_pred_degree (F := F)
        (V := Fin n → F) (k := 3) (by omega) (by rw [Module.finrank_fin_fun]; omega) W
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rfl
  have htot := hcount (fun _ _ _ ↦ True)
  simp only [and_true, Finset.filter_true, Finset.card_univ] at htot
  simp_rw [htot_edges_x, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    smul_eq_mul] at htot
  dsimp only
  rw [distDProb_eq, hcount Q, htot]
  simp_rw [hcard_x, ← Finset.sum_div, div_div, mul_comm ((NC : ℝ) * (D3 : ℝ))]
  push_cast
  have hq2m1R : ((q ^ 2 - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq2m1_pos
  convert mul_div_mul_right _ _ hq2m1R

/-- **Marginal over distinct pairs `(x, y)`**: for any predicate `Q x y C₁ C₂` on distinct points
`x ≠ y` and two cubes containing both `x` and `y`, `distDProb` equals the average over ordered
distinct pairs `(x, y)` and ordered edges `(C₁, C₂)` of `G_{x,y} ≅ Gr(n - 1, 2)`. -/
theorem distDProb_eq_avg_xy [Fintype F] [DecidableEq F] {n : ℕ} (hn : 4 ≤ n)
    (Q : (x y : Fin n → F) → cubesThroughPair F x y → cubesThroughPair F x y → Prop)
    [∀ x y : Fin n → F, Fintype (cubesThroughPair F x y)]
    [DecidableRel (affineGrassmannGraph F (Fin n → F) 3 2).Adj]
    [∀ (x y : Fin n → F) (p : cubesThroughPair F x y × cubesThroughPair F x y),
      Decidable (Q x y p.1 p.2)] :
    let D2 := Fintype.card F * qNum (Fintype.card F) 2 * qNum (Fintype.card F) (n - 3)
    distDProb (fun t : ValidTuple F n ↦ Q t.x t.y ⟨t.C₁, t.hx₁, t.hy₁⟩ ⟨t.C₂, t.hx₂, t.hy₂⟩) =
      (∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x,
        (#(Finset.univ.filter fun p : cubesThroughPair F x y × cubesThroughPair F x y ↦
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧ Q x y p.1 p.2) : ℝ) /
          ((Fintype.card (cubesThroughPair F x y) : ℝ) * (D2 : ℝ))) /
        ((Fintype.card F : ℝ) ^ n * ((Fintype.card F ^ n - 1 : ℕ) : ℝ)) := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set D2 := q * qNum q 2 * qNum q (n - 3)
  set NC2 := Fintype.card (LinSubspace F (Fin (n - 1) → F) 2)
  have hcard_xy : ∀ (x y : Fin n → F), y ≠ x → Fintype.card (cubesThroughPair F x y) = NC2 :=
    fun x y hne ↦ card_cubesThroughPair_eq (by omega) hne
  have hcount : ∀ (R : (x y : Fin n → F) → cubesThroughPair F x y → cubesThroughPair F x y → Prop),
      #(Finset.univ.filter fun t : ValidTuple F n ↦
          R t.x t.y ⟨t.C₁, t.hx₁, t.hy₁⟩ ⟨t.C₂, t.hx₂, t.hy₂⟩) =
        ∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x,
          #(Finset.univ.filter fun p : cubesThroughPair F x y × cubesThroughPair F x y ↦
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧ R x y p.1 p.2) := by
    intro R
    let e : {t : ValidTuple F n // R t.x t.y ⟨t.C₁, t.hx₁, t.hy₁⟩ ⟨t.C₂, t.hx₂, t.hy₂⟩} ≃
        Σ x : Fin n → F, Σ y : {y : Fin n → F // y ∈ Finset.univ.erase x},
          {p : cubesThroughPair F x y.1 × cubesThroughPair F x y.1 //
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧ R x y.1 p.1 p.2} :=
      { toFun := fun t ↦ ⟨t.1.x, ⟨t.1.y, Finset.mem_erase.mpr ⟨t.1.hne.symm, Finset.mem_univ _⟩⟩,
          ⟨(⟨t.1.C₁, t.1.hx₁, t.1.hy₁⟩, ⟨t.1.C₂, t.1.hx₂, t.1.hy₂⟩), t.1.adj, t.2⟩⟩
        invFun := fun ⟨x, y, p⟩ ↦
          ⟨⟨x, p.1.1.1, y.1, p.1.2.1, p.2.1, p.1.1.2.1, p.1.2.2.1, p.1.1.2.2, p.1.2.2.2,
            (Finset.mem_erase.mp y.2).1.symm⟩, p.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_subtype]
    exact Finset.sum_coe_sort (Finset.univ.erase x) (fun y ↦
      #(Finset.univ.filter fun p : cubesThroughPair F x y × cubesThroughPair F x y ↦
        (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧ R x y p.1 p.2))
  have htot_edges_xy : ∀ (x y : Fin n → F), y ≠ x →
      #(Finset.univ.filter fun p : cubesThroughPair F x y × cubesThroughPair F x y ↦
        (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1) = NC2 * D2 := by
    intro x y hne
    let L : LinSubspace F (Fin n → F) 1 :=
      ⟨Submodule.span F {y - x}, finrank_span_singleton (sub_ne_zero.mpr hne)⟩
    let e1 : cubesThroughPair F x y ≃ {W : LinSubspace F (Fin n → F) 3 // L.carrier ≤ W.carrier} :=
      { toFun := fun C ↦
          ⟨affThroughEquivLin x 3 ⟨C.1, C.2.1⟩, by
            rw [affThroughEquivLin_carrier, Submodule.span_singleton_le_iff_mem]
            exact AffineSubspace.vsub_mem_direction C.2.2 C.2.1⟩
        invFun := fun W ↦
          let C := (affThroughEquivLin x 3).symm W.1
          ⟨C.1, C.2, by
            have hdir : C.1.carrier.direction = W.1.carrier := by
              rw [← affThroughEquivLin_carrier C]
              exact congrArg LinSubspace.carrier ((affThroughEquivLin x 3).apply_symm_apply W.1)
            rw [← AffineSubspace.mk'_eq C.2, AffineSubspace.mem_mk', vsub_eq_sub, hdir]
            exact W.2 (Submodule.subset_span (Set.mem_singleton _))⟩
        left_inv := fun C ↦ Subtype.ext <|
          congrArg (fun D : cubesThrough F x ↦ D.1)
            ((affThroughEquivLin x 3).symm_apply_apply ⟨C.1, C.2.1⟩)
        right_inv := fun W ↦ Subtype.ext <| (affThroughEquivLin x 3).apply_symm_apply W.1 }
    let eQ := e1.trans (linAboveEquivQuot (by omega : 1 ≤ 3) L)
    have hadj_iff : ∀ C₁ C₂ : cubesThroughPair F x y,
        (affineGrassmannGraph F (Fin n → F) 3 2).Adj C₁.1 C₂.1 ↔
          (grassmannGraph F ((Fin n → F) ⧸ L.carrier) 2 1).Adj (eQ C₁) (eQ C₂) := fun C₁ C₂ ↦ by
      rw [show (affineGrassmannGraph F (Fin n → F) 3 2).Adj C₁.1 C₂.1 ↔
            (grassmannGraph F (Fin n → F) 3 2).Adj (e1 C₁).1 (e1 C₂).1 from
            affineGrassmannGraph_through_adj_iff ⟨C₁.1, C₁.2.1⟩ ⟨C₂.1, C₂.2.1⟩]
      exact grassmannGraph_above_adj_iff (by omega : 1 ≤ 3) (by omega : 1 ≤ 2) L (e1 C₁) (e1 C₂)
    have hbij : #(Finset.univ.filter fun p : cubesThroughPair F x y × cubesThroughPair F x y ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1) =
        #(Finset.univ.filter fun p : LinSubspace F ((Fin n → F) ⧸ L.carrier) 2 ×
            LinSubspace F ((Fin n → F) ⧸ L.carrier) 2 ↦
          (grassmannGraph F ((Fin n → F) ⧸ L.carrier) 2 1).Adj p.1 p.2) := by
      refine Finset.card_bij (fun p _ ↦ (eQ p.1, eQ p.2))
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hadj_iff p.1 p.2).mp (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h ↦ Prod.ext (eQ.injective (congrArg Prod.fst h))
          (eQ.injective (congrArg Prod.snd h)))
        (fun p hp ↦ ⟨(eQ.symm p.1, eQ.symm p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hadj_iff _ _).mpr (by
            rw [eQ.apply_symm_apply, eQ.apply_symm_apply]
            exact (Finset.mem_filter.mp hp).2)⟩,
          Prod.ext (eQ.apply_symm_apply p.1) (eQ.apply_symm_apply p.2)⟩)
    have hdimQ : Module.finrank F ((Fin n → F) ⧸ L.carrier) = n - 1 := by
      have h1 := Submodule.finrank_quotient_add_finrank L.carrier
      rw [L.finrank_eq, Module.finrank_fin_fun] at h1; omega
    have hcardQ : Fintype.card (LinSubspace F ((Fin n → F) ⧸ L.carrier) 2) = NC2 :=
      card_linSubspace_eq_of_finrank_eq (by rw [hdimQ, Module.finrank_fin_fun]) 2
    rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
    have hdeg : ∀ W : LinSubspace F ((Fin n → F) ⧸ L.carrier) 2,
        (∑ W' : LinSubspace F ((Fin n → F) ⧸ L.carrier) 2,
          if (grassmannGraph F ((Fin n → F) ⧸ L.carrier) 2 1).Adj W W' then 1 else 0) = D2 :=
      fun W ↦ by
        rw [← Finset.card_filter]
        have hd := grassmannGraph_pred_degree (F := F) (V := (Fin n → F) ⧸ L.carrier) (k := 2)
          (by omega) (by rw [hdimQ]; omega) W
        rw [hdimQ, show n - 1 - 2 = n - 3 by omega] at hd
        exact hd
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, hcardQ, smul_eq_mul]
  have htot := hcount (fun _ _ _ _ ↦ True)
  simp only [and_true, Finset.filter_true, Finset.card_univ] at htot
  have htot_val : Fintype.card (ValidTuple F n) = q ^ n * (q ^ n - 1) * (NC2 * D2) := by
    rw [htot]
    have hinner : ∀ x : Fin n → F,
        ∑ y ∈ Finset.univ.erase x,
          #(Finset.univ.filter fun p : cubesThroughPair F x y × cubesThroughPair F x y ↦
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1) =
        (q ^ n - 1) * (NC2 * D2) := fun x ↦ by
      rw [Finset.sum_congr rfl fun y hy ↦ htot_edges_xy x y (Finset.mem_erase.mp hy).1,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_congr rfl fun x _ ↦ hinner x, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, smul_eq_mul, mul_assoc]
  dsimp only
  rw [distDProb_eq, hcount Q, htot_val]
  have hrew : (∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x,
        (#(Finset.univ.filter fun p : cubesThroughPair F x y × cubesThroughPair F x y ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧ Q x y p.1 p.2) : ℝ) /
        ((Fintype.card (cubesThroughPair F x y) : ℝ) * (D2 : ℝ))) =
      (∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x,
        (#(Finset.univ.filter fun p : cubesThroughPair F x y × cubesThroughPair F x y ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧ Q x y p.1 p.2) : ℝ)) /
        ((NC2 : ℝ) * (D2 : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [hcard_xy x y (Finset.mem_erase.mp hy).1]
  rw [hrew, div_div, mul_comm ((NC2 : ℝ) * (D2 : ℝ))]
  push_cast
  convert rfl

end Papers.arxiv_2211_09341
