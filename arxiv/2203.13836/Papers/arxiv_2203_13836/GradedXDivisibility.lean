module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Doyle, "Let's reinvent
   subtraction", arXiv:2203.13836, https://arxiv.org/abs/2203.13836. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2203_13836.ExtremeDivision
public import Papers.arxiv_2203_13836.Subtraction

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Iterate
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Linear-Graded X-Divisibility Termination

Formalizes degree preservation and the general linear-graded termination theorem for extreme
division (`xdiv`) underlying Section 5 and Section 6 of Peter G. Doyle, *Let's reinvent
subtraction* (`arXiv:2203.13836`).

## Main declarations

- `Papers.arxiv_2203_13836.xdivF_deg_eq`, `Papers.arxiv_2203_13836.xdivG_deg_eq`:
  degree preservation along `XDivF` and `XDivG` whenever `F` and `G` preserve total degree.
- `Papers.arxiv_2203_13836.isXDivisible_of_graded`: if `A, B, C` are finite types graded into
  a cancellative `AddCommMonoid D`, `F : A × C ≃ B × C` and `G : B × C ≃ A × C` preserve total
  degree, and `ω ∈ C` strictly maximizes an additive map `ℓ : D →+ ℝ` on `C`, then `(F, G)` is
  X-divisible for `ω` via inductive bijection subtraction.

## Source correspondence

- `lrs.tex:581-589` (Section 5, inductive termination under linear grading):
  `xdivF_deg_eq`, `xdivG_deg_eq`, `isXDivisible_of_graded`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_13836

section GradedXDivisibility

mutual
  /-- Degree preservation along `XDivF` when `F, G` match degrees. -/
  theorem xdivF_deg_eq {A B C D : Type*} [AddCommMonoid D] [IsCancelAdd D]
      {degA : A → D} {degB : B → D} {degC : C → D}
      {F : A × C ≃ B × C} {G : B × C ≃ A × C} {ω : C}
      (hF : ∀ a c, degB (F (a, c)).1 + degC (F (a, c)).2 = degA a + degC c)
      (hG : ∀ b c, degA (G (b, c)).1 + degC (G (b, c)).2 = degB b + degC c) :
      ∀ {a : A} {b : B}, XDivF F G ω a b → degA a = degB b
    | a, _, .intro hw => by
      have hwdeg := xdivWhileF_deg_eq hF hG hw
      rw [hF a ω] at hwdeg
      exact add_right_cancel hwdeg

  /-- Degree preservation along `XDivG` when `F, G` match degrees. -/
  theorem xdivG_deg_eq {A B C D : Type*} [AddCommMonoid D] [IsCancelAdd D]
      {degA : A → D} {degB : B → D} {degC : C → D}
      {F : A × C ≃ B × C} {G : B × C ≃ A × C} {ω : C}
      (hF : ∀ a c, degB (F (a, c)).1 + degC (F (a, c)).2 = degA a + degC c)
      (hG : ∀ b c, degA (G (b, c)).1 + degC (G (b, c)).2 = degB b + degC c) :
      ∀ {b : B} {a : A}, XDivG F G ω b a → degB b = degA a
    | b, _, .intro hw => by
      have hwdeg := xdivWhileG_deg_eq hF hG hw
      rw [hG b ω] at hwdeg
      exact add_right_cancel hwdeg

  private theorem xdivWhileF_deg_eq {A B C D : Type*} [AddCommMonoid D] [IsCancelAdd D]
      {degA : A → D} {degB : B → D} {degC : C → D}
      {F : A × C ≃ B × C} {G : B × C ≃ A × C} {ω : C}
      (hF : ∀ a c, degB (F (a, c)).1 + degC (F (a, c)).2 = degA a + degC c)
      (hG : ∀ b c, degA (G (b, c)).1 + degC (G (b, c)).2 = degB b + degC c) :
      ∀ {p : B × C} {b : B}, XDivWhileF F G ω p b →
        degB p.1 + degC p.2 = degB b + degC ω
    | _, _, .stop _ => rfl
    | _, _, .step (y := y) (z := z) (x' := x') _ hg hw' => by
      have hd1 : degB y = degA x' := xdivG_deg_eq hF hG hg
      have hd2 := xdivWhileF_deg_eq hF hG hw'
      rw [hF x' z] at hd2
      rw [hd1]
      exact hd2

  private theorem xdivWhileG_deg_eq {A B C D : Type*} [AddCommMonoid D] [IsCancelAdd D]
      {degA : A → D} {degB : B → D} {degC : C → D}
      {F : A × C ≃ B × C} {G : B × C ≃ A × C} {ω : C}
      (hF : ∀ a c, degB (F (a, c)).1 + degC (F (a, c)).2 = degA a + degC c)
      (hG : ∀ b c, degA (G (b, c)).1 + degC (G (b, c)).2 = degB b + degC c) :
      ∀ {p : A × C} {a : A}, XDivWhileG F G ω p a →
        degA p.1 + degC p.2 = degA a + degC ω
    | _, _, .stop _ => rfl
    | _, _, .step (y := y) (z := z) (x' := x') _ hf hw' => by
      have hd1 : degA y = degB x' := xdivF_deg_eq hF hG hf
      have hd2 := xdivWhileG_deg_eq hF hG hw'
      rw [hG x' z] at hd2
      rw [hd1]
      exact hd2
end

private noncomputable def fiberSplitProd {X C D : Type*} [AddCommMonoid D] [IsCancelAdd D]
    (degX : X → D) (degC : C → D) (ω : C) (α : D) :
    { p : X × C // degX p.1 + degC p.2 = α + degC ω } ≃
      { x : X // degX x = α } ⊕
        { p : X × C // degX p.1 + degC p.2 = α + degC ω ∧ p.2 ≠ ω } := by
  classical
  refine
    { toFun := fun ⟨⟨x, c⟩, hp⟩ ↦ if hc : c = ω then
          Sum.inl ⟨x, add_right_cancel (b := degC ω) (by dsimp only at hp; rwa [hc] at hp)⟩
        else
          Sum.inr ⟨⟨x, c⟩, hp, hc⟩
      invFun := fun
        | Sum.inl ⟨x, hx⟩ => ⟨(x, ω), by rw [hx]⟩
        | Sum.inr ⟨p, hp, _⟩ => ⟨p, hp⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨⟨x, c⟩, hp⟩
    dsimp only
    split_ifs with hc
    · subst hc; rfl
    · rfl
  · rintro (⟨x, hx⟩ | ⟨⟨x, c⟩, hp, hc⟩)
    · simp
    · simp [hc]

private lemma match_fiberSplitProd_eq {X C D : Type*} [AddCommMonoid D] [IsCancelAdd D]
    {degX : X → D} {degC : C → D} {ω : C} {α : D}
    (p : { p : X × C // degX p.1 + degC p.2 = α + degC ω }) :
    (match fiberSplitProd degX degC ω α p with
      | Sum.inl x => (x.1, ω)
      | Sum.inr p' => p'.1) = p.1 := by
  rcases p with ⟨⟨x, c⟩, hp⟩
  dsimp only [fiberSplitProd]
  simp only [Equiv.coe_fn_mk]
  split_ifs with hc
  · simp [hc]
  · rfl

private noncomputable def fiberProdEquiv {X Y C D : Type*} [AddCommMonoid D]
    {degX : X → D} {degY : Y → D} {degC : C → D} {ω : C} {α : D}
    (H : X × C ≃ Y × C)
    (hH : ∀ x c, degY (H (x, c)).1 + degC (H (x, c)).2 = degX x + degC c) :
    { p : X × C // degX p.1 + degC p.2 = α + degC ω } ≃
      { q : Y × C // degY q.1 + degC q.2 = α + degC ω } where
  toFun := fun ⟨p, hp⟩ ↦ ⟨H p, by rw [← hp]; exact hH p.1 p.2⟩
  invFun := fun ⟨q, hq⟩ ↦ ⟨H.symm q, by
    have h := hH (H.symm q).1 (H.symm q).2
    rw [Prod.mk.eta, H.apply_symm_apply] at h
    exact h.symm.trans hq⟩
  left_inv := fun ⟨p, _⟩ ↦ by simp
  right_inv := fun ⟨q, _⟩ ↦ by simp

private noncomputable def fiberProdSplitEquiv {X Y C D : Type*} [AddCommMonoid D] [IsCancelAdd D]
    (degX : X → D) (degY : Y → D) (degC : C → D) (ω : C) (α : D)
    (H : X × C ≃ Y × C)
    (hH : ∀ x c, degY (H (x, c)).1 + degC (H (x, c)).2 = degX x + degC c) :
    { x : X // degX x = α } ⊕
        { p : X × C // degX p.1 + degC p.2 = α + degC ω ∧ p.2 ≠ ω } ≃
      { y : Y // degY y = α } ⊕
        { q : Y × C // degY q.1 + degC q.2 = α + degC ω ∧ q.2 ≠ ω } :=
  (fiberSplitProd degX degC ω α).symm.trans
    ((fiberProdEquiv H hH).trans (fiberSplitProd degY degC ω α))

private lemma match_fiberProdSplitEquiv_inl {X Y C D : Type*} [AddCommMonoid D] [IsCancelAdd D]
    (degX : X → D) (degY : Y → D) (degC : C → D) (ω : C) (α : D)
    (H : X × C ≃ Y × C)
    (hH : ∀ x c, degY (H (x, c)).1 + degC (H (x, c)).2 = degX x + degC c)
    (x : { x : X // degX x = α }) :
    (match fiberProdSplitEquiv degX degY degC ω α H hH (Sum.inl x) with
      | Sum.inl y => (y.1, ω)
      | Sum.inr q => q.1) = H (x.1, ω) := by
  dsimp only [fiberProdSplitEquiv, Equiv.trans_apply]
  rw [match_fiberSplitProd_eq]
  rfl

private lemma match_fiberProdSplitEquiv_inr {X Y C D : Type*} [AddCommMonoid D] [IsCancelAdd D]
    (degX : X → D) (degY : Y → D) (degC : C → D) (ω : C) (α : D)
    (H : X × C ≃ Y × C)
    (hH : ∀ x c, degY (H (x, c)).1 + degC (H (x, c)).2 = degX x + degC c)
    (p : { p : X × C // degX p.1 + degC p.2 = α + degC ω ∧ p.2 ≠ ω }) :
    (match fiberProdSplitEquiv degX degY degC ω α H hH (Sum.inr p) with
      | Sum.inl y => (y.1, ω)
      | Sum.inr q => q.1) = H p.1 := by
  dsimp only [fiberProdSplitEquiv, Equiv.trans_apply]
  rw [match_fiberSplitProd_eq]
  rfl

private lemma subStep_reaches_xdivWhileF {A B C D : Type*} [AddCommMonoid D] [IsCancelAdd D]
    {degA : A → D} {degB : B → D} {degC : C → D}
    {F : A × C ≃ B × C} {G : B × C ≃ A × C} {ω : C} {α : D}
    (hF : ∀ a c, degB (F (a, c)).1 + degC (F (a, c)).2 = degA a + degC c)
    (eG : { q : B × C // degB q.1 + degC q.2 = α + degC ω ∧ q.2 ≠ ω } ≃
      { p : A × C // degA p.1 + degC p.2 = α + degC ω ∧ p.2 ≠ ω })
    (heG : ∀ q, (eG q).1.2 = q.1.2 ∧ XDivG F G ω q.1.1 (eG q).1.1) :
    ∀ (m : ℕ) (y : { b : B // degB b = α } ⊕
        { q : B × C // degB q.1 + degC q.2 = α + degC ω ∧ q.2 ≠ ω })
      (b : { b : B // degB b = α }),
      (subStep (fiberProdSplitEquiv degA degB degC ω α F hF) eG.symm)^[m] y = Sum.inl b →
        XDivWhileF F G ω
          (match y with
            | Sum.inl b₀ => (b₀.1, ω)
            | Sum.inr q => q.1)
          b.1 := by
  intro m
  induction m with
  | zero =>
    intro y b hy
    rw [Function.iterate_zero_apply] at hy
    cases y with
    | inl b₀ => cases hy; exact XDivWhileF.stop b.1
    | inr q => cases hy
  | succ m ih =>
    intro y b hy
    rw [Function.iterate_succ_apply] at hy
    cases y with
    | inl b₀ =>
      rw [subStep_inl, subStep_iterate_inl] at hy
      cases hy
      exact XDivWhileF.stop b.1
    | inr q =>
      rw [subStep_inr, Equiv.symm_symm] at hy
      obtain ⟨hz, hg⟩ := heG q
      have hw' := ih (fiberProdSplitEquiv degA degB degC ω α F hF (Sum.inr (eG q))) b hy
      rw [match_fiberProdSplitEquiv_inr] at hw'
      have hpair : (eG q).1 = ((eG q).1.1, q.1.2) := Prod.ext rfl hz
      rw [hpair] at hw'
      exact XDivWhileF.step q.2.2 hg hw'

private lemma subStep_reaches_xdivWhileG {A B C D : Type*} [AddCommMonoid D] [IsCancelAdd D]
    {degA : A → D} {degB : B → D} {degC : C → D}
    {F : A × C ≃ B × C} {G : B × C ≃ A × C} {ω : C} {α : D}
    (hG : ∀ b c, degA (G (b, c)).1 + degC (G (b, c)).2 = degB b + degC c)
    (eF : { p : A × C // degA p.1 + degC p.2 = α + degC ω ∧ p.2 ≠ ω } ≃
      { q : B × C // degB q.1 + degC q.2 = α + degC ω ∧ q.2 ≠ ω })
    (heF : ∀ p, (eF p).1.2 = p.1.2 ∧ XDivF F G ω p.1.1 (eF p).1.1) :
    ∀ (m : ℕ) (x : { a : A // degA a = α } ⊕
        { p : A × C // degA p.1 + degC p.2 = α + degC ω ∧ p.2 ≠ ω })
      (a : { a : A // degA a = α }),
      (subStep (fiberProdSplitEquiv degB degA degC ω α G hG) eF.symm)^[m] x = Sum.inl a →
        XDivWhileG F G ω
          (match x with
            | Sum.inl a₀ => (a₀.1, ω)
            | Sum.inr p => p.1)
          a.1 := by
  intro m
  induction m with
  | zero =>
    intro x a hx
    rw [Function.iterate_zero_apply] at hx
    cases x with
    | inl a₀ => cases hx; exact XDivWhileG.stop a.1
    | inr p => cases hx
  | succ m ih =>
    intro x a hx
    rw [Function.iterate_succ_apply] at hx
    cases x with
    | inl a₀ =>
      rw [subStep_inl, subStep_iterate_inl] at hx
      cases hx
      exact XDivWhileG.stop a.1
    | inr p =>
      rw [subStep_inr, Equiv.symm_symm] at hx
      obtain ⟨hz, hf⟩ := heF p
      have hw' := ih (fiberProdSplitEquiv degB degA degC ω α G hG (Sum.inr (eF p))) a hx
      rw [match_fiberProdSplitEquiv_inr] at hw'
      have hpair : (eF p).1 = ((eF p).1.1, p.1.2) := Prod.ext rfl hz
      rw [hpair] at hw'
      exact XDivWhileG.step p.2.2 hf hw'

private lemma rank_lt_of_lt (L : Finset ℝ) {r s : ℝ} (hs : s ∈ L) (hrs : r < s) :
    (L.filter (fun t ↦ s < t)).card < (L.filter (fun t ↦ r < t)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨s, Finset.mem_filter.mpr ⟨hs, hrs⟩, ?_⟩
    simp
  · intro t ht
    rw [Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, lt_trans hrs ht.2⟩

private lemma linear_lt_of_fiber {D C : Type*} [AddCommMonoid D] {degX : C → D} {ω c : C}
    (ℓ : D →+ ℝ) (hω : ∀ c' : C, c' ≠ ω → ℓ (degX c') < ℓ (degX ω))
    {α β : D} (hdeg : β + degX c = α + degX ω) (hc : c ≠ ω) :
    ℓ α < ℓ β := by
  have heq : ℓ β + ℓ (degX c) = ℓ α + ℓ (degX ω) := by
    rw [← ℓ.map_add, ← ℓ.map_add, hdeg]
  linarith [hω c hc]

private noncomputable def fiberProdRemEquiv {X Y C D : Type*} [AddCommMonoid D]
    {degX : X → D} {degY : Y → D} {degC : C → D} {ω : C} {α : D} {Q : D → Prop}
    (hX : ∀ p : { p : X × C // degX p.1 + degC p.2 = α + degC ω ∧ p.2 ≠ ω }, Q (degX p.1.1))
    (hY : ∀ q : { q : Y × C // degY q.1 + degC q.2 = α + degC ω ∧ q.2 ≠ ω }, Q (degY q.1.1))
    (e : ∀ β : Subtype Q, { x : X // degX x = β.1 } ≃ { y : Y // degY y = β.1 }) :
    { p : X × C // degX p.1 + degC p.2 = α + degC ω ∧ p.2 ≠ ω } ≃
      { q : Y × C // degY q.1 + degC q.2 = α + degC ω ∧ q.2 ≠ ω } where
  toFun p :=
    let y := e ⟨degX p.1.1, hX p⟩ ⟨p.1.1, rfl⟩
    ⟨(y.1, p.1.2), by
      have hy : degY y.1 = degX p.1.1 := y.2
      rw [hy]
      exact p.2.1, p.2.2⟩
  invFun q :=
    let x := (e ⟨degY q.1.1, hY q⟩).symm ⟨q.1.1, rfl⟩
    ⟨(x.1, q.1.2), by
      have hx : degX x.1 = degY q.1.1 := x.2
      rw [hx]
      exact q.2.1, q.2.2⟩
  left_inv p := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    set β := degX p.1.1
    set y := e ⟨β, hX p⟩ ⟨p.1.1, rfl⟩
    have key : ∀ {γ : D} (hγ : Q γ) (y' : Y) (hy' : degY y' = γ) (hγβ : γ = β),
        ((e ⟨γ, hγ⟩).symm ⟨y', hy'⟩).1 = ((e ⟨β, hX p⟩).symm ⟨y', hy'.trans hγβ⟩).1 := by
      rintro γ hγ y' hy' rfl
      rfl
    exact (key _ y.1 rfl y.2).trans
      (congrArg Subtype.val ((e ⟨β, hX p⟩).symm_apply_apply ⟨p.1.1, rfl⟩))
  right_inv q := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    set β := degY q.1.1
    set x := (e ⟨β, hY q⟩).symm ⟨q.1.1, rfl⟩
    have key : ∀ {γ : D} (hγ : Q γ) (x' : X) (hx' : degX x' = γ) (hγβ : γ = β),
        (e ⟨γ, hγ⟩ ⟨x', hx'⟩).1 = (e ⟨β, hY q⟩ ⟨x', hx'.trans hγβ⟩).1 := by
      rintro γ hγ x' hx' rfl
      rfl
    exact (key _ x.1 rfl x.2).trans
      (congrArg Subtype.val ((e ⟨β, hY q⟩).apply_symm_apply ⟨q.1.1, rfl⟩))

/-- Fiberwise bijections `f_β` and `g_β` computing `XDivF` and `XDivG` on every degree fiber
under a strict linear maximum `ω ∈ C`. -/
private lemma graded_fiber_equivs {A B C D : Type*} [Finite A] [Finite B] [Finite C]
    [AddCommMonoid D] [IsCancelAdd D] (degA : A → D) (degB : B → D) (degC : C → D)
    (F : A × C ≃ B × C) (G : B × C ≃ A × C) (ω : C)
    (hF : ∀ a c, degB (F (a, c)).1 + degC (F (a, c)).2 = degA a + degC c)
    (hG : ∀ b c, degA (G (b, c)).1 + degC (G (b, c)).2 = degB b + degC c)
    (ℓ : D →+ ℝ) (hω : ∀ c : C, c ≠ ω → ℓ (degC c) < ℓ (degC ω)) :
    ∀ β : D, ((∃ a : A, degA a = β) ∨ (∃ b : B, degB b = β)) →
      (∃ fβ : { a : A // degA a = β } ≃ { b : B // degB b = β },
        ∀ a, XDivF F G ω a.1 (fβ a).1) ∧
      (∃ gβ : { b : B // degB b = β } ≃ { a : A // degA a = β },
        ∀ b, XDivG F G ω b.1 (gβ b).1) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  let L : Finset ℝ :=
    (Finset.univ : Finset A).image (fun a ↦ ℓ (degA a)) ∪
    (Finset.univ : Finset B).image (fun b ↦ ℓ (degB b))
  let rank : ℝ → ℕ := fun r ↦ (L.filter (fun t ↦ r < t)).card
  let HasRep : D → Prop := fun β ↦ (∃ a : A, degA a = β) ∨ (∃ b : B, degB b = β)
  let P : ℕ → Prop := fun k ↦
    ∀ β : D, HasRep β → rank (ℓ β) ≤ k →
      (∃ fβ : { a : A // degA a = β } ≃ { b : B // degB b = β },
        ∀ a, XDivF F G ω a.1 (fβ a).1) ∧
      (∃ gβ : { b : B // degB b = β } ≃ { a : A // degA a = β },
        ∀ b, XDivG F G ω b.1 (gβ b).1)
  have hHasRep_mem_L : ∀ {β : D}, HasRep β → ℓ β ∈ L := by
    rintro β (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))
  have hP : ∀ k : ℕ, P k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro α _ hαk
      let Q : D → Prop := fun β ↦ HasRep β ∧ ℓ α < ℓ β
      have hQ_lt : ∀ {β : D}, Q β → rank (ℓ β) < k := fun hQ ↦
        lt_of_lt_of_le (rank_lt_of_lt L (hHasRep_mem_L hQ.1) hQ.2) hαk
      let fOn (β : Subtype Q) : { a : A // degA a = β.1 } ≃ { b : B // degB b = β.1 } :=
        Classical.choose (ih (rank (ℓ β.1)) (hQ_lt β.2) β.1 β.2.1 le_rfl).1
      have hfOn : ∀ (β : Subtype Q) (a : { a : A // degA a = β.1 }),
          XDivF F G ω a.1 (fOn β a).1 :=
        fun β ↦ Classical.choose_spec (ih (rank (ℓ β.1)) (hQ_lt β.2) β.1 β.2.1 le_rfl).1
      let gOn (β : Subtype Q) : { b : B // degB b = β.1 } ≃ { a : A // degA a = β.1 } :=
        Classical.choose (ih (rank (ℓ β.1)) (hQ_lt β.2) β.1 β.2.1 le_rfl).2
      have hgOn : ∀ (β : Subtype Q) (b : { b : B // degB b = β.1 }),
          XDivG F G ω b.1 (gOn β b).1 :=
        fun β ↦ Classical.choose_spec (ih (rank (ℓ β.1)) (hQ_lt β.2) β.1 β.2.1 le_rfl).2
      let Arem := { p : A × C // degA p.1 + degC p.2 = α + degC ω ∧ p.2 ≠ ω }
      let Brem := { q : B × C // degB q.1 + degC q.2 = α + degC ω ∧ q.2 ≠ ω }
      have hQ_B : ∀ q : Brem, Q (degB q.1.1) := fun q ↦
        ⟨Or.inr ⟨q.1.1, rfl⟩, linear_lt_of_fiber ℓ hω q.2.1 q.2.2⟩
      have hQ_A : ∀ p : Arem, Q (degA p.1.1) := fun p ↦
        ⟨Or.inl ⟨p.1.1, rfl⟩, linear_lt_of_fiber ℓ hω p.2.1 p.2.2⟩
      let eG : Brem ≃ Arem := fiberProdRemEquiv hQ_B hQ_A gOn
      have heG : ∀ q : Brem, (eG q).1.2 = q.1.2 ∧ XDivG F G ω q.1.1 (eG q).1.1 :=
        fun q ↦ ⟨rfl, hgOn ⟨degB q.1.1, hQ_B q⟩ ⟨q.1.1, rfl⟩⟩
      let eF : Arem ≃ Brem := fiberProdRemEquiv hQ_A hQ_B fOn
      have heF : ∀ p : Arem, (eF p).1.2 = p.1.2 ∧ XDivF F G ω p.1.1 (eF p).1.1 :=
        fun p ↦ ⟨rfl, hfOn ⟨degA p.1.1, hQ_A p⟩ ⟨p.1.1, rfl⟩⟩
      let Fsplit := fiberProdSplitEquiv degA degB degC ω α F hF
      let Gsplit := fiberProdSplitEquiv degB degA degC ω α G hG
      let _ : Finite Arem := Subtype.finite
      let _ : Finite Brem := Subtype.finite
      let fα : { a : A // degA a = α } ≃ { b : B // degB b = α } := sdiff Fsplit eG.symm
      let gα : { b : B // degB b = α } ≃ { a : A // degA a = α } := sdiff Gsplit eF.symm
      refine ⟨⟨fα, ?_⟩, ⟨gα, ?_⟩⟩
      · intro a
        have hmem := sdiff_mem_subPFun Fsplit eG.symm a
        obtain ⟨m, hm⟩ := mem_subPFun_iff.mp hmem
        have hw := subStep_reaches_xdivWhileF hF eG heG m (Fsplit (Sum.inl a)) (fα a) hm
        rw [match_fiberProdSplitEquiv_inl] at hw
        exact XDivF.intro hw
      · intro b
        have hmem := sdiff_mem_subPFun Gsplit eF.symm b
        obtain ⟨m, hm⟩ := mem_subPFun_iff.mp hmem
        have hw := subStep_reaches_xdivWhileG hG eF heF m (Gsplit (Sum.inl b)) (gα b) hm
        rw [match_fiberProdSplitEquiv_inl] at hw
        exact XDivG.intro hw
  intro β hβ
  exact hP (rank (ℓ β)) β hβ le_rfl

/-- **Linear-graded X-divisibility theorem** (underlying the proof of Proposition: Extreme
division, `lrs.tex:581-589`):
if `A, B, C` are finite types graded into a cancellative `AddCommMonoid D`, `F : A × C ≃ B × C`
and `G : B × C ≃ A × C` preserve total degree, and `ω ∈ C` strictly maximizes an additive map
`ℓ : D →+ ℝ` on `C`, then `(F, G)` is X-divisible for `ω`. -/
theorem isXDivisible_of_graded {A B C D : Type*} [Finite A] [Finite B] [Finite C]
    [AddCommMonoid D] [IsCancelAdd D] (degA : A → D) (degB : B → D) (degC : C → D)
    (F : A × C ≃ B × C) (G : B × C ≃ A × C) (ω : C)
    (hF : ∀ a c, degB (F (a, c)).1 + degC (F (a, c)).2 = degA a + degC c)
    (hG : ∀ b c, degA (G (b, c)).1 + degC (G (b, c)).2 = degB b + degC c)
    (ℓ : D →+ ℝ) (hω : ∀ c : C, c ≠ ω → ℓ (degC c) < ℓ (degC ω)) :
    IsXDivisible F G ω := by
  have hfib := graded_fiber_equivs degA degB degC F G ω hF hG ℓ hω
  rw [isXDivisible_iff]
  refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨fβ, hfβ⟩ := (hfib (degA a) (Or.inl ⟨a, rfl⟩)).1
    exact ⟨(fβ ⟨a, rfl⟩).1, hfβ ⟨a, rfl⟩⟩
  · obtain ⟨gβ, hgβ⟩ := (hfib (degB b) (Or.inr ⟨b, rfl⟩)).2
    exact ⟨(gβ ⟨b, rfl⟩).1, hgβ ⟨b, rfl⟩⟩

/-- Even when `G ≠ F.symm`, under the linear-graded hypotheses of `isXDivisible_of_graded`, both
components `f = xdivF F G ω` and `g = xdivG F G ω` of `xdiv((F, G), ω)` are total degree-preserving
bijections `A ≃ B` and `B ≃ A`. -/
theorem exists_xdiv_bijections_of_graded {A B C D : Type*} [Finite A] [Finite B] [Finite C]
    [AddCommMonoid D] [IsCancelAdd D] (degA : A → D) (degB : B → D) (degC : C → D)
    (F : A × C ≃ B × C) (G : B × C ≃ A × C) (ω : C)
    (hF : ∀ a c, degB (F (a, c)).1 + degC (F (a, c)).2 = degA a + degC c)
    (hG : ∀ b c, degA (G (b, c)).1 + degC (G (b, c)).2 = degB b + degC c)
    (ℓ : D →+ ℝ) (hω : ∀ c : C, c ≠ ω → ℓ (degC c) < ℓ (degC ω)) :
    ∃ (f : A ≃ B) (g : B ≃ A),
      (∀ a : A, f a ∈ xdivF F G ω a ∧ degB (f a) = degA a) ∧
      (∀ b : B, g b ∈ xdivG F G ω b ∧ degA (g b) = degB b) := by
  have hfib := graded_fiber_equivs degA degB degC F G ω hF hG ℓ hω
  have hdiv := isXDivisible_of_graded degA degB degC F G ω hF hG ℓ hω
  let fFun : A → B := fun a ↦ (xdivF F G ω a).get (Set.eq_univ_iff_forall.mp hdiv.1 a)
  let gFun : B → A := fun b ↦ (xdivG F G ω b).get (Set.eq_univ_iff_forall.mp hdiv.2 b)
  have hf_mem : ∀ a, XDivF F G ω a (fFun a) := fun a ↦
    mem_xdivF_iff.mp (Part.get_mem (Set.eq_univ_iff_forall.mp hdiv.1 a))
  have hg_mem : ∀ b, XDivG F G ω b (gFun b) := fun b ↦
    mem_xdivG_iff.mp (Part.get_mem (Set.eq_univ_iff_forall.mp hdiv.2 b))
  have hf_bij : Function.Bijective fFun := by
    refine ⟨fun a₁ a₂ heq ↦ ?_, fun b ↦ ?_⟩
    · have hd₁ : degA a₁ = degB (fFun a₁) := xdivF_deg_eq hF hG (hf_mem a₁)
      have hd₂ : degA a₂ = degB (fFun a₁) := heq ▸ xdivF_deg_eq hF hG (hf_mem a₂)
      obtain ⟨fβ, hfβ⟩ := (hfib (degB (fFun a₁)) (Or.inl ⟨a₁, hd₁⟩)).1
      have h₁ : (fβ ⟨a₁, hd₁⟩).1 = fFun a₁ := xdivF_unique (hfβ ⟨a₁, hd₁⟩) (hf_mem a₁)
      have h₂ : (fβ ⟨a₂, hd₂⟩).1 = fFun a₁ :=
        (xdivF_unique (hfβ ⟨a₂, hd₂⟩) (hf_mem a₂)).trans heq.symm
      have hsub : fβ ⟨a₁, hd₁⟩ = fβ ⟨a₂, hd₂⟩ := Subtype.ext (h₁.trans h₂.symm)
      exact congrArg Subtype.val (fβ.injective hsub)
    · obtain ⟨fβ, hfβ⟩ := (hfib (degB b) (Or.inr ⟨b, rfl⟩)).1
      let a := fβ.symm ⟨b, rfl⟩
      have hx : XDivF F G ω a.1 b := by
        have h1 := hfβ a
        rw [fβ.apply_symm_apply] at h1
        exact h1
      exact ⟨a.1, xdivF_unique (hf_mem a.1) hx⟩
  have hg_bij : Function.Bijective gFun := by
    refine ⟨fun b₁ b₂ heq ↦ ?_, fun a ↦ ?_⟩
    · have hd₁ : degB b₁ = degA (gFun b₁) := xdivG_deg_eq hF hG (hg_mem b₁)
      have hd₂ : degB b₂ = degA (gFun b₁) := heq ▸ xdivG_deg_eq hF hG (hg_mem b₂)
      obtain ⟨gβ, hgβ⟩ := (hfib (degA (gFun b₁)) (Or.inr ⟨b₁, hd₁⟩)).2
      have h₁ : (gβ ⟨b₁, hd₁⟩).1 = gFun b₁ := xdivG_unique (hgβ ⟨b₁, hd₁⟩) (hg_mem b₁)
      have h₂ : (gβ ⟨b₂, hd₂⟩).1 = gFun b₁ :=
        (xdivG_unique (hgβ ⟨b₂, hd₂⟩) (hg_mem b₂)).trans heq.symm
      have hsub : gβ ⟨b₁, hd₁⟩ = gβ ⟨b₂, hd₂⟩ := Subtype.ext (h₁.trans h₂.symm)
      exact congrArg Subtype.val (gβ.injective hsub)
    · obtain ⟨gβ, hgβ⟩ := (hfib (degA a) (Or.inl ⟨a, rfl⟩)).2
      let b := gβ.symm ⟨a, rfl⟩
      have hx : XDivG F G ω b.1 a := by
        have h1 := hgβ b
        rw [gβ.apply_symm_apply] at h1
        exact h1
      exact ⟨b.1, xdivG_unique (hg_mem b.1) hx⟩
  refine ⟨Equiv.ofBijective fFun hf_bij, Equiv.ofBijective gFun hg_bij,
    fun a ↦ ⟨mem_xdivF_iff.mpr (hf_mem a), (xdivF_deg_eq hF hG (hf_mem a)).symm⟩,
    fun b ↦ ⟨mem_xdivG_iff.mpr (hg_mem b), (xdivG_deg_eq hF hG (hg_mem b)).symm⟩⟩

end GradedXDivisibility

section Witness

/-- Concrete graded extreme-division witness on `Fin 2` where `ω = 1` uniquely maximizes the
natural grading `Fin.val`. -/
example :
    let F : Fin 2 × Fin 2 ≃ Fin 2 × Fin 2 := Equiv.swap (0, 1) (1, 0)
    IsXDivisible F F.symm (1 : Fin 2) ∧
      (xdivEval F F.symm 1 3).1 0 = some 0 ∧ (xdivEval F F.symm 1 3).1 1 = some 1 := by
  intro F
  let ℓ : ℕ →+ ℝ := ⟨⟨(Nat.cast : ℕ → ℝ), Nat.cast_zero⟩, Nat.cast_add⟩
  refine ⟨?_, ?_, ?_⟩
  · refine isXDivisible_of_graded Fin.val Fin.val Fin.val F F.symm (1 : Fin 2) ?_ ?_ ℓ
      (fun c hc ↦ ?_)
    · intro a c
      fin_cases a <;> fin_cases c <;> decide
    · intro b c
      fin_cases b <;> fin_cases c <;> decide
    · fin_cases c
      · norm_num [ℓ]
      · exact absurd rfl hc
  · decide
  · decide

end Witness

end Papers.arxiv_2203_13836
