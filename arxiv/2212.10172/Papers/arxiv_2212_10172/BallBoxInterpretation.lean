module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaul Zemel, "On Higher Partial Derivatives
   of Implicit Functions and their Combinatorics", arXiv:2212.10172,
   https://arxiv.org/abs/2212.10172. Original paper copyright (c) 2022 Shaul Zemel, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10172.PartitionIndex
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Ball-in-Identical-Boxes Interpretation

This module formalizes the combinatorial ball-in-identical-boxes interpretation of the
coefficients `C_α` from Section 3 (Definition 13) of Shaul Zemel's paper "On Higher Partial
Derivatives of Implicit Functions and their Combinatorics" (`arXiv:2212.10172v1`):

- `MarkedBall`, `ballColor`, `boxType`, and `BallBoxProfile` modeling partitions of `h - 1`
  marked red balls and `I i` marked balls of each color `i` into identical non-empty boxes
  matching a multiplicity profile `m`.
- Finiteness `finite_ballBoxProfile` and `Fintype` instance `instFintypeBallBoxProfile`.
- Exact cardinality formula `combCoeffNat_eq_card_ballBoxProfile`:
  `Fintype.card (BallBoxProfile I h m) = combCoeffNat m` for `m ∈ A_{I, h}`.

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2212_10172

open scoped BigOperators
open Finset MultiIndex

public section

/-! ### Combinatorial Ball-in-Identical-Boxes Interpretation (Definition 13) -/

/-- The finite set of marked balls consisting of `h - 1` marked red balls and `I i` marked balls
of each color `i : Fin N`. -/
abbrev MarkedBall {N : ℕ} (I : MultiIndex N) (h : ℕ) : Type :=
  Fin (h - 1) ⊕ (Σ i : Fin N, Fin (I i))

/-- Color tag of a marked ball: `none` for red balls and `some i` for balls of color `i`. -/
def ballColor {N : ℕ} {I : MultiIndex N} {h : ℕ} : MarkedBall I h → Option (Fin N)
  | Sum.inl _ => none
  | Sum.inr ⟨i, _⟩ => some i

/-- Evaluation of `ballColor` on a red ball. -/
@[simp] theorem ballColor_inl {N : ℕ} {I : MultiIndex N} {h : ℕ} (x : Fin (h - 1)) :
    ballColor (I := I) (h := h) (Sum.inl x) = none := by rfl

/-- Evaluation of `ballColor` on a colored ball. -/
@[simp] theorem ballColor_inr {N : ℕ} {I : MultiIndex N} {h : ℕ} (i : Fin N) (x : Fin (I i)) :
    ballColor (I := I) (h := h) (Sum.inr ⟨i, x⟩) = some i := by rfl

/-- The color-count pair `(J, r)` of a box `B` of marked balls, where `r` is the number of red
balls and `J i` is the number of balls of color `i`. -/
def boxType {N : ℕ} {I : MultiIndex N} {h : ℕ} (B : Finset (MarkedBall I h)) : PartPair N :=
  (fun i ↦ (B.filter fun b ↦ ballColor b = some i).card,
   (B.filter fun b ↦ ballColor b = none).card)

/-- Unfolded definition of `boxType`. -/
theorem boxType_def {N : ℕ} {I : MultiIndex N} {h : ℕ} (B : Finset (MarkedBall I h)) :
    boxType B =
      (fun i ↦ (B.filter fun b ↦ ballColor b = some i).card,
       (B.filter fun b ↦ ballColor b = none).card) := by rfl

/-- An empty box has `boxType = (0, 0)`. -/
@[simp] theorem boxType_empty {N : ℕ} {I : MultiIndex N} {h : ℕ} :
    boxType (∅ : Finset (MarkedBall I h)) = (0, 0) := by
  rw [boxType_def]; exact Prod.ext (funext fun _ ↦ by simp) (by simp)

/-- A partition of `MarkedBall I h` into identical non-empty boxes whose color-count profile
matches `m`. -/
@[ext]
structure BallBoxProfile {N : ℕ} (I : MultiIndex N) (h : ℕ) (m : PartMult N) where
  /-- The finite set of identical non-empty boxes. -/
  boxes : Finset (Finset (MarkedBall I h))
  /-- Every box is non-empty. -/
  nonempty : ∀ B ∈ boxes, B.Nonempty
  /-- Distinct boxes are pairwise disjoint. -/
  pairwiseDisjoint : (boxes : Set (Finset (MarkedBall I h))).PairwiseDisjoint id
  /-- The boxes cover all marked balls. -/
  biUnion_eq_univ : boxes.biUnion id = Finset.univ
  /-- For every pair `(J, r)`, exactly `m (J, r)` boxes have color-count type `(J, r)`. -/
  card_filter_boxType : ∀ p : PartPair N, (boxes.filter fun B ↦ boxType B = p).card = m p

/-- `BallBoxProfile I h m` is finite. -/
theorem finite_ballBoxProfile {N : ℕ} (I : MultiIndex N) (h : ℕ) (m : PartMult N) :
    Finite (BallBoxProfile I h m) :=
  Finite.of_injective BallBoxProfile.boxes fun _ _ h' ↦ BallBoxProfile.ext h'

noncomputable instance instFintypeBallBoxProfile {N : ℕ} (I : MultiIndex N) (h : ℕ)
    (m : PartMult N) : Fintype (BallBoxProfile I h m) :=
  let _ : Finite (BallBoxProfile I h m) := finite_ballBoxProfile I h m
  Fintype.ofFinite (BallBoxProfile I h m)

private def equivFiberOfSigma {α β : Type*} {γ : β → Type*}
    (e : α ≃ Σ b : β, γ b) (b : β) : {x : α // (e x).1 = b} ≃ γ b where
  toFun x := cast (congrArg γ x.2) (e x.1).2
  invFun y := ⟨e.symm ⟨b, y⟩, by simp⟩
  left_inv x := by
    apply Subtype.ext; apply e.injective; rw [e.apply_symm_apply]
    exact Sigma.ext x.2.symm (cast_heq (congrArg γ x.2) (e x.1).2)
  right_inv y := by
    apply eq_of_heq
    exact (cast_heq _ _).trans (Sigma.ext_iff.mp (e.apply_symm_apply ⟨b, y⟩)).2

private theorem card_fiberMap_mul_prod_factorial {β : Type*} [Fintype β] [DecidableEq β]
    (n : ℕ) (c : β → ℕ) (hsum : ∑ b : β, c b = n) :
    Fintype.card {g : Fin n → β // ∀ b, (Finset.univ.filter fun x ↦ g x = b).card = c b} *
      (∏ b : β, (c b).factorial) = n.factorial := by
  classical
  let FiberMap := {g : Fin n → β // ∀ b, (Finset.univ.filter fun x ↦ g x = b).card = c b}
  let E := Σ b : β, Fin (c b)
  let Φ : (Fin n ≃ E) ≃ Σ g : FiberMap, ∀ b : β, ({x : Fin n // g.1 x = b} ≃ Fin (c b)) :=
    { toFun := fun e ↦
        let g : Fin n → β := fun x ↦ (e x).1
        have hg : ∀ b, (Finset.univ.filter fun x ↦ g x = b).card = c b := fun b ↦ by
          have heq := Fintype.card_congr (equivFiberOfSigma e b)
          rwa [Fintype.card_subtype, Fintype.card_fin] at heq
        ⟨⟨g, hg⟩, fun b ↦ equivFiberOfSigma e b⟩
      invFun := fun ⟨g, eqv⟩ ↦
        (Equiv.sigmaFiberEquiv g.1).symm.trans (Equiv.sigmaCongrRight eqv)
      left_inv := fun e ↦ by
        ext x
        · rfl
        · exact HEq.rfl
      right_inv := fun ⟨⟨g, hg⟩, eqv⟩ ↦ by
        refine Sigma.ext (Subtype.ext (funext fun _ ↦ rfl)) (heq_of_eq ?_)
        funext b; ext ⟨x, hx⟩
        subst hx
        rfl }
  have hcardE : Fintype.card E = n := by
    rw [Fintype.card_sigma]; simpa only [Fintype.card_fin] using hsum
  have hlhs : Fintype.card (Fin n ≃ E) = n.factorial := by
    have eE : E ≃ Fin n := Fintype.equivFinOfCardEq hcardE
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin n)) eE), Fintype.card_perm,
      Fintype.card_fin]
  have hrhs :
      Fintype.card (Σ g : FiberMap, ∀ b : β, ({x : Fin n // g.1 x = b} ≃ Fin (c b))) =
        Fintype.card FiberMap * ∏ b : β, (c b).factorial := by
    rw [Fintype.card_sigma]
    have hfib : ∀ g : FiberMap,
        Fintype.card (∀ b : β, ({x : Fin n // g.1 x = b} ≃ Fin (c b))) =
          ∏ b : β, (c b).factorial := fun g ↦ by
      rw [Fintype.card_pi]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      have eb : {x : Fin n // g.1 x = b} ≃ Fin (c b) :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact g.2 b)
      rw [Fintype.card_congr (Equiv.equivCongr eb (Equiv.refl (Fin (c b)))), Fintype.card_perm,
        Fintype.card_fin]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← hrhs, ← Fintype.card_congr Φ, hlhs]

private theorem boxType_filter_eq_fiberCounts {N : ℕ} {I : MultiIndex N} {h : ℕ}
    (f : MarkedBall I h → Fin h) (b : Fin h) :
    boxType (Finset.univ.filter fun x ↦ f x = b) =
      (fun i ↦ (Finset.univ.filter fun x : Fin (I i) ↦ f (Sum.inr ⟨i, x⟩) = b).card,
       (Finset.univ.filter fun x : Fin (h - 1) ↦ f (Sum.inl x) = b).card) := by
  rw [boxType_def]
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · dsimp only; symm
    refine Finset.card_bij (fun y _ ↦ (Sum.inr ⟨i, y⟩ : MarkedBall I h))
      (fun y hy ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; simp [hy])
      (fun _ _ _ _ h' ↦ by cases h'; rfl) ?_
    rintro (x | ⟨j, y⟩) hx
    · simp at hx
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ballColor_inr,
        Option.some.injEq] at hx
      rcases hx with ⟨hf, rfl⟩
      exact ⟨y, by simp [hf], rfl⟩
  · dsimp only; symm
    refine Finset.card_bij (fun y _ ↦ (Sum.inl y : MarkedBall I h))
      (fun y hy ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; simp [hy])
      (fun _ _ _ _ h' ↦ by cases h'; rfl) ?_
    rintro (y | ⟨j, x⟩) hx
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ballColor_inl] at hx
      exact ⟨y, by simp [hx.1], rfl⟩
    · simp at hx

private abbrev LabeledAssign {N : ℕ} (I : MultiIndex N) (h : ℕ) (m : PartMult N) : Type :=
  {f : MarkedBall I h → Fin h //
    ∀ p : PartPair N,
      (Finset.univ.filter fun b : Fin h ↦
        boxType (Finset.univ.filter fun x ↦ f x = b) = p).card = m p}

private noncomputable instance instFintypeLabeledAssign {N : ℕ} (I : MultiIndex N) (h : ℕ)
    (m : PartMult N) : Fintype (LabeledAssign I h m) :=
  Fintype.ofFinite (LabeledAssign I h m)

private noncomputable def boxToLabeledFun {N : ℕ} {I : MultiIndex N} {h : ℕ} {m : PartMult N}
    (P : BallBoxProfile I h m) (e : Fin h ≃ P.boxes) (x : MarkedBall I h) : Fin h :=
  have hex : ∃ B ∈ P.boxes, x ∈ B := by
    have hx : x ∈ P.boxes.biUnion id := by rw [P.biUnion_eq_univ]; exact mem_univ x
    simpa only [Finset.mem_biUnion, id_eq] using hx
  e.symm ⟨hex.choose, hex.choose_spec.1⟩

private theorem boxToLabeledFun_fiber {N : ℕ} {I : MultiIndex N} {h : ℕ} {m : PartMult N}
    (P : BallBoxProfile I h m) (e : Fin h ≃ P.boxes) (b : Fin h) :
    (Finset.univ.filter fun x ↦ boxToLabeledFun P e x = b) = (e b).1 := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp only [boxToLabeledFun]
  have hex : ∃ B ∈ P.boxes, x ∈ B := by
    have hx : x ∈ P.boxes.biUnion id := by rw [P.biUnion_eq_univ]; exact mem_univ x
    simpa only [Finset.mem_biUnion, id_eq] using hx
  constructor
  · intro hfb
    have hbe : (⟨hex.choose, hex.choose_spec.1⟩ : P.boxes) = e b := by
      simpa using congrArg e hfb
    rw [← congrArg Subtype.val hbe]
    exact hex.choose_spec.2
  · intro hx
    have hEq : hex.choose = (e b).1 := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (P.pairwiseDisjoint hex.choose_spec.1 (e b).2 hne) hex.choose_spec.2 hx
    have hsub : (⟨hex.choose, hex.choose_spec.1⟩ : P.boxes) = e b := Subtype.ext hEq
    rw [hsub, e.symm_apply_apply]

private theorem sigma_equiv_ext {α β γ : Type*} (f : α → Finset γ)
    {a₁ a₂ : α} {e₁ : β ≃ f a₁} {e₂ : β ≃ f a₂}
    (ha : a₁ = a₂) (he : ∀ b, (e₁ b).1 = (e₂ b).1) :
    (⟨a₁, e₁⟩ : Σ a : α, β ≃ f a) = ⟨a₂, e₂⟩ := by
  subst ha
  exact Sigma.ext rfl (heq_of_eq (Equiv.ext fun b ↦ Subtype.ext (he b)))

private theorem card_labeledAssign_eq {N : ℕ} {I : MultiIndex N} {h : ℕ} {m : PartMult N}
    (h00 : m (0, 0) = 0) (hparts : totalParts m = h) :
    Fintype.card (LabeledAssign I h m) = Fintype.card (BallBoxProfile I h m) * h.factorial := by
  classical
  have hbox_card : ∀ P : BallBoxProfile I h m, P.boxes.card = h := fun P ↦ by
    have hmaps : ∀ B ∈ P.boxes, boxType B ∈ m.support := fun B hB ↦ by
      rw [Finsupp.mem_support_iff, ← P.card_filter_boxType (boxType B)]
      exact Finset.card_ne_zero.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, rfl⟩⟩
    calc P.boxes.card
        = ∑ p ∈ m.support, (P.boxes.filter fun B ↦ boxType B = p).card :=
          Finset.card_eq_sum_card_fiberwise hmaps
      _ = ∑ p ∈ m.support, m p := Finset.sum_congr rfl fun p _ ↦ P.card_filter_boxType p
      _ = totalParts m := by rw [totalParts_def, Finsupp.sum]
      _ = h := hparts
  let toPair : LabeledAssign I h m → Σ P : BallBoxProfile I h m, (Fin h ≃ P.boxes) := fun f ↦
    let boxOf : Fin h → Finset (MarkedBall I h) := fun b ↦ Finset.univ.filter fun x ↦ f.1 x = b
    have hne_box : ∀ b : Fin h, (boxOf b).Nonempty := fun b ↦ by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hpos : 0 < m (0, 0) := by
        rw [← f.2 (0, 0)]
        exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨mem_univ b, by simp [boxOf, hemp]⟩⟩
      omega
    have hinj : Function.Injective boxOf := fun b₁ b₂ hEq ↦ by
      obtain ⟨x, hx⟩ := hne_box b₁
      have h1 : f.1 x = b₁ := (Finset.mem_filter.mp hx).2
      have hx' : x ∈ boxOf b₂ := hEq ▸ hx
      exact h1.symm.trans (Finset.mem_filter.mp hx').2
    let P : BallBoxProfile I h m :=
      { boxes := Finset.univ.image boxOf
        nonempty := fun B hB ↦ by obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hB; exact hne_box b
        pairwiseDisjoint := fun B₁ hB₁ B₂ hB₂ hne ↦ by
          obtain ⟨b₁, _, rfl⟩ := Finset.mem_image.mp hB₁
          obtain ⟨b₂, _, rfl⟩ := Finset.mem_image.mp hB₂
          rw [Function.onFun, id_eq, Finset.disjoint_left]
          intro x hx₁ hx₂
          exact hne (by rw [← (Finset.mem_filter.mp hx₁).2, (Finset.mem_filter.mp hx₂).2])
        biUnion_eq_univ := by
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
            id_eq, iff_true]
          exact ⟨boxOf (f.1 x), ⟨f.1 x, rfl⟩, Finset.mem_filter.mpr ⟨mem_univ x, rfl⟩⟩
        card_filter_boxType := fun p ↦ by
          rw [← f.2 p]
          symm
          refine Finset.card_bij (fun b _ ↦ boxOf b)
            (fun b hb ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨b, mem_univ b, rfl⟩, (Finset.mem_filter.mp hb).2⟩)
            (fun _ _ _ _ h' ↦ hinj h') fun B hB ↦ ?_
          obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB).1
          exact ⟨b, Finset.mem_filter.mpr ⟨mem_univ b, (Finset.mem_filter.mp hB).2⟩, rfl⟩ }
    ⟨P, Equiv.ofBijective (fun b ↦ ⟨boxOf b, Finset.mem_image.mpr ⟨b, mem_univ b, rfl⟩⟩)
      ⟨fun _ _ h' ↦ hinj (congrArg Subtype.val h'), fun ⟨B, hB⟩ ↦ by
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hB; exact ⟨b, rfl⟩⟩⟩
  let fromPair : (Σ P : BallBoxProfile I h m, (Fin h ≃ P.boxes)) → LabeledAssign I h m :=
    fun ⟨P, e⟩ ↦
      ⟨boxToLabeledFun P e, fun p ↦ by
        rw [← P.card_filter_boxType p]
        refine Finset.card_bij (fun b _ ↦ (e b).1)
          (fun b hb ↦ Finset.mem_filter.mpr
            ⟨(e b).2, by rw [← boxToLabeledFun_fiber P e b]; exact (Finset.mem_filter.mp hb).2⟩)
          (fun _ _ _ _ h' ↦ e.injective (Subtype.ext h')) fun B hB ↦ ?_
        refine ⟨e.symm ⟨B, (Finset.mem_filter.mp hB).1⟩,
          Finset.mem_filter.mpr ⟨mem_univ _, by
            rw [boxToLabeledFun_fiber, e.apply_symm_apply]; exact (Finset.mem_filter.mp hB).2⟩,
          by simp⟩⟩
  let e1 : LabeledAssign I h m ≃ Σ P : BallBoxProfile I h m, (Fin h ≃ P.boxes) :=
    { toFun := toPair
      invFun := fromPair
      left_inv := fun f ↦ by
        apply Subtype.ext; funext x
        have hfib := boxToLabeledFun_fiber (toPair f).1 (toPair f).2 (f.1 x)
        have hx : x ∈ ((toPair f).2 (f.1 x)).1 := Finset.mem_filter.mpr ⟨mem_univ x, rfl⟩
        rw [← hfib] at hx
        exact (Finset.mem_filter.mp hx).2
      right_inv := fun ⟨P, e⟩ ↦ by
        have hPeq : (toPair (fromPair ⟨P, e⟩)).1.boxes = P.boxes := by
          ext B
          simp only [toPair, fromPair, Finset.mem_image, Finset.mem_univ, true_and,
            boxToLabeledFun_fiber]
          exact ⟨fun ⟨b, hb⟩ ↦ hb ▸ (e b).2, fun hB ↦ ⟨e.symm ⟨B, hB⟩, by simp⟩⟩
        exact sigma_equiv_ext BallBoxProfile.boxes (BallBoxProfile.ext hPeq) fun b ↦
          boxToLabeledFun_fiber P e b }
  rw [Fintype.card_congr e1, Fintype.card_sigma]
  have hfib : ∀ P : BallBoxProfile I h m, Fintype.card (Fin h ≃ P.boxes) = h.factorial := fun P ↦ by
    have eP : P.boxes ≃ Fin h := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hbox_card P])
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin h)) eP), Fintype.card_perm,
      Fintype.card_fin]
  simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private theorem sum_fiber_const {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (τ : α → β) (g : β → ℕ) :
    ∑ a : α, g (τ a) = ∑ b : β, (Finset.univ.filter fun a ↦ τ a = b).card * g b := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := τ) (f := fun a ↦ g (τ a)) (fun _ _ ↦ mem_univ _)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2],
    Finset.sum_const, smul_eq_mul]

private theorem prod_fiber_const {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (τ : α → β) (g : β → ℕ) :
    ∏ a : α, g (τ a) = ∏ b : β, g b ^ (Finset.univ.filter fun a ↦ τ a = b).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := τ) (f := fun a ↦ g (τ a)) (fun _ _ ↦ mem_univ _)]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [Finset.prod_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2], Finset.prod_const]

private theorem card_labeledAssign_mul_denom {N : ℕ} {I : MultiIndex N} {h : ℕ} {m : PartMult N}
    (hmulti : totalMultiIndex m = I) (hparts : totalParts m = h) (hy : totalYOrder m = h - 1) :
    Fintype.card (LabeledAssign I h m) * combCoeffDenom m =
      h.factorial * ((h - 1).factorial * I.factorial) := by
  classical
  let TypeVec :=
    {τ : Fin h → m.support // ∀ p : m.support, (Finset.univ.filter fun b ↦ τ b = p).card = m p.1}
  let RedMap (τ : TypeVec) :=
    {g : Fin (h - 1) → Fin h // ∀ b, (Finset.univ.filter fun x ↦ g x = b).card = (τ.1 b).1.2}
  let ColMap (τ : TypeVec) (i : Fin N) :=
    {g : Fin (I i) → Fin h // ∀ b, (Finset.univ.filter fun x ↦ g x = b).card = (τ.1 b).1.1 i}
  let toE2 : LabeledAssign I h m → Σ τ : TypeVec, RedMap τ × ∀ i : Fin N, ColMap τ i := fun f ↦
    have hmem : ∀ b : Fin h,
        boxType (Finset.univ.filter fun x ↦ f.1 x = b) ∈ m.support := fun b ↦ by
      rw [Finsupp.mem_support_iff, ← f.2 (boxType (Finset.univ.filter fun x ↦ f.1 x = b))]
      exact Finset.card_ne_zero.mpr ⟨b, Finset.mem_filter.mpr ⟨mem_univ b, rfl⟩⟩
    let τ : TypeVec :=
      ⟨fun b ↦ ⟨boxType (Finset.univ.filter fun x ↦ f.1 x = b), hmem b⟩, fun p ↦ by
        rw [← f.2 p.1]; congr 1; ext b; simp [Subtype.ext_iff]⟩
    ⟨τ,
      ⟨fun x ↦ f.1 (Sum.inl x), fun b ↦
        (congrArg Prod.snd (boxType_filter_eq_fiberCounts f.1 b)).symm⟩,
      fun i ↦ ⟨fun x ↦ f.1 (Sum.inr ⟨i, x⟩), fun b ↦
        (congrFun (congrArg Prod.fst (boxType_filter_eq_fiberCounts f.1 b)) i).symm⟩⟩
  let fromE2 : (Σ τ : TypeVec, RedMap τ × ∀ i : Fin N, ColMap τ i) → LabeledAssign I h m :=
    fun ⟨τ, gR, gC⟩ ↦
      let f : MarkedBall I h → Fin h := fun x ↦
        match x with | Sum.inl y => gR.1 y | Sum.inr ⟨i, y⟩ => (gC i).1 y
      have hbox : ∀ b : Fin h,
          boxType (Finset.univ.filter fun x ↦ f x = b) = (τ.1 b).1 := fun b ↦ by
        rw [boxType_filter_eq_fiberCounts f b]
        exact Prod.ext (funext fun i ↦ (gC i).2 b) (gR.2 b)
      ⟨f, fun p ↦ by
        by_cases hp : p ∈ m.support
        · rw [← τ.2 ⟨p, hp⟩]; congr 1; ext b; simp [hbox b, Subtype.ext_iff]
        · rw [Finsupp.notMem_support_iff.mp hp, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro b _ hEq; rw [hbox b] at hEq; exact hp (hEq ▸ (τ.1 b).2)⟩
  let e2 : LabeledAssign I h m ≃ Σ τ : TypeVec, RedMap τ × ∀ i : Fin N, ColMap τ i :=
    { toFun := toE2
      invFun := fromE2
      left_inv := fun f ↦ Subtype.ext (funext fun x ↦ by rcases x with y | ⟨i, y⟩ <;> rfl)
      right_inv := fun ⟨τ, gR, gC⟩ ↦ by
        have hτ : (toE2 (fromE2 ⟨τ, gR, gC⟩)).1 = τ := by
          apply Subtype.ext; funext b; apply Subtype.ext
          dsimp only [toE2, fromE2]; rw [boxType_filter_eq_fiberCounts]
          exact Prod.ext (funext fun i ↦ (gC i).2 b) (gR.2 b)
        have hsigma : ∀ {τ₁ τ₂ : TypeVec} {x₁ : RedMap τ₁ × ∀ i : Fin N, ColMap τ₁ i}
            {x₂ : RedMap τ₂ × ∀ i : Fin N, ColMap τ₂ i},
            τ₁ = τ₂ → x₁.1.1 = x₂.1.1 → (∀ i, (x₁.2 i).1 = (x₂.2 i).1) →
            (⟨τ₁, x₁⟩ : Σ τ : TypeVec, RedMap τ × ∀ i : Fin N, ColMap τ i) = ⟨τ₂, x₂⟩ := by
          rintro τ₁ _ ⟨gR₁, gC₁⟩ ⟨gR₂, gC₂⟩ rfl hR hC
          exact congrArg (Sigma.mk τ₁)
            (Prod.ext (Subtype.ext hR) (funext fun i ↦ Subtype.ext (hC i)))
        exact hsigma hτ rfl fun _ ↦ rfl }
  have hsum_parts : ∑ p : m.support, m p.1 = h := by
    rw [Finset.sum_coe_sort m.support (fun p ↦ m p), ← hparts, totalParts_def, Finsupp.sum]
  have hcard_typeVec :
      Fintype.card TypeVec * (∏ p ∈ m.support, (m p).factorial) = h.factorial := by
    have h' := card_fiberMap_mul_prod_factorial h (fun p : m.support ↦ m p.1) hsum_parts
    rw [Finset.prod_coe_sort m.support (fun p ↦ (m p).factorial)] at h'
    convert h'
  have hcard_fiber : ∀ τ : TypeVec,
      Fintype.card (RedMap τ × ∀ i : Fin N, ColMap τ i) *
        (∏ p ∈ m.support, p.2.factorial ^ m p * p.1.factorial ^ m p) =
      (h - 1).factorial * I.factorial := fun τ ↦ by
    have hsum_red : ∑ b : Fin h, (τ.1 b).1.2 = h - 1 := by
      rw [sum_fiber_const τ.1 (fun p : m.support ↦ p.1.2)]
      simp_rw [τ.2, Nat.mul_comm]
      rw [Finset.sum_coe_sort m.support (fun p ↦ p.2 * m p), ← hy, totalYOrder_def, Finsupp.sum]
    have hprod_red : ∏ b : Fin h, ((τ.1 b).1.2).factorial =
        ∏ p ∈ m.support, p.2.factorial ^ m p := by
      rw [prod_fiber_const τ.1 (fun p : m.support ↦ p.1.2.factorial)]
      simp_rw [τ.2]
      exact Finset.prod_coe_sort m.support (fun p ↦ p.2.factorial ^ m p)
    have hred : Fintype.card (RedMap τ) * (∏ p ∈ m.support, p.2.factorial ^ m p) =
        (h - 1).factorial := by
      have h' := card_fiberMap_mul_prod_factorial (h - 1) (fun b ↦ (τ.1 b).1.2) hsum_red
      rw [hprod_red] at h'; convert h'
    have hcol : ∀ i : Fin N,
        Fintype.card (ColMap τ i) * (∏ p ∈ m.support, (p.1 i).factorial ^ m p) =
          (I i).factorial := fun i ↦ by
      have hsum_i : ∑ b : Fin h, (τ.1 b).1.1 i = I i := by
        rw [sum_fiber_const τ.1 (fun p : m.support ↦ p.1.1 i)]
        simp_rw [τ.2]
        rw [Finset.sum_coe_sort m.support (fun p ↦ m p * p.1 i), ← hmulti,
          totalMultiIndex_apply, Finsupp.sum]
      have hprod_i : ∏ b : Fin h, ((τ.1 b).1.1 i).factorial =
          ∏ p ∈ m.support, (p.1 i).factorial ^ m p := by
        rw [prod_fiber_const τ.1 (fun p : m.support ↦ (p.1.1 i).factorial)]
        simp_rw [τ.2]
        exact Finset.prod_coe_sort m.support (fun p ↦ (p.1 i).factorial ^ m p)
      have hi := card_fiberMap_mul_prod_factorial (I i) (fun b ↦ (τ.1 b).1.1 i) hsum_i
      rw [hprod_i] at hi; convert hi
    have hcols :
        (∏ i : Fin N, Fintype.card (ColMap τ i)) * (∏ p ∈ m.support, p.1.factorial ^ m p) =
          I.factorial := by
      rw [MultiIndex.factorial_def, ← Finset.prod_congr rfl fun i _ ↦ hcol i,
        Finset.prod_mul_distrib]
      congr 1; rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun p _ ↦ by rw [MultiIndex.factorial_def, Finset.prod_pow]
    rw [Fintype.card_prod, Fintype.card_pi, Finset.prod_mul_distrib]
    calc Fintype.card (RedMap τ) * (∏ i : Fin N, Fintype.card (ColMap τ i)) *
          ((∏ p ∈ m.support, p.2.factorial ^ m p) * (∏ p ∈ m.support, p.1.factorial ^ m p))
        = (Fintype.card (RedMap τ) * (∏ p ∈ m.support, p.2.factorial ^ m p)) *
          ((∏ i : Fin N, Fintype.card (ColMap τ i)) *
            (∏ p ∈ m.support, p.1.factorial ^ m p)) := by ring
      _ = (h - 1).factorial * I.factorial := by rw [hred, hcols]
  have hden_split : combCoeffDenom m =
      (∏ p ∈ m.support, p.2.factorial ^ m p * p.1.factorial ^ m p) *
        (∏ p ∈ m.support, (m p).factorial) := by
    rw [combCoeffDenom_def, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ ↦ by ring
  rw [Fintype.card_congr e2, Fintype.card_sigma, hden_split, ← mul_assoc, Finset.sum_mul]
  simp only [hcard_fiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  calc Fintype.card TypeVec * ((h - 1).factorial * I.factorial) *
        (∏ p ∈ m.support, (m p).factorial)
      = (Fintype.card TypeVec * (∏ p ∈ m.support, (m p).factorial)) *
        ((h - 1).factorial * I.factorial) := by ring
    _ = h.factorial * ((h - 1).factorial * I.factorial) := by rw [hcard_typeVec]

/-- Combinatorial ball-in-identical-boxes formula: for any `m ∈ A_{I, h}`, the natural-number
coefficient `C_m` equals the number of partitions of `h - 1` marked red balls and `I i` marked
balls of each color `i` into identical non-empty boxes with profile `m`. -/
theorem combCoeffNat_eq_card_ballBoxProfile {N : ℕ} {I : MultiIndex N} {h : ℕ} {m : PartMult N}
    (hm : IsAh I h m) :
    Fintype.card (BallBoxProfile I h m) = combCoeffNat m := by
  rcases (isAh_iff I h m).mp hm with ⟨hmA, hparts⟩
  rcases (isA_iff I m).mp hmA with ⟨hvan, hmulti, hbal⟩
  have h00 : m (0, 0) = 0 := hvan (0, 0) (by simp)
  have hy : totalYOrder m = h - 1 := by omega
  have hc1 := card_labeledAssign_eq (I := I) h00 hparts
  have hc2 := card_labeledAssign_mul_denom hmulti hparts hy
  rw [hc1] at hc2
  have hmul :
      Fintype.card (BallBoxProfile I h m) * combCoeffDenom m =
        (totalYOrder m).factorial * (totalMultiIndex m).factorial := by
    rw [hy, hmulti]
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos h)
    linarith [hc2]
  rw [combCoeffNat_def, ← hmul, Nat.mul_div_cancel _ (combCoeffDenom_pos m)]

end

end Papers.arxiv_2212_10172
