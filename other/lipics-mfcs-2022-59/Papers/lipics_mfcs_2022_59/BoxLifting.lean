module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson and Artur Riazanov,
   "Automating OBDD proofs is NP-hard", lipics-mfcs-2022-59, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.59. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_59.StructuredRectangles
public import Papers.lipics_mfcs_2022_59.BoxFromOBDD
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Box-Dag Lifting Theorem (Sections 4.3–4.4)

This module formalizes:
- **Definition 14** (`IsGoodBox`): structured boxes `X × ∏_{t : Fin ℓ} Y_t` for `IND_{ℓ × m}^n`.
- **Lemma 15** (`lemma15_structuredBox_fullRange`): every structured box maps into `Cube ρ`, and
  admits a single Alice vector `x₀ ∈ X` whose Bob fibers cover the entire `Cube ρ`.
- **Lemma 16** (`lemma16_structuredBox_largeness`): large boxes are `∅`-structured.
- **Lemma 17** (`lemma17_box_partition`): partitioning any box `X × ∏_t Y_t` modulo error sets
  of density `≤ 2^(-k)` into structured boxes of block-width `≤ k / q` whose fixed block set
  depends only on Alice's input `x`.
- **Theorem 9** (`theorem9_boxDag_to_decisionDag`, `theorem9_boxDag_lifting`): unconditional
  lifting from `(ℓ + 1)`-party box dags for `R ∘ IND_{ℓ × m}^n` to block-width decision dags
  for `R`, via bottom-up error deletion and binary decision trees.
-/

public section

namespace Papers.lipics_mfcs_2022_59

open Cslib.Logic.PL Cslib.Communication.Lifting Finset

/-! ### Part 1: Structured Boxes (Definition 14, Lemmas 15–17) -/

section StructuredBoxes

/-- **Definition 14**: A box `X × ∏_{t : Fin ℓ} Y_t` is `ρ`-structured (`IsGoodBox`) if for
every Bob `t : Fin ℓ`, the two-party rectangle `X × Y_t` is structured for the `t`-th slice of
`ρ`. -/
@[expose] def IsGoodBox (n ℓ q : ℕ)
    (X : Finset (Fin n → Fin (2 ^ (4 * q))))
    (Y : Fin ℓ → Finset (Fin n → Fin (2 ^ (4 * q)) → Bool))
    (ρ : PartialAssign (Fin n × Fin ℓ)) : Prop :=
  ∀ t : Fin ℓ, IsGoodRect n q X (Y t) (fun i => ρ (i, t))

/-- **Lemma 15**: For any `ρ`-structured box `X × ∏_t Y_t`:
1. Every point in the box evaluates under `IND` into `Cube ρ`.
2. There exists a single Alice input `x₀ ∈ X` such that `{indEval (x₀, y) | y ∈ ∏_t Y_t}`
   covers the entire subcube `Cube ρ`. -/
theorem lemma15_structuredBox_fullRange {n ℓ q : ℕ}
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hq4 : 4 ≤ q)
    (hq : 64 * (2 * max n ℓ) * n ^ 2 ≤ 2 ^ q)
    {X : Finset (Fin n → Fin (2 ^ (4 * q)))}
    {Y : Fin ℓ → Finset (Fin n → Fin (2 ^ (4 * q)) → Bool)}
    {ρ : PartialAssign (Fin n × Fin ℓ)}
    (hg : IsGoodBox n ℓ q X Y ρ) :
    (∀ x ∈ X, ∀ y : Fin ℓ → Fin n → Fin (2 ^ (4 * q)) → Bool, (∀ t, y t ∈ Y t) →
      indEval (mkIndInput x y) ∈ Cube ρ) ∧
    (∃ x₀ ∈ X, ∀ z ∈ Cube ρ,
      ∃ y : Fin ℓ → Fin n → Fin (2 ^ (4 * q)) → Bool,
        (∀ t, y t ∈ Y t) ∧ indEval (mkIndInput x₀ y) = z) := by
  classical
  have hc : 1 ≤ 2 * max n ℓ := by omega
  constructor
  · intro x hx y hy ⟨i, t⟩ b hρ
    exact (hg t).2.2.1 x hx (y t) (hy t) i b hρ
  · let Xbad (t : Fin ℓ) : Finset (Fin n → Fin (2 ^ (4 * q))) :=
      X.filter fun x => ∃ β ∈ Cube (fun i => ρ (i, t)), ∀ y ∈ Y t, ∃ i, y i (x i) ≠ β i
    have hbad_le : ∀ t : Fin ℓ, (#(Xbad t) : ℝ) * (2 * max n ℓ : ℕ) ≤ #X := by
      intro t
      exact (rect_row_structure hn hc hq4 hq (hg t)).2 (Xbad t) (Finset.filter_subset _ _)
        fun x hx => (Finset.mem_filter.1 hx).2
    let U : Finset (Fin n → Fin (2 ^ (4 * q))) := Finset.univ.biUnion Xbad
    have hU_sub : U ⊆ X := by
      intro x hx
      obtain ⟨t, _, hxt⟩ := Finset.mem_biUnion.1 hx
      exact (Finset.mem_filter.1 hxt).1
    have hU_card : (#U : ℝ) * (2 * max n ℓ : ℕ) ≤ (ℓ : ℝ) * #X := by
      have hbi : (#U : ℝ) ≤ ∑ t : Fin ℓ, (#(Xbad t) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      calc (#U : ℝ) * (2 * max n ℓ : ℕ)
          ≤ (∑ t : Fin ℓ, (#(Xbad t) : ℝ)) * (2 * max n ℓ : ℕ) :=
            mul_le_mul_of_nonneg_right hbi (Nat.cast_nonneg _)
        _ = ∑ t : Fin ℓ, (#(Xbad t) : ℝ) * (2 * max n ℓ : ℕ) := Finset.sum_mul _ _ _
        _ ≤ ∑ _t : Fin ℓ, (#X : ℝ) := Finset.sum_le_sum fun t _ => hbad_le t
        _ = (ℓ : ℝ) * #X := by simp
    have hXne : X.Nonempty := (hg ⟨0, hℓ⟩).1
    have hXpos : (0 : ℝ) < #X := Nat.cast_pos.2 hXne.card_pos
    have hlt_c : (ℓ : ℝ) < (2 * max n ℓ : ℕ) := by
      exact_mod_cast (by omega : ℓ < 2 * max n ℓ)
    have hU_lt : #U < #X := by
      have hreal : (#U : ℝ) < #X := by
        have hmul : (#U : ℝ) * (2 * max n ℓ : ℕ) < (#X : ℝ) * (2 * max n ℓ : ℕ) :=
          lt_of_le_of_lt hU_card
            (by rw [mul_comm (#X : ℝ)]; exact mul_lt_mul_of_pos_right hlt_c hXpos)
        exact lt_of_mul_lt_mul_right hmul (Nat.cast_nonneg _)
      exact_mod_cast hreal
    have hdiff_ne : (X \ U).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : X ⊆ U := Finset.sdiff_eq_empty_iff_subset.1 hemp
      exact absurd (Finset.card_le_card hsub) (not_le.2 hU_lt)
    obtain ⟨x₀, hx₀⟩ := hdiff_ne
    have hx₀X : x₀ ∈ X := (Finset.mem_sdiff.1 hx₀).1
    have hx₀nU : x₀ ∉ U := (Finset.mem_sdiff.1 hx₀).2
    refine ⟨x₀, hx₀X, fun z hz => ?_⟩
    have hex : ∀ t : Fin ℓ, ∃ yt ∈ Y t, ∀ i, yt i (x₀ i) = z (i, t) := by
      intro t
      have hnotbad : x₀ ∉ Xbad t := fun hb =>
        hx₀nU (Finset.mem_biUnion.2 ⟨t, Finset.mem_univ t, hb⟩)
      have hz_t : (fun i => z (i, t)) ∈ Cube (fun i => ρ (i, t)) :=
        fun i b hb => hz (i, t) b hb
      by_contra hall
      push Not at hall
      exact hnotbad (Finset.mem_filter.2 ⟨hx₀X, fun i => z (i, t), hz_t, hall⟩)
    refine ⟨fun t => Classical.choose (hex t), fun t => (Classical.choose_spec (hex t)).1, ?_⟩
    funext ⟨i, t⟩
    exact (Classical.choose_spec (hex t)).2 i

/-- **Lemma 16**: Any large box (`2 * #X ≥ m^n` and `∀ t, 2 * #(Y t) ≥ 2^(n * m)`) is
`∅`-structured. -/
theorem lemma16_structuredBox_largeness {n ℓ q : ℕ} (hn : 1 ≤ n) (hq1 : 1 ≤ q)
    {X : Finset (Fin n → Fin (2 ^ (4 * q)))}
    {Y : Fin ℓ → Finset (Fin n → Fin (2 ^ (4 * q)) → Bool)}
    (hX : ((2 ^ (4 * q) : ℕ) : ℝ) ^ n ≤ 2 * #X)
    (hY : ∀ t : Fin ℓ, (2 : ℝ) ^ (n * 2 ^ (4 * q)) ≤ 2 * #(Y t)) :
    IsGoodBox n ℓ q X Y (fun _ => none) :=
  fun t => rect_largeness hn hq1 (by simpa using hX) (hY t)

/-- **Lemma 17**: Any box `X × ∏_t Y_t` can be partitioned modulo error sets `X_err ⊆ X` and
`Y_err t ⊆ Y t` (each of density `≤ 2^(-k)`) into structured boxes `IsGoodBox` of block-width
`≤ k / q`, using a SINGLE Phase-I partition `L` of `X \ X_err` so that every structured box
containing `x` fixes the exact same block set `p.I`. -/
theorem lemma17_box_partition {n ℓ q k : ℕ} (hq1 : 1 ≤ q) (hnq : n ≤ 2 ^ q) (hk : k ≤ 2 * n * q)
    (X : Finset (Fin n → Fin (2 ^ (4 * q))))
    (Y : Fin ℓ → Finset (Fin n → Fin (2 ^ (4 * q)) → Bool)) :
    ∃ (Xerr : Finset (Fin n → Fin (2 ^ (4 * q))))
      (Yerr : Fin ℓ → Finset (Fin n → Fin (2 ^ (4 * q)) → Bool))
      (L : List (Piece n (2 ^ (4 * q)))),
      Xerr ⊆ X ∧ (∀ t, Yerr t ⊆ Y t) ∧
      (2 : ℝ) ^ k * #Xerr ≤ ((2 ^ (4 * q) : ℕ) : ℝ) ^ n ∧
      (∀ t, (2 : ℝ) ^ k * #(Yerr t) ≤ (2 : ℝ) ^ (n * 2 ^ (4 * q))) ∧
      (∀ p ∈ L, p.P ⊆ X \ Xerr) ∧
      L.Pairwise (fun p₁ p₂ => Disjoint p₁.P p₂.P) ∧
      (∀ x ∈ X \ Xerr, ∃ p ∈ L, x ∈ p.P) ∧
      (∀ p ∈ L, #p.I ≤ k / q) ∧
      (∀ p ∈ L, ∀ x ∈ p.P, ∀ i ∈ p.I, x i = p.α i) ∧
      (∀ p ∈ L, ∀ y : Fin ℓ → Fin n → Fin (2 ^ (4 * q)) → Bool,
        (∀ t, y t ∈ Y t \ Yerr t) →
        let ρ : PartialAssign (Fin n × Fin ℓ) :=
          fun ⟨i, t⟩ => if i ∈ p.I then some (y t i (p.α i)) else none
        let Yp (t : Fin ℓ) := (Y t).filter fun y' => ∀ i ∈ p.I, y' i (p.α i) = y t i (p.α i)
        (∀ t, y t ∈ Yp t) ∧ IsGoodBox n ℓ q p.P Yp ρ ∧
        (∀ i t, (ρ (i, t)).isSome → i ∈ p.I)) := by
  classical
  obtain ⟨Xerr, L, hXsub, hXerr_le, hLP, hpair, hcov, hneL, hfixL, hdL, hIL⟩ :=
    phaseI_partition k X
  have hbob : ∀ t : Fin ℓ, ∃ Yerr : Finset (Fin n → Fin (2 ^ (4 * q)) → Bool),
      Yerr ⊆ Y t ∧
      (2 : ℝ) ^ k * #Yerr ≤ (2 : ℝ) ^ (n * 2 ^ (4 * q)) ∧
      ∀ (I : Finset (Fin n)) (α : Fin n → Fin (2 ^ (4 * q))) (β : Fin n → Bool),
        q * #I < k →
        (∃ y ∈ Y t \ Yerr, ∀ i ∈ I, y i (α i) = β i) →
        (2 : ℝ) ^ (n * 2 ^ (4 * q)) ≤
          (2 : ℝ) ^ (8 * k) * #((Y t).filter fun y => ∀ i ∈ I, y i (α i) = β i) :=
    fun t => phaseII_bob_error (k := k) hq1 hnq (Y t)
  let Yerr : Fin ℓ → Finset (Fin n → Fin (2 ^ (4 * q)) → Bool) :=
    fun t => Classical.choose (hbob t)
  have hYspec : ∀ t, Yerr t ⊆ Y t ∧
      (2 : ℝ) ^ k * #(Yerr t) ≤ (2 : ℝ) ^ (n * 2 ^ (4 * q)) ∧
      ∀ (I : Finset (Fin n)) (α : Fin n → Fin (2 ^ (4 * q))) (β : Fin n → Bool),
        q * #I < k →
        (∃ y ∈ Y t \ Yerr t, ∀ i ∈ I, y i (α i) = β i) →
        (2 : ℝ) ^ (n * 2 ^ (4 * q)) ≤
          (2 : ℝ) ^ (8 * k) * #((Y t).filter fun y => ∀ i ∈ I, y i (α i) = β i) :=
    fun t => Classical.choose_spec (hbob t)
  refine ⟨Xerr, Yerr, L, hXsub, fun t => (hYspec t).1, hXerr_le, fun t => (hYspec t).2.1,
    hLP, hpair, hcov, ?_, hfixL, ?_⟩
  · intro p hp
    exact (Nat.le_div_iff_mul_le (by omega)).2
      (by rw [Nat.mul_comm]; exact Nat.le_of_lt (hIL p hp))
  · intro p hp y hy
    let ρ : PartialAssign (Fin n × Fin ℓ) :=
      fun ⟨i, t⟩ => if i ∈ p.I then some (y t i (p.α i)) else none
    let Yp (t : Fin ℓ) := (Y t).filter fun y' => ∀ i ∈ p.I, y' i (p.α i) = y t i (p.α i)
    have hyYp : ∀ t, y t ∈ Yp t := fun t =>
      Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 (hy t)).1, fun _ _ => rfl⟩
    refine ⟨hyYp, fun t => ?_, fun i t hsome => ?_⟩
    · have hfix_eq : fixSet (fun i => ρ (i, t)) = p.I := by
        ext i; simp only [mem_fixSet, ρ]
        by_cases hi : i ∈ p.I <;> simp [hi]
      have hheavy : (2 : ℝ) ^ (n * 2 ^ (4 * q)) ≤ (2 : ℝ) ^ (8 * k) * #(Yp t) :=
        (hYspec t).2.2 p.I p.α (fun i => y t i (p.α i)) (hIL p hp) ⟨y t, hy t, fun _ _ => rfl⟩
      have hD_le : (2 : ℝ) ^ (8 * k) ≤ (2 : ℝ) ^ (16 * n * q) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2)
          (by nlinarith [hk] : 8 * k ≤ 16 * n * q)
      refine ⟨hneL p hp, ⟨y t, hyYp t⟩, ?_, ?_, ?_, ?_⟩
      · intro x hx y' hy' i b hρ
        dsimp only [ρ] at hρ
        by_cases hi : i ∈ p.I
        · simp only [hi, ↓reduceIte, Option.some.injEq] at hρ
          rw [← hρ, hfixL p hp x hx i hi]
          exact (Finset.mem_filter.1 hy').2 i hi
        · simp [hi] at hρ
      · intro x hx x' hx' i hsome
        have hi : i ∈ p.I := by
          dsimp only [ρ] at hsome; by_contra hni; simp [hni] at hsome
        rw [hfixL p hp x hx i hi, hfixL p hp x' hx' i hi]
      · rw [hfix_eq]; exact hdL p hp
      · exact hheavy.trans (mul_le_mul_of_nonneg_right hD_le (Nat.cast_nonneg _))
    · dsimp only [ρ] at hsome
      by_contra hni
      simp [hni] at hsome

end StructuredBoxes

/-! ### Part 2: Incremental Decision-DAG Builder (Section 4.4) -/

section PartialDDagBuilder

/-- An incremental prefix of a `DecisionDag` (without a designated root yet) whose nodes all
satisfy the block-width bound `b`. -/
private structure PartialDDag (V ι 𝒪 : Type*) (S : (V → Bool) → 𝒪 → Prop)
    (part : V → ι) (b : ℕ) where
  size : ℕ
  assign : Fin size → PartialAssign V
  step : (u : Fin size) → 𝒪 ⊕ (Fin u.val × Fin u.val)
  leaf_ok : ∀ u o, step u = .inl o → ∀ x ∈ Cube (assign u), S x o
  inner_ok : ∀ u v w, step u = .inr (v, w) →
    Cube (assign u) ⊆
      Cube (assign (v.castLE (Nat.le_of_lt u.isLt))) ∪
      Cube (assign (w.castLE (Nat.le_of_lt u.isLt)))
  bw_ok : ∀ u, (assign u).BlockWidthLE part b

private def PartialDDag.empty {V ι 𝒪 : Type*} {S : (V → Bool) → 𝒪 → Prop}
    {part : V → ι} {b : ℕ} : PartialDDag V ι 𝒪 S part b where
  size := 0
  assign := Fin.elim0
  step u := u.elim0
  leaf_ok u := u.elim0
  inner_ok u := u.elim0
  bw_ok u := u.elim0

/-- Append a leaf node to a `PartialDDag`, preserving all existing nodes at their original
indices. -/
private def PartialDDag.addLeaf {V ι 𝒪 : Type*} {S : (V → Bool) → 𝒪 → Prop}
    {part : V → ι} {b : ℕ}
    (G : PartialDDag V ι 𝒪 S part b) (ρ : PartialAssign V) (o : 𝒪)
    (hok : ∀ x ∈ Cube ρ, S x o) (hbw : ρ.BlockWidthLE part b) :
    PartialDDag V ι 𝒪 S part b where
  size := G.size + 1
  assign u := if h : u.val < G.size then G.assign ⟨u.val, h⟩ else ρ
  step u := if h : u.val < G.size then G.step ⟨u.val, h⟩ else .inl o
  leaf_ok u o' hs := by
    by_cases h : u.val < G.size
    · simp only [h, ↓reduceDIte] at hs ⊢
      exact G.leaf_ok ⟨u.val, h⟩ o' hs
    · simp only [h, ↓reduceDIte, Sum.inl.injEq] at hs ⊢
      subst hs; exact hok
  inner_ok u v w hs := by
    by_cases h : u.val < G.size
    · simp only [h, ↓reduceDIte] at hs ⊢
      have hv : v.val < G.size := lt_trans v.isLt h
      have hw : w.val < G.size := lt_trans w.isLt h
      have hsub := G.inner_ok ⟨u.val, h⟩ v w hs
      intro x hx
      rcases hsub hx with h1 | h2
      · left; simpa [hv, Fin.castLE] using h1
      · right; simpa [hw, Fin.castLE] using h2
    · simp [h] at hs
  bw_ok u := by
    by_cases h : u.val < G.size
    · simp only [h, ↓reduceDIte]; exact G.bw_ok ⟨u.val, h⟩
    · simp only [h, ↓reduceDIte]; exact hbw

/-- Append an internal node with children `(v₀, w₀)` to a `PartialDDag`, preserving all existing
nodes at their original indices. -/
private def PartialDDag.addInner {V ι 𝒪 : Type*} {S : (V → Bool) → 𝒪 → Prop}
    {part : V → ι} {b : ℕ}
    (G : PartialDDag V ι 𝒪 S part b) (ρ : PartialAssign V) (v₀ w₀ : Fin G.size)
    (hok : Cube ρ ⊆ Cube (G.assign v₀) ∪ Cube (G.assign w₀))
    (hbw : ρ.BlockWidthLE part b) :
    PartialDDag V ι 𝒪 S part b where
  size := G.size + 1
  assign u := if h : u.val < G.size then G.assign ⟨u.val, h⟩ else ρ
  step u :=
    if h : u.val < G.size then G.step ⟨u.val, h⟩
    else .inr (v₀.cast (by omega), w₀.cast (by omega))
  leaf_ok u o' hs := by
    by_cases h : u.val < G.size
    · simp only [h, ↓reduceDIte] at hs ⊢
      exact G.leaf_ok ⟨u.val, h⟩ o' hs
    · simp [h] at hs
  inner_ok u v w hs := by
    by_cases h : u.val < G.size
    · simp only [h, ↓reduceDIte] at hs ⊢
      have hv : v.val < G.size := lt_trans v.isLt h
      have hw : w.val < G.size := lt_trans w.isLt h
      have hsub := G.inner_ok ⟨u.val, h⟩ v w hs
      intro x hx
      rcases hsub hx with h1 | h2
      · left; simpa [hv, Fin.castLE] using h1
      · right; simpa [hw, Fin.castLE] using h2
    · simp only [h, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at hs ⊢
      rcases hs with ⟨hv, hw⟩
      have hvval : v.val = v₀.val := by
        have := congrArg Fin.val hv; simpa using this.symm
      have hwval : w.val = w₀.val := by
        have := congrArg Fin.val hw; simpa using this.symm
      have hvlt : v.val < G.size := hvval ▸ v₀.isLt
      have hwlt : w.val < G.size := hwval ▸ w₀.isLt
      simp only [Fin.val_castLE, hvlt, hwlt, ↓reduceDIte]
      have hv_eq : (⟨v.val, hvlt⟩ : Fin G.size) = v₀ := Fin.ext hvval
      have hw_eq : (⟨w.val, hwlt⟩ : Fin G.size) = w₀ := Fin.ext hwval
      rwa [hv_eq, hw_eq]
  bw_ok u := by
    by_cases h : u.val < G.size
    · simp only [h, ↓reduceDIte]; exact G.bw_ok ⟨u.val, h⟩
    · simp only [h, ↓reduceDIte]; exact hbw

private theorem PartialDDag.addLeaf_extends {V ι 𝒪 : Type*} {S : (V → Bool) → 𝒪 → Prop}
    {part : V → ι} {b : ℕ}
    (G : PartialDDag V ι 𝒪 S part b) (ρ : PartialAssign V) (o : 𝒪)
    (hok : ∀ x ∈ Cube ρ, S x o) (hbw : ρ.BlockWidthLE part b)
    (u : Fin G.size) :
    (G.addLeaf ρ o hok hbw).assign ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ = G.assign u := by
  simp [PartialDDag.addLeaf, u.isLt]

private theorem PartialDDag.addLeaf_last {V ι 𝒪 : Type*} {S : (V → Bool) → 𝒪 → Prop}
    {part : V → ι} {b : ℕ}
    (G : PartialDDag V ι 𝒪 S part b) (ρ : PartialAssign V) (o : 𝒪)
    (hok : ∀ x ∈ Cube ρ, S x o) (hbw : ρ.BlockWidthLE part b) :
    (G.addLeaf ρ o hok hbw).assign ⟨G.size, Nat.lt_succ_self G.size⟩ = ρ := by
  simp [PartialDDag.addLeaf]

private theorem PartialDDag.addInner_extends {V ι 𝒪 : Type*} {S : (V → Bool) → 𝒪 → Prop}
    {part : V → ι} {b : ℕ}
    (G : PartialDDag V ι 𝒪 S part b) (ρ : PartialAssign V) (v₀ w₀ : Fin G.size)
    (hok : Cube ρ ⊆ Cube (G.assign v₀) ∪ Cube (G.assign w₀)) (hbw : ρ.BlockWidthLE part b)
    (u : Fin G.size) :
    (G.addInner ρ v₀ w₀ hok hbw).assign ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ = G.assign u := by
  simp [PartialDDag.addInner, u.isLt]

private theorem PartialDDag.addInner_last {V ι 𝒪 : Type*} {S : (V → Bool) → 𝒪 → Prop}
    {part : V → ι} {b : ℕ}
    (G : PartialDDag V ι 𝒪 S part b) (ρ : PartialAssign V) (v₀ w₀ : Fin G.size)
    (hok : Cube ρ ⊆ Cube (G.assign v₀) ∪ Cube (G.assign w₀)) (hbw : ρ.BlockWidthLE part b) :
    (G.addInner ρ v₀ w₀ hok hbw).assign ⟨G.size, Nat.lt_succ_self G.size⟩ = ρ := by
  simp [PartialDDag.addInner]

/-- Attach a binary decision tree rooted at `ρ`, querying the variables in `vs` (all within the
block set `B` of size `≤ b`), whose leaves all refine existing nodes in `G`. -/
private theorem PartialDDag.addDecisionTree {V ι 𝒪 : Type*}
    {S : (V → Bool) → 𝒪 → Prop} {part : V → ι} {b : ℕ}
    (vs : List V) :
    ∀ (G : PartialDDag V ι 𝒪 S part b) (ρ : PartialAssign V) (B : Finset ι),
      B.card ≤ b →
      (∀ v, (ρ v).isSome → part v ∈ B) →
      (∀ v ∈ vs, part v ∈ B) →
      (∀ θ : PartialAssign V,
        (∀ v c, ρ v = some c → θ v = some c) →
        (∀ v ∈ vs, (θ v).isSome) →
        (∀ v, (θ v).isSome → (ρ v).isSome ∨ v ∈ vs) →
        ∃ u : Fin G.size, Cube θ ⊆ Cube (G.assign u)) →
      ∃ (G' : PartialDDag V ι 𝒪 S part b) (hsz : G.size ≤ G'.size) (u_root : Fin G'.size),
        (∀ u : Fin G.size, G'.assign (u.castLE hsz) = G.assign u) ∧
        G'.assign u_root = ρ := by
  classical
  induction vs with
  | nil =>
    intro G ρ B hB hρB _ hleaves
    obtain ⟨u, hu⟩ := hleaves ρ (fun _ _ h => h) (fun _ h => (List.not_mem_nil h).elim)
      (fun _ h => Or.inl h)
    let G' := G.addInner ρ u u (fun x hx => Or.inl (hu hx)) ⟨B, hB, hρB⟩
    refine ⟨G', Nat.le_succ G.size, ⟨G.size, Nat.lt_succ_self G.size⟩,
      fun w => G.addInner_extends ρ u u _ _ w, G.addInner_last ρ u u _ _⟩
  | cons v rest ih =>
    intro G ρ B hB hρB hvsB hleaves
    by_cases hv : (ρ v).isSome
    · -- `v` is already fixed in `ρ`; skip querying `v`
      exact ih G ρ B hB hρB (fun w hw => hvsB w (List.mem_cons_of_mem _ hw))
        fun θ hθρ hθrest hθsupp => hleaves θ hθρ
          (fun w hw => by
            rcases List.mem_cons.1 hw with rfl | hwr
            · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hv
              rw [hθρ w c hc]; rfl
            · exact hθrest w hwr)
          (fun w hw => by
            rcases hθsupp w hw with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (List.mem_cons_of_mem _ h2))
    · -- Branch on `v = false` and `v = true`
      have hv_none : ρ v = none := Option.not_isSome_iff_eq_none.1 hv
      let ρ₀ : PartialAssign V := Function.update ρ v (some false)
      let ρ₁ : PartialAssign V := Function.update ρ v (some true)
      have hρcB : ∀ c : Bool, ∀ w, (Function.update ρ v (some c) w).isSome → part w ∈ B := by
        intro c w hw
        by_cases h : w = v
        · subst h; exact hvsB w List.mem_cons_self
        · rw [Function.update_of_ne h] at hw; exact hρB w hw
      have hleaves_branch : ∀ c : Bool,
          ∀ θ : PartialAssign V,
            (∀ w d, Function.update ρ v (some c) w = some d → θ w = some d) →
            (∀ w ∈ rest, (θ w).isSome) →
            (∀ w, (θ w).isSome → (Function.update ρ v (some c) w).isSome ∨ w ∈ rest) →
            ∃ u : Fin G.size, Cube θ ⊆ Cube (G.assign u) := by
        intro c θ hθc hθrest hθsupp
        refine hleaves θ ?_ ?_ ?_
        · intro w d hρw
          have hne : w ≠ v := fun heq => by subst heq; rw [hv_none] at hρw; cases hρw
          exact hθc w d (by rwa [Function.update_of_ne hne])
        · intro w hw
          rcases List.mem_cons.1 hw with rfl | hwr
          · rw [hθc w c (by simp)]; rfl
          · exact hθrest w hwr
        · intro w hw
          rcases hθsupp w hw with h1 | h2
          · by_cases heq : w = v
            · exact Or.inr (heq ▸ List.mem_cons_self)
            · rw [Function.update_of_ne heq] at h1; exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem _ h2)
      obtain ⟨G₁, hsz₁, u₀, hext₁, hu₀⟩ := ih G ρ₀ B hB (hρcB false)
        (fun w hw => hvsB w (List.mem_cons_of_mem _ hw)) (hleaves_branch false)
      obtain ⟨G₂, hsz₂, u₁, hext₂, hu₁⟩ := ih G₁ ρ₁ B hB (hρcB true)
        (fun w hw => hvsB w (List.mem_cons_of_mem _ hw)) fun θ h1 h2 h3 => by
          obtain ⟨u, hu⟩ := hleaves_branch true θ h1 h2 h3
          exact ⟨u.castLE hsz₁, by rwa [hext₁ u]⟩
      have hcov : Cube ρ ⊆ Cube (G₂.assign (u₀.castLE hsz₂)) ∪ Cube (G₂.assign u₁) := by
        rw [hext₂ u₀, hu₀, hu₁]
        intro x hx
        cases hxv : x v with
        | false =>
          left; intro w d hwd
          by_cases h : w = v
          · subst h; simp only [ρ₀, Function.update_self, Option.some.injEq] at hwd
            rw [← hwd, hxv]
          · simp only [ρ₀, Function.update_of_ne h] at hwd; exact hx w d hwd
        | true =>
          right; intro w d hwd
          by_cases h : w = v
          · subst h; simp only [ρ₁, Function.update_self, Option.some.injEq] at hwd
            rw [← hwd, hxv]
          · simp only [ρ₁, Function.update_of_ne h] at hwd; exact hx w d hwd
      let G₃ := G₂.addInner ρ (u₀.castLE hsz₂) u₁ hcov ⟨B, hB, hρB⟩
      refine ⟨G₃, le_trans (le_trans hsz₁ hsz₂) (Nat.le_succ _),
        ⟨G₂.size, Nat.lt_succ_self G₂.size⟩, ?_, G₂.addInner_last ρ _ _ _ _⟩
      intro u
      have h1 := G₂.addInner_extends ρ (u₀.castLE hsz₂) u₁ hcov ⟨B, hB, hρB⟩
        ((u.castLE hsz₁).castLE hsz₂)
      have h2 := hext₂ (u.castLE hsz₁)
      have h3 := hext₁ u
      simpa [G₃, Fin.castLE] using h1.trans (h2.trans h3)

/-- Turn a `PartialDDag` with a designated root whose assignment is `fun _ => none` into a full
`DecisionDag` of block-width `≤ b`. -/
private def PartialDDag.toDecisionDag {V ι 𝒪 : Type*} {S : (V → Bool) → 𝒪 → Prop}
    {part : V → ι} {b : ℕ}
    (G : PartialDDag V ι 𝒪 S part b) (root : Fin G.size)
    (hroot : G.assign root = fun _ => none) :
    DecisionDag V 𝒪 S where
  size := G.size
  root := root
  assign := G.assign
  root_eq := hroot
  step := G.step
  leaf_ok := G.leaf_ok
  inner_ok := G.inner_ok

end PartialDDagBuilder

/-! ### Part 3: Unconditional Box-Dag Lifting (Theorem 9) -/

section Theorem9

/-- Raw Alice and Bob coordinate sets extracted from a box label in `D`. -/
private structure RawBox (n ℓ q : ℕ) where
  X : Finset (Fin n → Fin (2 ^ (4 * q)))
  Y : Fin ℓ → Finset (Fin n → Fin (2 ^ (4 * q)) → Bool)

private noncomputable def extractRawBox {n ℓ q : ℕ} {𝒪 : Type*}
    {R : ((Fin n × Fin ℓ) → Bool) → 𝒪 → Prop}
    (D : BoxDag (indPlayer n ℓ (4 * q)) 𝒪 (relComposeInd R))
    (u : Fin D.size) : RawBox n ℓ q := by
  classical
  let A : (j : Fin (ℓ + 1)) → Set (indPlayer n ℓ (4 * q) j) :=
    Classical.choose (D.label_mem u)
  let A0 : Set (Fin n → Fin (2 ^ (4 * q))) := A 0
  let At (t : Fin ℓ) : Set (Fin n → Fin (2 ^ (4 * q)) → Bool) := A t.succ
  exact ⟨A0.toFinset, fun t => (At t).toFinset⟩

private theorem mem_label_iff_extractRawBox {n ℓ q : ℕ} {𝒪 : Type*}
    {R : ((Fin n × Fin ℓ) → Bool) → 𝒪 → Prop}
    (D : BoxDag (indPlayer n ℓ (4 * q)) 𝒪 (relComposeInd R))
    (u : Fin D.size) (x : Fin n → Fin (2 ^ (4 * q)))
    (y : Fin ℓ → Fin n → Fin (2 ^ (4 * q)) → Bool) :
    mkIndInput x y ∈ D.label u ↔
      x ∈ (extractRawBox D u).X ∧ ∀ t, y t ∈ (extractRawBox D u).Y t := by
  classical
  let A : (j : Fin (ℓ + 1)) → Set (indPlayer n ℓ (4 * q) j) :=
    Classical.choose (D.label_mem u)
  have hA : D.label u = {p | ∀ j, p j ∈ A j} := Classical.choose_spec (D.label_mem u)
  have hX : x ∈ (extractRawBox D u).X ↔ x ∈ (A 0 : Set (Fin n → Fin (2 ^ (4 * q)))) := by
    unfold extractRawBox; exact Set.mem_toFinset
  have hY : ∀ t, y t ∈ (extractRawBox D u).Y t ↔
      y t ∈ (A t.succ : Set (Fin n → Fin (2 ^ (4 * q)) → Bool)) := fun t => by
    unfold extractRawBox; exact Set.mem_toFinset
  rw [hA, hX]
  simp only [hY, Set.mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨h 0, fun t => h t.succ⟩
  · rintro ⟨hx, hy⟩ j
    refine Fin.cases ?_ ?_ j
    · exact hx
    · intro t; exact hy t

private theorem extractRawBox_root {n ℓ q : ℕ} {𝒪 : Type*}
    {R : ((Fin n × Fin ℓ) → Bool) → 𝒪 → Prop}
    (D : BoxDag (indPlayer n ℓ (4 * q)) 𝒪 (relComposeInd R)) :
    (extractRawBox D D.root).X = Finset.univ ∧
    ∀ t, (extractRawBox D D.root).Y t = Finset.univ := by
  have hmem : ∀ (x : Fin n → Fin (2 ^ (4 * q)))
      (y : Fin ℓ → Fin n → Fin (2 ^ (4 * q)) → Bool),
      x ∈ (extractRawBox D D.root).X ∧ ∀ t, y t ∈ (extractRawBox D D.root).Y t := by
    intro x y
    rw [← mem_label_iff_extractRawBox, D.root_eq]
    trivial
  refine ⟨Finset.eq_univ_iff_forall.2 fun x => (hmem x (fun _ _ _ => false)).1,
    fun t => Finset.eq_univ_iff_forall.2 fun yt =>
      (hmem (fun _ => ⟨0, Nat.two_pow_pos _⟩) (fun _ => yt)).2 t⟩

/-- Partition data computed for a single node `u` of `D` after deleting all earlier error sets. -/
private structure NodePart (n ℓ q k : ℕ) where
  X' : Finset (Fin n → Fin (2 ^ (4 * q)))
  Y' : Fin ℓ → Finset (Fin n → Fin (2 ^ (4 * q)) → Bool)
  Xerr : Finset (Fin n → Fin (2 ^ (4 * q)))
  Yerr : Fin ℓ → Finset (Fin n → Fin (2 ^ (4 * q)) → Bool)
  L : List (Piece n (2 ^ (4 * q)))
  hXsub : Xerr ⊆ X'
  hYsub : ∀ t, Yerr t ⊆ Y' t
  hXerr_le : (2 : ℝ) ^ k * #Xerr ≤ ((2 ^ (4 * q) : ℕ) : ℝ) ^ n
  hYerr_le : ∀ t, (2 : ℝ) ^ k * #(Yerr t) ≤ (2 : ℝ) ^ (n * 2 ^ (4 * q))
  hLP : ∀ p ∈ L, p.P ⊆ X' \ Xerr
  hpair : L.Pairwise (fun p₁ p₂ => Disjoint p₁.P p₂.P)
  hcov : ∀ x ∈ X' \ Xerr, ∃ p ∈ L, x ∈ p.P
  hI_le : ∀ p ∈ L, #p.I ≤ k / q
  hfix : ∀ p ∈ L, ∀ x ∈ p.P, ∀ i ∈ p.I, x i = p.α i
  hgood : ∀ p ∈ L, ∀ y : Fin ℓ → Fin n → Fin (2 ^ (4 * q)) → Bool,
    (∀ t, y t ∈ Y' t \ Yerr t) →
    let ρ : PartialAssign (Fin n × Fin ℓ) :=
      fun ⟨i, t⟩ => if i ∈ p.I then some (y t i (p.α i)) else none
    let Yp (t : Fin ℓ) := (Y' t).filter fun y' => ∀ i ∈ p.I, y' i (p.α i) = y t i (p.α i)
    (∀ t, y t ∈ Yp t) ∧ IsGoodBox n ℓ q p.P Yp ρ ∧
    (∀ i t, (ρ (i, t)).isSome → i ∈ p.I)

private def NodePart.empty {n ℓ q k : ℕ} : NodePart n ℓ q k where
  X' := ∅
  Y' := fun _ => ∅
  Xerr := ∅
  Yerr := fun _ => ∅
  L := []
  hXsub := subset_rfl
  hYsub := fun _ => subset_rfl
  hXerr_le := by simp
  hYerr_le := fun _ => by simp
  hLP := by simp
  hpair := List.Pairwise.nil
  hcov := by simp
  hI_le := by simp
  hfix := by simp
  hgood := by simp

/-- Recursively compute the error-deleted partition data at every node `u = 0, 1, ..., D.size - 1`
in topological order. -/
private noncomputable def computeNodePart {n ℓ q k : ℕ} {𝒪 : Type*}
    {R : ((Fin n × Fin ℓ) → Bool) → 𝒪 → Prop}
    (hq1 : 1 ≤ q) (hnq : n ≤ 2 ^ q) (hk : k ≤ 2 * n * q)
    (D : BoxDag (indPlayer n ℓ (4 * q)) 𝒪 (relComposeInd R))
    (u : ℕ) : NodePart n ℓ q k := by
  classical
  exact if hu : u < D.size then
    let prevX : Finset (Fin n → Fin (2 ^ (4 * q))) :=
      (Finset.univ : Finset (Fin u)).biUnion fun a => (computeNodePart hq1 hnq hk D a.val).Xerr
    let prevY (t : Fin ℓ) : Finset (Fin n → Fin (2 ^ (4 * q)) → Bool) :=
      (Finset.univ : Finset (Fin u)).biUnion fun a => (computeNodePart hq1 hnq hk D a.val).Yerr t
    let raw := extractRawBox D ⟨u, hu⟩
    let X' := raw.X \ prevX
    let Y' := fun t => raw.Y t \ prevY t
    let h := lemma17_box_partition hq1 hnq hk X' Y'
    let Xerr := Classical.choose h
    let h1 := Classical.choose_spec h
    let Yerr := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let L := Classical.choose h2
    let hspec := Classical.choose_spec h2
    ⟨X', Y', Xerr, Yerr, L, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1,
      hspec.2.2.2.2.1, hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2⟩
  else
    NodePart.empty
termination_by u

private theorem computeNodePart_X'_eq {n ℓ q k : ℕ} {𝒪 : Type*}
    {R : ((Fin n × Fin ℓ) → Bool) → 𝒪 → Prop}
    (hq1 : 1 ≤ q) (hnq : n ≤ 2 ^ q) (hk : k ≤ 2 * n * q)
    (D : BoxDag (indPlayer n ℓ (4 * q)) 𝒪 (relComposeInd R))
    (u : Fin D.size) (x : Fin n → Fin (2 ^ (4 * q))) :
    x ∈ (computeNodePart hq1 hnq hk D u.val).X' ↔
      x ∈ (extractRawBox D u).X ∧
      ∀ (a : ℕ), a < u.val → x ∉ (computeNodePart hq1 hnq hk D a).Xerr := by
  classical
  rw [computeNodePart]
  simp only [u.isLt, ↓reduceDIte, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and,
    not_exists]
  constructor
  · rintro ⟨hx, hno⟩; exact ⟨hx, fun a ha => hno ⟨a, ha⟩⟩
  · rintro ⟨hx, hno⟩; exact ⟨hx, fun a => hno a.val a.isLt⟩

private theorem computeNodePart_Y'_eq {n ℓ q k : ℕ} {𝒪 : Type*}
    {R : ((Fin n × Fin ℓ) → Bool) → 𝒪 → Prop}
    (hq1 : 1 ≤ q) (hnq : n ≤ 2 ^ q) (hk : k ≤ 2 * n * q)
    (D : BoxDag (indPlayer n ℓ (4 * q)) 𝒪 (relComposeInd R))
    (u : Fin D.size) (t : Fin ℓ) (yt : Fin n → Fin (2 ^ (4 * q)) → Bool) :
    yt ∈ (computeNodePart hq1 hnq hk D u.val).Y' t ↔
      yt ∈ (extractRawBox D u).Y t ∧
      ∀ (a : ℕ), a < u.val → yt ∉ (computeNodePart hq1 hnq hk D a).Yerr t := by
  classical
  rw [computeNodePart]
  simp only [u.isLt, ↓reduceDIte, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and,
    not_exists]
  constructor
  · rintro ⟨hy, hno⟩; exact ⟨hy, fun a ha => hno ⟨a, ha⟩⟩
  · rintro ⟨hy, hno⟩; exact ⟨hy, fun a => hno a.val a.isLt⟩

/-- The finite set of all partial assignments realized by structured boxes at node `u`. -/
private noncomputable def nodeBoxAssigns {n ℓ q k : ℕ} (np : NodePart n ℓ q k) :
    Finset (PartialAssign (Fin n × Fin ℓ)) := by
  classical
  exact Finset.univ.filter fun ρ =>
    ∃ p ∈ np.L, ∃ y : Fin ℓ → Fin n → Fin (2 ^ (4 * q)) → Bool,
      (∀ t, y t ∈ np.Y' t \ np.Yerr t) ∧
      ρ = fun ⟨i, t⟩ => if i ∈ p.I then some (y t i (p.α i)) else none

/-- **Theorem 9 (Direct Simulation)**: Given a box dag `D` for `R ∘ IND_{ℓ × 2^(4q)}^n` of size
`S` with `2 * S ≤ 2 ^ k` and `k ≤ 2 * n * q`, where `64 * (2 * max n ℓ) * n ^ 2 ≤ 2 ^ q` and
`4 ≤ q`, there exists a decision dag solving `R` of block-width at most `3 * (k / q)`. -/
theorem theorem9_boxDag_to_decisionDag {n ℓ q k : ℕ} {𝒪 : Type*}
    {R : ((Fin n × Fin ℓ) → Bool) → 𝒪 → Prop}
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hq4 : 4 ≤ q)
    (hq : 64 * (2 * max n ℓ) * n ^ 2 ≤ 2 ^ q)
    (D : BoxDag (indPlayer n ℓ (4 * q)) 𝒪 (relComposeInd R))
    (hS : 2 * D.size ≤ 2 ^ k) (hk : k ≤ 2 * n * q) :
    ∃ D' : DecisionDag (Fin n × Fin ℓ) 𝒪 R, D'.BlockWidthLE Prod.fst (3 * (k / q)) := by
  classical
  have hq1 : 1 ≤ q := by omega
  have hnq : n ≤ 2 ^ q := by
    have hc : 1 ≤ 2 * max n ℓ := by omega
    have h1 : n ≤ 64 * (2 * max n ℓ) * n ^ 2 := by
      have : 1 ≤ 64 * (2 * max n ℓ) * n := Nat.mul_pos (Nat.mul_pos (by omega) hc) hn
      nlinarith [Nat.pow_two n]
    exact h1.trans hq
  let np (u : ℕ) : NodePart n ℓ q k := computeNodePart hq1 hnq hk D u
  -- Helper: add a single structured box `(P, Q, ρ)` inside `(np u).X' × ∏_t (np u).Y' t`
  -- to a `PartialDDag` that already contains all boxes of nodes `< u`.
  have haddBox :
      ∀ (u : Fin D.size)
        (G : PartialDDag (Fin n × Fin ℓ) (Fin n) 𝒪 R Prod.fst (3 * (k / q)))
        (_hprev : ∀ (v : Fin D.size), v.val < u.val →
          ∀ ω ∈ nodeBoxAssigns (np v.val), ∃ w : Fin G.size, G.assign w = ω)
        (P : Finset (Fin n → Fin (2 ^ (4 * q))))
        (Q : Fin ℓ → Finset (Fin n → Fin (2 ^ (4 * q)) → Bool))
        (ρ : PartialAssign (Fin n × Fin ℓ))
        (I₀ : Finset (Fin n)),
        P ⊆ (np u.val).X' →
        (∀ t, Q t ⊆ (np u.val).Y' t) →
        IsGoodBox n ℓ q P Q ρ →
        #I₀ ≤ k / q →
        (∀ i t, (ρ (i, t)).isSome → i ∈ I₀) →
        ∃ (G' : PartialDDag (Fin n × Fin ℓ) (Fin n) 𝒪 R Prod.fst (3 * (k / q)))
          (hsz : G.size ≤ G'.size) (u_root : Fin G'.size),
          (∀ w : Fin G.size, G'.assign (w.castLE hsz) = G.assign w) ∧
          G'.assign u_root = ρ := by
    intro u G hprev P Q ρ I₀ hPX hQY hgood hI₀ hρI₀
    obtain ⟨_, x₀, hx₀P, hx₀cov⟩ := lemma15_structuredBox_fullRange hn hℓ hq4 hq hgood
    have hx₀X' : x₀ ∈ (np u.val).X' := hPX hx₀P
    cases hstep : D.step u with
    | inl o =>
      have hleaf : ∀ z ∈ Cube ρ, R z o := by
        intro z hz
        obtain ⟨y, hyQ, hyz⟩ := hx₀cov z hz
        have hmem : mkIndInput x₀ y ∈ D.label u := by
          rw [mem_label_iff_extractRawBox]
          exact ⟨((computeNodePart_X'_eq hq1 hnq hk D u x₀).1 hx₀X').1,
            fun t => ((computeNodePart_Y'_eq hq1 hnq hk D u t (y t)).1 (hQY t (hyQ t))).1⟩
        have hrel := D.leaf_ok u o hstep (mkIndInput x₀ y) hmem
        simpa [relComposeInd_iff, hyz] using hrel
      have hbw : ρ.BlockWidthLE Prod.fst (3 * (k / q)) :=
        ⟨I₀, by omega, fun ⟨i, t⟩ h => hρI₀ i t h⟩
      let G' := G.addLeaf ρ o hleaf hbw
      exact ⟨G', Nat.le_succ G.size, ⟨G.size, Nat.lt_succ_self G.size⟩,
        fun w => G.addLeaf_extends ρ o hleaf hbw w, G.addLeaf_last ρ o hleaf hbw⟩
    | inr vw =>
      rcases vw with ⟨v₁, v₂⟩
      let u₁ : Fin D.size := v₁.castLE (Nat.le_of_lt u.isLt)
      let u₂ : Fin D.size := v₂.castLE (Nat.le_of_lt u.isLt)
      -- For each child `u_r`, find the unique piece (if any) containing `x₀`.
      let childI (ur : Fin D.size) : Finset (Fin n) :=
        if h : ∃ p ∈ (np ur.val).L, x₀ ∈ p.P then (Classical.choose h).I else ∅
      have hchildI_le : ∀ ur : Fin D.size, #(childI ur) ≤ k / q := by
        intro ur; dsimp only [childI]
        split_ifs with h
        · exact (np ur.val).hI_le _ (Classical.choose_spec h).1
        · simp
      have hchild_hit : ∀ (ur : Fin D.size), ur.val < u.val →
          ∀ (y : Fin ℓ → Fin n → Fin (2 ^ (4 * q)) → Bool),
          (∀ t, y t ∈ Q t) →
          mkIndInput x₀ y ∈ D.label ur →
          ∃ ω ∈ nodeBoxAssigns (np ur.val),
            (∀ i t, (ω (i, t)).isSome → i ∈ childI ur) ∧
            indEval (mkIndInput x₀ y) ∈ Cube ω := by
        intro ur hur y hyQ hmem_ur
        rw [mem_label_iff_extractRawBox] at hmem_ur
        have hx₀_spec := (computeNodePart_X'_eq hq1 hnq hk D u x₀).1 hx₀X'
        have hx₀_ur : x₀ ∈ (np ur.val).X' \ (np ur.val).Xerr := by
          refine Finset.mem_sdiff.2 ⟨?_, hx₀_spec.2 ur.val hur⟩
          rw [computeNodePart_X'_eq]
          exact ⟨hmem_ur.1, fun a ha => hx₀_spec.2 a (lt_trans ha hur)⟩
        have hy_ur : ∀ t, y t ∈ (np ur.val).Y' t \ (np ur.val).Yerr t := by
          intro t
          have hyt_spec := (computeNodePart_Y'_eq hq1 hnq hk D u t (y t)).1 (hQY t (hyQ t))
          refine Finset.mem_sdiff.2 ⟨?_, hyt_spec.2 ur.val hur⟩
          rw [computeNodePart_Y'_eq]
          exact ⟨hmem_ur.2 t, fun a ha => hyt_spec.2 a (lt_trans ha hur)⟩
        obtain ⟨p, hpL, hx₀p⟩ := (np ur.val).hcov x₀ hx₀_ur
        have hex : ∃ p' ∈ (np ur.val).L, x₀ ∈ p'.P := ⟨p, hpL, hx₀p⟩
        -- By pairwise disjointness of `(np ur.val).L`, `Classical.choose hex = p`!
        have hp_eq : Classical.choose hex = p := by
          have hpair := (np ur.val).hpair
          have hc1 := Classical.choose_spec hex
          by_contra hne
          have hdisj : Disjoint (Classical.choose hex).P p.P := by
            have hall : ∀ (ls : List (Piece n (2 ^ (4 * q)))),
                ls.Pairwise (fun a b => Disjoint a.P b.P) →
                ∀ a ∈ ls, ∀ b ∈ ls, a ≠ b → Disjoint a.P b.P := by
              intro ls hls
              induction hls with
              | nil => intro _ ha; exact (List.not_mem_nil ha).elim
              | @cons h t hh ht ih =>
                intro a ha b hb hab
                rcases List.mem_cons.1 ha with rfl | hat
                · rcases List.mem_cons.1 hb with rfl | hbt
                  · exact (hab rfl).elim
                  · exact hh b hbt
                · rcases List.mem_cons.1 hb with rfl | hbt
                  · exact (hh a hat).symm
                  · exact ih a hat b hbt hab
            exact hall _ hpair _ hc1.1 _ hpL hne
          exact Finset.disjoint_left.1 hdisj hc1.2 hx₀p
        have hI_eq : childI ur = p.I := by
          simp only [childI, hex, ↓reduceDIte, hp_eq]
        let ω : PartialAssign (Fin n × Fin ℓ) :=
          fun ⟨i, t⟩ => if i ∈ p.I then some (y t i (p.α i)) else none
        have hω_mem : ω ∈ nodeBoxAssigns (np ur.val) := by
          simp only [nodeBoxAssigns, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨p, hpL, y, hy_ur, rfl⟩
        refine ⟨ω, hω_mem, ?_, ?_⟩
        · intro i t hsome
          rw [hI_eq]
          dsimp only [ω] at hsome
          by_contra hni; simp [hni] at hsome
        · intro ⟨i, t⟩ b hωb
          dsimp only [ω] at hωb
          by_cases hi : i ∈ p.I
          · simp only [hi, ↓reduceIte, Option.some.injEq] at hωb
            have hxα : x₀ i = p.α i := (np ur.val).hfix p hpL x₀ hx₀p i hi
            change y t i (x₀ i) = b
            rwa [hxα]
          · simp [hi] at hωb
      let B : Finset (Fin n) := I₀ ∪ childI u₁ ∪ childI u₂
      have hB_le : B.card ≤ 3 * (k / q) := by
        dsimp only [B]
        have h1 : #(I₀ ∪ childI u₁ ∪ childI u₂) ≤ #(I₀ ∪ childI u₁) + #(childI u₂) :=
          Finset.card_union_le _ _
        have h2 : #(I₀ ∪ childI u₁) ≤ #I₀ + #(childI u₁) := Finset.card_union_le _ _
        have h3 := hchildI_le u₁
        have h4 := hchildI_le u₂
        omega
      let vs : List (Fin n × Fin ℓ) := (B ×ˢ (Finset.univ : Finset (Fin ℓ))).toList
      have hρB : ∀ v : Fin n × Fin ℓ, (ρ v).isSome → v.1 ∈ B := fun ⟨i, t⟩ h =>
        Finset.mem_union_left _ (Finset.mem_union_left _ (hρI₀ i t h))
      have hvsB : ∀ v ∈ vs, v.1 ∈ B := fun v hv =>
        (Finset.mem_product.1 (Finset.mem_toList.1 hv)).1
      refine G.addDecisionTree vs ρ B hB_le hρB hvsB ?_
      intro θ hθρ hθvs _
      -- Pick a witness `z ∈ Cube θ ⊆ Cube ρ`, lift to `(x₀, y)`, route to child `u₁` or `u₂`.
      let z : (Fin n × Fin ℓ) → Bool := fun v => (θ v).getD false
      have hzθ : z ∈ Cube θ := fun v b hb => by simp [z, hb]
      have hzρ : z ∈ Cube ρ := fun v b hb => hzθ v b (hθρ v b hb)
      obtain ⟨y, hyQ, hyz⟩ := hx₀cov z hzρ
      have hmem_u : mkIndInput x₀ y ∈ D.label u := by
        rw [mem_label_iff_extractRawBox]
        exact ⟨((computeNodePart_X'_eq hq1 hnq hk D u x₀).1 hx₀X').1,
          fun t => ((computeNodePart_Y'_eq hq1 hnq hk D u t (y t)).1 (hQY t (hyQ t))).1⟩
      have hdisj_u := D.inner_ok u v₁ v₂ hstep hmem_u
      have hroute : ∃ (ur : Fin D.size), ur.val < u.val ∧
          childI ur ⊆ B ∧ mkIndInput x₀ y ∈ D.label ur := by
        rcases hdisj_u with h1 | h2
        · exact ⟨u₁, v₁.isLt, fun i hi => Finset.mem_union_left _ (Finset.mem_union_right _ hi), h1⟩
        · exact ⟨u₂, v₂.isLt, fun i hi => Finset.mem_union_right _ hi, h2⟩
      obtain ⟨ur, hur, hIsub, hmem_ur⟩ := hroute
      obtain ⟨ω, hωmem, hωI, hzω⟩ := hchild_hit ur hur y hyQ hmem_ur
      rw [hyz] at hzω
      obtain ⟨w, hw⟩ := hprev ur hur ω hωmem
      refine ⟨w, ?_⟩
      rw [hw]
      intro z' hz' ⟨i, t⟩ b hωb
      have hiB : i ∈ B := hIsub (hωI i t (by rw [hωb]; rfl))
      have hit_vs : (i, t) ∈ vs :=
        Finset.mem_toList.2 (Finset.mem_product.2 ⟨hiB, Finset.mem_univ t⟩)
      obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 (hθvs (i, t) hit_vs)
      have hz_eq : z (i, t) = b' := hzθ (i, t) b' hb'
      have hz_eq' : z (i, t) = b := hzω (i, t) b hωb
      have hbb : b' = b := hz_eq.symm.trans hz_eq'
      rw [← hbb]
      exact hz' (i, t) b' hb'
  -- Build the `PartialDDag` bottom-up over `s = 0, 1, ..., D.size`.
  have hbuild : ∀ s ≤ D.size,
      ∃ G : PartialDDag (Fin n × Fin ℓ) (Fin n) 𝒪 R Prod.fst (3 * (k / q)),
        ∀ (u : Fin D.size), u.val < s →
          ∀ ω ∈ nodeBoxAssigns (np u.val), ∃ w : Fin G.size, G.assign w = ω := by
    intro s
    induction s with
    | zero => intro _; exact ⟨PartialDDag.empty, fun u hu => by omega⟩
    | succ s ih =>
      intro hs
      obtain ⟨G₀, hG₀⟩ := ih (Nat.le_of_succ_le hs)
      let u : Fin D.size := ⟨s, hs⟩
      -- Add every `ρ ∈ (nodeBoxAssigns (np s)).toList` to `G₀`.
      have haddList : ∀ (ls : List (PartialAssign (Fin n × Fin ℓ))),
          (∀ ρ ∈ ls, ρ ∈ nodeBoxAssigns (np s)) →
          ∃ (G : PartialDDag (Fin n × Fin ℓ) (Fin n) 𝒪 R Prod.fst (3 * (k / q)))
            (hsz : G₀.size ≤ G.size),
            (∀ w : Fin G₀.size, G.assign (w.castLE hsz) = G₀.assign w) ∧
            (∀ ρ ∈ ls, ∃ w : Fin G.size, G.assign w = ρ) := by
        intro ls
        induction ls with
        | nil => intro _; exact ⟨G₀, le_rfl, fun _ => rfl, fun _ h => (List.not_mem_nil h).elim⟩
        | cons ρ rest ihl =>
          intro hmem
          obtain ⟨G₁, hsz₁, hext₁, hrest⟩ := ihl fun r hr => hmem r (List.mem_cons_of_mem _ hr)
          have hρ_in := hmem ρ List.mem_cons_self
          simp only [nodeBoxAssigns, Finset.mem_filter, Finset.mem_univ, true_and] at hρ_in
          obtain ⟨p, hpL, y, hy, rfl⟩ := hρ_in
          let Yp (t : Fin ℓ) :=
            ((np s).Y' t).filter fun y' => ∀ i ∈ p.I, y' i (p.α i) = y t i (p.α i)
          have hgood := (np s).hgood p hpL y hy
          have hprev₁ : ∀ (v : Fin D.size), v.val < u.val →
              ∀ ω ∈ nodeBoxAssigns (np v.val), ∃ w : Fin G₁.size, G₁.assign w = ω := by
            intro v hv ω hω
            obtain ⟨w, hw⟩ := hG₀ v hv ω hω
            exact ⟨w.castLE hsz₁, (hext₁ w).trans hw⟩
          obtain ⟨G₂, hsz₂, u_root, hext₂, hu_root⟩ :=
            haddBox u G₁ hprev₁ p.P Yp
              (fun ⟨i, t⟩ => if i ∈ p.I then some (y t i (p.α i)) else none) p.I
              ((np s).hLP p hpL |>.trans Finset.sdiff_subset)
              (fun t => Finset.filter_subset _ _)
              hgood.2.1 ((np s).hI_le p hpL) hgood.2.2
          refine ⟨G₂, le_trans hsz₁ hsz₂,
            fun w => by simpa [Fin.castLE] using (hext₂ (w.castLE hsz₁)).trans (hext₁ w),
            fun r hr => ?_⟩
          rcases List.mem_cons.1 hr with rfl | hrr
          · exact ⟨u_root, hu_root⟩
          · obtain ⟨w, hw⟩ := hrest r hrr
            exact ⟨w.castLE hsz₂, (hext₂ w).trans hw⟩
      obtain ⟨G₁, hsz₁, hext₁, hlist⟩ :=
        haddList (nodeBoxAssigns (np s)).toList fun r hr => Finset.mem_toList.1 hr
      refine ⟨G₁, fun v hv ω hω => ?_⟩
      by_cases hvs : v.val < s
      · obtain ⟨w, hw⟩ := hG₀ v hvs ω hω
        exact ⟨w.castLE hsz₁, (hext₁ w).trans hw⟩
      · have hv_eq : v.val = s := by omega
        rw [hv_eq] at hω
        exact hlist ω (Finset.mem_toList.2 hω)
  obtain ⟨G_all, hG_all⟩ := hbuild D.size le_rfl
  -- Finally, show the error-deleted root box `(np D.root.val).X' × ∏_t (np D.root.val).Y' t`
  -- is `∅`-structured by Lemma 16, and add the root node to `G_all`!
  have hroot_raw := extractRawBox_root D
  have hroot_X : ((2 ^ (4 * q) : ℕ) : ℝ) ^ n ≤ 2 * #((np D.root.val).X') := by
    let prevX : Finset (Fin n → Fin (2 ^ (4 * q))) :=
      (Finset.univ : Finset (Fin D.root.val)).biUnion fun a => (np a.val).Xerr
    have hXeq : (np D.root.val).X' = Finset.univ \ prevX := by
      ext x; rw [computeNodePart_X'_eq, hroot_raw.1]
      simp only [Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_biUnion, not_exists, prevX]
      exact ⟨fun h a => h a.val a.isLt, fun h a ha => h ⟨a, ha⟩⟩
    have hcard_univ : #(Finset.univ : Finset (Fin n → Fin (2 ^ (4 * q)))) = (2 ^ (4 * q)) ^ n := by
      simp [Fintype.card_pi, Finset.prod_const]
    have hprev_bound : (2 : ℝ) ^ k * #(prevX) ≤ (D.size : ℝ) * ((2 ^ (4 * q) : ℕ) : ℝ) ^ n := by
      have hbi : (#prevX : ℝ) ≤ ∑ a : Fin D.root.val, (#((np a.val).Xerr) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      calc (2 : ℝ) ^ k * #prevX
          ≤ (2 : ℝ) ^ k * ∑ a : Fin D.root.val, (#((np a.val).Xerr) : ℝ) :=
            mul_le_mul_of_nonneg_left hbi (by positivity)
        _ = ∑ a : Fin D.root.val, (2 : ℝ) ^ k * (#((np a.val).Xerr) : ℝ) := Finset.mul_sum _ _ _
        _ ≤ ∑ _a : Fin D.root.val, ((2 ^ (4 * q) : ℕ) : ℝ) ^ n :=
            Finset.sum_le_sum fun a _ => (np a.val).hXerr_le
        _ = (D.root.val : ℝ) * ((2 ^ (4 * q) : ℕ) : ℝ) ^ n := by simp
        _ ≤ (D.size : ℝ) * ((2 ^ (4 * q) : ℕ) : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt D.root.isLt) (by positivity)
    have hprev_half : 2 * (#prevX : ℝ) ≤ ((2 ^ (4 * q) : ℕ) : ℝ) ^ n := by
      have hS_real : (2 * D.size : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hS
      have hcomb : (2 : ℝ) ^ k * (2 * (#prevX : ℝ)) ≤
          (2 : ℝ) ^ k * ((2 ^ (4 * q) : ℕ) : ℝ) ^ n := by
        calc (2 : ℝ) ^ k * (2 * (#prevX : ℝ))
            = 2 * ((2 : ℝ) ^ k * #prevX) := by ring
          _ ≤ 2 * ((D.size : ℝ) * ((2 ^ (4 * q) : ℕ) : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left hprev_bound (by positivity)
          _ = (2 * D.size : ℝ) * ((2 ^ (4 * q) : ℕ) : ℝ) ^ n := by ring
          _ ≤ (2 : ℝ) ^ k * ((2 ^ (4 * q) : ℕ) : ℝ) ^ n :=
              mul_le_mul_of_nonneg_right hS_real (by positivity)
      exact le_of_mul_le_mul_left hcomb (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)
    have hcard_sdiff : #((np D.root.val).X') + #prevX = (2 ^ (4 * q)) ^ n := by
      rw [hXeq, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), hcard_univ]
    have hcard_real : (#((np D.root.val).X') : ℝ) + (#prevX : ℝ) = ((2 ^ (4 * q) : ℕ) : ℝ) ^ n := by
      exact_mod_cast hcard_sdiff
    linarith
  have hroot_Y : ∀ t : Fin ℓ, (2 : ℝ) ^ (n * 2 ^ (4 * q)) ≤ 2 * #((np D.root.val).Y' t) := by
    intro t
    let prevY : Finset (Fin n → Fin (2 ^ (4 * q)) → Bool) :=
      (Finset.univ : Finset (Fin D.root.val)).biUnion fun a => (np a.val).Yerr t
    have hYeq : (np D.root.val).Y' t = Finset.univ \ prevY := by
      ext y; rw [computeNodePart_Y'_eq, hroot_raw.2 t]
      simp only [Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_biUnion, not_exists, prevY]
      exact ⟨fun h a => h a.val a.isLt, fun h a ha => h ⟨a, ha⟩⟩
    have hcard_univ : #(Finset.univ : Finset (Fin n → Fin (2 ^ (4 * q)) → Bool)) =
        2 ^ (n * 2 ^ (4 * q)) := by
      simp [Fintype.card_pi, Finset.prod_const, ← pow_mul, mul_comm]
    have hprev_bound : (2 : ℝ) ^ k * #(prevY) ≤ (D.size : ℝ) * (2 : ℝ) ^ (n * 2 ^ (4 * q)) := by
      have hbi : (#prevY : ℝ) ≤ ∑ a : Fin D.root.val, (#((np a.val).Yerr t) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      calc (2 : ℝ) ^ k * #prevY
          ≤ (2 : ℝ) ^ k * ∑ a : Fin D.root.val, (#((np a.val).Yerr t) : ℝ) :=
            mul_le_mul_of_nonneg_left hbi (by positivity)
        _ = ∑ a : Fin D.root.val, (2 : ℝ) ^ k * (#((np a.val).Yerr t) : ℝ) := Finset.mul_sum _ _ _
        _ ≤ ∑ _a : Fin D.root.val, (2 : ℝ) ^ (n * 2 ^ (4 * q)) :=
            Finset.sum_le_sum fun a _ => (np a.val).hYerr_le t
        _ = (D.root.val : ℝ) * (2 : ℝ) ^ (n * 2 ^ (4 * q)) := by simp
        _ ≤ (D.size : ℝ) * (2 : ℝ) ^ (n * 2 ^ (4 * q)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt D.root.isLt) (by positivity)
    have hprev_half : 2 * (#prevY : ℝ) ≤ (2 : ℝ) ^ (n * 2 ^ (4 * q)) := by
      have hS_real : (2 * D.size : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hS
      have hcomb : (2 : ℝ) ^ k * (2 * (#prevY : ℝ)) ≤
          (2 : ℝ) ^ k * (2 : ℝ) ^ (n * 2 ^ (4 * q)) := by
        calc (2 : ℝ) ^ k * (2 * (#prevY : ℝ))
            = 2 * ((2 : ℝ) ^ k * #prevY) := by ring
          _ ≤ 2 * ((D.size : ℝ) * (2 : ℝ) ^ (n * 2 ^ (4 * q))) :=
              mul_le_mul_of_nonneg_left hprev_bound (by positivity)
          _ = (2 * D.size : ℝ) * (2 : ℝ) ^ (n * 2 ^ (4 * q)) := by ring
          _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (n * 2 ^ (4 * q)) :=
              mul_le_mul_of_nonneg_right hS_real (by positivity)
      exact le_of_mul_le_mul_left hcomb (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)
    have hcard_sdiff : #((np D.root.val).Y' t) + #prevY = 2 ^ (n * 2 ^ (4 * q)) := by
      rw [hYeq, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), hcard_univ]
    have hcard_real : (#((np D.root.val).Y' t) : ℝ) + (#prevY : ℝ) =
        (2 : ℝ) ^ (n * 2 ^ (4 * q)) := by
      exact_mod_cast hcard_sdiff
    linarith
  have hroot_good : IsGoodBox n ℓ q (np D.root.val).X' (np D.root.val).Y' (fun _ => none) :=
    lemma16_structuredBox_largeness hn hq1 hroot_X hroot_Y
  obtain ⟨G_fin, _, u_root, _, hroot_assign⟩ :=
    haddBox D.root G_all (fun v _ => hG_all v v.isLt)
      (np D.root.val).X' (np D.root.val).Y' (fun _ => none) ∅
      subset_rfl (fun _ => subset_rfl) hroot_good (by simp) (by simp)
  exact ⟨G_fin.toDecisionDag u_root hroot_assign, G_fin.bw_ok⟩

/-- **Theorem 9 (Box-Dag Size Lower Bound)**: If `R` admits no decision dag of block-width at
most `b` (`b ≤ n`), then every `(ℓ + 1)`-party box dag solving `R ∘ IND_{ℓ × 2^(4q)}^n` has
size satisfying `2 ^ (q * (b / 3)) < 2 * D.size` (i.e., `D.size ≥ m ^ Ω(b)` for `m = 2^(4q)`). -/
theorem theorem9_boxDag_lifting {n ℓ q b : ℕ} {𝒪 : Type*}
    {R : ((Fin n × Fin ℓ) → Bool) → 𝒪 → Prop}
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hq4 : 4 ≤ q)
    (hq : 64 * (2 * max n ℓ) * n ^ 2 ≤ 2 ^ q) (hb : b ≤ n)
    (hhard : ¬ ∃ D' : DecisionDag (Fin n × Fin ℓ) 𝒪 R, D'.BlockWidthLE Prod.fst b)
    (D : BoxDag (indPlayer n ℓ (4 * q)) 𝒪 (relComposeInd R)) :
    2 ^ (q * (b / 3)) < 2 * D.size := by
  have hDpos : 1 ≤ D.size := Nat.pos_of_ne_zero fun h0 => (h0 ▸ D.root).elim0
  let k := Nat.clog 2 (2 * D.size)
  have hS : 2 * D.size ≤ 2 ^ k := Nat.le_pow_clog (by omega) (2 * D.size)
  have hk_pos : 1 ≤ k := by
    have : 1 < 2 * D.size := by omega
    exact Nat.clog_pos (by omega) this
  have hpow_lt : 2 ^ (k - 1) < 2 * D.size := by
    by_contra hle
    push Not at hle
    have := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).2 hle
    omega
  have hexp_le : q * (b / 3) ≤ k - 1 := by
    by_cases hk : k ≤ 2 * n * q
    · obtain ⟨D', hbw⟩ := theorem9_boxDag_to_decisionDag hn hℓ hq4 hq D hS hk
      have hlt : b < 3 * (k / q) := by
        by_contra hle
        push Not at hle
        exact hhard ⟨D', fun u => by
          obtain ⟨B, hBc, hB⟩ := hbw u
          exact ⟨B, hBc.trans hle, hB⟩⟩
      have hdiv : b / 3 + 1 ≤ k / q := by omega
      have hmul : q * (b / 3 + 1) ≤ k := by
        calc q * (b / 3 + 1) ≤ q * (k / q) := Nat.mul_le_mul_left q hdiv
          _ ≤ k := Nat.mul_div_le k q
      have : q * (b / 3) + q ≤ k := by nlinarith
      omega
    · have : q * (b / 3) ≤ 2 * n * q := by
        have h1 : b / 3 ≤ n := le_trans (Nat.div_le_self b 3) hb
        have h2 : q * (b / 3) ≤ q * n := Nat.mul_le_mul_left q h1
        nlinarith
      omega
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hexp_le) hpow_lt

/-- Monotone variable partition matching `encodeIndInput`: Alice owns `< n * d`, Bob `t` owns
`[n * d + t * (n * 2^d), n * d + (t + 1) * (n * 2^d))`, and higher dummy variables go to the
last player. -/
private def indVarPart (n ℓ d : ℕ) (v : ℕ) : Fin (ℓ + 1) :=
  if v < n * d then 0
  else if n * 2 ^ d = 0 then ⟨ℓ, Nat.lt_succ_self ℓ⟩
  else
    let t := (v - n * d) / (n * 2 ^ d)
    if ht : t < ℓ then ⟨t + 1, Nat.succ_lt_succ ht⟩ else ⟨ℓ, Nat.lt_succ_self ℓ⟩

private theorem indVarPart_le_of_le (n ℓ d : ℕ) {u v : ℕ} (h : u ≤ v) :
    indVarPart n ℓ d u ≤ indVarPart n ℓ d v := by
  rw [Fin.le_def]
  unfold indVarPart
  by_cases hu : u < n * d
  · simp [hu]
  · have hv : ¬ v < n * d := by omega
    simp only [hu, hv, ↓reduceIte]
    by_cases h0 : n * 2 ^ d = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hdiv : (u - n * d) / (n * 2 ^ d) ≤ (v - n * d) / (n * 2 ^ d) :=
        Nat.div_le_div_right (by omega)
      split_ifs <;> simp <;> omega

private theorem indVarPart_mono (n ℓ d : ℕ) :
    PartitionAgreesWithOrder id (indVarPart n ℓ d) := by
  intro u v hlt
  by_contra hge
  push Not at hge
  exact not_le.2 hlt (indVarPart_le_of_le n ℓ d hge)

/-- Per-player encoding from `indPlayer n ℓ d j` to Boolean assignments on the variables owned
by player `j` under `indVarPart n ℓ d`. -/
private def indPlayerEncode {n ℓ d : ℕ} (j : Fin (ℓ + 1)) (x : indPlayer n ℓ d j) :
    {v : ℕ // indVarPart n ℓ d v = j} → Bool :=
  Fin.cases
    (fun (xA : Fin n → Fin (2 ^ d)) (v : {v : ℕ // indVarPart n ℓ d v = 0}) =>
      if d = 0 then false
      else
        let i := v.1 / d
        let b := v.1 % d
        if hi : i < n then Nat.testBit (xA ⟨i, hi⟩).val b else false)
    (fun (t : Fin ℓ) (xB : Fin n → Fin (2 ^ d) → Bool)
        (v : {v : ℕ // indVarPart n ℓ d v = t.succ}) =>
      if v.1 < n * d then false
      else if n * 2 ^ d = 0 then false
      else
        let off := v.1 - n * d
        if off / (n * 2 ^ d) = t.val then
          let rem := off % (n * 2 ^ d)
          let i := rem / 2 ^ d
          let a := rem % 2 ^ d
          if hi : i < n then
            if ha : a < 2 ^ d then xB ⟨i, hi⟩ ⟨a, ha⟩ else false
          else false
        else false)
    j x

private theorem indPlayerEncode_congr {n ℓ d : ℕ}
    (p : (j : Fin (ℓ + 1)) → indPlayer n ℓ d j) (v : ℕ)
    {j₁ j₂ : Fin (ℓ + 1)} (h : j₁ = j₂) (hv : indVarPart n ℓ d v = j₁) :
    indPlayerEncode j₁ (p j₁) ⟨v, hv⟩ = indPlayerEncode j₂ (p j₂) ⟨v, hv.trans h⟩ := by
  subst h; rfl

private theorem assembleInput_indPlayerEncode {n ℓ d : ℕ}
    (p : (j : Fin (ℓ + 1)) → indPlayer n ℓ d j) :
    assembleInput (indVarPart n ℓ d) (fun j => indPlayerEncode j (p j)) =
      encodeIndInput p := by
  funext v
  rw [assembleInput_apply]
  by_cases hv : v < n * d
  · have hpart : indVarPart n ℓ d v = 0 := by simp [indVarPart, hv]
    rw [indPlayerEncode_congr p v hpart rfl]
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with rfl | hd; · simp at hv
      exact hd
    have hi : v / d < n := (Nat.div_lt_iff_lt_mul hd).2 hv
    have hj : v % d < d := Nat.mod_lt v hd
    have hveq : v = varAlice d (v / d) (v % d) := by
      rw [varAlice_eq, Nat.mul_comm, Nat.div_add_mod]
    conv_rhs => rw [hveq, encodeIndInput_varAlice p hi hj]
    change (if d = 0 then false
      else if hi' : v / d < n then Nat.testBit (indAlice p ⟨v / d, hi'⟩).val (v % d) else false) = _
    simp [Nat.ne_of_gt hd, hi]
  · by_cases h0 : n * 2 ^ d = 0
    · have hge : indNumVars n ℓ d ≤ v := by
        rw [indNumVars_eq, h0, Nat.mul_zero, Nat.add_zero]; omega
      rw [encodeIndInput_of_ge_indNumVars p hge]
      have hpart : indVarPart n ℓ d v = ⟨ℓ, Nat.lt_succ_self ℓ⟩ := by simp [indVarPart, hv, h0]
      rw [indPlayerEncode_congr p v hpart rfl]
      have hn0 : n = 0 := by
        have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
        rcases Nat.mul_eq_zero.1 h0 with hn | h2
        · exact hn
        · omega
      cases ℓ with
      | zero =>
        change (if d = 0 then false
          else if hi : v / d < n then Nat.testBit (indAlice p ⟨v / d, hi⟩).val (v % d)
          else false) = false
        simp [hn0]
      | succ ℓ' =>
        have hsucc : (⟨ℓ' + 1, Nat.lt_succ_self (ℓ' + 1)⟩ : Fin (ℓ' + 2)) =
            (⟨ℓ', Nat.lt_succ_self ℓ'⟩ : Fin (ℓ' + 1)).succ := rfl
        rw [indPlayerEncode_congr p v hsucc hpart]
        change (if v < n * d then false else if n * 2 ^ d = 0 then false else _) = false
        simp [hv, h0]
    · by_cases ht : (v - n * d) / (n * 2 ^ d) < ℓ
      · let t : Fin ℓ := ⟨(v - n * d) / (n * 2 ^ d), ht⟩
        have hpart : indVarPart n ℓ d v = t.succ := by
          simp only [indVarPart, hv, h0, ht, ↓reduceIte, ↓reduceDIte]; rfl
        rw [indPlayerEncode_congr p v hpart rfl]
        have h2pos : 0 < 2 ^ d := Nat.two_pow_pos d
        have hpos : 0 < n * 2 ^ d := Nat.pos_of_ne_zero h0
        have hrem : (v - n * d) % (n * 2 ^ d) < n * 2 ^ d := Nat.mod_lt _ hpos
        have hi : (v - n * d) % (n * 2 ^ d) / 2 ^ d < n := (Nat.div_lt_iff_lt_mul h2pos).2 hrem
        have ha : (v - n * d) % (n * 2 ^ d) % 2 ^ d < 2 ^ d := Nat.mod_lt _ h2pos
        have hveq : v = varBob n d t.val ((v - n * d) % (n * 2 ^ d) / 2 ^ d)
            ((v - n * d) % (n * 2 ^ d) % 2 ^ d) := by
          rw [varBob_eq]
          have h1 : (v - n * d) % (n * 2 ^ d) / 2 ^ d * 2 ^ d +
              (v - n * d) % (n * 2 ^ d) % 2 ^ d = (v - n * d) % (n * 2 ^ d) := by
            rw [Nat.mul_comm, Nat.div_add_mod]
          have h2 : t.val * (n * 2 ^ d) + (v - n * d) % (n * 2 ^ d) = v - n * d := by
            dsimp only [t]; rw [Nat.mul_comm, Nat.div_add_mod]
          omega
        conv_rhs => rw [hveq, encodeIndInput_varBob p ht hi ha]
        change (if v < n * d then false else if n * 2 ^ d = 0 then false
          else if (v - n * d) / (n * 2 ^ d) = t.val then
            if hi' : (v - n * d) % (n * 2 ^ d) / 2 ^ d < n then
              if ha' : (v - n * d) % (n * 2 ^ d) % 2 ^ d < 2 ^ d then
                indBob p t ⟨(v - n * d) % (n * 2 ^ d) / 2 ^ d, hi'⟩
                  ⟨(v - n * d) % (n * 2 ^ d) % 2 ^ d, ha'⟩
              else false
            else false
          else false) = _
        simp only [hv, h0, t, hi, ha, ↓reduceIte, ↓reduceDIte]
      · have hpos : 0 < n * 2 ^ d := Nat.pos_of_ne_zero h0
        have hge : indNumVars n ℓ d ≤ v := by
          rw [indNumVars_eq]
          have hmul : ℓ * (n * 2 ^ d) ≤ v - n * d := by
            by_contra hlt
            exact ht ((Nat.div_lt_iff_lt_mul hpos).2 (by omega))
          omega
        rw [encodeIndInput_of_ge_indNumVars p hge]
        have hpart : indVarPart n ℓ d v = ⟨ℓ, Nat.lt_succ_self ℓ⟩ := by
          simp [indVarPart, hv, h0, ht]
        cases ℓ with
        | zero =>
          have hpart0 : indVarPart n 0 d v = 0 := hpart
          rw [indPlayerEncode_congr p v hpart0 rfl]
          change (if d = 0 then false
            else if hi : v / d < n then Nat.testBit (indAlice p ⟨v / d, hi⟩).val (v % d)
            else false) = false
          by_cases hd0 : d = 0
          · simp [hd0]
          · have hge' : ¬ v / d < n := fun hlt =>
              hv ((Nat.div_lt_iff_lt_mul (by omega : 0 < d)).1 hlt)
            simp [hd0, hge']
        | succ ℓ' =>
          have hsucc : (⟨ℓ' + 1, Nat.lt_succ_self (ℓ' + 1)⟩ : Fin (ℓ' + 2)) =
              (⟨ℓ', Nat.lt_succ_self ℓ'⟩ : Fin (ℓ' + 1)).succ := rfl
          rw [indPlayerEncode_congr p v (hpart.trans hsucc) rfl]
          have hne : (v - n * d) / (n * 2 ^ d) ≠ ℓ' := by omega
          change (if v < n * d then false else if n * 2 ^ d = 0 then false
            else if (v - n * d) / (n * 2 ^ d) = ℓ' then _ else false) = false
          simp [hv, h0, hne]

private theorem clause_eval_eq_of_agree {V : Type*} {c : Clause V} {α β : V → Bool}
    (h : ∀ l ∈ c, α l.1 = β l.1) : c.eval α = c.eval β := by
  induction c with
  | nil => rfl
  | cons l rest ih =>
    have hl : l.eval α = l.eval β := by
      cases l with | mk v b => simp [Literal.eval, h (v, b) List.mem_cons_self]
    have hr : Clause.eval α rest = Clause.eval β rest :=
      ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    simpa [Clause.eval, List.any_cons] using congrArg₂ (· || ·) hl hr

/-- **Fixed-Order OBDD Lifting Corollary**: Combining Theorem 9, Theorem 19, and Proposition 4,
if an `n`-block CNF `φ` (each block of size `ℓ`) has no resolution refutation of block-width
`≤ b` (`b ≤ n`), then every `id`-ordered OBDD(`∧`, weakening) refutation of
`cnfComposeInd n ℓ (4 * q) φ` of size `S ≥ 2` satisfies
`2 ^ (q * (b / 3)) < 2 * S ^ (6 * ℓ + 11)`. -/
theorem obdd_lifting_fixed_order {n ℓ q b : ℕ}
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hq4 : 4 ≤ q)
    (hq : 64 * (2 * max n ℓ) * n ^ 2 ≤ 2 ^ q) (hb : b ≤ n)
    {φ : CNF ℕ} (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n * ℓ)
    (hhard : ¬ RefutableInBlockWidth (fun v => v / ℓ) φ b)
    {ds : List (Cslib.BranchingPrograms.BranchingProgram ℕ Bool)}
    (href : IsOBDDRefutation id (cnfComposeInd n ℓ (4 * q) φ) ds)
    (hS : 2 ≤ obddProofSize ds) :
    2 ^ (q * (b / 3)) < 2 * obddProofSize ds ^ (6 * ℓ + 11) := by
  let R : ((Fin n × Fin ℓ) → Bool) → Clause ℕ → Prop := fun z c =>
    c ∈ φ ∧ c.eval (fun v =>
      if hv : v < n * ℓ then
        z (⟨v / ℓ, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩,
          ⟨v % ℓ, Nat.mod_lt v (by omega)⟩)
      else false) = false
  have hno_dec : ¬ ∃ D' : DecisionDag (Fin n × Fin ℓ) (Clause ℕ) R,
      D'.BlockWidthLE Prod.fst b := by
    rintro ⟨D', hbw⟩
    let e (v : ℕ) : Option (Fin n × Fin ℓ) :=
      if h : v < n * ℓ then
        some (⟨v / ℓ, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩,
          ⟨v % ℓ, Nat.mod_lt v (by omega)⟩)
      else none
    let liftAssign (ρ : PartialAssign (Fin n × Fin ℓ)) : PartialAssign ℕ :=
      fun v => (e v).bind ρ
    have hcube : ∀ (ρ : PartialAssign (Fin n × Fin ℓ)) (α : ℕ → Bool),
        α ∈ Cube (liftAssign ρ) →
        (fun p : Fin n × Fin ℓ => α (p.1.val * ℓ + p.2.val)) ∈ Cube ρ := by
      intro ρ α hα ⟨i, t⟩ val hρ
      have hlt : i.val * ℓ + t.val < n * ℓ := by
        have h1 : (i.val + 1) * ℓ ≤ n * ℓ := Nat.mul_le_mul_right ℓ i.isLt
        rw [Nat.succ_mul] at h1; omega
      have hdiv : (i.val * ℓ + t.val) / ℓ = i.val := by
        rw [Nat.mul_comm i.val ℓ, Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt t.isLt, Nat.add_zero]
      have hmod : (i.val * ℓ + t.val) % ℓ = t.val := by
        rw [Nat.mul_comm i.val ℓ, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
      have hlift : liftAssign ρ (i.val * ℓ + t.val) = some val := by
        simp only [liftAssign, e, hlt, ↓reduceDIte, Option.bind_some]
        have hp : (⟨(i.val * ℓ + t.val) / ℓ,
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm ℓ n]; exact hlt)⟩ : Fin n) = i :=
          Fin.ext hdiv
        have hq' : (⟨(i.val * ℓ + t.val) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) = t :=
          Fin.ext hmod
        rwa [hp, hq']
      exact hα (i.val * ℓ + t.val) val hlift
    let Dnat : DecisionDag ℕ (Clause ℕ) (searchRel φ) :=
      { size := D'.size
        root := D'.root
        assign := fun u => liftAssign (D'.assign u)
        root_eq := by
          funext v; simp only [liftAssign, D'.root_eq]
          cases e v <;> rfl
        step := D'.step
        leaf_ok := fun u c hs α hα => by
          have hz := hcube (D'.assign u) α hα
          obtain ⟨hc_mem, hev⟩ := D'.leaf_ok u c hs _ hz
          refine ⟨hc_mem, ?_⟩
          rw [← hev]
          refine clause_eval_eq_of_agree fun l hl => ?_
          have hlt := hvars c hc_mem l hl
          simp only [hlt, ↓reduceDIte]
          have hre : (l.1 / ℓ) * ℓ + l.1 % ℓ = l.1 := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod l.1 ℓ
          rw [hre]
        inner_ok := fun u v w hs α hα => by
          have hz := hcube (D'.assign u) α hα
          have hdisj := D'.inner_ok u v w hs hz
          have hback : ∀ (ρ : PartialAssign (Fin n × Fin ℓ)),
              (fun p : Fin n × Fin ℓ => α (p.1.val * ℓ + p.2.val)) ∈ Cube ρ →
              α ∈ Cube (liftAssign ρ) := by
            intro ρ hρ x val hx
            simp only [liftAssign, e] at hx
            split_ifs at hx with hlt
            · simp only [Option.bind_some] at hx
              have hre : (x / ℓ) * ℓ + x % ℓ = x := by
                rw [Nat.mul_comm]; exact Nat.div_add_mod x ℓ
              simpa [hre] using hρ _ val hx
            · simp at hx
          rcases hdisj with h1 | h2
          · exact Or.inl (hback _ h1)
          · exact Or.inr (hback _ h2) }
    have hnat_bw : Dnat.BlockWidthLE (fun v => v / ℓ) b := by
      intro u
      obtain ⟨B, hBc, hB⟩ := hbw u
      refine ⟨B.image Fin.val, (Finset.card_image_le).trans hBc, fun v hv => ?_⟩
      simp only [Dnat, liftAssign, e] at hv
      split_ifs at hv with hlt
      · simp only [Option.bind_some] at hv
        exact Finset.mem_image.2 ⟨⟨v / ℓ, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩,
          hB _ hv, rfl⟩
      · simp at hv
    exact hhard ((refutableInBlockWidth_iff_decisionDag (fun v => v / ℓ) φ b).2 ⟨Dnat, hnat_bw⟩)
  -- Convert the `id`-OBDD refutation of `cnfComposeInd n ℓ (4 * q) φ` into a box dag!
  obtain ⟨Bpart, hBpart_sz⟩ :=
    theorem19_obddRefutation_to_boxDag_pow (indVarPart_mono n ℓ (4 * q)) href hS
  -- Pull back `Bpart` along `indPlayerEncode` to a `BoxDag` on `indPlayer n ℓ (4 * q)`.
  let Benc : BoxDag (indPlayer n ℓ (4 * q)) (Clause ℕ)
      (fun p cl => searchRel (cnfComposeInd n ℓ (4 * q) φ) (encodeIndInput p) cl) :=
    { size := Bpart.size
      root := Bpart.root
      label := fun u => {p | (fun j => indPlayerEncode j (p j)) ∈ Bpart.label u}
      label_mem := fun u => by
        obtain ⟨A, hA⟩ := Bpart.label_mem u
        refine ⟨fun j => {x | indPlayerEncode j x ∈ A j}, ?_⟩
        ext p; simp [hA]
      root_eq := by ext p; simp [Bpart.root_eq]
      step := Bpart.step
      leaf_ok := fun u cl hs p hp => by
        have h := Bpart.leaf_ok u cl hs (fun j => indPlayerEncode j (p j)) hp
        rwa [assembleInput_indPlayerEncode] at h
      inner_ok := fun u v w hs p hp => Bpart.inner_ok u v w hs hp }
  let DBox := boxDag_of_cnfComposeInd (by omega : 0 < ℓ) hvars Benc
  have hDBox_le : DBox.size ≤ obddProofSize ds ^ (6 * ℓ + 11) := by
    rw [show DBox.size = Bpart.size from boxDag_of_cnfComposeInd_size _ _ _]
    have hpow : 6 * (ℓ + 1) + 5 = 6 * ℓ + 11 := by ring
    rwa [← hpow]
  exact lt_of_lt_of_le (theorem9_boxDag_lifting hn hℓ hq4 hq hb hno_dec DBox)
    (Nat.mul_le_mul_left 2 hDBox_le)

end Theorem9

end Papers.lipics_mfcs_2022_59

end
