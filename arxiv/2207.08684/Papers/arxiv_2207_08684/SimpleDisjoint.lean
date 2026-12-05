module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, Max Zeuner, "Pre-measure
   spaces and pre-integration spaces in predicative Bishop-Cheng measure theory",
   arXiv:2207.08684v1, https://arxiv.org/abs/2207.08684, DOI:
   https://doi.org/10.46298/lmcs-20(4:2)2024. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08684.SimpleCore

import Mathlib.Algebra.BigOperators.Fin

/-!
# Disjoint Representation, Induction, and Integral Monotonicity for Simple Functions

This module formalizes the disjoint representation, induction principle, and integral monotonicity
and extensionality from Section 9 of Petrakis and Zeuner, *Pre-measure spaces and pre-integration
spaces in predicative Bishop-Cheng measure theory*: the disjoint representation `disjrep`
(`prp: pre-7.8`), induction on disjoint simple functions (`rem: simpleInduction`), and
monotonicity and extensionality of the simple integral (`lem: pre-10.6`).

## Main declarations

- `Papers.arxiv_2207_08684.BishopMeasure.IsDisjointIndices`,
  `Papers.arxiv_2207_08684.BishopMeasure.IsDisjointSimple`,
  `Papers.arxiv_2207_08684.BishopMeasure.isDisjointSimple_iff_not_inPos_and`
- `Papers.arxiv_2207_08684.BishopMeasure.boolFunEquivFin`,
  `Papers.arxiv_2207_08684.BishopMeasure.disjrepCoeff`,
  `Papers.arxiv_2207_08684.BishopMeasure.disjrepIdx`,
  `Papers.arxiv_2207_08684.BishopMeasure.disjrep`,
  `Papers.arxiv_2207_08684.BishopMeasure.disjrep_isDisjointSimple`,
  `Papers.arxiv_2207_08684.BishopMeasure.disjrep_equiv`,
  `Papers.arxiv_2207_08684.BishopMeasure.disjrep_congr`,
  `Papers.arxiv_2207_08684.BishopMeasure.disjrep_integral`
- `Papers.arxiv_2207_08684.BishopMeasure.simple_induction`
- `Papers.arxiv_2207_08684.BishopMeasure.simpleRawIntegral_nonneg`,
  `Papers.arxiv_2207_08684.BishopMeasure.simpleRawIntegral_le_of_le`,
  `Papers.arxiv_2207_08684.BishopMeasure.simpleRawIntegral_congr`
- `Papers.arxiv_2207_08684.BishopMeasure.PreMeasureSpace` convenience wrappers for `disjrep_*`,
  `simple_induction`, and `simpleRawIntegral_*`

## Source correspondence

`main.tex` (Section 9, lines 3508–3571):
- `\label{prp: pre-7.8}` (lines 3512–3535): `IsDisjointSimple`, `disjrep`,
  `disjrep_isDisjointSimple`, `disjrep_equiv`, `disjrep_congr`, `disjrep_integral`.
- `\label{rem: simpleInduction}` (lines 3538–3552): `simple_induction`.
- `\label{lem: pre-10.6}` (lines 3556–3571): `simpleRawIntegral_le_of_le`,
  `simpleRawIntegral_congr`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_08684.BishopMeasure

open scoped Papers.arxiv_2207_08684.BishopMeasure

universe uᵢ u v

/-! ### 1. Disjoint Indices and Disjoint Simple Functions -/

section DisjointPredicates
variable {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X] [Inequality X]

/-- Two indices `i, j : I` are disjoint in `C` when `χ_i · χ_j = 0` on `dom(i) ∩ dom(j)`. -/
def IsDisjointIndices (C : ComplementedFamily.{uᵢ, u, v} I X) (i j : I) : Prop :=
  ∀ p : ((C.complSubset i).dom.inter (C.complSubset j).dom).Carrier,
    (charReal (C.complSubset i)).toFun p.1.1 * (charReal (C.complSubset j)).toFun p.1.2 = 0

lemma isDisjointIndices_def (C : ComplementedFamily.{uᵢ, u, v} I X) (i j : I) :
    IsDisjointIndices C i j ↔
      ∀ p : ((C.complSubset i).dom.inter (C.complSubset j).dom).Carrier,
        (charReal (C.complSubset i)).toFun p.1.1 * (charReal (C.complSubset j)).toFun p.1.2 = 0 :=
  Iff.rfl

/-- Symmetry of `IsDisjointIndices`. -/
lemma isDisjointIndices_symm {C : ComplementedFamily.{uᵢ, u, v} I X} {i j : I}
    (h : IsDisjointIndices C i j) : IsDisjointIndices C j i := fun p ↦ by
  rw [mul_comm]; exact h ⟨(p.1.2, p.1.1), Setoid.symm p.2⟩

/-- Pointwise non-overlap characterization of `IsDisjointIndices`. -/
theorem isDisjointIndices_iff_not_inPos_and (C : ComplementedFamily.{uᵢ, u, v} I X) (i j : I) :
    IsDisjointIndices C i j ↔
      ∀ x : X, ¬ ((C.complSubset i).InPos x ∧ (C.complSubset j).InPos x) := by
  constructor
  · intro h x ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    let za : (C.complSubset i).dom.Carrier := Sum.inl a
    let zb : (C.complSubset j).dom.Carrier := Sum.inl b
    have hza : (C.complSubset i).dom.toFun za ≈ x := by
      simpa only [za, ComplementedSubset.dom_def, BishopSubset.union_toFun_inl] using ha
    have hzb : (C.complSubset j).dom.toFun zb ≈ x := by
      simpa only [zb, ComplementedSubset.dom_def, BishopSubset.union_toFun_inl] using hb
    have hmul : (charReal (C.complSubset i)).toFun za *
        (charReal (C.complSubset j)).toFun zb = 0 :=
      h ⟨(za, zb), Setoid.trans hza (Setoid.symm hzb)⟩
    rw [charReal_toFun_inl, charReal_toFun_inl] at hmul; linarith
  · intro h p
    cases hp1 : p.1.1 with
    | inr b => rw [charReal_toFun_inr, zero_mul]
    | inl a =>
      cases hp2 : p.1.2 with
      | inr b => rw [charReal_toFun_inr, mul_zero]
      | inl b =>
        exfalso; apply h ((C.complSubset i).pos.toFun a)
        refine ⟨⟨a, Setoid.refl _⟩, ⟨b, ?_⟩⟩
        have hdom := p.2; rw [hp1, hp2] at hdom
        simpa only [ComplementedSubset.dom_def, BishopSubset.union_toFun_inl] using
          Setoid.symm hdom

/-- A simple function `v : SimpleFun I` is disjoint when distinct terms have disjoint indices. -/
def IsDisjointSimple (C : ComplementedFamily.{uᵢ, u, v} I X) (v : SimpleFun I) : Prop :=
  ∀ (k l : Fin v.len), k ≠ l →
    ∀ p : ((C.complSubset (v.idx k)).dom.inter (C.complSubset (v.idx l)).dom).Carrier,
      (charReal (C.complSubset (v.idx k))).toFun p.1.1 *
        (charReal (C.complSubset (v.idx l))).toFun p.1.2 = 0

lemma isDisjointSimple_def (C : ComplementedFamily.{uᵢ, u, v} I X) (v : SimpleFun I) :
    IsDisjointSimple C v ↔ ∀ (k l : Fin v.len), k ≠ l → IsDisjointIndices C (v.idx k) (v.idx l) :=
  Iff.rfl

/-- Pointwise characterization of `IsDisjointSimple`: no `x : X` belongs to two positive parts. -/
theorem isDisjointSimple_iff_not_inPos_and (C : ComplementedFamily.{uᵢ, u, v} I X)
    (v : SimpleFun I) :
    IsDisjointSimple C v ↔
      ∀ (k l : Fin v.len), k ≠ l →
        ∀ x : X, ¬ ((C.complSubset (v.idx k)).InPos x ∧ (C.complSubset (v.idx l)).InPos x) := by
  rw [isDisjointSimple_def]
  exact ⟨fun h k l hkl ↦ (isDisjointIndices_iff_not_inPos_and C _ _).mp (h k l hkl),
    fun h k l hkl ↦ (isDisjointIndices_iff_not_inPos_and C _ _).mpr (h k l hkl)⟩

/-- Every single-term simple function is disjoint. -/
theorem isDisjointSimple_single (C : ComplementedFamily.{uᵢ, u, v} I X) (a : ℝ) (i : I) :
    IsDisjointSimple C (SimpleFun.single a i) := by
  intro k l hkl
  have hk : k.1 < ((1 : ℕ+) : ℕ) := SimpleFun.single_len a i ▸ k.isLt
  have hl : l.1 < ((1 : ℕ+) : ℕ) := SimpleFun.single_len a i ▸ l.isLt
  exact False.elim (hkl (Fin.ext ((Nat.lt_one_iff.mp hk).trans (Nat.lt_one_iff.mp hl).symm)))

/-- Appending a term whose index is disjoint from all existing terms preserves `IsDisjointSimple`.
-/
theorem isDisjointSimple_add_single {C : ComplementedFamily.{uᵢ, u, v} I X} {v : SimpleFun I}
    (hv : IsDisjointSimple C v) (a : ℝ) {i : I}
    (hi : ∀ k : Fin v.len, IsDisjointIndices C (v.idx k) i) :
    IsDisjointSimple C (v.add (SimpleFun.single a i)) := by
  rw [isDisjointSimple_def] at hv ⊢
  intro k l hkl
  have hcast : ∀ m : Fin (v.add (SimpleFun.single a i)).len,
      (∃ m₀ : Fin v.len,
        m = (Fin.castAdd (SimpleFun.single a i).len m₀).cast (by rw [SimpleFun.add_len]; rfl)) ∨
      m = (Fin.natAdd (v.len : ℕ) ⟨0, (SimpleFun.single a i).len.pos⟩).cast
        (by rw [SimpleFun.add_len]; rfl) := by
    intro m; rcases m with ⟨m, hm⟩; rw [SimpleFun.add_len, SimpleFun.single_len] at hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm' | hm'
    · exact Or.inl ⟨⟨m, hm'⟩, Fin.ext rfl⟩
    · exact Or.inr (Fin.ext hm')
  have hidx_cast : ∀ k₀ : Fin v.len,
      (v.add (SimpleFun.single a i)).idx
        ((Fin.castAdd (SimpleFun.single a i).len k₀).cast
          (by rw [SimpleFun.add_len]; rfl)) = v.idx k₀ :=
    fun k₀ ↦ SimpleFun.add_idx_castAdd v (SimpleFun.single a i) k₀
  have hidx_last :
      (v.add (SimpleFun.single a i)).idx
        ((Fin.natAdd (v.len : ℕ) ⟨0, (SimpleFun.single a i).len.pos⟩).cast
          (by rw [SimpleFun.add_len]; rfl)) = i := by
    have h0 : (⟨0, (SimpleFun.single a i).len.pos⟩ : Fin (SimpleFun.single a i).len) =
        ⟨0, SimpleFun.single_len a i ▸ Nat.zero_lt_one⟩ := rfl
    exact (SimpleFun.add_idx_natAdd v (SimpleFun.single a i) _).trans (SimpleFun.single_idx a i _)
  rcases hcast k with ⟨k₀, rfl⟩ | rfl
  · rcases hcast l with ⟨l₀, rfl⟩ | rfl
    · have hkl₀ : k₀ ≠ l₀ := fun h ↦ hkl (by subst h; rfl)
      rw [hidx_cast k₀, hidx_cast l₀]; exact hv k₀ l₀ hkl₀
    · rw [hidx_cast k₀, hidx_last]; exact hi k₀
  · rcases hcast l with ⟨l₀, rfl⟩ | rfl
    · rw [hidx_last, hidx_cast l₀]; exact isDisjointIndices_symm (hi l₀)
    · exact False.elim (hkl rfl)

end DisjointPredicates

section DisjointHelpers
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I]

/-- Recursive `PNat` constructor with `pnatSucc 0 = 1` and `pnatSucc (m + 1) = pnatSucc m + 1`. -/
def pnatSucc : ℕ → ℕ+
  | 0 => 1
  | m + 1 => pnatSucc m + 1

lemma pnatSucc_val : ∀ m : ℕ, (pnatSucc m : ℕ) = m + 1
  | 0 => rfl
  | m + 1 => congrArg (· + 1) (pnatSucc_val m)

lemma pnatSucc_sub_one (n : ℕ+) : n = pnatSucc ((n : ℕ) - 1) :=
  Subtype.ext ((pnatSucc_val _).trans (Nat.sub_add_cancel n.pos)).symm

private def pnatLastCases {n : ℕ+} {α : Type*} (a : α) (f : Fin n → α)
    (k : Fin (n + 1 : ℕ+)) : α :=
  if h : k.1 < (n : ℕ) then f ⟨k.1, h⟩ else a

private lemma pnatLastCases_castAdd {n : ℕ+} {α : Type*} (a : α) (f : Fin n → α) (k : Fin n) :
    pnatLastCases a f (Fin.castAdd 1 k) = f k := dite_eq_left k.isLt

private lemma pnatLastCases_last {n : ℕ+} {α : Type*} (a : α) (f : Fin n → α) :
    pnatLastCases a f (Fin.last (n : ℕ)) = a := dite_eq_right (Nat.lt_irrefl (n : ℕ))

private lemma pnat_succ_cases {n : ℕ+} {P : Fin (n + 1 : ℕ+) → Prop}
    (hlast : P (Fin.last (n : ℕ))) (hcast : ∀ k : Fin n, P (Fin.castAdd 1 k))
    (k : Fin (n + 1 : ℕ+)) : P k := by
  rcases k with ⟨k, hk⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp (hk : k < (n : ℕ) + 1) with h | h
  · exact hcast ⟨k, h⟩
  · exact (Fin.ext h : (⟨k, hk⟩ : Fin (n + 1 : ℕ+)) = Fin.last (n : ℕ)) ▸ hlast

private lemma sum_pnat_succ {n : ℕ+} (f : Fin (n + 1 : ℕ+) → ℝ) :
    ∑ k : Fin (n + 1 : ℕ+), f k =
      (∑ k : Fin n, f (Fin.castAdd 1 k)) + f (Fin.last (n : ℕ)) := by
  let a : ℕ := n
  have h1 : ∑ k : Fin ↑(n + 1 : ℕ+), f k = ∑ k : Fin (a + 1), f (k.cast rfl) :=
    Fintype.sum_equiv (finCongr rfl) _ _ fun _ ↦ rfl
  exact h1.trans (Fin.sum_univ_castSucc fun k : Fin (a + 1) ↦ f (k.cast rfl))

private lemma sum_pnat_one {α : Type*} [AddCommMonoid α] (f : Fin (1 : ℕ+) → α) :
    ∑ k : Fin (1 : ℕ+), f k = f 0 :=
  Finset.sum_eq_single 0
    (fun k _ hk ↦ False.elim (hk (Fin.ext (Nat.lt_one_iff.mp k.isLt))))
    (fun h ↦ False.elim (h (Finset.mem_univ 0)))

private lemma sum_pnatSucc_zero (f : Fin (pnatSucc 0) → ℝ) : ∑ k, f k = f 0 := sum_pnat_one f

private lemma sum_pnatSucc_succ (m : ℕ) (f : Fin (pnatSucc (m + 1)) → ℝ) :
    ∑ k, f k = (∑ k : Fin (pnatSucc m), f (Fin.castAdd 1 k)) + f (Fin.last (pnatSucc m : ℕ)) :=
  sum_pnat_succ f

lemma charReal_eq_one_of_inPos {A : ComplementedSubset.{u, v} X}
    {z : A.dom.Carrier} (h : A.InPos (A.dom.toFun z)) : (charReal A).toFun z = 1 :=
  (charReal_eq_one_iff A z).mpr h

lemma charReal_eq_zero_of_not_inPos {A : ComplementedSubset.{u, v} X}
    {z : A.dom.Carrier} (h : ¬ A.InPos (A.dom.toFun z)) : (charReal A).toFun z = 0 := by
  cases z with
  | inl a =>
    exfalso; apply h
    exact ⟨a, by simp only [ComplementedSubset.dom_def, BishopSubset.union_toFun_inl]; rfl⟩
  | inr b => exact charReal_toFun_inr A b

lemma simplePartialFun_eq_coeff_of_disjoint {C : ComplementedFamily.{uᵢ, u, v} I X}
    {v : SimpleFun I} (hv : IsDisjointSimple C v)
    {k : Fin v.len} {Φ : (simpleDom C v).Carrier}
    (hk : (C.complSubset (v.idx k)).InPos ((simpleDom C v).toFun Φ)) :
    (simplePartialFun C v).toFun Φ = v.coeff k := by
  rw [simplePartialFun_toFun]
  have hk_coord : (C.complSubset (v.idx k)).InPos ((C.complSubset (v.idx k)).dom.toFun (Φ.1 k)) :=
    (ComplementedSubset.inPos_iff _ _).mpr (by
      obtain ⟨a, ha⟩ := hk
      exact ⟨a, Setoid.trans ha (Setoid.symm (simpleDom_toFun_equiv C v Φ k))⟩)
  rw [Finset.sum_eq_single k]
  · rw [charReal_eq_one_of_inPos hk_coord, mul_one]
  · intro l _ hlk
    have hnot : ¬ (C.complSubset (v.idx l)).InPos
        ((C.complSubset (v.idx l)).dom.toFun (Φ.1 l)) := fun ⟨b, hb⟩ ↦
      ((isDisjointSimple_iff_not_inPos_and C v).mp hv l k hlk) _
        ⟨⟨b, Setoid.trans hb (simpleDom_toFun_equiv C v Φ l)⟩, hk⟩
    rw [charReal_eq_zero_of_not_inPos hnot, mul_zero]
  · intro hk_abs; exact False.elim (hk_abs (Finset.mem_univ k))

section WithNonempty
variable [Nonempty X]

lemma inPos_complSubset_iff (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (i : I) (x : X) :
    (M.complSubset i).InPos x ↔ (M.family.complSubset i).InPos x := Iff.rfl

lemma inDom_complSubset_iff (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (i : I) (x : X) :
    (M.complSubset i).InDom x ↔ (M.family.complSubset i).InDom x := Iff.rfl

lemma mu_eq_zero_of_not_inPos_on_domInter (M : PreMeasureSpaceStar.{uᵢ, u, v} X I)
    {n : ℕ+} (idx : Fin n → I) {j : I}
    (hnot : ∀ Φ : (M.domInter idx).Carrier,
      ¬ (M.complSubset j).InPos ((M.domInter idx).toFun Φ)) :
    M.mu j = 0 := by
  obtain ⟨k, hk_equiv, hmu⟩ := M.pre10_2_iii idx j
  have hk_empty : SubsetEquiv (M.complSubset k).pos (BishopSubset.empty X) := by
    rw [(M.complSubset k).pos_subsetEquiv_empty_iff]
    intro x hx
    have hx' : (∃ a : (M.complSubset j).pos.Carrier, (M.complSubset j).pos.toFun a ≈ x) ∧
        (∃ Φ : (M.domInter idx).Carrier, (M.domInter idx).toFun Φ ≈ x) := by
      simpa only [ComplementedSubset.inPos_iff, exists_inter_equiv_iff] using
        (ComplementedSubset.inPos_congr hk_equiv x).mp hx
    obtain ⟨⟨a, ha⟩, ⟨Φ, hΦ⟩⟩ := hx'
    exact hnot Φ ⟨a, Setoid.trans ha (Setoid.symm hΦ)⟩
  rw [← hmu]; exact M.pre10_2_i hk_empty

lemma inDom_diffOp_self (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (i : I) (x : X) :
    (M.complSubset (M.diffOp i i)).InDom x ↔ (M.complSubset i).InDom x := by
  rw [ComplementedSubset.inDom_congr (M.complSubset_diffOp i i) x, inDom_cDiff, and_self]

lemma inPos_diffOp_self (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (i : I) (x : X) :
    (M.complSubset (M.diffOp i i)).InPos x ↔ False := by
  rw [ComplementedSubset.inPos_congr (M.complSubset_diffOp i i) x, inPos_cDiff]
  exact ⟨fun h ↦ (M.complSubset i).not_inPos_and_inNeg x h, False.elim⟩

lemma mu_diffOp_self (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (i : I) :
    M.mu (M.diffOp i i) = 0 := by
  apply M.pre10_2_i; rw [(M.complSubset _).pos_subsetEquiv_empty_iff]
  intro x hx; rw [inPos_diffOp_self] at hx; exact hx

lemma mu_finOrOp_eq_sum_aux (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) :
    ∀ (m : ℕ) (t : Fin (pnatSucc m) → I),
      (∀ k l, k ≠ l → IsDisjointIndices M.family (t k) (t l)) →
      M.mu (M.finOrOp t) = ∑ k, M.mu (t k)
  | 0, t, _ => by
    have h1 : M.finOrOp (n := pnatSucc 0) t = t 0 := M.finOrOp_one (f := t)
    rw [h1, sum_pnatSucc_zero]
  | m + 1, t, hdisj => by
    let n₀ : ℕ+ := pnatSucc m
    let t₀ : Fin n₀ → I := fun k ↦ t (Fin.castAdd 1 k)
    have hdisj₀ : ∀ k l : Fin n₀, k ≠ l → IsDisjointIndices M.family (t₀ k) (t₀ l) :=
      fun k l hkl ↦ hdisj (Fin.castAdd 1 k) (Fin.castAdd 1 l)
        (fun h ↦ hkl (Fin.ext (congrArg (Fin.val : Fin (pnatSucc (m + 1)) → ℕ) h)))
    have ih := mu_finOrOp_eq_sum_aux M m t₀ hdisj₀
    have hsucc : M.finOrOp t = M.orOp (M.finOrOp t₀) (t (Fin.last (n₀ : ℕ))) :=
      M.finOrOp_succ (n := n₀) t
    have hand_empty : SubsetEquiv (M.complSubset (M.andOp (M.finOrOp t₀)
        (t (Fin.last (n₀ : ℕ))))).pos (BishopSubset.empty X) := by
      rw [ComplementedSubset.pos_subsetEquiv_empty_iff]
      intro x hx
      rw [ComplementedSubset.inPos_congr (M.complSubset_andOp _ _) x, inPos_cAnd,
        M.inPos_finOrOp_iff] at hx
      obtain ⟨⟨_, ⟨k, hk⟩⟩, hlast⟩ := hx
      have hne : Fin.castAdd 1 k ≠ Fin.last (n₀ : ℕ) :=
        fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_lt k.isLt)
      exact ((isDisjointIndices_iff_not_inPos_and M.family _ _).mp
        (hdisj _ _ hne)) x ⟨hk, hlast⟩
    have hmu_and : M.mu (M.andOp (M.finOrOp t₀) (t (Fin.last (n₀ : ℕ)))) = 0 :=
      M.pre10_2_i hand_empty
    have hadd := M.pms1_add (M.finOrOp t₀) (t (Fin.last (n₀ : ℕ)))
    have hsum := sum_pnatSucc_succ m (fun k ↦ M.mu (t k))
    rw [hsucc, hsum, ← ih]; linarith

lemma mu_finOrOp_eq_sum (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) {n : ℕ+}
    (t : Fin n → I) (hdisj : ∀ k l : Fin n, k ≠ l → IsDisjointIndices M.family (t k) (t l)) :
    M.mu (M.finOrOp t) = ∑ k : Fin n, M.mu (t k) := by
  have h : ∀ (len : ℕ+) (hl : len = pnatSucc ((n : ℕ) - 1)) (t' : Fin len → I),
      (∀ k l, k ≠ l → IsDisjointIndices M.family (t' k) (t' l)) →
      M.mu (M.finOrOp t') = ∑ k, M.mu (t' k) := by
    intro len hl t' hd; subst hl; exact mu_finOrOp_eq_sum_aux M ((n : ℕ) - 1) t' hd
  exact h n (pnatSucc_sub_one n) t hdisj

end WithNonempty
end DisjointHelpers

/-! ### 2. Disjoint Representation (`prp: pre-7.8`) -/

section Disjrep
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I] [Nonempty X]

/-- Canonical equivalence `(Fin m → Bool) ≃ Fin (2 ^ m)` induced by `Fintype.equivFin`. -/
noncomputable def boolFunEquivFin (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) :=
  (Fintype.equivFin (Fin m → Bool)).trans
    (finCongr (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]))

/-- Coefficient `∑_{f(k) = true} v.coeff k` for `f : Fin v.len → Bool` in `disjrep`. -/
def disjrepCoeff (v : SimpleFun I) (f : Fin v.len → Bool) : ℝ :=
  ∑ k : Fin v.len, if f k = true then v.coeff k else 0

omit [Setoid I] in
lemma disjrepCoeff_def (v : SimpleFun I) (f : Fin v.len → Bool) :
    disjrepCoeff v f = ∑ k : Fin v.len, if f k = true then v.coeff k else 0 := rfl

/-- Positive natural cardinality of a nonempty finite type. -/
def cardPNat (α : Type*) [Fintype α] (h : Nonempty α) : ℕ+ :=
  ⟨Fintype.card α, Fintype.card_pos_iff.mpr h⟩

/-- Complemented subset index `j_f` associated to `f : Fin n → Bool` over `idx : Fin n → I`. -/
noncomputable def disjrepIdx (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) {n : ℕ+}
    (idx : Fin n → I) (f : Fin n → Bool) : I :=
  if hfalse : ∀ k : Fin n, f k = false then
    M.finAndOp fun k ↦ M.diffOp (idx k) (idx k)
  else if htrue : ∀ k : Fin n, f k = true then
    M.finAndOp idx
  else
    let hposNE : Nonempty {k : Fin n // f k = true} := by
      classical
      by_contra h; apply hfalse; intro k
      cases hfk : f k <;> [rfl; exact False.elim (h ⟨⟨k, hfk⟩⟩)]
    let hnegNE : Nonempty {k : Fin n // f k = false} := by
      classical
      by_contra h; apply htrue; intro k
      cases hfk : f k <;> [exact False.elim (h ⟨⟨k, hfk⟩⟩); rfl]
    let nPos : ℕ+ := cardPNat {k : Fin n // f k = true} hposNE
    let nNeg : ℕ+ := cardPNat {k : Fin n // f k = false} hnegNE
    let posSub : Fin nPos → I :=
      fun m ↦ idx ((Fintype.equivFin {k : Fin n // f k = true}).symm m).1
    let negSub : Fin nNeg → I :=
      fun m ↦ idx ((Fintype.equivFin {k : Fin n // f k = false}).symm m).1
    M.diffOp (M.finAndOp posSub) (M.finOrOp negSub)

/-- The disjoint representation `disjrep(v)` of a simple function `v : SimpleFun I`
(`prp: pre-7.8`). -/
noncomputable def disjrep (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (v : SimpleFun I) :
    SimpleFun I where
  len := ⟨2 ^ (v.len : ℕ), Nat.two_pow_pos _⟩
  coeff ℓ := disjrepCoeff v ((boolFunEquivFin v.len).symm ℓ)
  idx ℓ := disjrepIdx M v.idx ((boolFunEquivFin v.len).symm ℓ)

@[simp] lemma disjrep_len (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (v : SimpleFun I) :
    (disjrep M v).len = ⟨2 ^ (v.len : ℕ), Nat.two_pow_pos _⟩ := rfl

@[simp, grind =] lemma disjrep_coeff (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (v : SimpleFun I)
    (ℓ : Fin (disjrep M v).len) :
    (disjrep M v).coeff ℓ = disjrepCoeff v ((boolFunEquivFin v.len).symm ℓ) := rfl

@[simp, grind =] lemma disjrep_idx (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (v : SimpleFun I)
    (ℓ : Fin (disjrep M v).len) :
    (disjrep M v).idx ℓ = disjrepIdx M v.idx ((boolFunEquivFin v.len).symm ℓ) := rfl

private lemma inDom_disjrepIdx_iff (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) {n : ℕ+}
    (idx : Fin n → I) (f : Fin n → Bool) (x : X) :
    (M.complSubset (disjrepIdx M idx f)).InDom x ↔
      ∀ k : Fin n, (M.complSubset (idx k)).InDom x := by
  classical
  dsimp only [disjrepIdx]
  split_ifs with hfalse htrue
  · simp only [M.inDom_finAndOp_iff, inDom_diffOp_self]
  · exact M.inDom_finAndOp_iff idx x
  · rw [ComplementedSubset.inDom_congr (M.complSubset_diffOp _ _) x, inDom_cDiff,
      M.inDom_finAndOp_iff, M.inDom_finOrOp_iff]
    refine ⟨fun ⟨hpos, hneg⟩ k ↦ ?_, fun h ↦ ⟨fun m ↦ h _, fun m ↦ h _⟩⟩
    cases hfk : f k
    · have hm := hneg ((Fintype.equivFin {k : Fin n // f k = false}) ⟨k, hfk⟩)
      rwa [Equiv.symm_apply_apply] at hm
    · have hm := hpos ((Fintype.equivFin {k : Fin n // f k = true}) ⟨k, hfk⟩)
      rwa [Equiv.symm_apply_apply] at hm

private lemma inPos_disjrepIdx_iff (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) {n : ℕ+}
    (idx : Fin n → I) (f : Fin n → Bool) (x : X) :
    (M.complSubset (disjrepIdx M idx f)).InPos x ↔
      (∃ k : Fin n, f k = true) ∧
      (∀ k : Fin n,
        if f k = true then (M.complSubset (idx k)).InPos x
        else (M.complSubset (idx k)).InNeg x) := by
  classical
  dsimp only [disjrepIdx]
  split_ifs with hfalse htrue
  · rw [M.inPos_finAndOp_iff]
    exact ⟨fun h ↦ False.elim ((inPos_diffOp_self M (idx ⟨0, n.pos⟩) x).mp (h ⟨0, n.pos⟩)),
      fun ⟨⟨k, hk⟩, _⟩ ↦ False.elim (Bool.noConfusion ((hfalse k).symm.trans hk))⟩
  · rw [M.inPos_finAndOp_iff]
    exact ⟨fun h ↦ ⟨⟨⟨0, n.pos⟩, htrue _⟩, fun k ↦ by simp only [htrue k, ↓reduceIte, h k]⟩,
      fun ⟨_, h⟩ k ↦ by simpa only [htrue k, ↓reduceIte] using h k⟩
  · rw [ComplementedSubset.inPos_congr (M.complSubset_diffOp _ _) x, inPos_cDiff,
      M.inPos_finAndOp_iff, M.inNeg_finOrOp_iff]
    constructor
    · rintro ⟨hpos, hneg⟩
      have hne : ∃ k : Fin n, f k = true := by
        by_contra h; push Not at h; apply hfalse; intro k
        cases hfk : f k <;> [rfl; exact False.elim (h k hfk)]
      refine ⟨hne, fun k ↦ ?_⟩
      cases hfk : f k
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hm := hneg ((Fintype.equivFin {k : Fin n // f k = false}) ⟨k, hfk⟩)
        rwa [Equiv.symm_apply_apply] at hm
      · simp only [↓reduceIte]
        have hm := hpos ((Fintype.equivFin {k : Fin n // f k = true}) ⟨k, hfk⟩)
        rwa [Equiv.symm_apply_apply] at hm
    · rintro ⟨_, h⟩
      refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
      · have hm := ((Fintype.equivFin {k : Fin n // f k = true}).symm m).2
        simpa only [hm, ↓reduceIte] using
          h ((Fintype.equivFin {k : Fin n // f k = true}).symm m).1
      · have hm := ((Fintype.equivFin {k : Fin n // f k = false}).symm m).2
        simpa only [hm, Bool.false_eq_true, ↓reduceIte] using
          h ((Fintype.equivFin {k : Fin n // f k = false}).symm m).1

omit [Nonempty X] in
private lemma complSubset_equiv_of_inPos_inDom {A B : ComplementedSubset.{u, v} X}
    (hpos : ∀ x : X, A.InPos x ↔ B.InPos x) (hdom : ∀ x : X, A.InDom x ↔ B.InDom x) :
    A.Equiv B := by
  refine ComplementedSubset.equiv_of_pointwise hpos fun x ↦ ?_
  have hda := A.inDom_iff x; have hdb := B.inDom_iff x
  have hna := A.not_inPos_and_inNeg x; have hnb := B.not_inPos_and_inNeg x
  have hp := hpos x; have hd := hdom x; tauto

/-- `prp: pre-7.8(i)` (disjointness): `disjrep M v` is a disjoint simple function. -/
theorem disjrep_isDisjointSimple (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (v : SimpleFun I) :
    IsDisjointSimple M.family (disjrep M v) := by
  rw [isDisjointSimple_iff_not_inPos_and]
  intro k l hkl x ⟨hkx, hlx⟩
  rw [disjrep_idx] at *
  rw [← inPos_complSubset_iff M, inPos_disjrepIdx_iff] at hkx hlx
  set f := (boolFunEquivFin v.len).symm k
  set g := (boolFunEquivFin v.len).symm l
  have hfg : f ≠ g := fun h ↦ hkl ((boolFunEquivFin v.len).symm.injective h)
  obtain ⟨m, hm⟩ : ∃ m : Fin v.len, f m ≠ g m := by
    by_contra h; push Not at h; exact hfg (funext h)
  have hfm := hkx.2 m; have hgm := hlx.2 m
  cases h1 : f m <;> cases h2 : g m
  · exact hm (h1.trans h2.symm)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hfm; simp only [h2, ↓reduceIte] at hgm
    exact (M.complSubset (v.idx m)).not_inPos_and_inNeg x ⟨hgm, hfm⟩
  · simp only [h1, ↓reduceIte] at hfm; simp only [h2, Bool.false_eq_true, ↓reduceIte] at hgm
    exact (M.complSubset (v.idx m)).not_inPos_and_inNeg x ⟨hfm, hgm⟩
  · exact hm (h1.trans h2.symm)

private lemma disjrep_eval_eq (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (v : SimpleFun I)
    (Φ : (simpleDom M.family (disjrep M v)).Carrier) (Ψ : (simpleDom M.family v).Carrier)
    (hp : (simpleDom M.family (disjrep M v)).toFun Φ ≈ (simpleDom M.family v).toFun Ψ) :
    (simplePartialFun M.family (disjrep M v)).toFun Φ = (simplePartialFun M.family v).toFun Ψ := by
  classical
  let x := (simpleDom M.family v).toFun Ψ
  have hdom_x : ∀ k : Fin v.len, (M.complSubset (v.idx k)).InDom x := fun k ↦
    (inDom_complSubset_iff M (v.idx k) x).mpr ⟨Ψ.1 k, simpleDom_toFun_equiv M.family v Ψ k⟩
  let g : Fin v.len → Bool := fun k ↦ decide ((M.complSubset (v.idx k)).InPos x)
  have hg_pos : ∀ k : Fin v.len, g k = true ↔ (M.complSubset (v.idx k)).InPos x := fun k ↦ by
    simp [g]
  have hg_neg : ∀ k : Fin v.len, g k = false ↔ (M.complSubset (v.idx k)).InNeg x := fun k ↦ by
    have h1 := ((M.complSubset (v.idx k)).inDom_iff x).mp (hdom_x k)
    have h2 := (M.complSubset (v.idx k)).not_inPos_and_inNeg x
    simp only [g, decide_eq_false_iff_not]; tauto
  have hrhs : (simplePartialFun M.family v).toFun Ψ = disjrepCoeff v g := by
    rw [simplePartialFun_toFun, disjrepCoeff_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hΨk := simpleDom_toFun_equiv M.family v Ψ k
    by_cases hgk : g k = true
    · obtain ⟨a, ha⟩ := (hg_pos k).mp hgk
      rw [charReal_eq_one_of_inPos
        ((inPos_complSubset_iff M _ _).mp ⟨a, Setoid.trans ha (Setoid.symm hΨk)⟩),
        mul_one, ite_eq_left hgk]
    · have hk_not : ¬ (M.family.complSubset (v.idx k)).InPos
          ((M.family.complSubset (v.idx k)).dom.toFun (Ψ.1 k)) := fun ⟨a, ha⟩ ↦
        (M.complSubset (v.idx k)).not_inPos_and_inNeg x
          ⟨(inPos_complSubset_iff M _ x).mpr ⟨a, Setoid.trans ha hΨk⟩,
           (hg_neg k).mp (Bool.eq_false_iff.mpr hgk)⟩
      rw [charReal_eq_zero_of_not_inPos hk_not, mul_zero, ite_eq_right hgk]
  rw [hrhs, simplePartialFun_toFun]
  let ℓg : Fin (disjrep M v).len :=
    (boolFunEquivFin v.len g).cast (congrArg PNat.val (disjrep_len M v).symm)
  have hℓg_symm : (boolFunEquivFin v.len).symm ℓg = g := by
    change (boolFunEquivFin v.len).symm ((boolFunEquivFin v.len g).cast _) = g
    exact Equiv.symm_apply_apply _ _
  rw [Finset.sum_eq_single ℓg]
  · rw [disjrep_coeff, hℓg_symm]
    by_cases hne : ∃ k : Fin v.len, g k = true
    · have hℓg_pos : (M.complSubset ((disjrep M v).idx ℓg)).InPos x := by
        rw [disjrep_idx, hℓg_symm, inPos_disjrepIdx_iff]
        refine ⟨hne, fun k ↦ ?_⟩
        cases hgk : g k
        · simpa only [Bool.false_eq_true, ↓reduceIte] using (hg_neg k).mp hgk
        · simpa only [↓reduceIte] using (hg_pos k).mp hgk
      obtain ⟨a, ha⟩ := hℓg_pos
      have hΦℓ := Setoid.trans (simpleDom_toFun_equiv M.family (disjrep M v) Φ ℓg) hp
      rw [charReal_eq_one_of_inPos
        ((inPos_complSubset_iff M _ _).mp ⟨a, Setoid.trans ha (Setoid.symm hΦℓ)⟩), mul_one]
    · push Not at hne
      rw [show disjrepCoeff v g = 0 from
        Finset.sum_eq_zero fun k _ ↦ ite_eq_right (hne k), zero_mul]
  · intro ℓ _ hℓne
    have hΦℓ := Setoid.trans (simpleDom_toFun_equiv M.family (disjrep M v) Φ ℓ) hp
    have hnot : ¬ (M.family.complSubset ((disjrep M v).idx ℓ)).InPos
        ((M.family.complSubset ((disjrep M v).idx ℓ)).dom.toFun (Φ.1 ℓ)) := by
      intro ⟨a, ha⟩
      have hpx : (M.complSubset ((disjrep M v).idx ℓ)).InPos x :=
        (inPos_complSubset_iff M _ x).mpr ⟨a, Setoid.trans ha hΦℓ⟩
      rw [disjrep_idx, inPos_disjrepIdx_iff] at hpx
      set f := (boolFunEquivFin v.len).symm ℓ
      have hfg : f ≠ g := fun h ↦ hℓne ((boolFunEquivFin v.len).symm.injective
        (h.trans hℓg_symm.symm))
      obtain ⟨k, hk⟩ : ∃ k : Fin v.len, f k ≠ g k := by
        by_contra hcon; push Not at hcon; exact hfg (funext hcon)
      have hfk := hpx.2 k
      cases h1 : f k <;> cases h2 : g k
      · exact hk (h1.trans h2.symm)
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hfk
        exact (M.complSubset (v.idx k)).not_inPos_and_inNeg x ⟨(hg_pos k).mp h2, hfk⟩
      · simp only [h1, ↓reduceIte] at hfk
        exact (M.complSubset (v.idx k)).not_inPos_and_inNeg x ⟨hfk, (hg_neg k).mp h2⟩
      · exact hk (h1.trans h2.symm)
    rw [charReal_eq_zero_of_not_inPos hnot, mul_zero]
  · intro h_abs; exact False.elim (h_abs (Finset.mem_univ ℓg))

/-- `prp: pre-7.8(i)`: `disjrep M v` represents the same partial function as `v`. -/
theorem disjrep_equiv (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (v : SimpleFun I) :
    PartialFun.Equiv (simplePartialFun M.family (disjrep M v)) (simplePartialFun M.family v) := by
  rw [simplePartialFun_equiv_iff]
  refine ⟨subsetEquiv_of_forall_iff fun x ↦ ?_, fun p ↦ disjrep_eval_eq M v p.1.1 p.1.2 p.2⟩
  rw [exists_simpleDom_equiv_iff, exists_simpleDom_equiv_iff]
  constructor
  · intro h
    let ℓ0 : Fin (disjrep M v).len :=
      (boolFunEquivFin v.len (fun _ ↦ true)).cast (congrArg PNat.val (disjrep_len M v).symm)
    have h0 := h ℓ0
    have hsym : (boolFunEquivFin v.len).symm ℓ0 = fun _ ↦ true := by
      change (boolFunEquivFin v.len).symm ((boolFunEquivFin v.len (fun _ ↦ true)).cast _) = _
      exact Equiv.symm_apply_apply _ _
    rw [disjrep_idx, hsym, ← inDom_complSubset_iff M, inDom_disjrepIdx_iff] at h0
    exact h0
  · intro h ℓ; rw [disjrep_idx, ← inDom_complSubset_iff M, inDom_disjrepIdx_iff]; exact h

/-- Congruence of `disjrep` with respect to `PartialFun.Equiv`. -/
theorem disjrep_congr (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) {v w : SimpleFun I}
    (h : PartialFun.Equiv (simplePartialFun M.family v) (simplePartialFun M.family w)) :
    PartialFun.Equiv (simplePartialFun M.family (disjrep M v))
      (simplePartialFun M.family (disjrep M w)) :=
  PartialFun.equiv_trans (disjrep_equiv M v)
    (PartialFun.equiv_trans h (PartialFun.equiv_symm (disjrep_equiv M w)))

private noncomputable def splitFun (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) :
    (m : ℕ) → I → (Fin m → I) → (Fin m → Bool) → I
  | 0, i, _, _ => i
  | m + 1, i, idx, g =>
    let prev := splitFun M m i (fun k ↦ idx k.castSucc) (fun k ↦ g k.castSucc)
    if g (Fin.last m) = true then M.andOp prev (idx (Fin.last m))
    else M.diffOp prev (idx (Fin.last m))

private lemma splitFun_sum_mu (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) :
    ∀ (m : ℕ) (i : I) (idx : Fin m → I),
      ∑ g : Fin m → Bool, M.mu (splitFun M m i idx g) = M.mu i
  | 0, i, _ =>
    let heq : (Fin 0 → Bool) ≃ Unit :=
      ⟨fun _ ↦ (), fun _ k ↦ Fin.elim0 k, fun _ ↦ funext (fun k ↦ Fin.elim0 k), fun () ↦ rfl⟩
    (Fintype.sum_equiv heq _ (fun _ ↦ M.mu i) (fun _ ↦ rfl)).trans (Fintype.sum_unique _)
  | m + 1, i, idx => by
    let e : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool :=
      ⟨fun g ↦ (fun k ↦ g k.castSucc, g (Fin.last m)), fun p ↦ Fin.lastCases p.2 p.1,
       fun _ ↦ funext (Fin.lastCases Fin.lastCases_last fun k ↦ Fin.lastCases_castSucc k),
       fun ⟨_, _⟩ ↦ by ext <;> simp⟩
    have h1 := Fintype.sum_equiv e (fun g ↦ M.mu (splitFun M (m + 1) i idx g))
      (fun p ↦ M.mu (if p.2 = true then
          M.andOp (splitFun M m i (fun k ↦ idx k.castSucc) p.1) (idx (Fin.last m))
        else
          M.diffOp (splitFun M m i (fun k ↦ idx k.castSucc) p.1) (idx (Fin.last m))))
      (fun _ ↦ rfl)
    rw [h1, Fintype.sum_prod_type]
    have hpair : ∀ g : Fin m → Bool,
        (∑ b : Bool, M.mu (if b = true then
            M.andOp (splitFun M m i (fun k ↦ idx k.castSucc) g) (idx (Fin.last m))
          else
            M.diffOp (splitFun M m i (fun k ↦ idx k.castSucc) g) (idx (Fin.last m)))) =
          M.mu (splitFun M m i (fun k ↦ idx k.castSucc) g) := fun g ↦ by
      rw [Fintype.sum_bool, ite_eq_left (rfl : true = true), ite_eq_right Bool.false_ne_true]
      exact (M.pms2Star (splitFun M m i (fun k ↦ idx k.castSucc) g) (idx (Fin.last m))).symm
    simp_rw [hpair]; exact splitFun_sum_mu M m i (fun k ↦ idx k.castSucc)

private lemma inDom_splitFun_iff (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) :
    ∀ (m : ℕ) (i : I) (idx : Fin m → I) (g : Fin m → Bool) (x : X),
      (M.complSubset (splitFun M m i idx g)).InDom x ↔
        (M.complSubset i).InDom x ∧ ∀ k : Fin m, (M.complSubset (idx k)).InDom x
  | 0, _, _, _, _ => by simp only [splitFun, IsEmpty.forall_iff, and_true]
  | m + 1, i, idx, g, x => by
    dsimp only [splitFun]
    have ih := inDom_splitFun_iff M m i (fun k ↦ idx k.castSucc) (fun k ↦ g k.castSucc) x
    by_cases hlast : g (Fin.last m) = true
    · rw [ite_eq_left hlast,
        ComplementedSubset.inDom_congr (M.complSubset_andOp _ _) x, inDom_cAnd, ih]
      exact ⟨fun ⟨⟨hi, hm⟩, hl⟩ ↦ ⟨hi, Fin.lastCases hl hm⟩,
        fun ⟨hi, hall⟩ ↦ ⟨⟨hi, fun k ↦ hall k.castSucc⟩, hall (Fin.last m)⟩⟩
    · rw [ite_eq_right hlast,
        ComplementedSubset.inDom_congr (M.complSubset_diffOp _ _) x, inDom_cDiff, ih]
      exact ⟨fun ⟨⟨hi, hm⟩, hl⟩ ↦ ⟨hi, Fin.lastCases hl hm⟩,
        fun ⟨hi, hall⟩ ↦ ⟨⟨hi, fun k ↦ hall k.castSucc⟩, hall (Fin.last m)⟩⟩

private lemma inPos_splitFun_iff (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) :
    ∀ (m : ℕ) (i : I) (idx : Fin m → I) (g : Fin m → Bool) (x : X),
      (M.complSubset (splitFun M m i idx g)).InPos x ↔
        (M.complSubset i).InPos x ∧
          ∀ k : Fin m, if g k = true then (M.complSubset (idx k)).InPos x
            else (M.complSubset (idx k)).InNeg x
  | 0, _, _, _, _ => by simp only [splitFun, IsEmpty.forall_iff, and_true]
  | m + 1, i, idx, g, x => by
    dsimp only [splitFun]
    have ih := inPos_splitFun_iff M m i (fun k ↦ idx k.castSucc) (fun k ↦ g k.castSucc) x
    by_cases hlast : g (Fin.last m) = true
    · rw [ite_eq_left hlast,
        ComplementedSubset.inPos_congr (M.complSubset_andOp _ _) x, inPos_cAnd, ih]
      refine ⟨fun ⟨⟨hi, hm⟩, hl⟩ ↦ ⟨hi, Fin.lastCases (by simpa [hlast] using hl) hm⟩,
        fun ⟨hi, hall⟩ ↦ ⟨⟨hi, fun k ↦ hall k.castSucc⟩, by simpa [hlast] using hall (Fin.last m)⟩⟩
    · have hlastf : g (Fin.last m) = false := Bool.eq_false_iff.mpr hlast
      rw [ite_eq_right hlast,
        ComplementedSubset.inPos_congr (M.complSubset_diffOp _ _) x, inPos_cDiff, ih]
      refine ⟨fun ⟨⟨hi, hm⟩, hl⟩ ↦ ⟨hi, Fin.lastCases (by simpa [hlastf] using hl) hm⟩,
        fun ⟨hi, hall⟩ ↦ ⟨⟨hi, fun k ↦ hall k.castSucc⟩, by simpa [hlastf] using hall (Fin.last m)⟩⟩

private lemma disjrepIdx_snoc_true_equiv (M : PreMeasureSpaceStar.{uᵢ, u, v} X I)
    {n : ℕ+} (idx : Fin n → I) (i : I) (g : Fin n → Bool) :
    disjrepIdx M (pnatLastCases i idx) (pnatLastCases true g) ≈ splitFun M (n : ℕ) i idx g := by
  refine M.inj_equiv (complSubset_equiv_of_inPos_inDom (fun x ↦ ?_) (fun x ↦ ?_))
  · rw [inPos_disjrepIdx_iff, inPos_splitFun_iff]
    constructor
    · rintro ⟨_, h⟩
      refine ⟨by simpa only [pnatLastCases_last, ↓reduceIte] using h (Fin.last (n : ℕ)),
        fun k ↦ by
          have hk := h (Fin.castAdd 1 k); rwa [pnatLastCases_castAdd, pnatLastCases_castAdd] at hk⟩
    · rintro ⟨hi, h⟩
      refine ⟨⟨Fin.last (n : ℕ), pnatLastCases_last true g⟩, pnat_succ_cases ?_ fun k ↦ ?_⟩
      · rw [pnatLastCases_last, pnatLastCases_last]; simpa only [↓reduceIte] using hi
      · rw [pnatLastCases_castAdd, pnatLastCases_castAdd]; exact h k
  · rw [inDom_disjrepIdx_iff, inDom_splitFun_iff]
    exact ⟨fun h ↦ ⟨by have hl := h (Fin.last (n : ℕ)); rwa [pnatLastCases_last] at hl,
        fun k ↦ by have hk := h (Fin.castAdd 1 k); rwa [pnatLastCases_castAdd] at hk⟩,
      fun ⟨hi, h⟩ ↦ pnat_succ_cases (by rw [pnatLastCases_last]; exact hi)
        fun k ↦ by rw [pnatLastCases_castAdd]; exact h k⟩

private lemma disjrepIdx_split_equiv (M : PreMeasureSpaceStar.{uᵢ, u, v} X I)
    {n : ℕ+} (idx : Fin (n + 1 : ℕ+) → I) (g : Fin n → Bool)
    (hg : ∃ k : Fin n, g k = true) :
    let idx₀ : Fin n → I := fun k ↦ idx (Fin.castAdd 1 k)
    let i : I := idx (Fin.last (n : ℕ))
    let jg := disjrepIdx M idx₀ g
    disjrepIdx M idx (pnatLastCases true g) ≈ M.andOp jg i ∧
    disjrepIdx M idx (pnatLastCases false g) ≈ M.diffOp jg i := by
  intro idx₀ i jg
  constructor
  · refine M.inj_equiv (complSubset_equiv_of_inPos_inDom (fun x ↦ ?_) (fun x ↦ ?_))
    · rw [inPos_disjrepIdx_iff, ComplementedSubset.inPos_congr (M.complSubset_andOp jg i) x,
        inPos_cAnd, inPos_disjrepIdx_iff]
      constructor
      · rintro ⟨_, h⟩
        refine ⟨⟨hg, fun k ↦ by have hk := h (Fin.castAdd 1 k); rwa [pnatLastCases_castAdd] at hk⟩,
          ?_⟩
        have hl := h (Fin.last (n : ℕ)); rw [pnatLastCases_last] at hl
        simpa only [↓reduceIte] using hl
      · rintro ⟨⟨_, h₀⟩, hi⟩
        refine ⟨⟨Fin.last (n : ℕ), pnatLastCases_last true g⟩, pnat_succ_cases ?_ fun k ↦ ?_⟩
        · rw [pnatLastCases_last]; simpa only [↓reduceIte] using hi
        · rw [pnatLastCases_castAdd]; exact h₀ k
    · rw [inDom_disjrepIdx_iff, ComplementedSubset.inDom_congr (M.complSubset_andOp jg i) x,
        inDom_cAnd, inDom_disjrepIdx_iff]
      exact ⟨fun h ↦ ⟨fun k ↦ h (Fin.castAdd 1 k), h (Fin.last (n : ℕ))⟩,
        fun ⟨h₀, hi⟩ ↦ pnat_succ_cases hi h₀⟩
  · refine M.inj_equiv (complSubset_equiv_of_inPos_inDom (fun x ↦ ?_) (fun x ↦ ?_))
    · rw [inPos_disjrepIdx_iff, ComplementedSubset.inPos_congr (M.complSubset_diffOp jg i) x,
        inPos_cDiff, inPos_disjrepIdx_iff]
      obtain ⟨k₀, hk₀⟩ := hg
      constructor
      · rintro ⟨_, h⟩
        refine ⟨⟨⟨k₀, hk₀⟩,
          fun k ↦ by have hk := h (Fin.castAdd 1 k); rwa [pnatLastCases_castAdd] at hk⟩, ?_⟩
        have hl := h (Fin.last (n : ℕ)); rw [pnatLastCases_last] at hl
        simpa only [Bool.false_eq_true, ↓reduceIte] using hl
      · rintro ⟨⟨_, h₀⟩, hi⟩
        refine ⟨⟨Fin.castAdd 1 k₀, by rw [pnatLastCases_castAdd]; exact hk₀⟩,
          pnat_succ_cases ?_ fun k ↦ ?_⟩
        · rw [pnatLastCases_last]; simpa only [Bool.false_eq_true, ↓reduceIte] using hi
        · rw [pnatLastCases_castAdd]; exact h₀ k
    · rw [inDom_disjrepIdx_iff, ComplementedSubset.inDom_congr (M.complSubset_diffOp jg i) x,
        inDom_cDiff, inDom_disjrepIdx_iff]
      exact ⟨fun h ↦ ⟨fun k ↦ h (Fin.castAdd 1 k), h (Fin.last (n : ℕ))⟩,
        fun ⟨h₀, hi⟩ ↦ pnat_succ_cases hi h₀⟩

private lemma disjrep_integral_aux (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) :
    ∀ (m : ℕ) (coeff : Fin (pnatSucc m) → ℝ) (idx : Fin (pnatSucc m) → I),
      (∑ f : Fin (pnatSucc m) → Bool,
        (∑ k, if f k = true then coeff k else 0) * M.mu (disjrepIdx M idx f)) =
      ∑ k, coeff k * M.mu (idx k)
  | 0, coeff, idx => by
    let heq : (Fin (pnatSucc 0) → Bool) ≃ Bool :=
      ⟨fun f ↦ f 0, fun b _ ↦ b, fun _ ↦ funext (fun k ↦ Fin.eq_zero k ▸ rfl), fun _ ↦ rfl⟩
    rw [Fintype.sum_equiv heq _ (fun b ↦ (if b = true then coeff 0 else 0) *
        M.mu (disjrepIdx M idx (fun _ ↦ b))) (fun f ↦ by
      have hf0 : (fun _ : Fin (pnatSucc 0) ↦ f 0) = f := funext fun k ↦ Fin.eq_zero k ▸ rfl
      rw [sum_pnatSucc_zero (fun k ↦ if f k = true then coeff k else 0)]
      change (if f 0 = true then coeff 0 else 0) * M.mu (disjrepIdx M idx f) =
        (if f 0 = true then coeff 0 else 0) * M.mu (disjrepIdx M idx (fun _ ↦ f 0))
      rw [hf0])]
    rw [Fintype.sum_bool, ite_eq_left (rfl : true = true), ite_eq_right Bool.false_ne_true,
      zero_mul, add_zero]
    have hidx : disjrepIdx M idx (fun _ ↦ true) = idx 0 := by
      dsimp only [disjrepIdx]
      rw [dite_eq_right (fun h ↦ Bool.noConfusion (h 0)), dite_eq_left (fun _ ↦ rfl)]
      exact M.finAndOp_one (f := idx)
    rw [hidx, sum_pnatSucc_zero]
  | m + 1, coeff, idx => by
    let n₀ : ℕ+ := pnatSucc m
    let coeff₀ : Fin n₀ → ℝ := fun k ↦ coeff (Fin.castAdd 1 k)
    let idx₀ : Fin n₀ → I := fun k ↦ idx (Fin.castAdd 1 k)
    let c : ℝ := coeff (Fin.last (n₀ : ℕ)); let i : I := idx (Fin.last (n₀ : ℕ))
    let e : (Fin (pnatSucc (m + 1)) → Bool) ≃ (Fin n₀ → Bool) × Bool :=
      ⟨fun f ↦ (fun k ↦ f (Fin.castAdd 1 k), f (Fin.last (n₀ : ℕ))), fun p ↦ pnatLastCases p.2 p.1,
       fun _ ↦ funext (pnat_succ_cases (pnatLastCases_last _ _)
         fun k ↦ pnatLastCases_castAdd _ _ k),
       fun ⟨g, b⟩ ↦ Prod.ext (funext fun k ↦ pnatLastCases_castAdd b g k) (pnatLastCases_last b g)⟩
    have hcoeff_split : ∀ (g : Fin n₀ → Bool) (b : Bool),
        (∑ k : Fin (pnatSucc (m + 1)), if pnatLastCases b g k = true then coeff k else 0) =
        (∑ k : Fin n₀, if g k = true then coeff₀ k else 0) + (if b = true then c else 0) := by
      intro g b
      rw [sum_pnatSucc_succ m (fun k ↦ if pnatLastCases b g k = true then coeff k else 0)]
      congr 1
      · exact Finset.sum_congr rfl fun k _ ↦ by rw [pnatLastCases_castAdd]
      · rw [pnatLastCases_last]
    rw [Fintype.sum_equiv e _ (fun p ↦
        ((∑ k : Fin n₀, if p.1 k = true then coeff₀ k else 0) + (if p.2 = true then c else 0)) *
        M.mu (disjrepIdx M idx (pnatLastCases p.2 p.1))) (fun f ↦ by
      have hf : f = pnatLastCases (e f).2 (e f).1 := (e.left_inv f).symm
      rw [← hcoeff_split (e f).1 (e f).2]; conv_lhs => rw [hf])]
    rw [Fintype.sum_prod_type]
    have hpair : ∀ g : Fin n₀ → Bool,
        (∑ b : Bool,
          ((∑ k : Fin n₀, if g k = true then coeff₀ k else 0) + (if b = true then c else 0)) *
          M.mu (disjrepIdx M idx (pnatLastCases b g))) =
        (∑ k : Fin n₀, if g k = true then coeff₀ k else 0) * M.mu (disjrepIdx M idx₀ g) +
          c * M.mu (disjrepIdx M idx (pnatLastCases true g)) := by
      intro g
      rw [Fintype.sum_bool, ite_eq_left (rfl : true = true), ite_eq_right Bool.false_ne_true,
        add_zero]
      by_cases hg : ∃ k : Fin n₀, g k = true
      · obtain ⟨hT, hF⟩ := disjrepIdx_split_equiv M idx g hg
        have hmuT : M.mu (disjrepIdx M idx (pnatLastCases true g)) =
            M.mu (M.andOp (disjrepIdx M idx₀ g) i) := M.mu_congr hT
        have hmuF : M.mu (disjrepIdx M idx (pnatLastCases false g)) =
            M.mu (M.diffOp (disjrepIdx M idx₀ g) i) := M.mu_congr hF
        have hpms := M.pms2Star (disjrepIdx M idx₀ g) i
        rw [hmuT, hmuF, hpms]; ring
      · push Not at hg; rw [Finset.sum_eq_zero fun k _ ↦ ite_eq_right (hg k)]; ring
    simp_rw [hpair, Finset.sum_add_distrib, ← Finset.mul_sum]
    have ih := disjrep_integral_aux M m coeff₀ idx₀
    have hidx_eq : idx = pnatLastCases i idx₀ :=
      funext (pnat_succ_cases (pnatLastCases_last i idx₀).symm fun k ↦
        (pnatLastCases_castAdd i idx₀ k).symm)
    have hsum_split : ∑ g : Fin n₀ → Bool, M.mu (disjrepIdx M idx (pnatLastCases true g)) =
        M.mu i := by
      have hsplit_eq : ∀ g : Fin n₀ → Bool,
          M.mu (disjrepIdx M idx (pnatLastCases true g)) =
            M.mu (splitFun M (n₀ : ℕ) i idx₀ g) := fun g ↦
        M.mu_congr (by have he := disjrepIdx_snoc_true_equiv M idx₀ i g; rwa [← hidx_eq] at he)
      simp_rw [hsplit_eq]; exact splitFun_sum_mu M (n₀ : ℕ) i idx₀
    rw [ih, hsum_split, sum_pnatSucc_succ m (fun k ↦ coeff k * M.mu (idx k))]

/-- `prp: pre-7.8(ii)`: `disjrep M v` has the same raw pre-integral as `v`. -/
theorem disjrep_integral (M : PreMeasureSpaceStar.{uᵢ, u, v} X I) (v : SimpleFun I) :
    simpleRawIntegral M (disjrep M v) = simpleRawIntegral M v := by
  rw [simpleRawIntegral_def, simpleRawIntegral_def]
  let e : Fin (disjrep M v).len ≃ (Fin v.len → Bool) :=
    (finCongr (by rw [disjrep_len]; rfl)).trans (boolFunEquivFin v.len).symm
  have h1 : (∑ ℓ : Fin (disjrep M v).len,
      (disjrep M v).coeff ℓ * M.mu ((disjrep M v).idx ℓ)) =
      ∑ f : Fin v.len → Bool, disjrepCoeff v f * M.mu (disjrepIdx M v.idx f) :=
    Fintype.sum_equiv e _ _ fun ℓ ↦ by rw [disjrep_coeff, disjrep_idx]; rfl
  rw [h1]
  have hgen : ∀ (len : ℕ+) (hpn : len = pnatSucc ((v.len : ℕ) - 1))
      (coeff : Fin len → ℝ) (idx : Fin len → I),
      (∑ f : Fin len → Bool,
        (∑ k, if f k = true then coeff k else 0) * M.mu (disjrepIdx M idx f)) =
      ∑ k, coeff k * M.mu (idx k) := by
    intro len hpn coeff idx; subst hpn; exact disjrep_integral_aux M _ coeff idx
  exact hgen v.len (pnatSucc_sub_one v.len) v.coeff v.idx

end Disjrep

/-! ### 3. Disjoint Simple Function Induction (`rem: simpleInduction`) -/

section SimpleInduction
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I]

private lemma simplePartialFun_of_len_one (C : ComplementedFamily.{uᵢ, u, v} I X)
    (n : ℕ+) (hn : n = 1) (coeff : Fin n → ℝ) (idx : Fin n → I) :
    PartialFun.Equiv
      (simplePartialFun C (SimpleFun.single (coeff (hn ▸ (0 : Fin (1 : ℕ+))))
        (idx (hn ▸ (0 : Fin (1 : ℕ+))))))
      (simplePartialFun C ⟨n, coeff, idx⟩) := by
  subst hn
  refine PartialFun.equiv_trans (simplePartialFun_single C (coeff 0) (idx 0)) ?_
  rw [partialFun_real_equiv_iff_dom_inter]
  refine ⟨subsetEquiv_of_forall_iff fun x ↦ ?_, fun p ↦ ?_⟩
  · rw [pSmul_dom, charReal_dom, simplePartialFun_dom, exists_simpleDom_equiv_iff,
      ← (C.complSubset (idx 0)).inDom_def]
    exact ⟨fun h k ↦ Fin.eq_zero k ▸ h, fun h ↦ h 0⟩
  · simp only [pSmul_dom, charReal_dom, simplePartialFun_dom, simplePartialFun_toFun]
    change coeff 0 * (charReal (C.complSubset (idx 0))).toFun p.1.1 =
      ∑ k : Fin (1 : ℕ+), coeff k * (charReal (C.complSubset (idx k))).toFun (p.1.2.1 k)
    rw [sum_pnat_one (fun k ↦ coeff k * (charReal (C.complSubset (idx k))).toFun (p.1.2.1 k))]
    refine congrArg (coeff 0 * ·) ((real_equiv_iff _ _).mp
      ((charReal (C.complSubset (idx 0))).map_equiv ((C.complSubset (idx 0)).dom.inj_of_equiv
        (Setoid.trans p.2 (Setoid.symm (simpleDom_toFun_equiv C ⟨1, coeff, idx⟩ p.1.2 0))))))

private lemma simplePartialFun_add_single_eq (C : ComplementedFamily.{uᵢ, u, v} I X)
    (n₀ : ℕ+) (coeff : Fin (n₀ + 1 : ℕ+) → ℝ) (idx : Fin (n₀ + 1 : ℕ+) → I) :
    let v₀ : SimpleFun I := ⟨n₀, fun k ↦ coeff (Fin.castAdd 1 k), fun k ↦ idx (Fin.castAdd 1 k)⟩
    let a := coeff (Fin.last (n₀ : ℕ))
    let i := idx (Fin.last (n₀ : ℕ))
    PartialFun.Equiv
      (simplePartialFun C (v₀.add (SimpleFun.single a i)))
      (simplePartialFun C ⟨n₀ + 1, coeff, idx⟩) := by
  intro v₀ a i
  refine PartialFun.equiv_trans (simplePartialFun_add C v₀ (SimpleFun.single a i)) ?_
  rw [partialFun_real_equiv_iff_dom_inter]
  simp only [pAdd_dom, simplePartialFun_dom]
  refine ⟨subsetEquiv_of_forall_iff fun x ↦ ?_, fun q ↦ ?_⟩
  · rw [exists_inter_equiv_iff, exists_simpleDom_equiv_iff, exists_simpleDom_equiv_iff,
      exists_simpleDom_equiv_iff]
    refine ⟨fun ⟨h0, h1⟩ ↦ pnat_succ_cases (by simpa only [SimpleFun.single_idx] using h1 0) h0,
      fun h ↦ ⟨fun k ↦ h (Fin.castAdd 1 k),
        fun _ ↦ by simpa only [SimpleFun.single_idx] using h (Fin.last (n₀ : ℕ))⟩⟩
  · let Φ₀ : (simpleDom C v₀).Carrier := q.1.1.1.1
    let Φ₁ : (simpleDom C (SimpleFun.single a i)).Carrier := q.1.1.1.2
    let Ψ : (simpleDom C ⟨n₀ + 1, coeff, idx⟩).Carrier := q.1.2
    have h01 := q.1.1.2; have h0Ψ := q.2
    change (simplePartialFun C v₀).toFun Φ₀ + (simplePartialFun C (SimpleFun.single a i)).toFun Φ₁ =
      (simplePartialFun C ⟨n₀ + 1, coeff, idx⟩).toFun Ψ
    rw [simplePartialFun_toFun, simplePartialFun_single_toFun, simplePartialFun_toFun,
      sum_pnat_succ (fun k ↦ coeff k * (charReal (C.complSubset (idx k))).toFun (Ψ.1 k))]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ congrArg (coeff (Fin.castAdd 1 k) * ·) ?_
      exact (real_equiv_iff _ _).mp ((charReal (C.complSubset (idx (Fin.castAdd 1 k)))).map_equiv
        ((C.complSubset (idx (Fin.castAdd 1 k))).dom.inj_of_equiv
          (Setoid.trans (simpleDom_toFun_equiv C v₀ Φ₀ k)
            (Setoid.trans h0Ψ (Setoid.symm (simpleDom_toFun_equiv C _ Ψ (Fin.castAdd 1 k)))))))
    · exact congrArg (a * ·) ((real_equiv_iff _ _).mp ((charReal (C.complSubset i)).map_equiv
        ((C.complSubset i).dom.inj_of_equiv
          (Setoid.trans (simpleDom_toFun_equiv C (SimpleFun.single a i) Φ₁ 0)
            (Setoid.trans (Setoid.symm h01)
              (Setoid.trans h0Ψ
                (Setoid.symm (simpleDom_toFun_equiv C _ Ψ (Fin.last (n₀ : ℕ))))))))))

private lemma simple_induction_disjoint [Nonempty X] (M : PreMeasureSpaceStar.{uᵢ, u, v} X I)
    (P : SimpleFun I → Prop)
    (hcongr : ∀ {v w : SimpleFun I},
      PartialFun.Equiv (simplePartialFun M.family v) (simplePartialFun M.family w) →
      P v → P w)
    (hsingle : ∀ (a : ℝ) (i : I), P (SimpleFun.single a i))
    (hadd : ∀ (v : SimpleFun I) (a : ℝ) (i : I),
      IsDisjointSimple M.family v →
      (∀ k : Fin v.len, IsDisjointIndices M.family (v.idx k) i) →
      P v → P (v.add (SimpleFun.single a i))) :
    ∀ (m : ℕ) (v : SimpleFun I), v.len = pnatSucc m → IsDisjointSimple M.family v → P v
  | 0, v, hv, _ => by
    rcases v with ⟨len, coeff, idx⟩; dsimp only at hv
    exact hcongr (simplePartialFun_of_len_one M.family len hv coeff idx)
      (hsingle (coeff (hv ▸ (0 : Fin (1 : ℕ+)))) (idx (hv ▸ (0 : Fin (1 : ℕ+)))))
  | m + 1, v, hv, hvdisj => by
    let n₀ : ℕ+ := pnatSucc m
    rcases v with ⟨len, coeff, idx⟩; dsimp only at hv; subst hv
    let v₀ : SimpleFun I := ⟨n₀, fun k ↦ coeff (Fin.castAdd 1 k), fun k ↦ idx (Fin.castAdd 1 k)⟩
    let a := coeff (Fin.last (n₀ : ℕ)); let i := idx (Fin.last (n₀ : ℕ))
    have hv₀_disj : IsDisjointSimple M.family v₀ := fun k l hkl ↦
      hvdisj (Fin.castAdd 1 k) (Fin.castAdd 1 l)
        (fun h ↦ hkl (Fin.ext (congrArg (Fin.val : Fin (pnatSucc (m + 1)) → ℕ) h)))
    have hi_disj : ∀ k : Fin v₀.len, IsDisjointIndices M.family (v₀.idx k) i := fun k ↦
      hvdisj (Fin.castAdd 1 k) (Fin.last (n₀ : ℕ))
        (fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_lt k.isLt))
    exact hcongr (simplePartialFun_add_single_eq M.family n₀ coeff idx)
      (hadd v₀ a i hv₀_disj hi_disj
        (simple_induction_disjoint M P hcongr hsingle hadd m v₀ rfl hv₀_disj))

/-- `rem: simpleInduction`: induction principle on simple functions via `disjrep`. -/
theorem simple_induction [Nonempty X] (M : PreMeasureSpaceStar.{uᵢ, u, v} X I)
    (P : SimpleFun I → Prop)
    (hcongr : ∀ {v w : SimpleFun I},
      PartialFun.Equiv (simplePartialFun M.family v) (simplePartialFun M.family w) →
      P v → P w)
    (hsingle : ∀ (a : ℝ) (i : I), P (SimpleFun.single a i))
    (hadd : ∀ (v : SimpleFun I) (a : ℝ) (i : I),
      IsDisjointSimple M.family v →
      (∀ k : Fin v.len, IsDisjointIndices M.family (v.idx k) i) →
      P v → P (v.add (SimpleFun.single a i)))
    (v : SimpleFun I) : P v := by
  let d := disjrep M v
  exact hcongr (disjrep_equiv M v)
    (simple_induction_disjoint M P hcongr hsingle hadd ((d.len : ℕ) - 1) d
      (pnatSucc_sub_one d.len) (disjrep_isDisjointSimple M v))

end SimpleInduction

/-! ### 4. Monotonicity and Congruence of the Simple Integral (`lem: pre-10.6`) -/

section Pre10_6
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I] [Nonempty X]

/-- If `v` is non-negative on its domain, then `0 ≤ simpleRawIntegral M v`. -/
theorem simpleRawIntegral_nonneg (M : PreMeasureSpaceStar.{uᵢ, u, v} X I)
    {v : SimpleFun I} (hv : (simplePartialFun M.family v).IsNonneg) :
    0 ≤ simpleRawIntegral M v := by
  let d := disjrep M v
  have hd_nonneg := (PartialFun.isNonneg_congr (disjrep_equiv M v)).mpr hv
  have hd_disj := disjrep_isDisjointSimple M v
  rw [← disjrep_integral M v, simpleRawIntegral_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  by_cases hex : ∃ Φ : (simpleDom M.family d).Carrier,
      (M.complSubset (d.idx k)).InPos ((simpleDom M.family d).toFun Φ)
  · obtain ⟨Φ, hΦ⟩ := hex
    have hcoeff : 0 ≤ d.coeff k := by
      rw [← simplePartialFun_eq_coeff_of_disjoint hd_disj hΦ]; exact hd_nonneg Φ
    exact mul_nonneg hcoeff (M.mu_nonneg (d.idx k))
  · push Not at hex
    rw [mu_eq_zero_of_not_inPos_on_domInter M d.idx hex, mul_zero]

/-- `lem: pre-10.6(i)`: pointwise inequality `v ≤ w` on `dom₀(v) ∩ dom₀(w)` implies
`simpleRawIntegral M v ≤ simpleRawIntegral M w`. -/
theorem simpleRawIntegral_le_of_le (M : PreMeasureSpaceStar.{uᵢ, u, v} X I)
    {v w : SimpleFun I}
    (hle : ∀ p : ((simpleDom M.family v).inter (simpleDom M.family w)).Carrier,
      (simplePartialFun M.family v).toFun p.1.1 ≤ (simplePartialFun M.family w).toFun p.1.2) :
    simpleRawIntegral M v ≤ simpleRawIntegral M w := by
  let u := w.add (SimpleFun.smul (-1) v)
  have hu_equiv : PartialFun.Equiv (simplePartialFun M.family u)
      (pAdd (simplePartialFun M.family w) (pSmul (-1) (simplePartialFun M.family v))) :=
    PartialFun.equiv_trans (simplePartialFun_add M.family w (SimpleFun.smul (-1) v))
      (pAdd_congr (PartialFun.equiv_refl _) (simplePartialFun_smul M.family (-1) v))
  have hu_nonneg : (simplePartialFun M.family u).IsNonneg := by
    intro Φ
    obtain ⟨q, _, hval⟩ := exists_eq_of_le hu_equiv.1 Φ
    have hle' := hle ⟨(q.1.2, q.1.1), Setoid.symm q.2⟩
    have hq_val : (pAdd (simplePartialFun M.family w)
        (pSmul (-1) (simplePartialFun M.family v))).toFun q =
        (simplePartialFun M.family w).toFun q.1.1 - (simplePartialFun M.family v).toFun q.1.2 := by
      change (simplePartialFun M.family w).toFun q.1.1 +
          (-1) * (simplePartialFun M.family v).toFun q.1.2 =
        (simplePartialFun M.family w).toFun q.1.1 - (simplePartialFun M.family v).toFun q.1.2
      ring
    linarith
  have hu_int := simpleRawIntegral_nonneg M hu_nonneg
  have hu_eq : simpleRawIntegral M u = simpleRawIntegral M w - simpleRawIntegral M v := by
    rw [simpleRawIntegral_add, simpleRawIntegral_smul]; ring
  linarith

/-- `lem: pre-10.6(ii)`: equivalent simple functions have equal raw pre-integrals. -/
theorem simpleRawIntegral_congr (M : PreMeasureSpaceStar.{uᵢ, u, v} X I)
    {v w : SimpleFun I}
    (heq : PartialFun.Equiv (simplePartialFun M.family v) (simplePartialFun M.family w)) :
    simpleRawIntegral M v = simpleRawIntegral M w :=
  le_antisymm
    (simpleRawIntegral_le_of_le M fun p ↦ (toFun_eq_of_equiv heq p.2).le)
    (simpleRawIntegral_le_of_le M fun p ↦ (toFun_eq_of_equiv (PartialFun.equiv_symm heq) p.2).le)

end Pre10_6

/-! ### 5. `PreMeasureSpace` Convenience Wrappers -/

namespace PreMeasureSpace

section SimpleWrappers
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I] [Nonempty X]
  (M : PreMeasureSpace.{uᵢ, u, v} X I)

/-- Convenience wrapper for `disjrep_isDisjointSimple`. -/
theorem disjrep_isDisjointSimple (v : SimpleFun I) :
    IsDisjointSimple M.family (BishopMeasure.disjrep M.toStar v) :=
  BishopMeasure.disjrep_isDisjointSimple M.toStar v

/-- Convenience wrapper for `disjrep_equiv`. -/
theorem disjrep_equiv (v : SimpleFun I) :
    PartialFun.Equiv (simplePartialFun M.family (BishopMeasure.disjrep M.toStar v))
      (simplePartialFun M.family v) :=
  BishopMeasure.disjrep_equiv M.toStar v

/-- Convenience wrapper for `disjrep_integral`. -/
theorem disjrep_integral (v : SimpleFun I) :
    simpleRawIntegral M.toStar (BishopMeasure.disjrep M.toStar v) = simpleRawIntegral M.toStar v :=
  BishopMeasure.disjrep_integral M.toStar v

/-- Convenience wrapper for `simple_induction`. -/
theorem simple_induction (P : SimpleFun I → Prop)
    (hcongr : ∀ {v w : SimpleFun I},
      PartialFun.Equiv (simplePartialFun M.family v) (simplePartialFun M.family w) → P v → P w)
    (hsingle : ∀ (a : ℝ) (i : I), P (SimpleFun.single a i))
    (hadd : ∀ (v : SimpleFun I) (a : ℝ) (i : I), IsDisjointSimple M.family v →
      (∀ k : Fin v.len, IsDisjointIndices M.family (v.idx k) i) →
      P v → P (v.add (SimpleFun.single a i)))
    (v : SimpleFun I) : P v :=
  BishopMeasure.simple_induction M.toStar P hcongr hsingle hadd v

/-- Convenience wrapper for `simpleRawIntegral_le_of_le`. -/
theorem simpleRawIntegral_le_of_le {v w : SimpleFun I}
    (hle : ∀ p : ((simpleDom M.family v).inter (simpleDom M.family w)).Carrier,
      (simplePartialFun M.family v).toFun p.1.1 ≤ (simplePartialFun M.family w).toFun p.1.2) :
    simpleRawIntegral M.toStar v ≤ simpleRawIntegral M.toStar w :=
  BishopMeasure.simpleRawIntegral_le_of_le M.toStar hle

/-- Convenience wrapper for `simpleRawIntegral_congr`. -/
theorem simpleRawIntegral_congr {v w : SimpleFun I}
    (heq : PartialFun.Equiv (simplePartialFun M.family v) (simplePartialFun M.family w)) :
    simpleRawIntegral M.toStar v = simpleRawIntegral M.toStar w :=
  BishopMeasure.simpleRawIntegral_congr M.toStar heq

end SimpleWrappers

end PreMeasureSpace

end Papers.arxiv_2207_08684.BishopMeasure
