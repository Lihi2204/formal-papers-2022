module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Kobayashi, "Optimal General Factor
   Problem and Jump System Intersection", arXiv:2209.00779, https://arxiv.org/abs/2209.00779.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Matroid.Basic
public import Papers.arxiv_2209_00779.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Matroid.Dual
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matroid Examples of Jump Systems with the SBO Property

This module formalizes Section 1.3 Examples 1.1–1.2 (`main.tex:211-231`) of Kobayashi,
*Optimal General Factor Problem and Jump System Intersection* (`arXiv:2209.00779`):

* **Example 1.1 (`ex:01`, `main.tex:211-220`)**: For any finite matroid `M`, the characteristic
  vectors of bases of `M` satisfy `(SBO-JUMP)` if and only if `M` is strongly base orderable
  (`IsStronglyBaseOrderable`), whereas every finite matroid gives a constant-parity jump system.
  The graphic matroid `M(K₄)` provides an explicit witness showing that `(SBO-JUMP)` is strictly
  smaller than constant-parity jump systems (`main.tex:219-220`).
* **Example 1.2 (`ex:01'`, `main.tex:225-231`)**: Merging elements of a strongly base orderable
  matroid along a partition yields a jump system with the SBO property.
-/

public section

namespace Papers.arxiv_2209_00779

/-! ### Example 1.1: Strongly Base Orderable Matroids (`main.tex:211-220`) -/

section Example1

/-- A matroid `M = (S, ℬ)` is *strongly base orderable* (`main.tex:213-215`) if for any two bases
`B₁, B₂` there exists a bijection `f : (B₁ \ B₂) ≃ (B₂ \ B₁)` such that
`(B₁ \ X) ∪ {f(x) | x ∈ X}` is a base for every `X ⊆ B₁ \ B₂`. -/
def IsStronglyBaseOrderable {S : Type*} (M : Matroid S) : Prop :=
  ∀ B₁ B₂ : Set S, M.IsBase B₁ → M.IsBase B₂ →
    ∃ f : ↑(B₁ \ B₂) ≃ ↑(B₂ \ B₁),
      ∀ X : Set ↑(B₁ \ B₂),
        M.IsBase ((B₁ \ (Subtype.val '' X)) ∪ (Subtype.val '' (f '' X)))

theorem isStronglyBaseOrderable_iff {S : Type*} (M : Matroid S) :
    IsStronglyBaseOrderable M ↔
      ∀ B₁ B₂ : Set S, M.IsBase B₁ → M.IsBase B₂ →
        ∃ f : ↑(B₁ \ B₂) ≃ ↑(B₂ \ B₁),
          ∀ X : Set ↑(B₁ \ B₂),
            M.IsBase ((B₁ \ (Subtype.val '' X)) ∪ (Subtype.val '' (f '' X))) := Iff.rfl

/-- The set of characteristic vectors `χ_B ∈ {0, 1}^S ⊆ ℤ^S` of bases of `M` (`main.tex:216`). -/
def baseIndicatorSet {S : Type*} (M : Matroid S) : Set (S → ℤ) :=
  {x | ∃ B : Set S, M.IsBase B ∧ ∀ e : S, (e ∈ B → x e = 1) ∧ (e ∉ B → x e = 0)}

theorem mem_baseIndicatorSet_iff {S : Type*} (M : Matroid S) (x : S → ℤ) :
    x ∈ baseIndicatorSet M ↔
      ∃ B : Set S, M.IsBase B ∧ ∀ e : S, (e ∈ B → x e = 1) ∧ (e ∉ B → x e = 0) :=
  Iff.rfl

private theorem base_indicator_eq_ite {S : Type*} {B : Set S} {x : S → ℤ} [DecidablePred (· ∈ B)]
    (hx : ∀ e : S, (e ∈ B → x e = 1) ∧ (e ∉ B → x e = 0)) (e : S) :
    x e = if e ∈ B then 1 else 0 := by
  by_cases he : e ∈ B
  · simp [he, (hx e).1 he]
  · simp [he, (hx e).2 he]

private theorem sum_base_indicator {S : Type*} [Fintype S] {B : Set S} {x : S → ℤ}
    (hx : ∀ e : S, (e ∈ B → x e = 1) ∧ (e ∉ B → x e = 0)) :
    ∑ e : S, x e = (B.ncard : ℤ) := by
  classical
  have h1 : ∑ e : S, x e = ∑ e : S, (if e ∈ B then (1 : ℤ) else 0) :=
    Finset.sum_congr rfl fun e _ ↦ base_indicator_eq_ite hx e
  rw [h1, Finset.sum_boole]
  have hfin : B.Finite := Set.toFinite B
  have hcard : (Finset.univ.filter fun e : S ↦ e ∈ B) = hfin.toFinset := by
    ext e; simp
  rw [hcard, ← Set.ncard_eq_toFinset_card B hfin]

/-- Base indicators of any finite matroid have constant coordinate sum, hence constant parity. -/
theorem isConstantParity_baseIndicatorSet {S : Type*} [Fintype S] (M : Matroid S) :
    IsConstantParity (baseIndicatorSet M) := by
  rw [isConstantParity_iff]
  rintro x ⟨B₁, hB₁, hx⟩ y ⟨B₂, hB₂, hy⟩
  rw [Finset.sum_sub_distrib, sum_base_indicator hx, sum_base_indicator hy,
    hB₁.ncard_eq_ncard_of_isBase hB₂, sub_self]
  exact ⟨0, by ring⟩

private theorem reverse_base_exchange {S : Type*} {M : Matroid S} {B₁ B₂ : Set S}
    (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂) {a : S} (ha : a ∈ B₂ \ B₁) :
    ∃ b ∈ B₁ \ B₂, M.IsBase (insert a (B₁ \ {b})) := by
  have haE : a ∈ M.E := hB₂.subset_ground ha.1
  have hdual₁ : M✶.IsBase (M.E \ B₁) := hB₁.compl_isBase_dual
  have hdual₂ : M✶.IsBase (M.E \ B₂) := hB₂.compl_isBase_dual
  have ha' : a ∈ (M.E \ B₁) \ (M.E \ B₂) := ⟨⟨haE, ha.2⟩, fun h ↦ h.2 ha.1⟩
  obtain ⟨b, hb, hB'⟩ := hdual₁.exchange hdual₂ ha'
  have hb₁ : b ∈ B₁ := by
    by_contra hnb
    exact hb.2 ⟨hb.1.1, hnb⟩
  have hb₂ : b ∉ B₂ := hb.1.2
  refine ⟨b, ⟨hb₁, hb₂⟩, ?_⟩
  have hset : M.E \ (insert b ((M.E \ B₁) \ {a})) = insert a (B₁ \ {b}) := by
    ext e
    constructor
    · intro he
      have heE : e ∈ M.E := he.1
      have hne : e ≠ b ∧ ¬ ((e ∈ M.E ∧ e ∉ B₁) ∧ e ≠ a) := by
        simpa [Set.mem_insert_iff, Set.mem_sdiff] using he.2
      by_cases hea : e = a
      · exact Or.inl hea
      · right
        refine ⟨?_, hne.1⟩
        by_contra heB₁
        exact hne.2 ⟨⟨heE, heB₁⟩, hea⟩
    · intro he
      rcases he with rfl | ⟨heB₁, hneb⟩
      · refine ⟨haE, ?_⟩
        rintro (rfl | ⟨_, hne⟩)
        · exact hb₂ ha.1
        · exact hne rfl
      · refine ⟨hB₁.subset_ground heB₁, ?_⟩
        rintro (rfl | ⟨⟨_, hneB₁⟩, _⟩)
        · exact hneb rfl
        · exact hneB₁ heB₁
  rw [← hset]
  have hcb := hB'.compl_isBase_dual
  simpa using hcb

/-- The base-indicator set of any finite matroid is a jump system (`main.tex:159, 219-220`). -/
theorem isJumpSystem_baseIndicatorSet {S : Type*} [Fintype S] (M : Matroid S) :
    IsJumpSystem (baseIndicatorSet M) := by
  classical
  rw [isJumpSystem_iff]
  refine ⟨?_, ?_⟩
  · obtain ⟨B, hB⟩ := M.exists_isBase
    exact ⟨fun e ↦ if e ∈ B then 1 else 0, B, hB, fun e ↦ by
      by_cases he : e ∈ B <;> simp [he]⟩
  · rintro x ⟨B₁, hB₁, hx⟩ y ⟨B₂, hB₂, hy⟩ s hs
    have hstep := (isStep_iff_charVec (x := x) (y := y) (s := s)).mp hs
    right
    rcases hstep with ⟨a, ⟨rfl, hxy⟩ | ⟨rfl, hxy⟩⟩
    · have ha₁ : a ∉ B₁ := by
        intro h1; have := (hx a).1 h1; have := base_indicator_eq_ite hy a
        split_ifs at this <;> omega
      have ha₂ : a ∈ B₂ := by
        by_contra h2; have := (hy a).2 h2; have := base_indicator_eq_ite hx a
        split_ifs at this; omega
      obtain ⟨b, hb, hB'⟩ := reverse_base_exchange hB₁ hB₂ ⟨ha₂, ha₁⟩
      have hba : b ≠ a := fun h ↦ ha₁ (h ▸ hb.1)
      refine ⟨-charVec b, ?_, ⟨insert a (B₁ \ {b}), hB', ?_⟩⟩
      · rw [isStep_iff_charVec]
        refine ⟨b, Or.inr ⟨rfl, ?_⟩⟩
        simp only [Pi.add_apply, charVec_apply, hba, ↓reduceIte, add_zero]
        rw [(hx b).1 hb.1, (hy b).2 hb.2]; omega
      · intro e
        simp only [Pi.add_apply, Pi.neg_apply, charVec_apply, Set.mem_insert_iff,
          Set.mem_sdiff, Set.mem_singleton_iff]
        by_cases hea : e = a
        · subst e
          simp [hba.symm, (hx a).2 ha₁]
        · by_cases heb : e = b
          · subst e
            simp [hba, (hx b).1 hb.1]
          · by_cases he1 : e ∈ B₁
            · simp [hea, heb, he1, (hx e).1 he1]
            · simp [hea, heb, he1, (hx e).2 he1]
    · have ha₁ : a ∈ B₁ := by
        by_contra h1; have := (hx a).2 h1; have := base_indicator_eq_ite hy a
        split_ifs at this <;> omega
      have ha₂ : a ∉ B₂ := by
        intro h2; have := (hy a).1 h2; have := base_indicator_eq_ite hx a
        split_ifs at this; omega
      obtain ⟨b, hb, hB'⟩ := hB₁.exchange hB₂ ⟨ha₁, ha₂⟩
      have hba : b ≠ a := fun h ↦ hb.2 (h ▸ ha₁)
      refine ⟨charVec b, ?_, ⟨insert b (B₁ \ {a}), hB', ?_⟩⟩
      · rw [isStep_iff_charVec]
        refine ⟨b, Or.inl ⟨rfl, ?_⟩⟩
        simp only [Pi.add_apply, Pi.neg_apply, charVec_apply, hba, ↓reduceIte, neg_zero, add_zero]
        rw [(hx b).2 hb.2, (hy b).1 hb.1]; omega
      · intro e
        simp only [Pi.add_apply, Pi.neg_apply, charVec_apply, Set.mem_insert_iff,
          Set.mem_sdiff, Set.mem_singleton_iff]
        by_cases heb : e = b
        · subst e
          simp [hba, (hx b).2 hb.2]
        · by_cases hea : e = a
          · subst e
            simp [hba.symm, (hx a).1 ha₁]
          · by_cases he1 : e ∈ B₁
            · simp [hea, heb, he1, (hx e).1 he1]
            · simp [hea, heb, he1, (hx e).2 he1]

private theorem twoStep_base_pair {S : Type*} [Fintype S] [DecidableEq S]
    {B₁ B₂ : Set S} {p : S → ℤ}
    (hp2 : l1Norm p = 2) (hpsum : ∑ e : S, p e = 0)
    (hcoord : ∀ e : S, (e ∈ B₂ \ B₁ → 0 ≤ p e ∧ p e ≤ 1) ∧
      (e ∈ B₁ \ B₂ → -1 ≤ p e ∧ p e ≤ 0) ∧
      (e ∉ B₂ \ B₁ → e ∉ B₁ \ B₂ → p e = 0)) :
    ∃ a : ↑(B₁ \ B₂), ∃ b : ↑(B₂ \ B₁), p = charVec b.1 - charVec a.1 := by
  have hpos_ex : ∃ b : S, p b = 1 := by
    by_contra hno
    push Not at hno
    have hle0 : ∀ e : S, p e ≤ 0 := by
      intro e
      by_cases h2 : e ∈ B₂ \ B₁
      · have ⟨_, hhi⟩ := (hcoord e).1 h2
        have hne1 := hno e; omega
      · by_cases h1 : e ∈ B₁ \ B₂
        · exact ((hcoord e).2.1 h1).2
        · rw [(hcoord e).2.2 h2 h1]
    have h0 : ∀ e : S, p e = 0 := by
      intro e
      have hle := Finset.single_le_sum (f := fun s : S ↦ -p s)
        (fun s _ ↦ by have := hle0 s; omega) (Finset.mem_univ e)
      have hsum_neg : ∑ s : S, -p s = 0 := by rw [Finset.sum_neg_distrib, hpsum, neg_zero]
      have := hle0 e; omega
    have hnorm0 : l1Norm p = 0 := by rw [l1Norm_eq_sum]; simp [h0]
    omega
  have hneg_ex : ∃ a : S, p a = -1 := by
    by_contra hno
    push Not at hno
    have hge0 : ∀ e : S, 0 ≤ p e := by
      intro e
      by_cases h2 : e ∈ B₂ \ B₁
      · exact ((hcoord e).1 h2).1
      · by_cases h1 : e ∈ B₁ \ B₂
        · have ⟨hlo, _⟩ := (hcoord e).2.1 h1
          have hne := hno e; omega
        · rw [(hcoord e).2.2 h2 h1]
    have h0 : ∀ e : S, p e = 0 := by
      intro e
      have hle := Finset.single_le_sum (f := p) (fun s _ ↦ hge0 s) (Finset.mem_univ e)
      have := hge0 e; omega
    have hnorm0 : l1Norm p = 0 := by rw [l1Norm_eq_sum]; simp [h0]
    omega
  obtain ⟨b, hpb⟩ := hpos_ex
  obtain ⟨a, hpa⟩ := hneg_ex
  have hb : b ∈ B₂ \ B₁ := by
    by_contra hnb
    by_cases h1 : b ∈ B₁ \ B₂
    · have := (hcoord b).2.1 h1; omega
    · have := (hcoord b).2.2 hnb h1; omega
  have ha : a ∈ B₁ \ B₂ := by
    by_contra hna
    by_cases h2 : a ∈ B₂ \ B₁
    · have := (hcoord a).1 h2; omega
    · have := (hcoord a).2.2 h2 hna; omega
  have hba : b ≠ a := fun h ↦ by rw [h] at hpb; omega
  refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ?_⟩
  have ha_mem : a ∈ (Finset.univ : Finset S).erase b :=
    Finset.mem_erase.mpr ⟨hba.symm, Finset.mem_univ a⟩
  have hsplit : l1Norm p = (p b).natAbs + (p a).natAbs +
      ∑ e ∈ ((Finset.univ : Finset S).erase b).erase a, (p e).natAbs := by
    rw [l1Norm_eq_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b),
      ← Finset.add_sum_erase (Finset.univ.erase b) _ ha_mem, add_assoc]
  rw [hp2, hpb, hpa] at hsplit
  have hrest0 : ∑ e ∈ ((Finset.univ : Finset S).erase b).erase a, (p e).natAbs = 0 := by
    have h1 : (1 : ℤ).natAbs = 1 := rfl
    have h2 : (-1 : ℤ).natAbs = 1 := rfl
    omega
  ext e
  simp only [Pi.sub_apply, charVec_apply]
  by_cases heb : e = b
  · subst heb; simp [hba, hpb]
  · by_cases hea : e = a
    · subst hea; simp [hba.symm, hpa]
    · have he_mem : e ∈ ((Finset.univ : Finset S).erase b).erase a :=
        Finset.mem_erase.mpr ⟨hea, Finset.mem_erase.mpr ⟨heb, Finset.mem_univ e⟩⟩
      have h0 : (p e).natAbs = 0 :=
        (Finset.sum_eq_zero_iff.mp hrest0) e he_mem
      have hpe0 : p e = 0 := Int.natAbs_eq_zero.mp h0
      simp [heb, hea, hpe0]

/-- **Example 1.1 (`ex:01`, `main.tex:211-219`)**: For any finite matroid `M`, the characteristic
vectors of bases of `M` satisfy `(SBO-JUMP)` if and only if `M` is strongly base orderable. -/
theorem isSBOJumpSystem_baseIndicatorSet_iff {S : Type*} [Fintype S] (M : Matroid S) :
    IsSBOJumpSystem (baseIndicatorSet M) ↔ IsStronglyBaseOrderable M := by
  classical
  rw [isSBOJumpSystem_iff]
  constructor
  · rintro ⟨_, hSBO⟩ B₁ B₂ hB₁ hB₂
    let x : S → ℤ := fun e ↦ if e ∈ B₁ then 1 else 0
    let y : S → ℤ := fun e ↦ if e ∈ B₂ then 1 else 0
    have hx : ∀ e, (e ∈ B₁ → x e = 1) ∧ (e ∉ B₁ → x e = 0) := fun e ↦ by
      by_cases he : e ∈ B₁ <;> simp [x, he]
    have hy : ∀ e, (e ∈ B₂ → y e = 1) ∧ (e ∉ B₂ → y e = 0) := fun e ↦ by
      by_cases he : e ∈ B₂ <;> simp [y, he]
    obtain ⟨ℓ, p, hdec, hmem⟩ := hSBO x ⟨B₁, hB₁, hx⟩ y ⟨B₂, hB₂, hy⟩
    have hpair : ∀ i : Fin ℓ, ∃ a : ↑(B₁ \ B₂), ∃ b : ↑(B₂ \ B₁),
        p i = charVec b.1 - charVec a.1 := by
      intro i
      obtain ⟨Bᵢ, hBᵢ, hxpi⟩ := hmem {i}
      have hxpi' : ∀ e, (e ∈ Bᵢ → (x + p i) e = 1) ∧ (e ∉ Bᵢ → (x + p i) e = 0) := by
        simpa using hxpi
      have hsum_pi : ∑ e : S, p i e = 0 := by
        have h1 := sum_base_indicator hxpi'
        have h2 := sum_base_indicator hx
        have hcard : Bᵢ.ncard = B₁.ncard := hBᵢ.ncard_eq_ncard_of_isBase hB₁
        have hadd : ∑ e : S, (x + p i) e = (∑ e : S, x e) + ∑ e : S, p i e := by
          simp [Finset.sum_add_distrib]
        omega
      refine twoStep_base_pair (hdec.norm_eq i) hsum_pi fun e ↦ ⟨?_, ?_, ?_⟩
      · intro he
        have hxy : x e ≤ y e := by simp [x, y, he.1, he.2]
        have hlo := hdec.coord_nonneg hxy i
        have hhi : p i e ≤ 1 := by
          have hbw := hdec.partial_between ({i} : Finset (Fin ℓ)) e
          simp only [Finset.sum_singleton, Pi.add_apply, x, y, he.1, he.2, ↓reduceIte] at hbw
          omega
        exact ⟨hlo, hhi⟩
      · intro he
        have hyx : y e ≤ x e := by simp [x, y, he.1, he.2]
        have hhi := hdec.coord_nonpos hyx i
        have hlo : -1 ≤ p i e := by
          have hbw := hdec.partial_between ({i} : Finset (Fin ℓ)) e
          simp only [Finset.sum_singleton, Pi.add_apply, x, y, he.1, he.2, ↓reduceIte] at hbw
          omega
        exact ⟨hlo, hhi⟩
      · intro hn2 hn1
        have hxy : x e = y e := by
          by_cases h1 : e ∈ B₁ <;> by_cases h2 : e ∈ B₂
          · simp [x, y, h1, h2]
          · exact absurd ⟨h1, h2⟩ hn1
          · exact absurd ⟨h2, h1⟩ hn2
          · simp [x, y, h1, h2]
        exact hdec.coord_eq_zero hxy i
    choose a b hpab using hpair
    have hsum_a : ∀ u : ↑(B₁ \ B₂), (Finset.univ.filter fun i : Fin ℓ ↦ a i = u).card = 1 := by
      intro u
      have htot := congrFun hdec.sum_eq u.1
      have hdiff : (y - x) u.1 = -1 := by simp [x, y, u.2.1, u.2.2]
      rw [hdiff, Finset.sum_apply] at htot
      have hterm : ∀ i : Fin ℓ, p i u.1 = -(if a i = u then (1 : ℤ) else 0) := by
        intro i
        rw [hpab i, Pi.sub_apply, charVec_apply, charVec_apply]
        have hne : u.1 ≠ (b i).1 := fun h ↦ u.2.2 (h ▸ (b i).2.1)
        simp only [hne, ↓reduceIte, zero_sub]
        by_cases hau : a i = u
        · simp [hau]
        · have hne' : u.1 ≠ (a i).1 := fun h ↦ hau (Subtype.ext h.symm)
          simp [hau, hne']
      simp_rw [hterm, Finset.sum_neg_distrib, Finset.sum_boole] at htot
      omega
    have hsum_b : ∀ v : ↑(B₂ \ B₁), (Finset.univ.filter fun i : Fin ℓ ↦ b i = v).card = 1 := by
      intro v
      have htot := congrFun hdec.sum_eq v.1
      have hdiff : (y - x) v.1 = 1 := by simp [x, y, v.2.1, v.2.2]
      rw [hdiff, Finset.sum_apply] at htot
      have hterm : ∀ i : Fin ℓ, p i v.1 = if b i = v then (1 : ℤ) else 0 := by
        intro i
        rw [hpab i, Pi.sub_apply, charVec_apply, charVec_apply]
        have hne : v.1 ≠ (a i).1 := fun h ↦ v.2.2 (h ▸ (a i).2.1)
        simp only [hne, ↓reduceIte, sub_zero]
        by_cases hbv : b i = v
        · simp [hbv]
        · have hne' : v.1 ≠ (b i).1 := fun h ↦ hbv (Subtype.ext h.symm)
          simp [hbv, hne']
      simp_rw [hterm, Finset.sum_boole] at htot
      omega
    have ha_bij : Function.Bijective a := by
      constructor
      · intro i j hij
        have hcard := hsum_a (a i)
        have hi : i ∈ Finset.univ.filter fun k ↦ a k = a i := by simp
        have hj : j ∈ Finset.univ.filter fun k ↦ a k = a i := by simp [hij]
        exact Finset.card_le_one.mp (le_of_eq hcard) i hi j hj
      · intro u
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hsum_a u]; omega)
        exact ⟨i, (Finset.mem_filter.mp hi).2⟩
    have hb_bij : Function.Bijective b := by
      constructor
      · intro i j hij
        have hcard := hsum_b (b i)
        have hi : i ∈ Finset.univ.filter fun k ↦ b k = b i := by simp
        have hj : j ∈ Finset.univ.filter fun k ↦ b k = b i := by simp [hij]
        exact Finset.card_le_one.mp (le_of_eq hcard) i hi j hj
      · intro v
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hsum_b v]; omega)
        exact ⟨i, (Finset.mem_filter.mp hi).2⟩
    let ea : Fin ℓ ≃ ↑(B₁ \ B₂) := Equiv.ofBijective a ha_bij
    let eb : Fin ℓ ≃ ↑(B₂ \ B₁) := Equiv.ofBijective b hb_bij
    refine ⟨ea.symm.trans eb, fun X ↦ ?_⟩
    let I : Finset (Fin ℓ) := Finset.univ.filter fun i ↦ a i ∈ X
    obtain ⟨B', hB', hB'ind⟩ := hmem I
    have hBeq : B' = (B₁ \ (Subtype.val '' X)) ∪ (Subtype.val '' ((ea.symm.trans eb) '' X)) := by
      ext e
      have hind_e : (x + ∑ i ∈ I, p i) e =
          x e + ∑ i ∈ I, (charVec (b i).1 e - charVec (a i).1 e) := by
        simp only [Pi.add_apply, Finset.sum_apply, hpab, Pi.sub_apply]
      have hval_b : ∑ i ∈ I, charVec (b i).1 e =
          if e ∈ Subtype.val '' ((ea.symm.trans eb) '' X) then 1 else 0 := by
        by_cases he : e ∈ Subtype.val '' ((ea.symm.trans eb) '' X)
        · rcases he with ⟨v, ⟨u, huX, rfl⟩, rfl⟩
          let i₀ := ea.symm u
          have hi₀I : i₀ ∈ I := by
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
            change ea i₀ ∈ X; simpa [i₀] using huX
          rw [ite_eq_left ⟨(ea.symm.trans eb) u, ⟨u, huX, rfl⟩, rfl⟩]
          rw [← Finset.add_sum_erase _ _ hi₀I]
          have h0 : ∑ i ∈ I.erase i₀, charVec (b i).1 ((ea.symm.trans eb) u).1 = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
            have hneb : (eb (ea.symm u)).1 ≠ (b i).1 := by
              intro heq
              apply hne
              have : eb i = eb i₀ := Subtype.ext heq.symm
              exact eb.injective this
            simp [hneb]
          have hself : charVec (b i₀).1 ((ea.symm.trans eb) u).1 = 1 := by
            change charVec (eb i₀).1 (eb i₀).1 = 1; simp
          omega
        · rw [ite_eq_right he]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hiX : a i ∈ X := (Finset.mem_filter.mp hi).2
          have hne : e ≠ (b i).1 := by
            rintro rfl
            apply he
            refine ⟨b i, ⟨a i, hiX, ?_⟩, rfl⟩
            change eb (ea.symm (ea i)) = eb i
            simp
          simp [hne]
      have hval_a : ∑ i ∈ I, charVec (a i).1 e = if e ∈ Subtype.val '' X then 1 else 0 := by
        by_cases he : e ∈ Subtype.val '' X
        · rcases he with ⟨u, huX, rfl⟩
          let i₀ := ea.symm u
          have hi₀I : i₀ ∈ I := by
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
            change ea i₀ ∈ X; simpa [i₀] using huX
          rw [ite_eq_left ⟨u, huX, rfl⟩, ← Finset.add_sum_erase _ _ hi₀I]
          have h0 : ∑ i ∈ I.erase i₀, charVec (a i).1 u.1 = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
            have hnea : u.1 ≠ (a i).1 := by
              intro heq
              apply hne
              have : ea i = ea i₀ := Subtype.ext (by
                change (a i).1 = (ea (ea.symm u)).1; simpa using heq.symm)
              exact ea.injective this
            simp [hnea]
          have hself : charVec (a i₀).1 u.1 = 1 := by
            have : (a i₀).1 = u.1 := congrArg Subtype.val (ea.apply_symm_apply u)
            simp [this]
          omega
        · rw [ite_eq_right he]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hiX : a i ∈ X := (Finset.mem_filter.mp hi).2
          have hne : e ≠ (a i).1 := by rintro rfl; exact he ⟨a i, hiX, rfl⟩
          simp [hne]
      rw [Finset.sum_sub_distrib, hval_b, hval_a] at hind_e
      constructor
      · intro heB'
        have h1 := (hB'ind e).1 heB'
        rw [hind_e] at h1
        by_cases h_in_b : e ∈ Subtype.val '' ((ea.symm.trans eb) '' X)
        · exact Or.inr h_in_b
        · left
          by_cases h_in_a : e ∈ Subtype.val '' X
          · exfalso; simp only [h_in_b, h_in_a, ↓reduceIte, x] at h1; split_ifs at h1 <;> omega
          · refine ⟨?_, h_in_a⟩
            by_contra hnB₁
            simp only [h_in_b, h_in_a, ↓reduceIte, x, hnB₁] at h1; omega
      · rintro (⟨heB₁, hnX⟩ | he_in_b)
        · by_contra hnB'
          have h0 := (hB'ind e).2 hnB'
          rw [hind_e] at h0
          have hnb : e ∉ Subtype.val '' ((ea.symm.trans eb) '' X) := by
            rintro ⟨v, -, rfl⟩; exact v.2.2 heB₁
          simp only [hnb, hnX, ↓reduceIte, x, heB₁] at h0; omega
        · by_contra hnB'
          have h0 := (hB'ind e).2 hnB'
          rw [hind_e] at h0
          have hnB₁ : e ∉ B₁ := by rcases he_in_b with ⟨v, -, rfl⟩; exact v.2.2
          have hna : e ∉ Subtype.val '' X := by rintro ⟨u, -, rfl⟩; exact hnB₁ u.2.1
          simp only [he_in_b, hna, ↓reduceIte, x, hnB₁] at h0; omega
    rwa [← hBeq]
  · intro hSBO
    refine ⟨(isJumpSystem_iff.mp (isJumpSystem_baseIndicatorSet M)).1, ?_⟩
    rintro x ⟨B₁, hB₁, hx⟩ y ⟨B₂, hB₂, hy⟩
    obtain ⟨f, hf⟩ := hSBO B₁ B₂ hB₁ hB₂
    let ℓ := Fintype.card ↑(B₁ \ B₂)
    let e : Fin ℓ ≃ ↑(B₁ \ B₂) := (Fintype.equivFin ↑(B₁ \ B₂)).symm
    let p : Fin ℓ → (S → ℤ) := fun i ↦ charVec (f (e i)).1 - charVec (e i).1
    refine ⟨ℓ, p, ?_, ?_⟩
    · rw [isTwoStepDecomp_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro i
        have hne : (f (e i)).1 ≠ (e i).1 := fun h ↦ (f (e i)).2.2 (h ▸ (e i).2.1)
        exact l1Norm_charVec_sub_charVec hne
      · have hnorm : l1Norm (y - x) =
            (Finset.univ.filter fun s : S ↦ s ∈ B₁ \ B₂).card +
            (Finset.univ.filter fun s : S ↦ s ∈ B₂ \ B₁).card := by
          rw [l1Norm_eq_sum]
          have hpt : ∀ s : S, ((y - x) s).natAbs =
              (if s ∈ B₁ \ B₂ then 1 else 0) + (if s ∈ B₂ \ B₁ then 1 else 0) := by
            intro s
            rw [Pi.sub_apply, base_indicator_eq_ite hx s, base_indicator_eq_ite hy s]
            by_cases h1 : s ∈ B₁ <;> by_cases h2 : s ∈ B₂ <;> simp [h1, h2]
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
        have hc1 : (Finset.univ.filter fun s : S ↦ s ∈ B₁ \ B₂).card = ℓ := by
          rw [← Fintype.card_subtype]
        have hc2 : (Finset.univ.filter fun s : S ↦ s ∈ B₂ \ B₁).card = ℓ := by
          rw [← Fintype.card_subtype, ← Fintype.card_congr f]
        omega
      · ext s
        rw [Pi.sub_apply, Finset.sum_apply, base_indicator_eq_ite hx s, base_indicator_eq_ite hy s]
        by_cases h21 : s ∈ B₂ \ B₁
        · have h1 : s ∉ B₁ := h21.2
          have h2 : s ∈ B₂ := h21.1
          simp only [h1, h2, ↓reduceIte, sub_zero]
          let i₀ := e.symm (f.symm ⟨s, h21⟩)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have h0 : ∑ i ∈ Finset.univ.erase i₀, p i s = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
            have hns1 : s ≠ (e i).1 := fun h ↦ h1 (h ▸ (e i).2.1)
            have hns2 : s ≠ (f (e i)).1 := by
              intro h
              apply hne
              have : f (e i) = ⟨s, h21⟩ := Subtype.ext h.symm
              simpa [i₀] using congrArg (e.symm ∘ f.symm) this
            simp [p, hns1, hns2]
          have hself : p i₀ s = 1 := by
            have hns1 : s ≠ (e i₀).1 := fun h ↦ h1 (h ▸ (e i₀).2.1)
            have hs2 : (f (e i₀)).1 = s := by simp [i₀]
            simp [p, hns1, hs2]
          omega
        · by_cases h12 : s ∈ B₁ \ B₂
          · have h1 : s ∈ B₁ := h12.1
            have h2 : s ∉ B₂ := h12.2
            simp only [h1, h2, ↓reduceIte, zero_sub]
            let i₀ := e.symm ⟨s, h12⟩
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
            have h0 : ∑ i ∈ Finset.univ.erase i₀, p i s = 0 := by
              refine Finset.sum_eq_zero fun i hi ↦ ?_
              have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
              have hns2 : s ≠ (f (e i)).1 := fun h ↦ h2 (h ▸ (f (e i)).2.1)
              have hns1 : s ≠ (e i).1 := by
                intro h
                apply hne
                have : e i = ⟨s, h12⟩ := Subtype.ext h.symm
                simpa [i₀] using congrArg e.symm this
              simp [p, hns1, hns2]
            have hself : p i₀ s = -1 := by
              have hns2 : s ≠ (f (e i₀)).1 := fun h ↦ h2 (h ▸ (f (e i₀)).2.1)
              have hs1 : (e i₀).1 = s := by simp [i₀]
              simp [p, hns2, hs1]
            omega
          · have heq : (if s ∈ B₂ then (1 : ℤ) else 0) - (if s ∈ B₁ then 1 else 0) = 0 := by
              by_cases h1 : s ∈ B₁ <;> by_cases h2 : s ∈ B₂
              · simp [h1, h2]
              · exact absurd ⟨h1, h2⟩ h12
              · exact absurd ⟨h2, h1⟩ h21
              · simp [h1, h2]
            rw [heq]
            symm
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hns1 : s ≠ (e i).1 := fun h ↦ h12 (h ▸ (e i).2)
            have hns2 : s ≠ (f (e i)).1 := fun h ↦ h21 (h ▸ (f (e i)).2)
            simp [p, hns1, hns2]
    · intro I
      let X : Set ↑(B₁ \ B₂) := {u | e.symm u ∈ I}
      refine ⟨(B₁ \ (Subtype.val '' X)) ∪ (Subtype.val '' (f '' X)), hf X, fun s ↦ ?_⟩
      have hsum_s : (x + ∑ i ∈ I, p i) s =
          x s + (∑ i ∈ I, charVec (f (e i)).1 s) - (∑ i ∈ I, charVec (e i).1 s) := by
        simp only [Pi.add_apply, Finset.sum_apply, p, Pi.sub_apply, Finset.sum_sub_distrib]; ring
      have hsb : ∑ i ∈ I, charVec (f (e i)).1 s =
          if s ∈ Subtype.val '' (f '' X) then 1 else 0 := by
        by_cases hs : s ∈ Subtype.val '' (f '' X)
        · rcases hs with ⟨v, ⟨u, huX, rfl⟩, rfl⟩
          let i₀ := e.symm u
          have hi₀I : i₀ ∈ I := huX
          rw [ite_eq_left ⟨f u, ⟨u, huX, rfl⟩, rfl⟩, ← Finset.add_sum_erase _ _ hi₀I]
          have h0 : ∑ i ∈ I.erase i₀, charVec (f (e i)).1 (f u).1 = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
              have hne' : (f u).1 ≠ (f (e i)).1 := fun h ↦ hne <| by
                have : e i = u := f.injective (Subtype.ext h.symm)
                simpa [i₀] using congrArg e.symm this
              simp [hne']
          have hself : charVec (f (e i₀)).1 (f u).1 = 1 := by simp [i₀]
          omega
        · rw [ite_eq_right hs]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hne : s ≠ (f (e i)).1 := by
            rintro rfl
            exact hs ⟨f (e i), ⟨e i, by simpa [X] using hi, rfl⟩, rfl⟩
          simp [hne]
      have hsa : ∑ i ∈ I, charVec (e i).1 s = if s ∈ Subtype.val '' X then 1 else 0 := by
        by_cases hs : s ∈ Subtype.val '' X
        · rcases hs with ⟨u, huX, rfl⟩
          let i₀ := e.symm u
          have hi₀I : i₀ ∈ I := huX
          rw [ite_eq_left ⟨u, huX, rfl⟩, ← Finset.add_sum_erase _ _ hi₀I]
          have h0 : ∑ i ∈ I.erase i₀, charVec (e i).1 u.1 = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
              have hne' : u.1 ≠ (e i).1 := fun h ↦ hne <| by
                have : e i = u := Subtype.ext h.symm
                simpa [i₀] using congrArg e.symm this
              simp [hne']
          have hself : charVec (e i₀).1 u.1 = 1 := by simp [i₀]
          omega
        · rw [ite_eq_right hs]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hne : s ≠ (e i).1 := by
            rintro rfl; exact hs ⟨e i, by simpa [X] using hi, rfl⟩
          simp [hne]
      rw [hsum_s, hsb, hsa, base_indicator_eq_ite hx s]
      constructor
      · rintro (⟨hs1, hnsX⟩ | hsfX)
        · have hnb : s ∉ Subtype.val '' (f '' X) := by
            rintro ⟨v, -, rfl⟩; exact v.2.2 hs1
          simp [hs1, hnsX, hnb]
        · have hns1 : s ∉ B₁ := by rcases hsfX with ⟨v, -, rfl⟩; exact v.2.2
          have hna : s ∉ Subtype.val '' X := by rintro ⟨u, -, rfl⟩; exact hns1 u.2.1
          simp [hns1, hna, hsfX]
      · intro hnot
        simp only [Set.mem_union, Set.mem_sdiff, not_or, not_and, not_not] at hnot
        obtain ⟨himp, hnb⟩ := hnot
        by_cases hs1 : s ∈ B₁
        · have hsa' : s ∈ Subtype.val '' X := himp hs1
          simp [hs1, hsa', hnb]
        · have hna : s ∉ Subtype.val '' X := by rintro ⟨u, -, rfl⟩; exact hs1 u.2.1
          simp [hs1, hna, hnb]

/-! #### Strict inclusion witness: the graphic matroid `M(K₄)` (`main.tex:219-220`) -/

private def k4Triangles : Finset (Finset (Fin 6)) :=
  {{0, 1, 3}, {0, 2, 4}, {1, 2, 5}, {3, 4, 5}}

private def isK4Base (B : Set (Fin 6)) : Prop :=
  ∃ t : Finset (Fin 6), (t : Set (Fin 6)) = B ∧ t.card = 3 ∧ t ∉ k4Triangles

private theorem k4Triangles_inter_le_one :
    ∀ T₁ ∈ k4Triangles, ∀ T₂ ∈ k4Triangles, T₁ ≠ T₂ → (T₁ ∩ T₂).card ≤ 1 := by
  decide

private theorem isK4Base_exchange : Matroid.ExchangeProperty isK4Base := by
  rintro B₁ B₂ ⟨t₁, rfl, hc₁, hnt₁⟩ ⟨t₂, rfl, hc₂, hnt₂⟩ e ⟨he₁, he₂⟩
  have he₁' : e ∈ t₁ := he₁
  have he₂' : e ∉ t₂ := he₂
  let s : Finset (Fin 6) := t₁.erase e
  have hs_card : s.card = 2 := by
    rw [Finset.card_erase_of_mem he₁', hc₁]
  have hdiff_ne : (t₂ \ t₁).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h0
    have heq : t₂ = t₁ := Finset.eq_of_subset_of_card_le h0 (by omega)
    exact he₂' (heq ▸ he₁')
  have hgood : ∃ y ∈ t₂ \ t₁, insert y s ∉ k4Triangles := by
    by_contra hall
    push Not at hall
    by_cases hc_diff : (t₂ \ t₁).card = 1
    · obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc_diff
      have hy_mem : y ∈ t₂ \ t₁ := by rw [hy]; simp
      have htri : insert y s ∈ k4Triangles := hall y hy_mem
      have hsub : t₂ ⊆ insert y s := by
        intro z hz
        by_cases hzt₁ : z ∈ t₁
        · have hze : z ≠ e := fun h ↦ he₂' (h ▸ hz)
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hze, hzt₁⟩)
        · have hz_diff : z ∈ t₂ \ t₁ := Finset.mem_sdiff.mpr ⟨hz, hzt₁⟩
          rw [hy, Finset.mem_singleton] at hz_diff
          subst hz_diff; exact Finset.mem_insert_self z s
      have hy_ns : y ∉ s := fun h ↦ (Finset.mem_sdiff.mp hy_mem).2 (Finset.mem_of_mem_erase h)
      have heq : t₂ = insert y s :=
        Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_insert_of_notMem hy_ns, hs_card, hc₂])
      exact hnt₂ (heq ▸ htri)
    · have hge2 : 2 ≤ (t₂ \ t₁).card := by
        have := Finset.card_pos.mpr hdiff_ne; omega
      obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (t₂ \ t₁).card)
      have hT₁ := hall y₁ hy₁
      have hT₂ := hall y₂ hy₂
      have hneT : insert y₁ s ≠ insert y₂ s := by
        intro heq
        have hy₁_in : y₁ ∈ insert y₂ s := heq ▸ Finset.mem_insert_self y₁ s
        rcases Finset.mem_insert.mp hy₁_in with rfl | hy₁s
        · exact hne rfl
        · exact (Finset.mem_sdiff.mp hy₁).2 (Finset.mem_of_mem_erase hy₁s)
      have hinter_le := k4Triangles_inter_le_one _ hT₁ _ hT₂ hneT
      have hs_sub : s ⊆ insert y₁ s ∩ insert y₂ s :=
        Finset.subset_inter (Finset.subset_insert y₁ s) (Finset.subset_insert y₂ s)
      have h2le : 2 ≤ (insert y₁ s ∩ insert y₂ s).card := by
        have := Finset.card_le_card hs_sub; omega
      omega
  obtain ⟨y, hy, hnt⟩ := hgood
  have hy2 : y ∈ t₂ := (Finset.mem_sdiff.mp hy).1
  have hy1 : y ∉ t₁ := (Finset.mem_sdiff.mp hy).2
  have hy_ns : y ∉ s := fun h ↦ hy1 (Finset.mem_of_mem_erase h)
  refine ⟨y, ⟨hy2, hy1⟩, insert y s, ?_, ?_, hnt⟩
  · ext z
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, s, Finset.mem_erase,
      Set.mem_sdiff, Set.mem_singleton_iff]
    tauto
  · rw [Finset.card_insert_of_notMem hy_ns, hs_card]

/-- The graphic matroid `M(K₄)` on 6 edges `Fin 6` (with edge-triangles `{0,1,3}`, `{0,2,4}`,
`{1,2,5}`, `{3,4,5}`), used in `main.tex:219-220` to separate `(SBO-JUMP)` from constant-parity
jump systems. -/
def matroidK4 : Matroid (Fin 6) :=
  Matroid.ofExistsFiniteIsBase Set.univ isK4Base
    ⟨({0, 2, 5} : Finset (Fin 6)), ⟨{0, 2, 5}, rfl, by decide, by decide⟩, Set.toFinite _⟩
    isK4Base_exchange (fun _ _ ↦ Set.subset_univ _)

/-- `M(K₄)` is not strongly base orderable (`main.tex:219-220`). -/
theorem not_isStronglyBaseOrderable_matroidK4 : ¬ IsStronglyBaseOrderable matroidK4 := by
  intro hSBO
  let B₁ : Set (Fin 6) := ({0, 2, 5} : Finset (Fin 6))
  let B₂ : Set (Fin 6) := ({1, 3, 4} : Finset (Fin 6))
  have hB₁ : matroidK4.IsBase B₁ := ⟨{0, 2, 5}, rfl, by decide, by decide⟩
  have hB₂ : matroidK4.IsBase B₂ := ⟨{1, 3, 4}, rfl, by decide, by decide⟩
  obtain ⟨f, hf⟩ := hSBO B₁ B₂ hB₁ hB₂
  have h0_mem : (0 : Fin 6) ∈ B₁ \ B₂ := ⟨by simp [B₁], by simp [B₂]⟩
  have h5_mem : (5 : Fin 6) ∈ B₁ \ B₂ := ⟨by simp [B₁], by simp [B₂]⟩
  let u0 : ↑(B₁ \ B₂) := ⟨0, h0_mem⟩
  let u5 : ↑(B₁ \ B₂) := ⟨5, h5_mem⟩
  have hnot_tri : ∀ t : Finset (Fin 6), matroidK4.IsBase (t : Set (Fin 6)) → t ∉ k4Triangles := by
    rintro t ⟨t', ht', _, hnt⟩
    have : t' = t := Finset.coe_injective ht'
    rwa [← this]
  have hf_img_single : ∀ (a : ↑(B₁ \ B₂)) (z : Fin 6),
      z ∈ Subtype.val '' (f '' ({a} : Set ↑(B₁ \ B₂))) ↔ z = (f a).1 := by
    intro a z
    constructor
    · rintro ⟨w, ⟨x, rfl, rfl⟩, rfl⟩; rfl
    · rintro rfl; exact ⟨f a, ⟨a, rfl, rfl⟩, rfl⟩
  have hf0_ne1 : (f u0).1 ≠ 1 := by
    intro h1
    have hbase := hf {u0}
    have hset : (B₁ \ (Subtype.val '' ({u0} : Set ↑(B₁ \ B₂)))) ∪
        (Subtype.val '' (f '' ({u0} : Set ↑(B₁ \ B₂)))) =
        (({1, 2, 5} : Finset (Fin 6)) : Set _) := by
      ext z
      rw [Set.mem_union, Set.mem_sdiff, hf_img_single u0 z, h1]
      simp only [Set.mem_image, Set.mem_singleton_iff, exists_eq_left, B₁, Finset.mem_coe,
        Finset.mem_insert, Finset.mem_singleton, u0]
      fin_cases z <;> decide
    rw [hset] at hbase
    exact hnot_tri {1, 2, 5} hbase (by decide)
  have hf5_ne4 : (f u5).1 ≠ 4 := by
    intro h4
    have hbase := hf {u5}
    have hset : (B₁ \ (Subtype.val '' ({u5} : Set ↑(B₁ \ B₂)))) ∪
        (Subtype.val '' (f '' ({u5} : Set ↑(B₁ \ B₂)))) =
        (({0, 2, 4} : Finset (Fin 6)) : Set _) := by
      ext z
      rw [Set.mem_union, Set.mem_sdiff, hf_img_single u5 z, h4]
      simp only [Set.mem_image, Set.mem_singleton_iff, exists_eq_left, B₁, Finset.mem_coe,
        Finset.mem_insert, Finset.mem_singleton, u5]
      fin_cases z <;> decide
    rw [hset] at hbase
    exact hnot_tri {0, 2, 4} hbase (by decide)
  have hf_img_compl : ∀ (a : ↑(B₁ \ B₂)) (z : Fin 6),
      z ∈ Subtype.val '' (f '' ({x : ↑(B₁ \ B₂) | x ≠ a})) ↔ z ∈ B₂ ∧ z ≠ (f a).1 := by
    intro a z
    constructor
    · rintro ⟨w, ⟨x, hxa, rfl⟩, rfl⟩
      exact ⟨(f x).2.1, fun heq ↦ hxa (f.injective (Subtype.ext heq))⟩
    · rintro ⟨hzB₂, hzne⟩
      have hz_diff : z ∈ B₂ \ B₁ := by
        refine ⟨hzB₂, ?_⟩
        simp only [B₂, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hzB₂
        simp only [B₁, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        rcases hzB₂ with rfl | rfl | rfl <;> decide
      let x := f.symm ⟨z, hz_diff⟩
      refine ⟨⟨z, hz_diff⟩, ⟨x, ?_, f.apply_symm_apply _⟩, rfl⟩
      intro hxa; apply hzne
      have : f x = f a := congrArg f hxa
      have hfx : (f x).1 = z := congrArg Subtype.val (f.apply_symm_apply ⟨z, hz_diff⟩)
      rw [← hfx, this]
  have hf0_ne4 : (f u0).1 ≠ 4 := by
    intro h4
    have hbase := hf {x : ↑(B₁ \ B₂) | x ≠ u0}
    have hset : (B₁ \ (Subtype.val '' ({x : ↑(B₁ \ B₂) | x ≠ u0}))) ∪
        (Subtype.val '' (f '' ({x : ↑(B₁ \ B₂) | x ≠ u0}))) =
        (({0, 1, 3} : Finset (Fin 6)) : Set _) := by
      ext z
      rw [Set.mem_union, hf_img_compl u0 z, h4]
      constructor
      · rintro (⟨hzB₁, hnz⟩ | ⟨hzB₂, hz4⟩)
        · have hz0 : z = 0 := by
            by_contra hne0
            have hz_diff : z ∈ B₁ \ B₂ := by
              refine ⟨hzB₁, ?_⟩
              simp only [B₁, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hzB₁
              simp only [B₂, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
              rcases hzB₁ with rfl | rfl | rfl <;> decide
            exact hnz ⟨⟨z, hz_diff⟩, fun h ↦ hne0 (congrArg Subtype.val h), rfl⟩
          subst hz0; decide
        · simp only [B₂, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hzB₂
          rcases hzB₂ with rfl | rfl | rfl <;> simp_all
      · intro hz
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · left; refine ⟨by simp [B₁], ?_⟩
          rintro ⟨x, hne, hx0⟩; exact hne (Subtype.ext hx0)
        · right; exact ⟨by simp [B₂], by decide⟩
        · right; exact ⟨by simp [B₂], by decide⟩
    rw [hset] at hbase
    exact hnot_tri {0, 1, 3} hbase (by decide)
  have hf5_ne1 : (f u5).1 ≠ 1 := by
    intro h1
    have hbase := hf {x : ↑(B₁ \ B₂) | x ≠ u5}
    have hset : (B₁ \ (Subtype.val '' ({x : ↑(B₁ \ B₂) | x ≠ u5}))) ∪
        (Subtype.val '' (f '' ({x : ↑(B₁ \ B₂) | x ≠ u5}))) =
        (({3, 4, 5} : Finset (Fin 6)) : Set _) := by
      ext z
      rw [Set.mem_union, hf_img_compl u5 z, h1]
      constructor
      · rintro (⟨hzB₁, hnz⟩ | ⟨hzB₂, hz1⟩)
        · have hz5 : z = 5 := by
            by_contra hne5
            have hz_diff : z ∈ B₁ \ B₂ := by
              refine ⟨hzB₁, ?_⟩
              simp only [B₁, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hzB₁
              simp only [B₂, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
              rcases hzB₁ with rfl | rfl | rfl <;> decide
            exact hnz ⟨⟨z, hz_diff⟩, fun h ↦ hne5 (congrArg Subtype.val h), rfl⟩
          subst hz5; decide
        · simp only [B₂, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hzB₂
          rcases hzB₂ with rfl | rfl | rfl <;> simp_all
      · intro hz
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · right; exact ⟨by simp [B₂], by decide⟩
        · right; exact ⟨by simp [B₂], by decide⟩
        · left; refine ⟨by simp [B₁], ?_⟩
          rintro ⟨x, hne, hx5⟩; exact hne (Subtype.ext hx5)
    rw [hset] at hbase
    exact hnot_tri {3, 4, 5} hbase (by decide)
  have hf0_in : (f u0).1 ∈ B₂ := (f u0).2.1
  have hf5_in : (f u5).1 ∈ B₂ := (f u5).2.1
  have hf0_eq3 : (f u0).1 = 3 := by
    simp only [B₂, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hf0_in
    rcases hf0_in with h | h | h
    · exact absurd h hf0_ne1
    · exact h
    · exact absurd h hf0_ne4
  have hf5_eq3 : (f u5).1 = 3 := by
    simp only [B₂, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hf5_in
    rcases hf5_in with h | h | h
    · exact absurd h hf5_ne1
    · exact h
    · exact absurd h hf5_ne4
  have heq : f u0 = f u5 := Subtype.ext (hf0_eq3.trans hf5_eq3.symm)
  have h05 : u0 = u5 := f.injective heq
  have hval : (0 : Fin 6) = 5 := congrArg Subtype.val h05
  exact absurd hval (by decide)

/-- Strict inclusion (`main.tex:219-220`): the base-indicator set of `M(K₄)` is a constant-parity
jump system that does not satisfy `(SBO-JUMP)`. -/
theorem exists_constantParity_jumpSystem_not_isSBOJumpSystem :
    ∃ J : Set (Fin 6 → ℤ), IsJumpSystem J ∧ IsConstantParity J ∧ ¬ IsSBOJumpSystem J :=
  ⟨baseIndicatorSet matroidK4,
    isJumpSystem_baseIndicatorSet matroidK4,
    isConstantParity_baseIndicatorSet matroidK4,
    fun h ↦ not_isStronglyBaseOrderable_matroidK4
      ((isSBOJumpSystem_baseIndicatorSet_iff matroidK4).mp h)⟩

end Example1

/-! ### Example 1.2: Merging Elements of an SBO Matroid Along a Partition (`main.tex:225-231`) -/

section Example2

/-- The set of partition-count vectors `{x ∈ ℤ^ι | ∃ B ∈ ℬ(M), ∀ i, x(i) = |B ∩ π⁻¹(i)|}`
of a matroid `M` along a partition map `π : S → ι` (`main.tex:227-231`). -/
def partitionBaseSet {S ι : Type*} (M : Matroid S) (π : S → ι) : Set (ι → ℤ) :=
  {x | ∃ B : Set S, M.IsBase B ∧ ∀ i : ι, x i = ((B ∩ π ⁻¹' {i}).ncard : ℤ)}

private def netFlow {S ι : Type*} [DecidableEq ι] (π g : S → ι) (A : Finset S) : ι → ℤ :=
  fun i ↦ ∑ e ∈ A, (charVec (g e) i - charVec (π e) i)

private theorem netFlow_empty {S ι : Type*} [DecidableEq ι] (π g : S → ι) :
    netFlow π g ∅ = 0 := by
  ext i; simp [netFlow]

private theorem netFlow_insert {S ι : Type*} [DecidableEq S] [DecidableEq ι]
    (π g : S → ι) {A : Finset S} {e : S} (he : e ∉ A) :
    netFlow π g (insert e A) = netFlow π g A + (charVec (g e) - charVec (π e)) := by
  ext i
  simp only [netFlow, Finset.sum_insert he, Pi.add_apply, Pi.sub_apply]; ring

private theorem netFlow_sdiff_add {S ι : Type*} [DecidableEq S] [DecidableEq ι]
    (π g : S → ι) {A U : Finset S} (hU : U ⊆ A) :
    netFlow π g (A \ U) + netFlow π g U = netFlow π g A := by
  ext i
  simp only [netFlow, Pi.add_apply]
  exact Finset.sum_sdiff hU

private theorem sum_netFlow_eq_zero {S ι : Type*} [Fintype ι] [DecidableEq ι]
    (π g : S → ι) (A : Finset S) :
    ∑ i : ι, netFlow π g A i = 0 := by
  simp only [netFlow]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [Finset.sum_sub_distrib]
  have h1 : ∀ a : ι, ∑ i : ι, charVec a i = 1 := fun a ↦ by
    simp [charVec_apply]
  rw [h1 (g e), h1 (π e), sub_self]

private theorem exists_directed_trail_or_cycle {S ι : Type*} [DecidableEq ι]
    (π g : S → ι) (A : Finset S) {u₀ : ι} (hu₀ : netFlow π g A u₀ < 0) :
    (∃ P : Finset S, ∃ w : ι, P ⊆ A ∧ P.Nonempty ∧
        netFlow π g P = charVec w - charVec u₀ ∧ 0 < netFlow π g A w) ∨
    (∃ C : Finset S, C ⊆ A ∧ C.Nonempty ∧ netFlow π g C = 0) := by
  classical
  have hstep : ∀ k (used : Finset S) (cur : ι),
      used ⊆ A → A.card - used.card ≤ k →
      netFlow π g used = charVec cur - charVec u₀ →
      (∃ P : Finset S, ∃ w : ι, P ⊆ A ∧ P.Nonempty ∧
          netFlow π g P = charVec w - charVec u₀ ∧ 0 < netFlow π g A w) ∨
      (∃ C : Finset S, C ⊆ A ∧ C.Nonempty ∧ netFlow π g C = 0) := by
    intro k
    induction k with
    | zero =>
      intro used cur hsub hle hflow
      have heq : used = A := Finset.eq_of_subset_of_card_le hsub (by omega)
      subst heq
      by_cases hcur : cur = u₀
      · subst cur
        have h0 := congrFun hflow u₀
        simp only [sub_self, Pi.zero_apply] at h0; omega
      · left
        have hpos : 0 < netFlow π g used cur := by
          rw [congrFun hflow cur, Pi.sub_apply, charVec_apply, charVec_apply,
            ite_eq_left rfl, ite_eq_right hcur]; omega
        have hne : used.Nonempty := by
          by_contra h0
          rw [Finset.not_nonempty_iff_eq_empty] at h0
          subst h0; simp [netFlow] at hpos
        exact ⟨used, cur, Finset.Subset.rfl, hne, hflow, hpos⟩
    | succ k ih =>
      intro used cur hsub hle hflow
      by_cases hpos : 0 < netFlow π g A cur
      · left
        have hne_u0 : cur ≠ u₀ := fun h ↦ by rw [h] at hpos; omega
        have hne : used.Nonempty := by
          by_contra h0
          rw [Finset.not_nonempty_iff_eq_empty] at h0
          subst h0
          have := congrFun hflow cur
          simp [netFlow, charVec_apply, hne_u0] at this
        exact ⟨used, cur, hsub, hne, hflow, hpos⟩
      · have hrem_neg : netFlow π g (A \ used) cur < 0 := by
          have hadd := congrFun (netFlow_sdiff_add π g hsub) cur
          simp only [Pi.add_apply] at hadd
          have hfu := congrFun hflow cur
          simp only [Pi.sub_apply, charVec_apply, ↓reduceIte] at hfu
          by_cases hc : cur = u₀
          · subst cur; simp only [↓reduceIte, sub_self] at hfu; omega
          · simp only [hc, ↓reduceIte, sub_zero] at hfu; omega
        have hex_arc : ∃ e ∈ A \ used, charVec (g e) cur - charVec (π e) cur < 0 := by
          by_contra hno
          push Not at hno
          have hge : 0 ≤ ∑ e ∈ A \ used, (charVec (g e) cur - charVec (π e) cur) :=
            Finset.sum_nonneg hno
          exact absurd hrem_neg (not_lt.mpr hge)
        obtain ⟨e, he_sdiff, he_neg⟩ := hex_arc
        have heA : e ∈ A := (Finset.mem_sdiff.mp he_sdiff).1
        have he_nu : e ∉ used := (Finset.mem_sdiff.mp he_sdiff).2
        have hπe : π e = cur := by
          by_contra hne
          simp only [charVec_apply, Ne.symm hne, ↓reduceIte, sub_zero] at he_neg
          split_ifs at he_neg <;> omega
        let used' := insert e used
        have hsub' : used' ⊆ A := Finset.insert_subset heA hsub
        have hcard' : used'.card = used.card + 1 := Finset.card_insert_of_notMem he_nu
        have hflow' : netFlow π g used' = charVec (g e) - charVec u₀ := by
          rw [netFlow_insert π g he_nu, hflow, hπe]
          ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
        by_cases hret : g e = u₀
        · right
          refine ⟨used', hsub', Finset.insert_nonempty e used, ?_⟩
          rw [hflow', hret, sub_self]
        · exact ih used' (g e) hsub' (by have := Finset.card_le_card hsub'; omega) hflow'
  exact hstep A.card ∅ u₀ (Finset.empty_subset A) (by simp) (by rw [netFlow_empty, sub_self])

private theorem exists_directed_path_decomp {S ι : Type*} [Fintype ι] [DecidableEq ι]
    (π g : S → ι) (A : Finset S) :
    ∃ (ℓ : ℕ) (X : Fin ℓ → Finset S) (p : Fin ℓ → (ι → ℤ)),
      (∀ j, X j ⊆ A) ∧
      Pairwise (fun i j ↦ Disjoint (X i) (X j)) ∧
      IsTwoStepDecomp 0 (netFlow π g A) p ∧
      (∀ j, p j = netFlow π g (X j)) := by
  classical
  have hind : ∀ n (A : Finset S), A.card ≤ n →
      ∃ (ℓ : ℕ) (X : Fin ℓ → Finset S) (p : Fin ℓ → (ι → ℤ)),
        (∀ j, X j ⊆ A) ∧
        Pairwise (fun i j ↦ Disjoint (X i) (X j)) ∧
        IsTwoStepDecomp 0 (netFlow π g A) p ∧
        (∀ j, p j = netFlow π g (X j)) := by
    intro n
    induction n with
    | zero =>
      intro A hA
      have hAe : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hA)
      subst hAe
      refine ⟨0, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun i ↦ i.elim0, ?_, fun j ↦ j.elim0⟩
      rw [isTwoStepDecomp_iff]
      refine ⟨fun j ↦ j.elim0, ?_, ?_⟩
      · rw [netFlow_empty, sub_zero]; simp [l1Norm_eq_sum]
      · rw [netFlow_empty, sub_zero]; simp
    | succ n ih =>
      intro A hA
      by_cases hzero : netFlow π g A = 0
      · refine ⟨0, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun i ↦ i.elim0, ?_, fun j ↦ j.elim0⟩
        rw [isTwoStepDecomp_iff]
        refine ⟨fun j ↦ j.elim0, ?_, ?_⟩
        · rw [hzero, sub_zero]; simp [l1Norm_eq_sum]
        · rw [hzero, sub_zero]; simp
      · have hex_neg : ∃ u₀ : ι, netFlow π g A u₀ < 0 := by
          by_contra hno
          push Not at hno
          apply hzero; ext i
          have hle := Finset.single_le_sum (f := netFlow π g A) (fun j _ ↦ hno j)
            (Finset.mem_univ i)
          rw [sum_netFlow_eq_zero] at hle
          have := hno i
          simp only [Pi.zero_apply]
          omega
        obtain ⟨u₀, hu₀⟩ := hex_neg
        rcases exists_directed_trail_or_cycle π g A hu₀ with
          ⟨P, w, hPA, hPne, hPflow, hw⟩ | ⟨C, hCA, hCne, hCflow⟩
        · have hcard_lt : (A \ P).card ≤ n := by
            have h1 := Finset.card_sdiff_add_card_eq_card hPA
            have h2 := Finset.card_pos.mpr hPne
            omega
          obtain ⟨ℓ', X', p', hX'sub, hX'disj, hdec', hp'⟩ := ih (A \ P) hcard_lt
          let X : Fin (ℓ' + 1) → Finset S := Fin.cons P X'
          let p : Fin (ℓ' + 1) → (ι → ℤ) := Fin.cons (netFlow π g P) p'
          have hne_uw : w ≠ u₀ := fun h ↦ by rw [h] at hw; omega
          have hPnorm : l1Norm (netFlow π g P) = 2 := by
            rw [hPflow]; exact l1Norm_charVec_sub_charVec hne_uw
          have hnorm_add : l1Norm (netFlow π g A) = l1Norm (netFlow π g (A \ P)) + 2 := by
            have hsum_eq := netFlow_sdiff_add π g hPA
            rw [l1Norm_eq_sum, l1Norm_eq_sum]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w),
              ← Finset.add_sum_erase Finset.univ (fun i ↦ (netFlow π g (A \ P) i).natAbs)
                (Finset.mem_univ w)]
            have hu_er : u₀ ∈ (Finset.univ : Finset ι).erase w :=
              Finset.mem_erase.mpr ⟨hne_uw.symm, Finset.mem_univ u₀⟩
            rw [← Finset.add_sum_erase _ _ hu_er,
              ← Finset.add_sum_erase (Finset.univ.erase w)
                (fun i ↦ (netFlow π g (A \ P) i).natAbs) hu_er]
            have hrest : ∑ i ∈ ((Finset.univ : Finset ι).erase w).erase u₀,
                (netFlow π g A i).natAbs =
                ∑ i ∈ ((Finset.univ : Finset ι).erase w).erase u₀,
                (netFlow π g (A \ P) i).natAbs := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hi1 : i ≠ u₀ := (Finset.mem_erase.mp hi).1
              have hi2 : i ≠ w := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              have hEq := congrFun hsum_eq i
              simp only [Pi.add_apply, hPflow, Pi.sub_apply, charVec_apply, hi1, hi2,
                ↓reduceIte, sub_self, add_zero] at hEq
              rw [hEq]
            have hAw := congrFun hsum_eq w
            simp only [Pi.add_apply, hPflow, Pi.sub_apply, charVec_apply, ↓reduceIte,
              hne_uw, sub_zero] at hAw
            have hAu := congrFun hsum_eq u₀
            simp only [Pi.add_apply, hPflow, Pi.sub_apply, charVec_apply, ↓reduceIte,
              hne_uw.symm, zero_sub] at hAu
            omega
          refine ⟨ℓ' + 1, X, p, ?_, ?_, ?_, ?_⟩
          · intro j
            refine Fin.cases hPA (fun k ↦ (hX'sub k).trans Finset.sdiff_subset) j
          · intro i j hij
            revert hij
            refine Fin.cases ?_ (fun i' ↦ ?_) i <;>
              refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
            · exact absurd rfl hij
            · exact Finset.disjoint_of_subset_right (hX'sub j') Finset.sdiff_disjoint.symm
            · exact Finset.disjoint_of_subset_left (hX'sub i') Finset.sdiff_disjoint
            · exact hX'disj fun h ↦ hij (congrArg Fin.succ h)
          · rw [isTwoStepDecomp_iff]
            refine ⟨Fin.cases hPnorm (fun k ↦ hdec'.norm_eq k), ?_, ?_⟩
            · have h2 := hdec'.l1Norm_eq
              rw [sub_zero] at h2 ⊢
              omega
            · rw [sub_zero, Fin.sum_univ_succ]
              simp only [p, Fin.cons_zero, Fin.cons_succ]
              have h3 := hdec'.sum_eq
              rw [sub_zero] at h3
              rw [← h3, add_comm, netFlow_sdiff_add π g hPA]
          · intro j
            exact Fin.cases rfl hp' j
        · have hcard_lt : (A \ C).card ≤ n := by
            have h1 := Finset.card_sdiff_add_card_eq_card hCA
            have h2 := Finset.card_pos.mpr hCne
            omega
          obtain ⟨ℓ', X', p', hX'sub, hX'disj, hdec', hp'⟩ := ih (A \ C) hcard_lt
          have hflow_eq : netFlow π g (A \ C) = netFlow π g A := by
            have := netFlow_sdiff_add π g hCA
            rw [hCflow, add_zero] at this
            exact this
          rw [hflow_eq] at hdec'
          exact ⟨ℓ', X', p', fun j ↦ (hX'sub j).trans Finset.sdiff_subset, hX'disj, hdec', hp'⟩
  exact hind A.card A le_rfl

/-- **Example 1.2 (`ex:01'`, `main.tex:225-231`)**: Merging elements of a finite strongly base
orderable matroid `M` along any partition `π : S → ι` produces a jump system with the SBO
property. -/
theorem isSBOJumpSystem_partitionBaseSet {S ι : Type*} [Finite S] [Fintype ι]
    {M : Matroid S} (hSBO : IsStronglyBaseOrderable M) (π : S → ι) :
    IsSBOJumpSystem (partitionBaseSet M π) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  rw [isSBOJumpSystem_iff]
  refine ⟨?_, ?_⟩
  · obtain ⟨B, hB⟩ := M.exists_isBase
    exact ⟨fun i ↦ ((B ∩ π ⁻¹' {i}).ncard : ℤ), B, hB, fun _ ↦ rfl⟩
  · rintro x ⟨B₁, hB₁, hx⟩ y ⟨B₂, hB₂, hy⟩
    obtain ⟨f, hf⟩ := hSBO B₁ B₂ hB₁ hB₂
    let A : Finset S := (Set.toFinite (B₁ \ B₂)).toFinset
    have hA_mem : ∀ e : S, e ∈ A ↔ e ∈ B₁ \ B₂ := fun e ↦ by simp [A]
    let g : S → ι := fun e ↦ if he : e ∈ B₁ \ B₂ then π (f ⟨e, he⟩).1 else π e
    have hcard_eq : ∀ (C : Set S) (i : ι), ((C ∩ π ⁻¹' {i}).ncard : ℤ) =
        ∑ e ∈ (Set.toFinite C).toFinset, charVec (π e) i := by
      intro C i
      have hfin : (C ∩ π ⁻¹' {i}).Finite := Set.toFinite _
      rw [Set.ncard_eq_toFinset_card _ hfin]
      have hfilt : hfin.toFinset = (Set.toFinite C).toFinset.filter (fun e ↦ π e = i) := by
        ext e; simp [eq_comm]
      rw [hfilt]
      have hsum : ∑ e ∈ (Set.toFinite C).toFinset, charVec (π e) i =
          ∑ e ∈ (Set.toFinite C).toFinset, if π e = i then (1 : ℤ) else 0 :=
        Finset.sum_congr rfl fun e _ ↦ by
          simp only [charVec_apply]
          by_cases h : π e = i
          · simp [h]
          · simp [h, Ne.symm h]
      rw [hsum, Finset.sum_boole]
    have hflow_diff : netFlow π g A = y - x := by
      ext i
      rw [Pi.sub_apply, hx i, hy i, hcard_eq B₁ i, hcard_eq B₂ i]
      let F₁ := (Set.toFinite B₁).toFinset
      let F₂ := (Set.toFinite B₂).toFinset
      have h1 : ∑ e ∈ F₁, charVec (π e) i =
          (∑ e ∈ F₁ ∩ F₂, charVec (π e) i) + ∑ e ∈ F₁ \ F₂, charVec (π e) i := by
        have hdisj : Disjoint (F₁ ∩ F₂) (F₁ \ F₂) :=
          Finset.disjoint_left.mpr fun e he1 he2 ↦
            (Finset.mem_sdiff.mp he2).2 (Finset.mem_inter.mp he1).2
        have hun : (F₁ ∩ F₂) ∪ (F₁ \ F₂) = F₁ := by ext e; simp
        rw [← Finset.sum_union hdisj, hun]
      have h2 : ∑ e ∈ F₂, charVec (π e) i =
          (∑ e ∈ F₁ ∩ F₂, charVec (π e) i) + ∑ e ∈ F₂ \ F₁, charVec (π e) i := by
        have hdisj : Disjoint (F₂ ∩ F₁) (F₂ \ F₁) :=
          Finset.disjoint_left.mpr fun e he1 he2 ↦
            (Finset.mem_sdiff.mp he2).2 (Finset.mem_inter.mp he1).2
        have hun : (F₂ ∩ F₁) ∪ (F₂ \ F₁) = F₂ := by ext e; simp
        rw [Finset.inter_comm F₁ F₂, ← Finset.sum_union hdisj, hun]
      have hA_eq : A = F₁ \ F₂ := by ext e; simp [A, F₁, F₂]
      have hB21_eq : ∑ e ∈ F₂ \ F₁, charVec (π e) i = ∑ e ∈ A, charVec (g e) i := by
        symm
        refine Finset.sum_bij (fun e he ↦ (f ⟨e, (hA_mem e).mp he⟩).1) ?_ ?_ ?_ ?_
        · intro e he
          have hv := (f ⟨e, (hA_mem e).mp he⟩).2
          simp [F₁, F₂, hv.1, hv.2]
        · intro e₁ he₁ e₂ he₂ heq
          have : f ⟨e₁, (hA_mem e₁).mp he₁⟩ = f ⟨e₂, (hA_mem e₂).mp he₂⟩ := Subtype.ext heq
          exact congrArg Subtype.val (f.injective this)
        · intro e₂ he₂
          have he₂' : e₂ ∈ B₂ \ B₁ := by simpa [F₁, F₂] using he₂
          let u := f.symm ⟨e₂, he₂'⟩
          exact ⟨u.1, (hA_mem u.1).mpr u.2, by simp [u]⟩
        · intro e he
          have he' : e ∈ B₁ \ B₂ := (hA_mem e).mp he
          simp only [g, dite_eq_left he']
      simp only [netFlow, Finset.sum_sub_distrib]
      rw [h1, h2, hB21_eq, ← hA_eq]
      ring
    obtain ⟨ℓ, X, p, hXA, hXdisj, hdec0, hp⟩ := exists_directed_path_decomp π g A
    have hdec : IsTwoStepDecomp x y p := by
      rw [isTwoStepDecomp_iff] at hdec0 ⊢
      rw [hflow_diff, sub_zero] at hdec0
      exact hdec0
    refine ⟨ℓ, p, hdec, fun I ↦ ?_⟩
    let U : Finset S := I.biUnion X
    have hUA : U ⊆ A := Finset.biUnion_subset.mpr fun j _ ↦ hXA j
    let Xset : Set ↑(B₁ \ B₂) := {u | u.1 ∈ U}
    refine ⟨(B₁ \ (Subtype.val '' Xset)) ∪ (Subtype.val '' (f '' Xset)), hf Xset, fun i ↦ ?_⟩
    have hsum_U : (∑ j ∈ I, p j) i = netFlow π g U i := by
      rw [Finset.sum_apply]
      simp_rw [hp, netFlow]
      rw [Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ hXdisj hne]
    rw [Pi.add_apply, hsum_U, hx i, hcard_eq B₁ i, hcard_eq _ i]
    let F₁ := (Set.toFinite B₁).toFinset
    let Fnew := (Set.toFinite ((B₁ \ (Subtype.val '' Xset)) ∪
      (Subtype.val '' (f '' Xset)))).toFinset
    let Fadd := (Set.toFinite (Subtype.val '' (f '' Xset))).toFinset
    have hU_sub_F1 : U ⊆ F₁ := fun e he ↦ by
      have := (hA_mem e).mp (hUA he); simp [F₁, this.1]
    have hdisj_add : Disjoint (F₁ \ U) Fadd := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      have heB1 : e ∈ B₁ := by simpa [F₁] using (Finset.mem_sdiff.mp he1).1
      have : e ∈ Subtype.val '' (f '' Xset) := by simpa [Fadd] using he2
      rcases this with ⟨v, -, rfl⟩
      exact v.2.2 heB1
    have hFnew_eq : Fnew = (F₁ \ U) ∪ Fadd := by
      ext e
      simp only [Fnew, F₁, Fadd, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_sdiff,
        Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (⟨he1, hnX⟩ | hfa)
        · left; refine ⟨he1, fun heU ↦ hnX ⟨⟨e, (hA_mem e).mp (hUA heU)⟩, heU, rfl⟩⟩
        · exact Or.inr hfa
      · rintro (⟨he1, hnU⟩ | hfa)
        · left; refine ⟨he1, ?_⟩; rintro ⟨u, huU, rfl⟩; exact hnU huU
        · exact Or.inr hfa
    have hFadd_sum : ∑ e ∈ Fadd, charVec (π e) i = ∑ e ∈ U, charVec (g e) i := by
      symm
      refine Finset.sum_bij (fun e he ↦ (f ⟨e, (hA_mem e).mp (hUA he)⟩).1) ?_ ?_ ?_ ?_
      · intro e he
        simp only [Fadd, Set.Finite.mem_toFinset]
        exact ⟨f ⟨e, (hA_mem e).mp (hUA he)⟩, ⟨⟨e, (hA_mem e).mp (hUA he)⟩, he, rfl⟩, rfl⟩
      · intro e₁ he₁ e₂ he₂ heq
        have : f ⟨e₁, (hA_mem e₁).mp (hUA he₁)⟩ = f ⟨e₂, (hA_mem e₂).mp (hUA he₂)⟩ :=
          Subtype.ext heq
        exact congrArg Subtype.val (f.injective this)
      · intro e₂ he₂
        simp only [Fadd, Set.Finite.mem_toFinset] at he₂
        rcases he₂ with ⟨v, ⟨u, huU, rfl⟩, rfl⟩
        exact ⟨u.1, huU, rfl⟩
      · intro e he
        have he' : e ∈ B₁ \ B₂ := (hA_mem e).mp (hUA he)
        simp only [g, dite_eq_left he']
    have hsplit : ∑ e ∈ F₁ \ U, charVec (π e) i + ∑ e ∈ U, charVec (π e) i =
        ∑ e ∈ F₁, charVec (π e) i :=
      Finset.sum_sdiff hU_sub_F1
    change ∑ e ∈ F₁, charVec (π e) i + netFlow π g U i = ∑ e ∈ Fnew, charVec (π e) i
    rw [hFnew_eq, Finset.sum_union hdisj_add, hFadd_sum]
    simp only [netFlow, Finset.sum_sub_distrib]
    linarith

end Example2

end Papers.arxiv_2209_00779
