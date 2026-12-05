module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Emdin, Alexander S. Kulikov, Ivan
   Mihajlin, Nikita Slezkin, "CNF Encodings of Parity", arXiv:2203.01082,
   https://arxiv.org/abs/2203.01082. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01082.Defs
public import CslibFrontier.Foundations.Data.BitString.Parity
import Papers.arxiv_2203_01082.CleanClauseSet
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Clause Lower Bound for CNF Encodings of Parity (`m ≥ 3 n - 9`)

Formalizes Section 3.3 (`eq:m`, Theorem 1(3), `parity_cnf_encodings.tex:153-156, 632-741`) of
`arXiv:2203.01082`: every CNF encoding of `PAR_n` (with any number of non-deterministic
variables) has at least `3 n - 9` clauses.

Using the clean clause-set infrastructure in `CleanClauseSet.lean`, the proof proceeds by strong
induction on `n`, passes to a lexicographically minimal `(clauses, auxVars)` clean encoding in
which every auxiliary variable is a `(2⁺, 2⁺)`-literal and every deterministic literal appears at
least once, and analyzes deterministic literal multiplicities (`3⁺`, `1`, and `(2, 2)` with subcases
`3(a)`, `3(b)(i)`, `3(b)(ii)`).

## Main results

* `Papers.arxiv_2203_01082.parity_encoding_size_linear_lower`: `3 * n ≤ φ.length + 9` for any
  CNF encoding `φ` of `PAR_n`.
* `Papers.arxiv_2203_01082.parity_encoding_size_linear_lower_int`: `3 * (n : ℤ) - 9 ≤ φ.length`.
-/

public section

namespace Papers.arxiv_2203_01082

open Finset Cslib Cslib.Logic.PL

/-- Strong-induction theorem for clean clause sets encoding `b ^^ parity n`. -/
private theorem clean_parity_encoding_card_lower :
    ∀ n : ℕ, ∀ (b : Bool) (s : ℕ) (F : ClauseSet (Fin n ⊕ Fin s)),
      IsClean F → EncodesCS F (fun x => b ^^ parity n x) → 3 * n ≤ F.card + 9 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro b s_orig F_orig hClean_orig hEnc_orig
    by_cases hn3 : n ≤ 3
    · omega
    have hn4 : 4 ≤ n := by omega
    -- Pass to a lexicographically minimal `(F.card, s)` clean encoding of `b ^^ parity n`.
    let M : Set ℕ := {m | ∃ (s' : ℕ) (F' : ClauseSet (Fin n ⊕ Fin s')),
      IsClean F' ∧ EncodesCS F' (fun x => b ^^ parity n x) ∧ F'.card = m}
    have hMne : M.Nonempty := ⟨F_orig.card, s_orig, F_orig, hClean_orig, hEnc_orig, rfl⟩
    set m₀ := sInf M
    have hm₀_le : m₀ ≤ F_orig.card := Nat.sInf_le ⟨s_orig, F_orig, hClean_orig, hEnc_orig, rfl⟩
    obtain ⟨s₁, F₁, hCl₁, hEn₁, hm₁⟩ := Nat.sInf_mem hMne
    let S : Set ℕ := {s' | ∃ F' : ClauseSet (Fin n ⊕ Fin s'),
      IsClean F' ∧ EncodesCS F' (fun x => b ^^ parity n x) ∧ F'.card = m₀}
    have hSne : S.Nonempty := ⟨s₁, F₁, hCl₁, hEn₁, hm₁⟩
    set s := sInf S
    obtain ⟨F, hClean, hEnc, hFcard⟩ := Nat.sInf_mem hSne
    suffices hgoal : 3 * n ≤ F.card + 9 by omega
    have hmin_card : ∀ (s' : ℕ) (F' : ClauseSet (Fin n ⊕ Fin s')),
        IsClean F' → EncodesCS F' (fun x => b ^^ parity n x) → F.card ≤ F'.card := by
      intro s' F' hCl' hEn'
      rw [hFcard]
      exact Nat.sInf_le ⟨s', F', hCl', hEn', rfl⟩
    have hmin_s : ∀ (s' : ℕ) (F' : ClauseSet (Fin n ⊕ Fin s')),
        IsClean F' → EncodesCS F' (fun x => b ^^ parity n x) → F'.card = F.card → s ≤ s' := by
      intro s' F' hCl' hEn' hEq
      exact Nat.sInf_le ⟨F', hCl', hEn', hEq.trans hFcard⟩
    -- Every auxiliary literal appears at least twice (`(2⁺, 2⁺)`-literal).
    have haux_ge2 : ∀ (j : Fin s) (bval : Bool), 2 ≤ litCount F (Sum.inr j, bval) := by
      intro j bval
      have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at j; exact j.elim0)
      by_contra hlt
      have hle1 : litCount F (Sum.inr j, bval) = 0 ∨ litCount F (Sum.inr j, bval) = 1 := by omega
      rcases hle1 with h0 | h1
      · obtain ⟨F', hCl', hEn', hle'⟩ := elim_zero_aux hClean hEnc j bval h0
        have hge' := hmin_card (s - 1) F' hCl' hEn'
        have hsle := hmin_s (s - 1) F' hCl' hEn' (le_antisymm hle' hge')
        omega
      · obtain ⟨F', hCl', hEn', hle'⟩ := elim_one_aux hClean hEnc j bval h1
        have hge' := hmin_card (s - 1) F' hCl' hEn'
        omega
    have hdet_ge1 : ∀ (i : Fin n) (bval : Bool), 1 ≤ litCount F (Sum.inl i, bval) :=
      fun i bval => one_le_litCount_det (by omega) hClean hEnc i bval
    have hstep1 : ∀ (b' : Bool) (s' : ℕ) (F' : ClauseSet (Fin (n - 1) ⊕ Fin s')),
        IsClean F' → EncodesCS F' (fun x => b' ^^ parity (n - 1) x) →
        F'.card + 3 ≤ F.card → 3 * n ≤ F.card + 9 := by
      intro b' s' F' hCl' hEn' hdrop
      have hih := ih (n - 1) (by omega) b' s' F' hCl' hEn'
      omega
    have hstep2 : ∀ (b' : Bool) (s' : ℕ) (F' : ClauseSet (Fin (n - 2) ⊕ Fin s')),
        IsClean F' → EncodesCS F' (fun x => b' ^^ parity (n - 2) x) →
        F'.card + 6 ≤ F.card → 3 * n ≤ F.card + 9 := by
      intro b' s' F' hCl' hEn' hdrop
      have hih := ih (n - 2) (by omega) b' s' F' hCl' hEn'
      omega
    -- CASE 1: Some deterministic literal appears at least 3 times.
    by_cases hcase1 : ∃ (i : Fin n) (bval : Bool), 3 ≤ litCount F (Sum.inl i, bval)
    · obtain ⟨i, bval, hge3⟩ := hcase1
      have hdrop := card_assignDet_add_litCount_le F i bval
      exact hstep1 (b ^^ bval) s (assignDet F i bval) (isClean_assignDet hClean i bval)
        (encodesCS_assignDet hEnc i bval) (by omega)
    push Not at hcase1
    -- CASE 2: Some deterministic literal appears exactly once.
    by_cases hcase2 : ∃ (i : Fin n) (bval : Bool), litCount F (Sum.inl i, bval) = 1
    · obtain ⟨i, bval, heq1⟩ := hcase2
      obtain ⟨C, hC_eq⟩ := card_eq_one.1 (by rwa [litCount_eq_card_filter] at heq1)
      have hC_mem : C ∈ F ∧ (Sum.inl i, bval) ∈ C :=
        mem_filter.1 (hC_eq.symm ▸ mem_singleton_self C)
      have hC_uniq : ∀ D ∈ F, (Sum.inl i, bval) ∈ D → D = C := fun D hD hm =>
        mem_singleton.1 (hC_eq ▸ mem_filter.2 ⟨hD, hm⟩)
      have hno_other_det : ∀ (a : Fin n) (ba : Bool), a ≠ i → (Sum.inl a, ba) ∉ C := by
        intro a ba hne hmem
        obtain ⟨x, hx, hpar⟩ := exists_shifted_parity_agree_on b {i, a}
          (by have := card_le_two (a := i) (b := a); omega)
          (fun u => if u = i then bval else ba)
        have hxi : x i = bval := by simpa using hx i (mem_insert_self i {a})
        have hxa : x a = ba := by
          have := hx a (mem_insert_of_mem (mem_singleton_self a))
          simpa [hne] using this
        obtain ⟨y, hy⟩ := (encodesCS_iff.1 hEnc x).1 hpar
        obtain ⟨D, hDF, hDi, hDother⟩ := exists_critical_det hClean hEnc hy i
        rw [hxi] at hDi
        have hDC : D = C := hC_uniq D hDF hDi
        subst hDC
        exact hDother (Sum.inl a, ba) hmem (fun h => hne (Sum.inl.inj (Prod.mk.inj h).1)) hxa
      have hex_aux : ∃ (j : Fin s) (pol : Bool), (Sum.inr j, pol) ∈ C := by
        by_contra hno
        push Not at hno
        obtain ⟨x, hx, hpar⟩ := exists_shifted_parity_agree_on b {i}
          (by simp; omega) (fun _ => !bval)
        have hxi : x i = !bval := hx i (mem_singleton_self i)
        obtain ⟨y, hy⟩ := (encodesCS_iff.1 hEnc x).1 hpar
        obtain ⟨⟨v, bv⟩, hl, hlb⟩ := hy C hC_mem.1
        cases v with
        | inr k => exact hno k bv hl
        | inl a =>
          by_cases hai : a = i
          · subst hai
            by_cases hbv : bv = bval
            · dsimp only [Sum.elim] at hlb
              rw [hbv, hxi] at hlb
              cases bval <;> simp at hlb
            · have hbv' : bv = !bval := by revert hbv; cases bv <;> cases bval <;> decide
              rw [hbv'] at hl
              exact hClean.notMem_negate hC_mem.1 hC_mem.2 hl
          · exact hno_other_det a bv hai hl
      obtain ⟨j, pol, hjC⟩ := hex_aux
      have hforced_j : ∀ (x : BitString n) (y : BitString s),
          F.Sat (Sum.elim x y) → x i = bval → y j = !pol := by
        intro x y hsat hxi
        obtain ⟨D, hDF, hDi, hDother⟩ := exists_critical_det hClean hEnc hsat i
        rw [hxi] at hDi
        have hDC : D = C := hC_uniq D hDF hDi
        subst hDC
        have hne : y j ≠ pol := hDother (Sum.inr j, pol) hjC (by simp)
        revert hne; cases y j <;> cases pol <;> decide
      let F₁ := assignDet F i bval
      have hF₁_forced : ∀ (x' : BitString (n - 1)) (y : BitString s),
          F₁.Sat (Sum.elim x' y) → y j = !pol := fun x' y hsat' =>
        hforced_j _ y ((sat_assignDet_iff F i bval x' y).1 hsat') (by simp)
      let F₂ := assignAux F₁ j (!pol)
      have hdrop_total : F₂.card + 3 ≤ F.card := by
        let Skeep := F.filter fun D => (Sum.inl i, bval) ∉ D ∧ (Sum.inr j, !pol) ∉ D
        have hF₂_le : F₂.card ≤ Skeep.card := by
          refine (card_assignAux_le_card_filter F₁ j (!pol)).trans
            ((card_le_card (t := Skeep.image (restrictDetClause i)) ?_).trans card_image_le)
          intro D' hD'
          obtain ⟨hD'F₁, hnotj⟩ := mem_filter.1 hD'
          obtain ⟨D, hDF, hnoti, rfl⟩ := exists_mem_of_mem_assignDet hD'F₁
          exact mem_image.2 ⟨D, mem_filter.2 ⟨hDF, hnoti, fun hjD =>
            hnotj (mem_restrictDetClause_inr hjD)⟩, rfl⟩
        let Sneg := F.filter fun D => (Sum.inr j, !pol) ∈ D
        have hC_not_neg : C ∉ Sneg := fun h =>
          hClean.notMem_negate hC_mem.1 hjC (mem_filter.1 h).2
        have hdisj : Disjoint Skeep (insert C Sneg) := by
          refine disjoint_left.2 fun D h1 h2 => ?_
          obtain ⟨-, hni, hnj⟩ := mem_filter.1 h1
          rcases mem_insert.1 h2 with rfl | hn
          · exact hni hC_mem.2
          · exact hnj (mem_filter.1 hn).2
        have hsubF : Skeep ∪ insert C Sneg ⊆ F := by
          intro D hD
          rcases mem_union.1 hD with h1 | h2
          · exact (mem_filter.1 h1).1
          · rcases mem_insert.1 h2 with rfl | hn
            · exact hC_mem.1
            · exact (mem_filter.1 hn).1
        have hcard_union : Skeep.card + (1 + Sneg.card) ≤ F.card := by
          have hle := card_le_card hsubF
          rw [card_union_of_disjoint hdisj, card_insert_of_notMem hC_not_neg] at hle
          omega
        have hSneg_ge2 : 2 ≤ Sneg.card := by
          simpa [litCount_eq_card_filter] using haux_ge2 j (!pol)
        omega
      exact hstep1 (b ^^ bval) (s - 1) F₂
        (isClean_assignAux (isClean_assignDet hClean i bval) j (!pol))
        (encodesCS_assignAux_of_forced (encodesCS_assignDet hEnc i bval) j (!pol) hF₁_forced)
        hdrop_total
    push Not at hcase2
    -- CASE 3: Every deterministic literal appears exactly twice (`(2, 2)`).
    have hdet_eq2 : ∀ (i : Fin n) (bval : Bool), litCount F (Sum.inl i, bval) = 2 := by
      intro i bval
      have h1 := hdet_ge1 i bval; have h2 := hcase1 i bval; have h3 := hcase2 i bval; omega
    -- Subcase 3.0: No clause contains two distinct deterministic variables → `4 * n ≤ F.card`.
    by_cases hpair : ∃ C₁ ∈ F, ∃ (i j : Fin n) (bi bj : Bool),
        i ≠ j ∧ (Sum.inl i, bi) ∈ C₁ ∧ (Sum.inl j, bj) ∈ C₁
    swap
    · push Not at hpair
      let detLits : Finset (Literal (Fin n ⊕ Fin s)) :=
        (univ : Finset (Fin n × Bool)).image fun p => (Sum.inl p.1, p.2)
      have hsum_lits : ∑ l ∈ detLits, litCount F l = 4 * n := by
        have hconst : ∑ l ∈ detLits, litCount F l = ∑ _l ∈ detLits, 2 := by
          refine sum_congr rfl fun l hl => ?_
          obtain ⟨⟨i, bval⟩, -, rfl⟩ := mem_image.1 hl
          exact hdet_eq2 i bval
        rw [hconst, sum_const, smul_eq_mul]
        have hcard_dl : detLits.card = 2 * n := by
          rw [card_image_of_injective _ (fun p₁ p₂ h => by
            obtain ⟨a₁, b₁⟩ := p₁; obtain ⟨a₂, b₂⟩ := p₂
            exact Prod.ext (Sum.inl.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2)]
          simp [Fintype.card_prod, Nat.mul_comm]
        rw [hcard_dl]; ring
      have hclause_le1 : ∀ C ∈ F, (detLits.filter fun l => l ∈ C).card ≤ 1 := by
        intro C hCF
        refine card_le_one.2 fun l₁ hl₁ l₂ hl₂ => ?_
        obtain ⟨hl₁d, hl₁C⟩ := mem_filter.1 hl₁
        obtain ⟨hl₂d, hl₂C⟩ := mem_filter.1 hl₂
        obtain ⟨⟨i₁, b₁⟩, -, rfl⟩ := mem_image.1 hl₁d
        obtain ⟨⟨i₂, b₂⟩, -, rfl⟩ := mem_image.1 hl₂d
        by_cases heq : i₁ = i₂
        · subst heq
          by_cases hb : b₁ = b₂
          · subst hb; rfl
          · have hb' : b₂ = !b₁ := by revert hb; cases b₁ <;> cases b₂ <;> decide
            rw [hb'] at hl₂C
            exact absurd hl₂C (hClean.notMem_negate hCF hl₁C)
        · exact absurd hl₂C (hpair C hCF i₁ i₂ b₁ b₂ heq hl₁C)
      have h4n_le : 4 * n ≤ F.card := by
        calc 4 * n = ∑ l ∈ detLits, (F.filter fun C => l ∈ C).card := by
              simpa only [litCount_eq_card_filter] using hsum_lits.symm
          _ = ∑ l ∈ detLits, ∑ C ∈ F, if l ∈ C then 1 else 0 := by
              refine sum_congr rfl fun l _ => ?_; simp [card_filter]
          _ = ∑ C ∈ F, ∑ l ∈ detLits, if l ∈ C then 1 else 0 := sum_comm
          _ = ∑ C ∈ F, (detLits.filter fun l => l ∈ C).card := by
              refine sum_congr rfl fun C _ => ?_; simp [card_filter]
          _ ≤ ∑ _C ∈ F, 1 := sum_le_sum hclause_le1
          _ = F.card := by simp
      omega
    -- Main Case 3: Pick `C₁` with `l_i = (Sum.inl i, bi)` and `l_j = (Sum.inl j, bj)` (`i ≠ j`).
    obtain ⟨C₁, hC₁F, i, j, bi, bj, hij, hiC₁, hjC₁⟩ := hpair
    have hex_other : ∀ (a : Fin n) (ba : Bool) (C : Finset (Literal (Fin n ⊕ Fin s))),
        C ∈ F → (Sum.inl a, ba) ∈ C →
        ∃ C' ∈ F, C' ≠ C ∧ (Sum.inl a, ba) ∈ C' ∧
          ∀ D ∈ F, (Sum.inl a, ba) ∈ D → D = C ∨ D = C' := by
      intro a ba C hCF haC
      have hcard2 := hdet_eq2 a ba
      have hC_in : C ∈ F.filter (fun D => (Sum.inl a, ba) ∈ D) := mem_filter.2 ⟨hCF, haC⟩
      have herase : ((F.filter fun D => (Sum.inl a, ba) ∈ D).erase C).card = 1 := by
        rw [card_erase_of_mem hC_in, ← litCount_eq_card_filter]; omega
      obtain ⟨C', hC'eq⟩ := card_eq_one.1 herase
      have hC'mem : C' ∈ (F.filter fun D => (Sum.inl a, ba) ∈ D).erase C :=
        hC'eq.symm ▸ mem_singleton_self C'
      obtain ⟨hC'ne, hC'filt⟩ := mem_erase.1 hC'mem
      obtain ⟨hC'F, haC'⟩ := mem_filter.1 hC'filt
      refine ⟨C', hC'F, hC'ne, haC', fun D hDF haD => ?_⟩
      by_cases hDC : D = C
      · exact Or.inl hDC
      · exact Or.inr (mem_singleton.1 (hC'eq ▸ mem_erase.2 ⟨hDC, mem_filter.2 ⟨hDF, haD⟩⟩))
    obtain ⟨C₂, hC₂F, hC₂ne₁, hiC₂, hi_only⟩ := hex_other i bi C₁ hC₁F hiC₁
    obtain ⟨C₃, hC₃F, hC₃ne₁, hjC₃, hj_only⟩ := hex_other j bj C₁ hC₁F hjC₁
    -- Claim A: `D₂` (the other clause with `a₁`) has no `k ∉ {a₁, a₂}` and no `(a₂, ba₂)`.
    have hclaimA : ∀ (a₁ a₂ : Fin n) (ba₁ ba₂ : Bool)
        (D₁ D₂ : Finset (Literal (Fin n ⊕ Fin s))),
        a₁ ≠ a₂ → (Sum.inl a₂, ba₂) ∈ D₁ →
        (∀ D ∈ F, (Sum.inl a₁, ba₁) ∈ D → D = D₁ ∨ D = D₂) →
        (∀ k bk, k ≠ a₁ → k ≠ a₂ → (Sum.inl k, bk) ∉ D₂) ∧ (Sum.inl a₂, ba₂) ∉ D₂ := by
      intro a₁ a₂ ba₁ ba₂ D₁ D₂ hne ha₂D₁ ha₁_only
      constructor
      · intro k bk hk1 hk2 hkD₂
        have hScard : #({a₁, a₂, k} : Finset (Fin n)) < n := by
          have h3 : #({a₁, a₂, k} : Finset (Fin n)) ≤ 3 :=
            (card_insert_le _ _).trans (add_le_add card_le_two le_rfl)
          omega
        obtain ⟨x, hx, hpar⟩ := exists_shifted_parity_agree_on b {a₁, a₂, k} hScard
          (fun u => if u = a₁ then ba₁ else if u = a₂ then ba₂ else bk)
        have hx1 : x a₁ = ba₁ := by simpa using hx a₁ (by simp)
        have hx2 : x a₂ = ba₂ := by simpa [hne.symm] using hx a₂ (by simp)
        have hxk : x k = bk := by simpa [hk1, hk2] using hx k (by simp)
        obtain ⟨y, hy⟩ := (encodesCS_iff.1 hEnc x).1 hpar
        obtain ⟨D, hDF, hDa₁, hDother⟩ := exists_critical_det hClean hEnc hy a₁
        rw [hx1] at hDa₁
        rcases ha₁_only D hDF hDa₁ with rfl | rfl
        · exact hDother (Sum.inl a₂, ba₂) ha₂D₁
            (fun h => hne (Sum.inl.inj (Prod.mk.inj h).1).symm) hx2
        · exact hDother (Sum.inl k, bk) hkD₂ (fun h => hk1 (Sum.inl.inj (Prod.mk.inj h).1)) hxk
      · intro ha₂D₂
        obtain ⟨x, hx, hpar⟩ := exists_shifted_parity_agree_on b {a₁, a₂}
          (by have := card_le_two (a := a₁) (b := a₂); omega)
          (fun u => if u = a₁ then ba₁ else ba₂)
        have hx1 : x a₁ = ba₁ := by simpa using hx a₁ (by simp)
        have hx2 : x a₂ = ba₂ := by simpa [hne.symm] using hx a₂ (by simp)
        obtain ⟨y, hy⟩ := (encodesCS_iff.1 hEnc x).1 hpar
        obtain ⟨D, hDF, hDa₁, hDother⟩ := exists_critical_det hClean hEnc hy a₁
        rw [hx1] at hDa₁
        rcases ha₁_only D hDF hDa₁ with rfl | rfl
        · exact hDother (Sum.inl a₂, ba₂) ha₂D₁
            (fun h => hne (Sum.inl.inj (Prod.mk.inj h).1).symm) hx2
        · exact hDother (Sum.inl a₂, ba₂) ha₂D₂
            (fun h => hne (Sum.inl.inj (Prod.mk.inj h).1).symm) hx2
    obtain ⟨hC₂_no_other_det, hC₂_no_lj⟩ := hclaimA i j bi bj C₁ C₂ hij hjC₁ hi_only
    obtain ⟨hC₃_no_other_det', hC₃_no_li⟩ := hclaimA j i bj bi C₁ C₃ hij.symm hiC₁ hj_only
    have hC₃_no_other_det : ∀ k bk, k ≠ i → k ≠ j → (Sum.inl k, bk) ∉ C₃ :=
      fun k bk hki hkj => hC₃_no_other_det' k bk hkj hki
    have hC₂ne₃ : C₂ ≠ C₃ := fun h => hC₂_no_lj (h ▸ hjC₃)
    -- Claim B: Each of `C₂` and `C₃` contains at least one auxiliary variable.
    let auxVarsOf (C : Finset (Literal (Fin n ⊕ Fin s))) : Finset (Fin s) :=
      univ.filter fun u : Fin s => (Sum.inr u, true) ∈ C ∨ (Sum.inr u, false) ∈ C
    have hclaimB : ∀ (a₁ a₂ : Fin n) (ba₁ ba₂ : Bool) (D₂ : Finset (Literal (Fin n ⊕ Fin s))),
        a₁ ≠ a₂ → D₂ ∈ F → (Sum.inl a₁, ba₁) ∈ D₂ → (Sum.inl a₂, ba₂) ∉ D₂ →
        (∀ k bk, k ≠ a₁ → k ≠ a₂ → (Sum.inl k, bk) ∉ D₂) → (auxVarsOf D₂).Nonempty := by
      intro a₁ a₂ ba₁ ba₂ D₂ hne hD₂F ha₁D₂ hna₂D₂ hnodet
      by_contra hne_aux
      rw [not_nonempty_iff_eq_empty] at hne_aux
      obtain ⟨x, hx, hpar⟩ := exists_shifted_parity_agree_on b {a₁, a₂}
        (by have := card_le_two (a := a₁) (b := a₂); omega)
        (fun u => if u = a₁ then !ba₁ else ba₂)
      have hx1 : x a₁ = !ba₁ := by simpa using hx a₁ (by simp)
      have hx2 : x a₂ = ba₂ := by simpa [hne.symm] using hx a₂ (by simp)
      obtain ⟨y, hy⟩ := (encodesCS_iff.1 hEnc x).1 hpar
      obtain ⟨⟨v, bv⟩, hl, hlb⟩ := hy D₂ hD₂F
      cases v with
      | inr u =>
        have hu : u ∈ auxVarsOf D₂ := mem_filter.2 ⟨mem_univ u, by cases bv <;> simp [hl]⟩
        rw [hne_aux] at hu; exact notMem_empty u hu
      | inl a =>
        by_cases ha1 : a = a₁
        · subst ha1
          by_cases hbv : bv = ba₁
          · dsimp only [Sum.elim] at hlb
            rw [hbv, hx1] at hlb
            cases ba₁ <;> simp at hlb
          · have hbv' : bv = !ba₁ := by revert hbv; cases bv <;> cases ba₁ <;> decide
            rw [hbv'] at hl
            exact hClean.notMem_negate hD₂F ha₁D₂ hl
        · by_cases ha2 : a = a₂
          · subst ha2
            by_cases hbv : bv = ba₂
            · rw [hbv] at hl; exact hna₂D₂ hl
            · have hbv' : bv = !ba₂ := by revert hbv; cases bv <;> cases ba₂ <;> decide
              dsimp only [Sum.elim] at hlb
              rw [hbv', hx2] at hlb
              cases ba₂ <;> simp at hlb
          · exact hnodet a bv ha1 ha2 hl
    have hC₂_aux_ne := hclaimB i j bi bj C₂ hij hC₂F hiC₂ hC₂_no_lj hC₂_no_other_det
    have hC₃_aux_ne := hclaimB j i bj bi C₃ hij.symm hC₃F hjC₃ hC₃_no_li hC₃_no_other_det'
    -- Key observation: whenever `F.Sat (Sum.elim x y)` and `x i = bi` and `x j = bj`,
    -- every aux literal in `C₂` or `C₃` is forced false.
    have hforced_other : ∀ (a₁ a₂ : Fin n) (ba₁ ba₂ : Bool)
        (D₁ D₂ : Finset (Literal (Fin n ⊕ Fin s))),
        a₁ ≠ a₂ → (Sum.inl a₂, ba₂) ∈ D₁ →
        (∀ D ∈ F, (Sum.inl a₁, ba₁) ∈ D → D = D₁ ∨ D = D₂) →
        ∀ x y, F.Sat (Sum.elim x y) → x a₁ = ba₁ → x a₂ = ba₂ →
        ∀ u pol, (Sum.inr u, pol) ∈ D₂ → y u = !pol := by
      intro a₁ a₂ ba₁ ba₂ D₁ D₂ hne ha₂D₁ ha₁_only x y hsat hx1 hx2 u pol huD₂
      obtain ⟨D, hDF, hDa₁, hDother⟩ := exists_critical_det hClean hEnc hsat a₁
      rw [hx1] at hDa₁
      rcases ha₁_only D hDF hDa₁ with rfl | rfl
      · exact absurd hx2 (hDother (Sum.inl a₂, ba₂) ha₂D₁
          (fun h => hne (Sum.inl.inj (Prod.mk.inj h).1).symm))
      · have hne' : y u ≠ pol := hDother (Sum.inr u, pol) huD₂ (by simp)
        revert hne'; cases y u <;> cases pol <;> decide
    have hforced_C₂ := hforced_other i j bi bj C₁ C₂ hij hjC₁ hi_only
    have hforced_C₃ : ∀ x y, F.Sat (Sum.elim x y) → x i = bi → x j = bj →
        ∀ u pol, (Sum.inr u, pol) ∈ C₃ → y u = !pol :=
      fun x y hsat hxi hxj => hforced_other j i bj bi C₁ C₃ hij.symm hiC₁ hj_only x y hsat hxj hxi
    have hex_both : ∃ x y, F.Sat (Sum.elim x y) ∧ x i = bi ∧ x j = bj := by
      obtain ⟨x, hx, hpar⟩ := exists_shifted_parity_agree_on b {i, j}
        (by have := card_le_two (a := i) (b := j); omega)
        (fun u => if u = i then bi else bj)
      obtain ⟨y, hy⟩ := (encodesCS_iff.1 hEnc x).1 hpar
      exact ⟨x, y, hy, by simpa using hx i (by simp), by simpa [hij.symm] using hx j (by simp)⟩
    -- SUBCASE 3(a): At least one of `C₂`, `C₃` contains only ONE auxiliary variable.
    have hsubcase_3a : ∀ (a₁ a₂ : Fin n) (ba₁ ba₂ : Bool)
        (D₂ : Finset (Literal (Fin n ⊕ Fin s))),
        a₁ ≠ a₂ → D₂ ∈ F → (Sum.inl a₁, ba₁) ∈ D₂ → (Sum.inl a₂, ba₂) ∉ D₂ →
        (∀ k bk, k ≠ a₁ → k ≠ a₂ → (Sum.inl k, bk) ∉ D₂) →
        (∀ x y, F.Sat (Sum.elim x y) → x a₁ = ba₁ → x a₂ = ba₂ →
          ∀ u pol, (Sum.inr u, pol) ∈ D₂ → y u = !pol) →
        (auxVarsOf D₂).card = 1 → 3 * n ≤ F.card + 9 := by
      intro a₁ a₂ ba₁ ba₂ D₂ hne hD₂F ha₁D₂ hna₂D₂ hD₂_nodet hD₂_forc hcard1
      obtain ⟨u₁, hu₁_eq⟩ := card_eq_one.1 hcard1
      have hu₁_in : u₁ ∈ auxVarsOf D₂ := hu₁_eq.symm ▸ mem_singleton_self u₁
      have hu₁_mem : (Sum.inr u₁, true) ∈ D₂ ∨ (Sum.inr u₁, false) ∈ D₂ := (mem_filter.1 hu₁_in).2
      obtain ⟨pol, hpolD₂⟩ : ∃ pol : Bool, (Sum.inr u₁, pol) ∈ D₂ := by
        rcases hu₁_mem with h | h
        · exact ⟨true, h⟩
        · exact ⟨false, h⟩
      let F₁ := assignDet F a₂ ba₂
      let a₁' : Fin (n - 1) := dropFinEquiv a₂ ⟨a₁, hne⟩
      let L : Literal (Fin (n - 1)) := (a₁', if pol then !ba₁ else ba₁)
      have hF₁_forced : ∀ (x' : BitString (n - 1)) (y : BitString s),
          F₁.Sat (Sum.elim x' y) → y u₁ = Literal.eval x' L := by
        intro x' y hsat'
        let x : BitString n := fun a => if h : a = a₂ then ba₂ else x' (dropFinEquiv a₂ ⟨a, h⟩)
        have hsatF : F.Sat (Sum.elim x y) := (sat_assignDet_iff F a₂ ba₂ x' y).1 hsat'
        have hxa₂ : x a₂ = ba₂ := by simp [x]
        have hxa₁ : x a₁ = x' a₁' := by simp [x, hne, a₁']
        by_cases h1 : x' a₁' = ba₁
        · have hyu₁ : y u₁ = !pol := hD₂_forc x y hsatF (hxa₁.trans h1) hxa₂ u₁ pol hpolD₂
          simp only [L, Literal.eval, h1, hyu₁]; cases pol <;> cases ba₁ <;> rfl
        · obtain ⟨⟨w, bw⟩, hl, hlb⟩ := hsatF D₂ hD₂F
          cases w with
          | inl a =>
            by_cases ha1 : a = a₁
            · subst ha1
              by_cases hbw : bw = ba₁
              · rw [hbw] at hlb; exact absurd (hxa₁.symm.trans hlb) h1
              · have hbw' : bw = !ba₁ := by revert hbw; cases bw <;> cases ba₁ <;> decide
                rw [hbw'] at hl; exact absurd hl (hClean.notMem_negate hD₂F ha₁D₂)
            · by_cases ha2 : a = a₂
              · subst ha2
                by_cases hbw : bw = ba₂
                · rw [hbw] at hl; exact absurd hl hna₂D₂
                · have hbw' : bw = !ba₂ := by revert hbw; cases bw <;> cases ba₂ <;> decide
                  dsimp only [Sum.elim] at hlb
                  rw [hbw', hxa₂] at hlb; cases ba₂ <;> simp at hlb
              · exact absurd hl (hD₂_nodet a bw ha1 ha2)
          | inr k =>
            have hk_eq : k = u₁ :=
              mem_singleton.1 (hu₁_eq ▸ mem_filter.2 ⟨mem_univ k, by cases bw <;> simp [hl]⟩)
            subst hk_eq
            have hbw : bw = pol := by
              by_contra hne_pol
              have hbw' : bw = !pol := by revert hne_pol; cases bw <;> cases pol <;> decide
              rw [hbw'] at hl; exact hClean.notMem_negate hD₂F hpolD₂ hl
            rw [hbw] at hlb
            have hyu₁ : y k = pol := hlb
            simp only [L, Literal.eval, hyu₁]
            revert h1; cases x' a₁' <;> cases ba₁ <;> cases pol <;> decide
      have hD₂'_det : (Sum.inl L.1, !(if pol then L.2 else !L.2)) ∈ restrictDetClause a₂ D₂ := by
        have hpol_simp : (!(if pol then L.2 else !L.2)) = ba₁ := by
          simp only [L]; cases pol <;> cases ba₁ <;> rfl
        rw [hpol_simp]
        exact mem_restrictDetClause_inl hne ha₁D₂
      have hcard1_drop : F₁.card + 2 ≤ F.card := by
        have h1 := card_assignDet_add_litCount_le F a₂ ba₂
        have h2 := hdet_eq2 a₂ ba₂
        dsimp only [F₁]; omega
      have hcard2_drop : (substAuxLit F₁ u₁ L).card + 1 ≤ F₁.card :=
        card_substAuxLit_add_one_le (mem_assignDet_of_notMem hD₂F hna₂D₂)
          (mem_restrictDetClause_inr hpolD₂) hD₂'_det
      exact hstep1 (b ^^ ba₂) (s - 1) (substAuxLit F₁ u₁ L) (isClean_substAuxLit F₁ u₁ L)
        (encodesCS_substAuxLit (encodesCS_assignDet hEnc a₂ ba₂) u₁ L hF₁_forced) (by omega)
    by_cases h3a_2 : (auxVarsOf C₂).card = 1
    · exact hsubcase_3a i j bi bj C₂ hij hC₂F hiC₂ hC₂_no_lj hC₂_no_other_det hforced_C₂ h3a_2
    by_cases h3a_3 : (auxVarsOf C₃).card = 1
    · exact hsubcase_3a j i bj bi C₃ hij.symm hC₃F hjC₃ hC₃_no_li hC₃_no_other_det'
        (fun x y hs hxj hxi => hforced_C₃ x y hs hxi hxj) h3a_3
    -- SUBCASE 3(b): Both `C₂` and `C₃` contain at least 2 auxiliary variables.
    have hC₂_ge2 : 2 ≤ (auxVarsOf C₂).card := by
      have : 1 ≤ (auxVarsOf C₂).card := card_pos.2 hC₂_aux_ne; omega
    have hC₃_ge2 : 2 ≤ (auxVarsOf C₃).card := by
      have : 1 ≤ (auxVarsOf C₃).card := card_pos.2 hC₃_aux_ne; omega
    let Y : Finset (Fin s) := auxVarsOf C₂ ∪ auxVarsOf C₃
    have hY_pol : ∀ u ∈ Y, ∃ pol : Bool,
        ((Sum.inr u, pol) ∈ C₂ ∨ (Sum.inr u, pol) ∈ C₃) ∧
        (∀ x y, F.Sat (Sum.elim x y) → x i = bi → x j = bj → y u = !pol) := by
      intro u hu
      rcases mem_union.1 hu with h2 | h3
      · rcases (mem_filter.1 h2).2 with ht | hf
        · exact ⟨true, Or.inl ht, fun x y hs hxi hxj => hforced_C₂ x y hs hxi hxj u true ht⟩
        · exact ⟨false, Or.inl hf, fun x y hs hxi hxj => hforced_C₂ x y hs hxi hxj u false hf⟩
      · rcases (mem_filter.1 h3).2 with ht | hf
        · exact ⟨true, Or.inr ht, fun x y hs hxi hxj => hforced_C₃ x y hs hxi hxj u true ht⟩
        · exact ⟨false, Or.inr hf, fun x y hs hxi hxj => hforced_C₃ x y hs hxi hxj u false hf⟩
    choose! pol hpol_mem hpol_forc using hY_pol
    have hY_not_neg : ∀ u ∈ Y, (Sum.inr u, !pol u) ∉ C₂ ∧ (Sum.inr u, !pol u) ∉ C₃ := by
      intro u hu
      obtain ⟨x₀, y₀, hsat₀, hxi₀, hxj₀⟩ := hex_both
      have hy₀ : y₀ u = !pol u := hpol_forc u hu x₀ y₀ hsat₀ hxi₀ hxj₀
      constructor
      · intro hmem
        have hcontra := hforced_C₂ x₀ y₀ hsat₀ hxi₀ hxj₀ u (!pol u) hmem
        rw [hy₀] at hcontra; cases pol u <;> simp at hcontra
      · intro hmem
        have hcontra := hforced_C₃ x₀ y₀ hsat₀ hxi₀ hxj₀ u (!pol u) hmem
        rw [hy₀] at hcontra; cases pol u <;> simp at hcontra
    -- Assign `x i ↦ bi` (giving `F_i`), then `x j ↦ bj` (giving `F_ij` on `Fin (n - 2)`).
    let j₁ : Fin (n - 1) := dropFinEquiv i ⟨j, hij.symm⟩
    let F_i := assignDet F i bi
    let F_ij : ClauseSet (Fin (n - 2) ⊕ Fin s) :=
      relabelCS (Equiv.sumCongr (finCongr (by omega)) (Equiv.refl _)) (assignDet F_i j₁ bj)
    have hF_ij_clean : IsClean F_ij :=
      isClean_relabelCS _ (isClean_assignDet (isClean_assignDet hClean i bi) j₁ bj)
    have hF_ij_card_eq : F_ij.card = (assignDet F_i j₁ bj).card := relabelCS_card _ _
    have hF_ij_enc : EncodesCS F_ij (fun x'' => ((b ^^ bi) ^^ bj) ^^ parity (n - 2) x'') := by
      have h1 := encodesCS_assignDet (encodesCS_assignDet hEnc i bi) j₁ bj
      rw [encodesCS_iff]
      intro x''
      let eN : Fin (n - 1 - 1) ≃ Fin (n - 2) := finCongr (by omega)
      have hpar_eq : parity (n - 2) x'' = parity (n - 1 - 1) (x'' ∘ eN) := by
        change parityOn univ x'' = parityOn univ (x'' ∘ eN)
        rw [parityOn_eq_sum, parityOn_eq_sum]
        exact (Fintype.sum_equiv eN _ _ fun _ => rfl).symm
      rw [hpar_eq, encodesCS_iff.1 h1 (x'' ∘ eN)]
      refine exists_congr fun y => ?_
      rw [sat_relabelCS_iff]
      have hcomp : Sum.elim x'' y ∘ Equiv.sumCongr eN (Equiv.refl _) = Sum.elim (x'' ∘ eN) y := by
        funext w; cases w <;> rfl
      rw [hcomp]
    have hF_ij_forced : ∀ u ∈ Y, ∀ (x'' : BitString (n - 2)) (y : BitString s),
        F_ij.Sat (Sum.elim x'' y) → y u = !pol u := by
      intro u hu x'' y hsat''
      let eN : Fin (n - 1 - 1) ≃ Fin (n - 2) := finCongr (by omega)
      have hsat_raw : (assignDet F_i j₁ bj).Sat (Sum.elim (x'' ∘ eN) y) := by
        have h := (sat_relabelCS_iff _ _ _).1 hsat''
        have hcomp : Sum.elim x'' y ∘ Equiv.sumCongr eN (Equiv.refl _) = Sum.elim (x'' ∘ eN) y := by
          funext w; cases w <;> rfl
        rwa [hcomp] at h
      have hsat' := (sat_assignDet_iff F_i j₁ bj (x'' ∘ eN) y).1 hsat_raw
      have hsatF := (sat_assignDet_iff F i bi _ y).1 hsat'
      exact hpol_forc u hu _ y hsatF (by simp) (by simp [hij.symm, j₁])
    have hF_ij_ex : ∃ (x'' : BitString (n - 2)) (y : BitString s), F_ij.Sat (Sum.elim x'' y) := by
      obtain ⟨x'', -, hpar⟩ := exists_shifted_parity_agree_on ((b ^^ bi) ^^ bj)
        (∅ : Finset (Fin (n - 2))) (by rw [card_empty]; omega) (fun _ => false)
      obtain ⟨y, hy⟩ := (encodesCS_iff.1 hF_ij_enc x'').1 hpar
      exact ⟨x'', y, hy⟩
    have hF_ij_drop3 : F_ij.card + 3 ≤ F.card := by
      have h1 : F_i.card + 2 ≤ F.card := by
        have ha := card_assignDet_add_litCount_le F i bi
        have hb := hdet_eq2 i bi
        dsimp only [F_i]; omega
      have hlc3 : 1 ≤ litCount F_i (Sum.inl j₁, bj) :=
        litCount_pos_iff.2 ⟨restrictDetClause i C₃, mem_assignDet_of_notMem hC₃F hC₃_no_li,
          mem_restrictDetClause_inl hij.symm hjC₃⟩
      have h2 := card_assignDet_add_litCount_le F_i j₁ bj
      omega
    have hY_ge2 : 2 ≤ Y.card := hC₂_ge2.trans (card_le_card subset_union_left)
    by_cases hY3 : 3 ≤ Y.card
    · -- SUBCASE 3(b)(ii): `|Y| ≥ 3`. Apply `forced_aux_eliminates_clause` three times sequentially!
      obtain ⟨u₁, hu₁Y, u₂, hu₂Y, u₃, hu₃Y, h12, h13, h23⟩ :
          ∃ u₁ ∈ Y, ∃ u₂ ∈ Y, ∃ u₃ ∈ Y, u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by
        obtain ⟨u₁, hu₁⟩ := card_pos.1 (by omega : 0 < Y.card)
        have hY1 : 2 ≤ (Y.erase u₁).card := by rw [card_erase_of_mem hu₁]; omega
        obtain ⟨u₂, hu₂⟩ := card_pos.1 (by omega : 0 < (Y.erase u₁).card)
        have hY2 : 1 ≤ ((Y.erase u₁).erase u₂).card := by rw [card_erase_of_mem hu₂]; omega
        obtain ⟨u₃, hu₃⟩ := card_pos.1 hY2
        obtain ⟨h21, hu₂Y⟩ := mem_erase.1 hu₂
        obtain ⟨h32, hu₃'⟩ := mem_erase.1 hu₃
        obtain ⟨h31, hu₃Y⟩ := mem_erase.1 hu₃'
        exact ⟨u₁, hu₁, u₂, hu₂Y, u₃, hu₃Y, h21.symm, h31.symm, h32.symm⟩
      -- Step 1 (`u₁`)
      have hdrop1 := forced_aux_eliminates_clause hF_ij_ex u₁ (!pol u₁) (hF_ij_forced u₁ hu₁Y)
      let G₁ := assignAux F_ij u₁ (!pol u₁)
      have hG₁_clean := isClean_assignAux hF_ij_clean u₁ (!pol u₁)
      have hG₁_enc := encodesCS_assignAux_of_forced hF_ij_enc u₁ (!pol u₁) (hF_ij_forced u₁ hu₁Y)
      have hG₁_card : G₁.card + 1 ≤ F_ij.card := by
        have := card_assignAux_add_litCount_le F_ij u₁ (!pol u₁); dsimp only [G₁]; omega
      let u₂' : Fin (s - 1) := dropFinEquiv u₁ ⟨u₂, h12.symm⟩
      let u₃' : Fin (s - 1) := dropFinEquiv u₁ ⟨u₃, h13.symm⟩
      have h23' : u₂' ≠ u₃' := fun h => h23 (congrArg Subtype.val ((dropFinEquiv u₁).injective h))
      have hG₁_forced2 : ∀ x'' y', G₁.Sat (Sum.elim x'' y') → y' u₂' = !pol u₂ := by
        intro x'' y' hs
        obtain ⟨y, -, hyu, hsatF⟩ := (sat_assignAux_iff F_ij u₁ (!pol u₁) x'' y').1 hs
        rw [← hyu u₂ h12.symm]; exact hF_ij_forced u₂ hu₂Y x'' y hsatF
      have hG₁_forced3 : ∀ x'' y', G₁.Sat (Sum.elim x'' y') → y' u₃' = !pol u₃ := by
        intro x'' y' hs
        obtain ⟨y, -, hyu, hsatF⟩ := (sat_assignAux_iff F_ij u₁ (!pol u₁) x'' y').1 hs
        rw [← hyu u₃ h13.symm]; exact hF_ij_forced u₃ hu₃Y x'' y hsatF
      have hG₁_ex : ∃ x'' y', G₁.Sat (Sum.elim x'' y') := by
        obtain ⟨x'', y, hy⟩ := hF_ij_ex
        obtain ⟨y', hy'⟩ :=
          (encodesCS_iff.1 hG₁_enc x'').1 ((encodesCS_iff.1 hF_ij_enc x'').2 ⟨y, hy⟩)
        exact ⟨x'', y', hy'⟩
      -- Step 2 (`u₂'`)
      have hdrop2 := forced_aux_eliminates_clause hG₁_ex u₂' (!pol u₂) hG₁_forced2
      let G₂ := assignAux G₁ u₂' (!pol u₂)
      have hG₂_clean := isClean_assignAux hG₁_clean u₂' (!pol u₂)
      have hG₂_enc := encodesCS_assignAux_of_forced hG₁_enc u₂' (!pol u₂) hG₁_forced2
      have hG₂_card : G₂.card + 1 ≤ G₁.card := by
        have := card_assignAux_add_litCount_le G₁ u₂' (!pol u₂); dsimp only [G₂]; omega
      let u₃'' : Fin (s - 1 - 1) := dropFinEquiv u₂' ⟨u₃', h23'.symm⟩
      have hG₂_forced3 : ∀ x'' y'', G₂.Sat (Sum.elim x'' y'') → y'' u₃'' = !pol u₃ := by
        intro x'' y'' hs
        obtain ⟨y', -, hyu, hsatG₁⟩ := (sat_assignAux_iff G₁ u₂' (!pol u₂) x'' y'').1 hs
        rw [← hyu u₃' h23'.symm]; exact hG₁_forced3 x'' y' hsatG₁
      have hG₂_ex : ∃ x'' y'', G₂.Sat (Sum.elim x'' y'') := by
        obtain ⟨x'', y', hy'⟩ := hG₁_ex
        obtain ⟨y'', hy''⟩ :=
          (encodesCS_iff.1 hG₂_enc x'').1 ((encodesCS_iff.1 hG₁_enc x'').2 ⟨y', hy'⟩)
        exact ⟨x'', y'', hy''⟩
      -- Step 3 (`u₃''`)
      have hdrop3 := forced_aux_eliminates_clause hG₂_ex u₃'' (!pol u₃) hG₂_forced3
      let G₃ := assignAux G₂ u₃'' (!pol u₃)
      have hG₃_card : G₃.card + 1 ≤ G₂.card := by
        have := card_assignAux_add_litCount_le G₂ u₃'' (!pol u₃); dsimp only [G₃]; omega
      exact hstep2 ((b ^^ bi) ^^ bj) (s - 1 - 1 - 1) G₃ (isClean_assignAux hG₂_clean u₃'' (!pol u₃))
        (encodesCS_assignAux_of_forced hG₂_enc u₃'' (!pol u₃) hG₂_forced3) (by omega)
    -- SUBCASE 3(b)(i): `|Y| = 2`, so `auxVarsOf C₂ = auxVarsOf C₃ = Y = {u₁, u₂}`.
    have hY_eq2 : Y.card = 2 := by omega
    have hC₂_eq_Y : auxVarsOf C₂ = Y := eq_of_subset_of_card_le subset_union_left (by omega)
    have hC₃_eq_Y : auxVarsOf C₃ = Y := eq_of_subset_of_card_le subset_union_right (by omega)
    obtain ⟨u₁, u₂, hu₁₂, hY_pair⟩ := card_eq_two.1 hY_eq2
    have hu₁Y : u₁ ∈ Y := hY_pair ▸ mem_insert_self u₁ {u₂}
    have hu₂Y : u₂ ∈ Y := hY_pair ▸ mem_insert_of_mem (mem_singleton_self u₂)
    have hu_in_C₂ : ∀ u ∈ Y, (Sum.inr u, pol u) ∈ C₂ := by
      intro u hu
      rcases (mem_filter.1 (hC₂_eq_Y.symm ▸ hu)).2 with ht | hf
      · cases hpu : pol u
        · exact absurd ht (by simpa [hpu] using (hY_not_neg u hu).1)
        · exact ht
      · cases hpu : pol u
        · exact hf
        · exact absurd hf (by simpa [hpu] using (hY_not_neg u hu).1)
    have hu_in_C₃ : ∀ u ∈ Y, (Sum.inr u, pol u) ∈ C₃ := by
      intro u hu
      rcases (mem_filter.1 (hC₃_eq_Y.symm ▸ hu)).2 with ht | hf
      · cases hpu : pol u
        · exact absurd ht (by simpa [hpu] using (hY_not_neg u hu).2)
        · exact ht
      · cases hpu : pol u
        · exact hf
        · exact absurd hf (by simpa [hpu] using (hY_not_neg u hu).2)
    -- Branch 1 of 3(b)(i): `(Sum.inr v₁, !pol v₁) ∉ C₁` for one of `v₁ ∈ {u₁, u₂}`.
    have hbranch1 : ∀ (v₁ v₂ : Fin s), v₁ ∈ Y → v₂ ∈ Y → v₁ ≠ v₂ →
        (Sum.inr v₁, !pol v₁) ∉ C₁ → 3 * n ≤ F.card + 9 := by
      intro v₁ v₂ hv₁Y hv₂Y hv₁₂ hnotC₁
      let G₁ := assignAux F_ij v₁ (!pol v₁)
      have hG₁_clean := isClean_assignAux hF_ij_clean v₁ (!pol v₁)
      have hG₁_enc := encodesCS_assignAux_of_forced hF_ij_enc v₁ (!pol v₁) (hF_ij_forced v₁ hv₁Y)
      have hG₁_drop5 : G₁.card + 5 ≤ F.card := by
        let Skeep := F.filter fun D =>
          (Sum.inl i, bi) ∉ D ∧ (Sum.inl j, bj) ∉ D ∧ (Sum.inr v₁, !pol v₁) ∉ D
        let eN : Fin (n - 1 - 1) ≃ Fin (n - 2) := finCongr (by omega)
        let proj (D : Finset (Literal (Fin n ⊕ Fin s))) :
            Finset (Literal (Fin (n - 2) ⊕ Fin s)) :=
          (restrictDetClause j₁ (restrictDetClause i D)).image
            fun l => (Equiv.sumCongr eN (Equiv.refl _) l.1, l.2)
        have hG₁_le : G₁.card ≤ Skeep.card := by
          refine (card_assignAux_le_card_filter F_ij v₁ (!pol v₁)).trans
            ((card_le_card (t := Skeep.image proj) ?_).trans card_image_le)
          intro D'' hD''
          obtain ⟨hD''_mem, hnotv₁⟩ := mem_filter.1 hD''
          obtain ⟨D₂_raw, hD₂_raw, rfl⟩ := exists_mem_of_mem_relabelCS hD''_mem
          obtain ⟨D₁_mem, hD₁_mem, hnotj₁, rfl⟩ := exists_mem_of_mem_assignDet hD₂_raw
          obtain ⟨D, hDF, hnoti, rfl⟩ := exists_mem_of_mem_assignDet hD₁_mem
          refine mem_image.2 ⟨D, mem_filter.2 ⟨hDF, hnoti, ?_, ?_⟩, rfl⟩
          · exact fun hjD => hnotj₁ (mem_restrictDetClause_inl hij.symm hjD)
          · intro hv₁D
            apply hnotv₁
            have h1 : (Sum.inr v₁, !pol v₁) ∈ restrictDetClause j₁ (restrictDetClause i D) :=
              mem_restrictDetClause_inr (mem_restrictDetClause_inr hv₁D)
            exact mem_image.2 ⟨(Sum.inr v₁, !pol v₁), h1, rfl⟩
        let Sneg := F.filter fun D => (Sum.inr v₁, !pol v₁) ∈ D
        have h3disj : Disjoint ({C₁, C₂, C₃} : ClauseSet _) Sneg := by
          refine disjoint_left.2 fun D hD hSn => ?_
          have hmem := (mem_filter.1 hSn).2
          simp only [mem_insert, mem_singleton] at hD
          rcases hD with rfl | rfl | rfl
          · exact hnotC₁ hmem
          · exact (hY_not_neg v₁ hv₁Y).1 hmem
          · exact (hY_not_neg v₁ hv₁Y).2 hmem
        have hdisj_keep : Disjoint Skeep ({C₁, C₂, C₃} ∪ Sneg) := by
          refine disjoint_left.2 fun D hSk hU => ?_
          obtain ⟨-, hni, hnj, hnv⟩ := mem_filter.1 hSk
          rcases mem_union.1 hU with h3 | hSn
          · simp only [mem_insert, mem_singleton] at h3
            rcases h3 with rfl | rfl | rfl
            · exact hni hiC₁
            · exact hni hiC₂
            · exact hnj hjC₃
          · exact hnv (mem_filter.1 hSn).2
        have hsubF : Skeep ∪ ({C₁, C₂, C₃} ∪ Sneg) ⊆ F := by
          intro D hD
          rcases mem_union.1 hD with hSk | hU
          · exact (mem_filter.1 hSk).1
          · rcases mem_union.1 hU with h3 | hSn
            · simp only [mem_insert, mem_singleton] at h3
              rcases h3 with rfl | rfl | rfl <;> assumption
            · exact (mem_filter.1 hSn).1
        have h3card : ({C₁, C₂, C₃} : ClauseSet _).card = 3 := by
          rw [card_insert_of_notMem (by simp [hC₂ne₁.symm, hC₃ne₁.symm]),
            card_insert_of_notMem (by simp [hC₂ne₃]), card_singleton]
        have hSneg_ge2 : 2 ≤ Sneg.card := by
          simpa [litCount_eq_card_filter] using haux_ge2 v₁ (!pol v₁)
        have htot := card_le_card hsubF
        rw [card_union_of_disjoint hdisj_keep, card_union_of_disjoint h3disj, h3card] at htot
        omega
      let v₂' : Fin (s - 1) := dropFinEquiv v₁ ⟨v₂, hv₁₂.symm⟩
      have hG₁_forced2 : ∀ x'' y', G₁.Sat (Sum.elim x'' y') → y' v₂' = !pol v₂ := by
        intro x'' y' hs
        obtain ⟨y, -, hyu, hsatF⟩ := (sat_assignAux_iff F_ij v₁ (!pol v₁) x'' y').1 hs
        rw [← hyu v₂ hv₁₂.symm]; exact hF_ij_forced v₂ hv₂Y x'' y hsatF
      have hG₁_ex : ∃ x'' y', G₁.Sat (Sum.elim x'' y') := by
        obtain ⟨x'', y, hy⟩ := hF_ij_ex
        obtain ⟨y', hy'⟩ :=
          (encodesCS_iff.1 hG₁_enc x'').1 ((encodesCS_iff.1 hF_ij_enc x'').2 ⟨y, hy⟩)
        exact ⟨x'', y', hy'⟩
      have hdrop2 := forced_aux_eliminates_clause hG₁_ex v₂' (!pol v₂) hG₁_forced2
      let G₂ := assignAux G₁ v₂' (!pol v₂)
      have hG₂_card : G₂.card + 1 ≤ G₁.card := by
        have := card_assignAux_add_litCount_le G₁ v₂' (!pol v₂); dsimp only [G₂]; omega
      exact hstep2 ((b ^^ bi) ^^ bj) (s - 1 - 1) G₂ (isClean_assignAux hG₁_clean v₂' (!pol v₂))
        (encodesCS_assignAux_of_forced hG₁_enc v₂' (!pol v₂) hG₁_forced2) (by omega)
    by_cases hnot1 : (Sum.inr u₁, !pol u₁) ∉ C₁
    · exact hbranch1 u₁ u₂ hu₁Y hu₂Y hu₁₂ hnot1
    by_cases hnot2 : (Sum.inr u₂, !pol u₂) ∉ C₁
    · exact hbranch1 u₂ u₁ hu₂Y hu₁Y hu₁₂.symm hnot2
    push Not at hnot1 hnot2
    -- Branch 2 of 3(b)(i): BOTH `(Sum.inr u₁, !pol u₁) ∈ C₁` and `(Sum.inr u₂, !pol u₂) ∈ C₁`.
    -- In every solution `(x', y)` of `F_i`, `y u₁ = Literal.eval x' L`, so substituting `u₁ ↦ L`
    -- makes `restrictDetClause i C₃` tautological and eliminates 1 more clause (total `≥ 3`)!
    let L : Literal (Fin (n - 1)) := (j₁, if pol u₁ then !bj else bj)
    have hF_i_forced : ∀ (x' : BitString (n - 1)) (y : BitString s),
        F_i.Sat (Sum.elim x' y) → y u₁ = Literal.eval x' L := by
      intro x' y hsat'
      let x : BitString n := fun a => if h : a = i then bi else x' (dropFinEquiv i ⟨a, h⟩)
      have hsatF : F.Sat (Sum.elim x y) := (sat_assignDet_iff F i bi x' y).1 hsat'
      have hxi : x i = bi := by simp [x]
      have hxj : x j = x' j₁ := by simp [x, hij.symm, j₁]
      by_cases h1 : x' j₁ = bj
      · have hyu₁ : y u₁ = !pol u₁ := hpol_forc u₁ hu₁Y x y hsatF hxi (hxj.trans h1)
        simp only [L, Literal.eval, h1, hyu₁]; cases pol u₁ <;> cases bj <;> rfl
      · have hxj_neg : x j = !bj := by
          rw [hxj]; revert h1; cases x' j₁ <;> cases bj <;> decide
        obtain ⟨D, hDF, hDi, hDother⟩ := exists_critical_det hClean hEnc hsatF i
        rw [hxi] at hDi
        rcases hi_only D hDF hDi with rfl | rfl
        · have hne : y u₁ ≠ !pol u₁ := hDother (Sum.inr u₁, !pol u₁) hnot1 (by simp)
          have hyu₁ : y u₁ = pol u₁ := by revert hne; cases y u₁ <;> cases pol u₁ <;> decide
          simp only [L, Literal.eval, hyu₁]
          revert h1; cases x' j₁ <;> cases bj <;> cases pol u₁ <;> decide
        · have hyu₁ : y u₁ ≠ pol u₁ := hDother (Sum.inr u₁, pol u₁) (hu_in_C₂ u₁ hu₁Y) (by simp)
          have hyu₂ : y u₂ ≠ pol u₂ := hDother (Sum.inr u₂, pol u₂) (hu_in_C₂ u₂ hu₂Y) (by simp)
          obtain ⟨⟨w, bw⟩, hl, hlb⟩ := hsatF C₃ hC₃F
          exfalso
          cases w with
          | inl a =>
            by_cases haj : a = j
            · subst haj
              by_cases hbw : bw = bj
              · dsimp only [Sum.elim] at hlb
                rw [hbw, hxj_neg] at hlb; cases bj <;> simp at hlb
              · have hbw' : bw = !bj := by revert hbw; cases bw <;> cases bj <;> decide
                rw [hbw'] at hl; exact hClean.notMem_negate hC₃F hjC₃ hl
            · by_cases hai : a = i
              · subst hai
                by_cases hbw : bw = bi
                · rw [hbw] at hl; exact hC₃_no_li hl
                · have hbw' : bw = !bi := by revert hbw; cases bw <;> cases bi <;> decide
                  dsimp only [Sum.elim] at hlb
                  rw [hbw', hxi] at hlb; cases bi <;> simp at hlb
              · exact hC₃_no_other_det a bw hai haj hl
          | inr u =>
            have hu_in : u ∈ Y := hC₃_eq_Y ▸ mem_filter.2 ⟨mem_univ u, by cases bw <;> simp [hl]⟩
            have hbw : bw = pol u := by
              by_contra hne_pol
              have hbw' : bw = !pol u := by revert hne_pol; cases bw <;> cases pol u <;> decide
              rw [hbw'] at hl; exact (hY_not_neg u hu_in).2 hl
            rw [hbw] at hlb
            rw [hY_pair, mem_insert, mem_singleton] at hu_in
            rcases hu_in with rfl | rfl
            · exact hyu₁ hlb
            · exact hyu₂ hlb
    have hC₃'_det : (Sum.inl L.1, !(if pol u₁ then L.2 else !L.2)) ∈ restrictDetClause i C₃ := by
      have hpol_simp : (!(if pol u₁ then L.2 else !L.2)) = bj := by
        dsimp only [L]; cases pol u₁ <;> cases bj <;> rfl
      rw [hpol_simp]
      exact mem_restrictDetClause_inl hij.symm hjC₃
    have hF_i_drop : F_i.card + 2 ≤ F.card := by
      have ha := card_assignDet_add_litCount_le F i bi
      have hb := hdet_eq2 i bi
      dsimp only [F_i]; omega
    have hF_sub_drop : (substAuxLit F_i u₁ L).card + 1 ≤ F_i.card :=
      card_substAuxLit_add_one_le (mem_assignDet_of_notMem hC₃F hC₃_no_li)
        (mem_restrictDetClause_inr (hu_in_C₃ u₁ hu₁Y)) hC₃'_det
    exact hstep1 (b ^^ bi) (s - 1) (substAuxLit F_i u₁ L) (isClean_substAuxLit F_i u₁ L)
      (encodesCS_substAuxLit (encodesCS_assignDet hEnc i bi) u₁ L hF_i_forced) (by omega)

/-! ### Public Theorem 1(3) (`eq:m`) -/

/-- Theorem 1(3) (`eq:m`, `parity_cnf_encodings.tex:153-156, 632-741`), natural-number form:
every CNF encoding of `PAR_n` (with any number `s` of auxiliary variables) satisfies
`3 * n ≤ φ.length + 9`. -/
theorem parity_encoding_size_linear_lower {n s : ℕ} {φ : CNF (Fin n ⊕ Fin s)}
    (hEnc : Encodes φ (parity n)) : 3 * n ≤ φ.length + 9 := by
  have hEnc' : EncodesCS (cleanCS φ.toClauseSet) (fun x => false ^^ parity n x) := by
    have h := encodesCS_clean_toClauseSet hEnc
    simpa only [Bool.false_xor] using h
  have hcard := clean_parity_encoding_card_lower n false s (cleanCS φ.toClauseSet)
    (isClean_cleanCS _) hEnc'
  have hle := card_clean_toClauseSet_le φ
  omega

/-- Theorem 1(3) (`eq:m`, `parity_cnf_encodings.tex:153-156, 632-741`), integer form:
every CNF encoding of `PAR_n` has at least `3 * n - 9` clauses. -/
theorem parity_encoding_size_linear_lower_int {n s : ℕ} {φ : CNF (Fin n ⊕ Fin s)}
    (hEnc : Encodes φ (parity n)) : (3 : ℤ) * (n : ℤ) - 9 ≤ (φ.length : ℤ) := by
  have h := parity_encoding_size_linear_lower hEnc
  omega

end Papers.arxiv_2203_01082
