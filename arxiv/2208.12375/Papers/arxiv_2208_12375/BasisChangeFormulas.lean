module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Galvin, Yufei Zhang, "Totally
   non-negativity of a family of change-of-basis matrices", arXiv:2208.12375,
   https://arxiv.org/abs/2208.12375, DOI: https://doi.org/10.1016/j.laa.2023.07.009. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Papers.arxiv_2208_12375.BasisChange

import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Explicit Subset-Product and Symmetric-Polynomial Formulas for Change-of-Basis Matrices

This module proves the two explicit non-recursive formulas for `basisChangeMatrix R a e m k`
(Remarks 2 and 3 of Section 1 of Galvin and Zhang, `main.tex`) and
records concrete `n = 2` sanity checks.

## Main declarations

- `Papers.arxiv_2208_12375.orderEmbOfFin_sub_le`,
  `Papers.arxiv_2208_12375.basisChangeMatrix_eq_sum_powersetCard`:
  explicit subset-product expansion of $M_{\mathbf{e} \to \mathbf{a}}(m, k)$ for
  $k \le m$.
- `Papers.arxiv_2208_12375.basisChangeMatrix_eq_sum_hsymm_mul_esymm`:
  explicit symmetric-polynomial expansion of $M_{\mathbf{e} \to \mathbf{a}}(m, k)$ in
  terms of `MvPolynomial.hsymm` and `MvPolynomial.esymm`.
- `Papers.arxiv_2208_12375.basisChangeMatrix_finTwo_entries`,
  `Papers.arxiv_2208_12375.basisChangeMatrix_example_finTwo`:
  concrete `n = 2` sanity checks over arbitrary commutative rings and integers.

## Source correspondence

Source file: `main.tex`, Section 1:

- Remark 2 explicit subset-product formula (`main.tex:246-249`):
  `basisChangeMatrix_eq_sum_powersetCard`.
- Remark 3 explicit symmetric-polynomial formula (`main.tex:251-254`):
  `basisChangeMatrix_eq_sum_hsymm_mul_esymm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_12375

open Finset Module Polynomial
open scoped Polynomial

section RemarkTwo

variable {R : Type*} [CommRing R] {n : ℕ}

private lemma le_orderEmbOfFin_val {N r : ℕ} {S : Finset (Fin N)} (hS : S.card = r)
    (i : Fin r) : i.1 ≤ (S.orderEmbOfFin hS i).1 := by
  induction hi : i.1 generalizing i with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    let i' : Fin r := ⟨d, by omega⟩
    have hlt : i' < i := by simp [Fin.lt_def, i', hi]
    have hmono := (S.orderEmbOfFin hS).strictMono hlt
    have hih := ih i' rfl
    omega

private lemma orderEmbOfFin_add_sub_le {N r : ℕ} {S : Finset (Fin N)} (hS : S.card = r)
    {i j : Fin r} (hij : i ≤ j) :
    (S.orderEmbOfFin hS i).1 + (j.1 - i.1) ≤ (S.orderEmbOfFin hS j).1 := by
  induction hd : j.1 - i.1 generalizing j with
  | zero =>
    have hij_eq : i = j := Fin.ext (by omega)
    subst hij_eq
    simp
  | succ d ih =>
    let j' : Fin r := ⟨i.1 + d, by omega⟩
    have hij' : i ≤ j' := by simp [Fin.le_def, j']
    have hj'j : j' < j := by simp [Fin.lt_def, j']; omega
    have hih := ih hij' (by simp [j'])
    have hmono := (S.orderEmbOfFin hS).strictMono hj'j
    omega

/-- Upper bound `(S.orderEmbOfFin hS i).1 - i.1 ≤ N - r` for any order embedding of a
cardinality-`r` subset of `Fin N`. -/
theorem orderEmbOfFin_sub_le {N r : ℕ} {S : Finset (Fin N)} (hS : S.card = r)
    (i : Fin r) : (S.orderEmbOfFin hS i).1 - i.1 ≤ N - r := by
  have hi_lt : i.1 < r := i.2
  let jlast : Fin r := ⟨r - 1, by omega⟩
  have hij : i ≤ jlast := by simp [Fin.le_def, jlast]; omega
  have hadd := orderEmbOfFin_add_sub_le hS hij
  simp only [jlast] at hadd
  have hjlast : (S.orderEmbOfFin hS jlast).1 < N := (S.orderEmbOfFin hS jlast).2
  have hcard : r ≤ N := by
    rw [← hS]
    exact (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
  have hle_i := le_orderEmbOfFin_val hS i
  omega

/-- Explicit subset-product formula for `basisChangeMatrix R a e m k` when `k ≤ m`. -/
theorem basisChangeMatrix_eq_sum_powersetCard (a e : Fin n → R) {m k : Fin (n + 1)}
    (hkm : k ≤ m) :
    basisChangeMatrix R a e m k =
      ∑ S : {S : Finset (Fin m.1) // S.card = m.1 - k.1},
        ∏ i : Fin (m.1 - k.1),
          (a ⟨((S.1.orderEmbOfFin S.2) i).1 - i.1,
              lt_of_le_of_lt (orderEmbOfFin_sub_le S.2 i) (by have := i.2; have := m.2; omega)⟩ -
            e ⟨((S.1.orderEmbOfFin S.2) i).1,
              lt_of_lt_of_le ((S.1.orderEmbOfFin S.2) i).2 (Nat.le_of_lt_succ m.2)⟩) := by
  refine Fin.induction ?_ ?_ m k hkm
  · intro k hk
    have hk0 : k = 0 := Fin.le_zero_iff.mp hk
    subst hk0
    rw [basisChangeMatrix_zero_zero]
    let e₀ : {S : Finset (Fin (0 : Fin (n + 1)).1) //
        S.card = (0 : Fin (n + 1)).1 - (0 : Fin (n + 1)).1} :=
      ⟨∅, Finset.card_empty.trans (by simp)⟩
    refine Eq.trans ?_ (Finset.sum_eq_single e₀ ?_ ?_).symm
    · exact (Finset.prod_eq_one fun i _ ↦ absurd i.2 (by simp)).symm
    · intro S _ hS
      exfalso
      exact hS (Subtype.ext (Finset.card_eq_zero.mp (by simpa using S.2)))
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · intro m ih k hk
    by_cases hk0 : k = 0
    · subst hk0
      have hm0 : 0 < m.succ.1 := by simp
      rw [basisChangeMatrix_col_zero_of_pos a e hm0]
      let u₀ : {S : Finset (Fin m.succ.1) // S.card = m.succ.1 - (0 : Fin (n + 1)).1} :=
        ⟨Finset.univ, by simp⟩
      refine Eq.trans ?_ (Finset.sum_eq_single u₀ ?_ ?_).symm
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hord : ⇑((Finset.univ : Finset (Fin m.succ.1)).orderEmbOfFin u₀.2) =
            fun j : Fin (m.succ.1 - (0 : Fin (n + 1)).1) ↦
              (⟨j.1, by have hj := j.2; simp only [Fin.val_zero, tsub_zero] at hj; exact hj⟩ :
                Fin m.succ.1) :=
          (Finset.orderEmbOfFin_unique u₀.2 (fun x ↦ Finset.mem_univ _) (fun _ _ h ↦ h)).symm
        have hi := congrArg Fin.val (congrFun hord i)
        change a ⟨0, _⟩ - e ⟨i.1, _⟩ =
          a ⟨(u₀.1.orderEmbOfFin u₀.2 i).1 - i.1, _⟩ -
            e ⟨(u₀.1.orderEmbOfFin u₀.2 i).1, _⟩
        dsimp only [u₀]
        congr 1
        · exact congrArg a (Fin.ext (by simp only [hi]; simp))
        · exact congrArg e (Fin.ext (by simp only [hi]))
      · intro S _ hS
        exfalso
        exact hS (Subtype.ext (Finset.eq_univ_of_card S.1 (by simpa using S.2)))
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · obtain ⟨k₀, rfl⟩ := Fin.exists_succ_eq.mpr hk0
      have hk₀m : k₀.castSucc ≤ m.castSucc := Fin.succ_le_succ_iff.mp hk
      rcases eq_or_lt_of_le hk₀m with hEq | hLt
      · have hmk : m = k₀ := Fin.castSucc_inj.mp hEq.symm
        subst hmk
        rw [basisChangeMatrix_diag]
        refine Eq.trans ?_ (Finset.sum_eq_single ⟨∅, by simp⟩ ?_ ?_).symm
        · exact (Finset.prod_eq_one fun i _ ↦ absurd i.2 (by simp)).symm
        · intro S _ hS
          exfalso
          exact hS (Subtype.ext (Finset.card_eq_zero.mp (by simpa using S.2)))
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · have hk_lt : k₀.1 + 1 < n := by
          have : k₀.1 < m.1 := hLt
          omega
        rw [basisChangeMatrix_succ_succ_of_lt a e m k₀ hk_lt,
          ih _ (Fin.le_of_lt hLt), ih _ hLt]
        let r : ℕ := m.succ.1 - k₀.succ.1
        let r' : ℕ := m.castSucc.1 - k₀.succ.1
        have hk₀_lt_m : k₀.1 < m.1 := hLt
        have hr_pos : 0 < r := by
          simp only [r, Fin.val_succ]
          omega
        have hr_eq : r = r' + 1 := by
          simp only [r, r', Fin.val_succ, Fin.val_castSucc]
          omega
        let emb : Fin m.castSucc.1 ↪ Fin m.succ.1 :=
          ⟨fun x ↦ ⟨x.1, by
              have := x.2; simp only [Fin.val_castSucc, Fin.val_succ] at this ⊢; omega⟩,
            fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
        have hemb_ne_last : ∀ x : Fin m.castSucc.1, emb x ≠ Fin.last m.1 := by
          intro x h
          have hx := congrArg Fin.val h
          have := x.2
          simp only [emb, Function.Embedding.coeFn_mk, Fin.val_last, Fin.val_castSucc] at hx this
          omega
        have hexists_emb : ∀ x : Fin m.succ.1, x ≠ Fin.last m.1 →
            ∃ y : Fin m.castSucc.1, emb y = x := by
          intro x hne
          have hlt : x.1 < m.castSucc.1 := by
            have hx_ne : x.1 ≠ m.1 := fun h ↦ hne (Fin.ext (by simp [h]))
            have hx_lt := x.2
            simp only [Fin.val_succ, Fin.val_castSucc] at hx_lt ⊢
            omega
          exact ⟨⟨x.1, hlt⟩, Fin.ext rfl⟩
        have hemb_mono : StrictMono emb := fun _ _ h ↦ h
        conv_rhs =>
          rw [← Finset.sum_filter_add_sum_filter_not
            (Finset.univ : Finset {S : Finset (Fin m.succ.1) // S.card = r})
            (fun S ↦ Fin.last m.1 ∈ S.1), add_comm]
        congr 1
        · refine Finset.sum_bij'
            (fun S' _ ↦ ⟨S'.1.map emb,
              by rw [Finset.card_map]; simpa [r, Fin.val_succ, Fin.val_castSucc] using S'.2⟩)
            (fun S hS ↦ ⟨S.1.preimage emb emb.injective.injOn, ?_⟩)
            ?_ ?_ ?_ ?_ ?_
          · have hmem := (Finset.mem_filter.mp hS).2
            have himg : (S.1.preimage emb emb.injective.injOn).map emb = S.1 := by
              ext x
              simp only [Finset.mem_map, Finset.mem_preimage]
              constructor
              · rintro ⟨y, hy, rfl⟩
                exact hy
              · intro hx
                have hne : x ≠ Fin.last m.1 := fun heq ↦ hmem (heq ▸ hx)
                obtain ⟨y, rfl⟩ := hexists_emb x hne
                exact ⟨y, hx, rfl⟩
            have hcard := congrArg Finset.card himg
            rw [Finset.card_map] at hcard
            simpa [r, Fin.val_succ, Fin.val_castSucc] using hcard.trans S.2
          · intro S' _
            simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_map, true_and]
            rintro ⟨y, _, hy⟩
            exact hemb_ne_last y hy
          · intro S _
            exact Finset.mem_univ _
          · intro S' _
            ext x
            simp only [Finset.mem_preimage, Finset.mem_map]
            constructor
            · rintro ⟨y, hy, hyx⟩
              exact (emb.injective hyx) ▸ hy
            · intro hx
              exact ⟨x, hx, rfl⟩
          · intro S hS
            ext x
            have hmem := (Finset.mem_filter.mp hS).2
            simp only [Finset.mem_map, Finset.mem_preimage]
            constructor
            · rintro ⟨y, hy, rfl⟩
              exact hy
            · intro hx
              have hne : x ≠ Fin.last m.1 := fun heq ↦ hmem (heq ▸ hx)
              obtain ⟨y, rfl⟩ := hexists_emb x hne
              exact ⟨y, hx, rfl⟩
          · intro S' _
            have hr_cast : m.castSucc.1 - k₀.castSucc.1 = r := by
              simp only [r, Fin.val_succ, Fin.val_castSucc]
              omega
            have hcard_r : (S'.1.map emb).card = r := by
              rw [Finset.card_map]
              exact S'.2.trans hr_cast
            let f : Fin r → Fin m.succ.1 := fun j ↦
              emb (S'.1.orderEmbOfFin S'.2 ⟨j.1, by simp only [hr_cast]; exact j.2⟩)
            have hf : f = (S'.1.map emb).orderEmbOfFin hcard_r :=
              Finset.orderEmbOfFin_unique hcard_r
                (fun j ↦ Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem _ _ _, rfl⟩)
                (fun _ _ h ↦ hemb_mono ((S'.1.orderEmbOfFin S'.2).strictMono h))
            refine Fintype.prod_equiv (Fin.castOrderIso hr_cast).toEquiv _ _ fun i ↦ ?_
            have hi : ((S'.1.map emb).orderEmbOfFin hcard_r
                (Fin.cast hr_cast i)).1 = (S'.1.orderEmbOfFin S'.2 i).1 := by
              rw [← hf]
              rfl
            change a ⟨(S'.1.orderEmbOfFin S'.2 i).1 - i.1, _⟩ -
                e ⟨(S'.1.orderEmbOfFin S'.2 i).1, _⟩ =
              a ⟨((S'.1.map emb).orderEmbOfFin hcard_r (Fin.cast hr_cast i)).1 -
                  (Fin.cast hr_cast i).1, _⟩ -
                e ⟨((S'.1.map emb).orderEmbOfFin hcard_r (Fin.cast hr_cast i)).1, _⟩
            congr 1
            · exact congrArg a (Fin.ext (by simp [hi]))
            · exact congrArg e (Fin.ext hi.symm)
        · rw [Finset.mul_sum]
          refine Finset.sum_bij'
            (fun S' _ ↦ ⟨insert (Fin.last m.1) (S'.1.map emb), ?_⟩)
            (fun S hS ↦ ⟨(S.1.erase (Fin.last m.1)).preimage emb emb.injective.injOn, ?_⟩)
            ?_ ?_ ?_ ?_ ?_
          · have hnot : Fin.last m.1 ∉ S'.1.map emb := by
              simp only [Finset.mem_map, not_exists, not_and]
              intro y _ hy
              exact hemb_ne_last y hy
            rw [Finset.card_insert_of_notMem hnot, Finset.card_map, S'.2]
            exact hr_eq.symm
          · have hmem := (Finset.mem_filter.mp hS).2
            have himg : ((S.1.erase (Fin.last m.1)).preimage emb emb.injective.injOn).map emb =
                S.1.erase (Fin.last m.1) := by
              ext x
              simp only [Finset.mem_map, Finset.mem_preimage, Finset.mem_erase]
              constructor
              · rintro ⟨y, ⟨hne, hy⟩, rfl⟩
                exact ⟨hne, hy⟩
              · rintro ⟨hne, hx⟩
                obtain ⟨y, rfl⟩ := hexists_emb x hne
                exact ⟨y, ⟨hne, hx⟩, rfl⟩
            have hcard := congrArg Finset.card himg
            rw [Finset.card_map, Finset.card_erase_of_mem hmem, S.2] at hcard
            rw [hcard]
            omega
          · intro S' _
            simp
          · intro S _
            exact Finset.mem_univ _
          · intro S' _
            ext x
            simp only [Finset.mem_preimage, Finset.mem_erase, Finset.mem_insert, Finset.mem_map]
            constructor
            · rintro ⟨hne, hmem⟩
              rcases hmem with hlast | ⟨y, hy, hyx⟩
              · exact absurd hlast hne
              · exact (emb.injective hyx) ▸ hy
            · intro hx
              exact ⟨hemb_ne_last x, Or.inr ⟨x, hx, rfl⟩⟩
          · intro S hS
            ext x
            have hmem := (Finset.mem_filter.mp hS).2
            simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage, Finset.mem_erase]
            constructor
            · rintro (rfl | ⟨y, ⟨_, hy⟩, rfl⟩)
              · exact hmem
              · exact hy
            · intro hx
              by_cases hlast : x = Fin.last m.1
              · exact Or.inl hlast
              · obtain ⟨y, rfl⟩ := hexists_emb x hlast
                exact Or.inr ⟨y, ⟨hlast, hx⟩, rfl⟩
          · intro S' _
            let T : Finset (Fin m.succ.1) := insert (Fin.last m.1) (S'.1.map emb)
            have hnot : Fin.last m.1 ∉ S'.1.map emb := by
              simp only [Finset.mem_map, not_exists, not_and]
              intro y _ hy
              exact hemb_ne_last y hy
            have hTcard : T.card = r := by
              rw [Finset.card_insert_of_notMem hnot, Finset.card_map, S'.2]
              exact hr_eq.symm
            have hlast_mem : Fin.last m.1 ∈ T := Finset.mem_insert_self _ _
            have hTmax : T.max' ⟨Fin.last m.1, hlast_mem⟩ = Fin.last m.1 :=
              le_antisymm (Finset.max'_le _ _ _ fun x _ ↦ Fin.le_last x)
                (Finset.le_max' _ _ hlast_mem)
            have hord_last : T.orderEmbOfFin hTcard ⟨r', by omega⟩ = Fin.last m.1 := by
              have h := Finset.orderEmbOfFin_last hTcard hr_pos
              rw [hTmax] at h
              convert h using 2
              ext
              simp [hr_eq]
            have hord_cast : ∀ i : Fin r',
                (T.orderEmbOfFin hTcard ⟨i.1, by omega⟩ : Fin m.succ.1) =
                  emb (S'.1.orderEmbOfFin S'.2 i) := by
              have hsub : T.erase (Fin.last m.1) = S'.1.map emb :=
                Finset.erase_insert hnot
              have hcard_er : (T.erase (Fin.last m.1)).card = r' := by
                rw [hsub, Finset.card_map, S'.2]
              let f : Fin r' → Fin m.succ.1 := fun i ↦ T.orderEmbOfFin hTcard ⟨i.1, by omega⟩
              let g : Fin r' → Fin m.succ.1 := fun i ↦ emb (S'.1.orderEmbOfFin S'.2 i)
              have hf : f = (T.erase (Fin.last m.1)).orderEmbOfFin hcard_er := by
                refine Finset.orderEmbOfFin_unique hcard_er (fun i ↦ ?_) ?_
                · refine Finset.mem_erase.mpr ⟨?_, Finset.orderEmbOfFin_mem _ _ _⟩
                  rw [← hord_last]
                  intro heq
                  have heq' := (T.orderEmbOfFin hTcard).injective heq
                  have hlt : i.1 < r' := i.2
                  have : i.1 = r' := congrArg Fin.val heq'
                  omega
                · intro i j hij
                  exact (T.orderEmbOfFin hTcard).strictMono (Fin.mk_lt_mk.mpr hij)
              have hg : g = (T.erase (Fin.last m.1)).orderEmbOfFin hcard_er := by
                refine Finset.orderEmbOfFin_unique hcard_er (fun i ↦ ?_) ?_
                · rw [hsub]
                  exact Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem _ _ _, rfl⟩
                · intro i j hij
                  exact hemb_mono ((S'.1.orderEmbOfFin S'.2).strictMono hij)
              intro i
              exact congrFun (hf.trans hg.symm) i
            have hprod :
                (∏ i : Fin (r' + 1),
                  (a ⟨(T.orderEmbOfFin hTcard ⟨i.1, by omega⟩).1 - i.1,
                      lt_of_le_of_lt (orderEmbOfFin_sub_le hTcard ⟨i.1, by omega⟩)
                        (by have := i.2; have := m.2; omega)⟩ -
                    e ⟨(T.orderEmbOfFin hTcard ⟨i.1, by omega⟩).1,
                      lt_of_lt_of_le (T.orderEmbOfFin hTcard ⟨i.1, by omega⟩).2
                        (Nat.le_of_lt_succ m.succ.2)⟩)) =
                ∏ i : Fin r,
                  (a ⟨(T.orderEmbOfFin hTcard i).1 - i.1,
                      lt_of_le_of_lt (orderEmbOfFin_sub_le hTcard i)
                        (by have := i.2; have := m.2; omega)⟩ -
                    e ⟨(T.orderEmbOfFin hTcard i).1,
                      lt_of_lt_of_le (T.orderEmbOfFin hTcard i).2
                        (Nat.le_of_lt_succ m.succ.2)⟩) := by
              refine Fintype.prod_equiv (Fin.castOrderIso hr_eq.symm).toEquiv _ _ fun i ↦ ?_
              simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast]
              exact congrArg₂ (· - ·) (congrArg a (Fin.ext rfl)) (congrArg e (Fin.ext rfl))
            change _ = ∏ i : Fin r,
              (a ⟨(T.orderEmbOfFin hTcard i).1 - i.1, _⟩ -
                e ⟨(T.orderEmbOfFin hTcard i).1, _⟩)
            conv_rhs => rw [← hprod, Fin.prod_univ_castSucc, mul_comm]
            congr 1
            · change a ⟨k₀.1 + 1, hk_lt⟩ - e m =
                a ⟨(T.orderEmbOfFin hTcard ⟨r', by omega⟩).1 - r', _⟩ -
                  e ⟨(T.orderEmbOfFin hTcard ⟨r', by omega⟩).1, _⟩
              have hidx : (T.orderEmbOfFin hTcard ⟨r', by omega⟩).1 - r' = k₀.1 + 1 := by
                rw [show (T.orderEmbOfFin hTcard ⟨r', by omega⟩ : Fin m.succ.1) = Fin.last m.1 from
                  hord_last]
                simp [r']
                omega
              have hval : (T.orderEmbOfFin hTcard ⟨r', by omega⟩).1 = m.1 := by
                rw [show (T.orderEmbOfFin hTcard ⟨r', by omega⟩ : Fin m.succ.1) = Fin.last m.1 from
                  hord_last]
                simp
              congr 1
              · exact congrArg a (Fin.ext hidx.symm)
              · exact congrArg e (Fin.ext hval.symm)
            · refine Finset.prod_congr rfl fun i _ ↦ ?_
              have hval : (T.orderEmbOfFin hTcard ⟨i.1, by omega⟩).1 =
                  (S'.1.orderEmbOfFin S'.2 i).1 := by
                simpa [emb] using congrArg Fin.val (hord_cast i)
              change a ⟨(S'.1.orderEmbOfFin S'.2 i).1 - i.1, _⟩ -
                  e ⟨(S'.1.orderEmbOfFin S'.2 i).1, _⟩ =
                a ⟨(T.orderEmbOfFin hTcard ⟨i.1, by omega⟩).1 - i.1, _⟩ -
                  e ⟨(T.orderEmbOfFin hTcard ⟨i.1, by omega⟩).1, _⟩
              congr 1
              · exact congrArg a (Fin.ext (by simp [hval]))
              · exact congrArg e (Fin.ext hval.symm)

end RemarkTwo

section RemarkThree

variable {R : Type*} [CommRing R] {n : ℕ}

private noncomputable def hsymmSeries (a : Fin n → R) (k : Fin n) : PowerSeries R :=
  PowerSeries.mk fun d ↦
    MvPolynomial.eval (fun j : Fin (k.1 + 1) ↦ a ⟨j.1, Nat.lt_of_lt_of_le j.2 k.2⟩)
      (MvPolynomial.hsymm (Fin (k.1 + 1)) R d)

private noncomputable def esymmSeries (e : Fin n → R) (m : Fin (n + 1)) : PowerSeries R :=
  PowerSeries.mk fun d ↦
    (-1 : R) ^ d *
      MvPolynomial.eval (fun i : Fin m.1 ↦ e ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ m.2)⟩)
        (MvPolynomial.esymm (Fin m.1) R d)

private lemma hsymmSeries_eq_prod (a : Fin n → R) (k : Fin n) :
    hsymmSeries a k =
      ∏ j : Fin (k.1 + 1),
        PowerSeries.mk fun d ↦ a ⟨j.1, Nat.lt_of_lt_of_le j.2 k.2⟩ ^ d := by
  simpa [hsymmSeries, MvPolynomial.aeval_def] using
    TauCeti.mk_aeval_hsymm_eq_prod_mk_pow
      (σ := Fin (k.1 + 1)) (R := R) (S := R)
      (fun j : Fin (k.1 + 1) ↦ a ⟨j.1, Nat.lt_of_lt_of_le j.2 k.2⟩)

private lemma esymmSeries_eq_prod (e : Fin n → R) (m : Fin (n + 1)) :
    esymmSeries e m =
      ∏ i : Fin m.1,
        (1 - PowerSeries.C (e ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ m.2)⟩) *
          PowerSeries.X) := by
  let f : Fin m.1 → R := fun i ↦ e ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ m.2)⟩
  have h := congrArg (PowerSeries.map (MvPolynomial.eval f : MvPolynomial (Fin m.1) R →+* R))
    (TauCeti.mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X (σ := Fin m.1) R)
  have hL : PowerSeries.map (MvPolynomial.eval f)
      (PowerSeries.mk fun d ↦ (-1 : MvPolynomial (Fin m.1) R) ^ d *
        MvPolynomial.esymm (Fin m.1) R d) = esymmSeries e m := by
    ext d
    simp [esymmSeries, PowerSeries.coeff_map, f]
  have hR : PowerSeries.map (MvPolynomial.eval f)
      (∏ i : Fin m.1, (1 - PowerSeries.C (MvPolynomial.X i : MvPolynomial (Fin m.1) R) *
        PowerSeries.X)) =
      ∏ i : Fin m.1, (1 - PowerSeries.C (f i) * PowerSeries.X) := by
    simp [map_prod, PowerSeries.map_C]
  exact hL.symm.trans (h.trans hR)

private lemma mk_pow_mul_one_sub (c : R) :
    (PowerSeries.mk fun d ↦ c ^ d) * (1 - PowerSeries.C c * PowerSeries.X) = 1 := by
  ext d
  cases d with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ d =>
    rw [mul_sub, mul_one, mul_left_comm _ (PowerSeries.C c) PowerSeries.X, map_sub,
      PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero d))]
    ring

private lemma hsymmSeries_succ (a : Fin n → R) (k : Fin n) (hk : k.1 + 1 < n) :
    hsymmSeries a ⟨k.1 + 1, hk⟩ =
      hsymmSeries a k + PowerSeries.C (a ⟨k.1 + 1, hk⟩) * PowerSeries.X *
        hsymmSeries a ⟨k.1 + 1, hk⟩ := by
  let k' : Fin n := ⟨k.1 + 1, hk⟩
  have hprod : hsymmSeries a k' =
      hsymmSeries a k * PowerSeries.mk fun d ↦ a k' ^ d := by
    rw [hsymmSeries_eq_prod, hsymmSeries_eq_prod, Fin.prod_univ_castSucc]
    rfl
  have hmul : hsymmSeries a k' * (1 - PowerSeries.C (a k') * PowerSeries.X) =
      hsymmSeries a k := by
    rw [hprod, mul_assoc, mk_pow_mul_one_sub, mul_one]
  exact eq_add_of_sub_eq (by rw [← hmul, mul_sub, mul_one]; ring)

private lemma esymmSeries_succ (e : Fin n → R) (m : Fin n) :
    esymmSeries e m.succ =
      esymmSeries e m.castSucc * (1 - PowerSeries.C (e m) * PowerSeries.X) := by
  rw [esymmSeries_eq_prod, esymmSeries_eq_prod]
  simp only [Fin.val_succ, Fin.val_castSucc]
  rw [Fin.prod_univ_castSucc]
  rfl

private lemma coeff_hsymmSeries_mul_esymmSeries (a e : Fin n → R) (m : Fin (n + 1)) (k : Fin n) :
    (hsymmSeries a k * esymmSeries e m).coeff (m.1 - k.1) =
      ∑ l ∈ Finset.range (m.1 - k.1 + 1),
        (-1 : R) ^ l *
          MvPolynomial.eval (fun j : Fin (k.1 + 1) ↦ a ⟨j.1, Nat.lt_of_lt_of_le j.2 k.2⟩)
            (MvPolynomial.hsymm (Fin (k.1 + 1)) R (m.1 - k.1 - l)) *
          MvPolynomial.eval
            (fun i : Fin m.1 ↦ e ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ m.2)⟩)
            (MvPolynomial.esymm (Fin m.1) R l) := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ (hsymmSeries a k).coeff x * (esymmSeries e m).coeff y),
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hle : l ≤ m.1 - k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hsub : (m.1 - k.1).succ - 1 - l = m.1 - k.1 - l := rfl
  rw [hsub, Nat.sub_sub_self hle]
  simp only [hsymmSeries, esymmSeries, PowerSeries.coeff_mk]
  ring

private lemma coeff_hsymmSeries_zero_mul_esymmSeries (a e : Fin n → R) (m : Fin (n + 1))
    (hn : 0 < n) :
    (hsymmSeries a ⟨0, hn⟩ * esymmSeries e m).coeff m.1 =
      basisChangeMatrix R a e m 0 := by
  rw [basisChangeMatrix_col_zero a e m hn]
  refine Fin.induction ?_ ?_ m
  · rw [Finset.prod_eq_one (fun i _ ↦ absurd i.2 (by simp))]
    conv_lhs => arg 1; rw [Fin.val_zero]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
    simp only [hsymmSeries, esymmSeries, PowerSeries.constantCoeff_mk, MvPolynomial.hsymm_zero,
      MvPolynomial.esymm_zero, map_one, pow_zero, mul_one]
  · intro i ih
    have hpow : hsymmSeries a ⟨0, hn⟩ =
        1 + PowerSeries.C (a ⟨0, hn⟩) * PowerSeries.X * hsymmSeries a ⟨0, hn⟩ := by
      have h1 : hsymmSeries a ⟨0, hn⟩ = PowerSeries.mk fun d ↦ a ⟨0, hn⟩ ^ d := by
        rw [hsymmSeries_eq_prod]
        simp
      have hmul : hsymmSeries a ⟨0, hn⟩ * (1 - PowerSeries.C (a ⟨0, hn⟩) * PowerSeries.X) = 1 := by
        rw [h1, mk_pow_mul_one_sub]
      exact eq_add_of_sub_eq (by rw [← hmul, mul_sub, mul_one]; ring)
    have hmul_eq : hsymmSeries a ⟨0, hn⟩ * esymmSeries e i.castSucc =
        esymmSeries e i.castSucc +
          PowerSeries.C (a ⟨0, hn⟩) * PowerSeries.X *
            (hsymmSeries a ⟨0, hn⟩ * esymmSeries e i.castSucc) := by
      calc
        hsymmSeries a ⟨0, hn⟩ * esymmSeries e i.castSucc
            = (1 + PowerSeries.C (a ⟨0, hn⟩) * PowerSeries.X * hsymmSeries a ⟨0, hn⟩) *
                esymmSeries e i.castSucc := by rw [← hpow]
        _ = _ := by ring
    have he_coeff : (esymmSeries e i.castSucc).coeff (i.1 + 1) = 0 := by
      simp only [esymmSeries, PowerSeries.coeff_mk, Fin.val_castSucc]
      have h0 : MvPolynomial.esymm (Fin i.1) R (i.1 + 1) = 0 := by
        rw [MvPolynomial.esymm, Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]
      simp [h0]
    have hshift : (hsymmSeries a ⟨0, hn⟩ * esymmSeries e i.castSucc).coeff (i.1 + 1) =
        a ⟨0, hn⟩ * (hsymmSeries a ⟨0, hn⟩ * esymmSeries e i.castSucc).coeff i.1 := by
      conv_lhs => rw [hmul_eq]
      rw [map_add, he_coeff, zero_add, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul]
    have hprod_sub : hsymmSeries a ⟨0, hn⟩ * esymmSeries e i.succ =
        hsymmSeries a ⟨0, hn⟩ * esymmSeries e i.castSucc -
          PowerSeries.C (e i) * (PowerSeries.X *
            (hsymmSeries a ⟨0, hn⟩ * esymmSeries e i.castSucc)) := by
      rw [esymmSeries_succ]
      ring
    simp only [Fin.val_castSucc] at ih
    conv_lhs =>
      rw [hprod_sub, map_sub, Fin.val_succ, hshift, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, ← sub_mul, ih]
    simp only [Fin.val_succ]
    rw [Fin.prod_univ_castSucc, mul_comm]
    rfl

/-- Explicit symmetric-polynomial formula for `basisChangeMatrix R a e m k` when
`k ≤ m` and `k.1 < n`. -/
theorem basisChangeMatrix_eq_sum_hsymm_mul_esymm (a e : Fin n → R) {m k : Fin (n + 1)}
    (hkm : k ≤ m) (hk : k.1 < n) :
    basisChangeMatrix R a e m k =
      ∑ l ∈ Finset.range (m.1 - k.1 + 1),
        (-1 : R) ^ l *
          MvPolynomial.eval (fun j : Fin (k.1 + 1) ↦ a ⟨j.1, by omega⟩)
            (MvPolynomial.hsymm (Fin (k.1 + 1)) R (m.1 - k.1 - l)) *
          MvPolynomial.eval (fun i : Fin m.1 ↦ e ⟨i.1, by omega⟩)
            (MvPolynomial.esymm (Fin m.1) R l) := by
  let k₀ : Fin n := ⟨k.1, hk⟩
  have hgoal : (hsymmSeries a k₀ * esymmSeries e m).coeff (m.1 - k.1) =
      basisChangeMatrix R a e m k := by
    have haux : ∀ m' : Fin (n + 1), ∀ k' : Fin n, k'.castSucc ≤ m' →
        (hsymmSeries a k' * esymmSeries e m').coeff (m'.1 - k'.1) =
          basisChangeMatrix R a e m' k'.castSucc := by
      intro m'
      refine Fin.induction ?_ ?_ m'
      · intro k' hk'
        have hk'0 : k'.1 = 0 := Nat.le_zero.mp hk'
        have hk'_eq : k'.castSucc = 0 := Fin.ext hk'0
        rw [hk'_eq, basisChangeMatrix_zero_zero]
        conv_lhs => arg 1; rw [hk'0, Fin.val_zero, tsub_self]
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
        simp only [hsymmSeries, esymmSeries, PowerSeries.constantCoeff_mk, MvPolynomial.hsymm_zero,
          MvPolynomial.esymm_zero, map_one, pow_zero, mul_one]
      · intro m₀ ihm k' hk'
        by_cases hk0 : k'.1 = 0
        · have hk'_eq : k' = ⟨0, m₀.pos⟩ := Fin.ext hk0
          rw [hk'_eq]
          simpa [Fin.castSucc_zero] using
            coeff_hsymmSeries_zero_mul_esymmSeries a e m₀.succ m₀.pos
        · let k₁ : Fin n := ⟨k'.1 - 1, by omega⟩
          have hk1_val : k₁.1 = k'.1 - 1 := rfl
          have hk₁_lt : k₁.1 + 1 < n := by
            have := k'.2
            simp only [hk1_val]
            omega
          have hk'_eq : k' = ⟨k₁.1 + 1, hk₁_lt⟩ := by
            ext
            simp only [hk1_val]
            omega
          have hkm₁ : k₁.castSucc ≤ m₀.castSucc := by
            simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, hk1_val] at hk' ⊢
            omega
          rcases eq_or_lt_of_le hkm₁ with hEq | hLt
          · have hmk' : m₀.succ = k'.castSucc := by
              ext
              have hval : k₁.1 = m₀.1 := by simpa using congrArg Fin.val hEq
              simp only [Fin.val_succ, Fin.val_castSucc, hk1_val] at hval ⊢
              omega
            rw [hmk', basisChangeMatrix_diag]
            simp [hsymmSeries, esymmSeries, PowerSeries.coeff_zero_eq_constantCoeff]
          · have hrec : hsymmSeries a ⟨k₁.1 + 1, hk₁_lt⟩ * esymmSeries e m₀.succ =
                hsymmSeries a k₁ * esymmSeries e m₀.castSucc +
                  PowerSeries.C (a ⟨k₁.1 + 1, hk₁_lt⟩ - e m₀) * PowerSeries.X *
                    (hsymmSeries a ⟨k₁.1 + 1, hk₁_lt⟩ * esymmSeries e m₀.castSucc) := by
              set B := hsymmSeries a ⟨k₁.1 + 1, hk₁_lt⟩
              set A := hsymmSeries a k₁
              set E := esymmSeries e m₀.castSucc
              set ca := PowerSeries.C (a ⟨k₁.1 + 1, hk₁_lt⟩)
              set ce := PowerSeries.C (e m₀)
              have h1 : B = A + ca * PowerSeries.X * B := hsymmSeries_succ a k₁ hk₁_lt
              have h2 : esymmSeries e m₀.succ = E * (1 - ce * PowerSeries.X) :=
                esymmSeries_succ e m₀
              have h1' : B * E = A * E + ca * PowerSeries.X * (B * E) := by
                calc
                  B * E = (A + ca * PowerSeries.X * B) * E := by rw [← h1]
                  _ = _ := by ring
              calc
                B * esymmSeries e m₀.succ = B * E - ce * PowerSeries.X * (B * E) := by
                      rw [h2]; ring
                _ = (A * E + ca * PowerSeries.X * (B * E)) - ce * PowerSeries.X * (B * E) := by
                      congr 1
                _ = A * E + (ca - ce) * PowerSeries.X * (B * E) := by ring
                _ = A * E + PowerSeries.C (a ⟨k₁.1 + 1, hk₁_lt⟩ - e m₀) * PowerSeries.X *
                      (B * E) := by
                      rw [map_sub]
            have hdiff : m₀.succ.1 - k'.1 = (m₀.castSucc.1 - k'.1) + 1 := by
              have : k₁.1 < m₀.1 := hLt
              simp only [Fin.val_succ, Fin.val_castSucc, hk1_val] at this ⊢
              omega
            have hdiff2 : m₀.succ.1 - k'.1 = m₀.castSucc.1 - k₁.1 := by
              simp only [Fin.val_succ, Fin.val_castSucc, hk1_val]
              omega
            have hLHS : (hsymmSeries a k' * esymmSeries e m₀.succ).coeff (m₀.succ.1 - k'.1) =
                (hsymmSeries a k₁ * esymmSeries e m₀.castSucc).coeff (m₀.castSucc.1 - k₁.1) +
                  (a ⟨k₁.1 + 1, hk₁_lt⟩ - e m₀) *
                    (hsymmSeries a k' * esymmSeries e m₀.castSucc).coeff
                      (m₀.castSucc.1 - k'.1) := by
              conv_lhs =>
                rw [hk'_eq, hrec, map_add]
                arg 1
                rw [← hk'_eq, hdiff2]
              congr 1
              rw [← hk'_eq, hdiff, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
            have hih1 := ihm k₁ (Fin.le_of_lt hLt)
            have hih2 := ihm k' (by
              simp only [Fin.le_def, Fin.val_castSucc]
              have : k₁.1 < m₀.1 := hLt
              simp only [hk1_val] at this
              omega)
            rw [hLHS, hih1, hih2]
            have hstep := basisChangeMatrix_succ_succ_of_lt a e m₀ k₁ hk₁_lt
            have hksucc : k₁.succ = k'.castSucc := Fin.ext (by simp [Fin.val_succ, hk1_val]; omega)
            rw [hksucc] at hstep
            exact hstep.symm
    have hres := haux m k₀ hkm
    have hk₀_cast : k₀.castSucc = k := Fin.ext rfl
    simpa [k₀, hk₀_cast] using hres
  rw [← hgoal]
  exact coeff_hsymmSeries_mul_esymmSeries a e m k₀

end RemarkThree

section SanityChecks

variable {R : Type*} [CommRing R]

/-- Concrete `n = 2` entry evaluation of `basisChangeMatrix R a e` over an arbitrary
commutative ring `R`. -/
theorem basisChangeMatrix_finTwo_entries (a e : Fin 2 → R) :
    basisChangeMatrix R a e 0 0 = 1 ∧
      basisChangeMatrix R a e 0 1 = 0 ∧
      basisChangeMatrix R a e 0 2 = 0 ∧
      basisChangeMatrix R a e 1 0 = a 0 - e 0 ∧
      basisChangeMatrix R a e 1 1 = 1 ∧
      basisChangeMatrix R a e 1 2 = 0 ∧
      basisChangeMatrix R a e 2 0 = (a 0 - e 0) * (a 0 - e 1) ∧
      basisChangeMatrix R a e 2 1 = (a 0 - e 0) + (a 1 - e 1) ∧
      basisChangeMatrix R a e 2 2 = 1 := by
  refine ⟨basisChangeMatrix_zero_zero a e,
    basisChangeMatrix_zero_of_pos a e (by decide),
    basisChangeMatrix_zero_of_pos a e (by decide), ?_,
    basisChangeMatrix_diag a e 1,
    basisChangeMatrix_eq_zero_of_lt a e (by decide), ?_, ?_,
    basisChangeMatrix_diag a e 2⟩
  · have h := basisChangeMatrix_col_zero a e 1 (by decide)
    simpa [Fin.prod_univ_one] using h
  · have h := basisChangeMatrix_col_zero a e 2 (by decide)
    simpa [Fin.prod_univ_two] using h
  · have h1 := basisChangeMatrix_succ_succ_of_lt a e 1 0 (by decide)
    have h10 := basisChangeMatrix_col_zero a e 1 (by decide)
    change basisChangeMatrix R a e 2 1 =
      basisChangeMatrix R a e 1 0 + (a 1 - e 1) * basisChangeMatrix R a e 1 1 at h1
    change basisChangeMatrix R a e 1 0 = ∏ i : Fin 1, (a 0 - e ⟨i.1, _⟩) at h10
    rw [h1, h10, Fin.prod_univ_one]
    simp

/-- Concrete integer sanity check matching the `3 × 3` leading block for
`a = ![3, 8]` and `e = ![2, 1]`. -/
theorem basisChangeMatrix_example_finTwo :
    basisChangeMatrix ℤ ![3, 8] ![2, 1] 1 0 = 1 ∧
      basisChangeMatrix ℤ ![3, 8] ![2, 1] 2 0 = 2 ∧
      basisChangeMatrix ℤ ![3, 8] ![2, 1] 2 1 = 8 := by
  rcases basisChangeMatrix_finTwo_entries (![3, 8] : Fin 2 → ℤ) ![2, 1] with
    ⟨_, _, _, h10, _, _, h20, h21, _⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa using h10
  · simpa using h20
  · simpa using h21

end SanityChecks


end Papers.arxiv_2208_12375
