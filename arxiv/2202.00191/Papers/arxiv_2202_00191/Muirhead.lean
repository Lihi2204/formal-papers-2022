module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Underapproximation by
   Egyptian fractions", arXiv:2202.00191, https://arxiv.org/abs/2202.00191, DOI:
   https://doi.org/10.1016/j.jnt.2022.07.005. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.StrictMajorization
public import Mathlib.Algebra.Order.Field.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiplicative Majorization and Muirhead-Type Reciprocal Sum Inequalities

This module formalizes Nathanson's Appendix inequality (following the inductive proof of Ambro and
Barcău) and the Muirhead-type reciprocal sum inequality (`arXiv:2202.00191`), together with the
real-valued bridge to strict Karamata majorization in
`PaperLib.Analysis.Convex.StrictMajorization` and the sharpness counterexample for monotone
sequences.

## Main declarations

* `Papers.arxiv_2202_00191.sum_lt_sum_of_antitone_prefixProd_le`
* `Papers.arxiv_2202_00191.sum_lt_sum_of_antitone_Iic_prod_le`
* `Papers.arxiv_2202_00191.sum_inv_lt_sum_inv_of_monotone_prefixProd_le`
* `Papers.arxiv_2202_00191.sum_lt_sum_of_antitone_prefixProd_le_real_via_karamata`
* `Papers.arxiv_2202_00191.muirhead_inv_sum_lt_fin`
* `Papers.arxiv_2202_00191.muirhead_inv_sum_lt`
* `Papers.arxiv_2202_00191.exists_monotone_prefixProd_lt_sum_gt`

## Source correspondence

Read against `main.tex` (`arXiv:2202.00191`):

* `\label{Egyptian:theorem:MuirheadCorollary}`:
  `Papers.arxiv_2202_00191.muirhead_inv_sum_lt_fin`,
  `Papers.arxiv_2202_00191.muirhead_inv_sum_lt`.
* `\label{Egyptian:appendix}`, `\label{Muirhead:Muirhead-AddMult-Ineq0}`,
  `\label{Muirhead:Muirhead-AddMult-Ineq1}`, `\label{Muirhead:Muirhead-AddMult-Ineq2}`:
  `Papers.arxiv_2202_00191.sum_lt_sum_of_antitone_prefixProd_le`,
  `Papers.arxiv_2202_00191.sum_lt_sum_of_antitone_Iic_prod_le`,
  `Papers.arxiv_2202_00191.sum_inv_lt_sum_inv_of_monotone_prefixProd_le`,
  `Papers.arxiv_2202_00191.sum_lt_sum_of_antitone_prefixProd_le_real_via_karamata`,
  `Papers.arxiv_2202_00191.exists_monotone_prefixProd_lt_sum_gt`.

## Proof notes

In the inductive transfer step of `sum_lt_sum_of_antitone_prefixProd_le`, the adjusted sequence
`u'` satisfies `∑ v_i ≤ ∑ u'_i < ∑ u_i`; the boundary case `u' = v` (where `∑ v_i = ∑ u'_i`) is
handled explicitly alongside the proper case `u' ≠ v`.
-/

public section

namespace Papers.arxiv_2202_00191

open Finset

section Helpers

private lemma filter_lt_one_eq_singleton {m : ℕ} :
    Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < 1) = {0} := by
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, Fin.val_zero]
  omega

private lemma filter_lt_succ_eq_insert {n k : ℕ} (hk : k < n) :
    Finset.univ.filter (fun i : Fin n ↦ i.1 < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin n ↦ i.1 < k)) := by
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega

private lemma filter_lt_eq_Iic {n k : ℕ} (hk_pos : 0 < k) (hk : k ≤ n) :
    Finset.univ.filter (fun i : Fin n ↦ i.1 < k) = Finset.Iic ⟨k - 1, by omega⟩ := by
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_Iic, Fin.le_def]
  omega

private lemma prod_filter_succAbove_of_le {α : Type*} [CommMonoid α] {m : ℕ}
    (i : Fin (m + 1)) {k : ℕ} (hk : k ≤ i.1) (f : Fin (m + 1) → α) :
    (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), f (i.succAbove j)) =
      ∏ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ r.1 < k), f r := by
  refine prod_bij (fun j _ ↦ i.succAbove j) ?_ (fun _ _ _ _ h ↦ i.succAbove_right_injective h)
    ?_ (fun _ _ ↦ rfl)
  · intro j hj
    have hjk : j.1 < k := (mem_filter.mp hj).2
    have hji : j.castSucc < i := Fin.lt_def.mpr (lt_of_lt_of_le hjk hk)
    rw [mem_filter, Fin.succAbove_of_castSucc_lt i j hji]
    exact ⟨mem_univ _, hjk⟩
  · intro r hr
    have hrk : r.1 < k := (mem_filter.mp hr).2
    have hri : r.1 < i.1 := lt_of_lt_of_le hrk hk
    have hrm : r.1 < m := lt_of_lt_of_le hri (Nat.le_of_lt_succ i.isLt)
    refine ⟨⟨r.1, hrm⟩, mem_filter.mpr ⟨mem_univ _, hrk⟩, ?_⟩
    rw [Fin.succAbove_of_castSucc_lt i _ (Fin.lt_def.mpr (by change r.1 < i.1; exact hri))]
    rfl

private lemma prod_filter_succAbove_of_lt {α : Type*} [CommMonoid α] {m : ℕ}
    (i : Fin (m + 1)) {k : ℕ} (hk : i.1 < k) (f : Fin (m + 1) → α) :
    f i * (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), f (i.succAbove j)) =
      ∏ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ r.1 < k + 1), f r := by
  have hi_mem : i ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ r.1 < k + 1) :=
    mem_filter.mpr ⟨mem_univ _, by omega⟩
  rw [← mul_prod_erase _ f hi_mem]
  congr 1
  refine prod_bij (fun j _ ↦ i.succAbove j) ?_ (fun _ _ _ _ h ↦ i.succAbove_right_injective h)
    ?_ (fun _ _ ↦ rfl)
  · intro j hj
    have hjk : j.1 < k := (mem_filter.mp hj).2
    refine mem_erase.mpr ⟨Fin.succAbove_ne i j, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rcases lt_or_ge j.castSucc i with hlt | hle
    · rw [Fin.succAbove_of_castSucc_lt i j hlt]
      exact Nat.lt_succ_of_lt hjk
    · rw [Fin.succAbove_of_le_castSucc i j hle, Fin.val_succ]
      omega
  · intro r hr
    rcases mem_erase.mp hr with ⟨hri, hrk⟩
    have hrk' : r.1 < k + 1 := (mem_filter.mp hrk).2
    rcases lt_or_gt_of_ne hri with hlt | hgt
    · have hlt' : r.1 < i.1 := hlt
      have hj_lt_m : r.1 < m := lt_of_lt_of_le hlt' (Nat.le_of_lt_succ i.isLt)
      refine ⟨⟨r.1, hj_lt_m⟩, mem_filter.mpr ⟨mem_univ _, lt_trans hlt' hk⟩, ?_⟩
      rw [Fin.succAbove_of_castSucc_lt i _ (Fin.lt_def.mpr (by change r.1 < i.1; exact hlt'))]
      rfl
    · have hgt' : i.1 < r.1 := hgt
      have hr_le : r.1 ≤ m := Nat.le_of_lt_succ r.isLt
      refine ⟨⟨r.1 - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, ?_⟩
      have hij : i ≤ (⟨r.1 - 1, by omega⟩ : Fin m).castSucc := by
        change i.1 ≤ r.1 - 1; omega
      rw [Fin.succAbove_of_le_castSucc i _ hij]
      ext; simp only [Fin.val_succ]; omega

private lemma antitone_prefixProd_step_of_exists_eq
    {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] {m : ℕ}
    (ih : ∀ {u v : Fin m → α}, Antitone u → Antitone v → (∀ i, 0 < u i) → (∀ i, 0 < v i) →
      u ≠ v → (∀ k : ℕ, k ≤ m →
        (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k), v i) ≤
          ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k), u i) →
      ∑ i : Fin m, v i < ∑ i : Fin m, u i)
    {u v : Fin (m + 1) → α}
    (hu_anti : Antitone u) (hv_anti : Antitone v)
    (hu_pos : ∀ i, 0 < u i) (hv_pos : ∀ i, 0 < v i)
    (hne : u ≠ v)
    (hprod : ∀ k : ℕ, k ≤ m + 1 →
      (∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < k), v i) ≤
        ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < k), u i)
    (h_eq : ∃ i : Fin (m + 1), u i = v i) :
    ∑ i : Fin (m + 1), v i < ∑ i : Fin (m + 1), u i := by
  obtain ⟨i, hi⟩ := h_eq
  set u' : Fin m → α := u ∘ i.succAbove
  set v' : Fin m → α := v ∘ i.succAbove
  have hu'_anti : Antitone u' := hu_anti.comp_monotone (Fin.strictMono_succAbove i).monotone
  have hv'_anti : Antitone v' := hv_anti.comp_monotone (Fin.strictMono_succAbove i).monotone
  have hne' : u' ≠ v' := by
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
    have hri : r ≠ i := fun h ↦ hr (h ▸ hi)
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hri
    exact Function.ne_iff.mpr ⟨j, hr⟩
  have hprod' : ∀ k : ℕ, k ≤ m →
      (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), v' j) ≤
        ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), u' j := by
    intro k hk
    dsimp only [u', v', Function.comp_apply]
    rcases le_or_gt k i.1 with hki | hik
    · rw [prod_filter_succAbove_of_le i hki v, prod_filter_succAbove_of_le i hki u]
      exact hprod k (Nat.le_succ_of_le hk)
    · have hmul : v i * (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), v (i.succAbove j)) ≤
          v i * (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), u (i.succAbove j)) := by
        rw [prod_filter_succAbove_of_lt i hik v, ← hi, prod_filter_succAbove_of_lt i hik u]
        exact hprod (k + 1) (Nat.succ_le_succ hk)
      exact le_of_mul_le_mul_left hmul (hv_pos i)
  have hsum' := ih hu'_anti hv'_anti (fun j ↦ hu_pos _) (fun j ↦ hv_pos _) hne' hprod'
  dsimp only [u', v', Function.comp_apply] at hsum'
  rw [Fin.sum_univ_succAbove v i, Fin.sum_univ_succAbove u i, hi]
  exact add_lt_add_right hsum' (v i)

end Helpers

/-- **Decreasing-sequence product majorization inequality:** if `(u_i)` and `(v_i)` are distinct
decreasing (antitone) sequences of positive elements in an ordered field such that every prefix
product of `v` is at most the corresponding prefix product of `u`, then `∑ i, v i < ∑ i, u i`.

Formalized via Ambro and Barcău's inductive proof on `n`, handling both the coordinate-deletion
subcase and the adjacent transfer `u'`, including the subcase `u' = v`. -/
theorem sum_lt_sum_of_antitone_prefixProd_le
    {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {n : ℕ} {u v : Fin n → α}
    (hu_anti : Antitone u) (hv_anti : Antitone v)
    (hu_pos : ∀ i, 0 < u i) (hv_pos : ∀ i, 0 < v i)
    (hne : u ≠ v)
    (hprod : ∀ k : ℕ, k ≤ n →
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), v i) ≤
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), u i) :
    ∑ i : Fin n, v i < ∑ i : Fin n, u i := by
  induction n with
  | zero => exact absurd (Subsingleton.elim u v) hne
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | _
    · have h1 := hprod 1 (le_refl 1)
      rw [filter_lt_one_eq_singleton, prod_singleton, prod_singleton] at h1
      have h0_ne : u 0 ≠ v 0 := fun h ↦ hne (funext fun i ↦ by fin_cases i; exact h)
      simpa [Fin.sum_univ_one] using lt_of_le_of_ne h1 h0_ne.symm
    · by_cases h_exists_eq : ∃ i : Fin (m + 1), u i = v i
      · exact antitone_prefixProd_step_of_exists_eq ih hu_anti hv_anti hu_pos hv_pos hne hprod
          h_exists_eq
      · push Not at h_exists_eq
        by_cases h_all_lt : ∀ i : Fin (m + 1), v i < u i
        · exact sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ h_all_lt i
        · push Not at h_all_lt
          obtain ⟨j₀, hj₀_le⟩ := h_all_lt
          classical
          set S : Finset (Fin (m + 1)) := Finset.univ.filter (fun j : Fin (m + 1) ↦ u j < v j)
          have hS : S.Nonempty :=
            ⟨j₀, mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne hj₀_le (h_exists_eq j₀)⟩⟩
          set ℓ : Fin (m + 1) := S.min' hS
          have h_uℓ_lt_vℓ : u ℓ < v ℓ := (mem_filter.mp (min'_mem S hS)).2
          have h1 := hprod 1 (by omega)
          rw [filter_lt_one_eq_singleton, prod_singleton, prod_singleton] at h1
          have h0_lt : v 0 < u 0 := lt_of_le_of_ne h1 (h_exists_eq 0).symm
          have hℓ_pos : 0 < ℓ.1 := by
            by_contra h0
            have hℓ0 : ℓ = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
            rw [hℓ0] at h_uℓ_lt_vℓ
            exact not_lt.mpr h0_lt.le h_uℓ_lt_vℓ
          set ℓ₁ : Fin (m + 1) := ⟨ℓ.1 - 1, by omega⟩
          have hℓ₁_val : ℓ₁.1 = ℓ.1 - 1 := rfl
          have hℓ₁_lt_ℓ : ℓ₁ < ℓ := Fin.lt_def.mpr (by omega)
          have hℓ₁_ne_ℓ : ℓ₁ ≠ ℓ := hℓ₁_lt_ℓ.ne
          have hℓ₁_not_mem : ℓ₁ ∉ S := fun h ↦ not_le.mpr hℓ₁_lt_ℓ (min'_le S ℓ₁ h)
          have h_vℓ₁_le_uℓ₁ : v ℓ₁ ≤ u ℓ₁ := by
            by_contra hlt; push Not at hlt; exact hℓ₁_not_mem (mem_filter.mpr ⟨mem_univ _, hlt⟩)
          have h_vℓ₁_lt_uℓ₁ : v ℓ₁ < u ℓ₁ := lt_of_le_of_ne h_vℓ₁_le_uℓ₁ (h_exists_eq ℓ₁).symm
          set t : α := min (u ℓ₁ / v ℓ₁) (v ℓ / u ℓ)
          have ht1 : 1 < t := lt_min ((one_lt_div (hv_pos ℓ₁)).mpr h_vℓ₁_lt_uℓ₁)
            ((one_lt_div (hu_pos ℓ)).mpr h_uℓ_lt_vℓ)
          have ht0 : 0 < t := zero_lt_one.trans ht1
          have ht_sq_le : t * t ≤ u ℓ₁ / u ℓ := calc
            t * t ≤ (u ℓ₁ / v ℓ₁) * (v ℓ / u ℓ) :=
              mul_le_mul (min_le_left _ _) (min_le_right _ _) ht0.le
                (div_pos (hu_pos ℓ₁) (hv_pos ℓ₁)).le
            _ = (u ℓ₁ / u ℓ) * (v ℓ / v ℓ₁) := by ring
            _ ≤ u ℓ₁ / u ℓ :=
              mul_le_of_le_one_right (div_pos (hu_pos ℓ₁) (hu_pos ℓ)).le
                ((div_le_one (hv_pos ℓ₁)).mpr (hv_anti hℓ₁_lt_ℓ.le))
          have h_t_uℓ_lt : t * u ℓ < u ℓ₁ :=
            (lt_div_iff₀ (hu_pos ℓ)).mp (lt_of_lt_of_le (lt_mul_of_one_lt_left ht0 ht1) ht_sq_le)
          have h_t_uℓ_le : t * u ℓ ≤ u ℓ₁ / t := by
            refine (le_div_iff₀ ht0).mpr ?_
            have hmul : (t * t) * u ℓ ≤ (u ℓ₁ / u ℓ) * u ℓ :=
              mul_le_mul_of_nonneg_right ht_sq_le (hu_pos ℓ).le
            rw [div_mul_cancel₀ _ (hu_pos ℓ).ne'] at hmul; linarith
          have h_vℓ₁_le_u' : v ℓ₁ ≤ u ℓ₁ / t := by
            have ht_le : t ≤ u ℓ₁ / v ℓ₁ := min_le_left _ _
            have hmul : t * v ℓ₁ ≤ u ℓ₁ := (le_div_iff₀ (hv_pos ℓ₁)).mp ht_le
            exact (le_div_iff₀ ht0).mpr (by linarith)
          have h_uℓ₁_div_lt : u ℓ₁ / t < u ℓ₁ := div_lt_self (hu_pos ℓ₁) ht1
          have h_uℓ_lt_tuℓ : u ℓ < t * u ℓ := lt_mul_of_one_lt_left (hu_pos ℓ) ht1
          set u' : Fin (m + 1) → α := fun i ↦
            if i = ℓ₁ then u ℓ₁ / t else if i = ℓ then t * u ℓ else u i
          have hu'_pos : ∀ i, 0 < u' i := fun i ↦ by
            dsimp only [u']; split_ifs
            · exact div_pos (hu_pos ℓ₁) ht0
            · exact mul_pos ht0 (hu_pos ℓ)
            · exact hu_pos i
          have hu'_anti : Antitone u' := by
            refine antitone_iff_forall_lt.mpr fun a b hab ↦ ?_
            dsimp only [u']
            by_cases hb1 : b = ℓ₁
            · subst hb1
              simp only [↓reduceIte, hab.ne, (hab.trans hℓ₁_lt_ℓ).ne]
              exact h_uℓ₁_div_lt.le.trans (hu_anti hab.le)
            · by_cases hb2 : b = ℓ
              · subst hb2
                by_cases ha1 : a = ℓ₁
                · subst ha1; simp only [↓reduceIte, hℓ₁_ne_ℓ.symm]; exact h_t_uℓ_le
                · have ha_lt_ℓ₁ : a < ℓ₁ := by
                    have h1' : a.1 < ℓ.1 := hab
                    have h2' : a.1 ≠ ℓ₁.1 := fun h ↦ ha1 (Fin.ext h)
                    exact Fin.lt_def.mpr (by omega)
                  simp only [↓reduceIte, ha1, hab.ne, hℓ₁_ne_ℓ.symm]
                  exact (h_t_uℓ_le.trans h_uℓ₁_div_lt.le).trans (hu_anti ha_lt_ℓ₁.le)
              · by_cases ha1 : a = ℓ₁
                · subst ha1
                  have hℓb : ℓ ≤ b := by
                    have h1' : ℓ₁.1 < b.1 := hab
                    have h2' : b.1 ≠ ℓ.1 := fun h ↦ hb2 (Fin.ext h)
                    exact Fin.le_def.mpr (by omega)
                  simp only [↓reduceIte, hb1, hb2]
                  exact ((hu_anti hℓb).trans h_uℓ_lt_tuℓ.le).trans h_t_uℓ_le
                · by_cases ha2 : a = ℓ
                  · subst ha2
                    simp only [↓reduceIte, hb1, hb2, hℓ₁_ne_ℓ.symm]
                    exact (hu_anti hab.le).trans h_uℓ_lt_tuℓ.le
                  · simp only [ha1, ha2, hb1, hb2, ↓reduceIte]
                    exact hu_anti hab.le
          have hprod' : ∀ k : ℕ, k ≤ m + 1 →
              (∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < k), v i) ≤
                ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < k), u' i := by
            intro k hk
            rcases lt_trichotomy k ℓ.1 with hkl | hkl | hkl
            · have heq : (∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < k), u' i) =
                  ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < k), u i := by
                refine prod_congr rfl fun i hi ↦ ?_
                have hik : i.1 < k := (mem_filter.mp hi).2
                have hi1 : i ≠ ℓ₁ := fun h ↦ by rw [h] at hik; omega
                have hi2 : i ≠ ℓ := fun h ↦ by rw [h] at hik; omega
                simp [u', hi1, hi2]
              rw [heq]; exact hprod k hk
            · subst hkl
              have h_eq_ins : Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < ℓ.1) =
                  insert ℓ₁ (Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < ℓ₁.1)) := by
                rw [show ℓ.1 = ℓ₁.1 + 1 by omega, filter_lt_succ_eq_insert ℓ₁.isLt]
              have h_not_mem : ℓ₁ ∉ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < ℓ₁.1) := by
                simp
              rw [h_eq_ins, prod_insert h_not_mem, prod_insert h_not_mem]
              have h_rest : (∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < ℓ₁.1), u' i) =
                  ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < ℓ₁.1), u i := by
                refine prod_congr rfl fun i hi ↦ ?_
                have hik : i.1 < ℓ₁.1 := (mem_filter.mp hi).2
                have hi1 : i ≠ ℓ₁ := fun h ↦ by rw [h] at hik; exact lt_irrefl _ hik
                have hi2 : i ≠ ℓ := fun h ↦ by rw [h] at hik; omega
                simp [u', hi1, hi2]
              rw [show u' ℓ₁ = u ℓ₁ / t by simp [u'], h_rest]
              exact mul_le_mul h_vℓ₁_le_u' (hprod ℓ₁.1 (by omega))
                (prod_nonneg fun i _ ↦ (hv_pos i).le) (div_pos (hu_pos ℓ₁) ht0).le
            · have hℓ₁_mem : ℓ₁ ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < k) :=
                mem_filter.mpr ⟨mem_univ _, (Fin.lt_def.mp hℓ₁_lt_ℓ).trans hkl⟩
              have hℓ_mem' : ℓ ∈ (Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < k)).erase ℓ₁ :=
                mem_erase.mpr ⟨hℓ₁_ne_ℓ.symm, mem_filter.mpr ⟨mem_univ _, hkl⟩⟩
              have h_eq : (∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < k), u' i) =
                  ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < k), u i := by
                rw [← mul_prod_erase _ u' hℓ₁_mem, ← mul_prod_erase _ u' hℓ_mem',
                  ← mul_prod_erase _ u hℓ₁_mem, ← mul_prod_erase _ u hℓ_mem']
                have h_rest :
                    (∏ i ∈ ((Finset.univ.filter fun i : Fin (m + 1) ↦ i.1 < k).erase ℓ₁).erase ℓ,
                      u' i) =
                    ∏ i ∈ ((Finset.univ.filter fun i : Fin (m + 1) ↦ i.1 < k).erase ℓ₁).erase ℓ,
                      u i := prod_congr rfl fun i hi ↦ by
                  rcases mem_erase.mp hi with ⟨hi2, hi1⟩
                  simp [u', (mem_erase.mp hi1).1, hi2]
                rw [h_rest, ← mul_assoc, ← mul_assoc]
                congr 1
                rw [show u' ℓ₁ = u ℓ₁ / t by simp [u'],
                  show u' ℓ = t * u ℓ by simp [u', hℓ₁_ne_ℓ.symm]]
                field_simp [ht0.ne']
              rw [h_eq]; exact hprod k hk
          have h_sum_u'_lt_u : ∑ i : Fin (m + 1), u' i < ∑ i : Fin (m + 1), u i := by
            have hℓ_erase : ℓ ∈ Finset.univ.erase ℓ₁ := mem_erase.mpr ⟨hℓ₁_ne_ℓ.symm, mem_univ _⟩
            rw [← add_sum_erase Finset.univ u' (mem_univ ℓ₁),
              ← add_sum_erase (Finset.univ.erase ℓ₁) u' hℓ_erase,
              ← add_sum_erase Finset.univ u (mem_univ ℓ₁),
              ← add_sum_erase (Finset.univ.erase ℓ₁) u hℓ_erase]
            have h_rest : ∑ i ∈ (Finset.univ.erase ℓ₁).erase ℓ, u' i =
                ∑ i ∈ (Finset.univ.erase ℓ₁).erase ℓ, u i := sum_congr rfl fun i hi ↦ by
              rcases mem_erase.mp hi with ⟨hi2, hi1⟩
              simp [u', (mem_erase.mp hi1).1, hi2]
            rw [h_rest, ← add_assoc, ← add_assoc]
            refine add_lt_add_left ?_ _
            rw [show u' ℓ₁ = u ℓ₁ / t by simp [u'],
              show u' ℓ = t * u ℓ by simp [u', hℓ₁_ne_ℓ.symm]]
            have hdiff : t * ((u ℓ₁ + u ℓ) - (u ℓ₁ / t + t * u ℓ)) =
                (t - 1) * (u ℓ₁ - t * u ℓ) := by field_simp [ht0.ne']; ring
            have h_pos_rhs : 0 < (t - 1) * (u ℓ₁ - t * u ℓ) :=
              mul_pos (sub_pos.mpr ht1) (sub_pos.mpr h_t_uℓ_lt)
            rw [← hdiff] at h_pos_rhs
            exact sub_pos.mp (pos_of_mul_pos_right h_pos_rhs ht0.le)
          have h_exists_eq' : ∃ i : Fin (m + 1), u' i = v i := by
            rcases min_cases (u ℓ₁ / v ℓ₁) (v ℓ / u ℓ) with ⟨ht, _⟩ | ⟨ht, _⟩
            · refine ⟨ℓ₁, ?_⟩
              have ht' : t = u ℓ₁ / v ℓ₁ := ht
              simp only [u', ↓reduceIte, ht']
              field_simp [(hu_pos ℓ₁).ne', (hv_pos ℓ₁).ne']
            · refine ⟨ℓ, ?_⟩
              have ht' : t = v ℓ / u ℓ := ht
              simp only [u', hℓ₁_ne_ℓ.symm, ↓reduceIte, ht']
              field_simp [(hu_pos ℓ).ne']
          rcases eq_or_ne u' v with h_eq | hne'
          · rw [← h_eq]; exact h_sum_u'_lt_u
          · exact lt_trans
              (antitone_prefixProd_step_of_exists_eq ih hu'_anti hv_anti hu'_pos hv_pos hne'
                hprod' h_exists_eq')
              h_sum_u'_lt_u

/-- **`Iic` variant for decreasing-sequence product majorization:** if `(u_i)` and `(v_i)` are
distinct antitone sequences of positive elements in an ordered field such that
`∏ i ∈ Iic k, v i ≤ ∏ i ∈ Iic k, u i` for every `k : Fin n`, then `∑ i, v i < ∑ i, u i`. -/
theorem sum_lt_sum_of_antitone_Iic_prod_le
    {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {n : ℕ} {u v : Fin n → α}
    (hu_anti : Antitone u) (hv_anti : Antitone v)
    (hu_pos : ∀ i, 0 < u i) (hv_pos : ∀ i, 0 < v i)
    (hne : u ≠ v)
    (hprod : ∀ k : Fin n, ∏ i ∈ Finset.Iic k, v i ≤ ∏ i ∈ Finset.Iic k, u i) :
    ∑ i : Fin n, v i < ∑ i : Fin n, u i := by
  refine sum_lt_sum_of_antitone_prefixProd_le hu_anti hv_anti hu_pos hv_pos hne fun k hk ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · rw [filter_lt_eq_Iic hk_pos hk]
    exact hprod ⟨k - 1, by omega⟩

/-- **Increasing-sequence reciprocal product majorization inequality:** if `(u_i)` and `(v_i)` are
distinct increasing (monotone) sequences of positive elements in an ordered field such that every
prefix product of `v` is at most the corresponding prefix product of `u`, then
`∑ i, (1 : α) / u i < ∑ i, (1 : α) / v i`. -/
theorem sum_inv_lt_sum_inv_of_monotone_prefixProd_le
    {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {n : ℕ} {u v : Fin n → α}
    (hu_mono : Monotone u) (hv_mono : Monotone v)
    (hu_pos : ∀ i, 0 < u i) (hv_pos : ∀ i, 0 < v i)
    (hne : u ≠ v)
    (hprod : ∀ k : ℕ, k ≤ n →
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), v i) ≤
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), u i) :
    ∑ i : Fin n, (1 : α) / u i < ∑ i : Fin n, (1 : α) / v i := by
  set u' : Fin n → α := fun i ↦ (1 : α) / v i
  set v' : Fin n → α := fun i ↦ (1 : α) / u i
  have hu'_anti : Antitone u' := fun i j hij ↦ one_div_le_one_div_of_le (hv_pos i) (hv_mono hij)
  have hv'_anti : Antitone v' := fun i j hij ↦ one_div_le_one_div_of_le (hu_pos i) (hu_mono hij)
  have hne' : u' ≠ v' := fun h ↦ hne <| funext fun i ↦ by
    have hi := congr_fun h i
    simp only [u', v', one_div, inv_inj] at hi
    exact hi.symm
  have hprod' : ∀ k : ℕ, k ≤ n →
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), v' i) ≤
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), u' i := by
    intro k hk
    have h_v : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), v' i) =
        1 / ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), u i := by simp [v']
    have h_u : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), u' i) =
        1 / ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), v i := by simp [u']
    rw [h_v, h_u]
    exact one_div_le_one_div_of_le (prod_pos fun i _ ↦ hv_pos i) (hprod k hk)
  exact sum_lt_sum_of_antitone_prefixProd_le hu'_anti hv'_anti
    (fun i ↦ div_pos one_pos (hv_pos i)) (fun i ↦ div_pos one_pos (hu_pos i)) hne' hprod'

/-- **Bridge to strict Karamata majorization over `ℝ`:** deduces the decreasing-sequence product
majorization inequality over `ℝ` directly from
`TauCeti.WeaklySubmajorizedBy.sum_comp_lt_of_antitone_strictConvexOn` via `Real.log` and
`Real.exp`. -/
theorem sum_lt_sum_of_antitone_prefixProd_le_real_via_karamata
    {n : ℕ} {u v : Fin n → ℝ}
    (hu_anti : Antitone u) (hv_anti : Antitone v)
    (hu_pos : ∀ i, 0 < u i) (hv_pos : ∀ i, 0 < v i)
    (hne : u ≠ v)
    (hprod : ∀ k : ℕ, k ≤ n →
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), v i) ≤
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), u i) :
    ∑ i : Fin n, v i < ∑ i : Fin n, u i := by
  set y : Fin n → ℝ := Real.log ∘ v
  set x : Fin n → ℝ := Real.log ∘ u
  have hy_anti : Antitone y := fun i j hij ↦ Real.log_le_log (hv_pos j) (hv_anti hij)
  have hx_anti : Antitone x := fun i j hij ↦ Real.log_le_log (hu_pos j) (hu_anti hij)
  have hyx : TauCeti.WeaklySubmajorizedBy y x := by
    rw [TauCeti.weaklySubmajorizedBy_iff, TauCeti.decSort_eq_self_of_antitone hy_anti,
      TauCeti.decSort_eq_self_of_antitone hx_anti]
    intro k
    rw [← TauCeti.prefixSum_min k y, ← TauCeti.prefixSum_min k x,
      TauCeti.prefixSum_def, TauCeti.prefixSum_def]
    simp only [y, x, Function.comp_apply]
    rw [← Real.log_prod (fun i _ ↦ (hv_pos i).ne'),
      ← Real.log_prod (fun i _ ↦ (hu_pos i).ne')]
    exact Real.log_le_log (prod_pos fun i _ ↦ hv_pos i) (hprod (min k n) (min_le_right k n))
  have hne_log : x ≠ y := fun h ↦ hne <| funext fun i ↦ by
    have hi := congr_fun h i
    simp only [x, y, Function.comp_apply] at hi
    exact Real.log_injOn_pos (hu_pos i) (hv_pos i) hi
  have hstrict := hyx.sum_comp_lt_of_antitone_strictConvexOn strictConvexOn_exp
    (Real.exp_strictMono.strictMonoOn Set.univ) (fun _ ↦ Set.mem_univ _)
    (fun _ ↦ Set.mem_univ _) hy_anti hx_anti hne_log
  simpa [y, x, Function.comp_apply, Real.exp_log (hv_pos _), Real.exp_log (hu_pos _)] using hstrict

/-- **Muirhead reciprocal sum inequality (`Fin l` form):** if `x a : Fin l → α` are distinct
monotone sequences of positive elements in an ordered field such that
`∏ i ∈ Iic k, a i ≤ ∏ i ∈ Iic k, x i` for all `k : Fin l`, then
`∑ i, (1 : α) / x i < ∑ i, (1 : α) / a i`. -/
theorem muirhead_inv_sum_lt_fin
    {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {l : ℕ} {x a : Fin l → α}
    (hx_mono : Monotone x) (ha_mono : Monotone a)
    (hx_pos : ∀ i, 0 < x i) (ha_pos : ∀ i, 0 < a i)
    (hne : x ≠ a)
    (hprod : ∀ k : Fin l, ∏ i ∈ Finset.Iic k, a i ≤ ∏ i ∈ Finset.Iic k, x i) :
    ∑ i : Fin l, (1 : α) / x i < ∑ i : Fin l, (1 : α) / a i := by
  refine sum_inv_lt_sum_inv_of_monotone_prefixProd_le hx_mono ha_mono hx_pos ha_pos hne ?_
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · rw [filter_lt_eq_Iic hk_pos hk]
    exact hprod ⟨k - 1, by omega⟩

/-- **Muirhead reciprocal sum inequality (shifted `Icc` form):** if `(x_i)_{i=m+1}^n` and
`(a_i)_{i=m+1}^n` are distinct monotone sequences of positive elements in an ordered field such
that `∏ i ∈ Icc (m + 1) (m + k), a i ≤ ∏ i ∈ Icc (m + 1) (m + k), x i` for all
`k ∈ Icc 1 (n - m)`, then `∑ i ∈ Icc (m + 1) n, (1 : α) / x i < ∑ i ∈ Icc (m + 1) n, (1 : α) / a i`.
-/
theorem muirhead_inv_sum_lt
    {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {m n : ℕ} (hmn : m ≤ n) {x a : ℕ → α}
    (hx_mono : MonotoneOn x (Finset.Icc (m + 1) n))
    (ha_mono : MonotoneOn a (Finset.Icc (m + 1) n))
    (hx_pos : ∀ i ∈ Finset.Icc (m + 1) n, 0 < x i)
    (ha_pos : ∀ i ∈ Finset.Icc (m + 1) n, 0 < a i)
    (hne : ∃ i ∈ Finset.Icc (m + 1) n, x i ≠ a i)
    (hprod : ∀ k ∈ Finset.Icc 1 (n - m),
      ∏ i ∈ Finset.Icc (m + 1) (m + k), a i ≤ ∏ i ∈ Finset.Icc (m + 1) (m + k), x i) :
    ∑ i ∈ Finset.Icc (m + 1) n, (1 : α) / x i < ∑ i ∈ Finset.Icc (m + 1) n, (1 : α) / a i := by
  set x' : Fin (n - m) → α := fun i ↦ x (m + 1 + i.1)
  set a' : Fin (n - m) → α := fun i ↦ a (m + 1 + i.1)
  have hmem : ∀ i : Fin (n - m), m + 1 + i.1 ∈ Finset.Icc (m + 1) n := fun i ↦
    mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩
  have hx'_mono : Monotone x' := fun i j hij ↦ hx_mono (hmem i) (hmem j) (by omega)
  have ha'_mono : Monotone a' := fun i j hij ↦ ha_mono (hmem i) (hmem j) (by omega)
  have hne' : x' ≠ a' := by
    obtain ⟨i, hi_mem, hi_ne⟩ := hne
    rcases mem_Icc.mp hi_mem with ⟨hi1, hi2⟩
    refine Function.ne_iff.mpr ⟨⟨i - (m + 1), by omega⟩, ?_⟩
    simpa [x', a', Nat.add_sub_cancel' hi1] using hi_ne
  have hprod' : ∀ k : ℕ, k ≤ n - m →
      (∏ i ∈ Finset.univ.filter (fun i : Fin (n - m) ↦ i.1 < k), a' i) ≤
        ∏ i ∈ Finset.univ.filter (fun i : Fin (n - m) ↦ i.1 < k), x' i := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · have hbij (f : ℕ → α) :
          (∏ i ∈ Finset.univ.filter (fun i : Fin (n - m) ↦ i.1 < k), f (m + 1 + i.1)) =
            ∏ j ∈ Finset.Icc (m + 1) (m + k), f j := by
        refine prod_bij (fun i _ ↦ m + 1 + i.1) ?_ (fun _ _ _ _ h ↦ Fin.ext (by omega))
          ?_ (fun _ _ ↦ rfl)
        · intro i hi
          have hik : i.1 < k := (mem_filter.mp hi).2
          exact mem_Icc.mpr ⟨by omega, by omega⟩
        · intro j hj
          rcases mem_Icc.mp hj with ⟨hj1, hj2⟩
          exact ⟨⟨j - (m + 1), by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
            by dsimp; omega⟩
      dsimp only [a', x']
      rw [hbij a, hbij x]
      exact hprod k (mem_Icc.mpr ⟨hk_pos, hk⟩)
  have hsum := sum_inv_lt_sum_inv_of_monotone_prefixProd_le hx'_mono ha'_mono
    (fun i ↦ hx_pos _ (hmem i)) (fun i ↦ ha_pos _ (hmem i)) hne' hprod'
  have hsum_bij (f : ℕ → α) :
      (∑ i : Fin (n - m), f (m + 1 + i.1)) = ∑ j ∈ Finset.Icc (m + 1) n, f j :=
    sum_bij (fun i _ ↦ m + 1 + i.1) (fun i _ ↦ hmem i)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun j hj ↦ by
        rcases mem_Icc.mp hj with ⟨hj1, hj2⟩
        exact ⟨⟨j - (m + 1), by omega⟩, mem_univ _, by dsimp; omega⟩)
      (fun _ _ ↦ rfl)
  rw [← hsum_bij (fun i ↦ (1 : α) / x i), ← hsum_bij (fun i ↦ (1 : α) / a i)]
  exact hsum

/-- **Sharpness counterexample for monotone sequences:** `(v₁, v₂) = (1, 7)` and
`(u₁, u₂) = (2, 4)` are increasing positive sequences with `v₁ < u₁` and `v₁ v₂ < u₁ u₂`, yet
`u₁ + u₂ < v₁ + v₂` (`6 < 8`). -/
theorem exists_monotone_prefixProd_lt_sum_gt
    {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] :
    ∃ u v : Fin 2 → α,
      u = ![2, 4] ∧ v = ![1, 7] ∧
      Monotone u ∧ Monotone v ∧ (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧ u ≠ v ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 →
        (∏ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ i.1 < k), v i) <
          ∏ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ i.1 < k), u i) ∧
      (∀ k : ℕ, k ≤ 2 →
        (∏ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ i.1 < k), v i) ≤
          ∏ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ i.1 < k), u i) ∧
      ∑ i : Fin 2, u i < ∑ i : Fin 2, v i := by
  have h2 : Finset.univ.filter (fun i : Fin 2 ↦ i.1 < 2) = Finset.univ := by
    ext i; simp only [mem_filter, mem_univ, true_and, iff_true]; exact i.isLt
  refine ⟨![2, 4], ![1, 7], rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all; norm_num
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro h; have h0 := congr_fun h 0; norm_num at h0
  · intro k hk1 hk2
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · rw [filter_lt_one_eq_singleton, prod_singleton, prod_singleton]; norm_num
    · rw [h2, Fin.prod_univ_two, Fin.prod_univ_two]; norm_num
  · intro k hk2
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · simp
    · rw [filter_lt_one_eq_singleton, prod_singleton, prod_singleton]; norm_num
    · rw [h2, Fin.prod_univ_two, Fin.prod_univ_two]; norm_num
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]; norm_num

end Papers.arxiv_2202_00191
