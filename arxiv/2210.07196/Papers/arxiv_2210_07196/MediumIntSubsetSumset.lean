module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun
   Zhou, "Small subsets with large sumset: Beyond the Cauchy–Davenport bound", arXiv:2210.07196,
   https://arxiv.org/abs/2210.07196, DOI: https://doi.org/10.1017/s0963548324000014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.Additive.AsymmetricLevSmeliansky
import Papers.arxiv_2210_07196.MediumIntCutSelection
import Papers.arxiv_2210_07196.MediumIntDenseSumset
import Papers.arxiv_2210_07196.MediumIntOrderEmb
import Papers.arxiv_2210_07196.MediumPollardReduction

/-!
# Unconditional Medium-Sized Subset Sumset Bound in $\mathbb{Z}$

This module proves the unconditional integer medium-subset Cauchy–Davenport theorem used as
Case 2B-Int in `Papers/arxiv_2210_07196/MediumSubsetBounds.lean`: there exists a universal
constant $C_{\mathrm{int}} > 0$ such that for all nonempty finite sets $A, B \subseteq \mathbb{Z}$
of equal cardinality $n$, there exist subsets $A' \subseteq A$ and $B' \subseteq B$ of size at
most $C_{\mathrm{int}} \sqrt{n}$ satisfying $|A' + B'| \ge 2n - 1$.

## Main declarations

* `Papers.arxiv_2210_07196.exists_int_medium_subset_sumset`

## Source correspondence

Internal supporting lemma for the integer reduction in Section 2.2 of
`main.tex` (`arXiv:2210.07196`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset Pointwise

namespace Papers.arxiv_2210_07196

/-! ### Baseline Sumset Bound, Outlier Recovery, and Greedy Cut Selection -/

private lemma card_add_ge_two_mul_sub_one {A B : Finset ℤ} (hA : A.Nonempty) (hB : B.Nonempty) :
    #A + #B - 1 ≤ #(A + B) := by
  let S₁ : Finset ℤ := A.image (· + B.min' hB)
  let S₂ : Finset ℤ := (B.erase (B.min' hB)).image (A.max' hA + ·)
  have hS₁ : S₁ ⊆ A + B := fun z hz ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_add.mpr ⟨a, ha, B.min' hB, Finset.min'_mem B hB, rfl⟩
  have hS₂ : S₂ ⊆ A + B := fun z hz ↦ by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_add.mpr ⟨A.max' hA, Finset.max'_mem A hA, b, Finset.erase_subset _ _ hb, rfl⟩
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hz₂
    have ha_le : a ≤ A.max' hA := Finset.le_max' A a ha
    have hb_gt : B.min' hB < b :=
      lt_of_le_of_ne (Finset.min'_le B b (Finset.erase_subset _ _ hb))
        (Finset.ne_of_mem_erase hb).symm
    linarith only [ha_le, hb_gt, heq]
  have hc₁ : #S₁ = #A := Finset.card_image_of_injective A fun _ _ h ↦ by linarith only [h]
  have hc₂ : #S₂ = #B - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by linarith only [h]),
      Finset.card_erase_of_mem (Finset.min'_mem B hB)]
  have hsub : S₁ ∪ S₂ ⊆ A + B := Finset.union_subset hS₁ hS₂
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hc₁, hc₂] at hc
  omega

private lemma sqrt_mul_le_two_sqrt (n : ℕ) (hn : 1 ≤ n) :
    ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  have hsq : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg (Nat.sqrt n))]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sqrt_le' n)
  have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  push_cast; linarith only [hsq, h1]

private lemma outlier_disjoint_recovery {A_out B_sub : Finset ℤ} {k_bad n : ℕ}
    (hk_pos : 1 ≤ k_bad) (hk_out : k_bad ≤ #A_out) (hk_B : 4 * k_bad ≤ #B_sub)
    (hn : 10 ^ 9 ≤ n) (hk_n : 10 ^ 6 * k_bad ≤ n) :
    ∃ A' ⊆ A_out, ∃ B' ⊆ B_sub,
      (#A' : ℝ) ≤ 4 * Real.sqrt (n : ℝ) ∧
      (#B' : ℝ) ≤ 4 * Real.sqrt (n : ℝ) ∧
      2 * k_bad ≤ #(A' + B') := by
  let m : ℕ := Nat.sqrt n + 1
  have hm_ge : 30000 ≤ m := by
    have : 30000 * 30000 ≤ n := by omega
    have := Nat.le_sqrt.mpr this
    omega
  have hm_sq : n < m ^ 2 := by simpa [m, sq] using Nat.lt_succ_sqrt n
  have hm_real : (m : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := sqrt_mul_le_two_sqrt n (by omega)
  by_cases hkm : k_bad < m
  · obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < #A_out)
    obtain ⟨B', hB'_sub, hB'_card⟩ := Finset.exists_subset_card_eq (by omega : 2 * k_bad ≤ #B_sub)
    refine ⟨{a₀}, Finset.singleton_subset_iff.mpr ha₀, B', hB'_sub, ?_, ?_, ?_⟩
    · have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
      simpa only [Finset.card_singleton, Nat.cast_one] using
        show (1 : ℝ) ≤ 4 * Real.sqrt (n : ℝ) by linarith only [h1]
    · have h1 : (#B' : ℝ) ≤ (2 * m : ℕ) := by exact_mod_cast (by omega : #B' ≤ 2 * m)
      push_cast at h1; linarith only [h1, hm_real]
    · have him : {a₀} + B' = B'.image (a₀ + ·) := by
        ext z; simp only [Finset.mem_add, Finset.mem_singleton, Finset.mem_image]
        exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨b, hb, by rw [← hab, ha]⟩,
          fun ⟨b, hb, heq⟩ ↦ ⟨a₀, rfl, b, hb, heq⟩⟩
      rw [him, Finset.card_image_of_injective _ fun _ _ h ↦ by linarith only [h], hB'_card]
  · push Not at hkm
    obtain ⟨A₀, hA₀_sub, hA₀_card⟩ := Finset.exists_subset_card_eq (hkm.trans hk_out)
    have hstep : ∀ t : ℕ, ∃ B' ⊆ B_sub,
        #B' ≤ t ∧ (2 * k_bad ≤ #(A₀ + B') ∨ t * (m / 2) ≤ #(A₀ + B')) := by
      intro t
      induction t with
      | zero => exact ⟨∅, Finset.empty_subset _, by simp, Or.inr (by simp)⟩
      | @succ t ih =>
        rcases ih with ⟨B_t, hB_t_sub, hB_t_card, hres⟩
        rcases hres with hdone | hprog
        · exact ⟨B_t, hB_t_sub, hB_t_card.trans (Nat.le_succ t), Or.inl hdone⟩
        · by_cases hdone : 2 * k_bad ≤ #(A₀ + B_t)
          · exact ⟨B_t, hB_t_sub, hB_t_card.trans (Nat.le_succ t), Or.inl hdone⟩
          · push Not at hdone
            let hits : ℤ → Finset ℤ := fun b ↦ A₀.filter fun a ↦ a + b ∉ A₀ + B_t
            have hsum_eq : ∑ b ∈ B_sub, #(hits b) =
                ∑ a ∈ A₀, #(B_sub.filter fun b ↦ a + b ∉ A₀ + B_t) := by
              simp_rw [hits, Finset.card_filter]; exact Finset.sum_comm
            have hper_a : ∀ a ∈ A₀, #B_sub - #(A₀ + B_t) ≤
                #(B_sub.filter fun b ↦ a + b ∉ A₀ + B_t) := fun a _ ↦ by
              have hmaps : Set.MapsTo (fun b ↦ a + b)
                  ((B_sub.filter fun b ↦ a + b ∈ A₀ + B_t : Finset ℤ) : Set ℤ)
                  ((A₀ + B_t : Finset ℤ) : Set ℤ) := fun b hb ↦ by
                rw [Finset.mem_coe, Finset.mem_filter] at hb; exact Finset.mem_coe.mpr hb.2
              have hin := Finset.card_le_card_of_injOn (fun b ↦ a + b) hmaps
                (fun _ _ _ _ h ↦ by linarith only [h])
              have hsplit := Finset.card_filter_add_card_filter_not (s := B_sub)
                (p := fun b ↦ a + b ∈ A₀ + B_t)
              omega
            have hsum_ge : m * (#B_sub - #(A₀ + B_t)) ≤ ∑ b ∈ B_sub, #(hits b) := by
              calc m * (#B_sub - #(A₀ + B_t))
                  = ∑ _a ∈ A₀, (#B_sub - #(A₀ + B_t)) := by simp [hA₀_card]
                _ ≤ ∑ a ∈ A₀, #(B_sub.filter fun b ↦ a + b ∉ A₀ + B_t) :=
                    Finset.sum_le_sum hper_a
                _ = ∑ b ∈ B_sub, #(hits b) := hsum_eq.symm
            have htwo_sum : m * #B_sub ≤ 2 * ∑ b ∈ B_sub, #(hits b) := by
              have hdiff : #B_sub ≤ 2 * (#B_sub - #(A₀ + B_t)) := by omega
              nlinarith only [hdiff, hsum_ge]
            have hex_b : ∃ b ∈ B_sub, m / 2 ≤ #(hits b) := by
              by_contra hno
              push Not at hno
              have hsum_lt : 2 * ∑ b ∈ B_sub, #(hits b) < m * #B_sub := by
                have hle : ∑ b ∈ B_sub, 2 * #(hits b) ≤ ∑ _b ∈ B_sub, (m - 1) :=
                  Finset.sum_le_sum fun b hb ↦ by have := hno b hb; omega
                rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hle
                have hB_pos : 1 ≤ #B_sub := by omega
                calc 2 * ∑ b ∈ B_sub, #(hits b) ≤ #B_sub * (m - 1) := hle
                  _ < #B_sub * m := Nat.mul_lt_mul_of_pos_left (by omega) hB_pos
                  _ = m * #B_sub := Nat.mul_comm _ _
              omega
            obtain ⟨b, hb_sub, hb_hits⟩ := hex_b
            let B_next : Finset ℤ := insert b B_t
            have hsub_add : A₀ + B_t ⊆ A₀ + B_next :=
              Finset.add_subset_add Finset.Subset.rfl (Finset.subset_insert b B_t)
            have hnew_sub : (hits b).image (· + b) ⊆ A₀ + B_next := fun z hz ↦ by
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
              exact Finset.mem_add.mpr ⟨a, (Finset.mem_filter.mp ha).1,
                b, Finset.mem_insert_self b B_t, rfl⟩
            have hdisj : Disjoint (A₀ + B_t) ((hits b).image (· + b)) := by
              rw [Finset.disjoint_left]
              intro z hz₁ hz₂
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz₂
              exact (Finset.mem_filter.mp ha).2 hz₁
            have hc_new : #((hits b).image (· + b)) = #(hits b) :=
              Finset.card_image_of_injective _ fun _ _ h ↦ by linarith only [h]
            have hc_next : #(A₀ + B_t) + #(hits b) ≤ #(A₀ + B_next) := by
              have hc := Finset.card_le_card (Finset.union_subset hsub_add hnew_sub)
              rwa [Finset.card_union_of_disjoint hdisj, hc_new] at hc
            refine ⟨B_next, Finset.insert_subset_iff.mpr ⟨hb_sub, hB_t_sub⟩,
              (Finset.card_insert_le b B_t).trans (by omega), Or.inr ?_⟩
            rw [Nat.succ_mul]
            omega
    obtain ⟨B', hB'_sub, hB'_card, hres⟩ := hstep m
    have hA₀_real : (#A₀ : ℝ) ≤ 4 * Real.sqrt (n : ℝ) := by
      rw [hA₀_card]; linarith only [hm_real, Real.sqrt_nonneg (n : ℝ)]
    have hB'_real : (#B' : ℝ) ≤ 4 * Real.sqrt (n : ℝ) := by
      have h1 : (#B' : ℝ) ≤ (m : ℝ) := by exact_mod_cast hB'_card
      linarith only [h1, hm_real, Real.sqrt_nonneg (n : ℝ)]
    refine ⟨A₀, hA₀_sub, B', hB'_sub, hA₀_real, hB'_real, ?_⟩
    rcases hres with hdone | hprog
    · exact hdone
    · have h3m : m ≤ 3 * (m / 2) := by omega
      have h3m2 : 3 * (m * (m / 2)) ≥ m ^ 2 := by nlinarith only [h3m]
      omega

private lemma rectified_int_pair_sumset {C_ih : ℝ} (hC : 12000 ≤ C_ih)
    {U V U'' V'' : Finset ℤ}
    (hUV : #U = #V) (hn_c : 10 ^ 8 ≤ #U)
    (hU''_sub : U'' ⊆ U) (hV''_sub : V'' ⊆ V)
    (hU''_ne : U''.Nonempty) (hV''_ne : V''.Nonempty) (hU''V'' : #U'' = #V'')
    (hloss : 400000 * (#U - #U'') ≤ #U)
    (hLU : 10 ^ 6 * (U''.max' hU''_ne - U''.min' hU''_ne).toNat ≤ (10 ^ 6 + 1) * #U'')
    (hLV : 10 ^ 6 * (V''.max' hV''_ne - V''.min' hV''_ne).toNat ≤ (10 ^ 6 + 1) * #V'')
    (h_ih : ∀ (k : ℕ), 1 ≤ k → k < #U → ∀ (X Y : Finset ℤ),
      X.Nonempty → Y.Nonempty → #X = k → #Y = k →
      ∃ X' ⊆ X, ∃ Y' ⊆ Y,
        (#X' : ℝ) ≤ C_ih * Real.sqrt (k : ℝ) ∧
        (#Y' : ℝ) ≤ C_ih * Real.sqrt (k : ℝ) ∧
        2 * k - 1 ≤ #(X' + Y')) :
    ∃ U' ⊆ U, ∃ V' ⊆ V,
      (#U' : ℝ) ≤ (C_ih / 30 + 10402) * Real.sqrt (#U : ℝ) ∧
      (#V' : ℝ) ≤ (C_ih / 30 + 10402) * Real.sqrt (#U : ℝ) ∧
      2 * #U - 1 ≤ #(U' + V') := by
  let n_c : ℕ := #U
  let u := U.orderEmbOfFin rfl
  let v := V.orderEmbOfFin hUV.symm
  obtain ⟨k_L, k_R, hkL_le, hkR_le, hn_mid_ge, hsplit⟩ :=
    choose_no_cuts_split hUV hn_c hU''_sub hV''_sub hU''_ne hV''_ne hU''V'' hloss hLU hLV
  have hkL_lt : k_L < n_c := by omega
  have hkR_lt : n_c - 1 - k_R < n_c := by omega
  obtain ⟨hH_lt, hleft_mid, hright_mid⟩ := hsplit hkL_lt hkR_lt (by omega)
  let u₀ : ℤ := u ⟨k_L, hkL_lt⟩
  let v₀ : ℤ := v ⟨k_L, hkL_lt⟩
  let u₁ : ℤ := u ⟨n_c - 1 - k_R, hkR_lt⟩
  let v₁ : ℤ := v ⟨n_c - 1 - k_R, hkR_lt⟩
  let I_mid : Finset (Fin n_c) :=
    Finset.univ.filter fun i : Fin n_c ↦ k_L ≤ (i : ℕ) ∧ (i : ℕ) ≤ n_c - 1 - k_R
  let U_mid : Finset ℤ := I_mid.image fun i ↦ u i - u₀
  let V_mid : Finset ℤ := I_mid.image fun i ↦ v i - v₀
  have hkLR_le_mid : k_L ≤ n_c - 1 - k_R := by dsimp only [n_c] at *; omega
  have h0U : (0 : ℤ) ∈ U_mid := Finset.mem_image.mpr
    ⟨⟨k_L, hkL_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hkLR_le_mid⟩, sub_self _⟩
  have h0V : (0 : ℤ) ∈ V_mid := Finset.mem_image.mpr
    ⟨⟨k_L, hkL_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hkLR_le_mid⟩, sub_self _⟩
  have hUM_ne : U_mid.Nonempty := ⟨0, h0U⟩
  have hVM_ne : V_mid.Nonempty := ⟨0, h0V⟩
  have hI_card : #I_mid = n_c - k_L - k_R := by
    have h1 := card_filter_Icc_Fin (n := n_c) (a := k_L) (b := n_c - 1 - k_R) (by omega) hkR_lt
    dsimp only [I_mid]; omega
  have hUM_card : #U_mid = n_c - k_L - k_R :=
    (Finset.card_image_of_injective _ fun _ _ h ↦ u.injective (by linarith only [h])).trans hI_card
  have hVM_card : #V_mid = n_c - k_L - k_R :=
    (Finset.card_image_of_injective _ fun _ _ h ↦ v.injective (by linarith only [h])).trans hI_card
  have hUM_nn : ∀ x ∈ U_mid, 0 ≤ x := fun x hx ↦ by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    have := u.monotone (show (⟨k_L, hkL_lt⟩ : Fin n_c) ≤ t from (Finset.mem_filter.mp ht).2.1)
    linarith only [this]
  have hVM_nn : ∀ y ∈ V_mid, 0 ≤ y := fun y hy ↦ by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    have := v.monotone (show (⟨k_L, hkL_lt⟩ : Fin n_c) ≤ t from (Finset.mem_filter.mp ht).2.1)
    linarith only [this]
  obtain ⟨UM'_sh, hUM'_sub, VM'_sh, hVM'_sub, hUM'_c, hVM'_c, hUM'_sum⟩ :=
    dense_int_no_cuts_sumset hUM_ne hVM_ne (by omega) (by omega) h0U h0V hUM_nn hVM_nn
      hH_lt hleft_mid hright_mid
  let UM' : Finset ℤ := UM'_sh.image (· + u₀)
  let VM' : Finset ℤ := VM'_sh.image (· + v₀)
  have hUM'_sub_U : UM' ⊆ U := fun x hx ↦ by
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (hUM'_sub hx₀)
    rw [sub_add_cancel]; exact Finset.orderEmbOfFin_mem U rfl t
  have hVM'_sub_V : VM' ⊆ V := fun y hy ↦ by
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (hVM'_sub hy₀)
    rw [sub_add_cancel]; exact Finset.orderEmbOfFin_mem V hUV.symm t
  have hUM'_card : (#UM' : ℝ) ≤ 10400 * Real.sqrt (n_c : ℝ) := by
    have h1 : (#UM' : ℝ) ≤ (#UM'_sh : ℝ) := by exact_mod_cast Finset.card_image_le
    have h2 : Real.sqrt (#U_mid : ℝ) ≤ Real.sqrt (n_c : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : #U_mid ≤ n_c))
    linarith only [h1, hUM'_c, h2]
  have hVM'_card : (#VM' : ℝ) ≤ 10400 * Real.sqrt (n_c : ℝ) := by
    have h1 : (#VM' : ℝ) ≤ (#VM'_sh : ℝ) := by exact_mod_cast Finset.card_image_le
    have h2 : Real.sqrt (#U_mid : ℝ) ≤ Real.sqrt (n_c : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : #U_mid ≤ n_c))
    linarith only [h1, hVM'_c, h2]
  have hUM'_sum_card : 2 * (n_c - k_L - k_R) - 1 ≤ #(UM' + VM') := by
    have him : UM' + VM' = (UM'_sh + VM'_sh).image (· + (u₀ + v₀)) := by
      ext z; simp only [Finset.mem_add, Finset.mem_image, UM', VM']
      constructor
      · rintro ⟨_, ⟨x₀, hx₀, rfl⟩, _, ⟨y₀, hy₀, rfl⟩, rfl⟩
        exact ⟨x₀ + y₀, ⟨x₀, hx₀, y₀, hy₀, rfl⟩, by ring⟩
      · rintro ⟨w, ⟨x₀, hx₀, y₀, hy₀, rfl⟩, rfl⟩
        exact ⟨x₀ + u₀, ⟨x₀, hx₀, rfl⟩, y₀ + v₀, ⟨y₀, hy₀, rfl⟩, by ring⟩
    rw [him, Finset.card_image_of_injective _ fun _ _ h ↦ by linarith only [h]]
    omega
  have hUM'_bounds : ∀ z ∈ UM' + VM', u₀ + v₀ ≤ z ∧ z ≤ u₁ + v₁ := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨tx, htx, rfl⟩ := Finset.mem_image.mp (hUM'_sub hx₀)
    obtain ⟨ty, hty, rfl⟩ := Finset.mem_image.mp (hVM'_sub hy₀)
    have htx_b := (Finset.mem_filter.mp htx).2
    have hty_b := (Finset.mem_filter.mp hty).2
    have hux_lo := u.monotone (show (⟨k_L, hkL_lt⟩ : Fin n_c) ≤ tx from htx_b.1)
    have hux_hi := u.monotone (show tx ≤ ⟨n_c - 1 - k_R, hkR_lt⟩ from htx_b.2)
    have hvy_lo := v.monotone (show (⟨k_L, hkL_lt⟩ : Fin n_c) ≤ ty from hty_b.1)
    have hvy_hi := v.monotone (show ty ≤ ⟨n_c - 1 - k_R, hkR_lt⟩ from hty_b.2)
    exact ⟨by linarith only [hux_lo, hvy_lo], by linarith only [hux_hi, hvy_hi]⟩
  have hleft_piece : ∃ UL' ⊆ U, ∃ VL' ⊆ V, ∃ S_L : Finset ℤ,
      S_L ⊆ UL' + VL' ∧ (#UL' : ℝ) ≤ C_ih * Real.sqrt (k_L : ℝ) + 1 ∧
      (#VL' : ℝ) ≤ C_ih * Real.sqrt (k_L : ℝ) + 1 ∧ 2 * k_L ≤ #S_L ∧
      (∀ z ∈ S_L, z < u₀ + v₀) := by
    by_cases hkL0 : k_L = 0
    · refine ⟨∅, Finset.empty_subset _, ∅, Finset.empty_subset _, ∅, Finset.empty_subset _, ?_, ?_,
        ?_, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
      · simp [hkL0]
      · simp [hkL0]
      · omega
    · have hkL_pos : 1 ≤ k_L := by omega
      let I_L : Finset (Fin n_c) := Finset.univ.filter fun i : Fin n_c ↦ (i : ℕ) < k_L
      let U_L : Finset ℤ := I_L.image u
      let V_L : Finset ℤ := I_L.image v
      have hIL_card : #I_L = k_L := by
        refine (Finset.card_nbij' (fun t : Fin n_c ↦ (t : ℕ))
          (fun d : ℕ ↦ (⟨d % n_c, Nat.mod_lt _ (by omega)⟩ : Fin n_c)) ?_ ?_ ?_ ?_).trans
          (Finset.card_range k_L)
        · intro t ht; rw [Finset.mem_coe, Finset.mem_filter] at ht
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr ht.2)
        · intro d hd; rw [Finset.mem_coe, Finset.mem_range] at hd
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; exact hd
        · intro t _; ext; dsimp only; exact Nat.mod_eq_of_lt t.2
        · intro d hd; rw [Finset.mem_coe, Finset.mem_range] at hd
          dsimp only; exact Nat.mod_eq_of_lt (by omega)
      have hUL_card : #U_L = k_L :=
        (Finset.card_image_of_injective _ u.injective).trans hIL_card
      have hVL_card : #V_L = k_L :=
        (Finset.card_image_of_injective _ v.injective).trans hIL_card
      have hUL_ne : U_L.Nonempty := Finset.card_pos.mp (by omega)
      have hVL_ne : V_L.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨UL₀, hUL₀_sub, VL₀, hVL₀_sub, hUL₀_c, hVL₀_c, hL_sum⟩ :=
        h_ih k_L hkL_pos (by omega) U_L V_L hUL_ne hVL_ne hUL_card hVL_card
      let u_top : ℤ := u ⟨k_L - 1, by omega⟩
      have hu_top_mem : u_top ∈ U := Finset.orderEmbOfFin_mem U rfl ⟨k_L - 1, by omega⟩
      have hv₀_mem : v₀ ∈ V := Finset.orderEmbOfFin_mem V hUV.symm ⟨k_L, hkL_lt⟩
      let UL' : Finset ℤ := insert u_top UL₀
      let VL' : Finset ℤ := insert v₀ VL₀
      let S_L : Finset ℤ := insert (u_top + v₀) (UL₀ + VL₀)
      have hUL'_sub : UL' ⊆ U := Finset.insert_subset_iff.mpr ⟨hu_top_mem,
        hUL₀_sub.trans (Finset.image_subset_iff.mpr fun t _ ↦ Finset.orderEmbOfFin_mem U rfl t)⟩
      have hVL'_sub : VL' ⊆ V := Finset.insert_subset_iff.mpr ⟨hv₀_mem,
        hVL₀_sub.trans (Finset.image_subset_iff.mpr fun t _ ↦
          Finset.orderEmbOfFin_mem V hUV.symm t)⟩
      have hSL_sub : S_L ⊆ UL' + VL' := Finset.insert_subset_iff.mpr
        ⟨Finset.mem_add.mpr ⟨u_top, Finset.mem_insert_self _ _, v₀, Finset.mem_insert_self _ _,
          rfl⟩, Finset.add_subset_add (Finset.subset_insert _ _) (Finset.subset_insert _ _)⟩
      have hSL_lt : ∀ z ∈ UL₀ + VL₀, z < u_top + v₀ := fun z hz ↦ by
        obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
        obtain ⟨tx, htx, rfl⟩ := Finset.mem_image.mp (hUL₀_sub hx)
        obtain ⟨ty, hty, rfl⟩ := Finset.mem_image.mp (hVL₀_sub hy)
        have htx_le : u tx ≤ u_top :=
          u.monotone (show tx ≤ ⟨k_L - 1, by omega⟩ from by
            have := (Finset.mem_filter.mp htx).2; change (tx : ℕ) ≤ k_L - 1; omega)
        have hty_lt : v ty < v₀ :=
          v.strictMono (show ty < ⟨k_L, hkL_lt⟩ from (Finset.mem_filter.mp hty).2)
        linarith only [htx_le, hty_lt]
      have hnot_mem : u_top + v₀ ∉ UL₀ + VL₀ := fun h ↦ lt_irrefl _ (hSL_lt _ h)
      have hSL_card : 2 * k_L ≤ #S_L := by
        rw [Finset.card_insert_of_notMem hnot_mem]; omega
      have hUL'_c : (#UL' : ℝ) ≤ C_ih * Real.sqrt (k_L : ℝ) + 1 := by
        have h1 : (#UL' : ℝ) ≤ (#UL₀ : ℝ) + 1 := by exact_mod_cast Finset.card_insert_le u_top UL₀
        linarith only [h1, hUL₀_c]
      have hVL'_c : (#VL' : ℝ) ≤ C_ih * Real.sqrt (k_L : ℝ) + 1 := by
        have h1 : (#VL' : ℝ) ≤ (#VL₀ : ℝ) + 1 := by exact_mod_cast Finset.card_insert_le v₀ VL₀
        linarith only [h1, hVL₀_c]
      refine ⟨UL', hUL'_sub, VL', hVL'_sub, S_L, hSL_sub, hUL'_c, hVL'_c, hSL_card, fun z hz ↦ ?_⟩
      have hu_top_lt : u_top < u₀ := u.strictMono (show (⟨k_L - 1, by omega⟩ : Fin n_c) <
        ⟨k_L, hkL_lt⟩ from by change k_L - 1 < k_L; omega)
      rcases Finset.mem_insert.mp hz with rfl | hz₀
      · linarith only [hu_top_lt]
      · exact (hSL_lt z hz₀).trans (by linarith only [hu_top_lt])
  have hright_piece : ∃ UR' ⊆ U, ∃ VR' ⊆ V, ∃ S_R : Finset ℤ,
      S_R ⊆ UR' + VR' ∧ (#UR' : ℝ) ≤ C_ih * Real.sqrt (k_R : ℝ) + 1 ∧
      (#VR' : ℝ) ≤ C_ih * Real.sqrt (k_R : ℝ) + 1 ∧ 2 * k_R ≤ #S_R ∧
      (∀ z ∈ S_R, u₁ + v₁ < z) := by
    by_cases hkR0 : k_R = 0
    · refine ⟨∅, Finset.empty_subset _, ∅, Finset.empty_subset _, ∅, Finset.empty_subset _, ?_, ?_,
        ?_, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
      · simp [hkR0]
      · simp [hkR0]
      · omega
    · have hkR_pos : 1 ≤ k_R := by omega
      let I_R : Finset (Fin n_c) := Finset.univ.filter fun i : Fin n_c ↦ n_c - k_R ≤ (i : ℕ)
      let U_R : Finset ℤ := I_R.image u
      let V_R : Finset ℤ := I_R.image v
      have hIR_card : #I_R = k_R := by
        refine (Finset.card_nbij' (fun t : Fin n_c ↦ (t : ℕ) - (n_c - k_R))
          (fun d : ℕ ↦ (⟨(n_c - k_R + d) % n_c, Nat.mod_lt _ (by omega)⟩ : Fin n_c))
          ?_ ?_ ?_ ?_).trans (Finset.card_range k_R)
        · intro t ht; rw [Finset.mem_coe, Finset.mem_filter] at ht
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; omega))
        · intro d hd; rw [Finset.mem_coe, Finset.mem_range] at hd
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · intro t ht; rw [Finset.mem_coe, Finset.mem_filter] at ht; ext; dsimp only
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        · intro d hd; rw [Finset.mem_coe, Finset.mem_range] at hd; dsimp only
          rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hUR_card : #U_R = k_R :=
        (Finset.card_image_of_injective _ u.injective).trans hIR_card
      have hVR_card : #V_R = k_R :=
        (Finset.card_image_of_injective _ v.injective).trans hIR_card
      have hUR_ne : U_R.Nonempty := Finset.card_pos.mp (by omega)
      have hVR_ne : V_R.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨UR₀, hUR₀_sub, VR₀, hVR₀_sub, hUR₀_c, hVR₀_c, hR_sum⟩ :=
        h_ih k_R hkR_pos (by omega) U_R V_R hUR_ne hVR_ne hUR_card hVR_card
      let v_bot : ℤ := v ⟨n_c - k_R, by omega⟩
      have hu₁_mem : u₁ ∈ U := Finset.orderEmbOfFin_mem U rfl ⟨n_c - 1 - k_R, hkR_lt⟩
      have hv_bot_mem : v_bot ∈ V := Finset.orderEmbOfFin_mem V hUV.symm ⟨n_c - k_R, by omega⟩
      let UR' : Finset ℤ := insert u₁ UR₀
      let VR' : Finset ℤ := insert v_bot VR₀
      let S_R : Finset ℤ := insert (u₁ + v_bot) (UR₀ + VR₀)
      have hUR'_sub : UR' ⊆ U := Finset.insert_subset_iff.mpr ⟨hu₁_mem,
        hUR₀_sub.trans (Finset.image_subset_iff.mpr fun t _ ↦ Finset.orderEmbOfFin_mem U rfl t)⟩
      have hVR'_sub : VR' ⊆ V := Finset.insert_subset_iff.mpr ⟨hv_bot_mem,
        hVR₀_sub.trans (Finset.image_subset_iff.mpr fun t _ ↦
          Finset.orderEmbOfFin_mem V hUV.symm t)⟩
      have hSR_sub : S_R ⊆ UR' + VR' := Finset.insert_subset_iff.mpr
        ⟨Finset.mem_add.mpr ⟨u₁, Finset.mem_insert_self _ _, v_bot, Finset.mem_insert_self _ _,
          rfl⟩, Finset.add_subset_add (Finset.subset_insert _ _) (Finset.subset_insert _ _)⟩
      have hSR_gt : ∀ z ∈ UR₀ + VR₀, u₁ + v_bot < z := fun z hz ↦ by
        obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
        obtain ⟨tx, htx, rfl⟩ := Finset.mem_image.mp (hUR₀_sub hx)
        obtain ⟨ty, hty, rfl⟩ := Finset.mem_image.mp (hVR₀_sub hy)
        have htx_gt : u₁ < u tx :=
          u.strictMono (show ⟨n_c - 1 - k_R, hkR_lt⟩ < tx from by
            have := (Finset.mem_filter.mp htx).2; change n_c - 1 - k_R < (tx : ℕ); omega)
        have hty_ge : v_bot ≤ v ty :=
          v.monotone (show ⟨n_c - k_R, by omega⟩ ≤ ty from (Finset.mem_filter.mp hty).2)
        linarith only [htx_gt, hty_ge]
      have hnot_mem : u₁ + v_bot ∉ UR₀ + VR₀ := fun h ↦ lt_irrefl _ (hSR_gt _ h)
      have hSR_card : 2 * k_R ≤ #S_R := by
        rw [Finset.card_insert_of_notMem hnot_mem]; omega
      have hUR'_c : (#UR' : ℝ) ≤ C_ih * Real.sqrt (k_R : ℝ) + 1 := by
        have h1 : (#UR' : ℝ) ≤ (#UR₀ : ℝ) + 1 := by exact_mod_cast Finset.card_insert_le u₁ UR₀
        linarith only [h1, hUR₀_c]
      have hVR'_c : (#VR' : ℝ) ≤ C_ih * Real.sqrt (k_R : ℝ) + 1 := by
        have h1 : (#VR' : ℝ) ≤ (#VR₀ : ℝ) + 1 := by exact_mod_cast Finset.card_insert_le v_bot VR₀
        linarith only [h1, hVR₀_c]
      refine ⟨UR', hUR'_sub, VR', hVR'_sub, S_R, hSR_sub, hUR'_c, hVR'_c, hSR_card, fun z hz ↦ ?_⟩
      have hv₁_lt : v₁ < v_bot := v.strictMono (show (⟨n_c - 1 - k_R, hkR_lt⟩ : Fin n_c) <
        ⟨n_c - k_R, by omega⟩ from by change n_c - 1 - k_R < n_c - k_R; omega)
      rcases Finset.mem_insert.mp hz with rfl | hz₀
      · linarith only [hv₁_lt]
      · exact (by linarith only [hv₁_lt] : u₁ + v₁ < u₁ + v_bot).trans (hSR_gt z hz₀)
  obtain ⟨UL', hUL'_sub, VL', hVL'_sub, S_L, hSL_sub, hUL'_c, hVL'_c, hSL_card, hSL_lt⟩ :=
    hleft_piece
  obtain ⟨UR', hUR'_sub, VR', hVR'_sub, S_R, hSR_sub, hUR'_c, hVR'_c, hSR_card, hSR_gt⟩ :=
    hright_piece
  let U' : Finset ℤ := UL' ∪ UM' ∪ UR'
  let V' : Finset ℤ := VL' ∪ VM' ∪ VR'
  have hdisj_LM : Disjoint S_L (UM' + VM') := Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦
    not_lt.mpr (hUM'_bounds z hz₂).1 (hSL_lt z hz₁)
  have hdisj_LR : Disjoint S_L S_R := Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
    have h1 := hSL_lt z hz₁
    have h2 := hSR_gt z hz₂
    have hle := u.monotone (show (⟨k_L, hkL_lt⟩ : Fin n_c) ≤ ⟨n_c - 1 - k_R, hkR_lt⟩ from by
      change k_L ≤ n_c - 1 - k_R; omega)
    have hlv := v.monotone (show (⟨k_L, hkL_lt⟩ : Fin n_c) ≤ ⟨n_c - 1 - k_R, hkR_lt⟩ from by
      change k_L ≤ n_c - 1 - k_R; omega)
    linarith only [h1, h2, hle, hlv]
  have hdisj_MR : Disjoint (UM' + VM') S_R := Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦
    not_lt.mpr (hUM'_bounds z hz₁).2 (hSR_gt z hz₂)
  have hsum_sub : S_L ∪ (UM' + VM') ∪ S_R ⊆ U' + V' := by
    refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · exact hSL_sub.trans (Finset.add_subset_add
        (Finset.subset_union_left.trans Finset.subset_union_left)
        (Finset.subset_union_left.trans Finset.subset_union_left))
    · exact Finset.add_subset_add
        (Finset.subset_union_right.trans Finset.subset_union_left)
        (Finset.subset_union_right.trans Finset.subset_union_left)
    · exact hSR_sub.trans (Finset.add_subset_add
        Finset.subset_union_right Finset.subset_union_right)
  have hsum_ge : 2 * #U - 1 ≤ #(U' + V') := by
    have hc := Finset.card_le_card hsum_sub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_LR, hdisj_MR⟩),
      Finset.card_union_of_disjoint hdisj_LM] at hc
    omega
  have hsqrt_kL : Real.sqrt (k_L : ℝ) ≤ Real.sqrt (n_c : ℝ) / 60 := by
    have hsq : Real.sqrt (3600 * (k_L : ℝ)) ≤ Real.sqrt (n_c : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 3600 * k_L ≤ n_c))
    have h3600 : Real.sqrt (3600 * (k_L : ℝ)) = 60 * Real.sqrt (k_L : ℝ) := by
      rw [show (3600 : ℝ) * (k_L : ℝ) = 60 ^ 2 * (k_L : ℝ) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    linarith only [hsq, h3600]
  have hsqrt_kR : Real.sqrt (k_R : ℝ) ≤ Real.sqrt (n_c : ℝ) / 60 := by
    have hsq : Real.sqrt (3600 * (k_R : ℝ)) ≤ Real.sqrt (n_c : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 3600 * k_R ≤ n_c))
    have h3600 : Real.sqrt (3600 * (k_R : ℝ)) = 60 * Real.sqrt (k_R : ℝ) := by
      rw [show (3600 : ℝ) * (k_R : ℝ) = 60 ^ 2 * (k_R : ℝ) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    linarith only [hsq, h3600]
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (n_c : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n_c))
  have hU'_c : (#U' : ℝ) ≤ (C_ih / 30 + 10402) * Real.sqrt (#U : ℝ) := by
    have hc : (#U' : ℝ) ≤ (#UL' : ℝ) + (#UM' : ℝ) + (#UR' : ℝ) := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hC_nn : 0 ≤ C_ih := by linarith only [hC]
    nlinarith only [hc, hUL'_c, hUM'_card, hUR'_c, hsqrt_kL, hsqrt_kR, h1_le_sqrt, hC_nn]
  have hV'_c : (#V' : ℝ) ≤ (C_ih / 30 + 10402) * Real.sqrt (#U : ℝ) := by
    have hc : (#V' : ℝ) ≤ (#VL' : ℝ) + (#VM' : ℝ) + (#VR' : ℝ) := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hC_nn : 0 ≤ C_ih := by linarith only [hC]
    nlinarith only [hc, hVL'_c, hVM'_card, hVR'_c, hsqrt_kL, hsqrt_kR, h1_le_sqrt, hC_nn]
  exact ⟨U', Finset.union_subset (Finset.union_subset hUL'_sub hUM'_sub_U) hUR'_sub,
    V', Finset.union_subset (Finset.union_subset hVL'_sub hVM'_sub_V) hVR'_sub,
    hU'_c, hV'_c, hsum_ge⟩

/-! ### Unconditional Medium-Subset Sumset Theorem in `ℤ` -/

/-- Unconditional medium-sized subset Cauchy–Davenport theorem in `ℤ`: there exists a universal
constant `C_int > 0` such that for all nonempty finite sets `A, B ⊆ ℤ` of equal size `n`, there
exist subsets `A' ⊆ A` and `B' ⊆ B` of cardinality at most `C_int * √n` satisfying
`|A' + B'| ≥ 2n - 1`. -/
theorem exists_int_medium_subset_sumset :
    ∃ C_int : ℝ, 0 < C_int ∧
      ∀ (A B : Finset ℤ), A.Nonempty → B.Nonempty → #A = #B →
        ∃ A' ⊆ A, ∃ B' ⊆ B,
          (#A' : ℝ) ≤ C_int * Real.sqrt (#A : ℝ) ∧
          (#B' : ℝ) ≤ C_int * Real.sqrt (#A : ℝ) ∧
          (2 : ℝ) * (#A : ℝ) - 1 ≤ (#(A' + B') : ℝ) := by
  obtain ⟨C_red, hC_red, hred⟩ := exists_int_medium_sumset_or_small_doubling
    (ε_keep := (1 / 10 ^ 6 : ℝ)) (η₂ := (1 / 10 ^ 6 : ℝ)) (by norm_num) (by norm_num)
  let C_int : ℝ := max C_red (10 ^ 5 : ℝ)
  have hC_pos : 0 < C_int := lt_of_lt_of_le (by norm_num) (le_max_right C_red (10 ^ 5))
  have hC_ge_red : C_red ≤ C_int := le_max_left _ _
  have hC_ge_10_5 : (10 ^ 5 : ℝ) ≤ C_int := le_max_right _ _
  refine ⟨C_int, hC_pos, ?_⟩
  have hstrong : ∀ n : ℕ, 1 ≤ n →
      ∀ (A B : Finset ℤ), A.Nonempty → B.Nonempty → #A = n → #B = n →
        ∃ A' ⊆ A, ∃ B' ⊆ B,
          (#A' : ℝ) ≤ C_int * Real.sqrt (n : ℝ) ∧
          (#B' : ℝ) ≤ C_int * Real.sqrt (n : ℝ) ∧
          2 * n - 1 ≤ #(A' + B') := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn A B hA hB hAn hBn
      by_cases hn_small : n ≤ 10 ^ 10
      · have hle_sqrt : (n : ℝ) ≤ (10 ^ 5 : ℝ) * Real.sqrt (n : ℝ) := by
          have h1 : ((n : ℝ) ^ 2) ≤ ((10 ^ 5 : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
            have hnat : n ^ 2 ≤ 10 ^ 10 * n := by nlinarith only [hn_small]
            have hr : (n : ℝ) ^ 2 ≤ (10 ^ 10 : ℝ) * (n : ℝ) := by exact_mod_cast hnat
            linarith only [hr]
          have hsq : Real.sqrt ((n : ℝ) ^ 2) ≤ Real.sqrt (((10 ^ 5 : ℝ) * Real.sqrt (n : ℝ)) ^ 2) :=
            Real.sqrt_le_sqrt h1
          rwa [Real.sqrt_sq (Nat.cast_nonneg n), Real.sqrt_sq (by positivity)] at hsq
        have hsqrt_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg n
        have hc : (n : ℝ) ≤ C_int * Real.sqrt (n : ℝ) := by
          nlinarith only [hle_sqrt, hC_ge_10_5, hsqrt_nn]
        refine ⟨A, Finset.Subset.rfl, B, Finset.Subset.rfl, ?_, ?_, ?_⟩
        · rwa [hAn]
        · rwa [hBn]
        · have := card_add_ge_two_mul_sub_one hA hB; omega
      · push Not at hn_small
        have hred_res := hred A B hA hB (by omega)
        rcases hred_res with ⟨A', hA', B', hB', hcA, hcB, hsum⟩ |
            ⟨A'', hA'', B'', hB'', hA''_ne, hB''_ne, hA''B'', hkeep, hdoub⟩
        · have hsqrt_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg n
          rw [hAn] at hcA hcB hsum
          have hcA' : (#A' : ℝ) ≤ C_int * Real.sqrt (n : ℝ) :=
            hcA.trans (mul_le_mul_of_nonneg_right hC_ge_red hsqrt_nn)
          have hcB' : (#B' : ℝ) ≤ C_int * Real.sqrt (n : ℝ) :=
            hcB.trans (mul_le_mul_of_nonneg_right hC_ge_red hsqrt_nn)
          have hsum_nat : 2 * n - 1 ≤ #(A' + B') := by
            have h1 : ((2 * n - 1 : ℕ) : ℝ) ≤ (#(A' + B') : ℝ) := by
              push_cast [show 1 ≤ 2 * n by omega]; exact hsum
            exact Nat.cast_le.mp h1
          exact ⟨A', hA', B', hB', hcA', hcB', hsum_nat⟩
        · let n'' : ℕ := #A''
          have hn''_ge : (10 ^ 6 - 1) * n ≤ 10 ^ 6 * n'' := by
            have h1 : (1 - (1 / 10 ^ 6 : ℝ)) * (n : ℝ) ≤ (n'' : ℝ) := by
              simpa [hAn, n''] using hkeep
            have h2 : ((10 ^ 6 - 1 : ℕ) : ℝ) * (n : ℝ) ≤ (10 ^ 6 : ℝ) * (n'' : ℝ) := by
              push_cast; linarith only [h1]
            exact Nat.cast_le.mp (by exact_mod_cast h2)
          have hsum''_le : 10 ^ 6 * #(A'' + B'') ≤ (2 * 10 ^ 6 + 1) * n'' := by
            have h1 : (#(A'' + B'') : ℝ) ≤ (2 + (1 / 10 ^ 6 : ℝ)) * (n'' : ℝ) := hdoub
            have h2 : (10 ^ 6 : ℝ) * (#(A'' + B'') : ℝ) ≤
                ((2 * 10 ^ 6 + 1 : ℕ) : ℝ) * (n'' : ℝ) := by
              push_cast; linarith only [h1]
            exact Nat.cast_le.mp (by exact_mod_cast h2)
          have hlev := PaperLib.Finset.max_sub_min_le_of_asymmetric_card_add_le hA''_ne hB''_ne
            (by omega) (by omega) (by omega)
          dsimp only at hlev
          let x₀ : ℤ := A''.min' hA''_ne
          let y₀ : ℤ := B''.min' hB''_ne
          let g : ℕ := Int.gcd ((A''.image (· - x₀)).gcd id) ((B''.image (· - y₀)).gcd id)
          have hg_dvd_A'' : ∀ a ∈ A'', (g : ℤ) ∣ a - x₀ := fun a ha ↦
            (Int.gcd_dvd_left _ _).trans
              (Finset.gcd_dvd (Finset.mem_image_of_mem (· - x₀) ha) : _ ∣ id (a - x₀))
          have hg_dvd_B'' : ∀ b ∈ B'', (g : ℤ) ∣ b - y₀ := fun b hb ↦
            (Int.gcd_dvd_right _ _).trans
              (Finset.gcd_dvd (Finset.mem_image_of_mem (· - y₀) hb) : _ ∣ id (b - y₀))
          have hg_pos : 1 ≤ g := by
            by_contra hg0
            have hge0 : g = 0 := by omega
            have hsub_le : A'' ⊆ {x₀} := fun a ha ↦ by
              have hd := hg_dvd_A'' a ha
              rw [hge0, Int.natCast_zero, zero_dvd_iff] at hd
              exact Finset.mem_singleton.mpr (sub_eq_zero.mp hd)
            have := Finset.card_le_card hsub_le
            rw [Finset.card_singleton] at this
            omega
          change max ((A''.max' hA''_ne - x₀).toNat / g) ((B''.max' hB''_ne - y₀).toNat / g) +
            min #A'' #B'' ≤ #(A'' + B'') at hlev
          have hmin_eq : min #A'' #B'' = n'' := by
            rw [hA''B'']; exact (min_self _).trans hA''B''.symm
          have hLA_div : (A''.max' hA''_ne - x₀).toNat / g + n'' ≤ #(A'' + B'') :=
            (Nat.add_le_add_right (le_max_left _ _) n'').trans (hmin_eq ▸ hlev)
          have hLB_div : (B''.max' hB''_ne - y₀).toNat / g + n'' ≤ #(A'' + B'') :=
            (Nat.add_le_add_right (le_max_right _ _) n'').trans (hmin_eq ▸ hlev)
          have hLA_le : 10 ^ 6 * ((A''.max' hA''_ne - x₀).toNat / g) ≤ (10 ^ 6 + 1) * n'' := by
            have h1 := Nat.mul_le_mul_left (10 ^ 6) hLA_div
            rw [Nat.mul_add] at h1
            linarith only [h1, hsum''_le]
          have hLB_le : 10 ^ 6 * ((B''.max' hB''_ne - y₀).toNat / g) ≤ (10 ^ 6 + 1) * n'' := by
            have h1 := Nat.mul_le_mul_left (10 ^ 6) hLB_div
            rw [Nat.mul_add] at h1
            linarith only [h1, hsum''_le]
          let A_cong : Finset ℤ := A.filter fun a ↦ (g : ℤ) ∣ a - x₀
          let B_cong : Finset ℤ := B.filter fun b ↦ (g : ℤ) ∣ b - y₀
          have hA''_sub_cong : A'' ⊆ A_cong := fun a ha ↦
            Finset.mem_filter.mpr ⟨hA'' ha, hg_dvd_A'' a ha⟩
          have hB''_sub_cong : B'' ⊆ B_cong := fun b hb ↦
            Finset.mem_filter.mpr ⟨hB'' hb, hg_dvd_B'' b hb⟩
          let k_A : ℕ := #(A \ A_cong)
          let k_B : ℕ := #(B \ B_cong)
          let k_bad : ℕ := max k_A k_B
          have hA_split : k_A + #A_cong = n := by
            have h1 := Finset.card_sdiff_add_card_inter A A_cong
            rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _), hAn] at h1
            exact h1
          have hB_split : k_B + #B_cong = n := by
            have h1 := Finset.card_sdiff_add_card_inter B B_cong
            rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _), hBn] at h1
            exact h1
          have hk_A_le : k_A ≤ n - n'' := by
            have h2 := Finset.card_le_card hA''_sub_cong
            dsimp only [n''] at *; omega
          have hk_B_le : k_B ≤ n - n'' := by
            have h2 := Finset.card_le_card hB''_sub_cong
            dsimp only [n''] at *; omega
          have hk_bad_le : 10 ^ 6 * k_bad ≤ n := by
            have hk_le : k_bad ≤ n - n'' := max_le hk_A_le hk_B_le
            have hn''_le_n : n'' ≤ n := by
              have hsub := Finset.card_le_card hA''; dsimp only [n'']; omega
            have hsub_bound : 10 ^ 6 * (n - n'') ≤ n := by
              have h1 := Nat.mul_le_mul_left (10 ^ 6) (Nat.le_refl (n - n''))
              rw [Nat.mul_sub_left_distrib]
              omega
            exact (Nat.mul_le_mul_left (10 ^ 6) hk_le).trans hsub_bound
          let n_c : ℕ := n - k_bad
          have hn_c_ge_n'' : n'' ≤ n_c := by
            have hn''_le_n : n'' ≤ n := by
              have hsub := Finset.card_le_card hA''; dsimp only [n'']; omega
            have hk_le : k_bad ≤ n - n'' := max_le hk_A_le hk_B_le
            dsimp only [n_c]; omega
          have hA_cong_ge : n_c ≤ #A_cong := by omega
          have hB_cong_ge : n_c ≤ #B_cong := by omega
          obtain ⟨A_ex, hA_ex_sub, hA_ex_card⟩ := Finset.exists_subset_card_eq
            (show n_c - #A'' ≤ #(A_cong \ A'') by
              rw [Finset.card_sdiff_of_subset hA''_sub_cong]; omega)
          obtain ⟨B_ex, hB_ex_sub, hB_ex_card⟩ := Finset.exists_subset_card_eq
            (show n_c - #B'' ≤ #(B_cong \ B'') by
              rw [Finset.card_sdiff_of_subset hB''_sub_cong]; omega)
          let A_c : Finset ℤ := A'' ∪ A_ex
          let B_c : Finset ℤ := B'' ∪ B_ex
          have hA_c_sub : A_c ⊆ A_cong :=
            Finset.union_subset hA''_sub_cong (hA_ex_sub.trans Finset.sdiff_subset)
          have hB_c_sub : B_c ⊆ B_cong :=
            Finset.union_subset hB''_sub_cong (hB_ex_sub.trans Finset.sdiff_subset)
          have hA_c_card : #A_c = n_c := by
            have hdisj : Disjoint A'' A_ex := Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦
              (Finset.mem_sdiff.mp (hA_ex_sub hz₂)).2 hz₁
            rw [Finset.card_union_of_disjoint hdisj, hA_ex_card]; omega
          have hB_c_card : #B_c = n_c := by
            have hdisj : Disjoint B'' B_ex := Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦
              (Finset.mem_sdiff.mp (hB_ex_sub hz₂)).2 hz₁
            rw [Finset.card_union_of_disjoint hdisj, hB_ex_card]; omega
          have hA_c_ne : A_c.Nonempty := ⟨x₀, Finset.mem_union_left _ (Finset.min'_mem A'' hA''_ne)⟩
          have hB_c_ne : B_c.Nonempty := ⟨y₀, Finset.mem_union_left _ (Finset.min'_mem B'' hB''_ne)⟩
          let x_min : ℤ := A_c.min' hA_c_ne
          let y_min : ℤ := B_c.min' hB_c_ne
          have hgx_min : (g : ℤ) ∣ x_min - x₀ :=
            (Finset.mem_filter.mp (hA_c_sub (Finset.min'_mem A_c hA_c_ne))).2
          have hgy_min : (g : ℤ) ∣ y_min - y₀ :=
            (Finset.mem_filter.mp (hB_c_sub (Finset.min'_mem B_c hB_c_ne))).2
          have hg_dvd_A_c : ∀ a ∈ A_c, (g : ℤ) ∣ a - x_min := fun a ha ↦ by
            have hga := (Finset.mem_filter.mp (hA_c_sub ha)).2
            simpa [sub_sub_sub_cancel_right] using dvd_sub hga hgx_min
          have hg_dvd_B_c : ∀ b ∈ B_c, (g : ℤ) ∣ b - y_min := fun b hb ↦ by
            have hgb := (Finset.mem_filter.mp (hB_c_sub hb)).2
            simpa [sub_sub_sub_cancel_right] using dvd_sub hgb hgy_min
          let fA : ℤ → ℤ := fun a ↦ (a - x_min) / (g : ℤ)
          let fB : ℤ → ℤ := fun b ↦ (b - y_min) / (g : ℤ)
          let U : Finset ℤ := A_c.image fA
          let V : Finset ℤ := B_c.image fB
          let U'' : Finset ℤ := A''.image fA
          let V'' : Finset ℤ := B''.image fB
          have hfA_inj : Set.InjOn fA (A_c : Set ℤ) := fun a₁ ha₁ a₂ ha₂ heq ↦ by
            rcases hg_dvd_A_c a₁ ha₁ with ⟨k₁, hk₁⟩
            rcases hg_dvd_A_c a₂ ha₂ with ⟨k₂, hk₂⟩
            dsimp only [fA] at heq
            rw [hk₁, Int.mul_ediv_cancel_left _ (by omega),
              hk₂, Int.mul_ediv_cancel_left _ (by omega)] at heq
            rw [heq] at hk₁; linarith only [hk₁, hk₂]
          have hfB_inj : Set.InjOn fB (B_c : Set ℤ) := fun b₁ hb₁ b₂ hb₂ heq ↦ by
            rcases hg_dvd_B_c b₁ hb₁ with ⟨k₁, hk₁⟩
            rcases hg_dvd_B_c b₂ hb₂ with ⟨k₂, hk₂⟩
            dsimp only [fB] at heq
            rw [hk₁, Int.mul_ediv_cancel_left _ (by omega),
              hk₂, Int.mul_ediv_cancel_left _ (by omega)] at heq
            rw [heq] at hk₁; linarith only [hk₁, hk₂]
          have hU_card : #U = n_c := (Finset.card_image_of_injOn hfA_inj).trans hA_c_card
          have hV_card : #V = n_c := (Finset.card_image_of_injOn hfB_inj).trans hB_c_card
          have hU''_card : #U'' = n'' :=
            Finset.card_image_of_injOn (hfA_inj.mono Finset.subset_union_left)
          have hV''_card : #V'' = n'' :=
            (Finset.card_image_of_injOn (hfB_inj.mono Finset.subset_union_left)).trans hA''B''.symm
          have hU''_ne : U''.Nonempty := hA''_ne.image fA
          have hV''_ne : V''.Nonempty := hB''_ne.image fB
          have hU''_span : (U''.max' hU''_ne - U''.min' hU''_ne).toNat =
              (A''.max' hA''_ne - x₀).toNat / g := by
            have hg_pos_z : (0 : ℤ) < (g : ℤ) := by omega
            have hmax_eq : U''.max' hU''_ne = fA (A''.max' hA''_ne) := le_antisymm
              (Finset.max'_le U'' hU''_ne _ fun z hz ↦ by
                obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
                exact Int.ediv_le_ediv hg_pos_z (sub_le_sub_right (Finset.le_max' A'' a ha) _))
              (Finset.le_max' U'' _ (Finset.mem_image_of_mem fA (Finset.max'_mem A'' hA''_ne)))
            have hmin_eq : U''.min' hU''_ne = fA x₀ := le_antisymm
              (Finset.min'_le U'' _ (Finset.mem_image_of_mem fA (Finset.min'_mem A'' hA''_ne)))
              (Finset.le_min' U'' hU''_ne _ fun z hz ↦ by
                obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
                exact Int.ediv_le_ediv hg_pos_z (sub_le_sub_right (Finset.min'_le A'' a ha) _))
            rcases hg_dvd_A_c (A''.max' hA''_ne)
              (Finset.mem_union_left _ (Finset.max'_mem A'' hA''_ne))
              with ⟨k₁, hk₁⟩
            rcases hg_dvd_A_c x₀ (Finset.mem_union_left _ (Finset.min'_mem A'' hA''_ne))
              with ⟨k₂, hk₂⟩
            have hdiff_eq : A''.max' hA''_ne - x₀ = (g : ℤ) * (k₁ - k₂) := by
              linarith only [hk₁, hk₂]
            have hf_diff : U''.max' hU''_ne - U''.min' hU''_ne = k₁ - k₂ := by
              rw [hmax_eq, hmin_eq]; dsimp only [fA]
              rw [hk₁, hk₂, Int.mul_ediv_cancel_left _ (by omega),
                Int.mul_ediv_cancel_left _ (by omega)]
            have hle_diff : 0 ≤ k₁ - k₂ := by
              have := Finset.min'_le A'' (A''.max' hA''_ne) (Finset.max'_mem A'' hA''_ne)
              nlinarith only [hdiff_eq, this, hg_pos_z]
            have hnat_eq : (A''.max' hA''_ne - x₀).toNat = g * (k₁ - k₂).toNat := by
              zify; rw [hdiff_eq, Int.toNat_of_nonneg (mul_nonneg (by omega) hle_diff),
                Int.toNat_of_nonneg hle_diff]
            rw [hf_diff, hnat_eq, Nat.mul_div_right _ hg_pos]
          have hV''_span : (V''.max' hV''_ne - V''.min' hV''_ne).toNat =
              (B''.max' hB''_ne - y₀).toNat / g := by
            have hg_pos_z : (0 : ℤ) < (g : ℤ) := by omega
            have hmax_eq : V''.max' hV''_ne = fB (B''.max' hB''_ne) := le_antisymm
              (Finset.max'_le V'' hV''_ne _ fun z hz ↦ by
                obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
                exact Int.ediv_le_ediv hg_pos_z (sub_le_sub_right (Finset.le_max' B'' b hb) _))
              (Finset.le_max' V'' _ (Finset.mem_image_of_mem fB (Finset.max'_mem B'' hB''_ne)))
            have hmin_eq : V''.min' hV''_ne = fB y₀ := le_antisymm
              (Finset.min'_le V'' _ (Finset.mem_image_of_mem fB (Finset.min'_mem B'' hB''_ne)))
              (Finset.le_min' V'' hV''_ne _ fun z hz ↦ by
                obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
                exact Int.ediv_le_ediv hg_pos_z (sub_le_sub_right (Finset.min'_le B'' b hb) _))
            rcases hg_dvd_B_c (B''.max' hB''_ne)
              (Finset.mem_union_left _ (Finset.max'_mem B'' hB''_ne))
              with ⟨k₁, hk₁⟩
            rcases hg_dvd_B_c y₀ (Finset.mem_union_left _ (Finset.min'_mem B'' hB''_ne))
              with ⟨k₂, hk₂⟩
            have hdiff_eq : B''.max' hB''_ne - y₀ = (g : ℤ) * (k₁ - k₂) := by
              linarith only [hk₁, hk₂]
            have hf_diff : V''.max' hV''_ne - V''.min' hV''_ne = k₁ - k₂ := by
              rw [hmax_eq, hmin_eq]; dsimp only [fB]
              rw [hk₁, hk₂, Int.mul_ediv_cancel_left _ (by omega),
                Int.mul_ediv_cancel_left _ (by omega)]
            have hle_diff : 0 ≤ k₁ - k₂ := by
              have := Finset.min'_le B'' (B''.max' hB''_ne) (Finset.max'_mem B'' hB''_ne)
              nlinarith only [hdiff_eq, this, hg_pos_z]
            have hnat_eq : (B''.max' hB''_ne - y₀).toNat = g * (k₁ - k₂).toNat := by
              zify; rw [hdiff_eq, Int.toNat_of_nonneg (mul_nonneg (by omega) hle_diff),
                Int.toNat_of_nonneg hle_diff]
            rw [hf_diff, hnat_eq, Nat.mul_div_right _ hg_pos]
          have hih_rec : ∀ k : ℕ, 1 ≤ k → k < #U → ∀ (X Y : Finset ℤ),
              X.Nonempty → Y.Nonempty → #X = k → #Y = k →
              ∃ X' ⊆ X, ∃ Y' ⊆ Y,
                (#X' : ℝ) ≤ C_int * Real.sqrt (k : ℝ) ∧
                (#Y' : ℝ) ≤ C_int * Real.sqrt (k : ℝ) ∧
                2 * k - 1 ≤ #(X' + Y') := fun k hk1 hklt X Y hX hY hXk hYk ↦
            ih k (by omega) hk1 X Y hX hY hXk hYk
          obtain ⟨U', hU'_sub, V', hV'_sub, hU'_c, hV'_c, hUV'_sum⟩ :=
            rectified_int_pair_sumset (C_ih := C_int) (U := U) (V := V) (U'' := U'') (V'' := V'')
              (by linarith only [hC_ge_10_5])
              (by rw [hU_card, hV_card]) (by omega)
              (Finset.image_subset_image Finset.subset_union_left)
              (Finset.image_subset_image Finset.subset_union_left)
              hU''_ne hV''_ne (by omega) (by rw [hU_card, hU''_card]; omega)
              (by rw [hU''_span, hU''_card]; exact hLA_le)
              (by rw [hV''_span, hV''_card]; exact hLB_le)
              hih_rec
          let invA : ℤ → ℤ := fun u ↦ x_min + (g : ℤ) * u
          let invB : ℤ → ℤ := fun v ↦ y_min + (g : ℤ) * v
          let A'_c : Finset ℤ := U'.image invA
          let B'_c : Finset ℤ := V'.image invB
          have hA'_c_sub : A'_c ⊆ A := fun a ha ↦ by
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp (hU'_sub hu)
            rcases hg_dvd_A_c a₀ ha₀ with ⟨k, hk⟩
            have hinv : invA (fA a₀) = a₀ := by
              dsimp only [invA, fA]; rw [hk, Int.mul_ediv_cancel_left _ (by omega)]
              linarith only [hk]
            rw [hinv]; exact (Finset.mem_filter.mp (hA_c_sub ha₀)).1
          have hB'_c_sub : B'_c ⊆ B := fun b hb ↦ by
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
            obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp (hV'_sub hv)
            rcases hg_dvd_B_c b₀ hb₀ with ⟨k, hk⟩
            have hinv : invB (fB b₀) = b₀ := by
              dsimp only [invB, fB]; rw [hk, Int.mul_ediv_cancel_left _ (by omega)]
              linarith only [hk]
            rw [hinv]; exact (Finset.mem_filter.mp (hB_c_sub hb₀)).1
          have hAB'_c_sum : 2 * n_c - 1 ≤ #(A'_c + B'_c) := by
            have him : A'_c + B'_c = (U' + V').image fun w ↦ x_min + y_min + (g : ℤ) * w := by
              ext z; simp only [Finset.mem_add, Finset.mem_image, A'_c, B'_c, invA, invB]
              constructor
              · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
                exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, by ring⟩
              · rintro ⟨w, ⟨u, hu, v, hv, rfl⟩, rfl⟩
                exact ⟨x_min + (g : ℤ) * u, ⟨u, hu, rfl⟩, y_min + (g : ℤ) * v, ⟨v, hv, rfl⟩,
                  by ring⟩
            rw [him, Finset.card_image_of_injective _ fun x₁ x₂ h ↦ by
              have hmul : (g : ℤ) * x₁ = (g : ℤ) * x₂ := by linarith only [h]
              exact mul_left_cancel₀ (by omega : (g : ℤ) ≠ 0) hmul]
            rw [hU_card] at hUV'_sum; omega
          have hAB'_c_cong : ∀ z ∈ A'_c + B'_c, (g : ℤ) ∣ z - (x₀ + y₀) := fun z hz ↦ by
            obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
            have h1 : invA u - x₀ = (x_min - x₀) + (g : ℤ) * u := by dsimp [invA]; ring
            have h2 : invB v - y₀ = (y_min - y₀) + (g : ℤ) * v := by dsimp [invB]; ring
            have hga : (g : ℤ) ∣ invA u - x₀ := h1 ▸ dvd_add hgx_min (dvd_mul_right _ _)
            have hgb : (g : ℤ) ∣ invB v - y₀ := h2 ▸ dvd_add hgy_min (dvd_mul_right _ _)
            simpa [add_sub_add_comm] using dvd_add hga hgb
          have hsqrt_nc : Real.sqrt (#U : ℝ) ≤ Real.sqrt (n : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast (by rw [hU_card]; omega : #U ≤ n))
          have hA'_c_card : (#A'_c : ℝ) ≤ (C_int / 30 + 10402) * Real.sqrt (n : ℝ) :=
            (Nat.cast_le.mpr Finset.card_image_le).trans
              (hU'_c.trans (mul_le_mul_of_nonneg_left hsqrt_nc (by positivity)))
          have hB'_c_card : (#B'_c : ℝ) ≤ (C_int / 30 + 10402) * Real.sqrt (n : ℝ) :=
            (Nat.cast_le.mpr Finset.card_image_le).trans
              (hV'_c.trans (mul_le_mul_of_nonneg_left hsqrt_nc (by positivity)))
          have hout_res : ∃ A_o ⊆ A, ∃ B_o ⊆ B,
              (#A_o : ℝ) ≤ 4 * Real.sqrt (n : ℝ) ∧ (#B_o : ℝ) ≤ 4 * Real.sqrt (n : ℝ) ∧
              2 * k_bad ≤ #(A_o + B_o) ∧ ∀ z ∈ A_o + B_o, ¬ ((g : ℤ) ∣ z - (x₀ + y₀)) := by
            by_cases hk0 : k_bad = 0
            · exact ⟨∅, Finset.empty_subset _, ∅, Finset.empty_subset _,
                by simp only [Finset.card_empty, Nat.cast_zero]; positivity,
                by simp only [Finset.card_empty, Nat.cast_zero]; positivity,
                by omega, fun _ h ↦ absurd h (by simp)⟩
            · have hk_pos : 1 ≤ k_bad := by omega
              rcases le_total k_A k_B with hle | hge
              · have hkB_eq : k_bad = k_B := max_eq_right hle
                obtain ⟨Bo, hBo_sub, Ao, hAo_sub, hBo_c, hAo_c, ho_sum⟩ :=
                  outlier_disjoint_recovery hk_pos (by omega : k_bad ≤ #(B \ B_cong))
                    (by omega : 4 * k_bad ≤ #A'') (by omega) hk_bad_le
                refine ⟨Ao, hAo_sub.trans hA'', Bo, hBo_sub.trans Finset.sdiff_subset,
                  hAo_c, hBo_c, by rwa [add_comm Ao Bo], fun z hz hzdvd ↦ ?_⟩
                obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
                have hga : (g : ℤ) ∣ a - x₀ := hg_dvd_A'' a (hAo_sub ha)
                have hgb_not : ¬ ((g : ℤ) ∣ b - y₀) :=
                  fun h ↦ (Finset.mem_sdiff.mp (hBo_sub hb)).2
                    (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hBo_sub hb)).1, h⟩)
                have hgb : (g : ℤ) ∣ b - y₀ := by
                  rw [show b - y₀ = (a + b - (x₀ + y₀)) - (a - x₀) by ring]
                  exact dvd_sub hzdvd hga
                exact hgb_not hgb
              · have hkA_eq : k_bad = k_A := max_eq_left hge
                obtain ⟨Ao, hAo_sub, Bo, hBo_sub, hAo_c, hBo_c, ho_sum⟩ :=
                  outlier_disjoint_recovery hk_pos (by omega : k_bad ≤ #(A \ A_cong))
                    (by omega : 4 * k_bad ≤ #B'') (by omega) hk_bad_le
                refine ⟨Ao, hAo_sub.trans Finset.sdiff_subset, Bo, hBo_sub.trans hB'',
                  hAo_c, hBo_c, ho_sum, fun z hz hzdvd ↦ ?_⟩
                obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
                have hgb : (g : ℤ) ∣ b - y₀ := hg_dvd_B'' b (hBo_sub hb)
                have hga_not : ¬ ((g : ℤ) ∣ a - x₀) :=
                  fun h ↦ (Finset.mem_sdiff.mp (hAo_sub ha)).2
                    (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hAo_sub ha)).1, h⟩)
                have hga : (g : ℤ) ∣ a - x₀ := by
                  rw [show a - x₀ = (a + b - (x₀ + y₀)) - (b - y₀) by ring]
                  exact dvd_sub hzdvd hgb
                exact hga_not hga
          obtain ⟨A_o, hA_o_sub, B_o, hB_o_sub, hA_o_c, hB_o_c, ho_sum, ho_disj⟩ := hout_res
          let A' : Finset ℤ := A'_c ∪ A_o
          let B' : Finset ℤ := B'_c ∪ B_o
          have hdisj : Disjoint (A'_c + B'_c) (A_o + B_o) := Finset.disjoint_left.mpr
            fun z hz₁ hz₂ ↦ ho_disj z hz₂ (hAB'_c_cong z hz₁)
          have hsum_sub : (A'_c + B'_c) ∪ (A_o + B_o) ⊆ A' + B' := Finset.union_subset
            (Finset.add_subset_add Finset.subset_union_left Finset.subset_union_left)
            (Finset.add_subset_add Finset.subset_union_right Finset.subset_union_right)
          have hsum_final : 2 * n - 1 ≤ #(A' + B') := by
            have hc := Finset.card_le_card hsum_sub
            rw [Finset.card_union_of_disjoint hdisj] at hc
            omega
          have hA'_final : (#A' : ℝ) ≤ C_int * Real.sqrt (n : ℝ) := by
            have h1 : (#A' : ℝ) ≤ (#A'_c : ℝ) + (#A_o : ℝ) := by
              exact_mod_cast Finset.card_union_le A'_c A_o
            have hsq_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg n
            nlinarith only [h1, hA'_c_card, hA_o_c, hC_ge_10_5, hsq_nn]
          have hB'_final : (#B' : ℝ) ≤ C_int * Real.sqrt (n : ℝ) := by
            have h1 : (#B' : ℝ) ≤ (#B'_c : ℝ) + (#B_o : ℝ) := by
              exact_mod_cast Finset.card_union_le B'_c B_o
            have hsq_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg n
            nlinarith only [h1, hB'_c_card, hB_o_c, hC_ge_10_5, hsq_nn]
          exact ⟨A', Finset.union_subset hA'_c_sub hA_o_sub,
            B', Finset.union_subset hB'_c_sub hB_o_sub, hA'_final, hB'_final, hsum_final⟩
  intro A B hA hB hAB
  obtain ⟨A', hA', B', hB', hcA, hcB, hsum⟩ :=
    hstrong #A hA.card_pos A B hA hB rfl hAB.symm
  refine ⟨A', hA', B', hB', hcA, hcB, ?_⟩
  have hA_pos : 1 ≤ #A := hA.card_pos
  have h1 : ((2 * #A - 1 : ℕ) : ℝ) ≤ (#(A' + B') : ℝ) := by exact_mod_cast hsum
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * #A), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1
  exact h1

end Papers.arxiv_2210_07196
