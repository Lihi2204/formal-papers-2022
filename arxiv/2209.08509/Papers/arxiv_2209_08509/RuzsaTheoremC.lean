module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jin-Hui Fang and Csaba Sándor,
"Additive completition of thin sets", arXiv:2209.08509 (v1), https://arxiv.org/abs/2209.08509.
Original paper copyright (c) 2022 Jin-Hui Fang, Csaba Sándor, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2209_08509.Defs
public import Papers.arxiv_2209_08509.LacunaryExcess

/-!
# Ruzsa's Excess Lower Bound Under Doubling Regularity (Theorem C)

This module formalizes Ruzsa's asymptotic excess lower bound under doubling regularity (Theorem C
in Section 1 of Jin-Hui Fang and Csaba Sándor, *"Additive completition of thin sets"*,
`arXiv:2209.08509v1`), inside `Papers.arxiv_2209_08509` under standard Lean axioms:

- `ruzsa_theoremC_nat_eventually`: discrete `(1 - ε)` eventual lower bound
  `(1 - ε) * (A.natMaxLe X / A.natCount X) + 1 ≤ A.natCount X * B.natCount X - X`
  for exact additive complements `A, B : Set ℕ` with `A` infinite and `A(2x) / A(x) → 1`.
- `ruzsa_theoremC_eventually`: real-threshold `(1 - ε)` eventual lower bound
  `(1 - ε) * (A.maxLe x / A.realCount x) ≤ A.realCount x * B.realCount x - x`.
- `ruzsa_theoremC_isLittleO`: explicit little-`o` remainder formulation
  `∃ E =o[Filter.atTop] (A.maxLe x / A.realCount x)` with
  `A.maxLe x / A.realCount x + E x ≤ A.realCount x * B.realCount x - x` eventually.
-/

public section

open scoped Asymptotics Finset Pointwise

namespace Papers.arxiv_2209_08509

private lemma tendsto_realCount_two_pow_mul {A : Set ℕ} (hA_inf : A.Infinite)
    (hdoub : Filter.Tendsto (fun x : ℝ ↦ (A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ))
      Filter.atTop (nhds 1))
    (r : ℕ) :
    Filter.Tendsto (fun x : ℝ ↦ (A.realCount ((2 : ℝ) ^ r * x) : ℝ) / (A.realCount x : ℝ))
      Filter.atTop (nhds 1) := by
  have hrc_top := Set.tendsto_realCount_atTop_iff_infinite.mpr hA_inf
  induction r with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hrc_top.eventually_ge_atTop 1] with x hx
    have hne : (A.realCount x : ℝ) ≠ 0 := by exact_mod_cast (by omega : A.realCount x ≠ 0)
    simp [hne]
  | succ r ih =>
    have h2top : Filter.Tendsto (fun x : ℝ ↦ 2 * x) Filter.atTop Filter.atTop :=
      (Filter.tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr Filter.tendsto_id
    have hprod := (ih.comp h2top).mul hdoub
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ),
      hrc_top.eventually_ge_atTop 1] with x hx0 hx1
    have h2_ge : 1 ≤ A.realCount (2 * x) := hx1.trans (A.realCount_mono (by linarith))
    have hne : (A.realCount (2 * x) : ℝ) ≠ 0 := by
      exact_mod_cast (by omega : A.realCount (2 * x) ≠ 0)
    dsimp only [Function.comp_def]
    rw [show (2 : ℝ) ^ (r + 1) * x = (2 : ℝ) ^ r * (2 * x) by rw [pow_succ]; ring]
    field_simp

private lemma tendsto_realCount_const_mul {A : Set ℕ} (hA_inf : A.Infinite)
    (hdoub : Filter.Tendsto (fun x : ℝ ↦ (A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ))
      Filter.atTop (nhds 1))
    {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun x : ℝ ↦ (A.realCount (c * x) : ℝ) / (A.realCount x : ℝ))
      Filter.atTop (nhds 1) := by
  have hge1 : ∀ C : ℝ, 1 ≤ C →
      Filter.Tendsto (fun x : ℝ ↦ (A.realCount (C * x) : ℝ) / (A.realCount x : ℝ))
        Filter.atTop (nhds 1) := fun C hC ↦ by
    set r : ℕ := ⌈C⌉₊
    have hr_le : C ≤ (2 : ℝ) ^ r := by
      have h1 : C ≤ (r : ℝ) := Nat.le_ceil C
      have h2 : (r : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast Nat.lt_two_pow_self.le
      linarith
    have hpow := tendsto_realCount_two_pow_mul hA_inf hdoub r
    have hrc_top := Set.tendsto_realCount_atTop_iff_infinite.mpr hA_inf
    rw [tendsto_order] at hpow ⊢
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ),
        hrc_top.eventually_ge_atTop 1] with x hx0 hx1
      have hpos : (0 : ℝ) < (A.realCount x : ℝ) := by exact_mod_cast hx1
      have hmono : (A.realCount x : ℝ) ≤ (A.realCount (C * x) : ℝ) :=
        Nat.cast_le.mpr (A.realCount_mono (by nlinarith))
      exact ha.trans_le ((le_div_iff₀ hpos).mpr (by linarith))
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ), hpow.2 b hb] with x hx0 hxb
      have hmono : (A.realCount (C * x) : ℝ) ≤ (A.realCount ((2 : ℝ) ^ r * x) : ℝ) :=
        Nat.cast_le.mpr (A.realCount_mono (mul_le_mul_of_nonneg_right hr_le hx0))
      exact (div_le_div_of_nonneg_right hmono (Nat.cast_nonneg _)).trans_lt hxb
  by_cases hc1 : 1 ≤ c
  · exact hge1 c hc1
  · push Not at hc1
    have hcinv : 1 ≤ c⁻¹ := (one_le_inv₀ hc).mpr hc1.le
    have hctop : Filter.Tendsto (fun x : ℝ ↦ c * x) Filter.atTop Filter.atTop :=
      (Filter.tendsto_const_mul_atTop_of_pos hc).mpr Filter.tendsto_id
    have hcomp := ((hge1 c⁻¹ hcinv).comp hctop).inv₀ one_ne_zero
    rw [inv_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp_def]
    rw [inv_mul_cancel_left₀ hc.ne', inv_div]

private lemma sumExcess_and_overflow_bound {A B : Set ℕ} {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, ∃ a ∈ A, ∃ b ∈ B, a + b = n) {X : ℕ} (hX : N₀ ≤ X)
    (hAX : 1 ≤ A.natCount X) :
    let U := truncFinsetInt A (X : ℝ)
    let V := truncFinsetInt B (X : ℝ)
    let w := X - A.natMaxLe X
    (Finset.sumExcess U V : ℝ) + ((B.natCount X : ℝ) - (B.natCount w : ℝ)) - (N₀ : ℝ) ≤
      (A.natCount X * B.natCount X : ℝ) - (X : ℝ) := by
  classical
  dsimp only
  let U := truncFinsetInt A (X : ℝ)
  let V := truncFinsetInt B (X : ℝ)
  set a_star := A.natMaxLe X
  set w := X - a_star
  have ha_le : a_star ≤ X := A.natMaxLe_le X
  have ha_mem : a_star ∈ A := by
    have hpos := hAX
    rw [A.natCount_def] at hpos
    exact Set.natMaxLe_mem (Set.nonempty_of_ncard_ne_zero (by omega))
  have ha_U : (a_star : ℤ) ∈ U :=
    natCast_mem_truncFinsetInt.mpr ⟨ha_mem, by exact_mod_cast ha_le⟩
  let S₁ : Finset ℤ := (Finset.Icc N₀ X).image (Nat.cast : ℕ → ℤ)
  let FB_hi : Finset ℕ := (Finset.Ioc w X).filter (· ∈ B)
  let S₂ : Finset ℤ := FB_hi.image (fun b : ℕ ↦ (a_star : ℤ) + (b : ℤ))
  have hS₁_sub : S₁ ⊆ U + V := by
    rintro z hz
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn
    obtain ⟨a, ha, b, hb, rfl⟩ := hN₀ n hn_lo
    have haX : (a : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : a ≤ X)
    have hbX : (b : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : b ≤ X)
    rw [Nat.cast_add]
    exact Finset.add_mem_add (natCast_mem_truncFinsetInt.mpr ⟨ha, haX⟩)
      (natCast_mem_truncFinsetInt.mpr ⟨hb, hbX⟩)
  have hS₂_sub : S₂ ⊆ U + V := by
    rintro z hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hb_Ioc, hbB⟩ := Finset.mem_filter.mp hb
    have hbX : (b : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hb_Ioc).2
    exact Finset.add_mem_add ha_U (natCast_mem_truncFinsetInt.mpr ⟨hbB, hbX⟩)
  have hdisj : Disjoint S₁ S₂ := by
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨b, hb, hzb⟩ := Finset.mem_image.mp hz₂
    have hn_hi : n ≤ X := (Finset.mem_Icc.mp hn).2
    have hb_gt : w < b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1).1
    have hgt : X < a_star + b := by omega
    have heq : a_star + b = n := by exact_mod_cast hzb
    omega
  have hcard_S₁ : #S₁ = X + 1 - N₀ := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
  have hcard_S₂ : #S₂ = B.natCount X - B.natCount w := by
    have hinj : Function.Injective (fun b : ℕ ↦ (a_star : ℤ) + (b : ℤ)) :=
      fun _ _ h ↦ Nat.cast_inj.mp (add_left_cancel h)
    rw [Finset.card_image_of_injective _ hinj, B.natCount_sub_natCount_eq_ncard_Ioc (by omega),
      ← Set.ncard_coe_finset]
    congr 1
    ext b
    simp only [FB_hi, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc, Set.mem_inter_iff,
      Set.mem_Ioc]
    tauto
  have hadd_ge : (X + 1 - N₀) + (B.natCount X - B.natCount w) ≤ #(U + V) := by
    rw [← hcard_S₁, ← hcard_S₂, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hS₁_sub hS₂_sub)
  have htot := Finset.sumExcess_add_card_add U V
  rw [card_truncFinsetInt A (X : ℝ), card_truncFinsetInt B (X : ℝ), A.realCount_natCast,
    B.realCount_natCast] at htot
  have hbw_le : B.natCount w ≤ B.natCount X := B.natCount_mono (by omega)
  have hnat_ineq : Finset.sumExcess U V + (X + 1 - N₀) + (B.natCount X - B.natCount w) ≤
      A.natCount X * B.natCount X := by omega
  have hcast : ((Finset.sumExcess U V + (X + 1 - N₀) + (B.natCount X - B.natCount w) : ℕ) : ℝ) ≤
      (A.natCount X * B.natCount X : ℝ) := by exact_mod_cast hnat_ineq
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : N₀ ≤ X + 1),
    Nat.cast_sub hbw_le] at hcast
  push_cast at hcast
  linarith

private lemma diffExcess_lower_bound (A B : Set ℕ) [DecidablePred (· ∈ B)] {X w : ℕ}
    (hw : w ≤ X) :
    ((∑ b ∈ (Finset.Iic w).filter (· ∈ B), A.natCount b : ℕ) : ℝ) - ((w : ℝ) + 1) ≤
      (Finset.diffExcess (truncFinsetInt A (X : ℝ)) (truncFinsetInt B (X : ℝ)) : ℝ) := by
  classical
  let U := truncFinsetInt A (X : ℝ)
  let V := truncFinsetInt B (X : ℝ)
  let D₀ : Finset ℤ := Finset.Icc (0 : ℤ) (w : ℤ)
  have hD₀_sub : D₀ ⊆ Finset.Icc (-(⌊(X : ℝ)⌋₊ : ℤ)) ⌊(X : ℝ)⌋₊ := by
    rw [Nat.floor_natCast]
    intro d hd
    obtain ⟨hd0, hdw⟩ := Finset.mem_Icc.mp hd
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hdiff_ge : ∑ d ∈ D₀ with 0 < truncDiffRep A B (X : ℝ) d, (truncDiffRep A B (X : ℝ) d - 1) ≤
      Finset.diffExcess U V := by
    rw [← sum_Icc_filter_pos_truncDiffRep_eq_diffExcess A B (Nat.cast_nonneg X)]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ hD₀_sub)
  let P : Finset (ℕ × ℕ) :=
    ((Finset.Iic w).filter (· ∈ B)).biUnion fun b ↦
      ((Finset.Iic b).filter (· ∈ A)).map ⟨fun a ↦ (a, b), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hP_card : #P = ∑ b ∈ (Finset.Iic w).filter (· ∈ B), A.natCount b := by
    rw [Finset.card_biUnion (fun b₁ _ b₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      obtain ⟨a₁, _, rfl⟩ := Finset.mem_map.mp hp₁
      obtain ⟨a₂, _, h2⟩ := Finset.mem_map.mp hp₂
      exact hne (Prod.mk.inj h2).2.symm)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.card_map, A.natCount_eq_card_filter b]
  have hP_le_sum : #P ≤ ∑ d ∈ D₀, truncDiffRep A B (X : ℝ) d := by
    let Q : Finset (ℤ × ℤ) := D₀.biUnion fun d ↦
      {q ∈ U ×ˢ V | q.2 - q.1 = d}
    have hQ_card : #Q = ∑ d ∈ D₀, truncDiffRep A B (X : ℝ) d := by
      rw [Finset.card_biUnion (fun d₁ _ d₂ _ hne ↦ Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦
        hne ((Finset.mem_filter.mp hq₁).2.symm.trans (Finset.mem_filter.mp hq₂).2))]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [truncDiffRep_def, Finset.diffRepCard_eq_card_filter]
    rw [← hQ_card]
    refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ ↦ ((p.1 : ℤ), (p.2 : ℤ))) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (Nat.cast_inj.mp (Prod.mk.inj h).1)
        (Nat.cast_inj.mp (Prod.mk.inj h).2))
    simp only [Finset.mem_coe, P, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Iic,
      Finset.mem_map] at hp
    obtain ⟨b, ⟨hbw, hbB⟩, a, ⟨hab, haA⟩, rfl⟩ := hp
    have haX : (a : ℝ) ≤ (X : ℝ) := by exact_mod_cast (hab.trans (hbw.trans hw))
    have hbX : (b : ℝ) ≤ (X : ℝ) := by exact_mod_cast (hbw.trans hw)
    simp only [Finset.mem_coe, Q, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
    exact ⟨(b : ℤ) - (a : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      ⟨natCast_mem_truncFinsetInt.mpr ⟨haA, haX⟩, natCast_mem_truncFinsetInt.mpr ⟨hbB, hbX⟩⟩, rfl⟩
  have hpos_split : ∑ d ∈ D₀, truncDiffRep A B (X : ℝ) d =
      (∑ d ∈ D₀ with 0 < truncDiffRep A B (X : ℝ) d, (truncDiffRep A B (X : ℝ) d - 1)) +
        #{d ∈ D₀ | 0 < truncDiffRep A B (X : ℝ) d} := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    have hsub : ∑ d ∈ D₀, truncDiffRep A B (X : ℝ) d =
        ∑ d ∈ D₀ with 0 < truncDiffRep A B (X : ℝ) d, truncDiffRep A B (X : ℝ) d := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot ↦ ?_
      have h0 : ¬ 0 < truncDiffRep A B (X : ℝ) d :=
        fun hp ↦ hnot (Finset.mem_filter.mpr ⟨hd, hp⟩)
      omega
    rw [hsub]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have := (Finset.mem_filter.mp hd).2
    omega
  have hcard_D₀ : #{d ∈ D₀ | 0 < truncDiffRep A B (X : ℝ) d} ≤ w + 1 := by
    refine (Finset.card_le_card (Finset.filter_subset _ D₀)).trans ?_
    simp [D₀]
  have hnat : ∑ b ∈ (Finset.Iic w).filter (· ∈ B), A.natCount b ≤
      Finset.diffExcess U V + (w + 1) := by omega
  have hcast : ((∑ b ∈ (Finset.Iic w).filter (· ∈ B), A.natCount b : ℕ) : ℝ) ≤
      (Finset.diffExcess U V : ℝ) + ((w : ℝ) + 1) := by exact_mod_cast hnat
  linarith

private lemma pair_sum_split_lower_bound {A : Set ℕ} (B : Set ℕ) [DecidablePred (· ∈ B)]
    {X : ℕ} {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1)
    (hAu_ge : (1 - δ) * (A.natCount X : ℝ) ≤ (A.realCount (δ * (A.natMaxLe X : ℝ)) : ℝ))
    (hw_gt : δ * (A.natMaxLe X : ℝ) < ((X - A.natMaxLe X : ℕ) : ℝ)) :
    let a_star := A.natMaxLe X
    let w := X - a_star
    let u := δ * (a_star : ℝ)
    (A.natCount X : ℝ) *
      ((B.natCount w : ℝ) - δ * (B.natCount a_star : ℝ) - (B.realCount u : ℝ)) ≤
      ((∑ b ∈ (Finset.Iic w).filter (· ∈ B), A.natCount b : ℕ) : ℝ) := by
  dsimp only
  set a_star := A.natMaxLe X
  set w := X - a_star
  set u : ℝ := δ * (a_star : ℝ)
  have hu_nonneg : 0 ≤ u := by dsimp only [u]; positivity
  set u₀ : ℕ := ⌊u⌋₊
  set m := min w a_star
  have hu₀_le_w : u₀ ≤ w := by
    have h1 : (u₀ : ℝ) < (w : ℝ) := (Nat.floor_le hu_nonneg).trans_lt hw_gt
    exact_mod_cast h1.le
  have hu₀_le_a : u₀ ≤ a_star := by
    have h1 : u ≤ (a_star : ℝ) := by dsimp only [u]; nlinarith [Nat.cast_nonneg (α := ℝ) a_star]
    exact_mod_cast (Nat.floor_le hu_nonneg).trans h1
  have hu₀_le_m : u₀ ≤ m := le_min hu₀_le_w hu₀_le_a
  have hm_le_w : m ≤ w := min_le_left w a_star
  let F₁ : Finset ℕ := (Finset.Ioc u₀ m).filter (· ∈ B)
  let F₂ : Finset ℕ := (Finset.Ioc m w).filter (· ∈ B)
  have hdisj : Disjoint F₁ F₂ := Finset.disjoint_left.mpr fun b hb₁ hb₂ ↦ by
    have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb₁).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb₂).1).1
    omega
  have hsub : F₁ ∪ F₂ ⊆ (Finset.Iic w).filter (· ∈ B) := fun b hb ↦ by
    rcases Finset.mem_union.mp hb with h | h <;>
    · obtain ⟨hIoc, hbB⟩ := Finset.mem_filter.mp h
      obtain ⟨_, hhi⟩ := Finset.mem_Ioc.mp hIoc
      exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by omega), hbB⟩
  have hcard_Ioc : ∀ p q : ℕ, p ≤ q →
      #((Finset.Ioc p q).filter (· ∈ B)) = B.natCount q - B.natCount p := fun p q hpq ↦ by
    rw [B.natCount_sub_natCount_eq_ncard_Ioc hpq, ← Set.ncard_coe_finset]
    congr 1
    ext b
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc, Set.mem_inter_iff, Set.mem_Ioc]
    tauto
  have hF₁_sum : ((#F₁ : ℝ) * ((1 - δ) * (A.natCount X : ℝ))) ≤
      ∑ b ∈ F₁, (A.natCount b : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun b hb ↦ ?_
    have hb_gt : u₀ < b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1).1
    have hu_lt_b : u < (b : ℝ) := by
      by_contra hle
      exact hb_gt.not_ge ((Nat.le_floor_iff hu_nonneg).mpr (not_lt.mp hle))
    exact hAu_ge.trans (by
      rw [← A.realCount_natCast b]
      exact_mod_cast A.realCount_mono hu_lt_b.le)
  have hF₂_sum : (#F₂ : ℝ) * (A.natCount X : ℝ) ≤ ∑ b ∈ F₂, (A.natCount b : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun b hb ↦ ?_
    obtain ⟨hb_gt, hb_le⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1
    have ha_lt_b : a_star < b := by omega
    have hb_le_X : b ≤ X := hb_le.trans (Nat.sub_le X a_star)
    rw [Set.natCount_eq_of_natMaxLe_le ha_lt_b.le hb_le_X]
  have hBm_ge : B.natCount u₀ ≤ B.natCount m := B.natCount_mono hu₀_le_m
  have hBw_ge : B.natCount m ≤ B.natCount w := B.natCount_mono hm_le_w
  have hBm_le_Ba : (B.natCount m : ℝ) ≤ (B.natCount a_star : ℝ) :=
    Nat.cast_le.mpr (B.natCount_mono (min_le_right w a_star))
  have hcard1 : (#F₁ : ℝ) = (B.natCount m : ℝ) - (B.realCount u : ℝ) := by
    rw [hcard_Ioc u₀ m hu₀_le_m, Nat.cast_sub hBm_ge, B.realCount_eq_natCount_floor hu_nonneg]
  have hcard2 : (#F₂ : ℝ) = (B.natCount w : ℝ) - (B.natCount m : ℝ) := by
    rw [hcard_Ioc m w hm_le_w, Nat.cast_sub hBw_ge]
  rw [Nat.cast_sum]
  have hunion_le : ∑ b ∈ F₁, (A.natCount b : ℝ) + ∑ b ∈ F₂, (A.natCount b : ℝ) ≤
      ∑ b ∈ (Finset.Iic w).filter (· ∈ B), (A.natCount b : ℝ) := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.cast_nonneg _)
  rw [hcard1] at hF₁_sum
  rw [hcard2] at hF₂_sum
  have hcoef_le : (B.natCount w : ℝ) - δ * (B.natCount a_star : ℝ) - (B.realCount u : ℝ) ≤
      ((B.natCount m : ℝ) - (B.realCount u : ℝ)) * (1 - δ) +
        ((B.natCount w : ℝ) - (B.natCount m : ℝ)) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (B.realCount u)]
  have hmul_le := mul_le_mul_of_nonneg_left hcoef_le (Nat.cast_nonneg (α := ℝ) (A.natCount X))
  have hexpand : (A.natCount X : ℝ) *
      (((B.natCount m : ℝ) - (B.realCount u : ℝ)) * (1 - δ) +
        ((B.natCount w : ℝ) - (B.natCount m : ℝ))) =
      ((B.natCount m : ℝ) - (B.realCount u : ℝ)) * ((1 - δ) * (A.natCount X : ℝ)) +
        ((B.natCount w : ℝ) - (B.natCount m : ℝ)) * (A.natCount X : ℝ) := by ring
  linarith

private lemma tendsto_natMaxLe_div_natCount_atTop {A : Set ℕ} (hA_inf : A.Infinite)
    (hdoub : Filter.Tendsto (fun x : ℝ ↦ (A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ))
      Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun X : ℕ ↦ (A.natMaxLe X : ℝ) / (A.natCount X : ℝ))
      Filter.atTop Filter.atTop := by
  have hdens := Set.tendsto_natCount_div_zero_of_tendsto_realCount_two_mul hdoub
  have hmax_top := Set.tendsto_natMaxLe_atTop_of_infinite hA_inf
  have hcnt_top := Set.tendsto_natCount_atTop_iff_infinite.mpr hA_inf
  have hcomp := hdens.comp hmax_top
  rw [Filter.tendsto_atTop_atTop]
  intro M
  set C : ℝ := max M 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (((tendsto_order.mp hcomp).2 (1 / C) (one_div_pos.mpr hC_pos)).and
      ((hcnt_top.eventually_ge_atTop 1).and (hmax_top.eventually_ge_atTop 1)))
  refine ⟨N₁, fun X hX ↦ ?_⟩
  obtain ⟨hlt, hcnt1, hmax1⟩ := hN₁ X hX
  dsimp only [Function.comp_def] at hlt
  rw [A.natCount_natMaxLe X] at hlt
  have hmax_pos : (0 : ℝ) < (A.natMaxLe X : ℝ) := by exact_mod_cast hmax1
  have hcnt_pos : (0 : ℝ) < (A.natCount X : ℝ) := by exact_mod_cast hcnt1
  have hmul := (div_lt_iff₀ hmax_pos).mp hlt
  have hmul' : C * (A.natCount X : ℝ) ≤ (A.natMaxLe X : ℝ) := by
    have h1 := mul_lt_mul_of_pos_left hmul hC_pos
    rw [show C * (1 / C * (A.natMaxLe X : ℝ)) = (A.natMaxLe X : ℝ) by field_simp] at h1
    linarith
  exact (le_max_left M 1).trans ((le_div_iff₀ hcnt_pos).mpr hmul')

/-- Discrete `(1 - ε)` eventual form of Ruzsa's excess lower bound under doubling regularity:
for exact additive complements `A, B : Set ℕ` with `A` infinite and
`(A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ) → 1`, for every `ε > 0`, eventually
`(1 - ε) * (A.natMaxLe X / A.natCount X) + 1 ≤ A.natCount X * B.natCount X - X`. -/
theorem ruzsa_theoremC_nat_eventually {A B : Set ℕ} (hA_inf : A.Infinite)
    (hAB : A.IsExactAdditiveComplement B)
    (hdoub : Filter.Tendsto (fun x : ℝ ↦ (A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ))
      Filter.atTop (nhds 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in Filter.atTop,
      (1 - ε) * ((A.natMaxLe X : ℝ) / (A.natCount X : ℝ)) + 1 ≤
        (A.natCount X * B.natCount X : ℝ) - (X : ℝ) := by
  classical
  intro ε hε
  set δ : ℝ := min (ε / 8) (1 / 16)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le16 : δ ≤ 1 / 16 := min_le_right _ _
  have h7δ_le : 7 * δ ≤ ε := by linarith [min_le_left (ε / 8) (1 / 16)]
  obtain ⟨N₁, hN₁⟩ := Set.isAdditiveComplement_iff.mp hAB.1
  obtain ⟨N₂, hN₂⟩ := hAB.1.exists_natCount_mul_ge
  set N₀ : ℕ := max N₁ N₂
  have hN₀_cov : ∀ n ≥ N₀, ∃ a ∈ A, ∃ b ∈ B, a + b = n :=
    fun n hn ↦ hN₁ n ((le_max_left N₁ N₂).trans hn)
  have hN₀_rect : ∀ n ≥ N₀, n + 1 - N₀ ≤ A.natCount n * B.natCount n := fun n hn ↦ by
    have h := hN₂ n ((le_max_right N₁ N₂).trans hn)
    have hle : N₂ ≤ N₀ := le_max_right N₁ N₂
    omega
  have hAB_lim := (Set.isExactAdditiveComplement_iff.mp hAB).2
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp
    (((tendsto_order.mp hAB_lim).1 (1 - δ) (by linarith)).and
      (((tendsto_order.mp hAB_lim).2 (1 + δ) (by linarith)).and
        ((tendsto_order.mp (tendsto_realCount_const_mul hA_inf hdoub hδ_pos)).1
          (1 - δ) (by linarith))))
  set Y₁ : ℝ := max Y₀ 1
  have hmax_top := Set.tendsto_natMaxLe_atTop_of_infinite hA_inf
  have hcnt_top := Set.tendsto_natCount_atTop_iff_infinite.mpr hA_inf
  have hquo_top := tendsto_natMaxLe_div_natCount_atTop hA_inf hdoub
  filter_upwards [Filter.eventually_ge_atTop N₀,
    hcnt_top.eventually_ge_atTop 1,
    hmax_top.eventually_ge_atTop (⌈Y₁ / δ⌉₊ + 1),
    hquo_top.eventually_ge_atTop ((2 * (N₀ : ℝ) + 2) / δ)] with X hXN hAX hmax_big hquo_big
  set a_star := A.natMaxLe X
  set w := X - a_star
  set u : ℝ := δ * (a_star : ℝ)
  have ha_le_X : a_star ≤ X := A.natMaxLe_le X
  have hAX_rpos : (0 : ℝ) < (A.natCount X : ℝ) := by exact_mod_cast hAX
  have hu_ge_Y₁ : Y₁ ≤ u := by
    have h1 : Y₁ / δ ≤ (a_star : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hmax_big)
    have h2 := (div_le_iff₀ hδ_pos).mp h1
    dsimp only [u]
    linarith
  have ha_ge_Y₁ : Y₁ ≤ (a_star : ℝ) := hu_ge_Y₁.trans (by dsimp only [u]; nlinarith)
  have hu_pos : 0 < u := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right Y₀ 1)) hu_ge_Y₁
  have ha_rpos : 0 < (a_star : ℝ) := lt_of_lt_of_le hu_pos (by dsimp only [u]; nlinarith)
  obtain ⟨ha_lo, ha_hi, hAu_ratio⟩ := hY₀ (a_star : ℝ) ((le_max_left Y₀ 1).trans ha_ge_Y₁)
  obtain ⟨_, hu_hi, _⟩ := hY₀ u ((le_max_left Y₀ 1).trans hu_ge_Y₁)
  rw [A.realCount_natCast, B.realCount_natCast, A.natCount_natMaxLe X] at ha_lo ha_hi
  rw [A.realCount_natCast, A.natCount_natMaxLe X] at hAu_ratio
  have hAu_ge : (1 - δ) * (A.natCount X : ℝ) ≤ (A.realCount u : ℝ) :=
    ((lt_div_iff₀ hAX_rpos).mp hAu_ratio).le
  have hBa_lo : (1 - δ) * ((a_star : ℝ) / (A.natCount X : ℝ)) ≤ (B.natCount a_star : ℝ) := by
    have h := ((lt_div_iff₀ ha_rpos).mp ha_lo).le
    rw [← mul_div_assoc, div_le_iff₀ hAX_rpos]
    linarith
  have hBa_hi : (B.natCount a_star : ℝ) ≤ 2 * ((a_star : ℝ) / (A.natCount X : ℝ)) := by
    have h := ((div_lt_iff₀ ha_rpos).mp ha_hi).le
    rw [← mul_div_assoc, le_div_iff₀ hAX_rpos]
    nlinarith
  have hBu_hi : (B.realCount u : ℝ) ≤ 4 * δ * ((a_star : ℝ) / (A.natCount X : ℝ)) := by
    have h1 := ((div_lt_iff₀ hu_pos).mp hu_hi).le
    have hAu_half : (1 / 2 : ℝ) * (A.natCount X : ℝ) ≤ (A.realCount u : ℝ) := by nlinarith
    have hmul : (1 / 2 : ℝ) * (A.natCount X : ℝ) * (B.realCount u : ℝ) ≤ 2 * u := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (B.realCount u)]
    have hdiv : (B.realCount u : ℝ) ≤ (4 * u) / (A.natCount X : ℝ) :=
      (le_div_iff₀ hAX_rpos).mpr (by linarith)
    exact hdiv.trans_eq (by dsimp only [u]; ring)
  have hconst_small : 2 * (N₀ : ℝ) + 2 ≤ δ * ((a_star : ℝ) / (A.natCount X : ℝ)) := by
    linarith [(div_le_iff₀ hδ_pos).mp hquo_big]
  have hquo_nonneg : 0 ≤ (a_star : ℝ) / (A.natCount X : ℝ) := by positivity
  have hbase := sumExcess_and_overflow_bound hN₀_cov hXN hAX
  dsimp only at hbase
  by_cases hw_small : (w : ℝ) ≤ u
  · have hBw_le_Bu : (B.natCount w : ℝ) ≤ (B.realCount u : ℝ) := by
      rw [← B.realCount_natCast w]
      exact_mod_cast B.realCount_mono hw_small
    have hBX_ge_Ba : (B.natCount a_star : ℝ) ≤ (B.natCount X : ℝ) :=
      Nat.cast_le.mpr (B.natCount_mono ha_le_X)
    have hsum_nonneg : (0 : ℝ) ≤
        (Finset.sumExcess (truncFinsetInt A (X : ℝ)) (truncFinsetInt B (X : ℝ)) : ℝ) :=
      Nat.cast_nonneg _
    nlinarith [Nat.cast_nonneg (α := ℝ) N₀]
  · push Not at hw_small
    have hruzsa := div_realCount_diffExcess_le_sumExcess A B (X : ℝ)
    rw [A.realCount_natCast] at hruzsa
    have hdiff := diffExcess_lower_bound A B (Nat.sub_le X a_star)
    have hpair := pair_sum_split_lower_bound B hδ_pos (by linarith) hAu_ge hw_small
    have hdiv_pair : ((B.natCount w : ℝ) - δ * (B.natCount a_star : ℝ) - (B.realCount u : ℝ)) -
        ((w : ℝ) + 1) / (A.natCount X : ℝ) ≤
        (Finset.sumExcess (truncFinsetInt A (X : ℝ)) (truncFinsetInt B (X : ℝ)) : ℝ) := by
      refine (le_trans ?_ (div_le_div_of_nonneg_right hdiff hAX_rpos.le)).trans hruzsa
      rw [sub_div]
      refine sub_le_sub_right ?_ _
      exact (le_div_iff₀ hAX_rpos).mpr (by linarith)
    have hrect_nat := hN₀_rect X hXN
    have hrect_real : (X : ℝ) - (N₀ : ℝ) ≤ (A.natCount X * B.natCount X : ℝ) := by
      have hc : ((X + 1 - N₀ : ℕ) : ℝ) ≤ (A.natCount X * B.natCount X : ℝ) := by
        exact_mod_cast hrect_nat
      rw [Nat.cast_sub (by omega : N₀ ≤ X + 1)] at hc
      push_cast at hc
      linarith
    have hBX_sub_w : ((a_star : ℝ) - (N₀ : ℝ) - 1) / (A.natCount X : ℝ) ≤
        (B.natCount X : ℝ) - ((w : ℝ) + 1) / (A.natCount X : ℝ) := by
      have hX_eq : (X : ℝ) = (a_star : ℝ) + (w : ℝ) := by
        exact_mod_cast (Nat.add_sub_of_le ha_le_X).symm
      rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hAX_rpos]
      linarith
    have hAX_ge1 : (1 : ℝ) ≤ (A.natCount X : ℝ) := by exact_mod_cast hAX
    have hN1_div : ((N₀ : ℝ) + 1) / (A.natCount X : ℝ) ≤ (N₀ : ℝ) + 1 :=
      div_le_self (by positivity) hAX_ge1
    have hsub_frac : ((a_star : ℝ) - (N₀ : ℝ) - 1) / (A.natCount X : ℝ) =
        (a_star : ℝ) / (A.natCount X : ℝ) - ((N₀ : ℝ) + 1) / (A.natCount X : ℝ) := by ring
    have hδBa : δ * (B.natCount a_star : ℝ) ≤ 2 * δ * ((a_star : ℝ) / (A.natCount X : ℝ)) :=
      (mul_le_mul_of_nonneg_left hBa_hi hδ_pos.le).trans_eq (by ring)
    have h7δ_quo : (1 - ε) * ((a_star : ℝ) / (A.natCount X : ℝ)) ≤
        (1 - 7 * δ) * ((a_star : ℝ) / (A.natCount X : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hquo_nonneg
    have hbase' : (Finset.sumExcess (truncFinsetInt A (X : ℝ)) (truncFinsetInt B (X : ℝ)) : ℝ) +
        ((B.natCount X : ℝ) - (B.natCount w : ℝ)) - (N₀ : ℝ) ≤
        (A.natCount X : ℝ) * (B.natCount X : ℝ) - (X : ℝ) := hbase
    linarith [hdiv_pair, hBX_sub_w, hN1_div, hsub_frac, hδBa, hBu_hi, hconst_small, h7δ_quo, hbase']

/-- Eventual `(1 - ε)` form of Ruzsa's excess lower bound under doubling regularity: for exact
additive complements `A, B : Set ℕ` with `A` infinite and
`(A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ) → 1`, for every `ε > 0`, eventually
`(1 - ε) * (A.maxLe x / A.realCount x) ≤ A.realCount x * B.realCount x - x`. -/
theorem ruzsa_theoremC_eventually {A B : Set ℕ} (hA_inf : A.Infinite)
    (hAB : A.IsExactAdditiveComplement B)
    (hdoub : Filter.Tendsto (fun x : ℝ ↦ (A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ))
      Filter.atTop (nhds 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in Filter.atTop,
      (1 - ε) * ((A.maxLe x : ℝ) / (A.realCount x : ℝ)) ≤
        (A.realCount x * B.realCount x : ℝ) - x := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (ruzsa_theoremC_nat_eventually hA_inf hAB hdoub ε hε)
  refine Filter.eventually_atTop.mpr ⟨(N₀ : ℝ), fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := (Nat.cast_nonneg N₀).trans hx
  have hnat := hN₀ ⌊x⌋₊ (Nat.le_floor hx)
  have hlt := Nat.lt_floor_add_one x
  rw [A.maxLe_eq_natMaxLe_floor hx0, A.realCount_eq_natCount_floor hx0,
    B.realCount_eq_natCount_floor hx0]
  linarith

/-- Little-`o` form of Ruzsa's excess lower bound under doubling regularity: for exact additive
complements `A, B : Set ℕ` with `A` infinite and
`(A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ) → 1`, there exists an error function `E : ℝ → ℝ`
satisfying `E =o[Filter.atTop] (fun x ↦ (A.maxLe x : ℝ) / (A.realCount x : ℝ))` such that
eventually `(A.maxLe x : ℝ) / (A.realCount x : ℝ) + E x ≤ A.realCount x * B.realCount x - x`. -/
theorem ruzsa_theoremC_isLittleO {A B : Set ℕ} (hA_inf : A.Infinite)
    (hAB : A.IsExactAdditiveComplement B)
    (hdoub : Filter.Tendsto (fun x : ℝ ↦ (A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ))
      Filter.atTop (nhds 1)) :
    ∃ E : ℝ → ℝ, E =o[Filter.atTop] (fun x ↦ (A.maxLe x : ℝ) / (A.realCount x : ℝ)) ∧
      ∀ᶠ x : ℝ in Filter.atTop,
        (A.maxLe x : ℝ) / (A.realCount x : ℝ) + E x ≤
          (A.realCount x * B.realCount x : ℝ) - x := by
  let g : ℝ → ℝ := fun x ↦ (A.maxLe x : ℝ) / (A.realCount x : ℝ)
  let f : ℝ → ℝ := fun x ↦ (A.realCount x * B.realCount x : ℝ) - x
  let E : ℝ → ℝ := fun x ↦ min 0 (f x - g x)
  refine ⟨E, Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_,
    Filter.Eventually.of_forall fun x ↦ ?_⟩
  · filter_upwards [ruzsa_theoremC_eventually hA_inf hAB hdoub c hc] with x hx
    have hg_nonneg : 0 ≤ g x := by dsimp only [g]; positivity
    have hE_nonpos : E x ≤ 0 := min_le_left 0 (f x - g x)
    have hE_ge : -(c * g x) ≤ E x :=
      le_min (by nlinarith) (by dsimp only [f, g]; linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos hE_nonpos, abs_of_nonneg hg_nonneg]
    linarith
  · have hle : E x ≤ f x - g x := min_le_right 0 (f x - g x)
    dsimp only [f, g] at hle ⊢
    linarith

end Papers.arxiv_2209_08509
