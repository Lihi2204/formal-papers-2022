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

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval Lifting and Outlier-Recovery Pieces in `ZMod p`

Internal geometric and greedy recovery pieces used by `Papers.arxiv_2210_07196.MediumZModLift`
to lift integer small-subset sumset bounds into `ZMod p` and absorb outlier residues outside the
doubled progression arc.

## Main declarations

* `Papers.arxiv_2210_07196.goodSet`
* `Papers.arxiv_2210_07196.lift_interval_medium_sumset`
* `Papers.arxiv_2210_07196.pullback_affine_zmod`
* `Papers.arxiv_2210_07196.union_disjoint_recovery`
* `Papers.arxiv_2210_07196.case2_outlier_pair`
* `Papers.arxiv_2210_07196.case1_piece_recovery`

## Source correspondence

From `main.tex` (`arXiv:2210.07196`, §2.2, lines 255–278):
* Helper pieces for the initial `2n - 1` step of .
-/

public section

open scoped BigOperators Finset Pointwise

namespace Papers.arxiv_2210_07196

/-- Right multiplicative inverse cancellation for nonzero elements of `ZMod p` with `p` prime. -/
lemma zmod_mul_inv_cancel {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0) :
    d * d⁻¹ = 1 := by
  have hd_pos : 0 < d.val := Nat.pos_of_ne_zero fun h ↦
    hd (by rw [← ZMod.natCast_zmod_val d, h, Nat.cast_zero])
  have hgcd : Nat.gcd d.val p = 1 := by
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right d.val p) with h | h
    · exact h
    · exact absurd (Nat.le_of_dvd hd_pos ((congrArg (· ∣ d.val) h).mp (Nat.gcd_dvd_left _ _)))
        (not_le.mpr (ZMod.val_lt d))
  have h1 := ZMod.mul_inv_eq_gcd d; rwa [hgcd, Nat.cast_one] at h1

private lemma zmod_inv_mul_cancel {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0) :
    d⁻¹ * d = 1 := by rw [mul_comm, zmod_mul_inv_cancel hd]

private lemma zmod_mul_left_cancel {p : ℕ} [Fact p.Prime] {d u₁ u₂ : ZMod p} (hd : d ≠ 0)
    (h : d * u₁ = d * u₂) : u₁ = u₂ := by
  have h1 := congrArg (d⁻¹ * ·) h
  rwa [← mul_assoc, ← mul_assoc, zmod_inv_mul_cancel hd, one_mul, one_mul] at h1

/-- Canonical arc `[-w, M + w] mod p` in `ZMod p`. -/
def goodSet (M w p : ℕ) : Finset (ZMod p) :=
  (Finset.Icc (-(w : ℤ)) ((M : ℤ) + (w : ℤ))).image (Int.cast : ℤ → ZMod p)

/-- Membership of small natural numbers `[0, L]` in `goodSet L 0 p`. -/
lemma natCast_mem_goodSet_zero {L p i : ℕ} (hi : i ≤ L) :
    ((i : ℕ) : ZMod p) ∈ goodSet L 0 p :=
  Finset.mem_image.mpr ⟨(i : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by push_cast; rfl⟩

/-- Monotonicity of `goodSet M w p` in the margin `w`. -/
lemma goodSet_mono {M w₁ w₂ p : ℕ} (hw : w₁ ≤ w₂) :
    goodSet M w₁ p ⊆ goodSet M w₂ p :=
  Finset.image_subset_image (Finset.Icc_subset_Icc (by omega) (by omega))

private lemma injOn_intCast_Icc_zmod {M w p : ℕ} (hMp : M + 2 * w < p) :
    Set.InjOn (Int.cast : ℤ → ZMod p)
      ((Finset.Icc (-(w : ℤ)) ((M : ℤ) + (w : ℤ)) : Finset ℤ) : Set ℤ) := by
  intro x hx y hy heq; rw [Finset.mem_coe, Finset.mem_Icc] at hx hy
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) p).mp
    (by push_cast; rw [heq, sub_self] : ((x - y : ℤ) : ZMod p) = 0)
  have hp0 : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have hk0 : k = 0 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hk1 | hk1
    · have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hp0; omega
    · have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ k by omega) hp0; omega
  rw [hk0, mul_zero] at hk; omega

private lemma mem_goodSet_iff {M w p : ℕ} [NeZero p] (hMp : M + 2 * w < p) {z : ZMod p} :
    z ∈ goodSet M w p ↔ z.val ≤ M + w ∨ p - w ≤ z.val := by
  constructor
  · intro hz; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz; rw [Finset.mem_Icc] at hk
    by_cases hk0 : 0 ≤ k
    · left; rw [show (k : ZMod p) = ((k.toNat : ℕ) : ZMod p) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hk0],
        ZMod.val_natCast_of_lt (by omega : k.toNat < p)]; omega
    · right; let t : ℕ := (-k).toNat
      have h1 : ((((p - t : ℕ) : ℤ) - k : ℤ) : ZMod p) = ((p : ℤ) : ZMod p) :=
        congrArg Int.cast (by omega : ((p - t : ℕ) : ℤ) - k = (p : ℤ))
      push_cast at h1; rw [ZMod.natCast_self, sub_eq_zero] at h1
      rw [← h1, ZMod.val_natCast_of_lt (by omega : p - t < p)]; omega
  · intro hz; have hz_lt : z.val < p := ZMod.val_lt z
    rcases hz with hlo | hhi
    · exact Finset.mem_image.mpr ⟨(z.val : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
    · refine Finset.mem_image.mpr
        ⟨(z.val : ℤ) - (p : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      push_cast; rw [ZMod.natCast_zmod_val z, ZMod.natCast_self, sub_zero]

private lemma notMem_goodSet_iff {M w p : ℕ} [NeZero p] (hMp : M + 2 * w < p) {z : ZMod p} :
    z ∉ goodSet M w p ↔ M + w < z.val ∧ z.val < p - w := by rw [mem_goodSet_iff hMp]; omega

private lemma mem_goodSet_zero_iff {M p : ℕ} [NeZero p] (hMp : M < p) {z : ZMod p} :
    z ∈ goodSet M 0 p ↔ z.val ≤ M := by
  have hz := ZMod.val_lt z; rw [mem_goodSet_iff (by omega : M + 2 * 0 < p)]; omega

private lemma card_goodSet_zero {M p : ℕ} (hMp : M < p) : #(goodSet M 0 p) = M + 1 := by
  rw [goodSet, Finset.card_image_of_injOn (injOn_intCast_Icc_zmod (M := M) (w := 0) (by omega))]
  simp only [Nat.cast_zero, neg_zero, add_zero, Int.card_Icc]; omega

/-- Lifting the integer medium-subset theorem onto `A₀ ∩ goodSet L w p` and `B₀ ∩ goodSet L w p`. -/
lemma lift_interval_medium_sumset {p : ℕ} {C_int : ℝ} (hC0 : 0 ≤ C_int)
    (hC_int : ∀ (U V : Finset ℤ), U.Nonempty → V.Nonempty → #U = #V →
      ∃ U' ⊆ U, ∃ V' ⊆ V, (#U' : ℝ) ≤ C_int * Real.sqrt (#U : ℝ) ∧
        (#V' : ℝ) ≤ C_int * Real.sqrt (#U : ℝ) ∧ (2 : ℝ) * (#U : ℝ) - 1 ≤ (#(U' + V') : ℝ))
    {L w n : ℕ} (hp : 2 * L + 4 * w < p) {A₀ B₀ : Finset (ZMod p)}
    (hn_in : 1 ≤ min #(A₀ ∩ goodSet L w p) #(B₀ ∩ goodSet L w p))
    (hn_le : min #(A₀ ∩ goodSet L w p) #(B₀ ∩ goodSet L w p) ≤ n) :
    let n_in := min #(A₀ ∩ goodSet L w p) #(B₀ ∩ goodSet L w p)
    ∃ A'₁ ⊆ A₀, ∃ B'₁ ⊆ B₀, (#A'₁ : ℝ) ≤ C_int * Real.sqrt (n : ℝ) ∧
      (#B'₁ : ℝ) ≤ C_int * Real.sqrt (n : ℝ) ∧
      2 * n_in - 1 ≤ #(A'₁ + B'₁) ∧ A'₁ + B'₁ ⊆ goodSet (2 * L) (2 * w) p := by
  intro n_in
  obtain ⟨A_t, hA_t, hcA_t⟩ := Finset.exists_subset_card_eq
    (min_le_left #(A₀ ∩ goodSet L w p) #(B₀ ∩ goodSet L w p))
  obtain ⟨B_t, hB_t, hcB_t⟩ := Finset.exists_subset_card_eq
    (min_le_right #(A₀ ∩ goodSet L w p) #(B₀ ∩ goodSet L w p))
  let I₁ : Finset ℤ := Finset.Icc (-(w : ℤ)) ((L : ℤ) + (w : ℤ))
  let U : Finset ℤ := I₁.filter fun x : ℤ ↦ (x : ZMod p) ∈ A_t
  let V : Finset ℤ := I₁.filter fun y : ℤ ↦ (y : ZMod p) ∈ B_t
  have hcard : ∀ {T : Finset (ZMod p)}, T ⊆ goodSet L w p → #T = n_in →
      #(I₁.filter fun x : ℤ ↦ (x : ZMod p) ∈ T) = n_in := fun {T} hT hcT ↦ by
    have him : (I₁.filter fun x : ℤ ↦ (x : ZMod p) ∈ T).image (Int.cast : ℤ → ZMod p) = T := by
      ext z; simp only [Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, ⟨_, hx⟩, hxz⟩ ↦ hxz ▸ hx, fun hz ↦
        let ⟨x, hxI, hxz⟩ := Finset.mem_image.mp (hT hz); ⟨x, ⟨hxI, hxz ▸ hz⟩, hxz⟩⟩
    have h1 := Finset.card_image_of_injOn ((injOn_intCast_Icc_zmod (M := L) (w := w) (p := p)
      (by omega)).mono (Finset.filter_subset (fun x : ℤ ↦ (x : ZMod p) ∈ T) I₁))
    rw [him] at h1
    exact h1.symm.trans hcT
  have hU_card : #U = n_in := hcard (hA_t.trans Finset.inter_subset_right) hcA_t
  have hV_card : #V = n_in := hcard (hB_t.trans Finset.inter_subset_right) hcB_t
  obtain ⟨U', hU', V', hV', hcU', hcV', hsum'⟩ := hC_int U V (Finset.card_pos.mp (by omega))
    (Finset.card_pos.mp (by omega)) (hU_card.trans hV_card.symm)
  let A'₁ := U'.image (Int.cast : ℤ → ZMod p); let B'₁ := V'.image (Int.cast : ℤ → ZMod p)
  have hsum_im : A'₁ + B'₁ = (U' + V').image (Int.cast : ℤ → ZMod p) := by
    ext z; simp only [Finset.mem_add, Finset.mem_image, A'₁, B'₁]
    exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨x + y,
        ⟨x, hx, y, hy, rfl⟩, by push_cast; rfl⟩,
      by rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩,
        by push_cast; rfl⟩⟩
  have hUV'_sub : U' + V' ⊆ Finset.Icc (-((2 * w : ℕ) : ℤ))
      (((2 * L : ℕ) : ℤ) + ((2 * w : ℕ) : ℤ)) := fun z hz ↦ by
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    have hxI := Finset.mem_Icc.mp (Finset.mem_filter.mp (hU' hx)).1
    have hyI := Finset.mem_Icc.mp (Finset.mem_filter.mp (hV' hy)).1
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum_nat : 2 * n_in - 1 ≤ #(A'₁ + B'₁) := by
    rw [hU_card] at hsum'; rw [hsum_im, Finset.card_image_of_injOn ((injOn_intCast_Icc_zmod
      (M := 2 * L) (w := 2 * w) (by omega)).mono (Finset.coe_subset.mpr hUV'_sub))]
    refine (Nat.cast_le (α := ℝ)).mp ?_
    rwa [Nat.cast_sub (by omega : 1 ≤ 2 * n_in), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hsq_le := mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by exact_mod_cast hn_le : (n_in : ℝ) ≤ (n : ℝ))) hC0
  refine ⟨A'₁, fun z hz ↦ let ⟨x, hx, he⟩ := Finset.mem_image.mp hz
      he ▸ (Finset.mem_inter.mp (hA_t (Finset.mem_filter.mp (hU' hx)).2)).1,
    B'₁, fun z hz ↦ let ⟨y, hy, he⟩ := Finset.mem_image.mp hz
      he ▸ (Finset.mem_inter.mp (hB_t (Finset.mem_filter.mp (hV' hy)).2)).1,
    ((Nat.cast_le.mpr Finset.card_image_le).trans (hU_card ▸ hcU')).trans hsq_le,
    ((Nat.cast_le.mpr Finset.card_image_le).trans (hU_card ▸ hcV')).trans hsq_le,
    hsum_nat, hsum_im ▸ Finset.image_subset_image hUV'_sub⟩

/-- Pulling back subsets under affine normalization `a ↦ d⁻¹ * (a - c)` in `ZMod p`. -/
lemma pullback_affine_zmod {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
    {x₀ y₀ d : ZMod p} (hd : d ≠ 0) {A'₀ B'₀ : Finset (ZMod p)}
    (hA' : A'₀ ⊆ A.image (fun a ↦ d⁻¹ * (a - x₀)))
    (hB' : B'₀ ⊆ B.image (fun b ↦ d⁻¹ * (b - y₀))) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, #A' = #A'₀ ∧ #B' = #B'₀ ∧ #(A' + B') = #(A'₀ + B'₀) := by
  have hinv : ∀ c : ZMod p, Function.Injective (fun u ↦ c + d * u) := fun _ _ _ h ↦
    zmod_mul_left_cancel hd (add_left_cancel h)
  have hsub : ∀ {S X : Finset (ZMod p)} (c : ZMod p), S ⊆ X.image (fun a ↦ d⁻¹ * (a - c)) →
      S.image (fun u ↦ c + d * u) ⊆ X := fun c hS z hz ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hS hu)
    rwa [← mul_assoc, zmod_mul_inv_cancel hd, one_mul, add_sub_cancel]
  have hsum_im : A'₀.image (fun u ↦ x₀ + d * u) + B'₀.image (fun v ↦ y₀ + d * v) =
      (A'₀ + B'₀).image (fun w ↦ (x₀ + y₀) + d * w) := by
    ext z; simp only [Finset.mem_add, Finset.mem_image]
    exact ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨u + v,
        ⟨u, hu, v, hv, rfl⟩, by ring⟩,
      by rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩; exact ⟨x₀ + d * u, ⟨u, hu, rfl⟩, y₀ + d * v,
        ⟨v, hv, rfl⟩, by ring⟩⟩
  exact ⟨A'₀.image (fun u ↦ x₀ + d * u), hsub x₀ hA', B'₀.image (fun v ↦ y₀ + d * v), hsub y₀ hB',
    Finset.card_image_of_injective _ (hinv x₀), Finset.card_image_of_injective _ (hinv y₀),
    by rw [hsum_im, Finset.card_image_of_injective _ (hinv (x₀ + y₀))]⟩

/-- Combining an interior sumset inside `bad` with disjoint exterior sums outside `bad`. -/
lemma union_disjoint_recovery {p : ℕ} {A₀ B₀ A'₁ B'₁ A_o B_o bad : Finset (ZMod p)}
    (hA'₁ : A'₁ ⊆ A₀) (hB'₁ : B'₁ ⊆ B₀) (hAo : A_o ⊆ A₀) (hBo : B_o ⊆ B₀)
    (hgood'₁ : A'₁ + B'₁ ⊆ bad) {n n_in k_rem : ℕ} {C_base C_rec c_sum : ℝ}
    (hk_ge : n - n_in ≤ k_rem) (hc_le : C_base + C_rec ≤ c_sum) (hsqrt_nn : 0 ≤ Real.sqrt (n : ℝ))
    (hcA'₁ : (#A'₁ : ℝ) ≤ C_base * Real.sqrt (n : ℝ))
    (hcB'₁ : (#B'₁ : ℝ) ≤ C_base * Real.sqrt (n : ℝ))
    (hcAo : (#A_o : ℝ) ≤ C_rec * Real.sqrt (n : ℝ)) (hcBo : (#B_o : ℝ) ≤ C_rec * Real.sqrt (n : ℝ))
    (hsum'₁ : 2 * n_in - 1 ≤ #(A'₁ + B'₁)) (hsumo : 2 * k_rem ≤ #((A_o + B_o) \ bad)) :
    ∃ A'₀ ⊆ A₀, ∃ B'₀ ⊆ B₀, (#A'₀ : ℝ) ≤ c_sum * Real.sqrt (n : ℝ) ∧
      (#B'₀ : ℝ) ≤ c_sum * Real.sqrt (n : ℝ) ∧ 2 * n - 1 ≤ #(A'₀ + B'₀) := by
  have hdisj : Disjoint (A'₁ + B'₁) ((A_o + B_o) \ bad) :=
    Finset.disjoint_left.mpr fun _ hz₁ hz₂ ↦ (Finset.mem_sdiff.mp hz₂).2 (hgood'₁ hz₁)
  have hsub : (A'₁ + B'₁) ∪ ((A_o + B_o) \ bad) ⊆ (A'₁ ∪ A_o) + (B'₁ ∪ B_o) :=
    Finset.union_subset (Finset.add_subset_add Finset.subset_union_left Finset.subset_union_left)
      (Finset.sdiff_subset.trans
        (Finset.add_subset_add Finset.subset_union_right Finset.subset_union_right))
  have hsum_tot : 2 * n - 1 ≤ #((A'₁ ∪ A_o) + (B'₁ ∪ B_o)) := by
    have hc := Finset.card_le_card hsub; rw [Finset.card_union_of_disjoint hdisj] at hc; omega
  have hcu : ∀ {S₁ S₂ : Finset (ZMod p)}, (#S₁ : ℝ) ≤ C_base * Real.sqrt (n : ℝ) →
      (#S₂ : ℝ) ≤ C_rec * Real.sqrt (n : ℝ) → (#(S₁ ∪ S₂) : ℝ) ≤ c_sum * Real.sqrt (n : ℝ) :=
      fun {S₁ S₂} h1 h2 ↦ by
    have hu : (#(S₁ ∪ S₂) : ℝ) ≤ (#S₁ : ℝ) + (#S₂ : ℝ) := by
      exact_mod_cast Finset.card_union_le S₁ S₂
    linarith only [hu, h1, h2, mul_le_mul_of_nonneg_right hc_le hsqrt_nn]
  exact ⟨A'₁ ∪ A_o, Finset.union_subset hA'₁ hAo, B'₁ ∪ B_o, Finset.union_subset hB'₁ hBo,
    hcu hcA'₁ hcAo, hcu hcB'₁ hcBo, hsum_tot⟩

private lemma zmod_greedy_disjoint_recovery {p : ℕ}
    {X₀ Y_pool bad : Finset (ZMod p)} {k_bad : ℕ} {c_hit : ℝ} (hY_ne : Y_pool.Nonempty)
    (hk_half : (2 * (k_bad : ℝ)) ≤ (c_hit / 2) * (#Y_pool : ℝ))
    (hgood : ∀ x ∈ X₀, c_hit * (#Y_pool : ℝ) ≤ (#(Y_pool.filter fun y ↦ x + y ∉ bad) : ℝ))
    (T : ℕ) (hT_goal : (2 * (k_bad : ℝ)) ≤ (T : ℝ) * ((#X₀ : ℝ) * (c_hit / 2))) :
    ∃ Y' ⊆ Y_pool, #Y' ≤ T ∧ 2 * k_bad ≤ #((X₀ + Y') \ bad) := by
  have hstep : ∀ t : ℕ, ∃ Y' ⊆ Y_pool, #Y' ≤ t ∧ (2 * k_bad ≤ #((X₀ + Y') \ bad) ∨
      (t : ℝ) * ((#X₀ : ℝ) * (c_hit / 2)) ≤ (#((X₀ + Y') \ bad) : ℝ)) := by
    intro t; induction t with
    | zero => exact ⟨∅, Finset.empty_subset _, by simp, Or.inr (by simp)⟩
    | succ t ih =>
      rcases ih with ⟨Y_t, hY_t, hcY_t, hres⟩
      rcases hres with hdone | hprog
      · exact ⟨Y_t, hY_t, hcY_t.trans (Nat.le_succ t), Or.inl hdone⟩
      · by_cases hdone : 2 * k_bad ≤ #((X₀ + Y_t) \ bad)
        · exact ⟨Y_t, hY_t, hcY_t.trans (Nat.le_succ t), Or.inl hdone⟩
        · push Not at hdone; let S_t := (X₀ + Y_t) \ bad
          let hits : ZMod p → Finset (ZMod p) := fun y ↦ X₀.filter fun x ↦ x + y ∉ bad ∧ x + y ∉ S_t
          have hper_x : ∀ x ∈ X₀, (c_hit / 2) * (#Y_pool : ℝ) ≤
              (#(Y_pool.filter fun y ↦ x + y ∉ bad ∧ x + y ∉ S_t) : ℝ) := fun x hx ↦ by
            let Gx := Y_pool.filter fun y ↦ x + y ∉ bad
            have hGx_eq : Gx.filter (fun y ↦ x + y ∉ S_t) =
                Y_pool.filter fun y ↦ x + y ∉ bad ∧ x + y ∉ S_t := by
              ext y; simp only [Gx, Finset.mem_filter]; tauto
            have hsplit : (#(Gx.filter fun y ↦ x + y ∈ S_t) : ℝ) +
                (#(Gx.filter fun y ↦ x + y ∉ S_t) : ℝ) = (#Gx : ℝ) := by
              exact_mod_cast Finset.card_filter_add_card_filter_not (s := Gx) (fun y ↦ x + y ∈ S_t)
            have hin_r : (#(Gx.filter fun y ↦ x + y ∈ S_t) : ℝ) ≤ (#S_t : ℝ) := by
              exact_mod_cast Finset.card_le_card_of_injOn (fun y ↦ x + y)
                (fun y hy ↦ (Finset.mem_filter.mp hy).2) (fun _ _ _ _ h ↦ add_left_cancel h)
            have hS_lt : (#S_t : ℝ) < (2 * (k_bad : ℝ)) := by exact_mod_cast hdone
            rw [← hGx_eq]; linarith only [hsplit, hin_r, hS_lt, hk_half, hgood x hx]
          have hsum_ge : (#Y_pool : ℝ) * ((#X₀ : ℝ) * (c_hit / 2)) ≤
              ∑ y ∈ Y_pool, (#(hits y) : ℝ) := by
            have hsum_eq : ∑ y ∈ Y_pool, (#(hits y) : ℝ) =
                ∑ x ∈ X₀, (#(Y_pool.filter fun y ↦ x + y ∉ bad ∧ x + y ∉ S_t) : ℝ) := by
              exact_mod_cast (by simp_rw [hits, Finset.card_filter]; exact Finset.sum_comm)
            calc (#Y_pool : ℝ) * ((#X₀ : ℝ) * (c_hit / 2))
                = ∑ _x ∈ X₀, ((c_hit / 2) * (#Y_pool : ℝ)) := by simp; ring
              _ ≤ ∑ x ∈ X₀, (#(Y_pool.filter fun y ↦ x + y ∉ bad ∧ x + y ∉ S_t) : ℝ) :=
                  Finset.sum_le_sum hper_x
              _ = ∑ y ∈ Y_pool, (#(hits y) : ℝ) := hsum_eq.symm
          obtain ⟨y, hy_pool, hy_hits⟩ : ∃ y ∈ Y_pool, (#X₀ : ℝ) * (c_hit / 2) ≤
            (#(hits y) : ℝ) := by
            by_contra! hno; have hlt := Finset.sum_lt_sum_of_nonempty hY_ne hno
            rw [Finset.sum_const, nsmul_eq_mul] at hlt; linarith only [hsum_ge, hlt]
          let S_next := (X₀ + insert y Y_t) \ bad
          have hc_next : (#S_t : ℝ) + (#(hits y) : ℝ) ≤ (#S_next : ℝ) := by
            let H_im : Finset (ZMod p) := (hits y).image (· + y)
            have hH_sub : H_im ⊆ S_next := fun z hz ↦ by
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
              have hxf := Finset.mem_filter.mp hx
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_add.mpr
                ⟨x, hxf.1, y, Finset.mem_insert_self y Y_t, rfl⟩, hxf.2.1⟩
            have hc := Finset.card_le_card (Finset.union_subset
              (Finset.sdiff_subset_sdiff (Finset.add_subset_add_left (Finset.subset_insert y Y_t))
                Finset.Subset.rfl) hH_sub)
            rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz₂
              exact (Finset.mem_filter.mp hx).2.2 hz₁)] at hc
            dsimp only [H_im] at hc
            rw [Finset.card_image_of_injective _ (add_left_injective y)] at hc
            exact_mod_cast hc
          refine ⟨insert y Y_t, Finset.insert_subset hy_pool hY_t,
            (Finset.card_insert_le _ _).trans (by omega), Or.inr ?_⟩
          push_cast; linarith only [hprog, hy_hits, hc_next]
  obtain ⟨Y', hY'_sub, hY'_card, hres⟩ := hstep T
  refine ⟨Y', hY'_sub, hY'_card, hres.elim id fun h ↦ (Nat.cast_le (α := ℝ)).mp ?_⟩
  exact show ((2 * k_bad : ℕ) : ℝ) ≤ (#((X₀ + Y') \ bad) : ℝ) by push_cast; exact hT_goal.trans h

private lemma add_natCast_notMem_goodSet_of_bounds {M w_bad p : ℕ} [NeZero p]
    (hMp : M + 2 * w_bad < p) {x : ZMod p} {j : ℕ}
    (hlo : M + w_bad < x.val + j) (hhi : x.val + j < p - w_bad) :
    x + (j : ZMod p) ∉ goodSet M w_bad p := by
  rw [notMem_goodSet_iff hMp, ZMod.val_add, ZMod.val_natCast_of_lt (by omega : j < p),
    Nat.mod_eq_of_lt (by omega)]; exact ⟨hlo, hhi⟩

private lemma piece1_notMem_goodSet {L w_bad g p : ℕ} [NeZero p]
    (hp : 2 * L + 2 * (g + w_bad) < p) {x : ZMod p} (hx : x ∉ goodSet L (g + w_bad) p)
    (hp1 : x.val ≤ p - w_bad - L - 1) {j : ℕ} (hj : j ∈ Finset.Icc (L + 1 - g) L) :
    x + (j : ZMod p) ∉ goodSet (2 * L) w_bad p := by
  have _ := (notMem_goodSet_iff (M := L) (w := g + w_bad) (by omega)).mp hx
  rw [Finset.mem_Icc] at hj
  exact add_natCast_notMem_goodSet_of_bounds (by omega) (by omega) (by omega)

private lemma piece2_notMem_goodSet {L w_bad g p : ℕ} [NeZero p]
    (hp : 2 * L + 2 * (g + w_bad) < p) (hg : 1 ≤ g) {x : ZMod p}
    (hx : x ∉ goodSet L (g + w_bad) p) (hp2 : 2 * L + w_bad + 1 ≤ x.val)
    {j : ℕ} (hj : j ∈ Finset.Icc 0 (g - 1)) :
    x + (j : ZMod p) ∉ goodSet (2 * L) w_bad p := by
  have _ := (notMem_goodSet_iff (M := L) (w := g + w_bad) (by omega)).mp hx
  rw [Finset.mem_Icc] at hj
  exact add_natCast_notMem_goodSet_of_bounds (by omega) (by omega) (by omega)

private lemma piece3_notMem_goodSet {L w_bad p : ℕ} [NeZero p] (hp : 2 * L + 2 * w_bad < p)
    {x : ZMod p} (hlo : p - w_bad - L ≤ x.val) (hhi : x.val ≤ 2 * L + w_bad)
    {j : ℕ} (hj : j ∈ Finset.Icc (2 * L + w_bad + 1 - x.val) (p - w_bad - 1 - x.val)) :
    j ∈ Finset.Icc 0 L ∧ x + (j : ZMod p) ∉ goodSet (2 * L) w_bad p := by
  rw [Finset.mem_Icc] at hj
  exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    add_natCast_notMem_goodSet_of_bounds hp (by omega) (by omega)⟩

private lemma card_inter_Icc_ge {L p : ℕ} [NeZero p] (hLp : L < p)
    {Y''₀ : Finset (ZMod p)} (hY'' : Y''₀ ⊆ goodSet L 0 p) {J : Finset ℕ}
    (hJ : J ⊆ Finset.Icc 0 L) :
    #J - (L + 1 - #Y''₀) ≤ #(Y''₀ ∩ J.image (Nat.cast : ℕ → ZMod p)) := by
  let Jm : Finset (ZMod p) := J.image (Nat.cast : ℕ → ZMod p)
  have hJm_card : #Jm = #J := Finset.card_image_of_injOn fun a ha b hb heq ↦ by
    have hval := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt (by have := (Finset.mem_Icc.mp (hJ ha)).2; omega),
      ZMod.val_natCast_of_lt (by have := (Finset.mem_Icc.mp (hJ hb)).2; omega)] at hval
  have hJm_sub : Jm ⊆ goodSet L 0 p := fun z hz ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    rw [mem_goodSet_zero_iff hLp,
      ZMod.val_natCast_of_lt (by have := (Finset.mem_Icc.mp (hJ hj)).2; omega)]
    exact (Finset.mem_Icc.mp (hJ hj)).2
  have hunion := (Finset.card_le_card (Finset.union_subset hY'' hJm_sub)).trans_eq
    (card_goodSet_zero hLp)
  have hadd := Finset.card_union_add_card_inter Y''₀ Jm
  change #J - (L + 1 - #Y''₀) ≤ #(Y''₀ ∩ Jm); omega

/-- Outlier recovery from a single far residue outside `goodSet L w₂ p` paired with dense arc. -/
lemma case2_outlier_pair {p : ℕ} [Fact p.Prime]
    {X_full Y_full Y''₀ : Finset (ZMod p)} {L w₁ w₂ g k_rem : ℕ}
    (hY''_sub : Y''₀ ⊆ Y_full) (hY''_good : Y''₀ ⊆ goodSet L 0 p)
    (hLw2 : 2 * L + 4 * w₂ < p) (hw2 : w₂ = 2 * w₁ + g) (hg1 : 1 ≤ g) (hgL : g ≤ L)
    (hgap : 2 * k_rem ≤ g - (L + 1 - #Y''₀)) {x : ZMod p} (hx : x ∈ X_full \ goodSet L w₂ p) :
    ∃ X_o ⊆ X_full, ∃ Y_o ⊆ Y_full,
      #X_o = 1 ∧ #Y_o = 2 * k_rem ∧ 2 * k_rem ≤ #((X_o + Y_o) \ goodSet (2 * L) (2 * w₁) p) := by
  have hx_not : x ∉ goodSet L (g + 2 * w₁) p := (by omega : w₂ = g + 2 * w₁) ▸
    (Finset.mem_sdiff.mp hx).2
  have hJ_ex : ∃ J : Finset ℕ, J ⊆ Finset.Icc 0 L ∧ g ≤ #J ∧
      ∀ j ∈ J, x + (j : ZMod p) ∉ goodSet (2 * L) (2 * w₁) p := by
    by_cases hp1 : x.val ≤ p - 2 * w₁ - L - 1
    · exact ⟨Finset.Icc (L + 1 - g) L, Finset.Icc_subset_Icc (by omega) le_rfl,
        by rw [Nat.card_Icc]; omega, fun j hj ↦ piece1_notMem_goodSet (by omega) hx_not hp1 hj⟩
    · by_cases hp2 : 2 * L + 2 * w₁ + 1 ≤ x.val
      · exact ⟨Finset.Icc 0 (g - 1), Finset.Icc_subset_Icc le_rfl (by omega),
          by rw [Nat.card_Icc]; omega,
          fun j hj ↦ piece2_notMem_goodSet (by omega) hg1 hx_not hp2 hj⟩
      · exact ⟨Finset.Icc (2 * L + 2 * w₁ + 1 - x.val) (p - 2 * w₁ - 1 - x.val),
          fun j hj ↦ (piece3_notMem_goodSet (by omega) (by omega) (by omega) hj).1,
          by rw [Nat.card_Icc]; omega,
          fun j hj ↦ (piece3_notMem_goodSet (by omega) (by omega) (by omega) hj).2⟩
  obtain ⟨J, hJ_sub, hg_J, hJ_not⟩ := hJ_ex
  obtain ⟨Y_o, hY_o_sub, hY_o_card⟩ := Finset.exists_subset_card_eq (hgap.trans
    ((Nat.sub_le_sub_right hg_J _).trans (card_inter_Icc_ge (by omega) hY''_good hJ_sub)))
  have hsum_eq : ({x} + Y_o) = Y_o.image (x + ·) := by
    ext z; simp only [Finset.mem_add, Finset.mem_singleton, Finset.mem_image]
    exact ⟨by rintro ⟨_, ha, y, hy, rfl⟩; exact ⟨y, hy, ha ▸ rfl⟩,
      by rintro ⟨y, hy, rfl⟩; exact ⟨x, rfl, y, hy, rfl⟩⟩
  have hsum_not : ({x} + Y_o) \ goodSet (2 * L) (2 * w₁) p = {x} + Y_o := by
    rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
    intro z hz₁ hz₂; rw [hsum_eq] at hz₁; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (hY_o_sub hy)).2
    exact hJ_not j hj hz₂
  refine ⟨{x}, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hx).1,
    Y_o, hY_o_sub.trans (Finset.inter_subset_left.trans hY''_sub), Finset.card_singleton x,
    hY_o_card, ?_⟩
  rw [hsum_not, hsum_eq, Finset.card_image_of_injective _ (add_right_injective x), hY_o_card]

private lemma case1_greedy_core {p : ℕ} {β c_hit : ℝ}
    {X_full Y_full X_p Y_pool : Finset (ZMod p)} {L k_bad n m : ℕ}
    (hm_ge : Real.sqrt (n : ℝ) ≤ (m : ℝ)) (hm_le : (m : ℝ) ≤ 2 * Real.sqrt (n : ℝ))
    (hn_pos : 1 ≤ n) (hk_le_n : k_bad ≤ n) (hXp_sub : X_p ⊆ X_full) (hm_Xp : m ≤ #X_p)
    (hYp_ne : Y_pool.Nonempty) (hYp_sub : Y_pool ⊆ Y_full) (hc_pos : 0 < c_hit)
    (h4c_le : 4 / c_hit ≤ 16 / β + 23)
    (hk_half : (2 * (k_bad : ℝ)) ≤ (c_hit / 2) * (#Y_pool : ℝ))
    (hgood : ∀ x ∈ X_p, c_hit * (#Y_pool : ℝ) ≤
      (#(Y_pool.filter fun y ↦ x + y ∉ goodSet (2 * L) 0 p) : ℝ)) :
    ∃ X_o ⊆ X_full, ∃ Y_o ⊆ Y_full, (#X_o : ℝ) ≤ 2 * Real.sqrt (n : ℝ) ∧
      (#Y_o : ℝ) ≤ (16 / β + 24) * Real.sqrt (n : ℝ) ∧
        2 * k_bad ≤ #((X_o + Y_o) \ goodSet (2 * L) 0 p) := by
  obtain ⟨X₀, hX₀_sub, hX₀_card⟩ := Finset.exists_subset_card_eq hm_Xp
  let T := Nat.ceil ((4 / c_hit) * Real.sqrt (n : ℝ))
  have hT_goal : (2 * (k_bad : ℝ)) ≤ (T : ℝ) * ((#X₀ : ℝ) * (c_hit / 2)) := by
    have h1 : ((4 / c_hit) * Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) * (c_hit / 2)) ≤
        (T : ℝ) * ((#X₀ : ℝ) * (c_hit / 2)) :=
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hX₀_card ▸ hm_ge) (by positivity)) (Nat.cast_nonneg T))
    have hsq : ((4 / c_hit) * Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) * (c_hit / 2)) =
        2 * (n : ℝ) := by
      calc ((4 / c_hit) * Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) * (c_hit / 2))
          = 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by field_simp; ring
        _ = 2 * (n : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
    have hkn : (2 * (k_bad : ℝ)) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : 2 * k_bad ≤ 2 * n)
    linarith only [h1, hsq, hkn]
  obtain ⟨Y', hY'_sub, hY'_card, hsum'⟩ :=
    zmod_greedy_disjoint_recovery hYp_ne hk_half (fun x hx ↦ hgood x (hX₀_sub hx)) T hT_goal
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn_pos)
  refine ⟨X₀, hX₀_sub.trans hXp_sub, Y', hY'_sub.trans hYp_sub,
    by linarith only [show (#X₀ : ℝ) = (m : ℝ) from by exact_mod_cast hX₀_card, hm_le], ?_, hsum'⟩
  have hT_lt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (4 / c_hit) * Real.sqrt (n : ℝ))
  have h4c_mul := mul_le_mul_of_nonneg_right h4c_le (Real.sqrt_nonneg n)
  have hrw : (16 / β + 23) * Real.sqrt (n : ℝ) + Real.sqrt (n : ℝ) =
      (16 / β + 24) * Real.sqrt (n : ℝ) := by ring
  linarith only [show (#Y' : ℝ) ≤ (T : ℝ) from by exact_mod_cast hY'_card,
    hT_lt, hsqrt_ge1, h4c_mul, hrw]

/-- Outlier recovery from at least `3 * m` elements outside `goodSet L g p` via 3-piece partition.
-/
lemma case1_piece_recovery {p : ℕ} [Fact p.Prime] {β : ℝ} (hβ : 0 < β)
    {X_full Y_full Y''₀ : Finset (ZMod p)} {L g k_bad n m : ℕ}
    (hm_ge : Real.sqrt (n : ℝ) ≤ (m : ℝ)) (hm_le : (m : ℝ) ≤ 2 * Real.sqrt (n : ℝ))
    (hn_pos : 1 ≤ n) (hk_bad_pos : 1 ≤ k_bad) (hk_le_n : k_bad ≤ n)
    (hY''_ne : Y''₀.Nonempty) (hY''_sub : Y''₀ ⊆ Y_full) (hY''_good : Y''₀ ⊆ goodSet L 0 p)
    (hLg : 2 * L + 2 * g < p) (hg1 : 1 ≤ g) (hgL : g ≤ L)
    (hpool_small : 48 * k_bad ≤ g - (L + 1 - #Y''₀))
    (hpiece3_half : (2 * (k_bad : ℝ)) ≤ ((β / 4) / 2) * (#Y''₀ : ℝ))
    (hpiece3_hit : (β / 4) * (#Y''₀ : ℝ) ≤ (((p - 2 * L - 1) - (L + 1 - #Y''₀) : ℕ) : ℝ))
    (hX_big : 3 * m ≤ #(X_full \ goodSet L g p)) :
    ∃ X_o ⊆ X_full, ∃ Y_o ⊆ Y_full, (#X_o : ℝ) ≤ 2 * Real.sqrt (n : ℝ) ∧
      (#Y_o : ℝ) ≤ (16 / β + 24) * Real.sqrt (n : ℝ) ∧
        2 * k_bad ≤ #((X_o + Y_o) \ goodSet (2 * L) 0 p) := by
  let X_sub := X_full \ goodSet L g p
  let X₁ := X_sub.filter fun x : ZMod p ↦ x.val ≤ p - L - 1
  let X₂ := X_sub.filter fun x : ZMod p ↦ 2 * L + 1 ≤ x.val
  let X₃ := X_sub.filter fun x : ZMod p ↦ p - L ≤ x.val ∧ x.val ≤ 2 * L
  have hcov : X_sub ⊆ X₁ ∪ X₂ ∪ X₃ := fun x hx ↦ by
    simp only [X₁, X₂, X₃, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : x.val ≤ p - L - 1; · exact Or.inl (Or.inl ⟨hx, h1⟩)
    · by_cases h2 : 2 * L + 1 ≤ x.val; · exact Or.inl (Or.inr ⟨hx, h2⟩)
      · exact Or.inr ⟨hx, by omega, by omega⟩
  have hsum_ge : 3 * m ≤ #X₁ + #X₂ + #X₃ := hX_big.trans ((Finset.card_le_card hcov).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)))
  have hpiece12 : ∀ {X_p : Finset (ZMod p)} {J : Finset ℕ}, X_p ⊆ X_full → m ≤ #X_p →
      J ⊆ Finset.Icc 0 L → g ≤ #J →
      (∀ x ∈ X_p, ∀ j ∈ J, x + (j : ZMod p) ∉ goodSet (2 * L) 0 p) →
      ∃ X_o ⊆ X_full, ∃ Y_o ⊆ Y_full, (#X_o : ℝ) ≤ 2 * Real.sqrt (n : ℝ) ∧
        (#Y_o : ℝ) ≤ (16 / β + 24) * Real.sqrt (n : ℝ) ∧
          2 * k_bad ≤ #((X_o + Y_o) \ goodSet (2 * L) 0 p) :=
      fun {X_p J} hXp hmXp hJ hgJ hJnot ↦ by
    let Y_pool := Y''₀ ∩ J.image (Nat.cast : ℕ → ZMod p)
    have hpool_ge : 48 * k_bad ≤ #Y_pool := hpool_small.trans
      ((Nat.sub_le_sub_right hgJ _).trans (card_inter_Icc_ge (by omega) hY''_good hJ))
    refine case1_greedy_core hm_ge hm_le hn_pos hk_le_n hXp hmXp
      (Finset.card_pos.mp (by omega : 0 < #Y_pool)) (Finset.inter_subset_left.trans hY''_sub)
      one_pos (by linarith only [show (0 : ℝ) ≤ 16 / β by positivity])
      (by have hpr : (48 * (k_bad : ℝ)) ≤ (#Y_pool : ℝ) := by exact_mod_cast hpool_ge
          linarith only [hpr]) fun x hx ↦ ?_
    rw [Finset.filter_true_of_mem fun y hy ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).2
      exact hJnot x hx j hj, one_mul]
  by_cases hm1 : m ≤ #X₁
  · exact hpiece12 ((Finset.filter_subset _ _).trans Finset.sdiff_subset) hm1
      (Finset.Icc_subset_Icc (by omega) le_rfl) (by rw [Nat.card_Icc]; omega) fun x hx j hj ↦
      piece1_notMem_goodSet (w_bad := 0) (by omega)
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2 (Finset.mem_filter.mp hx).2 hj
  · by_cases hm2 : m ≤ #X₂
    · exact hpiece12 ((Finset.filter_subset _ _).trans Finset.sdiff_subset) hm2
        (Finset.Icc_subset_Icc le_rfl (by omega)) (by rw [Nat.card_Icc]; omega) fun x hx j hj ↦
        piece2_notMem_goodSet (w_bad := 0) (by omega) hg1
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2 (Finset.mem_filter.mp hx).2 hj
    · refine case1_greedy_core hm_ge hm_le hn_pos hk_le_n (X_p := X₃) (Y_pool := Y''₀)
        (c_hit := β / 4) ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
        (by omega : m ≤ #X₃) hY''_ne hY''_sub (by positivity)
        (by linarith only [show 4 / (β / 4) = 16 / β by ring]) hpiece3_half fun x hx ↦ ?_
      have hxb : p - L ≤ x.val ∧ x.val ≤ 2 * L := (Finset.mem_filter.mp hx).2
      let Jx := Finset.Icc (2 * L + 0 + 1 - x.val) (p - 0 - 1 - x.val)
      have hsub : Y''₀ ∩ Jx.image (Nat.cast : ℕ → ZMod p) ⊆
          Y''₀.filter fun y ↦ x + y ∉ goodSet (2 * L) 0 p := fun y hy ↦ by
        obtain ⟨hyY, hyJ⟩ := Finset.mem_inter.mp hy
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hyJ
        exact Finset.mem_filter.mpr
          ⟨hyY, (piece3_notMem_goodSet (w_bad := 0) (by omega) hxb.1 hxb.2 hj).2⟩
      have h1 := card_inter_Icc_ge (by omega : L < p) hY''_good fun j hj ↦
        (piece3_notMem_goodSet (w_bad := 0) (by omega) hxb.1 hxb.2 hj).1
      rw [show #Jx = p - 2 * L - 1 by dsimp only [Jx]; rw [Nat.card_Icc]; omega] at h1
      exact hpiece3_hit.trans (by exact_mod_cast h1.trans (Finset.card_le_card hsub))

end Papers.arxiv_2210_07196
