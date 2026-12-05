module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongsheng Wu, Xiande Zhang, "Balanced
   reconstruction codes for single edits", arXiv:2207.00832 (v1),
   https://arxiv.org/abs/2207.00832. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00832.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Central

/-!
# Confusability Upper Bounds and Redundancy Lower Bounds

Formalizes Proposition  (`main.tex:355-362`),
establishing upper bounds on the cardinality of balanced binary codes avoiding Type-A or Type-B
confusable pairs and deriving the resulting asymptotic redundancy lower bounds.

## Main declarations

- `Papers.arxiv_2207_00832.card_le_of_slice_bound`: sequential 1-coordinate slicing upper
  bound on finite dependent product spaces.
- `Papers.arxiv_2207_00832.card_blockAvoiding_le`: upper bound on binary words avoiding a
  forbidden block set across disjoint blocks.
- `Papers.arxiv_2207_00832.card_le_of_no_typeAConfusable`,
  `Papers.arxiv_2207_00832.lowerbound_typeA`: finite size bound and $\frac{1}{2}\log_2 n +
  \log_2\log_2 n - O(1)$ redundancy lower bound for Type-A-confusable-free balanced codes
  (Proposition (i)).
- `Papers.arxiv_2207_00832.card_le_of_no_typeBConfusable`,
  `Papers.arxiv_2207_00832.lowerbound_typeB`: finite size bound and $\frac{1}{2}\log_2 n +
  \log_2\log_2 n - O(1)$ redundancy lower bound for Type-B-confusable-free balanced codes
  (Proposition (ii)).
- `Papers.arxiv_2207_00832.card_le_of_no_typeAConfusable_one`,
  `Papers.arxiv_2207_00832.lowerbound_typeB_one`: exact finite upper bound and
  $\Delta + 1 - o(1)$ redundancy lower bound for codes avoiding Type-B confusability with $m = 1$
  (Type-A confusability with $m = 1$, Proposition (iii)).

## Source correspondence

- `main.tex:355-362`: redundancy lower bounds under Type-A, Type-B, and
  $m = 1$ confusability avoidance.

## Formalization Notes

- `main.tex:360` ((iii)): states "not Type-B-confusable with $m = 1$",
  whereas Definition  (`main.tex:300`) restricts Type-B confusability to
  $m \ge 2$ (`lowerbound_typeB_one_literal_false`). As explicitly glossed by the authors at
  `main.tex:729`, the intended condition at $m = 1$ is Type-A confusability with $m = 1$
  (`lowerbound_typeB_one`).
-/

public section

namespace Papers.arxiv_2207_00832

open Finset

/-! ### 1. General 1-coordinate slicing upper bound -/

/-- Sequential 1-coordinate slicing upper bound: if for every coordinate `j : Fin t` and every
prefix on coordinates `< j`, at most `M j` values occur at coordinate `j` in `S`, then
`S.card ≤ ∏ j : Fin t, M j`. -/
theorem card_le_of_slice_bound {t : ℕ} {α : Fin t → Type*}
    [∀ j, DecidableEq (α j)]
    (S : Finset (∀ j, α j)) (M : Fin t → ℕ)
    (hslice : ∀ (j : Fin t) (p : ∀ i : Fin j.1, α ⟨i.1, Nat.lt_trans i.2 j.2⟩),
      ((S.filter fun y ↦ ∀ i : Fin j.1,
        y ⟨i.1, Nat.lt_trans i.2 j.2⟩ = p i).image fun y ↦ y j).card ≤ M j) :
    S.card ≤ ∏ j : Fin t, M j := by
  induction t with
  | zero =>
    rw [Fin.prod_univ_zero]
    simpa using Finset.card_le_card (Finset.subset_univ S)
  | succ t ih =>
    let proj : (∀ j : Fin (t + 1), α j) → (∀ i : Fin t, α i.castSucc) :=
      fun y i ↦ y i.castSucc
    rw [Finset.card_eq_sum_card_image proj S, Fin.prod_univ_castSucc]
    have hfiber : ∀ p ∈ S.image proj, (S.filter fun y ↦ proj y = p).card ≤ M (Fin.last t) := by
      intro p _
      have hinj : Set.InjOn (fun y : ∀ j : Fin (t + 1), α j ↦ y (Fin.last t))
          ↑(S.filter fun y ↦ proj y = p) := by
        intro y₁ hy₁ y₂ hy₂ hlast
        simp only [Finset.mem_coe, Finset.mem_filter] at hy₁ hy₂
        ext j
        exact Fin.lastCases hlast (fun i ↦ congr_fun (hy₁.2.trans hy₂.2.symm) i) j
      rw [← Finset.card_image_of_injOn hinj]
      have hsub : (S.filter fun y ↦ proj y = p).image (fun y ↦ y (Fin.last t)) ⊆
          (S.filter fun y ↦ ∀ i : Fin (Fin.last t).1,
            y ⟨i.1, Nat.lt_trans i.2 (Fin.last t).2⟩ = p i).image (fun y ↦ y (Fin.last t)) := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨y, hy, rfl⟩
        simp only [Finset.mem_filter] at hy
        exact Finset.mem_image.mpr
          ⟨y, Finset.mem_filter.mpr ⟨hy.1, fun i ↦ congr_fun hy.2 i⟩, rfl⟩
      exact le_trans (Finset.card_le_card hsub) (hslice (Fin.last t) p)
    calc ∑ p ∈ S.image proj, (S.filter fun y ↦ proj y = p).card
        ≤ ∑ _p ∈ S.image proj, M (Fin.last t) := Finset.sum_le_sum hfiber
      _ = (S.image proj).card * M (Fin.last t) := by simp
      _ ≤ (∏ i : Fin t, M i.castSucc) * M (Fin.last t) := by
        refine Nat.mul_le_mul_right _ (ih (S.image proj) (fun i ↦ M i.castSucc) ?_)
        intro j q
        have hsub : ((S.image proj).filter fun z ↦ ∀ i : Fin j.1,
            z ⟨i.1, Nat.lt_trans i.2 j.2⟩ = q i).image (fun z ↦ z j) ⊆
            (S.filter fun y ↦ ∀ i : Fin j.castSucc.1,
              y ⟨i.1, Nat.lt_trans i.2 j.castSucc.2⟩ = q i).image (fun y ↦ y j.castSucc) := by
          intro a ha
          rcases Finset.mem_image.mp ha with ⟨z, hz, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_image] at hz
          rcases hz.1 with ⟨y, hyS, rfl⟩
          exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyS, fun i ↦ hz.2 i⟩, rfl⟩
        exact le_trans (Finset.card_le_card hsub) (hslice j.castSucc q)

/-- Extract block `j` of length `B` from a binary word of length `n`. -/
def blockSlice {n : ℕ} (B : ℕ) (j : ℕ) (hj : (j + 1) * B ≤ n) (x : Fin n → ZMod 2) :
    Fin B → ZMod 2 :=
  fun r ↦ x ⟨j * B + r.1, by nlinarith [r.2]⟩

/-- Coordinate evaluation of `blockSlice`. -/
@[simp]
theorem blockSlice_apply {n : ℕ} (B j : ℕ) (hj : (j + 1) * B ≤ n) (x : Fin n → ZMod 2)
    (r : Fin B) : blockSlice B j hj x r = x ⟨j * B + r.1, by nlinarith [r.2]⟩ := by
  unfold blockSlice
  rfl

/-- Words of length `n` avoiding a forbidden set `F` on each of `t` disjoint blocks of length `B`
have cardinality at most `(2 ^ B - F.card) ^ t * 2 ^ (n - t * B)`. -/
theorem card_blockAvoiding_le {n t B : ℕ} (htB : t * B ≤ n)
    (F : Finset (Fin B → ZMod 2)) (W : Finset (Fin n → ZMod 2))
    (hW : ∀ x ∈ W, ∀ j : Fin t,
      blockSlice B j.1 (by nlinarith [j.2]) x ∉ F) :
    W.card ≤ (2 ^ B - F.card) ^ t * 2 ^ (n - t * B) := by
  let splitWord : (Fin n → ZMod 2) → (Fin t → (Fin B → ZMod 2)) × (Fin (n - t * B) → ZMod 2) :=
    fun x ↦ (fun j ↦ blockSlice B j.1 (by nlinarith [j.2]) x, fun r ↦ x ⟨t * B + r.1, by omega⟩)
  have hinj : Set.InjOn splitWord W := by
    intro x _ y _ hxy
    have hb := congr_arg Prod.fst hxy
    have htail := congr_arg Prod.snd hxy
    ext i
    by_cases hi : i.1 < t * B
    · have hBpos : 0 < B := Nat.pos_of_ne_zero fun hB0 ↦ by subst hB0; simp at hi
      let j : Fin t := ⟨i.1 / B, Nat.div_lt_of_lt_mul (by nlinarith)⟩
      let r : Fin B := ⟨i.1 % B, Nat.mod_lt _ hBpos⟩
      have hid : (⟨j.1 * B + r.1, by nlinarith [j.2, r.2]⟩ : Fin n) = i := by
        ext; dsimp [j, r]; rw [Nat.mul_comm]; exact Nat.div_add_mod i.1 B
      have hjr := congr_fun (congr_fun hb j) r
      simpa [splitWord, blockSlice_apply, hid] using hjr
    · let r : Fin (n - t * B) := ⟨i.1 - t * B, by omega⟩
      have hid : (⟨t * B + r.1, by omega⟩ : Fin n) = i := by ext; dsimp [r]; omega
      simpa [splitWord, hid] using congr_fun htail r
  rw [← Finset.card_image_of_injOn hinj]
  let img := W.image splitWord
  rw [Finset.card_eq_sum_card_image Prod.snd img]
  have hfiber : ∀ tail ∈ img.image Prod.snd,
      (img.filter fun p ↦ p.snd = tail).card ≤ (2 ^ B - F.card) ^ t := by
    intro tail _
    let S := (img.filter fun p ↦ p.snd = tail).image Prod.fst
    have hinjFst : Set.InjOn Prod.fst
        ((img.filter fun p ↦ p.snd = tail) :
          Set ((Fin t → (Fin B → ZMod 2)) × (Fin (n - t * B) → ZMod 2))) := by
      intro p₁ hp₁ p₂ hp₂ hfst
      simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      ext <;> simp [hfst, hp₁.2, hp₂.2]
    rw [← Finset.card_image_of_injOn hinjFst]
    have hslice := card_le_of_slice_bound S (fun _ : Fin t ↦ 2 ^ B - F.card) (by
      intro j p
      have hsub : ((S.filter fun y ↦ ∀ i : Fin j.1,
          y ⟨i.1, Nat.lt_trans i.2 j.2⟩ = p i).image fun y ↦ y j) ⊆ Finset.univ \ F := by
        intro b hb
        rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
        simp only [Finset.mem_filter] at hy
        rcases Finset.mem_image.mp hy.1 with ⟨q, hq, rfl⟩
        simp only [Finset.mem_filter] at hq
        rcases Finset.mem_image.mp hq.1 with ⟨x, hxW, rfl⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hW x hxW j⟩
      calc (((S.filter fun y ↦ ∀ i : Fin j.1,
            y ⟨i.1, Nat.lt_trans i.2 j.2⟩ = p i).image fun y ↦ y j).card)
          ≤ (Finset.univ \ F).card := Finset.card_le_card hsub
        _ = 2 ^ B - F.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ F)]
          simp [ZMod.card])
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hslice
  calc ∑ tail ∈ img.image Prod.snd, (img.filter fun p ↦ p.snd = tail).card
      ≤ ∑ _tail ∈ img.image Prod.snd, (2 ^ B - F.card) ^ t := Finset.sum_le_sum hfiber
    _ = (img.image Prod.snd).card * (2 ^ B - F.card) ^ t := by simp
    _ ≤ (Finset.univ : Finset (Fin (n - t * B) → ZMod 2)).card * (2 ^ B - F.card) ^ t :=
      Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.subset_univ _))
    _ = (2 ^ B - F.card) ^ t * 2 ^ (n - t * B) := by simp [ZMod.card, Nat.mul_comm]

/-! ### 2. Central binomial and exponential helper inequalities -/

private theorem centralBinom_mul_sqrt_le_four_pow (k : ℕ) :
    ((2 * k).choose k : ℝ) * Real.sqrt (2 * k + 1 : ℝ) ≤ (4 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec : (k + 1) * (2 * (k + 1)).choose (k + 1) =
        2 * (2 * k + 1) * (2 * k).choose k := by
      simpa [Nat.centralBinom_eq_two_mul_choose] using Nat.succ_mul_centralBinom_succ k
    have hrecR : ((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
      exact_mod_cast hrec
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hsq : (2 * (k : ℝ) + 1) * Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 1) ≤
        2 * ((k : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1) := by
      conv_lhs => rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) + 1)]
      conv_rhs => rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1))]
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      push_cast
      nlinarith [sq_nonneg (k : ℝ)]
    calc ((2 * (k + 1)).choose (k + 1) : ℝ) * Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 1)
        = (2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) *
            Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 1)) / ((k : ℝ) + 1) := by
          rw [← hrecR]; field_simp
      _ = (((2 * k).choose k : ℝ) *
            (2 * ((2 * (k : ℝ) + 1) * Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 1)))) /
            ((k : ℝ) + 1) := by ring
      _ ≤ (((2 * k).choose k : ℝ) *
            (2 * (2 * ((k : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1)))) / ((k : ℝ) + 1) := by
          gcongr
      _ = 4 * (((2 * k).choose k : ℝ) * Real.sqrt (2 * (k : ℝ) + 1)) := by
          field_simp; ring
      _ ≤ 4 * (4 : ℝ) ^ k := by gcongr
      _ = (4 : ℝ) ^ (k + 1) := by ring

private theorem logb_two_choose_le (k : ℕ) (hk : 1 ≤ k) :
    Real.logb 2 ((2 * k).choose k : ℝ) ≤ 2 * (k : ℝ) - (1 / 2 : ℝ) * Real.logb 2 (2 * k : ℝ) := by
  have hcb_pos : (0 : ℝ) < ((2 * k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have hle : ((2 * k).choose k : ℝ) * Real.sqrt (2 * (k : ℝ)) ≤ (2 : ℝ) ^ (2 * k) := by
    calc ((2 * k).choose k : ℝ) * Real.sqrt (2 * (k : ℝ))
        ≤ ((2 * k).choose k : ℝ) * Real.sqrt (2 * (k : ℝ) + 1) := by
          gcongr; linarith
      _ ≤ (4 : ℝ) ^ k := centralBinom_mul_sqrt_le_four_pow k
      _ = (2 : ℝ) ^ (2 * k) := by norm_num [pow_mul]
  have hlog := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
    (mul_pos hcb_pos (Real.sqrt_pos.mpr h2k_pos)) (by positivity)).mpr hle
  have hlog_sqrt : Real.logb 2 (Real.sqrt (2 * (k : ℝ))) =
      (1 / 2 : ℝ) * Real.logb 2 (2 * (k : ℝ)) := by
    have hsq : Real.sqrt (2 * (k : ℝ)) ^ 2 = 2 * (k : ℝ) := Real.sq_sqrt h2k_pos.le
    have h2 : Real.logb 2 (Real.sqrt (2 * (k : ℝ)) ^ 2) =
        (2 : ℝ) * Real.logb 2 (Real.sqrt (2 * (k : ℝ))) := by
      rw [Real.logb_pow]; norm_num
    rw [hsq] at h2
    linarith
  rw [Real.logb_mul hcb_pos.ne' (Real.sqrt_pos.mpr h2k_pos).ne', hlog_sqrt,
      Real.logb_pow] at hlog
  simp only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one, Nat.cast_mul,
    Nat.cast_ofNat] at hlog
  linarith

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := ZMod.val_lt a
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
  · left
    exact (ZMod.val_eq_zero a).mp (by omega)
  · right
    have hval : a = (a.val : ZMod 2) := (ZMod.natCast_zmod_val a).symm
    rw [hval, h1]
    norm_num

private theorem sum_fin_two_mul {k : ℕ} (g : Fin (2 * k) → ℕ) :
    ∑ i : Fin (2 * k), g i =
      ∑ m : Fin k, (g ⟨2 * m.1, by omega⟩ + g ⟨2 * m.1 + 1, by omega⟩) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (∑ i : Fin (2 * (k + 1)), g i) =
        (∑ i : Fin (2 * k), g ⟨i.1, by omega⟩) +
          g ⟨2 * k, by omega⟩ + g ⟨2 * k + 1, by omega⟩ := by
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      have h0 : (∑ i : Fin (2 * (k + 1)), g i) =
          ∑ i : Fin (2 * k + 1 + 1), g ⟨i.1, by omega⟩ :=
        Fintype.sum_equiv (finCongr h2k) _ _ fun _ ↦ rfl
      rw [h0, Fin.sum_univ_castSucc]
      have hmid : (∑ i : Fin (2 * k + 1), g ⟨i.castSucc.1, by omega⟩) =
          (∑ i : Fin (2 * k), g ⟨i.1, by omega⟩) + g ⟨2 * k, by omega⟩ := by
        rw [Fin.sum_univ_castSucc]
        rfl
      rw [hmid]
      rfl
    rw [h1, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

private theorem hammingNorm_eq_sum_ite {m : ℕ} (w : Fin m → ZMod 2) :
    hammingNorm w = ∑ i : Fin m, if w i ≠ 0 then 1 else 0 := by
  simp [hammingNorm, Finset.card_filter]

private theorem eight_mul_le_two_pow_half (q : ℕ) (hq : 26 ≤ q) :
    8 * q * (q + 1) ≤ 2 ^ (q / 2) := by
  have hmid : ∀ m : ℕ, 13 ≤ m → 8 * (2 * m + 1) * (2 * m + 2) ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      rw [hpow]
      nlinarith
  have hm : 13 ≤ q / 2 := by omega
  have hle := hmid (q / 2) hm
  have hqle : q ≤ 2 * (q / 2) + 1 := by omega
  nlinarith

private theorem redundancy_lower_bound_of_block_est {k B M : ℕ}
    (hk : 2 ^ 25 ≤ k)
    (hB1 : 1 ≤ B) (hB2 : B ≤ Nat.log 2 (2 * k) / 2 + 1)
    (hM1 : Nat.log 2 (2 * k) / 4 ≤ M) (hM2 : M ≤ Nat.log 2 (2 * k))
    {C : Finset (Fin (2 * k) → ZMod 2)} (hCne : C.Nonempty)
    (hcard : C.card ≤ (2 * k).choose k / (M + 1) +
      (2 ^ B - 1) ^ ((2 * k) / B) * 2 ^ (2 * k - ((2 * k) / B) * B)) :
    (1 / 2 : ℝ) * Real.logb 2 (2 * k : ℝ) + Real.logb 2 (Real.logb 2 (2 * k : ℝ)) - 3 ≤
      codeRedundancy (2 * k) C := by
  let n := 2 * k
  let q := Nat.log 2 n
  let t := n / B
  let L := M + 1
  have hq26 : 26 ≤ q := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 26 ≤ n)
  have h2q_le_n : 2 ^ q ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt_2q1 : n < 2 ^ (q + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have htB : t * B ≤ n := Nat.div_mul_le_self n B
  have hq_le_2q : q ≤ 2 ^ q := Nat.lt_two_pow_self.le
  have hq_le_n : q ≤ n := hq_le_2q.trans h2q_le_n
  have hB_le_q : B ≤ q := by dsimp [q, n] at *; omega
  have hB_le_n : B ≤ n := hB_le_q.trans hq_le_n
  have ht_pos : 1 ≤ t := Nat.div_pos hB_le_n hB1
  have hn_le_2tB : n ≤ 2 * t * B := by
    have hmod : n % B < B := Nat.mod_lt n hB1
    have hdiv : n = B * t + n % B := (Nat.div_add_mod n B).symm
    nlinarith
  have h2q_le_2tq : (2 : ℝ) ^ q ≤ 2 * (t : ℝ) * (q : ℝ) := by
    have hnat : 2 ^ q ≤ 2 * t * q :=
      calc 2 ^ q ≤ n := h2q_le_n
        _ ≤ 2 * t * B := hn_le_2tB
        _ ≤ 2 * t * q := Nat.mul_le_mul_left (2 * t) hB_le_q
    exact_mod_cast hnat
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2B_ub : (2 : ℝ) ^ B ≤ 2 * (2 : ℝ) ^ (q / 2) := by
    have hnat : 2 ^ B ≤ 2 * 2 ^ (q / 2) :=
      (Nat.pow_le_pow_right (by norm_num) hB2).trans (by rw [pow_succ'])
    exact_mod_cast hnat
  have h2half_sq : (2 : ℝ) ^ (q / 2) * (2 : ℝ) ^ (q / 2) ≤ (2 : ℝ) ^ q := by
    exact_mod_cast (by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega) :
      2 ^ (q / 2) * 2 ^ (q / 2) ≤ 2 ^ q)
  have ht_div_2B : (2 : ℝ) ^ (q / 2) / (4 * (q : ℝ)) ≤ (t : ℝ) / (2 : ℝ) ^ B := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (q / 2) := by positivity
    calc (2 : ℝ) ^ (q / 2) * (2 : ℝ) ^ B
        ≤ (2 : ℝ) ^ (q / 2) * (2 * (2 : ℝ) ^ (q / 2)) := by gcongr
      _ = 2 * ((2 : ℝ) ^ (q / 2) * (2 : ℝ) ^ (q / 2)) := by ring
      _ ≤ 2 * (2 : ℝ) ^ q := by gcongr
      _ ≤ (t : ℝ) * (4 * (q : ℝ)) := by linarith
  have h8q : 2 * ((q : ℝ) + 1) ≤ (2 : ℝ) ^ (q / 2) / (4 * (q : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hr : 8 * (q : ℝ) * ((q : ℝ) + 1) ≤ (2 : ℝ) ^ (q / 2) :=
      by exact_mod_cast eight_mul_le_two_pow_half q hq26
    linarith
  have hnp1_sq_le_exp : ((n : ℝ) + 1) ^ 2 ≤ Real.exp ((t : ℝ) / (2 : ℝ) ^ B) := by
    have hnp1_le : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (q + 1) := by
      exact_mod_cast (by omega : n + 1 ≤ 2 ^ (q + 1))
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow_e : (2 : ℝ) ^ (q + 1) ≤ Real.exp ((q + 1 : ℕ) : ℝ) := by
      calc (2 : ℝ) ^ (q + 1) ≤ (Real.exp 1) ^ (q + 1) := pow_le_pow_left₀ (by norm_num) h2e _
        _ = Real.exp ((q + 1 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    have hsq : ((n : ℝ) + 1) ^ 2 ≤ Real.exp (2 * ((q : ℝ) + 1)) := by
      have h1 := pow_le_pow_left₀ (by positivity) (le_trans hnp1_le hpow_e) 2
      rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) = 2 * ((q : ℝ) + 1) by
        push_cast; ring] at h1
    exact le_trans hsq (Real.exp_le_exp.mpr (le_trans h8q ht_div_2B))
  have hmiss_bound : (((2 ^ B - 1) ^ t * 2 ^ (n - t * B) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2 := by
    have h2B_pos : 1 ≤ 2 ^ B := Nat.one_le_pow _ _ (by norm_num)
    have hcast : (((2 ^ B - 1) ^ t * 2 ^ (n - t * B) : ℕ) : ℝ) =
        ((2 : ℝ) ^ B - 1) ^ t * (2 : ℝ) ^ (n - t * B) := by
      push_cast [Nat.cast_sub h2B_pos]; rfl
    have hfactor : ((2 : ℝ) ^ B - 1) ^ t * (2 : ℝ) ^ (n - t * B) =
        (1 - 1 / (2 : ℝ) ^ B) ^ t * (2 : ℝ) ^ n := by
      have hsub : (2 : ℝ) ^ B - 1 = (1 - 1 / (2 : ℝ) ^ B) * (2 : ℝ) ^ B := by field_simp
      rw [hsub, mul_pow, mul_assoc]
      congr 1
      rw [← pow_mul, ← pow_add, Nat.mul_comm B t, Nat.add_sub_cancel' htB]
    have h1sub_nonneg : 0 ≤ 1 - 1 / (2 : ℝ) ^ B := by
      have : 1 / (2 : ℝ) ^ B ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast h2B_pos) (by positivity)
      linarith
    have hpow_exp : (1 - 1 / (2 : ℝ) ^ B) ^ t ≤ Real.exp (-((t : ℝ) / (2 : ℝ) ^ B)) := by
      calc (1 - 1 / (2 : ℝ) ^ B) ^ t
          ≤ (Real.exp (-(1 / (2 : ℝ) ^ B))) ^ t :=
            pow_le_pow_left₀ h1sub_nonneg (Real.one_sub_le_exp_neg _) t
        _ = Real.exp (-((t : ℝ) / (2 : ℝ) ^ B)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hexp_neg : Real.exp (-((t : ℝ) / (2 : ℝ) ^ B)) ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) hnp1_sq_le_exp
    rw [hcast, hfactor]
    calc (1 - 1 / (2 : ℝ) ^ B) ^ t * (2 : ℝ) ^ n
        ≤ Real.exp (-((t : ℝ) / (2 : ℝ) ^ B)) * (2 : ℝ) ^ n := by gcongr
      _ ≤ (1 / ((n : ℝ) + 1) ^ 2) * (2 : ℝ) ^ n := by gcongr
      _ = (2 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2 := by ring
  have h2n_le_choose : (2 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2 ≤ ((2 * k).choose k : ℝ) / (L : ℝ) := by
    have h4k : (4 : ℝ) ^ k ≤ ((n : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
      have hnat := Nat.four_pow_le_two_mul_add_one_mul_centralBinom k
      rw [Nat.centralBinom_eq_two_mul_choose] at hnat
      exact_mod_cast hnat
    have h2n_eq : (2 : ℝ) ^ n = (4 : ℝ) ^ k := by dsimp [n]; rw [pow_mul]; norm_num
    have hL_le_nat : L ≤ n + 1 :=
      calc L = M + 1 := rfl
        _ ≤ q + 1 := Nat.add_le_add_right hM2 1
        _ ≤ n + 1 := Nat.add_le_add_right hq_le_n 1
    have hL_le : (L : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hL_le_nat
    rw [div_le_div_iff₀ (by positivity) (by positivity), h2n_eq]
    calc (4 : ℝ) ^ k * (L : ℝ)
        ≤ ((n : ℝ) + 1) * ((2 * k).choose k : ℝ) * (L : ℝ) := by gcongr
      _ ≤ ((n : ℝ) + 1) * ((2 * k).choose k : ℝ) * ((n : ℝ) + 1) := by gcongr
      _ = ((2 * k).choose k : ℝ) * ((n : ℝ) + 1) ^ 2 := by ring
  have hcardR : (C.card : ℝ) ≤ 2 * ((2 * k).choose k : ℝ) / (L : ℝ) := by
    have hdiv_le : (((2 * k).choose k / L : ℕ) : ℝ) ≤ ((2 * k).choose k : ℝ) / (L : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self ((2 * k).choose k) L
    have hcard_cast : (C.card : ℝ) ≤ (((2 * k).choose k / L : ℕ) : ℝ) +
        (((2 ^ B - 1) ^ t * 2 ^ (n - t * B) : ℕ) : ℝ) := by exact_mod_cast hcard
    calc (C.card : ℝ)
        ≤ (((2 * k).choose k / L : ℕ) : ℝ) +
            (((2 ^ B - 1) ^ t * 2 ^ (n - t * B) : ℕ) : ℝ) := hcard_cast
      _ ≤ ((2 * k).choose k : ℝ) / (L : ℝ) + (2 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2 :=
            add_le_add hdiv_le hmiss_bound
      _ ≤ ((2 * k).choose k : ℝ) / (L : ℝ) + ((2 * k).choose k : ℝ) / (L : ℝ) :=
            add_le_add_right h2n_le_choose _
      _ = 2 * ((2 * k).choose k : ℝ) / (L : ℝ) := by ring
  have hCpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hCne.card_pos
  have hcb_pos : (0 : ℝ) < ((2 * k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ 2 * k)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hlogC := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hCpos (by positivity)).mpr hcardR
  rw [Real.logb_div (by positivity) hL_pos.ne', Real.logb_mul (by norm_num) hcb_pos.ne',
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlogC
  have hcb_ub := logb_two_choose_le k (by omega)
  have hlog_n_pos : 0 < Real.logb 2 (2 * (k : ℝ)) :=
    Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (by omega : 1 < 2 * k))
  have hlog_n_lt : Real.logb 2 (2 * (k : ℝ)) < (q : ℝ) + 1 := by
    have hlt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity)
      (by exact_mod_cast hn_lt_2q1 : 2 * (k : ℝ) < (2 : ℝ) ^ (q + 1))
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlt
    push_cast at hlt; exact hlt
  have hquarter : (1 / 4 : ℝ) * Real.logb 2 (2 * (k : ℝ)) ≤ (L : ℝ) := by
    have hr1 : (q : ℝ) + 1 ≤ 4 * ((q / 4 : ℕ) : ℝ) + 4 := by
      have := (by exact_mod_cast (by omega : q + 1 ≤ 4 * (q / 4 + 1)) :
        ((q + 1 : ℕ) : ℝ) ≤ ((4 * (q / 4 + 1) : ℕ) : ℝ))
      push_cast at this; linarith
    have hr2 : ((q / 4 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hL_eq : (L : ℝ) = (M : ℝ) + 1 := by push_cast [L]; rfl
    linarith
  have hlogL_lb : Real.logb 2 (Real.logb 2 (2 * (k : ℝ))) - 2 ≤ Real.logb 2 (L : ℝ) := by
    have hmono := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (1 / 4 : ℝ) * Real.logb 2 (2 * (k : ℝ))) hL_pos).mpr hquarter
    rw [Real.logb_mul (by norm_num) hlog_n_pos.ne'] at hmono
    have hlog14 : Real.logb 2 (1 / 4 : ℝ) = -2 := by
      rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_one,
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    linarith
  rw [codeRedundancy_def]; push_cast; linarith

/-! ### 3. Proposition `lowerbound` (i) and (ii): Type-A and Type-B confusability -/

private def replaceBlock {n : ℕ} (B j : ℕ) (x : Fin n → ZMod 2) (w : Fin B → ZMod 2) :
    Fin n → ZMod 2 :=
  fun i ↦
    if h : j * B ≤ i.1 ∧ i.1 < (j + 1) * B then
      w ⟨i.1 - j * B, by rw [Nat.succ_mul] at h; omega⟩
    else x i

private theorem replaceBlock_eq_of_not_mem {n B j : ℕ} {x : Fin n → ZMod 2} {w : Fin B → ZMod 2}
    {i : Fin n} (hi : ¬ (j * B ≤ i.1 ∧ i.1 < (j + 1) * B)) :
    replaceBlock B j x w i = x i :=
  dite_eq_right hi

private theorem blockSlice_replaceBlock_self {n B j : ℕ} (hj : (j + 1) * B ≤ n)
    (x : Fin n → ZMod 2) (w : Fin B → ZMod 2) :
    blockSlice B j hj (replaceBlock B j x w) = w := by
  ext r
  dsimp [blockSlice, replaceBlock]
  have hmem : j * B ≤ j * B + r.1 ∧ j * B + r.1 < (j + 1) * B := by
    rw [Nat.succ_mul]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left r.2 _⟩
  rw [dite_eq_left hmem]
  congr 1; ext; simp

private theorem blockSlice_replaceBlock_ne {n B j j' : ℕ} (hj' : (j' + 1) * B ≤ n)
    (hne : j' ≠ j) (x : Fin n → ZMod 2) (w : Fin B → ZMod 2) :
    blockSlice B j' hj' (replaceBlock B j x w) = blockSlice B j' hj' x := by
  ext r
  dsimp [blockSlice]
  refine replaceBlock_eq_of_not_mem ?_
  intro hmem
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith [r.2]

private theorem sum_filter_block {n B j : ℕ} (hj : (j + 1) * B ≤ n) (y : Fin n → ZMod 2) :
    (∑ i ∈ Finset.univ.filter fun i : Fin n ↦ j * B ≤ i.1 ∧ i.1 < (j + 1) * B,
      if y i ≠ 0 then 1 else 0) = hammingNorm (blockSlice B j hj y) := by
  rw [hammingNorm_eq_sum_ite]
  refine (Finset.sum_bij (fun r _ ↦ ⟨j * B + r.1, by nlinarith [r.2]⟩)
    ?_ ?_ ?_ (fun r _ ↦ rfl)).symm
  · intro r _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Nat.succ_mul]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left r.2 _⟩
  · intro r₁ _ r₂ _ h
    ext
    have hval := congr_arg Fin.val h
    dsimp only at hval
    omega
  · intro i hi
    have hp := (Finset.mem_filter.mp hi).2
    rw [Nat.succ_mul] at hp
    refine ⟨⟨i.1 - j * B, by omega⟩, Finset.mem_univ _, ?_⟩
    ext; simp; omega

private theorem hammingNorm_replaceBlock {n B j : ℕ} (hj : (j + 1) * B ≤ n)
    (x : Fin n → ZMod 2) (w : Fin B → ZMod 2)
    (hw : hammingNorm w = hammingNorm (blockSlice B j hj x)) :
    hammingNorm (replaceBlock B j x w) = hammingNorm x := by
  classical
  rw [hammingNorm_eq_sum_ite, hammingNorm_eq_sum_ite]
  let p : Fin n → Prop := fun i ↦ j * B ≤ i.1 ∧ i.1 < (j + 1) * B
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p
        (fun i ↦ if replaceBlock B j x w i ≠ 0 then 1 else 0),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ p
        (fun i ↦ if x i ≠ 0 then 1 else 0)]
  have hout : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ p i),
        (if replaceBlock B j x w i ≠ 0 then 1 else 0) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ p i), (if x i ≠ 0 then 1 else 0) :=
    Finset.sum_congr rfl fun i hi ↦ by
      simp only [replaceBlock_eq_of_not_mem (Finset.mem_filter.mp hi).2]
  rw [hout, sum_filter_block hj, sum_filter_block hj, blockSlice_replaceBlock_self, hw]

private theorem list_ofFn_slice {n : ℕ} (w : Fin n → ZMod 2) (s L : ℕ) (hsL : s + L ≤ n) :
    List.ofFn w =
      (List.ofFn w).take s ++
        List.ofFn (fun r : Fin L ↦ w ⟨s + r.1, by omega⟩) ++
        (List.ofFn w).drop (s + L) := by
  have h1 := List.take_append_drop s (List.ofFn w)
  have h2 := List.take_append_drop L ((List.ofFn w).drop s)
  rw [List.drop_drop] at h2
  have hmid : ((List.ofFn w).drop s).take L =
      List.ofFn (fun r : Fin L ↦ w ⟨s + r.1, by omega⟩) := by
    refine List.ext_getElem (by simp; omega) fun r hr1 hr2 ↦ ?_
    simp [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  rw [hmid] at h2; rw [← h2, ← List.append_assoc] at h1
  exact h1.symm

private theorem list_ofFn_take_eq {n s : ℕ} {x y : Fin n → ZMod 2}
    (h : ∀ i : Fin n, i.1 < s → y i = x i) :
    (List.ofFn y).take s = (List.ofFn x).take s := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  simp only [List.getElem_take, List.getElem_ofFn]
  have his : i < s := by
    simp only [List.length_take, List.length_ofFn] at hi1
    exact lt_of_lt_of_le hi1 (min_le_left _ _)
  exact h ⟨i, by simp only [List.length_take, List.length_ofFn] at hi1; omega⟩ his

private theorem list_ofFn_drop_eq {n s : ℕ} {x y : Fin n → ZMod 2}
    (h : ∀ i : Fin n, s ≤ i.1 → y i = x i) :
    (List.ofFn y).drop s = (List.ofFn x).drop s := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  have hsi : s + i < n := by simp at hi1; omega
  simp only [List.getElem_drop, List.getElem_ofFn]
  exact h ⟨s + i, hsi⟩ (Nat.le_add_right s i)

private theorem list_ofFn_eq_of_outside_block {n B j : ℕ} (hj : (j + 1) * B ≤ n)
    {x y : Fin n → ZMod 2}
    (hout : ∀ i : Fin n, ¬ (j * B ≤ i.1 ∧ i.1 < (j + 1) * B) → x i = y i) :
    List.ofFn y = (List.ofFn x).take (j * B) ++
      List.ofFn (blockSlice B j hj y) ++ (List.ofFn x).drop ((j + 1) * B) := by
  have htake := list_ofFn_take_eq (s := j * B) fun i hi ↦ (hout i (by omega)).symm
  have hdrop := list_ofFn_drop_eq (s := (j + 1) * B) fun i hi ↦ (hout i (by omega)).symm
  have hs := list_ofFn_slice y (j * B) B (by nlinarith)
  refine hs.trans ?_
  congr 1
  · congr 1
  · rw [show j * B + B = (j + 1) * B by ring, hdrop]

private theorem card_le_of_blockClique {n t B M : ℕ} (htB : t * B ≤ n)
    (pat : Fin (M + 1) → (Fin B → ZMod 2))
    (hinj : Function.Injective pat)
    (hwt : ∀ r : Fin (M + 1), hammingNorm (pat r) = hammingNorm (pat 0))
    (Conf : (Fin n → ZMod 2) → (Fin n → ZMod 2) → Prop)
    (hconf : ∀ (x y : Fin n → ZMod 2) (j : Fin t) (a b : Fin (M + 1)),
      x ∈ balancedWords n → y ∈ balancedWords n → a ≠ b →
      (∀ i : Fin n, ¬ (j.1 * B ≤ i.1 ∧ i.1 < (j.1 + 1) * B) → x i = y i) →
      blockSlice B j.1 (by nlinarith [j.2]) x = pat a →
      blockSlice B j.1 (by nlinarith [j.2]) y = pat b →
      Conf x y)
    {C : Finset (Fin n → ZMod 2)} (hC : C ⊆ balancedWords n)
    (hfree : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ Conf x y) :
    C.card ≤ n.choose (n / 2) / (M + 1) + (2 ^ B - 1) ^ t * 2 ^ (n - t * B) := by
  classical
  let W : Finset (Fin B → ZMod 2) := Finset.univ.image pat
  let hitSet : (Fin n → ZMod 2) → Finset (Fin t) := fun x ↦
    Finset.univ.filter fun j : Fin t ↦ blockSlice B j.1 (by nlinarith [j.2]) x ∈ W
  let C_hit := C.filter fun x ↦ (hitSet x).Nonempty
  let C_miss := C.filter fun x ↦ ¬ (hitSet x).Nonempty
  rw [(Finset.card_filter_add_card_filter_not fun x ↦ (hitSet x).Nonempty).symm]
  refine Nat.add_le_add ?_ ?_
  · let patIdx : (Fin B → ZMod 2) → Fin (M + 1) := fun b ↦
      if h : b ∈ W then Classical.choose (Finset.mem_image.mp h) else 0
    have hpatIdx_spec : ∀ b ∈ W, pat (patIdx b) = b := fun b hb ↦ by
      dsimp [patIdx]; rw [dite_eq_left hb]; exact (Classical.choose_spec (Finset.mem_image.mp hb)).2
    let shiftAt : (Fin n → ZMod 2) → Fin t → Fin (M + 1) → (Fin n → ZMod 2) := fun x j d ↦
      replaceBlock B j.1 x (pat (patIdx (blockSlice B j.1 (by nlinarith [j.2]) x) + d))
    let shiftWord : (Fin n → ZMod 2) → Fin (M + 1) → (Fin n → ZMod 2) := fun x d ↦
      if hx : (hitSet x).Nonempty then shiftAt x ((hitSet x).min' hx) d else x
    have hhitEq : ∀ x (d : Fin (M + 1)), hitSet (shiftWord x d) = hitSet x := by
      intro x d; dsimp [shiftWord]
      split_ifs with hx
      · ext j; simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hj : j = (hitSet x).min' hx
        · subst hj
          rw [blockSlice_replaceBlock_self]
          exact ⟨fun _ ↦ (Finset.mem_filter.mp ((hitSet x).min'_mem hx)).2,
            fun _ ↦ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
        · rw [blockSlice_replaceBlock_ne _ (Fin.val_ne_of_ne hj)]
      · rfl
    have himg : (C_hit ×ˢ (Finset.univ : Finset (Fin (M + 1)))).image
        (fun p ↦ shiftWord p.1 p.2) ⊆ balancedWords n := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨⟨x, d⟩, hxd, rfl⟩
      have hxHit : x ∈ C_hit := (Finset.mem_product.mp hxd).1
      have hxC : x ∈ C := (Finset.mem_filter.mp hxHit).1
      have hxne : (hitSet x).Nonempty := (Finset.mem_filter.mp hxHit).2
      dsimp [shiftWord, shiftAt]
      rw [dite_eq_left hxne, mem_balancedWords]
      set j₀ := (hitSet x).min' hxne
      set r₀ := patIdx (blockSlice B j₀.1 (by nlinarith [j₀.2]) x)
      have hpat_eq : pat r₀ = blockSlice B j₀.1 (by nlinarith [j₀.2]) x :=
        hpatIdx_spec _ (Finset.mem_filter.mp ((hitSet x).min'_mem hxne)).2
      rw [hammingNorm_replaceBlock (by nlinarith [j₀.2]) _ _
        (by rw [← hpat_eq, hwt (r₀ + d), hwt r₀])]
      exact mem_balancedWords.mp (hC hxC)
    have hinjShift : Set.InjOn (fun p : (Fin n → ZMod 2) × Fin (M + 1) ↦ shiftWord p.1 p.2)
        ↑(C_hit ×ˢ (Finset.univ : Finset (Fin (M + 1)))) := by
      rintro ⟨x₁, d₁⟩ hp₁ ⟨x₂, d₂⟩ hp₂ hEq
      dsimp only at hEq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true,
        C_hit, Finset.mem_filter] at hp₁ hp₂
      rcases hp₁ with ⟨hx₁C, hx₁ne⟩; rcases hp₂ with ⟨hx₂C, hx₂ne⟩
      have hhit : hitSet x₁ = hitSet x₂ := by rw [← hhitEq x₁ d₁, ← hhitEq x₂ d₂, hEq]
      have hjEq : (hitSet x₁).min' hx₁ne = (hitSet x₂).min' hx₂ne := le_antisymm
        (Finset.min'_le _ _ (hhit.symm ▸ (hitSet x₂).min'_mem hx₂ne))
        (Finset.min'_le _ _ (hhit ▸ (hitSet x₁).min'_mem hx₁ne))
      set j₀ := (hitSet x₁).min' hx₁ne
      have hj₀B : (j₀.1 + 1) * B ≤ n := by nlinarith [j₀.2]
      rw [show shiftWord x₁ d₁ = shiftAt x₁ j₀ d₁ from dite_eq_left hx₁ne,
          show shiftWord x₂ d₂ = shiftAt x₂ j₀ d₂ by
            dsimp [shiftWord]; rw [dite_eq_left hx₂ne, ← hjEq]] at hEq
      set r₁ := patIdx (blockSlice B j₀.1 hj₀B x₁)
      set r₂ := patIdx (blockSlice B j₀.1 hj₀B x₂)
      have hout : ∀ i : Fin n, ¬ (j₀.1 * B ≤ i.1 ∧ i.1 < (j₀.1 + 1) * B) → x₁ i = x₂ i := by
        intro i hi
        have h1 := replaceBlock_eq_of_not_mem (x := x₁) (w := pat (r₁ + d₁)) hi
        have h2 := replaceBlock_eq_of_not_mem (x := x₂) (w := pat (r₂ + d₂)) hi
        exact h1.symm.trans (congr_fun hEq i |>.trans h2)
      have hblk₁ : blockSlice B j₀.1 hj₀B x₁ = pat r₁ :=
        (hpatIdx_spec _ (Finset.mem_filter.mp ((hitSet x₁).min'_mem hx₁ne)).2).symm
      have hmem₂ : j₀ ∈ hitSet x₂ := hjEq ▸ (hitSet x₂).min'_mem hx₂ne
      have hblk₂ : blockSlice B j₀.1 hj₀B x₂ = pat r₂ :=
        (hpatIdx_spec _ (Finset.mem_filter.mp hmem₂).2).symm
      have hrEq : r₁ = r₂ := by
        by_contra hrne
        have hxyNe : x₁ ≠ x₂ := fun hxy ↦ hrne (hinj (by rw [← hblk₁, ← hblk₂, hxy]))
        exact hfree x₁ hx₁C x₂ hx₂C hxyNe
          (hconf x₁ x₂ j₀ r₁ r₂ (hC hx₁C) (hC hx₂C) hrne hout hblk₁ hblk₂)
      have hxEq : x₁ = x₂ := by
        ext i
        by_cases hi : j₀.1 * B ≤ i.1 ∧ i.1 < (j₀.1 + 1) * B
        · have hi' : j₀.1 * B ≤ i.1 ∧ i.1 < j₀.1 * B + B := by rwa [Nat.succ_mul] at hi
          let r : Fin B := ⟨i.1 - j₀.1 * B, by omega⟩
          have hid : (⟨j₀.1 * B + r.1, by nlinarith [r.2]⟩ : Fin n) = i := by ext; dsimp [r]; omega
          have hb : blockSlice B j₀.1 hj₀B x₁ r = blockSlice B j₀.1 hj₀B x₂ r := by
            rw [hblk₁, hblk₂, hrEq]
          simpa [blockSlice, hid] using hb
        · exact hout i hi
      have hblkShift : pat (r₁ + d₁) = pat (r₂ + d₂) := by
        have h1 := blockSlice_replaceBlock_self hj₀B x₁ (pat (r₁ + d₁))
        have h2 := blockSlice_replaceBlock_self hj₀B x₂ (pat (r₂ + d₂))
        exact h1.symm.trans (congrArg (blockSlice B j₀.1 hj₀B) hEq |>.trans h2)
      have hdEq : d₁ = d₂ := by
        have hadd := hinj hblkShift
        rw [hrEq] at hadd
        exact add_left_cancel hadd
      exact Prod.ext hxEq hdEq
    have hmul_le : C_hit.card * (M + 1) ≤ n.choose (n / 2) := by
      calc C_hit.card * (M + 1)
          = (C_hit ×ˢ (Finset.univ : Finset (Fin (M + 1)))).card := by simp [Finset.card_product]
        _ = ((C_hit ×ˢ (Finset.univ : Finset (Fin (M + 1)))).image
              (fun p ↦ shiftWord p.1 p.2)).card := (Finset.card_image_of_injOn hinjShift).symm
        _ ≤ (balancedWords n).card := Finset.card_le_card himg
        _ = n.choose (n / 2) := card_balancedWords n
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos M)).mpr hmul_le
  · have hmiss_avoid : ∀ x ∈ C_miss, ∀ j : Fin t,
        blockSlice B j.1 (by nlinarith [j.2]) x ∉ ({pat 0} : Finset (Fin B → ZMod 2)) := by
      intro x hx j hmem
      refine (Finset.mem_filter.mp hx).2 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
      rw [Finset.mem_singleton.mp hmem]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    simpa [C_miss] using
      card_blockAvoiding_le htB ({pat 0} : Finset (Fin B → ZMod 2)) C_miss hmiss_avoid

private theorem altList01_add (a b : ℕ) : altList01 (a + b) = altList01 a ++ altList01 b := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, altList01_succ, altList01_succ, ih, List.append_assoc]

private theorem altList10_add (a b : ℕ) : altList10 (a + b) = altList10 a ++ altList10 b := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, altList10_succ, altList10_succ, ih, List.append_assoc]

private theorem getElem_altList01 (k i : ℕ) (hi : i < (altList01 k).length) :
    (altList01 k)[i] = if i % 2 = 0 then (0 : ZMod 2) else 1 := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    rcases i with _ | _ | i
    · simp
    · simp
    · simp only [altList01_succ, List.cons_append, List.nil_append, List.getElem_cons_succ]
      rw [ih i (by simp only [length_altList01] at hi ⊢; omega)]
      have hmod : (i + 1 + 1) % 2 = i % 2 := by omega
      simp [hmod]

private theorem getElem_altList10 (k i : ℕ) (hi : i < (altList10 k).length) :
    (altList10 k)[i] = if i % 2 = 0 then (1 : ZMod 2) else 0 := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    rcases i with _ | _ | i
    · simp
    · simp
    · simp only [altList10_succ, List.cons_append, List.nil_append, List.getElem_cons_succ]
      rw [ih i (by simp only [length_altList10] at hi ⊢; omega)]
      have hmod : (i + 1 + 1) % 2 = i % 2 := by omega
      simp [hmod]

private def typeAPat (M : ℕ) (r : Fin (M + 1)) : Fin (2 * M) → ZMod 2 :=
  fun i ↦ if i.1 < 2 * r.1 then (if i.1 % 2 = 0 then 0 else 1)
          else (if i.1 % 2 = 0 then 1 else 0)

private theorem list_ofFn_typeAPat (M : ℕ) (r : Fin (M + 1)) :
    List.ofFn (typeAPat M r) = altList01 r.1 ++ altList10 (M - r.1) := by
  refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
  simp only [List.getElem_ofFn]
  by_cases hi : i < 2 * r.1
  · have hlt : i < (altList01 r.1).length := by simp [hi]
    rw [List.getElem_append_left hlt, getElem_altList01 r.1 i hlt]
    simp [typeAPat, hi]
  · have hle : (altList01 r.1).length ≤ i := by simp; omega
    have hsub : i - (altList01 r.1).length < (altList10 (M - r.1)).length := by
      simp only [List.length_ofFn] at hi1
      simp only [length_altList01, length_altList10]
      omega
    rw [List.getElem_append_right hle, getElem_altList10 (M - r.1) _ hsub]
    simp only [length_altList01]
    have hmod : (i - 2 * r.1) % 2 = i % 2 := by omega
    simp [typeAPat, hi, hmod]

private theorem hammingNorm_typeAPat (M : ℕ) (r : Fin (M + 1)) :
    hammingNorm (typeAPat M r) = M := by
  rw [hammingNorm_eq_sum_ite, sum_fin_two_mul]
  have hterm : ∀ q : Fin M,
      (if typeAPat M r ⟨2 * q.1, by omega⟩ ≠ 0 then 1 else 0) +
        (if typeAPat M r ⟨2 * q.1 + 1, by omega⟩ ≠ 0 then 1 else 0) = 1 := by
    intro q; dsimp [typeAPat]
    have hm0 : (2 * q.1) % 2 = 0 := by omega
    have hm1 : (2 * q.1 + 1) % 2 = 1 := by omega
    by_cases hq : q.1 < r.1
    · have h0 : 2 * q.1 < 2 * r.1 := by omega
      have h1 : 2 * q.1 + 1 < 2 * r.1 := by omega
      simp [h0, h1, hm0, hm1]
    · have h0 : ¬ (2 * q.1 < 2 * r.1) := by omega
      have h1 : ¬ (2 * q.1 + 1 < 2 * r.1) := by omega
      simp [h0, h1, hm0, hm1]
  simp_rw [hterm]
  simp

private theorem typeAPat_injective (M : ℕ) : Function.Injective (typeAPat M) := by
  intro a b hab
  rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
  · have hval := congr_fun hab ⟨2 * a.1, by omega⟩
    dsimp [typeAPat] at hval
    have h1 : ¬ (2 * a.1 < 2 * a.1) := by omega
    have h2 : 2 * a.1 < 2 * b.1 := by omega
    have hm : (2 * a.1) % 2 = 0 := by omega
    simp only [h1, ↓reduceIte, h2, hm] at hval
    exact absurd hval (by decide)
  · exact Fin.ext heq
  · have hval := congr_fun hab ⟨2 * b.1, by omega⟩
    dsimp [typeAPat] at hval
    have h1 : 2 * b.1 < 2 * a.1 := by omega
    have h2 : ¬ (2 * b.1 < 2 * b.1) := by omega
    have hm : (2 * b.1) % 2 = 0 := by omega
    simp only [h1, ↓reduceIte, h2, hm] at hval
    exact absurd hval (by decide)

private theorem typeAConfusable_symm {n m : ℕ} {x y : Fin n → ZMod 2}
    (h : TypeAConfusable x y m) : TypeAConfusable y x m := by
  rw [typeAConfusable_iff] at h ⊢
  rcases h with ⟨hx, hy, hxy, hm, u, v, hcases⟩
  refine ⟨hy, hx, hxy.symm, hm, u, v, ?_⟩
  rcases hcases with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
  · right; exact ⟨hy1, hx1⟩
  · left; exact ⟨hy1, hx1⟩

private theorem typeAConfusable_of_replace_typeAPat {n M j : ℕ}
    (hj : (j + 1) * (2 * M) ≤ n) {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n)
    {a b : Fin (M + 1)} (hab : a ≠ b)
    (hout : ∀ i : Fin n, ¬ (j * (2 * M) ≤ i.1 ∧ i.1 < (j + 1) * (2 * M)) → x i = y i)
    (hbx : blockSlice (2 * M) j hj x = typeAPat M a)
    (hby : blockSlice (2 * M) j hj y = typeAPat M b) :
    ∃ m : ℕ, TypeAConfusable x y m := by
  have aux : ∀ {x' y' : Fin n → ZMod 2} {a' b' : Fin (M + 1)},
      x' ∈ balancedWords n → y' ∈ balancedWords n → a'.1 < b'.1 →
      (∀ i : Fin n, ¬ (j * (2 * M) ≤ i.1 ∧ i.1 < (j + 1) * (2 * M)) → x' i = y' i) →
      blockSlice (2 * M) j hj x' = typeAPat M a' →
      blockSlice (2 * M) j hj y' = typeAPat M b' →
      TypeAConfusable x' y' (b'.1 - a'.1) := by
    intro x' y' a' b' hx' hy' hlt hout' hbx' hby'
    let m := b'.1 - a'.1
    rw [typeAConfusable_iff]
    refine ⟨hx', hy', ?_, by omega, ?_⟩
    · intro hxy
      have hba : a' = b' := typeAPat_injective M (by rw [← hbx', ← hby', hxy])
      exact Nat.ne_of_lt hlt (congr_arg Fin.val hba)
    · have hsx := list_ofFn_eq_of_outside_block hj (x := x') (y := x') (fun _ _ ↦ rfl)
      have hsy := list_ofFn_eq_of_outside_block hj hout'
      rw [hbx', list_ofFn_typeAPat] at hsx
      rw [hby', list_ofFn_typeAPat] at hsy
      have hMa : M - a'.1 = m + (M - b'.1) := by have := b'.2; omega
      have hba : b'.1 = a'.1 + m := by omega
      have halt01 : altList01 b'.1 = altList01 a'.1 ++ altList01 m := by
        rw [hba, altList01_add]
      rw [hMa, altList10_add] at hsx
      rw [halt01] at hsy
      dsimp only [m] at hsx hsy
      refine ⟨(List.ofFn x').take (j * (2 * M)) ++ altList01 a'.1,
        altList10 (M - b'.1) ++ (List.ofFn x').drop ((j + 1) * (2 * M)), Or.inl ⟨?_, ?_⟩⟩
      · simpa [List.append_assoc] using hsx
      · simpa [List.append_assoc] using hsy
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
  · exact ⟨b.1 - a.1, aux hx hy hlt hout hbx hby⟩
  · exact ⟨a.1 - b.1,
      typeAConfusable_symm (aux hy hx hgt (fun i hi ↦ (hout i hi).symm) hby hbx)⟩

/-- Explicit finite upper bound for Proposition (i): for any `M : ℕ` with
block length `B = 2 * M` and `t = n / B`, any balanced code `C ⊆ U_n` avoiding Type-A
confusability satisfies `|C| ≤ n.choose (n / 2) / (M + 1) + (2 ^ B - 1) ^ t * 2 ^ (n - t * B)`. -/
theorem card_le_of_no_typeAConfusable {n M : ℕ}
    {C : Finset (Fin n → ZMod 2)} (hC : C ⊆ balancedWords n)
    (hfree : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∀ m, ¬ TypeAConfusable x y m) :
    C.card ≤ n.choose (n / 2) / (M + 1) +
      (2 ^ (2 * M) - 1) ^ (n / (2 * M)) * 2 ^ (n - (n / (2 * M)) * (2 * M)) := by
  refine card_le_of_blockClique (Nat.div_mul_le_self n (2 * M)) (typeAPat M)
    (typeAPat_injective M) (fun r ↦ by rw [hammingNorm_typeAPat, hammingNorm_typeAPat])
    (fun x y ↦ ∃ m, TypeAConfusable x y m) ?_ hC ?_
  · intro x y j a b hx hy hab hout hbx hby
    exact typeAConfusable_of_replace_typeAPat
      (by nlinarith [j.2, Nat.div_mul_le_self n (2 * M)]) hx hy hab hout hbx hby
  · intro x hx y hy hxy ⟨m, hm⟩
    exact hfree x hx y hy hxy m hm

/-- Proposition (i): any nonempty balanced code of even length `2 * k`
avoiding Type-A confusability has redundancy at least
`1 / 2 * log₂ (2 * k) + log₂ (log₂ (2 * k)) - O(1)`. -/
theorem lowerbound_typeA :
    ∃ C₀ : ℝ, ∀ᶠ k in Filter.atTop, ∀ C : Finset (Fin (2 * k) → ZMod 2),
      C ⊆ balancedWords (2 * k) → C.Nonempty →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∀ m, ¬ TypeAConfusable x y m) →
      (1 / 2 : ℝ) * Real.logb 2 (2 * k : ℝ) + Real.logb 2 (Real.logb 2 (2 * k : ℝ)) - C₀ ≤
        codeRedundancy (2 * k) C := by
  refine ⟨3, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 ^ 25)] with k hk C hC hCne hfree
  set q := Nat.log 2 (2 * k)
  have hq26 : 26 ≤ q := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 26 ≤ 2 * k)
  set M := q / 4
  have hcard := card_le_of_no_typeAConfusable (M := M) hC hfree
  have h2k : (2 * k) / 2 = k := by omega
  rw [h2k] at hcard
  exact redundancy_lower_bound_of_block_est hk (by omega : 1 ≤ 2 * M) (by omega : 2 * M ≤ q / 2 + 1)
    (le_rfl : q / 4 ≤ M) (Nat.div_le_self q 4) hCne hcard

private def typeBPat (K : ℕ) (r : Fin (K + 1)) : Fin (2 * K + 1) → ZMod 2 :=
  fun i ↦ if i.1 = 2 * r.1 then 1 else 0

private theorem list_ofFn_typeBPat (K : ℕ) (r : Fin (K + 1)) :
    List.ofFn (typeBPat K r) =
      List.replicate (2 * r.1) 0 ++ [1] ++ List.replicate (2 * K - 2 * r.1) 0 := by
  refine List.ext_getElem (by simp; have := r.2; omega) fun i hi1 hi2 ↦ ?_
  simp only [List.getElem_ofFn, typeBPat]
  rcases lt_trichotomy i (2 * r.1) with hlt | heq | hgt
  · have hlt' : i < (List.replicate (2 * r.1) (0 : ZMod 2) ++ [1]).length := by simp; omega
    rw [List.getElem_append_left hlt', List.getElem_append_left (by simp [hlt])]
    simp [hlt.ne]
  · subst heq
    have hlt' : 2 * r.1 < (List.replicate (2 * r.1) (0 : ZMod 2) ++ [1]).length := by simp
    have hle : (List.replicate (2 * r.1) (0 : ZMod 2)).length ≤ 2 * r.1 := by simp
    rw [List.getElem_append_left hlt', List.getElem_append_right hle]; simp
  · have hle : (List.replicate (2 * r.1) (0 : ZMod 2) ++ [1]).length ≤ i := by simp; omega
    rw [List.getElem_append_right hle]; simp [hgt.ne']

private theorem hammingNorm_typeBPat (K : ℕ) (r : Fin (K + 1)) :
    hammingNorm (typeBPat K r) = 1 := by
  have hfilt : (Finset.univ.filter fun i : Fin (2 * K + 1) ↦ typeBPat K r i ≠ 0) =
      {⟨2 * r.1, by have := r.2; omega⟩} := by
    ext i
    simp [typeBPat, Fin.ext_iff]
  dsimp [hammingNorm]
  rw [hfilt, Finset.card_singleton]

private theorem typeBPat_injective (K : ℕ) : Function.Injective (typeBPat K) := by
  intro a b hab
  have hval := congr_fun hab ⟨2 * a.1, by have := a.2; omega⟩
  dsimp [typeBPat] at hval
  simp only [↓reduceIte] at hval
  by_cases h : 2 * a.1 = 2 * b.1
  · exact Fin.ext (by omega)
  · simp [h] at hval

private theorem typeBConfusable_symm {n m : ℕ} {x y : Fin n → ZMod 2}
    (h : TypeBConfusable x y m) : TypeBConfusable y x m := by
  rw [typeBConfusable_iff] at h ⊢
  rcases h with ⟨hx, hy, hxy, hm, u, v, hcases⟩
  refine ⟨hy, hx, hxy.symm, hm, u, v, ?_⟩
  rcases hcases with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
  · right; left; exact ⟨hy1, hx1⟩
  · left; exact ⟨hy1, hx1⟩
  · right; right; right; exact ⟨hy1, hx1⟩
  · right; right; left; exact ⟨hy1, hx1⟩

private theorem typeBConfusable_of_replace_typeBPat {n K j : ℕ}
    (hj : (j + 1) * (2 * K + 1) ≤ n) {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n)
    {a b : Fin (K + 1)} (hab : a ≠ b)
    (hout : ∀ i : Fin n, ¬ (j * (2 * K + 1) ≤ i.1 ∧ i.1 < (j + 1) * (2 * K + 1)) → x i = y i)
    (hbx : blockSlice (2 * K + 1) j hj x = typeBPat K a)
    (hby : blockSlice (2 * K + 1) j hj y = typeBPat K b) :
    ∃ m : ℕ, TypeBConfusable x y m := by
  have aux : ∀ {x' y' : Fin n → ZMod 2} {a' b' : Fin (K + 1)},
      x' ∈ balancedWords n → y' ∈ balancedWords n → a'.1 < b'.1 →
      (∀ i : Fin n, ¬ (j * (2 * K + 1) ≤ i.1 ∧ i.1 < (j + 1) * (2 * K + 1)) → x' i = y' i) →
      blockSlice (2 * K + 1) j hj x' = typeBPat K a' →
      blockSlice (2 * K + 1) j hj y' = typeBPat K b' →
      TypeBConfusable x' y' (2 * (b'.1 - a'.1)) := by
    intro x' y' a' b' hx' hy' hlt hout' hbx' hby'
    let m := 2 * (b'.1 - a'.1)
    rw [typeBConfusable_iff]
    refine ⟨hx', hy', ?_, by omega, ?_⟩
    · intro hxy
      have hba : a' = b' := typeBPat_injective K (by rw [← hbx', ← hby', hxy])
      exact Nat.ne_of_lt hlt (congr_arg Fin.val hba)
    · have hsx := list_ofFn_eq_of_outside_block hj (x := x') (y := x') (fun _ _ ↦ rfl)
      have hsy := list_ofFn_eq_of_outside_block hj hout'
      rw [hbx', list_ofFn_typeBPat] at hsx
      rw [hby', list_ofFn_typeBPat] at hsy
      have hKa : 2 * K - 2 * a'.1 = m + (2 * K - 2 * b'.1) := by have := b'.2; omega
      have hba : 2 * b'.1 = 2 * a'.1 + m := by omega
      have hrep1 : List.replicate (2 * K - 2 * a'.1) (0 : ZMod 2) =
          List.replicate m 0 ++ List.replicate (2 * K - 2 * b'.1) 0 := by
        rw [hKa, List.replicate_add]
      have hrep2 : List.replicate (2 * b'.1) (0 : ZMod 2) =
          List.replicate (2 * a'.1) 0 ++ List.replicate m 0 := by
        rw [hba, List.replicate_add]
      rw [hrep1] at hsx
      rw [hrep2] at hsy
      dsimp only [m] at hsx hsy
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hsx hsy
      refine ⟨(List.ofFn x').take (j * (2 * K + 1)) ++ List.replicate (2 * a'.1) 0,
        List.replicate (2 * K - 2 * b'.1) 0 ++ (List.ofFn x').drop ((j + 1) * (2 * K + 1)),
        Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))⟩
      · simp only [List.append_assoc, List.cons_append]
        exact hsx
      · simp only [List.append_assoc, List.cons_append, List.nil_append]
        exact hsy
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
  · exact ⟨2 * (b.1 - a.1), aux hx hy hlt hout hbx hby⟩
  · exact ⟨2 * (a.1 - b.1),
      typeBConfusable_symm (aux hy hx hgt (fun i hi ↦ (hout i hi).symm) hby hbx)⟩

/-- Explicit finite upper bound for Proposition (ii): for any `K : ℕ` with
block length `B = 2 * K + 1` and `t = n / B`, any balanced code `C ⊆ U_n` avoiding Type-B
confusability satisfies `|C| ≤ n.choose (n / 2) / (K + 1) + (2 ^ B - 1) ^ t * 2 ^ (n - t * B)`. -/
theorem card_le_of_no_typeBConfusable {n K : ℕ}
    {C : Finset (Fin n → ZMod 2)} (hC : C ⊆ balancedWords n)
    (hfree : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∀ m, ¬ TypeBConfusable x y m) :
    C.card ≤ n.choose (n / 2) / (K + 1) +
      (2 ^ (2 * K + 1) - 1) ^ (n / (2 * K + 1)) *
        2 ^ (n - (n / (2 * K + 1)) * (2 * K + 1)) := by
  refine card_le_of_blockClique (Nat.div_mul_le_self n (2 * K + 1)) (typeBPat K)
    (typeBPat_injective K) (fun r ↦ by rw [hammingNorm_typeBPat, hammingNorm_typeBPat])
    (fun x y ↦ ∃ m, TypeBConfusable x y m) ?_ hC ?_
  · intro x y j a b hx hy hab hout hbx hby
    exact typeBConfusable_of_replace_typeBPat
      (by nlinarith [j.2, Nat.div_mul_le_self n (2 * K + 1)]) hx hy hab hout hbx hby
  · intro x hx y hy hxy ⟨m, hm⟩
    exact hfree x hx y hy hxy m hm

/-- Proposition (ii): any nonempty balanced code of even length `2 * k`
avoiding Type-B confusability has redundancy at least
`1 / 2 * log₂ (2 * k) + log₂ (log₂ (2 * k)) - O(1)`. -/
theorem lowerbound_typeB :
    ∃ C₀ : ℝ, ∀ᶠ k in Filter.atTop, ∀ C : Finset (Fin (2 * k) → ZMod 2),
      C ⊆ balancedWords (2 * k) → C.Nonempty →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∀ m, ¬ TypeBConfusable x y m) →
      (1 / 2 : ℝ) * Real.logb 2 (2 * k : ℝ) + Real.logb 2 (Real.logb 2 (2 * k : ℝ)) - C₀ ≤
        codeRedundancy (2 * k) C := by
  refine ⟨3, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 ^ 25)] with k hk C hC hCne hfree
  set q := Nat.log 2 (2 * k)
  have hq26 : 26 ≤ q := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 26 ≤ 2 * k)
  set K := q / 4
  have hcard := card_le_of_no_typeBConfusable (K := K) hC hfree
  have h2k : (2 * k) / 2 = k := by omega
  rw [h2k] at hcard
  exact redundancy_lower_bound_of_block_est hk (by omega : 1 ≤ 2 * K + 1)
    (by omega : 2 * K + 1 ≤ q / 2 + 1) (le_rfl : q / 4 ≤ K) (Nat.div_le_self q 4) hCne hcard

/-! ### 4. Proposition `lowerbound` (iii): Type-B confusability with $m = 1$ -/

private theorem hammingNorm_pair_flip {k : ℕ} (x : Fin (2 * k) → ZMod 2) (j : Fin k)
    (hj : x ⟨2 * j.1, by omega⟩ ≠ x ⟨2 * j.1 + 1, by omega⟩) :
    hammingNorm (fun i : Fin (2 * k) ↦
      if i.1 = 2 * j.1 ∨ i.1 = 2 * j.1 + 1 then x i + 1 else x i) = hammingNorm x := by
  classical
  let y : Fin (2 * k) → ZMod 2 := fun i ↦
    if i.1 = 2 * j.1 ∨ i.1 = 2 * j.1 + 1 then x i + 1 else x i
  have hsum : ∀ w : Fin (2 * k) → ZMod 2,
      hammingNorm w = ∑ m : Fin k,
        ((if w ⟨2 * m.1, by omega⟩ ≠ 0 then 1 else 0) +
         (if w ⟨2 * m.1 + 1, by omega⟩ ≠ 0 then 1 else 0)) := fun w ↦ by
    rw [hammingNorm_eq_sum_ite]
    exact sum_fin_two_mul fun i ↦ if w i ≠ 0 then 1 else 0
  rw [hsum y, hsum x]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : m = j
  · subst hm
    have h0 : y ⟨2 * m.1, by omega⟩ = x ⟨2 * m.1, by omega⟩ + 1 := by simp [y]
    have h1 : y ⟨2 * m.1 + 1, by omega⟩ = x ⟨2 * m.1 + 1, by omega⟩ + 1 := by simp [y]
    rw [h0, h1]
    rcases zmod2_eq_zero_or_one (x ⟨2 * m.1, by omega⟩) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (x ⟨2 * m.1 + 1, by omega⟩) with hb | hb <;>
      rw [ha, hb] at hj ⊢ <;> revert hj <;> decide
  · have hne0 : ¬ (2 * m.1 = 2 * j.1 ∨ 2 * m.1 = 2 * j.1 + 1) := by
      have := Fin.val_ne_of_ne hm; omega
    have hne1 : ¬ (2 * m.1 + 1 = 2 * j.1 ∨ 2 * m.1 + 1 = 2 * j.1 + 1) := by
      have := Fin.val_ne_of_ne hm; omega
    have h0 : y ⟨2 * m.1, by omega⟩ = x ⟨2 * m.1, by omega⟩ :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hne0
    have h1 : y ⟨2 * m.1 + 1, by omega⟩ = x ⟨2 * m.1 + 1, by omega⟩ :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hne1
    rw [h0, h1]

private theorem typeAConfusable_pair_flip {k : ℕ} {x : Fin (2 * k) → ZMod 2}
    (hx : x ∈ balancedWords (2 * k)) (j : Fin k)
    (hj : x ⟨2 * j.1, by omega⟩ ≠ x ⟨2 * j.1 + 1, by omega⟩) :
    TypeAConfusable x (fun i : Fin (2 * k) ↦
      if i.1 = 2 * j.1 ∨ i.1 = 2 * j.1 + 1 then x i + 1 else x i) 1 := by
  let y : Fin (2 * k) → ZMod 2 := fun i ↦
    if i.1 = 2 * j.1 ∨ i.1 = 2 * j.1 + 1 then x i + 1 else x i
  rw [typeAConfusable_iff]
  refine ⟨hx, ?_, ?_, le_rfl, (List.ofFn x).take (2 * j.1), (List.ofFn x).drop (2 * j.1 + 2), ?_⟩
  · rw [mem_balancedWords, hammingNorm_pair_flip x j hj]; exact mem_balancedWords.mp hx
  · intro hxy
    have h0 := congr_fun hxy ⟨2 * j.1, by omega⟩
    dsimp [y] at h0; simp only [true_or, ↓reduceIte] at h0
    rcases zmod2_eq_zero_or_one (x ⟨2 * j.1, by omega⟩) with h | h <;> rw [h] at h0 <;>
      revert h0 <;> decide
  · have htake : (List.ofFn y).take (2 * j.1) = (List.ofFn x).take (2 * j.1) :=
      list_ofFn_take_eq fun i hi ↦ by
        dsimp [y]; exact ite_eq_right_iff.mpr fun h ↦ by omega
    have hdrop : (List.ofFn y).drop (2 * j.1 + 2) = (List.ofFn x).drop (2 * j.1 + 2) :=
      list_ofFn_drop_eq fun i hi ↦ by
        dsimp [y]; exact ite_eq_right_iff.mpr fun h ↦ by omega
    have hsplit : ∀ w : Fin (2 * k) → ZMod 2,
        List.ofFn w = (List.ofFn w).take (2 * j.1) ++
          [w ⟨2 * j.1, by omega⟩, w ⟨2 * j.1 + 1, by omega⟩] ++
          (List.ofFn w).drop (2 * j.1 + 2) := by
      intro w
      have h1 := List.take_append_drop (2 * j.1) (List.ofFn w)
      have h2 := List.take_append_drop 2 ((List.ofFn w).drop (2 * j.1))
      rw [List.drop_drop] at h2
      have hmid : ((List.ofFn w).drop (2 * j.1)).take 2 =
          [w ⟨2 * j.1, by omega⟩, w ⟨2 * j.1 + 1, by omega⟩] := by
        refine List.ext_getElem (by simp; omega) fun r hr1 hr2 ↦ ?_
        rcases r with _ | _ | r <;> simp at hr1 ⊢
      rw [hmid] at h2; rw [← h2, ← List.append_assoc] at h1; exact h1.symm
    have hy0 : y ⟨2 * j.1, by omega⟩ = x ⟨2 * j.1, by omega⟩ + 1 := by simp [y]
    have hy1 : y ⟨2 * j.1 + 1, by omega⟩ = x ⟨2 * j.1 + 1, by omega⟩ + 1 := by simp [y]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod2_eq_zero_or_one (x ⟨2 * j.1, by omega⟩) with hx0 | hx0 <;>
      rcases zmod2_eq_zero_or_one (x ⟨2 * j.1 + 1, by omega⟩) with hx1 | hx1
    · exact absurd (hx0.trans hx1.symm) hj
    · right
      refine ⟨?_, ?_⟩
      · conv_lhs => rw [hsplit x, hx0, hx1]
        simp [altList01_succ, altList01_zero]
      · conv_lhs => rw [hsplit y, htake, hdrop, hy0, hy1, hx0, hx1]
        simp [h11, altList10_succ, altList10_zero]
    · left
      refine ⟨?_, ?_⟩
      · conv_lhs => rw [hsplit x, hx0, hx1]
        simp [altList10_succ, altList10_zero]
      · conv_lhs => rw [hsplit y, htake, hdrop, hy0, hy1, hx0, hx1]
        simp [h11, altList01_succ, altList01_zero]
    · exact absurd (hx0.trans hx1.symm) hj

/-- Explicit finite upper bound for Proposition (iii): any balanced code of
even length `n` avoiding Type-A confusability with `m = 1` (Type-B confusability with `m = 1`)
has cardinality at most `n.choose (n / 2) / 2 + (n / 2).choose (n / 4)`. -/
theorem card_le_of_no_typeAConfusable_one {n : ℕ} (hn : Even n)
    {C : Finset (Fin n → ZMod 2)} (hC : C ⊆ balancedWords n)
    (hfree : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ TypeAConfusable x y 1) :
    C.card ≤ n.choose (n / 2) / 2 + (n / 2).choose (n / 4) := by
  rcases hn with ⟨k, hk⟩
  have hlen : n = 2 * k := by omega
  subst hlen
  have h2k : (2 * k) / 2 = k := by omega
  have h4k : (2 * k) / 4 = k / 2 := by omega
  rw [h2k, h4k]
  classical
  let isAlt : (Fin (2 * k) → ZMod 2) → Prop :=
    fun x ↦ ∃ j : Fin k, x ⟨2 * j.1, by omega⟩ ≠ x ⟨2 * j.1 + 1, by omega⟩
  let C_alt := C.filter isAlt
  let C_const := C.filter fun x ↦ ¬ isAlt x
  rw [(Finset.card_filter_add_card_filter_not isAlt).symm]
  refine Nat.add_le_add ?_ ?_
  · let altSet : (Fin (2 * k) → ZMod 2) → Finset (Fin k) := fun x ↦
      Finset.univ.filter fun j : Fin k ↦ x ⟨2 * j.1, by omega⟩ ≠ x ⟨2 * j.1 + 1, by omega⟩
    let flipAt : (Fin (2 * k) → ZMod 2) → Fin k → (Fin (2 * k) → ZMod 2) := fun x j i ↦
      if i.1 = 2 * j.1 ∨ i.1 = 2 * j.1 + 1 then x i + 1 else x i
    let flipFirst : (Fin (2 * k) → ZMod 2) → (Fin (2 * k) → ZMod 2) := fun x ↦
      if hx : (altSet x).Nonempty then flipAt x ((altSet x).min' hx) else x
    have haltEq : ∀ x, altSet (flipFirst x) = altSet x := by
      intro x; dsimp [flipFirst]
      split_ifs with hx
      · ext j; simp only [altSet, Finset.mem_filter, Finset.mem_univ, true_and]
        set j₀ := (altSet x).min' hx
        by_cases hj : j = j₀
        · subst hj
          simp only [flipAt, true_or, or_true, ↓reduceIte, ne_eq]
          rcases zmod2_eq_zero_or_one (x ⟨2 * j₀.1, by omega⟩) with h0 | h0 <;>
            rcases zmod2_eq_zero_or_one (x ⟨2 * j₀.1 + 1, by omega⟩) with h1 | h1 <;>
            rw [h0, h1] <;> decide
        · have hne0 : ¬ (2 * j.1 = 2 * j₀.1 ∨ 2 * j.1 = 2 * j₀.1 + 1) := by
            have := Fin.val_ne_of_ne hj; omega
          have hne1 : ¬ (2 * j.1 + 1 = 2 * j₀.1 ∨ 2 * j.1 + 1 = 2 * j₀.1 + 1) := by
            have := Fin.val_ne_of_ne hj; omega
          dsimp [flipAt]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne1)]
      · rfl
    have hinv : ∀ x, flipFirst (flipFirst x) = x := by
      intro x
      by_cases hx : (altSet x).Nonempty
      · have hx' : (altSet (flipFirst x)).Nonempty := by rwa [haltEq]
        have hmin : (altSet (flipFirst x)).min' hx' = (altSet x).min' hx := by
          congr 1; exact haltEq x
        have hfx : flipFirst x = flipAt x ((altSet x).min' hx) := dite_eq_left hx
        have hffx : flipFirst (flipFirst x) =
            flipAt (flipFirst x) ((altSet (flipFirst x)).min' hx') := dite_eq_left hx'
        ext i; rw [hffx, hmin, hfx]; dsimp [flipAt]
        split_ifs with hi
        · rcases zmod2_eq_zero_or_one (x i) with h | h <;> rw [h] <;> decide
        · rfl
      · have hx' : ¬ (altSet (flipFirst x)).Nonempty := by rwa [haltEq]
        rw [show flipFirst x = x from dite_eq_right hx]
        exact dite_eq_right hx
    have hflip_spec : ∀ x ∈ C_alt, ∃ j₀ : Fin k,
        x ⟨2 * j₀.1, by omega⟩ ≠ x ⟨2 * j₀.1 + 1, by omega⟩ ∧ flipFirst x = flipAt x j₀ := by
      intro x hxAlt
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hxAlt).2
      have hxne : (altSet x).Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      exact ⟨(altSet x).min' hxne,
        (Finset.mem_filter.mp ((altSet x).min'_mem hxne)).2, dite_eq_left hxne⟩
    have hinj : Set.InjOn flipFirst ↑C_alt := fun x _ y _ hxy ↦ by
      rw [← hinv x, ← hinv y, hxy]
    have hdisj : Disjoint C_alt (C_alt.image flipFirst) := by
      rw [Finset.disjoint_left]
      intro y hyC hyImg
      rcases Finset.mem_image.mp hyImg with ⟨x, hxAlt, rfl⟩
      have hxC : x ∈ C := (Finset.mem_filter.mp hxAlt).1
      have hyC' : flipFirst x ∈ C := (Finset.mem_filter.mp hyC).1
      rcases hflip_spec x hxAlt with ⟨j₀, hj₀, heq⟩
      have hconf : TypeAConfusable x (flipFirst x) 1 := by
        rw [heq]; exact typeAConfusable_pair_flip (hC hxC) j₀ hj₀
      have hne : x ≠ flipFirst x := fun hxy ↦ by
        have h0 := congr_fun hxy ⟨2 * j₀.1, by omega⟩
        rw [heq] at h0; dsimp [flipAt] at h0; simp only [true_or, ↓reduceIte] at h0
        rcases zmod2_eq_zero_or_one (x ⟨2 * j₀.1, by omega⟩) with h | h <;> rw [h] at h0 <;>
          revert h0 <;> decide
      exact hfree x hxC (flipFirst x) hyC' hne hconf
    have hunion : C_alt ∪ C_alt.image flipFirst ⊆ balancedWords (2 * k) := by
      intro y hy
      rcases Finset.mem_union.mp hy with hyC | hyImg
      · exact hC (Finset.mem_filter.mp hyC).1
      · rcases Finset.mem_image.mp hyImg with ⟨x, hxAlt, rfl⟩
        rcases hflip_spec x hxAlt with ⟨j₀, hj₀, heq⟩
        rw [mem_balancedWords, heq, hammingNorm_pair_flip x j₀ hj₀]
        exact mem_balancedWords.mp (hC (Finset.mem_filter.mp hxAlt).1)
    have h2le : 2 * C_alt.card ≤ (2 * k).choose k := by
      have hcard := Finset.card_le_card hunion
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj,
          card_balancedWords, h2k] at hcard
      omega
    dsimp only [C_alt] at h2le
    omega
  · let half : (Fin (2 * k) → ZMod 2) → (Fin k → ZMod 2) := fun x j ↦ x ⟨2 * j.1, by omega⟩
    have hinj : Set.InjOn half ↑C_const := by
      intro x hx y hy hxy
      have hx' : ∀ j : Fin k, x ⟨2 * j.1, by omega⟩ = x ⟨2 * j.1 + 1, by omega⟩ := by
        simpa [C_const, isAlt] using (Finset.mem_filter.mp hx).2
      have hy' : ∀ j : Fin k, y ⟨2 * j.1, by omega⟩ = y ⟨2 * j.1 + 1, by omega⟩ := by
        simpa [C_const, isAlt] using (Finset.mem_filter.mp hy).2
      ext i
      let j : Fin k := ⟨i.1 / 2, by omega⟩
      by_cases he : i.1 % 2 = 0
      · have hi : (⟨2 * j.1, by omega⟩ : Fin (2 * k)) = i := by ext; dsimp [j]; omega
        rw [← hi]; exact congr_fun hxy j
      · have hi : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * k)) = i := by ext; dsimp [j]; omega
        rw [← hi, ← hx' j, ← hy' j]; exact congr_fun hxy j
    have himg : C_const.image half ⊆ balancedWords k := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      have hxBal : hammingNorm x = k := by
        simpa using mem_balancedWords.mp (hC (Finset.mem_filter.mp hx).1)
      have hx' : ∀ j : Fin k, x ⟨2 * j.1, by omega⟩ = x ⟨2 * j.1 + 1, by omega⟩ := by
        simpa [C_const, isAlt] using (Finset.mem_filter.mp hx).2
      rw [mem_balancedWords]
      have hdouble : hammingNorm x = 2 * hammingNorm (half x) := by
        rw [hammingNorm_eq_sum_ite x, hammingNorm_eq_sum_ite (half x),
            sum_fin_two_mul fun i ↦ if x i ≠ 0 then 1 else 0]
        conv_rhs => rw [two_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hxm := hx' m
        simp only [half, hxm]
      omega
    rw [← Finset.card_image_of_injOn hinj]
    calc (C_const.image half).card ≤ (balancedWords k).card := Finset.card_le_card himg
      _ = k.choose (k / 2) := card_balancedWords k

/-- Proposition (iii): any balanced code of even length `2 * k` avoiding
Type-B confusability with `m = 1` (Type-A confusability with `m = 1`) has redundancy at least
`balancedSpaceRedundancy (2 * k) + 1 - ε` for all sufficiently large `k`. -/
theorem lowerbound_typeB_one :
    ∀ ε > 0, ∀ᶠ k in Filter.atTop, ∀ C : Finset (Fin (2 * k) → ZMod 2),
      C ⊆ balancedWords (2 * k) → C.Nonempty →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ TypeAConfusable x y 1) →
      balancedSpaceRedundancy (2 * k) + 1 - ε ≤ codeRedundancy (2 * k) C := by
  intro ε hε
  have h2eps : (1 : ℝ) < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have htend : Filter.Tendsto (fun k : ℕ ↦ ((2 * k + 1 : ℝ) / (2 : ℝ) ^ k)) Filter.atTop
      (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) / (2 : ℝ) ^ k)) Filter.atTop (nhds 0) := by
      simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
    have h2 : Filter.Tendsto (fun k : ℕ ↦ ((1 : ℝ) / (2 : ℝ) ^ k)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    simpa [add_div, mul_div_assoc] using (h1.const_mul 2).add h2
  filter_upwards [Filter.eventually_ge_atTop 1,
    htend.eventually (Metric.ball_mem_nhds 0 (by linarith : (0 : ℝ) < ((2 : ℝ) ^ ε - 1) / 2))]
    with k hk hsmall C hC hCne hfree
  have hcardNat := card_le_of_no_typeAConfusable_one (even_two_mul k) hC hfree
  have h2k : (2 * k) / 2 = k := by omega
  have h4k_div : (2 * k) / 4 = k / 2 := by omega
  rw [h2k, h4k_div] at hcardNat
  have h4k : (4 : ℝ) ^ k ≤ (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
    have := Nat.four_pow_le_two_mul_add_one_mul_centralBinom k
    rw [Nat.centralBinom_eq_two_mul_choose] at this
    exact_mod_cast this
  have h2k_bound : (2 : ℝ) ^ k ≤ ((2 * k).choose k : ℝ) * ((2 * (k : ℝ) + 1) / (2 : ℝ) ^ k) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hpos]
    have h4 : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (4 : ℝ) ^ k := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    nlinarith
  have hsmall' : (2 * (k : ℝ) + 1) / (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ ε - 1) / 2 := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hsmall
    exact le_of_lt hsmall
  have hcardR : (C.card : ℝ) ≤ ((2 * k).choose k : ℝ) * ((2 : ℝ) ^ ε / 2) := by
    have h1 : (C.card : ℝ) ≤ ((2 * k).choose k : ℝ) / 2 + (2 : ℝ) ^ k := by
      have hle : C.card ≤ (2 * k).choose k / 2 + 2 ^ k :=
        le_trans hcardNat (Nat.add_le_add_left (Nat.choose_le_two_pow k (k / 2)) _)
      have hdiv : (((2 * k).choose k / 2 : ℕ) : ℝ) ≤ ((2 * k).choose k : ℝ) / 2 := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self ((2 * k).choose k) 2
      have hcast : (C.card : ℝ) ≤ (((2 * k).choose k / 2 : ℕ) : ℝ) + (2 : ℝ) ^ k := by
        exact_mod_cast hle
      linarith
    have hcb_nonneg : (0 : ℝ) ≤ ((2 * k).choose k : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hCpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hCne.card_pos
  have hcb_pos : (0 : ℝ) < ((2 * k).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hlog := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hCpos (by positivity)).mpr hcardR
  rw [Real.logb_mul hcb_pos.ne' (by positivity), Real.logb_div (by positivity) (by norm_num),
      Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1),
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog
  rw [balancedSpaceRedundancy_def, codeRedundancy_def, h2k]
  linarith

/-- Counterexample to Proposition (iii) (`main.tex:360`) if read literally
with `TypeBConfusable x y 1` under Definition  ($m \ge 2$): no pair of words
is Type-B-confusable with $m = 1$, so the full balanced space $U_{2k}$ trivially satisfies the
hypothesis while having redundancy $\Delta < \Delta + 1 - 1 / 2$. -/
theorem lowerbound_typeB_one_literal_false (k : ℕ) :
    (∀ x y : Fin (2 * k) → ZMod 2, ¬ TypeBConfusable x y 1) ∧
      balancedWords (2 * k) ⊆ balancedWords (2 * k) ∧
      (balancedWords (2 * k)).Nonempty ∧
      codeRedundancy (2 * k) (balancedWords (2 * k)) = balancedSpaceRedundancy (2 * k) ∧
      balancedSpaceRedundancy (2 * k) < balancedSpaceRedundancy (2 * k) + 1 - 1 / 2 := by
  refine ⟨fun x y h ↦ ?_, Subset.rfl, balancedWords_nonempty (2 * k), ?_, by linarith⟩
  · have hm := (typeBConfusable_iff x y 1).mp h
    omega
  · rw [codeRedundancy_def, balancedSpaceRedundancy_def, card_balancedWords]

end Papers.arxiv_2207_00832

