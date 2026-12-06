module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Thomas Karam,
   "Equidistribution of high-rank polynomials with variables restricted to subsets of
   $\mathbb{F}_p$", arXiv:2209.04932, https://arxiv.org/abs/2209.04932. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.AnalyticPartitionRank
public import PaperLib.Combinatorics.Additive.HighRankSubtensors
public import PaperLib.Combinatorics.Additive.TensorAnalyticRank
public import PaperLib.Combinatorics.Additive.TensorPartitionRank
public import Papers.arxiv_2209_04932.LinearBilinear

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity

/-!
# Surjectivity of Multilinear Forms with High Tensor Rank

Formalization of Section 6 ("Surjectivity of multilinear forms on subsets of finite prime fields")
of Gowers and Karam, *Equidistribution of high-rank polynomials with variables restricted to subsets
of $\mathbb{F}_p$* (`arXiv:2209.04932`), proving surjectivity on product sets
$S_1^{X_1} \times \dots \times S_d^{X_d}$ with $|S_i| \ge 2$ whenever the tensor rank exceeds
`surjectivityRankThreshold p d`, under standard Lean axioms together with the Janzer–Milićević and
Karam (2026) published `TensorRank` pillars.

## Main declarations

- `exists_sum_fin_mem_eq`, `exists_sum_fin_mem_one_and_zero`
- `surjectivity_two_of_two`, `norm_biasMultilinearSet_two_lt`,
  `surjectivity_of_biasMultilinearSet_lt`, `surjectivity_two_of_three_le`
- `surjectivityRankThreshold`, `surjectivityRankThreshold_def`,
  `surjectivityRankThreshold_zero`, `surjectivityRankThreshold_one`,
  `surjectivityRankThreshold_two`, `surjectivityRankThreshold_add_three`,
  `one_le_surjectivityRankThreshold`
- `tensorRank_le_of_slice_partitionRank`, `surjectivity_of_tensorRank_ge`

## Source correspondence

Source file: `main.tex` (`arXiv:2209.04932`, Section 6,
lines 934–978):
- Proposition `\label{Equivalence of tensor and partition rank}` (line 944):
  `tensorRank_le_of_slice_partitionRank`.
- Equation for $\Theta(p, d)$ (line 946): `surjectivityRankThreshold`.
- Proposition `\label{Surjectivity of a multilinear form with high tensor rank}` (line 949):
  `surjectivity_of_tensorRank_ge` (with $d = 2$ base cases `surjectivity_two_of_two` and
  `surjectivity_two_of_three_le`, and $p$-term sum generation `exists_sum_fin_mem_eq`,
  `exists_sum_fin_mem_one_and_zero`).

## Formalization notes

In `main.tex` line 944, Proposition `\label{Equivalence of tensor and partition rank}` writes
"order $(d - |I|)$ partition rank at most $l$" for the order-$|I|$ slice $T_y$; this is a minor
typographical slip for "order $|I|$ partition rank at most $l$" (since $2 \le |I| \le d - 1$,
whereas $d - |I| = 1$ when $|I| = d - 1$).
-/

public section

namespace Papers.arxiv_2209_04932

open scoped BigOperators

/-! ### Two-element sum generation in $\mathbb{Z}/p\mathbb{Z}$ -/

section SumGeneration

/-- For any prime `p` and subset `S : Finset (ZMod p)` of size at least `2`, every element
`u : ZMod p` is a sum of `p` elements of `S`. -/
theorem exists_sum_fin_mem_eq {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : 2 ≤ S.card) (u : ZMod p) :
    ∃ f : Fin p → ZMod p, (∀ i : Fin p, f i ∈ S) ∧ ∑ i : Fin p, f i = u := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  let k : ℕ := (u * (b - a)⁻¹).val
  have hk_lt : k < p := ZMod.val_lt _
  let f : Fin p → ZMod p := fun i ↦ if i.1 < k then b else a
  refine ⟨f, fun i ↦ ?_, ?_⟩
  · dsimp only [f]; split_ifs <;> assumption
  · let e : Fin (k + (p - k)) ≃ Fin p := finCongr (Nat.add_sub_of_le hk_lt.le)
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    have hsum1 : ∑ i : Fin k, f (e (Fin.castAdd (p - k) i)) = (k : ZMod p) * b := by
      have hconst : ∀ i : Fin k, f (e (Fin.castAdd (p - k) i)) = b := fun i ↦ by
        simp [f, e, i.isLt]
      simp [Finset.sum_congr rfl fun i _ ↦ hconst i, nsmul_eq_mul]
    have hsum2 : ∑ i : Fin (p - k), f (e (Fin.natAdd k i)) = ((p - k : ℕ) : ZMod p) * a := by
      have hconst : ∀ i : Fin (p - k), f (e (Fin.natAdd k i)) = a := fun i ↦ by
        simp [f, e, show ¬ (k + i.1 < k) by omega]
      simp [Finset.sum_congr rfl fun i _ ↦ hconst i, nsmul_eq_mul]
    rw [hsum1, hsum2, Nat.cast_sub hk_lt.le, ZMod.natCast_self, zero_sub, neg_mul,
      ← sub_eq_add_neg, ← mul_sub,
      show (k : ZMod p) = u * (b - a)⁻¹ from ZMod.natCast_zmod_val _]
    rw [mul_assoc, inv_mul_cancel₀ hba, mul_one]

/-- If `S : Finset (ZMod p)` has size at least `2`, there exist `b, c : Fin p → ZMod p` valued in
`S` with `∑ i, b i = 1` and `∑ i, c i = 0`. -/
theorem exists_sum_fin_mem_one_and_zero {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : 2 ≤ S.card) :
    ∃ b c : Fin p → ZMod p,
      (∀ i : Fin p, b i ∈ S) ∧ (∀ i : Fin p, c i ∈ S) ∧
        (∑ i : Fin p, b i = 1) ∧ (∑ i : Fin p, c i = 0) := by
  obtain ⟨b, hb, hb1⟩ := exists_sum_fin_mem_eq hS 1
  obtain ⟨c, hc, hc0⟩ := exists_sum_fin_mem_eq hS 0
  exact ⟨b, c, hb, hc, hb1, hc0⟩

end SumGeneration

/-! ### Order-2 surjectivity base cases ($p = 2$ and $p \ge 3$) -/

section BaseCaseTwo

private lemma pmfUniformFinset_toReal_le_one_sub_inv {p : ℕ} (hp : 3 ≤ p)
    {S : Finset (ZMod p)} (hS : 2 ≤ S.card) (x : ZMod p) :
    (pmfUniformFinset S (Finset.card_pos.mp (by omega)) x).toReal ≤ 1 - (p : ℝ)⁻¹ := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hpinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  by_cases hx : x ∈ S
  · rw [pmfUniformFinset_toReal_of_mem hSne hx]
    have hSc : (2 : ℝ) ≤ S.card := by exact_mod_cast hS
    have hSinv : ((S.card : ℝ)⁻¹) ≤ 1 / 2 := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  · rw [pmfUniformFinset_toReal_of_notMem hSne hx]
    linarith

/-- Order-$2$ surjectivity over $\mathbb{Z}/2\mathbb{Z}$: if `|S i| ≥ 2` for each `i : Fin 2` and
`1 ≤ TensorRank.tensorRank T`, then `TensorRank.toMultilinearMap T` is surjective on
`S 0` and `S 1`. -/
theorem surjectivity_two_of_two {X : Fin 2 → Type*} [∀ i, Fintype (X i)]
    (T : (∀ i : Fin 2, X i) → ZMod 2) (hT : 1 ≤ TensorRank.tensorRank T)
    (S : Fin 2 → Finset (ZMod 2)) (hS : ∀ i : Fin 2, 2 ≤ (S i).card) (y : ZMod 2) :
    ∃ x : ∀ i : Fin 2, X i → ZMod 2,
      (∀ i a, x i a ∈ S i) ∧ TensorRank.toMultilinearMap T x = y := by
  classical
  have huniv : ∀ i : Fin 2, S i = Finset.univ := fun i ↦
    Finset.eq_univ_of_card (S i) (le_antisymm (Finset.card_le_univ _)
      (by simpa [ZMod.card] using hS i))
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) y with rfl | rfl
  · refine ⟨fun _ _ ↦ 0, fun i _ ↦ by simp [huniv i], ?_⟩
    exact (TensorRank.toMultilinearMap T).map_coord_zero (0 : Fin 2) rfl
  · have hTne : T ≠ 0 := fun h0 ↦ by
      rw [h0, TensorRank.tensorRank_zero] at hT
      omega
    obtain ⟨idx, hidx⟩ := Function.ne_iff.mp hTne
    have hidx1 : T idx = 1 :=
      ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (T idx)).resolve_left hidx
    refine ⟨fun i ↦ Pi.single (idx i) 1, fun i _ ↦ by simp [huniv i], ?_⟩
    rw [← TensorRank.ofMultilinearMap_apply, TensorRank.ofMultilinearMap_toMultilinearMap, hidx1]

/-- For prime `p ≥ 3`, subsets `S : Fin 2 → Finset (ZMod p)` with `2 ≤ (S i).card`, and a bilinear
tensor `T` with `bilinRankBound p p⁻¹ p⁻¹ (2p)⁻¹ < tensorRank T`, every nontrivial bias
`‖biasMultilinearSet t S (toMultilinearMap T)‖` is strictly less than `(2 * p)⁻¹`. -/
theorem norm_biasMultilinearSet_two_lt {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {X : Fin 2 → Type*} [∀ i, Fintype (X i)] (T : (∀ i : Fin 2, X i) → ZMod p)
    (hT : bilinRankBound p (p : ℝ)⁻¹ (p : ℝ)⁻¹ ((2 * (p : ℝ))⁻¹) <
      (TensorRank.tensorRank T : ℝ))
    (S : Fin 2 → Finset (ZMod p)) (hS : ∀ i : Fin 2, 2 ≤ (S i).card)
    {t : ZMod p} (ht : t ≠ 0) :
    ‖biasMultilinearSet t S (TensorRank.toMultilinearMap T)‖ < (2 * (p : ℝ))⁻¹ := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by positivity
  have hc_pos : 0 < (p : ℝ)⁻¹ := inv_pos.mpr hp_pos
  have hc_half : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hp_pos (by norm_num)]
    linarith
  have hε_pos : 0 < (2 * (p : ℝ))⁻¹ := by positivity
  have hSne : ∀ i : Fin 2, (S i).Nonempty := fun i ↦
    Finset.card_pos.mp (by have := hS i; omega)
  let D : Fin 2 → PMF (ZMod p) := fun i ↦ pmfUniformFinset (S i) (hSne i)
  have hD₀ : ∀ x : ZMod p, (D 0 x).toReal ≤ 1 - (p : ℝ)⁻¹ :=
    pmfUniformFinset_toReal_le_one_sub_inv hp (hS 0)
  have hD₁ : ∀ x : ZMod p, (D 1 x).toReal ≤ 1 - (p : ℝ)⁻¹ :=
    pmfUniformFinset_toReal_le_one_sub_inv hp (hS 1)
  by_contra hge
  push Not at hge
  rw [biasMultilinearSet_eq_biasMultilinearPMF_uniform t hSne] at hge
  have hle := multilinearRankTwo_le_of_bias_ge hp hc_pos hc_half hc_pos hc_half D hD₀ hD₁
    hε_pos (TensorRank.toMultilinearMap T) ht hge
  rw [TensorRank.ofMultilinearMap_toMultilinearMap, TensorRank.partitionRank_two_eq_tensorRank]
    at hle
  linarith

/-- Fourier indicator-average surjectivity criterion: if `S i` is nonempty for all `i` and
`‖biasMultilinearSet t S m‖ < (2 * p)⁻¹` for all `t ≠ 0`, then `m` attains every `y : ZMod p` on
inputs valued in `S`. -/
theorem surjectivity_of_biasMultilinearSet_lt {p d : ℕ} [Fact p.Prime] {X : Fin d → Type*}
    [∀ i, Fintype (X i)] (S : Fin d → Finset (ZMod p)) (hS : ∀ i : Fin d, (S i).Nonempty)
    (m : MultilinearMap (RingHom.id (ZMod p)) (fun i ↦ X i → ZMod p) (ZMod p))
    (hbias : ∀ t : ZMod p, t ≠ 0 → ‖biasMultilinearSet t S m‖ < (2 * (p : ℝ))⁻¹)
    (y : ZMod p) :
    ∃ x : ∀ i : Fin d, X i → ZMod p, (∀ i a, x i a ∈ S i) ∧ m x = y := by
  classical
  let Ω : Finset (∀ i : Fin d, X i → ZMod p) :=
    Fintype.piFinset (fun i : Fin d ↦ Fintype.piFinset (fun _ : X i ↦ S i))
  have hcardΩ : Ω.card = ∏ i : Fin d, (S i).card ^ Fintype.card (X i) := by
    rw [Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]
  have hcardΩ_pos : 0 < Ω.card := by
    rw [hcardΩ]
    exact Finset.prod_pos fun i _ ↦ pow_pos (Finset.card_pos.mpr (hS i)) _
  have hcardΩ_ne : (Ω.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcardΩ_pos.ne'
  have hbias0 : biasMultilinearSet (0 : ZMod p) S m = 1 := by
    rw [biasMultilinearSet_def]
    have hnorm : (∏ i : Fin d, ((S i).card : ℂ) ^ Fintype.card (X i)) = (Ω.card : ℂ) := by
      rw [hcardΩ]; push_cast; rfl
    rw [hnorm]
    simp only [charOf_zero_left, one_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hcardΩ_ne
  by_contra hnone
  push Not at hnone
  have hind : ∀ x ∈ Ω, (∑ t : ZMod p, charOf p t (m x - y)) = 0 := fun x hx ↦ by
    have hxS : ∀ i a, x i a ∈ S i := by
      simpa [Ω, Fintype.mem_piFinset] using hx
    have hne : m x - y ≠ 0 := sub_ne_zero.mpr (hnone x hxS)
    have hcomm :
        (∑ t : ZMod p, charOf p t (m x - y)) = ∑ t : ZMod p, charOf p (m x - y) t :=
      Finset.sum_congr rfl fun t _ ↦ by simp [charOf_apply, mul_comm]
    rw [hcomm, sum_charOf_eq_ite, ite_eq_right hne]
  have hsum0 : (∑ x ∈ Ω, ∑ t : ZMod p, charOf p t (m x - y)) = 0 :=
    Finset.sum_eq_zero hind
  have hswap : (∑ x ∈ Ω, ∑ t : ZMod p, charOf p t (m x - y)) =
      (Ω.card : ℂ) * ∑ t : ZMod p, charOf p t (-y) * biasMultilinearSet t S m := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [biasMultilinearSet_def]
    have hnorm : (∏ i : Fin d, ((S i).card : ℂ) ^ Fintype.card (X i)) = (Ω.card : ℂ) := by
      rw [hcardΩ]; push_cast; rfl
    rw [hnorm, ← mul_assoc, mul_comm (Ω.card : ℂ) (charOf p t (-y)), mul_assoc,
      ← mul_assoc (Ω.card : ℂ), mul_inv_cancel₀ hcardΩ_ne, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, mul_comm]
  rw [hswap] at hsum0
  have hsum_bias0 : (∑ t : ZMod p, charOf p t (-y) * biasMultilinearSet t S m) = 0 :=
    (mul_eq_zero.mp hsum0).resolve_left hcardΩ_ne
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)),
    charOf_zero_left, one_apply, hbias0, one_mul] at hsum_bias0
  have htail : ∑ t ∈ Finset.univ.erase (0 : ZMod p),
      charOf p t (-y) * biasMultilinearSet t S m = -1 :=
    eq_neg_of_add_eq_zero_right hsum_bias0
  have hnorm_tail :
      ‖∑ t ∈ Finset.univ.erase (0 : ZMod p),
          charOf p t (-y) * biasMultilinearSet t S m‖ = 1 := by
    rw [htail, norm_neg, norm_one]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hle :
      ‖∑ t ∈ Finset.univ.erase (0 : ZMod p),
          charOf p t (-y) * biasMultilinearSet t S m‖ ≤ 1 / 2 := by
    calc
      ‖∑ t ∈ Finset.univ.erase (0 : ZMod p),
          charOf p t (-y) * biasMultilinearSet t S m‖
        ≤ ∑ t ∈ Finset.univ.erase (0 : ZMod p),
            ‖charOf p t (-y) * biasMultilinearSet t S m‖ := norm_sum_le _ _
      _ = ∑ t ∈ Finset.univ.erase (0 : ZMod p), ‖biasMultilinearSet t S m‖ := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [norm_mul, norm_charOf, one_mul]
      _ ≤ ∑ _ ∈ Finset.univ.erase (0 : ZMod p), (2 * (p : ℝ))⁻¹ :=
          Finset.sum_le_sum fun t ht ↦ (hbias t (Finset.ne_of_mem_erase ht)).le
      _ = ((p - 1 : ℕ) : ℝ) * (2 * (p : ℝ))⁻¹ := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)),
            Finset.card_univ, ZMod.card, nsmul_eq_mul]
      _ ≤ (p : ℝ) * (2 * (p : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le p 1)) (by positivity)
      _ = 1 / 2 := by field_simp [hp_pos.ne']
  linarith

/-- Order-$2$ surjectivity for primes `p ≥ 3`: if `bilinRankBound p p⁻¹ p⁻¹ (2p)⁻¹ < tensorRank T`
and `2 ≤ (S i).card`, then `TensorRank.toMultilinearMap T` is surjective on `S 0` and `S 1`. -/
theorem surjectivity_two_of_three_le {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {X : Fin 2 → Type*} [∀ i, Fintype (X i)] (T : (∀ i : Fin 2, X i) → ZMod p)
    (hT : bilinRankBound p (p : ℝ)⁻¹ (p : ℝ)⁻¹ ((2 * (p : ℝ))⁻¹) <
      (TensorRank.tensorRank T : ℝ))
    (S : Fin 2 → Finset (ZMod p)) (hS : ∀ i : Fin 2, 2 ≤ (S i).card) (y : ZMod p) :
    ∃ x : ∀ i : Fin 2, X i → ZMod p,
      (∀ i a, x i a ∈ S i) ∧ TensorRank.toMultilinearMap T x = y :=
  surjectivity_of_biasMultilinearSet_lt S
    (fun i ↦ Finset.card_pos.mp (by have := hS i; omega))
    (TensorRank.toMultilinearMap T)
    (fun _ ht ↦ norm_biasMultilinearSet_two_lt hp T hT S hS ht) y

end BaseCaseTwo

/-! ### Rank threshold $\Theta(p, d)$ -/

section RankThreshold

/-- Recursive tensor-rank surjectivity threshold $\Theta(p, d)$ (`main.tex`, line 946), defined so
that every order-`d` multilinear form over $\mathbb{Z}/p\mathbb{Z}$ with `tensorRank T ≥ Θ(p, d)`
is surjective on arbitrary products of sets `S i` of size at least `2`. -/
noncomputable def surjectivityRankThreshold (p d : ℕ) : ℕ :=
  match d with
  | 0 | 1 => 0
  | 2 =>
    if p = 2 then 1
    else
      Nat.max 1 (Nat.floor (bilinRankBound p (p : ℝ)⁻¹ (p : ℝ)⁻¹ ((2 * (p : ℝ))⁻¹)) + 1)
  | d' + 3 =>
    if hp : p.Prime then
      let _ : Fact p.Prime := ⟨hp⟩
      let thr := surjectivityRankThreshold p (d' + 2)
      let l := Nat.max 1 (Nat.max
        (Nat.floor (TensorRank.janzerMilicevicBound (by omega : 2 ≤ d' + 3) (ZMod p)
          ((p * thr : ℕ) : ℝ)) + 1)
        (p * thr))
      (4 * l ^ 3) ^ (2 ^ (d' + 3)) + 1
    else 0

theorem surjectivityRankThreshold_def (p d : ℕ) :
    surjectivityRankThreshold p d =
      match d with
      | 0 | 1 => 0
      | 2 =>
        if p = 2 then 1
        else
          Nat.max 1 (Nat.floor (bilinRankBound p (p : ℝ)⁻¹ (p : ℝ)⁻¹ ((2 * (p : ℝ))⁻¹)) + 1)
      | d' + 3 =>
        if hp : p.Prime then
          let _ : Fact p.Prime := ⟨hp⟩
          let thr := surjectivityRankThreshold p (d' + 2)
          let l := Nat.max 1 (Nat.max
            (Nat.floor (TensorRank.janzerMilicevicBound (by omega : 2 ≤ d' + 3) (ZMod p)
              ((p * thr : ℕ) : ℝ)) + 1)
            (p * thr))
          (4 * l ^ 3) ^ (2 ^ (d' + 3)) + 1
        else 0 := by
  rcases d with _ | _ | _ | d' <;> rfl

@[simp] theorem surjectivityRankThreshold_zero (p : ℕ) :
    surjectivityRankThreshold p 0 = 0 := by rfl

@[simp] theorem surjectivityRankThreshold_one (p : ℕ) :
    surjectivityRankThreshold p 1 = 0 := by rfl

theorem surjectivityRankThreshold_two (p : ℕ) :
    surjectivityRankThreshold p 2 =
      if p = 2 then 1
      else
        Nat.max 1 (Nat.floor (bilinRankBound p (p : ℝ)⁻¹ (p : ℝ)⁻¹ ((2 * (p : ℝ))⁻¹)) + 1) := by
  rfl

theorem surjectivityRankThreshold_add_three (p d' : ℕ) [Fact p.Prime] :
    surjectivityRankThreshold p (d' + 3) =
      let thr := surjectivityRankThreshold p (d' + 2)
      let l := Nat.max 1 (Nat.max
        (Nat.floor (TensorRank.janzerMilicevicBound (by omega : 2 ≤ d' + 3) (ZMod p)
          ((p * thr : ℕ) : ℝ)) + 1)
        (p * thr))
      (4 * l ^ 3) ^ (2 ^ (d' + 3)) + 1 := by
  rw [surjectivityRankThreshold_def]
  dsimp only
  split_ifs with hp
  · rfl
  · exact absurd (Fact.out : p.Prime) hp

/-- For every prime `p` and order `d ≥ 2`, `1 ≤ surjectivityRankThreshold p d`. -/
theorem one_le_surjectivityRankThreshold {p d : ℕ} [Fact p.Prime] (hd : 2 ≤ d) :
    1 ≤ surjectivityRankThreshold p d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  cases k with
  | zero =>
    rw [surjectivityRankThreshold_two]
    split_ifs <;> simp
  | succ d' =>
    rw [surjectivityRankThreshold_add_three]
    exact Nat.le_add_left 1 _

end RankThreshold

/-! ### Coordinate contractions and subtensor-slice rank bounds -/

section ContractionSlices

private def contractAt {d : ℕ} {K : Type*} [CommSemiring K] {X : Fin (d + 1) → Type*}
    (T : (∀ i : Fin (d + 1), X i) → K) (α : Fin (d + 1)) [Fintype (X α)]
    (u : X α → K) : (∀ j : Fin d, X (α.succAbove j)) → K :=
  fun z ↦ ∑ a : X α, u a * T (α.insertNth a z)

private lemma contractAt_piSingle {d : ℕ} {K : Type*} [CommSemiring K] {X : Fin (d + 1) → Type*}
    (T : (∀ i : Fin (d + 1), X i) → K) (α : Fin (d + 1)) [Fintype (X α)] [DecidableEq (X α)]
    (a : X α) :
    contractAt T α (Pi.single a 1) = fun z ↦ T (α.insertNth a z) := by
  funext z
  simp [contractAt, Pi.single_apply]

private lemma contractAt_sum_left {d : ℕ} {K : Type*} [CommSemiring K] {X : Fin (d + 1) → Type*}
    (T : (∀ i : Fin (d + 1), X i) → K) (α : Fin (d + 1)) [Fintype (X α)]
    {ι : Type*} (s : Finset ι) (u : ι → X α → K) :
    contractAt T α (∑ i ∈ s, u i) = ∑ i ∈ s, contractAt T α (u i) := by
  funext z
  simp only [contractAt, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private lemma toMultilinearMap_contractAt {d : ℕ} {K : Type*} [CommSemiring K]
    {X : Fin (d + 1) → Type*} [∀ i, Fintype (X i)] (T : (∀ i : Fin (d + 1), X i) → K)
    (α : Fin (d + 1)) (u : X α → K) (x : ∀ j : Fin d, X (α.succAbove j) → K) :
    TensorRank.toMultilinearMap (contractAt T α u) x =
      TensorRank.toMultilinearMap T (α.insertNth (α := fun i ↦ X i → K) u x) := by
  rw [TensorRank.toMultilinearMap_apply, TensorRank.toMultilinearMap_apply]
  rw [← Equiv.sum_comp (Fin.insertNthEquiv X α), Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [contractAt, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change u a * T (α.insertNth a z) * ∏ j : Fin d, x j (z j) =
    T (α.insertNth a z) *
      ∏ i : Fin (d + 1), (α.insertNth (α := fun k ↦ X k → K) u x i) (α.insertNth a z i)
  rw [Fin.prod_univ_succAbove _ α]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

private lemma contractFirst_sum_left {d : ℕ} {K : Type*} [CommSemiring K] {X : Fin (d + 1) → Type*}
    [Fintype (X 0)] (T : (∀ i : Fin (d + 1), X i) → K) {ι : Type*} (s : Finset ι)
    (u : ι → X 0 → K) :
    TensorRank.contractFirst T (∑ i ∈ s, u i) = ∑ i ∈ s, TensorRank.contractFirst T (u i) := by
  funext z
  simp only [TensorRank.contractFirst_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private lemma tensorRank_subTensorSlice_le_sliceAt {d' : ℕ} {K : Type*} [CommSemiring K]
    {X : Fin (d' + 3) → Type*} [∀ i, Finite (X i)] (T : (∀ i, X i) → K)
    {I : Finset (Fin (d' + 3))} (hI : I.Nonempty) (y : ∀ i : ↥Iᶜ, X i)
    {α₀ : Fin (d' + 3)} (hα₀ : α₀ ∉ I) :
    TensorRank.tensorRank (TensorRank.subTensorSlice T I y) ≤
      TensorRank.tensorRank (fun z : ∀ j : Fin (d' + 2), X (α₀.succAbove j) ↦
        T (α₀.insertNth (y ⟨α₀, Finset.mem_compl.mpr hα₀⟩) z)) := by
  classical
  let a₀ : X α₀ := y ⟨α₀, Finset.mem_compl.mpr hα₀⟩
  let Tslice : (∀ j : Fin (d' + 2), X (α₀.succAbove j)) → K := fun z ↦ T (α₀.insertNth a₀ z)
  let lift : ((∀ k : Fin I.card, X (I.orderIsoOfFin rfl k)) →
      (∀ j : Fin (d' + 2), X (α₀.succAbove j))) :=
    fun w j ↦ TensorRank.subTensorMerge I y w (α₀.succAbove j)
  have hlift_eq : ∀ w, α₀.insertNth a₀ (lift w) = TensorRank.subTensorMerge I y w := by
    intro w
    funext i
    cases i using Fin.succAboveCases α₀ with
    | x =>
      rw [Fin.insertNth_apply_same]
      exact (TensorRank.subTensorMerge_compl I y w ⟨α₀, Finset.mem_compl.mpr hα₀⟩).symm
    | p j =>
      rw [Fin.insertNth_apply_succAbove]
  let J_in : Finset (Fin (d' + 2)) :=
    Finset.univ.filter (fun j : Fin (d' + 2) ↦ α₀.succAbove j ∈ I)
  let toIdx : ↥J_in → Fin I.card :=
    fun j ↦ (I.orderIsoOfFin rfl).symm ⟨α₀.succAbove j.1, (Finset.mem_filter.mp j.2).2⟩
  have hbij : Function.Bijective toIdx := by
    refine ⟨fun j₁ j₂ h ↦ ?_, fun k ↦ ?_⟩
    · have h1 : (⟨α₀.succAbove j₁.1, (Finset.mem_filter.mp j₁.2).2⟩ : ↥I) =
          ⟨α₀.succAbove j₂.1, (Finset.mem_filter.mp j₂.2).2⟩ :=
        (I.orderIsoOfFin rfl).symm.injective h
      exact Subtype.ext (Fin.succAbove_right_injective (congrArg Subtype.val h1))
    · have hne : (I.orderIsoOfFin rfl k).1 ≠ α₀ := fun heq ↦
        hα₀ (heq ▸ (I.orderIsoOfFin rfl k).2)
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
      have hjmem : j ∈ J_in := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hj ▸ (I.orderIsoOfFin rfl k).2⟩
      refine ⟨⟨j, hjmem⟩, ?_⟩
      apply (I.orderIsoOfFin rfl).injective
      ext
      simp [toIdx, hj]
  let e : ↥J_in ≃ Fin I.card := Equiv.ofBijective toIdx hbij
  have he_eq : ∀ k : Fin I.card,
      (I.orderIsoOfFin rfl k).1 = α₀.succAbove (e.symm k).1 := fun k ↦ by
    have hmem : toIdx (e.symm k) = k := e.apply_symm_apply k
    have hmem' := congrArg (fun idx ↦ (I.orderIsoOfFin rfl idx).1) hmem
    dsimp only [toIdx] at hmem'
    rw [OrderIso.apply_symm_apply] at hmem'
    exact hmem'.symm
  have hrank_one : ∀ S : (∀ j : Fin (d' + 2), X (α₀.succAbove j)) → K,
      TensorRank.IsTensorRankOne S →
        TensorRank.IsTensorRankOne (fun w ↦ S (lift w)) := by
    intro S hS
    obtain ⟨c, hc⟩ := TensorRank.isTensorRankOne_iff.mp hS
    let J_out : Finset (Fin (d' + 2)) :=
      Finset.univ.filter (fun j : Fin (d' + 2) ↦ α₀.succAbove j ∉ I)
    let c₀ : K := ∏ j : ↥J_out,
      c j.1 (y ⟨α₀.succAbove j.1, Finset.mem_compl.mpr (Finset.mem_filter.mp j.2).2⟩)
    let b : ∀ k : Fin I.card, X (I.orderIsoOfFin rfl k) → K :=
      fun k v ↦ c (e.symm k).1 (cast (congrArg X (he_eq k)) v)
    have hprod_out : ∀ w, ∏ j ∈ J_out, c j (lift w j) = c₀ := fun w ↦ by
      rw [← Finset.prod_coe_sort J_out]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hnot : α₀.succAbove j.1 ∉ I := (Finset.mem_filter.mp j.2).2
      have hwl : lift w j.1 = y ⟨α₀.succAbove j.1, Finset.mem_compl.mpr hnot⟩ :=
        TensorRank.subTensorMerge_compl I y w ⟨α₀.succAbove j.1, Finset.mem_compl.mpr hnot⟩
      rw [hwl]
    have hprod_in : ∀ w,
        ∏ j ∈ J_in, c j (lift w j) = ∏ k : Fin I.card, b k (w k) := fun w ↦ by
      rw [← Finset.prod_coe_sort J_in, ← e.symm.prod_comp]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      dsimp only [b]
      congr 1
      refine (cast_eq_iff_heq.mpr ?_).symm
      have h2 : TensorRank.subTensorMerge I y w (I.orderIsoOfFin rfl k) = w k :=
        TensorRank.subTensorMerge_orderIso I y w k
      exact ((congr_arg_heq (TensorRank.subTensorMerge I y w) (he_eq k).symm).trans
        (heq_of_eq h2)).symm
    have hfac : (fun w ↦ S (lift w)) = c₀ • fun w ↦ ∏ k : Fin I.card, b k (w k) := by
      funext w
      rw [hc (lift w), Pi.smul_apply, smul_eq_mul,
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun j : Fin (d' + 2) ↦ α₀.succAbove j ∈ I)]
      change (∏ j ∈ J_in, c j (lift w j)) * (∏ j ∈ J_out, c j (lift w j)) =
        c₀ * ∏ k : Fin I.card, b k (w k)
      rw [hprod_in w, hprod_out w, mul_comm]
    rw [hfac]
    let i0 : Fin I.card := ⟨0, hI.card_pos⟩
    refine TensorRank.isTensorRankOne_iff.mpr
      ⟨fun k v ↦ (if k = i0 then c₀ else 1) * b k v, fun w ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  obtain ⟨S, hS_one, hTslice⟩ := TensorRank.hasTensorRankLe_iff.mp
    (TensorRank.hasTensorRankLe_tensorRank (by omega : 1 ≤ d' + 2) Tslice)
  have hsub : TensorRank.subTensorSlice T I y = ∑ r, fun w ↦ S r (lift w) := by
    funext w
    rw [TensorRank.subTensorSlice_apply, ← hlift_eq w]
    change Tslice (lift w) = _
    have hTslice_w := congrFun hTslice (lift w)
    rw [hTslice_w, Finset.sum_apply, Finset.sum_apply]
  exact (TensorRank.tensorRank_le_iff hI.card_pos).mpr
    (TensorRank.hasTensorRankLe_iff.mpr
      ⟨fun r w ↦ S r (lift w), fun r ↦ hrank_one (S r) (hS_one r), hsub⟩)

private lemma exists_contractFirst_tensorRank_gt {p d' : ℕ} [Fact p.Prime]
    {X : Fin (d' + 3) → Type*} [∀ i, Fintype (X i)] (T : (∀ i, X i) → ZMod p)
    {M : ℕ} (hM : (M : ℝ) < TensorRank.piAnalyticRank T) :
    ∃ u : X 0 → ZMod p, M < TensorRank.tensorRank (TensorRank.contractFirst T u) := by
  classical
  have hp_gt : 1 < (Fintype.card (ZMod p) : ℝ) := by
    rw [ZMod.card]; exact_mod_cast (Fact.out : p.Prime).one_lt
  have hbias_lt : TensorRank.piTensorBias T < (Fintype.card (ZMod p) : ℝ) ^ (-(M : ℝ)) := by
    rw [TensorRank.piTensorBias_eq_rpow_neg_piAnalyticRank (by omega : 2 ≤ d' + 3) T]
    exact Real.rpow_lt_rpow_of_exponent_lt hp_gt (neg_lt_neg hM)
  have hex : ∃ u : X 0 → ZMod p,
      TensorRank.piTensorBias (TensorRank.contractFirst T u) <
        (Fintype.card (ZMod p) : ℝ) ^ (-(M : ℝ)) := by
    by_contra! hall
    have hcard_pos : (0 : ℝ) < Fintype.card (X 0 → ZMod p) := Nat.cast_pos.mpr Fintype.card_pos
    have havg : (Fintype.card (ZMod p) : ℝ) ^ (-(M : ℝ)) ≤ TensorRank.piTensorBias T := by
      rw [TensorRank.piTensorBias_eq_avg_contractFirst T]
      calc (Fintype.card (ZMod p) : ℝ) ^ (-(M : ℝ))
          = (Fintype.card (X 0 → ZMod p) : ℝ)⁻¹ *
              ∑ _ : X 0 → ZMod p, (Fintype.card (ZMod p) : ℝ) ^ (-(M : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hcard_pos.ne', one_mul]
        _ ≤ (Fintype.card (X 0 → ZMod p) : ℝ)⁻¹ *
              ∑ u : X 0 → ZMod p, TensorRank.piTensorBias (TensorRank.contractFirst T u) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ hall u) (by positivity)
    linarith
  obtain ⟨u, hu⟩ := hex
  rw [TensorRank.piTensorBias_eq_rpow_neg_piAnalyticRank (by omega : 2 ≤ d' + 2)
    (TensorRank.contractFirst T u)] at hu
  have har_gt : (M : ℝ) < TensorRank.piAnalyticRank (TensorRank.contractFirst T u) := by
    by_contra! hle
    have hpow := Real.rpow_le_rpow_of_exponent_le hp_gt.le (neg_le_neg hle)
    linarith
  have hpr_le := TensorRank.piAnalyticRank_le_partitionRank (by omega : 2 ≤ d' + 2)
    (TensorRank.contractFirst T u)
  have htr_le := TensorRank.partitionRank_le_tensorRank (by omega : 2 ≤ d' + 2)
    (TensorRank.contractFirst T u)
  have hlt_tr : (M : ℝ) < (TensorRank.tensorRank (TensorRank.contractFirst T u) : ℝ) :=
    har_gt.trans_le (hpr_le.trans (Nat.cast_le.mpr htr_le))
  exact ⟨u, Nat.cast_lt.mp hlt_tr⟩

private lemma exists_fin_ge_of_mul_le_sum {p thr : ℕ} [Fact p.Prime] {r : Fin p → ℕ}
    (hsum : p * thr ≤ ∑ i : Fin p, r i) : ∃ i : Fin p, thr ≤ r i := by
  by_contra! hlt
  have hne : (Finset.univ : Finset (Fin p)).Nonempty :=
    ⟨⟨0, (Fact.out : p.Prime).pos⟩, Finset.mem_univ _⟩
  have hlt_sum : ∑ i : Fin p, r i < ∑ _ : Fin p, thr :=
    Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hlt i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt_sum
  omega

end ContractionSlices

/-! ### Main surjectivity theorem -/

section MainSurjectivity

/-- Proposition (`Equivalence of tensor and partition rank`, `main.tex`, line 944): if an order-`d`
tensor `T` (`d ≥ 2`) over a field `K` has partition rank at most `l ≥ 1` and every subtensor slice
on `2 ≤ |I| ≤ d - 1` coordinates has order-`|I|` partition rank at most `l`, then
`tensorRank T ≤ (4 * l ^ 3) ^ (2 ^ d)`. -/
theorem tensorRank_le_of_slice_partitionRank {d : ℕ} (hd : 2 ≤ d) {K : Type*} [Field K]
    {X : Fin d → Type*} [∀ i, Finite (X i)] (T : (∀ i, X i) → K) {l : ℕ} (hl : 1 ≤ l)
    (hpr : PaperLib.Function.partitionRank T ≤ l)
    (hslice : ∀ (I : Finset (Fin d)), 2 ≤ I.card → I.card ≤ d - 1 →
      ∀ y : ∀ i : ↥Iᶜ, X i, PaperLib.Function.partitionRank (TensorRank.subTensorSlice T I y) ≤ l) :
    TensorRank.tensorRank T ≤ (4 * l ^ 3) ^ (2 ^ d) := by
  let _ : ∀ i, Fintype (X i) := fun i ↦ Fintype.ofFinite (X i)
  exact TensorRank.karam_tensorRank_le_of_slice_partitionRank hd T hl hpr hslice

/-- **Surjectivity of multilinear forms with high tensor rank** (`main.tex`, Proposition line 949):
for any prime `p`, order `d ≥ 2`, finite domains `X : Fin d → Type*`, tensor
`T : (∀ i, X i) → ZMod p` with `surjectivityRankThreshold p d ≤ TensorRank.tensorRank T`, and
subsets `S : Fin d → Finset (ZMod p)` of size at least `2`, the associated multilinear form
`TensorRank.toMultilinearMap T` attains every value `y : ZMod p` on inputs with `x i a ∈ S i`. -/
theorem surjectivity_of_tensorRank_ge {p d : ℕ} [Fact p.Prime] (hd : 2 ≤ d)
    {X : Fin d → Type*} [∀ i, Fintype (X i)] (T : (∀ i, X i) → ZMod p)
    (hT : surjectivityRankThreshold p d ≤ TensorRank.tensorRank T)
    (S : Fin d → Finset (ZMod p)) (hS : ∀ i : Fin d, 2 ≤ (S i).card) (y : ZMod p) :
    ∃ x : ∀ i : Fin d, X i → ZMod p,
      (∀ i a, x i a ∈ S i) ∧ TensorRank.toMultilinearMap T x = y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction k with
  | zero =>
    change surjectivityRankThreshold p 2 ≤ TensorRank.tensorRank T at hT
    rcases eq_or_lt_of_le (Fact.out : p.Prime).two_le with hp2 | hp3
    · subst hp2
      simp only [surjectivityRankThreshold_two, ↓reduceIte] at hT
      exact surjectivity_two_of_two T hT S hS y
    · have hpne : p ≠ 2 := by omega
      simp only [surjectivityRankThreshold_two, hpne, ↓reduceIte] at hT
      have hfloor : Nat.floor (bilinRankBound p (p : ℝ)⁻¹ (p : ℝ)⁻¹ ((2 * (p : ℝ))⁻¹)) + 1 ≤
          TensorRank.tensorRank T := (le_max_right _ _).trans hT
      have hgt : bilinRankBound p (p : ℝ)⁻¹ (p : ℝ)⁻¹ ((2 * (p : ℝ))⁻¹) <
          (TensorRank.tensorRank T : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hfloor)
      exact surjectivity_two_of_three_le hp3 T hgt S hS y
  | succ d' ih =>
    classical
    rw [surjectivityRankThreshold_add_three] at hT
    set thr : ℕ := surjectivityRankThreshold p (d' + 2)
    set l : ℕ := Nat.max 1 (Nat.max
      (Nat.floor (TensorRank.janzerMilicevicBound (by omega : 2 ≤ d' + 3) (ZMod p)
        ((p * thr : ℕ) : ℝ)) + 1)
      (p * thr))
    change (4 * l ^ 3) ^ (2 ^ (d' + 3)) + 1 ≤ TensorRank.tensorRank T at hT
    have hl1 : 1 ≤ l := le_max_left _ _
    have hlt_jm : TensorRank.janzerMilicevicBound (by omega : 2 ≤ d' + 3) (ZMod p)
        ((p * thr : ℕ) : ℝ) < (l : ℝ) := by
      have hfl : Nat.floor (TensorRank.janzerMilicevicBound (by omega : 2 ≤ d' + 3) (ZMod p)
          ((p * thr : ℕ) : ℝ)) + 1 ≤ l := (le_max_left _ _).trans (le_max_right _ _)
      exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hfl)
    have hmul_thr : p * thr ≤ l := (le_max_right _ _).trans (le_max_right _ _)
    by_cases hcase1 : ∃ (α₀ : Fin (d' + 3)) (a : X α₀),
        l ≤ TensorRank.tensorRank (contractAt T α₀ (Pi.single a 1))
    · obtain ⟨α₀, a, hslice⟩ := hcase1
      obtain ⟨b, c, hbS, hcS, hb1, hc0⟩ := exists_sum_fin_mem_one_and_zero (hS α₀)
      let u : Fin p → X α₀ → ZMod p := fun i x₀ ↦ if x₀ = a then b i else c i
      have huS : ∀ i x₀, u i x₀ ∈ S α₀ := fun i x₀ ↦ by
        dsimp only [u]; split_ifs <;> [exact hbS i; exact hcS i]
      have husum : Pi.single a (1 : ZMod p) = ∑ i : Fin p, u i := by
        funext x₀
        rw [Finset.sum_apply]
        by_cases hx : x₀ = a <;> simp [u, hx, hb1, hc0]
      have hrk_sum : p * thr ≤ ∑ i : Fin p, TensorRank.tensorRank (contractAt T α₀ (u i)) := by
        refine hmul_thr.trans (hslice.trans ?_)
        rw [husum, contractAt_sum_left]
        exact TensorRank.tensorRank_sum_le (by omega) Finset.univ _
      obtain ⟨i, hi⟩ := exists_fin_ge_of_mul_le_sum hrk_sum
      obtain ⟨x', hx'S, hx'val⟩ := ih (contractAt T α₀ (u i)) hi
        (fun j ↦ S (α₀.succAbove j)) (fun j ↦ hS (α₀.succAbove j))
      refine ⟨α₀.insertNth (α := fun k ↦ X k → ZMod p) (u i) x', fun k xk ↦ ?_, ?_⟩
      · cases k using Fin.succAboveCases α₀ with
        | x => rw [Fin.insertNth_apply_same]; exact huS i xk
        | p j => rw [Fin.insertNth_apply_succAbove]; exact hx'S j xk
      · rw [← toMultilinearMap_contractAt, hx'val]
    · push Not at hcase1
      have hpr_gt : l < PaperLib.Function.partitionRank T := by
        by_contra! hpr_le
        have hsub : ∀ (I : Finset (Fin (d' + 3))), 2 ≤ I.card → I.card ≤ (d' + 3) - 1 →
            ∀ z : ∀ i : ↥Iᶜ, X i,
              PaperLib.Function.partitionRank (TensorRank.subTensorSlice T I z) ≤ l := by
          intro I hI2 hId z
          have hI_lt : I.card < (Finset.univ : Finset (Fin (d' + 3))).card := by
            rw [Finset.card_univ, Fintype.card_fin]; omega
          have hex_out : ∃ α₀ : Fin (d' + 3), α₀ ∉ I := by
            by_contra! hall
            have heq := Finset.eq_univ_iff_forall.mpr hall
            rw [heq] at hI_lt; exact lt_irrefl _ hI_lt
          obtain ⟨α₀, hα₀⟩ := hex_out
          have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
          have hle1 := TensorRank.partitionRank_le_tensorRank hI2 (TensorRank.subTensorSlice T I z)
          have hle2 := tensorRank_subTensorSlice_le_sliceAt T hI_ne z hα₀
          have hslice_eq : (fun w : ∀ j : Fin (d' + 2), X (α₀.succAbove j) ↦
              T (α₀.insertNth (z ⟨α₀, Finset.mem_compl.mpr hα₀⟩) w)) =
              contractAt T α₀ (Pi.single (z ⟨α₀, Finset.mem_compl.mpr hα₀⟩) 1) :=
            (contractAt_piSingle T α₀ _).symm
          rw [hslice_eq] at hle2
          exact hle1.trans (hle2.trans (hcase1 α₀ _).le)
        have htr_le := tensorRank_le_of_slice_partitionRank (by omega) T hl1 hpr_le hsub
        change TensorRank.tensorRank T ≤ (4 * l ^ 3) ^ (2 ^ (d' + 3)) at htr_le
        omega
      have har_gt : ((p * thr : ℕ) : ℝ) < TensorRank.piAnalyticRank T := by
        have hjm_lt :
            TensorRank.janzerMilicevicBound (by omega : 2 ≤ d' + 3) (ZMod p)
              ((p * thr : ℕ) : ℝ) <
              TensorRank.janzerMilicevicBound (by omega : 2 ≤ d' + 3) (ZMod p)
                (TensorRank.piAnalyticRank T) :=
          hlt_jm.trans_le ((by exact_mod_cast hpr_gt : (l : ℝ) < _).le.trans
            (TensorRank.partitionRank_le_janzerMilicevicBound (by omega) (ZMod p) T))
        by_contra! har_le
        have hmono := TensorRank.janzerMilicevicBound_mono (by omega : 2 ≤ d' + 3) (ZMod p) har_le
        linarith
      obtain ⟨u, hu⟩ := exists_contractFirst_tensorRank_gt T har_gt
      have hv : ∀ a : X 0, ∃ v : Fin p → ZMod p, (∀ i : Fin p, v i ∈ S 0) ∧ ∑ i, v i = u a :=
        fun a ↦ exists_sum_fin_mem_eq (hS 0) (u a)
      choose v hvS hvsum using hv
      let u_i : Fin p → X 0 → ZMod p := fun i a ↦ v a i
      have husum : u = ∑ i : Fin p, u_i i := funext fun a ↦ by
        rw [Finset.sum_apply]; exact (hvsum a).symm
      have hrk_sum : p * thr ≤
          ∑ i : Fin p, TensorRank.tensorRank (TensorRank.contractFirst T (u_i i)) := by
        refine hu.le.trans ?_
        rw [husum, contractFirst_sum_left]
        exact TensorRank.tensorRank_sum_le (by omega) Finset.univ _
      obtain ⟨i, hi⟩ := exists_fin_ge_of_mul_le_sum hrk_sum
      obtain ⟨x', hx'S, hx'val⟩ := ih (TensorRank.contractFirst T (u_i i)) hi
        (fun j ↦ S j.succ) (fun j ↦ hS j.succ)
      refine ⟨Fin.cons (α := fun k ↦ X k → ZMod p) (u_i i) x', fun k a ↦ ?_, ?_⟩
      · cases k using Fin.cases with
        | zero => exact hvS a i
        | succ j => exact hx'S j a
      · rw [← TensorRank.toMultilinearMap_contractFirst, hx'val]

end MainSurjectivity

end Papers.arxiv_2209_04932
