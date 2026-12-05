module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Walker, "Integer Sets of Large
   Harmonic Sum Which Avoid Long Arithmetic Progressions", arXiv:2203.06045v2,
   https://arxiv.org/abs/2203.06045v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06045.HarmonicSums

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Certified Geometric Tail Bounds and Digit-Sum Expansions for Shifted Kempner Sets

Provides rigorous, computable lower bounds on the harmonic sum
$\mathcal{H}(\mathcal{K}(S, b) + 1)$ of a shifted Kempner set, supporting the numerical bounds in
Sections 4 and 5 of Alexander Walker, *Integer Sets of Large Harmonic Sum Which Avoid Long
Arithmetic Progressions* (`arXiv:2203.06045v2`).

## Main declarations

* `kempner_harmonic_prefix_plus_tail_le`: for $b \ge 2$, $0 \in S \subseteq [0, b - 1]$ with
  $\#S < b$, and any prefix digit length $L \ge 1$, the prefix sum over $n < b^L$ plus
  $\frac{\#S}{b - \#S}$ times the top-length block sum over $b^{L-1} \le m < b^L$ is at most
  $\mathcal{H}(\mathcal{K}(S, b) + 1)$.
* `sum_kempner_Iio_sq`, `sum_kempner_Ico_sq`: two-digit base-`b` expansions of the prefix and
  top-block sums for $L = 2$.
* `sum_kempner_Iio_cube`, `sum_kempner_Ico_cube`: three-digit base-`b` expansions of the prefix
  and top-block sums for $L = 3$.

## Source correspondence

Compiled `arXiv:2203.06045v2` manuscript `kfree_harmonic_sums_2025.tex`:
* Section 3: Baillie--Schmelzer digit-block decomposition of
  $\mathcal{H}(\mathcal{K}(S, b) + 1)$.
* Section 4: certified lower bounds on $\mathcal{H}(G_3)$.
* Section 5 (Table 1, `\label{tab:4_free}`): certified lower bounds on
  $\mathcal{H}(\mathcal{K}(S_{11}, 11) + 1)$ and $\mathcal{H}(\mathcal{K}(S_{55}, 55) + 1)$.
-/

@[expose] public section

namespace Papers.arxiv_2203_06045

open Filter Finset Set
open scoped BigOperators Topology

section GeometricTailBound

private lemma indicator_nonneg_of_nonneg {α : Type*} (s : Set α) {f : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (x : α) : 0 ≤ s.indicator f x := by
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx]; exact hf x hx
  · rw [Set.indicator_of_notMem hx]

private lemma mul_pow_add_mem_kempnerSet {S : Set ℕ} {b r m y : ℕ} (hb : 1 < b) (h0 : 0 ∈ S)
    (hy_lt : y < b ^ r) (hm : m ∈ kempnerSet S b) (hy : y ∈ kempnerSet S b) :
    b ^ r * m + y ∈ kempnerSet S b := by
  induction r generalizing y with
  | zero =>
    have hy0 : y = 0 := by simpa using hy_lt
    subst hy0
    simpa using hm
  | succ r ih =>
    have hb_pos : 0 < b := by omega
    have hy_div_lt : y / b < b ^ r := by
      rw [Nat.div_lt_iff_lt_mul hb_pos]
      simpa [pow_succ] using hy_lt
    have hy_mod_lt : y % b < b := Nat.mod_lt y hb_pos
    have hy_decomp : b * (y / b) + y % b = y := Nat.div_add_mod y b
    have hy_parts := (mul_add_mem_kempnerSet_iff hb hy_mod_lt h0).mp (hy_decomp.symm ▸ hy)
    have hhi : b ^ r * m + y / b ∈ kempnerSet S b := ih hy_div_lt hy_parts.1
    have heq : b ^ (r + 1) * m + y = b * (b ^ r * m + y / b) + y % b := by
      calc
        b ^ (r + 1) * m + y = (b * b ^ r) * m + (b * (y / b) + y % b) := by
          rw [pow_succ', hy_decomp]
        _ = b * (b ^ r * m + y / b) + y % b := by ring
    rw [heq]
    exact (mul_add_mem_kempnerSet_iff hb hy_mod_lt h0).mpr ⟨hhi, hy_parts.2⟩

/-- **Certified geometric block-tail lower bound**: for $b \ge 2$, $0 \in S \subseteq [0, b - 1]$
with $\#S < b$, and any prefix digit length $L \ge 1$, the prefix sum over $n < b^L$ plus
$\frac{\#S}{b - \#S}$ times the top-length block sum over $b^{L-1} \le m < b^L$ is at most
$\mathcal{H}(\mathcal{K}(S, b) + 1)$. -/
theorem kempner_harmonic_prefix_plus_tail_le {S : Finset ℕ} {b L : ℕ} (hb : 2 ≤ b)
    (h0 : 0 ∈ S) (hSb : ∀ d ∈ S, d < b) (hS_card_lt : S.card < b) (hL : 1 ≤ L) :
    (∑ n ∈ (Finset.range (b ^ L)).filter (fun n ↦ ∀ d ∈ Nat.digits b n, d ∈ S),
        (1 : ℝ) / ((n : ℝ) + 1)) +
      ((S.card : ℝ) / ((b : ℝ) - (S.card : ℝ))) *
        (∑ m ∈ (Finset.Ico (b ^ (L - 1)) (b ^ L)).filter (fun m ↦ ∀ d ∈ Nat.digits b m, d ∈ S),
          (1 : ℝ) / ((m : ℝ) + 1)) ≤
    harmonicSum (shiftSet 1 (kempnerSet (S : Set ℕ) b)) := by
  have hS_ssub : (S : Set ℕ) ⊂ Set.Iio b := by
    refine ⟨fun d hd ↦ Set.mem_Iio.mpr (hSb d (Finset.mem_coe.mp hd)), fun hsub ↦ ?_⟩
    have hsubF : Finset.range b ⊆ S := fun d hd ↦
      Finset.mem_coe.mp (hsub (Set.mem_Iio.mpr (Finset.mem_range.mp hd)))
    have hcard_le : (Finset.range b).card ≤ S.card := Finset.card_le_card hsubF
    rw [Finset.card_range] at hcard_le
    omega
  have hsumm := summable_harmonic_shiftOne_kempnerSet hb hS_ssub
  rw [harmonicSum_def]
  let f : ℕ → ℝ := fun n ↦
    (shiftSet 1 (kempnerSet (S : Set ℕ) b) ∩ Set.Ioi 0).indicator
      (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) n
  let P : Finset ℕ := (Finset.range (b ^ L)).filter (fun n ↦ ∀ d ∈ Nat.digits b n, d ∈ S)
  let B : Finset ℕ := (Finset.Ico (b ^ (L - 1)) (b ^ L)).filter
    (fun m ↦ ∀ d ∈ Nat.digits b m, d ∈ S)
  let Y : ℕ → Finset ℕ := fun r ↦
    (Finset.range (b ^ r)).filter (fun y ↦ ∀ d ∈ Nat.digits b y, d ∈ S)
  have hY_card : ∀ r : ℕ, (Y r).card = S.card ^ r := by
    intro r
    have hnc := kempnerSet_inter_Iio_pow_ncard (by omega : 1 < b) h0 hSb r
    rw [← Set.ncard_coe_finset (s := Y r), ← hnc]
    congr 1
    ext y
    simp [Y, mem_kempnerSet_iff]
  let q : ℝ := (S.card : ℝ) / (b : ℝ)
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_lt_one : q < 1 := by
    dsimp only [q]
    rw [div_lt_one (by positivity)]
    exact_mod_cast hS_card_lt
  have hfinite : ∀ R : ℕ,
      (∑ n ∈ P, (1 : ℝ) / ((n : ℝ) + 1)) +
        (∑ r ∈ Finset.Icc 1 R, q ^ r) * (∑ m ∈ B, (1 : ℝ) / ((m : ℝ) + 1)) ≤
      ∑' n : ℕ, f n := by
    intro R
    let P1 : Finset ℕ := P.image (fun n ↦ n + 1)
    let T1 : Finset ℕ := (Finset.Icc 1 R).biUnion fun r ↦
      B.biUnion fun m ↦ (Y r).image fun y ↦ (b ^ r * m + y) + 1
    have hdisj : Disjoint P1 T1 := by
      rw [Finset.disjoint_left]
      intro x hxP hxT
      obtain ⟨n, hnP, rfl⟩ := Finset.mem_image.mp hxP
      have hn_lt : n < b ^ L := Finset.mem_range.mp (Finset.mem_filter.mp hnP).1
      rcases Finset.mem_biUnion.mp hxT with ⟨r, hr, hxT'⟩
      rcases Finset.mem_biUnion.mp hxT' with ⟨m, hmB, hxT''⟩
      obtain ⟨y, _, hy_eq⟩ := Finset.mem_image.mp hxT''
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hm_lo : b ^ (L - 1) ≤ m := (Finset.mem_Ico.mp (Finset.mem_filter.mp hmB).1).1
      have hpow_le : b ^ L ≤ b ^ r * m := by
        have h1 : b ^ L = b ^ (L - 1) * b ^ 1 := by
          rw [← pow_add]
          congr 1
          omega
        have h2 : b ^ 1 ≤ b ^ r := Nat.pow_le_pow_right (by omega) hr1
        calc
          b ^ L = b ^ 1 * b ^ (L - 1) := by rw [h1, Nat.mul_comm]
          _ ≤ b ^ r * m := Nat.mul_le_mul h2 hm_lo
      omega
    have hP1_sum : ∑ x ∈ P1, f x = ∑ n ∈ P, (1 : ℝ) / ((n : ℝ) + 1) := by
      dsimp only [P1]
      rw [Finset.sum_image (fun a _ b' _ hab ↦ by omega)]
      refine Finset.sum_congr rfl fun n hnP ↦ ?_
      have hnK : n ∈ kempnerSet (S : Set ℕ) b := fun d hd ↦
        Finset.mem_coe.mpr ((Finset.mem_filter.mp hnP).2 d hd)
      have hmem : n + 1 ∈ shiftSet 1 (kempnerSet (S : Set ℕ) b) ∩ Set.Ioi 0 :=
        ⟨⟨n, hnK, rfl⟩, Nat.succ_pos n⟩
      dsimp only [f]
      rw [Set.indicator_of_mem hmem]
      push_cast
      rfl
    have hT1_sum :
        (∑ r ∈ Finset.Icc 1 R, q ^ r) * (∑ m ∈ B, (1 : ℝ) / ((m : ℝ) + 1)) ≤
          ∑ x ∈ T1, f x := by
      dsimp only [T1]
      rw [Finset.sum_biUnion]
      · rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        rw [Finset.sum_biUnion]
        · rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun m hmB ↦ ?_
          have hmK : m ∈ kempnerSet (S : Set ℕ) b := fun d hd ↦
            Finset.mem_coe.mpr ((Finset.mem_filter.mp hmB).2 d hd)
          rw [Finset.sum_image (fun y₁ _ y₂ _ hy ↦ by omega)]
          have hterm_le : ∀ y ∈ Y r,
              ((1 : ℝ) / (b : ℝ)) ^ r * ((1 : ℝ) / ((m : ℝ) + 1)) ≤
                f ((b ^ r * m + y) + 1) := by
            intro y hyY
            obtain ⟨hy_ran, hy_dig⟩ := Finset.mem_filter.mp hyY
            have hy_lt : y < b ^ r := Finset.mem_range.mp hy_ran
            have hyK : y ∈ kempnerSet (S : Set ℕ) b := fun d hd ↦
              Finset.mem_coe.mpr (hy_dig d hd)
            have hcombK : b ^ r * m + y ∈ kempnerSet (S : Set ℕ) b :=
              mul_pow_add_mem_kempnerSet (by omega) h0 hy_lt hmK hyK
            have hmem : (b ^ r * m + y) + 1 ∈ shiftSet 1 (kempnerSet (S : Set ℕ) b) ∩ Set.Ioi 0 :=
              ⟨⟨b ^ r * m + y, hcombK, rfl⟩, Nat.succ_pos _⟩
            dsimp only [f]
            rw [Set.indicator_of_mem hmem]
            have hnat_le : (b ^ r * m + y) + 1 ≤ b ^ r * (m + 1) := by
              have hmul : b ^ r * (m + 1) = b ^ r * m + b ^ r := by ring
              omega
            have hreal_le : (((b ^ r * m + y) + 1 : ℕ) : ℝ) ≤ (b : ℝ) ^ r * ((m : ℝ) + 1) := by
              exact_mod_cast hnat_le
            have hpos : (0 : ℝ) < (((b ^ r * m + y) + 1 : ℕ) : ℝ) := by positivity
            calc
              ((1 : ℝ) / (b : ℝ)) ^ r * ((1 : ℝ) / ((m : ℝ) + 1))
                = (1 : ℝ) / ((b : ℝ) ^ r * ((m : ℝ) + 1)) := by
                    rw [one_div_pow, one_div_mul_one_div]
              _ ≤ (1 : ℝ) / (((b ^ r * m + y) + 1 : ℕ) : ℝ) :=
                    one_div_le_one_div_of_le hpos hreal_le
          calc
            q ^ r * ((1 : ℝ) / ((m : ℝ) + 1))
              = ((S.card ^ r : ℕ) : ℝ) * (((1 : ℝ) / (b : ℝ)) ^ r * ((1 : ℝ) / ((m : ℝ) + 1))) := by
                  dsimp only [q]
                  rw [div_pow, one_div_pow, Nat.cast_pow]
                  ring
            _ = ∑ _y ∈ Y r, (((1 : ℝ) / (b : ℝ)) ^ r * ((1 : ℝ) / ((m : ℝ) + 1))) := by
                  rw [Finset.sum_const, hY_card r, nsmul_eq_mul]
            _ ≤ ∑ y ∈ Y r, f ((b ^ r * m + y) + 1) :=
                  Finset.sum_le_sum hterm_le
        · intro m₁ _ m₂ _ hm_ne
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx₁ hx₂
          obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hx₁
          obtain ⟨y₂, hy₂, hy_eq⟩ := Finset.mem_image.mp hx₂
          have hy₁_lt : y₁ < b ^ r := Finset.mem_range.mp (Finset.mem_filter.mp hy₁).1
          have hy₂_lt : y₂ < b ^ r := Finset.mem_range.mp (Finset.mem_filter.mp hy₂).1
          have hbr_pos : 0 < b ^ r := Nat.pow_pos (by omega)
          have hsum_eq : b ^ r * m₁ + y₁ = b ^ r * m₂ + y₂ := by omega
          have hm_eq : m₁ = m₂ := by
            have h1 := congrArg (· / b ^ r) hsum_eq
            simpa [Nat.mul_add_div hbr_pos, Nat.div_eq_of_lt hy₁_lt,
              Nat.div_eq_of_lt hy₂_lt] using h1
          exact hm_ne hm_eq
      · intro r₁ _ r₂ _ hr_ne
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_biUnion.mp hx₁ with ⟨m₁, hm₁, hx₁'⟩
        rcases Finset.mem_biUnion.mp hx₂ with ⟨m₂, hm₂, hx₂'⟩
        obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hx₁'
        obtain ⟨y₂, hy₂, hy_eq⟩ := Finset.mem_image.mp hx₂'
        have hm₁_b := Finset.mem_Ico.mp (Finset.mem_filter.mp hm₁).1
        have hm₂_b := Finset.mem_Ico.mp (Finset.mem_filter.mp hm₂).1
        have hy₁_lt : y₁ < b ^ r₁ := Finset.mem_range.mp (Finset.mem_filter.mp hy₁).1
        have hy₂_lt : y₂ < b ^ r₂ := Finset.mem_range.mp (Finset.mem_filter.mp hy₂).1
        have hsum_eq : b ^ r₁ * m₁ + y₁ = b ^ r₂ * m₂ + y₂ := by omega
        have hbounds : ∀ r m y : ℕ, b ^ (L - 1) ≤ m → m < b ^ L → y < b ^ r →
            b ^ (L - 1 + r) ≤ b ^ r * m + y ∧ b ^ r * m + y < b ^ (L + r) := by
          intro r m y hm_lo hm_hi hy_lt'
          refine ⟨?_, ?_⟩
          · calc
              b ^ (L - 1 + r) = b ^ r * b ^ (L - 1) := by rw [pow_add, Nat.mul_comm]
              _ ≤ b ^ r * m := Nat.mul_le_mul_left _ hm_lo
              _ ≤ b ^ r * m + y := Nat.le_add_right _ _
          · have h1 : b ^ r * (m + 1) ≤ b ^ r * b ^ L := Nat.mul_le_mul_left _ hm_hi
            have h2 : b ^ r * (m + 1) = b ^ r * m + b ^ r := by ring
            have h3 : b ^ (L + r) = b ^ r * b ^ L := by rw [pow_add, Nat.mul_comm]
            omega
        have hb₁ := hbounds r₁ m₁ y₁ hm₁_b.1 hm₁_b.2 hy₁_lt
        have hb₂ := hbounds r₂ m₂ y₂ hm₂_b.1 hm₂_b.2 hy₂_lt
        rw [hsum_eq] at hb₁
        rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
        · have hle_exp : L + r₁ ≤ L - 1 + r₂ := by omega
          have hpow : b ^ (L + r₁) ≤ b ^ (L - 1 + r₂) := Nat.pow_le_pow_right (by omega) hle_exp
          omega
        · exact hr_ne rfl
        · have hle_exp : L + r₂ ≤ L - 1 + r₁ := by omega
          have hpow : b ^ (L + r₂) ≤ b ^ (L - 1 + r₁) := Nat.pow_le_pow_right (by omega) hle_exp
          omega
    have hsum_union : ∑ x ∈ P1 ∪ T1, f x ≤ ∑' n : ℕ, f n :=
      hsumm.sum_le_tsum (P1 ∪ T1) fun n _ ↦
        indicator_nonneg_of_nonneg _ (fun m _ ↦ by positivity) n
    rw [Finset.sum_union hdisj, hP1_sum] at hsum_union
    linarith
  have hgeom : Tendsto (fun R : ℕ ↦ ∑ r ∈ Finset.Icc 1 R, q ^ r) atTop
      (𝓝 ((S.card : ℝ) / ((b : ℝ) - (S.card : ℝ)))) := by
    have hshift_sum : ∀ R : ℕ,
        ∑ r ∈ Finset.Icc 1 R, q ^ r = q * ∑ k ∈ Finset.range R, q ^ k := by
      intro R
      have hIcc : Finset.Icc 1 R = (Finset.range R).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨hx1, hxR⟩
          exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨k, hkR, rfl⟩
          exact ⟨by omega, by omega⟩
      rw [hIcc, Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, pow_succ']
    have hlim_raw : Tendsto (fun R : ℕ ↦ q * ∑ k ∈ Finset.range R, q ^ k) atTop
        (𝓝 (q * (1 - q)⁻¹)) :=
      tendsto_const_nhds.mul (hasSum_geometric_of_lt_one hq_nonneg hq_lt_one).tendsto_sum_nat
    have hlim_eq : q * (1 - q)⁻¹ = (S.card : ℝ) / ((b : ℝ) - (S.card : ℝ)) := by
      have hb_ne : (b : ℝ) ≠ 0 := by positivity
      have hsub_ne : (b : ℝ) - (S.card : ℝ) ≠ 0 := by
        have : (S.card : ℝ) < (b : ℝ) := by exact_mod_cast hS_card_lt
        linarith
      dsimp only [q]
      field_simp [hb_ne, hsub_ne]
    rw [hlim_eq] at hlim_raw
    exact hlim_raw.congr fun R ↦ (hshift_sum R).symm
  have hlim_lhs : Tendsto (fun R : ℕ ↦
      (∑ n ∈ P, (1 : ℝ) / ((n : ℝ) + 1)) +
        (∑ r ∈ Finset.Icc 1 R, q ^ r) * (∑ m ∈ B, (1 : ℝ) / ((m : ℝ) + 1))) atTop
      (𝓝 ((∑ n ∈ P, (1 : ℝ) / ((n : ℝ) + 1)) +
        ((S.card : ℝ) / ((b : ℝ) - (S.card : ℝ))) * (∑ m ∈ B, (1 : ℝ) / ((m : ℝ) + 1)))) :=
    tendsto_const_nhds.add (hgeom.mul tendsto_const_nhds)
  exact le_of_tendsto' hlim_lhs hfinite

end GeometricTailBound

section DigitSumExpansions

private lemma sum_kempner_Iio_sq_fn {S : Finset ℕ} {b : ℕ} (hb : 1 < b) (h0 : 0 ∈ S)
    (hSb : ∀ d ∈ S, d < b) (g : ℕ → ℝ) :
    (∑ n ∈ (Finset.range (b ^ 2)).filter (fun n ↦ ∀ d ∈ Nat.digits b n, d ∈ S), g n) =
      ∑ d₁ ∈ S, ∑ d₀ ∈ S, g (b * d₁ + d₀) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun n ↦ (n / b, n % b)) (fun p ↦ b * p.1 + p.2) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn_ran, hn_dig⟩ := Finset.mem_filter.mp hn
    have hn_lt : n < b ^ 2 := Finset.mem_range.mp hn_ran
    have hnK : n ∈ kempnerSet (S : Set ℕ) b := fun d hd ↦ Finset.mem_coe.mpr (hn_dig d hd)
    have hb_pos : 0 < b := by omega
    have hdiv_lt : n / b < b := by
      rw [Nat.div_lt_iff_lt_mul hb_pos]
      simpa [sq] using hn_lt
    have hmod_lt : n % b < b := Nat.mod_lt n hb_pos
    have hdecomp : b * (n / b) + n % b = n := Nat.div_add_mod n b
    have hparts := (mul_add_mem_kempnerSet_iff hb hmod_lt h0).mp (hdecomp.symm ▸ hnK)
    have hdivK := (mul_add_mem_kempnerSet_iff (m := 0) hb hdiv_lt h0).mp
      (by simpa using hparts.1)
    exact Finset.mem_product.mpr ⟨Finset.mem_coe.mp hdivK.2, Finset.mem_coe.mp hparts.2⟩
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hd1_lt : p.1 < b := hSb p.1 hp1
    have hd0_lt : p.2 < b := hSb p.2 hp2
    have hlt : b * p.1 + p.2 < b ^ 2 := by
      have h1 : b * (p.1 + 1) ≤ b * b := Nat.mul_le_mul_left b hd1_lt
      have h2 : b * (p.1 + 1) = b * p.1 + b := by ring
      rw [sq]
      omega
    have hd1K : p.1 ∈ kempnerSet (S : Set ℕ) b := mem_kempnerSet_of_lt hd1_lt hp1
    have hmem := (mul_add_mem_kempnerSet_iff hb hd0_lt h0).mpr ⟨hd1K, hp2⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hlt, fun d hd ↦ Finset.mem_coe.mp (hmem d hd)⟩
  · intro n _
    exact Nat.div_add_mod n b
  · intro p hp
    obtain ⟨_, hp2⟩ := Finset.mem_product.mp hp
    have hd0_lt : p.2 < b := hSb p.2 hp2
    ext
    · simp [Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt hd0_lt]
    · simp [Nat.add_mod, Nat.mod_eq_of_lt hd0_lt]
  · intro n _
    have hdecomp : b * (n / b) + n % b = n := Nat.div_add_mod n b
    dsimp only
    rw [hdecomp]

private lemma sum_kempner_Ico_sq_fn {S : Finset ℕ} {b : ℕ} (hb : 1 < b) (h0 : 0 ∈ S)
    (hSb : ∀ d ∈ S, d < b) (g : ℕ → ℝ) :
    (∑ m ∈ (Finset.Ico (b ^ (2 - 1)) (b ^ 2)).filter (fun m ↦ ∀ d ∈ Nat.digits b m, d ∈ S),
        g m) =
      ∑ d₁ ∈ S.erase 0, ∑ d₀ ∈ S, g (b * d₁ + d₀) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun m ↦ (m / b, m % b)) (fun p ↦ b * p.1 + p.2) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm_ico, hm_dig⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Ico.mp hm_ico
    have hmK : m ∈ kempnerSet (S : Set ℕ) b := fun d hd ↦ Finset.mem_coe.mpr (hm_dig d hd)
    have hb_pos : 0 < b := by omega
    have hdiv_pos : 0 < m / b := Nat.div_pos (by simpa using hm_lo) hb_pos
    have hdiv_lt : m / b < b := by
      rw [Nat.div_lt_iff_lt_mul hb_pos]
      simpa [sq] using hm_hi
    have hmod_lt : m % b < b := Nat.mod_lt m hb_pos
    have hdecomp : b * (m / b) + m % b = m := Nat.div_add_mod m b
    have hparts := (mul_add_mem_kempnerSet_iff hb hmod_lt h0).mp (hdecomp.symm ▸ hmK)
    have hdivK := (mul_add_mem_kempnerSet_iff (m := 0) hb hdiv_lt h0).mp
      (by simpa using hparts.1)
    exact Finset.mem_product.mpr
      ⟨Finset.mem_erase.mpr ⟨by omega, Finset.mem_coe.mp hdivK.2⟩,
       Finset.mem_coe.mp hparts.2⟩
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hd1_ne, hd1S⟩ := Finset.mem_erase.mp hp1
    have hd1_lt : p.1 < b := hSb p.1 hd1S
    have hd0_lt : p.2 < b := hSb p.2 hp2
    have hlo : b ^ (2 - 1) ≤ b * p.1 + p.2 := by
      have h1 : b * 1 ≤ b * p.1 := Nat.mul_le_mul_left b (by omega)
      simpa using le_trans h1 (Nat.le_add_right _ _)
    have hhi : b * p.1 + p.2 < b ^ 2 := by
      have h1 : b * (p.1 + 1) ≤ b * b := Nat.mul_le_mul_left b hd1_lt
      have h2 : b * (p.1 + 1) = b * p.1 + b := by ring
      rw [sq]
      omega
    have hd1K : p.1 ∈ kempnerSet (S : Set ℕ) b := mem_kempnerSet_of_lt hd1_lt hd1S
    have hmem := (mul_add_mem_kempnerSet_iff hb hd0_lt h0).mpr ⟨hd1K, hp2⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hlo, hhi⟩, fun d hd ↦ Finset.mem_coe.mp (hmem d hd)⟩
  · intro m _
    exact Nat.div_add_mod m b
  · intro p hp
    obtain ⟨_, hp2⟩ := Finset.mem_product.mp hp
    have hd0_lt : p.2 < b := hSb p.2 hp2
    ext
    · simp [Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt hd0_lt]
    · simp [Nat.add_mod, Nat.mod_eq_of_lt hd0_lt]
  · intro m _
    have hdecomp : b * (m / b) + m % b = m := Nat.div_add_mod m b
    dsimp only
    rw [hdecomp]

/-- Two-digit base-`b` sum expansion of the `L = 2` prefix sum. -/
theorem sum_kempner_Iio_sq {S : Finset ℕ} {b : ℕ} (hb : 1 < b) (h0 : 0 ∈ S)
    (hSb : ∀ d ∈ S, d < b) :
    (∑ n ∈ (Finset.range (b ^ 2)).filter (fun n ↦ ∀ d ∈ Nat.digits b n, d ∈ S),
        (1 : ℝ) / ((n : ℝ) + 1)) =
      ∑ d₁ ∈ S, ∑ d₀ ∈ S, (1 : ℝ) / (((b * d₁ + d₀ : ℕ) : ℝ) + 1) :=
  sum_kempner_Iio_sq_fn hb h0 hSb (fun n ↦ (1 : ℝ) / ((n : ℝ) + 1))

/-- Two-digit base-`b` sum expansion of the `L = 2` top block `[b, b^2)`. -/
theorem sum_kempner_Ico_sq {S : Finset ℕ} {b : ℕ} (hb : 1 < b) (h0 : 0 ∈ S)
    (hSb : ∀ d ∈ S, d < b) :
    (∑ m ∈ (Finset.Ico (b ^ (2 - 1)) (b ^ 2)).filter (fun m ↦ ∀ d ∈ Nat.digits b m, d ∈ S),
        (1 : ℝ) / ((m : ℝ) + 1)) =
      ∑ d₁ ∈ S.erase 0, ∑ d₀ ∈ S, (1 : ℝ) / (((b * d₁ + d₀ : ℕ) : ℝ) + 1) :=
  sum_kempner_Ico_sq_fn hb h0 hSb (fun m ↦ (1 : ℝ) / ((m : ℝ) + 1))

/-- Three-digit base-`b` sum expansion of the `L = 3` prefix sum. -/
theorem sum_kempner_Iio_cube {S : Finset ℕ} {b : ℕ} (hb : 1 < b) (h0 : 0 ∈ S)
    (hSb : ∀ d ∈ S, d < b) :
    (∑ n ∈ (Finset.range (b ^ 3)).filter (fun n ↦ ∀ d ∈ Nat.digits b n, d ∈ S),
        (1 : ℝ) / ((n : ℝ) + 1)) =
      ∑ d₂ ∈ S, ∑ d₁ ∈ S, ∑ d₀ ∈ S,
        (1 : ℝ) / (((b ^ 2 * d₂ + b * d₁ + d₀ : ℕ) : ℝ) + 1) := by
  have hb_pos : 0 < b := by omega
  have h_split :
      (∑ n ∈ (Finset.range (b ^ 3)).filter (fun n ↦ ∀ d ∈ Nat.digits b n, d ∈ S),
        (1 : ℝ) / ((n : ℝ) + 1)) =
      ∑ m ∈ (Finset.range (b ^ 2)).filter (fun m ↦ ∀ d ∈ Nat.digits b m, d ∈ S),
        ∑ d₀ ∈ S, (1 : ℝ) / (((b * m + d₀ : ℕ) : ℝ) + 1) := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun n ↦ (n / b, n % b)) (fun p ↦ b * p.1 + p.2) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hn_ran, hn_dig⟩ := Finset.mem_filter.mp hn
      have hn_lt : n < b ^ 3 := Finset.mem_range.mp hn_ran
      have hnK : n ∈ kempnerSet (S : Set ℕ) b := fun d hd ↦ Finset.mem_coe.mpr (hn_dig d hd)
      have hdiv_lt : n / b < b ^ 2 := by
        rw [Nat.div_lt_iff_lt_mul hb_pos]
        have h3 : b ^ 3 = b ^ 2 * b := by ring
        omega
      have hmod_lt : n % b < b := Nat.mod_lt n hb_pos
      have hdecomp : b * (n / b) + n % b = n := Nat.div_add_mod n b
      have hparts := (mul_add_mem_kempnerSet_iff hb hmod_lt h0).mp (hdecomp.symm ▸ hnK)
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hdiv_lt, fun d hd ↦ Finset.mem_coe.mp (hparts.1 d hd)⟩,
         Finset.mem_coe.mp hparts.2⟩
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      obtain ⟨hm_ran, hm_dig⟩ := Finset.mem_filter.mp hp1
      have hm_lt : p.1 < b ^ 2 := Finset.mem_range.mp hm_ran
      have hmK : p.1 ∈ kempnerSet (S : Set ℕ) b := fun d hd ↦ Finset.mem_coe.mpr (hm_dig d hd)
      have hd0_lt : p.2 < b := hSb p.2 hp2
      have hlt : b * p.1 + p.2 < b ^ 3 := by
        have h1 : b * (p.1 + 1) ≤ b * b ^ 2 := Nat.mul_le_mul_left b hm_lt
        have h2 : b * (p.1 + 1) = b * p.1 + b := by ring
        have h3 : b ^ 3 = b * b ^ 2 := by ring
        omega
      have hmem := (mul_add_mem_kempnerSet_iff hb hd0_lt h0).mpr ⟨hmK, hp2⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hlt, fun d hd ↦ Finset.mem_coe.mp (hmem d hd)⟩
    · intro n _
      exact Nat.div_add_mod n b
    · intro p hp
      obtain ⟨_, hp2⟩ := Finset.mem_product.mp hp
      have hd0_lt : p.2 < b := hSb p.2 hp2
      ext
      · simp [Nat.mul_add_div hb_pos, Nat.div_eq_of_lt hd0_lt]
      · simp [Nat.add_mod, Nat.mod_eq_of_lt hd0_lt]
    · intro n _
      have hdecomp : b * (n / b) + n % b = n := Nat.div_add_mod n b
      dsimp only
      rw [hdecomp]
  rw [h_split, sum_kempner_Iio_sq_fn hb h0 hSb]
  refine Finset.sum_congr rfl fun d₂ _ ↦ Finset.sum_congr rfl fun d₁ _ ↦
    Finset.sum_congr rfl fun d₀ _ ↦ ?_
  have harith : b * (b * d₂ + d₁) + d₀ = b ^ 2 * d₂ + b * d₁ + d₀ := by ring
  rw [harith]

/-- Three-digit base-`b` sum expansion of the `L = 3` top block `[b^2, b^3)`. -/
theorem sum_kempner_Ico_cube {S : Finset ℕ} {b : ℕ} (hb : 1 < b) (h0 : 0 ∈ S)
    (hSb : ∀ d ∈ S, d < b) :
    (∑ m ∈ (Finset.Ico (b ^ (3 - 1)) (b ^ 3)).filter (fun m ↦ ∀ d ∈ Nat.digits b m, d ∈ S),
        (1 : ℝ) / ((m : ℝ) + 1)) =
      ∑ d₂ ∈ S.erase 0, ∑ d₁ ∈ S, ∑ d₀ ∈ S,
        (1 : ℝ) / (((b ^ 2 * d₂ + b * d₁ + d₀ : ℕ) : ℝ) + 1) := by
  have hb_pos : 0 < b := by omega
  have hpow32 : b ^ (3 - 1) = b ^ (2 - 1) * b := by
    have : 3 - 1 = (2 - 1) + 1 := rfl
    rw [this, pow_succ]
  have h_split :
      (∑ m ∈ (Finset.Ico (b ^ (3 - 1)) (b ^ 3)).filter (fun m ↦ ∀ d ∈ Nat.digits b m, d ∈ S),
        (1 : ℝ) / ((m : ℝ) + 1)) =
      ∑ k ∈ (Finset.Ico (b ^ (2 - 1)) (b ^ 2)).filter (fun k ↦ ∀ d ∈ Nat.digits b k, d ∈ S),
        ∑ d₀ ∈ S, (1 : ℝ) / (((b * k + d₀ : ℕ) : ℝ) + 1) := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun m ↦ (m / b, m % b)) (fun p ↦ b * p.1 + p.2) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hm_ico, hm_dig⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Ico.mp hm_ico
      have hmK : m ∈ kempnerSet (S : Set ℕ) b := fun d hd ↦ Finset.mem_coe.mpr (hm_dig d hd)
      have hdiv_lo : b ^ (2 - 1) ≤ m / b := by
        rw [Nat.le_div_iff_mul_le hb_pos]
        omega
      have hdiv_hi : m / b < b ^ 2 := by
        rw [Nat.div_lt_iff_lt_mul hb_pos]
        have h3 : b ^ 3 = b ^ 2 * b := by ring
        omega
      have hmod_lt : m % b < b := Nat.mod_lt m hb_pos
      have hdecomp : b * (m / b) + m % b = m := Nat.div_add_mod m b
      have hparts := (mul_add_mem_kempnerSet_iff hb hmod_lt h0).mp (hdecomp.symm ▸ hmK)
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨hdiv_lo, hdiv_hi⟩, fun d hd ↦ Finset.mem_coe.mp (hparts.1 d hd)⟩,
         Finset.mem_coe.mp hparts.2⟩
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      obtain ⟨hk_ico, hk_dig⟩ := Finset.mem_filter.mp hp1
      obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Ico.mp hk_ico
      have hkK : p.1 ∈ kempnerSet (S : Set ℕ) b := fun d hd ↦ Finset.mem_coe.mpr (hk_dig d hd)
      have hd0_lt : p.2 < b := hSb p.2 hp2
      have hlo : b ^ (3 - 1) ≤ b * p.1 + p.2 := by
        have h1 : b * b ^ (2 - 1) ≤ b * p.1 := Nat.mul_le_mul_left b hk_lo
        have h2 : b ^ (3 - 1) = b * b ^ (2 - 1) := by rw [hpow32, Nat.mul_comm]
        omega
      have hhi : b * p.1 + p.2 < b ^ 3 := by
        have h1 : b * (p.1 + 1) ≤ b * b ^ 2 := Nat.mul_le_mul_left b hk_hi
        have h2 : b * (p.1 + 1) = b * p.1 + b := by ring
        have h3 : b ^ 3 = b * b ^ 2 := by ring
        omega
      have hmem := (mul_add_mem_kempnerSet_iff hb hd0_lt h0).mpr ⟨hkK, hp2⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨hlo, hhi⟩, fun d hd ↦ Finset.mem_coe.mp (hmem d hd)⟩
    · intro m _
      exact Nat.div_add_mod m b
    · intro p hp
      obtain ⟨_, hp2⟩ := Finset.mem_product.mp hp
      have hd0_lt : p.2 < b := hSb p.2 hp2
      ext
      · simp [Nat.mul_add_div hb_pos, Nat.div_eq_of_lt hd0_lt]
      · simp [Nat.add_mod, Nat.mod_eq_of_lt hd0_lt]
    · intro m _
      have hdecomp : b * (m / b) + m % b = m := Nat.div_add_mod m b
      dsimp only
      rw [hdecomp]
  rw [h_split, sum_kempner_Ico_sq_fn hb h0 hSb]
  refine Finset.sum_congr rfl fun d₂ _ ↦ Finset.sum_congr rfl fun d₁ _ ↦
    Finset.sum_congr rfl fun d₀ _ ↦ ?_
  have harith : b * (b * d₂ + d₁) + d₀ = b ^ 2 * d₂ + b * d₁ + d₀ := by ring
  rw [harith]

end DigitSumExpansions

end Papers.arxiv_2203_06045
