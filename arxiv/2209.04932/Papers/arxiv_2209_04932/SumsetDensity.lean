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

public import Papers.arxiv_2209_04932.LinearBilinear

import Mathlib.Data.ZMod.Basic

/-!
# Sumset Density and Distribution Mixing Lemmas (§3.1)

Formalization of Section 3.1 ("Lemmas on the density of sumsets") of Gowers and Karam
(`arXiv:2209.04932`) under standard Lean axioms.

## Source correspondence

Source file: `main.tex` (`arXiv:2209.04932`, Section 3.1):
- Proposition 3.1 (density of sums of two sets): `maxConv`, `maxConv_expect_ge_mul`,
  `sumset_density_box_ge_mul`, `uniform_density_iterSumset_bits_ge`.
- Lemma 3.2 (writing a distribution as a convolution with $\{0,1\}$ on $\mathbb{F}_p$):
  `exists_pmfAdd_zeroOne_eq`.
- Lemma 3.3 (mixing of distributions in $\mathbb{F}_p$): `norm_pmfNsmul_sub_inv_le`.
- Proposition 3.4 (dense sumsets for distributions on $\mathbb{F}_p$): `dense_sumset_of_pmfPow`.
-/

public section

namespace Papers.arxiv_2209_04932

open scoped BigOperators Real Pointwise

/-! ### Max-convolution and density of sumsets in integer boxes -/

section BoxMaxConvolution

/-- The finite integer box $\{0, \dots, r\}^n \subseteq \mathbb{N}^n$. -/
def boxFinset (n r : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun _ : Fin n ↦ Finset.range (r + 1)

lemma boxFinset_def (n r : ℕ) :
    boxFinset n r = Fintype.piFinset fun _ : Fin n ↦ Finset.range (r + 1) := by rfl

@[simp] lemma mem_boxFinset {n r : ℕ} {x : Fin n → ℕ} :
    x ∈ boxFinset n r ↔ ∀ i : Fin n, x i ≤ r := by
  simp [boxFinset, Fintype.mem_piFinset, Finset.mem_range]

@[simp] lemma card_boxFinset (n r : ℕ) : (boxFinset n r).card = (r + 1) ^ n := by
  simp [boxFinset, Fintype.card_piFinset]

lemma add_mem_boxFinset {n r₁ r₂ : ℕ} {x y : Fin n → ℕ}
    (hx : x ∈ boxFinset n r₁) (hy : y ∈ boxFinset n r₂) :
    x + y ∈ boxFinset n (r₁ + r₂) :=
  mem_boxFinset.mpr fun i ↦ Nat.add_le_add (mem_boxFinset.mp hx i) (mem_boxFinset.mp hy i)

lemma add_subset_boxFinset {n r : ℕ} {A B : Finset (Fin n → ℕ)}
    (hA : A ⊆ boxFinset n 1) (hB : B ⊆ boxFinset n r) : A + B ⊆ boxFinset n (r + 1) := by
  intro z hz; rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
  simpa [add_comm] using add_mem_boxFinset (hA hx) (hB hy)

/-- The max-convolution $(f \circ g)(z) = \max_{x + y = z} f(x) g(y)$ for functions on
$\{0, 1\}^n$ and $\{0, \dots, r\}^n$, evaluated on $\{0, \dots, r + 1\}^n$. -/
noncomputable def maxConv (n r : ℕ) (f g : (Fin n → ℕ) → ℝ) (z : Fin n → ℕ) : ℝ := by
  classical
  let pairs := (boxFinset n 1 ×ˢ boxFinset n r).filter (fun p ↦ p.1 + p.2 = z)
  exact if h : pairs.Nonempty then pairs.sup' h (fun p ↦ f p.1 * g p.2) else 0

lemma maxConv_def (n r : ℕ) (f g : (Fin n → ℕ) → ℝ) :
    maxConv n r f g = fun z ↦ by
      classical
      let pairs := (boxFinset n 1 ×ˢ boxFinset n r).filter (fun p ↦ p.1 + p.2 = z)
      exact if h : pairs.Nonempty then pairs.sup' h (fun p ↦ f p.1 * g p.2) else 0 := by rfl

lemma le_maxConv_of_add {n r : ℕ} {f g : (Fin n → ℕ) → ℝ} {x y z : Fin n → ℕ}
    (hx : x ∈ boxFinset n 1) (hy : y ∈ boxFinset n r) (hxy : x + y = z) :
    f x * g y ≤ maxConv n r f g z := by
  classical
  rw [maxConv_def]; dsimp only
  have hm : (x, y) ∈ (boxFinset n 1 ×ˢ boxFinset n r).filter (fun p ↦ p.1 + p.2 = z) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
  rw [dite_eq_left ⟨(x, y), hm⟩]; exact Finset.le_sup' (fun p ↦ f p.1 * g p.2) hm

lemma maxConv_le_of_forall {n r : ℕ} {f g : (Fin n → ℕ) → ℝ} {z : Fin n → ℕ} {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ x ∈ boxFinset n 1, ∀ y ∈ boxFinset n r, x + y = z → f x * g y ≤ C) :
    maxConv n r f g z ≤ C := by
  classical
  rw [maxConv_def]; dsimp only; split_ifs with h
  · exact Finset.sup'_le h _ fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_product] at hp; exact hC p.1 hp.1.1 p.2 hp.1.2 hp.2
  · exact hC0

lemma maxConv_nonneg {n r : ℕ} {f g : (Fin n → ℕ) → ℝ}
    (hf : ∀ x ∈ boxFinset n 1, 0 ≤ f x) (hg : ∀ y ∈ boxFinset n r, 0 ≤ g y)
    (z : Fin n → ℕ) : 0 ≤ maxConv n r f g z := by
  classical
  rw [maxConv_def]; dsimp only; split_ifs with h
  · obtain ⟨⟨x, y⟩, hp⟩ := h; rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hx, hy⟩
    exact (mul_nonneg (hf x hx) (hg y hy)).trans
      (Finset.le_sup' (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦ f p.1 * g p.2) hp)
  · exact le_rfl

lemma maxConv_indicator_box {n r : ℕ} {A B : Finset (Fin n → ℕ)}
    (hA : A ⊆ boxFinset n 1) (hB : B ⊆ boxFinset n r) (z : Fin n → ℕ) :
    maxConv n r (fun x ↦ if x ∈ A then (1 : ℝ) else 0)
        (fun y ↦ if y ∈ B then (1 : ℝ) else 0) z = if z ∈ A + B then 1 else 0 := by
  classical
  split_ifs with hz
  · rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    refine le_antisymm (maxConv_le_of_forall zero_le_one fun _ _ _ _ _ ↦ by
      split_ifs <;> norm_num) ?_
    simpa [hx, hy] using le_maxConv_of_add (f := fun x ↦ if x ∈ A then (1 : ℝ) else 0)
      (g := fun y ↦ if y ∈ B then (1 : ℝ) else 0) (hA hx) (hB hy) rfl
  · refine le_antisymm (maxConv_le_of_forall le_rfl fun x _ y _ hxy ↦ ?_)
      (maxConv_nonneg (fun _ _ ↦ by split_ifs <;> norm_num)
        (fun _ _ ↦ by split_ifs <;> norm_num) z)
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ B
    · exact (hz (Finset.mem_add.mpr ⟨x, hx, y, hy, hxy⟩)).elim
    all_goals simp [hx, hy]

private def sumMax1D (r : ℕ) (a b : ℕ → ℝ) : ℝ :=
  a 0 * b 0 + (∑ k ∈ Finset.range r, max (a 1 * b k) (a 0 * b (k + 1))) + a 1 * b r

private noncomputable def tailMax (r k : ℕ) (μ : ℝ) (f : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.Ico k r, max (μ * f j) (f (j + 1))) + μ * f r

private lemma geom_prefix_eq {k : ℕ} {μ : ℝ} {f : ℕ → ℝ} (hf : ∀ j < k, f (j + 1) = μ * f j) :
    ∀ j ≤ k, f j = f 0 * μ ^ j := fun j hj ↦ by
  induction j with
  | zero => simp
  | succ j ih => rw [hf j (by omega), ih (by omega), pow_succ']; ring

private lemma sumMax1D_swap (r : ℕ) (a b : ℕ → ℝ) :
    sumMax1D r (fun j ↦ a (1 - j)) (fun j ↦ b (r - j)) = sumMax1D r a b := by
  simp only [sumMax1D, Nat.sub_zero, Nat.sub_self, show 1 - 1 = 0 from rfl,
    mul_comm (a 1) (b r), mul_comm (a 0) (b 0)]
  rw [show ∑ k ∈ Finset.range r, max (a 0 * b (r - k)) (a 1 * b (r - (k + 1))) =
      ∑ k ∈ Finset.range r, max (a 1 * b k) (a 0 * b (k + 1)) by
    rw [← Finset.sum_range_reflect (fun k ↦ max (a 1 * b k) (a 0 * b (k + 1))) r]
    exact Finset.sum_congr rfl fun k hk ↦ by
      have := Finset.mem_range.mp hk
      rw [max_comm, show r - 1 - k + 1 = r - k by omega, show r - 1 - k = r - (k + 1) by omega]]
  ring

private lemma sumMax1D_geom_split {r k : ℕ} (hk : k + 1 ≤ r) (μ : ℝ) (f : ℕ → ℝ)
    (hf : ∀ j < k, f (j + 1) = μ * f j) :
    sumMax1D r (fun j ↦ if j = 0 then 1 else μ) f =
      (∑ j ∈ Finset.range (k + 1), f j) + max (μ * f k) (f (k + 1)) +
        tailMax r (k + 1) μ f := by
  simp only [sumMax1D, tailMax, one_ne_zero, ↓reduceIte, one_mul]
  have h1 : f 0 + ∑ j ∈ Finset.range k, max (μ * f j) (f (j + 1)) =
      ∑ j ∈ Finset.range (k + 1), f j := by
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [← hf j (Finset.mem_range.mp hj), max_self],
      Finset.sum_range_succ', add_comm]
  rw [Finset.range_eq_Ico (a := r), ← Finset.sum_Ico_consecutive
    (fun j ↦ max (μ * f j) (f (j + 1))) (Nat.zero_le (k + 1)) hk, ← Finset.range_eq_Ico,
    Finset.sum_range_succ]; linarith

private lemma tailMax_le {r k : ℕ} (hk : k + 1 ≤ r) {μ d : ℝ} (hd0 : 0 ≤ d)
    {b1 b0 : ℕ → ℝ} (hb : ∀ j, k + 2 ≤ j → b1 j = b0 j)
    (hμd : μ * b1 (k + 1) ≤ μ * b0 (k + 1) + d) :
    tailMax r (k + 1) μ b1 ≤ tailMax r (k + 1) μ b0 + d := by
  rcases eq_or_lt_of_le hk with h | h
  · simp [tailMax, ← h, hμd]
  · simp only [tailMax]
    rw [Finset.sum_eq_sum_Ico_succ_bot h, Finset.sum_eq_sum_Ico_succ_bot h,
      Finset.sum_congr rfl fun j hj ↦ by
        have := (Finset.mem_Ico.mp hj).1; rw [hb j this, hb (j + 1) (by omega)],
      hb (k + 2) le_rfl, hb r (by omega)]
    have hm : max (μ * b1 (k + 1)) (b0 (k + 2)) ≤ max (μ * b0 (k + 1)) (b0 (k + 2)) + d :=
      max_le (by linarith [le_max_left (μ * b0 (k + 1)) (b0 (k + 2))])
        (by linarith [le_max_right (μ * b0 (k + 1)) (b0 (k + 2))])
    linarith

private lemma geom_prefix_reduce {r : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    ∀ k ≤ r, ∀ b : ℕ → ℝ, (∀ j ≤ r, 0 ≤ b j) →
      ∃ b' : ℕ → ℝ, (∀ j ≤ r, 0 ≤ b' j) ∧
        (∑ j ∈ Finset.range (r + 1), b' j = ∑ j ∈ Finset.range (r + 1), b j) ∧
        (∀ j < k, b' (j + 1) = μ * b' j) ∧
        sumMax1D r (fun j ↦ if j = 0 then 1 else μ) b' ≤
          sumMax1D r (fun j ↦ if j = 0 then 1 else μ) b := by
  intro k; induction k with
  | zero => intro _ b hb; exact ⟨b, hb, rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _), le_rfl⟩
  | succ k ih =>
    intro hkr b hb
    obtain ⟨b0, hb0_nn, hb0_sum, hb0_geom, hb0_le⟩ := ih (Nat.le_of_succ_le hkr) b hb
    let S : ℝ := ∑ j ∈ Finset.range (k + 1), μ ^ j
    have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one <| by
      simpa [S] using Finset.single_le_sum (f := fun j ↦ μ ^ j)
        (fun j _ ↦ pow_nonneg hμ0 j) (Finset.mem_range.mpr (Nat.succ_pos k))
    have hS1_pos : 0 < S + μ ^ (k + 1) := add_pos_of_pos_of_nonneg hS_pos (pow_nonneg hμ0 _)
    let c : ℝ := (b0 0 * S + b0 (k + 1)) / (S + μ ^ (k + 1))
    have hc_eq : c * (S + μ ^ (k + 1)) = b0 0 * S + b0 (k + 1) := div_mul_cancel₀ _ hS1_pos.ne'
    have hc_nn : 0 ≤ c := by
      have := hb0_nn 0 (Nat.zero_le r); have := hb0_nn (k + 1) hkr; positivity
    let b1 : ℕ → ℝ := fun j ↦ if j ≤ k + 1 then c * μ ^ j else b0 j
    have hb1_nn : ∀ j ≤ r, 0 ≤ b1 j := fun j hj ↦ by
      dsimp only [b1]; split_ifs; exacts [mul_nonneg hc_nn (pow_nonneg hμ0 j), hb0_nn j hj]
    have hb1_geom : ∀ j < k + 1, b1 (j + 1) = μ * b1 j := fun j hj ↦ by
      dsimp only [b1]; rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
        pow_succ']; ring
    have hb1_gt : ∀ j, k + 2 ≤ j → b1 j = b0 j := fun j hj ↦ ite_eq_right_iff.mpr (by omega)
    have hsum0 : ∑ j ∈ Finset.range (k + 1), b0 j = b0 0 * S := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦
        geom_prefix_eq hb0_geom j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hsum1 : ∑ j ∈ Finset.range (k + 1), b1 j = c * S := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by
        have := Finset.mem_range.mp hj; simp [b1, show j ≤ k + 1 by omega]
    have hb1_k1 : b1 (k + 1) = c * μ ^ (k + 1) := by simp [b1]
    have hb1_sum : ∑ j ∈ Finset.range (r + 1), b1 j = ∑ j ∈ Finset.range (r + 1), b0 j := by
      have hsp (f : ℕ → ℝ) : ∑ j ∈ Finset.range (r + 1), f j = (∑ j ∈ Finset.range (k + 1), f j)
          + f (k + 1) + ∑ j ∈ Finset.Ico (k + 2) (r + 1), f j := by
        rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive f (Nat.zero_le (k + 2)) (by omega),
          ← Finset.range_eq_Ico, Finset.sum_range_succ]
      rw [hsp b1, hsp b0, hsum1, hb1_k1, hsum0,
        Finset.sum_congr rfl fun j hj ↦ hb1_gt j (Finset.mem_Ico.mp hj).1]; linarith
    have hstep_le : sumMax1D r (fun j ↦ if j = 0 then 1 else μ) b1 ≤
        sumMax1D r (fun j ↦ if j = 0 then 1 else μ) b0 := by
      have hμk : μ * b0 k = b0 0 * μ ^ (k + 1) := by
        rw [geom_prefix_eq hb0_geom k le_rfl, pow_succ']; ring
      rw [sumMax1D_geom_split hkr μ b1 (fun j hj ↦ hb1_geom j (by omega)),
        sumMax1D_geom_split hkr μ b0 hb0_geom, hsum1, hsum0,
        ← hb1_geom k (Nat.lt_succ_self k), max_self]
      rcases le_or_gt (μ * b0 k) (b0 (k + 1)) with hle | hlt
      · have hcb : b1 (k + 1) ≤ b0 (k + 1) := by
          have : b0 0 * S ≤ c * S := mul_le_mul_of_nonneg_right (by nlinarith) hS_pos.le
          linarith
        have := tailMax_le hkr le_rfl hb1_gt (by simpa using mul_le_mul_of_nonneg_left hcb hμ0)
        rw [max_eq_right hle]; linarith
      · have hle_c : c ≤ b0 0 := by nlinarith
        have hd0 : 0 ≤ b1 (k + 1) - b0 (k + 1) := by
          have : c * S ≤ b0 0 * S := mul_le_mul_of_nonneg_right hle_c hS_pos.le
          linarith
        have := tailMax_le hkr hd0 hb1_gt (μ := μ) (by linarith [mul_le_of_le_one_left hd0 hμ1])
        have : b1 (k + 1) ≤ μ * b0 k := by
          rw [hb1_k1, hμk]; exact mul_le_mul_of_nonneg_right hle_c (pow_nonneg hμ0 _)
        rw [max_eq_left hlt.le]; linarith
    exact ⟨b1, hb1_nn, hb1_sum.trans hb0_sum, hb1_geom, hstep_le.trans hb0_le⟩

private lemma one_dim_maxConv_ineq (r : ℕ) (a b : ℕ → ℝ)
    (ha : ∀ i ≤ 1, 0 ≤ a i) (hb : ∀ j ≤ r, 0 ≤ b j) :
    ((r + 2 : ℝ) / (2 * (r + 1 : ℝ))) * (a 0 + a 1) * (∑ j ∈ Finset.range (r + 1), b j) ≤
      sumMax1D r a b := by
  suffices h : ∀ a' b' : ℕ → ℝ, (∀ i ≤ 1, 0 ≤ a' i) → (∀ j ≤ r, 0 ≤ b' j) → a' 1 ≤ a' 0 →
      ((r + 2 : ℝ) / (2 * (r + 1 : ℝ))) * (a' 0 + a' 1) *
          (∑ j ∈ Finset.range (r + 1), b' j) ≤ sumMax1D r a' b' by
    rcases le_or_gt (a 1) (a 0) with hle | hlt
    · exact h a b ha hb hle
    · have hswap := h (fun j ↦ a (1 - j)) (fun j ↦ b (r - j)) (fun i hi ↦ ha (1 - i) (by omega))
        (fun j hj ↦ hb (r - j) (by omega)) (by simpa using hlt.le)
      have hb_sum : ∑ j ∈ Finset.range (r + 1), b (r - j) = ∑ j ∈ Finset.range (r + 1), b j :=
        (Finset.sum_congr rfl fun j hj ↦ by
          have := Finset.mem_range.mp hj; rw [show r - j = r + 1 - 1 - j by omega]).trans
          (Finset.sum_range_reflect b (r + 1))
      rwa [show a (1 - 0) + a (1 - 1) = a 0 + a 1 by ring, hb_sum, sumMax1D_swap] at hswap
  intro a' b' ha' hb' ha10
  rcases eq_or_lt_of_le (ha' 0 (by omega)) with ha0 | ha0_pos
  · have ha1 : a' 1 = 0 := le_antisymm (ha10.trans ha0.symm.le) (ha' 1 (by omega))
    simp only [sumMax1D, ← ha0, ha1, add_zero, mul_zero, zero_mul, zero_add]
    exact Finset.sum_nonneg fun k _ ↦ by simp
  · let μ : ℝ := a' 1 / a' 0
    have hμ0 : 0 ≤ μ := div_nonneg (ha' 1 (by omega)) ha0_pos.le
    have hμ1 : μ ≤ 1 := (div_le_one ha0_pos).mpr ha10
    obtain ⟨b1, hb1_nn, hb1_sum, hb1_geom, hb1_le⟩ := geom_prefix_reduce hμ0 hμ1 r le_rfl b' hb'
    have hb1_sum_eq :
        ∑ j ∈ Finset.range (r + 1), b1 j = b1 0 * ∑ j ∈ Finset.range (r + 1), μ ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦
        geom_prefix_eq hb1_geom j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hgeom_R : sumMax1D r (fun j ↦ if j = 0 then 1 else μ) b1 =
        b1 0 * ∑ z ∈ Finset.range (r + 2), μ ^ z := by
      simp only [sumMax1D, one_ne_zero, ↓reduceIte, one_mul]
      rw [Finset.sum_congr rfl fun k hk ↦ by
        have hkr := Finset.mem_range.mp hk
        rw [hb1_geom k hkr, max_self, geom_prefix_eq hb1_geom k hkr.le,
          show μ * (b1 0 * μ ^ k) = b1 0 * μ ^ (k + 1) by rw [pow_succ']; ring],
        geom_prefix_eq hb1_geom r le_rfl,
        show μ * (b1 0 * μ ^ r) = b1 0 * μ ^ (r + 1) by rw [pow_succ']; ring,
        Finset.sum_range_succ, Finset.sum_range_succ' (fun z ↦ μ ^ z) r,
        ← Finset.mul_sum, pow_zero]; ring
    have hgeom_ratio : ((r + 2 : ℝ) / (2 * (r + 1 : ℝ))) * (1 + μ) *
        (∑ j ∈ Finset.range (r + 1), μ ^ j) ≤ ∑ z ∈ Finset.range (r + 2), μ ^ z := by
      let S_mid : ℝ := ∑ k ∈ Finset.range r, μ ^ (k + 1)
      have hrev : ∑ k ∈ Finset.range r, μ ^ (r - k) = S_mid := (Finset.sum_congr rfl fun k hk ↦ by
        have := Finset.mem_range.mp hk; rw [show r - k = r - 1 - k + 1 by omega]).trans
        (Finset.sum_range_reflect (fun k ↦ μ ^ (k + 1)) r)
      have hpair : 2 * S_mid ≤ (r : ℝ) * (1 + μ ^ (r + 1)) := by
        rw [two_mul, show S_mid + S_mid = ∑ k ∈ Finset.range r, (μ ^ (k + 1) + μ ^ (r - k)) by
          rw [Finset.sum_add_distrib, hrev]]
        refine (Finset.sum_le_sum fun k hk ↦ ?_).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
        have hkr := Finset.mem_range.mp hk
        have := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hμ0 hμ1 (n := k + 1)))
          (sub_nonneg.mpr (pow_le_one₀ hμ0 hμ1 (n := r - k)))
        have hpow : μ ^ (k + 1) * μ ^ (r - k) = μ ^ (r + 1) := by
          rw [← pow_add, show k + 1 + (r - k) = r + 1 by omega]
        nlinarith
      have hS_r : ∑ j ∈ Finset.range (r + 1), μ ^ j = 1 + S_mid := by
        rw [Finset.sum_range_succ', pow_zero, add_comm]
      have hshift : μ * ∑ j ∈ Finset.range (r + 1), μ ^ j = S_mid + μ ^ (r + 1) := by
        rw [Finset.mul_sum]; simp_rw [← pow_succ']
        exact Finset.sum_range_succ (fun k ↦ μ ^ (k + 1)) r
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc,
        show (1 + μ) * ∑ j ∈ Finset.range (r + 1), μ ^ j = 1 + 2 * S_mid + μ ^ (r + 1) by
          rw [add_mul, one_mul, hshift, hS_r]; ring, Finset.sum_range_succ, hS_r]
      nlinarith
    have h1 : a' 1 = a' 0 * μ := by simp only [μ]; field_simp [ha0_pos.ne']
    have hR_scale :
        sumMax1D r a' b' = a' 0 * sumMax1D r (fun j ↦ if j = 0 then 1 else μ) b' := by
      simp only [sumMax1D, one_ne_zero, ↓reduceIte]
      rw [mul_add, mul_add, show a' 0 * ∑ k ∈ Finset.range r, max (μ * b' k) (1 * b' (k + 1)) =
          ∑ k ∈ Finset.range r, max (a' 1 * b' k) (a' 0 * b' (k + 1)) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
          rw [mul_max_of_nonneg _ _ ha0_pos.le, h1]; congr 1 <;> ring, h1]; ring
    rw [show a' 0 + a' 1 = a' 0 * (1 + μ) by rw [h1]; ring, hR_scale, ← hb1_sum, hb1_sum_eq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb1_le ha0_pos.le)
    rw [hgeom_R]
    nlinarith [mul_le_mul_of_nonneg_left hgeom_ratio
      (mul_nonneg ha0_pos.le (hb1_nn 0 (Nat.zero_le r)))]

private lemma boxFinset_zero (m : ℕ) : boxFinset 0 m = {Fin.elim0} := by
  ext x; simp only [Finset.mem_singleton]
  exact ⟨fun _ ↦ Subsingleton.elim x _, fun h ↦ h ▸ mem_boxFinset.mpr fun i ↦ i.elim0⟩

private lemma cons_mem_boxFinset_iff {n m u : ℕ} {x' : Fin n → ℕ} :
    Fin.cons u x' ∈ boxFinset (n + 1) m ↔ u ≤ m ∧ x' ∈ boxFinset n m := by
  simp [mem_boxFinset, Fin.forall_fin_succ]

private lemma cons_add_cons {n : ℕ} (u₁ u₂ : ℕ) (x' y' : Fin n → ℕ) :
    Fin.cons u₁ x' + Fin.cons u₂ y' = Fin.cons (α := fun _ ↦ ℕ) (u₁ + u₂) (x' + y') := by
  ext i; induction i using Fin.cases <;> simp

private lemma sum_boxFinset_succ {n : ℕ} (m : ℕ) (φ : (Fin (n + 1) → ℕ) → ℝ) :
    ∑ x ∈ boxFinset (n + 1) m, φ x =
      ∑ x' ∈ boxFinset n m, ∑ u ∈ Finset.range (m + 1), φ (Fin.cons u x') := by
  have hsum : ∑ x ∈ boxFinset (n + 1) m, φ x =
      ∑ p ∈ Finset.range (m + 1) ×ˢ boxFinset n m, φ (Fin.cons p.1 p.2) :=
    Finset.sum_nbij' (fun x ↦ (x 0, Fin.tail x)) (fun p ↦ Fin.cons p.1 p.2)
      (fun x hx ↦ Finset.mem_product.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (mem_boxFinset.mp hx 0)),
        mem_boxFinset.mpr fun i ↦ by simpa [Fin.tail] using mem_boxFinset.mp hx i.succ⟩)
      (fun p hp ↦ cons_mem_boxFinset_iff.mpr
        ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).1),
          (Finset.mem_product.mp hp).2⟩)
      (fun x _ ↦ Fin.cons_self_tail x) (fun _ _ ↦ by ext <;> simp)
      (fun x _ ↦ by simp [Fin.cons_self_tail])
  rw [hsum, Finset.sum_product_right]

/-- Multi-dimensional max-convolution inequality: the expectation of $f \circ g$ on
$\{0, \dots, r + 1\}^n$ is at least the product of the expectations of $f$ on $\{0, 1\}^n$
and $g$ on $\{0, \dots, r\}^n$. -/
theorem maxConv_expect_ge_mul (r n : ℕ) {f g : (Fin n → ℕ) → ℝ}
    (hf : ∀ x ∈ boxFinset n 1, 0 ≤ f x) (hg : ∀ y ∈ boxFinset n r, 0 ≤ g y) :
    (((2 : ℝ) ^ n)⁻¹ * ∑ x ∈ boxFinset n 1, f x) *
        ((((r + 1 : ℝ) ^ n)⁻¹) * ∑ y ∈ boxFinset n r, g y) ≤
      (((r + 2 : ℝ) ^ n)⁻¹) * ∑ z ∈ boxFinset n (r + 1), maxConv n r f g z := by
  induction n with
  | zero =>
    simp only [boxFinset_zero, Finset.sum_singleton, pow_zero, inv_one, one_mul]
    exact le_maxConv_of_add (by simp [boxFinset_zero]) (by simp [boxFinset_zero])
      (Subsingleton.elim _ _)
  | succ n ih =>
    let f' : (Fin n → ℕ) → ℝ := fun x' ↦ (2 : ℝ)⁻¹ * (f (Fin.cons 0 x') + f (Fin.cons 1 x'))
    let g' : (Fin n → ℕ) → ℝ := fun y' ↦
      ((r + 1 : ℝ))⁻¹ * ∑ v ∈ Finset.range (r + 1), g (Fin.cons v y')
    have hf' : ∀ x' ∈ boxFinset n 1, 0 ≤ f' x' := fun x' hx' ↦ mul_nonneg (by positivity)
      (add_nonneg (hf _ (cons_mem_boxFinset_iff.mpr ⟨by omega, hx'⟩))
        (hf _ (cons_mem_boxFinset_iff.mpr ⟨by omega, hx'⟩)))
    have hg' : ∀ y' ∈ boxFinset n r, 0 ≤ g' y' := fun y' hy' ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun v hv ↦ hg _ (cons_mem_boxFinset_iff.mpr
        ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hv), hy'⟩))
    have hEf : ((2 : ℝ) ^ (n + 1))⁻¹ * ∑ x ∈ boxFinset (n + 1) 1, f x =
        ((2 : ℝ) ^ n)⁻¹ * ∑ x' ∈ boxFinset n 1, f' x' := by
      rw [sum_boxFinset_succ, pow_succ, mul_inv, mul_assoc]; congr 1
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x' _ ↦ by simp [f', Finset.sum_range_succ]
    have hEg : (((r + 1 : ℝ) ^ (n + 1))⁻¹) * ∑ y ∈ boxFinset (n + 1) r, g y =
        (((r + 1 : ℝ) ^ n)⁻¹) * ∑ y' ∈ boxFinset n r, g' y' := by
      rw [sum_boxFinset_succ, pow_succ, mul_inv, mul_assoc]; congr 1; exact Finset.mul_sum _ _ _
    have hpt : ∀ z' ∈ boxFinset n (r + 1), maxConv n r f' g' z' ≤
        ((r + 2 : ℝ))⁻¹ * ∑ w ∈ Finset.range (r + 2), maxConv (n + 1) r f g (Fin.cons w z') :=
      fun z' _ ↦ maxConv_le_of_forall
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ maxConv_nonneg hf hg _))
        fun x' hx' y' hy' hxy' ↦ by
          have hx1 (u) (hu : u ≤ 1) := cons_mem_boxFinset_iff.mpr ⟨hu, hx'⟩
          have hyr (v) (hv : v ≤ r) := cons_mem_boxFinset_iff.mpr ⟨hv, hy'⟩
          have hmc (u v w : ℕ) (hu : u ≤ 1) (hv : v ≤ r) (hw : u + v = w) :
              f (Fin.cons u x') * g (Fin.cons v y') ≤ maxConv (n + 1) r f g (Fin.cons w z') :=
            le_maxConv_of_add (hx1 u hu) (hyr v hv) (by rw [cons_add_cons, hxy', hw])
          have h1d := one_dim_maxConv_ineq r (fun u ↦ f (Fin.cons u x'))
            (fun v ↦ g (Fin.cons v y')) (fun u hu ↦ hf _ (hx1 u hu)) (fun v hv ↦ hg _ (hyr v hv))
          have hrhs : sumMax1D r (fun u ↦ f (Fin.cons u x')) (fun v ↦ g (Fin.cons v y')) ≤
              ∑ w ∈ Finset.range (r + 2), maxConv (n + 1) r f g (Fin.cons w z') := by
            rw [show ∑ w ∈ Finset.range (r + 2), maxConv (n + 1) r f g (Fin.cons w z') =
                maxConv (n + 1) r f g (Fin.cons 0 z') +
                (∑ k ∈ Finset.range r, maxConv (n + 1) r f g (Fin.cons (k + 1) z')) +
                maxConv (n + 1) r f g (Fin.cons (r + 1) z') by
              rw [Finset.sum_range_succ, Finset.sum_range_succ']; ring, sumMax1D]
            refine add_le_add (add_le_add (hmc 0 0 0 (by omega) (by omega) rfl)
              (Finset.sum_le_sum fun k hk ↦ ?_)) (hmc 1 r (r + 1) (by omega) le_rfl (by omega))
            have hkr := Finset.mem_range.mp hk
            exact max_le (hmc 1 k (k + 1) (by omega) hkr.le (by omega))
              (hmc 0 (k + 1) (k + 1) (by omega) hkr (zero_add _))
          have hstep : f' x' * g' y' = ((r + 2 : ℝ))⁻¹ * (((r + 2 : ℝ) / (2 * (r + 1 : ℝ))) *
              (f (Fin.cons 0 x') + f (Fin.cons 1 x')) *
              ∑ v ∈ Finset.range (r + 1), g (Fin.cons v y')) := by dsimp only [f', g']; field_simp
          rw [hstep]; exact mul_le_mul_of_nonneg_left (h1d.trans hrhs) (by positivity)
    rw [hEf, hEg]
    refine (ih hf' hg').trans ?_
    rw [sum_boxFinset_succ, pow_succ, mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left (a := ((r + 2 : ℝ) ^ n)⁻¹)
      ((Finset.sum_le_sum hpt).trans_eq (Finset.mul_sum _ _ _).symm) (by positivity)

/-- Proposition (`Density of sums of two sets`): if $A \subseteq \{0, 1\}^n$ has density
$\alpha$ and $B \subseteq \{0, \dots, r\}^n$ has density $\beta$, then $A + B$ has density at
least $\alpha \beta$ inside $\{0, \dots, r + 1\}^n$. -/
theorem sumset_density_box_ge_mul (r n : ℕ) {A B : Finset (Fin n → ℕ)}
    (hA : A ⊆ boxFinset n 1) (hB : B ⊆ boxFinset n r) :
    ((A.card : ℝ) / (2 : ℝ) ^ n) * ((B.card : ℝ) / ((r + 1 : ℝ) ^ n)) ≤
      ((A + B).card : ℝ) / ((r + 2 : ℝ) ^ n) := by
  let f : (Fin n → ℕ) → ℝ := fun x ↦ if x ∈ A then 1 else 0
  let g : (Fin n → ℕ) → ℝ := fun y ↦ if y ∈ B then 1 else 0
  have hineq := maxConv_expect_ge_mul r n (f := f) (g := g)
    (fun _ _ ↦ by dsimp only [f]; split_ifs <;> norm_num)
    (fun _ _ ↦ by dsimp only [g]; split_ifs <;> norm_num)
  rw [show ∑ x ∈ boxFinset n 1, f x = (A.card : ℝ) by simp [f, Finset.inter_eq_right.mpr hA],
    show ∑ y ∈ boxFinset n r, g y = (B.card : ℝ) by simp [g, Finset.inter_eq_right.mpr hB],
    show ∑ z ∈ boxFinset n (r + 1), maxConv n r f g z = ((A + B).card : ℝ) by
      rw [Finset.sum_congr rfl fun z _ ↦ maxConv_indicator_box hA hB z]
      simp [Finset.inter_eq_right.mpr (add_subset_boxFinset hA hB)]] at hineq
  simpa only [div_eq_mul_inv, mul_comm] using hineq

private lemma map_cast_iterSumset_box {p n : ℕ} [NeZero p] (hp : 2 ≤ p)
    {Y : Finset (Fin n → ZMod p)} (hY : ∀ x ∈ Y, ∀ i : Fin n, x i = 0 ∨ x i = 1)
    {A : Finset (Fin n → ℕ)} (hA : A = Y.image (fun x i ↦ (x i).val)) :
    A ⊆ boxFinset n 1 ∧ A.card = Y.card ∧
      ∀ k, 1 ≤ k → k ≤ p - 1 →
        iterSumset k A ⊆ boxFinset n k ∧ (iterSumset k Y).card = (iterSumset k A).card := by
  have hval1 : (1 : ZMod p).val = 1 := ZMod.val_one'' (by omega)
  have hA_sub : A ⊆ boxFinset n 1 := fun x hx ↦ by
    rw [hA] at hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    rw [mem_boxFinset]; intro i; rcases hY y hy i with h | h <;> simp [h, hval1]
  have hA_card : A.card = Y.card := by
    rw [hA]; exact Finset.card_image_of_injective Y fun x y hxy ↦
      funext fun i ↦ ZMod.val_injective p (congrFun hxy i)
  have hA_img : A.image (fun x i ↦ (x i : ZMod p)) = Y := by rw [hA, Finset.image_image]; ext; simp
  have hsub : ∀ k, 1 ≤ k → iterSumset k A ⊆ boxFinset n k := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => rw [iterSumset_one]; exact hA_sub
    | succ m _ ih => rw [iterSumset_succ]; exact add_subset_boxFinset hA_sub ih
  have himg : ∀ k, 1 ≤ k → (iterSumset k A).image (fun x i ↦ (x i : ZMod p)) = iterSumset k Y :=
    fun k hk ↦ by
      induction k, hk using Nat.le_induction with
      | base => rw [iterSumset_one, iterSumset_one]; exact hA_img
      | succ m _ ih =>
        rw [iterSumset_succ, iterSumset_succ, ← ih, ← hA_img]
        ext z; simp only [Finset.mem_image, Finset.mem_add]; constructor
        · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
          exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, by ext i; simp⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
          exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by ext i; simp⟩
  refine ⟨hA_sub, hA_card, fun k hk1 hkp ↦ ⟨hsub k hk1, ?_⟩⟩
  rw [← himg k hk1]; refine Finset.card_image_of_injOn fun x hx y hy heq ↦ ?_
  have hx' := mem_boxFinset.mp (hsub k hk1 hx); have hy' := mem_boxFinset.mp (hsub k hk1 hy)
  ext i; have hi := congrArg (fun f : Fin n → ZMod p ↦ (f i).val) heq
  rwa [ZMod.val_natCast_of_lt (by have := hx' i; omega),
    ZMod.val_natCast_of_lt (by have := hy' i; omega)] at hi

/-- Iterating sumsets of a dense subset of $\{0, 1\}^n \subseteq \mathbb{F}_p^n$ ($p \ge 3$ prime):
if $Y \subseteq \{0, 1\}^n$ has density at least $\alpha \ge 0$ in $\{0, 1\}^n$, then $(p - 1) Y$
has uniform density at least $\alpha^{p - 1}$ in $\mathbb{F}_p^n$. -/
theorem uniform_density_iterSumset_bits_ge {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) {n : ℕ}
    {Y : Finset (Fin n → ZMod p)} (hY : ∀ x ∈ Y, ∀ i : Fin n, x i = 0 ∨ x i = 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ (Y.card : ℝ) / (2 : ℝ) ^ n) :
    α ^ (p - 1) ≤ pmfDensity (pmfUniform (Fin n → ZMod p)) (iterSumset (p - 1) Y) := by
  let A : Finset (Fin n → ℕ) := Y.image (fun x i ↦ (x i).val)
  obtain ⟨hA_sub, hA_card, hbox⟩ := map_cast_iterSumset_box (by omega) hY (A := A) rfl
  have hden : ∀ k, 1 ≤ k → k ≤ p - 1 →
      ((A.card : ℝ) / (2 : ℝ) ^ n) ^ k ≤ ((iterSumset k A).card : ℝ) / ((k + 1 : ℝ) ^ n) := by
    intro k hk hkp; induction k, hk using Nat.le_induction with
    | base => rw [iterSumset_one]; norm_num
    | succ m hm ih =>
      rw [iterSumset_succ, pow_succ']
      refine (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)).trans
        ((sumset_density_box_ge_mul m n hA_sub (hbox m hm (by omega)).1).trans_eq ?_)
      push_cast; rw [show (m : ℝ) + 1 + 1 = m + 2 by ring]
  have hp1 : 1 ≤ p - 1 := by omega
  refine (hA_card ▸ pow_le_pow_left₀ hα0 hα (p - 1)).trans ((hden (p - 1) hp1 le_rfl).trans_eq ?_)
  rw [pmfDensity_uniform, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow,
    (hbox (p - 1) hp1 le_rfl).2, show ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) by norm_cast; omega]

end BoxMaxConvolution

/-! ### Decomposing near-uniform distributions as a convolution with $\{0, 1\}$ -/

section ZeroOneConvolution

private lemma conv_zeroOne_altSign {p : ℕ} [NeZero p] (hp : 3 ≤ p) (hp_odd : Odd p) :
    let U : PMF (ZMod p) := pmfUniformFinset ({0, 1} : Finset (ZMod p)) (by simp)
    ∀ y : ZMod p,
      ∑ x : ZMod p, (U x).toReal * ((-1 : ℝ) ^ (y - x).val) = if y = 0 then 1 else 0 := by
  intro U y; have : Fact (1 < p) := ⟨by omega⟩; have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  have hsum : ∑ x : ZMod p, (U x).toReal * ((-1 : ℝ) ^ (y - x).val) =
      (2 : ℝ)⁻¹ * ((-1 : ℝ) ^ y.val + (-1 : ℝ) ^ (y - 1).val) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({0, 1} : Finset (ZMod p))) fun x _ hx ↦ by
        rw [pmfUniformFinset_toReal_of_notMem _ hx, zero_mul], Finset.sum_pair h01,
      pmfUniformFinset_toReal_of_mem _ (by simp), pmfUniformFinset_toReal_of_mem _ (by simp),
      Finset.card_pair h01, sub_zero]; push_cast; ring
  rw [hsum]; split_ifs with hy
  · subst hy
    have hneg1 : (-1 : ZMod p).val = p - 1 := by
      rw [← show ((p - 1 : ℕ) : ZMod p) = -1 by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one],
        ZMod.val_natCast_of_lt (by omega)]
    have hev : Even (p - 1) := by rcases hp_odd with ⟨k, rfl⟩; exact ⟨k, by omega⟩
    rw [ZMod.val_zero, pow_zero, zero_sub, hneg1, hev.neg_one_pow]; norm_num
  · have hy_pos : 1 ≤ y.val := Nat.one_le_iff_ne_zero.mpr fun h ↦ hy ((ZMod.val_eq_zero y).mp h)
    have hsub : (y - 1).val = y.val - 1 := by
      rw [← show ((y.val - 1 : ℕ) : ZMod p) = y - 1 by
        rw [Nat.cast_sub hy_pos, ZMod.natCast_zmod_val, Nat.cast_one],
        ZMod.val_natCast_of_lt (by have := ZMod.val_lt y; omega)]
    rw [hsub, show (-1 : ℝ) ^ y.val = (-1 : ℝ) ^ (y.val - 1) * (-1) by
      rw [← pow_succ, Nat.sub_add_cancel hy_pos]]; ring

/-- Lemma (`Writing a distribution as a convolution with 0,1 for F_p`): if $p \ge 3$ is odd,
$U = \mathrm{Unif}(\{0, 1\})$ on $\mathbb{Z}/p\mathbb{Z}$, and $D$ satisfies
$|D(x) - p^{-1}| \le p^{-2}$ for all $x \in \mathbb{Z}/p\mathbb{Z}$, then there exists a
probability distribution $E$ on $\mathbb{Z}/p\mathbb{Z}$ such that $D = U + E$. -/
theorem exists_pmfAdd_zeroOne_eq {p : ℕ} (hp : 3 ≤ p) (hp_odd : Odd p) (D : PMF (ZMod p))
    (hD : ∀ x : ZMod p, |(D x).toReal - (p : ℝ)⁻¹| ≤ ((p : ℝ) ^ 2)⁻¹) :
    ∃ E : PMF (ZMod p),
      D = pmfAdd (pmfUniformFinset ({0, 1} : Finset (ZMod p)) (by simp)) E := by
  have : NeZero p := ⟨by omega⟩
  let U : PMF (ZMod p) := pmfUniformFinset ({0, 1} : Finset (ZMod p)) (by simp)
  let f : ZMod p → ℝ := fun x ↦ (D x).toReal - (p : ℝ)⁻¹
  let g : ZMod p → ℝ := fun x ↦ ∑ z : ZMod p, f z * (-1 : ℝ) ^ (x - z).val
  have hp_pos : (0 : ℝ) < p := by positivity
  have hconv_g (x : ZMod p) : ∑ y : ZMod p, (U y).toReal * g (x - y) = f x := by
    simp only [g, Finset.mul_sum]; rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun z _ ↦ show ∑ y : ZMod p,
        (U y).toReal * (f z * (-1 : ℝ) ^ (x - y - z).val) = if x - z = 0 then f z else 0 by
      rw [Finset.sum_congr rfl fun y _ ↦ show (U y).toReal * (f z * (-1 : ℝ) ^ (x - y - z).val) =
          f z * ((U y).toReal * (-1 : ℝ) ^ (x - z - y).val) by
          rw [show x - y - z = x - z - y by ring]; ring,
        ← Finset.mul_sum, conv_zeroOne_altSign hp hp_odd]
      split_ifs <;> simp]; simp [sub_eq_zero]
  have hg_bound (x : ZMod p) : |g x| ≤ (p : ℝ)⁻¹ :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_congr rfl fun z _ ↦ by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]).trans_le <|
      (Finset.sum_le_sum fun z _ ↦ hD z).trans_eq <| by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; field_simp [hp_pos.ne']
  have hg_sum : ∑ x : ZMod p, g x = 0 := by
    have htot : ∑ x : ZMod p, ∑ y : ZMod p, (U y).toReal * g (x - y) = 0 := by
      simp_rw [hconv_g, f, Finset.sum_sub_distrib, sum_pmf_toReal_eq_one, Finset.sum_const,
        Finset.card_univ, ZMod.card, nsmul_eq_mul]; field_simp [hp_pos.ne']; ring
    have hshift (y : ZMod p) : ∑ x : ZMod p, g (x - y) = ∑ x : ZMod p, g x :=
      Equiv.sum_comp (Equiv.subRight y) g
    rw [Finset.sum_comm] at htot
    simp_rw [← Finset.mul_sum, hshift, ← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul] at htot
    exact htot
  have he_nn (x : ZMod p) : 0 ≤ g x + (p : ℝ)⁻¹ := by linarith [(abs_le.mp (hg_bound x)).1]
  have he_sum : ∑ x : ZMod p, (g x + (p : ℝ)⁻¹) = 1 := by
    simp only [Finset.sum_add_distrib, hg_sum, zero_add, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]; exact mul_inv_cancel₀ hp_pos.ne'
  let E : PMF (ZMod p) := PMF.ofFintype (fun x ↦ ENNReal.ofReal (g x + (p : ℝ)⁻¹)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ he_nn x, he_sum, ENNReal.ofReal_one])
  refine ⟨E, ?_⟩; ext x
  rw [← ENNReal.toReal_eq_toReal_iff' (D.apply_ne_top x) ((pmfAdd U E).apply_ne_top x),
    pmfAdd_toReal]
  simp_rw [show ∀ y : ZMod p, (E y).toReal = g y + (p : ℝ)⁻¹ from
    fun y ↦ ENNReal.toReal_ofReal (he_nn y), mul_add, Finset.sum_add_distrib, hconv_g,
    ← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul]; dsimp only [f]; ring

end ZeroOneConvolution

/-! ### Fourier inversion and mixing of distributions in $\mathbb{F}_p$ -/

section Mixing

/-- The Fourier coefficient $\widehat{D}(r) = \mathbb{E}_{y \sim D} \chi_r(y)$ of a distribution
$D$ on $\mathbb{Z}/p\mathbb{Z}$. -/
noncomputable def pmfFourierCoeff (p : ℕ) [NeZero p] (D : PMF (ZMod p)) (r : ZMod p) : ℂ :=
  ∑ y : ZMod p, ((D y).toReal : ℂ) * charOf p r y

lemma pmfFourierCoeff_def (p : ℕ) [NeZero p] (D : PMF (ZMod p)) (r : ZMod p) :
    pmfFourierCoeff p D r = ∑ y : ZMod p, ((D y).toReal : ℂ) * charOf p r y := by rfl

@[simp] lemma pmfFourierCoeff_zero {p : ℕ} [NeZero p] (D : PMF (ZMod p)) :
    pmfFourierCoeff p D 0 = 1 := by
  rw [pmfFourierCoeff_def]
  simp_rw [charOf_zero_left, one_apply, mul_one, ← Complex.ofReal_sum,
    sum_pmf_toReal_eq_one, Complex.ofReal_one]

/-- Multiplicativity of Fourier coefficients under convolution:
$\widehat{D_1 + D_2}(r) = \widehat{D_1}(r)\,\widehat{D_2}(r)$. -/
theorem pmfFourierCoeff_pmfAdd {p : ℕ} [NeZero p] (D₁ D₂ : PMF (ZMod p)) (r : ZMod p) :
    pmfFourierCoeff p (pmfAdd D₁ D₂) r = pmfFourierCoeff p D₁ r * pmfFourierCoeff p D₂ r := by
  simp_rw [pmfFourierCoeff_def, pmfAdd_toReal, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul]; rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun y _ ↦ show
      ∑ x : ZMod p, ((D₁ y).toReal : ℂ) * ((D₂ (x - y)).toReal : ℂ) * charOf p r x =
        ((D₁ y).toReal : ℂ) * charOf p r y * ∑ z : ZMod p, ((D₂ z).toReal : ℂ) * charOf p r z by
    rw [Finset.sum_congr rfl fun x _ ↦ show
        ((D₁ y).toReal : ℂ) * ((D₂ (x - y)).toReal : ℂ) * charOf p r x =
          ((D₁ y).toReal : ℂ) * charOf p r y *
            (((D₂ (x - y)).toReal : ℂ) * charOf p r (x - y)) by
        rw [show charOf p r x = charOf p r y * charOf p r (x - y) by
          rw [← AddChar.map_add_eq_mul]; congr 1; ring]; ring, ← Finset.mul_sum]
    exact congrArg _ (Equiv.sum_comp (Equiv.subRight y)
      (fun z ↦ ((D₂ z).toReal : ℂ) * charOf p r z)), ← Finset.sum_mul]

/-- Fourier coefficients of $m$-fold self-convolution: $\widehat{m D}(r) = (\widehat{D}(r))^m$. -/
theorem pmfFourierCoeff_pmfNsmul {p : ℕ} [NeZero p] (m : ℕ) (D : PMF (ZMod p)) (r : ZMod p) :
    pmfFourierCoeff p (pmfNsmul m D) r = (pmfFourierCoeff p D r) ^ m := by
  induction m with
  | zero =>
    rw [pmfNsmul_zero, pmfFourierCoeff_def, pow_zero, Finset.sum_eq_single 0]
    exacts [by simp, fun y _ hy ↦ by simp [PMF.pure_apply, hy],
      fun h ↦ (h (Finset.mem_univ 0)).elim]
  | succ m ih => rw [pmfNsmul_succ, pmfFourierCoeff_pmfAdd, ih, pow_succ']

/-- Fourier inversion formula on $\mathbb{Z}/p\mathbb{Z}$ for probability distributions:
$D(x) = p^{-1} \sum_{r \in \mathbb{Z}/p\mathbb{Z}} \widehat{D}(r)\,\chi_r(-x)$. -/
theorem pmf_toReal_eq_fourier_inv {p : ℕ} [NeZero p] (D : PMF (ZMod p)) (x : ZMod p) :
    ((D x).toReal : ℂ) =
      (p : ℂ)⁻¹ * ∑ r : ZMod p, pmfFourierCoeff p D r * charOf p r (-x) := by
  simp_rw [pmfFourierCoeff_def, Finset.sum_mul]; rw [Finset.sum_comm]
  have hterm (y : ZMod p) :
      ∑ r : ZMod p, ((D y).toReal : ℂ) * charOf p r y * charOf p r (-x) =
        if y = x then (p : ℂ) * ((D x).toReal : ℂ) else 0 := by
    rw [Finset.sum_congr rfl fun r _ ↦ show
        ((D y).toReal : ℂ) * charOf p r y * charOf p r (-x) =
          ((D y).toReal : ℂ) * charOf p (y - x) r by
        rw [mul_assoc, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg,
          show charOf p r (y - x) = charOf p (y - x) r by simp [charOf_apply, mul_comm]],
      ← Finset.mul_sum, sum_charOf_eq_ite]
    split_ifs with h1 h2 h2
    · rw [sub_eq_zero.mp h1]; ring
    · exact absurd (sub_eq_zero.mp h1) h2
    · exact absurd (sub_eq_zero.mpr h2) h1
    · simp
  rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ x) h)]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  field_simp [hp0]

/-- Lemma (`Mixing of distributions in F_p`): for prime $p \ge 3$, $c > 0$, distribution $D$ on
$\mathbb{Z}/p\mathbb{Z}$ with $\max_x D(x) \le 1 - c$, and $M \ge 2 p^2 \log p / (c \pi^2)$,
the $M$-fold convolution $M D$ satisfies $|(M D)(x) - p^{-1}| \le p^{-2}$ for all
$x \in \mathbb{Z}/p\mathbb{Z}$. -/
theorem norm_pmfNsmul_sub_inv_le {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) {c : ℝ} (hc : 0 < c)
    (D : PMF (ZMod p)) (hD : ∀ x : ZMod p, (D x).toReal ≤ 1 - c) {M : ℕ}
    (hM : 2 * (p : ℝ) ^ 2 * Real.log p / (c * Real.pi ^ 2) ≤ M) (x : ZMod p) :
    |(pmfNsmul M D x).toReal - (p : ℝ)⁻¹| ≤ ((p : ℝ) ^ 2)⁻¹ := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hdiff : (((pmfNsmul M D x).toReal - (p : ℝ)⁻¹ : ℝ) : ℂ) = (p : ℂ)⁻¹ *
      ∑ r ∈ Finset.univ.erase 0, (pmfFourierCoeff p D r) ^ M * charOf p r (-x) := by
    rw [Complex.ofReal_sub, pmf_toReal_eq_fourier_inv (pmfNsmul M D) x]
    simp_rw [pmfFourierCoeff_pmfNsmul]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)),
      pmfFourierCoeff_zero, one_pow, charOf_zero_left, one_apply, mul_one, mul_add]; simp
  have hsum_le : ‖∑ r ∈ Finset.univ.erase 0, (pmfFourierCoeff p D r) ^ M * charOf p r (-x)‖ ≤
      (p : ℝ) * Real.exp (-c * Real.pi ^ 2 * (M : ℝ) / (p : ℝ) ^ 2) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun _ : ZMod p ↦ Real.exp (-c * Real.pi ^ 2 * (M : ℝ) / (p : ℝ) ^ 2))
      fun r hr ↦ ?_).trans ?_)
    · rw [norm_mul, norm_charOf, mul_one, norm_pow]
      have hchar := norm_expect_charOf_le_exp hp hc D hD (Finset.mem_erase.mp hr).1
      rw [← pmfFourierCoeff_def] at hchar
      exact (pow_le_pow_left₀ (norm_nonneg _) hchar M).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le p 1) (Real.exp_pos _).le
  have hexp_le : Real.exp (-c * Real.pi ^ 2 * (M : ℝ) / (p : ℝ) ^ 2) ≤ ((p : ℝ) ^ 2)⁻¹ := by
    have hmul := (div_le_iff₀ (by positivity : 0 < c * Real.pi ^ 2)).mp hM
    have hpow_le : 2 * Real.log p ≤ c * Real.pi ^ 2 * (M : ℝ) / (p : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h1 : Real.exp (-c * Real.pi ^ 2 * (M : ℝ) / (p : ℝ) ^ 2) ≤
        Real.exp (-(((2 : ℕ) : ℝ) * Real.log p)) := Real.exp_le_exp.mpr (by
      rw [show -c * Real.pi ^ 2 * (M : ℝ) / (p : ℝ) ^ 2 =
        -(c * Real.pi ^ 2 * (M : ℝ) / (p : ℝ) ^ 2) by ring]; norm_num; exact hpow_le)
    exact h1.trans_eq (by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp_pos])
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff, norm_mul, norm_inv, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (hsum_le.trans (mul_le_mul_of_nonneg_left hexp_le
    hp_pos.le)) (by positivity)).trans_eq (by field_simp [hp_pos.ne'])

end Mixing

/-! ### Dense sumsets for distributions on $\mathbb{F}_p$ -/

section DenseSumsets

lemma iterSumset_add {G : Type*} [AddCommMonoid G] [DecidableEq G] (a b : ℕ) (A : Finset G) :
    iterSumset (a + b) A = iterSumset a A + iterSumset b A := by
  induction a with
  | zero => ext x; simp [iterSumset_zero, Finset.mem_add]
  | succ a ih => rw [Nat.succ_add, iterSumset_succ, iterSumset_succ, ih, add_assoc]

lemma iterSumset_mul {G : Type*} [AddCommMonoid G] [DecidableEq G] (a b : ℕ) (A : Finset G) :
    iterSumset (a * b) A = iterSumset a (iterSumset b A) := by
  induction a with
  | zero => simp [iterSumset_zero]
  | succ a ih => rw [Nat.succ_mul, add_comm (a * b) b, iterSumset_add, iterSumset_succ, ih]

/-- Integer mixing threshold $\lceil 2 p^2 \log p / (c \pi^2) \rceil$ from Lemma
`Mixing of distributions in F_p`. -/
noncomputable def mixingSteps (p : ℕ) (c : ℝ) : ℕ :=
  Nat.ceil (2 * (p : ℝ) ^ 2 * Real.log p / (c * Real.pi ^ 2))

lemma mixingSteps_def (p : ℕ) (c : ℝ) :
    mixingSteps p c = Nat.ceil (2 * (p : ℝ) ^ 2 * Real.log p / (c * Real.pi ^ 2)) := by rfl

lemma le_mixingSteps (p : ℕ) (c : ℝ) :
    2 * (p : ℝ) ^ 2 * Real.log p / (c * Real.pi ^ 2) ≤ mixingSteps p c := Nat.le_ceil _

lemma one_le_mixingSteps {p : ℕ} (hp : 2 ≤ p) {c : ℝ} (hc : 0 < c) : 1 ≤ mixingSteps p c := by
  have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  exact Nat.ceil_pos.mpr (by positivity)

private lemma iterSumset_image_add_nsmul_subset {G : Type*} [AddCommGroup G] [DecidableEq G]
    (k : ℕ) {Y B : Finset G} {z : G} (hYB : ∀ y ∈ Y, y + z ∈ B) :
    (iterSumset k Y).image (· + k • z) ⊆ iterSumset k B := by
  induction k with
  | zero => intro w hw; rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩; simp_all
  | succ k ih =>
    intro w hw; rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
    rw [iterSumset_succ] at hy ⊢; rcases Finset.mem_add.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rw [succ_nsmul, show y₁ + y₂ + (k • z + z) = (y₁ + z) + (y₂ + k • z) by abel]
    exact Finset.add_mem_add (hYB y₁ hy₁) (ih (Finset.mem_image_of_mem _ hy₂))

private lemma pmfPow_zeroOne_toReal {p : ℕ} [NeZero p] (hp : 2 ≤ p) (n : ℕ)
    (y : Fin n → ZMod p) :
    (pmfPow n (pmfUniformFinset ({0, 1} : Finset (ZMod p)) (by simp)) y).toReal =
      if ∀ i : Fin n, y i = 0 ∨ y i = 1 then ((2 : ℝ) ^ n)⁻¹ else 0 := by
  have : Fact (1 < p) := ⟨by omega⟩
  have hcard : ({0, 1} : Finset (ZMod p)).card = 2 := Finset.card_pair zero_ne_one
  rw [pmfPow_toReal]; split_ifs with hy
  · have hterm (i : Fin n) :
        (pmfUniformFinset ({0, 1} : Finset (ZMod p)) (by simp) (y i)).toReal = (2 : ℝ)⁻¹ := by
      rw [pmfUniformFinset_toReal_of_mem _ (by simp [hy i]), hcard]; norm_num
    simp [hterm]
  · push Not at hy; obtain ⟨i, hi0, hi1⟩ := hy
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (pmfUniformFinset_toReal_of_notMem _ (by simp [hi0, hi1]))

/-- Proposition (`Dense sumsets for distributions on F_p`): for prime $p \ge 3$, $c > 0$,
$M \ge 2 p^2 \log p / (c \pi^2)$, distribution $D$ on $\mathbb{Z}/p\mathbb{Z}$ with
$\max_x D(x) \le 1 - c$, and $A \subseteq (\mathbb{Z}/p\mathbb{Z})^n$ of $D^n$-density at least
$\varepsilon \ge 0$, the iterated sumset $(p - 1) M A$ has uniform density at least
$\varepsilon^{(p - 1) M}$ in $(\mathbb{Z}/p\mathbb{Z})^n$. -/
theorem dense_sumset_of_pmfPow {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) {c : ℝ} (hc : 0 < c)
    {M : ℕ} (hM : 2 * (p : ℝ) ^ 2 * Real.log p / (c * Real.pi ^ 2) ≤ M)
    (D : PMF (ZMod p)) (hD : ∀ x : ZMod p, (D x).toReal ≤ 1 - c)
    {n : ℕ} (A : Finset (Fin n → ZMod p)) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ pmfDensity (pmfPow n D) A) :
    ε ^ ((p - 1) * M) ≤
      pmfDensity (pmfUniform (Fin n → ZMod p)) (iterSumset ((p - 1) * M) A) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  let U : PMF (ZMod p) := pmfUniformFinset ({0, 1} : Finset (ZMod p)) (by simp)
  obtain ⟨E, hUE⟩ := exists_pmfAdd_zeroOne_eq hp hp_odd (pmfNsmul M D)
    (norm_pmfNsmul_sub_inv_le hp hc D hD hM)
  let B : Finset (Fin n → ZMod p) := iterSumset M A
  have hB_den : ε ^ M ≤ pmfDensity (pmfPow n (pmfNsmul M D)) B :=
    (pow_le_pow_left₀ hε0 hε M).trans <| by
      rw [pmfPow_nsmul]; exact pmfDensity_nsmul_ge_pow (pmfPow n D) A M
  rw [hUE, pmfPow_add, pmfAdd_comm] at hB_den
  let shiftDen : (Fin n → ZMod p) → ℝ := fun z ↦ pmfDensity (pmfPow n U) (B.image (· - z))
  have havg : pmfDensity (pmfAdd (pmfPow n E) (pmfPow n U)) B =
      ∑ z : Fin n → ZMod p, (pmfPow n E z).toReal * shiftDen z := by
    simp only [pmfDensity_def, pmfAdd_toReal]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [shiftDen, pmfDensity_def, Finset.mul_sum]; symm
    exact Finset.sum_nbij' (fun y ↦ y + z) (fun x ↦ x - z)
      (fun y hy ↦ by rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; simpa using hx)
      (fun x hx ↦ Finset.mem_image_of_mem _ hx)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  obtain ⟨z, _, hz_max⟩ := Finset.univ.exists_max_image shiftDen Finset.univ_nonempty
  have hshift_ge : ε ^ M ≤ shiftDen z := hB_den.trans <| by
    rw [havg]
    exact (Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hz_max w (Finset.mem_univ w))
      ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul])
  let Y : Finset (Fin n → ZMod p) :=
    (B.image (· - z)).filter (fun y ↦ ∀ i : Fin n, y i = 0 ∨ y i = 1)
  have hU_pow : ∀ y : Fin n → ZMod p, (pmfPow n U y).toReal =
      if ∀ i : Fin n, y i = 0 ∨ y i = 1 then ((2 : ℝ) ^ n)⁻¹ else 0 :=
    pmfPow_zeroOne_toReal (by omega) n
  have hY_den : shiftDen z = (Y.card : ℝ) / (2 : ℝ) ^ n := by
    simp only [shiftDen, pmfDensity_def, hU_pow, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_comm, Y]
  have hbits := uniform_density_iterSumset_bits_ge hp (fun _ hy ↦ (Finset.mem_filter.mp hy).2)
    (pow_nonneg hε0 M) (hY_den ▸ hshift_ge)
  rw [← pow_mul, mul_comm M (p - 1)] at hbits
  refine hbits.trans ?_
  have hsub : (iterSumset (p - 1) Y).image (· + (p - 1) • z) ⊆ iterSumset (p - 1) B :=
    iterSumset_image_add_nsmul_subset (p - 1) fun y hy ↦ by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hy).1 with ⟨b, hb, rfl⟩; simpa using hb
  rw [pmfDensity_uniform, pmfDensity_uniform]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  rw [← Finset.card_image_of_injective _ (fun _ _ h ↦ add_right_cancel h), iterSumset_mul]
  exact Finset.card_le_card hsub

end DenseSumsets

end Papers.arxiv_2209_04932
