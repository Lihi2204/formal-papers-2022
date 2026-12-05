module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "On The Memory Complexity of Uniformity Testing", arXiv:2206.09395 (v1),
   https://arxiv.org/abs/2206.09395. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2206_09395.StationaryLowerBound

/-!
# Generalized Paninski Prior, Abel Limit, and Unconditional O'Cinneide Cesàro Bound

This module establishes the generalized Paninski prior `genPaninskiDist` on arbitrary (even or odd)
alphabet sizes $n$ and extends O'Cinneide's entrywise stationary ratio bound to the Cesàro limit
distribution `T.cesaroLimitDist` of **every** (irreducible or reducible, aperiodic or periodic)
finite-state uniformity tester `T` under standard Lean axioms, by restricting to the subchain
reachable from `T.sInit` under $\mathbf{P}(u)$ and passing $\gamma$-reset perturbations to the
$\gamma \to 0^+$ Abel limit.

## Main declarations

- `Papers.«arxiv-2206.09395».genPaninskiDist`,
  `Papers.«arxiv-2206.09395».isProbDist_genPaninskiDist`,
  `Papers.«arxiv-2206.09395».tvDistVec_genPaninskiDist_uniformDist`,
  `Papers.«arxiv-2206.09395».genPaninskiDist_bounds_uniformDist`: generalized Paninski distribution
  on $\mathrm{Fin}\,n$ and its total variation and entrywise ratio properties.
- `Papers.«arxiv-2206.09395».cesaroLimitDist_genPaninskiDist_ratio_le`: unconditional two-sided
  O'Cinneide ratio bound on `T.cesaroLimitDist` for all $S$-state testers.

## Source correspondence

Source file: `uniformity.tex` (`arXiv:2206.09395v1`):
- Sections 3.2, 5.1, and 5.3 (lines 140–145, 288–306, 348–389): `genPaninskiDist`,
  `cesaroLimitDist_genPaninskiDist_ratio_le`.
-/

public section

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2206_09395

/-- Generalized Paninski alternative distribution on $\mathrm{Fin}\,n$ for arbitrary (even or odd)
$n$, pairing $(2k, 2k + 1)$ with masses $(1 - c) / n$ and $(1 + c) / n$ for $2k + 1 < n$ and
assigning $1 / n$ to the unpaired last element when $n$ is odd. -/
noncomputable def genPaninskiDist (n : ℕ) (c : ℝ) : Fin n → ℝ := fun i ↦
  if 2 * (i.1 / 2) + 1 < n then
    if i.1 % 2 = 0 then (1 - c) / (n : ℝ) else (1 + c) / (n : ℝ)
  else 1 / (n : ℝ)

/-- Unfolding formula for `genPaninskiDist`. -/
theorem genPaninskiDist_def (n : ℕ) (c : ℝ) :
    genPaninskiDist n c = fun i : Fin n ↦
      if 2 * (i.1 / 2) + 1 < n then
        if i.1 % 2 = 0 then (1 - c) / (n : ℝ) else (1 + c) / (n : ℝ)
      else 1 / (n : ℝ) := by rfl

/-- Pointwise evaluation of `genPaninskiDist`. -/
theorem genPaninskiDist_apply (n : ℕ) (c : ℝ) (i : Fin n) :
    genPaninskiDist n c i =
      if 2 * (i.1 / 2) + 1 < n then
        if i.1 % 2 = 0 then (1 - c) / (n : ℝ) else (1 + c) / (n : ℝ)
      else 1 / (n : ℝ) := by rfl

private def paninskiSign (n : ℕ) (i : Fin n) : ℝ :=
  if 2 * (i.1 / 2) + 1 < n then (if i.1 % 2 = 0 then -1 else 1) else 0

private def paninskiPairSwapNat (n k : ℕ) : ℕ :=
  if 2 * (k / 2) + 1 < n then (if k % 2 = 0 then k + 1 else k - 1) else k

private def paninskiPairSwap (n : ℕ) (i : Fin n) : Fin n :=
  ⟨paninskiPairSwapNat n i.1, by dsimp [paninskiPairSwapNat]; split_ifs <;> omega⟩

private lemma paninskiPairSwap_involutive (n : ℕ) :
    Function.Involutive (paninskiPairSwap n) := fun i ↦ by
  ext; dsimp [paninskiPairSwap, paninskiPairSwapNat]; split_ifs <;> omega

private lemma paninskiSign_pairSwap (n : ℕ) (i : Fin n) :
    paninskiSign n (paninskiPairSwap n i) = -paninskiSign n i := by
  dsimp [paninskiSign, paninskiPairSwap, paninskiPairSwapNat]
  by_cases h1 : 2 * (i.1 / 2) + 1 < n
  · by_cases h2 : i.1 % 2 = 0
    · have hdiv : (i.1 + 1) / 2 = i.1 / 2 := by omega
      have hmod : (i.1 + 1) % 2 ≠ 0 := by omega
      simp [h1, h2, hdiv, hmod]
    · have hdiv : (i.1 - 1) / 2 = i.1 / 2 := by omega
      have hmod : (i.1 - 1) % 2 = 0 := by omega
      simp [h1, h2, hdiv, hmod]
  · simp [h1]

private lemma sum_paninskiSign_eq_zero (n : ℕ) : ∑ i : Fin n, paninskiSign n i = 0 := by
  have hsum :=
    Function.Bijective.sum_comp (paninskiPairSwap_involutive n).bijective (paninskiSign n)
  simp_rw [paninskiSign_pairSwap, Finset.sum_neg_distrib] at hsum; linarith

private lemma genPaninskiDist_eq_add_sign (n : ℕ) (c : ℝ) (i : Fin n) :
    genPaninskiDist n c i = (1 + c * paninskiSign n i) / (n : ℝ) := by
  rw [genPaninskiDist_apply]; dsimp [paninskiSign]; split_ifs <;> ring

/-- For $n \neq 0$ and $c \in [0, 1]$, `genPaninskiDist n c` is a probability distribution on
$\mathrm{Fin}\,n$. -/
theorem isProbDist_genPaninskiDist (n : ℕ) [NeZero n] {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IsProbDist (genPaninskiDist n c) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [isProbDist_iff]; refine ⟨fun i ↦ ?_, ?_⟩
  · rw [genPaninskiDist_apply]
    have h1 : 0 ≤ 1 - c := by linarith
    have h2 : 0 ≤ 1 + c := by linarith
    split_ifs <;> positivity
  · simp_rw [genPaninskiDist_eq_add_sign, add_div, Finset.sum_add_distrib, ← Finset.sum_div,
      ← Finset.mul_sum, sum_paninskiSign_eq_zero, mul_zero, zero_div, add_zero]
    simp [hn]

/-- For $n \neq 0$ and $c \ge 0$,
`tvDistVec (genPaninskiDist n c) (uniformDist n) = (n / 2 : ℕ) * c / n`. -/
theorem tvDistVec_genPaninskiDist_uniformDist (n : ℕ) [NeZero n] {c : ℝ} (hc : 0 ≤ c) :
    tvDistVec (genPaninskiDist n c) (uniformDist n) = ((n / 2 : ℕ) : ℝ) * c / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [tvDistVec_apply]
  have hterm (i : Fin n) : |genPaninskiDist n c i - uniformDist n i| =
      if i.1 < 2 * (n / 2) then c / (n : ℝ) else 0 := by
    rw [genPaninskiDist_eq_add_sign, uniformDist_apply,
      show (1 + c * paninskiSign n i) / (n : ℝ) - 1 / (n : ℝ) =
        (c * paninskiSign n i) / (n : ℝ) by ring,
      abs_div, abs_mul, abs_of_nonneg hc, abs_of_pos hn_pos]
    have hiff : 2 * (i.1 / 2) + 1 < n ↔ i.1 < 2 * (n / 2) := by omega
    dsimp [paninskiSign]
    by_cases hlt : i.1 < 2 * (n / 2)
    · simp only [hiff.mpr hlt, hlt, ↓reduceIte]; split_ifs <;> simp
    · simp [mt hiff.mp hlt, hlt]
  simp_rw [hterm, ← Finset.sum_filter]
  have hcard : (Finset.univ.filter (fun i : Fin n ↦ i.1 < 2 * (n / 2))).card = 2 * (n / 2) := by
    let emb : Fin (2 * (n / 2)) ↪ Fin n := Fin.castLEEmb (by omega)
    have hmap : Finset.univ.map emb = Finset.univ.filter (fun i : Fin n ↦ i.1 < 2 * (n / 2)) := by
      ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, emb,
        Fin.castLEEmb_apply]
      exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.2, fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩⟩
    rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring

/-- Entrywise comparison between `genPaninskiDist n c` and `uniformDist n` for $c \in [0, 1)$. -/
theorem genPaninskiDist_bounds_uniformDist (n : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (i : Fin n) :
    (1 - c) * uniformDist n i ≤ genPaninskiDist n c i ∧
      genPaninskiDist n c i ≤ (1 / (1 - c)) * uniformDist n i ∧
      uniformDist n i ≤ (1 / (1 - c)) * genPaninskiDist n c i := by
  have h1m : 0 < 1 - c := by linarith
  have hs : -1 ≤ paninskiSign n i ∧ paninskiSign n i ≤ 1 := by
    dsimp [paninskiSign]; split_ifs <;> norm_num
  have hlow : (1 - c) * uniformDist n i ≤ genPaninskiDist n c i := by
    rw [genPaninskiDist_eq_add_sign, uniformDist_apply, mul_one_div]
    exact div_le_div_of_nonneg_right (by nlinarith [hs.1]) (Nat.cast_nonneg n)
  have hhigh : genPaninskiDist n c i ≤ (1 / (1 - c)) * uniformDist n i := by
    rw [genPaninskiDist_eq_add_sign, uniformDist_apply, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have h1c : 1 + c ≤ 1 / (1 - c) := by rw [le_div_iff₀ h1m]; nlinarith [sq_nonneg c]
    nlinarith [hs.2]
  exact ⟨hlow, hhigh, by rw [one_div_mul_eq_div, le_div_iff₀' h1m]; exact hlow⟩

private lemma inducedMatrix_le_mul_of_le {S n : ℕ} (T : RandUniformityTester S n)
    {p q : Fin n → ℝ} {M : ℝ} (h : ∀ x : Fin n, p x ≤ M * q x) (a b : Fin S) :
    T.inducedMatrix p a b ≤ M * T.inducedMatrix q a b := by
  simp only [RandUniformityTester.inducedMatrix_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← mul_assoc, mul_comm M, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x) (T.transProb_nonneg a b x)

private lemma inducedMatrix_genPaninskiDist_bounds {S n : ℕ}
    (T : RandUniformityTester S n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (a b : Fin S) :
    (1 - c) * T.inducedMatrix (uniformDist n) a b ≤ T.inducedMatrix (genPaninskiDist n c) a b ∧
      T.inducedMatrix (genPaninskiDist n c) a b ≤
        (1 / (1 - c)) * T.inducedMatrix (uniformDist n) a b ∧
      T.inducedMatrix (uniformDist n) a b ≤
        (1 / (1 - c)) * T.inducedMatrix (genPaninskiDist n c) a b := by
  have h1m : 0 < 1 - c := by linarith
  have h3 := inducedMatrix_le_mul_of_le T
    (fun x ↦ (genPaninskiDist_bounds_uniformDist n hc0 hc1 x).2.2) a b
  refine ⟨?_,
    inducedMatrix_le_mul_of_le T
      (fun x ↦ (genPaninskiDist_bounds_uniformDist n hc0 hc1 x).2.1) a b, h3⟩
  have hm := mul_le_mul_of_nonneg_left h3 h1m.le
  rwa [← mul_assoc, mul_one_div_cancel h1m.ne', one_mul] at hm

private lemma matrix_pow_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : ∀ x y : α, 0 ≤ A x y) :
    ∀ (k : ℕ) (x y : α), 0 ≤ (A ^ k) x y
  | 0, x, y => by simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | k + 1, x, y => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (matrix_pow_nonneg hA k x z) (hA z y)

private lemma matrix_pow_ge_of_le {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℝ} {r : ℝ} (hA : ∀ x y : α, 0 ≤ A x y) (hr : 0 ≤ r)
    (hle : ∀ x y : α, r * A x y ≤ B x y) :
    ∀ (k : ℕ) (x y : α), r ^ k * (A ^ k) x y ≤ (B ^ k) x y
  | 0, x, y => by simp [Matrix.one_apply]
  | k + 1, x, y => by
    rw [pow_succ, pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    calc r ^ k * r * ((A ^ k) x z * A z y)
        = (r ^ k * (A ^ k) x z) * (r * A z y) := by ring
      _ ≤ (B ^ k) x z * B z y :=
          mul_le_mul (matrix_pow_ge_of_le hA hr hle k x z) (hle z y)
            (mul_nonneg hr (hA z y))
            ((mul_nonneg (pow_nonneg hr k) (matrix_pow_nonneg hA k x z)).trans
              (matrix_pow_ge_of_le hA hr hle k x z))

private lemma tsum_eq_zero_add_succ {f : ℕ → ℝ} (hf : Summable f) :
    (∑' t : ℕ, f t) = f 0 + ∑' t : ℕ, f (t + 1) := by
  have h0 := ((Summable.hasSum_iff_tendsto_nat hf).mp hf.hasSum).comp (tendsto_add_atTop_nat 1)
  have h1 : Summable (fun t : ℕ ↦ f (t + 1)) := hf.comp_injective (add_left_injective 1)
  have h2 :=
    (tendsto_const_nhds (x := f 0)).add ((Summable.hasSum_iff_tendsto_nat h1).mp h1.hasSum)
  exact tendsto_nhds_unique
    (h0.congr fun N ↦ by dsimp; rw [Finset.sum_range_succ', add_comm]) h2

private lemma abel_linear_partial_sum {γ : ℝ} (K : ℕ) :
    γ * ∑ N ∈ Finset.range K, (1 - γ) ^ N * ((N : ℝ) + 1) =
      (∑ N ∈ Finset.range K, (1 - γ) ^ N) - (K : ℝ) * (1 - γ) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one,
      pow_succ]; ring

private lemma summable_pow_mul_succ {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Summable (fun N : ℕ ↦ (1 - γ) ^ N * ((N : ℝ) + 1)) := by
  have hgeom := summable_geometric_of_lt_one (by linarith : 0 ≤ 1 - γ) (by linarith)
  refine summable_of_sum_range_le (fun _ ↦ by positivity) (c := (∑' N : ℕ, (1 - γ) ^ N) / γ)
    fun K ↦ ?_
  rw [le_div_iff₀' hγ0, abel_linear_partial_sum]
  linarith [hgeom.sum_le_tsum (Finset.range K) fun _ _ ↦ by positivity,
    show 0 ≤ (K : ℝ) * (1 - γ) ^ K by positivity]

private lemma gamma_sq_mul_tsum_pow_mul_succ {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    γ ^ 2 * ∑' N : ℕ, (1 - γ) ^ N * ((N : ℝ) + 1) = 1 := by
  have hsum := summable_pow_mul_succ hγ0 hγ1
  have hgeom := summable_geometric_of_lt_one (by linarith : 0 ≤ 1 - γ) (by linarith)
  have hrem : Tendsto (fun K : ℕ ↦ (K : ℝ) * (1 - γ) ^ K) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity)
      (fun K ↦ by nlinarith [show 0 ≤ (1 - γ) ^ K by positivity]) hsum.tendsto_atTop_zero
  have hlhs := tendsto_const_nhds.mul ((Summable.hasSum_iff_tendsto_nat hsum).mp hsum.hasSum)
    (a := γ)
  have hrhs := ((Summable.hasSum_iff_tendsto_nat hgeom).mp hgeom.hasSum).sub hrem
  have heq := tendsto_nhds_unique hlhs (hrhs.congr fun K ↦ (abel_linear_partial_sum K).symm)
  rw [tsum_geometric_of_lt_one (by linarith) (by linarith), sub_zero, sub_sub_cancel] at heq
  calc γ ^ 2 * ∑' N : ℕ, (1 - γ) ^ N * ((N : ℝ) + 1)
      = γ * (γ * ∑' N : ℕ, (1 - γ) ^ N * ((N : ℝ) + 1)) := by ring
    _ = 1 := by rw [heq, mul_inv_cancel₀ hγ0.ne']

private lemma summable_pow_mul_partial_sum {a : ℕ → ℝ} (ha : ∀ t : ℕ, 0 ≤ a t ∧ a t ≤ 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Summable (fun N : ℕ ↦ (1 - γ) ^ N * ∑ t ∈ Finset.range (N + 1), a t) := by
  refine Summable.of_nonneg_of_le
    (fun N ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ (ha t).1)) (fun N ↦ ?_)
    (summable_pow_mul_succ hγ0 hγ1)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (Finset.sum_le_sum fun t _ ↦ (ha t).2).trans_eq (by simp)

private lemma abel_tsum_eq_gamma_sq_mul_tsum_sum {a : ℕ → ℝ}
    (ha : ∀ t : ℕ, 0 ≤ a t ∧ a t ≤ 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    γ * (∑' t : ℕ, (1 - γ) ^ t * a t) =
      γ ^ 2 * ∑' N : ℕ, (1 - γ) ^ N * ∑ t ∈ Finset.range (N + 1), a t := by
  let S_a : ℕ → ℝ := fun N ↦ ∑ t ∈ Finset.range (N + 1), a t
  have hsum_a : Summable (fun t : ℕ ↦ (1 - γ) ^ t * a t) :=
    Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (by positivity) (ha t).1)
      (fun t ↦ mul_le_of_le_one_right (by positivity) (ha t).2)
      (summable_geometric_of_lt_one (by linarith) (by linarith))
  have hsum_S : Summable (fun N : ℕ ↦ (1 - γ) ^ N * S_a N) :=
    summable_pow_mul_partial_sum ha hγ0 hγ1
  have hpart (K : ℕ) : ∑ t ∈ Finset.range (K + 1), (1 - γ) ^ t * a t =
      (1 - γ) ^ K * S_a K + γ * ∑ N ∈ Finset.range K, (1 - γ) ^ N * S_a N := by
    induction K with
    | zero => simp [S_a]
    | succ K ih =>
      have hSa : a (K + 1) = S_a (K + 1) - S_a K := by simp [S_a, Finset.sum_range_succ]
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, hSa, pow_succ]; ring
  have hrem_zero : Tendsto (fun K : ℕ ↦ (1 - γ) ^ K * S_a K) atTop (𝓝 0) :=
    squeeze_zero (fun K ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ (ha t).1))
      (fun K ↦ mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum fun t _ ↦ (ha t).2).trans_eq (by simp)) (by positivity))
      (summable_pow_mul_succ hγ0 hγ1).tendsto_atTop_zero
  have hlhs := ((Summable.hasSum_iff_tendsto_nat hsum_a).mp hsum_a.hasSum).comp
    (tendsto_add_atTop_nat 1)
  have hrhs := hrem_zero.add (tendsto_const_nhds.mul
    ((Summable.hasSum_iff_tendsto_nat hsum_S).mp hsum_S.hasSum) (a := γ))
  have heq := tendsto_nhds_unique (hlhs.congr hpart) hrhs
  rw [zero_add] at heq; rw [heq]; ring

private lemma tendsto_abel_of_tendsto_cesaro_Icc {a : ℕ → ℝ} {L : ℝ}
    (ha : ∀ t : ℕ, 0 ≤ a t ∧ a t ≤ 1)
    (hces : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ t ∈ Finset.Icc 1 N, a t) atTop (𝓝 L)) :
    Tendsto (fun m : ℕ ↦ (1 / ((m : ℝ) + 2)) * ∑' t : ℕ, (1 - 1 / ((m : ℝ) + 2)) ^ t * a t)
      atTop (𝓝 L) := by
  let S_a : ℕ → ℝ := fun N ↦ ∑ t ∈ Finset.range (N + 1), a t
  have hces_range : Tendsto (fun N : ℕ ↦ S_a N / ((N : ℝ) + 1)) atTop (𝓝 L) := by
    have hshift : Tendsto
        (fun N : ℕ ↦ (1 - 1 / ((N : ℝ) + 1)) * ((1 / (N : ℝ)) * ∑ t ∈ Finset.Icc 1 N, a t) +
          a 0 * (1 / ((N : ℝ) + 1)))
        atTop (𝓝 ((1 - 0) * L + a 0 * 0)) :=
      ((tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat).mul hces).add
        (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [sub_zero, one_mul, mul_zero, add_zero] at hshift
    refine hshift.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN1_ne : (N : ℝ) + 1 ≠ 0 := by positivity
    have hsum_eq : S_a N = a 0 + ∑ t ∈ Finset.Icc 1 N, a t := by
      dsimp [S_a]
      rw [show Finset.Icc 1 N = Finset.Ico 1 (N + 1) by ext t; simp,
        Finset.sum_range_succ', Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, add_comm]
      exact congrArg (a 0 + ·) (Finset.sum_congr rfl fun k _ ↦ by rw [add_comm])
    rw [hsum_eq]; field_simp [hN_ne, hN1_ne]; ring
  rw [Metric.tendsto_atTop]; intro ε₀ hε₀
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hces_range (ε₀ / 2) (half_pos hε₀)
  let C₀ : ℝ := ∑ N ∈ Finset.range N₀, |S_a N - ((N : ℝ) + 1) * L|
  have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hlim_head : Tendsto (fun m : ℕ ↦ (1 / ((m : ℝ) + 2)) ^ 2 * C₀) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; field_simp; ring
    simpa using (h1.pow 2).mul (tendsto_const_nhds (x := C₀))
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hlim_head (ε₀ / 2) (half_pos hε₀)
  refine ⟨M₀, fun m hm ↦ ?_⟩
  set γ : ℝ := 1 / ((m : ℝ) + 2)
  have hγ0 : 0 < γ := by dsimp [γ]; positivity
  have hγ1 : γ < 1 := by dsimp [γ]; exact (div_lt_one (by positivity)).mpr (by linarith)
  have hsum_S : Summable (fun N : ℕ ↦ (1 - γ) ^ N * S_a N) :=
    summable_pow_mul_partial_sum ha hγ0 hγ1
  have hsum_L : Summable (fun N : ℕ ↦ (1 - γ) ^ N * (((N : ℝ) + 1) * L)) := by
    simp_rw [← mul_assoc]; exact (summable_pow_mul_succ hγ0 hγ1).mul_right L
  have hsum_diff : Summable (fun N : ℕ ↦ (1 - γ) ^ N * (S_a N - ((N : ℝ) + 1) * L)) :=
    (hsum_S.sub hsum_L).congr fun N ↦ (mul_sub _ _ _).symm
  have hL_eq : L = γ ^ 2 * ∑' N : ℕ, (1 - γ) ^ N * (((N : ℝ) + 1) * L) := by
    simp_rw [← mul_assoc, tsum_mul_right, ← mul_assoc, gamma_sq_mul_tsum_pow_mul_succ hγ0 hγ1,
      one_mul]
  have hdiff_eq : γ * (∑' t : ℕ, (1 - γ) ^ t * a t) - L =
      γ ^ 2 * ∑' N : ℕ, (1 - γ) ^ N * (S_a N - ((N : ℝ) + 1) * L) := by
    calc γ * (∑' t : ℕ, (1 - γ) ^ t * a t) - L
        = γ ^ 2 * (∑' N : ℕ, (1 - γ) ^ N * S_a N) -
            γ ^ 2 * ∑' N : ℕ, (1 - γ) ^ N * (((N : ℝ) + 1) * L) := by
          rw [abel_tsum_eq_gamma_sq_mul_tsum_sum ha hγ0 hγ1, ← hL_eq]
      _ = γ ^ 2 * ((∑' N : ℕ, (1 - γ) ^ N * S_a N) -
            ∑' N : ℕ, (1 - γ) ^ N * (((N : ℝ) + 1) * L)) := (mul_sub _ _ _).symm
      _ = γ ^ 2 * ∑' N : ℕ, ((1 - γ) ^ N * S_a N - (1 - γ) ^ N * (((N : ℝ) + 1) * L)) := by
          rw [← hsum_S.tsum_sub hsum_L]
      _ = γ ^ 2 * ∑' N : ℕ, (1 - γ) ^ N * (S_a N - ((N : ℝ) + 1) * L) :=
          congrArg (γ ^ 2 * ·) (tsum_congr fun N ↦ (mul_sub _ _ _).symm)
  let finPart : ℕ → ℝ := fun N ↦
    if N ∈ Finset.range N₀ then |S_a N - ((N : ℝ) + 1) * L| else 0
  have hfin_sum : Summable finPart :=
    summable_of_ne_finset_zero (s := Finset.range N₀) fun N hN ↦ by
      dsimp [finPart]; split_ifs; rfl
  let maj : ℕ → ℝ := fun N ↦ finPart N + (ε₀ / 2) * ((1 - γ) ^ N * ((N : ℝ) + 1))
  have hmaj_sum : Summable maj :=
    hfin_sum.add ((summable_pow_mul_succ hγ0 hγ1).mul_left (ε₀ / 2))
  have hpt_le (N : ℕ) : |(1 - γ) ^ N * (S_a N - ((N : ℝ) + 1) * L)| ≤ maj N := by
    rw [abs_mul, abs_of_nonneg (by positivity)]; dsimp [maj, finPart]
    by_cases hN : N < N₀
    · simp only [Finset.mem_range.mpr hN, ↓reduceIte]
      have hpow_le : (1 - γ) ^ N ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have htail_nn : 0 ≤ (ε₀ / 2) * ((1 - γ) ^ N * ((N : ℝ) + 1)) := by positivity
      linarith [mul_le_of_le_one_left (abs_nonneg (S_a N - ((N : ℝ) + 1) * L)) hpow_le]
    · simp only [show N ∉ Finset.range N₀ by simpa [Finset.mem_range] using hN, ↓reduceIte,
        zero_add]
      have hdist := hN₀ N (not_lt.mp hN)
      have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      rw [Real.dist_eq, div_sub' hN1_pos.ne', abs_div, abs_of_pos hN1_pos] at hdist
      have habs_le : |S_a N - ((N : ℝ) + 1) * L| ≤ (ε₀ / 2) * ((N : ℝ) + 1) :=
        ((div_lt_iff₀ hN1_pos).mp hdist).le
      exact (mul_le_mul_of_nonneg_left habs_le (by positivity)).trans_eq (by ring)
  have htsum_maj : ∑' N : ℕ, maj N =
      C₀ + (ε₀ / 2) * ∑' N : ℕ, (1 - γ) ^ N * ((N : ℝ) + 1) := by
    rw [Summable.tsum_add hfin_sum ((summable_pow_mul_succ hγ0 hγ1).mul_left (ε₀ / 2)),
      tsum_eq_sum (s := Finset.range N₀) (fun N hN ↦ by dsimp [finPart]; split_ifs; rfl),
      tsum_mul_left]
    exact congrArg (· + _)
      (Finset.sum_congr rfl fun N hN ↦ by dsimp [finPart]; split_ifs; rfl)
  have habs_tsum_le : |∑' N : ℕ, (1 - γ) ^ N * (S_a N - ((N : ℝ) + 1) * L)| ≤
      C₀ + (ε₀ / 2) * ∑' N : ℕ, (1 - γ) ^ N * ((N : ℝ) + 1) := by
    have habs_le_sum : |∑' N : ℕ, (1 - γ) ^ N * (S_a N - ((N : ℝ) + 1) * L)| ≤
        ∑' N : ℕ, |(1 - γ) ^ N * (S_a N - ((N : ℝ) + 1) * L)| :=
      le_of_tendsto_of_tendsto
        ((Summable.hasSum_iff_tendsto_nat hsum_diff).mp hsum_diff.hasSum).abs
        ((Summable.hasSum_iff_tendsto_nat hsum_diff.abs).mp hsum_diff.abs.hasSum)
        (Filter.Eventually.of_forall fun _ ↦ Finset.abs_sum_le_sum_abs _ _)
    exact habs_le_sum.trans ((hsum_diff.abs.tsum_le_tsum hpt_le hmaj_sum).trans_eq htsum_maj)
  have hhead_lt : γ ^ 2 * C₀ < ε₀ / 2 := by
    have hm_dist := hM₀ m hm
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (sq_nonneg _) hC₀_nn)] at hm_dist
  rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_nonneg (sq_nonneg γ)]
  calc γ ^ 2 * |∑' N : ℕ, (1 - γ) ^ N * (S_a N - ((N : ℝ) + 1) * L)|
      ≤ γ ^ 2 * (C₀ + (ε₀ / 2) * ∑' N : ℕ, (1 - γ) ^ N * ((N : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left habs_tsum_le (sq_nonneg γ)
    _ = γ ^ 2 * C₀ + ε₀ / 2 := by
        rw [show γ ^ 2 * (C₀ + (ε₀ / 2) * ∑' N : ℕ, (1 - γ) ^ N * ((N : ℝ) + 1)) =
          γ ^ 2 * C₀ + (ε₀ / 2) * (γ ^ 2 * ∑' N : ℕ, (1 - γ) ^ N * ((N : ℝ) + 1)) by ring,
          gamma_sq_mul_tsum_pow_mul_succ hγ0 hγ1, mul_one]
    _ < ε₀ := by linarith

private noncomputable def resetSubMatrix {K : ℕ}
    (M : Matrix (Fin K) (Fin K) ℝ) (s₀ : Fin K) (γ : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun a b ↦ (1 - γ) * M a b + if b = s₀ then γ else 0

private noncomputable def abelLimitVec {K : ℕ}
    (M : Matrix (Fin K) (Fin K) ℝ) (s₀ : Fin K) (γ : ℝ) : Fin K → ℝ :=
  fun b ↦ γ * ∑' t : ℕ, (1 - γ) ^ t * (M ^ t) s₀ b

private lemma resetSubMatrix_le_mul {K : ℕ}
    {M₁ M₂ : Matrix (Fin K) (Fin K) ℝ} {R γ : ℝ} (hR : 1 ≤ R) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (s₀ x y : Fin K) (hle : M₁ x y ≤ R * M₂ x y) :
    resetSubMatrix M₁ s₀ γ x y ≤ R * resetSubMatrix M₂ s₀ γ x y := by
  dsimp [resetSubMatrix]
  have h1m : 0 ≤ 1 - γ := by linarith
  split_ifs
  · calc (1 - γ) * M₁ x y + γ ≤ (1 - γ) * (R * M₂ x y) + R * γ :=
          add_le_add (mul_le_mul_of_nonneg_left hle h1m) (le_mul_of_one_le_left hγ0 hR)
      _ = R * ((1 - γ) * M₂ x y + γ) := by ring
  · simpa [mul_left_comm] using mul_le_mul_of_nonneg_left hle h1m

private lemma isStochasticMatrix_resetSubMatrix {K : ℕ}
    {M : Matrix (Fin K) (Fin K) ℝ} (hM : IsStochasticMatrix M) (s₀ : Fin K) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    IsStochasticMatrix (resetSubMatrix M s₀ γ) := by
  refine ⟨fun a b ↦ ?_, fun a ↦ ?_⟩
  · dsimp [resetSubMatrix]
    have : 0 ≤ (1 - γ) * M a b := mul_nonneg (by linarith) (hM.nonneg a b)
    split_ifs <;> linarith
  · dsimp [resetSubMatrix]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, hM.row_sum a]; simp

private lemma isIrreducible_resetSubMatrix {K : ℕ}
    {M : Matrix (Fin K) (Fin K) ℝ} (hM : IsStochasticMatrix M) {s₀ : Fin K}
    (hreach : ∀ b : Fin K, ∃ k : ℕ, 0 < (M ^ k) s₀ b) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (resetSubMatrix M s₀ γ).IsIrreducible := by
  have hStoch := isStochasticMatrix_resetSubMatrix hM s₀ hγ0 hγ1
  rw [Matrix.isIrreducible_iff_exists_pow_pos hStoch.nonneg]; intro a b
  obtain ⟨k, hk⟩ := hreach b
  have h1m : 0 < 1 - γ := by linarith
  have hdom (x y : Fin K) : (1 - γ) * M x y ≤ resetSubMatrix M s₀ γ x y := by
    dsimp [resetSubMatrix]; split_ifs <;> linarith
  have hpow_ge := matrix_pow_ge_of_le hM.nonneg h1m.le hdom k s₀ b
  have hk_pos : 0 < (resetSubMatrix M s₀ γ ^ k) s₀ b :=
    lt_of_lt_of_le (mul_pos (pow_pos h1m k) hk) hpow_ge
  have ha_pos : 0 < resetSubMatrix M s₀ γ a s₀ := by
    dsimp [resetSubMatrix]; simp; linarith [mul_nonneg h1m.le (hM.nonneg a s₀)]
  refine ⟨1 + k, by omega, ?_⟩
  rw [pow_add, pow_one, Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos ha_pos hk_pos)
    (Finset.single_le_sum
      (fun z _ ↦ mul_nonneg (hStoch.nonneg a z) ((hStoch.pow k).nonneg z b))
      (Finset.mem_univ s₀))

private lemma isProbDist_and_stationary_abelLimitVec {K : ℕ}
    {M : Matrix (Fin K) (Fin K) ℝ} (hM : IsStochasticMatrix M) (s₀ : Fin K) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    IsProbDist (abelLimitVec M s₀ γ) ∧
      IsStationaryMeasure (resetSubMatrix M s₀ γ) (abelLimitVec M s₀ γ) := by
  have h1m : 0 ≤ 1 - γ := by linarith
  have hentry_le_one {P : Matrix (Fin K) (Fin K) ℝ} (hP : IsStochasticMatrix P) (u v : Fin K) :
      P u v ≤ 1 :=
    (Finset.single_le_sum (fun z _ ↦ hP.nonneg u z) (Finset.mem_univ v)).trans_eq (hP.row_sum u)
  have hsum_b (b : Fin K) : Summable (fun t : ℕ ↦ (1 - γ) ^ t * (M ^ t) s₀ b) :=
    Summable.of_nonneg_of_le
      (fun t ↦ mul_nonneg (pow_nonneg h1m t) ((hM.pow t).nonneg s₀ b))
      (fun t ↦ mul_le_of_le_one_right (pow_nonneg h1m t) (hentry_le_one (hM.pow t) s₀ b))
      (summable_geometric_of_lt_one h1m (by linarith))
  have hprob : IsProbDist (abelLimitVec M s₀ γ) := by
    rw [isProbDist_iff]; refine ⟨fun b ↦ mul_nonneg hγ0.le (tsum_nonneg fun t ↦
      mul_nonneg (pow_nonneg h1m t) ((hM.pow t).nonneg s₀ b)), ?_⟩
    dsimp [abelLimitVec]
    rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun b _ ↦ hsum_b b)]
    have hrow (t : ℕ) : ∑ b : Fin K, (1 - γ) ^ t * (M ^ t) s₀ b = (1 - γ) ^ t := by
      rw [← Finset.mul_sum, (hM.pow t).row_sum s₀, mul_one]
    simp_rw [hrow, tsum_geometric_of_lt_one h1m (by linarith), sub_sub_cancel,
      mul_inv_cancel₀ hγ0.ne']
  refine ⟨hprob, ?_⟩
  rw [isStationaryMeasure_iff]; ext b
  simp only [Matrix.vecMul, dotProduct, resetSubMatrix, Matrix.of_apply, mul_add,
    Finset.sum_add_distrib]
  have hreset_part : (∑ a : Fin K, abelLimitVec M s₀ γ a * (if b = s₀ then γ else 0)) =
      γ * ((1 - γ) ^ 0 * (M ^ 0) s₀ b) := by
    rw [← Finset.sum_mul, hprob.sum_eq_one, one_mul]; simp [Matrix.one_apply, eq_comm]
  have hstep_part : ∑ a : Fin K, abelLimitVec M s₀ γ a * ((1 - γ) * M a b) =
      γ * ∑' t : ℕ, (1 - γ) ^ (t + 1) * (M ^ (t + 1)) s₀ b := by
    have hsum_ab (a : Fin K) :
        Summable (fun t : ℕ ↦ (1 - γ) ^ (t + 1) * ((M ^ t) s₀ a * M a b)) := by
      refine Summable.of_nonneg_of_le
        (fun t ↦ mul_nonneg (pow_nonneg h1m _)
          (mul_nonneg ((hM.pow t).nonneg s₀ a) (hM.nonneg a b)))
        (fun t ↦ mul_le_of_le_one_right (pow_nonneg h1m _) ?_)
        ((summable_geometric_of_lt_one h1m (by linarith)).comp_injective (add_left_injective 1))
      exact (mul_le_mul_of_nonneg_left (hentry_le_one hM a b) ((hM.pow t).nonneg s₀ a)).trans
        (by linarith [hentry_le_one (hM.pow t) s₀ a])
    have hrew (a : Fin K) : abelLimitVec M s₀ γ a * ((1 - γ) * M a b) =
        γ * ∑' t : ℕ, (1 - γ) ^ (t + 1) * ((M ^ t) s₀ a * M a b) := by
      dsimp [abelLimitVec]
      rw [show (γ * ∑' t : ℕ, (1 - γ) ^ t * (M ^ t) s₀ a) * ((1 - γ) * M a b) =
        γ * ((∑' t : ℕ, (1 - γ) ^ t * (M ^ t) s₀ a) * ((1 - γ) * M a b)) by ring,
        ← tsum_mul_right]
      exact congrArg (γ * ·) (tsum_congr fun t ↦ by rw [pow_succ]; ring)
    simp_rw [hrew, ← Finset.mul_sum, ← Summable.tsum_finsetSum (fun a _ ↦ hsum_ab a)]
    exact congrArg (γ * ·) (tsum_congr fun t ↦ by rw [← Finset.mul_sum, pow_succ M,
      Matrix.mul_apply])
  rw [hstep_part, hreset_part, ← mul_add, add_comm, ← tsum_eq_zero_add_succ (hsum_b b)]; rfl

/-- **Unconditional O'Cinneide Cesàro Ratio Bound for `genPaninskiDist`**: for every (irreducible
or reducible) $S$-state randomized uniformity tester $T$ over $\mathrm{Fin}\,n$ ($n \neq 0$), every
$c \in [0, 1)$, and every state $j \in \mathrm{Fin}\,S$, `T.cesaroLimitDist` under
`genPaninskiDist n c` and `uniformDist n` satisfy the two-sided O'Cinneide ratio bound with factor
$(1 / (1 - c))^{2(S - 1)}$. -/
theorem cesaroLimitDist_genPaninskiDist_ratio_le {S n : ℕ} [NeZero n]
    (T : RandUniformityTester S n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (j : Fin S) :
    T.cesaroLimitDist (genPaninskiDist n c) j ≤
        (1 / (1 - c)) ^ (2 * (S - 1)) * T.cesaroLimitDist (uniformDist n) j ∧
      T.cesaroLimitDist (uniformDist n) j ≤
        (1 / (1 - c)) ^ (2 * (S - 1)) * T.cesaroLimitDist (genPaninskiDist n c) j := by
  classical
  have hu : IsProbDist (uniformDist n) := isProbDist_uniformDist n
  have hq : IsProbDist (genPaninskiDist n c) := isProbDist_genPaninskiDist n hc0 hc1.le
  set P_u := T.inducedMatrix (uniformDist n)
  set P_q := T.inducedMatrix (genPaninskiDist n c)
  have hStoch_u : IsStochasticMatrix P_u := T.isStochasticMatrix_inducedMatrix hu
  have hStoch_q : IsStochasticMatrix P_q := T.isStochasticMatrix_inducedMatrix hq
  have h1m : 0 < 1 - c := by linarith
  set M_rat : ℝ := 1 / (1 - c)
  have hM_ge : 1 ≤ M_rat := by dsimp [M_rat]; rw [le_div_iff₀ h1m]; linarith
  set R_set : Finset (Fin S) :=
    Finset.univ.filter (fun x : Fin S ↦ ∃ k : ℕ, 0 < (P_u ^ k) T.sInit x)
  have hs₀_mem : T.sInit ∈ R_set := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, by simp⟩
  have hclosed_u : ∀ x ∈ R_set, ∀ y ∉ R_set, P_u x y = 0 := by
    intro x hx y hy; by_contra hne
    have hpos : 0 < P_u x y := lt_of_le_of_ne (hStoch_u.nonneg x y) (Ne.symm hne)
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hx).2
    apply hy; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, k + 1, ?_⟩
    rw [pow_succ, Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos hk hpos)
      (Finset.single_le_sum
        (fun z _ ↦ mul_nonneg ((hStoch_u.pow k).nonneg T.sInit z) (hStoch_u.nonneg z y))
        (Finset.mem_univ x))
  have hclosed_q : ∀ x ∈ R_set, ∀ y ∉ R_set, P_q x y = 0 := fun x hx y hy ↦ by
    have hle : P_q x y ≤ M_rat * P_u x y := (inducedMatrix_genPaninskiDist_bounds T hc0 hc1 x y).2.1
    rw [hclosed_u x hx y hy, mul_zero] at hle; exact le_antisymm hle (hStoch_q.nonneg x y)
  have hout_pow_zero {M : Matrix (Fin S) (Fin S) ℝ}
      (hclosed : ∀ x ∈ R_set, ∀ y ∉ R_set, M x y = 0) (t : ℕ) :
      ∀ x ∈ R_set, ∀ y ∉ R_set, (M ^ t) x y = 0 := by
    induction t with
    | zero =>
      intro x hx y hy
      have hne : x ≠ y := fun h ↦ hy (h ▸ hx)
      simp [hne]
    | succ t ih =>
      intro x hx y hy; rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun z _ ↦ by
        by_cases hz : z ∈ R_set
        · rw [hclosed z hz y hy, mul_zero]
        · rw [ih x hx z hz, zero_mul]
  by_cases hj : j ∈ R_set
  · set K := R_set.card
    let e : Fin K ≃ ↥R_set := R_set.equivFin.symm
    let s₀' : Fin K := e.symm ⟨T.sInit, hs₀_mem⟩
    let b' : Fin K := e.symm ⟨j, hj⟩
    have hs₀'_val : (e s₀').1 = T.sInit := by simp [s₀']
    have hb'_val : (e b').1 = j := by simp [b']
    let subMat (M : Matrix (Fin S) (Fin S) ℝ) : Matrix (Fin K) (Fin K) ℝ :=
      Matrix.of fun x y ↦ M (e x).1 (e y).1
    have hsum_finK (f : Fin S → ℝ) (hf : ∀ z ∉ R_set, f z = 0) :
        ∑ y : Fin K, f (e y).1 = ∑ z : Fin S, f z := by
      have h1 : ∑ y : Fin K, f (e y).1 = ∑ y : ↥R_set, f y.1 :=
        Equiv.sum_comp e (fun y : ↥R_set ↦ f y.1)
      rw [h1, Finset.sum_coe_sort R_set f]
      exact Finset.sum_subset (Finset.subset_univ R_set) fun z _ hz ↦ hf z hz
    have hsub_stoch {M : Matrix (Fin S) (Fin S) ℝ} (hM : IsStochasticMatrix M)
        (hclosed : ∀ x ∈ R_set, ∀ y ∉ R_set, M x y = 0) : IsStochasticMatrix (subMat M) := by
      refine ⟨fun x y ↦ hM.nonneg (e x).1 (e y).1, fun x ↦ ?_⟩
      change ∑ y : Fin K, M (e x).1 (e y).1 = 1
      rw [hsum_finK (fun z ↦ M (e x).1 z) (fun z hz ↦ hclosed (e x).1 (e x).2 z hz)]
      exact hM.row_sum (e x).1
    have hsub_pow {M : Matrix (Fin S) (Fin S) ℝ}
        (hclosed : ∀ x ∈ R_set, ∀ y ∉ R_set, M x y = 0) (t : ℕ) (x y : Fin K) :
        (subMat M ^ t) x y = (M ^ t) (e x).1 (e y).1 := by
      induction t generalizing x y with
      | zero =>
        rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
        by_cases hxy : x = y
        · subst hxy; simp
        · have hne : (e x).1 ≠ (e y).1 := fun h ↦ hxy (e.injective (Subtype.ext h))
          simp [hxy, hne]
      | succ t ih =>
        rw [pow_succ (subMat M), pow_succ M, Matrix.mul_apply, Matrix.mul_apply]
        simp_rw [ih]; change ∑ z : Fin K, (M ^ t) (e x).1 (e z).1 * M (e z).1 (e y).1 = _
        exact hsum_finK (fun z ↦ (M ^ t) (e x).1 z * M z (e y).1) fun z hz ↦ by
          rw [hout_pow_zero hclosed t (e x).1 (e x).2 z hz, zero_mul]
    set P_sub := subMat P_u
    set Q_sub := subMat P_q
    have hPs : IsStochasticMatrix P_sub := hsub_stoch hStoch_u hclosed_u
    have hQs : IsStochasticMatrix Q_sub := hsub_stoch hStoch_q hclosed_q
    have hreach_P (y : Fin K) : ∃ k : ℕ, 0 < (P_sub ^ k) s₀' y := by
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp (e y).2).2
      exact ⟨k, by rwa [hsub_pow hclosed_u k s₀' y, hs₀'_val]⟩
    have hreach_Q (y : Fin K) : ∃ k : ℕ, 0 < (Q_sub ^ k) s₀' y := by
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp (e y).2).2
      refine ⟨k, ?_⟩; rw [hsub_pow hclosed_q k s₀' y, hs₀'_val]
      exact lt_of_lt_of_le (mul_pos (pow_pos h1m k) hk)
        (matrix_pow_ge_of_le hStoch_u.nonneg h1m.le
          (fun x z ↦ (inducedMatrix_genPaninskiDist_bounds T hc0 hc1 x z).1) k T.sInit (e y).1)
    have hcard_le : 2 * (Fintype.card (Fin K) - 1) ≤ 2 * (S - 1) := by
      have hc_le : K ≤ S := (Finset.card_le_univ R_set).trans_eq (Fintype.card_fin S)
      rw [Fintype.card_fin]; omega
    have hm_ratio (m : ℕ) :
        abelLimitVec Q_sub s₀' (1 / ((m : ℝ) + 2)) b' ≤
            M_rat ^ (2 * (S - 1)) * abelLimitVec P_sub s₀' (1 / ((m : ℝ) + 2)) b' ∧
          abelLimitVec P_sub s₀' (1 / ((m : ℝ) + 2)) b' ≤
            M_rat ^ (2 * (S - 1)) * abelLimitVec Q_sub s₀' (1 / ((m : ℝ) + 2)) b' := by
      set γ : ℝ := 1 / ((m : ℝ) + 2)
      have hγ0 : 0 < γ := by dsimp [γ]; positivity
      have hγ1 : γ < 1 := by dsimp [γ]; exact (div_lt_one (by positivity)).mpr (by linarith)
      have hStoch_Pg := isStochasticMatrix_resetSubMatrix hPs s₀' hγ0 hγ1
      have hStoch_Qg := isStochasticMatrix_resetSubMatrix hQs s₀' hγ0 hγ1
      have hIrr_Pg := isIrreducible_resetSubMatrix hPs hreach_P hγ0 hγ1
      have hIrr_Qg := isIrreducible_resetSubMatrix hQs hreach_Q hγ0 hγ1
      obtain ⟨hprob_Pg, hstat_Pg⟩ := isProbDist_and_stationary_abelLimitVec hPs s₀' hγ0 hγ1
      obtain ⟨hprob_Qg, hstat_Qg⟩ := isProbDist_and_stationary_abelLimitVec hQs s₀' hγ0 hγ1
      have hbd : ∀ x y : Fin K, x ≠ y →
          resetSubMatrix Q_sub s₀' γ x y ≤ M_rat * resetSubMatrix P_sub s₀' γ x y ∧
            resetSubMatrix P_sub s₀' γ x y ≤ M_rat * resetSubMatrix Q_sub s₀' γ x y :=
        fun x y _ ↦ ⟨resetSubMatrix_le_mul hM_ge hγ0.le hγ1.le s₀' x y
            (inducedMatrix_genPaninskiDist_bounds T hc0 hc1 (e x).1 (e y).1).2.1,
          resetSubMatrix_le_mul hM_ge hγ0.le hγ1.le s₀' x y
            (inducedMatrix_genPaninskiDist_bounds T hc0 hc1 (e x).1 (e y).1).2.2⟩
      have hpos_Pg := Matrix.pos_of_isIrreducible_isStationaryMeasure_isProbDist hIrr_Pg
        hstat_Pg hprob_Pg b'
      have hpos_Qg := Matrix.pos_of_isIrreducible_isStationaryMeasure_isProbDist hIrr_Qg
        hstat_Qg hprob_Qg b'
      have h1 := (Matrix.ocinneide_stationary_ratio_le hStoch_Pg hIrr_Pg hStoch_Qg hIrr_Qg
        hstat_Pg hprob_Pg hstat_Qg hprob_Qg hM_ge hbd b').trans (pow_le_pow_right₀ hM_ge hcard_le)
      have h2 := (Matrix.ocinneide_stationary_ratio_le_symm hStoch_Pg hIrr_Pg hStoch_Qg hIrr_Qg
        hstat_Pg hprob_Pg hstat_Qg hprob_Qg hM_ge hbd b').trans (pow_le_pow_right₀ hM_ge hcard_le)
      exact ⟨(div_le_iff₀ hpos_Pg).mp h1, (div_le_iff₀ hpos_Qg).mp h2⟩
    have htend_sub {p : Fin n → ℝ} (hp : IsProbDist p)
        (hcl : ∀ x ∈ R_set, ∀ y ∉ R_set, T.inducedMatrix p x y = 0) :
        Tendsto (fun m : ℕ ↦ abelLimitVec (subMat (T.inducedMatrix p)) s₀' (1 / ((m : ℝ) + 2)) b')
          atTop (𝓝 (T.cesaroLimitDist p j)) := by
      have hMs := hsub_stoch (T.isStochasticMatrix_inducedMatrix hp) hcl
      refine tendsto_abel_of_tendsto_cesaro_Icc (fun t ↦ ⟨(hMs.pow t).nonneg s₀' b',
        (Finset.single_le_sum (fun z _ ↦ (hMs.pow t).nonneg s₀' z) (Finset.mem_univ b')).trans_eq
          ((hMs.pow t).row_sum s₀')⟩) ?_
      refine (tendsto_pi_nhds.mp (T.tendsto_cesaro_Icc hp) j).congr fun N ↦ ?_
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      refine congrArg (_ * ·) (Finset.sum_congr rfl fun t _ ↦ ?_)
      rw [hsub_pow hcl t s₀' b', hs₀'_val, hb'_val]
    exact ⟨le_of_tendsto_of_tendsto (htend_sub hq hclosed_q)
        ((tendsto_const_nhds (x := M_rat ^ (2 * (S - 1)))).mul (htend_sub hu hclosed_u))
        (Filter.Eventually.of_forall fun m ↦ (hm_ratio m).1),
      le_of_tendsto_of_tendsto (htend_sub hu hclosed_u)
        ((tendsto_const_nhds (x := M_rat ^ (2 * (S - 1)))).mul (htend_sub hq hclosed_q))
        (Filter.Eventually.of_forall fun m ↦ (hm_ratio m).2)⟩
  · have hout_zero {p : Fin n → ℝ} (hp : IsProbDist p)
        (hcl : ∀ x ∈ R_set, ∀ y ∉ R_set, T.inducedMatrix p x y = 0) :
        T.cesaroLimitDist p j = 0 := by
      refine tendsto_nhds_unique (tendsto_pi_nhds.mp (T.tendsto_cesaro_Icc hp) j) ?_
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr fun N ↦ ?_
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [Finset.sum_eq_zero fun t _ ↦ hout_pow_zero hcl t T.sInit hs₀_mem j hj, mul_zero]
    simp [hout_zero hu hclosed_u, hout_zero hq hclosed_q]

end Papers.arxiv_2206_09395
