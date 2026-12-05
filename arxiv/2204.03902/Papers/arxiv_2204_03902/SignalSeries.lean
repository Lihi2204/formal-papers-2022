module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjie Zhao, "Minimal subsystems of given
   mean dimension in Bernstein spaces", arXiv:2204.03902v1, https://arxiv.org/abs/2204.03902v1, DOI:
   https://doi.org/10.1007/s10884-022-10245-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03902.SamplingAndInterpolation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Signal Series Convergence and Uniform Tail Bounds

This module extracts the uniformly bounded, uniformly locally convergent lattice-interpolation
series `signalOfPoint` for §3 Part 2 (`main.tex:657-663` and `699-720`) of Jianjie Zhao,
*Minimal subsystems of given mean dimension in Bernstein spaces* (`arXiv:2204.03902`):

1. Quadratic decay sums on shifted grids (`signalNormConst`, `summable_kernel_row`,
   `tsum_kernel_row_le`, and uniform tail bound `exists_uniform_kernel_tail`).
2. Construction of the band-limited bounded continuous signal
   `signalOfPoint P K u : BoundedContinuousFunction.BernsteinSpace (Set.Icc (a + P.ε₀) b)`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_03902

open Filter Function Set Topology
open scoped BoundedContinuousFunction SchwartzMap

private theorem summable_inv_one_add_sq_nat :
    Summable (fun k : ℕ ↦ 1 / (1 + (k : ℝ) ^ 2)) := by
  have hp : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  refine (summable_nat_add_iff 1).mp ?_
  refine ((summable_nat_add_iff 1).mpr hp).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
  exact one_div_le_one_div_of_le hk_pos (by linarith)

private theorem summable_inv_one_add_sq_int :
    Summable (fun n : ℤ ↦ 1 / (1 + (n : ℝ) ^ 2)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨summable_inv_one_add_sq_nat, ?_⟩
  simpa using summable_inv_one_add_sq_nat

private theorem sum_shift_quad_le {p : ℝ} (hp : 1 ≤ p) (y : ℝ) (s : Finset ℤ) :
    ∑ n ∈ s, 1 / (1 + (y - p * (n : ℝ)) ^ 2) ≤
      2 + 2 * ∑' k : ℕ, 1 / (1 + (k : ℝ) ^ 2) := by
  have hp_pos : 0 < p := by linarith
  let m : ℤ := ⌊y / p⌋
  have hm_lo : 0 ≤ y - p * (m : ℝ) := by
    have hfl : (m : ℝ) ≤ y / p := Int.floor_le (y / p)
    nlinarith [(le_div_iff₀ hp_pos).mp hfl]
  have hm_hi : y - p * (m : ℝ) < p := by
    have hlt : y / p < (m : ℝ) + 1 := Int.lt_floor_add_one (y / p)
    have h1 := (div_lt_iff₀ hp_pos).mp hlt
    linarith
  let s₀ := s.filter fun n ↦ n = m ∨ n = m + 1
  let s₁ := s.filter fun n ↦ n < m
  let s₂ := s.filter fun n ↦ m + 1 < n
  have hs_sub : s ⊆ s₀ ∪ (s₁ ∪ s₂) := by
    intro n hn
    simp only [s₀, s₁, s₂, Finset.mem_union, Finset.mem_filter]
    rcases lt_trichotomy n m with hlt | rfl | hgt
    · right; left; exact ⟨hn, hlt⟩
    · left; exact ⟨hn, Or.inl rfl⟩
    · by_cases h1 : n = m + 1
      · left; exact ⟨hn, Or.inr h1⟩
      · right; right; exact ⟨hn, by omega⟩
  have hs_le : ∑ n ∈ s, 1 / (1 + (y - p * (n : ℝ)) ^ 2) ≤
      (∑ n ∈ s₀, 1 / (1 + (y - p * (n : ℝ)) ^ 2)) +
        (∑ n ∈ s₁, 1 / (1 + (y - p * (n : ℝ)) ^ 2)) +
        (∑ n ∈ s₂, 1 / (1 + (y - p * (n : ℝ)) ^ 2)) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun n : ℤ ↦ 1 / (1 + (y - p * (n : ℝ)) ^ 2)) hs_sub
      (fun _ _ _ ↦ div_nonneg zero_le_one (by positivity))
    have h2 := Finset.sum_union_inter
      (f := fun n : ℤ ↦ 1 / (1 + (y - p * (n : ℝ)) ^ 2)) (s₁ := s₀) (s₂ := s₁ ∪ s₂)
    have h3 := Finset.sum_union_inter
      (f := fun n : ℤ ↦ 1 / (1 + (y - p * (n : ℝ)) ^ 2)) (s₁ := s₁) (s₂ := s₂)
    have hnn1 : 0 ≤ ∑ n ∈ s₀ ∩ (s₁ ∪ s₂), 1 / (1 + (y - p * (n : ℝ)) ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hnn2 : 0 ≤ ∑ n ∈ s₁ ∩ s₂, 1 / (1 + (y - p * (n : ℝ)) ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hs₀_le : ∑ n ∈ s₀, 1 / (1 + (y - p * (n : ℝ)) ^ 2) ≤ 2 := by
    have hsub : s₀ ⊆ ({m, m + 1} : Finset ℤ) := by
      intro n hn
      simp only [s₀, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hn ⊢
      exact hn.2
    have hle1 : ∀ n ∈ s₀, 1 / (1 + (y - p * (n : ℝ)) ^ 2) ≤ (1 : ℝ) := fun n _ ↦ by
      rw [div_le_one (by positivity)]; linarith [sq_nonneg (y - p * (n : ℝ))]
    calc ∑ n ∈ s₀, 1 / (1 + (y - p * (n : ℝ)) ^ 2)
        ≤ ∑ _ ∈ s₀, (1 : ℝ) := Finset.sum_le_sum hle1
      _ = (s₀.card : ℝ) := by simp
      _ ≤ (({m, m + 1} : Finset ℤ).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ 2 := by exact_mod_cast (Finset.card_le_two : ({m, m + 1} : Finset ℤ).card ≤ 2)
  have hs₁_le : ∑ n ∈ s₁, 1 / (1 + (y - p * (n : ℝ)) ^ 2) ≤
      ∑' k : ℕ, 1 / (1 + (k : ℝ) ^ 2) := by
    let f : ℤ → ℕ := fun n ↦ (m - n).toNat
    have hinj : ∀ n₁ ∈ s₁, ∀ n₂ ∈ s₁, f n₁ = f n₂ → n₁ = n₂ := by
      intro n₁ hn₁ n₂ hn₂ hfeq
      simp only [s₁, Finset.mem_filter] at hn₁ hn₂
      dsimp [f] at hfeq
      omega
    have hterm : ∀ n ∈ s₁,
        1 / (1 + (y - p * (n : ℝ)) ^ 2) ≤ 1 / (1 + (f n : ℝ) ^ 2) := by
      intro n hn
      simp only [s₁, Finset.mem_filter] at hn
      have hfn : (f n : ℤ) = m - n := Int.toNat_of_nonneg (by omega)
      have hfn_r : (f n : ℝ) = (m : ℝ) - (n : ℝ) := by exact_mod_cast hfn
      have hdiff : (f n : ℝ) ≤ y - p * (n : ℝ) := by
        have hmul : (f n : ℝ) ≤ p * (f n : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) (f n)]
        calc (f n : ℝ) ≤ p * (f n : ℝ) := hmul
          _ = p * ((m : ℝ) - (n : ℝ)) := by rw [hfn_r]
          _ ≤ (y - p * (m : ℝ)) + p * ((m : ℝ) - (n : ℝ)) := by linarith
          _ = y - p * (n : ℝ) := by ring
      have hsq : (f n : ℝ) ^ 2 ≤ (y - p * (n : ℝ)) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (f n)]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    calc ∑ n ∈ s₁, 1 / (1 + (y - p * (n : ℝ)) ^ 2)
        ≤ ∑ n ∈ s₁, 1 / (1 + (f n : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = ∑ k ∈ s₁.image f, 1 / (1 + (k : ℝ) ^ 2) :=
          (Finset.sum_image (f := fun k : ℕ ↦ (1 : ℝ) / (1 + (k : ℝ) ^ 2)) hinj).symm
      _ ≤ ∑' k : ℕ, 1 / (1 + (k : ℝ) ^ 2) :=
        summable_inv_one_add_sq_nat.sum_le_tsum _ fun _ _ ↦ by positivity
  have hs₂_le : ∑ n ∈ s₂, 1 / (1 + (y - p * (n : ℝ)) ^ 2) ≤
      ∑' k : ℕ, 1 / (1 + (k : ℝ) ^ 2) := by
    let g : ℤ → ℕ := fun n ↦ (n - (m + 1)).toNat
    have hinj : ∀ n₁ ∈ s₂, ∀ n₂ ∈ s₂, g n₁ = g n₂ → n₁ = n₂ := by
      intro n₁ hn₁ n₂ hn₂ hgeq
      simp only [s₂, Finset.mem_filter] at hn₁ hn₂
      dsimp [g] at hgeq
      omega
    have hterm : ∀ n ∈ s₂,
        1 / (1 + (y - p * (n : ℝ)) ^ 2) ≤ 1 / (1 + (g n : ℝ) ^ 2) := by
      intro n hn
      simp only [s₂, Finset.mem_filter] at hn
      have hgn : (g n : ℤ) = n - (m + 1) := Int.toNat_of_nonneg (by omega)
      have hgn_r : (g n : ℝ) = (n : ℝ) - ((m : ℝ) + 1) := by exact_mod_cast hgn
      have hdiff : (g n : ℝ) ≤ p * (n : ℝ) - y := by
        have hmul : (g n : ℝ) ≤ p * (g n : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) (g n)]
        calc (g n : ℝ) ≤ p * (g n : ℝ) := hmul
          _ = p * ((n : ℝ) - (m : ℝ) - 1) := by rw [hgn_r]; ring
          _ ≤ p * ((n : ℝ) - (m : ℝ) - 1) + (p - (y - p * (m : ℝ))) := by linarith
          _ = p * (n : ℝ) - y := by ring
      have hsq : (g n : ℝ) ^ 2 ≤ (y - p * (n : ℝ)) ^ 2 := by
        have : (g n : ℝ) ^ 2 ≤ (p * (n : ℝ) - y) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (g n)]
        linarith [show (y - p * (n : ℝ)) ^ 2 = (p * (n : ℝ) - y) ^ 2 by ring]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    calc ∑ n ∈ s₂, 1 / (1 + (y - p * (n : ℝ)) ^ 2)
        ≤ ∑ n ∈ s₂, 1 / (1 + (g n : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = ∑ k ∈ s₂.image g, 1 / (1 + (k : ℝ) ^ 2) :=
          (Finset.sum_image (f := fun k : ℕ ↦ (1 : ℝ) / (1 + (k : ℝ) ^ 2)) hinj).symm
      _ ≤ ∑' k : ℕ, 1 / (1 + (k : ℝ) ^ 2) :=
        summable_inv_one_add_sq_nat.sum_le_tsum _ fun _ _ ↦ by positivity
  linarith

private theorem summable_shift_quad {p : ℝ} (hp : 1 ≤ p) (y : ℝ) :
    Summable (fun n : ℤ ↦ 1 / (1 + (y - p * (n : ℝ)) ^ 2)) :=
  summable_of_sum_le (fun _ ↦ by positivity) (sum_shift_quad_le hp y)

/-- Explicit positive normalization constant $C$ for the signal series `signalOfPoint`. -/
def signalNormConst {a b s : ℝ} (P : SignalParams a b s) (K : InterpolationKernel P) : ℝ :=
  2 * (P.q : ℝ) * K.C₁ * (2 + 2 * ∑' k : ℕ, 1 / (1 + (k : ℝ) ^ 2))

/-- Definitional equation for `signalNormConst`. -/
theorem signalNormConst_def {a b s : ℝ} (P : SignalParams a b s) (K : InterpolationKernel P) :
    signalNormConst P K =
      2 * (P.q : ℝ) * K.C₁ * (2 + 2 * ∑' k : ℕ, 1 / (1 + (k : ℝ) ^ 2)) := by
  rfl

/-- Positivity of `signalNormConst P K`. -/
theorem signalNormConst_pos {a b s : ℝ} (P : SignalParams a b s) (K : InterpolationKernel P) :
    0 < signalNormConst P K := by
  rw [signalNormConst_def]
  have hq : (0 : ℝ) < P.q := Nat.cast_pos.mpr (by have := P.hq_pos; omega)
  have hC₁ : 0 < K.C₁ := K.hC₁_pos
  have hsum : 0 ≤ ∑' k : ℕ, 1 / (1 + (k : ℝ) ^ 2) := tsum_nonneg fun _ ↦ by positivity
  positivity

/-- Complex coordinate $a_n^{j,1} + a_n^{j,2} i$ associated to a point of $[0, 1]^2$. -/
def cubeCoeff (c : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) : ℂ :=
  (c.1.1 : ℂ) + (c.2.1 : ℂ) * Complex.I

/-- Definitional equation for `cubeCoeff`. -/
theorem cubeCoeff_def (c : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    cubeCoeff c = (c.1.1 : ℂ) + (c.2.1 : ℂ) * Complex.I := by
  rfl

/-- Norm bound `‖cubeCoeff c‖ ≤ 2` for `c ∈ [0, 1]^2`. -/
theorem norm_cubeCoeff_le_two (c : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    ‖cubeCoeff c‖ ≤ 2 := by
  rw [cubeCoeff_def]
  have h1 : ‖(c.1.1 : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg c.1.2.1]; exact c.1.2.2
  have h2 : ‖(c.2.1 : ℂ) * Complex.I‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg c.2.2.1]
    exact c.2.2.2
  exact (norm_add_le _ _).trans (by linarith)

/-- Lipschitz bound `‖cubeCoeff (u j) - cubeCoeff (v j)‖ ≤ 2 * dist u v` on `CubeAlphabet q`. -/
theorem norm_cubeCoeff_sub_le {q : ℕ} (u v : CubeAlphabet q) (j : Fin q) :
    ‖cubeCoeff (u j) - cubeCoeff (v j)‖ ≤ 2 * dist u v := by
  rw [cubeCoeff_def, cubeCoeff_def]
  have hrew : ((u j).1.1 : ℂ) + ((u j).2.1 : ℂ) * Complex.I -
      (((v j).1.1 : ℂ) + ((v j).2.1 : ℂ) * Complex.I) =
      (((u j).1.1 - (v j).1.1 : ℝ) : ℂ) + (((u j).2.1 - (v j).2.1 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hrew]
  have hd : dist (u j) (v j) ≤ dist u v := dist_le_pi_dist u v j
  rw [Prod.dist_eq] at hd
  have h1 : ‖(((u j).1.1 - (v j).1.1 : ℝ) : ℂ)‖ ≤ dist u v := by
    rw [Complex.norm_real]
    exact ((le_max_left _ _).trans hd)
  have h2 : ‖(((u j).2.1 - (v j).2.1 : ℝ) : ℂ) * Complex.I‖ ≤ dist u v := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    exact ((le_max_right _ _).trans hd)
  exact (norm_add_le _ _).trans (by linarith)

/-- Lattice shift $-\frac{p}{q}(n q + j) + i$ appearing in the signal series. -/
def signalShift {a b s : ℝ} (P : SignalParams a b s) (n : ℤ) (j : Fin P.q)
    (i : ZMod P.p) : ℝ :=
  -((P.p : ℝ) / (P.q : ℝ)) * ((n : ℝ) * (P.q : ℝ) + (j : ℝ)) + (i.val : ℝ)

/-- Definitional equation for `signalShift`. -/
theorem signalShift_def {a b s : ℝ} (P : SignalParams a b s) (n : ℤ) (j : Fin P.q)
    (i : ZMod P.p) :
    signalShift P n j i =
      -((P.p : ℝ) / (P.q : ℝ)) * ((n : ℝ) * (P.q : ℝ) + (j : ℝ)) + (i.val : ℝ) := by
  rfl

/-- Algebraic rearrangement of `x + signalShift P n j i` separating the `p * n` lattice step. -/
theorem signalShift_add_eq {a b s : ℝ} (P : SignalParams a b s) (x : ℝ) (n : ℤ)
    (j : Fin P.q) (i : ZMod P.p) :
    x + signalShift P n j i =
      (x - ((P.p : ℝ) / (P.q : ℝ)) * (j : ℝ) + (i.val : ℝ)) - (P.p : ℝ) * (n : ℝ) := by
  have hq : (P.q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := P.hq_pos; omega)
  rw [signalShift_def]; field_simp; ring

/-- Summability of the kernel norm row `∑ j, ‖K.fn (x + signalShift P n j i)‖` over `n : ℤ`. -/
theorem summable_kernel_row {a b s : ℝ} (P : SignalParams a b s) (K : InterpolationKernel P)
    (x : ℝ) (i : ZMod P.p) :
    Summable (fun n : ℤ ↦ ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j i)‖) := by
  have hp : (1 : ℝ) ≤ P.p := by exact_mod_cast P.p_pos
  have hj : ∀ j : Fin P.q, Summable (fun n : ℤ ↦ ‖K.fn (x + signalShift P n j i)‖) := fun j ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_shift_quad hp (x - ((P.p : ℝ) / (P.q : ℝ)) * (j : ℝ) + (i.val : ℝ))).mul_left
        K.C₁)
    rw [signalShift_add_eq]
    simpa [div_eq_mul_inv] using K.hdecay _
  exact summable_sum fun j _ ↦ hj j

/-- Finite-subset bound for the kernel norm row by `signalNormConst P K / 2`. -/
theorem sum_kernel_row_le {a b s : ℝ} (P : SignalParams a b s) (K : InterpolationKernel P)
    (x : ℝ) (i : ZMod P.p) (S : Finset ℤ) :
    ∑ n ∈ S, ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j i)‖ ≤ signalNormConst P K / 2 := by
  have hp : (1 : ℝ) ≤ P.p := by exact_mod_cast P.p_pos
  rw [Finset.sum_comm]
  have hj_le : ∀ j ∈ (Finset.univ : Finset (Fin P.q)),
      ∑ n ∈ S, ‖K.fn (x + signalShift P n j i)‖ ≤
        K.C₁ * (2 + 2 * ∑' k : ℕ, 1 / (1 + (k : ℝ) ^ 2)) := fun j _ ↦ by
    calc ∑ n ∈ S, ‖K.fn (x + signalShift P n j i)‖
        ≤ ∑ n ∈ S, K.C₁ * (1 / (1 +
            ((x - ((P.p : ℝ) / (P.q : ℝ)) * (j : ℝ) + (i.val : ℝ)) -
              (P.p : ℝ) * (n : ℝ)) ^ 2)) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [signalShift_add_eq, mul_one_div]
          exact K.hdecay _
      _ = K.C₁ * ∑ n ∈ S, 1 / (1 +
            ((x - ((P.p : ℝ) / (P.q : ℝ)) * (j : ℝ) + (i.val : ℝ)) -
              (P.p : ℝ) * (n : ℝ)) ^ 2) := by rw [← Finset.mul_sum]
      _ ≤ K.C₁ * (2 + 2 * ∑' k : ℕ, 1 / (1 + (k : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (sum_shift_quad_le hp _ S) K.hC₁_pos.le
  calc ∑ j : Fin P.q, ∑ n ∈ S, ‖K.fn (x + signalShift P n j i)‖
      ≤ ∑ _ : Fin P.q, K.C₁ * (2 + 2 * ∑' k : ℕ, 1 / (1 + (k : ℝ) ^ 2)) :=
        Finset.sum_le_sum hj_le
    _ = (P.q : ℝ) * (K.C₁ * (2 + 2 * ∑' k : ℕ, 1 / (1 + (k : ℝ) ^ 2))) := by simp
    _ = signalNormConst P K / 2 := by rw [signalNormConst_def]; ring

/-- Uniform bound on the full kernel norm series by `signalNormConst P K / 2`. -/
theorem tsum_kernel_row_le {a b s : ℝ} (P : SignalParams a b s) (K : InterpolationKernel P)
    (x : ℝ) (i : ZMod P.p) :
    ∑' n : ℤ, ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j i)‖ ≤ signalNormConst P K / 2 :=
  (summable_kernel_row P K x i).tsum_le_of_sum_le (sum_kernel_row_le P K x i)

private def signalTerm {a b s : ℝ} (P : SignalParams a b s) (K : InterpolationKernel P)
    (u : toeplitzSubshift P.q P.ratio × ZMod P.p) (n : ℤ) : ℝ →ᵇ ℂ :=
  ∑ j : Fin P.q,
    ((cubeCoeff (u.1.1 n j) / (signalNormConst P K : ℂ)) •
      K.fn.toBoundedContinuousFunction.translate (signalShift P n j u.2))

private theorem signalTerm_apply {a b s : ℝ} (P : SignalParams a b s) (K : InterpolationKernel P)
    (u : toeplitzSubshift P.q P.ratio × ZMod P.p) (n : ℤ) (x : ℝ) :
    signalTerm P K u n x =
      (1 / (signalNormConst P K : ℂ)) *
        ∑ j : Fin P.q, cubeCoeff (u.1.1 n j) * K.fn (x + signalShift P n j u.2) := by
  simp only [signalTerm, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply,
    BoundedContinuousFunction.translate_apply, SchwartzMap.toBoundedContinuousFunction_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem isBandLimitedOn_signalTerm {a b s : ℝ} (P : SignalParams a b s)
    (K : InterpolationKernel P) (u : toeplitzSubshift P.q P.ratio × ZMod P.p) (n : ℤ) :
    (signalTerm P K u n).IsBandLimitedOn (Set.Icc (a + P.ε₀) b) :=
  BoundedContinuousFunction.isBandLimitedOn_sum Finset.univ fun j _ ↦
    (K.hbl.translate (signalShift P n j u.2)).smul _

private theorem summable_signalTerm_norm {a b s : ℝ} (P : SignalParams a b s)
    (K : InterpolationKernel P) (u : toeplitzSubshift P.q P.ratio × ZMod P.p) (x : ℝ) :
    Summable (fun n : ℤ ↦ ‖signalTerm P K u n x‖) := by
  have hC : 0 < signalNormConst P K := signalNormConst_pos P K
  refine ((summable_kernel_row P K x u.2).mul_left (2 / signalNormConst P K)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
  rw [signalTerm_apply, norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hC.le]
  calc (signalNormConst P K)⁻¹ *
        ‖∑ j : Fin P.q, cubeCoeff (u.1.1 n j) * K.fn (x + signalShift P n j u.2)‖
      ≤ (signalNormConst P K)⁻¹ *
          ∑ j : Fin P.q, ‖cubeCoeff (u.1.1 n j) * K.fn (x + signalShift P n j u.2)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hC.le)
    _ ≤ (signalNormConst P K)⁻¹ *
          ∑ j : Fin P.q, 2 * ‖K.fn (x + signalShift P n j u.2)‖ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (inv_nonneg.mpr hC.le)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_cubeCoeff_le_two _) (norm_nonneg _)
    _ = (2 / signalNormConst P K) * ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j u.2)‖ := by
        rw [← Finset.mul_sum]; ring

private theorem summable_signalTerm {a b s : ℝ} (P : SignalParams a b s)
    (K : InterpolationKernel P) (u : toeplitzSubshift P.q P.ratio × ZMod P.p) (x : ℝ) :
    Summable (fun n : ℤ ↦ signalTerm P K u n x) :=
  (summable_signalTerm_norm P K u x).of_norm

private theorem sum_signalTerm_norm_le_one {a b s : ℝ} (P : SignalParams a b s)
    (K : InterpolationKernel P) (u : toeplitzSubshift P.q P.ratio × ZMod P.p)
    (S : Finset ℤ) (x : ℝ) :
    ‖∑ n ∈ S, signalTerm P K u n x‖ ≤ 1 := by
  have hC : 0 < signalNormConst P K := signalNormConst_pos P K
  calc ‖∑ n ∈ S, signalTerm P K u n x‖
      ≤ ∑ n ∈ S, ‖signalTerm P K u n x‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ S, (2 / signalNormConst P K) *
          ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j u.2)‖ := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [signalTerm_apply, norm_mul, one_div, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hC.le]
        calc (signalNormConst P K)⁻¹ *
              ‖∑ j : Fin P.q, cubeCoeff (u.1.1 n j) * K.fn (x + signalShift P n j u.2)‖
            ≤ (signalNormConst P K)⁻¹ *
                ∑ j : Fin P.q, 2 * ‖K.fn (x + signalShift P n j u.2)‖ := by
              refine mul_le_mul_of_nonneg_left
                ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)) (inv_nonneg.mpr hC.le)
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (norm_cubeCoeff_le_two _) (norm_nonneg _)
          _ = (2 / signalNormConst P K) * ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j u.2)‖ := by
              rw [← Finset.mul_sum]; ring
    _ = (2 / signalNormConst P K) *
          ∑ n ∈ S, ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j u.2)‖ := by rw [← Finset.mul_sum]
    _ ≤ (2 / signalNormConst P K) * (signalNormConst P K / 2) :=
        mul_le_mul_of_nonneg_left (sum_kernel_row_le P K x u.2 S) (by positivity)
    _ = 1 := by field_simp [hC.ne']

private theorem norm_tsum_sub_Icc_le {g : ℤ → ℂ} {B : ℤ → ℝ} (hB_nn : ∀ n, 0 ≤ B n)
    (hB_sum : Summable B) (L : ℕ) (hg : ∀ n : ℤ, L < n.natAbs → ‖g n‖ ≤ B n) :
    ‖(∑' n : ℤ, g n) - ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), g n‖ ≤
      ∑' n : ℤ, if L < n.natAbs then B n else 0 := by
  let s := Finset.Icc (-(L : ℤ)) (L : ℤ)
  have hg_sum : Summable g := by
    let B' : ℤ → ℝ := fun n ↦ if L < n.natAbs then B n else ‖g n‖
    have hfin : Summable (fun n : ℤ ↦ if n ∈ s then ‖g n‖ else 0) :=
      summable_of_ne_finset_zero (s := s) fun n hn ↦ by simp [hn]
    have hB'_sum : Summable B' := by
      refine (hB_sum.add hfin).of_nonneg_of_le
        (fun n ↦ by dsimp [B']; split_ifs <;> [exact hB_nn n; exact norm_nonneg _]) fun n ↦ ?_
      dsimp [B']
      by_cases hn : L < n.natAbs
      · simp only [hn, ite_true]
        exact le_add_of_nonneg_right (by split_ifs <;> positivity)
      · have hmem : n ∈ s := Finset.mem_Icc.mpr (by
          rcases Int.natAbs_eq n with hn_eq | hn_eq <;> omega)
        simp only [hn, ite_false, hmem, ite_true]
        exact le_add_of_nonneg_left (hB_nn n)
    exact Summable.of_norm_bounded hB'_sum fun n ↦ by
      dsimp [B']; split_ifs with h
      · exact hg n h
      · exact le_rfl
  let tailB : ℤ → ℝ := fun n ↦ if L < n.natAbs then B n else 0
  have htailB_sum : Summable tailB :=
    hB_sum.of_nonneg_of_le (fun n ↦ by dsimp [tailB]; split_ifs <;> [exact hB_nn n; exact le_rfl])
      fun n ↦ by dsimp [tailB]; split_ifs <;> [exact le_rfl; exact hB_nn n]
  have htend : Tendsto (fun t : Finset ℤ ↦ ‖(∑ n ∈ t, g n) - ∑ n ∈ s, g n‖) atTop
      (𝓝 ‖(∑' n : ℤ, g n) - ∑ n ∈ s, g n‖) :=
    Tendsto.norm (Filter.Tendsto.sub hg_sum.hasSum tendsto_const_nhds)
  have hev : ∀ᶠ t : Finset ℤ in atTop,
      ‖(∑ n ∈ t, g n) - ∑ n ∈ s, g n‖ ≤ ∑' n : ℤ, tailB n := by
    refine Filter.eventually_atTop.mpr ⟨s, fun t hst ↦ ?_⟩
    have hdiff : (∑ n ∈ t, g n) - ∑ n ∈ s, g n = ∑ n ∈ t \ s, g n := by
      rw [← Finset.sum_sdiff hst, add_sub_cancel_right]
    rw [hdiff]
    calc ‖∑ n ∈ t \ s, g n‖ ≤ ∑ n ∈ t \ s, ‖g n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ t \ s, tailB n := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hnot : n ∉ s := (Finset.mem_sdiff.mp hn).2
          have hgt : L < n.natAbs := by
            by_contra hle
            exact hnot (Finset.mem_Icc.mpr (by
              rcases Int.natAbs_eq n with hn_eq | hn_eq <;> omega))
          dsimp [tailB]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h]; exact hg n hgt
      _ ≤ ∑' n : ℤ, tailB n :=
          htailB_sum.sum_le_tsum _ fun n _ ↦ by
            dsimp [tailB]; split_ifs <;> [exact hB_nn n; exact le_rfl]
  exact le_of_tendsto htend hev

private theorem tendsto_Icc_sum_of_summable {E : Type*} [NormedAddCommGroup E]
    {g : ℤ → E} (hg : Summable g) :
    Tendsto (fun L : ℕ ↦ ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), g n) atTop (𝓝 (∑' n : ℤ, g n)) := by
  have hfin : Tendsto (fun L : ℕ ↦ Finset.Icc (-(L : ℤ)) (L : ℤ)) atTop
      (atTop : Filter (Finset ℤ)) :=
    tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun L hL n hn ↦ by
      rw [Finset.mem_Icc]
      have hle : n.natAbs ≤ s.sup Int.natAbs := Finset.le_sup hn
      rcases Int.natAbs_eq n with hn_eq | hn_eq <;> omega⟩
  exact hg.hasSum.comp hfin

/-- Uniform tail estimate on compact intervals `[-R, R]` for the kernel grid series. -/
theorem exists_uniform_kernel_tail {a b s : ℝ} (P : SignalParams a b s)
    (K : InterpolationKernel P) (R : ℝ) (_hR : 0 ≤ R) {η : ℝ} (hη : 0 < η) :
    ∃ L : ℕ, ∀ x ∈ Set.Icc (-R) R, ∀ i : ZMod P.p, ∀ L' ≥ L,
      ∑' n : ℤ, (if L' < n.natAbs then
        ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j i)‖ else 0) < η := by
  have : NeZero P.p := P.neZero_p
  have hp : (1 : ℝ) ≤ P.p := by exact_mod_cast P.p_pos
  have hq : 0 < P.q := by have := P.hq_pos; omega
  let bound : ℝ := R + 2 * (P.p : ℝ)
  let M : ℕ := 2 * Nat.ceil bound + 1
  let B : ℤ → ℝ := fun n ↦
    if n = 0 then 0 else (4 * (P.q : ℝ) * K.C₁) / ((n : ℝ) ^ 2)
  have hB_nn : ∀ n : ℤ, 0 ≤ B n := fun n ↦ by
    dsimp [B]; split_ifs
    · exact le_rfl
    · have := K.hC₁_pos; positivity
  have hB_sum : Summable B := by
    have hp_sum : Summable (fun n : ℤ ↦ 1 / (1 + (n : ℝ) ^ 2)) := summable_inv_one_add_sq_int
    refine (hp_sum.mul_left (8 * (P.q : ℝ) * K.C₁)).of_nonneg_of_le hB_nn fun n ↦ ?_
    dsimp [B]; split_ifs with hn
    · have := K.hC₁_pos; positivity
    · have hn_abs : (1 : ℝ) ≤ |(n : ℝ)| := by
        exact_mod_cast (show (1 : ℤ) ≤ |n| from Int.one_le_abs hn)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have := sq_abs (n : ℝ)
        nlinarith
      have hsq : 1 + (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by linarith
      calc (4 * (P.q : ℝ) * K.C₁) / (n : ℝ) ^ 2
          = (8 * (P.q : ℝ) * K.C₁) / (2 * (n : ℝ) ^ 2) := by ring
        _ ≤ (8 * (P.q : ℝ) * K.C₁) / (1 + (n : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left (by have := K.hC₁_pos; positivity) (by positivity) hsq
        _ = (8 * (P.q : ℝ) * K.C₁) * (1 / (1 + (n : ℝ) ^ 2)) := by ring
  have htail_lim : Tendsto
      (fun L : ℕ ↦ ∑' n : ℤ, if L < n.natAbs then B n else 0) atTop (𝓝 0) := by
    have hsplit : ∀ L : ℕ,
        (∑' n : ℤ, if L < n.natAbs then B n else 0) =
          (∑' n : ℤ, B n) - ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), B n := fun L ↦ by
      have hadd : (fun n : ℤ ↦ B n) =
          fun n ↦ (if n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) then B n else 0) +
            (if L < n.natAbs then B n else 0) := by
        ext n
        by_cases hn : L < n.natAbs
        · have hnot : n ∉ Finset.Icc (-(L : ℤ)) (L : ℤ) := by
            rw [Finset.mem_Icc]
            rcases Int.natAbs_eq n with hn_eq | hn_eq <;> omega
          simp [hn, hnot]
        · have hmem : n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) :=
            Finset.mem_Icc.mpr (by rcases Int.natAbs_eq n with hn_eq | hn_eq <;> omega)
          simp [hn, hmem]
      have hs1 :
          Summable (fun n : ℤ ↦ if n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) then B n else 0) :=
        summable_of_ne_finset_zero (s := Finset.Icc (-(L : ℤ)) (L : ℤ)) fun n hn ↦ by simp [hn]
      have hs2 : Summable (fun n : ℤ ↦ if L < n.natAbs then B n else 0) :=
        hB_sum.of_nonneg_of_le (fun n ↦ by split_ifs <;> [exact hB_nn n; exact le_rfl])
          fun n ↦ by split_ifs <;> [exact le_rfl; exact hB_nn n]
      have hsum_eq :
          (∑' n : ℤ, if n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) then B n else 0) =
            ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), B n := by
        rw [tsum_eq_sum (s := Finset.Icc (-(L : ℤ)) (L : ℤ)) fun n hn ↦ by simp [hn]]
        exact Finset.sum_congr rfl fun n hn ↦ by simp [hn]
      have hts : ∑' n : ℤ, B n =
          (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), B n) +
            ∑' n : ℤ, if L < n.natAbs then B n else 0 := by
        conv_lhs => rw [hadd]
        rw [hs1.tsum_add hs2, hsum_eq]
      linarith
    simp_rw [hsplit]
    have ht : Tendsto (fun L : ℕ ↦ (∑' n : ℤ, B n) - ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), B n)
        atTop (𝓝 ((∑' n : ℤ, B n) - ∑' n : ℤ, B n)) :=
      Filter.Tendsto.sub tendsto_const_nhds (tendsto_Icc_sum_of_summable hB_sum)
    simpa only [sub_self] using ht
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp ((tendsto_order.mp htail_lim).2 η hη)
  refine ⟨max M L₁, fun x hx i L' hL' ↦ ?_⟩
  have hB_lt : (∑' n : ℤ, if L' < n.natAbs then B n else 0) < η := by
    have hle : (∑' n : ℤ, if L' < n.natAbs then B n else 0) ≤
        ∑' n : ℤ, if L₁ < n.natAbs then B n else 0 := by
      have hs1 : Summable (fun n : ℤ ↦ if L' < n.natAbs then B n else 0) :=
        hB_sum.of_nonneg_of_le (fun n ↦ by split_ifs <;> [exact hB_nn n; exact le_rfl])
          fun n ↦ by split_ifs <;> [exact le_rfl; exact hB_nn n]
      have hs2 : Summable (fun n : ℤ ↦ if L₁ < n.natAbs then B n else 0) :=
        hB_sum.of_nonneg_of_le (fun n ↦ by split_ifs <;> [exact hB_nn n; exact le_rfl])
          fun n ↦ by split_ifs <;> [exact le_rfl; exact hB_nn n]
      refine hs1.tsum_le_tsum (fun n ↦ ?_) hs2
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (lt_of_le_of_lt (le_trans (le_max_right M L₁) hL') h1) h2
      · exact hB_nn n
      · exact le_rfl
    exact hle.trans_lt (hL₁ L₁ le_rfl)
  have hsum_le :
      (∑' n : ℤ, if L' < n.natAbs then
        ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j i)‖ else 0) ≤
      ∑' n : ℤ, if L' < n.natAbs then B n else 0 := by
    have hs1 : Summable (fun n : ℤ ↦ if L' < n.natAbs then
        ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j i)‖ else 0) :=
      (summable_kernel_row P K x i).of_nonneg_of_le
        (fun n ↦ by
          split_ifs <;> [exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _; exact le_rfl])
        (fun n ↦ by
          split_ifs <;> [exact le_rfl; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _])
    have hs2 : Summable (fun n : ℤ ↦ if L' < n.natAbs then B n else 0) :=
      hB_sum.of_nonneg_of_le (fun n ↦ by split_ifs <;> [exact hB_nn n; exact le_rfl])
        fun n ↦ by split_ifs <;> [exact le_rfl; exact hB_nn n]
    refine hs1.tsum_le_tsum (fun n ↦ ?_) hs2
    split_ifs with hn
    · have hn_gt : M < n.natAbs := lt_of_le_of_lt (le_trans (le_max_left M L₁) hL') hn
      have hn_ne : n ≠ 0 := by omega
      have hceil : bound ≤ Nat.ceil bound := Nat.le_ceil bound
      have hn_abs : 2 * bound < (n.natAbs : ℝ) := by
        have : (M : ℝ) < (n.natAbs : ℝ) := by exact_mod_cast hn_gt
        dsimp [M] at this; push_cast at this; linarith
      dsimp [B]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn_ne]
      have hj_le : ∀ j ∈ (Finset.univ : Finset (Fin P.q)),
          ‖K.fn (x + signalShift P n j i)‖ ≤ 4 * K.C₁ / (n : ℝ) ^ 2 := fun j _ ↦ by
        let y := x - ((P.p : ℝ) / (P.q : ℝ)) * (j : ℝ) + (i.val : ℝ)
        have hy_abs : |y| ≤ bound := by
          have hx_abs : |x| ≤ R := abs_le.mpr hx
          have hj_lt : (j : ℝ) ≤ (P.q : ℝ) := by exact_mod_cast j.2.le
          have hi_lt : (i.val : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast (ZMod.val_lt i).le
          have hq_pos : (0 : ℝ) < P.q := Nat.cast_pos.mpr hq
          have hj_bound : |((P.p : ℝ) / (P.q : ℝ)) * (j : ℝ)| ≤ (P.p : ℝ) := by
            rw [abs_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ hq_pos]
            exact mul_le_mul_of_nonneg_left hj_lt (by positivity)
          have hi_bound : |(i.val : ℝ)| ≤ (P.p : ℝ) := by
            rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hi_lt
          calc |y| ≤ |x - ((P.p : ℝ) / (P.q : ℝ)) * (j : ℝ)| + |(i.val : ℝ)| := abs_add_le _ _
            _ ≤ (|x| + |((P.p : ℝ) / (P.q : ℝ)) * (j : ℝ)|) + |(i.val : ℝ)| := by
                gcongr; exact abs_sub _ _
            _ ≤ R + (P.p : ℝ) + (P.p : ℝ) := by linarith
            _ = bound := by dsimp [bound]; ring
        have hna_eq : (n.natAbs : ℝ) = |(n : ℝ)| := by
          rcases Int.natAbs_eq n with hn_eq | hn_eq
          · have h1 : (n : ℝ) = (n.natAbs : ℝ) := by
              simpa using congrArg (Int.cast (R := ℝ)) hn_eq
            rw [h1, abs_of_nonneg (Nat.cast_nonneg _)]
          · have h1 : (n : ℝ) = -(n.natAbs : ℝ) := by
              simpa using congrArg (Int.cast (R := ℝ)) hn_eq
            rw [h1, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
        have hpn_abs : (n.natAbs : ℝ) ≤ |(P.p : ℝ) * (n : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg P.p), ← hna_eq]
          exact le_mul_of_one_le_left (Nat.cast_nonneg _) hp
        have hdiff_abs : (n.natAbs : ℝ) / 2 ≤ |y - (P.p : ℝ) * (n : ℝ)| := by
          have h1 := abs_sub_abs_le_abs_sub ((P.p : ℝ) * (n : ℝ)) y
          rw [abs_sub_comm] at h1
          linarith [le_abs_self ((P.p : ℝ) * (n : ℝ))]
        have hsq : (n : ℝ) ^ 2 / 4 ≤ (y - (P.p : ℝ) * (n : ℝ)) ^ 2 := by
          have hna : (n.natAbs : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
            rw [hna_eq, sq_abs]
          have hsq1 : ((n.natAbs : ℝ) / 2) ^ 2 ≤ |y - (P.p : ℝ) * (n : ℝ)| ^ 2 := by
            nlinarith [Nat.cast_nonneg (α := ℝ) n.natAbs]
          rw [sq_abs] at hsq1
          linarith [show ((n.natAbs : ℝ) / 2) ^ 2 = (n : ℝ) ^ 2 / 4 by rw [← hna]; ring]
        have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
          have : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn_ne
          positivity
        rw [signalShift_add_eq]
        refine (K.hdecay (y - (P.p : ℝ) * (n : ℝ))).trans ?_
        calc K.C₁ / (1 + (y - (P.p : ℝ) * (n : ℝ)) ^ 2)
            ≤ K.C₁ / ((n : ℝ) ^ 2 / 4) :=
              div_le_div_of_nonneg_left K.hC₁_pos.le (by positivity) (by linarith)
          _ = 4 * K.C₁ / (n : ℝ) ^ 2 := by ring
      calc ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j i)‖
          ≤ ∑ _ : Fin P.q, 4 * K.C₁ / (n : ℝ) ^ 2 := Finset.sum_le_sum hj_le
        _ = (4 * (P.q : ℝ) * K.C₁) / (n : ℝ) ^ 2 := by simp; ring
    · exact le_rfl
  exact hsum_le.trans_lt hB_lt

private def signalEvalRaw {a b s : ℝ} (P : SignalParams a b s) (K : InterpolationKernel P)
    (u : toeplitzSubshift P.q P.ratio × ZMod P.p) (x : ℝ) : ℂ :=
  (1 / (signalNormConst P K : ℂ)) *
    ∑' n : ℤ, ∑ j : Fin P.q, cubeCoeff (u.1.1 n j) * K.fn (x + signalShift P n j u.2)

private theorem signalEvalRaw_eq_tsum_signalTerm {a b s : ℝ} (P : SignalParams a b s)
    (K : InterpolationKernel P) (u : toeplitzSubshift P.q P.ratio × ZMod P.p) (x : ℝ) :
    signalEvalRaw P K u x = ∑' n : ℤ, signalTerm P K u n x := by
  dsimp [signalEvalRaw]
  simp_rw [signalTerm_apply]
  exact tsum_mul_left.symm

private theorem signalPartial_tendstoUniformlyOn {a b s : ℝ} (P : SignalParams a b s)
    (K : InterpolationKernel P) (u : toeplitzSubshift P.q P.ratio × ZMod P.p) (R : ℝ)
    (hR : 0 ≤ R) :
    TendstoUniformlyOn
      (fun L : ℕ ↦
        fun x : ℝ ↦ ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), signalTerm P K u n x)
      (signalEvalRaw P K u) atTop (Set.Icc (-R) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hC : 0 < signalNormConst P K := signalNormConst_pos P K
  obtain ⟨L₀, hL₀⟩ := exists_uniform_kernel_tail P K R hR
    (show 0 < ε * signalNormConst P K / 4 by positivity)
  refine Filter.eventually_atTop.mpr ⟨L₀, fun L hL x hx ↦ ?_⟩
  rw [Complex.dist_eq, signalEvalRaw_eq_tsum_signalTerm]
  let B : ℤ → ℝ := fun n ↦ (2 / signalNormConst P K) *
    ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j u.2)‖
  have hB_nn : ∀ n, 0 ≤ B n := fun n ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hB_sum : Summable B := (summable_kernel_row P K x u.2).mul_left _
  have hnorm_le := norm_tsum_sub_Icc_le (g := fun n ↦ signalTerm P K u n x) hB_nn hB_sum L
      fun n _ ↦ by
    rw [signalTerm_apply, norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hC.le]
    dsimp [B]
    calc (signalNormConst P K)⁻¹ *
          ‖∑ j : Fin P.q, cubeCoeff (u.1.1 n j) * K.fn (x + signalShift P n j u.2)‖
        ≤ (signalNormConst P K)⁻¹ *
            ∑ j : Fin P.q, ‖cubeCoeff (u.1.1 n j) * K.fn (x + signalShift P n j u.2)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hC.le)
      _ ≤ (signalNormConst P K)⁻¹ *
            ∑ j : Fin P.q, 2 * ‖K.fn (x + signalShift P n j u.2)‖ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (inv_nonneg.mpr hC.le)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (norm_cubeCoeff_le_two _) (norm_nonneg _)
      _ = (2 / signalNormConst P K) * ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j u.2)‖ := by
          rw [← Finset.mul_sum]; ring
  have htail_eq :
      (∑' n : ℤ, if L < n.natAbs then B n else 0) =
        (2 / signalNormConst P K) *
          ∑' n : ℤ, if L < n.natAbs then
            ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j u.2)‖ else 0 := by
    rw [← tsum_mul_left]
    congr 1 with n
    dsimp [B]; split_ifs <;> ring
  have htail_lt := hL₀ x hx u.2 L hL
  rw [htail_eq] at hnorm_le
  have hmul : (2 / signalNormConst P K) *
      ∑' n : ℤ, (if L < n.natAbs then
        ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j u.2)‖ else 0) <
      (2 / signalNormConst P K) * (ε * signalNormConst P K / 4) :=
    mul_lt_mul_of_pos_left htail_lt (by positivity)
  have hhalf : (2 / signalNormConst P K) * (ε * signalNormConst P K / 4) = ε / 2 := by
    field_simp [hC.ne']; ring
  linarith

private theorem continuous_signalEvalRaw {a b s : ℝ} (P : SignalParams a b s)
    (K : InterpolationKernel P) (u : toeplitzSubshift P.q P.ratio × ZMod P.p) :
    Continuous (signalEvalRaw P K u) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  set R : ℝ := |x₀| + 1
  have hR : 0 ≤ R := by positivity
  have hunif := signalPartial_tendstoUniformlyOn P K u R hR
  have hcontL : ∀ L : ℕ, ContinuousOn (fun x : ℝ ↦
      ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), signalTerm P K u n x) (Set.Icc (-R) R) := fun L ↦ by
    have h : (fun x : ℝ ↦ ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), signalTerm P K u n x) =
        ⇑(∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), signalTerm P K u n) := by
      ext x; simp only [FunLike.coe_sum, Finset.sum_apply]
    rw [h]
    exact (BoundedContinuousFunction.continuous _).continuousOn
  have hcont : ContinuousOn (signalEvalRaw P K u) (Set.Icc (-R) R) :=
    hunif.continuousOn (Filter.Eventually.of_forall hcontL).frequently
  refine hcont.continuousAt (Icc_mem_nhds ?_ ?_)
  · linarith [neg_le_abs x₀]
  · linarith [le_abs_self x₀]

private theorem norm_signalEvalRaw_le_one {a b s : ℝ} (P : SignalParams a b s)
    (K : InterpolationKernel P) (u : toeplitzSubshift P.q P.ratio × ZMod P.p) (x : ℝ) :
    ‖signalEvalRaw P K u x‖ ≤ 1 := by
  rw [signalEvalRaw_eq_tsum_signalTerm]
  have htend :
      Tendsto (fun L : ℕ ↦ ‖∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), signalTerm P K u n x‖)
        atTop (𝓝 ‖∑' n : ℤ, signalTerm P K u n x‖) :=
    (tendsto_Icc_sum_of_summable (summable_signalTerm P K u x)).norm
  exact le_of_tendsto htend
    (Filter.Eventually.of_forall fun L ↦ sum_signalTerm_norm_le_one P K u _ x)

/-- Continuous band-limited signal in $\mathcal{B}^{\mathbb{C}}([a + \varepsilon_0, b])$
associated to a point $(a, i) \in Y \times \mathbb{Z}_p$ via the interpolation kernel $K$. -/
def signalOfPoint {a b s : ℝ} (P : SignalParams a b s) (K : InterpolationKernel P)
    (u : toeplitzSubshift P.q P.ratio × ZMod P.p) :
    BoundedContinuousFunction.BernsteinSpace (Set.Icc (a + P.ε₀) b) :=
  let bcf : ℝ →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (signalEvalRaw P K u)
      (continuous_signalEvalRaw P K u) 1 (norm_signalEvalRaw_le_one P K u)
  ⟨bcf, (BoundedContinuousFunction.norm_le zero_le_one).mpr (norm_signalEvalRaw_le_one P K u),
    BoundedContinuousFunction.isBandLimitedOn_of_tendsto
      (F := fun L : ℕ ↦ ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), signalTerm P K u n)
      (f := bcf) (M := 1)
      (fun L ↦ (BoundedContinuousFunction.norm_le zero_le_one).mpr
        fun x ↦ by
          simpa using sum_signalTerm_norm_le_one P K u (Finset.Icc (-(L : ℤ)) (L : ℤ)) x)
      (fun L ↦ BoundedContinuousFunction.isBandLimitedOn_sum _ fun n _ ↦
        isBandLimitedOn_signalTerm P K u n)
      (fun x ↦ by
        simp only [FunLike.coe_sum, Finset.sum_apply]
        change Tendsto (fun L : ℕ ↦ ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), signalTerm P K u n x)
          atTop (𝓝 (signalEvalRaw P K u x))
        rw [signalEvalRaw_eq_tsum_signalTerm]
        exact tendsto_Icc_sum_of_summable (summable_signalTerm P K u x))⟩

/-- Pointwise evaluation of `signalOfPoint P K u`. -/
@[simp, grind =]
theorem signalOfPoint_coe_apply {a b s : ℝ} (P : SignalParams a b s) (K : InterpolationKernel P)
    (u : toeplitzSubshift P.q P.ratio × ZMod P.p) (x : ℝ) :
    (signalOfPoint P K u).1 x =
      (1 / (signalNormConst P K : ℂ)) *
        ∑' n : ℤ, ∑ j : Fin P.q,
          (((u.1.1 n j).1.1 : ℂ) + ((u.1.1 n j).2.1 : ℂ) * Complex.I) *
            K.fn (x - ((P.p : ℝ) / (P.q : ℝ)) * ((n : ℝ) * (P.q : ℝ) + (j : ℝ)) +
              (u.2.val : ℝ)) := by
  dsimp [signalOfPoint, signalEvalRaw]
  congr 2
  ext n
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cubeCoeff_def, signalShift_def]
  congr 2
  ring

end Papers.arxiv_2204_03902
