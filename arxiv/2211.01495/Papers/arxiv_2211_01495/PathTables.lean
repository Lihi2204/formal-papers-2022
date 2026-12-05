/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Albright, Kimberly P. Hadaway, Ari
   Holcombe Pomerance, Joel Jeffries, Kate J. Lorenzen, Abigail K. Nix, "On the Edge Derivative
   of the Normalized Laplacian with Applications to Kemeny's Constant", arXiv:2211.01495v1,
   https://arxiv.org/abs/2211.01495. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.KemenyPerturbation

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2211_01495.RankOneUpdate
import Papers.arxiv_2211_01495.RationalCore

/-!
# Closed-Form Path-Graph Integer Core and Section 3.2 Numerical Tables (Tables 2 & 3)

Closed-form integer pseudoinverse core for `SimpleGraph.pathGraph n` (`2 ≤ n`) and Section 3.2
Tables 2–3 (`fig:min-dk`, `fig:eight-ninths`) of `arXiv:2211.01495v1` under standard Lean axioms.
-/

public section
noncomputable section

open Finset Matrix
open SimpleGraph (pathGraph pathEndPair kemenyEdgeDeriv kemenyConstant)

namespace Papers.arxiv_2211_01495

/-! ### 1. Finite Integer Power Sums and Path-Graph Neighbor Identities -/

private lemma two_mul_sum_range_id (k : ℕ) :
    2 * ∑ i ∈ range k, (i : ℤ) = (k : ℤ) * ((k : ℤ) - 1) :=
  Nat.rec (by simp) (fun k ih ↦ by rw [sum_range_succ, mul_add, ih]; push_cast; ring) k

private lemma six_mul_sum_range_sq (k : ℕ) :
    6 * ∑ i ∈ range k, (i : ℤ) ^ 2 = (k : ℤ) * ((k : ℤ) - 1) * (2 * (k : ℤ) - 1) :=
  Nat.rec (by simp) (fun k ih ↦ by rw [sum_range_succ, mul_add, ih]; push_cast; ring) k

private lemma four_mul_sum_range_cube (k : ℕ) :
    4 * ∑ i ∈ range k, (i : ℤ) ^ 3 = (k : ℤ) ^ 2 * ((k : ℤ) - 1) ^ 2 :=
  Nat.rec (by simp) (fun k ih ↦ by rw [sum_range_succ, mul_add, ih]; push_cast; ring) k

private lemma thirty_mul_sum_range_pow_four (k : ℕ) :
    30 * ∑ i ∈ range k, (i : ℤ) ^ 4 =
      (k : ℤ) * ((k : ℤ) - 1) * (2 * (k : ℤ) - 1) * (3 * (k : ℤ) ^ 2 - 3 * (k : ℤ) - 1) :=
  Nat.rec (by simp) (fun k ih ↦ by rw [sum_range_succ, mul_add, ih]; push_cast; ring) k

private def poly4Val (k : ℕ) (a0 a1 a2 a3 a4 : ℤ) : ℤ :=
  60 * a0 * (k : ℤ) + 30 * a1 * (k : ℤ) * ((k : ℤ) - 1) +
    10 * a2 * (k : ℤ) * ((k : ℤ) - 1) * (2 * (k : ℤ) - 1) +
    15 * a3 * (k : ℤ) ^ 2 * ((k : ℤ) - 1) ^ 2 +
    2 * a4 * (k : ℤ) * ((k : ℤ) - 1) * (2 * (k : ℤ) - 1) * (3 * (k : ℤ) ^ 2 - 3 * (k : ℤ) - 1)

private lemma sixty_mul_sum_range_poly4 (k : ℕ) (f : ℕ → ℤ) (a0 a1 a2 a3 a4 : ℤ)
    (hf : ∀ i ∈ range k,
      f i = a0 + a1 * (i : ℤ) + a2 * (i : ℤ) ^ 2 + a3 * (i : ℤ) ^ 3 + a4 * (i : ℤ) ^ 4) :
    60 * ∑ i ∈ range k, f i = poly4Val k a0 a1 a2 a3 a4 := by
  rw [sum_congr rfl hf]; simp_rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  dsimp only [poly4Val]
  linear_combination 30 * a1 * two_mul_sum_range_id k + 10 * a2 * six_mul_sum_range_sq k +
    15 * a3 * four_mul_sum_range_cube k + 2 * a4 * thirty_mul_sum_range_pow_four k

private lemma sixty_mul_sum_Ico_poly4 {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℤ) (a0 a1 a2 a3 a4 : ℤ)
    (hf : ∀ i ∈ Ico a b,
      f i = a0 + a1 * (i : ℤ) + a2 * (i : ℤ) ^ 2 + a3 * (i : ℤ) ^ 3 + a4 * (i : ℤ) ^ 4) :
    60 * ∑ i ∈ Ico a b, f i = poly4Val b a0 a1 a2 a3 a4 - poly4Val a a0 a1 a2 a3 a4 := by
  let p : ℕ → ℤ := fun i ↦ a0 + a1 * i + a2 * i ^ 2 + a3 * i ^ 3 + a4 * i ^ 4
  rw [sum_congr rfl hf]
  linarith [sixty_mul_sum_range_poly4 a p a0 a1 a2 a3 a4 fun _ _ ↦ rfl,
    sixty_mul_sum_range_poly4 b p a0 a1 a2 a3 a4 fun _ _ ↦ rfl, sum_range_add_sum_Ico p hab]

private lemma rat_mul_den_eq_num_mul {A a b B : ℤ} (hb : b ≠ 0) (hAB : A * b = a * B)
    (r : ℚ) (hr : r = (a : ℚ) / (b : ℚ)) : A * (r.den : ℤ) = r.num * B := by
  have hq : (r.num : ℚ) / (r.den : ℚ) = (a : ℚ) / (b : ℚ) := by rw [Rat.num_div_den, hr]
  have hcross : r.num * b = a * (r.den : ℤ) := by
    exact_mod_cast (div_eq_div_iff (Nat.cast_ne_zero.mpr r.den_nz)
      (Int.cast_ne_zero.mpr hb)).mp hq
  apply mul_right_cancel₀ hb; linear_combination (r.den : ℤ) * hAB - B * hcross

private lemma pathGraph_neighborFinset_sum {n : ℕ} (u : Fin n) (g : Fin n → ℤ) :
    ∑ w ∈ (pathGraph n).neighborFinset u, g w =
      (if h0 : 0 < u.1 then g ⟨u.1 - 1, by omega⟩ else 0) +
      (if h1 : u.1 + 1 < n then g ⟨u.1 + 1, h1⟩ else 0) := by
  have heq : (pathGraph n).neighborFinset u =
      (if h0 : 0 < u.1 then ({⟨u.1 - 1, by omega⟩} : Finset (Fin n)) else ∅) ∪
      (if h1 : u.1 + 1 < n then ({⟨u.1 + 1, h1⟩} : Finset (Fin n)) else ∅) := by
    ext w; have := u.isLt; have := w.isLt
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, mem_union]
    by_cases h0 : 0 < u.1 <;> by_cases h1 : u.1 + 1 < n <;>
      simp only [h0, h1, ↓reduceDIte, mem_singleton, notMem_empty, or_false, false_or, or_self,
        Fin.ext_iff]
    · constructor <;> rintro (h | h) <;> [right; left; right; left] <;> omega
    · constructor <;> [rintro (h | h); intro h] <;> omega
    · constructor <;> [rintro (h | h); intro h] <;> omega
    · simp only [iff_false]; rintro (h | h) <;> omega
  rw [heq, sum_union]
  · congr 1 <;> split_ifs <;> simp
  · split_ifs <;> simp [Fin.ext_iff]

private lemma pathGraph_degree_eq {n : ℕ} (u : Fin n) :
    ((pathGraph n).degree u : ℤ) =
      (if 0 < u.1 then (1 : ℤ) else 0) + (if u.1 + 1 < n then (1 : ℤ) else 0) := by
  have h := pathGraph_neighborFinset_sum u (fun _ ↦ 1)
  simp only [sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree] at h
  simpa using h

private lemma sum_fin_deg_mul_pathGraph {n : ℕ} (f : ℕ → ℤ) :
    (∑ w : Fin n, ((pathGraph n).degree w : ℤ) * f w.1) =
      ∑ i ∈ range (n - 1), (f i + f (i + 1)) := by
  rcases n with _ | m; · simp
  simp_rw [pathGraph_degree_eq, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ if 0 < x then f x else 0),
    Fin.sum_univ_eq_sum_range (fun x ↦ if x + 1 < m + 1 then f x else 0),
    Nat.add_sub_cancel, sum_range_succ', sum_range_succ]
  simp only [lt_self_iff_false, ↓reduceIte, add_zero, ← sum_add_distrib]
  exact sum_congr rfl fun k hk ↦ by simp [Nat.add_lt_add_right (mem_range.mp hk) 1, add_comm]

private lemma sum_pathGraph_degree_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ w : Fin n, ((pathGraph n).degree w : ℤ) = 2 * ((n : ℤ) - 1) := by
  have h := sum_fin_deg_mul_pathGraph (n := n) (fun _ ↦ (1 : ℤ))
  simp only [mul_one, sum_const, card_range, nsmul_eq_mul] at h
  rw [h, Nat.cast_sub hn, Nat.cast_one]; ring

/-! ### 2. Unified `pathGraph n` Integer Core and Closed-Form Formulas -/

/-- Scaled symmetric integer pseudoinverse core `pathCore n` (`q = 12 * (n - 1)`) for
`SimpleGraph.pathGraph n`. -/
def pathCore (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun u v : Fin n ↦
    6 * ((min u.1 v.1 : ℤ) ^ 2 + (((n : ℤ) - 1) - (max u.1 v.1 : ℤ)) ^ 2) -
      (2 * ((n : ℤ) - 1) ^ 2 + 1)

/-- Definitional unfolding of `pathCore`. -/
theorem pathCore_def (n : ℕ) :
    pathCore n = Matrix.of fun u v : Fin n ↦
      6 * ((min u.1 v.1 : ℤ) ^ 2 + (((n : ℤ) - 1) - (max u.1 v.1 : ℤ)) ^ 2) -
        (2 * ((n : ℤ) - 1) ^ 2 + 1) := by rfl

/-- Entrywise evaluation of `pathCore n`. -/
@[simp] theorem pathCore_apply (n : ℕ) (u v : Fin n) :
    pathCore n u v = 6 * ((min u.1 v.1 : ℤ) ^ 2 + (((n : ℤ) - 1) - (max u.1 v.1 : ℤ)) ^ 2) -
      (2 * ((n : ℤ) - 1) ^ 2 + 1) := by rfl

private def pathCoreVal (m u v : ℤ) : ℤ :=
  6 * (min u v ^ 2 + (m - max u v) ^ 2) - (2 * m ^ 2 + 1)

private lemma pathCore_eq_val (n : ℕ) (u v : Fin n) :
    pathCore n u v = pathCoreVal ((n : ℤ) - 1) (u.1 : ℤ) (v.1 : ℤ) := rfl

private lemma pathCoreVal_of_le {m u v : ℤ} (huv : u ≤ v) :
    pathCoreVal m u v = 6 * (u ^ 2 + (m - v) ^ 2) - (2 * m ^ 2 + 1) := by
  simp [pathCoreVal, min_eq_left huv, max_eq_right huv]

private lemma pathCoreVal_of_ge {m u v : ℤ} (hvu : v ≤ u) :
    pathCoreVal m u v = 6 * (v ^ 2 + (m - u) ^ 2) - (2 * m ^ 2 + 1) := by
  simp [pathCoreVal, min_eq_right hvu, max_eq_left hvu]

/-- Symmetry of `pathCore n`. -/
theorem pathCore_isSymm (n : ℕ) : (pathCore n).IsSymm := by
  ext u v; simp [pathCore_apply, min_comm, max_comm]

/-- Orthogonality of `pathCore n` to the degree vector of `SimpleGraph.pathGraph n` (`2 ≤ n`). -/
theorem pathCore_mul_deg_eq_zero {n : ℕ} (hn : 2 ≤ n) (u : Fin n) :
    ∑ w : Fin n, pathCore n u w * ((pathGraph n).degree w : ℤ) = 0 := by
  let m : ℕ := n - 1; have hm_cast : (m : ℤ) = (n : ℤ) - 1 := by omega
  have hum : u.1 ≤ m := by have := u.isLt; omega
  rw [show ∑ w : Fin n, pathCore n u w * ((pathGraph n).degree w : ℤ) =
      ∑ i ∈ range m, (pathCoreVal (m : ℤ) u.1 i + pathCoreVal (m : ℤ) u.1 (i + 1 : ℕ)) from
    (sum_congr rfl fun w _ ↦ by rw [pathCore_eq_val, ← hm_cast, mul_comm]).trans
      (sum_fin_deg_mul_pathGraph (n := n) (fun w ↦ pathCoreVal (m : ℤ) u.1 w)),
    ← sum_range_add_sum_Ico _ hum]
  apply mul_left_cancel₀ (by norm_num : (60 : ℤ) ≠ 0); rw [mul_zero, mul_add]
  rw [sixty_mul_sum_range_poly4 u.1 _
      (2 * (6 * (m : ℤ) - 12 * (u.1 : ℤ)) * (m : ℤ) + 12 * (u.1 : ℤ) ^ 2 - 4 * (m : ℤ) ^ 2 + 4)
      12 12 0 0 fun i hi ↦ by
        have := mem_range.mp hi
        rw [pathCoreVal_of_ge (by omega), pathCoreVal_of_ge (by omega)]; push_cast; ring,
    sixty_mul_sum_Ico_poly4 hum _ (12 * (u.1 : ℤ) ^ 2 + 8 * (m : ℤ) ^ 2 - 12 * (m : ℤ) + 4)
      (12 - 24 * (m : ℤ)) 12 0 0 fun i hi ↦ by
        have := (mem_Ico.mp hi).1
        rw [pathCoreVal_of_le (by omega), pathCoreVal_of_le (by omega)]; push_cast; ring]
  dsimp only [poly4Val]; ring

private lemma pathCoreVal_step_eq (m u v : ℤ) :
    (2 * pathCoreVal m u v - (pathCoreVal m (u - 1) v + pathCoreVal m (u + 1) v)) * (2 * m) =
      12 * m * ((if u = v then 2 * m else 0) - 2) := by
  rcases lt_trichotomy u v with h | rfl | h
  · simp only [h.ne, ↓reduceIte]
    rw [pathCoreVal_of_le (by omega), pathCoreVal_of_le (by omega), pathCoreVal_of_le (by omega)]
    ring
  · simp only [↓reduceIte]
    rw [pathCoreVal_of_le le_rfl, pathCoreVal_of_le (by omega), pathCoreVal_of_ge (by omega)]; ring
  · simp only [h.ne', ↓reduceIte]
    rw [pathCoreVal_of_ge (by omega), pathCoreVal_of_ge (by omega), pathCoreVal_of_ge (by omega)]
    ring

/-- Exact integer Laplacian relation `(L * pathCore n) * sumDeg = q * (sumDeg * I - d 1^T)` for
`SimpleGraph.pathGraph n` (`2 ≤ n`, `q = 12 * (n - 1)`). -/
theorem pathCore_laplacian_eq {n : ℕ} (hn : 2 ≤ n) (u v : Fin n) :
    (((pathGraph n).degree u : ℤ) * pathCore n u v -
        ∑ w ∈ (pathGraph n).neighborFinset u, pathCore n w v) *
      (∑ w : Fin n, ((pathGraph n).degree w : ℤ)) =
    ((12 * (n - 1) : ℕ) : ℤ) *
      ((if u = v then ∑ w : Fin n, ((pathGraph n).degree w : ℤ) else 0) -
        ((pathGraph n).degree u : ℤ)) := by
  rw [sum_pathGraph_degree_eq (by omega), pathGraph_degree_eq u,
    pathGraph_neighborFinset_sum u (fun w ↦ pathCore n w v),
    show ((12 * (n - 1) : ℕ) : ℤ) = 12 * ((n : ℤ) - 1) by omega]
  by_cases h0 : 0 < u.1 <;> by_cases h1 : u.1 + 1 < n
  · have hu_sub : ((u.1 - 1 : ℕ) : ℤ) = (u.1 : ℤ) - 1 := by omega
    simp only [h0, h1, ↓reduceDIte, ↓reduceIte, pathCore_eq_val]
    rw [show (if u = v then 2 * ((n : ℤ) - 1) else 0) =
      if (u.1 : ℤ) = v.1 then 2 * ((n : ℤ) - 1) else 0 by simp [Fin.ext_iff]]
    push_cast; rw [hu_sub]; exact pathCoreVal_step_eq _ _ _
  · have hu : (u.1 : ℤ) = (n : ℤ) - 1 := by have := u.isLt; omega
    have hu_sub : ((u.1 - 1 : ℕ) : ℤ) = (n : ℤ) - 2 := by have := u.isLt; omega
    simp only [h0, h1, ↓reduceDIte, ↓reduceIte, add_zero, pathCore_eq_val]
    rcases eq_or_ne u v with rfl | hne
    · simp only [↓reduceIte]
      rw [hu, hu_sub, pathCoreVal_of_le le_rfl, pathCoreVal_of_le (by linarith)]; ring
    · have hv : (v.1 : ℤ) ≤ (n : ℤ) - 2 := by
        have := Fin.val_ne_of_ne hne; have := v.isLt; omega
      simp only [hne, ↓reduceIte]
      rw [hu, hu_sub, pathCoreVal_of_ge (by linarith), pathCoreVal_of_ge hv]; ring
  · have hu : (u.1 : ℤ) = 0 := by omega
    simp only [h0, h1, ↓reduceDIte, ↓reduceIte, zero_add, pathCore_eq_val]; push_cast
    rcases eq_or_ne u v with rfl | hne
    · simp only [↓reduceIte]
      rw [hu, pathCoreVal_of_le le_rfl, pathCoreVal_of_ge (by norm_num)]; ring
    · have hv : (1 : ℤ) ≤ v.1 := by have := Fin.val_ne_of_ne hne; omega
      simp only [hne, ↓reduceIte]
      rw [hu, pathCoreVal_of_le (by linarith), pathCoreVal_of_le (by linarith)]; ring
  · exfalso; have := u.isLt; omega

private def pathY5Poly (m x y : ℤ) : ℤ :=
  32 * m ^ 5 - 240 * m ^ 3 * x ^ 2 - 240 * m ^ 3 * y ^ 2 + 80 * m ^ 3 +
    720 * m ^ 2 * x ^ 2 * y + 240 * m ^ 2 * y ^ 3 - 240 * m ^ 2 * y - 60 * m * x ^ 4 -
    360 * m * x ^ 2 * y ^ 2 + 120 * m * x ^ 2 - 60 * m * y ^ 4 + 120 * m * y ^ 2 - 22 * m

private lemma five_mul_sum_pathCore_deg_mul {n : ℕ} (hn : 2 ≤ n) {x y : Fin n} (hxy : x.1 ≤ y.1) :
    5 * (∑ w : Fin n, pathCore n x w * ((pathGraph n).degree w : ℤ) * pathCore n w y) =
      pathY5Poly ((n : ℤ) - 1) (x.1 : ℤ) (y.1 : ℤ) := by
  let m : ℕ := n - 1; have hm : (m : ℤ) = (n : ℤ) - 1 := by omega
  have hym : y.1 ≤ m := by have := y.isLt; omega
  let mz : ℤ := m; let xz : ℤ := x.1; let yz : ℤ := y.1
  let term (i : ℕ) : ℤ := pathCoreVal mz xz i * pathCoreVal mz i yz +
    pathCoreVal mz xz (i + 1 : ℕ) * pathCoreVal mz (i + 1 : ℕ) yz
  rw [show ∑ w : Fin n, pathCore n x w * ((pathGraph n).degree w : ℤ) * pathCore n w y =
      ∑ i ∈ range m, term i from
    (sum_congr rfl fun w _ ↦ by rw [pathCore_eq_val, pathCore_eq_val, ← hm]; ring).trans
      (sum_fin_deg_mul_pathGraph (n := n) (fun w ↦ pathCoreVal mz xz w * pathCoreVal mz w yz)),
    ← hm]; apply mul_left_cancel₀ (by norm_num : (12 : ℤ) ≠ 0); rw [← mul_assoc]
  change 60 * ∑ i ∈ range m, term i = 12 * pathY5Poly mz xz yz
  rw [← sum_range_add_sum_Ico _ hym, ← sum_range_add_sum_Ico _ hxy, mul_add, mul_add,
    sixty_mul_sum_range_poly4 x.1 term
      (2 * (16 * mz ^ 4 - 48 * mz ^ 3 * xz - 48 * mz ^ 3 * yz + 24 * mz ^ 2 * xz ^ 2 +
        144 * mz ^ 2 * xz * yz + 24 * mz ^ 2 * yz ^ 2 + 16 * mz ^ 2 - 72 * mz * xz ^ 2 * yz -
        72 * mz * xz * yz ^ 2 - 24 * mz * xz - 24 * mz * yz + 36 * xz ^ 2 * yz ^ 2 +
        12 * xz ^ 2 + 12 * yz ^ 2 + 13))
      (24 * (4 * mz ^ 2 - 6 * mz * xz - 6 * mz * yz + 3 * xz ^ 2 + 3 * yz ^ 2 + 5))
      (24 * (4 * mz ^ 2 - 6 * mz * xz - 6 * mz * yz + 3 * xz ^ 2 + 3 * yz ^ 2 + 8)) 144 72
      fun i hi ↦ by
        have := mem_range.mp hi; dsimp only [term]
        rw [pathCoreVal_of_ge (by omega), pathCoreVal_of_le (by omega),
          pathCoreVal_of_ge (by omega), pathCoreVal_of_le (by omega)]; push_cast; ring,
    sixty_mul_sum_Ico_poly4 hxy term
      (2 * (16 * mz ^ 4 - 48 * mz ^ 3 * yz - 24 * mz ^ 3 + 24 * mz ^ 2 * xz ^ 2 +
        24 * mz ^ 2 * yz ^ 2 + 72 * mz ^ 2 * yz + 16 * mz ^ 2 - 72 * mz * xz ^ 2 * yz -
        36 * mz * yz ^ 2 - 24 * mz * yz - 30 * mz + 36 * xz ^ 2 * yz ^ 2 + 12 * xz ^ 2 +
        12 * yz ^ 2 + 13))
      (24 * (-4 * mz ^ 3 + 12 * mz ^ 2 * yz + 4 * mz ^ 2 - 6 * mz * yz ^ 2 - 6 * mz * yz -
        8 * mz + 3 * xz ^ 2 + 3 * yz ^ 2 + 5))
      (24 * (4 * mz ^ 2 - 6 * mz * yz - 9 * mz + 3 * xz ^ 2 + 3 * yz ^ 2 + 8))
      (-144 * (mz - 1)) 72 fun i hi ↦ by
        have := (mem_Ico.mp hi).1; have := (mem_Ico.mp hi).2; dsimp only [term]
        rw [pathCoreVal_of_le (by omega), pathCoreVal_of_le (by omega),
          pathCoreVal_of_le (by omega), pathCoreVal_of_le (by omega)]; push_cast; ring,
    sixty_mul_sum_Ico_poly4 hym term
      (2 * (16 * mz ^ 4 - 48 * mz ^ 3 + 24 * mz ^ 2 * xz ^ 2 + 24 * mz ^ 2 * yz ^ 2 +
        88 * mz ^ 2 - 36 * mz * xz ^ 2 - 36 * mz * yz ^ 2 - 60 * mz + 36 * xz ^ 2 * yz ^ 2 +
        12 * xz ^ 2 + 12 * yz ^ 2 + 13))
      (-24 * (2 * mz - 1) * (4 * mz ^ 2 - 6 * mz + 3 * xz ^ 2 + 3 * yz ^ 2 + 5))
      (24 * (16 * mz ^ 2 - 18 * mz + 3 * xz ^ 2 + 3 * yz ^ 2 + 8)) (-144 * (2 * mz - 1)) 72
      fun i hi ↦ by
        have := (mem_Ico.mp hi).1; dsimp only [term]
        rw [pathCoreVal_of_le (by omega), pathCoreVal_of_ge (by omega),
          pathCoreVal_of_le (by omega), pathCoreVal_of_ge (by omega)]; push_cast; ring]
  dsimp only [poly4Val, pathY5Poly, mz, xz, yz]; ring

private lemma five_mul_sum_pathCore_deg_mul_comm {n : ℕ} (hn : 2 ≤ n) {x y : Fin n}
    (hyx : y.1 ≤ x.1) :
    5 * (∑ w : Fin n, pathCore n x w * ((pathGraph n).degree w : ℤ) * pathCore n w y) =
      pathY5Poly ((n : ℤ) - 1) (y.1 : ℤ) (x.1 : ℤ) := by
  rw [← five_mul_sum_pathCore_deg_mul hn hyx]; congr 1
  exact sum_congr rfl fun w _ ↦ by
    rw [(pathCore_isSymm n).apply w x, (pathCore_isSymm n).apply y w]; ring

private lemma sum_deg_mul_diag_pathCore {n : ℕ} (hn : 2 ≤ n) :
    ∑ u : Fin n, ((pathGraph n).degree u : ℤ) * pathCore n u u =
      2 * ((n : ℤ) - 1) * (2 * (n : ℤ) ^ 2 - 4 * (n : ℤ) + 3) := by
  let m : ℕ := n - 1; have hm_cast : (m : ℤ) = (n : ℤ) - 1 := by omega
  rw [show ∑ u : Fin n, ((pathGraph n).degree u : ℤ) * pathCore n u u =
      ∑ i ∈ range m, (pathCoreVal (m : ℤ) i i + pathCoreVal (m : ℤ) (i + 1 : ℕ) (i + 1 : ℕ)) from
    (sum_congr rfl fun w _ ↦ by rw [pathCore_eq_val, ← hm_cast]).trans
      (sum_fin_deg_mul_pathGraph (n := n) (fun w ↦ pathCoreVal (m : ℤ) w w))]
  apply mul_left_cancel₀ (by norm_num : (60 : ℤ) ≠ 0)
  rw [sixty_mul_sum_range_poly4 m _ (8 * (m : ℤ) ^ 2 - 12 * (m : ℤ) + 10) (24 - 24 * (m : ℤ)) 24
    0 0 fun i _ ↦ by rw [pathCoreVal_of_le le_rfl, pathCoreVal_of_le le_rfl]; push_cast; ring]
  dsimp only [poly4Val]; rw [hm_cast]; ring

private lemma five_mul_sum_deg_sq_pathCore {n : ℕ} (hn : 2 ≤ n) :
    5 * (∑ u : Fin n, ∑ v : Fin n, ((pathGraph n).degree u : ℤ) *
      ((pathGraph n).degree v : ℤ) * pathCore n u v ^ 2) =
      4 * ((n : ℤ) - 1) ^ 2 * (8 * ((n : ℤ) - 1) ^ 4 + 20 * ((n : ℤ) - 1) ^ 2 + 17) := by
  let m : ℕ := n - 1; have hm : (m : ℤ) = (n : ℤ) - 1 := by omega
  have hinner (u : Fin n) : 5 * (∑ v : Fin n, ((pathGraph n).degree u : ℤ) *
      ((pathGraph n).degree v : ℤ) * pathCore n u v ^ 2) =
      ((pathGraph n).degree u : ℤ) * pathY5Poly ((n : ℤ) - 1) (u.1 : ℤ) (u.1 : ℤ) := by
    rw [← five_mul_sum_pathCore_deg_mul hn (le_refl u.1), mul_left_comm]; simp_rw [mul_sum]
    exact sum_congr rfl fun v _ ↦ by rw [(pathCore_isSymm n).apply u v]; ring
  rw [mul_sum]; simp_rw [hinner]
  rw [(sum_congr rfl fun w _ ↦ by rw [← hm]).trans
    (sum_fin_deg_mul_pathGraph (n := n) (fun w ↦ pathY5Poly (m : ℤ) w w))]
  apply mul_left_cancel₀ (by norm_num : (60 : ℤ) ≠ 0)
  rw [sixty_mul_sum_range_poly4 m _
    (4 * (m : ℤ) * (2 * (m : ℤ) - 1) * (8 * (m : ℤ) ^ 3 + 4 * (m : ℤ) ^ 2 - 38 * (m : ℤ) + 71))
    (-480 * (m : ℤ) * ((m : ℤ) - 1) * (2 * (m : ℤ) - 3))
    (-480 * (m : ℤ) * (2 * (m : ℤ) ^ 2 - 6 * (m : ℤ) + 5))
    (1920 * (m : ℤ) * ((m : ℤ) - 1)) (-960 * (m : ℤ)) fun i _ ↦ by
      dsimp only [pathY5Poly]; push_cast; ring]
  dsimp only [poly4Val]; rw [hm]; ring

/-- Theorem `kbounds` spectral lower bound expression on `SimpleGraph.pathGraph n`. -/
def pathKboundsLower (n : ℕ) : ℝ :=
  (∑ i ∈ univ.filter (fun i : Fin (Fintype.card (Fin n)) ↦
      (pathGraph n).isHermitian_normLapMatrix.eigenvalues₀ i ≠ 0),
    (-2 : ℝ) / ((pathGraph n).isHermitian_normLapMatrix.eigenvalues₀ i) ^ 2) +
  (pathGraph n).kemenyConstant

/-- Definitional unfolding of `pathKboundsLower`. -/
theorem pathKboundsLower_def (n : ℕ) :
    pathKboundsLower n =
      (∑ i ∈ univ.filter (fun i : Fin (Fintype.card (Fin n)) ↦
          (pathGraph n).isHermitian_normLapMatrix.eigenvalues₀ i ≠ 0),
        (-2 : ℝ) / ((pathGraph n).isHermitian_normLapMatrix.eigenvalues₀ i) ^ 2) +
      (pathGraph n).kemenyConstant := by rfl

/-- Closed-form Theorem `kbounds` lower bound on `SimpleGraph.pathGraph n` (`2 ≤ n`). -/
theorem pathGraph_kbounds_lower {n : ℕ} (hn : 2 ≤ n) :
    (∑ i ∈ univ.filter (fun i : Fin (Fintype.card (Fin n)) ↦
        (pathGraph n).isHermitian_normLapMatrix.eigenvalues₀ i ≠ 0),
      (-2 : ℝ) / ((pathGraph n).isHermitian_normLapMatrix.eigenvalues₀ i) ^ 2) +
      (pathGraph n).kemenyConstant =
      -((n : ℝ) * ((n : ℝ) - 2) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 1)) / 45 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hconn : (pathGraph n).Connected := SimpleGraph.connected_pathGraph.mpr (by omega)
  let q : ℕ := 12 * (n - 1); let lb : ℚ := (-((n : ℤ) * ((n : ℤ) - 2) *
    (2 * (n : ℤ) - 3) * (2 * (n : ℤ) - 1)) : ℤ) / 45
  let S1 : ℤ := ∑ u : Fin n, ((pathGraph n).degree u : ℤ) * pathCore n u u
  let S2 : ℤ := ∑ u : Fin n, ∑ v : Fin n,
    ((pathGraph n).degree u : ℤ) * ((pathGraph n).degree v : ℤ) * pathCore n u v ^ 2
  have hAB : ((q : ℤ) * S1 - 2 * S2) * 45 =
      -((n : ℤ) * ((n : ℤ) - 2) * (2 * (n : ℤ) - 3) * (2 * (n : ℤ) - 1)) * (q : ℤ) ^ 2 := by
    apply mul_left_cancel₀ (by norm_num : (5 : ℤ) ≠ 0)
    have hq : (q : ℤ) = 12 * ((n : ℤ) - 1) := by omega
    rw [show 5 * (((q : ℤ) * S1 - 2 * S2) * 45) = 45 * (5 * (q : ℤ) * S1 - 2 * (5 * S2)) by ring,
      show S1 = _ from sum_deg_mul_diag_pathCore hn,
      show 5 * S2 = _ from five_mul_sum_deg_sq_pathCore hn, hq]; ring
  rw [kbounds_lower_eq_of_intCore (pathGraph n) hconn (pathCore n) q (by dsimp [q]; omega)
    (pathCore_isSymm n) (pathCore_mul_deg_eq_zero hn) (fun u v ↦ pathCore_laplacian_eq hn u v)
    lb (rat_mul_den_eq_num_mul (by norm_num : (45 : ℤ) ≠ 0) hAB lb rfl)]
  dsimp [lb]; push_cast; ring

/-- Closed-form Kemeny edge derivative on `SimpleGraph.pathGraph n` (`2 ≤ n`) along `{0, k}`
(`1 ≤ k < n`). -/
theorem pathGraph_kemenyEdgeDeriv_zero_chord {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < n) :
    (pathGraph n).kemenyEdgeDeriv {s(⟨0, by omega⟩, ⟨k, hkn⟩)} =
      (3 * (k : ℝ) ^ 4 - 4 * ((n : ℝ) - 1) * (k : ℝ) ^ 3 + 6 * (k : ℝ) ^ 2 -
        8 * ((n : ℝ) - 1) * (k : ℝ) + 4 * ((n : ℝ) - 1) ^ 2 - 1) / (6 * ((n : ℝ) - 1)) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hconn : (pathGraph n).Connected := SimpleGraph.connected_pathGraph.mpr (by omega)
  let x : Fin n := ⟨0, by omega⟩; let y : Fin n := ⟨k, hkn⟩
  have hxy : x ≠ y := ne_of_apply_ne Fin.val (by dsimp [x, y]; omega)
  let q : ℕ := 12 * (n - 1); have hq : (q : ℤ) = 12 * ((n : ℤ) - 1) := by omega
  let a : ℤ := 3 * (k : ℤ) ^ 4 - 4 * ((n : ℤ) - 1) * (k : ℤ) ^ 3 + 6 * (k : ℤ) ^ 2 -
    8 * ((n : ℤ) - 1) * (k : ℤ) + 4 * ((n : ℤ) - 1) ^ 2 - 1
  let b : ℤ := 6 * ((n : ℤ) - 1); have hb : b ≠ 0 := by dsimp [b]; omega
  let c : ℚ := (a : ℚ) / (b : ℚ)
  let S (u v : Fin n) : ℤ := ∑ w : Fin n, pathCore n u w * ((pathGraph n).degree w : ℤ) *
    pathCore n w v
  have hdx : ((pathGraph n).degree x : ℤ) = 1 := by
    rw [pathGraph_degree_eq x]; simp [x, show 1 < n by omega]
  have hnbx : ∑ u ∈ (pathGraph n).neighborFinset x, S u x = S ⟨1, by omega⟩ x := by
    rw [pathGraph_neighborFinset_sum x]
    simp only [x, lt_self_iff_false, ↓reduceDIte, show (0 : ℕ) + 1 < n by omega, zero_add]
  have h5_0k : 5 * S x y = pathY5Poly ((n : ℤ) - 1) 0 (k : ℤ) := by
    simpa [S, x, y] using five_mul_sum_pathCore_deg_mul hn (x := x) (y := y) (by simp [x, y])
  have h5_10 : 5 * S ⟨1, by omega⟩ x = pathY5Poly ((n : ℤ) - 1) 0 1 := by
    simpa [S, x] using
      five_mul_sum_pathCore_deg_mul_comm hn (x := ⟨1, by omega⟩) (y := x) (by simp [x])
  have h5_km : 5 * S ⟨k - 1, by omega⟩ y = pathY5Poly ((n : ℤ) - 1) ((k : ℤ) - 1) (k : ℤ) := by
    simpa [S, y, Int.ofNat_sub hk1] using
      five_mul_sum_pathCore_deg_mul hn (x := ⟨k - 1, by omega⟩) (y := y) (by dsimp [y]; omega)
  let numZ : ℤ := 2 * ((pathGraph n).degree x : ℤ) * ((pathGraph n).degree y : ℤ) * S x y -
    ((pathGraph n).degree y : ℤ) * ∑ u ∈ (pathGraph n).neighborFinset x, S u x -
    ((pathGraph n).degree x : ℤ) * ∑ u ∈ (pathGraph n).neighborFinset y, S u y
  have hAB : numZ * b = a * ((q : ℤ) ^ 2 * ((pathGraph n).degree x : ℤ) *
      ((pathGraph n).degree y : ℤ)) := by
    apply mul_left_cancel₀ (by norm_num : (5 : ℤ) ≠ 0); dsimp only [numZ]; have h0k : 0 < k := hk1
    rw [hdx, hnbx, hq]; by_cases hkn1 : k + 1 < n
    · have hdy : ((pathGraph n).degree y : ℤ) = 2 := by simp [pathGraph_degree_eq y, y, h0k, hkn1]
      have hnby : ∑ u ∈ (pathGraph n).neighborFinset y, S u y =
          S ⟨k - 1, by omega⟩ y + S ⟨k + 1, hkn1⟩ y := by
        rw [pathGraph_neighborFinset_sum y]; simp only [y, h0k, ↓reduceDIte, hkn1]
      have h5_kp : 5 * S ⟨k + 1, hkn1⟩ y = pathY5Poly ((n : ℤ) - 1) (k : ℤ) ((k : ℤ) + 1) := by
        simpa [S, y] using five_mul_sum_pathCore_deg_mul_comm hn (x := ⟨k + 1, hkn1⟩) (y := y)
          (by dsimp [y]; omega)
      rw [hdy, hnby]
      linear_combination (norm := (dsimp only [pathY5Poly, a, b]; push_cast; ring))
        b * (4 * h5_0k - 2 * h5_10 - h5_km - h5_kp)
    · have hdy : ((pathGraph n).degree y : ℤ) = 1 := by simp [pathGraph_degree_eq y, y, h0k, hkn1]
      have hnby : ∑ u ∈ (pathGraph n).neighborFinset y, S u y = S ⟨k - 1, by omega⟩ y := by
        rw [pathGraph_neighborFinset_sum y]; simp only [y, h0k, ↓reduceDIte, hkn1, add_zero]
      have hk_int : (k : ℤ) = (n : ℤ) - 1 := by omega
      rw [hdy, hnby]
      linear_combination (norm := (dsimp only [pathY5Poly, a, b]; push_cast; rw [hk_int]; ring))
        b * (2 * h5_0k - h5_10 - h5_km)
  rw [kemenyEdgeDeriv_singleton_eq_of_intCore_connected (pathGraph n) hconn (pathCore n) q
    (by dsimp [q]; omega) (pathCore_isSymm n) (pathCore_mul_deg_eq_zero hn)
    (fun u v ↦ pathCore_laplacian_eq hn u v) hxy c
    (by have hc := rat_mul_den_eq_num_mul hb hAB c rfl; dsimp only [numZ, S] at hc
        simpa only [mul_assoc] using hc)]
  dsimp [c, a, b]; push_cast; ring

/-- Exact closed-form Kemeny edge derivative of `SimpleGraph.pathGraph n` (`3 ≤ n`) along
`SimpleGraph.pathEndPair n hn`. -/
theorem pathGraph_kemenyEdgeDeriv_endPair {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).kemenyEdgeDeriv {pathEndPair n hn} =
      -((n : ℝ) ^ 2 * ((n : ℝ) - 2) ^ 2) / (6 * ((n : ℝ) - 1)) := by
  rw [SimpleGraph.pathEndPair_def,
    pathGraph_kemenyEdgeDeriv_zero_chord (by omega) (k := n - 1) (by omega) (by omega),
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring

/-- The simple graph obtained by adding the pair `{i, j}` (`i ≠ j`) to `SimpleGraph.pathGraph n`. -/
def pathAddEdge (n i j : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (pathGraph n).Adj u v ∨ (u ≠ v ∧ ((u.1 = i ∧ v.1 = j) ∨ (u.1 = j ∧ v.1 = i)))
  symm := ⟨fun {_ _} h ↦ h.elim (fun h ↦ Or.inl h.symm) fun ⟨hne, h1⟩ ↦
    Or.inr ⟨hne.symm, h1.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩)⟩⟩
  loopless := ⟨fun u h ↦ h.elim ((pathGraph n).loopless.irrefl u) (fun ⟨hne, _⟩ ↦ hne rfl)⟩

/-- Definitional unfolding of `pathAddEdge`. -/
theorem pathAddEdge_def (n i j : ℕ) :
    pathAddEdge n i j =
      { Adj := fun u v ↦ (pathGraph n).Adj u v ∨
          (u ≠ v ∧ ((u.1 = i ∧ v.1 = j) ∨ (u.1 = j ∧ v.1 = i)))
        symm := ⟨fun {_ _} h ↦ h.elim (fun h ↦ Or.inl h.symm) fun ⟨hne, h1⟩ ↦
          Or.inr ⟨hne.symm, h1.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩)⟩⟩
        loopless := ⟨fun u h ↦
          h.elim ((pathGraph n).loopless.irrefl u) (fun ⟨hne, _⟩ ↦ hne rfl)⟩ } := by rfl

/-- Adjacency characterization for `pathAddEdge`. -/
@[simp] theorem pathAddEdge_adj (n i j : ℕ) (u v : Fin n) :
    (pathAddEdge n i j).Adj u v ↔
      (pathGraph n).Adj u v ∨ (u ≠ v ∧ ((u.1 = i ∧ v.1 = j) ∨ (u.1 = j ∧ v.1 = i))) := Iff.rfl

/-- Decidable adjacency relation on `pathAddEdge n i j`. -/
instance instDecidableRelPathAddEdgeAdj (n i j : ℕ) : DecidableRel (pathAddEdge n i j).Adj :=
  fun u v ↦ decidable_of_iff _ (pathAddEdge_adj n i j u v).symm

private lemma pathAddEdge_zero_adj_iff {n k : ℕ} (hk : 0 < k) (hkn : k < n) (u v : Fin n) :
    (pathAddEdge n 0 k).Adj u v ↔
      (pathGraph n).Adj u v ∨
        (u = ⟨0, by omega⟩ ∧ v = ⟨k, hkn⟩) ∨ (u = ⟨k, hkn⟩ ∧ v = ⟨0, by omega⟩) := by
  simp only [pathAddEdge_adj, Fin.ext_iff]
  refine ⟨fun h ↦ h.elim Or.inl fun ⟨_, h1⟩ ↦ Or.inr h1, fun h ↦ h.elim Or.inl ?_⟩
  rintro (⟨hu, hv⟩ | ⟨hu, hv⟩) <;>
    exact Or.inr ⟨ne_of_apply_ne Fin.val (by omega), by simp [hu, hv]⟩

private lemma pathAddEdge_degree_eq {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) (z : Fin n) :
    ((pathAddEdge n 0 k).degree z : ℤ) =
      ((pathGraph n).degree z : ℤ) +
        (if z = ⟨0, by omega⟩ then 1 else 0) + (if z = ⟨k, hkn⟩ then 1 else 0) := by
  have h0k : (⟨0, by omega⟩ : Fin n) ≠ ⟨k, hkn⟩ := ne_of_apply_ne Fin.val (by dsimp; omega)
  have hnb (a b : Fin n) (hna : ¬(pathGraph n).Adj a b)
      (h : ∀ w, (pathAddEdge n 0 k).Adj a w ↔ (pathGraph n).Adj a w ∨ w = b) :
      (pathAddEdge n 0 k).degree a = (pathGraph n).degree a + 1 := by
    rw [← (pathAddEdge n 0 k).card_neighborFinset_eq_degree,
      ← (pathGraph n).card_neighborFinset_eq_degree, show (pathAddEdge n 0 k).neighborFinset a =
        insert b ((pathGraph n).neighborFinset a) from by
          ext w; simp only [SimpleGraph.mem_neighborFinset, mem_insert, h]; tauto,
      card_insert_of_notMem (by simp [hna])]
  by_cases hz0 : z = ⟨0, by omega⟩
  · subst hz0; rw [hnb _ ⟨k, hkn⟩ (by rw [SimpleGraph.pathGraph_adj]; dsimp; omega)
      (fun w ↦ by rw [pathAddEdge_zero_adj_iff (by omega) hkn]; simp [h0k])]; simp [h0k]
  · by_cases hzk : z = ⟨k, hkn⟩
    · subst hzk; rw [hnb _ ⟨0, by omega⟩ (by rw [SimpleGraph.pathGraph_adj]; dsimp; omega)
        (fun w ↦ by rw [pathAddEdge_zero_adj_iff (by omega) hkn]; simp [h0k.symm])]
      simp [h0k.symm]
    · have hdeg : (pathAddEdge n 0 k).degree z = (pathGraph n).degree z := by
        rw [← (pathAddEdge n 0 k).card_neighborFinset_eq_degree,
          ← (pathGraph n).card_neighborFinset_eq_degree]
        congr 1; ext w; simp only [SimpleGraph.mem_neighborFinset]
        rw [pathAddEdge_zero_adj_iff (by omega) hkn]; simp [hz0, hzk]
      rw [hdeg]; simp [hz0, hzk]

/-- Exact closed-form Kemeny constant of `pathAddEdge n 0 k` (`3 ≤ n`, `2 ≤ k < n`). -/
theorem pathGraph_addEdge_kemenyConstant {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk2 : 2 ≤ k)
    (hkn : k < n) :
    (pathAddEdge n 0 k).kemenyConstant =
      (3 * (k : ℝ) ^ 3 - (4 * (n : ℝ) - 9) * (k : ℝ) ^ 2 - (8 * (n : ℝ) - 9) * (k : ℝ) +
        2 * (n : ℝ) ^ 3 - 5 * (n : ℝ) + 3) / (6 * (n : ℝ)) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hconn : (pathGraph n).Connected := SimpleGraph.connected_pathGraph.mpr (by omega)
  let x : Fin n := ⟨0, by omega⟩; let y : Fin n := ⟨k, hkn⟩
  have hxy : x ≠ y := ne_of_apply_ne Fin.val (by dsimp [x, y]; omega)
  have hnadj : ¬ (pathGraph n).Adj x y := by rw [SimpleGraph.pathGraph_adj]; dsimp [x, y]; omega
  let q : ℕ := 12 * (n - 1); have hq : (q : ℤ) = 12 * ((n : ℤ) - 1) := by omega
  let R : ℤ := (q : ℤ) + pathCore n x x + pathCore n y y - 2 * pathCore n x y
  have hR_val : R = 12 * ((n : ℤ) - 1) * (1 + (k : ℤ)) := by
    dsimp [R]; rw [hq, pathCore_eq_val, pathCore_eq_val, pathCore_eq_val,
      pathCoreVal_of_le le_rfl, pathCoreVal_of_le le_rfl, pathCoreVal_of_le (by simp [x, y])]
    dsimp [x, y]; ring
  have hR_ne : R ≠ 0 := by
    rw [hR_val]; exact mul_ne_zero (mul_ne_zero (by norm_num) (by omega)) (by omega)
  let a : ℤ := 3 * (k : ℤ) ^ 3 - (4 * (n : ℤ) - 9) * (k : ℤ) ^ 2 -
    (8 * (n : ℤ) - 9) * (k : ℤ) + 2 * (n : ℤ) ^ 3 - 5 * (n : ℤ) + 3
  let b : ℤ := 6 * (n : ℤ); have hb : b ≠ 0 := by dsimp [b]; omega
  let k' : ℚ := (a : ℚ) / (b : ℚ)
  let Sdiff : ℤ :=
    ∑ z : Fin n, ((pathGraph n).degree z : ℤ) * (pathCore n x z - pathCore n y z) ^ 2
  let sumDeg : ℤ := ∑ w : Fin n, ((pathGraph n).degree w : ℤ)
  have hsum_d' (f : Fin n → ℤ) :
      ∑ z : Fin n, ((pathAddEdge n 0 k).degree z : ℤ) * f z =
        (∑ z : Fin n, ((pathGraph n).degree z : ℤ) * f z) + f x + f y := by
    simp only [pathAddEdge_degree_eq hk2 hkn, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib,
      sum_ite_eq', mem_univ, ↓reduceIte]; rfl
  have hsum_ddiff_Y : 5 * Sdiff = pathY5Poly ((n : ℤ) - 1) 0 0 -
      2 * pathY5Poly ((n : ℤ) - 1) 0 (k : ℤ) + pathY5Poly ((n : ℤ) - 1) (k : ℤ) (k : ℤ) := by
    rw [show Sdiff =
        (∑ z : Fin n, pathCore n x z * ((pathGraph n).degree z : ℤ) * pathCore n z x) -
        2 * (∑ z : Fin n, pathCore n x z * ((pathGraph n).degree z : ℤ) * pathCore n z y) +
        (∑ z : Fin n, pathCore n y z * ((pathGraph n).degree z : ℤ) * pathCore n z y) by
      dsimp only [Sdiff]; simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun z _ ↦ by
        rw [(pathCore_isSymm n).apply x z, (pathCore_isSymm n).apply y z]; ring,
      mul_add, mul_sub, mul_left_comm 5 2 _,
      five_mul_sum_pathCore_deg_mul (by omega) (le_refl x.1),
      five_mul_sum_pathCore_deg_mul (by omega) (x := x) (y := y) (by simp [x, y]),
      five_mul_sum_pathCore_deg_mul (by omega) (le_refl y.1)]; dsimp [x, y]
  let lhsZ : ℤ := R * (sumDeg + 2) *
      (∑ z : Fin n, ((pathAddEdge n 0 k).degree z : ℤ) * pathCore n z z) -
    (sumDeg + 2) * (∑ z : Fin n,
      ((pathAddEdge n 0 k).degree z : ℤ) * (pathCore n x z - pathCore n y z) ^ 2) -
    R * (pathCore n x x + pathCore n y y + 2 * pathCore n x y) +
    (pathCore n x x - pathCore n y y) ^ 2
  have hAB : lhsZ * b = a * ((q : ℤ) * R * (sumDeg + 2)) := by
    apply mul_left_cancel₀ (by norm_num : (5 : ℤ) ≠ 0); dsimp only [lhsZ]
    rw [hsum_d' (fun z ↦ pathCore n z z),
      hsum_d' (fun z ↦ (pathCore n x z - pathCore n y z) ^ 2),
      show ∑ z : Fin n, ((pathGraph n).degree z : ℤ) *
        (pathCore n x z - pathCore n y z) ^ 2 = Sdiff from rfl,
      (pathCore_isSymm n).apply x y]
    linear_combination (norm := (
      dsimp only [sumDeg]
      rw [sum_pathGraph_degree_eq (by omega), sum_deg_mul_diag_pathCore (by omega), hR_val, hq,
        pathCore_eq_val, pathCore_eq_val, pathCore_eq_val, pathCoreVal_of_le le_rfl,
        pathCoreVal_of_le le_rfl, pathCoreVal_of_le (by simp [x, y])]
      dsimp [pathY5Poly, x, y, a, b]; ring)) (-(sumDeg + 2) * b) * hsum_ddiff_Y
  rw [kemenyConstant_addEdge_of_intCore (pathGraph n) (pathAddEdge n 0 k) hconn (pathCore n) q
    (by dsimp [q]; omega) (pathCore_isSymm n) (pathCore_mul_deg_eq_zero (by omega))
    (fun u v ↦ pathCore_laplacian_eq (by omega) u v) hxy hnadj
    (pathAddEdge_zero_adj_iff (by omega) hkn) k' hR_ne (rat_mul_den_eq_num_mul hb hAB k' rfl)]
  dsimp [k', a, b]; push_cast; ring

/-! ### 3. Table 2 (`fig:min-dk`, `5 ≤ n ≤ 12`) and `n = 6` Lower-Bound Note -/

/-- Exact rational Kemeny edge derivatives along `SimpleGraph.pathEndPair n hn` for `5 ≤ n ≤ 12`. -/
theorem pathGraph_table2_kemenyEdgeDeriv_exact :
    (pathGraph 5).kemenyEdgeDeriv {pathEndPair 5 (by omega)} = -75 / 8 ∧
    (pathGraph 6).kemenyEdgeDeriv {pathEndPair 6 (by omega)} = -96 / 5 ∧
    (pathGraph 7).kemenyEdgeDeriv {pathEndPair 7 (by omega)} = -1225 / 36 ∧
    (pathGraph 8).kemenyEdgeDeriv {pathEndPair 8 (by omega)} = -384 / 7 ∧
    (pathGraph 9).kemenyEdgeDeriv {pathEndPair 9 (by omega)} = -1323 / 16 ∧
    (pathGraph 10).kemenyEdgeDeriv {pathEndPair 10 (by omega)} = -3200 / 27 ∧
    (pathGraph 11).kemenyEdgeDeriv {pathEndPair 11 (by omega)} = -3267 / 20 ∧
    (pathGraph 12).kemenyEdgeDeriv {pathEndPair 12 (by omega)} = -2400 / 11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · rw [pathGraph_kemenyEdgeDeriv_endPair]; norm_num

/-- Exact rational Kemeny constants `(pathGraph n).kemenyConstant` for `5 ≤ n ≤ 12`. -/
theorem pathGraph_table2_kemenyConstant_exact :
    (pathGraph 5).kemenyConstant = 11 / 2 ∧ (pathGraph 6).kemenyConstant = 17 / 2 ∧
    (pathGraph 7).kemenyConstant = 73 / 6 ∧ (pathGraph 8).kemenyConstant = 33 / 2 ∧
    (pathGraph 9).kemenyConstant = 43 / 2 ∧ (pathGraph 10).kemenyConstant = 163 / 6 ∧
    (pathGraph 11).kemenyConstant = 67 / 2 ∧ (pathGraph 12).kemenyConstant = 81 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [SimpleGraph.kemenyConstant_pathGraph (by omega)]; norm_num

/-- Exact rational Theorem `kbounds` lower bounds for `SimpleGraph.pathGraph n` (`5 ≤ n ≤ 12`). -/
theorem pathGraph_table2_kbounds_lower_exact :
    pathKboundsLower 5 = -21 ∧ pathKboundsLower 6 = -264 / 5 ∧
    pathKboundsLower 7 = -1001 / 9 ∧ pathKboundsLower 8 = -208 ∧
    pathKboundsLower 9 = -357 ∧ pathKboundsLower 10 = -5168 / 9 ∧
    pathKboundsLower 11 = -4389 / 5 ∧ pathKboundsLower 12 = -1288 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [pathKboundsLower_def, pathGraph_kbounds_lower (by omega)]; norm_num

/-- Printed one-decimal Table 2 (`fig:min-dk`) approximations. -/
theorem pathGraph_table2_approx :
    |(pathGraph 5).kemenyEdgeDeriv {pathEndPair 5 (by omega)} - (-9.4)| < 1 / 20 ∧
    (pathGraph 6).kemenyEdgeDeriv {pathEndPair 6 (by omega)} = -19.2 ∧
    |(pathGraph 7).kemenyEdgeDeriv {pathEndPair 7 (by omega)} - (-34.0)| < 1 / 20 ∧
    |(pathGraph 8).kemenyEdgeDeriv {pathEndPair 8 (by omega)} - (-54.9)| < 1 / 20 ∧
    |(pathGraph 9).kemenyEdgeDeriv {pathEndPair 9 (by omega)} - (-82.7)| < 1 / 20 ∧
    |(pathGraph 10).kemenyEdgeDeriv {pathEndPair 10 (by omega)} - (-118.5)| < 1 / 20 ∧
    |(pathGraph 11).kemenyEdgeDeriv {pathEndPair 11 (by omega)} - (-163.4)| ≤ 1 / 20 ∧
    |(pathGraph 12).kemenyEdgeDeriv {pathEndPair 12 (by omega)} - (-218.2)| < 1 / 20 ∧
    pathKboundsLower 5 = -21 ∧ |pathKboundsLower 7 - (-111.2)| < 1 / 20 ∧
    pathKboundsLower 8 = -208 ∧ pathKboundsLower 9 = -357 ∧
    |pathKboundsLower 10 - (-574.2)| < 1 / 20 ∧ pathKboundsLower 11 = -877.8 ∧
    pathKboundsLower 12 = -1288 := by
  simp only [pathGraph_table2_kemenyEdgeDeriv_exact, pathGraph_table2_kbounds_lower_exact]
  norm_num

/-- Table 2 note at `n = 6` (`main.tex:1125`): exact lower bound is `-264 / 5 < -52`. -/
theorem pathGraph_six_kbounds_lower_ne_neg_fiftyTwo :
    pathKboundsLower 6 = -264 / 5 ∧ pathKboundsLower 6 < -52 ∧ pathKboundsLower 6 ≠ -52 := by
  rw [pathGraph_table2_kbounds_lower_exact.2.1]; refine ⟨rfl, by norm_num, by norm_num⟩

/-! ### 4. Table 3 (`fig:eight-ninths`, `P_{15} + {0, k}`) and Minimizer Separation -/

/-- Exact Kemeny constant of `SimpleGraph.pathGraph 15`: `131 / 2`. -/
theorem pathGraph_fifteen_kemenyConstant : (pathGraph 15).kemenyConstant = 131 / 2 := by
  rw [SimpleGraph.kemenyConstant_pathGraph (by omega)]; norm_num

private lemma path15_zero_chord_eq (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < 15) (y : Fin 15)
    (hy : y.1 = k) (v : ℝ)
    (hv : (3 * (k : ℝ) ^ 4 - 4 * ((15 : ℝ) - 1) * (k : ℝ) ^ 3 + 6 * (k : ℝ) ^ 2 -
      8 * ((15 : ℝ) - 1) * (k : ℝ) + 4 * ((15 : ℝ) - 1) ^ 2 - 1) / (6 * ((15 : ℝ) - 1)) = v) :
    (pathGraph 15).kemenyEdgeDeriv {s((0 : Fin 15), y)} = v := by
  rw [show (0 : Fin 15) = ⟨0, by omega⟩ from rfl, show y = ⟨k, hkn⟩ from Fin.ext hy,
    pathGraph_kemenyEdgeDeriv_zero_chord (n := 15) (by omega) hk1 hkn]; simpa using hv

/-- Exact rational Kemeny edge derivatives of `SimpleGraph.pathGraph 15` along `{0, k}` for
Table 3 pairs `7 ≤ k ≤ 14`. -/
theorem pathGraph_fifteen_table3_kemenyEdgeDeriv_exact :
    (pathGraph 15).kemenyEdgeDeriv {s((0 : Fin 15), 7)} = -976 / 7 ∧
    (pathGraph 15).kemenyEdgeDeriv {s((0 : Fin 15), 8)} = -5371 / 28 ∧
    (pathGraph 15).kemenyEdgeDeriv {s((0 : Fin 15), 9)} = -1740 / 7 ∧
    (pathGraph 15).kemenyEdgeDeriv {s((0 : Fin 15), 10)} = -8579 / 28 ∧
    (pathGraph 15).kemenyEdgeDeriv {s((0 : Fin 15), 11)} = -2528 / 7 ∧
    (pathGraph 15).kemenyEdgeDeriv {s((0 : Fin 15), 12)} = -11419 / 28 ∧
    (pathGraph 15).kemenyEdgeDeriv {s((0 : Fin 15), 13)} = -3084 / 7 ∧
    (pathGraph 15).kemenyEdgeDeriv {s((0 : Fin 15), 14)} = -12675 / 28 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact path15_zero_chord_eq _ (by omega) (by omega) _ rfl _ (by norm_num)

/-- Exact rational Kemeny constants `(pathAddEdge 15 0 k).kemenyConstant` for `7 ≤ k ≤ 14`. -/
theorem pathGraph_fifteen_table3_kemenyConstant_exact :
    (pathAddEdge 15 0 7).kemenyConstant = 1477 / 30 ∧
    (pathAddEdge 15 0 8).kemenyConstant = 677 / 15 ∧
    (pathAddEdge 15 0 9).kemenyConstant = 83 / 2 ∧
    (pathAddEdge 15 0 10).kemenyConstant = 578 / 15 ∧
    (pathAddEdge 15 0 11).kemenyConstant = 1093 / 30 ∧
    (pathAddEdge 15 0 12).kemenyConstant = 177 / 5 ∧
    (pathAddEdge 15 0 13).kemenyConstant = 1069 / 30 ∧
    (pathAddEdge 15 0 14).kemenyConstant = 112 / 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [pathGraph_addEdge_kemenyConstant (by omega) (by omega) (by omega)]; norm_num

/-- Exact rational Kemeny constant differences `ΔK` for Table 3 pairs `7 ≤ k ≤ 14`. -/
theorem pathGraph_fifteen_table3_deltaK_exact :
    (pathAddEdge 15 0 7).kemenyConstant - (pathGraph 15).kemenyConstant = -244 / 15 ∧
    (pathAddEdge 15 0 8).kemenyConstant - (pathGraph 15).kemenyConstant = -611 / 30 ∧
    (pathAddEdge 15 0 9).kemenyConstant - (pathGraph 15).kemenyConstant = -24 ∧
    (pathAddEdge 15 0 10).kemenyConstant - (pathGraph 15).kemenyConstant = -809 / 30 ∧
    (pathAddEdge 15 0 11).kemenyConstant - (pathGraph 15).kemenyConstant = -436 / 15 ∧
    (pathAddEdge 15 0 12).kemenyConstant - (pathGraph 15).kemenyConstant = -301 / 10 ∧
    (pathAddEdge 15 0 13).kemenyConstant - (pathGraph 15).kemenyConstant = -448 / 15 ∧
    (pathAddEdge 15 0 14).kemenyConstant - (pathGraph 15).kemenyConstant = -169 / 6 := by
  simp only [pathGraph_fifteen_table3_kemenyConstant_exact, pathGraph_fifteen_kemenyConstant]
  norm_num

/-- Printed one-decimal Table 3 (`fig:eight-ninths`) checks (`± 1 / 20`, exact at `k = 9, 12`). -/
theorem pathGraph_fifteen_table3_approx :
    |(pathGraph 15).kemenyEdgeDeriv {s((0 : Fin 15), 7)} - (-139.4)| < 1 / 20 ∧
    |(pathGraph 15).kemenyEdgeDeriv {s((0 : Fin 15), 8)} - (-191.8)| < 1 / 20 ∧
    |(pathGraph 15).kemenyEdgeDeriv {s((0 : Fin 15), 9)} - (-248.6)| < 1 / 20 ∧
    |(pathGraph 15).kemenyEdgeDeriv {s((0 : Fin 15), 10)} - (-306.4)| < 1 / 20 ∧
    |(pathGraph 15).kemenyEdgeDeriv {s((0 : Fin 15), 11)} - (-361.1)| < 1 / 20 ∧
    |(pathGraph 15).kemenyEdgeDeriv {s((0 : Fin 15), 12)} - (-407.8)| < 1 / 20 ∧
    |(pathGraph 15).kemenyEdgeDeriv {s((0 : Fin 15), 13)} - (-440.6)| < 1 / 20 ∧
    |(pathGraph 15).kemenyEdgeDeriv {s((0 : Fin 15), 14)} - (-452.7)| < 1 / 20 ∧
    |((pathAddEdge 15 0 7).kemenyConstant - (pathGraph 15).kemenyConstant) - (-16.3)| < 1 / 20 ∧
    |((pathAddEdge 15 0 8).kemenyConstant - (pathGraph 15).kemenyConstant) - (-20.4)| < 1 / 20 ∧
    (pathAddEdge 15 0 9).kemenyConstant - (pathGraph 15).kemenyConstant = -24.0 ∧
    |((pathAddEdge 15 0 10).kemenyConstant - (pathGraph 15).kemenyConstant) - (-27.0)| < 1 / 20 ∧
    |((pathAddEdge 15 0 11).kemenyConstant - (pathGraph 15).kemenyConstant) - (-29.1)| < 1 / 20 ∧
    (pathAddEdge 15 0 12).kemenyConstant - (pathGraph 15).kemenyConstant = -30.1 ∧
    |((pathAddEdge 15 0 13).kemenyConstant - (pathGraph 15).kemenyConstant) - (-29.9)| < 1 / 20 ∧
    |((pathAddEdge 15 0 14).kemenyConstant - (pathGraph 15).kemenyConstant) - (-28.2)| <
      1 / 20 := by
  simp only [pathGraph_fifteen_table3_kemenyEdgeDeriv_exact, pathGraph_fifteen_table3_deltaK_exact]
  norm_num

/-- Among all non-edges `{0, k}` (`2 ≤ k ≤ 14`) of `SimpleGraph.pathGraph 15`, `k = 12` uniquely
minimizes `ΔK` (`-301 / 10`). -/
theorem pathGraph_fifteen_min_deltaK_at_twelve {k : ℕ} (hk2 : 2 ≤ k) (hk15 : k < 15) :
    (pathAddEdge 15 0 12).kemenyConstant - (pathGraph 15).kemenyConstant ≤
      (pathAddEdge 15 0 k).kemenyConstant - (pathGraph 15).kemenyConstant ∧
    (k ≠ 12 → (pathAddEdge 15 0 12).kemenyConstant - (pathGraph 15).kemenyConstant <
      (pathAddEdge 15 0 k).kemenyConstant - (pathGraph 15).kemenyConstant) := by
  rw [pathGraph_fifteen_table3_kemenyConstant_exact.2.2.2.2.2.1,
    pathGraph_addEdge_kemenyConstant (n := 15) (by omega) hk2 hk15]
  interval_cases k <;> refine ⟨by norm_num, fun hne ↦ by first | exact absurd rfl hne | norm_num⟩

/-- Among all pairs `{0, k}` (`1 ≤ k ≤ 14`) of `SimpleGraph.pathGraph 15`, `k = 14`
(`SimpleGraph.pathEndPair 15`) uniquely minimizes `kemenyEdgeDeriv` (`-12675 / 28`). -/
theorem pathGraph_fifteen_min_kemenyEdgeDeriv_at_fourteen {k : ℕ} (hk1 : 1 ≤ k) (hk15 : k < 15) :
    (pathGraph 15).kemenyEdgeDeriv {pathEndPair 15 (by omega)} ≤
      (pathGraph 15).kemenyEdgeDeriv {s((0 : Fin 15), ⟨k, hk15⟩)} ∧
    (k ≠ 14 → (pathGraph 15).kemenyEdgeDeriv {pathEndPair 15 (by omega)} <
      (pathGraph 15).kemenyEdgeDeriv {s((0 : Fin 15), ⟨k, hk15⟩)}) := by
  rw [pathGraph_kemenyEdgeDeriv_endPair, show (0 : Fin 15) = ⟨0, by omega⟩ from rfl,
    pathGraph_kemenyEdgeDeriv_zero_chord (n := 15) (by omega) hk1 hk15]
  interval_cases k <;> refine ⟨by norm_num, fun hne ↦ by first | exact absurd rfl hne | norm_num⟩

/-- Section 3.2 minimizer separation on `SimpleGraph.pathGraph 15`: `{0, 12}` strictly minimizes
`ΔK`, whereas `{0, 14}` strictly minimizes `kemenyEdgeDeriv`. -/
theorem pathGraph_fifteen_table3_minimizer_separation :
    (pathAddEdge 15 0 12).kemenyConstant - (pathGraph 15).kemenyConstant <
      (pathAddEdge 15 0 14).kemenyConstant - (pathGraph 15).kemenyConstant ∧
    (pathGraph 15).kemenyEdgeDeriv {s((0 : Fin 15), 14)} <
      (pathGraph 15).kemenyEdgeDeriv {s((0 : Fin 15), 12)} := by
  simp only [pathGraph_fifteen_table3_deltaK_exact, pathGraph_fifteen_table3_kemenyEdgeDeriv_exact]
  norm_num

end Papers.arxiv_2211_01495
