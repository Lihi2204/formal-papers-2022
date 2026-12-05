module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakander Hayat, Muhammad Arshad, Kinkar
   Chandra Das, "On the Sombor index of graphs with given connectivity and number of bridges",
   arXiv:2208.09993, https://arxiv.org/abs/2208.09993. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2208_09993.Preliminaries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Maximum Sombor Index of Graphs with Given Vertex Connectivity

Formalizes Section 5 (Lemma 7 and Theorem 6) of Sakander Hayat, Muhammad Arshad, and Kinkar
Chandra Das, *On the Sombor index of graphs with given connectivity and number of bridges*
(`arXiv:2208.09993`):

- Complete join family `joinSplitCliqueGraph k₁ k₂ k` modeling $(K_{k_1} \cup K_{k_2}) \vee K_k$
  and the extremal family `extremalConnectivityGraph n k` modeling
  $(K_{n-k-1} \cup K_1) \vee K_k$.
- Exact Sombor index formula `somborSplitFn` for $(K_{k_1} \cup K_{k_2}) \vee K_k$ and strict
  monotonicity `somborSplitFn_lt_step` under shifting $(k_1, k_2) \mapsto (k_1 + 1, k_2 - 1)$
  for $k_1 \ge k_2 \ge 1$ (`Lemma \ref{pq1}`).
- Sharp upper bound `somborIndex_le_of_inConnectivityClass` on $SO(\Gamma)$ for all
  $\Gamma \in \mathbb{V}_n^k$ ($1 \le k \le n - 1$) with equality characterization
  $\Gamma \cong (K_{n-k-1} \cup K_1) \vee K_k$ (`Theorem \ref{thmconnectivity}`).

## Main declarations

- `Papers.arxiv_2208_09993.joinSplitCliqueGraph`,
  `Papers.arxiv_2208_09993.extremalConnectivityGraph`
- `Papers.arxiv_2208_09993.somborSplitFn`,
  `Papers.arxiv_2208_09993.extremalConnectivityBound`,
  `Papers.arxiv_2208_09993.somborSplitFn_eq_extremalConnectivityBound`
- `Papers.arxiv_2208_09993.somborSplitFn_lt_step`
- `Papers.arxiv_2208_09993.somborIndex_joinSplitCliqueGraph`,
  `Papers.arxiv_2208_09993.joinSplitCliqueGraph_inConnectivityClass`
- `Papers.arxiv_2208_09993.somborIndex_le_of_inConnectivityClass`

## Source correspondence

Compiled source `Sombor-index--R0.tex` (`arXiv:2208.09993`):
- Section 5: `somborSplitFn`, `somborSplitFn_lt_step`.
- Section 5: `extremalConnectivityGraph`,
  `extremalConnectivityBound`, `somborIndex_le_of_inConnectivityClass`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_09993

open SimpleGraph

/-! ### 1. Split-Clique Join Family and Function $f(k_1, k_2)$ -/

section Definitions

/-- The complete join $(K_{k_1} \cup K_{k_2}) \vee K_k$ on `(Fin k₁ ⊕ Fin k₂) ⊕ Fin k`. -/
def joinSplitCliqueGraph (k₁ k₂ k : ℕ) : SimpleGraph ((Fin k₁ ⊕ Fin k₂) ⊕ Fin k) :=
  ((⊤ : SimpleGraph (Fin k₁)) ⊕g (⊤ : SimpleGraph (Fin k₂))).join (⊤ : SimpleGraph (Fin k))

/-- The extremal graph $(K_{n-k-1} \cup K_1) \vee K_k$ on
`(Fin (n - k - 1) ⊕ Fin 1) ⊕ Fin k`. -/
def extremalConnectivityGraph (n k : ℕ) : SimpleGraph ((Fin (n - k - 1) ⊕ Fin 1) ⊕ Fin k) :=
  joinSplitCliqueGraph (n - k - 1) 1 k

/-- The Sombor index formula $f(k_1, k_2)$ of $(K_{k_1} \cup K_{k_2}) \vee K_k$ for
$n = k_1 + k + k_2$ (`Lemma \ref{pq1}`). -/
noncomputable def somborSplitFn (n k k₁ k₂ : ℕ) : ℝ :=
  Real.sqrt 2 * (k₁.choose 2 : ℝ) * ((k + k₁ - 1 : ℕ) : ℝ) +
  Real.sqrt 2 * (k.choose 2 : ℝ) * ((n - 1 : ℕ) : ℝ) +
  Real.sqrt 2 * (k₂.choose 2 : ℝ) * ((k + k₂ - 1 : ℕ) : ℝ) +
  (k : ℝ) * (k₁ : ℝ) * Real.sqrt (((n - 1 : ℕ) : ℝ) ^ 2 + ((k + k₁ - 1 : ℕ) : ℝ) ^ 2) +
  (k : ℝ) * (k₂ : ℝ) * Real.sqrt (((n - 1 : ℕ) : ℝ) ^ 2 + ((k + k₂ - 1 : ℕ) : ℝ) ^ 2)

/-- The sharp upper bound in `Theorem \ref{thmconnectivity}` for $\mathbb{V}_n^k$. -/
noncomputable def extremalConnectivityBound (n k : ℕ) : ℝ :=
  Real.sqrt 2 * ((n - k - 1).choose 2 : ℝ) * ((n - 2 : ℕ) : ℝ) +
  Real.sqrt 2 * (k.choose 2 : ℝ) * ((n - 1 : ℕ) : ℝ) +
  (k : ℝ) * ((n - k - 1 : ℕ) : ℝ) *
    Real.sqrt (((n - 1 : ℕ) : ℝ) ^ 2 + ((n - 2 : ℕ) : ℝ) ^ 2) +
  (k : ℝ) * Real.sqrt (((n - 1 : ℕ) : ℝ) ^ 2 + (k : ℝ) ^ 2)

/-- Specialization $f(n - k - 1, 1)$ matches `extremalConnectivityBound n k` for all
$1 \le k \le n - 1$. -/
theorem somborSplitFn_eq_extremalConnectivityBound {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    somborSplitFn n k (n - k - 1) 1 = extremalConnectivityBound n k := by
  have hc12 : (1 : ℕ).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp only [somborSplitFn, extremalConnectivityBound, hc12, Nat.cast_zero,
    mul_zero, zero_mul, add_zero, Nat.cast_one, mul_one]
  have hk1 : k + 1 - 1 = k := by omega
  rw [hk1]
  rcases eq_or_lt_of_le (show k ≤ n - 1 by omega) with rfl | hlt
  · have hzero : n - (n - 1) - 1 = 0 := by omega
    simp [hzero]
  · have hsub : k + (n - k - 1) - 1 = n - 2 := by omega
    rw [hsub]

end Definitions

/-! ### 2. Monotonicity Lemma for $f(k_1, k_2)$ (Lemma 7) -/

section LemmaPq1

private lemma choose_two_cast (m : ℕ) :
    (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih]
    push_cast
    ring

/-- **Lemma 7**: for positive integers $k_1, k, k_2, n$ with $n = k_1 + k + k_2$
and $k_1 \ge k_2$, we have $f(k_1 + 1, k_2 - 1) - f(k_1, k_2) > 0$. -/
theorem somborSplitFn_lt_step {k₁ k k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk : 1 ≤ k) (hk₂ : 1 ≤ k₂)
    (hn : n = k₁ + k + k₂) (hge : k₂ ≤ k₁) :
    0 < somborSplitFn n k (k₁ + 1) (k₂ - 1) - somborSplitFn n k k₁ k₂ := by
  simp only [somborSplitFn, choose_two_cast]
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  have ha1 : ((k + (k₁ + 1) - 1 : ℕ) : ℝ) = (k : ℝ) + (k₁ : ℝ) := by
    have : k + (k₁ + 1) - 1 = k + k₁ := by omega
    rw [this]; push_cast; ring
  have ha0 : ((k + k₁ - 1 : ℕ) : ℝ) = (k : ℝ) + (k₁ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hb0 : ((k + k₂ - 1 : ℕ) : ℝ) = (k : ℝ) + (k₂ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hb_minus : ((k + (k₂ - 1) - 1 : ℕ) : ℝ) = (k : ℝ) + (k₂ : ℝ) - 2 := by
    have : k + (k₂ - 1) - 1 = k + k₂ - 2 := by omega
    rw [this, Nat.cast_sub (by omega)]; push_cast; ring
  have hk2_sub : ((k₂ - 1 : ℕ) : ℝ) = (k₂ : ℝ) - 1 := by rw [Nat.cast_sub hk₂, Nat.cast_one]
  rw [hn1, ha1, ha0, hb0, hb_minus, hk2_sub]
  push_cast
  set N : ℝ := (n : ℝ) - 1
  set A : ℝ := (k : ℝ) + (k₁ : ℝ)
  set B : ℝ := (k : ℝ) + (k₂ : ℝ) - 1
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk1_pos : (1 : ℝ) ≤ (k₁ : ℝ) := Nat.one_le_cast.mpr hk₁
  have hk2_pos : (1 : ℝ) ≤ (k₂ : ℝ) := Nat.one_le_cast.mpr hk₂
  have hge_r : (k₂ : ℝ) ≤ (k₁ : ℝ) := Nat.cast_le.mpr hge
  have hn_r : (n : ℝ) = (k₁ : ℝ) + (k : ℝ) + (k₂ : ℝ) := by exact_mod_cast hn
  have hN_ge_A : A ≤ N := by
    dsimp only [N, A]; rw [hn_r]; linarith
  have hA_gt_B : B < A := by
    dsimp only [A, B]; linarith
  have hN_gt_B : B < N := by linarith
  have hB_nonneg : 0 ≤ B := by
    dsimp only [B]; linarith
  have hB1_nonneg : 0 ≤ B - 1 := by
    dsimp only [B]; linarith
  have hN_pos : 0 < N := by
    dsimp only [N]; rw [hn_r]; linarith
  -- Claim 1: √(N^2 + A^2) * √(N^2 + (B-1)^2) > √(N^2 + B^2) * √(N^2 + (A-1)^2)
  set S_A : ℝ := Real.sqrt (N ^ 2 + A ^ 2)
  set S_A1 : ℝ := Real.sqrt (N ^ 2 + (A - 1) ^ 2)
  set S_B : ℝ := Real.sqrt (N ^ 2 + B ^ 2)
  set S_B1 : ℝ := Real.sqrt (N ^ 2 + (B - 1) ^ 2)
  have hSA_pos : 0 < S_A := Real.sqrt_pos.mpr (by positivity)
  have hSA1_pos : 0 < S_A1 := Real.sqrt_pos.mpr (by positivity)
  have hSB_pos : 0 < S_B := Real.sqrt_pos.mpr (by positivity)
  have hSB1_pos : 0 < S_B1 := Real.sqrt_pos.mpr (by positivity)
  have hClaim1 : S_B * S_A1 < S_A * S_B1 := by
    have hsq : (S_B * S_A1) ^ 2 < (S_A * S_B1) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hdiff :
          (N ^ 2 + A ^ 2) * (N ^ 2 + (B - 1) ^ 2) -
          (N ^ 2 + B ^ 2) * (N ^ 2 + (A - 1) ^ 2) =
          2 * (N ^ 2 - A * B) * (A - B) + (A ^ 2 - B ^ 2) := by ring
      have hAB_lt_N2 : A * B < N ^ 2 := by
        calc A * B < N * N := mul_lt_mul' hN_ge_A hN_gt_B hB_nonneg hN_pos
          _ = N ^ 2 := (sq N).symm
      have hAB_sq : B ^ 2 < A ^ 2 := by nlinarith only [hA_gt_B, hB_nonneg]
      nlinarith only [hdiff, hAB_lt_N2, hAB_sq, hA_gt_B]
    have h1 : 0 < S_B * S_A1 := mul_pos hSB_pos hSA1_pos
    have h2 : 0 < S_A * S_B1 := mul_pos hSA_pos hSB1_pos
    nlinarith only [hsq, h1, h2]
  -- Claim 2: S_A - S_A1 > S_B - S_B1
  have hClaim2 : S_B - S_B1 < S_A - S_A1 := by
    have hsq : (S_B + S_A1) ^ 2 < (S_A + S_B1) ^ 2 := by
      have h1 : (S_A + S_B1) ^ 2 =
          (N ^ 2 + A ^ 2) + (N ^ 2 + (B - 1) ^ 2) + 2 * (S_A * S_B1) := by
        rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
      have h2 : (S_B + S_A1) ^ 2 =
          (N ^ 2 + B ^ 2) + (N ^ 2 + (A - 1) ^ 2) + 2 * (S_B * S_A1) := by
        rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
      rw [h1, h2]
      have hlin : (N ^ 2 + A ^ 2) + (N ^ 2 + (B - 1) ^ 2) -
          ((N ^ 2 + B ^ 2) + (N ^ 2 + (A - 1) ^ 2)) = 2 * (A - B) := by ring
      linarith only [hlin, hClaim1, hA_gt_B]
    have h1 : 0 < S_B + S_A1 := add_pos hSB_pos hSA1_pos
    have h2 : 0 < S_A + S_B1 := add_pos hSA_pos hSB1_pos
    nlinarith only [hsq, h1, h2]
  have h_quad :
      ((k₁ : ℝ) + 1) * ((k₁ : ℝ) + 1 - 1) / 2 * A -
      (k₁ : ℝ) * ((k₁ : ℝ) - 1) / 2 * (A - 1) +
      (((k₂ : ℝ) - 1) * ((k₂ : ℝ) - 1 - 1) / 2 * (B - 1) -
      (k₂ : ℝ) * ((k₂ : ℝ) - 1) / 2 * B) =
      (k₁ : ℝ) / 2 * (2 * (k : ℝ) + 3 * (k₁ : ℝ) - 1) -
      ((k₂ : ℝ) - 1) / 2 * (2 * (k : ℝ) + 3 * (k₂ : ℝ) - 4) := by
    simp only [A, B]; ring
  have h_quad_pos :
      0 < Real.sqrt 2 *
        (((k₁ : ℝ) + 1) * ((k₁ : ℝ) + 1 - 1) / 2 * A -
        (k₁ : ℝ) * ((k₁ : ℝ) - 1) / 2 * (A - 1) +
        (((k₂ : ℝ) - 1) * ((k₂ : ℝ) - 1 - 1) / 2 * (B - 1) -
        (k₂ : ℝ) * ((k₂ : ℝ) - 1) / 2 * B)) := by
    rw [h_quad]
    refine mul_pos (Real.sqrt_pos.mpr (by norm_num)) ?_
    nlinarith only [hk_pos, hk1_pos, hk2_pos, hge_r]
  have hSA_ge_SA1 : S_A1 ≤ S_A := by
    refine Real.sqrt_le_sqrt ?_
    have hA1 : 1 ≤ A := by dsimp only [A]; linarith only [hk_pos, hk1_pos]
    nlinarith only [hA1]
  have hSA_gt_SB1 : S_B1 < S_A := by
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    nlinarith only [hA_gt_B, hB1_nonneg]
  have h_sqrt_part :
      (k : ℝ) * ((k₁ : ℝ) + 1) * S_A - (k : ℝ) * (k₁ : ℝ) * S_A1 +
      ((k : ℝ) * ((k₂ : ℝ) - 1) * S_B1 - (k : ℝ) * (k₂ : ℝ) * S_B) =
      (k : ℝ) * (k₂ : ℝ) * ((S_A - S_A1) - (S_B - S_B1)) +
      (k : ℝ) * ((k₁ : ℝ) - (k₂ : ℝ)) * (S_A - S_A1) +
      (k : ℝ) * (S_A - S_B1) := by ring
  have h_sqrt_pos :
      0 < (k : ℝ) * ((k₁ : ℝ) + 1) * S_A - (k : ℝ) * (k₁ : ℝ) * S_A1 +
        ((k : ℝ) * ((k₂ : ℝ) - 1) * S_B1 - (k : ℝ) * (k₂ : ℝ) * S_B) := by
    rw [h_sqrt_part]
    have hk_k2 : 0 < (k : ℝ) * (k₂ : ℝ) :=
      mul_pos (by linarith only [hk_pos]) (by linarith only [hk2_pos])
    have t1 : 0 < (k : ℝ) * (k₂ : ℝ) * ((S_A - S_A1) - (S_B - S_B1)) :=
      mul_pos hk_k2 (sub_pos.mpr hClaim2)
    have t2 : 0 ≤ (k : ℝ) * ((k₁ : ℝ) - (k₂ : ℝ)) * (S_A - S_A1) :=
      mul_nonneg (mul_nonneg (by linarith only [hk_pos]) (sub_nonneg.mpr hge_r))
        (sub_nonneg.mpr hSA_ge_SA1)
    have t3 : 0 < (k : ℝ) * (S_A - S_B1) :=
      mul_pos (by linarith only [hk_pos]) (sub_pos.mpr hSA_gt_SB1)
    linarith only [t1, t2, t3]
  have h_total_eq :
      (Real.sqrt 2 * (((k₁ : ℝ) + 1) * ((k₁ : ℝ) + 1 - 1) / 2) * A +
        Real.sqrt 2 * ((k : ℝ) * ((k : ℝ) - 1) / 2) * N +
        Real.sqrt 2 * (((k₂ : ℝ) - 1) * ((k₂ : ℝ) - 1 - 1) / 2) * (B - 1) +
        (k : ℝ) * ((k₁ : ℝ) + 1) * S_A + (k : ℝ) * ((k₂ : ℝ) - 1) * S_B1) -
      (Real.sqrt 2 * ((k₁ : ℝ) * ((k₁ : ℝ) - 1) / 2) * (A - 1) +
        Real.sqrt 2 * ((k : ℝ) * ((k : ℝ) - 1) / 2) * N +
        Real.sqrt 2 * ((k₂ : ℝ) * ((k₂ : ℝ) - 1) / 2) * B +
        (k : ℝ) * (k₁ : ℝ) * S_A1 + (k : ℝ) * (k₂ : ℝ) * S_B) =
      Real.sqrt 2 *
        (((k₁ : ℝ) + 1) * ((k₁ : ℝ) + 1 - 1) / 2 * A -
        (k₁ : ℝ) * ((k₁ : ℝ) - 1) / 2 * (A - 1) +
        (((k₂ : ℝ) - 1) * ((k₂ : ℝ) - 1 - 1) / 2 * (B - 1) -
        (k₂ : ℝ) * ((k₂ : ℝ) - 1) / 2 * B)) +
      ((k : ℝ) * ((k₁ : ℝ) + 1) * S_A - (k : ℝ) * (k₁ : ℝ) * S_A1 +
        ((k : ℝ) * ((k₂ : ℝ) - 1) * S_B1 - (k : ℝ) * (k₂ : ℝ) * S_B)) := by ring
  have hB_sub : (k : ℝ) + (k₂ : ℝ) - 2 = B - 1 := by dsimp only [B]; ring
  have hSB1_fold : Real.sqrt (N ^ 2 + (B - 1) ^ 2) = S_B1 := rfl
  rw [hB_sub, hSB1_fold, h_total_eq]
  exact add_pos h_quad_pos h_sqrt_pos

end LemmaPq1

/-! ### 3. Properties of $(K_{k_1} \cup K_{k_2}) \vee K_k$ -/

section JoinSplitProperties

/-- Exact Sombor index evaluation for $(K_{k_1} \cup K_{k_2}) \vee K_k$. -/
theorem somborIndex_joinSplitCliqueGraph {k₁ k₂ k : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk : 1 ≤ k) :
    let _ : DecidableRel (joinSplitCliqueGraph k₁ k₂ k).Adj := by
      classical exact inferInstance
    (joinSplitCliqueGraph k₁ k₂ k).somborIndex = somborSplitFn (k₁ + k + k₂) k k₁ k₂ := by
  classical
  let G := joinSplitCliqueGraph k₁ k₂ k
  have hadj_iff : ∀ u v : (Fin k₁ ⊕ Fin k₂) ⊕ Fin k,
      G.Adj u v ↔ ((⊤ ⊕g ⊤).join ⊤).Adj u v := fun _ _ ↦ Iff.rfl
  have hdeg_ll : ∀ i : Fin k₁, G.degree (.inl (.inl i)) = k + k₁ - 1 := by
    intro i
    rw [← G.card_neighborFinset_eq_degree]
    let e1 : Fin k₁ ↪ (Fin k₁ ⊕ Fin k₂) ⊕ Fin k :=
      ⟨fun j ↦ .inl (.inl j), fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)⟩
    let e2 : Fin k ↪ (Fin k₁ ⊕ Fin k₂) ⊕ Fin k := ⟨fun s ↦ .inr s, fun _ _ h ↦ Sum.inr.inj h⟩
    have he1 : ∀ j, e1 j = .inl (.inl j) := fun _ ↦ rfl
    have he2 : ∀ s, e2 s = .inr s := fun _ ↦ rfl
    have hset : G.neighborFinset (.inl (.inl i)) =
        ((Finset.univ.erase i).map e1) ∪ (Finset.univ.map e2) := by
      ext x
      rw [mem_neighborFinset, hadj_iff]
      rcases x with (j | j) | s
      · simp [he1, he2, join_adj, sum_adj, eq_comm]
      · simp [he1, he2, join_adj, sum_adj]
      · simp [he1, he2, join_adj]
    rw [hset, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Finset.card_fin]
    · omega
    · rw [Finset.disjoint_left]; intro x hx
      simp only [Finset.mem_map, he1] at hx
      rcases hx with ⟨a, _, rfl⟩; simp [he2]
  have hdeg_lr : ∀ j : Fin k₂, G.degree (.inl (.inr j)) = k + k₂ - 1 := by
    intro j
    rw [← G.card_neighborFinset_eq_degree]
    let e1 : Fin k₂ ↪ (Fin k₁ ⊕ Fin k₂) ⊕ Fin k :=
      ⟨fun i ↦ .inl (.inr i), fun _ _ h ↦ Sum.inr.inj (Sum.inl.inj h)⟩
    let e2 : Fin k ↪ (Fin k₁ ⊕ Fin k₂) ⊕ Fin k := ⟨fun s ↦ .inr s, fun _ _ h ↦ Sum.inr.inj h⟩
    have he1 : ∀ i, e1 i = .inl (.inr i) := fun _ ↦ rfl
    have he2 : ∀ s, e2 s = .inr s := fun _ ↦ rfl
    have hset : G.neighborFinset (.inl (.inr j)) =
        ((Finset.univ.erase j).map e1) ∪ (Finset.univ.map e2) := by
      ext x
      rw [mem_neighborFinset, hadj_iff]
      rcases x with (i | i) | s
      · simp [he1, he2, join_adj, sum_adj]
      · simp [he1, he2, join_adj, sum_adj, eq_comm]
      · simp [he1, he2, join_adj]
    rw [hset, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, Finset.card_fin]
    · omega
    · rw [Finset.disjoint_left]; intro x hx
      simp only [Finset.mem_map, he1] at hx
      rcases hx with ⟨a, _, rfl⟩; simp [he2]
  have hdeg_r : ∀ s : Fin k, G.degree (.inr s) = k₁ + k + k₂ - 1 := by
    intro s
    rw [← G.card_neighborFinset_eq_degree]
    let e1 : Fin k₁ ⊕ Fin k₂ ↪ (Fin k₁ ⊕ Fin k₂) ⊕ Fin k :=
      ⟨fun x ↦ .inl x, fun _ _ h ↦ Sum.inl.inj h⟩
    let e2 : Fin k ↪ (Fin k₁ ⊕ Fin k₂) ⊕ Fin k := ⟨fun t ↦ .inr t, fun _ _ h ↦ Sum.inr.inj h⟩
    have he1 : ∀ x, e1 x = .inl x := fun _ ↦ rfl
    have he2 : ∀ t, e2 t = .inr t := fun _ ↦ rfl
    have hset : G.neighborFinset (.inr s) =
        (Finset.univ.map e1) ∪ ((Finset.univ.erase s).map e2) := by
      ext x
      rw [mem_neighborFinset, hadj_iff]
      rcases x with x | t
      · simp [he1, he2, join_adj]
      · simp [he1, he2, join_adj, eq_comm]
    rw [hset, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map,
      Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_fin, Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    · omega
    · rw [Finset.disjoint_left]; intro x hx
      simp only [Finset.mem_map, he1] at hx
      rcases hx with ⟨a, _, rfl⟩; simp [he2]
  -- Partition `G.edgeFinset` into the 5 disjoint edge classes
  let f1 : Sym2 (Fin k₁) ↪ Sym2 ((Fin k₁ ⊕ Fin k₂) ⊕ Fin k) :=
    ⟨Sym2.map (Sum.inl ∘ Sum.inl), Sym2.map.injective (Sum.inl_injective.comp Sum.inl_injective)⟩
  let f2 : Sym2 (Fin k₂) ↪ Sym2 ((Fin k₁ ⊕ Fin k₂) ⊕ Fin k) :=
    ⟨Sym2.map (Sum.inl ∘ Sum.inr), Sym2.map.injective (Sum.inl_injective.comp Sum.inr_injective)⟩
  let f3 : Sym2 (Fin k) ↪ Sym2 ((Fin k₁ ⊕ Fin k₂) ⊕ Fin k) :=
    ⟨Sym2.map Sum.inr, Sym2.map.injective Sum.inr_injective⟩
  let f4 : Fin k × Fin k₁ ↪ Sym2 ((Fin k₁ ⊕ Fin k₂) ⊕ Fin k) :=
    ⟨fun p ↦ s(.inr p.1, .inl (.inl p.2)), fun ⟨s₁, i₁⟩ ⟨s₂, i₂⟩ h ↦ by
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inr.inj h1) (Sum.inl.inj (Sum.inl.inj h2))
      · exact absurd h1 (by simp)⟩
  let f5 : Fin k × Fin k₂ ↪ Sym2 ((Fin k₁ ⊕ Fin k₂) ⊕ Fin k) :=
    ⟨fun p ↦ s(.inr p.1, .inl (.inr p.2)), fun ⟨s₁, j₁⟩ ⟨s₂, j₂⟩ h ↦ by
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inr.inj h1) (Sum.inr.inj (Sum.inl.inj h2))
      · exact absurd h1 (by simp)⟩
  let E1 := (⊤ : SimpleGraph (Fin k₁)).edgeFinset.map f1
  let E2 := (⊤ : SimpleGraph (Fin k₂)).edgeFinset.map f2
  let E3 := (⊤ : SimpleGraph (Fin k)).edgeFinset.map f3
  let E4 := Finset.univ.map f4
  let E5 := Finset.univ.map f5
  have hf1 : ∀ a : Sym2 (Fin k₁), f1 a = Sym2.map (.inl ∘ .inl) a := fun _ ↦ rfl
  have hf2 : ∀ a : Sym2 (Fin k₂), f2 a = Sym2.map (.inl ∘ .inr) a := fun _ ↦ rfl
  have hf3 : ∀ a : Sym2 (Fin k), f3 a = Sym2.map .inr a := fun _ ↦ rfl
  have hf4 : ∀ p : Fin k × Fin k₁, f4 p = s(.inr p.1, .inl (.inl p.2)) := fun _ ↦ rfl
  have hf5 : ∀ p : Fin k × Fin k₂, f5 p = s(.inr p.1, .inl (.inr p.2)) := fun _ ↦ rfl
  have hpart : G.edgeFinset = E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5 := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [G.mem_edgeFinset, mem_edgeSet]
      rcases x with (i₁ | j₁) | s₁ <;> rcases y with (i₂ | j₂) | s₂
      · constructor
        · intro h
          have hij : i₁ ≠ i₂ := by simpa [G, joinSplitCliqueGraph, join_adj, sum_adj] using h
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨s(i₁, i₂), by simpa using hij, rfl⟩))))
        · simp only [Finset.mem_union, E1, E2, E3, E4, E5, Finset.mem_map, Finset.mem_univ,
            true_and, hf1, hf2, hf3, hf4, hf5]
          rintro ((((⟨a, ha, heq⟩ | ⟨a, _, heq⟩) | ⟨a, _, heq⟩) | ⟨p, heq⟩) | ⟨p, heq⟩)
          · induction a using Sym2.ind with
            | _ u v =>
              rw [mem_edgeFinset, mem_edgeSet, top_adj] at ha
              rw [Sym2.map_mk, Function.comp_apply, Function.comp_apply, Sym2.eq_iff] at heq
              have hadj : G.Adj (.inl (.inl i₁)) (.inl (.inl i₂)) ↔ i₁ ≠ i₂ := by
                simp [G, joinSplitCliqueGraph, join_adj, sum_adj]
              rw [hadj]
              rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have := Sum.inl.inj (Sum.inl.inj h1); have := Sum.inl.inj (Sum.inl.inj h2)
                subst u; subst v; exact ha
              · have := Sum.inl.inj (Sum.inl.inj h1); have := Sum.inl.inj (Sum.inl.inj h2)
                subst u; subst v; exact ha.symm
          · induction a using Sym2.ind with | _ u v => simp [Sym2.map_mk] at heq
          · induction a using Sym2.ind with | _ u v => simp [Sym2.map_mk] at heq
          · simp at heq
          · simp at heq
      · constructor
        · intro h; simp [G, joinSplitCliqueGraph, join_adj, sum_adj] at h
        · simp only [Finset.mem_union, E1, E2, E3, E4, E5, Finset.mem_map, Finset.mem_univ,
            true_and, hf1, hf2, hf3, hf4, hf5]
          rintro ((((⟨a, _, heq⟩ | ⟨a, _, heq⟩) | ⟨a, _, heq⟩) | ⟨p, heq⟩) | ⟨p, heq⟩) <;>
            (try (induction a using Sym2.ind with | _ u v => simp [Sym2.map_mk] at heq)) <;>
            simp at heq
      · constructor
        · intro _
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_map.mpr ⟨(s₂, i₁), Finset.mem_univ _, by simp [hf4, Sym2.eq_swap]⟩))
        · intro _; simp [G, joinSplitCliqueGraph, join_adj]
      · constructor
        · intro h; simp [G, joinSplitCliqueGraph, join_adj, sum_adj] at h
        · simp only [Finset.mem_union, E1, E2, E3, E4, E5, Finset.mem_map, Finset.mem_univ,
            true_and, hf1, hf2, hf3, hf4, hf5]
          rintro ((((⟨a, _, heq⟩ | ⟨a, _, heq⟩) | ⟨a, _, heq⟩) | ⟨p, heq⟩) | ⟨p, heq⟩) <;>
            (try (induction a using Sym2.ind with | _ u v => simp [Sym2.map_mk] at heq)) <;>
            simp at heq
      · constructor
        · intro h
          have hij : j₁ ≠ j₂ := by simpa [G, joinSplitCliqueGraph, join_adj, sum_adj] using h
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨s(j₁, j₂), by simpa using hij, rfl⟩))))
        · simp only [Finset.mem_union, E1, E2, E3, E4, E5, Finset.mem_map, Finset.mem_univ,
            true_and, hf1, hf2, hf3, hf4, hf5]
          rintro ((((⟨a, _, heq⟩ | ⟨a, ha, heq⟩) | ⟨a, _, heq⟩) | ⟨p, heq⟩) | ⟨p, heq⟩)
          · induction a using Sym2.ind with | _ u v => simp [Sym2.map_mk] at heq
          · induction a using Sym2.ind with
            | _ u v =>
              rw [mem_edgeFinset, mem_edgeSet, top_adj] at ha
              rw [Sym2.map_mk, Function.comp_apply, Function.comp_apply, Sym2.eq_iff] at heq
              have hadj : G.Adj (.inl (.inr j₁)) (.inl (.inr j₂)) ↔ j₁ ≠ j₂ := by
                simp [G, joinSplitCliqueGraph, join_adj, sum_adj]
              rw [hadj]
              rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have := Sum.inr.inj (Sum.inl.inj h1); have := Sum.inr.inj (Sum.inl.inj h2)
                subst u; subst v; exact ha
              · have := Sum.inr.inj (Sum.inl.inj h1); have := Sum.inr.inj (Sum.inl.inj h2)
                subst u; subst v; exact ha.symm
          · induction a using Sym2.ind with | _ u v => simp [Sym2.map_mk] at heq
          · simp at heq
          · simp at heq
      · constructor
        · intro _
          exact Finset.mem_union_right _
            (Finset.mem_map.mpr ⟨(s₂, j₁), Finset.mem_univ _, by simp [hf5, Sym2.eq_swap]⟩)
        · intro _; simp [G, joinSplitCliqueGraph, join_adj]
      · constructor
        · intro _
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_map.mpr ⟨(s₁, i₂), Finset.mem_univ _, rfl⟩))
        · intro _; simp [G, joinSplitCliqueGraph, join_adj]
      · constructor
        · intro _
          exact Finset.mem_union_right _
            (Finset.mem_map.mpr ⟨(s₁, j₂), Finset.mem_univ _, rfl⟩)
        · intro _; simp [G, joinSplitCliqueGraph, join_adj]
      · constructor
        · intro h
          have hij : s₁ ≠ s₂ := by simpa [G, joinSplitCliqueGraph, join_adj] using h
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_map.mpr ⟨s(s₁, s₂), by simpa using hij, rfl⟩)))
        · simp only [Finset.mem_union, E1, E2, E3, E4, E5, Finset.mem_map, Finset.mem_univ,
            true_and, hf1, hf2, hf3, hf4, hf5]
          rintro ((((⟨a, _, heq⟩ | ⟨a, _, heq⟩) | ⟨a, ha, heq⟩) | ⟨p, heq⟩) | ⟨p, heq⟩)
          · induction a using Sym2.ind with | _ u v => simp [Sym2.map_mk] at heq
          · induction a using Sym2.ind with | _ u v => simp [Sym2.map_mk] at heq
          · induction a using Sym2.ind with
            | _ u v =>
              rw [mem_edgeFinset, mem_edgeSet, top_adj] at ha
              rw [Sym2.map_mk, Sym2.eq_iff] at heq
              have hadj : G.Adj (.inr s₁) (.inr s₂) ↔ s₁ ≠ s₂ := by
                simp [G, joinSplitCliqueGraph, join_adj]
              rw [hadj]
              rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have := Sum.inr.inj h1; have := Sum.inr.inj h2; subst u; subst v; exact ha
              · have := Sum.inr.inj h1; have := Sum.inr.inj h2; subst u; subst v; exact ha.symm
          · simp at heq
          · simp at heq
  have hd12 : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]; intro e he1 he2
    rcases Finset.mem_map.mp he1 with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp he2 with ⟨b, _, heq⟩
    induction a using Sym2.ind; induction b using Sym2.ind
    simp [f1, f2, Sym2.map_mk] at heq
  have hd12_3 : Disjoint (E1 ∪ E2) E3 := by
    rw [Finset.disjoint_left]; intro e he12 he3
    rcases Finset.mem_map.mp he3 with ⟨b, _, rfl⟩
    rcases Finset.mem_union.mp he12 with he1 | he2
    · rcases Finset.mem_map.mp he1 with ⟨a, _, heq⟩
      induction a using Sym2.ind; induction b using Sym2.ind
      simp [f1, f3, Sym2.map_mk] at heq
    · rcases Finset.mem_map.mp he2 with ⟨a, _, heq⟩
      induction a using Sym2.ind; induction b using Sym2.ind
      simp [f2, f3, Sym2.map_mk] at heq
  have hd123_4 : Disjoint (E1 ∪ E2 ∪ E3) E4 := by
    rw [Finset.disjoint_left]; intro e he123 he4
    rcases Finset.mem_map.mp he4 with ⟨p, _, rfl⟩
    rcases Finset.mem_union.mp he123 with he12 | he3
    · rcases Finset.mem_union.mp he12 with he1 | he2
      · rcases Finset.mem_map.mp he1 with ⟨a, _, heq⟩
        induction a using Sym2.ind
        simp [f1, hf4, Sym2.map_mk] at heq
      · rcases Finset.mem_map.mp he2 with ⟨a, _, heq⟩
        induction a using Sym2.ind
        simp [f2, hf4, Sym2.map_mk] at heq
    · rcases Finset.mem_map.mp he3 with ⟨a, _, heq⟩
      induction a using Sym2.ind
      simp [f3, hf4, Sym2.map_mk] at heq
  have hd1234_5 : Disjoint (E1 ∪ E2 ∪ E3 ∪ E4) E5 := by
    rw [Finset.disjoint_left]; intro e he1234 he5
    rcases Finset.mem_map.mp he5 with ⟨p, _, rfl⟩
    rcases Finset.mem_union.mp he1234 with he123 | he4
    · rcases Finset.mem_union.mp he123 with he12 | he3
      · rcases Finset.mem_union.mp he12 with he1 | he2
        · rcases Finset.mem_map.mp he1 with ⟨a, _, heq⟩
          induction a using Sym2.ind
          simp [f1, hf5, Sym2.map_mk] at heq
        · rcases Finset.mem_map.mp he2 with ⟨a, _, heq⟩
          induction a using Sym2.ind
          simp [f2, hf5, Sym2.map_mk] at heq
      · rcases Finset.mem_map.mp he3 with ⟨a, _, heq⟩
        induction a using Sym2.ind
        simp [f3, hf5, Sym2.map_mk] at heq
    · rcases Finset.mem_map.mp he4 with ⟨q, _, heq⟩
      simp [hf4, hf5] at heq
  let w : Sym2 ((Fin k₁ ⊕ Fin k₂) ⊕ Fin k) → ℝ := Sym2.lift ⟨fun u v ↦
    Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2),
    fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩
  have hS1 : ∑ e ∈ E1, w e = Real.sqrt 2 * (k₁.choose 2 : ℝ) * ((k + k₁ - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_map]
    have hconst : ∀ a ∈ (⊤ : SimpleGraph (Fin k₁)).edgeFinset,
        w (f1 a) = Real.sqrt 2 * ((k + k₁ - 1 : ℕ) : ℝ) := by
      intro a _
      induction a using Sym2.ind with
      | _ u v =>
        simp only [f1, Function.Embedding.coeFn_mk, Sym2.map_mk, Function.comp_apply, w,
          Sym2.lift_mk, hdeg_ll]
        rw [← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg _)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hS2 : ∑ e ∈ E2, w e = Real.sqrt 2 * (k₂.choose 2 : ℝ) * ((k + k₂ - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_map]
    have hconst : ∀ a ∈ (⊤ : SimpleGraph (Fin k₂)).edgeFinset,
        w (f2 a) = Real.sqrt 2 * ((k + k₂ - 1 : ℕ) : ℝ) := by
      intro a _
      induction a using Sym2.ind with
      | _ u v =>
        simp only [f2, Function.Embedding.coeFn_mk, Sym2.map_mk, Function.comp_apply, w,
          Sym2.lift_mk, hdeg_lr]
        rw [← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg _)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hS3 : ∑ e ∈ E3, w e = Real.sqrt 2 * (k.choose 2 : ℝ) * ((k₁ + k + k₂ - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_map]
    have hconst : ∀ a ∈ (⊤ : SimpleGraph (Fin k)).edgeFinset,
        w (f3 a) = Real.sqrt 2 * ((k₁ + k + k₂ - 1 : ℕ) : ℝ) := by
      intro a _
      induction a using Sym2.ind with
      | _ u v =>
        simp only [f3, Function.Embedding.coeFn_mk, Sym2.map_mk, w, Sym2.lift_mk, hdeg_r]
        rw [← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg _)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hS4 : ∑ e ∈ E4, w e = (k : ℝ) * (k₁ : ℝ) *
      Real.sqrt (((k₁ + k + k₂ - 1 : ℕ) : ℝ) ^ 2 + ((k + k₁ - 1 : ℕ) : ℝ) ^ 2) := by
    rw [Finset.sum_map]
    have hconst : ∀ p ∈ (Finset.univ : Finset (Fin k × Fin k₁)),
        w (f4 p) = Real.sqrt (((k₁ + k + k₂ - 1 : ℕ) : ℝ) ^ 2 + ((k + k₁ - 1 : ℕ) : ℝ) ^ 2) := by
      intro p _
      change Real.sqrt ((G.degree (Sum.inr p.1) : ℝ) ^ 2 +
        (G.degree (Sum.inl (Sum.inl p.2)) : ℝ) ^ 2) = _
      rw [hdeg_r, hdeg_ll]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have hS5 : ∑ e ∈ E5, w e = (k : ℝ) * (k₂ : ℝ) *
      Real.sqrt (((k₁ + k + k₂ - 1 : ℕ) : ℝ) ^ 2 + ((k + k₂ - 1 : ℕ) : ℝ) ^ 2) := by
    rw [Finset.sum_map]
    have hconst : ∀ p ∈ (Finset.univ : Finset (Fin k × Fin k₂)),
        w (f5 p) = Real.sqrt (((k₁ + k + k₂ - 1 : ℕ) : ℝ) ^ 2 + ((k + k₂ - 1 : ℕ) : ℝ) ^ 2) := by
      intro p _
      change Real.sqrt ((G.degree (Sum.inr p.1) : ℝ) ^ 2 +
        (G.degree (Sum.inl (Sum.inr p.2)) : ℝ) ^ 2) = _
      rw [hdeg_r, hdeg_lr]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  change ∑ e ∈ G.edgeFinset, w e = _
  rw [hpart, Finset.sum_union hd1234_5, Finset.sum_union hd123_4, Finset.sum_union hd12_3,
    Finset.sum_union hd12, hS1, hS2, hS3, hS4, hS5]
  simp only [somborSplitFn]
  ring

/-- $(K_{k_1} \cup K_{k_2}) \vee K_k$ belongs to $\mathbb{V}_{k_1 + k + k_2}^k$ for all
$k_1, k_2, k \ge 1$. -/
theorem joinSplitCliqueGraph_inConnectivityClass {k₁ k₂ k : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk : 1 ≤ k) :
    InConnectivityClass (joinSplitCliqueGraph k₁ k₂ k) (k₁ + k + k₂) k where
  card_eq := by simp; omega
  connected := by
    let G := joinSplitCliqueGraph k₁ k₂ k
    let s₀ : Fin k := ⟨0, hk⟩
    refine (connected_iff_exists_forall_reachable G).mpr ⟨.inr s₀, fun x ↦ ?_⟩
    rcases x with x | s
    · exact (Adj.reachable (by simp [G, joinSplitCliqueGraph, join_adj])).symm
    · rcases eq_or_ne s s₀ with rfl | hne
      · rfl
      · exact (Adj.reachable (by simp [G, joinSplitCliqueGraph, join_adj, hne])).symm
  one_le_k := hk
  k_lt_n := by omega
  vertexConnectivity_eq := by
    let G := joinSplitCliqueGraph k₁ k₂ k
    apply le_antisymm
    · -- `S = Set.range Sum.inr` of size `k` separates `.inl (.inl 0)` from `.inl (.inr 0)`
      let S : Set ((Fin k₁ ⊕ Fin k₂) ⊕ Fin k) := Set.range Sum.inr
      have hcut : G.IsVertexCut S := by
        rw [isVertexCut_iff_not_preconnected_or_subsingleton]
        refine Or.inl fun hpre ↦ ?_
        let u : ↑Sᶜ := ⟨.inl (.inl ⟨0, hk₁⟩), by simp [S]⟩
        let v : ↑Sᶜ := ⟨.inl (.inr ⟨0, hk₂⟩), by simp [S]⟩
        obtain ⟨p⟩ := hpre u v
        have hstep : ∀ (a b : ↑Sᶜ), (G.induce Sᶜ).Adj a b →
            (∃ i, a.1 = .inl (.inl i)) → (∃ i, b.1 = .inl (.inl i)) := by
          intro a b hab ⟨i, hai⟩
          rcases b with ⟨(i' | j') | s', hb⟩
          · exact ⟨i', rfl⟩
          · exfalso
            change G.Adj a.1 (.inl (.inr j')) at hab
            rw [hai] at hab
            simp [G, joinSplitCliqueGraph, join_adj, sum_adj] at hab
          · exfalso
            exact hb ⟨s', rfl⟩
        have hwalk : ∀ {a b : ↑Sᶜ} (q : (G.induce Sᶜ).Walk a b),
            (∃ i, a.1 = .inl (.inl i)) → (∃ i, b.1 = .inl (.inl i)) := by
          intro a b q
          induction q with
          | nil => exact id
          | cons hadj _ ih => intro ha; exact ih (hstep _ _ hadj ha)
        obtain ⟨i', hi'⟩ := hwalk p ⟨⟨0, hk₁⟩, rfl⟩
        simp [v] at hi'
      have hle := hcut.vertexConnectivity_le
      have hScard : S.encard = k := by
        have hfin : S.Finite := Set.toFinite S
        rw [← hfin.cast_ncard_eq]
        dsimp only [S]
        rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
          Fintype.card_fin]
      rwa [hScard] at hle
    · -- Any set `S` of size `< k` misses at least one vertex `.inr s` which dominates `Sᶜ`
      have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (by omega)
      rw [← isVertexConnected_iff_le_vertexConnectivity, isVertexConnected_iff]
      refine ⟨?_, fun S hS ↦ ?_⟩
      · rw [ENat.card_eq_coe_fintype_card]
        simp only [Fintype.card_sum, Fintype.card_fin]
        exact_mod_cast (show k + 1 ≤ k₁ + k₂ + k by omega)
      · have hnot_all : ¬ ∀ s : Fin k, (.inr s : (Fin k₁ ⊕ Fin k₂) ⊕ Fin k) ∈ S := by
          intro hall
          have hsub : Set.range Sum.inr ⊆ S := by rintro _ ⟨s, rfl⟩; exact hall s
          have hle : (k : ℕ∞) ≤ S.encard := by
            let R : Set ((Fin k₁ ⊕ Fin k₂) ⊕ Fin k) := Set.range Sum.inr
            have hRfin : R.Finite := Set.toFinite R
            calc (k : ℕ∞) = R.encard := by
                  rw [← hRfin.cast_ncard_eq]
                  dsimp only [R]
                  rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
                    Fintype.card_fin]
              _ ≤ S.encard := Set.encard_le_encard hsub
          exact not_lt_of_ge hle hS
        push Not at hnot_all
        obtain ⟨s₀, hs₀⟩ := hnot_all
        let r₀ : ↑Sᶜ := ⟨.inr s₀, hs₀⟩
        intro a b
        have reach_r0 : ∀ x : ↑Sᶜ, (G.induce Sᶜ).Reachable r₀ x := by
          intro x
          rcases eq_or_ne x r₀ with rfl | hne
          · rfl
          · refine Adj.reachable ?_
            change G.Adj (.inr s₀) x.1
            rcases x with ⟨y | s, hx⟩
            · simp [G, joinSplitCliqueGraph, join_adj]
            · have hsne : s₀ ≠ s := fun h ↦ hne (Subtype.ext (by simp [r₀, h]))
              simp [G, joinSplitCliqueGraph, join_adj, hsne]
        exact (reach_r0 a).symm.trans (reach_r0 b)

end JoinSplitProperties

/-! ### 4. Extremal Connectivity Upper Bound (Theorem 6) -/

section TheoremConnectivity

private lemma somborIndex_lt_of_lt {V : Type*} [Fintype V] {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G) (hne : H ≠ G) :
    H.somborIndex < G.somborIndex := by
  classical
  have hex : ∃ u v, G.Adj u v ∧ ¬ H.Adj u v := by
    by_contra hall
    push Not at hall
    exact hne (le_antisymm hHG fun u v huv ↦ hall u v huv)
  obtain ⟨u, v, huvG, huvH⟩ := hex
  have hle_del : H ≤ G.deleteEdges {s(u, v)} := by
    intro a b hab
    rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨hHG hab, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact huvH hab
    · exact huvH hab.symm
  calc H.somborIndex ≤ (G.deleteEdges {s(u, v)}).somborIndex := somborIndex_mono hle_del
    _ < G.somborIndex := somborIndex_deleteEdge_lt G huvG

private lemma eq_top_of_vertexConnectivity_eq_sub_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V)
    (hconn : G.vertexConnectivity = (Fintype.card V - 1 : ℕ)) :
    G = ⊤ := by
  classical
  by_contra hne
  obtain ⟨u, v, huv_ne, hnadj⟩ := ne_top_iff_exists_not_adj.mp hne
  let S : Set V := ({u, v} : Set V)ᶜ
  have hScard : S.encard = (Fintype.card V - 2 : ℕ) := by
    have hfin : ({u, v} : Finset V).card = 2 := Finset.card_pair huv_ne
    have hSfin : (Finset.univ \ ({u, v} : Finset V)).card = Fintype.card V - 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hfin]
    have hSeq : S = ↑(Finset.univ \ ({u, v} : Finset V)) := by
      ext x; simp [S, not_or]
    rw [hSeq, Set.encard_coe_eq_coe_finsetCard, hSfin]
  have hcut : G.IsVertexCut S := by
    rw [isVertexCut_iff_not_preconnected_or_subsingleton]
    refine Or.inl fun hpre ↦ ?_
    obtain ⟨p⟩ := hpre ⟨u, by simp [S]⟩ ⟨v, by simp [S]⟩
    rcases p with _ | @⟨_, w, _, hadj, _⟩
    · exact huv_ne rfl
    · have hwS : w.1 ∈ ({u, v} : Set V) := by
        have hw := w.2
        simpa [S] using hw
      have hadj' : G.Adj u w.1 := hadj
      rcases hwS with hw_eq | hw_eq
      · rw [hw_eq] at hadj'; exact G.loopless.irrefl u hadj'
      · rw [hw_eq] at hadj'; exact hnadj hadj'
  have hle := hcut.vertexConnectivity_le
  rw [hconn, hScard] at hle
  have hle' : Fintype.card V - 1 ≤ Fintype.card V - 2 := by exact_mod_cast hle
  omega

private def joinSplitCliqueGraphCongr {a₁ a₂ b₁ b₂ k : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    joinSplitCliqueGraph a₁ b₁ k ≃g joinSplitCliqueGraph a₂ b₂ k := by
  subst ha; subst hb; exact RelIso.refl _

private lemma somborIndex_le_of_inConnectivityClass_lt_sub_one {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {n k : ℕ} (hH : InConnectivityClass H n k)
    (hlt_sub : k < n - 1) :
    H.somborIndex ≤ extremalConnectivityBound n k ∧
    (H.somborIndex = extremalConnectivityBound n k →
      Nonempty (H ≃g extremalConnectivityGraph n k)) := by
  classical
  have hk := hH.one_le_k
  have hkn := hH.k_lt_n
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    have hvc := hH.vertexConnectivity_eq
    rw [htop, vertexConnectivity_top, ENat.card_eq_coe_fintype_card, hH.card_eq] at hvc
    have : (n - 1 : ℕ) = k := by
      have hcast : ((n : ℕ∞) - 1) = ((n - 1 : ℕ) : ℕ∞) := by
        cases n with
        | zero => omega
        | succ m => simp
      rw [hcast] at hvc
      exact Nat.cast_inj.mp hvc
    omega
  obtain ⟨S, hScard, hSnp⟩ := exists_isVertexCut_encard_eq_vertexConnectivity hH_ne_top
  rw [hH.vertexConnectivity_eq] at hScard
  have hSfin : S.ncard = k := by
    rw [Set.ncard_def, hScard]; simp
  have hSc_ne : Nonempty ↑Sᶜ := by
    rw [nonempty_subtype]
    by_contra hall
    push Not at hall
    have hSu : S = Set.univ := Set.eq_univ_of_forall fun a ↦ by simpa using hall a
    rw [hSu, Set.ncard_univ, Nat.card_eq_fintype_card, hH.card_eq] at hSfin
    omega
  obtain ⟨u₀⟩ := hSc_ne
  let C₁_sub : Set ↑Sᶜ := {x | (H.induce Sᶜ).Reachable u₀ x}
  have hC₁_ne : C₁_sub.Nonempty := ⟨u₀, Reachable.rfl⟩
  have hR_ne : (C₁_subᶜ : Set ↑Sᶜ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    refine hSnp fun a b ↦ ?_
    have ha : a ∈ C₁_sub := hemp ▸ Set.mem_univ a
    have hb : b ∈ C₁_sub := hemp ▸ Set.mem_univ b
    exact ha.symm.trans hb
  let Aset : Finset W := Finset.univ.filter fun w ↦ ∃ hw : w ∉ S, (⟨w, hw⟩ : ↑Sᶜ) ∈ C₁_sub
  let Bset : Finset W := Finset.univ.filter fun w ↦ ∃ hw : w ∉ S, (⟨w, hw⟩ : ↑Sᶜ) ∉ C₁_sub
  let Sset : Finset W := Finset.univ.filter fun w ↦ w ∈ S
  have hSset_card : Sset.card = k := by
    have hSeq : (Sset : Set W) = S := by ext w; simp [Sset]
    rw [← Set.ncard_coe_finset, hSeq, hSfin]
  have hA_pos : 1 ≤ Aset.card := by
    refine Finset.one_le_card.mpr ⟨u₀.1, ?_⟩
    simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨u₀.2, Reachable.rfl⟩
  obtain ⟨v₀, hv₀⟩ := hR_ne
  have hB_pos : 1 ≤ Bset.card := by
    refine Finset.one_le_card.mpr ⟨v₀.1, ?_⟩
    simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨v₀.2, hv₀⟩
  have hdisj_AB : Disjoint Aset Bset := by
    rw [Finset.disjoint_left]; intro w hwA hwB
    simp only [Aset, Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hwA hwB
    obtain ⟨hw1, h1⟩ := hwA; obtain ⟨_, h2⟩ := hwB
    exact h2 h1
  have hdisj_AS : Disjoint Aset Sset := by
    rw [Finset.disjoint_left]; intro w hwA hwS
    simp only [Aset, Sset, Finset.mem_filter, Finset.mem_univ, true_and] at hwA hwS
    exact hwA.1 hwS
  have hdisj_BS : Disjoint Bset Sset := by
    rw [Finset.disjoint_left]; intro w hwB hwS
    simp only [Bset, Sset, Finset.mem_filter, Finset.mem_univ, true_and] at hwB hwS
    exact hwB.1 hwS
  have hunion_univ : Aset ∪ Bset ∪ Sset = Finset.univ := by
    ext w
    simp only [Aset, Bset, Sset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hwS : w ∈ S
    · exact iff_true_intro (Or.inr hwS)
    · by_cases hwC : (⟨w, hwS⟩ : ↑Sᶜ) ∈ C₁_sub
      · exact iff_true_intro (Or.inl (Or.inl ⟨hwS, hwC⟩))
      · exact iff_true_intro (Or.inl (Or.inr ⟨hwS, hwC⟩))
  have hsum_cards : Aset.card + Bset.card + k = n := by
    have htot : (Aset ∪ Bset ∪ Sset).card = n := by
      rw [hunion_univ, Finset.card_univ, hH.card_eq]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_AS, hdisj_BS⟩),
      Finset.card_union_of_disjoint hdisj_AB, hSset_card] at htot
    exact htot
  -- Construct a graph isomorphism `e : W ≃ ((Fin Aset.card ⊕ Fin Bset.card) ⊕ Fin k)`
  let eA : Aset ≃ Fin Aset.card := Aset.equivFin
  let eB : Bset ≃ Fin Bset.card := Bset.equivFin
  let eS : Sset ≃ Fin k := Sset.equivFin.trans (finCongr hSset_card)
  let eSum : (Aset ⊕ Bset) ⊕ Sset ≃ (Fin Aset.card ⊕ Fin Bset.card) ⊕ Fin k :=
    (eA.sumCongr eB).sumCongr eS
  let ePart : (Aset ⊕ Bset) ⊕ Sset ≃ W :=
    { toFun := Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val
      invFun := fun w ↦
        if hwA : w ∈ Aset then .inl (.inl ⟨w, hwA⟩)
        else if hwB : w ∈ Bset then .inl (.inr ⟨w, hwB⟩)
        else .inr ⟨w, by
          have hw := hunion_univ ▸ Finset.mem_univ w
          simp only [Finset.mem_union, hwA, hwB, false_or] at hw
          exact hw⟩
      left_inv := by
        rintro ((a | b) | s)
        · simp [a.2]
        · have hbA : b.1 ∉ Aset := Finset.disjoint_right.mp hdisj_AB b.2
          simp [hbA, b.2]
        · have hsA : s.1 ∉ Aset := Finset.disjoint_right.mp hdisj_AS s.2
          have hsB : s.1 ∉ Bset := Finset.disjoint_right.mp hdisj_BS s.2
          simp [hsA, hsB]
      right_inv := by
        intro w
        dsimp only
        split_ifs <;> rfl }
  let eW : W ≃ (Fin Aset.card ⊕ Fin Bset.card) ⊕ Fin k := ePart.symm.trans eSum
  let J := joinSplitCliqueGraph Aset.card Bset.card k
  have hH_le : H ≤ J.comap eW := by
    intro x y hxy
    have hne_xy : x ≠ y := H.ne_of_adj hxy
    have h_not_AB : ∀ u v, H.Adj u v → ¬ (u ∈ Aset ∧ v ∈ Bset) := by
      intro u v huv ⟨huA, hvB⟩
      simp only [Aset, Bset, Finset.mem_filter, Finset.mem_univ, true_and] at huA hvB
      obtain ⟨huS, huC⟩ := huA; obtain ⟨hvS, hvC⟩ := hvB
      have hadj_ind : (H.induce Sᶜ).Adj ⟨u, huS⟩ ⟨v, hvS⟩ := huv
      exact hvC (huC.trans (Adj.reachable hadj_ind))
    simp only [comap_adj, J, joinSplitCliqueGraph, join_adj, eW,
      Equiv.trans_apply, eSum, Equiv.sumCongr_apply]
    have hpart_cases : ∀ z : W,
        (∃ a : Aset, ePart.symm z = .inl (.inl a) ∧ a.1 = z) ∨
        (∃ b : Bset, ePart.symm z = .inl (.inr b) ∧ b.1 = z) ∨
        (∃ s : Sset, ePart.symm z = .inr s ∧ s.1 = z) := by
      intro z
      change (∃ a : Aset, ePart.invFun z = .inl (.inl a) ∧ a.1 = z) ∨
        (∃ b : Bset, ePart.invFun z = .inl (.inr b) ∧ b.1 = z) ∨
        (∃ s : Sset, ePart.invFun z = .inr s ∧ s.1 = z)
      dsimp only [ePart]
      split_ifs with hzA hzB
      · exact Or.inl ⟨⟨z, hzA⟩, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨⟨z, hzB⟩, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨⟨z, _⟩, rfl, rfl⟩)
    rcases hpart_cases x with ⟨ax, hax, rfl⟩ | ⟨bx, hbx, rfl⟩ | ⟨sx, hsx, rfl⟩ <;>
      rcases hpart_cases y with ⟨ay, hay, rfl⟩ | ⟨by_, hby, rfl⟩ | ⟨sy, hsy, rfl⟩
    · rw [hax, hay]; simp [eA.injective.eq_iff, Subtype.ext_iff, hne_xy]
    · exact absurd ⟨ax.2, by_.2⟩ (h_not_AB _ _ hxy)
    · rw [hax, hsy]; simp
    · exact absurd ⟨ay.2, bx.2⟩ (h_not_AB _ _ hxy.symm)
    · rw [hbx, hby]; simp [eB.injective.eq_iff, Subtype.ext_iff, hne_xy]
    · rw [hbx, hsy]; simp
    · rw [hsx, hay]; simp
    · rw [hsx, hby]; simp
    · rw [hsx, hsy]; simp [eS.injective.eq_iff, Subtype.ext_iff, hne_xy]
  -- Order `k₁ = max Aset.card Bset.card`, `k₂ = min Aset.card Bset.card`
  let k₁ := max Aset.card Bset.card
  let k₂ := min Aset.card Bset.card
  have hk1_pos : 1 ≤ k₁ := le_trans hA_pos (le_max_left _ _)
  have hk2_pos : 1 ≤ k₂ := le_min hA_pos hB_pos
  have hk2_le_k1 : k₂ ≤ k₁ := min_le_max
  have hsum_k12 : k₁ + k + k₂ = n := by
    have : k₁ + k₂ = Aset.card + Bset.card := max_add_min _ _
    omega
  let eSwap : J ≃g joinSplitCliqueGraph k₁ k₂ k :=
    if hAB : Bset.card ≤ Aset.card then
      have hk1_eq : k₁ = Aset.card := max_eq_left hAB
      have hk2_eq : k₂ = Bset.card := min_eq_right hAB
      { toEquiv := ((finCongr hk1_eq.symm).sumCongr (finCongr hk2_eq.symm)).sumCongr (Equiv.refl _)
        map_rel_iff' := by
          intro a b
          rcases a with (i | j) | s <;> rcases b with (i' | j') | s' <;>
            simp [J, joinSplitCliqueGraph, join_adj] }
    else
      have hk1_eq : k₁ = Bset.card := max_eq_right (le_of_not_ge hAB)
      have hk2_eq : k₂ = Aset.card := min_eq_left (le_of_not_ge hAB)
      { toEquiv :=
          ((Equiv.sumComm _ _).trans
            ((finCongr hk1_eq.symm).sumCongr (finCongr hk2_eq.symm))).sumCongr (Equiv.refl _)
        map_rel_iff' := by
          intro a b
          rcases a with (i | j) | s <;> rcases b with (i' | j') | s' <;>
            simp [J, joinSplitCliqueGraph, join_adj] }
  have hJ_iso : (J.comap eW).somborIndex = somborSplitFn n k k₁ k₂ := by
    let eTot : J.comap eW ≃g joinSplitCliqueGraph k₁ k₂ k :=
      { toEquiv := eW.trans eSwap.toEquiv
        map_rel_iff' := fun {a b} ↦ by
          simp only [Equiv.trans_apply, RelIso.coe_fn_toEquiv, eSwap.map_rel_iff, comap_adj] }
    rw [eTot.somborIndex_eq, somborIndex_joinSplitCliqueGraph hk1_pos hk2_pos hk, hsum_k12]
  -- Step from `(k₁, k₂)` to `(n - k - 1, 1)` by induction on `k₂ - 1`
  have hstep_ind : ∀ (d : ℕ) {a b : ℕ}, 1 ≤ a → 1 ≤ b → b ≤ a → a + k + b = n → b - 1 = d →
      somborSplitFn n k a b ≤ somborSplitFn n k (n - k - 1) 1 ∧
      (somborSplitFn n k a b = somborSplitFn n k (n - k - 1) 1 → b = 1) := by
    intro d
    induction d with
    | zero =>
      intro a b _ hb1 _ hab hbd
      have hb_eq : b = 1 := by omega
      have ha_eq : a = n - k - 1 := by omega
      subst hb_eq ha_eq
      exact ⟨le_rfl, fun _ ↦ rfl⟩
    | succ d ih =>
      intro a b ha1 hb1 hba hab hbd
      have hb2 : 2 ≤ b := by omega
      have hlt := somborSplitFn_lt_step ha1 hk hb1 hab.symm hba
      obtain ⟨hle_next, _⟩ := ih (a := a + 1) (b := b - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨by linarith, fun heq ↦ by linarith⟩
  obtain ⟨h_fn_le, h_fn_eq⟩ := hstep_ind (k₂ - 1) hk1_pos hk2_pos hk2_le_k1 hsum_k12 rfl
  rw [somborSplitFn_eq_extremalConnectivityBound hk hkn] at h_fn_le h_fn_eq
  have hH_le_J : H.somborIndex ≤ (J.comap eW).somborIndex := somborIndex_mono hH_le
  refine ⟨by linarith, fun heq ↦ ?_⟩
  have hHJ_eq : H = J.comap eW := by
    by_contra hne_HJ
    have := somborIndex_lt_of_lt hH_le hne_HJ
    linarith
  have hk2_eq1 : k₂ = 1 := h_fn_eq (by linarith)
  have hk1_eq_n : k₁ = n - k - 1 := by omega
  let eFinal : joinSplitCliqueGraph k₁ k₂ k ≃g extremalConnectivityGraph n k :=
    joinSplitCliqueGraphCongr hk1_eq_n hk2_eq1
  let eIso : H ≃g extremalConnectivityGraph n k :=
    { toEquiv := eW.trans (eSwap.toEquiv.trans eFinal.toEquiv)
      map_rel_iff' := fun {a b} ↦ by
        rw [hHJ_eq]
        simp only [Equiv.trans_apply, RelIso.coe_fn_toEquiv, eFinal.map_rel_iff,
          eSwap.map_rel_iff, comap_adj] }
  exact ⟨eIso⟩

/-- **Theorem 6**: for every finite connected graph `G` of order `n`
and vertex connectivity `k` (`1 ≤ k ≤ n - 1`),
$$SO(G) \le \sqrt{2}\binom{n-k-1}{2}(n-2) + \sqrt{2}\binom{k}{2}(n-1) +
  k(n-k-1)\sqrt{(n-1)^2+(n-2)^2} + k\sqrt{(n-1)^2+k^2},$$
with equality if and only if $G \cong (K_{n-k-1} \cup K_1) \vee K_k$. -/
theorem somborIndex_le_of_inConnectivityClass {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n k : ℕ} (hG : InConnectivityClass G n k) :
    G.somborIndex ≤ extremalConnectivityBound n k ∧
    (G.somborIndex = extremalConnectivityBound n k ↔
      Nonempty (G ≃g extremalConnectivityGraph n k)) := by
  classical
  have hk := hG.one_le_k
  have hkn := hG.k_lt_n
  -- Case 1: `k = n - 1`, where `G ≃g ⊤ ≃g extremalConnectivityGraph n (n - 1)`
  rcases eq_or_lt_of_le (show k ≤ n - 1 by omega) with rfl | hlt_sub
  · have hGtop : G = ⊤ := eq_top_of_vertexConnectivity_eq_sub_one G (by rw [hG.card_eq]; omega)
      (by rw [hG.card_eq]; exact hG.vertexConnectivity_eq)
    have hEtop : extremalConnectivityGraph n (n - 1) = ⊤ := by
      ext x y
      rcases x with (i | j) | s <;> rcases y with (i' | j') | s'
      · exact absurd i.isLt (by omega)
      · exact absurd i.isLt (by omega)
      · exact absurd i.isLt (by omega)
      · exact absurd i'.isLt (by omega)
      · simp [extremalConnectivityGraph, joinSplitCliqueGraph,
          Fin.eq_zero j, Fin.eq_zero j']
      · simp [extremalConnectivityGraph, joinSplitCliqueGraph, join_adj]
      · exact absurd i'.isLt (by omega)
      · simp [extremalConnectivityGraph, joinSplitCliqueGraph, join_adj]
      · simp [extremalConnectivityGraph, joinSplitCliqueGraph, join_adj]
    have hiso_top : Nonempty (G ≃g extremalConnectivityGraph n (n - 1)) := by
      rw [hGtop, hEtop]
      have hcard_eq :
          Fintype.card V = Fintype.card ((Fin (n - (n - 1) - 1) ⊕ Fin 1) ⊕ Fin (n - 1)) := by
        simp [hG.card_eq]; omega
      let e := Fintype.equivOfCardEq hcard_eq
      exact ⟨{ toEquiv := e, map_rel_iff' := fun {a b} ↦ by simp [e.injective.eq_iff] }⟩
    obtain ⟨e⟩ := hiso_top
    have hval : (extremalConnectivityGraph n (n - 1)).somborIndex =
        extremalConnectivityBound n (n - 1) := by
      have h1 : n - (n - 1) - 1 + 1 + (n - 1) = n := by omega
      have h2 : n - (n - 1) - 1 = 0 := by omega
      have hc02 : (0 : ℕ).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have htop_val :
          (⊤ : SimpleGraph ((Fin (n - (n - 1) - 1) ⊕ Fin 1) ⊕ Fin (n - 1))).somborIndex =
            extremalConnectivityBound n (n - 1) := by
        rw [somborIndex_top, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
          Fintype.card_fin, Fintype.card_fin, h1]
        simp only [extremalConnectivityBound, h2, hc02, Nat.cast_zero, mul_zero,
          zero_mul]
        have h3 : (n - 1).choose 2 + (n - 1) = n.choose 2 := by
          cases n with
          | zero => omega
          | succ m =>
            rw [Nat.succ_sub_one, Nat.choose_succ_succ m 1, Nat.choose_one_right m]
            simp only [Nat.succ_eq_add_one, Nat.reduceAdd]
            omega
        have hsqrt : Real.sqrt (((n - 1 : ℕ) : ℝ) ^ 2 + ((n - 1 : ℕ) : ℝ) ^ 2) =
            Real.sqrt 2 * ((n - 1 : ℕ) : ℝ) := by
          rw [← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg _)]
        rw [hsqrt, ← h3]
        push_cast
        ring
      calc (extremalConnectivityGraph n (n - 1)).somborIndex
          = (⊤ : SimpleGraph ((Fin (n - (n - 1) - 1) ⊕ Fin 1) ⊕ Fin (n - 1))).somborIndex := by
              congr 1
        _ = extremalConnectivityBound n (n - 1) := htop_val
    have hGval : G.somborIndex = extremalConnectivityBound n (n - 1) :=
      (e.somborIndex_eq).trans hval
    exact ⟨hGval.le, ⟨fun _ ↦ ⟨e⟩, fun _ ↦ hGval⟩⟩
  -- Case 2: `1 ≤ k ≤ n - 2`
  · obtain ⟨hub, heq_imp⟩ := somborIndex_le_of_inConnectivityClass_lt_sub_one G hG hlt_sub
    refine ⟨hub, ⟨heq_imp, fun ⟨e⟩ ↦ ?_⟩⟩
    rw [e.somborIndex_eq, extremalConnectivityGraph,
      somborIndex_joinSplitCliqueGraph (by omega) (by norm_num) hk]
    have hsum : n - k - 1 + k + 1 = n := by omega
    rw [hsum, somborSplitFn_eq_extremalConnectivityBound hk hkn]

end TheoremConnectivity

end Papers.arxiv_2208_09993
