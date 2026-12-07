/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Albright, Kimberly P. Hadaway, Ari
   Holcombe Pomerance, Joel Jeffries, Kate J. Lorenzen, Abigail K. Nix, "On the Edge Derivative
   of the Normalized Laplacian with Applications to Kemeny's Constant", arXiv:2211.01495v2,
   https://arxiv.org/abs/2211.01495. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.KemenyPerturbation
public import PaperLib.Combinatorics.SimpleGraph.Lollipop

import Papers.arxiv_2211_01495.RationalCore

/-!
# Closed-Form Lollipop Integer Core, Kemeny Constant, and Far-Edge Derivative

Constructs the unified closed-form integer pseudoinverse core `lollipopCore r s` for
`SimpleGraph.lollipopGraphFin r s` (`1 ≤ r`, `1 ≤ s`) and derives exact rational-polynomial
closed forms for Kemeny's constant and the far-edge Kemeny derivative across all parameters:

1. `lollipopCore r s`, `lollipopCore_isSymm`, `lollipopCore_mul_deg_eq_zero`, and
   `lollipopCore_laplacian_eq`.
2. `kemenyConstant_lollipopGraphFin` and `kemenyConstant_lollipopGraph` for all `1 ≤ r, 1 ≤ s`.
3. `kemenyEdgeDeriv_lollipopGraph_farEdge_of_two_le` (`1 ≤ r, 2 ≤ s`) and
   `kemenyEdgeDeriv_lollipopGraph_farEdge_one` (`1 ≤ r, s = 1`).

## Main declarations

- `Papers.arxiv_2211_01495.lollipopCore`,
  `Papers.arxiv_2211_01495.lollipopCore_def`,
  `Papers.arxiv_2211_01495.lollipopCore_apply`
- `Papers.arxiv_2211_01495.lollipopCore_isSymm`,
  `Papers.arxiv_2211_01495.lollipopCore_mul_deg_eq_zero`,
  `Papers.arxiv_2211_01495.lollipopCore_laplacian_eq`
- `Papers.arxiv_2211_01495.kemenyConstant_lollipopGraphFin`,
  `Papers.arxiv_2211_01495.kemenyConstant_lollipopGraph`
- `Papers.arxiv_2211_01495.kemenyEdgeDeriv_lollipopGraph_farEdge_of_two_le`,
  `Papers.arxiv_2211_01495.kemenyEdgeDeriv_lollipopGraph_farEdge_one`
-/

public section

noncomputable section

open Finset Matrix

namespace Papers.arxiv_2211_01495

/-! ### 1. Lollipop Integer Core Definition and Structural Lemmas -/

section LollipopCoreDef

private def lM₂ (r s : ℕ) : ℤ := (r : ℤ) * ((r : ℤ) - 1) + 2 * (s : ℤ)

private def lQ₃ (r s : ℕ) : ℕ := 3 * r * (r * (r - 1) + 2 * s) ^ 2

private def lMbb (r s : ℕ) : ℤ :=
  (r : ℤ) * (3 * ((r : ℤ) - 1) ^ 3 + (s : ℤ) * (4 * (s : ℤ) ^ 2 - 1))

private def lNb (r s : ℕ) (u : Fin (r + s)) : ℤ :=
  if u.1 + 1 < r then 1 else 0

private def lPNat (r s : ℕ) (u : Fin (r + s)) : ℕ :=
  if u.1 + 1 ≤ r then 0 else u.1 + 1 - r

private def lP (r s : ℕ) (u : Fin (r + s)) : ℤ :=
  if u.1 + 1 ≤ r then 0 else ((u.1 + 1 - r : ℕ) : ℤ)

private def lDNb (r s : ℕ) (u v : Fin (r + s)) : ℤ :=
  if u = v ∧ u.1 + 1 < r then 1 else 0

private def lA (r s : ℕ) (u v : Fin (r + s)) : ℤ :=
  lNb r s u * lNb r s v + lDNb r s u v + (r : ℤ) * min (lP r s u) (lP r s v)

private def lB (r s : ℕ) (u : Fin (r + s)) : ℤ :=
  lNb r s u * ((r : ℤ) - 1) + lP r s u * (2 * (s : ℤ) - lP r s u)

/-- Unified closed-form integer pseudoinverse core `lollipopCore r s` for
`SimpleGraph.lollipopGraphFin r s` with denominator `3 * r * (r * (r - 1) + 2 * s) ^ 2`. -/
def lollipopCore (r s : ℕ) : Matrix (Fin (r + s)) (Fin (r + s)) ℤ :=
  Matrix.of fun u v ↦
    lMbb r s + 3 * lA r s u v * (lM₂ r s) ^ 2 -
      3 * (r : ℤ) * (lB r s u + lB r s v) * lM₂ r s

/-- Definitional expansion of `lollipopCore`. -/
theorem lollipopCore_def (r s : ℕ) :
    lollipopCore r s =
      let m₂ : ℤ := (r : ℤ) * ((r : ℤ) - 1) + 2 * (s : ℤ)
      let mbb : ℤ := (r : ℤ) * (3 * ((r : ℤ) - 1) ^ 3 + (s : ℤ) * (4 * (s : ℤ) ^ 2 - 1))
      let nb : Fin (r + s) → ℤ := fun u ↦ if u.1 + 1 < r then 1 else 0
      let p : Fin (r + s) → ℤ := fun u ↦ if u.1 + 1 ≤ r then 0 else ((u.1 + 1 - r : ℕ) : ℤ)
      let dNb : Fin (r + s) → Fin (r + s) → ℤ := fun u v ↦ if u = v ∧ u.1 + 1 < r then 1 else 0
      Matrix.of fun u v ↦
        mbb + 3 * (nb u * nb v + dNb u v + (r : ℤ) * min (p u) (p v)) * m₂ ^ 2 -
          3 * (r : ℤ) * ((nb u + nb v) * ((r : ℤ) - 1) +
            p u * (2 * (s : ℤ) - p u) + p v * (2 * (s : ℤ) - p v)) * m₂ := by
  ext u v
  dsimp only [lollipopCore, Matrix.of_apply, lMbb, lA, lB, lM₂, lNb, lP, lDNb]
  ring

/-- Entrywise closed form for `lollipopCore r s u v`. -/
@[simp, grind =]
theorem lollipopCore_apply (r s : ℕ) (u v : Fin (r + s)) :
    lollipopCore r s u v =
      let m₂ : ℤ := (r : ℤ) * ((r : ℤ) - 1) + 2 * (s : ℤ)
      let mbb : ℤ := (r : ℤ) * (3 * ((r : ℤ) - 1) ^ 3 + (s : ℤ) * (4 * (s : ℤ) ^ 2 - 1))
      let nb : Fin (r + s) → ℤ := fun w ↦ if w.1 + 1 < r then 1 else 0
      let p : Fin (r + s) → ℤ := fun w ↦ if w.1 + 1 ≤ r then 0 else ((w.1 + 1 - r : ℕ) : ℤ)
      let dNb : Fin (r + s) → Fin (r + s) → ℤ := fun a b ↦ if a = b ∧ a.1 + 1 < r then 1 else 0
      mbb + 3 * (nb u * nb v + dNb u v + (r : ℤ) * min (p u) (p v)) * m₂ ^ 2 -
        3 * (r : ℤ) * ((nb u + nb v) * ((r : ℤ) - 1) +
          p u * (2 * (s : ℤ) - p u) + p v * (2 * (s : ℤ) - p v)) * m₂ := by
  dsimp only [lollipopCore, Matrix.of_apply, lMbb, lA, lB, lM₂, lNb, lP, lDNb]
  ring

private lemma lollipopCore_eq_decomposed (r s : ℕ) (u v : Fin (r + s)) :
    lollipopCore r s u v =
      lMbb r s + 3 * lA r s u v * (lM₂ r s) ^ 2 -
        3 * (r : ℤ) * (lB r s u + lB r s v) * lM₂ r s := by
  rfl

private lemma lQ₃_pos {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) : 0 < lQ₃ r s := by
  dsimp only [lQ₃]
  have h1 : 0 < r * (r - 1) + 2 * s := by omega
  exact Nat.mul_pos (Nat.mul_pos (by omega) hr) (pow_pos h1 2)

private lemma lQ₃_cast {r s : ℕ} (hr : 1 ≤ r) :
    (lQ₃ r s : ℤ) = 3 * (r : ℤ) * (lM₂ r s) ^ 2 := by
  dsimp only [lQ₃, lM₂]
  have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  push_cast
  rw [hr1]

private lemma lDNb_symm (r s : ℕ) (u v : Fin (r + s)) :
    lDNb r s v u = lDNb r s u v := by
  dsimp only [lDNb]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, Ne.symm huv]

private lemma lA_symm (r s : ℕ) (u v : Fin (r + s)) :
    lA r s v u = lA r s u v := by
  dsimp only [lA]
  rw [mul_comm (lNb r s v), lDNb_symm, min_comm]

/-- `lollipopCore r s` is symmetric for every `r, s : ℕ`. -/
theorem lollipopCore_isSymm (r s : ℕ) : (lollipopCore r s).IsSymm := by
  ext u v
  rw [Matrix.transpose_apply, lollipopCore_eq_decomposed, lollipopCore_eq_decomposed,
    lA_symm, add_comm (lB r s v) (lB r s u)]

private lemma lNb_of_lt {r s : ℕ} {u : Fin (r + s)} (hu : u.1 + 1 < r) :
    lNb r s u = 1 := by
  dsimp only [lNb]; simp only [hu, ↓reduceIte]

private lemma lNb_of_not_lt {r s : ℕ} {u : Fin (r + s)} (hu : ¬ u.1 + 1 < r) :
    lNb r s u = 0 := by
  dsimp only [lNb]; simp only [hu, ↓reduceIte]

private lemma lP_eq_cast_lPNat {r s : ℕ} (u : Fin (r + s)) :
    lP r s u = (lPNat r s u : ℤ) := by
  dsimp only [lP, lPNat]
  split_ifs <;> simp

private lemma lPNat_le {r s : ℕ} (u : Fin (r + s)) : lPNat r s u ≤ s := by
  dsimp only [lPNat]
  split_ifs
  · exact Nat.zero_le _
  · have := u.2; omega

private lemma lP_nonneg {r s : ℕ} (u : Fin (r + s)) : 0 ≤ lP r s u := by
  rw [lP_eq_cast_lPNat]
  exact Nat.cast_nonneg _

private lemma lP_le {r s : ℕ} (u : Fin (r + s)) : lP r s u ≤ (s : ℤ) := by
  rw [lP_eq_cast_lPNat]
  exact Int.ofNat_le.mpr (lPNat_le u)

private lemma lP_of_le {r s : ℕ} {u : Fin (r + s)} (hu : u.1 + 1 ≤ r) :
    lP r s u = 0 := by
  dsimp only [lP]; simp only [hu, ↓reduceIte]

private lemma lP_of_ge {r s : ℕ} {u : Fin (r + s)} (hu : r ≤ u.1) :
    lP r s u = (u.1 : ℤ) + 1 - (r : ℤ) := by
  dsimp only [lP]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  omega

private lemma lP_castAdd {r s : ℕ} (a : Fin r) : lP r s (Fin.castAdd s a) = 0 :=
  lP_of_le (by simp only [Fin.val_castAdd]; exact a.2)

private lemma lP_natAdd {r s : ℕ} (i : Fin s) :
    lP r s (Fin.natAdd r i) = (i.1 : ℤ) + 1 := by
  rw [lP_of_ge (by simp only [Fin.val_natAdd]; omega)]
  simp only [Fin.val_natAdd]; push_cast; ring

private lemma lNb_natAdd {r s : ℕ} (i : Fin s) : lNb r s (Fin.natAdd r i) = 0 :=
  lNb_of_not_lt (by simp only [Fin.val_natAdd]; omega)

private lemma lDNb_of_lt {r s : ℕ} {u : Fin (r + s)} (hu : u.1 + 1 < r) (v : Fin (r + s)) :
    lDNb r s u v = if u = v then 1 else 0 := by
  dsimp only [lDNb]
  by_cases huv : u = v
  · subst huv; simp [hu]
  · simp [huv]

private lemma lDNb_of_not_lt {r s : ℕ} {u : Fin (r + s)} (hu : ¬ u.1 + 1 < r)
    (v : Fin (r + s)) : lDNb r s u v = 0 := by
  dsimp only [lDNb]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hu]

private lemma lDNb_natAdd {r s : ℕ} (u : Fin (r + s)) (i : Fin s) :
    lDNb r s u (Fin.natAdd r i) = 0 := by
  rw [← lDNb_symm]
  exact lDNb_of_not_lt (by simp only [Fin.val_natAdd]; omega) u

private lemma lP_inj_of_pos {r s : ℕ} {u v : Fin (r + s)} (hu : 0 < lP r s u)
    (h : lP r s u = lP r s v) : u = v := by
  dsimp only [lP] at hu h
  split_ifs at hu h <;> ext <;> omega

end LollipopCoreDef

/-! ### 2. Degree, Neighbor Finset, and Finite Sum Identities -/

section LollipopSums

private lemma two_mul_sum_range_succ (n : ℕ) :
    2 * ∑ k ∈ Finset.range n, ((k : ℤ) + 1) = (n : ℤ) * ((n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma six_mul_sum_range_succ_sq (n : ℕ) :
    6 * ∑ k ∈ Finset.range n, ((k : ℤ) + 1) ^ 2 =
      (n : ℤ) * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma two_mul_sum_range_min {m s : ℕ} (hm : m ≤ s) :
    2 * ∑ k ∈ Finset.range s, min (m : ℤ) ((k : ℤ) + 1) =
      (m : ℤ) * ((m : ℤ) + 1) + 2 * (m : ℤ) * ((s : ℤ) - (m : ℤ)) := by
  have hs_eq : s = m + (s - m) := by omega
  conv_lhs => rw [hs_eq, Finset.sum_range_add]
  have h1 : ∑ k ∈ Finset.range m, min (m : ℤ) ((k : ℤ) + 1) =
      ∑ k ∈ Finset.range m, ((k : ℤ) + 1) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    exact min_eq_right (by omega)
  have h2 : ∑ k ∈ Finset.range (s - m), min (m : ℤ) (((m + k : ℕ) : ℤ) + 1) =
      ((s - m : ℕ) : ℤ) * (m : ℤ) := by
    have hconst : ∑ k ∈ Finset.range (s - m), min (m : ℤ) (((m + k : ℕ) : ℤ) + 1) =
        ∑ _k ∈ Finset.range (s - m), (m : ℤ) := by
      refine Finset.sum_congr rfl fun _ _ ↦ min_eq_left (by omega)
    rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [mul_add, h1, h2, two_mul_sum_range_succ]
  have hsm : ((s - m : ℕ) : ℤ) = (s : ℤ) - (m : ℤ) := by omega
  rw [hsm]
  ring

private lemma degree_lollipopGraphFin {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (u : Fin (r + s)) :
    (SimpleGraph.lollipopGraphFin r s).degree u =
      if u.1 + 1 < r then r - 1
      else if u.1 + 1 = r then r
      else if u.1 + 1 < r + s then 2
      else 1 := by
  have hiso := (SimpleGraph.lollipopGraphIsoFin r s).degree_eq (finSumFinEquiv.symm u)
  rw [SimpleGraph.lollipopGraphIsoFin_apply, finSumFinEquiv.apply_symm_apply] at hiso
  rw [hiso]
  rcases h : finSumFinEquiv.symm u with a | i
  · have hu : u = Fin.castAdd s a := by
      have := congrArg finSumFinEquiv h
      simpa using this
    subst hu
    have ha := a.2
    simp only [Fin.val_castAdd]
    by_cases hlt : a.1 + 1 < r
    · simp only [hlt, ↓reduceIte]
      exact SimpleGraph.degree_lollipopGraph_inl_of_lt hlt
    · have heq : a.1 + 1 = r := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
        ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
      exact SimpleGraph.degree_lollipopGraph_inl_of_eq heq hs
  · have hu : u = Fin.natAdd r i := by
      have := congrArg finSumFinEquiv h
      simpa using this
    subst hu
    have hi := i.2
    simp only [Fin.val_natAdd]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
    by_cases hlt : i.1 + 1 < s
    · rw [ite_eq_left_iff.mpr (fun h ↦ by omega)]
      exact SimpleGraph.degree_lollipopGraph_inr_of_lt hr hlt
    · rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      exact SimpleGraph.degree_lollipopGraph_inr_of_eq hr (by omega)

private lemma degree_lollipopGraphFin_of_lt {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    {u : Fin (r + s)} (hu : u.1 + 1 < r) :
    ((SimpleGraph.lollipopGraphFin r s).degree u : ℤ) = (r : ℤ) - 1 := by
  rw [degree_lollipopGraphFin hr hs u, ite_eq_left_iff.mpr (fun h ↦ absurd hu h)]
  omega

private lemma degree_lollipopGraphFin_of_eq {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    {u : Fin (r + s)} (hu : u.1 + 1 = r) :
    ((SimpleGraph.lollipopGraphFin r s).degree u : ℤ) = (r : ℤ) := by
  rw [degree_lollipopGraphFin hr hs u,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hu h)]

private lemma degree_lollipopGraphFin_of_path_internal {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    {u : Fin (r + s)} (hu1 : r ≤ u.1) (hu2 : u.1 + 1 < r + s) :
    ((SimpleGraph.lollipopGraphFin r s).degree u : ℤ) = 2 := by
  rw [degree_lollipopGraphFin hr hs u,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hu2 h)]
  norm_num

private lemma degree_lollipopGraphFin_of_path_leaf {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    {u : Fin (r + s)} (hu1 : r ≤ u.1) (hu2 : u.1 + 1 = r + s) :
    ((SimpleGraph.lollipopGraphFin r s).degree u : ℤ) = 1 := by
  rw [degree_lollipopGraphFin hr hs u,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  norm_num

private lemma degree_castAdd {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (a : Fin r) :
    ((SimpleGraph.lollipopGraphFin r s).degree (Fin.castAdd s a) : ℤ) =
      ((r : ℤ) - 1) + (if a.1 + 1 = r then 1 else 0) := by
  rw [degree_lollipopGraphFin hr hs]
  have ha := a.2
  simp only [Fin.val_castAdd]
  split_ifs <;> omega

private lemma degree_natAdd {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (i : Fin s) :
    ((SimpleGraph.lollipopGraphFin r s).degree (Fin.natAdd r i) : ℤ) =
      2 - (if i.1 + 1 = s then 1 else 0) := by
  rw [degree_lollipopGraphFin hr hs]
  have hi := i.2
  simp only [Fin.val_natAdd]
  rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
  split_ifs <;> omega

private lemma sum_fin_add_deg {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (f : Fin (r + s) → ℤ) :
    (∑ w : Fin (r + s), f w * ((SimpleGraph.lollipopGraphFin r s).degree w : ℤ)) =
      (∑ a ∈ Finset.univ.erase (⟨r - 1, by omega⟩ : Fin r),
          f (Fin.castAdd s a) * ((r : ℤ) - 1)) +
        f (Fin.castAdd s ⟨r - 1, by omega⟩) * (r : ℤ) +
        (2 * ∑ i : Fin s, f (Fin.natAdd r i) - f (Fin.natAdd r ⟨s - 1, by omega⟩)) := by
  rw [Fin.sum_univ_add]
  let aLast : Fin r := ⟨r - 1, by omega⟩
  have hL : (∑ a : Fin r,
      f (Fin.castAdd s a) * ((SimpleGraph.lollipopGraphFin r s).degree (Fin.castAdd s a) : ℤ)) =
      (∑ a ∈ Finset.univ.erase aLast, f (Fin.castAdd s a) * ((r : ℤ) - 1)) +
        f (Fin.castAdd s aLast) * (r : ℤ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ aLast), add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hne : a ≠ aLast := (Finset.mem_erase.mp ha).1
      have ha_lt : a.1 + 1 ≠ r := fun h ↦ hne (Fin.ext (by dsimp [aLast]; omega))
      rw [degree_castAdd hr hs, ite_eq_right_iff.mpr (fun h ↦ absurd h ha_lt), add_zero]
    · rw [degree_castAdd hr hs, ite_eq_left_iff.mpr (fun h ↦ absurd (by dsimp [aLast]; omega) h)]
      ring
  let iLast : Fin s := ⟨s - 1, by omega⟩
  have hR : (∑ i : Fin s,
      f (Fin.natAdd r i) * ((SimpleGraph.lollipopGraphFin r s).degree (Fin.natAdd r i) : ℤ)) =
      2 * ∑ i : Fin s, f (Fin.natAdd r i) - f (Fin.natAdd r iLast) := by
    have hcon : (∑ i : Fin s,
        f (Fin.natAdd r i) * ((SimpleGraph.lollipopGraphFin r s).degree (Fin.natAdd r i) : ℤ)) =
        ∑ i : Fin s, (2 * f (Fin.natAdd r i) - if i = iLast then f (Fin.natAdd r i) else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [degree_natAdd hr hs]
      have hieq : i.1 + 1 = s ↔ i = iLast := by
        constructor
        · intro h; exact Fin.ext (by dsimp [iLast]; omega)
        · intro h; subst h; dsimp [iLast]; omega
      simp only [hieq]
      split_ifs <;> ring
    rw [hcon, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
    simp
  rw [hL, hR, add_assoc]

private lemma sum_deg_eq_lM₂ {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∑ w : Fin (r + s), ((SimpleGraph.lollipopGraphFin r s).degree w : ℤ) = lM₂ r s := by
  have h := sum_fin_add_deg hr hs (fun _ ↦ 1)
  simp only [one_mul, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_fin, nsmul_eq_mul] at h
  have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  rw [h, hr1]
  dsimp only [lM₂]
  ring

private lemma sum_lNb_mul_deg {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∑ w : Fin (r + s), lNb r s w * ((SimpleGraph.lollipopGraphFin r s).degree w : ℤ) =
      ((r : ℤ) - 1) ^ 2 := by
  rw [sum_fin_add_deg hr hs (lNb r s)]
  have h1 : ∀ a ∈ Finset.univ.erase (⟨r - 1, by omega⟩ : Fin r),
      lNb r s (Fin.castAdd s a) * ((r : ℤ) - 1) = (r : ℤ) - 1 := fun a ha ↦ by
    have hne : a ≠ ⟨r - 1, by omega⟩ := (Finset.mem_erase.mp ha).1
    have hlt : a.1 + 1 < r := by
      have := a.2; have := Fin.ext_iff.not.mp hne; dsimp at this; omega
    rw [lNb_of_lt (by simpa using hlt), one_mul]
  have h2 : lNb r s (Fin.castAdd s ⟨r - 1, by omega⟩) = 0 :=
    lNb_of_not_lt (by simp; omega)
  have h3 : ∀ i : Fin s, lNb r s (Fin.natAdd r i) = 0 := lNb_natAdd
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_fin, nsmul_eq_mul, h2, zero_mul, add_zero]
  simp only [h3, Finset.sum_const_zero, mul_zero, sub_self, add_zero]
  have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  rw [hr1]; ring

private lemma sum_lDNb_mul_deg {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (u : Fin (r + s)) :
    ∑ w : Fin (r + s), lDNb r s u w * ((SimpleGraph.lollipopGraphFin r s).degree w : ℤ) =
      lNb r s u * ((r : ℤ) - 1) := by
  by_cases hu : u.1 + 1 < r
  · have hsum : (∑ w : Fin (r + s),
        lDNb r s u w * ((SimpleGraph.lollipopGraphFin r s).degree w : ℤ)) =
        ∑ w : Fin (r + s),
          if w = u then ((SimpleGraph.lollipopGraphFin r s).degree w : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [lDNb_of_lt hu]
      by_cases hwu : w = u
      · subst hwu; simp
      · simp [hwu, Ne.symm hwu]
    rw [hsum, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [degree_lollipopGraphFin_of_lt hr hs hu, lNb_of_lt hu, one_mul]
  · have hzero : ∀ w : Fin (r + s), lDNb r s u w = 0 := lDNb_of_not_lt hu
    simp only [hzero, zero_mul, Finset.sum_const_zero]
    rw [lNb_of_not_lt hu, zero_mul]

private lemma sum_lP_mul_deg {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∑ w : Fin (r + s), lP r s w * ((SimpleGraph.lollipopGraphFin r s).degree w : ℤ) =
      (s : ℤ) ^ 2 := by
  rw [sum_fin_add_deg hr hs (lP r s)]
  simp only [lP_castAdd, zero_mul, Finset.sum_const_zero, add_zero, lP_natAdd]
  have hsum : ∑ i : Fin s, ((i.1 : ℤ) + 1) = ∑ k ∈ Finset.range s, ((k : ℤ) + 1) :=
    Fin.sum_univ_eq_sum_range (fun k ↦ ((k : ℤ) + 1)) s
  rw [hsum, two_mul_sum_range_succ]
  have hs1 : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
  rw [hs1]
  ring

private lemma sum_min_lP_mul_deg {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (u : Fin (r + s)) :
    ∑ w : Fin (r + s),
        min (lP r s u) (lP r s w) * ((SimpleGraph.lollipopGraphFin r s).degree w : ℤ) =
      lP r s u * (2 * (s : ℤ) - lP r s u) := by
  rw [sum_fin_add_deg hr hs (fun w ↦ min (lP r s u) (lP r s w))]
  have hmin0 : min (lP r s u) 0 = 0 := min_eq_right (lP_nonneg u)
  simp only [lP_castAdd, hmin0, zero_mul, Finset.sum_const_zero, add_zero, lP_natAdd]
  have hmins : min (lP r s u) (((s - 1 : ℕ) : ℤ) + 1) = lP r s u := by
    refine min_eq_left ?_
    have := lP_le u
    omega
  have hsum : (∑ i : Fin s, min (lP r s u) ((i.1 : ℤ) + 1)) =
      ∑ k ∈ Finset.range s, min (lPNat r s u : ℤ) ((k : ℤ) + 1) := by
    simp_rw [← lP_eq_cast_lPNat]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ min (lP r s u) ((k : ℤ) + 1)) s
  rw [hmins, hsum, two_mul_sum_range_min (lPNat_le u), ← lP_eq_cast_lPNat]
  ring

private lemma three_mul_sum_lB_mul_deg {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    3 * ∑ w : Fin (r + s), lB r s w * ((SimpleGraph.lollipopGraphFin r s).degree w : ℤ) =
      3 * ((r : ℤ) - 1) ^ 3 + (s : ℤ) * (4 * (s : ℤ) ^ 2 - 1) := by
  have hsq : ∑ w : Fin (r + s),
      lP r s w ^ 2 * ((SimpleGraph.lollipopGraphFin r s).degree w : ℤ) =
      (2 * ∑ k ∈ Finset.range s, ((k : ℤ) + 1) ^ 2) - (s : ℤ) ^ 2 := by
    rw [sum_fin_add_deg hr hs (fun w ↦ lP r s w ^ 2)]
    simp only [lP_castAdd, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, lP_natAdd]
    have hs1 : ((s - 1 : ℕ) : ℤ) + 1 = (s : ℤ) := by omega
    rw [hs1, Fin.sum_univ_eq_sum_range (fun k ↦ ((k : ℤ) + 1) ^ 2) s]
  have hB : ∀ w : Fin (r + s), lB r s w * ((SimpleGraph.lollipopGraphFin r s).degree w : ℤ) =
      ((r : ℤ) - 1) * (lNb r s w * ((SimpleGraph.lollipopGraphFin r s).degree w : ℤ)) +
      (2 * (s : ℤ)) * (lP r s w * ((SimpleGraph.lollipopGraphFin r s).degree w : ℤ)) -
      lP r s w ^ 2 * ((SimpleGraph.lollipopGraphFin r s).degree w : ℤ) := fun w ↦ by
    dsimp only [lB]; ring
  simp_rw [hB, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_lNb_mul_deg hr hs, sum_lP_mul_deg hr hs, hsq]
  have h6 := six_mul_sum_range_succ_sq s
  linarith [h6]

private lemma sum_lA_mul_deg {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (u : Fin (r + s)) :
    ∑ w : Fin (r + s), lA r s u w * ((SimpleGraph.lollipopGraphFin r s).degree w : ℤ) =
      (r : ℤ) * lB r s u := by
  have hterm : ∀ w : Fin (r + s), lA r s u w * ((SimpleGraph.lollipopGraphFin r s).degree w : ℤ) =
      lNb r s u * (lNb r s w * ((SimpleGraph.lollipopGraphFin r s).degree w : ℤ)) +
      lDNb r s u w * ((SimpleGraph.lollipopGraphFin r s).degree w : ℤ) +
      (r : ℤ) * (min (lP r s u) (lP r s w) *
        ((SimpleGraph.lollipopGraphFin r s).degree w : ℤ)) := fun w ↦ by
    dsimp only [lA]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_lNb_mul_deg hr hs,
    sum_lDNb_mul_deg hr hs u, sum_min_lP_mul_deg hr hs u]
  dsimp only [lB]
  ring

/-- `lollipopCore r s` annihilates the degree vector on the right for all `1 ≤ r, 1 ≤ s`. -/
theorem lollipopCore_mul_deg_eq_zero {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (u : Fin (r + s)) :
    ∑ w : Fin (r + s),
      lollipopCore r s u w * ((SimpleGraph.lollipopGraphFin r s).degree w : ℤ) = 0 := by
  have hterm : ∀ w : Fin (r + s),
      lollipopCore r s u w * ((SimpleGraph.lollipopGraphFin r s).degree w : ℤ) =
        (lMbb r s - 3 * (r : ℤ) * lB r s u * lM₂ r s) *
          ((SimpleGraph.lollipopGraphFin r s).degree w : ℤ) +
        3 * (lM₂ r s) ^ 2 *
          (lA r s u w * ((SimpleGraph.lollipopGraphFin r s).degree w : ℤ)) -
        (r : ℤ) * lM₂ r s *
          (3 * (lB r s w * ((SimpleGraph.lollipopGraphFin r s).degree w : ℤ))) := fun w ↦ by
    rw [lollipopCore_eq_decomposed]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_deg_eq_lM₂ hr hs, sum_lA_mul_deg hr hs u, three_mul_sum_lB_mul_deg hr hs]
  dsimp only [lMbb]
  ring

end LollipopSums

/-! ### 3. Neighbor Finset Sums and Laplacian Identity -/

section LollipopLaplacian

private lemma sum_neighborFinset_of_lt_pred {r s : ℕ} {u : Fin (r + s)} (hu : u.1 + 1 < r)
    (g : Fin (r + s) → ℤ) :
    ∑ w ∈ (SimpleGraph.lollipopGraphFin r s).neighborFinset u, g w =
      (∑ a : Fin r, g (Fin.castAdd s a)) - g u := by
  let S : Finset (Fin (r + s)) :=
    Finset.univ.map ⟨Fin.castAdd s, Fin.castAdd_injective r s⟩
  have hmem : u ∈ S := Finset.mem_map.mpr ⟨⟨u.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have hnf : (SimpleGraph.lollipopGraphFin r s).neighborFinset u = S.erase u := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.lollipopGraphFin_adj_val,
      Finset.mem_erase, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and, S]
    constructor
    · rintro (⟨h1, _, h3⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩)
      · exact ⟨h1.symm, ⟨w.1, h3⟩, Fin.ext rfl⟩
      · omega
      · omega
    · rintro ⟨h1, a, rfl⟩
      left
      exact ⟨h1.symm, by omega, a.2⟩
  rw [hnf, Finset.sum_erase_eq_sub hmem, Finset.sum_map]
  rfl

private lemma sum_neighborFinset_of_eq_pred {r s : ℕ} (hs : 1 ≤ s) {u : Fin (r + s)}
    (hu : u.1 + 1 = r) (g : Fin (r + s) → ℤ) :
    ∑ w ∈ (SimpleGraph.lollipopGraphFin r s).neighborFinset u, g w =
      ((∑ a : Fin r, g (Fin.castAdd s a)) - g u) + g ⟨r, by omega⟩ := by
  let S : Finset (Fin (r + s)) :=
    Finset.univ.map ⟨Fin.castAdd s, Fin.castAdd_injective r s⟩
  let z : Fin (r + s) := ⟨r, by omega⟩
  have hmem : u ∈ S := Finset.mem_map.mpr ⟨⟨u.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have hz_not : z ∉ S.erase u := by
    simp only [Finset.mem_erase, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and, not_and, not_exists, S, z]
    intro _ a ha
    have := congrArg Fin.val ha
    dsimp at this
    have := a.2
    omega
  have hnf : (SimpleGraph.lollipopGraphFin r s).neighborFinset u = insert z (S.erase u) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.lollipopGraphFin_adj_val,
      Finset.mem_insert, Finset.mem_erase, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and, S, z]
    constructor
    · rintro (⟨h1, _, h3⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩)
      · right; exact ⟨h1.symm, ⟨w.1, h3⟩, Fin.ext rfl⟩
      · left; exact Fin.ext (by dsimp; omega)
      · omega
    · rintro (rfl | ⟨h1, a, rfl⟩)
      · right; left; exact ⟨by omega, by dsimp; omega⟩
      · left; exact ⟨h1.symm, by omega, a.2⟩
  rw [hnf, Finset.sum_insert hz_not, add_comm, Finset.sum_erase_eq_sub hmem, Finset.sum_map]
  rfl

private lemma sum_neighborFinset_of_path_internal {r s : ℕ} (hr : 1 ≤ r) {u : Fin (r + s)}
    (hu1 : r ≤ u.1) (hu2 : u.1 + 1 < r + s) (g : Fin (r + s) → ℤ) :
    ∑ w ∈ (SimpleGraph.lollipopGraphFin r s).neighborFinset u, g w =
      g ⟨u.1 - 1, by omega⟩ + g ⟨u.1 + 1, by omega⟩ := by
  let u1 : Fin (r + s) := ⟨u.1 - 1, by omega⟩
  let u2 : Fin (r + s) := ⟨u.1 + 1, by omega⟩
  have hne : u1 ≠ u2 := by
    rw [ne_eq, Fin.ext_iff]; simp only [u1, u2]; omega
  have hnf : (SimpleGraph.lollipopGraphFin r s).neighborFinset u = {u1, u2} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.lollipopGraphFin_adj_val,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    constructor
    · rintro (⟨_, h2, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩)
      · omega
      · right; simp only [u2]; omega
      · left; simp only [u1]; omega
    · rintro (h | h)
      · right; right; simp only [u1] at h; omega
      · right; left; simp only [u2] at h; omega
  rw [hnf, Finset.sum_pair hne]

private lemma sum_neighborFinset_of_path_leaf {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    {u : Fin (r + s)} (hu1 : r ≤ u.1) (hu2 : u.1 + 1 = r + s) (g : Fin (r + s) → ℤ) :
    ∑ w ∈ (SimpleGraph.lollipopGraphFin r s).neighborFinset u, g w =
      g ⟨u.1 - 1, by omega⟩ := by
  let u1 : Fin (r + s) := ⟨u.1 - 1, by omega⟩
  have hnf : (SimpleGraph.lollipopGraphFin r s).neighborFinset u = {u1} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.lollipopGraphFin_adj_val,
      Finset.mem_singleton, Fin.ext_iff]
    constructor
    · rintro (⟨_, h2, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩)
      · omega
      · have := w.2; omega
      · simp only [u1]; omega
    · intro h
      right; right; simp only [u1] at h; omega
  rw [hnf, Finset.sum_singleton]

private lemma sum_castAdd_lA {r s : ℕ} (hr : 1 ≤ r) (v : Fin (r + s)) :
    ∑ a : Fin r, lA r s (Fin.castAdd s a) v =
      (r : ℤ) * lNb r s v := by
  let aLast : Fin r := ⟨r - 1, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ aLast)]
  have hlast : lA r s (Fin.castAdd s aLast) v = 0 := by
    have h1 : lNb r s (Fin.castAdd s aLast) = 0 := lNb_of_not_lt (by simp [aLast]; omega)
    have h2 : lDNb r s (Fin.castAdd s aLast) v = 0 :=
      lDNb_of_not_lt (by simp [aLast]; omega) v
    have h3 : min (lP r s (Fin.castAdd s aLast)) (lP r s v) = 0 := by
      rw [lP_castAdd]; exact min_eq_left (lP_nonneg v)
    dsimp only [lA]
    rw [h1, zero_mul, zero_add, h2, zero_add, h3, mul_zero]
  have hrest : ∑ a ∈ Finset.univ.erase aLast, lA r s (Fin.castAdd s a) v =
      ∑ a ∈ Finset.univ.erase aLast,
        (lNb r s v + if Fin.castAdd s a = v then 1 else 0) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hne : a ≠ aLast := (Finset.mem_erase.mp ha).1
    have hlt : (Fin.castAdd s a).1 + 1 < r := by
      have := a.2; have := Fin.ext_iff.not.mp hne
      simp only [Fin.val_castAdd, aLast] at this ⊢; omega
    have h1 : lNb r s (Fin.castAdd s a) = 1 := lNb_of_lt hlt
    have h2 : lDNb r s (Fin.castAdd s a) v = if Fin.castAdd s a = v then 1 else 0 :=
      lDNb_of_lt hlt v
    have h3 : min (lP r s (Fin.castAdd s a)) (lP r s v) = 0 := by
      rw [lP_castAdd]; exact min_eq_left (lP_nonneg v)
    dsimp only [lA]
    rw [h1, one_mul, h2, h3, mul_zero, add_zero]
  rw [hlast, zero_add, hrest, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ aLast), Finset.card_fin, nsmul_eq_mul]
  have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  rw [hr1]
  by_cases hv : v.1 + 1 < r
  · have hv_mem : (⟨v.1, by omega⟩ : Fin r) ∈ Finset.univ.erase aLast := by
      rw [Finset.mem_erase, ne_eq, Fin.ext_iff]
      simp only [aLast]
      exact ⟨by omega, Finset.mem_univ _⟩
    have hsum_ite : (∑ a ∈ Finset.univ.erase aLast,
        if Fin.castAdd s a = v then (1 : ℤ) else 0) = 1 := by
      have hcon : (∑ a ∈ Finset.univ.erase aLast,
          if Fin.castAdd s a = v then (1 : ℤ) else 0) =
          ∑ a ∈ Finset.univ.erase aLast,
            if a = (⟨v.1, by omega⟩ : Fin r) then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hiff : Fin.castAdd s a = v ↔ a = ⟨v.1, by omega⟩ := by
          simp only [Fin.ext_iff, Fin.val_castAdd]
        simp [hiff]
      rw [hcon, Finset.sum_ite_eq']
      simp [hv_mem]
    rw [hsum_ite, lNb_of_lt hv]; ring
  · have hsum_ite : (∑ a ∈ Finset.univ.erase aLast,
        if Fin.castAdd s a = v then (1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hne : a ≠ aLast := (Finset.mem_erase.mp ha).1
      have hlt : a.1 + 1 < r := by
        have := a.2; have := Fin.ext_iff.not.mp hne; dsimp [aLast] at this; omega
      have hne_v : Fin.castAdd s a ≠ v := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [hne_v]
    rw [hsum_ite, lNb_of_not_lt hv]; ring

private lemma lA_laplacian {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (u v : Fin (r + s)) :
    ((SimpleGraph.lollipopGraphFin r s).degree u : ℤ) * lA r s u v -
        ∑ w ∈ (SimpleGraph.lollipopGraphFin r s).neighborFinset u, lA r s w v =
      (if u = v then (r : ℤ) else 0) - (if u.1 + 1 = r then (r : ℤ) else 0) := by
  by_cases hu1 : u.1 + 1 < r
  · rw [degree_lollipopGraphFin_of_lt hr hs hu1,
      sum_neighborFinset_of_lt_pred hu1 (fun w ↦ lA r s w v), sum_castAdd_lA hr v]
    have h1 : lNb r s u = 1 := lNb_of_lt hu1
    have h2 : lDNb r s u v = if u = v then 1 else 0 := lDNb_of_lt hu1 v
    have h3 : min (lP r s u) (lP r s v) = 0 := by
      rw [lP_of_le (by omega)]; exact min_eq_left (lP_nonneg v)
    have hAu : lA r s u v = lNb r s v + if u = v then 1 else 0 := by
      dsimp only [lA]; rw [h1, one_mul, h2, h3, mul_zero, add_zero]
    rw [hAu]
    simp only [show u.1 + 1 ≠ r by omega, ↓reduceIte, sub_zero]
    by_cases huv : u = v <;> simp [huv] <;> ring
  · by_cases hu2 : u.1 + 1 = r
    · rw [degree_lollipopGraphFin_of_eq hr hs hu2,
        sum_neighborFinset_of_eq_pred hs hu2 (fun w ↦ lA r s w v), sum_castAdd_lA hr v]
      have hAu : lA r s u v = 0 := by
        have h1 : lNb r s u = 0 := lNb_of_not_lt hu1
        have h2 : lDNb r s u v = 0 := lDNb_of_not_lt hu1 v
        have h3 : min (lP r s u) (lP r s v) = 0 := by
          rw [lP_of_le (by omega)]; exact min_eq_left (lP_nonneg v)
        dsimp only [lA]; rw [h1, zero_mul, zero_add, h2, zero_add, h3, mul_zero]
      have hAr : lA r s ⟨r, by omega⟩ v = (r : ℤ) * min 1 (lP r s v) := by
        have h1 : lNb r s ⟨r, by omega⟩ = 0 := lNb_of_not_lt (by simp)
        have h2 : lDNb r s ⟨r, by omega⟩ v = 0 := lDNb_of_not_lt (by simp) v
        have h3 : lP r s ⟨r, by omega⟩ = 1 := by
          rw [lP_of_ge (by simp)]; dsimp only; ring
        dsimp only [lA]; rw [h1, zero_mul, zero_add, h2, zero_add, h3]
      rw [hAu, mul_zero, zero_sub, sub_zero, hAr,
        ite_eq_left_iff.mpr (fun h ↦ absurd hu2 h)]
      by_cases hv : v.1 + 1 < r
      · have huv : u ≠ v := fun h ↦ by subst h; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huv), lNb_of_lt hv, lP_of_le (by omega)]
        norm_num
      · by_cases hv2 : v.1 + 1 = r
        · have huv : u = v := Fin.ext (by omega)
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd huv h), lNb_of_not_lt hv, lP_of_le (by omega)]
          norm_num
        · have huv : u ≠ v := fun h ↦ by subst h; omega
          have hpv : 1 ≤ lP r s v := by rw [lP_of_ge (by omega)]; omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huv), lNb_of_not_lt hv,
            mul_zero, zero_add, min_eq_left hpv]
          ring
    · have hur : r ≤ u.1 := by omega
      have hAu : lA r s u v = (r : ℤ) * min (lP r s u) (lP r s v) := by
        have h1 : lNb r s u = 0 := lNb_of_not_lt hu1
        have h2 : lDNb r s u v = 0 := lDNb_of_not_lt hu1 v
        dsimp only [lA]; rw [h1, zero_mul, zero_add, h2, zero_add]
      have hpu_pos : 0 < lP r s u := by rw [lP_of_ge hur]; omega
      by_cases hu3 : u.1 + 1 < r + s
      · rw [degree_lollipopGraphFin_of_path_internal hr hs hur hu3,
          sum_neighborFinset_of_path_internal hr hur hu3 (fun w ↦ lA r s w v)]
        let u1 : Fin (r + s) := ⟨u.1 - 1, by omega⟩
        let u2 : Fin (r + s) := ⟨u.1 + 1, by omega⟩
        have hAu1 : lA r s u1 v = (r : ℤ) * min (lP r s u - 1) (lP r s v) := by
          have h1 : lNb r s u1 = 0 := lNb_of_not_lt (by simp [u1]; omega)
          have h2 : lDNb r s u1 v = 0 := lDNb_of_not_lt (by simp [u1]; omega) v
          have h3 : lP r s u1 = lP r s u - 1 := by
            rw [lP_of_ge hur]; dsimp only [lP, u1]; split_ifs <;> omega
          dsimp only [lA]; rw [h1, zero_mul, zero_add, h2, zero_add, h3]
        have hAu2 : lA r s u2 v = (r : ℤ) * min (lP r s u + 1) (lP r s v) := by
          have h1 : lNb r s u2 = 0 := lNb_of_not_lt (by simp [u2]; omega)
          have h2 : lDNb r s u2 v = 0 := lDNb_of_not_lt (by simp [u2]; omega) v
          have h3 : lP r s u2 = lP r s u + 1 := by
            rw [lP_of_ge hur, lP_of_ge (by simp [u2]; omega)]; simp [u2]; omega
          dsimp only [lA]; rw [h1, zero_mul, zero_add, h2, zero_add, h3]
        rw [hAu, hAu1, hAu2, ite_eq_right_iff.mpr (fun h ↦ absurd h hu2), sub_zero]
        rcases lt_trichotomy (lP r s v) (lP r s u) with hlt | heq | hgt
        · have huv : u ≠ v := fun h ↦ by subst h; exact lt_irrefl _ hlt
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huv), min_eq_right hlt.le,
            min_eq_right (by omega), min_eq_right (by omega)]; ring
        · have huv : u = v := lP_inj_of_pos hpu_pos heq.symm
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd huv h), heq, min_self,
            min_eq_left (by omega), min_eq_right (by omega)]; ring
        · have huv : u ≠ v := fun h ↦ by subst h; exact lt_irrefl _ hgt
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huv), min_eq_left hgt.le,
            min_eq_left (by omega), min_eq_left (by omega)]; ring
      · have hu4 : u.1 + 1 = r + s := by have := u.2; omega
        rw [degree_lollipopGraphFin_of_path_leaf hr hs hur hu4,
          sum_neighborFinset_of_path_leaf hr hs hur hu4 (fun w ↦ lA r s w v)]
        let u1 : Fin (r + s) := ⟨u.1 - 1, by omega⟩
        have hpu : lP r s u = (s : ℤ) := by rw [lP_of_ge hur]; omega
        have hAu1 : lA r s u1 v = (r : ℤ) * min ((s : ℤ) - 1) (lP r s v) := by
          have h1 : lNb r s u1 = 0 := lNb_of_not_lt (by simp [u1]; omega)
          have h2 : lDNb r s u1 v = 0 := lDNb_of_not_lt (by simp [u1]; omega) v
          have h3 : lP r s u1 = (s : ℤ) - 1 := by
            dsimp only [lP, u1]; split_ifs <;> omega
          dsimp only [lA]; rw [h1, zero_mul, zero_add, h2, zero_add, h3]
        rw [hAu, hpu, min_eq_right (lP_le v), hAu1,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hu2), sub_zero]
        by_cases heq : lP r s v = (s : ℤ)
        · have huv : u = v := lP_inj_of_pos hpu_pos (hpu.trans heq.symm)
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd huv h), heq, min_eq_left (by omega)]; ring
        · have huv : u ≠ v := fun h ↦ by subst h; exact heq hpu
          have hle : lP r s v ≤ (s : ℤ) - 1 := Int.le_sub_one_of_lt
            (lt_of_le_of_ne (lP_le v) heq)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huv), min_eq_right hle]; ring

private lemma sum_castAdd_lB {r s : ℕ} (hr : 1 ≤ r) :
    ∑ a : Fin r, lB r s (Fin.castAdd s a) = ((r : ℤ) - 1) ^ 2 := by
  let aLast : Fin r := ⟨r - 1, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ aLast)]
  have hlast : lB r s (Fin.castAdd s aLast) = 0 := by
    have h1 : lNb r s (Fin.castAdd s aLast) = 0 := lNb_of_not_lt (by simp [aLast]; omega)
    dsimp only [lB]; rw [h1, lP_castAdd]; ring
  have hrest : ∑ a ∈ Finset.univ.erase aLast, lB r s (Fin.castAdd s a) =
      ∑ _a ∈ Finset.univ.erase aLast, ((r : ℤ) - 1) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hne : a ≠ aLast := (Finset.mem_erase.mp ha).1
    have hlt : (Fin.castAdd s a).1 + 1 < r := by
      have := a.2; have := Fin.ext_iff.not.mp hne
      simp only [Fin.val_castAdd, aLast] at this ⊢; omega
    have h1 : lNb r s (Fin.castAdd s a) = 1 := lNb_of_lt hlt
    dsimp only [lB]; rw [h1, lP_castAdd]; ring
  rw [hlast, zero_add, hrest, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ aLast), Finset.card_fin, nsmul_eq_mul]
  have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  rw [hr1]; ring

private lemma lB_laplacian {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (u : Fin (r + s)) :
    ((SimpleGraph.lollipopGraphFin r s).degree u : ℤ) * lB r s u -
        ∑ w ∈ (SimpleGraph.lollipopGraphFin r s).neighborFinset u, lB r s w =
      ((SimpleGraph.lollipopGraphFin r s).degree u : ℤ) -
        if u.1 + 1 = r then lM₂ r s else 0 := by
  by_cases hu1 : u.1 + 1 < r
  · rw [degree_lollipopGraphFin_of_lt hr hs hu1,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), sub_zero,
      sum_neighborFinset_of_lt_pred hu1 (lB r s), sum_castAdd_lB hr]
    have hBu : lB r s u = (r : ℤ) - 1 := by
      dsimp only [lB]; rw [lNb_of_lt hu1, lP_of_le (by omega)]; ring
    rw [hBu]; ring
  · by_cases hu2 : u.1 + 1 = r
    · rw [degree_lollipopGraphFin_of_eq hr hs hu2,
        ite_eq_left_iff.mpr (fun h ↦ absurd hu2 h),
        sum_neighborFinset_of_eq_pred hs hu2 (lB r s), sum_castAdd_lB hr]
      have hBu : lB r s u = 0 := by
        dsimp only [lB]; rw [lNb_of_not_lt hu1, lP_of_le (by omega)]; ring
      have hBr : lB r s ⟨r, by omega⟩ = 2 * (s : ℤ) - 1 := by
        have h1 : lNb r s ⟨r, by omega⟩ = 0 := lNb_of_not_lt (by simp)
        have h2 : lP r s ⟨r, by omega⟩ = 1 := by
          rw [lP_of_ge (by simp)]; dsimp only; ring
        dsimp only [lB]; rw [h1, h2]; ring
      rw [hBu, hBr]
      dsimp only [lM₂]; ring
    · have hur : r ≤ u.1 := by omega
      have hBu : lB r s u = lP r s u * (2 * (s : ℤ) - lP r s u) := by
        dsimp only [lB]; rw [lNb_of_not_lt hu1]; ring
      by_cases hu3 : u.1 + 1 < r + s
      · rw [degree_lollipopGraphFin_of_path_internal hr hs hur hu3,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hu2), sub_zero,
          sum_neighborFinset_of_path_internal hr hur hu3 (lB r s)]
        let u1 : Fin (r + s) := ⟨u.1 - 1, by omega⟩
        let u2 : Fin (r + s) := ⟨u.1 + 1, by omega⟩
        have hBu1 : lB r s u1 = (lP r s u - 1) * (2 * (s : ℤ) - (lP r s u - 1)) := by
          have h1 : lNb r s u1 = 0 := lNb_of_not_lt (by simp [u1]; omega)
          have h2 : lP r s u1 = lP r s u - 1 := by
            rw [lP_of_ge hur]; dsimp only [lP, u1]; split_ifs <;> omega
          dsimp only [lB]; rw [h1, h2]; ring
        have hBu2 : lB r s u2 = (lP r s u + 1) * (2 * (s : ℤ) - (lP r s u + 1)) := by
          have h1 : lNb r s u2 = 0 := lNb_of_not_lt (by simp [u2]; omega)
          have h2 : lP r s u2 = lP r s u + 1 := by
            rw [lP_of_ge hur, lP_of_ge (by simp [u2]; omega)]; simp [u2]; omega
          dsimp only [lB]; rw [h1, h2]; ring
        rw [hBu, hBu1, hBu2]; ring
      · have hu4 : u.1 + 1 = r + s := by have := u.2; omega
        rw [degree_lollipopGraphFin_of_path_leaf hr hs hur hu4,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hu2), sub_zero,
          sum_neighborFinset_of_path_leaf hr hs hur hu4 (lB r s)]
        let u1 : Fin (r + s) := ⟨u.1 - 1, by omega⟩
        have hpu : lP r s u = (s : ℤ) := by rw [lP_of_ge hur]; omega
        have hBu1 : lB r s u1 = ((s : ℤ) - 1) * (2 * (s : ℤ) - ((s : ℤ) - 1)) := by
          have h1 : lNb r s u1 = 0 := lNb_of_not_lt (by simp [u1]; omega)
          have h2 : lP r s u1 = (s : ℤ) - 1 := by dsimp only [lP, u1]; split_ifs <;> omega
          dsimp only [lB]; rw [h1, h2]; ring
        rw [hBu, hpu, hBu1]; ring

/-- Integer-core Laplacian equation `hLM` for `lollipopCore r s` on
`SimpleGraph.lollipopGraphFin r s` (`1 ≤ r`, `1 ≤ s`). -/
theorem lollipopCore_laplacian_eq {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (u v : Fin (r + s)) :
    (((SimpleGraph.lollipopGraphFin r s).degree u : ℤ) * lollipopCore r s u v -
        ∑ w ∈ (SimpleGraph.lollipopGraphFin r s).neighborFinset u, lollipopCore r s w v) *
      (∑ w : Fin (r + s), ((SimpleGraph.lollipopGraphFin r s).degree w : ℤ)) =
    ((3 * r * (r * (r - 1) + 2 * s) ^ 2 : ℕ) : ℤ) *
      ((if u = v then
          ∑ w : Fin (r + s), ((SimpleGraph.lollipopGraphFin r s).degree w : ℤ)
        else 0) -
        ((SimpleGraph.lollipopGraphFin r s).degree u : ℤ)) := by
  let c : ℤ := lMbb r s - 3 * (r : ℤ) * lB r s v * lM₂ r s
  have hconst : ((SimpleGraph.lollipopGraphFin r s).degree u : ℤ) * c -
      ∑ _w ∈ (SimpleGraph.lollipopGraphFin r s).neighborFinset u, c = 0 := by
    rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, sub_self]
  have hdiff : ((SimpleGraph.lollipopGraphFin r s).degree u : ℤ) * lollipopCore r s u v -
      ∑ w ∈ (SimpleGraph.lollipopGraphFin r s).neighborFinset u, lollipopCore r s w v =
      3 * lM₂ r s *
        ((((SimpleGraph.lollipopGraphFin r s).degree u : ℤ) * lA r s u v -
          ∑ w ∈ (SimpleGraph.lollipopGraphFin r s).neighborFinset u, lA r s w v) * lM₂ r s -
        (r : ℤ) *
          (((SimpleGraph.lollipopGraphFin r s).degree u : ℤ) * lB r s u -
            ∑ w ∈ (SimpleGraph.lollipopGraphFin r s).neighborFinset u, lB r s w)) := by
    have h1 : lollipopCore r s u v =
        c + 3 * lM₂ r s * (lA r s u v * lM₂ r s - (r : ℤ) * lB r s u) := by
      rw [lollipopCore_eq_decomposed]; dsimp only [c]; ring
    have h2 : ∀ w : Fin (r + s), lollipopCore r s w v =
        c + 3 * lM₂ r s * (lA r s w v * lM₂ r s - (r : ℤ) * lB r s w) := fun w ↦ by
      rw [lollipopCore_eq_decomposed]; dsimp only [c]; ring
    rw [h1]
    simp_rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum]
    calc ((SimpleGraph.lollipopGraphFin r s).degree u : ℤ) *
          (c + 3 * lM₂ r s * (lA r s u v * lM₂ r s - (r : ℤ) * lB r s u)) -
          (∑ _w ∈ (SimpleGraph.lollipopGraphFin r s).neighborFinset u, c +
            3 * lM₂ r s *
              ((∑ w ∈ (SimpleGraph.lollipopGraphFin r s).neighborFinset u, lA r s w v) *
                  lM₂ r s -
                (r : ℤ) * ∑ w ∈ (SimpleGraph.lollipopGraphFin r s).neighborFinset u, lB r s w))
        = (((SimpleGraph.lollipopGraphFin r s).degree u : ℤ) * c -
            ∑ _w ∈ (SimpleGraph.lollipopGraphFin r s).neighborFinset u, c) +
          3 * lM₂ r s *
            ((((SimpleGraph.lollipopGraphFin r s).degree u : ℤ) * lA r s u v -
              ∑ w ∈ (SimpleGraph.lollipopGraphFin r s).neighborFinset u, lA r s w v) * lM₂ r s -
            (r : ℤ) *
              (((SimpleGraph.lollipopGraphFin r s).degree u : ℤ) * lB r s u -
                ∑ w ∈ (SimpleGraph.lollipopGraphFin r s).neighborFinset u, lB r s w)) := by ring
      _ = _ := by rw [hconst, zero_add]
  rw [hdiff, lA_laplacian hr hs u v, lB_laplacian hr hs u, sum_deg_eq_lM₂ hr hs]
  change _ = (lQ₃ r s : ℤ) * _
  rw [lQ₃_cast hr]
  split_ifs <;> ring

end LollipopLaplacian

/-! ### 4. Closed-Form Kemeny Constant and Far-Edge Derivative -/

section ClosedFormTheorems

private lemma kemenyEdgeDeriv_leaf_of_intCore {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    (M : Matrix V V ℤ) (q : ℕ) (hq : 0 < q) (hMsymm : M.IsSymm)
    (hMdeg : ∀ u : V, ∑ w : V, M u w * (G.degree w : ℤ) = 0)
    (hLM : ∀ u v : V,
      ((G.degree u : ℤ) * M u v - ∑ w ∈ G.neighborFinset u, M w v) *
        (∑ w : V, (G.degree w : ℤ)) =
      (q : ℤ) * ((if u = v then ∑ w : V, (G.degree w : ℤ) else 0) - (G.degree u : ℤ)))
    {x y : V} (hxy : x ≠ y) (hdy : G.degree y = 1) (hny : G.neighborFinset y = {x})
    (c : ℚ) (hc : (M x x + M x y) * (c.den : ℤ) = c.num * (q : ℤ)) :
    G.kemenyEdgeDeriv {s(x, y)} = (c : ℝ) := by
  let m₂ : ℤ := ∑ w : V, (G.degree w : ℤ)
  have hm₂_pos : 0 < m₂ := by
    have hpos : ∀ w : V, 0 < (G.degree w : ℤ) := fun w ↦ by
      obtain ⟨z, hwz⟩ := exists_ne w
      obtain ⟨walk⟩ := hconn.preconnected w z
      cases walk with
      | nil => exact absurd rfl hwz
      | @cons _ w' _ hadj _ =>
        have hdp : 0 < G.degree w := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w', (G.mem_neighborFinset w w').mpr hadj⟩
        exact Nat.cast_pos.mpr hdp
    exact Finset.sum_pos (fun w _ ↦ hpos w) ⟨y, Finset.mem_univ y⟩
  have hm₂_ne : m₂ ≠ 0 := hm₂_pos.ne'
  let Y : V → V → ℤ := fun a b ↦ ∑ w : V, M a w * (G.degree w : ℤ) * M w b
  have hY_symm : ∀ a b : V, Y a b = Y b a := fun a b ↦ by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have h1 : M a w = M w a := (congrFun (congrFun hMsymm.eq a) w).symm
    have h2 : M w b = M b w := (congrFun (congrFun hMsymm.eq w) b).symm
    rw [h1, h2]; ring
  have hLY : ∀ u v : V,
      (G.degree u : ℤ) * Y u v - ∑ w ∈ G.neighborFinset u, Y w v =
        (q : ℤ) * (G.degree u : ℤ) * M u v := by
    intro u v
    apply mul_right_cancel₀ hm₂_ne
    have hlhs : ((G.degree u : ℤ) * Y u v - ∑ w ∈ G.neighborFinset u, Y w v) * m₂ =
        ∑ z : V, ((G.degree u : ℤ) * M u z - ∑ w ∈ G.neighborFinset u, M w z) * m₂ *
          ((G.degree z : ℤ) * M z v) := by
      have hL1 : (G.degree u : ℤ) * Y u v =
          ∑ z : V, (G.degree u : ℤ) * M u z * ((G.degree z : ℤ) * M z v) := by
        dsimp only [Y]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ ↦ by ring
      have hL2 : ∑ w ∈ G.neighborFinset u, Y w v =
          ∑ z : V, (∑ w ∈ G.neighborFinset u, M w z) * ((G.degree z : ℤ) * M z v) := by
        dsimp only [Y]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun w _ ↦ by ring
      rw [hL1, hL2, ← Finset.sum_sub_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    have hsum_eq :
        (∑ z : V, ((G.degree u : ℤ) * M u z - ∑ w ∈ G.neighborFinset u, M w z) * m₂ *
            ((G.degree z : ℤ) * M z v)) =
          ∑ z : V, (q : ℤ) * ((if u = z then m₂ else 0) - (G.degree u : ℤ)) *
            ((G.degree z : ℤ) * M z v) :=
      Finset.sum_congr rfl fun z _ ↦ by
        rw [show m₂ = ∑ w : V, (G.degree w : ℤ) from rfl, hLM u z]
    rw [hlhs, hsum_eq]
    have hrhs : ∑ z : V, (q : ℤ) * ((if u = z then m₂ else 0) - (G.degree u : ℤ)) *
          ((G.degree z : ℤ) * M z v) =
        (q : ℤ) * (G.degree u : ℤ) * M u v * m₂ -
          (q : ℤ) * (G.degree u : ℤ) * ∑ z : V, M v z * (G.degree z : ℤ) := by
      have hterm : ∀ z : V,
          (q : ℤ) * ((if u = z then m₂ else 0) - (G.degree u : ℤ)) *
              ((G.degree z : ℤ) * M z v) =
            (if u = z then (q : ℤ) * m₂ * (G.degree z : ℤ) * M z v else 0) -
              (q : ℤ) * (G.degree u : ℤ) * (M v z * (G.degree z : ℤ)) := fun z ↦ by
        have hmvz : M z v = M v z := (congrFun (congrFun hMsymm.eq z) v).symm
        rw [hmvz]
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hite : (∑ z : V, if u = z then (q : ℤ) * m₂ * (G.degree z : ℤ) * M z v else 0) =
          (q : ℤ) * m₂ * (G.degree u : ℤ) * M u v := by
        simp [Finset.sum_ite_eq]
      rw [hite]; ring
    rw [hrhs, hMdeg v, mul_zero, sub_zero]
  have hNx : ∑ u ∈ G.neighborFinset x, Y u x =
      (G.degree x : ℤ) * Y x x - (q : ℤ) * (G.degree x : ℤ) * M x x := by
    linarith [hLY x x]
  have hNy : ∑ u ∈ G.neighborFinset y, Y u y = Y x y := by
    rw [hny, Finset.sum_singleton, hY_symm x y]
  have hyx : Y x y - Y x x = (q : ℤ) * M x y := by
    have h1 := hLY y x
    have hMyx : M y x = M x y := congrFun (congrFun hMsymm.eq x) y
    rw [hdy, Nat.cast_one, one_mul, mul_one, hny, Finset.sum_singleton, hY_symm y x, hMyx] at h1
    linarith [h1]
  refine kemenyEdgeDeriv_singleton_eq_of_intCore_connected G hconn M q hq hMsymm hMdeg hLM hxy c ?_
  change (2 * (G.degree x : ℤ) * (G.degree y : ℤ) * Y x y -
      (G.degree y : ℤ) * ∑ u ∈ G.neighborFinset x, Y u x -
      (G.degree x : ℤ) * ∑ u ∈ G.neighborFinset y, Y u y) * (c.den : ℤ) =
    c.num * (q : ℤ) ^ 2 * (G.degree x : ℤ) * (G.degree y : ℤ)
  rw [hNx, hNy, hdy, Nat.cast_one]
  have hmul : (2 * (G.degree x : ℤ) * 1 * Y x y -
      1 * ((G.degree x : ℤ) * Y x x - (q : ℤ) * (G.degree x : ℤ) * M x x) -
      (G.degree x : ℤ) * Y x y) =
      (G.degree x : ℤ) * (Y x y - Y x x + (q : ℤ) * M x x) := by ring
  rw [hmul, hyx]
  calc (G.degree x : ℤ) * ((q : ℤ) * M x y + (q : ℤ) * M x x) * (c.den : ℤ)
      = (G.degree x : ℤ) * (q : ℤ) * ((M x x + M x y) * (c.den : ℤ)) := by ring
    _ = (G.degree x : ℤ) * (q : ℤ) * (c.num * (q : ℤ)) := by rw [hc]
    _ = c.num * (q : ℤ) ^ 2 * (G.degree x : ℤ) * 1 := by ring

private lemma rat_mul_den_eq_num {num : ℤ} {den : ℕ} (hden : 0 < den) :
    let q : ℚ := (num : ℚ) / (den : ℚ)
    num * (q.den : ℤ) = q.num * (den : ℤ) := by
  intro q
  have hq : (q.num : ℚ) / (q.den : ℚ) = (num : ℚ) / (den : ℚ) := Rat.num_div_den q
  have hden_ne : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
  have hqden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq' : (num : ℚ) * (q.den : ℚ) = (q.num : ℚ) * (den : ℚ) := by
    field_simp [hden_ne, hqden_ne] at hq
    linarith
  exact_mod_cast hq'

/-- Closed-form Kemeny constant of `SimpleGraph.lollipopGraphFin r s` for all `1 ≤ r`, `1 ≤ s`. -/
theorem kemenyConstant_lollipopGraphFin {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (SimpleGraph.lollipopGraphFin r s).kemenyConstant =
      (3 * (r : ℝ) * ((r : ℝ) - 1) ^ 3 +
          (s : ℝ) * (12 * (r : ℝ) ^ 2 - 23 * (r : ℝ) + 12) +
          3 * (r : ℝ) ^ 2 * ((r : ℝ) - 1) * (s : ℝ) ^ 2 +
          2 * (r : ℝ) * (s : ℝ) ^ 3) /
        (3 * (r : ℝ) * ((r : ℝ) * ((r : ℝ) - 1) + 2 * (s : ℝ))) := by
  have : Nontrivial (Fin (r + s)) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  let num : ℤ :=
    3 * (r : ℤ) * ((r : ℤ) - 1) ^ 3 +
      (s : ℤ) * (12 * (r : ℤ) ^ 2 - 23 * (r : ℤ) + 12) +
      3 * (r : ℤ) ^ 2 * ((r : ℤ) - 1) * (s : ℤ) ^ 2 +
      2 * (r : ℤ) * (s : ℤ) ^ 3
  let den : ℕ := 3 * r * (r * (r - 1) + 2 * s)
  have hden_pos : 0 < den := by
    dsimp only [den]
    exact Nat.mul_pos (Nat.mul_pos (by omega) hr) (by omega)
  have hden_cast : (den : ℤ) = 3 * (r : ℤ) * lM₂ r s := by
    dsimp only [den, lM₂]
    have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
    push_cast; rw [hr1]
  let k : ℚ := (num : ℚ) / (den : ℚ)
  have hk_eq : (k : ℝ) = (num : ℝ) / (den : ℝ) := by simp [k]
  have hdiag_lA : ∑ u : Fin (r + s), ((SimpleGraph.lollipopGraphFin r s).degree u : ℤ) *
      lA r s u u = 2 * ((r : ℤ) - 1) ^ 2 + (r : ℤ) * (s : ℤ) ^ 2 := by
    have hterm : ∀ u : Fin (r + s), ((SimpleGraph.lollipopGraphFin r s).degree u : ℤ) *
        lA r s u u =
        2 * (lNb r s u * ((SimpleGraph.lollipopGraphFin r s).degree u : ℤ)) +
        (r : ℤ) * (lP r s u * ((SimpleGraph.lollipopGraphFin r s).degree u : ℤ)) := fun u ↦ by
      have hnb_sq : lNb r s u * lNb r s u = lNb r s u := by
        dsimp only [lNb]; split_ifs <;> simp
      have hdnb_diag : lDNb r s u u = lNb r s u := by
        dsimp only [lDNb, lNb]; simp
      dsimp only [lA]
      rw [hnb_sq, hdnb_diag, min_self]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_lNb_mul_deg hr hs,
      sum_lP_mul_deg hr hs]
  have hdiag : ∑ u : Fin (r + s), ((SimpleGraph.lollipopGraphFin r s).degree u : ℤ) *
      lollipopCore r s u u =
      (3 * (2 * ((r : ℤ) - 1) ^ 2 + (r : ℤ) * (s : ℤ) ^ 2) * lM₂ r s - lMbb r s) *
        lM₂ r s := by
    have hterm : ∀ u : Fin (r + s), ((SimpleGraph.lollipopGraphFin r s).degree u : ℤ) *
        lollipopCore r s u u =
        lMbb r s * ((SimpleGraph.lollipopGraphFin r s).degree u : ℤ) +
        3 * (lM₂ r s) ^ 2 * (((SimpleGraph.lollipopGraphFin r s).degree u : ℤ) * lA r s u u) -
        2 * (r : ℤ) * lM₂ r s *
          (3 * (lB r s u * ((SimpleGraph.lollipopGraphFin r s).degree u : ℤ))) := fun u ↦ by
      rw [lollipopCore_eq_decomposed]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_deg_eq_lM₂ hr hs, hdiag_lA, three_mul_sum_lB_mul_deg hr hs]
    dsimp only [lMbb]
    ring
  have htr_den : (∑ u : Fin (r + s), ((SimpleGraph.lollipopGraphFin r s).degree u : ℤ) *
      lollipopCore r s u u) * (den : ℤ) = num * (lQ₃ r s : ℤ) := by
    rw [hdiag, hden_cast, lQ₃_cast hr]
    dsimp only [num, lMbb, lM₂]
    ring
  have hk_rel : (∑ u : Fin (r + s), ((SimpleGraph.lollipopGraphFin r s).degree u : ℤ) *
      lollipopCore r s u u) * (k.den : ℤ) = k.num * (lQ₃ r s : ℤ) := by
    apply mul_right_cancel₀ (show (den : ℤ) ≠ 0 by exact_mod_cast hden_pos.ne')
    calc (∑ u : Fin (r + s), ((SimpleGraph.lollipopGraphFin r s).degree u : ℤ) *
            lollipopCore r s u u) * (k.den : ℤ) * (den : ℤ)
        = ((∑ u : Fin (r + s), ((SimpleGraph.lollipopGraphFin r s).degree u : ℤ) *
            lollipopCore r s u u) * (den : ℤ)) * (k.den : ℤ) := by ring
      _ = num * (lQ₃ r s : ℤ) * (k.den : ℤ) := by rw [htr_den]
      _ = (num * (k.den : ℤ)) * (lQ₃ r s : ℤ) := by ring
      _ = (k.num * (den : ℤ)) * (lQ₃ r s : ℤ) := by rw [rat_mul_den_eq_num hden_pos]
      _ = k.num * (lQ₃ r s : ℤ) * (den : ℤ) := by ring
  have hres := kemenyConstant_eq_of_intCore (SimpleGraph.lollipopGraphFin r s)
    (SimpleGraph.connected_lollipopGraphFin hr hs) (lollipopCore r s) (lQ₃ r s)
    (lQ₃_pos hr hs) (lollipopCore_isSymm r s) (lollipopCore_mul_deg_eq_zero hr hs)
    (lollipopCore_laplacian_eq hr hs) k hk_rel
  rw [hres, hk_eq]
  have hnum_r : (num : ℝ) = 3 * (r : ℝ) * ((r : ℝ) - 1) ^ 3 +
      (s : ℝ) * (12 * (r : ℝ) ^ 2 - 23 * (r : ℝ) + 12) +
      3 * (r : ℝ) ^ 2 * ((r : ℝ) - 1) * (s : ℝ) ^ 2 + 2 * (r : ℝ) * (s : ℝ) ^ 3 := by
    dsimp only [num]; push_cast; ring
  have hden_r : (den : ℝ) = 3 * (r : ℝ) * ((r : ℝ) * ((r : ℝ) - 1) + 2 * (s : ℝ)) := by
    have : (den : ℝ) = ((den : ℤ) : ℝ) := by norm_cast
    rw [this, hden_cast]; dsimp only [lM₂]; push_cast; ring
  rw [hnum_r, hden_r]

/-- Closed-form Kemeny constant of `SimpleGraph.lollipopGraph r s` for all `1 ≤ r`, `1 ≤ s`. -/
theorem kemenyConstant_lollipopGraph {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (SimpleGraph.lollipopGraph r s).kemenyConstant =
      (3 * (r : ℝ) * ((r : ℝ) - 1) ^ 3 +
          (s : ℝ) * (12 * (r : ℝ) ^ 2 - 23 * (r : ℝ) + 12) +
          3 * (r : ℝ) ^ 2 * ((r : ℝ) - 1) * (s : ℝ) ^ 2 +
          2 * (r : ℝ) * (s : ℝ) ^ 3) /
        (3 * (r : ℝ) * ((r : ℝ) * ((r : ℝ) - 1) + 2 * (s : ℝ))) := by
  rw [← (SimpleGraph.lollipopGraphIsoFin r s).kemenyConstant_eq
    (SimpleGraph.connected_lollipopGraph hr hs)]
  exact kemenyConstant_lollipopGraphFin hr hs

private lemma kemenyEdgeDeriv_lollipopGraph_farEdge_of_rel {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (num : ℤ) (den : ℕ) (hden_pos : 0 < den)
    (hrel :
      (lollipopCore r s ⟨r + s - 2, by omega⟩ ⟨r + s - 2, by omega⟩ +
        lollipopCore r s ⟨r + s - 2, by omega⟩ ⟨r + s - 1, by omega⟩) * (den : ℤ) =
        num * (lQ₃ r s : ℤ)) :
    (SimpleGraph.lollipopGraph r s).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge hr hs (by omega)} = (num : ℝ) / (den : ℝ) := by
  have hn : 2 ≤ r + s := by omega
  have : Nontrivial (Fin (r + s)) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  rw [← SimpleGraph.kemenyEdgeDeriv_lollipopGraphFin_farEdge hr hs hn,
    SimpleGraph.lollipopFarEdgeFin_def]
  let x : Fin (r + s) := ⟨r + s - 2, by omega⟩
  let y : Fin (r + s) := ⟨r + s - 1, by omega⟩
  have hxy : x ≠ y := by rw [ne_eq, Fin.ext_iff]; simp only [x, y]; omega
  have hdy : (SimpleGraph.lollipopGraphFin r s).degree y = 1 := by
    have hdy_int : ((SimpleGraph.lollipopGraphFin r s).degree y : ℤ) = 1 :=
      degree_lollipopGraphFin_of_path_leaf hr hs (by simp [y]; omega) (by simp [y]; omega)
    exact_mod_cast hdy_int
  have hny : (SimpleGraph.lollipopGraphFin r s).neighborFinset y = {x} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.lollipopGraphFin_adj_val,
      Finset.mem_singleton, Fin.ext_iff]
    constructor
    · rintro (⟨_, h2, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩)
      · simp only [y] at h2; omega
      · simp only [y] at h2; have := w.2; omega
      · simp only [x, y] at h2 ⊢; omega
    · intro h
      right; right; simp only [x, y] at h ⊢; omega
  let c : ℚ := (num : ℚ) / (den : ℚ)
  have hc_eq : (c : ℝ) = (num : ℝ) / (den : ℝ) := by simp [c]
  have hc_rel : (lollipopCore r s x x + lollipopCore r s x y) * (c.den : ℤ) =
      c.num * (lQ₃ r s : ℤ) := by
    apply mul_right_cancel₀ (show (den : ℤ) ≠ 0 by exact_mod_cast hden_pos.ne')
    calc (lollipopCore r s x x + lollipopCore r s x y) * (c.den : ℤ) * (den : ℤ)
        = ((lollipopCore r s x x + lollipopCore r s x y) * (den : ℤ)) * (c.den : ℤ) := by ring
      _ = num * (lQ₃ r s : ℤ) * (c.den : ℤ) := by rw [hrel]
      _ = (num * (c.den : ℤ)) * (lQ₃ r s : ℤ) := by ring
      _ = (c.num * (den : ℤ)) * (lQ₃ r s : ℤ) := by rw [rat_mul_den_eq_num hden_pos]
      _ = c.num * (lQ₃ r s : ℤ) * (den : ℤ) := by ring
  have hres := kemenyEdgeDeriv_leaf_of_intCore (SimpleGraph.lollipopGraphFin r s)
    (SimpleGraph.connected_lollipopGraphFin hr hs) (lollipopCore r s) (lQ₃ r s)
    (lQ₃_pos hr hs) (lollipopCore_isSymm r s) (lollipopCore_mul_deg_eq_zero hr hs)
    (lollipopCore_laplacian_eq hr hs) hxy hdy hny c hc_rel
  change (SimpleGraph.lollipopGraphFin r s).kemenyEdgeDeriv {s(x, y)} = _
  rw [hres, hc_eq]

/-- Closed-form far-edge Kemeny derivative of `SimpleGraph.lollipopGraph r s` for all
`1 ≤ r` and `2 ≤ s`. -/
theorem kemenyEdgeDeriv_lollipopGraph_farEdge_of_two_le {r s : ℕ} (hr : 1 ≤ r) (hs : 2 ≤ s) :
    (SimpleGraph.lollipopGraph r s).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge hr (by omega) (by omega)} =
      (6 * (r : ℝ) ^ 4 * (s : ℝ) - 6 * (r : ℝ) ^ 4 - 12 * (r : ℝ) ^ 3 * (s : ℝ) +
          18 * (r : ℝ) ^ 3 + 12 * (r : ℝ) ^ 2 * (s : ℝ) ^ 2 -
          18 * (r : ℝ) ^ 2 * (s : ℝ) - 15 * (r : ℝ) ^ 2 -
          12 * (r : ℝ) * (s : ℝ) ^ 2 + 24 * (r : ℝ) * (s : ℝ) + 9 * (r : ℝ) +
          8 * (s : ℝ) ^ 3 - 24 * (s : ℝ) ^ 2 + 16 * (s : ℝ) - 6) /
        (3 * ((r : ℝ) * ((r : ℝ) - 1) + 2 * (s : ℝ)) ^ 2) := by
  have hs1 : 1 ≤ s := by omega
  let x : Fin (r + s) := ⟨r + s - 2, by omega⟩
  let y : Fin (r + s) := ⟨r + s - 1, by omega⟩
  let num : ℤ :=
    6 * (r : ℤ) ^ 4 * (s : ℤ) - 6 * (r : ℤ) ^ 4 - 12 * (r : ℤ) ^ 3 * (s : ℤ) +
      18 * (r : ℤ) ^ 3 + 12 * (r : ℤ) ^ 2 * (s : ℤ) ^ 2 -
      18 * (r : ℤ) ^ 2 * (s : ℤ) - 15 * (r : ℤ) ^ 2 -
      12 * (r : ℤ) * (s : ℤ) ^ 2 + 24 * (r : ℤ) * (s : ℤ) + 9 * (r : ℤ) +
      8 * (s : ℤ) ^ 3 - 24 * (s : ℤ) ^ 2 + 16 * (s : ℤ) - 6
  let den : ℕ := 3 * (r * (r - 1) + 2 * s) ^ 2
  have hden_pos : 0 < den := by
    dsimp only [den]
    exact Nat.mul_pos (by omega) (pow_pos (by omega) 2)
  have hden_cast : (den : ℤ) = 3 * (lM₂ r s) ^ 2 := by
    dsimp only [den, lM₂]
    have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
    push_cast; rw [hr1]
  have hx_nb : lNb r s x = 0 := lNb_of_not_lt (by simp [x]; omega)
  have hy_nb : lNb r s y = 0 := lNb_of_not_lt (by simp [y]; omega)
  have hx_p : lP r s x = (s : ℤ) - 1 := by rw [lP_of_ge (by simp [x]; omega)]; simp [x]; omega
  have hy_p : lP r s y = (s : ℤ) := by rw [lP_of_ge (by simp [y]; omega)]; simp [y]; omega
  have hx_dnb : lDNb r s x x = 0 := lDNb_of_not_lt (by simp [x]; omega) x
  have hxy_dnb : lDNb r s x y = 0 := lDNb_of_not_lt (by simp [x]; omega) y
  have hMxx : lollipopCore r s x x =
      lMbb r s + 3 * (r : ℤ) * ((s : ℤ) - 1) * (lM₂ r s) ^ 2 -
        6 * (r : ℤ) * ((s : ℤ) ^ 2 - 1) * lM₂ r s := by
    rw [lollipopCore_eq_decomposed]
    have hAxx : lA r s x x = (r : ℤ) * ((s : ℤ) - 1) := by
      dsimp only [lA]; rw [hx_nb, hx_dnb, hx_p, min_self]; ring
    have hBx : lB r s x = (s : ℤ) ^ 2 - 1 := by
      dsimp only [lB]; rw [hx_nb, hx_p]; ring
    rw [hAxx, hBx]; ring
  have hMxy : lollipopCore r s x y =
      lMbb r s + 3 * (r : ℤ) * ((s : ℤ) - 1) * (lM₂ r s) ^ 2 -
        3 * (r : ℤ) * (2 * (s : ℤ) ^ 2 - 1) * lM₂ r s := by
    rw [lollipopCore_eq_decomposed]
    have hAxy : lA r s x y = (r : ℤ) * ((s : ℤ) - 1) := by
      dsimp only [lA]; rw [hx_nb, hy_nb, hxy_dnb, hx_p, hy_p, min_eq_left (by omega)]; ring
    have hBx : lB r s x = (s : ℤ) ^ 2 - 1 := by
      dsimp only [lB]; rw [hx_nb, hx_p]; ring
    have hBy : lB r s y = (s : ℤ) ^ 2 := by
      dsimp only [lB]; rw [hy_nb, hy_p]; ring
    rw [hAxy, hBx, hBy]; ring
  have hrel : (lollipopCore r s x x + lollipopCore r s x y) * (den : ℤ) =
      num * (lQ₃ r s : ℤ) := by
    rw [hMxx, hMxy, hden_cast, lQ₃_cast hr]
    dsimp only [num, lMbb, lM₂]
    ring
  rw [kemenyEdgeDeriv_lollipopGraph_farEdge_of_rel hr hs1 num den hden_pos hrel]
  have hnum_r : (num : ℝ) =
      6 * (r : ℝ) ^ 4 * (s : ℝ) - 6 * (r : ℝ) ^ 4 - 12 * (r : ℝ) ^ 3 * (s : ℝ) +
        18 * (r : ℝ) ^ 3 + 12 * (r : ℝ) ^ 2 * (s : ℝ) ^ 2 -
        18 * (r : ℝ) ^ 2 * (s : ℝ) - 15 * (r : ℝ) ^ 2 -
        12 * (r : ℝ) * (s : ℝ) ^ 2 + 24 * (r : ℝ) * (s : ℝ) + 9 * (r : ℝ) +
        8 * (s : ℝ) ^ 3 - 24 * (s : ℝ) ^ 2 + 16 * (s : ℝ) - 6 := by
    dsimp only [num]; push_cast; ring
  have hden_r : (den : ℝ) = 3 * ((r : ℝ) * ((r : ℝ) - 1) + 2 * (s : ℝ)) ^ 2 := by
    have : (den : ℝ) = ((den : ℤ) : ℝ) := by norm_cast
    rw [this, hden_cast]; dsimp only [lM₂]; push_cast; ring
  rw [hnum_r, hden_r]

/-- Closed-form far-edge Kemeny derivative of `SimpleGraph.lollipopGraph r 1` for all `1 ≤ r`. -/
theorem kemenyEdgeDeriv_lollipopGraph_farEdge_one {r : ℕ} (hr : 1 ≤ r) :
    (SimpleGraph.lollipopGraph r 1).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge hr le_rfl (by omega)} =
      ((r : ℝ) - 2) * ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) /
        ((r : ℝ) * ((r : ℝ) - 1) + 2) ^ 2 := by
  let x : Fin (r + 1) := ⟨r + 1 - 2, by omega⟩
  let y : Fin (r + 1) := ⟨r + 1 - 1, by omega⟩
  let num : ℤ := ((r : ℤ) - 2) * ((r : ℤ) - 1) * (2 * (r : ℤ) - 1)
  let den : ℕ := (r * (r - 1) + 2) ^ 2
  have hden_pos : 0 < den := by dsimp only [den]; exact pow_pos (by omega) 2
  have hden_cast : (den : ℤ) = (lM₂ r 1) ^ 2 := by
    dsimp only [den, lM₂]
    have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
    push_cast; rw [hr1]
  have hx_nb : lNb r 1 x = 0 := lNb_of_not_lt (by simp [x]; omega)
  have hy_nb : lNb r 1 y = 0 := lNb_of_not_lt (by simp [y])
  have hx_p : lP r 1 x = 0 := lP_of_le (by simp [x]; omega)
  have hy_p : lP r 1 y = 1 := by rw [lP_of_ge (by simp [y])]; dsimp only [y]; omega
  have hx_dnb : lDNb r 1 x x = 0 := lDNb_of_not_lt (by simp [x]; omega) x
  have hxy_dnb : lDNb r 1 x y = 0 := lDNb_of_not_lt (by simp [x]; omega) y
  have hMxx : lollipopCore r 1 x x = lMbb r 1 := by
    rw [lollipopCore_eq_decomposed]
    have hAxx : lA r 1 x x = 0 := by
      dsimp only [lA]; rw [hx_nb, hx_dnb, hx_p, min_self]; ring
    have hBx : lB r 1 x = 0 := by dsimp only [lB]; rw [hx_nb, hx_p]; ring
    rw [hAxx, hBx]; ring
  have hMxy : lollipopCore r 1 x y = lMbb r 1 - 3 * (r : ℤ) * lM₂ r 1 := by
    rw [lollipopCore_eq_decomposed]
    have hAxy : lA r 1 x y = 0 := by
      dsimp only [lA]; rw [hx_nb, hy_nb, hxy_dnb, hx_p, hy_p, min_eq_left (by norm_num)]; ring
    have hBx : lB r 1 x = 0 := by dsimp only [lB]; rw [hx_nb, hx_p]; ring
    have hBy : lB r 1 y = 1 := by dsimp only [lB]; rw [hy_nb, hy_p]; norm_num
    rw [hAxy, hBx, hBy]; ring
  have hrel : (lollipopCore r 1 x x + lollipopCore r 1 x y) * (den : ℤ) =
      num * (lQ₃ r 1 : ℤ) := by
    rw [hMxx, hMxy, hden_cast, lQ₃_cast hr]
    dsimp only [num, lMbb, lM₂]
    ring
  rw [kemenyEdgeDeriv_lollipopGraph_farEdge_of_rel hr le_rfl num den hden_pos hrel]
  have hnum_r : (num : ℝ) = ((r : ℝ) - 2) * ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) := by
    dsimp only [num]; push_cast; ring
  have hden_r : (den : ℝ) = ((r : ℝ) * ((r : ℝ) - 1) + 2) ^ 2 := by
    have : (den : ℝ) = ((den : ℤ) : ℝ) := by norm_cast
    rw [this, hden_cast]; dsimp only [lM₂]; push_cast; ring
  rw [hnum_r, hden_r]

end ClosedFormTheorems

end Papers.arxiv_2211_01495
