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
public import Papers.arxiv_2211_01495.RationalCore

import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Data.Rat.Cast.Defs
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Rank-One Edge Addition Update for Kemeny's Constant via Integer Cores

Paper-internal Sherman–Morrison rank-one edge-addition identity used to certify `K(G + {x, y})`
directly from an integer pseudoinverse core `M` of a connected graph `G`, avoiding matrix
inversion on the perturbed graph (used for Figure `fig:almost_barbell` and Table 3
`fig:eight-ninths` in `arXiv:2211.01495v2`).

## Main declarations

- `Papers.arxiv_2211_01495.kemenyConstant_addEdge_of_intCore`
-/

public section

noncomputable section

open Finset Matrix

namespace Papers.arxiv_2211_01495

section RankOneEdgeAddition

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma connected_of_adj_le {G G' : SimpleGraph V} (hconn : G.Connected)
    (hle : ∀ u v : V, G.Adj u v → G'.Adj u v) : G'.Connected := by
  have : Nonempty V := hconn.nonempty
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  obtain ⟨w⟩ := hconn.preconnected u v
  exact ⟨w.map ⟨id, fun h ↦ hle _ _ h⟩⟩

omit [DecidableEq V] in
private lemma degree_pos_of_connected_nontrivial' {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) [Nontrivial V] (u : V) : 0 < G.degree u := by
  obtain ⟨v, huv⟩ := exists_ne u
  obtain ⟨w⟩ := hconn.preconnected u v
  cases w with
  | nil => exact absurd rfl huv
  | @cons _ w' _ hadj _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w', (G.mem_neighborFinset u w').mpr hadj⟩

private lemma sqrtDeg_identities' (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ u : V, 0 < G.degree u) :
    G.sqrtDegMatrix * G.invSqrtDegMatrix = 1 ∧
    G.invSqrtDegMatrix * G.sqrtDegMatrix = 1 ∧
    G.sqrtDegMatrix * G.sqrtDegMatrix = Matrix.diagonal (fun u ↦ (G.degree u : ℝ)) := by
  have hd_ne : ∀ u : V, G.degree u ≠ 0 := fun u ↦ (hdeg u).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [G.sqrtDegMatrix_mul_invSqrtDegMatrix]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hd_ne i]
    · simp [hij]
  · rw [G.invSqrtDegMatrix_mul_sqrtDegMatrix]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hd_ne i]
    · simp [hij]
  · rw [G.sqrtDegMatrix_def, Matrix.diagonal_mul_diagonal]
    congr 1; ext u; exact Real.mul_self_sqrt (Nat.cast_nonneg _)

private lemma degree_addEdge_eq (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {x y : V} (hxy : x ≠ y) (hnadj : ¬ G.Adj x y)
    (hG' : ∀ u v : V, G'.Adj u v ↔ G.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)) (z : V) :
    (G'.degree z : ℝ) =
      (G.degree z : ℝ) + (if z = x then 1 else 0) + (if z = y then 1 else 0) := by
  have hnat : G'.degree z = G.degree z + (if z = x then 1 else 0) + (if z = y then 1 else 0) := by
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    by_cases hzx : z = x
    · subst hzx
      have hne_yx : y ∉ G.neighborFinset z := by simp [G.mem_neighborFinset, hnadj]
      have hset : G'.neighborFinset z = insert y (G.neighborFinset z) := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hG' z w]
        constructor
        · rintro (h | ⟨_, rfl⟩ | ⟨hzy, _⟩)
          · exact Or.inr h
          · exact Or.inl rfl
          · exact absurd hzy hxy
        · rintro (rfl | h)
          · simp
          · exact Or.inl h
      simp [hset, Finset.card_insert_of_notMem hne_yx, hxy]
    · by_cases hzy : z = y
      · subst hzy
        have hne_xy : x ∉ G.neighborFinset z :=
          fun h ↦ hnadj ((G.mem_neighborFinset z x).mp h).symm
        have hset : G'.neighborFinset z = insert x (G.neighborFinset z) := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hG' z w]
          constructor
          · rintro (h | ⟨hzx', _⟩ | ⟨_, rfl⟩)
            · exact Or.inr h
            · exact absurd hzx' hzx
            · exact Or.inl rfl
          · rintro (rfl | h)
            · simp
            · exact Or.inl h
        simp [hset, Finset.card_insert_of_notMem hne_xy, hzx]
      · have hset : G'.neighborFinset z = G.neighborFinset z := by
          ext w
          simp [SimpleGraph.mem_neighborFinset, hG' z w, hzx, hzy]
        simp [hset, hzx, hzy]
  have hcast := congrArg (Nat.cast (R := ℝ)) hnat
  push_cast at hcast
  by_cases hzx : z = x <;> by_cases hzy : z = y <;> simp_all

/-- Evaluates `G'.kemenyConstant = (k' : ℝ)` when `G'` is obtained by adding the non-edge `{x, y}`
to a connected nontrivial graph `G` with integer core `(M, q)`. -/
theorem kemenyConstant_addEdge_of_intCore
    (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (hconn : G.Connected) [Nontrivial V]
    (M : Matrix V V ℤ) (q : ℕ) (hq : 0 < q) (hMsymm : M.IsSymm)
    (hMdeg : ∀ u : V, ∑ w : V, M u w * (G.degree w : ℤ) = 0)
    (hLM : ∀ u v : V,
      ((G.degree u : ℤ) * M u v - ∑ w ∈ G.neighborFinset u, M w v) *
        (∑ w : V, (G.degree w : ℤ)) =
      (q : ℤ) * ((if u = v then ∑ w : V, (G.degree w : ℤ) else 0) - (G.degree u : ℤ)))
    {x y : V} (hxy : x ≠ y) (hnadj : ¬ G.Adj x y)
    (hG' : ∀ u v : V, G'.Adj u v ↔ G.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x))
    (k' : ℚ) (hR_ne : (q : ℤ) + M x x + M y y - 2 * M x y ≠ 0)
    (hk' :
      (((q : ℤ) + M x x + M y y - 2 * M x y) * ((∑ w : V, (G.degree w : ℤ)) + 2) *
          (∑ z : V, (G'.degree z : ℤ) * M z z) -
        ((∑ w : V, (G.degree w : ℤ)) + 2) *
          (∑ z : V, (G'.degree z : ℤ) * (M x z - M y z) ^ 2) -
        ((q : ℤ) + M x x + M y y - 2 * M x y) * (M x x + M y y + 2 * M x y) +
        (M x x - M y y) ^ 2) * (k'.den : ℤ) =
      k'.num * ((q : ℤ) * ((q : ℤ) + M x x + M y y - 2 * M x y) *
        ((∑ w : V, (G.degree w : ℤ)) + 2))) :
    G'.kemenyConstant = (k' : ℝ) := by
  have hconn' : G'.Connected := connected_of_adj_le hconn fun u v huv ↦ (hG' u v).mpr (Or.inl huv)
  have hdeg : ∀ z : V, 0 < G.degree z := degree_pos_of_connected_nontrivial' hconn
  have hdeg' : ∀ z : V, 0 < G'.degree z := degree_pos_of_connected_nontrivial' hconn'
  obtain ⟨hSSinv', hSinvS', hSS'⟩ := sqrtDeg_identities' G' hdeg'
  let S' := G'.sqrtDegMatrix
  let Sinv' := G'.invSqrtDegMatrix
  let L := G.lapMatrix ℝ
  let L' := G'.lapMatrix ℝ
  let X : Matrix V V ℝ := (q : ℝ)⁻¹ • M.map Int.cast
  let sumDeg : ℝ := ∑ w : V, (G.degree w : ℝ)
  let sumDeg' : ℝ := ∑ w : V, (G'.degree w : ℝ)
  have hsum_pos : 0 < sumDeg :=
    Finset.sum_pos' (fun w _ ↦ Nat.cast_nonneg _) ⟨x, Finset.mem_univ x, Nat.cast_pos.mpr (hdeg x)⟩
  have hsum_ne : sumDeg ≠ 0 := hsum_pos.ne'
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hdeg_z : ∀ z : V, (G'.degree z : ℝ) =
      (G.degree z : ℝ) + (if z = x then 1 else 0) + (if z = y then 1 else 0) :=
    degree_addEdge_eq G G' hxy hnadj hG'
  have hsumDeg' : sumDeg' = sumDeg + 2 := by
    dsimp only [sumDeg', sumDeg]
    simp only [hdeg_z, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hsum'_pos : 0 < sumDeg' := by linarith
  have hsum'_ne : sumDeg' ≠ 0 := hsum'_pos.ne'
  let P : Matrix V V ℝ := Matrix.of fun u _ ↦ (G.degree u : ℝ) / sumDeg
  let P' : Matrix V V ℝ := Matrix.of fun u _ ↦ (G'.degree u : ℝ) / sumDeg'
  let Q : Matrix V V ℝ := 1 - P'
  have hX_isSymm : X.IsSymm := by
    ext u v
    simp only [X, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    rw [show M v u = M u v from congrFun (congrFun hMsymm.eq u) v]
  have hX_symm_entry : ∀ u v : V, X u v = X v u := fun u v ↦
    (congrFun (congrFun hX_isSymm.eq u) v).symm
  have hLX : L * X = 1 - P := by
    ext u v
    have hmul : (L * X) u v =
        (q : ℝ)⁻¹ * ((G.degree u : ℝ) * (M u v : ℝ) -
          ∑ w ∈ G.neighborFinset u, (M w v : ℝ)) := by
      rw [Matrix.mul_apply]
      calc ∑ w : V, L u w * ((q : ℝ)⁻¹ * (M w v : ℝ))
          = (q : ℝ)⁻¹ * ∑ w : V, L u w * (M w v : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ by ring
        _ = (q : ℝ)⁻¹ * ((G.lapMatrix ℝ *ᵥ fun w ↦ (M w v : ℝ)) u) := rfl
        _ = (q : ℝ)⁻¹ * ((G.degree u : ℝ) * (M u v : ℝ) -
              ∑ w ∈ G.neighborFinset u, (M w v : ℝ)) := by
              rw [G.lapMatrix_mulVec_apply]
    have hLM_r : ((G.degree u : ℝ) * (M u v : ℝ) -
        ∑ w ∈ G.neighborFinset u, (M w v : ℝ)) * sumDeg =
        (q : ℝ) * ((if u = v then sumDeg else 0) - (G.degree u : ℝ)) := by
      have hc := congrArg (Int.cast (R := ℝ)) (hLM u v)
      simpa [sumDeg] using hc
    dsimp only [P]
    rw [hmul, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
    by_cases huv : u = v <;> simp only [huv, ↓reduceIte] at hLM_r ⊢ <;>
      field_simp [hq_ne, hsum_ne] <;> nlinarith [hLM_r]
  have hXd_zero : ∀ u : V, ∑ w : V, X u w * (G.degree w : ℝ) = 0 := by
    intro u
    have hc : ∑ w : V, (M u w : ℝ) * (G.degree w : ℝ) = 0 := by
      simpa using congrArg (Int.cast (R := ℝ)) (hMdeg u)
    calc ∑ w : V, X u w * (G.degree w : ℝ)
        = (q : ℝ)⁻¹ * ∑ w : V, (M u w : ℝ) * (G.degree w : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ by
              simp [X, mul_assoc]
      _ = 0 := by rw [hc, mul_zero]
  let uVec : V → ℝ := fun z ↦ (if z = x then 1 else 0) - (if z = y then 1 else 0)
  have hL'_eq : L' = L + Matrix.vecMulVec uVec uVec := by
    ext a b
    rw [Matrix.add_apply, Matrix.vecMulVec_apply]
    dsimp only [L', L, uVec]
    simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, SimpleGraph.irrefl, sub_zero, hdeg_z a]
      by_cases hax : a = x
      · subst hax; simp [hxy]
      · by_cases hay : a = y
        · subst hay; simp [hxy.symm]
        · simp [hax, hay]
    · simp only [hab, ↓reduceIte, zero_sub]
      have hadj : G'.Adj a b ↔ G.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := hG' a b
      by_cases h1 : a = x ∧ b = y
      · rcases h1 with ⟨rfl, rfl⟩
        have hnad' : ¬ G'.Adj a b → False := fun h ↦ h (hadj.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have hba : a ≠ b := hxy
        have h_xy_n : ¬ G.Adj a b := hnadj
        simp only [show G'.Adj a b from hadj.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ↓reduceIte,
          h_xy_n, hxy, hxy.symm]
        ring
      · by_cases h2 : a = y ∧ b = x
        · rcases h2 with ⟨rfl, rfl⟩
          have h_yx_n : ¬ G.Adj a b := fun h ↦ hnadj h.symm
          simp only [show G'.Adj a b from hadj.mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)), ↓reduceIte,
            h_yx_n, hxy, hxy.symm]
          ring
        · have heq : (G'.Adj a b ↔ G.Adj a b) := by
            rw [hadj]; tauto
          have hu : uVec a * uVec b = 0 := by
            dsimp only [uVec]
            by_cases hax : a = x
            · have hbx : b ≠ x := fun h ↦ hab (hax.trans h.symm)
              have hby : b ≠ y := fun h ↦ h1 ⟨hax, h⟩
              simp [hbx, hby]
            · by_cases hay : a = y
              · have hbx : b ≠ x := fun h ↦ h2 ⟨hay, h⟩
                have hby : b ≠ y := fun h ↦ hab (hay.trans h.symm)
                simp [hbx, hby]
              · simp [hax, hay]
          by_cases hg : G.Adj a b
          · have hg' : G'.Adj a b := heq.mpr hg
            simp only [hg, hg', ↓reduceIte]
            change (-1 : ℝ) = -1 + uVec a * uVec b
            rw [hu, add_zero]
          · have hng' : ¬ G'.Adj a b := fun h ↦ hg (heq.mp h)
            simp only [hg, hng', ↓reduceIte, neg_zero]
            change (0 : ℝ) = 0 + uVec a * uVec b
            rw [hu, add_zero]
  let Xu : V → ℝ := X *ᵥ uVec
  let R : ℝ := uVec ⬝ᵥ Xu
  have hXu_entry : ∀ z : V, Xu z = X z x - X z y := by
    intro z
    change (∑ w : V, X z w * ((if w = x then (1 : ℝ) else 0) - (if w = y then 1 else 0))) = _
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hR_eq : 1 + R = ((q : ℝ) + (M x x : ℝ) + (M y y : ℝ) - 2 * (M x y : ℝ)) / (q : ℝ) := by
    have hR0 : R = X x x + X y y - 2 * X x y := by
      change (∑ w : V, ((if w = x then (1 : ℝ) else 0) - (if w = y then 1 else 0)) * Xu w) = _
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hXu_entry, hX_symm_entry y x]
      ring
    rw [hR0]
    simp only [X, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    field_simp [hq_ne]
    ring
  have h1R_ne : 1 + R ≠ 0 := by
    rw [hR_eq]
    refine div_ne_zero ?_ hq_ne
    exact_mod_cast hR_ne
  let Z : Matrix V V ℝ := X - (1 + R)⁻¹ • Matrix.vecMulVec Xu Xu
  have hPu : P *ᵥ uVec = 0 := by
    ext a
    change (∑ w : V, ((G.degree a : ℝ) / sumDeg) *
      ((if w = x then (1 : ℝ) else 0) - (if w = y then 1 else 0))) = 0
    rw [← Finset.mul_sum]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self,
      mul_zero]
  have hL'u : L' *ᵥ Xu = (1 + R) • uVec := by
    rw [hL'_eq, Matrix.add_mulVec]
    have h1 : L *ᵥ Xu = uVec := by
      rw [show Xu = X *ᵥ uVec from rfl, Matrix.mulVec_mulVec, hLX, Matrix.sub_mulVec,
        Matrix.one_mulVec, hPu, sub_zero]
    have h2 : Matrix.vecMulVec uVec uVec *ᵥ Xu = R • uVec := by
      ext z
      simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, R, mul_comm, mul_assoc,
        ← Finset.mul_sum]
    rw [h1, h2]
    nth_rw 1 [← one_smul ℝ uVec]
    rw [← add_smul]
  have hL'Z : L' * Z = 1 - P := by
    have hZ_mul : L' * Z = L' * X - (1 + R)⁻¹ • (L' * Matrix.vecMulVec Xu Xu) := by
      dsimp only [Z]
      rw [Matrix.mul_sub]
      congr 1
      exact Matrix.mul_smul L' (1 + R)⁻¹ (Matrix.vecMulVec Xu Xu)
    have hL'X : L' * X = (1 - P) + Matrix.vecMulVec uVec Xu := by
      rw [hL'_eq, Matrix.add_mul, hLX]
      congr 1
      ext a b
      rw [Matrix.mul_apply, Matrix.vecMulVec_apply]
      simp_rw [Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
      congr 1
      change (∑ w : V, uVec w * X w b) = Xu b
      rw [hXu_entry b]
      have heq : (∑ w : V, ((if w = x then (1 : ℝ) else 0) - (if w = y then 1 else 0)) * X w b) =
          X x b - X y b := by
        simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [heq, hX_symm_entry b x, hX_symm_entry b y]
    have hL'Xu : L' * Matrix.vecMulVec Xu Xu = (1 + R) • Matrix.vecMulVec uVec Xu := by
      ext a b
      rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
      simp_rw [Matrix.vecMulVec_apply]
      have heq : (∑ w : V, L' a w * (Xu w * Xu b)) = (L' *ᵥ Xu) a * Xu b := by
        simp_rw [← mul_assoc, ← Finset.sum_mul]; rfl
      rw [heq, hL'u, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hZ_mul, hL'X, hL'Xu, smul_smul, inv_mul_cancel₀ h1R_ne, one_smul, add_sub_cancel_right]
  have hP'_mul_L' : P' * L' = 0 := by
    ext u v
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hcol : ∑ w : V, L' w v = 0 := by
      have hsym : ∀ w : V, L' w v = L' v w := fun w ↦ by
        dsimp only [L']
        exact (congrFun (congrFun (SimpleGraph.isSymm_lapMatrix ℝ G').eq w) v).symm
      simp_rw [hsym]
      have hone := congrFun (G'.lapMatrix_mulVec_one_eq_zero (R := ℝ)) v
      simpa [Matrix.mulVec, dotProduct] using hone
    calc ∑ w : V, ((G'.degree u : ℝ) / sumDeg') * L' w v
        = ((G'.degree u : ℝ) / sumDeg') * ∑ w : V, L' w v := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hcol, mul_zero]
  have hL'_mul_P'T : L' * P'ᵀ = 0 := by
    have htr : (P' * L')ᵀ = L' * P'ᵀ := by
      rw [Matrix.transpose_mul, (SimpleGraph.isSymm_lapMatrix ℝ G').eq]
    rw [← htr, hP'_mul_L', Matrix.transpose_zero]
  have hL'QT : L' * Qᵀ = L' := by
    dsimp only [Q]
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.mul_sub, Matrix.mul_one, hL'_mul_P'T,
      sub_zero]
  have hPP' : P * P' = P := by
    ext a b
    rw [Matrix.mul_apply]
    change (∑ w : V, ((G.degree a : ℝ) / sumDeg) * ((G'.degree w : ℝ) / sumDeg')) =
      (G.degree a : ℝ) / sumDeg
    rw [← Finset.mul_sum, ← Finset.sum_div]
    change ((G.degree a : ℝ) / sumDeg) * (sumDeg' / sumDeg') = _
    rw [div_self hsum'_ne, mul_one]
  have hPQ : P * Q = 0 := by
    dsimp only [Q]; rw [Matrix.mul_sub, Matrix.mul_one, hPP', sub_self]
  have hP'P' : P' * P' = P' := by
    ext a b
    rw [Matrix.mul_apply]
    change (∑ w : V, ((G'.degree a : ℝ) / sumDeg') * ((G'.degree w : ℝ) / sumDeg')) =
      (G'.degree a : ℝ) / sumDeg'
    rw [← Finset.mul_sum, ← Finset.sum_div]
    change ((G'.degree a : ℝ) / sumDeg') * (sumDeg' / sumDeg') = _
    rw [div_self hsum'_ne, mul_one]
  have hQP' : Q * P' = 0 := by
    dsimp only [Q]; rw [Matrix.sub_mul, Matrix.one_mul, hP'P', sub_self]
  let X' : Matrix V V ℝ := Qᵀ * Z * Q
  have hL'X' : L' * X' = 1 - P' := by
    calc L' * X' = (L' * Qᵀ) * Z * Q := by simp only [X', Matrix.mul_assoc]
      _ = (L' * Z) * Q := by rw [hL'QT]
      _ = (1 - P) * Q := by rw [hL'Z]
      _ = Q - P * Q := by rw [Matrix.sub_mul, Matrix.one_mul]
      _ = 1 - P' := by rw [hPQ, sub_zero]
  have hX'P' : X' * P' = 0 := by
    calc X' * P' = Qᵀ * Z * (Q * P') := by simp only [X', Matrix.mul_assoc]
      _ = 0 := by rw [hQP', Matrix.mul_zero]
  have hZ_isSymm : Z.IsSymm := by
    ext a b
    simp [Z, hX_symm_entry a b, Matrix.vecMulVec_apply, mul_comm]
  have hX'_isSymm : X'.IsSymm := by
    ext a b
    rw [Matrix.transpose_apply]
    have htr : X'ᵀ = X' := by
      dsimp only [X']
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hZ_isSymm.eq,
        Matrix.mul_assoc]
    exact congrFun (congrFun htr a) b
  let D' := S' * X' * S'
  have hA' : G'.normLapMatrix = Sinv' * L' * Sinv' :=
    G'.normLapMatrix_eq_invSqrtDegMatrix_mul_lapMatrix_mul
  have hL'X'L' : L' * X' * L' = L' := by
    rw [hL'X', Matrix.sub_mul, Matrix.one_mul, hP'_mul_L', sub_zero]
  have hX'L'X' : X' * L' * X' = X' := by
    rw [Matrix.mul_assoc, hL'X', Matrix.mul_sub, Matrix.mul_one, hX'P', sub_zero]
  have h1 : G'.normLapMatrix * D' * G'.normLapMatrix = G'.normLapMatrix := by
    calc G'.normLapMatrix * D' * G'.normLapMatrix
        = Sinv' * L' * (Sinv' * S') * X' * (S' * Sinv') * L' * Sinv' := by
            rw [hA']; dsimp only [D']; simp only [Matrix.mul_assoc]
      _ = Sinv' * (L' * X' * L') * Sinv' := by
            rw [hSinvS', hSSinv']; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = G'.normLapMatrix := by rw [hL'X'L', ← hA']
  have h2 : D' * G'.normLapMatrix * D' = D' := by
    calc D' * G'.normLapMatrix * D'
        = S' * X' * (S' * Sinv') * L' * (Sinv' * S') * X' * S' := by
            rw [hA']; dsimp only [D']; simp only [Matrix.mul_assoc]
      _ = S' * (X' * L' * X') * S' := by
            rw [hSSinv', hSinvS']; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = D' := by rw [hX'L'X']
  have hAD_symm_entry : ∀ u v : V,
      (G'.normLapMatrix * D') u v =
        (if u = v then 1 else 0) -
          Real.sqrt (G'.degree u) * Real.sqrt (G'.degree v) / sumDeg' := by
    intro u v
    have hmul : G'.normLapMatrix * D' = Sinv' * (1 - P') * S' := by
      calc G'.normLapMatrix * D'
          = Sinv' * L' * (Sinv' * S') * X' * S' := by
              rw [hA']; dsimp only [D']; simp only [Matrix.mul_assoc]
        _ = Sinv' * (L' * X') * S' := by rw [hSinvS']; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = Sinv' * (1 - P') * S' := by rw [hL'X']
    rw [hmul]
    dsimp only [Sinv', S', P']
    rw [G'.invSqrtDegMatrix_def, G'.sqrtDegMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
    have hdu : 0 < (G'.degree u : ℝ) := Nat.cast_pos.mpr (hdeg' u)
    have hsu_ne : Real.sqrt (G'.degree u) ≠ 0 := (Real.sqrt_pos.mpr hdu).ne'
    have hsu_sq : Real.sqrt (G'.degree u) ^ 2 = (G'.degree u : ℝ) := Real.sq_sqrt hdu.le
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      field_simp [hsu_ne, hsum'_ne]
      rw [hsu_sq]
    · simp only [huv, ↓reduceIte, zero_sub]
      field_simp [hsu_ne, hsum'_ne]
      rw [hsu_sq]
  have hAD_isSymm : (G'.normLapMatrix * D').IsSymm := by
    ext u v
    rw [Matrix.transpose_apply, hAD_symm_entry v u, hAD_symm_entry u v]
    simp only [eq_comm, mul_comm (Real.sqrt (G'.degree v))]
  have hD'_isSymm : D'.IsSymm := by
    ext u v
    rw [Matrix.transpose_apply]
    have htr : D'ᵀ = D' := by
      dsimp only [D', S']
      rw [Matrix.transpose_mul, Matrix.transpose_mul, G'.isSymm_sqrtDegMatrix.eq,
        hX'_isSymm.eq, ← Matrix.mul_assoc]
    exact congrFun (congrFun htr u) v
  have hDA_eq_AD : D' * G'.normLapMatrix = G'.normLapMatrix * D' := by
    have h1' : (G'.normLapMatrix * D')ᵀ = D' * G'.normLapMatrix := by
      rw [Matrix.transpose_mul, hD'_isSymm.eq, G'.isSymm_normLapMatrix.eq]
    rw [← h1', hAD_isSymm.eq]
  have hAD_herm : (G'.normLapMatrix * D').IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hAD_isSymm.eq]
  have hDA_herm : (D' * G'.normLapMatrix).IsHermitian := by rwa [hDA_eq_AD]
  have hpinv := (Matrix.eq_hermitianPseudoInverse_of_penrose G'.isHermitian_normLapMatrix
    h1 h2 hAD_herm hDA_herm).symm
  let Dg' : Matrix V V ℝ := Matrix.diagonal fun z ↦ (G'.degree z : ℝ)
  have hQDQ : Q * Dg' * Qᵀ =
      Dg' - sumDeg'⁻¹ • Matrix.vecMulVec (fun z ↦ (G'.degree z : ℝ))
        (fun z ↦ (G'.degree z : ℝ)) := by
    ext a b
    have hPD : ∀ u v : V, (P' * Dg') u v = (G'.degree u : ℝ) * (G'.degree v : ℝ) / sumDeg' :=
      fun u v ↦ by rw [Matrix.mul_diagonal]; dsimp [P']; ring
    have hDPT : (Dg' * P'ᵀ) a b = (G'.degree a : ℝ) * (G'.degree b : ℝ) / sumDeg' := by
      rw [Matrix.diagonal_mul]; simp [P']; ring
    have hPDPT : (P' * Dg' * P'ᵀ) a b = (G'.degree a : ℝ) * (G'.degree b : ℝ) / sumDeg' := by
      rw [Matrix.mul_apply]
      calc ∑ w : V, (P' * Dg') a w * P' b w
          = ∑ w : V, ((G'.degree a : ℝ) * (G'.degree w : ℝ) / sumDeg') *
              ((G'.degree b : ℝ) / sumDeg') := by
              refine Finset.sum_congr rfl fun w _ ↦ by rw [hPD a w]; rfl
        _ = ((G'.degree a : ℝ) * (G'.degree b : ℝ) / sumDeg') *
              ((∑ w : V, (G'.degree w : ℝ)) / sumDeg') := by
              rw [Finset.sum_div, Finset.mul_sum]
              refine Finset.sum_congr rfl fun w _ ↦ by ring
        _ = (G'.degree a : ℝ) * (G'.degree b : ℝ) / sumDeg' := by
              change ((G'.degree a : ℝ) * (G'.degree b : ℝ) / sumDeg') * (sumDeg' / sumDeg') = _
              rw [div_self hsum'_ne, mul_one]
    dsimp only [Q]
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_apply, Matrix.sub_apply,
      Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      hPD a b, hDPT, hPDPT]
    ring
  have htr_k : G'.kemenyConstant = (Dg' * Z).trace -
      sumDeg'⁻¹ * (Matrix.vecMulVec (fun z ↦ (G'.degree z : ℝ))
        (fun z ↦ (G'.degree z : ℝ)) * Z).trace := by
    rw [G'.kemenyConstant_eq_trace_hermitianPseudoInverse_normLapMatrix hconn', hpinv]
    dsimp only [D']
    rw [Matrix.trace_mul_comm _ S', ← Matrix.mul_assoc, hSS']
    change (Dg' * (Qᵀ * Z * Q)).trace = _
    have hcyc : (Dg' * (Qᵀ * Z * Q)).trace = ((Q * Dg' * Qᵀ) * Z).trace := by
      calc (Dg' * (Qᵀ * Z * Q)).trace
          = ((Dg' * Qᵀ) * (Z * Q)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Z * Q) * (Dg' * Qᵀ)).trace := Matrix.trace_mul_comm _ _
        _ = (Z * (Q * Dg' * Qᵀ)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Q * Dg' * Qᵀ) * Z).trace := Matrix.trace_mul_comm _ _
    rw [hcyc, hQDQ, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul]
  have htr1 : (Dg' * Z).trace =
      (∑ z : V, (G'.degree z : ℝ) * X z z) -
        (1 + R)⁻¹ * ∑ z : V, (G'.degree z : ℝ) * Xu z ^ 2 := by
    rw [Matrix.trace]
    have hdiag : ∀ z : V, (Dg' * Z).diag z =
        (G'.degree z : ℝ) * X z z - (1 + R)⁻¹ * ((G'.degree z : ℝ) * Xu z ^ 2) := fun z ↦ by
      rw [Matrix.diag_apply, Matrix.diagonal_mul]
      dsimp only [Z]
      rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, sq]
      ring
    simp_rw [hdiag, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hdX_sum : ∑ z : V, (G'.degree z : ℝ) * (∑ w : V, (G'.degree w : ℝ) * X z w) =
      X x x + X y y + 2 * X x y := by
    have hrow : ∀ z : V, ∑ w : V, (G'.degree w : ℝ) * X z w = X z x + X z y := fun z ↦ by
      simp only [hdeg_z, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h0 : ∑ w : V, (G.degree w : ℝ) * X z w = 0 := by
        simpa [mul_comm] using hXd_zero z
      rw [h0, zero_add]
    simp_rw [hrow]
    simp only [hdeg_z, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h0x : ∑ z : V, (G.degree z : ℝ) * X z x = 0 := by
      have hx := hXd_zero x
      simpa [hX_symm_entry, mul_comm] using hx
    have h0y : ∑ z : V, (G.degree z : ℝ) * X z y = 0 := by
      have hy := hXd_zero y
      simpa [hX_symm_entry, mul_comm] using hy
    have hsum0 : ∑ z : V, (G.degree z : ℝ) * (X z x + X z y) = 0 := by
      simp_rw [mul_add, Finset.sum_add_distrib, h0x, h0y, add_zero]
    rw [hsum0, zero_add, hX_symm_entry y x]
    ring
  have hdXu_sum : ∑ z : V, (G'.degree z : ℝ) * Xu z = X x x - X y y := by
    simp only [hdeg_z, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h0 : ∑ z : V, (G.degree z : ℝ) * Xu z = 0 := by
      simp_rw [hXu_entry, mul_sub, Finset.sum_sub_distrib]
      have hx : ∑ z : V, (G.degree z : ℝ) * X z x = 0 := by
        simpa [hX_symm_entry, mul_comm] using hXd_zero x
      have hy : ∑ z : V, (G.degree z : ℝ) * X z y = 0 := by
        simpa [hX_symm_entry, mul_comm] using hXd_zero y
      rw [hx, hy, sub_zero]
    rw [h0, zero_add, hXu_entry x, hXu_entry y, hX_symm_entry y x]
    ring
  have htr2 : (Matrix.vecMulVec (fun z ↦ (G'.degree z : ℝ))
      (fun z ↦ (G'.degree z : ℝ)) * Z).trace =
      (X x x + X y y + 2 * X x y) - (1 + R)⁻¹ * (X x x - X y y) ^ 2 := by
    rw [Matrix.trace]
    have hdiag : ∀ a : V, (Matrix.vecMulVec (fun z ↦ (G'.degree z : ℝ))
        (fun z ↦ (G'.degree z : ℝ)) * Z).diag a =
        (G'.degree a : ℝ) * ∑ w : V, (G'.degree w : ℝ) * Z w a := fun a ↦ by
      rw [Matrix.diag_apply, Matrix.mul_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Matrix.vecMulVec_apply]; ring
    simp_rw [hdiag]
    have hsum : ∑ a : V, (G'.degree a : ℝ) * ∑ w : V, (G'.degree w : ℝ) * Z w a =
        (∑ a : V, (G'.degree a : ℝ) * ∑ w : V, (G'.degree w : ℝ) * X a w) -
          (1 + R)⁻¹ * (∑ z : V, (G'.degree z : ℝ) * Xu z) ^ 2 := by
      have hZ_term : ∀ a w : V, (G'.degree w : ℝ) * Z w a =
          (G'.degree w : ℝ) * X a w - (1 + R)⁻¹ * ((G'.degree w : ℝ) * Xu w * Xu a) := fun a w ↦ by
        dsimp only [Z]
        rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
          hX_symm_entry w a]
        ring
      simp_rw [hZ_term, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
      congr 1
      simp_rw [← Finset.sum_mul]
      calc ∑ a : V, (G'.degree a : ℝ) * ((1 + R)⁻¹ * ((∑ w : V, (G'.degree w : ℝ) * Xu w) * Xu a))
          = (1 + R)⁻¹ * ((∑ w : V, (G'.degree w : ℝ) * Xu w) *
              ∑ a : V, (G'.degree a : ℝ) * Xu a) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ by ring
        _ = (1 + R)⁻¹ * (∑ z : V, (G'.degree z : ℝ) * Xu z) ^ 2 := by rw [sq]
    rw [hsum, hdX_sum, hdXu_sum]
  rw [htr_k, htr1, htr2, hsumDeg']
  have hX_val : ∀ u v : V, X u v = (M u v : ℝ) / (q : ℝ) := fun u v ↦ by
    simp [X, div_eq_inv_mul]
  have hXu_val : ∀ z : V, Xu z = ((M x z : ℝ) - (M y z : ℝ)) / (q : ℝ) := fun z ↦ by
    rw [hXu_entry, hX_symm_entry z x, hX_symm_entry z y, hX_val, hX_val, sub_div]
  have hsum_dX : ∑ z : V, (G'.degree z : ℝ) * X z z =
      (∑ z : V, (G'.degree z : ℝ) * (M z z : ℝ)) / (q : ℝ) := by
    simp_rw [hX_val, mul_div_assoc', ← Finset.sum_div]
  have hsum_dXu : ∑ z : V, (G'.degree z : ℝ) * Xu z ^ 2 =
      (∑ z : V, (G'.degree z : ℝ) * ((M x z : ℝ) - (M y z : ℝ)) ^ 2) / (q : ℝ) ^ 2 := by
    simp_rw [hXu_val, div_pow, mul_div_assoc', ← Finset.sum_div]
  rw [hsum_dX, hsum_dXu, hX_val x x, hX_val y y, hX_val x y, hR_eq]
  let R_int : ℝ := (q : ℝ) + (M x x : ℝ) + (M y y : ℝ) - 2 * (M x y : ℝ)
  have hR_int_ne : R_int ≠ 0 := by dsimp [R_int]; exact_mod_cast hR_ne
  have hm2_ne : sumDeg + 2 ≠ 0 := by linarith
  have hden_ne : (k'.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k'.den_nz
  have hk'_r :
      (R_int * (sumDeg + 2) * (∑ z : V, (G'.degree z : ℝ) * (M z z : ℝ)) -
        (sumDeg + 2) * (∑ z : V, (G'.degree z : ℝ) * ((M x z : ℝ) - (M y z : ℝ)) ^ 2) -
        R_int * ((M x x : ℝ) + (M y y : ℝ) + 2 * (M x y : ℝ)) +
        ((M x x : ℝ) - (M y y : ℝ)) ^ 2) * (k'.den : ℝ) =
      (k'.num : ℝ) * ((q : ℝ) * R_int * (sumDeg + 2)) := by
    have hc := congrArg (Int.cast (R := ℝ)) hk'
    simpa [sumDeg, R_int] using hc
  have hLHS :
      (∑ z : V, (G'.degree z : ℝ) * (M z z : ℝ)) / (q : ℝ) -
        (R_int / (q : ℝ))⁻¹ *
          ((∑ z : V, (G'.degree z : ℝ) * ((M x z : ℝ) - (M y z : ℝ)) ^ 2) / (q : ℝ) ^ 2) -
        (sumDeg + 2)⁻¹ *
          ((M x x : ℝ) / (q : ℝ) + (M y y : ℝ) / (q : ℝ) + 2 * ((M x y : ℝ) / (q : ℝ)) -
            (R_int / (q : ℝ))⁻¹ * ((M x x : ℝ) / (q : ℝ) - (M y y : ℝ) / (q : ℝ)) ^ 2) =
      (R_int * (sumDeg + 2) * (∑ z : V, (G'.degree z : ℝ) * (M z z : ℝ)) -
        (sumDeg + 2) * (∑ z : V, (G'.degree z : ℝ) * ((M x z : ℝ) - (M y z : ℝ)) ^ 2) -
        R_int * ((M x x : ℝ) + (M y y : ℝ) + 2 * (M x y : ℝ)) +
        ((M x x : ℝ) - (M y y : ℝ)) ^ 2) / ((q : ℝ) * R_int * (sumDeg + 2)) := by
    field_simp [hq_ne, hR_int_ne, hm2_ne]
    ring
  rw [hLHS, ← Rat.num_div_den k', Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hq_ne hR_int_ne) hm2_ne) hden_ne]
  exact hk'_r

end RankOneEdgeAddition

end Papers.arxiv_2211_01495
