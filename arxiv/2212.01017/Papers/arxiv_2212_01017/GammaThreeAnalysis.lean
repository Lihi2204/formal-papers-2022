/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Jianping Li, Zheng Xie, "The
   minimum spectral radius of graphs with a given domination number", arXiv:2212.01017,
   https://arxiv.org/abs/2212.01017, DOI: https://doi.org/10.1016/j.laa.2023.04.029. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01017.GammaThreeCharpoly

import PaperLib.Combinatorics.SpectralGraph.SpectralOperations

/-!
# Section 4 Spectral Comparisons and Symmetric Minimizer for $G_2(a, b, c)$

Spectral-radius comparisons among the candidate trees `gammaThreePathTree a b c` ($G_2(a, b, c)$)
from Section 4 ($\gamma = 3$) of Chang Liu, Jianping Li, and Zheng Xie, *The minimum spectral
radius of graphs with a given domination number* (`arXiv:2212.01017`,
`Manuscript_radomin_0812.tex`, lines 404–884).

## Main declarations

- **Asymmetric elimination**: `exists_symm_adjSpectralRadius_lt_asymm`.
- **Symmetric unimodality steps**:
  `adjSpectralRadius_symm_prev_lt_of_le_three_mul_add_two`,
  `adjSpectralRadius_symm_prev_lt_of_eq_three_mul_add_three`,
  `adjSpectralRadius_symm_lt_prev_of_eq_three_mul_add_four`,
  `adjSpectralRadius_symm_lt_prev_of_three_mul_add_five_le`.
- **Symmetric global minimizer**:
  `gammaThreeMinA` (`_def`, `_apply`), `one_le_gammaThreeMinA`,
  `two_mul_gammaThreeMinA_add_seven_le`, `adjSpectralRadius_gammaThreeMin_lt`,
  `adjSpectralRadius_gammaThreeMin_le`.

## Source correspondence

- Lemma 4.2 asymmetric elimination (lines 404–671): `exists_symm_adjSpectralRadius_lt_asymm`.
- Theorem 4.3 symmetric unimodality and global minimizer (lines 673–884):
  `adjSpectralRadius_symm_prev_lt_of_le_three_mul_add_two`,
  `adjSpectralRadius_symm_prev_lt_of_eq_three_mul_add_three`,
  `adjSpectralRadius_symm_lt_prev_of_eq_three_mul_add_four`,
  `adjSpectralRadius_symm_lt_prev_of_three_mul_add_five_le`,
  `gammaThreeMinA`, `adjSpectralRadius_gammaThreeMin_le`, `adjSpectralRadius_gammaThreeMin_lt`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2212_01017

open SimpleGraph

/-! ### 1. Algebraic Polynomial Difference Identities and Spectral-Square Helpers -/

section PolyDiffHelpers

private lemma adjSpectralRadius_lt_of_sq_lt {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hsq : G.adjSpectralRadius ^ 2 < H.adjSpectralRadius ^ 2) :
    G.adjSpectralRadius < H.adjSpectralRadius := by
  nlinarith [G.adjSpectralRadius_nonneg, H.adjSpectralRadius_nonneg]

private lemma f2Poly_sub_f1Poly_eq (a n μ : ℝ) :
    f2Poly a n μ - f1Poly a n μ =
      -(μ - 1) * ((n - 3 * a - 6) * q1Poly a μ + μ * (μ - (a + 1))) := by
  simp only [f2Poly_def, f1Poly_apply, q1Poly_apply, c1Poly_apply]
  ring

private lemma f2Poly_sub_f3Poly_three_mul_add_two (a μ : ℝ) :
    f2Poly a (3 * a + 2) μ - f3Poly a (3 * a + 2) μ =
      -(μ - 1) *
        (2 * (μ - (a + 1)) ^ 2 + (2 * a + 1) * (μ - (a + 1)) + 2 * (a - 2)) := by
  simp only [f2Poly_def, f3Poly_apply, f1Poly_apply, q1Poly_apply, c1Poly_apply]
  ring

private lemma f2Poly_sub_f3Poly_three_mul_add_three (a μ : ℝ) :
    f2Poly a (3 * a + 3) μ - f3Poly a (3 * a + 3) μ =
      -(μ - 1) * ((μ - (a + 1)) ^ 2 + a * (μ - (a + 1)) + (a - 3)) := by
  simp only [f2Poly_def, f3Poly_apply, f1Poly_apply, q1Poly_apply, c1Poly_apply]
  ring

private lemma f2Poly_sub_f1Poly_three_mul_add_four (a μ : ℝ) :
    f2Poly a (3 * a + 4) μ - f1Poly a (3 * a + 4) μ =
      (μ - 1) * (μ ^ 2 - (a + 3) * μ + 2 * a) := by
  simp only [f2Poly_def, f1Poly_apply, q1Poly_apply, c1Poly_apply]
  ring

private lemma f2Poly_sub_f1Poly_three_mul_add_five (a μ : ℝ) :
    f2Poly a (3 * a + 5) μ - f1Poly a (3 * a + 5) μ = (a - μ) * (μ - 1) := by
  simp only [f2Poly_def, f1Poly_apply, q1Poly_apply, c1Poly_apply]
  ring

private lemma f1Poly_sub_f3Poly_eq_of_le (a n μ : ℝ) :
    f1Poly a n μ - f3Poly a n μ =
      (μ - 1) *
        (-(5 * a * (μ - (a + 1)) + 5 * (μ - (a + 1)) ^ 2 + 2 * a - 8) -
          (3 * a + 2 - n) *
            (2 * a * (μ - (a + 1)) + 2 * (μ - (a + 1)) ^ 2 + (μ - (a + 1)) + a - 2)) := by
  simp only [f3Poly_apply, f1Poly_apply, q1Poly_apply, c1Poly_apply]
  ring

private lemma f1Poly_sub_f3Poly_three_mul_add_three (a μ : ℝ) :
    f1Poly a (3 * a + 3) μ - f3Poly a (3 * a + 3) μ =
      -(μ - 1) * (3 * μ ^ 2 - (3 * a + 7) * μ + (5 * a - 2)) := by
  simp only [f3Poly_apply, f1Poly_apply, q1Poly_apply, c1Poly_apply]
  ring

private lemma f1Poly_sub_f3Poly_three_mul_add_four (a μ : ℝ) :
    f1Poly a (3 * a + 4) μ - f3Poly a (3 * a + 4) μ =
      -(μ - 1) * (μ ^ 2 - (a + 4) * μ + (3 * a - 1)) := by
  simp only [f3Poly_apply, f1Poly_apply, q1Poly_apply, c1Poly_apply]
  ring

private lemma f1Poly_sub_f3Poly_eq_of_ge (a n μ : ℝ) :
    f1Poly a n μ - f3Poly a n μ =
      (μ - 1) *
        (a + 2 + (μ - (a + 1)) ^ 2 + (a + 3) * (μ - (a + 1)) +
          (n - (3 * a + 5)) *
            (2 * a * (μ - (a + 1)) + 2 * (μ - (a + 1)) ^ 2 + (μ - (a + 1)) + a - 2)) := by
  simp only [f3Poly_apply, f1Poly_apply, q1Poly_apply, c1Poly_apply]
  ring

end PolyDiffHelpers

/-! ### 2. Lemma 4.2: Eliminating Asymmetric $G_2(a, n - 2a - 6, a - 1)$ -/

section Lemma42Asymmetric

private def symmAuto (a b : ℕ) :
    gammaThreePathTree a b a ≃g gammaThreePathTree a b a where
  toEquiv :=
    { toFun := fun
        | .inl i => .inl i.rev
        | .inr (.inl x) => .inr (.inr (.inr x))
        | .inr (.inr (.inl y)) => .inr (.inr (.inl y))
        | .inr (.inr (.inr z)) => .inr (.inl z)
      invFun := fun
        | .inl i => .inl i.rev
        | .inr (.inl z) => .inr (.inr (.inr z))
        | .inr (.inr (.inl y)) => .inr (.inr (.inl y))
        | .inr (.inr (.inr x)) => .inr (.inl x)
      left_inv x := by rcases x with i | (_ | (_ | _)) <;> simp [Fin.rev_rev]
      right_inv y := by rcases y with i | (_ | (_ | _)) <;> simp [Fin.rev_rev] }
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ix | (_ | (_ | _)) <;> rcases y with iy | (_ | (_ | _))
    · simp only [Equiv.coe_fn_mk, gammaThreePathTree_adj, pathGraph_adj]
      fin_cases ix <;> fin_cases iy <;> decide
    · fin_cases ix <;> simp [Fin.rev]
    · fin_cases ix <;> simp [Fin.rev]
    · fin_cases ix <;> simp [Fin.rev]
    · fin_cases iy <;> simp [Fin.rev]
    · simp
    · simp
    · simp
    · fin_cases iy <;> simp [Fin.rev]
    · simp
    · simp
    · simp
    · fin_cases iy <;> simp [Fin.rev]
    · simp
    · simp
    · simp

private lemma symmAuto_symmAuto (a b : ℕ) (x : Fin 7 ⊕ Fin a ⊕ Fin b ⊕ Fin a) :
    symmAuto a b (symmAuto a b x) = x := by
  rcases x with i | (_ | (_ | _)) <;> simp [symmAuto, Fin.rev_rev]

private lemma symmAuto_inl_two (a b : ℕ) : symmAuto a b (.inl 2) = .inl 4 := rfl

private lemma mulVec_comp_iso_self {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (σ : G ≃g G) {x : V → ℝ} {r : ℝ}
    (hx : G.adjMatrix ℝ *ᵥ x = r • x) :
    G.adjMatrix ℝ *ᵥ (x ∘ σ) = r • (x ∘ σ) := by
  ext u
  simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Pi.smul_apply, smul_eq_mul,
    Function.comp_apply]
  rw [Fintype.sum_equiv σ.toEquiv _ (fun w ↦ (if G.Adj (σ u) w then (1 : ℝ) else 0) * x w)
    fun v ↦ by simp [σ.map_rel_iff]]
  simpa [Matrix.mulVec, dotProduct, adjMatrix_apply] using congrFun hx (σ u)

private def rotateSymmToAsymmEquiv {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (Fin 7 ⊕ Fin (a - 1) ⊕ Fin b ⊕ Fin (a - 1)) ≃
      (Fin 7 ⊕ Fin a ⊕ Fin (b - 1) ⊕ Fin (a - 1)) where
  toFun := fun
    | .inl i => .inl i
    | .inr (.inl i) => .inr (.inl ⟨i.val, by omega⟩)
    | .inr (.inr (.inl j)) =>
      if hj : j.val < b - 1 then .inr (.inr (.inl ⟨j.val, hj⟩))
      else .inr (.inl ⟨a - 1, by omega⟩)
    | .inr (.inr (.inr k)) => .inr (.inr (.inr k))
  invFun := fun
    | .inl i => .inl i
    | .inr (.inl i) =>
      if hi : i.val < a - 1 then .inr (.inl ⟨i.val, hi⟩)
      else .inr (.inr (.inl ⟨b - 1, by omega⟩))
    | .inr (.inr (.inl j)) => .inr (.inr (.inl ⟨j.val, by omega⟩))
    | .inr (.inr (.inr k)) => .inr (.inr (.inr k))
  left_inv x := by
    rcases x with i | (i | (j | k))
    · rfl
    · simp [i.isLt]
    · by_cases hj : j.val < b - 1
      · simp [hj]
      · have hjeq : j = ⟨b - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
        simp [hjeq]
    · rfl
  right_inv y := by
    rcases y with i | (i | (j | k))
    · rfl
    · by_cases hi : i.val < a - 1
      · simp [hi]
      · have hieq : i = ⟨a - 1, by omega⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
        simp [hieq]
    · simp [j.isLt]
    · rfl

private lemma rotateSymm_adj_iff {a b : ℕ} (_ha : 1 ≤ a) (hb : 1 ≤ b)
    (x y : Fin 7 ⊕ Fin (a - 1) ⊕ Fin b ⊕ Fin (a - 1)) :
    ((gammaThreePathTree (a - 1) b (a - 1)).rotateEdges (.inl 0) (.inl 3)
        {.inr (.inr (.inl ⟨b - 1, by omega⟩))}).Adj x y ↔
      (x ≠ .inr (.inr (.inl ⟨b - 1, by omega⟩)) ∧
          y ≠ .inr (.inr (.inl ⟨b - 1, by omega⟩)) ∧
          (gammaThreePathTree (a - 1) b (a - 1)).Adj x y) ∨
        (x = .inl 0 ∧ y = .inr (.inr (.inl ⟨b - 1, by omega⟩))) ∨
        (x = .inr (.inr (.inl ⟨b - 1, by omega⟩)) ∧ y = .inl 0) := by
  let G := gammaThreePathTree (a - 1) b (a - 1)
  let vLeaf : Fin 7 ⊕ Fin (a - 1) ⊕ Fin b ⊕ Fin (a - 1) :=
    .inr (.inr (.inl ⟨b - 1, by omega⟩))
  have hadj : G.Adj (.inl 3) vLeaf := by simp [G, vLeaf]
  have hne : vLeaf ≠ .inl 0 := by simp [vLeaf]
  have hnadj : ¬G.Adj (.inl 0) vLeaf := by simp [G, vLeaf]
  have hcond : ∀ z, (z ∈ ({vLeaf} : Set _) ∧ G.Adj (.inl 3) z ∧ z ≠ .inl 0 ∧ ¬G.Adj (.inl 0) z) ↔
      z = vLeaf := fun z ↦
    ⟨fun h ↦ h.1, fun h ↦ by subst h; exact ⟨rfl, hadj, hne, hnadj⟩⟩
  have hself : ∀ z, G.Adj vLeaf z ↔ z = .inl 3 := fun z ↦ by
    rcases z with i | (_ | (_ | _)) <;> simp [G, vLeaf]
  have hself' : ∀ z, G.Adj z vLeaf ↔ z = .inl 3 := fun z ↦
    (G.adj_comm z vLeaf).trans (hself z)
  change (G.rotateEdges (.inl 0) (.inl 3) {vLeaf}).Adj x y ↔
    (x ≠ vLeaf ∧ y ≠ vLeaf ∧ G.Adj x y) ∨ (x = .inl 0 ∧ y = vLeaf) ∨ (x = vLeaf ∧ y = .inl 0)
  rw [rotateEdges_adj, hcond y, hcond x]
  rcases eq_or_ne x vLeaf with rfl | hx <;> rcases eq_or_ne y vLeaf with rfl | hy
  · simp [hne]
  · simp [hself y, hne, hy]
  · simp [hself' x, hne, hx]
  · simp [hx, hy]

private def rotateSymmToAsymmIso {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (gammaThreePathTree (a - 1) b (a - 1)).rotateEdges (.inl 0) (.inl 3)
        {.inr (.inr (.inl ⟨b - 1, by omega⟩))} ≃g
      gammaThreePathTree a (b - 1) (a - 1) where
  toEquiv := rotateSymmToAsymmEquiv ha hb
  map_rel_iff' := fun {x y} ↦ by
    rw [rotateSymm_adj_iff ha hb]
    rcases x with ix | (ix | (jx | kx)) <;> rcases y with iy | (iy | (jy | ky))
    · simp [rotateSymmToAsymmEquiv]
    · simp [rotateSymmToAsymmEquiv]
    · by_cases hjy : jy.val < b - 1
      · have hne : jy ≠ ⟨b - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        simp [rotateSymmToAsymmEquiv, hjy, hne]
      · have hjeq : jy = ⟨b - 1, by omega⟩ := Fin.ext (by dsimp; have := jy.isLt; omega)
        rw [hjeq]
        fin_cases ix <;> simp [rotateSymmToAsymmEquiv]
    · simp [rotateSymmToAsymmEquiv]
    · simp [rotateSymmToAsymmEquiv]
    · simp [rotateSymmToAsymmEquiv]
    · by_cases hjy : jy.val < b - 1 <;> simp [rotateSymmToAsymmEquiv, hjy]
    · simp [rotateSymmToAsymmEquiv]
    · by_cases hjx : jx.val < b - 1
      · have hne : jx ≠ ⟨b - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        simp [rotateSymmToAsymmEquiv, hjx, hne]
      · have hjeq : jx = ⟨b - 1, by omega⟩ := Fin.ext (by dsimp; have := jx.isLt; omega)
        rw [hjeq]
        fin_cases iy <;> simp [rotateSymmToAsymmEquiv]
    · by_cases hjx : jx.val < b - 1 <;> simp [rotateSymmToAsymmEquiv, hjx]
    · by_cases hjx : jx.val < b - 1 <;> by_cases hjy : jy.val < b - 1 <;>
        simp [rotateSymmToAsymmEquiv, hjx, hjy]
    · by_cases hjx : jx.val < b - 1 <;> simp [rotateSymmToAsymmEquiv, hjx]
    · simp [rotateSymmToAsymmEquiv]
    · simp [rotateSymmToAsymmEquiv]
    · by_cases hjy : jy.val < b - 1 <;> simp [rotateSymmToAsymmEquiv, hjy]
    · simp [rotateSymmToAsymmEquiv]

private lemma asymm_case_le_three_mul_add_one {n a : ℕ} (hb : 2 * a + 6 ≤ n)
    (hle : n ≤ 3 * a + 1) :
    (gammaThreePathTree (a - 1) (n - 2 * a - 5) (a - 1)).adjSpectralRadius <
      (gammaThreePathTree a (n - 2 * a - 6) (a - 1)).adjSpectralRadius := by
  have ha5 : 5 ≤ a := by omega
  let b := n - 2 * a - 5
  have hb1 : 1 ≤ b := by omega
  have hbsub : b - 1 = n - 2 * a - 6 := by omega
  let G := gammaThreePathTree (a - 1) b (a - 1)
  let ρ := G.adjSpectralRadius
  have hrho_lo : (a : ℝ) < ρ ^ 2 := by
    have h := add_one_lt_adjSpectralRadius_sq_gammaThreePathTree (a - 1) b (a - 1)
    have ha1 : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by rw [Nat.cast_sub (by omega)]; ring
    rwa [ha1] at h
  have hrho_hi : ρ ^ 2 < (a : ℝ) + 2 := by
    have haR : (2 : ℝ) ≤ a := by exact_mod_cast (by omega : 2 ≤ a)
    have hnR : (n : ℝ) ≤ 3 * (a : ℝ) + 1 := by exact_mod_cast hle
    have hf3 : 0 < f3Poly a n ((a : ℝ) + 2) := f3Poly_add_two_pos haR hnR
    have hmu : mu32 (a : ℝ) < (a : ℝ) + 2 := by linarith [mu32_lt_add_one haR]
    have hnat : 2 * a + b + 5 = n := by omega
    rw [← hnat] at hf3
    exact (f3Poly_pos_iff_adjSpectralRadius_sq_lt (by omega : 2 ≤ a) hmu).mp hf3
  have haR4 : (4 : ℝ) < a := by exact_mod_cast (by omega : 4 < a)
  have hrho_gt2 : 2 < ρ := by nlinarith [G.adjSpectralRadius_nonneg]
  obtain ⟨x, hx_pos, _, hx_eig⟩ :=
    (connected_gammaThreePathTree (a - 1) b (a - 1)).exists_pos_unit_eigenvector_adjSpectralRadius
  let σ := symmAuto (a - 1) b
  let y : Fin 7 ⊕ Fin (a - 1) ⊕ Fin b ⊕ Fin (a - 1) → ℝ := fun u ↦ x u + x (σ u)
  have hy_pos : ∀ u, 0 < y u := fun u ↦ add_pos (hx_pos u) (hx_pos (σ u))
  have hy_eig : G.adjMatrix ℝ *ᵥ y = ρ • y := by
    change G.adjMatrix ℝ *ᵥ (x + x ∘ σ) = ρ • (x + x ∘ σ)
    rw [Matrix.mulVec_add, hx_eig, mulVec_comp_iso_self σ hx_eig, smul_add]
  have hy_symm : y (.inl 4) = y (.inl 2) := by
    dsimp [y]
    have h24 : σ (.inl 2) = .inl 4 := symmAuto_inl_two (a - 1) b
    have h42 : σ (.inl 4) = .inl 2 := by
      rw [← h24]; exact symmAuto_symmAuto (a - 1) b (.inl 2)
    rw [h42, h24, add_comm]
  have hrow : ∀ u, (∑ v, (if G.Adj u v then (1 : ℝ) else 0) * y v) = ρ * y u := fun u ↦ by
    simpa [Matrix.mulVec, dotProduct, adjMatrix_apply] using congrFun hy_eig u
  have hy_leaf0 : ∀ i : Fin (a - 1), ρ * y (.inr (.inl i)) = y (.inl 0) := fun i ↦ by
    have h := (hrow (.inr (.inl i))).symm
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fin.sum_univ_seven] at h
    simp only [G, gammaThreePathTree_adj] at h
    norm_num at h
    linarith
  have hy_leaf3 : ∀ j : Fin b, ρ * y (.inr (.inr (.inl j))) = y (.inl 3) := fun j ↦ by
    have h := (hrow (.inr (.inr (.inl j)))).symm
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fin.sum_univ_seven] at h
    simp only [G, gammaThreePathTree_adj] at h
    norm_num at h
    linarith
  have hy0_raw : ρ * y (.inl 0) = y (.inl 1) + ∑ i : Fin (a - 1), y (.inr (.inl i)) := by
    have h := (hrow (.inl 0)).symm
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fin.sum_univ_seven] at h
    simp only [G, gammaThreePathTree_adj, pathGraph_adj] at h
    norm_num at h
    linarith
  have hy1 : ρ * y (.inl 1) = y (.inl 0) + y (.inl 2) := by
    have h := (hrow (.inl 1)).symm
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fin.sum_univ_seven] at h
    simp only [G, gammaThreePathTree_adj, pathGraph_adj] at h
    norm_num at h
    linarith
  have hy2 : ρ * y (.inl 2) = y (.inl 1) + y (.inl 3) := by
    have h := (hrow (.inl 2)).symm
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fin.sum_univ_seven] at h
    simp only [G, gammaThreePathTree_adj, pathGraph_adj] at h
    norm_num at h
    linarith
  have hy3_raw :
      ρ * y (.inl 3) = y (.inl 2) + y (.inl 4) + ∑ j : Fin b, y (.inr (.inr (.inl j))) := by
    have h := (hrow (.inl 3)).symm
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fin.sum_univ_seven] at h
    simp only [G, gammaThreePathTree_adj, pathGraph_adj] at h
    norm_num at h
    linarith
  have hy0 : ρ ^ 2 * y (.inl 0) = ρ * y (.inl 1) + ((a : ℝ) - 1) * y (.inl 0) := by
    have ha1 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hmul :
        ρ * (ρ * y (.inl 0)) = ρ * y (.inl 1) + ∑ i : Fin (a - 1), ρ * y (.inr (.inl i)) := by
      rw [hy0_raw, mul_add, Finset.mul_sum]
    simp_rw [hy_leaf0, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ha1] at hmul
    linarith
  have hy3 :
      ρ ^ 2 * y (.inl 3) = 2 * ρ * y (.inl 2) + ((n : ℝ) - 2 * a - 5) * y (.inl 3) := by
    have hb_real : (b : ℝ) = (n : ℝ) - 2 * (a : ℝ) - 5 := by
      have : (2 * a + b + 5 : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : 2 * a + b + 5 = n)
      linarith
    have hmul : ρ * (ρ * y (.inl 3)) =
        ρ * (y (.inl 2) + y (.inl 2)) + ∑ j : Fin b, ρ * y (.inr (.inr (.inl j))) := by
      rw [hy3_raw, hy_symm, mul_add, Finset.mul_sum]
    simp_rw [hy_leaf3, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hb_real] at hmul
    linarith
  have hdiff :
      2 * ((ρ + 1) * (ρ ^ 2 - (a - 1)) - ρ) * (y (.inl 0) - y (.inl 3)) =
        (ρ + 1) * ((4 * (a : ℝ) - n + 3) - ρ ^ 2) * y (.inl 3) := by
    linear_combination 2 * (ρ + 1) * hy0 + 2 * ρ * hy1 - 2 * ρ * hy2 - (ρ + 1) * hy3
  have hden_pos : 0 < 2 * ((ρ + 1) * (ρ ^ 2 - (a - 1)) - ρ) := by
    have hre : (ρ + 1) * (ρ ^ 2 - (a - 1)) - ρ = (ρ ^ 2 - a) * ρ + (ρ ^ 2 - (a - 1)) := by ring
    rw [hre]
    nlinarith
  have hnum_pos : 0 < (ρ + 1) * ((4 * (a : ℝ) - n + 3) - ρ ^ 2) * y (.inl 3) := by
    have hnR : (n : ℝ) ≤ 3 * (a : ℝ) + 1 := by exact_mod_cast hle
    have h4a : ρ ^ 2 < 4 * (a : ℝ) - n + 3 := by linarith
    exact mul_pos (mul_pos (by linarith) (sub_pos.mpr h4a)) (hy_pos (.inl 3))
  have hy3_le_hy0 : y (.inl 3) ≤ y (.inl 0) := by nlinarith
  let vLeaf : Fin 7 ⊕ Fin (a - 1) ⊕ Fin b ⊕ Fin (a - 1) := .inr (.inr (.inl ⟨b - 1, by omega⟩))
  let _ : DecidableRel (G.rotateEdges (.inl 0) (.inl 3) {vLeaf}).Adj := Classical.decRel _
  have hrot :
      G.adjSpectralRadius < (G.rotateEdges (.inl 0) (.inl 3) {vLeaf}).adjSpectralRadius := by
    refine G.adjSpectralRadius_lt_rotateEdges hy_pos hy_eig hy3_le_hy0 ?_ ⟨vLeaf, rfl⟩
    rintro w hw
    rw [Set.mem_singleton_iff.mp hw]
    simp [G, mem_neighborSet, vLeaf]
  exact hrot.trans_eq (hbsub ▸ (rotateSymmToAsymmIso (by omega) hb1).adjSpectralRadius_eq)

private lemma asymm_case_eq_three_mul_add_two {a : ℕ} (ha : 4 ≤ a) :
    (gammaThreePathTree (a - 1) (a - 3) (a - 1)).adjSpectralRadius <
      (gammaThreePathTree a (a - 4) (a - 1)).adjSpectralRadius := by
  let n : ℕ := 3 * a + 2
  let μ := (gammaThreePathTree a (a - 4) (a - 1)).adjSpectralRadius ^ 2
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast (by omega : 2 ≤ a)
  have ha4R : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have hμ_gt : (a : ℝ) + 1 < μ :=
    add_one_lt_adjSpectralRadius_sq_gammaThreePathTree a (a - 4) (a - 1)
  have hf2_zero : f2Poly a n μ = 0 := by
    have hnat : 2 * a + (a - 4) + 6 = n := by omega
    rw [← g2Poly_unbalanced_eq_f2Poly (by omega : 1 ≤ a) hnat μ]
    exact g2Poly_adjSpectralRadius_sq_eq_zero a (a - 4) (a - 1)
  have hf23_neg : f2Poly a n μ - f3Poly a n μ < 0 := by
    have hcast : (n : ℝ) = 3 * (a : ℝ) + 2 := by exact_mod_cast (rfl : n = 3 * a + 2)
    rw [hcast, f2Poly_sub_f3Poly_three_mul_add_two]
    have hquad : 0 < 2 * (μ - (a + 1)) ^ 2 + (2 * a + 1) * (μ - (a + 1)) + 2 * (a - 2) := by
      nlinarith [sub_pos.mpr hμ_gt]
    exact mul_neg_of_neg_of_pos (by linarith) hquad
  have hf3_pos : 0 < f3Poly a n μ := by linarith
  have hmu32 : mu32 (a : ℝ) < μ := (mu32_lt_add_one haR).trans hμ_gt
  have hnat3 : 2 * a + (a - 3) + 5 = n := by omega
  have hsq :
      (gammaThreePathTree (a - 1) (a - 3) (a - 1)).adjSpectralRadius ^ 2 < μ := by
    rw [← hnat3] at hf3_pos
    exact (f3Poly_pos_iff_adjSpectralRadius_sq_lt (by omega : 2 ≤ a) hmu32).mp hf3_pos
  exact adjSpectralRadius_lt_of_sq_lt hsq

private lemma asymm_case_eq_three_mul_add_three {a : ℕ} (ha : 3 ≤ a) :
    (gammaThreePathTree (a - 1) (a - 2) (a - 1)).adjSpectralRadius <
      (gammaThreePathTree a (a - 3) (a - 1)).adjSpectralRadius := by
  let n : ℕ := 3 * a + 3
  let μ := (gammaThreePathTree a (a - 3) (a - 1)).adjSpectralRadius ^ 2
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast (by omega : 2 ≤ a)
  have ha3R : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have hμ_gt : (a : ℝ) + 1 < μ :=
    add_one_lt_adjSpectralRadius_sq_gammaThreePathTree a (a - 3) (a - 1)
  have hf2_zero : f2Poly a n μ = 0 := by
    have hnat : 2 * a + (a - 3) + 6 = n := by omega
    rw [← g2Poly_unbalanced_eq_f2Poly (by omega : 1 ≤ a) hnat μ]
    exact g2Poly_adjSpectralRadius_sq_eq_zero a (a - 3) (a - 1)
  have hf23_neg : f2Poly a n μ - f3Poly a n μ < 0 := by
    have hcast : (n : ℝ) = 3 * (a : ℝ) + 3 := by exact_mod_cast (rfl : n = 3 * a + 3)
    rw [hcast, f2Poly_sub_f3Poly_three_mul_add_three]
    have hquad : 0 < (μ - (a + 1)) ^ 2 + a * (μ - (a + 1)) + (a - 3) := by
      nlinarith [sub_pos.mpr hμ_gt]
    exact mul_neg_of_neg_of_pos (by linarith) hquad
  have hf3_pos : 0 < f3Poly a n μ := by linarith
  have hmu32 : mu32 (a : ℝ) < μ := (mu32_lt_add_one haR).trans hμ_gt
  have hnat3 : 2 * a + (a - 2) + 5 = n := by omega
  have hsq :
      (gammaThreePathTree (a - 1) (a - 2) (a - 1)).adjSpectralRadius ^ 2 < μ := by
    rw [← hnat3] at hf3_pos
    exact (f3Poly_pos_iff_adjSpectralRadius_sq_lt (by omega : 2 ≤ a) hmu32).mp hf3_pos
  exact adjSpectralRadius_lt_of_sq_lt hsq

private lemma asymm_case_eq_three_mul_add_four {a : ℕ} (ha : 3 ≤ a) :
    (gammaThreePathTree a (a - 3) a).adjSpectralRadius <
      (gammaThreePathTree a (a - 2) (a - 1)).adjSpectralRadius := by
  let n : ℕ := 3 * a + 4
  let μ := (gammaThreePathTree a (a - 3) a).adjSpectralRadius ^ 2
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have ha3R : (3 : ℝ) ≤ a := by exact_mod_cast ha
  let S₁ : ℝ := Real.sqrt ((a : ℝ) ^ 2 - 2 * a + 9)
  have hS1_sq : S₁ ^ 2 = (a : ℝ) ^ 2 - 2 * a + 9 := Real.sq_sqrt (by nlinarith)
  have hS1_pos : 0 < S₁ := Real.sqrt_pos.mpr (by nlinarith)
  let μt : ℝ := (a + 3 + S₁) / 2
  have hmu_lt : mu12 (a : ℝ) < μt := by
    let S₂ : ℝ := Real.sqrt ((a : ℝ) ^ 2 + 4)
    have hS2_sq : S₂ ^ 2 = (a : ℝ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
    have hS1_gt : (a : ℝ) - 3 < S₁ := by nlinarith
    have hcmp : S₂ < 1 + S₁ := by nlinarith [Real.sqrt_nonneg ((a : ℝ) ^ 2 + 4)]
    simp only [mu12_def, μt]
    change (a + 2 + S₂) / 2 < (a + 3 + S₁) / 2
    linarith
  have hf1_at_mut : 0 < f1Poly a (3 * (a : ℝ) + 4) μt := by
    have hquad_zero : μt ^ 2 - (a + 3) * μt + 2 * a = 0 := by
      dsimp only [μt]
      linear_combination (1 / 4 : ℝ) * hS1_sq
    have hpoly :
        f1Poly a (3 * (a : ℝ) + 4) μt =
          ((a : ℝ) ^ 2 / 2 - 2 * a + 3) * S₁ -
            ((a : ℝ) ^ 3 - 5 * a ^ 2 + 14 * a - 18) / 2 := by
      simp only [f1Poly_apply, q1Poly_apply, c1Poly_apply]
      linear_combination
        (-2 * (a : ℝ) * μt ^ 2 + μt ^ 3 + μt * (a ^ 2 - 2) + 2) * hquad_zero
    rw [hpoly]
    have hcs_pos : 0 < (a : ℝ) ^ 2 / 2 - 2 * a + 3 := by
      linarith [sq_nonneg ((a : ℝ) - 2)]
    have hsq_diff :
        (((a : ℝ) ^ 2 / 2 - 2 * a + 3) * S₁) ^ 2 -
          (((a : ℝ) ^ 3 - 5 * a ^ 2 + 14 * a - 18) / 2) ^ 2 =
        2 * (a : ℝ) ^ 2 := by
      linear_combination ((a : ℝ) ^ 2 / 2 - 2 * a + 3) ^ 2 * hS1_sq
    nlinarith [mul_nonneg hcs_pos.le hS1_pos.le]
  have hnat1 : 2 * a + (a - 3) + 7 = n := by omega
  have hcast : (n : ℝ) = 3 * (a : ℝ) + 4 := by exact_mod_cast (rfl : n = 3 * a + 4)
  have hμ_lt_mut : μ < μt := by
    rw [← hcast, ← hnat1] at hf1_at_mut
    exact (f1Poly_pos_iff_adjSpectralRadius_sq_lt (by omega : 9 ≤ 2 * a + (a - 3) + 7)
      hmu_lt).mp hf1_at_mut
  have hμ_gt : (a : ℝ) + 1 < μ := add_one_lt_adjSpectralRadius_sq_gammaThreePathTree a (a - 3) a
  have hquad_neg : μ ^ 2 - (a + 3) * μ + 2 * a < 0 := by
    have hfac :
        μ ^ 2 - (a + 3) * μ + 2 * a = (μ - (a + 3 - S₁) / 2) * (μ - μt) := by
      dsimp only [μt]
      linear_combination (1 / 4 : ℝ) * hS1_sq
    rw [hfac]
    have hlo : (a + 3 - S₁) / 2 < μ := by linarith
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hlo) (sub_neg.mpr hμ_lt_mut)
  have hf1_zero : f1Poly a n μ = 0 := by
    rw [← g2Poly_symm_eq_f1Poly hnat1 μ]
    exact g2Poly_adjSpectralRadius_sq_eq_zero a (a - 3) a
  have hf2_neg : f2Poly a n μ < 0 := by
    have hsub := f2Poly_sub_f1Poly_three_mul_add_four (a : ℝ) μ
    rw [← hcast] at hsub
    have hdiff_neg : f2Poly a n μ - f1Poly a n μ < 0 :=
      hsub ▸ mul_neg_of_pos_of_neg (by linarith) hquad_neg
    linarith
  have hnat2 : 2 * a + (a - 2) + 6 = n := by omega
  rw [← g2Poly_unbalanced_eq_f2Poly (by omega : 1 ≤ a) hnat2 μ] at hf2_neg
  exact adjSpectralRadius_lt_of_sq_lt
    (adjSpectralRadius_sq_gt_of_g2Poly_neg (by linarith) hf2_neg)

private lemma asymm_case_eq_three_mul_add_five {a : ℕ} (ha : 2 ≤ a) :
    (gammaThreePathTree a (a - 2) a).adjSpectralRadius <
      (gammaThreePathTree a (a - 1) (a - 1)).adjSpectralRadius := by
  let n : ℕ := 3 * a + 5
  let μ := (gammaThreePathTree a (a - 2) a).adjSpectralRadius ^ 2
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hμ_gt : (a : ℝ) + 1 < μ := add_one_lt_adjSpectralRadius_sq_gammaThreePathTree a (a - 2) a
  have hnat1 : 2 * a + (a - 2) + 7 = n := by omega
  have hf1_zero : f1Poly a n μ = 0 := by
    rw [← g2Poly_symm_eq_f1Poly hnat1 μ]
    exact g2Poly_adjSpectralRadius_sq_eq_zero a (a - 2) a
  have hcast : (n : ℝ) = 3 * (a : ℝ) + 5 := by exact_mod_cast (rfl : n = 3 * a + 5)
  have hf2_neg : f2Poly a n μ < 0 := by
    have hsub := f2Poly_sub_f1Poly_three_mul_add_five (a : ℝ) μ
    rw [← hcast] at hsub
    nlinarith
  have hnat2 : 2 * a + (a - 1) + 6 = n := by omega
  rw [← g2Poly_unbalanced_eq_f2Poly (by omega : 1 ≤ a) hnat2 μ] at hf2_neg
  exact adjSpectralRadius_lt_of_sq_lt
    (adjSpectralRadius_sq_gt_of_g2Poly_neg (by linarith) hf2_neg)

private lemma asymm_case_three_mul_add_six_le {n a : ℕ} (ha : 2 ≤ a) (hle : 3 * a + 6 ≤ n) :
    (gammaThreePathTree a (n - 2 * a - 7) a).adjSpectralRadius <
      (gammaThreePathTree a (n - 2 * a - 6) (a - 1)).adjSpectralRadius := by
  let b := n - 2 * a - 7
  let μ := (gammaThreePathTree a b a).adjSpectralRadius ^ 2
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hμ_gt : (a : ℝ) + 1 < μ := add_one_lt_adjSpectralRadius_sq_gammaThreePathTree a b a
  have hnat1 : 2 * a + b + 7 = n := by omega
  have hmu12 : mu12 (a : ℝ) < μ :=
    mu12_lt_adjSpectralRadius_sq_symm (by omega : 9 ≤ 2 * a + b + 7)
  have hq1_pos : 0 < q1Poly (a : ℝ) μ := q1Poly_pos_of_mu12_lt ha0 hmu12
  have hf1_zero : f1Poly a n μ = 0 := by
    rw [← g2Poly_symm_eq_f1Poly hnat1 μ]
    exact g2Poly_adjSpectralRadius_sq_eq_zero a b a
  have hnR : 3 * (a : ℝ) + 6 ≤ n := by exact_mod_cast hle
  have hf2_neg : f2Poly a n μ < 0 := by
    have hsub := f2Poly_sub_f1Poly_eq (a : ℝ) (n : ℝ) μ
    have hinner : 0 < ((n : ℝ) - 3 * a - 6) * q1Poly a μ + μ * (μ - (a + 1)) := by nlinarith
    have hdiff_neg : f2Poly a n μ - f1Poly a n μ < 0 :=
      hsub ▸ mul_neg_of_neg_of_pos (by linarith) hinner
    linarith
  have hnat2 : 2 * a + (n - 2 * a - 6) + 6 = n := by omega
  rw [← g2Poly_unbalanced_eq_f2Poly (by omega : 1 ≤ a) hnat2 μ] at hf2_neg
  exact adjSpectralRadius_lt_of_sq_lt
    (adjSpectralRadius_sq_gt_of_g2Poly_neg (by linarith) hf2_neg)

/-- **Lemma 4.2 asymmetric elimination**: for every `n ≥ 11`, `a ≥ 2`, and `2 * a + 6 ≤ n`, the
unbalanced graph `G₂(a, n - 2a - 6, a - 1)` strictly exceeds either `G₂(a, n - 2a - 7, a)` (when
`2a + 7 ≤ n`) or `G₂(a - 1, n - 2a - 5, a - 1)` in adjacency spectral radius. -/
theorem exists_symm_adjSpectralRadius_lt_asymm {n a : ℕ} (hn : 11 ≤ n) (ha : 2 ≤ a)
    (hb : 2 * a + 6 ≤ n) :
    (2 * a + 7 ≤ n ∧
      (gammaThreePathTree a (n - 2 * a - 7) a).adjSpectralRadius <
        (gammaThreePathTree a (n - 2 * a - 6) (a - 1)).adjSpectralRadius) ∨
    (gammaThreePathTree (a - 1) (n - 2 * a - 5) (a - 1)).adjSpectralRadius <
      (gammaThreePathTree a (n - 2 * a - 6) (a - 1)).adjSpectralRadius := by
  by_cases h1 : n ≤ 3 * a + 1
  · exact Or.inr (asymm_case_le_three_mul_add_one hb h1)
  · by_cases h2 : n = 3 * a + 2
    · subst h2
      have h4 : 4 ≤ a := by omega
      have hb1 : 3 * a + 2 - 2 * a - 5 = a - 3 := by omega
      have hb2 : 3 * a + 2 - 2 * a - 6 = a - 4 := by omega
      rw [hb1, hb2]
      exact Or.inr (asymm_case_eq_three_mul_add_two h4)
    · by_cases h3 : n = 3 * a + 3
      · subst h3
        have h3a : 3 ≤ a := by omega
        have hb1 : 3 * a + 3 - 2 * a - 5 = a - 2 := by omega
        have hb2 : 3 * a + 3 - 2 * a - 6 = a - 3 := by omega
        rw [hb1, hb2]
        exact Or.inr (asymm_case_eq_three_mul_add_three h3a)
      · by_cases h4 : n = 3 * a + 4
        · subst h4
          have h3a : 3 ≤ a := by omega
          have hb1 : 3 * a + 4 - 2 * a - 7 = a - 3 := by omega
          have hb2 : 3 * a + 4 - 2 * a - 6 = a - 2 := by omega
          refine Or.inl ⟨by omega, ?_⟩
          rw [hb1, hb2]
          exact asymm_case_eq_three_mul_add_four h3a
        · by_cases h5 : n = 3 * a + 5
          · subst h5
            have hb1 : 3 * a + 5 - 2 * a - 7 = a - 2 := by omega
            have hb2 : 3 * a + 5 - 2 * a - 6 = a - 1 := by omega
            refine Or.inl ⟨by omega, ?_⟩
            rw [hb1, hb2]
            exact asymm_case_eq_three_mul_add_five ha
          · have h6 : 3 * a + 6 ≤ n := by omega
            exact Or.inl ⟨by omega, asymm_case_three_mul_add_six_le ha h6⟩

end Lemma42Asymmetric

/-! ### 3. Theorem 4.3: Unimodality Comparisons Among Symmetric $G_2(a, n - 2a - 7, a)$ -/

section Theorem43Unimodality

/-- For `5 ≤ a` and `2a + 7 ≤ n ≤ 3a + 2`, moving one leaf per wing inward strictly increases the
spectral radius: `ρ(G₂(a - 1, n - 2a - 5, a - 1)) < ρ(G₂(a, n - 2a - 7, a))`. -/
theorem adjSpectralRadius_symm_prev_lt_of_le_three_mul_add_two {a n : ℕ} (ha : 5 ≤ a)
    (hlo : 2 * a + 7 ≤ n) (hhi : n ≤ 3 * a + 2) :
    (gammaThreePathTree (a - 1) (n - 2 * a - 5) (a - 1)).adjSpectralRadius <
      (gammaThreePathTree a (n - 2 * a - 7) a).adjSpectralRadius := by
  let b₁ := n - 2 * a - 7
  let b₃ := n - 2 * a - 5
  let μ := (gammaThreePathTree a b₁ a).adjSpectralRadius ^ 2
  have haR : (5 : ℝ) ≤ a := by exact_mod_cast ha
  have hn_hi : (n : ℝ) ≤ 3 * (a : ℝ) + 2 := by exact_mod_cast hhi
  have hμ_gt : (a : ℝ) + 1 < μ := add_one_lt_adjSpectralRadius_sq_gammaThreePathTree a b₁ a
  have hnat1 : 2 * a + b₁ + 7 = n := by omega
  have hf1_zero : f1Poly a n μ = 0 := by
    rw [← g2Poly_symm_eq_f1Poly hnat1 μ]
    exact g2Poly_adjSpectralRadius_sq_eq_zero a b₁ a
  have hdiff_neg : f1Poly a n μ - f3Poly a n μ < 0 := by
    rw [f1Poly_sub_f3Poly_eq_of_le]
    have ht : 0 < μ - (a + 1) := sub_pos.mpr hμ_gt
    have hA : 0 < 5 * (a : ℝ) * (μ - (a + 1)) + 5 * (μ - (a + 1)) ^ 2 + 2 * a - 8 := by
      nlinarith
    have hB :
        0 ≤ 2 * (a : ℝ) * (μ - (a + 1)) + 2 * (μ - (a + 1)) ^ 2 + (μ - (a + 1)) + a - 2 := by
      nlinarith
    have hdn : 0 ≤ 3 * (a : ℝ) + 2 - n := by linarith
    have hprod : 0 ≤ (3 * (a : ℝ) + 2 - n) *
        (2 * a * (μ - (a + 1)) + 2 * (μ - (a + 1)) ^ 2 + (μ - (a + 1)) + a - 2) :=
      mul_nonneg hdn hB
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have hf3_pos : 0 < f3Poly a n μ := by linarith
  have hmu32 : mu32 (a : ℝ) < μ := (mu32_lt_add_one (by linarith)).trans hμ_gt
  have hnat3 : 2 * a + b₃ + 5 = n := by omega
  have hsq : (gammaThreePathTree (a - 1) b₃ (a - 1)).adjSpectralRadius ^ 2 < μ := by
    rw [← hnat3] at hf3_pos
    exact (f3Poly_pos_iff_adjSpectralRadius_sq_lt (by omega : 2 ≤ a) hmu32).mp hf3_pos
  exact adjSpectralRadius_lt_of_sq_lt hsq

/-- For `4 ≤ a` and `n = 3a + 3`, `ρ(G₂(a - 1, a - 2, a - 1)) < ρ(G₂(a, a - 4, a))`. -/
theorem adjSpectralRadius_symm_prev_lt_of_eq_three_mul_add_three {a : ℕ} (ha : 4 ≤ a) :
    (gammaThreePathTree (a - 1) (a - 2) (a - 1)).adjSpectralRadius <
      (gammaThreePathTree a (a - 4) a).adjSpectralRadius := by
  let n : ℕ := 3 * a + 3
  let μ := (gammaThreePathTree a (a - 4) a).adjSpectralRadius ^ 2
  have ha4 : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have hnat1 : 2 * a + (a - 4) + 7 = n := by omega
  have hmu12 : mu12 (a : ℝ) < μ :=
    mu12_lt_adjSpectralRadius_sq_symm (by omega : 9 ≤ 2 * a + (a - 4) + 7)
  have hf1_zero : f1Poly a n μ = 0 := by
    rw [← g2Poly_symm_eq_f1Poly hnat1 μ]
    exact g2Poly_adjSpectralRadius_sq_eq_zero a (a - 4) a
  have hquad_pos : 0 < 3 * μ ^ 2 - (3 * (a : ℝ) + 7) * μ + (5 * a - 2) := by
    let S : ℝ := Real.sqrt ((a : ℝ) ^ 2 + 4)
    have hS_sq : S ^ 2 = (a : ℝ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
    have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
    have hS_ge2 : 2 ≤ S := by nlinarith
    have hS_lt : S < 3 * (a : ℝ) - 6 := by nlinarith
    let s : ℝ := μ - mu12 (a : ℝ)
    have hs_pos : 0 < s := sub_pos.mpr hmu12
    have hμ_eq : μ = (a + 2 + S) / 2 + s := by simp only [s, mu12_def]; ring
    have hid :
        3 * μ ^ 2 - (3 * (a : ℝ) + 7) * μ + (5 * a - 2) =
          3 * s ^ 2 + (3 * S - 1) * s + (3 * a - 6 - S) / 2 := by
      rw [hμ_eq]
      linear_combination (3 / 4 : ℝ) * hS_sq
    rw [hid]
    nlinarith
  have hμ_gt : (a : ℝ) + 1 < μ := add_one_lt_adjSpectralRadius_sq_gammaThreePathTree a (a - 4) a
  have hcast : (n : ℝ) = 3 * (a : ℝ) + 3 := by exact_mod_cast (rfl : n = 3 * a + 3)
  have hdiff_neg : f1Poly a n μ - f3Poly a n μ < 0 := by
    have hsub := f1Poly_sub_f3Poly_three_mul_add_three (a : ℝ) μ
    rw [← hcast] at hsub
    rw [hsub]
    exact mul_neg_of_neg_of_pos (by linarith) hquad_pos
  have hf3_pos : 0 < f3Poly a n μ := by linarith
  have hmu32 : mu32 (a : ℝ) < μ := (mu32_lt_add_one (by linarith)).trans hμ_gt
  have hnat3 : 2 * a + (a - 2) + 5 = n := by omega
  have hsq : (gammaThreePathTree (a - 1) (a - 2) (a - 1)).adjSpectralRadius ^ 2 < μ := by
    rw [← hnat3] at hf3_pos
    exact (f3Poly_pos_iff_adjSpectralRadius_sq_lt (by omega : 2 ≤ a) hmu32).mp hf3_pos
  exact adjSpectralRadius_lt_of_sq_lt hsq

/-- For `3 ≤ a` and `n = 3a + 4`, `ρ(G₂(a, a - 3, a)) < ρ(G₂(a - 1, a - 1, a - 1))`. -/
theorem adjSpectralRadius_symm_lt_prev_of_eq_three_mul_add_four {a : ℕ} (ha : 3 ≤ a) :
    (gammaThreePathTree a (a - 3) a).adjSpectralRadius <
      (gammaThreePathTree (a - 1) (a - 1) (a - 1)).adjSpectralRadius := by
  let n : ℕ := 3 * a + 4
  let μ := (gammaThreePathTree a (a - 3) a).adjSpectralRadius ^ 2
  have ha3 : (3 : ℝ) ≤ a := by exact_mod_cast ha
  let S₁ : ℝ := Real.sqrt ((a : ℝ) ^ 2 - 4 * a + 20)
  have hS1_sq : S₁ ^ 2 = (a : ℝ) ^ 2 - 4 * a + 20 := Real.sq_sqrt (by nlinarith)
  have hS1_pos : 0 < S₁ := Real.sqrt_pos.mpr (by nlinarith)
  let μbar : ℝ := (a + 4 + S₁) / 2
  have hmu_lt : mu12 (a : ℝ) < μbar := by
    let S₂ : ℝ := Real.sqrt ((a : ℝ) ^ 2 + 4)
    have hS2_sq : S₂ ^ 2 = (a : ℝ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
    have hS1_gt : (a : ℝ) - 5 < S₁ := by nlinarith
    have hcmp : S₂ < 2 + S₁ := by nlinarith [Real.sqrt_nonneg ((a : ℝ) ^ 2 + 4)]
    simp only [mu12_def, μbar]
    change (a + 2 + S₂) / 2 < (a + 4 + S₁) / 2
    linarith
  have hf1_at_mubar : 0 < f1Poly a (3 * (a : ℝ) + 4) μbar := by
    let cs : ℝ := 2 * (a : ℝ) ^ 2 - 16 * a + 87 / 2
    let c0 : ℝ := 2 * (a : ℝ) ^ 3 - 20 * a ^ 2 + 183 / 2 * a - 195
    have hquad_zero : μbar ^ 2 - (a + 4) * μbar + (3 * a - 1) = 0 := by
      dsimp only [μbar]
      linear_combination (1 / 4 : ℝ) * hS1_sq
    have hpoly : f1Poly a (3 * (a : ℝ) + 4) μbar = cs * S₁ - c0 := by
      simp only [f1Poly_apply, q1Poly_apply, c1Poly_apply, cs, c0]
      linear_combination
        ((a : ℝ) ^ 2 - 8 * a + μbar ^ 3 + μbar ^ 2 * (1 - 2 * a) +
            μbar * (a ^ 2 - 2 * a + 3) + 21) * hquad_zero
    rw [hpoly]
    have hcs_pos : 0 < cs := by
      dsimp [cs]
      linarith [sq_nonneg ((a : ℝ) - 4)]
    rcases le_or_gt c0 0 with hc0 | hc0
    · linarith [mul_pos hcs_pos hS1_pos]
    · have hsq_diff :
          (cs * S₁) ^ 2 - c0 ^ 2 = 4 * (6 * (a : ℝ) - 5) * (2 * a ^ 2 - 3 * a + 9) := by
        dsimp [cs, c0]
        linear_combination (2 * (a : ℝ) ^ 2 - 16 * a + 87 / 2) ^ 2 * hS1_sq
      have hpos : 0 < 4 * (6 * (a : ℝ) - 5) * (2 * a ^ 2 - 3 * a + 9) :=
        mul_pos (by linarith) (by nlinarith)
      nlinarith [mul_nonneg hcs_pos.le hS1_pos.le]
  have hnat1 : 2 * a + (a - 3) + 7 = n := by omega
  have hcast : (n : ℝ) = 3 * (a : ℝ) + 4 := by exact_mod_cast (rfl : n = 3 * a + 4)
  have hμ_lt_mubar : μ < μbar := by
    rw [← hcast, ← hnat1] at hf1_at_mubar
    exact (f1Poly_pos_iff_adjSpectralRadius_sq_lt (by omega : 9 ≤ 2 * a + (a - 3) + 7)
      hmu_lt).mp hf1_at_mubar
  have hμ_gt : (a : ℝ) + 1 < μ := add_one_lt_adjSpectralRadius_sq_gammaThreePathTree a (a - 3) a
  have hquad_neg : μ ^ 2 - (a + 4) * μ + (3 * a - 1) < 0 := by
    have hfac :
        μ ^ 2 - (a + 4) * μ + (3 * a - 1) = (μ - (a + 4 - S₁) / 2) * (μ - μbar) := by
      dsimp only [μbar]
      linear_combination (1 / 4 : ℝ) * hS1_sq
    rw [hfac]
    have hlo : (a + 4 - S₁) / 2 < μ := by linarith
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hlo) (sub_neg.mpr hμ_lt_mubar)
  have hf1_zero : f1Poly a n μ = 0 := by
    rw [← g2Poly_symm_eq_f1Poly hnat1 μ]
    exact g2Poly_adjSpectralRadius_sq_eq_zero a (a - 3) a
  have hf3_neg : f3Poly a n μ < 0 := by
    have hsub := f1Poly_sub_f3Poly_three_mul_add_four (a : ℝ) μ
    rw [← hcast] at hsub
    have hdiff_pos : 0 < f1Poly a n μ - f3Poly a n μ := by
      rw [hsub]
      exact mul_pos_of_neg_of_neg (by linarith) hquad_neg
    linarith
  have hmu32 : mu32 (a : ℝ) < μ := (mu32_lt_add_one (by linarith)).trans hμ_gt
  have hnat3 : 2 * a + (a - 1) + 5 = n := by omega
  have hsq : μ < (gammaThreePathTree (a - 1) (a - 1) (a - 1)).adjSpectralRadius ^ 2 := by
    rw [← hnat3] at hf3_neg
    exact (f3Poly_neg_iff_lt_adjSpectralRadius_sq (by omega : 2 ≤ a) hmu32).mp hf3_neg
  exact adjSpectralRadius_lt_of_sq_lt hsq

/-- For `2 ≤ a` and `3a + 5 ≤ n`, moving one leaf per wing inward strictly decreases the spectral
radius: `ρ(G₂(a, n - 2a - 7, a)) < ρ(G₂(a - 1, n - 2a - 5, a - 1))`. -/
theorem adjSpectralRadius_symm_lt_prev_of_three_mul_add_five_le {a n : ℕ} (ha : 2 ≤ a)
    (hn : 3 * a + 5 ≤ n) :
    (gammaThreePathTree a (n - 2 * a - 7) a).adjSpectralRadius <
      (gammaThreePathTree (a - 1) (n - 2 * a - 5) (a - 1)).adjSpectralRadius := by
  let b₁ := n - 2 * a - 7
  let b₃ := n - 2 * a - 5
  let μ := (gammaThreePathTree a b₁ a).adjSpectralRadius ^ 2
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hn_lo : 3 * (a : ℝ) + 5 ≤ n := by exact_mod_cast hn
  have hμ_gt : (a : ℝ) + 1 < μ := add_one_lt_adjSpectralRadius_sq_gammaThreePathTree a b₁ a
  have hnat1 : 2 * a + b₁ + 7 = n := by omega
  have hf1_zero : f1Poly a n μ = 0 := by
    rw [← g2Poly_symm_eq_f1Poly hnat1 μ]
    exact g2Poly_adjSpectralRadius_sq_eq_zero a b₁ a
  have hdiff_pos : 0 < f1Poly a n μ - f3Poly a n μ := by
    rw [f1Poly_sub_f3Poly_eq_of_ge]
    have ht : 0 < μ - (a + 1) := sub_pos.mpr hμ_gt
    have hA : 0 < (a : ℝ) + 2 + (μ - (a + 1)) ^ 2 + (a + 3) * (μ - (a + 1)) := by
      nlinarith
    have hB :
        0 ≤ 2 * (a : ℝ) * (μ - (a + 1)) + 2 * (μ - (a + 1)) ^ 2 + (μ - (a + 1)) + a - 2 := by
      nlinarith
    have hprod : 0 ≤ ((n : ℝ) - (3 * a + 5)) *
        (2 * a * (μ - (a + 1)) + 2 * (μ - (a + 1)) ^ 2 + (μ - (a + 1)) + a - 2) :=
      mul_nonneg (by linarith) hB
    exact mul_pos (by linarith) (by linarith)
  have hf3_neg : f3Poly a n μ < 0 := by linarith
  have hmu32 : mu32 (a : ℝ) < μ := (mu32_lt_add_one haR).trans hμ_gt
  have hnat3 : 2 * a + b₃ + 5 = n := by omega
  have hsq : μ < (gammaThreePathTree (a - 1) b₃ (a - 1)).adjSpectralRadius ^ 2 := by
    rw [← hnat3] at hf3_neg
    exact (f3Poly_neg_iff_lt_adjSpectralRadius_sq ha hmu32).mp hf3_neg
  exact adjSpectralRadius_lt_of_sq_lt hsq

end Theorem43Unimodality

/-! ### 4. Global Minimizer Among Symmetric Trees $G_2(a, n - 2a - 7, a)$ -/

section GlobalMinimizer

/-- Optimal wing-leaf count `a` minimizing the adjacency spectral radius among symmetric trees
`G₂(a, n - 2a - 7, a)` for `n ≥ 11`: `n / 3 - 2` when `3 ∣ n`, and `n / 3 - 1` otherwise. -/
@[expose] def gammaThreeMinA (n : ℕ) : ℕ :=
  if n % 3 = 0 then n / 3 - 2 else n / 3 - 1

/-- Definitional expansion of `gammaThreeMinA`. -/
theorem gammaThreeMinA_def (n : ℕ) :
    gammaThreeMinA n = if n % 3 = 0 then n / 3 - 2 else n / 3 - 1 := rfl

/-- Evaluation simplification for `gammaThreeMinA`. -/
@[simp, grind =]
theorem gammaThreeMinA_apply (n : ℕ) :
    gammaThreeMinA n = if n % 3 = 0 then n / 3 - 2 else n / 3 - 1 := rfl

/-- For `11 ≤ n`, the optimal wing parameter `gammaThreeMinA n` satisfies `2 ≤ gammaThreeMinA n`,
in particular `1 ≤ gammaThreeMinA n`. -/
theorem one_le_gammaThreeMinA {n : ℕ} (hn : 11 ≤ n) : 1 ≤ gammaThreeMinA n := by
  simp only [gammaThreeMinA_apply]
  split_ifs <;> omega

/-- For `11 ≤ n`, `2 * gammaThreeMinA n + 7 ≤ n`, so `G₂(a₀, n - 2a₀ - 7, a₀)` has `n` vertices. -/
theorem two_mul_gammaThreeMinA_add_seven_le {n : ℕ} (hn : 11 ≤ n) :
    2 * gammaThreeMinA n + 7 ≤ n := by
  simp only [gammaThreeMinA_apply]
  split_ifs <;> omega

private lemma step_down_symm {n a : ℕ} (hn : 11 ≤ n) (ha2 : 2 ≤ a) (ha0 : a ≤ gammaThreeMinA n) :
    (gammaThreePathTree a (n - 2 * a - 7) a).adjSpectralRadius <
      (gammaThreePathTree (a - 1) (n - 2 * a - 5) (a - 1)).adjSpectralRadius := by
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have ha_hi : a ≤ n / 3 - 2 := by simpa [gammaThreeMinA_apply, h0] using ha0
    exact adjSpectralRadius_symm_lt_prev_of_three_mul_add_five_le ha2 (by omega)
  · have ha_hi : a ≤ n / 3 - 1 := by simpa [gammaThreeMinA_apply, h1] using ha0
    by_cases heq : a = n / 3 - 1
    · have ha3 : 3 ≤ a := by omega
      have hn_eq : n = 3 * a + 4 := by omega
      subst hn_eq
      have hb1 : 3 * a + 4 - 2 * a - 7 = a - 3 := by omega
      have hb3 : 3 * a + 4 - 2 * a - 5 = a - 1 := by omega
      rw [hb1, hb3]
      exact adjSpectralRadius_symm_lt_prev_of_eq_three_mul_add_four ha3
    · exact adjSpectralRadius_symm_lt_prev_of_three_mul_add_five_le ha2 (by omega)
  · have ha_hi : a ≤ n / 3 - 1 := by simpa [gammaThreeMinA_apply, h2] using ha0
    exact adjSpectralRadius_symm_lt_prev_of_three_mul_add_five_le ha2 (by omega)

private lemma step_up_symm {n a : ℕ} (hn : 11 ≤ n) (ha0 : gammaThreeMinA n < a)
    (hba : 2 * a + 7 ≤ n) :
    (gammaThreePathTree (a - 1) (n - 2 * a - 5) (a - 1)).adjSpectralRadius <
      (gammaThreePathTree a (n - 2 * a - 7) a).adjSpectralRadius := by
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have ha_lo : n / 3 - 2 < a := by simpa [gammaThreeMinA_apply, h0] using ha0
    by_cases heq : a = n / 3 - 1
    · have ha4 : 4 ≤ a := by omega
      have hn_eq : n = 3 * a + 3 := by omega
      subst hn_eq
      have hb1 : 3 * a + 3 - 2 * a - 7 = a - 4 := by omega
      have hb3 : 3 * a + 3 - 2 * a - 5 = a - 2 := by omega
      rw [hb1, hb3]
      exact adjSpectralRadius_symm_prev_lt_of_eq_three_mul_add_three ha4
    · have ha5 : 5 ≤ a := by omega
      have hhi : n ≤ 3 * a + 2 := by omega
      exact adjSpectralRadius_symm_prev_lt_of_le_three_mul_add_two ha5 hba hhi
  · have ha_lo : n / 3 - 1 < a := by simpa [gammaThreeMinA_apply, h1] using ha0
    have ha5 : 5 ≤ a := by omega
    have hhi : n ≤ 3 * a + 2 := by omega
    exact adjSpectralRadius_symm_prev_lt_of_le_three_mul_add_two ha5 hba hhi
  · have ha_lo : n / 3 - 1 < a := by simpa [gammaThreeMinA_apply, h2] using ha0
    have ha5 : 5 ≤ a := by omega
    have hhi : n ≤ 3 * a + 2 := by omega
    exact adjSpectralRadius_symm_prev_lt_of_le_three_mul_add_two ha5 hba hhi

private lemma symm_lt_of_sub {n d : ℕ} (hn : 11 ≤ n) (hd : 1 ≤ d)
    (hda : d < gammaThreeMinA n) :
    (gammaThreePathTree (gammaThreeMinA n) (n - 2 * gammaThreeMinA n - 7)
        (gammaThreeMinA n)).adjSpectralRadius <
      (gammaThreePathTree (gammaThreeMinA n - d) (n - 2 * (gammaThreeMinA n - d) - 7)
        (gammaThreeMinA n - d)).adjSpectralRadius := by
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      have ha0_ge2 : 2 ≤ gammaThreeMinA n := by
        simp only [gammaThreeMinA_apply]; split_ifs <;> omega
      have hstep := step_down_symm hn ha0_ge2 le_rfl
      have hnat : n - 2 * gammaThreeMinA n - 5 = n - 2 * (gammaThreeMinA n - 1) - 7 := by omega
      rw [hnat] at hstep
      exact hstep
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have ih' := ih hk1 (by omega)
      have ha_ge2 : 2 ≤ gammaThreeMinA n - k := by omega
      have hstep := step_down_symm hn ha_ge2 (Nat.sub_le _ _)
      have hsub1 : gammaThreeMinA n - k - 1 = gammaThreeMinA n - (k + 1) := by omega
      have hnat :
          n - 2 * (gammaThreeMinA n - k) - 5 = n - 2 * (gammaThreeMinA n - (k + 1)) - 7 := by
        omega
      rw [hsub1, hnat] at hstep
      exact ih'.trans hstep

private lemma symm_lt_of_add {n d : ℕ} (hn : 11 ≤ n) (hd : 1 ≤ d)
    (hba : 2 * (gammaThreeMinA n + d) + 7 ≤ n) :
    (gammaThreePathTree (gammaThreeMinA n) (n - 2 * gammaThreeMinA n - 7)
        (gammaThreeMinA n)).adjSpectralRadius <
      (gammaThreePathTree (gammaThreeMinA n + d) (n - 2 * (gammaThreeMinA n + d) - 7)
        (gammaThreeMinA n + d)).adjSpectralRadius := by
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      have hstep := step_up_symm hn (by omega : gammaThreeMinA n < gammaThreeMinA n + 1) hba
      have hsub1 : gammaThreeMinA n + 1 - 1 = gammaThreeMinA n := by omega
      have hnat : n - 2 * (gammaThreeMinA n + 1) - 5 = n - 2 * gammaThreeMinA n - 7 := by omega
      rw [hsub1, hnat] at hstep
      exact hstep
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have ih' := ih hk1 (by omega)
      have hstep := step_up_symm hn (by omega : gammaThreeMinA n < gammaThreeMinA n + (k + 1)) hba
      have hsub1 : gammaThreeMinA n + (k + 1) - 1 = gammaThreeMinA n + k := by omega
      have hnat :
          n - 2 * (gammaThreeMinA n + (k + 1)) - 5 = n - 2 * (gammaThreeMinA n + k) - 7 := by
        omega
      rw [hsub1, hnat] at hstep
      exact ih'.trans hstep

/-- Strict minimality among symmetric `G₂(a, n - 2a - 7, a)`: for `n ≥ 11`, `1 ≤ a`,
`2 * a + 7 ≤ n`, and `a ≠ gammaThreeMinA n`, `G₂(gammaThreeMinA n, n - 2a₀ - 7, gammaThreeMinA n)`
has strictly smaller adjacency spectral radius than `G₂(a, n - 2a - 7, a)`. -/
theorem adjSpectralRadius_gammaThreeMin_lt {n a : ℕ} (hn : 11 ≤ n) (ha : 1 ≤ a)
    (hba : 2 * a + 7 ≤ n) (hne : a ≠ gammaThreeMinA n) :
    (gammaThreePathTree (gammaThreeMinA n) (n - 2 * gammaThreeMinA n - 7)
        (gammaThreeMinA n)).adjSpectralRadius <
      (gammaThreePathTree a (n - 2 * a - 7) a).adjSpectralRadius := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let d := gammaThreeMinA n - a
    have heq : gammaThreeMinA n - d = a := by omega
    have h := symm_lt_of_sub hn (by omega : 1 ≤ d) (by omega : d < gammaThreeMinA n)
    rwa [heq] at h
  · let d := a - gammaThreeMinA n
    have heq : gammaThreeMinA n + d = a := by omega
    have h := symm_lt_of_add hn (by omega : 1 ≤ d) (by omega : 2 * (gammaThreeMinA n + d) + 7 ≤ n)
    rwa [heq] at h

/-- Minimality among symmetric `G₂(a, n - 2a - 7, a)`: for `n ≥ 11`, `1 ≤ a`, and
`2 * a + 7 ≤ n`, `G₂(gammaThreeMinA n, n - 2a₀ - 7, gammaThreeMinA n)` minimizes the adjacency
spectral radius among all symmetric `G₂(a, n - 2a - 7, a)`. -/
theorem adjSpectralRadius_gammaThreeMin_le {n a : ℕ} (hn : 11 ≤ n) (ha : 1 ≤ a)
    (hba : 2 * a + 7 ≤ n) :
    (gammaThreePathTree (gammaThreeMinA n) (n - 2 * gammaThreeMinA n - 7)
        (gammaThreeMinA n)).adjSpectralRadius ≤
      (gammaThreePathTree a (n - 2 * a - 7) a).adjSpectralRadius := by
  by_cases heq : a = gammaThreeMinA n
  · subst heq; exact le_rfl
  · exact (adjSpectralRadius_gammaThreeMin_lt hn ha hba heq).le

end GlobalMinimizer

end Papers.arxiv_2212_01017
