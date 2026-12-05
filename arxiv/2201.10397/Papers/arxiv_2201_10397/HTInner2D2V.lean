module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jing-Mei Qiu, "A conservative low
   rank tensor method for the Vlasov dynamics", arXiv:2201.10397,
   https://arxiv.org/abs/2201.10397, DOI: https://doi.org/10.1137/22m1473960. Original paper
   copyright (c) 2022 Wei Guo, Jing-Mei Qiu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.Rank
public import Papers.arxiv_2201_10397.Discrete1D1V
public import Papers.arxiv_2201_10397.HTFormatDefs

import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator

/-!
# 4D HT Tucker Bridge, Unfolding Ranks, and 2D Velocity Inner Products

Tucker decomposition conversion (`HTTensor4D.toTuckerDecomp`), bipartition and mode unfolding rank
bounds (`rank_bipartitionUnfold_htTensor4D_le`, `rank_modeUnfold_htTensor4D_le`), 2D discrete
velocity inner products (`discWeightedInner2D`, `discInner2D`), and 2D2V macroscopic moments
(`discRho2D`, `discJ1_2D`, `discJ2_2D`, `discKappa2D`, `discSigma11_2D`, `discSigma12_2D`,
`discSigma22_2D`) (`algorithm.tex`, Section 4.1–4.2).

## Main declarations

- **Tucker conversion & rank bounds**: `HTTensor4D.toTuckerDecomp`,
  `HTTensor4D.toTuckerDecomp_eval_eq`, `rank_bipartitionUnfold_htTensor4D_le`,
  `rank_modeUnfold_htTensor4D_le`.
- **2D velocity inner products**: `discWeightedInner2D`, `discInner2D`,
  `discWeightedInner2D_div_left`, `discWeightedInner2D_eq_discInner2D_mul`,
  `discWeightedInner2D_sep`, `discInner2D_sep`.
- **2D2V macroscopic moments**: `discRho2D`, `discJ1_2D`, `discJ2_2D`, `discKappa2D`,
  `discSigma11_2D`, `discSigma12_2D`, `discSigma22_2D`, `discSigma11_add_discSigma22_eq`.

## Source correspondence

- `algorithm.tex`:
  - Section 4.1: `HTTensor4D.toTuckerDecomp`, `HTTensor4D.toTuckerDecomp_eval_eq`,
    `rank_bipartitionUnfold_htTensor4D_le`, `rank_modeUnfold_htTensor4D_le`.
  - `\label{eq: 2d2v_inner_w}`, `\label{eq: 2d2v_inner}`, Section 4.2: `discWeightedInner2D`,
    `discInner2D`, `discRho2D`, `discJ1_2D`, `discJ2_2D`, `discKappa2D`, `discSigma11_2D`,
    `discSigma12_2D`, `discSigma22_2D`.

## Source Notes

- Builds on the pointwise weight convention in `Discrete1D1V` (`Source Note 3`).
-/

@[expose] public section

namespace Papers.arxiv_2201_10397

open scoped Matrix

/-! ### 1. Tucker Decomposition Bridge and Unfolding Rank Bounds -/

section TuckerAndRanks

variable {N1 N2 N3 N4 r1 r2 r3 r4 r12 r34 : ℕ}

private def fin4ShapeEquiv (a1 a2 a3 a4 : ℕ) :
    ((k : Fin 4) → Fin (shape4D a1 a2 a3 a4 k)) ≃ Fin a1 × Fin a2 × Fin a3 × Fin a4 where
  toFun x := (x 0, x 1, x 2, x 3)
  invFun p := idx4D p.1 p.2.1 p.2.2.1 p.2.2.2
  left_inv x := funext fun k ↦ by fin_cases k <;> rfl
  right_inv p := by rcases p with ⟨a, b, c, d⟩; rfl

/-- Conversion of an `HTTensor4D` to a canonical order-4 `Matrix.TuckerDecomp`. -/
def HTTensor4D.toTuckerDecomp (H : HTTensor4D N1 N2 N3 N4 r1 r2 r3 r4 r12 r34) :
    Matrix.TuckerDecomp 4 (shape4D N1 N2 N3 N4) (shape4D r1 r2 r3 r4) ℝ where
  core idx := ∑ l12 : Fin r12, ∑ l34 : Fin r34,
    H.B1234 l12 l34 * H.B12 (idx 0) (idx 1) l12 * H.B34 (idx 2) (idx 3) l34
  factors | 0 => H.U1 | 1 => H.U2 | 2 => H.U3 | 3 => H.U4

/-- Evaluating `H.toTuckerDecomp` equals `H.eval`. -/
theorem HTTensor4D.toTuckerDecomp_eval_eq (H : HTTensor4D N1 N2 N3 N4 r1 r2 r3 r4 r12 r34) :
    H.toTuckerDecomp.eval = H.eval := by
  ext x; rw [Matrix.TuckerDecomp.eval_apply, HTTensor4D.eval_apply]
  rw [show (∑ idx : (k : Fin 4) → Fin (shape4D r1 r2 r3 r4 k),
      (∏ k : Fin 4, H.toTuckerDecomp.factors k (x k) (idx k)) * H.toTuckerDecomp.core idx) =
      ∑ p : Fin r1 × Fin r2 × Fin r3 × Fin r4, ∑ q : Fin r12 × Fin r34,
        (H.U1 (x 0) p.1 * H.U2 (x 1) p.2.1 * H.U3 (x 2) p.2.2.1 * H.U4 (x 3) p.2.2.2) *
          (H.B1234 q.1 q.2 * H.B12 p.1 p.2.1 q.1 * H.B34 p.2.2.1 p.2.2.2 q.2) from
    Fintype.sum_equiv (fin4ShapeEquiv r1 r2 r3 r4) _ _ fun idx ↦ by
      simp [Fin.prod_univ_four, HTTensor4D.toTuckerDecomp, fin4ShapeEquiv, Fintype.sum_prod_type,
        Finset.mul_sum],
    Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l12 _ ↦ Finset.sum_congr rfl fun l34 _ ↦ ?_
  rw [HTTensor4D.node12Frame_apply, HTTensor4D.node34Frame_apply]
  simp only [Fintype.sum_prod_type]; simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Bipartition unfolding `{(1,2), (3,4)}` rank bound for `HTTensor4D.eval`. -/
theorem rank_bipartitionUnfold_htTensor4D_le (H : HTTensor4D N1 N2 N3 N4 r1 r2 r3 r4 r12 r34) :
    (Matrix.bipartitionUnfold (fun k : Fin 4 ↦ k.1 < 2) H.eval).rank ≤ min r12 r34 := by
  let P12 : Matrix ((j : {j : Fin 4 // j.1 < 2}) → Fin (shape4D N1 N2 N3 N4 j)) (Fin r12) ℝ :=
    Matrix.of fun i1 l12 ↦ H.node12Frame l12 (i1 ⟨0, by decide⟩) (i1 ⟨1, by decide⟩)
  let P34 : Matrix (Fin r34) ((j : {j : Fin 4 // ¬ j.1 < 2}) → Fin (shape4D N1 N2 N3 N4 j)) ℝ :=
    Matrix.of fun l34 i2 ↦ H.node34Frame l34 (i2 ⟨2, by decide⟩) (i2 ⟨3, by decide⟩)
  rw [show Matrix.bipartitionUnfold (fun k : Fin 4 ↦ k.1 < 2) H.eval = P12 * H.B1234 * P34 by
    ext i1 i2; rw [Matrix.bipartitionUnfold_apply, HTTensor4D.eval_apply]
    simp only [show (0 : Fin 4).1 < 2 by decide, show (1 : Fin 4).1 < 2 by decide,
      show ¬ (2 : Fin 4).1 < 2 by decide, show ¬ (3 : Fin 4).1 < 2 by decide, ↓reduceDIte,
      Matrix.mul_apply, P12, P34, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring, le_min_iff]
  exact ⟨((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left P12 H.B1234)).trans
      (by simpa using P12.rank_le_card_width),
    (Matrix.rank_mul_le_right _ P34).trans (by simpa using P34.rank_le_card_height)⟩

/-- Mode-`k` unfolding rank bound for `HTTensor4D.eval`. -/
theorem rank_modeUnfold_htTensor4D_le (H : HTTensor4D N1 N2 N3 N4 r1 r2 r3 r4 r12 r34)
    (k : Fin 4) : (Matrix.modeUnfold k H.eval).rank ≤ shape4D r1 r2 r3 r4 k := by
  rw [← H.toTuckerDecomp_eval_eq, Matrix.TuckerDecomp.eval_def,
    Matrix.modeUnfold_multilinearContract]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans
    (by simpa using (H.toTuckerDecomp.factors k).rank_le_card_width))

end TuckerAndRanks

/-! ### 2. 2D Velocity Inner Products and Macroscopic 2D2V Moments -/

section InnerProducts2D

section Inner2D

variable {ιv₁ ιv₂ : Type*} [Fintype ιv₁] [Fintype ιv₂]

/-- Weighted 2D discrete $l^2_{\mathbf{w}}$ inner product (`\label{eq: 2d2v_inner_w}`). -/
def discWeightedInner2D (hv1 hv2 : ℝ) (w1 : ιv₁ → ℝ) (w2 : ιv₂ → ℝ)
    (f g : ιv₁ → ιv₂ → ℝ) : ℝ :=
  hv1 * hv2 * ∑ j1 : ιv₁, ∑ j2 : ιv₂, f j1 j2 * g j1 j2 * (w1 j1 * w2 j2)

section WeightedOps
variable (hv1 hv2 : ℝ) (w1 : ιv₁ → ℝ) (w2 : ιv₂ → ℝ)
theorem discWeightedInner2D_def (f g : ιv₁ → ιv₂ → ℝ) :
    discWeightedInner2D hv1 hv2 w1 w2 f g =
      hv1 * hv2 * ∑ j1 : ιv₁, ∑ j2 : ιv₂, f j1 j2 * g j1 j2 * (w1 j1 * w2 j2) := rfl
theorem discWeightedInner2D_comm (f g : ιv₁ → ιv₂ → ℝ) :
    discWeightedInner2D hv1 hv2 w1 w2 f g = discWeightedInner2D hv1 hv2 w1 w2 g f := by
  simp only [discWeightedInner2D_def]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] theorem discWeightedInner2D_zero_left (g : ιv₁ → ιv₂ → ℝ) :
    discWeightedInner2D hv1 hv2 w1 w2 0 g = 0 := by simp [discWeightedInner2D_def]
@[simp, grind =] theorem discWeightedInner2D_zero_right (f : ιv₁ → ιv₂ → ℝ) :
    discWeightedInner2D hv1 hv2 w1 w2 f 0 = 0 := by simp [discWeightedInner2D_def]
theorem discWeightedInner2D_add_left (f₁ f₂ g : ιv₁ → ιv₂ → ℝ) :
    discWeightedInner2D hv1 hv2 w1 w2 (f₁ + f₂) g =
      discWeightedInner2D hv1 hv2 w1 w2 f₁ g + discWeightedInner2D hv1 hv2 w1 w2 f₂ g := by
  simp only [discWeightedInner2D_def, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
theorem discWeightedInner2D_add_right (f g₁ g₂ : ιv₁ → ιv₂ → ℝ) :
    discWeightedInner2D hv1 hv2 w1 w2 f (g₁ + g₂) =
      discWeightedInner2D hv1 hv2 w1 w2 f g₁ + discWeightedInner2D hv1 hv2 w1 w2 f g₂ := by
  simp only [discWeightedInner2D_def, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
theorem discWeightedInner2D_sub_left (f₁ f₂ g : ιv₁ → ιv₂ → ℝ) :
    discWeightedInner2D hv1 hv2 w1 w2 (f₁ - f₂) g =
      discWeightedInner2D hv1 hv2 w1 w2 f₁ g - discWeightedInner2D hv1 hv2 w1 w2 f₂ g := by
  simp only [discWeightedInner2D_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
theorem discWeightedInner2D_sub_right (f g₁ g₂ : ιv₁ → ιv₂ → ℝ) :
    discWeightedInner2D hv1 hv2 w1 w2 f (g₁ - g₂) =
      discWeightedInner2D hv1 hv2 w1 w2 f g₁ - discWeightedInner2D hv1 hv2 w1 w2 f g₂ := by
  simp only [discWeightedInner2D_def, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
theorem discWeightedInner2D_smul_left (c : ℝ) (f g : ιv₁ → ιv₂ → ℝ) :
    discWeightedInner2D hv1 hv2 w1 w2 (c • f) g = c * discWeightedInner2D hv1 hv2 w1 w2 f g := by
  simp only [discWeightedInner2D_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring
theorem discWeightedInner2D_smul_right (c : ℝ) (f g : ιv₁ → ιv₂ → ℝ) :
    discWeightedInner2D hv1 hv2 w1 w2 f (c • g) = c * discWeightedInner2D hv1 hv2 w1 w2 f g := by
  rw [discWeightedInner2D_comm, discWeightedInner2D_smul_left, discWeightedInner2D_comm]
end WeightedOps

theorem discWeightedInner2D_sum_right {ιr : Type*} (s : Finset ιr) (hv1 hv2 : ℝ)
    (w1 : ιv₁ → ℝ) (w2 : ιv₂ → ℝ) (f : ιv₁ → ιv₂ → ℝ) (c : ιr → ℝ) (b : ιr → ιv₁ → ιv₂ → ℝ) :
    discWeightedInner2D hv1 hv2 w1 w2 f (∑ k ∈ s, c k • b k) =
      ∑ k ∈ s, c k * discWeightedInner2D hv1 hv2 w1 w2 f (b k) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => simp [discWeightedInner2D_add_right, discWeightedInner2D_smul_right, ih]
theorem discWeightedInner2D_self_nonneg {hv1 hv2 : ℝ} {w1 : ιv₁ → ℝ} {w2 : ιv₂ → ℝ}
    (h1 : 0 ≤ hv1) (h2 : 0 ≤ hv2) (hw1 : ∀ j1, 0 ≤ w1 j1) (hw2 : ∀ j2, 0 ≤ w2 j2)
    (f : ιv₁ → ιv₂ → ℝ) : 0 ≤ discWeightedInner2D hv1 hv2 w1 w2 f f :=
  mul_nonneg (mul_nonneg h1 h2) (Finset.sum_nonneg fun j1 _ ↦
    Finset.sum_nonneg fun j2 _ ↦ mul_nonneg (mul_self_nonneg _) (mul_nonneg (hw1 j1) (hw2 j2)))
theorem discWeightedInner2D_self_pos {hv1 hv2 : ℝ} {w1 : ιv₁ → ℝ} {w2 : ιv₂ → ℝ}
    (h1 : 0 < hv1) (h2 : 0 < hv2) (hw1 : ∀ j1, 0 < w1 j1) (hw2 : ∀ j2, 0 < w2 j2)
    {f : ιv₁ → ιv₂ → ℝ} (hf : f ≠ 0) : 0 < discWeightedInner2D hv1 hv2 w1 w2 f f := by
  obtain ⟨j1₀, j2₀, hne⟩ : ∃ j1 j2, f j1 j2 ≠ 0 := by
    by_contra! h0; exact hf (funext fun j1 ↦ funext fun j2 ↦ h0 j1 j2)
  exact mul_pos (mul_pos h1 h2) (Finset.sum_pos' (fun j1 _ ↦ Finset.sum_nonneg fun j2 _ ↦
    mul_nonneg (mul_self_nonneg _) (mul_nonneg (hw1 j1).le (hw2 j2).le))
    ⟨j1₀, Finset.mem_univ _, Finset.sum_pos' (fun j2 _ ↦
      mul_nonneg (mul_self_nonneg _) (mul_nonneg (hw1 j1₀).le (hw2 j2).le))
      ⟨j2₀, Finset.mem_univ _, mul_pos (mul_self_pos.mpr hne) (mul_pos (hw1 j1₀) (hw2 j2₀))⟩⟩)

/-- Standard 2D discrete $l^2$ inner product (`\label{eq: 2d2v_inner}`). -/
def discInner2D (hv1 hv2 : ℝ) (f g : ιv₁ → ιv₂ → ℝ) : ℝ :=
  hv1 * hv2 * ∑ j1 : ιv₁, ∑ j2 : ιv₂, f j1 j2 * g j1 j2
section UnweightedOps
variable (hv1 hv2 : ℝ)
theorem discInner2D_def (f g : ιv₁ → ιv₂ → ℝ) :
    discInner2D hv1 hv2 f g = hv1 * hv2 * ∑ j1 : ιv₁, ∑ j2 : ιv₂, f j1 j2 * g j1 j2 := rfl
private lemma discInner2D_eq_w1 (f g : ιv₁ → ιv₂ → ℝ) :
    discInner2D hv1 hv2 f g = discWeightedInner2D hv1 hv2 (fun _ ↦ 1) (fun _ ↦ 1) f g := by
  simp [discInner2D_def, discWeightedInner2D_def]
theorem discInner2D_comm (f g : ιv₁ → ιv₂ → ℝ) :
    discInner2D hv1 hv2 f g = discInner2D hv1 hv2 g f := by
  simp only [discInner2D_eq_w1, discWeightedInner2D_comm]
@[simp, grind =] theorem discInner2D_zero_left (g : ιv₁ → ιv₂ → ℝ) :
    discInner2D hv1 hv2 0 g = 0 := by simp [discInner2D_def]
@[simp, grind =] theorem discInner2D_zero_right (f : ιv₁ → ιv₂ → ℝ) :
    discInner2D hv1 hv2 f 0 = 0 := by simp [discInner2D_def]
theorem discInner2D_add_left (f₁ f₂ g : ιv₁ → ιv₂ → ℝ) :
    discInner2D hv1 hv2 (f₁ + f₂) g = discInner2D hv1 hv2 f₁ g + discInner2D hv1 hv2 f₂ g := by
  simp only [discInner2D_eq_w1, discWeightedInner2D_add_left]
theorem discInner2D_add_right (f g₁ g₂ : ιv₁ → ιv₂ → ℝ) :
    discInner2D hv1 hv2 f (g₁ + g₂) = discInner2D hv1 hv2 f g₁ + discInner2D hv1 hv2 f g₂ := by
  simp only [discInner2D_eq_w1, discWeightedInner2D_add_right]
theorem discInner2D_sub_left (f₁ f₂ g : ιv₁ → ιv₂ → ℝ) :
    discInner2D hv1 hv2 (f₁ - f₂) g = discInner2D hv1 hv2 f₁ g - discInner2D hv1 hv2 f₂ g := by
  simp only [discInner2D_eq_w1, discWeightedInner2D_sub_left]
theorem discInner2D_sub_right (f g₁ g₂ : ιv₁ → ιv₂ → ℝ) :
    discInner2D hv1 hv2 f (g₁ - g₂) = discInner2D hv1 hv2 f g₁ - discInner2D hv1 hv2 f g₂ := by
  simp only [discInner2D_eq_w1, discWeightedInner2D_sub_right]
theorem discInner2D_smul_left (c : ℝ) (f g : ιv₁ → ιv₂ → ℝ) :
    discInner2D hv1 hv2 (c • f) g = c * discInner2D hv1 hv2 f g := by
  simp only [discInner2D_eq_w1, discWeightedInner2D_smul_left]
theorem discInner2D_smul_right (c : ℝ) (f g : ιv₁ → ιv₂ → ℝ) :
    discInner2D hv1 hv2 f (c • g) = c * discInner2D hv1 hv2 f g := by
  simp only [discInner2D_eq_w1, discWeightedInner2D_smul_right]
end UnweightedOps
theorem discInner2D_sum_left {ιr : Type*} (s : Finset ιr) (hv1 hv2 : ℝ)
    (f : ιr → ιv₁ → ιv₂ → ℝ) (g : ιv₁ → ιv₂ → ℝ) :
    discInner2D hv1 hv2 (∑ l ∈ s, f l) g = ∑ l ∈ s, discInner2D hv1 hv2 (f l) g := by
  induction s using Finset.cons_induction with
  | empty => simp | cons _ _ _ ih => simp [discInner2D_add_left, ih]
theorem discInner2D_self_nonneg {hv1 hv2 : ℝ} (h1 : 0 ≤ hv1) (h2 : 0 ≤ hv2)
    (f : ιv₁ → ιv₂ → ℝ) : 0 ≤ discInner2D hv1 hv2 f f :=
  discInner2D_eq_w1 hv1 hv2 f f ▸ discWeightedInner2D_self_nonneg h1 h2 (fun _ ↦ zero_le_one)
    (fun _ ↦ zero_le_one) f

/-- 2D rescaling duality: `⟨f / (w₁ ⊗ w₂), g⟩_w = ⟨f, g⟩` whenever weights never vanish. -/
theorem discWeightedInner2D_div_left (hv1 hv2 : ℝ) {w1 : ιv₁ → ℝ} {w2 : ιv₂ → ℝ}
    (hw1 : ∀ j1, w1 j1 ≠ 0) (hw2 : ∀ j2, w2 j2 ≠ 0) (f g : ιv₁ → ιv₂ → ℝ) :
    discWeightedInner2D hv1 hv2 w1 w2 (fun j1 j2 ↦ f j1 j2 / (w1 j1 * w2 j2)) g =
      discInner2D hv1 hv2 f g := by
  rw [discWeightedInner2D_def, discInner2D_def]; congr 1
  exact Finset.sum_congr rfl fun j1 _ ↦ Finset.sum_congr rfl fun j2 _ ↦ by
    rw [mul_right_comm, div_mul_cancel₀ _ (mul_ne_zero (hw1 j1) (hw2 j2))]

/-- Multiplier conversion: `⟨f, g⟩_w = ⟨(w₁ ⊗ w₂) ⋆ f, g⟩`. -/
theorem discWeightedInner2D_eq_discInner2D_mul (hv1 hv2 : ℝ) (w1 : ιv₁ → ℝ) (w2 : ιv₂ → ℝ)
    (f g : ιv₁ → ιv₂ → ℝ) : discWeightedInner2D hv1 hv2 w1 w2 f g =
      discInner2D hv1 hv2 (fun j1 j2 ↦ w1 j1 * w2 j2 * f j1 j2) g := by
  rw [discWeightedInner2D_def, discInner2D_def]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Separable product factorization for `discWeightedInner2D`. -/
theorem discWeightedInner2D_sep [DecidableEq ιv₁] [DecidableEq ιv₂] (hv1 hv2 : ℝ)
    (w1 : ιv₁ → ℝ) (w2 : ιv₂ → ℝ) (f1 g1 : ιv₁ → ℝ) (f2 g2 : ιv₂ → ℝ) :
    discWeightedInner2D hv1 hv2 w1 w2 (fun j1 j2 ↦ f1 j1 * f2 j2)
        (fun j1 j2 ↦ g1 j1 * g2 j2) =
      discWeightedInner hv1 w1 f1 g1 * discWeightedInner hv2 w2 f2 g2 := by
  rw [discWeightedInner2D_def, discWeightedInner_eq_sum, discWeightedInner_eq_sum,
    show (∑ j1 : ιv₁, ∑ j2 : ιv₂, (f1 j1 * f2 j2) * (g1 j1 * g2 j2) * (w1 j1 * w2 j2)) =
        (∑ j1 : ιv₁, f1 j1 * g1 j1 * w1 j1) * (∑ j2 : ιv₂, f2 j2 * g2 j2 * w2 j2) by
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

/-- Separable product factorization for `discInner2D`:
`⟨f1 ⊗ f2, g1 ⊗ g2⟩ = ⟨f1, g1⟩ * ⟨f2, g2⟩`. -/
theorem discInner2D_sep (hv1 hv2 : ℝ) (f1 g1 : ιv₁ → ℝ) (f2 g2 : ιv₂ → ℝ) :
    discInner2D hv1 hv2 (fun j1 j2 ↦ f1 j1 * f2 j2) (fun j1 j2 ↦ g1 j1 * g2 j2) =
      discInner hv1 f1 g1 * discInner hv2 f2 g2 := by
  classical
  simpa [discInner2D_eq_w1, discWeightedInner_eq_sum, discInner_eq_sum] using
    discWeightedInner2D_sep hv1 hv2 (fun _ ↦ 1) (fun _ ↦ 1) f1 g1 f2 g2

end Inner2D

section Moments2D2V

variable {N1 N2 N3 N4 : ℕ} (hv1 hv2 : ℝ) (v1 : Fin N3 → ℝ) (v2 : Fin N4 → ℝ)

/-- Discrete 2D2V mass density `ρ(i₁, i₂) = ⟨f(i₁, i₂, :, :), 1⟩`. -/
def discRho2D (f : Tensor4D N1 N2 N3 N4) : Fin N1 → Fin N2 → ℝ :=
  fun i1 i2 ↦ discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun _ _ ↦ 1)
@[simp, grind =] theorem discRho2D_apply (f : Tensor4D N1 N2 N3 N4) (i1 : Fin N1) (i2 : Fin N2) :
    discRho2D hv1 hv2 f i1 i2 = discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun _ _ ↦ 1) := rfl

/-- Discrete 2D2V first current density `J₁(i₁, i₂) = ⟨f(i₁, i₂, :, :), v₁ ⊗ 1⟩`. -/
def discJ1_2D (f : Tensor4D N1 N2 N3 N4) : Fin N1 → Fin N2 → ℝ :=
  fun i1 i2 ↦ discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun j1 _ ↦ v1 j1)
@[simp, grind =] theorem discJ1_2D_apply (f : Tensor4D N1 N2 N3 N4) (i1 : Fin N1) (i2 : Fin N2) :
    discJ1_2D hv1 hv2 v1 f i1 i2 =
      discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun j1 _ ↦ v1 j1) := rfl

/-- Discrete 2D2V second current density `J₂(i₁, i₂) = ⟨f(i₁, i₂, :, :), 1 ⊗ v₂⟩`. -/
def discJ2_2D (f : Tensor4D N1 N2 N3 N4) : Fin N1 → Fin N2 → ℝ :=
  fun i1 i2 ↦ discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun _ j2 ↦ v2 j2)
@[simp, grind =] theorem discJ2_2D_apply (f : Tensor4D N1 N2 N3 N4) (i1 : Fin N1) (i2 : Fin N2) :
    discJ2_2D hv1 hv2 v2 f i1 i2 =
      discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun _ j2 ↦ v2 j2) := rfl

/-- Discrete 2D2V kinetic energy density `κ(i₁, i₂) = ⟨f, ½(v₁² ⊗ 1 + 1 ⊗ v₂²)⟩`. -/
noncomputable def discKappa2D (f : Tensor4D N1 N2 N3 N4) : Fin N1 → Fin N2 → ℝ := fun i1 i2 ↦
  discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun j1 j2 ↦ (1 / 2 : ℝ) * ((v1 j1) ^ 2 + (v2 j2) ^ 2))
@[simp, grind =] theorem discKappa2D_apply (f : Tensor4D N1 N2 N3 N4) (i1 : Fin N1) (i2 : Fin N2) :
    discKappa2D hv1 hv2 v1 v2 f i1 i2 = discInner2D hv1 hv2 (velSlice4D f i1 i2)
      (fun j1 j2 ↦ (1 / 2 : ℝ) * ((v1 j1) ^ 2 + (v2 j2) ^ 2)) := rfl

/-- Discrete 2D2V momentum flux `(1, 1)` component `σ₁₁ = ⟨f, v₁² ⊗ 1⟩`. -/
def discSigma11_2D (f : Tensor4D N1 N2 N3 N4) : Fin N1 → Fin N2 → ℝ :=
  fun i1 i2 ↦ discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun j1 _ ↦ (v1 j1) ^ 2)
@[simp, grind =] theorem discSigma11_2D_apply (f : Tensor4D N1 N2 N3 N4)
    (i1 : Fin N1) (i2 : Fin N2) : discSigma11_2D hv1 hv2 v1 f i1 i2 =
      discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun j1 _ ↦ (v1 j1) ^ 2) := rfl

/-- Discrete 2D2V momentum flux `(1, 2)` component `σ₁₂ = ⟨f, v₁ ⊗ v₂⟩`. -/
def discSigma12_2D (f : Tensor4D N1 N2 N3 N4) : Fin N1 → Fin N2 → ℝ :=
  fun i1 i2 ↦ discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun j1 j2 ↦ v1 j1 * v2 j2)
@[simp, grind =] theorem discSigma12_2D_apply (f : Tensor4D N1 N2 N3 N4)
    (i1 : Fin N1) (i2 : Fin N2) : discSigma12_2D hv1 hv2 v1 v2 f i1 i2 =
      discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun j1 j2 ↦ v1 j1 * v2 j2) := rfl

/-- Discrete 2D2V momentum flux `(2, 2)` component `σ₂₂ = ⟨f, 1 ⊗ v₂²⟩`. -/
def discSigma22_2D (f : Tensor4D N1 N2 N3 N4) : Fin N1 → Fin N2 → ℝ :=
  fun i1 i2 ↦ discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun _ j2 ↦ (v2 j2) ^ 2)
@[simp, grind =] theorem discSigma22_2D_apply (f : Tensor4D N1 N2 N3 N4)
    (i1 : Fin N1) (i2 : Fin N2) : discSigma22_2D hv1 hv2 v2 f i1 i2 =
      discInner2D hv1 hv2 (velSlice4D f i1 i2) (fun _ j2 ↦ (v2 j2) ^ 2) := rfl

theorem discSigma11_add_discSigma22_eq (f : Tensor4D N1 N2 N3 N4) (i1 : Fin N1) (i2 : Fin N2) :
    discSigma11_2D hv1 hv2 v1 f i1 i2 + discSigma22_2D hv1 hv2 v2 f i1 i2 =
      2 * discKappa2D hv1 hv2 v1 v2 f i1 i2 := by
  simp only [discSigma11_2D_apply, discSigma22_2D_apply, discKappa2D_apply, ← discInner2D_add_right,
    ← discInner2D_smul_right]
  congr 1; ext; simp

theorem discRho2D_add (f₁ f₂ : Tensor4D N1 N2 N3 N4) : discRho2D hv1 hv2 (f₁ + f₂) =
    discRho2D hv1 hv2 f₁ + discRho2D hv1 hv2 f₂ := by ext; exact discInner2D_add_left _ _ _ _ _
theorem discRho2D_sub (f₁ f₂ : Tensor4D N1 N2 N3 N4) : discRho2D hv1 hv2 (f₁ - f₂) =
    discRho2D hv1 hv2 f₁ - discRho2D hv1 hv2 f₂ := by ext; exact discInner2D_sub_left _ _ _ _ _
theorem discJ1_2D_add (f₁ f₂ : Tensor4D N1 N2 N3 N4) : discJ1_2D hv1 hv2 v1 (f₁ + f₂) =
    discJ1_2D hv1 hv2 v1 f₁ + discJ1_2D hv1 hv2 v1 f₂ := by
  ext; exact discInner2D_add_left _ _ _ _ _
theorem discJ1_2D_sub (f₁ f₂ : Tensor4D N1 N2 N3 N4) : discJ1_2D hv1 hv2 v1 (f₁ - f₂) =
    discJ1_2D hv1 hv2 v1 f₁ - discJ1_2D hv1 hv2 v1 f₂ := by
  ext; exact discInner2D_sub_left _ _ _ _ _
theorem discJ2_2D_add (f₁ f₂ : Tensor4D N1 N2 N3 N4) : discJ2_2D hv1 hv2 v2 (f₁ + f₂) =
    discJ2_2D hv1 hv2 v2 f₁ + discJ2_2D hv1 hv2 v2 f₂ := by
  ext; exact discInner2D_add_left _ _ _ _ _
theorem discJ2_2D_sub (f₁ f₂ : Tensor4D N1 N2 N3 N4) : discJ2_2D hv1 hv2 v2 (f₁ - f₂) =
    discJ2_2D hv1 hv2 v2 f₁ - discJ2_2D hv1 hv2 v2 f₂ := by
  ext; exact discInner2D_sub_left _ _ _ _ _
theorem discKappa2D_add (f₁ f₂ : Tensor4D N1 N2 N3 N4) : discKappa2D hv1 hv2 v1 v2 (f₁ + f₂) =
    discKappa2D hv1 hv2 v1 v2 f₁ + discKappa2D hv1 hv2 v1 v2 f₂ := by
  ext; exact discInner2D_add_left _ _ _ _ _
theorem discKappa2D_sub (f₁ f₂ : Tensor4D N1 N2 N3 N4) : discKappa2D hv1 hv2 v1 v2 (f₁ - f₂) =
    discKappa2D hv1 hv2 v1 v2 f₁ - discKappa2D hv1 hv2 v1 v2 f₂ := by
  ext; exact discInner2D_sub_left _ _ _ _ _
theorem discSigma11_2D_add (f₁ f₂ : Tensor4D N1 N2 N3 N4) : discSigma11_2D hv1 hv2 v1 (f₁ + f₂) =
    discSigma11_2D hv1 hv2 v1 f₁ + discSigma11_2D hv1 hv2 v1 f₂ := by
  ext; exact discInner2D_add_left _ _ _ _ _
theorem discSigma12_2D_add (f₁ f₂ : Tensor4D N1 N2 N3 N4) :
    discSigma12_2D hv1 hv2 v1 v2 (f₁ + f₂) =
      discSigma12_2D hv1 hv2 v1 v2 f₁ + discSigma12_2D hv1 hv2 v1 v2 f₂ := by
  ext; exact discInner2D_add_left _ _ _ _ _
theorem discSigma22_2D_add (f₁ f₂ : Tensor4D N1 N2 N3 N4) : discSigma22_2D hv1 hv2 v2 (f₁ + f₂) =
    discSigma22_2D hv1 hv2 v2 f₁ + discSigma22_2D hv1 hv2 v2 f₂ := by
  ext; exact discInner2D_add_left _ _ _ _ _

end Moments2D2V

end InnerProducts2D

end Papers.arxiv_2201_10397
