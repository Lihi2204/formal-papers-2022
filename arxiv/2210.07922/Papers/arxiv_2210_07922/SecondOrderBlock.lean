module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haosheng Jiang, Jiali Chen, and Chongqi
   Zhang (listed in arXiv metadata as Hao-sheng Jiang, Jia-li Chen, Chong-qi Zhang), "Constructing
   K-optimal designs for different Scheffe models", arXiv:2210.07922v1 (template.tex),
   https://arxiv.org/abs/2210.07922. Original paper copyright (c) 2022 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated, adapted, and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import PaperLib.Statistics.OptimalDesign.KOptimality
public import Papers.arxiv_2210_07922.ScheffeModels

/-!
# Symmetric $\{q, 2\}$-Lattice Designs, Block Information Matrix, and Spectral Bounds

Spectral analysis of the symmetric $\{q, 2\}$-lattice designs for the second-order Scheffé model
from Section 3 (, proof lines 401–432) of Haosheng Jiang, Jiali Chen, and Chongqi
Zhang, *Constructing $K$-optimal designs for different Scheffé models* (`arXiv:2210.07922v1`,
`template.tex`): symmetric $\{q, 2\}$-lattice designs, the exact
block information matrix $M(w)$, the $q = 1$ identity case, orthogonal mean-centered
decomposition, exact extremal eigenvalues $\lambda_{\max}, \lambda_{\min}$, exact condition number
$\kappa_2(M(w))$, unit eigenvectors $u_{\max}, u_{\min}$, and squared-projection formulas in
`scheffe2CrossSum`.

## Main declarations

* `scheffe2OptR1`, `scheffe2OptR2`, `card_pairIdx_cast`, `scheffe2OptR1_pos`, `scheffe2OptR2_pos`,
  `scheffe2OptR1_R2_sum_eq_one`, `scheffe2SymmDesign`, `scheffe2OptimalDesign`.
* `scheffe2M2`, `scheffe2AllOnes`, `scheffe2InfoBlockMatrix`, `infoMatrix_scheffe2SymmDesign`,
  `scheffe2InfoBlockMatrix_one`, `l2CondNumber_scheffe2InfoBlockMatrix_one`.
* `scheffe2Disc`, `scheffe2Disc_eq`, `scheffe2Disc_pos`, `scheffe2LambdaMax`, `scheffe2LambdaMin`,
  `scheffe2LambdaMin_add_scheffe2LambdaMax`, `scheffe2LambdaMin_mul_scheffe2LambdaMax`,
  `scheffe2LambdaMin_pos`.
* `scheffe2UMax`, `scheffe2UMin`, `scheffe2UMax_norm`, `scheffe2UMin_norm`,
  `toEuclideanLin_scheffe2UMax`, `toEuclideanLin_scheffe2UMin`,
  `inner_toEuclideanLin_scheffe2UMax`, `inner_toEuclideanLin_scheffe2UMin`,
  `rayleigh_scheffe2InfoBlockMatrix`, `scheffe2InfoBlockMatrix_posDef`,
  `l2CondNumber_scheffe2InfoBlockMatrix`.
* `scheffe2CrossSum`, `two_mul_scheffe2CrossSum`, `scheffe2CrossSum_nonneg`,
  `scheffe2CrossSum_two_le`, `scheffe2CrossSum_simplexVertex`, `scheffe2CrossSum_simplexMidpoint`,
  `inner_scheffe2UMax_sq`, `inner_scheffe2UMin_sq`.

## Source correspondence

-  (`template.tex` lines 395–405): `scheffe2OptR1`, `scheffe2OptR2`,
  `scheffe2OptR1_pos`, `scheffe2OptR2_pos`, `scheffe2OptR1_R2_sum_eq_one`, `scheffe2SymmDesign`,
  `scheffe2OptimalDesign`.
-  (`template.tex` lines 406–422): `scheffe2M2`, `scheffe2AllOnes`,
  `scheffe2InfoBlockMatrix`, `infoMatrix_scheffe2SymmDesign`, `scheffe2InfoBlockMatrix_one`.
-  (`template.tex` lines 423–432): `scheffe2Disc`, `scheffe2Disc_eq`,
  `scheffe2Disc_pos`, `scheffe2LambdaMax`, `scheffe2LambdaMin`, `scheffe2UMax`, `scheffe2UMin`,
  `rayleigh_scheffe2InfoBlockMatrix`, `scheffe2InfoBlockMatrix_posDef`,
  `l2CondNumber_scheffe2InfoBlockMatrix`, `scheffe2CrossSum`, `inner_scheffe2UMax_sq`,
  `inner_scheffe2UMin_sq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix
open ProbabilityTheory

namespace Papers.arxiv_2210_07922

/-! ### 1. Symmetric $\{q, 2\}$-Lattice Designs and Canonical Optimal Weights -/

section SymmDesign

/-- Canonical optimal vertex weight `(8 q - 7) / (q (16 q - 15))` for the second-order Scheffé
model on `S^{q-1}`. -/
noncomputable def scheffe2OptR1 (q : ℕ) : ℝ :=
  (8 * (q : ℝ) - 7) / ((q : ℝ) * (16 * (q : ℝ) - 15))
theorem scheffe2OptR1_def (q : ℕ) :
    scheffe2OptR1 q = (8 * (q : ℝ) - 7) / ((q : ℝ) * (16 * (q : ℝ) - 15)) := rfl

/-- Canonical optimal edge-midpoint weight `16 / (q (16 q - 15))` for the second-order Scheffé
model on `S^{q-1}`. -/
noncomputable def scheffe2OptR2 (q : ℕ) : ℝ := 16 / ((q : ℝ) * (16 * (q : ℝ) - 15))
theorem scheffe2OptR2_def (q : ℕ) :
    scheffe2OptR2 q = 16 / ((q : ℝ) * (16 * (q : ℝ) - 15)) := rfl

/-- Real cast of the number of strict pairs `Fintype.card (PairIdx q) = q * (q - 1) / 2`. -/
theorem card_pairIdx_cast (q : ℕ) :
    (Fintype.card (PairIdx q) : ℝ) = (q : ℝ) * ((q : ℝ) - 1) / 2 := by
  have h2 : 2 * Fintype.card (PairIdx q) = q * (q - 1) := by
    rw [card_pairIdx]; cases q with
    | zero => rfl
    | succ n =>
      simp only [Nat.add_sub_cancel]
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn
      · exact Nat.mul_div_cancel' (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hn) _)
      · exact Nat.mul_div_cancel' (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero (by omega)) _)
  cases q with
  | zero => simp
  | succ n =>
    have h2R : (2 : ℝ) * (Fintype.card (PairIdx (n + 1)) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) := by
      rw [show (((n + 1 : ℕ) : ℝ) - 1) = (n : ℝ) by push_cast; ring]
      simpa using congrArg (Nat.cast (R := ℝ)) h2
    linarith

/-- For `q ≥ 1`, the canonical vertex weight `scheffe2OptR1 q` is strictly positive. -/
theorem scheffe2OptR1_pos (q : ℕ) [NeZero q] : 0 < scheffe2OptR1 q := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  rw [scheffe2OptR1_def]; exact div_pos (by linarith) (mul_pos (by linarith) (by linarith))

/-- For `q ≥ 1`, the canonical edge-midpoint weight `scheffe2OptR2 q` is strictly positive. -/
theorem scheffe2OptR2_pos (q : ℕ) [NeZero q] : 0 < scheffe2OptR2 q := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  rw [scheffe2OptR2_def]; exact div_pos (by norm_num) (mul_pos (by linarith) (by linarith))

/-- For `q ≥ 1`, `scheffe2OptR1 q` on vertices and `scheffe2OptR2 q` on edge midpoints sum
to `1`. -/
theorem scheffe2OptR1_R2_sum_eq_one (q : ℕ) [NeZero q] :
    (q : ℝ) * scheffe2OptR1 q + (Fintype.card (PairIdx q) : ℝ) * scheffe2OptR2 q = 1 := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  rw [scheffe2OptR1_def, scheffe2OptR2_def, card_pairIdx_cast,
    show (q : ℝ) * ((8 * (q : ℝ) - 7) / ((q : ℝ) * (16 * (q : ℝ) - 15))) =
      (8 * (q : ℝ) - 7) / (16 * (q : ℝ) - 15) from
        by rw [mul_div_assoc', mul_div_mul_left _ _ hq0],
    show (q : ℝ) * ((q : ℝ) - 1) / 2 * (16 / ((q : ℝ) * (16 * (q : ℝ) - 15))) =
      (8 * ((q : ℝ) - 1)) / (16 * (q : ℝ) - 15) from
        (by rw [show (q : ℝ) * ((q : ℝ) - 1) / 2 * (16 / ((q : ℝ) * (16 * (q : ℝ) - 15))) =
          ((q : ℝ) * (8 * ((q : ℝ) - 1))) / ((q : ℝ) * (16 * (q : ℝ) - 15)) by ring,
          mul_div_mul_left _ _ hq0]),
    ← add_div, div_eq_one_iff_eq (by linarith)]
  ring

/-- Symmetric `{q, 2}`-lattice discrete design on `↥(stdSimplexSet q)` assigning weight `r₁` to
each pure-component vertex and weight `r₂` to each edge midpoint. -/
noncomputable def scheffe2SymmDesign (q : ℕ) (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1) :
    DiscreteDesign ↥(stdSimplexSet q) :=
  DiscreteDesign.finsetComb Finset.univ (Sum.elim (fun _ ↦ r₁) (fun _ ↦ r₂))
    (fun idx ↦ DiscreteDesign.dirac (scheffe2Point q idx))
    (fun idx _ ↦ by rcases idx with i | p <;> simp [hr₁, hr₂])
    (by rw [Fintype.sum_sum_type]; simpa [Finset.sum_const, nsmul_eq_mul] using hsum)

theorem scheffe2SymmDesign_def (q : ℕ) (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1) :
    scheffe2SymmDesign q r₁ r₂ hr₁ hr₂ hsum =
      DiscreteDesign.finsetComb Finset.univ (Sum.elim (fun _ ↦ r₁) (fun _ ↦ r₂))
        (fun idx ↦ DiscreteDesign.dirac (scheffe2Point q idx))
        (fun idx _ ↦ by rcases idx with i | p <;> simp [hr₁, hr₂])
        (by rw [Fintype.sum_sum_type]; simpa [Finset.sum_const, nsmul_eq_mul] using hsum) := rfl

private lemma sum_dirac_of_inj {α β : Type*} [Fintype α] (g : α → β) (hg : Function.Injective g)
    (w : ℝ) (y : β) :
    (∑ i : α, w * DiscreteDesign.dirac (g i) y) =
      @ite ℝ (y ∈ Set.range g) (Classical.propDecidable _) w 0 := by
  classical
  by_cases hy : y ∈ Set.range g
  · obtain ⟨i₀, rfl⟩ := hy; simp only [Set.mem_range_self, ↓reduceIte]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hne; rw [DiscreteDesign.dirac_apply_ne (fun h ↦ hne (hg h)), mul_zero]
    · simp
  · simp only [hy, ↓reduceIte]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [DiscreteDesign.dirac_apply_ne (fun h ↦ hy ⟨i, h⟩), mul_zero]

@[simp, grind =] theorem scheffe2SymmDesign_apply (q : ℕ) (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁)
    (hr₂ : 0 ≤ r₂) (hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1)
    (x : ↥(stdSimplexSet q)) :
    scheffe2SymmDesign q r₁ r₂ hr₁ hr₂ hsum x =
      @ite ℝ (x ∈ Set.range (simplexVertex q)) (Classical.propDecidable _) r₁
        (@ite ℝ (x ∈ Set.range (simplexMidpoint q)) (Classical.propDecidable _) r₂ 0) := by
  classical
  rw [scheffe2SymmDesign_def, DiscreteDesign.finsetComb_apply, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, scheffe2Point_inl, scheffe2Point_inr,
    sum_dirac_of_inj (simplexVertex q) (simplexVertex_injective q),
    sum_dirac_of_inj (simplexMidpoint q) (simplexMidpoint_injective q)]
  by_cases hv : x ∈ Set.range (simplexVertex q)
  · simp [hv, Set.disjoint_left.mp (disjoint_range_simplexVertex_simplexMidpoint q) hv]
  · simp [hv]

/-- At a vertex `simplexVertex q i`, `scheffe2SymmDesign` assigns weight `r₁`. -/
theorem scheffe2SymmDesign_apply_simplexVertex (q : ℕ) (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1) (i : Fin q) :
    scheffe2SymmDesign q r₁ r₂ hr₁ hr₂ hsum (simplexVertex q i) = r₁ := by simp

/-- At an edge midpoint `simplexMidpoint q p`, `scheffe2SymmDesign` assigns weight `r₂`. -/
theorem scheffe2SymmDesign_apply_simplexMidpoint (q : ℕ) (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1) (p : PairIdx q) :
    scheffe2SymmDesign q r₁ r₂ hr₁ hr₂ hsum (simplexMidpoint q p) = r₂ := by
  have hnot : simplexMidpoint q p ∉ Set.range (simplexVertex q) := fun ⟨i, hi⟩ ↦
    simplexVertex_ne_simplexMidpoint q i p hi
  simp [hnot]

/-- When `0 < r₁` and `0 < r₂`, the support of `scheffe2SymmDesign` is `scheffe2Lattice q`. -/
theorem scheffe2SymmDesign_support (q : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1) :
    ((scheffe2SymmDesign q r₁ r₂ hr₁.le hr₂.le hsum).support : Set ↥(stdSimplexSet q)) =
      scheffe2Lattice q := by
  ext x; rw [Finset.mem_coe, DiscreteDesign.mem_support_iff, scheffe2SymmDesign_apply,
    mem_scheffe2Lattice_iff]
  by_cases hv : x ∈ Set.range (simplexVertex q)
  · simp [hv, hr₁.ne']
  · by_cases hm : x ∈ Set.range (simplexMidpoint q) <;> simp [hv, hm, hr₂.ne']

/-- Canonical symmetric second-order Scheffé design on `S^{q-1}` (`q ≥ 1`). -/
noncomputable def scheffe2OptimalDesign (q : ℕ) [NeZero q] : DiscreteDesign ↥(stdSimplexSet q) :=
  scheffe2SymmDesign q (scheffe2OptR1 q) (scheffe2OptR2 q)
    (scheffe2OptR1_pos q).le (scheffe2OptR2_pos q).le (scheffe2OptR1_R2_sum_eq_one q)

theorem scheffe2OptimalDesign_def (q : ℕ) [NeZero q] :
    scheffe2OptimalDesign q = scheffe2SymmDesign q (scheffe2OptR1 q) (scheffe2OptR2 q)
      (scheffe2OptR1_pos q).le (scheffe2OptR2_pos q).le (scheffe2OptR1_R2_sum_eq_one q) := rfl

@[simp, grind =] theorem scheffe2OptimalDesign_apply (q : ℕ) [NeZero q]
    (x : ↥(stdSimplexSet q)) :
    scheffe2OptimalDesign q x =
      @ite ℝ (x ∈ Set.range (simplexVertex q)) (Classical.propDecidable _) (scheffe2OptR1 q)
        (@ite ℝ (x ∈ Set.range (simplexMidpoint q)) (Classical.propDecidable _)
          (scheffe2OptR2 q) 0) := by
  rw [scheffe2OptimalDesign_def, scheffe2SymmDesign_apply]

/-- At a vertex `simplexVertex q i`, `scheffe2OptimalDesign q` assigns weight `scheffe2OptR1 q`. -/
theorem scheffe2OptimalDesign_apply_simplexVertex (q : ℕ) [NeZero q] (i : Fin q) :
    scheffe2OptimalDesign q (simplexVertex q i) = scheffe2OptR1 q :=
  scheffe2SymmDesign_apply_simplexVertex q _ _ _ _ _ i

/-- At an edge midpoint `simplexMidpoint q p`, `scheffe2OptimalDesign q` assigns weight
`scheffe2OptR2 q`. -/
theorem scheffe2OptimalDesign_apply_simplexMidpoint (q : ℕ) [NeZero q] (p : PairIdx q) :
    scheffe2OptimalDesign q (simplexMidpoint q p) = scheffe2OptR2 q :=
  scheffe2SymmDesign_apply_simplexMidpoint q _ _ _ _ _ p

/-- The support of `scheffe2OptimalDesign q` equals `scheffe2Lattice q`. -/
theorem scheffe2OptimalDesign_support (q : ℕ) [NeZero q] :
    ((scheffe2OptimalDesign q).support : Set ↥(stdSimplexSet q)) = scheffe2Lattice q :=
  scheffe2SymmDesign_support q (scheffe2OptR1_pos q) (scheffe2OptR2_pos q)
    (scheffe2OptR1_R2_sum_eq_one q)

end SymmDesign

/-! ### 2. Block Information Matrix of a Symmetric $\{q, 2\}$-Lattice Design -/

section BlockMatrix

/-- Incidence matrix `M₂ : Matrix (PairIdx q) (Fin q) ℝ` with `M₂ p i = 1` if `i ∈ {p.1.1, p.1.2}`
and `0` otherwise. -/
def scheffe2M2 (q : ℕ) : Matrix (PairIdx q) (Fin q) ℝ :=
  Matrix.of fun p i ↦ if i = p.1.1 ∨ i = p.1.2 then 1 else 0
theorem scheffe2M2_def (q : ℕ) :
    scheffe2M2 q = Matrix.of fun p i ↦ if i = p.1.1 ∨ i = p.1.2 then 1 else 0 := rfl
@[simp, grind =] theorem scheffe2M2_apply (q : ℕ) (p : PairIdx q) (i : Fin q) :
    scheffe2M2 q p i = if i = p.1.1 ∨ i = p.1.2 then 1 else 0 := rfl

/-- The `q × q` all-ones matrix `J_q`. -/
def scheffe2AllOnes (q : ℕ) : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun _ _ ↦ 1
theorem scheffe2AllOnes_def (q : ℕ) : scheffe2AllOnes q = Matrix.of fun _ _ ↦ (1 : ℝ) := rfl
@[simp, grind =] theorem scheffe2AllOnes_apply (q : ℕ) (i j : Fin q) :
    scheffe2AllOnes q i j = 1 := rfl

/-- Exact block information matrix `M(w)` of a symmetric `{q, 2}`-lattice design. -/
noncomputable def scheffe2InfoBlockMatrix (q : ℕ) (r₁ r₂ : ℝ) :
    Matrix (Scheffe2Idx q) (Scheffe2Idx q) ℝ :=
  Matrix.fromBlocks
    ((r₁ + (((q : ℝ) - 2) / 4) * r₂) • 1 + (r₂ / 4) • scheffe2AllOnes q)
    ((r₂ / 8) • (scheffe2M2 q)ᵀ) ((r₂ / 8) • scheffe2M2 q) ((r₂ / 16) • 1)
theorem scheffe2InfoBlockMatrix_def (q : ℕ) (r₁ r₂ : ℝ) :
    scheffe2InfoBlockMatrix q r₁ r₂ =
      Matrix.fromBlocks
        ((r₁ + (((q : ℝ) - 2) / 4) * r₂) • 1 + (r₂ / 4) • scheffe2AllOnes q)
        ((r₂ / 8) • (scheffe2M2 q)ᵀ) ((r₂ / 8) • scheffe2M2 q) ((r₂ / 16) • 1) := rfl

@[simp] theorem scheffe2InfoBlockMatrix_inl_inl (q : ℕ) (r₁ r₂ : ℝ) (i j : Fin q) :
    scheffe2InfoBlockMatrix q r₁ r₂ (Sum.inl i) (Sum.inl j) =
      (r₁ + (((q : ℝ) - 2) / 4) * r₂) * (if i = j then 1 else 0) + r₂ / 4 := by
  simp [scheffe2InfoBlockMatrix_def, Matrix.one_apply]

@[simp] theorem scheffe2InfoBlockMatrix_inl_inr (q : ℕ) (r₁ r₂ : ℝ) (i : Fin q) (p : PairIdx q) :
    scheffe2InfoBlockMatrix q r₁ r₂ (Sum.inl i) (Sum.inr p) =
      if i = p.1.1 ∨ i = p.1.2 then r₂ / 8 else 0 := by
  simp only [scheffe2InfoBlockMatrix_def, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply,
    Matrix.transpose_apply, scheffe2M2_apply, smul_eq_mul]; split_ifs <;> ring

@[simp] theorem scheffe2InfoBlockMatrix_inr_inl (q : ℕ) (r₁ r₂ : ℝ) (p : PairIdx q) (i : Fin q) :
    scheffe2InfoBlockMatrix q r₁ r₂ (Sum.inr p) (Sum.inl i) =
      if i = p.1.1 ∨ i = p.1.2 then r₂ / 8 else 0 := by
  simp only [scheffe2InfoBlockMatrix_def, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply,
    scheffe2M2_apply, smul_eq_mul]; split_ifs <;> ring

@[simp] theorem scheffe2InfoBlockMatrix_inr_inr (q : ℕ) (r₁ r₂ : ℝ) (p₁ p₂ : PairIdx q) :
    scheffe2InfoBlockMatrix q r₁ r₂ (Sum.inr p₁) (Sum.inr p₂) =
      if p₁ = p₂ then r₂ / 16 else 0 := by
  simp only [scheffe2InfoBlockMatrix_def, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]; split_ifs <;> ring

/-- `scheffe2InfoBlockMatrix q r₁ r₂` is real symmetric (`IsHermitian`). -/
theorem scheffe2InfoBlockMatrix_isHermitian (q : ℕ) (r₁ r₂ : ℝ) :
    (scheffe2InfoBlockMatrix q r₁ r₂).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext (i | p₁) (j | p₂) <;> simp [eq_comm]

private lemma sum_pairIdx_eq_double_sum {q : ℕ} (g : Fin q → Fin q → ℝ) :
    (∑ p : PairIdx q, g p.1.1 p.1.2) = ∑ a : Fin q, ∑ b : Fin q, if a < b then g a b else 0 := by
  calc
    (∑ p : PairIdx q, g p.1.1 p.1.2) =
        ∑ p : Fin q × Fin q, if p.1 < p.2 then g p.1 p.2 else 0 := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype (Finset.univ.filter fun p : Fin q × Fin q ↦ p.1 < p.2)
        (fun p ↦ by simp) (fun p ↦ g p.1 p.2)).symm
    _ = ∑ a : Fin q, ∑ b : Fin q, if a < b then g a b else 0 := Fintype.sum_prod_type _

private lemma sum_double_symm {q : ℕ} (f : Fin q → Fin q → ℝ) (hf : ∀ a b, f a b = f b a) :
    (∑ a : Fin q, ∑ b : Fin q, f a b) =
      2 * (∑ p : PairIdx q, f p.1.1 p.1.2) + ∑ i : Fin q, f i i := by
  have hsplit : ∀ a b : Fin q, f a b = (if a < b then f a b else 0) +
      (if b < a then f a b else 0) + (if a = b then f a b else 0) := fun a b ↦ by
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · simp
    · simp [h, h.ne', h.not_gt]
  conv_lhs => enter [2, a, 2, b]; rw [hsplit a b]
  simp_rw [Finset.sum_add_distrib]
  have hgt : (∑ a : Fin q, ∑ b : Fin q, if b < a then f a b else 0) =
      ∑ p : PairIdx q, f p.1.1 p.1.2 := by
    rw [Finset.sum_comm]
    calc
      (∑ b : Fin q, ∑ a : Fin q, if b < a then f a b else 0)
        = ∑ b : Fin q, ∑ a : Fin q, if b < a then f b a else 0 :=
          Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by
            split_ifs
            · exact hf a b
            · rfl
      _ = ∑ p : PairIdx q, f p.1.1 p.1.2 := (sum_pairIdx_eq_double_sum f).symm
  have heq : (∑ a : Fin q, ∑ b : Fin q, if a = b then f a b else 0) = ∑ i : Fin q, f i i :=
    Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_eq_single a] <;> simp +contextual [eq_comm]
  rw [← sum_pairIdx_eq_double_sum f, hgt, heq]; ring

private lemma sum_pairIdx_mem_eq (q : ℕ) (i : Fin q) :
    (∑ p : PairIdx q, if i = p.1.1 ∨ i = p.1.2 then (1 : ℝ) else 0) = (q : ℝ) - 1 := by
  rw [sum_pairIdx_eq_double_sum (g := fun a b ↦ if i = a ∨ i = b then (1 : ℝ) else 0)]
  have hsplit : ∀ a b : Fin q, (if a < b then (if i = a ∨ i = b then (1 : ℝ) else 0) else 0) =
      (if a < b ∧ a = i then (1 : ℝ) else 0) + (if a < b ∧ b = i then (1 : ℝ) else 0) :=
    fun a b ↦ by
      by_cases hab : a < b
      · simp only [hab, ↓reduceIte, true_and]; by_cases hia : a = i <;> by_cases hib : b = i
        · exact absurd (hia.trans hib.symm) hab.ne
        · simp [hia, hib, Ne.symm hib]
        · simp [hia, hib, Ne.symm hia]
        · simp [hia, hib, Ne.symm hia, Ne.symm hib]
      · simp [hab]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [show (∑ a : Fin q, ∑ b : Fin q, if a < b ∧ a = i then (1 : ℝ) else 0) =
      ∑ b : Fin q, if i < b then (1 : ℝ) else 0 from
      by rw [Finset.sum_eq_single i] <;> simp +contextual,
    show (∑ a : Fin q, ∑ b : Fin q, if a < b ∧ b = i then (1 : ℝ) else 0) =
      ∑ a : Fin q, if a < i then (1 : ℝ) else 0 from
      by rw [Finset.sum_comm, Finset.sum_eq_single i] <;> simp +contextual,
    ← Finset.sum_add_distrib,
    show (∑ a : Fin q, ((if i < a then (1 : ℝ) else 0) + (if a < i then 1 else 0))) =
      ∑ a : Fin q, if a ≠ i then (1 : ℝ) else 0 from Finset.sum_congr rfl fun a _ ↦ by
        rcases lt_trichotomy a i with h | rfl | h
        · simp [h, h.ne, h.not_gt]
        · simp
        · simp [h, h.ne', h.not_gt],
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, Nat.cast_sub (Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)), Nat.cast_one]

private lemma sum_pairIdx_mem_both_eq {q : ℕ} {i j : Fin q} (hij : i ≠ j) :
    (∑ p : PairIdx q,
      if (i = p.1.1 ∨ i = p.1.2) ∧ (j = p.1.1 ∨ j = p.1.2) then (1 : ℝ) else 0) = 1 := by
  let p₀ : PairIdx q :=
    if h : i < j then ⟨(i, j), h⟩ else ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) hij.symm⟩
  have hiff : ∀ p : PairIdx q,
      ((i = p.1.1 ∨ i = p.1.2) ∧ (j = p.1.1 ∨ j = p.1.2)) ↔ p = p₀ := fun p ↦ by
    refine ⟨fun ⟨hi, hj⟩ ↦ ?_, fun hp ↦ by subst hp; by_cases h : i < j <;> simp [p₀, h]⟩
    have hlt := p.2; by_cases h : i < j
    · simp only [p₀, h, ↓reduceDIte]; rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        first | rfl | exact absurd rfl hij | exact absurd (lt_trans hlt h) (lt_irrefl _)
    · simp only [p₀, h, ↓reduceDIte]; have hji : j < i := lt_of_le_of_ne (not_lt.mp h) hij.symm
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        first | rfl | exact absurd rfl hij | exact absurd (lt_trans hji hlt) (lt_irrefl _)
  rw [Finset.sum_eq_single p₀]
  · simp [(hiff p₀).mpr rfl]
  · intro p _ hp; simp [mt (hiff p).mp hp]
  · simp

private lemma sum_midpoint_inl_inr_eq (q : ℕ) (r₂ : ℝ) (i : Fin q) (p₀ : PairIdx q) :
    (∑ p : PairIdx q, r₂ * (scheffe2Map q (simplexMidpoint q p).1 (Sum.inl i) *
        scheffe2Map q (simplexMidpoint q p).1 (Sum.inr p₀))) =
      if i = p₀.1.1 ∨ i = p₀.1.2 then r₂ / 8 else 0 := by
  rw [Finset.sum_eq_single p₀]
  · simp only [scheffe2Map_inl, scheffe2Map_simplexMidpoint_inr, ↓reduceIte, simplexMidpoint_apply]
    split_ifs <;> ring
  · intro p _ hp; simp only [scheffe2Map_simplexMidpoint_inr, hp.symm, ↓reduceIte, mul_zero]
  · simp

private lemma sum_vertex_inr_zero (q : ℕ) (r₁ : ℝ) (a : Scheffe2Idx q) (p : PairIdx q) :
    (∑ k : Fin q, r₁ * (scheffe2Map q (simplexVertex q k).1 a *
        scheffe2Map q (simplexVertex q k).1 (Sum.inr p))) = 0 :=
  Finset.sum_eq_zero fun k _ ↦ by
    simp only [scheffe2Map_simplexVertex, Sum.elim_inr, Pi.zero_apply, mul_zero]

/-- Exact Fisher information matrix of any symmetric `{q, 2}`-lattice design under
`scheffe2Map q`. -/
theorem infoMatrix_scheffe2SymmDesign (q : ℕ) (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1) :
    infoMatrix (fun x : ↥(stdSimplexSet q) ↦ scheffe2Map q x.1)
      (scheffe2SymmDesign q r₁ r₂ hr₁ hr₂ hsum) = scheffe2InfoBlockMatrix q r₁ r₂ := by
  rw [scheffe2SymmDesign_def, infoMatrix_finsetComb, Fintype.sum_sum_type]; ext a b
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, infoMatrix_dirac,
    elemInfoMatrix_apply, scheffe2Point_inl, scheffe2Point_inr, Sum.elim_inl, Sum.elim_inr,
    smul_eq_mul]
  rcases a with i | p₁ <;> rcases b with j | p₂
  · rw [scheffe2InfoBlockMatrix_inl_inl]
    have hv : (∑ k : Fin q, r₁ * (scheffe2Map q (simplexVertex q k).1 (Sum.inl i) *
        scheffe2Map q (simplexVertex q k).1 (Sum.inl j))) = r₁ * (if i = j then 1 else 0) := by
      simp_rw [scheffe2Map_inl, simplexVertex_apply]
      by_cases hij : i = j
      · subst hij; rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]
      · simp only [hij, ↓reduceIte, mul_zero]; refine Finset.sum_eq_zero fun k _ ↦ ?_
        rcases eq_or_ne i k with rfl | hki
        · simp [Ne.symm hij]
        · simp [hki]
    have hm : (∑ p : PairIdx q, r₂ * (scheffe2Map q (simplexMidpoint q p).1 (Sum.inl i) *
        scheffe2Map q (simplexMidpoint q p).1 (Sum.inl j))) =
        r₂ * (if i = j then ((q : ℝ) - 1) / 4 else 1 / 4) := by
      rw [← Finset.mul_sum]; congr 1; simp_rw [scheffe2Map_inl, simplexMidpoint_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        conv_rhs => rw [← sum_pairIdx_mem_eq q i, div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ ↦ by
          by_cases hp : i = p.1.1 ∨ i = p.1.2 <;> simp [hp]; norm_num
      · simp only [hij, ↓reduceIte]
        conv_rhs => rw [← sum_pairIdx_mem_both_eq hij, div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ ↦ by
          by_cases hi : i = p.1.1 ∨ i = p.1.2 <;> by_cases hj : j = p.1.1 ∨ j = p.1.2 <;>
            simp [hi, hj]; norm_num
    rw [hv, hm]; by_cases hij : i = j <;> simp [hij] <;> ring
  · rw [scheffe2InfoBlockMatrix_inl_inr, sum_vertex_inr_zero, sum_midpoint_inl_inr_eq, zero_add]
  · rw [scheffe2InfoBlockMatrix_inr_inl, show (∑ k : Fin q, r₁ * (scheffe2Map q
        (simplexVertex q k).1 (Sum.inr p₁) * scheffe2Map q (simplexVertex q k).1 (Sum.inl j))) =
        0 from by simpa only [mul_comm (scheffe2Map q _ (Sum.inr p₁))] using
          sum_vertex_inr_zero q r₁ (Sum.inl j) p₁, zero_add]
    simpa only [mul_comm (scheffe2Map q _ (Sum.inr p₁))] using sum_midpoint_inl_inr_eq q r₂ j p₁
  · rw [scheffe2InfoBlockMatrix_inr_inr, sum_vertex_inr_zero, zero_add]
    by_cases hp : p₁ = p₂
    · subst hp; simp only [↓reduceIte]; rw [Finset.sum_eq_single p₁]
      · simp only [scheffe2Map_simplexMidpoint_inr, ↓reduceIte]; ring
      · intro p _ hne; simp only [scheffe2Map_simplexMidpoint_inr, hne.symm, ↓reduceIte, mul_zero]
      · simp
    · simp only [hp, ↓reduceIte]; refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [scheffe2Map_simplexMidpoint_inr, scheffe2Map_simplexMidpoint_inr]
      split_ifs with h1 h2
      · exact absurd (h1.trans h2.symm) hp
      · ring
      · ring
      · ring

/-- When `q = 1` and `r₁ = 1`, `scheffe2InfoBlockMatrix 1 1 r₂` reduces to the `1 × 1` identity
matrix. -/
theorem scheffe2InfoBlockMatrix_one (r₂ : ℝ) : scheffe2InfoBlockMatrix 1 1 r₂ = 1 := by
  ext (i | p) (j | p')
  · fin_cases i; fin_cases j; simp; ring
  · exact absurd p'.2 (by omega)
  · exact absurd p.2 (by omega)
  · exact absurd p.2 (by omega)

/-- When `q = 1` and `r₁ = 1`, the `l2CondNumber` of `scheffe2InfoBlockMatrix 1 1 r₂` equals `1`. -/
theorem l2CondNumber_scheffe2InfoBlockMatrix_one (r₂ : ℝ) :
    (scheffe2InfoBlockMatrix 1 1 r₂).l2CondNumber = 1 := by
  rw [scheffe2InfoBlockMatrix_one, Matrix.l2CondNumber_one]

end BlockMatrix

/-! ### 3. Discriminant, Spectrum, and Orthogonal-Block Rayleigh Sandwich -/

section SpectrumAndRayleigh

/-- Spectral discriminant `(q^2 (32 q - 31) / 4) r₂^2 - 8 q r₂ + 64` of the `2 × 2` symmetric
invariant block `B₁`. -/
noncomputable def scheffe2Disc (q : ℕ) (r₂ : ℝ) : ℝ :=
  (q : ℝ) ^ 2 * (32 * (q : ℝ) - 31) / 4 * r₂ ^ 2 - 8 * (q : ℝ) * r₂ + 64
theorem scheffe2Disc_def (q : ℕ) (r₂ : ℝ) :
    scheffe2Disc q r₂ =
      (q : ℝ) ^ 2 * (32 * (q : ℝ) - 31) / 4 * r₂ ^ 2 - 8 * (q : ℝ) * r₂ + 64 := rfl

/-- Sum-of-squares decomposition of `scheffe2Disc q r₂`. -/
theorem scheffe2Disc_eq (q : ℕ) (r₂ : ℝ) :
    scheffe2Disc q r₂ =
      (8 - (q : ℝ) * r₂ / 2) ^ 2 + 8 * (q : ℝ) ^ 2 * ((q : ℝ) - 1) * r₂ ^ 2 := by
  rw [scheffe2Disc_def]; ring

/-- For `q ≥ 2` and any `r₂ : ℝ`, the discriminant `scheffe2Disc q r₂` is strictly positive. -/
theorem scheffe2Disc_pos {q : ℕ} (hq : 2 ≤ q) (r₂ : ℝ) : 0 < scheffe2Disc q r₂ := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : 0 < (q : ℝ) - 1 := by linarith
  rw [scheffe2Disc_eq]
  rcases eq_or_ne r₂ 0 with rfl | hr₂
  · norm_num
  · have hterm : 0 < 8 * (q : ℝ) ^ 2 * ((q : ℝ) - 1) * r₂ ^ 2 := by positivity
    linarith [sq_nonneg (8 - (q : ℝ) * r₂ / 2)]

/-- Largest eigenvalue formula `(√Δ + q r₂ / 2 + 8) / (16 q)` for `scheffe2InfoBlockMatrix`. -/
noncomputable def scheffe2LambdaMax (q : ℕ) (r₂ : ℝ) : ℝ :=
  (Real.sqrt (scheffe2Disc q r₂) + (q : ℝ) / 2 * r₂ + 8) / (16 * (q : ℝ))
theorem scheffe2LambdaMax_def (q : ℕ) (r₂ : ℝ) :
    scheffe2LambdaMax q r₂ =
      (Real.sqrt (scheffe2Disc q r₂) + (q : ℝ) / 2 * r₂ + 8) / (16 * (q : ℝ)) := rfl

/-- Smallest eigenvalue formula `(-√Δ + q r₂ / 2 + 8) / (16 q)` for `scheffe2InfoBlockMatrix`. -/
noncomputable def scheffe2LambdaMin (q : ℕ) (r₂ : ℝ) : ℝ :=
  (-Real.sqrt (scheffe2Disc q r₂) + (q : ℝ) / 2 * r₂ + 8) / (16 * (q : ℝ))
theorem scheffe2LambdaMin_def (q : ℕ) (r₂ : ℝ) :
    scheffe2LambdaMin q r₂ =
      (-Real.sqrt (scheffe2Disc q r₂) + (q : ℝ) / 2 * r₂ + 8) / (16 * (q : ℝ)) := rfl

/-- Sum of extremal eigenvalues: `λ_min + λ_max = 1 / q + r₂ / 16` for `q ≥ 1`. -/
theorem scheffe2LambdaMin_add_scheffe2LambdaMax (q : ℕ) [NeZero q] (r₂ : ℝ) :
    scheffe2LambdaMin q r₂ + scheffe2LambdaMax q r₂ = 1 / (q : ℝ) + r₂ / 16 := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [scheffe2LambdaMin_def, scheffe2LambdaMax_def]; field_simp [hq]; ring

private lemma r1_eq_of_sum {q : ℕ} {r₁ r₂ : ℝ} (hq0 : (q : ℝ) ≠ 0)
    (hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1) :
    r₁ = 1 / (q : ℝ) - ((q : ℝ) - 1) / 2 * r₂ := by
  rw [card_pairIdx_cast] at hsum; field_simp [hq0] at hsum ⊢; linarith

/-- Product of extremal eigenvalues: `λ_min * λ_max = r₁ * r₂ / 16` under the normalization
`q r₁ + C(q, 2) r₂ = 1`. -/
theorem scheffe2LambdaMin_mul_scheffe2LambdaMax {q : ℕ} {r₁ r₂ : ℝ}
    (hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1) :
    scheffe2LambdaMin q r₂ * scheffe2LambdaMax q r₂ = r₁ * r₂ / 16 := by
  have hq_nat : q ≠ 0 := by rintro rfl; simp at hsum
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_nat
  have hdisc_nn : 0 ≤ scheffe2Disc q r₂ := by
    cases q with
    | zero => exact absurd rfl hq_nat
    | succ n => cases n with
      | zero => rw [scheffe2Disc_eq]; positivity
      | succ m => exact (scheffe2Disc_pos (by omega) r₂).le
  rw [scheffe2LambdaMin_def, scheffe2LambdaMax_def,
    show ((-Real.sqrt (scheffe2Disc q r₂) + (q : ℝ) / 2 * r₂ + 8) / (16 * (q : ℝ))) *
        ((Real.sqrt (scheffe2Disc q r₂) + (q : ℝ) / 2 * r₂ + 8) / (16 * (q : ℝ))) =
        (((q : ℝ) / 2 * r₂ + 8) ^ 2 - Real.sqrt (scheffe2Disc q r₂) ^ 2) / (256 * (q : ℝ) ^ 2)
      by ring, Real.sq_sqrt hdisc_nn, scheffe2Disc_eq, r1_eq_of_sum hq0 hsum]
  field_simp [hq0]; ring

private lemma scheffe2LambdaMax_pos {q : ℕ} (hq : 2 ≤ q) {r₂ : ℝ} (hr₂ : 0 < r₂) :
    0 < scheffe2LambdaMax q r₂ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqr : 0 < (q : ℝ) / 2 * r₂ := by positivity
  rw [scheffe2LambdaMax_def]
  exact div_pos (by linarith [Real.sqrt_nonneg (scheffe2Disc q r₂)]) (by positivity)

/-- For `q ≥ 2`, `0 < r₁`, `0 < r₂`, and `q r₁ + C(q, 2) r₂ = 1`, `scheffe2LambdaMin q r₂ > 0`. -/
theorem scheffe2LambdaMin_pos {q : ℕ} (hq : 2 ≤ q) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1) :
    0 < scheffe2LambdaMin q r₂ := by
  have hprod : 0 < scheffe2LambdaMin q r₂ * scheffe2LambdaMax q r₂ := by
    rw [scheffe2LambdaMin_mul_scheffe2LambdaMax hsum]; positivity
  exact pos_of_mul_pos_left hprod (scheffe2LambdaMax_pos hq hr₂).le

private lemma abs_sub_lt_sqrt_scheffe2Disc {q : ℕ} (hq : 2 ≤ q) {r₂ : ℝ} (hr₂ : r₂ ≠ 0) :
    |8 - (q : ℝ) / 2 * r₂| < Real.sqrt (scheffe2Disc q r₂) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : 0 < (q : ℝ) - 1 := by linarith
  have hlt : (8 - (q : ℝ) / 2 * r₂) ^ 2 < scheffe2Disc q r₂ := by
    rw [scheffe2Disc_eq]
    have hpos : 0 < 8 * (q : ℝ) ^ 2 * ((q : ℝ) - 1) * r₂ ^ 2 := by positivity
    linarith [show (8 - (q : ℝ) * r₂ / 2) ^ 2 = (8 - (q : ℝ) / 2 * r₂) ^ 2 by ring]
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt

private lemma sqrt_scheffe2Disc_add_pos {q : ℕ} (hq : 2 ≤ q) {r₂ : ℝ} (hr₂ : r₂ ≠ 0) :
    0 < Real.sqrt (scheffe2Disc q r₂) + 8 - (q : ℝ) / 2 * r₂ := by
  linarith [(abs_lt.mp (abs_sub_lt_sqrt_scheffe2Disc hq hr₂)).1]

private lemma sqrt_scheffe2Disc_sub_pos {q : ℕ} (hq : 2 ≤ q) {r₂ : ℝ} (hr₂ : r₂ ≠ 0) :
    0 < Real.sqrt (scheffe2Disc q r₂) - (8 - (q : ℝ) / 2 * r₂) := by
  linarith [(abs_lt.mp (abs_sub_lt_sqrt_scheffe2Disc hq hr₂)).2]

private lemma sqrt_scheffe2Disc_sq {q : ℕ} (hq : 2 ≤ q) (r₂ : ℝ) :
    Real.sqrt (scheffe2Disc q r₂) ^ 2 =
      (8 - (q : ℝ) / 2 * r₂) ^ 2 + 8 * (q : ℝ) ^ 2 * ((q : ℝ) - 1) * r₂ ^ 2 := by
  rw [Real.sq_sqrt (scheffe2Disc_pos hq r₂).le, scheffe2Disc_eq]; ring

/-- Normalized unit eigenvector `u_{\max}` of `scheffe2InfoBlockMatrix q r₁ r₂` in `V₁`. -/
noncomputable def scheffe2UMax (q : ℕ) (r₂ : ℝ) : EuclideanSpace ℝ (Scheffe2Idx q) :=
  let D := Real.sqrt (scheffe2Disc q r₂)
  (Real.sqrt (2 * (q : ℝ) * D * (D + 8 - (q : ℝ) / 2 * r₂)))⁻¹ •
    WithLp.toLp 2 (Sum.elim (fun _ : Fin q ↦ D + 8 - (q : ℝ) / 2 * r₂)
      (fun _ : PairIdx q ↦ 4 * (q : ℝ) * r₂))
theorem scheffe2UMax_def (q : ℕ) (r₂ : ℝ) :
    scheffe2UMax q r₂ =
      (Real.sqrt (2 * (q : ℝ) * Real.sqrt (scheffe2Disc q r₂) *
          (Real.sqrt (scheffe2Disc q r₂) + 8 - (q : ℝ) / 2 * r₂)))⁻¹ •
        WithLp.toLp 2 (Sum.elim
          (fun _ : Fin q ↦ Real.sqrt (scheffe2Disc q r₂) + 8 - (q : ℝ) / 2 * r₂)
          (fun _ : PairIdx q ↦ 4 * (q : ℝ) * r₂)) := rfl

/-- Normalized unit eigenvector `u_{\min}` of `scheffe2InfoBlockMatrix q r₁ r₂` in `V₁`. -/
noncomputable def scheffe2UMin (q : ℕ) (r₂ : ℝ) : EuclideanSpace ℝ (Scheffe2Idx q) :=
  let D := Real.sqrt (scheffe2Disc q r₂)
  (Real.sqrt (2 * (q : ℝ) * D * (D - (8 - (q : ℝ) / 2 * r₂))))⁻¹ •
    WithLp.toLp 2 (Sum.elim (fun _ : Fin q ↦ -D + 8 - (q : ℝ) / 2 * r₂)
      (fun _ : PairIdx q ↦ 4 * (q : ℝ) * r₂))
theorem scheffe2UMin_def (q : ℕ) (r₂ : ℝ) :
    scheffe2UMin q r₂ =
      (Real.sqrt (2 * (q : ℝ) * Real.sqrt (scheffe2Disc q r₂) *
          (Real.sqrt (scheffe2Disc q r₂) - (8 - (q : ℝ) / 2 * r₂))))⁻¹ •
        WithLp.toLp 2 (Sum.elim
          (fun _ : Fin q ↦ -Real.sqrt (scheffe2Disc q r₂) + 8 - (q : ℝ) / 2 * r₂)
          (fun _ : PairIdx q ↦ 4 * (q : ℝ) * r₂)) := rfl

@[simp, grind =] theorem scheffe2UMax_inl (q : ℕ) (r₂ : ℝ) (i : Fin q) :
    scheffe2UMax q r₂ (Sum.inl i) =
      (Real.sqrt (2 * (q : ℝ) * Real.sqrt (scheffe2Disc q r₂) *
          (Real.sqrt (scheffe2Disc q r₂) + 8 - (q : ℝ) / 2 * r₂)))⁻¹ *
        (Real.sqrt (scheffe2Disc q r₂) + 8 - (q : ℝ) / 2 * r₂) := by simp [scheffe2UMax_def]

@[simp, grind =] theorem scheffe2UMax_inr (q : ℕ) (r₂ : ℝ) (p : PairIdx q) :
    scheffe2UMax q r₂ (Sum.inr p) =
      (Real.sqrt (2 * (q : ℝ) * Real.sqrt (scheffe2Disc q r₂) *
          (Real.sqrt (scheffe2Disc q r₂) + 8 - (q : ℝ) / 2 * r₂)))⁻¹ *
        (4 * (q : ℝ) * r₂) := by simp [scheffe2UMax_def]

@[simp, grind =] theorem scheffe2UMin_inl (q : ℕ) (r₂ : ℝ) (i : Fin q) :
    scheffe2UMin q r₂ (Sum.inl i) =
      (Real.sqrt (2 * (q : ℝ) * Real.sqrt (scheffe2Disc q r₂) *
          (Real.sqrt (scheffe2Disc q r₂) - (8 - (q : ℝ) / 2 * r₂))))⁻¹ *
        (-Real.sqrt (scheffe2Disc q r₂) + 8 - (q : ℝ) / 2 * r₂) := by simp [scheffe2UMin_def]

@[simp, grind =] theorem scheffe2UMin_inr (q : ℕ) (r₂ : ℝ) (p : PairIdx q) :
    scheffe2UMin q r₂ (Sum.inr p) =
      (Real.sqrt (2 * (q : ℝ) * Real.sqrt (scheffe2Disc q r₂) *
          (Real.sqrt (scheffe2Disc q r₂) - (8 - (q : ℝ) / 2 * r₂))))⁻¹ *
        (4 * (q : ℝ) * r₂) := by simp [scheffe2UMin_def]

private lemma norm_sq_sumElim_const (q : ℕ) (α β : ℝ) :
    ‖WithLp.toLp 2 (Sum.elim (fun _ : Fin q ↦ α) (fun _ : PairIdx q ↦ β))‖ ^ 2 =
      (q : ℝ) * α ^ 2 + (q : ℝ) * ((q : ℝ) - 1) / 2 * β ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  simp [Finset.sum_const, nsmul_eq_mul, card_pairIdx_cast, Real.norm_eq_abs, sq_abs]

private lemma norm_smul_sumElim_eigvec_aux {q : ℕ} (r₂ D s : ℝ) (hs : s = 1 ∨ s = -1)
    (hc : 0 < 2 * (q : ℝ) * D * (D + s * (8 - (q : ℝ) / 2 * r₂)))
    (hD : D ^ 2 = (8 - (q : ℝ) / 2 * r₂) ^ 2 + 8 * (q : ℝ) ^ 2 * ((q : ℝ) - 1) * r₂ ^ 2) :
    ‖(Real.sqrt (2 * (q : ℝ) * D * (D + s * (8 - (q : ℝ) / 2 * r₂))))⁻¹ •
      WithLp.toLp 2 (Sum.elim (fun _ : Fin q ↦ s * D + 8 - (q : ℝ) / 2 * r₂)
        (fun _ : PairIdx q ↦ 4 * (q : ℝ) * r₂))‖ = 1 := by
  have hnorm_v :
      ‖WithLp.toLp 2 (Sum.elim (fun _ : Fin q ↦ s * D + 8 - (q : ℝ) / 2 * r₂)
        (fun _ : PairIdx q ↦ 4 * (q : ℝ) * r₂))‖ ^ 2 =
      2 * (q : ℝ) * D * (D + s * (8 - (q : ℝ) / 2 * r₂)) := by
    rw [norm_sq_sumElim_const]; rcases hs with rfl | rfl <;> linear_combination -(q : ℝ) * hD
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hc),
    show ‖WithLp.toLp 2 (Sum.elim (fun _ : Fin q ↦ s * D + 8 - (q : ℝ) / 2 * r₂)
      (fun _ : PairIdx q ↦ 4 * (q : ℝ) * r₂))‖ =
      Real.sqrt (2 * (q : ℝ) * D * (D + s * (8 - (q : ℝ) / 2 * r₂))) by
        rw [← hnorm_v, Real.sqrt_sq (norm_nonneg _)],
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hc).ne']

/-- For `q ≥ 2` and `r₂ > 0`, `scheffe2UMax q r₂` is a unit vector in `EuclideanSpace`. -/
theorem scheffe2UMax_norm {q : ℕ} (hq : 2 ≤ q) {r₂ : ℝ} (hr₂ : 0 < r₂) :
    ‖scheffe2UMax q r₂‖ = 1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hD := Real.sqrt_pos.mpr (scheffe2Disc_pos hq r₂)
  have hadd := sqrt_scheffe2Disc_add_pos hq hr₂.ne'
  have hc : 0 < 2 * (q : ℝ) * Real.sqrt (scheffe2Disc q r₂) *
      (Real.sqrt (scheffe2Disc q r₂) + 1 * (8 - (q : ℝ) / 2 * r₂)) := by
    rw [one_mul]; linarith [mul_pos (by positivity : 0 < 2 * (q : ℝ) *
      Real.sqrt (scheffe2Disc q r₂)) hadd]
  simpa [scheffe2UMax_def, one_mul, add_sub_assoc] using
    norm_smul_sumElim_eigvec_aux r₂ (Real.sqrt (scheffe2Disc q r₂)) 1 (Or.inl rfl) hc
      (sqrt_scheffe2Disc_sq hq r₂)

/-- For `q ≥ 2` and `r₂ > 0`, `scheffe2UMin q r₂` is a unit vector in `EuclideanSpace`. -/
theorem scheffe2UMin_norm {q : ℕ} (hq : 2 ≤ q) {r₂ : ℝ} (hr₂ : 0 < r₂) :
    ‖scheffe2UMin q r₂‖ = 1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hD := Real.sqrt_pos.mpr (scheffe2Disc_pos hq r₂)
  have hsub := sqrt_scheffe2Disc_sub_pos hq hr₂.ne'
  have hc : 0 < 2 * (q : ℝ) * Real.sqrt (scheffe2Disc q r₂) *
      (Real.sqrt (scheffe2Disc q r₂) + -1 * (8 - (q : ℝ) / 2 * r₂)) := by
    have hp : 0 < 2 * (q : ℝ) * Real.sqrt (scheffe2Disc q r₂) *
        (Real.sqrt (scheffe2Disc q r₂) - (8 - (q : ℝ) / 2 * r₂)) := by positivity
    linarith
  simpa [scheffe2UMin_def, neg_one_mul, sub_eq_add_neg] using
    norm_smul_sumElim_eigvec_aux r₂ (Real.sqrt (scheffe2Disc q r₂)) (-1) (Or.inr rfl) hc
      (sqrt_scheffe2Disc_sq hq r₂)

private lemma toEuclideanLin_toLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    A.toEuclideanLin (WithLp.toLp 2 x) = WithLp.toLp 2 (A *ᵥ x) := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma scheffe2InfoBlockMatrix_mulVec_inl (q : ℕ) (r₁ r₂ : ℝ)
    (x : Fin q → ℝ) (y : PairIdx q → ℝ) (i : Fin q) :
    (scheffe2InfoBlockMatrix q r₁ r₂ *ᵥ Sum.elim x y) (Sum.inl i) =
      (r₁ + (((q : ℝ) - 2) / 4) * r₂) * x i + (r₂ / 4) * (∑ j : Fin q, x j) +
        (r₂ / 8) * ∑ p : PairIdx q, if i = p.1.1 ∨ i = p.1.2 then y p else 0 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    scheffe2InfoBlockMatrix_inl_inl, scheffe2InfoBlockMatrix_inl_inr]
  rw [show (∑ j : Fin q, ((r₁ + (((q : ℝ) - 2) / 4) * r₂) *
      (if i = j then 1 else 0) + r₂ / 4) * x j) =
      (r₁ + (((q : ℝ) - 2) / 4) * r₂) * x i + (r₂ / 4) * (∑ j : Fin q, x j) from by
        simp_rw [add_mul, Finset.sum_add_distrib]; congr 1
        · rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]
        · exact (Finset.mul_sum Finset.univ x (r₂ / 4)).symm,
    show (∑ p : PairIdx q, (if i = p.1.1 ∨ i = p.1.2 then r₂ / 8 else 0) * y p) =
      (r₂ / 8) * ∑ p : PairIdx q, if i = p.1.1 ∨ i = p.1.2 then y p else 0 from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring]

private lemma scheffe2InfoBlockMatrix_mulVec_inr (q : ℕ) (r₁ r₂ : ℝ)
    (x : Fin q → ℝ) (y : PairIdx q → ℝ) (p : PairIdx q) :
    (scheffe2InfoBlockMatrix q r₁ r₂ *ᵥ Sum.elim x y) (Sum.inr p) =
      (r₂ / 8) * (x p.1.1 + x p.1.2) + (r₂ / 16) * y p := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    scheffe2InfoBlockMatrix_inr_inl, scheffe2InfoBlockMatrix_inr_inr]
  have h1 : (∑ k : Fin q, (if k = p.1.1 ∨ k = p.1.2 then r₂ / 8 else 0) * x k) =
      (r₂ / 8) * (x p.1.1 + x p.1.2) := by
    have hite : ∀ k : Fin q, (if k = p.1.1 ∨ k = p.1.2 then r₂ / 8 else 0) * x k =
        (if k = p.1.1 then r₂ / 8 * x k else 0) + (if k = p.1.2 then r₂ / 8 * x k else 0) :=
      fun k ↦ by by_cases h1 : k = p.1.1 <;> by_cases h2 : k = p.1.2 <;>
        simp [h1, h2, p.2.ne, p.2.ne']
    simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
  rw [h1, show (∑ p' : PairIdx q, (if p = p' then r₂ / 16 else 0) * y p') = (r₂ / 16) * y p from
    by rw [Finset.sum_eq_single p] <;> simp +contextual [eq_comm]]

private lemma scheffe2InfoBlockMatrix_mulVec_const (q : ℕ) [NeZero q] {r₁ r₂ : ℝ}
    (hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1) (α β : ℝ) :
    scheffe2InfoBlockMatrix q r₁ r₂ *ᵥ Sum.elim (fun _ : Fin q ↦ α) (fun _ : PairIdx q ↦ β) =
      Sum.elim (fun _ : Fin q ↦ 1 / (q : ℝ) * α + ((q : ℝ) - 1) * r₂ / 8 * β)
        (fun _ : PairIdx q ↦ r₂ / 4 * α + r₂ / 16 * β) := by
  have hr₁ := r1_eq_of_sum (Nat.cast_ne_zero.mpr (NeZero.ne q)) hsum
  ext (i | p)
  · rw [scheffe2InfoBlockMatrix_mulVec_inl, Sum.elim_inl,
      show (∑ p' : PairIdx q, if i = p'.1.1 ∨ i = p'.1.2 then β else 0) = ((q : ℝ) - 1) * β from by
        rw [← sum_pairIdx_mem_eq q i, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p' _ ↦ by split_ifs <;> ring]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hr₁]; ring
  · rw [scheffe2InfoBlockMatrix_mulVec_inr, Sum.elim_inr]; ring

private lemma toEuclideanLin_sumElim_eigvec_aux {q : ℕ} (hq : 2 ≤ q) {r₁ r₂ : ℝ}
    (hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1) (D s : ℝ) (hs : s = 1 ∨ s = -1)
    (hD : D ^ 2 = (8 - (q : ℝ) / 2 * r₂) ^ 2 + 8 * (q : ℝ) ^ 2 * ((q : ℝ) - 1) * r₂ ^ 2) :
    (scheffe2InfoBlockMatrix q r₁ r₂).toEuclideanLin
        (WithLp.toLp 2 (Sum.elim (fun _ : Fin q ↦ s * D + 8 - (q : ℝ) / 2 * r₂)
          (fun _ : PairIdx q ↦ 4 * (q : ℝ) * r₂))) =
      ((s * D + (q : ℝ) / 2 * r₂ + 8) / (16 * (q : ℝ))) •
        WithLp.toLp 2 (Sum.elim (fun _ : Fin q ↦ s * D + 8 - (q : ℝ) / 2 * r₂)
          (fun _ : PairIdx q ↦ 4 * (q : ℝ) * r₂)) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hne : NeZero q := ⟨by omega⟩
  rw [toEuclideanLin_toLp, scheffe2InfoBlockMatrix_mulVec_const q hsum]
  ext a; rcases a with i | p
  · simp only [Sum.elim_inl, PiLp.smul_apply, smul_eq_mul]
    conv_rhs => rw [div_mul_eq_mul_div]
    rw [eq_div_iff (by positivity : 16 * (q : ℝ) ≠ 0),
      show (1 / (q : ℝ) * (s * D + 8 - (q : ℝ) / 2 * r₂) +
          ((q : ℝ) - 1) * r₂ / 8 * (4 * (q : ℝ) * r₂)) * (16 * (q : ℝ)) =
        16 * (s * D + 8 - (q : ℝ) / 2 * r₂) + 8 * (q : ℝ) ^ 2 * ((q : ℝ) - 1) * r₂ ^ 2 from
        by field_simp [hq0]; ring]
    rcases hs with rfl | rfl
    · calc
        16 * (1 * D + 8 - (q : ℝ) / 2 * r₂) + 8 * (q : ℝ) ^ 2 * ((q : ℝ) - 1) * r₂ ^ 2
          = D ^ 2 + 16 * D + 64 - (q : ℝ) ^ 2 * r₂ ^ 2 / 4 := by rw [hD]; ring
        _ = (1 * D + (q : ℝ) / 2 * r₂ + 8) * (1 * D + 8 - (q : ℝ) / 2 * r₂) := by ring
    · calc
        16 * (-1 * D + 8 - (q : ℝ) / 2 * r₂) + 8 * (q : ℝ) ^ 2 * ((q : ℝ) - 1) * r₂ ^ 2
          = D ^ 2 - 16 * D + 64 - (q : ℝ) ^ 2 * r₂ ^ 2 / 4 := by rw [hD]; ring
        _ = (-1 * D + (q : ℝ) / 2 * r₂ + 8) * (-1 * D + 8 - (q : ℝ) / 2 * r₂) := by ring
  · simp only [Sum.elim_inr, PiLp.smul_apply, smul_eq_mul]; field_simp [hq0]; ring

/-- `scheffe2UMax q r₂` is an exact eigenvector of `scheffe2InfoBlockMatrix q r₁ r₂` with
eigenvalue `scheffe2LambdaMax q r₂`. -/
theorem toEuclideanLin_scheffe2UMax {q : ℕ} (hq : 2 ≤ q) {r₁ r₂ : ℝ}
    (hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1) :
    (scheffe2InfoBlockMatrix q r₁ r₂).toEuclideanLin (scheffe2UMax q r₂) =
      scheffe2LambdaMax q r₂ • scheffe2UMax q r₂ := by
  rw [scheffe2UMax_def, map_smul, scheffe2LambdaMax_def]
  have hv := toEuclideanLin_sumElim_eigvec_aux hq hsum
    (Real.sqrt (scheffe2Disc q r₂)) 1 (Or.inl rfl) (sqrt_scheffe2Disc_sq hq r₂)
  simp only [one_mul] at hv; rw [hv, smul_comm]

/-- `scheffe2UMin q r₂` is an exact eigenvector of `scheffe2InfoBlockMatrix q r₁ r₂` with
eigenvalue `scheffe2LambdaMin q r₂`. -/
theorem toEuclideanLin_scheffe2UMin {q : ℕ} (hq : 2 ≤ q) {r₁ r₂ : ℝ}
    (hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1) :
    (scheffe2InfoBlockMatrix q r₁ r₂).toEuclideanLin (scheffe2UMin q r₂) =
      scheffe2LambdaMin q r₂ • scheffe2UMin q r₂ := by
  rw [scheffe2UMin_def, map_smul, scheffe2LambdaMin_def]
  have hv := toEuclideanLin_sumElim_eigvec_aux hq hsum
    (Real.sqrt (scheffe2Disc q r₂)) (-1) (Or.inr rfl) (sqrt_scheffe2Disc_sq hq r₂)
  simp only [neg_one_mul] at hv; rw [hv, smul_comm]

/-- Quadratic form of `scheffe2InfoBlockMatrix q r₁ r₂` at `scheffe2UMax q r₂` equals
`scheffe2LambdaMax q r₂`. -/
theorem inner_toEuclideanLin_scheffe2UMax {q : ℕ} (hq : 2 ≤ q) {r₁ r₂ : ℝ} (hr₂ : 0 < r₂)
    (hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1) :
    ⟪scheffe2UMax q r₂, (scheffe2InfoBlockMatrix q r₁ r₂).toEuclideanLin (scheffe2UMax q r₂)⟫_ℝ =
      scheffe2LambdaMax q r₂ := by
  rw [toEuclideanLin_scheffe2UMax hq hsum, real_inner_smul_right,
    real_inner_self_eq_norm_sq, scheffe2UMax_norm hq hr₂, one_pow, mul_one]

/-- Quadratic form of `scheffe2InfoBlockMatrix q r₁ r₂` at `scheffe2UMin q r₂` equals
`scheffe2LambdaMin q r₂`. -/
theorem inner_toEuclideanLin_scheffe2UMin {q : ℕ} (hq : 2 ≤ q) {r₁ r₂ : ℝ} (hr₂ : 0 < r₂)
    (hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1) :
    ⟪scheffe2UMin q r₂, (scheffe2InfoBlockMatrix q r₁ r₂).toEuclideanLin (scheffe2UMin q r₂)⟫_ℝ =
      scheffe2LambdaMin q r₂ := by
  rw [toEuclideanLin_scheffe2UMin hq hsum, real_inner_smul_right,
    real_inner_self_eq_norm_sq, scheffe2UMin_norm hq hr₂, one_pow, mul_one]

private lemma quadForm_nonneg_of_pos_det {c₁₁ c₁₂ c₂₂ u₁ u₂ : ℝ}
    (hc₂₂ : 0 < c₂₂) (hdet : c₁₂ ^ 2 ≤ c₁₁ * c₂₂) :
    0 ≤ c₁₁ * u₁ ^ 2 + 2 * c₁₂ * u₁ * u₂ + c₂₂ * u₂ ^ 2 := by
  have hmul : 0 ≤ c₂₂ * (c₁₁ * u₁ ^ 2 + 2 * c₁₂ * u₁ * u₂ + c₂₂ * u₂ ^ 2) := by
    rw [show c₂₂ * (c₁₁ * u₁ ^ 2 + 2 * c₁₂ * u₁ * u₂ + c₂₂ * u₂ ^ 2) =
      (c₁₂ * u₁ + c₂₂ * u₂) ^ 2 + (c₁₁ * c₂₂ - c₁₂ ^ 2) * u₁ ^ 2 by ring]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg _))
  exact nonneg_of_mul_nonneg_right hmul hc₂₂

private lemma twoByTwo_quad_sandwich {a₁₁ c_low c_high a₂₂ μ L u₁ u₂ Q : ℝ}
    (hc_low : 0 < a₂₂ - μ) (hc_high : 0 < L - a₂₂)
    (hlow_det : c_low ^ 2 ≤ (a₁₁ - μ) * (a₂₂ - μ))
    (hhigh_det : c_high ^ 2 ≤ (L - a₁₁) * (L - a₂₂))
    (hQ_low : a₁₁ * u₁ ^ 2 + 2 * c_low * u₁ * u₂ + a₂₂ * u₂ ^ 2 ≤ Q)
    (hQ_high : Q ≤ a₁₁ * u₁ ^ 2 - 2 * c_high * u₁ * u₂ + a₂₂ * u₂ ^ 2) :
    μ * (u₁ ^ 2 + u₂ ^ 2) ≤ Q ∧ Q ≤ L * (u₁ ^ 2 + u₂ ^ 2) := by
  have h1 := quadForm_nonneg_of_pos_det (u₁ := u₁) (u₂ := u₂) hc_low hlow_det
  have h2 := quadForm_nonneg_of_pos_det (u₁ := u₁) (u₂ := u₂) hc_high hhigh_det
  have e1 : (a₁₁ - μ) * u₁ ^ 2 + 2 * c_low * u₁ * u₂ + (a₂₂ - μ) * u₂ ^ 2 =
      (a₁₁ * u₁ ^ 2 + 2 * c_low * u₁ * u₂ + a₂₂ * u₂ ^ 2) - μ * (u₁ ^ 2 + u₂ ^ 2) := by ring
  have e2 : (L - a₁₁) * u₁ ^ 2 + 2 * c_high * u₁ * u₂ + (L - a₂₂) * u₂ ^ 2 =
      L * (u₁ ^ 2 + u₂ ^ 2) - (a₁₁ * u₁ ^ 2 - 2 * c_high * u₁ * u₂ + a₂₂ * u₂ ^ 2) := by ring
  exact ⟨by linarith, by linarith⟩

private lemma scheffe2LambdaMin_lt_div_sixteen {q : ℕ} (hq : 2 ≤ q) {r₂ : ℝ} (hr₂ : 0 < r₂) :
    0 < r₂ / 16 - scheffe2LambdaMin q r₂ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hdiff : 16 * (q : ℝ) * (r₂ / 16 - scheffe2LambdaMin q r₂) =
      Real.sqrt (scheffe2Disc q r₂) - (8 - (q : ℝ) / 2 * r₂) := by
    rw [scheffe2LambdaMin_def]; field_simp [hq0.ne']; ring
  exact pos_of_mul_pos_right (hdiff ▸ sqrt_scheffe2Disc_sub_pos hq hr₂.ne') (by positivity)

private lemma div_sixteen_lt_scheffe2LambdaMax {q : ℕ} (hq : 2 ≤ q) {r₂ : ℝ} (hr₂ : 0 < r₂) :
    0 < scheffe2LambdaMax q r₂ - r₂ / 16 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hdiff : 16 * (q : ℝ) * (scheffe2LambdaMax q r₂ - r₂ / 16) =
      Real.sqrt (scheffe2Disc q r₂) + 8 - (q : ℝ) / 2 * r₂ := by
    rw [scheffe2LambdaMax_def]; field_simp [hq0.ne']; ring
  exact pos_of_mul_pos_right (hdiff ▸ sqrt_scheffe2Disc_add_pos hq hr₂.ne') (by positivity)

private lemma sum_sq_add_pairIdx (q : ℕ) (x : Fin q → ℝ) :
    (∑ p : PairIdx q, (x p.1.1 + x p.1.2) ^ 2) =
      ((q : ℝ) - 2) * (∑ i : Fin q, x i ^ 2) + (∑ i : Fin q, x i) ^ 2 := by
  have hsym := sum_double_symm (fun a b ↦ (x a + x b) ^ 2) (fun a b ↦ by ring)
  have hexp : ∀ a b : Fin q, (x a + x b) ^ 2 = x a ^ 2 + 2 * (x a * x b) + x b ^ 2 :=
    fun a b ↦ by ring
  have hdouble : (∑ a : Fin q, ∑ b : Fin q, (x a + x b) ^ 2) =
      2 * (q : ℝ) * (∑ i : Fin q, x i ^ 2) + 2 * (∑ i : Fin q, x i) ^ 2 := by
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  have hdiag : (∑ i : Fin q, (x i + x i) ^ 2) = 4 * ∑ i : Fin q, x i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

private lemma quadForm_scheffe2InfoBlockMatrix (q : ℕ) (r₁ r₂ : ℝ)
    (x : Fin q → ℝ) (y : PairIdx q → ℝ) :
    let v := WithLp.toLp 2 (Sum.elim x y)
    ⟪v, (scheffe2InfoBlockMatrix q r₁ r₂).toEuclideanLin v⟫_ℝ =
      (r₁ + (((q : ℝ) - 2) / 4) * r₂) * (∑ i : Fin q, x i ^ 2) +
        (r₂ / 4) * (∑ i : Fin q, x i) ^ 2 +
        (r₂ / 4) * (∑ p : PairIdx q, y p * (x p.1.1 + x p.1.2)) +
        (r₂ / 16) * (∑ p : PairIdx q, y p ^ 2) := by
  intro v
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, toEuclideanLin_toLp]
  dsimp only [v]; simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    scheffe2InfoBlockMatrix_mulVec_inl, scheffe2InfoBlockMatrix_mulVec_inr]
  have hcross : (∑ i : Fin q, x i * (r₂ / 8 * ∑ p : PairIdx q,
      if i = p.1.1 ∨ i = p.1.2 then y p else 0)) =
      r₂ / 8 * ∑ p : PairIdx q, y p * (x p.1.1 + x p.1.2) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hterm : ∀ i : Fin q, x i * (r₂ / 8 * if i = p.1.1 ∨ i = p.1.2 then y p else 0) =
        (if i = p.1.1 then r₂ / 8 * (y p * x i) else 0) +
          (if i = p.1.2 then r₂ / 8 * (y p * x i) else 0) := fun i ↦ by
      by_cases h1 : i = p.1.1 <;> by_cases h2 : i = p.1.2 <;>
        simp [h1, h2, p.2.ne, p.2.ne'] <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
  rw [show (∑ i : Fin q, x i * ((r₁ + (((q : ℝ) - 2) / 4) * r₂) * x i +
      (r₂ / 4) * (∑ j : Fin q, x j) +
      (r₂ / 8) * ∑ p : PairIdx q, if i = p.1.1 ∨ i = p.1.2 then y p else 0)) =
      (r₁ + (((q : ℝ) - 2) / 4) * r₂) * (∑ i : Fin q, x i ^ 2) +
        (r₂ / 4) * (∑ i : Fin q, x i) ^ 2 +
        (r₂ / 8) * (∑ p : PairIdx q, y p * (x p.1.1 + x p.1.2)) from by
      simp_rw [mul_add (x _), Finset.sum_add_distrib, hcross,
        show (∑ i : Fin q, x i * ((r₁ + (↑q - 2) / 4 * r₂) * x i)) =
          (r₁ + (↑q - 2) / 4 * r₂) * ∑ i : Fin q, x i ^ 2 from
          by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
        show (∑ i : Fin q, x i * (r₂ / 4 * ∑ j : Fin q, x j)) = r₂ / 4 * (∑ i : Fin q, x i) ^ 2
          from by rw [← Finset.sum_mul, sq]; ring],
    show (∑ p : PairIdx q, y p * ((r₂ / 8) * (x p.1.1 + x p.1.2) + (r₂ / 16) * y p)) =
      (r₂ / 8) * (∑ p : PairIdx q, y p * (x p.1.1 + x p.1.2)) +
        (r₂ / 16) * (∑ p : PairIdx q, y p ^ 2) from by
      simp_rw [mul_add (y _), Finset.sum_add_distrib,
        show (∑ p : PairIdx q, y p * (r₂ / 8 * (x p.1.1 + x p.1.2))) =
          r₂ / 8 * ∑ p : PairIdx q, y p * (x p.1.1 + x p.1.2) from
          by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring,
        show (∑ p : PairIdx q, y p * (r₂ / 16 * y p)) = r₂ / 16 * ∑ p : PairIdx q, y p ^ 2 from
          by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring,
        show (∑ p : PairIdx q, y p * (x p.1.1 + x p.1.2)) =
          (∑ p : PairIdx q, y p * x p.1.1) + (∑ p : PairIdx q, y p * x p.1.2) by
          simp_rw [mul_add, Finset.sum_add_distrib]]]
  ring

private lemma rayleigh_par_bound {q : ℕ} (hq : 2 ≤ q) {r₁ r₂ : ℝ} (hr₂ : 0 < r₂)
    (hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1) (α β : ℝ) :
    let w := WithLp.toLp 2 (Sum.elim (fun _ : Fin q ↦ α) (fun _ : PairIdx q ↦ β))
    scheffe2LambdaMin q r₂ * ‖w‖ ^ 2 ≤
        ⟪w, (scheffe2InfoBlockMatrix q r₁ r₂).toEuclideanLin w⟫_ℝ ∧
      ⟪w, (scheffe2InfoBlockMatrix q r₁ r₂).toEuclideanLin w⟫_ℝ ≤
        scheffe2LambdaMax q r₂ * ‖w‖ ^ 2 := by
  intro w
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : 0 < (q : ℝ) - 1 := by linarith
  have hne : NeZero q := ⟨by omega⟩
  set μ := scheffe2LambdaMin q r₂; set L := scheffe2LambdaMax q r₂
  set n₂ : ℝ := (q : ℝ) * ((q : ℝ) - 1) / 2; have hn₂ : 0 < n₂ := by positivity
  set u₁ := Real.sqrt (q : ℝ) * α; set u₂ := Real.sqrt n₂ * β
  have hw_norm : ‖w‖ ^ 2 = u₁ ^ 2 + u₂ ^ 2 := by
    dsimp only [w, u₁, u₂]; rw [norm_sq_sumElim_const, mul_pow, mul_pow,
      Real.sq_sqrt hq0.le, Real.sq_sqrt hn₂.le]
  set b₁₁ : ℝ := 1 / (q : ℝ); set b₂₂ : ℝ := r₂ / 16
  set b₁₂ : ℝ := (r₂ / 4) * Real.sqrt (((q : ℝ) - 1) / 2)
  have hquad : ⟪w, (scheffe2InfoBlockMatrix q r₁ r₂).toEuclideanLin w⟫_ℝ =
      b₁₁ * u₁ ^ 2 + 2 * b₁₂ * u₁ * u₂ + b₂₂ * u₂ ^ 2 := by
    dsimp only [w]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, toEuclideanLin_toLp,
      scheffe2InfoBlockMatrix_mulVec_const q hsum]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, card_pairIdx_cast]
    have hu₁₂ : u₁ ^ 2 = (q : ℝ) * α ^ 2 := by dsimp only [u₁]; rw [mul_pow, Real.sq_sqrt hq0.le]
    have hu₂₂ : u₂ ^ 2 = n₂ * β ^ 2 := by dsimp only [u₂]; rw [mul_pow, Real.sq_sqrt hn₂.le]
    have hu₁₂_prod : Real.sqrt (((q : ℝ) - 1) / 2) * (u₁ * u₂) = n₂ * (α * β) := by
      dsimp only [u₁, u₂]
      rw [show Real.sqrt (((q : ℝ) - 1) / 2) * (Real.sqrt (q : ℝ) * α * (Real.sqrt n₂ * β)) =
          (Real.sqrt (((q : ℝ) - 1) / 2) * Real.sqrt (q : ℝ) * Real.sqrt n₂) * (α * β) by ring,
        ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
        show ((q : ℝ) - 1) / 2 * (q : ℝ) * n₂ = n₂ ^ 2 by dsimp only [n₂]; ring,
        Real.sqrt_sq hn₂.le]
    rw [show b₁₁ * u₁ ^ 2 + 2 * b₁₂ * u₁ * u₂ + b₂₂ * u₂ ^ 2 =
        b₁₁ * u₁ ^ 2 + 2 * (r₂ / 4) * (Real.sqrt (((q : ℝ) - 1) / 2) * (u₁ * u₂)) + b₂₂ * u₂ ^ 2
        by dsimp only [b₁₂]; ring, hu₁₂, hu₂₂, hu₁₂_prod]
    dsimp only [b₁₁, b₂₂, n₂]; field_simp [hq0.ne']; ring
  have htr : b₁₁ + b₂₂ = μ + L := (scheffe2LambdaMin_add_scheffe2LambdaMax q r₂).symm
  have hdet : b₁₁ * b₂₂ - b₁₂ ^ 2 = μ * L := by
    dsimp only [b₁₁, b₁₂, b₂₂]; rw [mul_pow, Real.sq_sqrt (by positivity),
      scheffe2LambdaMin_mul_scheffe2LambdaMax hsum, r1_eq_of_sum hq0.ne' hsum]; ring
  rw [hw_norm]
  exact twoByTwo_quad_sandwich (a₁₁ := b₁₁) (c_low := b₁₂) (c_high := -b₁₂) (a₂₂ := b₂₂)
    (μ := μ) (L := L) (scheffe2LambdaMin_lt_div_sixteen hq hr₂)
    (div_sixteen_lt_scheffe2LambdaMax hq hr₂)
    (by have h0 : (b₁₁ - μ) * (b₂₂ - μ) - b₁₂ ^ 2 = 0 := by linear_combination hdet - μ * htr
        linarith)
    (by have h0 : (L - b₁₁) * (L - b₂₂) - (-b₁₂) ^ 2 = 0 := by linear_combination hdet - L * htr
        linarith)
    hquad.ge (by simpa [sub_neg_eq_add] using hquad.le)

private lemma rayleigh_perp_bound {q : ℕ} (hq : 2 ≤ q) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1)
    {x : Fin q → ℝ} (hx : ∑ i : Fin q, x i = 0) (y : PairIdx q → ℝ) :
    let w := WithLp.toLp 2 (Sum.elim x y)
    scheffe2LambdaMin q r₂ * ‖w‖ ^ 2 ≤
        ⟪w, (scheffe2InfoBlockMatrix q r₁ r₂).toEuclideanLin w⟫_ℝ ∧
      ⟪w, (scheffe2InfoBlockMatrix q r₁ r₂).toEuclideanLin w⟫_ℝ ≤
        scheffe2LambdaMax q r₂ * ‖w‖ ^ 2 := by
  intro w
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hne : NeZero q := ⟨by omega⟩
  set μ := scheffe2LambdaMin q r₂; set L := scheffe2LambdaMax q r₂
  have hμ_pos : 0 < μ := scheffe2LambdaMin_pos hq hr₁ hr₂ hsum
  have hL_pos : 0 < L := scheffe2LambdaMax_pos hq hr₂
  set u₁ : ℝ := Real.sqrt (∑ i : Fin q, x i ^ 2); set u₂ : ℝ := Real.sqrt (∑ p : PairIdx q, y p ^ 2)
  have hSx_nn : 0 ≤ ∑ i : Fin q, x i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSy_nn : 0 ≤ ∑ p : PairIdx q, y p ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hw_norm : ‖w‖ ^ 2 = u₁ ^ 2 + u₂ ^ 2 := by
    dsimp only [w, u₁, u₂]; rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
      Real.sq_sqrt hSx_nn, Real.sq_sqrt hSy_nn]; simp [Real.norm_eq_abs, sq_abs]
  have hcs : |∑ p : PairIdx q, y p * (x p.1.1 + x p.1.2)| ≤
      Real.sqrt ((q : ℝ) - 2) * (u₁ * u₂) := by
    have hsq_cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y (fun p ↦ x p.1.1 + x p.1.2)
    rw [sum_sq_add_pairIdx, hx, zero_pow two_ne_zero, add_zero] at hsq_cs
    have hrhs : (∑ p : PairIdx q, y p ^ 2) * (((q : ℝ) - 2) * ∑ i : Fin q, x i ^ 2) =
        (Real.sqrt ((q : ℝ) - 2) * (u₁ * u₂)) ^ 2 := by
      dsimp only [u₁, u₂]; rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith),
        Real.sq_sqrt hSx_nn, Real.sq_sqrt hSy_nn]; ring
    rw [hrhs, ← sq_abs] at hsq_cs; exact (abs_le_of_sq_le_sq' hsq_cs (by positivity)).2
  have hquad_eq : ⟪w, (scheffe2InfoBlockMatrix q r₁ r₂).toEuclideanLin w⟫_ℝ =
      (r₁ + (((q : ℝ) - 2) / 4) * r₂) * u₁ ^ 2 +
        (r₂ / 4) * (∑ p : PairIdx q, y p * (x p.1.1 + x p.1.2)) + (r₂ / 16) * u₂ ^ 2 := by
    dsimp only [w, u₁, u₂]; rw [quadForm_scheffe2InfoBlockMatrix, hx, zero_pow two_ne_zero,
      mul_zero, add_zero, Real.sq_sqrt hSx_nn, Real.sq_sqrt hSy_nn]
  set a₁₁ : ℝ := r₁ + (((q : ℝ) - 2) / 4) * r₂; set a₂₂ : ℝ := r₂ / 16
  set a₁₂ : ℝ := (r₂ / 8) * Real.sqrt ((q : ℝ) - 2)
  have hbounds := abs_le.mp hcs; have hr₁' := r1_eq_of_sum hq0.ne' hsum
  have htr_sum : a₁₁ + a₂₂ = μ + L - (q : ℝ) * r₂ / 4 := by
    dsimp only [a₁₁, a₂₂, μ, L]; rw [scheffe2LambdaMin_add_scheffe2LambdaMax q r₂, hr₁']; ring
  have hdet_prod : a₁₁ * a₂₂ - a₁₂ ^ 2 = μ * L := by
    dsimp only [a₁₁, a₁₂, a₂₂, μ, L]
    rw [mul_pow, Real.sq_sqrt (by linarith), scheffe2LambdaMin_mul_scheffe2LambdaMax hsum, hr₁']
    ring
  rw [hw_norm]
  exact twoByTwo_quad_sandwich (a₁₁ := a₁₁) (c_low := -a₁₂) (c_high := -a₁₂) (a₂₂ := a₂₂)
    (μ := μ) (L := L) (scheffe2LambdaMin_lt_div_sixteen hq hr₂)
    (div_sixteen_lt_scheffe2LambdaMax hq hr₂)
    (by have hid : (a₁₁ - μ) * (a₂₂ - μ) - (-a₁₂) ^ 2 = (q : ℝ) * r₂ / 4 * μ := by
          linear_combination hdet_prod - μ * htr_sum
        have hp : 0 < (q : ℝ) * r₂ / 4 * μ := by positivity
        linarith)
    (by have hid : (L - a₁₁) * (L - a₂₂) - (-a₁₂) ^ 2 = (q : ℝ) * r₂ / 4 * L := by
          linear_combination hdet_prod - L * htr_sum
        have hp : 0 < (q : ℝ) * r₂ / 4 * L := by positivity
        linarith)
    (by rw [hquad_eq]; dsimp only [a₁₁, a₁₂, a₂₂]
        linarith [mul_le_mul_of_nonneg_left hbounds.1 (by positivity : 0 ≤ r₂ / 4)])
    (by rw [hquad_eq]; dsimp only [a₁₁, a₁₂, a₂₂]
        linarith [mul_le_mul_of_nonneg_left hbounds.2 (by positivity : 0 ≤ r₂ / 4)])

/-- **Global Rayleigh quotient sandwich** for `scheffe2InfoBlockMatrix q r₁ r₂` (`q ≥ 2`, `r₁ > 0`,
`r₂ > 0`, `q r₁ + C(q, 2) r₂ = 1`): for every `w : EuclideanSpace ℝ (Scheffe2Idx q)`,
`scheffe2LambdaMin q r₂ * ‖w‖ ^ 2 ≤ ⟪w, M w⟫_ℝ ≤ scheffe2LambdaMax q r₂ * ‖w‖ ^ 2`. -/
theorem rayleigh_scheffe2InfoBlockMatrix {q : ℕ} (hq : 2 ≤ q) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1)
    (w : EuclideanSpace ℝ (Scheffe2Idx q)) :
    scheffe2LambdaMin q r₂ * ‖w‖ ^ 2 ≤
        ⟪w, (scheffe2InfoBlockMatrix q r₁ r₂).toEuclideanLin w⟫_ℝ ∧
      ⟪w, (scheffe2InfoBlockMatrix q r₁ r₂).toEuclideanLin w⟫_ℝ ≤
        scheffe2LambdaMax q r₂ * ‖w‖ ^ 2 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : 0 < (q : ℝ) - 1 := by linarith
  have hne : NeZero q := ⟨by omega⟩
  have hn₂ : (Fintype.card (PairIdx q) : ℝ) ≠ 0 := by rw [card_pairIdx_cast]; positivity
  let α : ℝ := (∑ i : Fin q, w (Sum.inl i)) / (q : ℝ)
  let β : ℝ := (∑ p : PairIdx q, w (Sum.inr p)) / (Fintype.card (PairIdx q) : ℝ)
  let w_par : EuclideanSpace ℝ (Scheffe2Idx q) :=
    WithLp.toLp 2 (Sum.elim (fun _ : Fin q ↦ α) (fun _ : PairIdx q ↦ β))
  let w_perp : EuclideanSpace ℝ (Scheffe2Idx q) :=
    WithLp.toLp 2 (Sum.elim (fun i ↦ w (Sum.inl i) - α) (fun p ↦ w (Sum.inr p) - β))
  have hx_sum : ∑ i : Fin q, (w (Sum.inl i) - α) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, α]; field_simp [hq0.ne']; ring
  have hy_sum : ∑ p : PairIdx q, (w (Sum.inr p) - β) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, β]
    field_simp [hn₂]; ring
  have hw_eq : w = w_par + w_perp := by ext (i | p) <;> simp [w_par, w_perp]
  have horth : ∀ u v : ℝ,
      ⟪WithLp.toLp 2 (Sum.elim (fun _ : Fin q ↦ u) (fun _ : PairIdx q ↦ v)), w_perp⟫_ℝ = 0 := by
    intro u v; rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    dsimp only [w_perp]; simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      ← Finset.mul_sum, hx_sum, hy_sum, mul_zero, add_zero]
  have hnorm_split : ‖w‖ ^ 2 = ‖w_par‖ ^ 2 + ‖w_perp‖ ^ 2 := by
    rw [hw_eq, norm_add_sq_real, horth α β, mul_zero, add_zero]
  have horth_M : ⟪w_perp, (scheffe2InfoBlockMatrix q r₁ r₂).toEuclideanLin w_par⟫_ℝ = 0 := by
    dsimp only [w_par]; rw [toEuclideanLin_toLp, scheffe2InfoBlockMatrix_mulVec_const q hsum,
      real_inner_comm]; exact horth _ _
  have hsymm : ⟪w_par, (scheffe2InfoBlockMatrix q r₁ r₂).toEuclideanLin w_perp⟫_ℝ =
      ⟪w_perp, (scheffe2InfoBlockMatrix q r₁ r₂).toEuclideanLin w_par⟫_ℝ :=
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (scheffe2InfoBlockMatrix_isHermitian q r₁ r₂) w_par w_perp).symm.trans (real_inner_comm _ _)
  have hquad_split : ⟪w, (scheffe2InfoBlockMatrix q r₁ r₂).toEuclideanLin w⟫_ℝ =
      ⟪w_par, (scheffe2InfoBlockMatrix q r₁ r₂).toEuclideanLin w_par⟫_ℝ +
        ⟪w_perp, (scheffe2InfoBlockMatrix q r₁ r₂).toEuclideanLin w_perp⟫_ℝ := by
    rw [hw_eq, map_add, inner_add_left, inner_add_right, inner_add_right, horth_M, hsymm, horth_M]
    ring
  have hpar := rayleigh_par_bound hq hr₂ hsum α β
  have hperp := rayleigh_perp_bound hq hr₁ hr₂ hsum hx_sum (fun p ↦ w (Sum.inr p) - β)
  rw [hnorm_split, hquad_split]; constructor <;> linarith [hpar.1, hpar.2, hperp.1, hperp.2]

/-- Positive definiteness of `scheffe2InfoBlockMatrix q r₁ r₂` for `q ≥ 2`, `r₁ > 0`, `r₂ > 0`, and
`q r₁ + C(q, 2) r₂ = 1`. -/
theorem scheffe2InfoBlockMatrix_posDef {q : ℕ} (hq : 2 ≤ q) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1) :
    (scheffe2InfoBlockMatrix q r₁ r₂).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨scheffe2InfoBlockMatrix_isHermitian q r₁ r₂, fun {v} hv ↦ ?_⟩
  let w : EuclideanSpace ℝ (Scheffe2Idx q) := WithLp.toLp 2 v
  have hw_ne : w ≠ 0 := fun h0 ↦ hv (by simpa [w] using congrArg WithLp.ofLp h0)
  have hinner : ⟪w, (scheffe2InfoBlockMatrix q r₁ r₂).toEuclideanLin w⟫_ℝ =
      star v ⬝ᵥ (scheffe2InfoBlockMatrix q r₁ r₂ *ᵥ v) := by
    simp [w, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
  rw [← hinner]
  exact (mul_pos (scheffe2LambdaMin_pos hq hr₁ hr₂ hsum)
    (sq_pos_of_pos (norm_pos_iff.mpr hw_ne))).trans_le
    (rayleigh_scheffe2InfoBlockMatrix hq hr₁ hr₂ hsum w).1

/-- Exact `l2CondNumber` formula `scheffe2LambdaMax q r₂ / scheffe2LambdaMin q r₂` for
`scheffe2InfoBlockMatrix q r₁ r₂` (`q ≥ 2`, `r₁ > 0`, `r₂ > 0`, `q r₁ + C(q, 2) r₂ = 1`). -/
theorem l2CondNumber_scheffe2InfoBlockMatrix {q : ℕ} (hq : 2 ≤ q) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hsum : (q : ℝ) * r₁ + (Fintype.card (PairIdx q) : ℝ) * r₂ = 1) :
    (scheffe2InfoBlockMatrix q r₁ r₂).l2CondNumber =
      scheffe2LambdaMax q r₂ / scheffe2LambdaMin q r₂ :=
  let _ : Nonempty (Scheffe2Idx q) := ⟨Sum.inl ⟨0, by omega⟩⟩
  l2CondNumber_eq_of_rayleigh_attained (scheffe2InfoBlockMatrix_posDef hq hr₁ hr₂ hsum)
    (rayleigh_scheffe2InfoBlockMatrix hq hr₁ hr₂ hsum) (scheffe2UMax_norm hq hr₂)
    (scheffe2UMin_norm hq hr₂) (inner_toEuclideanLin_scheffe2UMax hq hr₂ hsum)
    (inner_toEuclideanLin_scheffe2UMin hq hr₂ hsum)

end SpectrumAndRayleigh

/-! ### 4. Cross-Product Sum and Exact Unit Eigenvector Inner Products -/

section CrossSumAndInnerProducts

/-- Sum of pairwise products `∑_{i < j} x_i x_j` on `Fin q → ℝ`. -/
def scheffe2CrossSum (q : ℕ) (x : Fin q → ℝ) : ℝ := ∑ p : PairIdx q, x p.1.1 * x p.1.2
theorem scheffe2CrossSum_def (q : ℕ) (x : Fin q → ℝ) :
    scheffe2CrossSum q x = ∑ p : PairIdx q, x p.1.1 * x p.1.2 := rfl

/-- Fundamental identity `2 * ∑_{i < j} x_i x_j = (∑ i, x_i)^2 - ∑ i, x_i^2`. -/
theorem two_mul_scheffe2CrossSum (q : ℕ) (x : Fin q → ℝ) :
    2 * scheffe2CrossSum q x = (∑ i : Fin q, x i) ^ 2 - ∑ i : Fin q, x i ^ 2 := by
  have hsym := sum_double_symm (fun a b ↦ x a * x b) (fun a b ↦ mul_comm _ _)
  have hsq : (∑ i : Fin q, x i) ^ 2 = ∑ a : Fin q, ∑ b : Fin q, x a * x b := by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
  simp_rw [← sq] at hsym; rw [← hsq, ← scheffe2CrossSum_def] at hsym; linarith

/-- On the nonnegative orthant (in particular on `stdSimplexSet q`), `0 ≤ scheffe2CrossSum q x`. -/
theorem scheffe2CrossSum_nonneg {q : ℕ} {x : Fin q → ℝ} (hx : ∀ i : Fin q, 0 ≤ x i) :
    0 ≤ scheffe2CrossSum q x := by
  rw [scheffe2CrossSum_def]; exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hx p.1.1) (hx p.1.2)

/-- For `q = 2` and `x ∈ stdSimplexSet 2`, `scheffe2CrossSum 2 x ≤ 1 / 4`. -/
theorem scheffe2CrossSum_two_le {x : Fin 2 → ℝ} (hx : x ∈ stdSimplexSet 2) :
    scheffe2CrossSum 2 x ≤ 1 / 4 := by
  have hsum : x 0 + x 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_eq_one_of_mem_stdSimplexSet hx
  have h2 := two_mul_scheffe2CrossSum 2 x
  rw [Fin.sum_univ_two, Fin.sum_univ_two, hsum] at h2; nlinarith [sq_nonneg (x 0 - x 1)]

/-- At every pure-component vertex `simplexVertex q i`, `scheffe2CrossSum` vanishes. -/
theorem scheffe2CrossSum_simplexVertex (q : ℕ) (i : Fin q) :
    scheffe2CrossSum q (simplexVertex q i).1 = 0 := by
  rw [scheffe2CrossSum_def]
  exact Finset.sum_eq_zero fun p _ ↦ by
    have h := congrFun (scheffe2Map_simplexVertex q i) (Sum.inr p); simpa [scheffe2Map_inr] using h

/-- At every edge midpoint `simplexMidpoint q p`, `scheffe2CrossSum` equals `1 / 4`. -/
theorem scheffe2CrossSum_simplexMidpoint (q : ℕ) (p : PairIdx q) :
    scheffe2CrossSum q (simplexMidpoint q p).1 = 1 / 4 := by
  rw [scheffe2CrossSum_def, Finset.sum_eq_single p]
  · simpa [scheffe2Map_inr] using scheffe2Map_simplexMidpoint_inr q p p
  · intro p' _ hp'; simpa [scheffe2Map_inr, hp'] using scheffe2Map_simplexMidpoint_inr q p p'
  · simp

private lemma inner_sumElim_scheffe2Map_sq {q : ℕ} (r₂ a c : ℝ) (hc : 0 < c)
    (x : ↥(stdSimplexSet q)) :
    ⟪(Real.sqrt c)⁻¹ •
        WithLp.toLp 2 (Sum.elim (fun _ : Fin q ↦ a) (fun _ : PairIdx q ↦ 4 * (q : ℝ) * r₂)),
      WithLp.toLp 2 (scheffe2Map q x.1)⟫_ℝ ^ 2 =
      (a + 4 * (q : ℝ) * r₂ * scheffe2CrossSum q x.1) ^ 2 / c := by
  have hinner : ⟪(Real.sqrt c)⁻¹ •
        WithLp.toLp 2 (Sum.elim (fun _ : Fin q ↦ a) (fun _ : PairIdx q ↦ 4 * (q : ℝ) * r₂)),
      WithLp.toLp 2 (scheffe2Map q x.1)⟫_ℝ =
      (Real.sqrt c)⁻¹ * (a + 4 * (q : ℝ) * r₂ * scheffe2CrossSum q x.1) := by
    rw [real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm, WithLp.ofLp_toLp, WithLp.ofLp_toLp, dotProduct, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, scheffe2Map_inl, scheffe2Map_inr,
      ← Finset.mul_sum, stdSimplexSet_coe_sum, mul_one, ← scheffe2CrossSum_def]
  rw [hinner, mul_pow, inv_pow, Real.sq_sqrt hc.le, inv_mul_eq_div]

/-- Exact squared projection `⟪scheffe2UMax q r₂, scheffe2Map q x.1⟫_ℝ ^ 2` for any
`x : ↥(stdSimplexSet q)` in terms of `scheffe2CrossSum q x.1`. -/
theorem inner_scheffe2UMax_sq {q : ℕ} (hq : 2 ≤ q) {r₂ : ℝ} (hr₂ : 0 < r₂)
    (x : ↥(stdSimplexSet q)) :
    ⟪scheffe2UMax q r₂, WithLp.toLp 2 (scheffe2Map q x.1)⟫_ℝ ^ 2 =
      (Real.sqrt (scheffe2Disc q r₂) + 8 - (q : ℝ) / 2 * r₂ +
          4 * (q : ℝ) * r₂ * scheffe2CrossSum q x.1) ^ 2 /
        (2 * (q : ℝ) * Real.sqrt (scheffe2Disc q r₂) *
          (Real.sqrt (scheffe2Disc q r₂) + 8 - (q : ℝ) / 2 * r₂)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hD := Real.sqrt_pos.mpr (scheffe2Disc_pos hq r₂)
  have hadd := sqrt_scheffe2Disc_add_pos hq hr₂.ne'
  rw [scheffe2UMax_def]; exact inner_sumElim_scheffe2Map_sq r₂ _ _ (by positivity) x

/-- Exact squared projection `⟪scheffe2UMin q r₂, scheffe2Map q x.1⟫_ℝ ^ 2` for any
`x : ↥(stdSimplexSet q)` in terms of `scheffe2CrossSum q x.1`. -/
theorem inner_scheffe2UMin_sq {q : ℕ} (hq : 2 ≤ q) {r₂ : ℝ} (hr₂ : 0 < r₂)
    (x : ↥(stdSimplexSet q)) :
    ⟪scheffe2UMin q r₂, WithLp.toLp 2 (scheffe2Map q x.1)⟫_ℝ ^ 2 =
      (-Real.sqrt (scheffe2Disc q r₂) + 8 - (q : ℝ) / 2 * r₂ +
          4 * (q : ℝ) * r₂ * scheffe2CrossSum q x.1) ^ 2 /
        (2 * (q : ℝ) * Real.sqrt (scheffe2Disc q r₂) *
          (Real.sqrt (scheffe2Disc q r₂) - (8 - (q : ℝ) / 2 * r₂))) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hD := Real.sqrt_pos.mpr (scheffe2Disc_pos hq r₂)
  have hsub := sqrt_scheffe2Disc_sub_pos hq hr₂.ne'
  rw [scheffe2UMin_def]; exact inner_sumElim_scheffe2Map_sq r₂ _ _ (by positivity) x

end CrossSumAndInnerProducts

end Papers.arxiv_2210_07922
