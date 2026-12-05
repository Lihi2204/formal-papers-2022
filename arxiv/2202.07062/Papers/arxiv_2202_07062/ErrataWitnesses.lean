module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Casazza, Ian Campbell, Tin T.
   Tran, "The core of a Grassmannian frame", arXiv:2202.07062v1, https://arxiv.org/abs/2202.07062,
   DOI: https://doi.org/10.1007/s00041-023-09998-y. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07062.CoreTheory

/-!
# Errata Witnesses and Sharpness Edge Cases for Grassmannian Frame Cores

Counterexamples and sharpness witnesses under standard Lean axioms accompanying the statement
discrepancies and boundary guards documented in `README.md#formalization-notes` for Casazza,
Campbell, and Tran,
*The core of a Grassmannian frame* (`main.tex`,
`arXiv:2202.07062v1`), complementing `Papers.arxiv_2202_07062`:

1. **Self-coherence isolability vs. Lemma `lem0`** (`main.tex` lines 180, 187):
   defining isolability via `setCoherence (insert x' (X.erase x))` (`IsIsolableSelfCoh`) fails to
   satisfy Lemma `lem0` on the two-vector unit-norm set `{(1, 0), (1/2, √3/2)}` in
   `EuclideanSpace ℝ (Fin 2)`, where `setCoherence X = 1 / 2 > 0` and `(1, 0)` is deficient yet
   not `IsIsolableSelfCoh`.
2. **Parameter range `α ∈ [1 / 2, 1)` in the Section 3 example** (`main.tex` lines 214–220):
   at `α = 1 / 3`, `isolableNonDeficientExample (1 / 3)` has coherence `7 / 9 ≠ 1 / 3`, and
   `(0, 0, 1)` is deficient because its `(7 / 9)`-neighbors are empty.
3. **1D singleton `(1, 1)` ETF boundary case** (`main.tex` lines 260, 275, 291):
   `singletonFinOneSet` is a `(1, 1)` ETF and Grassmannian frame with coherence `0`, yet
   `frameCore singletonFinOneSet = ∅` and the intersection of `coreIter singletonFinOneSet k` over
   `k ≥ 1` is empty, showing that `2 ≤ X.card` is required in `thmcore2`, `thm2` part (1), and the
   ETF core theorem.
4. **Sharpness of `setCoherence Y = setCoherence X` in
   `subset_frameCore_of_isolableVectors_eq_empty`** (`main.tex` line 277): for general unit-norm
   sets `Y = {e₀, e₁}` inside `X = {e₀, e₁, (1/2, 0, √3/2)}` in `EuclideanSpace ℝ (Fin 3)`,
   `isolableVectors Y = ∅` and `setCoherence Y < setCoherence X`, while `isolableVectors X = X`,
   `frameCore X = ∅`, and `¬ Y ⊆ frameCore X` (`X` itself has positive coherence and is not
   Grassmannian).
5. **1D antipodal `(2, 1)` ETF boundary case in `lem2`** (`main.tex` lines 300–305):
   `signPairFinOne` is an ETF with coherence `1`, yet `x ∈ alphaNeighbors signPairFinOne 1 x`
   for every `x ∈ signPairFinOne`, so `alphaNeighbors signPairFinOne 1 x ≠ signPairFinOne.erase x`.
6. **Orthonormal-basis boundary case `m = n` in the Complement Eigenvalue Theorem** (`main.tex`
   line 379): the standard orthonormal basis of `EuclideanSpace ℝ (Fin 2)` has largest
   frame-operator eigenvalue `1` with multiplicity `k = 2` (`2 - k = 0`), and no unit-norm
   family exists in `EuclideanSpace ℝ (Fin 0)`.
7. **Orthonormal-basis boundary case `m = n` in `thm_NM`** (`main.tex` line 442):
   `EuclideanSpace.basisFun (Fin 2) ℝ` is `1`-Grassmannian in
   `funtfSet ℝ (Fin 2) (EuclideanSpace ℝ (Fin 2))`, while
   `funtfSet ℝ (Fin 2) (EuclideanSpace ℝ (Fin (2 - 2))) = ∅`.
8. **Sharpness of `n ≥ 2` and `n > 2`** (`main.tex` lines 454, 504, 518): an explicit `(3, 1)`
   real ETF exists in `EuclideanSpace ℝ (Fin 1)` (showing `n ≥ 2` is sharp for nonexistence of
   `(n + 2, n)` ETFs), and `planarHarmonicFrame 4` as well as `mubUnionFrame` are tight
   Grassmannian frames of `2 + 2 = 4` vectors in `EuclideanSpace ℝ (Fin 2)` (showing `n > 2` is
   sharp for nonexistence of tight `(n + 2, n)` Grassmannian frames).

## Main declarations

* Self-coherence isolability (`Papers.arxiv_2202_07062`): `IsIsolableSelfCoh`,
  `isIsolableSelfCoh_def`, `isIsolableSelfCoh_iff`,
  `not_isIsolableSelfCoh_of_isDeficient_two_finTwo`.
* Example behavior at `α = 1 / 3` (`Papers.arxiv_2202_07062`):
  `norm_eq_one_of_mem_isolableNonDeficientExample_one_third`,
  `setCoherence_isolableNonDeficientExample_one_third`,
  `isDeficient_isolableNonDeficientExample_one_third`.
* Singleton `(1, 1)` ETF boundary witness (`Papers.arxiv_2202_07062`): `singletonFinOneSet`,
  `singletonFinOneSet_def`, `isETF_singletonFinOneSet`, `isGrassmannian_singletonFinOneSet`,
  `setCoherence_singletonFinOneSet_eq_zero`, `coreIter_singletonFinOneSet_one`,
  `frameCore_singletonFinOneSet_eq_empty`, `iInter_ge_one_coreIter_singletonFinOneSet_eq_empty`,
  `frameCore_singletonFinOneSet_ne_self`.
* Sharpness of `setCoherence Y = setCoherence X` on unit-norm finite sets
  (`Papers.arxiv_2202_07062`): `exists_subset_isolableVectors_empty_not_subset_frameCore`.
* `(2, 1)` ETF boundary witness (`Papers.arxiv_2202_07062`): `signPairFinOne`,
  `signPairFinOne_def`, `isUnitNormTight_signPairFinOne`, `isETF_signPairFinOne`,
  `setCoherence_signPairFinOne`, `alphaNeighbors_signPairFinOne_ne_erase`.
* `m = n` complement boundary witnesses (`Papers.arxiv_2202_07062`):
  `not_exists_complement_unit_of_stdOrthonormalBasis_finTwo`,
  `exists_oneGrassmannian_empty_complement_finTwo`.
* Dimensional sharpness witnesses (`Papers.arxiv_2202_07062`): `exists_isETF_three_finOne`,
  `isGrassmannian_mubUnionFrame`, `exists_tight_isGrassmannian_four_finTwo`.

## Source correspondence

Corresponds to statement discrepancies and sharpness remarks in
`main.tex` (`arXiv:2202.07062v1`):
* Lines 180 and 187: `IsIsolableSelfCoh`,
  `not_isIsolableSelfCoh_of_isDeficient_two_finTwo`.
* Lines 214–220 (Section 3 Example): `setCoherence_isolableNonDeficientExample_one_third`,
  `isDeficient_isolableNonDeficientExample_one_third`.
* Lines 260, 275 ( part 1), and 291 (ETF core theorem):
  `singletonFinOneSet`, `isETF_singletonFinOneSet`, `isGrassmannian_singletonFinOneSet`,
  `setCoherence_singletonFinOneSet_eq_zero`, `coreIter_singletonFinOneSet_one`,
  `frameCore_singletonFinOneSet_eq_empty`, `iInter_ge_one_coreIter_singletonFinOneSet_eq_empty`,
  `frameCore_singletonFinOneSet_ne_self`.
* Line 277 (sharpness of `setCoherence Y = setCoherence X` in
  `subset_frameCore_of_isolableVectors_eq_empty`):
  `exists_subset_isolableVectors_empty_not_subset_frameCore`.
* Lines 300–305: `signPairFinOne`, `isUnitNormTight_signPairFinOne`,
  `isETF_signPairFinOne`, `setCoherence_signPairFinOne`, `alphaNeighbors_signPairFinOne_ne_erase`.
* Line 379 (Complement Eigenvalue Theorem):
  `not_exists_complement_unit_of_stdOrthonormalBasis_finTwo`.
* Line 442: `exists_oneGrassmannian_empty_complement_finTwo`.
* Lines 454, 504, and 518 (sharpness of `n ≥ 2` and `n > 2`): `exists_isETF_three_finOne`,
  `isGrassmannian_mubUnionFrame`, `exists_tight_isGrassmannian_four_finTwo`.

## Formalization Notes

Documents statement discrepancies, omitted boundary guards (`2 ≤ X.card`, `α < 1` / `2 ≤ finrank`,
`1 < λ₁`, `n < m`), and sharp dimensional thresholds (`n ≥ 2`, `n > 2`) in
`main.tex` (`arXiv:2202.07062v1`).
-/

@[expose] public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace

namespace Papers.arxiv_2202_07062

open FiniteFrame PaperLib.FiniteFrame

/-! ### Coordinate Helpers -/

section Helpers

private lemma norm_sq_finOne (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ ^ 2 = x 0 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma inner_finOne (x y : EuclideanSpace ℝ (Fin 1)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]
  simp [RCLike.inner_apply, mul_comm]

private lemma norm_toLp_finOne_eq_one {a : ℝ} (h : a ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![a] : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![a] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 := by
    rw [norm_sq_finOne]
    exact h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a] : EuclideanSpace ℝ (Fin 1))]

private lemma norm_sq_finTwo (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma inner_finTwo (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

private lemma norm_toLp_finTwo_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [norm_sq_finTwo]
    exact h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))]

private lemma norm_sq_finThree (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma inner_toLp_finThree (a b c d e f : ℝ) :
    ⟪(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)),
      (WithLp.toLp 2 ![d, e, f] : EuclideanSpace ℝ (Fin 3))⟫_ℝ = a * d + b * e + c * f := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  change d * a + e * b + f * c = a * d + b * e + c * f
  ring

private lemma norm_toLp_finThree_eq_one {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [norm_sq_finThree]
    exact h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))]

private lemma ne_of_coord_finOne {u v : EuclideanSpace ℝ (Fin 1)} (h : u 0 ≠ v 0) :
    u ≠ v := fun heq ↦ h (congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) heq)

private lemma ne_of_coord_finTwo {u v : EuclideanSpace ℝ (Fin 2)} (i : Fin 2) (h : u i ≠ v i) :
    u ≠ v := fun heq ↦ h (congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) heq)

private lemma ne_of_coord_finThree {u v : EuclideanSpace ℝ (Fin 3)} (i : Fin 3) (h : u i ≠ v i) :
    u ≠ v := fun heq ↦ h (congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w i) heq)

private lemma isDeficient_of_card_erase_lt_finrank {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq E]
    {X : Finset E} {x : E} (hx_norm : ‖x‖ = 1) (hcoh : setCoherence X < 1)
    (hlt : (X.erase x).card < finrank ℝ E) :
    IsDeficient X x := by
  rw [isDeficient_iff]
  intro htop
  have hfin_le : finrank ℝ E ≤ (alphaNeighbors X (setCoherence X) x).card := by
    calc finrank ℝ E
        = finrank ℝ (⊤ : Submodule ℝ E) := (finrank_top ℝ E).symm
      _ = finrank ℝ (Submodule.span ℝ (alphaNeighbors X (setCoherence X) x : Set E)) := by
          rw [htop]
      _ ≤ (alphaNeighbors X (setCoherence X) x).card :=
          finrank_span_finset_le_card (alphaNeighbors X (setCoherence X) x)
  have hcard_le : (alphaNeighbors X (setCoherence X) x).card ≤ (X.erase x).card :=
    card_alphaNeighbors_le_card_erase hx_norm hcoh
  omega

end Helpers

/-! ### 1. Self-Coherence Isolability on Two-Element Unit-Norm Sets -/

section NaiveIsolability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Self-coherence variant of isolability: `x` is self-coherence isolable in `X` if for every
`ε > 0`, there is a unit vector `x'` with `‖x - x'‖ < ε` such that `x'` is isolated in
`insert x' (X.erase x)`, comparing inner products against `setCoherence (insert x' (X.erase x))`
rather than `setCoherence X`. -/
def IsIsolableSelfCoh (X : Finset E) (x : E) : Prop := by
  classical
  exact ∀ ε > 0, ∃ x' : E, ‖x'‖ = 1 ∧ ‖x - x'‖ < ε ∧ IsIsolated (insert x' (X.erase x)) x'

/-- Definitional equation for `IsIsolableSelfCoh`. -/
theorem isIsolableSelfCoh_def (X : Finset E) (x : E) :
    IsIsolableSelfCoh X x = by
      classical
      exact ∀ ε > 0, ∃ x' : E, ‖x'‖ = 1 ∧ ‖x - x'‖ < ε ∧
        IsIsolated (insert x' (X.erase x)) x' :=
  rfl

/-- Characterization of `IsIsolableSelfCoh`. -/
@[simp, grind =]
theorem isIsolableSelfCoh_iff [DecidableEq E] {X : Finset E} {x : E} :
    IsIsolableSelfCoh X x ↔
      ∀ ε > 0, ∃ x' : E, ‖x'‖ = 1 ∧ ‖x - x'‖ < ε ∧
        IsIsolated (insert x' (X.erase x)) x' := by
  rw [isIsolableSelfCoh_def]
  congr!

/-- Counterexample showing that a deficient vector in a unit-norm set of positive coherence need
not satisfy `IsIsolableSelfCoh`: the two-vector unit-norm set `{(1, 0), (1/2, √3/2)}` in
`EuclideanSpace ℝ (Fin 2)` has coherence `1 / 2 > 0` and `(1, 0)` is deficient, yet
`¬ IsIsolableSelfCoh X (1, 0)`. -/
theorem not_isIsolableSelfCoh_of_isDeficient_two_finTwo :
    ∃ X : Finset (EuclideanSpace ℝ (Fin 2)),
      X.card = 2 ∧ (∀ y ∈ X, ‖y‖ = 1) ∧ 0 < setCoherence X ∧
        ∃ x ∈ X, IsDeficient X x ∧ ¬ IsIsolableSelfCoh X x := by
  classical
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hxy_ne : x₀ ≠ y₀ := ne_of_coord_finTwo 0 (by simp [x₀, y₀])
  have hx₀_norm : ‖x₀‖ = 1 := norm_toLp_finTwo_eq_one (by norm_num)
  have hy₀_norm : ‖y₀‖ = 1 := norm_toLp_finTwo_eq_one (by nlinarith [hs3])
  have hinner_xy : ⟪x₀, y₀⟫_ℝ = 1 / 2 := by
    rw [inner_finTwo]
    simp [x₀, y₀]
  have hnorm_inner_xy : ‖⟪x₀, y₀⟫_ℝ‖ = 1 / 2 := by
    rw [hinner_xy, Real.norm_eq_abs]
    norm_num
  let X : Finset (EuclideanSpace ℝ (Fin 2)) := {x₀, y₀}
  have hX_card : X.card = 2 := Finset.card_pair hxy_ne
  have hX_unit : ∀ y ∈ X, ‖y‖ = 1 := fun y hy ↦ by
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hx₀_norm
    · exact hy₀_norm
  have hcoh_eq : setCoherence X = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · refine (setCoherence_le_iff (by norm_num)).mpr fun u hu v hv huv ↦ ?_
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact False.elim (huv rfl)
      · exact hnorm_inner_xy.le
      · rw [norm_inner_symm]
        exact hnorm_inner_xy.le
      · exact False.elim (huv rfl)
    · exact hnorm_inner_xy.symm.trans_le
        (norm_inner_le_setCoherence (Finset.mem_insert_self x₀ _)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self y₀)) hxy_ne)
  have hcoh_pos : 0 < setCoherence X := by
    rw [hcoh_eq]
    norm_num
  have hdef : IsDeficient X x₀ := by
    refine isDeficient_of_card_erase_lt_finrank hx₀_norm (by rw [hcoh_eq]; norm_num) ?_
    rw [Finset.card_erase_of_mem (Finset.mem_insert_self x₀ _), hX_card,
      finrank_euclideanSpace_fin]
    omega
  have hnot_iso : ¬ IsIsolableSelfCoh X x₀ := by
    rw [isIsolableSelfCoh_iff]
    intro hiso
    obtain ⟨x', _, hx'_dist, hx'_isolated⟩ := hiso (1 / 2) (by norm_num)
    have hdist_xy : ‖x₀ - y₀‖ = 1 := by
      have hsq : ‖x₀ - y₀‖ ^ 2 = 1 := by
        rw [norm_sq_finTwo]
        change (x₀ 0 - y₀ 0) ^ 2 + (x₀ 1 - y₀ 1) ^ 2 = 1
        simp only [x₀, y₀, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [hs3]
      nlinarith [norm_nonneg (x₀ - y₀)]
    have hx'y : x' ≠ y₀ := fun h ↦ by
      rw [h, hdist_xy] at hx'_dist
      linarith
    have herase_eq : X.erase x₀ = {y₀} := by
      ext u
      simp only [X, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hux, rfl | rfl⟩
        · exact False.elim (hux rfl)
        · rfl
      · rintro rfl
        exact ⟨hxy_ne.symm, Or.inr rfl⟩
    have hy_mem : y₀ ∈ insert x' (X.erase x₀) := by
      rw [herase_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y₀)
    have hlt := (isIsolated_iff.mp hx'_isolated) y₀ hy_mem hx'y.symm
    have hcoh_le : setCoherence (insert x' (X.erase x₀)) ≤ ‖⟪x', y₀⟫_ℝ‖ := by
      rw [herase_eq]
      refine (setCoherence_le_iff (norm_nonneg _)).mpr fun u hu v hv huv ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact False.elim (huv rfl)
      · exact le_rfl
      · rw [norm_inner_symm]
      · exact False.elim (huv rfl)
    linarith
  exact ⟨X, hX_card, hX_unit, hcoh_pos, x₀, Finset.mem_insert_self x₀ _, hdef, hnot_iso⟩

end NaiveIsolability

/-! ### 2. Failure of the Section 3 Example at `α = 1 / 3` -/

section ExampleAlphaOneThird

/-- At `α = 1 / 3`, every vector in `isolableNonDeficientExample (1 / 3)` has norm `1`. -/
theorem norm_eq_one_of_mem_isolableNonDeficientExample_one_third :
    ∀ y ∈ isolableNonDeficientExample (1 / 3), ‖y‖ = 1 := by
  have hsq : Real.sqrt (1 - (1 / 3 : ℝ) ^ 2) ^ 2 = 1 - (1 / 3 : ℝ) ^ 2 :=
    Real.sq_sqrt (by norm_num)
  intro y hy
  rw [isolableNonDeficientExample_def] at hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact norm_toLp_finThree_eq_one (by norm_num)
  · exact norm_toLp_finThree_eq_one (by linarith)
  · exact norm_toLp_finThree_eq_one (by linarith)
  · exact norm_toLp_finThree_eq_one (by nlinarith)

/-- At `α = 1 / 3`, the coherence of `isolableNonDeficientExample (1 / 3)` equals `7 / 9`
(rather than `1 / 3`) because `‖⟪y₂, y₃⟫_ℝ‖ = |2 * (1 / 3) ^ 2 - 1| = 7 / 9`. -/
theorem setCoherence_isolableNonDeficientExample_one_third :
    setCoherence (isolableNonDeficientExample (1 / 3)) = 7 / 9 := by
  let r : ℝ := Real.sqrt (1 - (1 / 3 : ℝ) ^ 2)
  have hr_sq : r ^ 2 = 8 / 9 := by
    dsimp [r]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  let y₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![r, 0, 1 / 3]
  let y₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, r, 1 / 3]
  let y₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -r, 1 / 3]
  have hy23_ne : y₂ ≠ y₃ := ne_of_coord_finThree 1 (by simp [y₂, y₃]; linarith)
  have h23 : ‖⟪y₂, y₃⟫_ℝ‖ = 7 / 9 := by
    rw [inner_toLp_finThree]
    have hval : 0 * 0 + r * -r + (1 / 3 : ℝ) * (1 / 3) = -(7 / 9) := by nlinarith [hr_sq]
    rw [hval, Real.norm_eq_abs]
    norm_num
  refine le_antisymm ?_ ?_
  · rw [isolableNonDeficientExample_def]
    refine (setCoherence_le_iff (by norm_num)).mpr fun u hu v hv huv ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    · exact False.elim (huv rfl)
    · rw [inner_toLp_finThree, Real.norm_eq_abs]; norm_num
    · rw [inner_toLp_finThree, Real.norm_eq_abs]; norm_num
    · rw [inner_toLp_finThree, Real.norm_eq_abs]; norm_num
    · rw [inner_toLp_finThree, Real.norm_eq_abs]; norm_num
    · exact False.elim (huv rfl)
    · rw [inner_toLp_finThree, Real.norm_eq_abs]; norm_num
    · rw [inner_toLp_finThree, Real.norm_eq_abs]; norm_num
    · rw [inner_toLp_finThree, Real.norm_eq_abs]; norm_num
    · rw [inner_toLp_finThree, Real.norm_eq_abs]; norm_num
    · exact False.elim (huv rfl)
    · exact h23.le
    · rw [inner_toLp_finThree, Real.norm_eq_abs]; norm_num
    · rw [inner_toLp_finThree, Real.norm_eq_abs]; norm_num
    · rw [norm_inner_symm]
      exact h23.le
    · exact False.elim (huv rfl)
  · exact h23.symm.trans_le (norm_inner_le_setCoherence
      (by rw [isolableNonDeficientExample_def]; simp [y₂, r])
      (by rw [isolableNonDeficientExample_def]; simp [y₃, r]) hy23_ne)

/-- At `α = 1 / 3`, the base vector `(0, 0, 1)` is deficient in
`isolableNonDeficientExample (1 / 3)` because its `(7 / 9)`-neighbors are empty. -/
theorem isDeficient_isolableNonDeficientExample_one_third :
    IsDeficient (isolableNonDeficientExample (1 / 3)) (WithLp.toLp 2 ![0, 0, 1]) := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have hemp : alphaNeighbors (isolableNonDeficientExample (1 / 3))
      (setCoherence (isolableNonDeficientExample (1 / 3))) x₀ = ∅ := by
    rw [setCoherence_isolableNonDeficientExample_one_third, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨hyX, hinner⟩ := mem_alphaNeighbors_iff.mp hy
    rw [isolableNonDeficientExample_def] at hyX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyX
    rcases hyX with rfl | rfl | rfl | rfl
    · rw [inner_toLp_finThree, Real.norm_eq_abs] at hinner
      norm_num at hinner
    · rw [inner_toLp_finThree, Real.norm_eq_abs] at hinner
      norm_num at hinner
    · rw [inner_toLp_finThree, Real.norm_eq_abs] at hinner
      norm_num at hinner
    · rw [inner_toLp_finThree, Real.norm_eq_abs] at hinner
      norm_num at hinner
  rw [isDeficient_iff, hemp, Finset.coe_empty, Submodule.span_empty]
  intro hbot
  have hmem : x₀ ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) := Submodule.mem_top
  rw [← hbot, Submodule.mem_bot] at hmem
  have h0 : x₀ 2 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hmem
  simp [x₀] at h0

end ExampleAlphaOneThird

/-! ### 3. 1D Singleton `(1, 1)` ETF Boundary Case -/

section SingletonFinOneCounterexample

/-- The one-element unit-norm set `{![1]}` in `EuclideanSpace ℝ (Fin 1)`. -/
def singletonFinOneSet : Finset (EuclideanSpace ℝ (Fin 1)) :=
  {WithLp.toLp 2 ![1]}

/-- Definitional equation for `singletonFinOneSet`. -/
theorem singletonFinOneSet_def :
    singletonFinOneSet = {WithLp.toLp 2 ![1]} := rfl

/-- The subtype family of `singletonFinOneSet` is a `(1, 1)` equiangular tight frame in
`EuclideanSpace ℝ (Fin 1)`. -/
theorem isETF_singletonFinOneSet :
    IsETF ℝ (Subtype.val : singletonFinOneSet → EuclideanSpace ℝ (Fin 1)) := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let v₀ : singletonFinOneSet := ⟨x₀, Finset.mem_singleton_self x₀⟩
  have hv_eq : ∀ v : singletonFinOneSet, v = v₀ := fun v ↦
    Subtype.ext (Finset.mem_singleton.mp v.2)
  have hunit : IsUnitNorm (Subtype.val : singletonFinOneSet → EuclideanSpace ℝ (Fin 1)) :=
    isUnitNorm_iff.mpr fun v ↦ by
      rw [hv_eq v]
      exact norm_toLp_finOne_eq_one (by norm_num)
  have htight : IsTight ℝ 1 (Subtype.val : singletonFinOneSet → EuclideanSpace ℝ (Fin 1)) := by
    refine isTight_iff.mpr ⟨zero_lt_one, fun x ↦ ?_⟩
    rw [Finset.sum_eq_single v₀ (fun v _ hvv₀ ↦ False.elim (hvv₀ (hv_eq v)))
      (fun h ↦ False.elim (h (Finset.mem_univ v₀)))]
    change ‖⟪x₀, x⟫_ℝ‖ ^ 2 = 1 * ‖x‖ ^ 2
    rw [inner_finOne, norm_sq_finOne]
    simp [x₀]
  have hequi : IsEquiangular ℝ (Subtype.val : singletonFinOneSet → EuclideanSpace ℝ (Fin 1)) :=
    isEquiangular_iff.mpr ⟨hunit, 0, le_rfl, fun i j hij ↦
      False.elim (hij ((hv_eq i).trans (hv_eq j).symm))⟩
  exact isETF_iff.mpr ⟨isUnitNormTight_iff.mpr ⟨⟨1, htight⟩, hunit⟩, hequi⟩

/-- The subtype family of `singletonFinOneSet` is a Grassmannian frame. -/
theorem isGrassmannian_singletonFinOneSet :
    IsGrassmannian ℝ (Subtype.val : singletonFinOneSet → EuclideanSpace ℝ (Fin 1)) :=
  isETF_singletonFinOneSet.isGrassmannian

/-- The set coherence of `singletonFinOneSet` is `0`. -/
theorem setCoherence_singletonFinOneSet_eq_zero :
    setCoherence singletonFinOneSet = 0 :=
  setCoherence_eq_zero_of_card_le_one (by rw [singletonFinOneSet_def, Finset.card_singleton])

/-- After one peeling step, `coreIter singletonFinOneSet 1 = ∅`. -/
theorem coreIter_singletonFinOneSet_one :
    coreIter singletonFinOneSet 1 = ∅ := by
  classical
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hx₀_unit : ‖x₀‖ = 1 := norm_toLp_finOne_eq_one (by norm_num)
  have hx₀_isolated : IsIsolated singletonFinOneSet x₀ :=
    isIsolated_iff.mpr fun y hy hyx ↦ by
      rw [singletonFinOneSet_def, Finset.mem_singleton] at hy
      exact False.elim (hyx hy)
  have hx₀_mem : x₀ ∈ isolableVectors singletonFinOneSet :=
    mem_isolableVectors_iff.mpr ⟨Finset.mem_singleton_self x₀, hx₀_isolated.isIsolable hx₀_unit⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro y hy
  have hy_sdiff := mem_coreIter_succ_iff.mp hy
  rw [coreIter_zero] at hy_sdiff
  have hy_eq : y = x₀ := by
    have hmem := hy_sdiff.1
    rw [singletonFinOneSet_def, Finset.mem_singleton] at hmem
    exact hmem
  exact hy_sdiff.2 (hy_eq ▸ hx₀_mem)

/-- The core `frameCore singletonFinOneSet` of the singleton `(1, 1)` ETF is empty, showing that
the cardinality guard `2 ≤ X.card` is needed for nonemptiness and core invariance at coherence `0`.
-/
theorem frameCore_singletonFinOneSet_eq_empty :
    frameCore singletonFinOneSet = ∅ := by
  have hcard : singletonFinOneSet.card = 1 := by
    rw [singletonFinOneSet_def, Finset.card_singleton]
  rw [frameCore_def, hcard]
  exact coreIter_singletonFinOneSet_one

/-- The intersection `⋂ k ≥ 1, (coreIter singletonFinOneSet k : Set _)` is empty. -/
theorem iInter_ge_one_coreIter_singletonFinOneSet_eq_empty :
    (⋂ k ≥ 1, (coreIter singletonFinOneSet k : Set (EuclideanSpace ℝ (Fin 1)))) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  have hx1 := Set.mem_iInter₂.mp hx 1 le_rfl
  rw [Finset.mem_coe, coreIter_singletonFinOneSet_one] at hx1
  exact Finset.notMem_empty x hx1

/-- `frameCore singletonFinOneSet ≠ singletonFinOneSet`. -/
theorem frameCore_singletonFinOneSet_ne_self :
    frameCore singletonFinOneSet ≠ singletonFinOneSet := by
  rw [frameCore_singletonFinOneSet_eq_empty, singletonFinOneSet_def]
  exact (Finset.singleton_ne_empty (WithLp.toLp 2 ![1])).symm

end SingletonFinOneCounterexample

/-! ### 4. Sharpness of `setCoherence Y = setCoherence X` on Unit-Norm Finite Sets -/

section OrthonormalSubsetEmptyCore

/-- Sharpness witness showing that the coherence-equality hypothesis
`setCoherence Y = setCoherence X` in `subset_frameCore_of_isolableVectors_eq_empty` cannot be
omitted on arbitrary unit-norm finite sets: in `EuclideanSpace ℝ (Fin 3)`, taking `Y = {e₀, e₁}`
inside `X = {e₀, e₁, (1/2, 0, √3/2)}` gives `isolableVectors Y = ∅` and
`setCoherence Y < setCoherence X`, while `isolableVectors X = X`, `frameCore X = ∅`, and
`¬ Y ⊆ frameCore X`. -/
theorem exists_subset_isolableVectors_empty_not_subset_frameCore :
    ∃ X Y : Finset (EuclideanSpace ℝ (Fin 3)),
      (∀ x ∈ X, ‖x‖ = 1) ∧ Y ⊆ X ∧ isolableVectors Y = ∅ ∧
        setCoherence Y < setCoherence X ∧ isolableVectors X = X ∧
        frameCore X = ∅ ∧ ¬ Y ⊆ frameCore X := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 0, Real.sqrt 3 / 2]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have he01 : e₀ ≠ e₁ := ne_of_coord_finThree 0 (by simp [e₀, e₁])
  have he0w : e₀ ≠ w := ne_of_coord_finThree 0 (by simp [e₀, w])
  have he1w : e₁ ≠ w := ne_of_coord_finThree 1 (by simp [e₁, w])
  let Y : Finset (EuclideanSpace ℝ (Fin 3)) := {e₀, e₁}
  let X : Finset (EuclideanSpace ℝ (Fin 3)) := {e₀, e₁, w}
  have hY_sub : Y ⊆ X := fun u hu ↦ by
    simp only [Y, X, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hY_card : Y.card = 2 := Finset.card_pair he01
  have hX_card : X.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [he01, he0w]),
      Finset.card_insert_of_notMem (by simp [he1w]), Finset.card_singleton]
  have hX_unit : ∀ x ∈ X, ‖x‖ = 1 := fun x hx ↦ by
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact norm_toLp_finThree_eq_one (by norm_num)
    · exact norm_toLp_finThree_eq_one (by norm_num)
    · exact norm_toLp_finThree_eq_one (by nlinarith [hs3])
  have hY_coh : setCoherence Y = 0 := by
    refine le_antisymm ?_ (setCoherence_nonneg Y)
    refine (setCoherence_le_iff le_rfl).mpr fun u hu v hv huv ↦ ?_
    simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact False.elim (huv rfl)
    · rw [inner_toLp_finThree, Real.norm_eq_abs]; norm_num
    · rw [inner_toLp_finThree, Real.norm_eq_abs]; norm_num
    · exact False.elim (huv rfl)
  have hY_iso : isolableVectors Y = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨hyY, hy_iso⟩ := mem_isolableVectors_iff.mp hy
    have herase : (Y.erase y).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hyY, hY_card]
      omega
    obtain ⟨z, hz⟩ := herase
    obtain ⟨_, _, _, hlt⟩ := isIsolable_iff_forall_mem_erase.mp hy_iso 1 zero_lt_one
    have hltz := hlt z hz
    rw [hY_coh] at hltz
    exact absurd hltz (not_lt_of_ge (norm_nonneg _))
  have hX_coh : setCoherence X = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · refine (setCoherence_le_iff (by norm_num)).mpr fun u hu v hv huv ↦ ?_
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact False.elim (huv rfl)
      · rw [inner_toLp_finThree, Real.norm_eq_abs]; norm_num
      · rw [inner_toLp_finThree, Real.norm_eq_abs]; norm_num
      · rw [inner_toLp_finThree, Real.norm_eq_abs]; norm_num
      · exact False.elim (huv rfl)
      · rw [inner_toLp_finThree, Real.norm_eq_abs]; norm_num
      · rw [inner_toLp_finThree, Real.norm_eq_abs]; norm_num
      · rw [inner_toLp_finThree, Real.norm_eq_abs]; norm_num
      · exact False.elim (huv rfl)
    · have h0w : ‖⟪e₀, w⟫_ℝ‖ = 1 / 2 := by
        rw [inner_toLp_finThree, Real.norm_eq_abs]
        norm_num
      exact h0w.symm.trans_le (norm_inner_le_setCoherence
        (Finset.mem_insert_self e₀ _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))) he0w)
  have hcoh_lt : setCoherence Y < setCoherence X := by
    rw [hY_coh, hX_coh]
    norm_num
  have hX_def : ∀ x ∈ X, IsDeficient X x := fun x hx ↦ by
    refine isDeficient_of_card_erase_lt_finrank (hX_unit x hx) (by rw [hX_coh]; norm_num) ?_
    rw [Finset.card_erase_of_mem hx, hX_card, finrank_euclideanSpace_fin]
    omega
  have hX_iso : isolableVectors X = X := Finset.Subset.antisymm isolableVectors_subset
    fun x hx ↦ mem_isolableVectors_iff.mpr ⟨hx, isIsolable_of_isDeficient hX_unit
      (by rw [hX_coh]; norm_num) hx (hX_def x hx)⟩
  have hcore_empty : frameCore X = ∅ := by
    have h1 : coreIter X 1 = ∅ := by
      rw [coreIter_succ, coreIter_zero, hX_iso, Finset.sdiff_self]
    have hsub : frameCore X ⊆ coreIter X 1 := by
      rw [frameCore_def]
      exact coreIter_antitone X (by rw [hX_card]; omega)
    rw [h1] at hsub
    exact Finset.subset_empty.mp hsub
  have hnot_sub : ¬ Y ⊆ frameCore X := fun hsub ↦ by
    rw [hcore_empty] at hsub
    exact Finset.notMem_empty e₀ (hsub (Finset.mem_insert_self e₀ _))
  exact ⟨X, Y, hX_unit, hY_sub, hY_iso, hcoh_lt, hX_iso, hcore_empty, hnot_sub⟩

end OrthonormalSubsetEmptyCore

/-! ### 5. 1D Antipodal `(2, 1)` ETF `{1, -1}` Boundary Case -/

section SignPairFinOneCounterexample

/-- The antipodal unit pair `{![1], ![-1]}` in `EuclideanSpace ℝ (Fin 1)`. -/
def signPairFinOne : Finset (EuclideanSpace ℝ (Fin 1)) :=
  {WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]}

/-- Definitional equation for `signPairFinOne`. -/
theorem signPairFinOne_def :
    signPairFinOne = {WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]} := rfl

private lemma signPairFinOne_unit :
    ∀ y ∈ signPairFinOne, ‖y‖ = 1 := fun y hy ↦ by
  rw [signPairFinOne_def] at hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · exact norm_toLp_finOne_eq_one (by norm_num)
  · exact norm_toLp_finOne_eq_one (by norm_num)

/-- The subtype family of `signPairFinOne` is a unit-norm tight frame (`2`-tight) on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem isUnitNormTight_signPairFinOne :
    IsUnitNormTight ℝ (Subtype.val : signPairFinOne → EuclideanSpace ℝ (Fin 1)) := by
  let p₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let m₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
  have hpm : p₀ ≠ m₀ := ne_of_coord_finOne (by simp [p₀, m₀]; norm_num)
  have hunit : IsUnitNorm (Subtype.val : signPairFinOne → EuclideanSpace ℝ (Fin 1)) :=
    isUnitNorm_iff.mpr fun v ↦ signPairFinOne_unit v.1 v.2
  have htight : IsTight ℝ 2 (Subtype.val : signPairFinOne → EuclideanSpace ℝ (Fin 1)) := by
    refine isTight_iff.mpr ⟨by norm_num, fun x ↦ ?_⟩
    have hsum_coe :
        (∑ v : signPairFinOne, ‖⟪(v : EuclideanSpace ℝ (Fin 1)), x⟫_ℝ‖ ^ 2) =
          ∑ v ∈ signPairFinOne, ‖⟪v, x⟫_ℝ‖ ^ 2 :=
      Finset.sum_coe_sort signPairFinOne fun v ↦ ‖⟪v, x⟫_ℝ‖ ^ 2
    rw [hsum_coe, signPairFinOne_def, Finset.sum_pair hpm]
    change ‖⟪p₀, x⟫_ℝ‖ ^ 2 + ‖⟪m₀, x⟫_ℝ‖ ^ 2 = 2 * ‖x‖ ^ 2
    rw [inner_finOne, inner_finOne, norm_sq_finOne]
    simp only [p₀, m₀, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
    ring
  exact isUnitNormTight_iff.mpr ⟨⟨2, htight⟩, hunit⟩

/-- The subtype family of `signPairFinOne` is a `(2, 1)` equiangular tight frame in
`EuclideanSpace ℝ (Fin 1)`. -/
theorem isETF_signPairFinOne :
    IsETF ℝ (Subtype.val : signPairFinOne → EuclideanSpace ℝ (Fin 1)) := by
  let p₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let m₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
  have hequi : IsEquiangular ℝ (Subtype.val : signPairFinOne → EuclideanSpace ℝ (Fin 1)) := by
    refine isEquiangular_iff.mpr
      ⟨isUnitNormTight_signPairFinOne.isUnitNorm, 1, zero_le_one, fun i j hij ↦ ?_⟩
    have hij_val : (i : EuclideanSpace ℝ (Fin 1)) ≠ (j : EuclideanSpace ℝ (Fin 1)) :=
      fun h ↦ hij (Subtype.ext h)
    have hi : (i : EuclideanSpace ℝ (Fin 1)) ∈ ({p₀, m₀} : Finset _) := by
      simpa only [signPairFinOne_def] using i.2
    have hj : (j : EuclideanSpace ℝ (Fin 1)) ∈ ({p₀, m₀} : Finset _) := by
      simpa only [signPairFinOne_def] using j.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with hi_eq | hi_eq <;> rcases hj with hj_eq | hj_eq
    · exact False.elim (hij_val (hi_eq.trans hj_eq.symm))
    · rw [hi_eq, hj_eq, inner_finOne]
      simp [p₀, m₀]
    · rw [hi_eq, hj_eq, inner_finOne]
      simp [p₀, m₀]
    · exact False.elim (hij_val (hi_eq.trans hj_eq.symm))
  exact isETF_iff.mpr ⟨isUnitNormTight_signPairFinOne, hequi⟩

/-- The set coherence of `signPairFinOne` equals `1`. -/
theorem setCoherence_signPairFinOne : setCoherence signPairFinOne = 1 := by
  let p₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let m₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
  have hpm : p₀ ≠ m₀ := ne_of_coord_finOne (by simp [p₀, m₀]; norm_num)
  refine le_antisymm (setCoherence_le_one signPairFinOne_unit) ?_
  have hinner : ‖⟪p₀, m₀⟫_ℝ‖ = 1 := by
    rw [inner_finOne]
    simp [p₀, m₀]
  exact hinner.symm.trans_le (norm_inner_le_setCoherence
    (by rw [signPairFinOne_def]; exact Finset.mem_insert_self p₀ _)
    (by rw [signPairFinOne_def]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))
    hpm)

/-- Counterexample showing that the `α`-neighbor characterization of equiangular tight frames
requires `X.card = 1 ∨ 2 ≤ finrank ℝ E`: although `signPairFinOne` is an ETF with coherence `1`,
every `x ∈ signPairFinOne` belongs to `alphaNeighbors signPairFinOne 1 x`, so
`alphaNeighbors signPairFinOne 1 x ≠ signPairFinOne.erase x`. -/
theorem alphaNeighbors_signPairFinOne_ne_erase :
    ∀ x ∈ signPairFinOne, alphaNeighbors signPairFinOne 1 x ≠ signPairFinOne.erase x := by
  intro x hx heq
  have hx_mem : x ∈ alphaNeighbors signPairFinOne 1 x := by
    refine mem_alphaNeighbors_iff.mpr ⟨hx, ?_⟩
    rw [real_inner_self_eq_norm_sq, signPairFinOne_unit x hx, one_pow, norm_one]
  rw [heq] at hx_mem
  exact Finset.notMem_erase x signPairFinOne hx_mem

end SignPairFinOneCounterexample

/-! ### 6. Orthonormal-Basis Boundary Case `m = n` for Complementary Eigenvalue Frames -/

section ComplementEigenvalueCounterexample

/-- Counterexample at `m = n = 2` showing that complementary unit-norm frame construction requires
`1 < λ₁` (equivalently `finrank ℝ E < m`): `Φ := EuclideanSpace.basisFun (Fin 2) ℝ` is a unit-norm
Grassmannian frame whose frame operator has largest eigenvalue `1` with multiplicity `k = 2`
(`2 - k = 0`), while no unit-norm family `Ψ : Fin 2 → EuclideanSpace ℝ (Fin 0)` exists. -/
theorem not_exists_complement_unit_of_stdOrthonormalBasis_finTwo :
    IsUnitNormFrame ℝ ⇑(EuclideanSpace.basisFun (Fin 2) ℝ) ∧
      IsGrassmannian ℝ ⇑(EuclideanSpace.basisFun (Fin 2) ℝ) ∧
      Finset.univ.sup' Finset.univ_nonempty
        ((isSelfAdjoint_frameOp (𝕜 := ℝ)
          ⇑(EuclideanSpace.basisFun (Fin 2) ℝ)).isSymmetric.eigenvalues
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) = 1 ∧
      finrank ℝ (Module.End.eigenspace
        (frameOp ℝ ⇑(EuclideanSpace.basisFun (Fin 2) ℝ)).toLinearMap 1) = 2 ∧
      ¬ ∃ Ψ : Fin 2 → EuclideanSpace ℝ (Fin 0), IsUnitNorm Ψ := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let Φ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ⇑b
  have hΦ_grass : IsGrassmannian ℝ Φ := by
    rw [isGrassmannian_iff_orthonormal_of_card_eq_finrank
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])]
    exact b.orthonormal
  have hΦ_frame : IsUnitNormFrame ℝ Φ := hΦ_grass.isUnitNormFrame
  have hS_one : frameOp ℝ Φ = 1 := frameOp_orthonormalBasis b
  let hn : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  let hsym := (isSelfAdjoint_frameOp (𝕜 := ℝ) Φ).isSymmetric
  have heigs : ∀ j : Fin 2, hsym.eigenvalues hn j = 1 := fun j ↦ by
    let v := hsym.eigenvectorBasis hn j
    have hv_norm : ‖v‖ = 1 := (hsym.eigenvectorBasis hn).orthonormal.norm_eq_one j
    have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv_norm]; exact one_ne_zero)
    have happly := hsym.apply_eigenvectorBasis hn j
    change (frameOp ℝ Φ) v = (hsym.eigenvalues hn j) • v at happly
    have hv_id : (frameOp ℝ Φ) v = v := by
      rw [hS_one, one_apply_eq_self]
    have happly' : v = (hsym.eigenvalues hn j) • v := hv_id.symm.trans happly
    have hsub : (hsym.eigenvalues hn j - 1) • v = 0 := by
      rw [sub_smul, one_smul, ← happly', sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)
  have hsup : Finset.univ.sup' Finset.univ_nonempty (hsym.eigenvalues hn) = 1 := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      exact fun j _ ↦ (heigs j).le
    · exact (heigs 0).symm.trans_le (Finset.le_sup' (hsym.eigenvalues hn) (Finset.mem_univ 0))
  have heigenspace : finrank ℝ (Module.End.eigenspace (frameOp ℝ Φ).toLinearMap 1) = 2 := by
    have htop : Module.End.eigenspace (frameOp ℝ Φ).toLinearMap 1 = ⊤ := by
      rw [eq_top_iff]
      intro v _
      rw [Module.End.mem_eigenspace_iff]
      change (frameOp ℝ Φ) v = (1 : ℝ) • v
      rw [hS_one, one_apply_eq_self, one_smul]
    rw [htop, finrank_top, finrank_euclideanSpace_fin]
  have hno_unit : ¬ ∃ Ψ : Fin 2 → EuclideanSpace ℝ (Fin 0), IsUnitNorm Ψ := by
    rintro ⟨Ψ, hΨ⟩
    have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
      Module.finrank_zero_iff.mp (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0))
    exact hΨ.ne_zero 0 (Subsingleton.elim (Ψ 0) 0)
  exact ⟨hΦ_frame, hΦ_grass, hsup, heigenspace, hno_unit⟩

end ComplementEigenvalueCounterexample

/-! ### 7. Orthonormal-Basis Boundary Case `m = n` for Naimark Duality -/

section NaimarkEmptyComplement

/-- Counterexample at `m = n = 2` showing that `1`-Grassmannian Naimark complementation requires
`n < m`: `EuclideanSpace.basisFun (Fin 2) ℝ` is `1`-Grassmannian in
`funtfSet ℝ (Fin 2) (EuclideanSpace ℝ (Fin 2))`, while the complementary space
`funtfSet ℝ (Fin 2) (EuclideanSpace ℝ (Fin (2 - 2)))` is empty. -/
theorem exists_oneGrassmannian_empty_complement_finTwo :
    ∃ Φ ∈ funtfSet ℝ (Fin 2) (EuclideanSpace ℝ (Fin 2)),
      IsOneGrassmannian ℝ Φ ∧
        funtfSet ℝ (Fin 2) (EuclideanSpace ℝ (Fin (2 - 2))) = ∅ := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let Φ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ⇑b
  have hFUNTF : IsUnitNormTight ℝ Φ :=
    isUnitNormTight_iff.mpr
      ⟨⟨1, (isParseval_orthonormalBasis b).isTight⟩, isUnitNorm_iff.mpr b.orthonormal.norm_eq_one⟩
  have hcoh : coherence ℝ Φ = 0 := by
    refine le_antisymm ((coherence_le_iff le_rfl).mpr fun i j hij ↦ ?_) (coherence_nonneg Φ)
    simp [Φ, b.orthonormal.2 hij]
  have hone : IsOneGrassmannian ℝ Φ :=
    isOneGrassmannian_iff.mpr ⟨hFUNTF, fun Ψ _ ↦ hcoh.symm ▸ coherence_nonneg Ψ⟩
  exact ⟨Φ, mem_funtfSet_iff.mpr hFUNTF, hone, funtfSet_fin_zero_eq_empty ℝ (by norm_num)⟩

end NaimarkEmptyComplement

/-! ### 8. Sharpness Witnesses for `n ≥ 2` and `n > 2` -/

section SharpnessWitnesses

/-- Sharpness witness showing that nonexistence of `(n + 2, n)` real equiangular tight frames
requires `2 ≤ n`: at `n = 1`, the vectors `![1]`, `![1]`, `![-1]` form an equiangular tight frame
of `1 + 2 = 3` vectors in `EuclideanSpace ℝ (Fin 1)`. -/
theorem exists_isETF_three_finOne :
    ∃ Φ : Fin (1 + 2) → EuclideanSpace ℝ (Fin 1), IsETF ℝ Φ := by
  let p₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let m₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
  let Φ : Fin (1 + 2) → EuclideanSpace ℝ (Fin 1)
    | 0 => p₀
    | 1 => p₀
    | 2 => m₀
  have hunit : IsUnitNorm Φ := isUnitNorm_iff.mpr fun i ↦ by
    fin_cases i
    · exact norm_toLp_finOne_eq_one (by norm_num)
    · exact norm_toLp_finOne_eq_one (by norm_num)
    · exact norm_toLp_finOne_eq_one (by norm_num)
  have htight : IsTight ℝ 3 Φ := by
    refine isTight_iff.mpr ⟨by norm_num, fun x ↦ ?_⟩
    rw [Fin.sum_univ_three]
    change ‖⟪p₀, x⟫_ℝ‖ ^ 2 + ‖⟪p₀, x⟫_ℝ‖ ^ 2 + ‖⟪m₀, x⟫_ℝ‖ ^ 2 = 3 * ‖x‖ ^ 2
    rw [inner_finOne, inner_finOne, norm_sq_finOne]
    simp only [p₀, m₀, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
    ring
  have hequi : IsEquiangular ℝ Φ := by
    refine isEquiangular_iff.mpr ⟨hunit, 1, zero_le_one, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      first
      | exact False.elim (hij rfl)
      | (simp only [Φ, inner_finOne, p₀, m₀]; simp)
  exact ⟨Φ, isETF_iff.mpr ⟨isUnitNormTight_iff.mpr ⟨⟨3, htight⟩, hunit⟩, hequi⟩⟩

/-- `mubUnionFrame` is a Grassmannian frame of `4` vectors in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isGrassmannian_mubUnionFrame : IsGrassmannian ℝ mubUnionFrame := by
  refine (isGrassmannian_iff_coherence_eq_grassmannianAngle
    (by simp) (by simp) mubUnionFrame).mpr ?_
  refine ⟨isUnitNormTight_mubUnionFrame.isUnitNormFrame, ?_⟩
  rw [Fintype.card_fin, finrank_euclideanSpace_fin, coherence_mubUnionFrame,
    grassmannianAngle_real_two (by decide)]
  have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  calc 1 / Real.sqrt 2
      = Real.sqrt 2 / 2 := by field_simp [hs2_ne]; linarith [hs2]
    _ = Real.cos (Real.pi / 4) := hcos.symm

/-- Sharpness witness showing that nonexistence of tight `(n + 2, n)` real Grassmannian frames
requires `2 < n`: at `n = 2`, `planarHarmonicFrame 4` (and likewise `mubUnionFrame`) satisfies
both `IsUnitNormTight ℝ` and `IsGrassmannian ℝ` for `2 + 2 = 4` vectors in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_tight_isGrassmannian_four_finTwo :
    ∃ Φ : Fin (2 + 2) → EuclideanSpace ℝ (Fin 2),
      IsUnitNormTight ℝ Φ ∧ IsGrassmannian ℝ Φ :=
  ⟨planarHarmonicFrame 4, isUnitNormTight_planarHarmonicFrame (by decide),
    isGrassmannian_planarHarmonicFrame (by decide)⟩

end SharpnessWitnesses

end Papers.arxiv_2202_07062
