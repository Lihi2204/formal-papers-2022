module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Nevskii, "On Some Estimate for the
   Norm of an Interpolation Projector", arXiv:2205.03658, https://arxiv.org/abs/2205.03658, DOI:
   https://doi.org/10.18255/1818-1015-2022-2-92-103. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03658.HadamardBarba
public import Papers.arxiv_2205_03658.Section3

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Maximum-Volume Simplex Projector Bounds and Corollaries (`arxiv-2205.03658`)

This module formalizes Section 2 of Mikhail Nevskii, *On Some Estimate for the Norm of an
Interpolation Projector* (`arXiv:2205.03658`) under standard Lean axioms:

- **Theorem 1**: For any maximum-volume $n$-simplex $S \subset Q_n$ sharing at least one vertex
  with the unit cube $Q_n$, $\|P\|_{Q_n} \le 2 h_{n+1} / h_n + 1$.
- **Corollary 1**: $\theta_n \le 2 h_{n+1} / h_n + 1$.
- **Nevskii's lower bound**: $\theta_n > \sqrt{n - 1} / e$ for every $n$, and hence
  $\theta_n \ge \gamma \sqrt{n}$ for a universal constant $\gamma > 0$.
- **Corollary 2 and explicit ratio bounds**: asymptotic and explicit bounds for
  $h_{n+1} / h_n$ and $\nu_{n+1} / \nu_n$.
- **Maximal volume of regular simplices in $Q_n$, Corollaries 3 and 4**: if $S$ is a regular
  simplex with vertices in $\mathrm{ver}(Q_n)$, then $\mathrm{vol}(S) = \nu_n$ and
  $\|P\|_{Q_n} \le \sqrt{2n + 3} + 1$; consequently $\theta_n \le \sqrt{2n + 3} + 1$ whenever
  $n + 1$ is an Hadamard number.
-/

namespace Papers.arxiv_2205_03658

public section

open scoped BigOperators Matrix

/-! ### Coordinate Reflections on the Unit Cube -/

/-- Coordinate reflection affine isometry sending coordinate `i` to `1 - x i` if `flip i` is
`true`, and leaving it unchanged otherwise. -/
private noncomputable def cubeReflect {n : ℕ} (flip : Fin n → Bool) :
    EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun i : Fin n ↦ if flip i then 1 - x i else x i)
  invFun x := WithLp.toLp 2 (fun i : Fin n ↦ if flip i then 1 - x i else x i)
  left_inv x := by
    ext i
    change (if flip i then 1 - (if flip i then 1 - x i else x i)
      else (if flip i then 1 - x i else x i)) = x i
    cases flip i <;> simp
  right_inv x := by
    ext i
    change (if flip i then 1 - (if flip i then 1 - x i else x i)
      else (if flip i then 1 - x i else x i)) = x i
    cases flip i <;> simp
  linear :=
    { toFun := fun y ↦ WithLp.toLp 2 (fun i : Fin n ↦ if flip i then -y i else y i)
      invFun := fun y ↦ WithLp.toLp 2 (fun i : Fin n ↦ if flip i then -y i else y i)
      left_inv := fun y ↦ by
        ext i
        change (if flip i then -(if flip i then -y i else y i)
          else (if flip i then -y i else y i)) = y i
        cases flip i <;> simp
      right_inv := fun y ↦ by
        ext i
        change (if flip i then -(if flip i then -y i else y i)
          else (if flip i then -y i else y i)) = y i
        cases flip i <;> simp
      map_add' := fun x y ↦ by
        ext i
        change (if flip i then -(x i + y i) else x i + y i) =
          (if flip i then -x i else x i) + (if flip i then -y i else y i)
        cases flip i <;> simp; ring
      map_smul' := fun c x ↦ by
        ext i
        change (if flip i then -(c * x i) else c * x i) =
          c * (if flip i then -x i else x i)
        cases flip i <;> simp }
  map_vadd' p v := by
    ext i
    change (if flip i then 1 - (v i + p i) else v i + p i) =
      (if flip i then -v i else v i) + (if flip i then 1 - p i else p i)
    cases flip i <;> simp; ring
  norm_map y := by
    simp only [EuclideanSpace.norm_eq, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖if flip i then -y i else y i‖ ^ 2 = ‖y i‖ ^ 2
    cases flip i <;> simp

private lemma cubeReflect_apply {n : ℕ} (flip : Fin n → Bool)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    cubeReflect flip x i = if flip i then 1 - x i else x i :=
  rfl

private lemma cubeReflect_image_unitCube {n : ℕ} (flip : Fin n → Bool) :
    cubeReflect flip '' unitCube n = unitCube n := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_unitCube_iff] at hx ⊢
    intro i
    rw [cubeReflect_apply]
    rcases hx i with ⟨h0, h1⟩
    cases flip i
    · simpa using And.intro h0 h1
    · simp only [↓reduceIte]
      constructor <;> linarith
  · intro hy
    refine ⟨cubeReflect flip y, ?_, ?_⟩
    · rw [mem_unitCube_iff] at hy ⊢
      intro i
      rw [cubeReflect_apply]
      rcases hy i with ⟨h0, h1⟩
      cases flip i
      · simpa using And.intro h0 h1
      · simp only [↓reduceIte]
        constructor <;> linarith
    · ext i
      simp only [cubeReflect_apply]
      cases flip i <;> simp

/-! ### Theorem 1: Projector Norm Bound for Maximum-Volume Simplices -/

/-- Determinant bound for a matrix whose last column is all `1`s, whose first `n` columns lie in
`[0, 1]`, and whose last row has `{0, 1}` entries in the first `n` columns. -/
private lemma abs_det_le_maxZeroOneDet_of_lastCol_one {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hlast : ∀ r : Fin (n + 1), M r (Fin.last n) = 1)
    (hIcc : ∀ (r : Fin (n + 1)) (c : Fin n), M r c.castSucc ∈ Set.Icc (0 : ℝ) 1)
    (hbot : ∀ c : Fin n, M (Fin.last n) c.castSucc = 0 ∨ M (Fin.last n) c.castSucc = 1) :
    |M.det| ≤ maxZeroOneDet n := by
  classical
  let flip : Fin n → Bool := fun c ↦ decide (M (Fin.last n) c.castSucc = 1)
  let R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun r c ↦
      if r = c then
        Fin.lastCases (1 : ℝ) (fun k ↦ if flip k then -1 else 1) c
      else if r = Fin.last n then
        Fin.lastCases (0 : ℝ) (fun k ↦ if flip k then 1 else 0) c
      else 0
  have hRT_tri : Rᵀ.BlockTriangular id := by
    intro c r hcr
    have hne : r ≠ c := ne_of_lt hcr
    have hrlast : r ≠ Fin.last n := ne_of_lt (lt_of_lt_of_le hcr (Fin.le_last c))
    simp [R, hne, hrlast]
  have hR_abs_det : |R.det| = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hRT_tri, Finset.abs_prod]
    refine Finset.prod_eq_one fun c _ ↦ ?_
    simp only [Matrix.transpose_apply, R, Matrix.of_apply, ite_true]
    refine Fin.lastCases ?_ (fun k ↦ ?_) c
    · simp
    · simp only [Fin.lastCases_castSucc]
      cases flip k <;> norm_num
  let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := M * R
  have hM'_cast : ∀ (r : Fin (n + 1)) (k : Fin n),
      M' r k.castSucc = if flip k then 1 - M r k.castSucc else M r k.castSucc := by
    intro r k
    change (M * R) r k.castSucc = _
    rw [Matrix.mul_apply, Finset.sum_eq_add k.castSucc (Fin.last n)]
    · have hkne : k.castSucc ≠ Fin.last n := Fin.ne_of_lt (Fin.castSucc_lt_last k)
      simp only [R, Matrix.of_apply, ite_true, hkne.symm, ite_false, Fin.lastCases_castSucc,
        hlast]
      cases flip k
      · simp
      · simp; ring
    · exact Fin.ne_of_lt (Fin.castSucc_lt_last k)
    · intro l _ hl
      simp [R, hl.1, hl.2]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  have hM'_last_col : ∀ r : Fin (n + 1), M' r (Fin.last n) = 1 := by
    intro r
    change (M * R) r (Fin.last n) = 1
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)]
    · simp [R, hlast]
    · intro l _ hl; simp [R, hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hM'_last_row : ∀ k : Fin n, M' (Fin.last n) k.castSucc = 0 := by
    intro k
    rw [hM'_cast]
    rcases hbot k with h0 | h1
    · simp [flip, h0]
    · simp [flip, h1]
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ M' i.castSucc j.castSucc
  have hM'_det : M'.det = A.det := by
    rw [Matrix.det_succ_row M' (Fin.last n), Finset.sum_eq_single (Fin.last n)]
    · simp only [Fin.val_last, Fin.succAbove_last, hM'_last_col, mul_one]
      have hsign : (-1 : ℝ) ^ (n + n) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [hsign, one_mul]
      rfl
    · intro c _ hc
      rcases Fin.exists_castSucc_eq.mpr hc with ⟨k, rfl⟩
      simp [hM'_last_row k]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hAIcc : ∀ i j : Fin n, A i j ∈ Set.Icc (0 : ℝ) 1 := by
    intro i j
    change M' i.castSucc j.castSucc ∈ Set.Icc (0 : ℝ) 1
    rw [hM'_cast]
    rcases hIcc i.castSucc j with ⟨h0, h1⟩
    cases flip j
    · simpa using And.intro h0 h1
    · simp only [↓reduceIte]
      exact ⟨by linarith, by linarith⟩
  calc |M.det|
      = |M'.det| := by
          rw [show M' = M * R from rfl, Matrix.det_mul, abs_mul, hR_abs_det, mul_one]
    _ = |A.det| := by rw [hM'_det]
    _ ≤ maxZeroOneDet n := abs_det_le_maxZeroOneDet_of_mem_Icc A hAIcc

/-- Cyclic row permutation sending `0 ↦ j`, `k ↦ k - 1` for `1 ≤ k ≤ j`, and `k ↦ k` for `k > j`.
Used to match the minor in the Laplace expansion of `M u` with `detReplaceRow`. -/
private def cycleRowPerm {n : ℕ} (j : Fin n) : Equiv.Perm (Fin n) where
  toFun k :=
    if hk0 : k.val = 0 then j
    else if hkj : k.val ≤ j.val then ⟨k.val - 1, by omega⟩
    else k
  invFun r :=
    if hrj : r = j then ⟨0, by omega⟩
    else if hrlt : r.val < j.val then ⟨r.val + 1, by omega⟩
    else r
  left_inv k := by
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceDIte]
      exact Fin.ext hk0.symm
    · by_cases hkj : k.val ≤ j.val
      · have hne : (⟨k.val - 1, by omega⟩ : Fin n) ≠ j := by
          intro hc
          have := congr_arg Fin.val hc
          dsimp only at this
          omega
        have hlt : k.val - 1 < j.val := by omega
        simp only [hk0, hkj, ↓reduceDIte, hne, hlt]
        exact Fin.ext (by dsimp; omega)
      · have hne : k ≠ j := by
          intro hc
          subst hc
          exact hkj le_rfl
        have hlt : ¬ k.val < j.val := by omega
        simp only [hk0, hkj, ↓reduceDIte, hne, hlt]
  right_inv r := by
    by_cases hrj : r = j
    · subst hrj
      simp
    · by_cases hrlt : r.val < j.val
      · have hne0 : r.val + 1 ≠ 0 := by omega
        have hle : r.val + 1 ≤ j.val := by omega
        simp only [hrj, hrlt, ↓reduceDIte, hne0, hle]
        exact Fin.ext (by dsimp)
      · have hgt : j.val < r.val := by
          have : r.val ≠ j.val := fun h ↦ hrj (Fin.ext h)
          omega
        have hne0 : r.val ≠ 0 := by omega
        have hnle : ¬ r.val ≤ j.val := by omega
        simp only [hrj, hrlt, ↓reduceDIte, hne0, hnle]

/-- Core case of Theorem 1 when the last vertex of the simplex is the origin `0`. -/
private lemma theorem1_vertex_zero {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hs : ∀ j, s.points j ∈ unitCube n)
    (hvol : s.volume = maxSimplexVol n)
    (h0 : s.points (Fin.last n) = 0) :
    ‖interpProjector (K := unitCube n) s hs‖ ≤
      2 * maxZeroOneDet (n + 1) / maxZeroOneDet n + 1 := by
  classical
  have hdet_eq : |(vertexMatrix s).det| = maxZeroOneDet n :=
    abs_det_vertexMatrix_eq_maxZeroOneDet_of_maxVol s hvol
  have hhn_pos : 0 < maxZeroOneDet n := maxZeroOneDet_pos n
  rw [norm_interpProjector_unitCube_eq_sup', Finset.sup'_le_iff]
  intro x hxV
  have hxQ : x ∈ unitCube n :=
    unitCubeVertices_subset_unitCube n (Finset.mem_coe.mpr hxV)
  have hsum_eq : ∑ j : Fin (n + 1), |lagrangePoly s j x| =
      (∑ j : Fin n, |detReplaceRow s j.castSucc x|) / maxZeroOneDet n +
        |detReplaceRow s (Fin.last n) x| / maxZeroOneDet n := by
    rw [Fin.sum_univ_castSucc, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [lagrangePoly_eq_div_det, abs_div, hdet_eq]
    · rw [lagrangePoly_eq_div_det, abs_div, hdet_eq]
  rw [hsum_eq]
  -- Bound the last term `|detReplaceRow s (Fin.last n) x| / maxZeroOneDet n ≤ 1`.
  have hlast_le : |detReplaceRow s (Fin.last n) x| ≤ maxZeroOneDet n := by
    rw [detReplaceRow_def]
    refine abs_det_le_maxZeroOneDet_of_lastCol_one _ ?_ ?_ ?_
    · intro r
      by_cases hr : r = Fin.last n
      · subst hr; simp [Matrix.updateRow_self, augVec_last]
      · simp [Matrix.updateRow_ne hr, vertexMatrix_apply, augVec_last]
    · intro r c
      by_cases hr : r = Fin.last n
      · subst hr
        simp only [Matrix.updateRow_self, augVec_castSucc]
        exact (mem_unitCube_iff.mp hxQ) c
      · simp only [Matrix.updateRow_ne hr, vertexMatrix_apply, augVec_castSucc]
        exact (mem_unitCube_iff.mp (hs r)) c
    · intro c
      simp only [Matrix.updateRow_self, augVec_castSucc]
      exact (mem_unitCubeVertices_iff.mp hxV) c
  have hlast_div : |detReplaceRow s (Fin.last n) x| / maxZeroOneDet n ≤ 1 :=
    (div_le_one hhn_pos).mpr hlast_le
  -- Bound the first `n` terms via the `(n + 1) × (n + 1)` matrix `M u`.
  let M : (Fin n → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun u ↦
    Matrix.of fun r c ↦
      Fin.cases
        (Fin.lastCases (0 : ℝ) (fun k : Fin n ↦ x k) c)
        (fun i : Fin n ↦ Fin.lastCases (u i) (fun k : Fin n ↦ s.points i.castSucc k) c)
        r
  let C : Fin n → Matrix (Fin n) (Fin n) ℝ := fun j ↦
    Matrix.of fun k c ↦
      Fin.cases (x c) (fun i : Fin n ↦ s.points i.castSucc c) (j.succ.succAbove k)
  have hM_sub : ∀ (u : Fin n → ℝ) (j : Fin n),
      (M u).submatrix j.succ.succAbove Fin.castSucc = C j := by
    intro u j
    ext k c
    simp only [Matrix.submatrix_apply, M, C, Matrix.of_apply]
    refine Fin.cases ?_ (fun i ↦ ?_) (j.succ.succAbove k)
    · simp
    · simp
  have hM_det : ∀ u : Fin n → ℝ,
      (M u).det = ∑ j : Fin n, (-1 : ℝ) ^ (j.val + 1 + n) * u j * (C j).det := by
    intro u
    rw [Matrix.det_succ_column (M u) (Fin.last n), Fin.sum_univ_succ]
    have h0term : (-1 : ℝ) ^ ((0 : Fin (n + 1)).val + (Fin.last n).val) *
        M u 0 (Fin.last n) *
          ((M u).submatrix (0 : Fin (n + 1)).succAbove (Fin.last n).succAbove).det = 0 := by
      simp [M]
    rw [h0term, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcol : (Fin.last n).succAbove = Fin.castSucc := Fin.succAbove_last
    rw [hcol, hM_sub]
    simp [M]
  have hC_abs_det : ∀ j : Fin n, |(C j).det| = |detReplaceRow s j.castSucc x| := by
    intro j
    let D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      (vertexMatrix s).updateRow j.castSucc (augVec x)
    let B : Matrix (Fin n) (Fin n) ℝ := D.submatrix Fin.castSucc Fin.castSucc
    have hD_det : D.det = B.det := by
      rw [Matrix.det_succ_row D (Fin.last n), Finset.sum_eq_single (Fin.last n)]
      · have hne : Fin.last n ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
        have hsign : (-1 : ℝ) ^ (n + n) = 1 := by
          rw [← two_mul, pow_mul]; norm_num
        simp only [Fin.val_last, Fin.succAbove_last, hsign, one_mul]
        have hlast1 : D (Fin.last n) (Fin.last n) = 1 := by
          simp [D, Matrix.updateRow_ne hne, vertexMatrix_apply, augVec_last]
        rw [hlast1, one_mul]
      · intro c _ hc
        rcases Fin.exists_castSucc_eq.mpr hc with ⟨k, rfl⟩
        have hne : Fin.last n ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
        have hzero : D (Fin.last n) k.castSucc = 0 := by
          simp [D, Matrix.updateRow_ne hne, vertexMatrix_apply, augVec_castSucc, h0]
        simp [hzero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hCB : C j = B.submatrix (cycleRowPerm j) id := by
      ext k c
      simp only [C, B, D, Matrix.submatrix_apply, Matrix.of_apply, id_eq]
      by_cases hk0 : k.val = 0
      · have hsa : j.succ.succAbove k = 0 := by
          rw [Fin.succAbove_of_castSucc_lt]
          · exact Fin.ext hk0
          · exact Fin.lt_def.mpr (by dsimp; omega)
        have hperm : cycleRowPerm j k = j := by
          change (if hk0' : k.val = 0 then j else _) = j
          simp only [hk0, ↓reduceDIte]
        rw [hsa, hperm, Fin.cases_zero, Matrix.updateRow_self, augVec_castSucc]
      · by_cases hkj : k.val ≤ j.val
        · have hsa : j.succ.succAbove k = (⟨k.val - 1, by omega⟩ : Fin n).succ := by
            rw [Fin.succAbove_of_castSucc_lt]
            · exact Fin.ext (by dsimp; omega)
            · exact Fin.lt_def.mpr (by dsimp; omega)
          have hperm : cycleRowPerm j k = ⟨k.val - 1, by omega⟩ := by
            change (if hk0' : k.val = 0 then j
              else if hkj' : k.val ≤ j.val then ⟨k.val - 1, by omega⟩ else k) = _
            simp only [hk0, hkj, ↓reduceDIte]
          have hne : (⟨k.val - 1, by omega⟩ : Fin n).castSucc ≠ j.castSucc := by
            intro hc
            have := congr_arg Fin.val hc
            dsimp at this
            omega
          rw [hsa, hperm, Fin.cases_succ, Matrix.updateRow_ne hne, vertexMatrix_apply,
            augVec_castSucc]
        · have hsa : j.succ.succAbove k = k.succ := by
            rw [Fin.succAbove_of_le_castSucc]
            exact Fin.le_def.mpr (by dsimp; omega)
          have hperm : cycleRowPerm j k = k := by
            change (if hk0' : k.val = 0 then j
              else if hkj' : k.val ≤ j.val then ⟨k.val - 1, by omega⟩ else k) = k
            simp only [hk0, hkj, ↓reduceDIte]
          have hne : k.castSucc ≠ j.castSucc := by
            intro hc
            have := congr_arg Fin.val hc
            dsimp at this
            omega
          rw [hsa, hperm, Fin.cases_succ, Matrix.updateRow_ne hne, vertexMatrix_apply,
            augVec_castSucc]
    rw [detReplaceRow_def, ← show D = (vertexMatrix s).updateRow j.castSucc (augVec x) from rfl,
      hD_det, hCB, Matrix.det_permute, abs_mul]
    have hsign_abs : |(Equiv.Perm.sign (cycleRowPerm j) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (cycleRowPerm j)) with h | h <;> simp [h]
    rw [hsign_abs, one_mul]
  let coeff : Fin n → ℝ := fun j ↦ (-1 : ℝ) ^ (j.val + 1 + n) * (C j).det
  let u : Fin n → ℝ := fun j ↦ if 0 ≤ coeff j then 1 else -1
  let v : Fin n → ℝ := fun j ↦ if 0 ≤ coeff j then 1 else 0
  let w : Fin n → ℝ := fun j ↦ if 0 ≤ coeff j then 0 else 1
  have hsum_eq_det : ∑ j : Fin n, |detReplaceRow s j.castSucc x| = (M u).det := by
    rw [hM_det]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrearr : (-1 : ℝ) ^ (j.val + 1 + n) * u j * (C j).det = u j * coeff j := by
      dsimp only [coeff]; ring
    rw [hrearr]
    have hcoeff_abs : |coeff j| = |detReplaceRow s j.castSucc x| := by
      dsimp only [coeff]
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hC_abs_det]
    rw [← hcoeff_abs]
    dsimp only [u]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hdet_sub : (M u).det = (M v).det - (M w).det := by
    rw [hM_det u, hM_det v, hM_det w, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have huvw : u j = v j - w j := by
      dsimp only [u, v, w]
      split_ifs <;> norm_num
    rw [huvw]
    ring
  have hM_Icc : ∀ z : Fin n → ℝ, (∀ j, z j ∈ Set.Icc (0 : ℝ) 1) →
      ∀ r c, M z r c ∈ Set.Icc (0 : ℝ) 1 := by
    intro z hz r c
    simp only [M, Matrix.of_apply]
    refine Fin.cases ?_ (fun i ↦ ?_) r
    · simp only [Fin.cases_zero]
      refine Fin.lastCases ?_ (fun k ↦ ?_) c
      · simp
      · simp only [Fin.lastCases_castSucc]
        exact (mem_unitCube_iff.mp hxQ) k
    · simp only [Fin.cases_succ]
      refine Fin.lastCases ?_ (fun k ↦ ?_) c
      · simp only [Fin.lastCases_last]
        exact hz i
      · simp only [Fin.lastCases_castSucc]
        exact (mem_unitCube_iff.mp (hs i.castSucc)) k
  have hv_le : |(M v).det| ≤ maxZeroOneDet (n + 1) :=
    abs_det_le_maxZeroOneDet_of_mem_Icc (M v) (hM_Icc v fun j ↦ by dsimp [v]; split_ifs <;> simp)
  have hw_le : |(M w).det| ≤ maxZeroOneDet (n + 1) :=
    abs_det_le_maxZeroOneDet_of_mem_Icc (M w) (hM_Icc w fun j ↦ by dsimp [w]; split_ifs <;> simp)
  have hsum_le : ∑ j : Fin n, |detReplaceRow s j.castSucc x| ≤ 2 * maxZeroOneDet (n + 1) := by
    rw [hsum_eq_det, hdet_sub]
    have h1 := le_abs_self (M v).det
    have h2 := neg_le_abs (M w).det
    linarith
  have hdiv_le :
      (∑ j : Fin n, |detReplaceRow s j.castSucc x|) / maxZeroOneDet n ≤
        2 * maxZeroOneDet (n + 1) / maxZeroOneDet n :=
    div_le_div_of_nonneg_right hsum_le hhn_pos.le
  linarith

/-- **Theorem 1**: For any maximum-volume $n$-simplex $S \subset Q_n$ sharing at least one vertex
with $\mathrm{ver}(Q_n)$, the norm of its interpolation projector on $Q_n$ satisfies
$\|P\|_{Q_n} \le 2 h_{n+1} / h_n + 1$. -/
theorem theorem1_maxVolume_norm_le {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hs : ∀ j, s.points j ∈ unitCube n)
    (hvol : s.volume = maxSimplexVol n)
    (hvert : ∃ k : Fin (n + 1), s.points k ∈ unitCubeVertices n) :
    ‖interpProjector (K := unitCube n) s hs‖ ≤
      2 * maxZeroOneDet (n + 1) / maxZeroOneDet n + 1 := by
  classical
  rcases hvert with ⟨k, hk⟩
  let σ : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap k (Fin.last n)
  let s₁ := s.reindex σ
  have hs₁ : ∀ j, s₁.points j ∈ unitCube n := fun j ↦ by
    simpa [s₁] using hs (σ.symm j)
  have hvol₁ : s₁.volume = maxSimplexVol n := by
    rw [show s₁ = s.reindex σ from rfl, Affine.Simplex.volume_reindex, hvol]
  have hnorm₁ : ‖interpProjector (K := unitCube n) s₁ hs₁‖ =
      ‖interpProjector (K := unitCube n) s hs‖ :=
    norm_interpProjector_reindex s hs σ
  have hlast₁ : s₁.points (Fin.last n) ∈ unitCubeVertices n := by
    have hpt : s₁.points (Fin.last n) = s.points k := by
      simp [s₁, σ]
    rw [hpt]
    exact hk
  let flip : Fin n → Bool := fun i ↦ decide (s₁.points (Fin.last n) i = 1)
  let r := cubeReflect flip
  let s₂ := s₁.map r.toAffineMap r.injective
  have hs₂ : ∀ j, s₂.points j ∈ unitCube n := fun j ↦ by
    have hm : r (s₁.points j) ∈ r '' unitCube n := Set.mem_image_of_mem r (hs₁ j)
    rw [cubeReflect_image_unitCube] at hm
    exact hm
  have hvol₂ : s₂.volume = maxSimplexVol n := by
    have : s₂ = s₁.map r.toAffineIsometry.toAffineMap r.toAffineIsometry.injective := rfl
    rw [this, Affine.Simplex.volume_map, hvol₁]
  have hnorm₂ : ‖interpProjector (K := unitCube n) s₂ hs₂‖ =
      ‖interpProjector (K := unitCube n) s₁ hs₁‖ :=
    norm_interpProjector_map_affineEquiv r.toAffineEquiv (cubeReflect_image_unitCube flip) s₁ hs₁
  have h0₂ : s₂.points (Fin.last n) = 0 := by
    ext i
    change r (s₁.points (Fin.last n)) i = 0
    rw [cubeReflect_apply]
    rcases (mem_unitCubeVertices_iff.mp hlast₁) i with h0 | h1
    · simp [flip, h0]
    · simp [flip, h1]
  rw [← hnorm₁, ← hnorm₂]
  exact theorem1_vertex_zero s₂ hs₂ hvol₂ h0₂

/-- **Corollary 1**: The minimal interpolation projector norm on the unit cube satisfies
$\theta_n \le 2 h_{n+1} / h_n + 1$. -/
theorem corollary1_theta_le (n : ℕ) :
    minProjectorNorm n ≤ 2 * maxZeroOneDet (n + 1) / maxZeroOneDet n + 1 := by
  rcases exists_maxVolume_simplex_vertex_zero n with ⟨s, hsV, _, hvol⟩
  have hs : ∀ j, s.points j ∈ unitCube n := fun j ↦
    unitCubeVertices_subset_unitCube n (Finset.mem_coe.mpr (hsV j))
  exact (minProjectorNorm_le s hs).trans
    (theorem1_maxVolume_norm_le s hs hvol ⟨Fin.last n, hsV (Fin.last n)⟩)

/-! ### Nevskii Lower Bound on $\theta_n$ -/

private lemma volume_unitCube (n : ℕ) :
    MeasureTheory.volume (unitCube n) = 1 := by
  have hpre : unitCube n =
      WithLp.ofLp ⁻¹' Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp [mem_unitCube_iff, Set.Icc]
  have hmeas : MeasurableSet (Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [hpre, (PiLp.volume_preserving_ofLp (ι := Fin n)).measure_preimage hmeas.nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc]

private lemma lagrangePoly_stdCornerSimplex_castSucc {n : ℕ} (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    lagrangePoly (stdCornerSimplex n) i.castSucc x = x i := by
  let L : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ := (EuclideanSpace.proj i).toLinearMap.toAffineMap
  have h := affineMap_eq_sum_lagrangePoly (stdCornerSimplex n) L x
  change L x = _ at h
  rw [show x i = L x from rfl, h, Finset.sum_eq_single i.castSucc]
  · change lagrangePoly (stdCornerSimplex n) i.castSucc x =
      (stdCornerSimplex n).points i.castSucc i * lagrangePoly (stdCornerSimplex n) i.castSucc x
    rw [stdCornerSimplex_points_castSucc]
    simp [EuclideanSpace.single]
  · intro j _ hj
    change (stdCornerSimplex n).points j i * lagrangePoly (stdCornerSimplex n) j x = 0
    revert hj
    refine Fin.lastCases ?_ (fun k hkj ↦ ?_) j
    · intro _
      simp [stdCornerSimplex_points_last]
    · have hki : k ≠ i := fun hc ↦ hkj (by rw [hc])
      rw [stdCornerSimplex_points_castSucc]
      simp [EuclideanSpace.single, hki.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma lagrangePoly_stdCornerSimplex_last {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    lagrangePoly (stdCornerSimplex n) (Fin.last n) x = 1 - ∑ i : Fin n, x i := by
  have hsum := sum_lagrangePoly_eq_one (stdCornerSimplex n) x
  rw [Fin.sum_univ_castSucc] at hsum
  simp_rw [lagrangePoly_stdCornerSimplex_castSucc] at hsum
  linarith

private lemma volume_stdCornerSimplex_closedInterior (n : ℕ) :
    MeasureTheory.volume (stdCornerSimplex n).closedInterior =
      ENNReal.ofReal (n.factorial : ℝ)⁻¹ := by
  have hsub : (stdCornerSimplex n).closedInterior ⊆ unitCube n := by
    intro x hx
    rw [mem_closedInterior_iff_lagrangePoly_nonneg] at hx
    rw [mem_unitCube_iff]
    intro i
    have hi : 0 ≤ x i := by
      have := hx i.castSucc
      rwa [lagrangePoly_stdCornerSimplex_castSucc] at this
    have hlast : 0 ≤ 1 - ∑ k : Fin n, x k := by
      have := hx (Fin.last n)
      rwa [lagrangePoly_stdCornerSimplex_last] at this
    have hle : x i ≤ ∑ k : Fin n, x k :=
      Finset.single_le_sum (fun k _ ↦ by
        have := hx k.castSucc
        rwa [lagrangePoly_stdCornerSimplex_castSucc] at this) (Finset.mem_univ i)
    exact ⟨hi, by linarith⟩
  have hfin : MeasureTheory.volume (stdCornerSimplex n).closedInterior ≠ ⊤ := by
    have hle := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
    rw [volume_unitCube] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hreal : (MeasureTheory.volume (stdCornerSimplex n).closedInterior).toReal =
      (n.factorial : ℝ)⁻¹ := by
    rw [← MeasureTheory.Measure.real_def,
      ← Affine.Simplex.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin,
      stdCornerSimplex_volume]
  rw [← hreal, ENNReal.ofReal_toReal hfin]

/-- Volume inequality linking any simplex in $Q_n$ to its interpolation projector norm $R$:
$1 \le |\det(\mathbf{S})| \cdot 2^n R^n / n!$. -/
private lemma one_le_abs_det_mul_l1Ball_vol {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hs : ∀ j, s.points j ∈ unitCube n) :
    1 ≤ |(vertexMatrix s).det| *
      ((2 : ℝ) ^ n * ‖interpProjector (K := unitCube n) s hs‖ ^ n / (n.factorial : ℝ)) := by
  classical
  let R : ℝ := ‖interpProjector (K := unitCube n) s hs‖
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (one_le_norm_interpProjector s hs)
  let p₀ : EuclideanSpace ℝ (Fin n) := s.points (Fin.last n)
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (s.points j.castSucc - p₀) i
  let eLp : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    eLp.symm.toLinearMap.comp ((Matrix.toLin' M).comp eLp.toLinearMap)
  have hT_apply : ∀ (y : EuclideanSpace ℝ (Fin n)) (i : Fin n),
      T y i = ∑ j : Fin n, y j * (s.points j.castSucc i - p₀ i) := by
    intro y i
    change (M *ᵥ (fun j : Fin n ↦ y j)) i = _
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [M, mul_comm]
  have hdet_T : |LinearMap.det T| = |(vertexMatrix s).det| := by
    have hdetM : LinearMap.det T = M.det := by
      rw [show T = (eLp.symm : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∘ₗ
        (Matrix.toLin' M) ∘ₗ (eLp.symm.symm : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin n → ℝ)) from rfl,
        LinearMap.det_conj (Matrix.toLin' M) eLp.symm, LinearMap.det_toLin']
    rw [hdetM]
    -- Relate `|M.det|` to `|(vertexMatrix s).det|` via simplex volume formula.
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun r c ↦
        if r = Fin.last n then vertexMatrix s (Fin.last n) c
        else vertexMatrix s r c - vertexMatrix s (Fin.last n) c
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun r k ↦
        (if r = k then 1 else 0) + (if r ≠ Fin.last n ∧ k = Fin.last n then 1 else 0)
    have hLB : L * B = vertexMatrix s := by
      ext r c
      rw [Matrix.mul_apply]
      by_cases hr : r = Fin.last n
      · subst hr
        rw [Finset.sum_eq_single (Fin.last n)]
        · simp [L, B]
        · intro k _ hk; simp [L, hk.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_add r (Fin.last n)]
        · simp [L, B, hr]
        · exact hr
        · intro k _ hkr
          simp [L, Ne.symm hkr.1, hkr.2]
        · intro h; exact absurd (Finset.mem_univ r) h
        · intro h; exact absurd (Finset.mem_univ _) h
    have hL_tri : L.BlockTriangular id := by
      intro r k hk
      have hne : r ≠ k := ne_of_gt hk
      have hk_last : k ≠ Fin.last n := ne_of_lt (lt_of_lt_of_le hk (Fin.le_last r))
      simp [L, hne, hk_last]
    have hL_det : L.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hL_tri]
      refine Finset.prod_eq_one fun r _ ↦ ?_
      by_cases hr : r = Fin.last n <;> simp [L, hr]
    have hB_det : B.det = Mᵀ.det := by
      rw [Matrix.det_succ_column (n := n) B (Fin.last n), Finset.sum_eq_single (Fin.last n)]
      · simp only [Fin.val_last, Fin.succAbove_last]
        have hsign : (-1 : ℝ) ^ (n + n) = 1 := by rw [← two_mul, pow_mul]; norm_num
        have hlast1 : B (Fin.last n) (Fin.last n) = 1 := by simp [B]
        rw [hsign, hlast1, one_mul, one_mul]
        congr 1
        ext i j
        simp [B, M, p₀, Fin.ne_of_lt (Fin.castSucc_lt_last i)]
      · intro r _ hr
        have hzero : B r (Fin.last n) = 0 := by simp [B, hr]
        simp [hzero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hLB, Matrix.det_mul, hL_det, one_mul, hB_det, Matrix.det_transpose]
  let B₁ : Set (EuclideanSpace ℝ (Fin n)) := {y | ∑ i : Fin n, |y i| ≤ R}
  have hQ_sub : unitCube n ⊆ (fun y ↦ T y + p₀) '' B₁ := by
    intro x hx
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ lagrangePoly s i.castSucc x)
    refine ⟨y, ?_, ?_⟩
    · change ∑ i : Fin n, |lagrangePoly s i.castSucc x| ≤ R
      have hle1 : ∑ i : Fin n, |lagrangePoly s i.castSucc x| ≤
          ∑ j : Fin (n + 1), |lagrangePoly s j x| := by
        rw [Fin.sum_univ_castSucc]
        linarith [abs_nonneg (lagrangePoly s (Fin.last n) x)]
      exact hle1.trans (sum_abs_lagrangePoly_le_norm s hs hx)
    · ext i
      change T y i + p₀ i = x i
      rw [hT_apply]
      have hpts := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i)
        (sum_lagrangePoly_smul_points s x)
      rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_castSucc] at hpts
      have hsum1 := sum_lagrangePoly_eq_one s x
      rw [Fin.sum_univ_castSucc] at hsum1
      have hrearr :
          (∑ j : Fin n, lagrangePoly s j.castSucc x * (s.points j.castSucc i - p₀ i)) + p₀ i =
            (∑ j : Fin n, lagrangePoly s j.castSucc x * s.points j.castSucc i) +
              (1 - ∑ j : Fin n, lagrangePoly s j.castSucc x) * p₀ i := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        ring
      have hlast_eq : 1 - ∑ j : Fin n, lagrangePoly s j.castSucc x =
          lagrangePoly s (Fin.last n) x := by linarith
      change (∑ j : Fin n, lagrangePoly s j.castSucc x * (s.points j.castSucc i - p₀ i)) + p₀ i =
        x i
      rw [hrearr, hlast_eq]
      simpa [p₀, smul_eq_mul] using hpts
  -- Cover `B₁` by `2^n` scaled sign-reflected copies of `(stdCornerSimplex n).closedInterior`.
  let S : (Fin n → Bool) → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := fun ε ↦
    eLp.symm.toLinearMap.comp
      ((Matrix.toLin' (Matrix.diagonal fun i : Fin n ↦ if ε i then R else -R)).comp
        eLp.toLinearMap)
  have hS_det : ∀ ε : Fin n → Bool, |LinearMap.det (S ε)| = R ^ n := by
    intro ε
    have hdet : LinearMap.det (S ε) = ∏ i : Fin n, (if ε i then R else -R) := by
      rw [show S ε = (eLp.symm : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∘ₗ
        (Matrix.toLin' (Matrix.diagonal fun i : Fin n ↦ if ε i then R else -R)) ∘ₗ
          (eLp.symm.symm : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin n → ℝ)) from rfl,
        LinearMap.det_conj _ eLp.symm, LinearMap.det_toLin', Matrix.det_diagonal]
    rw [hdet, Finset.abs_prod]
    calc ∏ i : Fin n, |if ε i then R else -R|
        = ∏ _i : Fin n, R := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            cases ε i <;> simp [abs_of_pos hR_pos]
      _ = R ^ n := by simp
  have hB₁_sub : B₁ ⊆ ⋃ ε : Fin n → Bool, S ε '' (stdCornerSimplex n).closedInterior := by
    intro y hy
    let ε : Fin n → Bool := fun i ↦ decide (0 ≤ y i)
    let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ |y i| / R)
    refine Set.mem_iUnion.mpr ⟨ε, z, ?_, ?_⟩
    · rw [mem_closedInterior_iff_lagrangePoly_nonneg]
      intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [lagrangePoly_stdCornerSimplex_last]
        have hsum_z : ∑ i : Fin n, z i = (∑ i : Fin n, |y i|) / R := by
          rw [Finset.sum_div]
        rw [hsum_z]
        have hle : (∑ i : Fin n, |y i|) / R ≤ 1 := (div_le_one hR_pos).mpr hy
        linarith
      · rw [lagrangePoly_stdCornerSimplex_castSucc]
        exact div_nonneg (abs_nonneg _) hR_pos.le
    · ext i
      change (Matrix.diagonal (fun k : Fin n ↦ if ε k then R else -R) *ᵥ (fun k ↦ |y k| / R)) i =
        y i
      rw [Matrix.mulVec_diagonal]
      by_cases h0 : 0 ≤ y i
      · simp [ε, h0, abs_of_nonneg h0, mul_div_cancel₀ _ hR_pos.ne']
      · have hlt : y i < 0 := lt_of_not_ge h0
        simp [ε, h0, abs_of_neg hlt, mul_div_cancel₀ _ hR_pos.ne']
  have hvol_B₁ : MeasureTheory.volume B₁ ≤
      ENNReal.ofReal ((2 : ℝ) ^ n * R ^ n / (n.factorial : ℝ)) := by
    calc MeasureTheory.volume B₁
        ≤ MeasureTheory.volume (⋃ ε : Fin n → Bool, S ε '' (stdCornerSimplex n).closedInterior) :=
          MeasureTheory.measure_mono hB₁_sub
      _ ≤ ∑ ε : Fin n → Bool,
            MeasureTheory.volume (S ε '' (stdCornerSimplex n).closedInterior) := by
          simpa using MeasureTheory.measure_biUnion_finset_le (μ := MeasureTheory.volume)
            Finset.univ (fun ε : Fin n → Bool ↦ S ε '' (stdCornerSimplex n).closedInterior)
      _ = ∑ _ε : Fin n → Bool,
            ENNReal.ofReal (R ^ n) * ENNReal.ofReal (n.factorial : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun ε _ ↦ ?_
          rw [MeasureTheory.Measure.addHaar_image_linearMap, hS_det ε,
            volume_stdCornerSimplex_closedInterior]
      _ = (Fintype.card (Fin n → Bool) : ENNReal) *
            (ENNReal.ofReal (R ^ n) * ENNReal.ofReal (n.factorial : ℝ)⁻¹) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ENNReal.ofReal ((2 : ℝ) ^ n * R ^ n / (n.factorial : ℝ)) := by
          have hcard : (Fintype.card (Fin n → Bool) : ENNReal) = ENNReal.ofReal ((2 : ℝ) ^ n) := by
            simp [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
          rw [hcard, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv, mul_assoc]
  have hmeas_trans :
      MeasureTheory.volume ((fun y ↦ T y + p₀) '' B₁) = MeasureTheory.volume (T '' B₁) := by
    have hset : (fun y ↦ T y + p₀) '' B₁ = (fun x ↦ x + (-p₀)) ⁻¹' (T '' B₁) := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, by abel⟩
      · rintro ⟨y, hy, hxy⟩; exact ⟨y, hy, by rw [hxy]; abel⟩
    rw [hset, MeasureTheory.measure_preimage_add_right]
  have hvol_chain : (1 : ENNReal) ≤
      ENNReal.ofReal (|(vertexMatrix s).det| * ((2 : ℝ) ^ n * R ^ n / (n.factorial : ℝ))) := by
    calc (1 : ENNReal)
        = MeasureTheory.volume (unitCube n) := (volume_unitCube n).symm
      _ ≤ MeasureTheory.volume ((fun y ↦ T y + p₀) '' B₁) := MeasureTheory.measure_mono hQ_sub
      _ = MeasureTheory.volume (T '' B₁) := hmeas_trans
      _ = ENNReal.ofReal |LinearMap.det T| * MeasureTheory.volume B₁ :=
          MeasureTheory.Measure.addHaar_image_linearMap _ _ _
      _ ≤ ENNReal.ofReal |(vertexMatrix s).det| *
            ENNReal.ofReal ((2 : ℝ) ^ n * R ^ n / (n.factorial : ℝ)) := by
          rw [hdet_T]
          exact mul_le_mul_right hvol_B₁ _
      _ = ENNReal.ofReal (|(vertexMatrix s).det| * ((2 : ℝ) ^ n * R ^ n / (n.factorial : ℝ))) :=
          (ENNReal.ofReal_mul (abs_nonneg _)).symm
  rw [← ENNReal.ofReal_one] at hvol_chain
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_chain

/-- **Nevskii's lower bound**: for every $n \in \mathbb{N}$,
$\theta_n > \sqrt{n - 1} / e$. -/
theorem theta_gt_sqrt_sub_one_div_exp (n : ℕ) :
    Real.sqrt ((n : ℝ) - 1) / Real.exp 1 < minProjectorNorm n := by
  have htheta_ge_one : 1 ≤ minProjectorNorm n :=
    le_minProjectorNorm fun s hs ↦ one_le_norm_interpProjector s hs
  by_cases hn : n ≤ 1
  · have hsub : (n : ℝ) - 1 ≤ 0 := by
      have : (n : ℝ) ≤ 1 := by exact_mod_cast hn
      linarith
    rw [Real.sqrt_eq_zero_of_nonpos hsub, zero_div]
    linarith
  · have hn2 : 2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    let c : ℝ :=
      ((n.factorial : ℝ) / ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2)) ^ (1 / (n : ℝ))
    have hc_le : c ≤ minProjectorNorm n := by
      refine le_minProjectorNorm fun s hs ↦ ?_
      let R : ℝ := ‖interpProjector (K := unitCube n) s hs‖
      have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (one_le_norm_interpProjector s hs)
      have hvol := one_le_abs_det_mul_l1Ball_vol s hs
      have hdet_le : |(vertexMatrix s).det| ≤
          ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) / (2 : ℝ) ^ n :=
        (abs_det_vertexMatrix_le_maxZeroOneDet s hs).trans (hadamard_det_bound n)
      have h1 : 1 ≤ (((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) / (2 : ℝ) ^ n) *
          ((2 : ℝ) ^ n * R ^ n / (n.factorial : ℝ)) :=
        hvol.trans (mul_le_mul_of_nonneg_right hdet_le (by positivity))
      have h2 : (n.factorial : ℝ) / ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) ≤ R ^ n := by
        have h2pow : (2 : ℝ) ^ n ≠ 0 := by positivity
        have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
        have hpow : (0 : ℝ) < ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) := by positivity
        have hsimp : (((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) / (2 : ℝ) ^ n) *
            ((2 : ℝ) ^ n * R ^ n / (n.factorial : ℝ)) =
              ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) * R ^ n / (n.factorial : ℝ) := by
          field_simp [h2pow]
        rw [hsimp, one_le_div hfac] at h1
        exact (div_le_iff₀ hpow).mpr (by linarith)
      have hpow_le : c ≤ (R ^ n) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (by positivity) h2 (by positivity)
      have hRn : (R ^ n) ^ (1 / (n : ℝ)) = R := by
        rw [← Real.rpow_natCast R n, ← Real.rpow_mul hR_pos.le,
          mul_one_div_cancel hn_pos.ne', Real.rpow_one]
      rwa [hRn] at hpow_le
    -- Show `√(n - 1) / e < c` by comparing `2n`-th powers using Stirling's inequality.
    have hlt_c : Real.sqrt ((n : ℝ) - 1) / Real.exp 1 < c := by
      have hstirling : Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n ≤
          (n.factorial : ℝ) :=
        Stirling.le_factorial_stirling n
      have hstirling_mul : Real.sqrt (2 * Real.pi * (n : ℝ)) * (n : ℝ) ^ n ≤
          (n.factorial : ℝ) * (Real.exp 1) ^ n := by
        have h := mul_le_mul_of_nonneg_right hstirling (pow_nonneg hexp_pos.le n)
        rw [mul_assoc, div_pow, div_mul_cancel₀ _ (pow_ne_zero n hexp_pos.ne')] at h
        exact h
      have hstirling_sq : (2 * Real.pi * (n : ℝ)) * ((n : ℝ) ^ 2) ^ n ≤
          ((n.factorial : ℝ) * (Real.exp 1) ^ n) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hstirling_mul 2
        rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm n 2, pow_mul] at hsq
        exact hsq
      have hpi : (n : ℝ) + 1 < 2 * Real.pi * (n : ℝ) := by
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        nlinarith
      have hsq_lt : ((n : ℝ) ^ 2 - 1) ^ n < ((n : ℝ) ^ 2) ^ n := by
        have hbase_pos : 0 ≤ (n : ℝ) ^ 2 - 1 := by nlinarith
        exact pow_lt_pow_left₀ (by linarith) hbase_pos (by omega)
      have hlhs_sq :
          ((Real.sqrt ((n : ℝ) - 1)) ^ n * ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2)) ^ 2 =
            ((n : ℝ) + 1) * ((n : ℝ) ^ 2 - 1) ^ n := by
        rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hnm1_pos.le]
        have hrpow_sq : (((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2)) ^ 2 = ((n : ℝ) + 1) ^ (n + 1) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnp1_pos.le, Nat.cast_ofNat,
            div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), ← Nat.cast_add_one, Real.rpow_natCast]
        rw [hrpow_sq, pow_succ, mul_comm (((n : ℝ) + 1) ^ n) ((n : ℝ) + 1), ← mul_assoc,
          mul_comm (((n : ℝ) - 1) ^ n) ((n : ℝ) + 1), mul_assoc, ← mul_pow]
        have hdiff : ((n : ℝ) - 1) * ((n : ℝ) + 1) = (n : ℝ) ^ 2 - 1 := by ring
        rw [hdiff]
      have hprod_lt :
          ((Real.sqrt ((n : ℝ) - 1)) ^ n * ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2)) ^ 2 <
            ((n.factorial : ℝ) * (Real.exp 1) ^ n) ^ 2 := by
        rw [hlhs_sq]
        have h1 : ((n : ℝ) + 1) * ((n : ℝ) ^ 2 - 1) ^ n <
            (2 * Real.pi * (n : ℝ)) * ((n : ℝ) ^ 2) ^ n :=
          mul_lt_mul'' hpi hsq_lt hnp1_pos.le (pow_nonneg (by nlinarith) n)
        exact h1.trans_le hstirling_sq
      have hpow_lt :
          (Real.sqrt ((n : ℝ) - 1)) ^ n * ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) <
            (n.factorial : ℝ) * (Real.exp 1) ^ n := by
        nlinarith [sq_nonneg ((Real.sqrt ((n : ℝ) - 1)) ^ n *
          ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) - (n.factorial : ℝ) * (Real.exp 1) ^ n),
          show (0 : ℝ) ≤ (Real.sqrt ((n : ℝ) - 1)) ^ n *
            ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) by positivity,
          show (0 : ℝ) ≤ (n.factorial : ℝ) * (Real.exp 1) ^ n by positivity]
      have hdiv_lt : (Real.sqrt ((n : ℝ) - 1) / Real.exp 1) ^ n <
          (n.factorial : ℝ) / ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) := by
        rw [div_pow, div_lt_div_iff₀ (pow_pos hexp_pos n) (by positivity)]
        exact hpow_lt
      have hrpow_lt := Real.rpow_lt_rpow (by positivity) hdiv_lt (by positivity : (0 : ℝ) < 1 / n)
      have hbase_pos : 0 ≤ Real.sqrt ((n : ℝ) - 1) / Real.exp 1 := by positivity
      have hlhs_rpow : ((Real.sqrt ((n : ℝ) - 1) / Real.exp 1) ^ n) ^ (1 / (n : ℝ)) =
          Real.sqrt ((n : ℝ) - 1) / Real.exp 1 := by
        rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hbase_pos,
          mul_one_div_cancel hn_pos.ne', Real.rpow_one]
      rwa [hlhs_rpow] at hrpow_lt
    exact hlt_c.trans_le hc_le

/-- There exists a universal constant $\gamma > 0$ such that $\theta_n \ge \gamma \sqrt{n}$ for
every $n \in \mathbb{N}$. -/
theorem exists_gamma_theta_ge_sqrt :
    ∃ γ : ℝ, 0 < γ ∧ ∀ n : ℕ, γ * Real.sqrt (n : ℝ) ≤ minProjectorNorm n := by
  refine ⟨1 / (2 * Real.exp 1), by positivity, fun n ↦ ?_⟩
  have htheta_ge_one : 1 ≤ minProjectorNorm n :=
    le_minProjectorNorm fun s hs ↦ one_le_norm_interpProjector s hs
  by_cases hn : n ≤ 1
  · interval_cases n
    · simp; linarith
    · simp only [Nat.cast_one, Real.sqrt_one, mul_one]
      have hexp : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hlt : 1 / (2 * Real.exp 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      exact hlt.trans htheta_ge_one
  · have hn2 : 2 ≤ n := by omega
    have hsqrt_le : Real.sqrt (n : ℝ) / 2 ≤ Real.sqrt ((n : ℝ) - 1) := by
      have hsq : (Real.sqrt (n : ℝ) / 2) ^ 2 ≤ (n : ℝ) - 1 := by
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      exact (Real.le_sqrt (by positivity) (by
        have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith)).mpr hsq
    have h1 : 1 / (2 * Real.exp 1) * Real.sqrt (n : ℝ) ≤
        Real.sqrt ((n : ℝ) - 1) / Real.exp 1 := by
      have heq : 1 / (2 * Real.exp 1) * Real.sqrt (n : ℝ) =
          (Real.sqrt (n : ℝ) / 2) / Real.exp 1 := by ring
      rw [heq]
      exact div_le_div_of_nonneg_right hsqrt_le (Real.exp_pos 1).le
    exact h1.trans (theta_gt_sqrt_sub_one_div_exp n).le

/-! ### Corollary 2 and Explicit Ratio Bounds -/

/-- Explicit lower bounds for the determinant ratio $h_{n+1} / h_n$ from Corollary 1 and
Nevskii's lower bound on $\theta_n$. -/
theorem explicit_h_ratio_lower (n : ℕ) :
    (minProjectorNorm n - 1) / 2 ≤ maxZeroOneDet (n + 1) / maxZeroOneDet n ∧
    Real.sqrt ((n : ℝ) - 1) / (2 * Real.exp 1) - 1 / 2 <
      maxZeroOneDet (n + 1) / maxZeroOneDet n := by
  have h1 : (minProjectorNorm n - 1) / 2 ≤ maxZeroOneDet (n + 1) / maxZeroOneDet n := by
    have hc := corollary1_theta_le n
    rw [mul_div_assoc] at hc
    linarith
  refine ⟨h1, ?_⟩
  have ht := theta_gt_sqrt_sub_one_div_exp n
  have hrewrite : Real.sqrt ((n : ℝ) - 1) / (2 * Real.exp 1) - 1 / 2 =
      (Real.sqrt ((n : ℝ) - 1) / Real.exp 1 - 1) / 2 := by ring
  rw [hrewrite]
  linarith

/-- Explicit relation and lower bound for the maximum simplex volume ratio $\nu_{n+1} / \nu_n$. -/
theorem explicit_nu_ratio_lower (n : ℕ) :
    maxSimplexVol (n + 1) / maxSimplexVol n =
      maxZeroOneDet (n + 1) / (((n : ℝ) + 1) * maxZeroOneDet n) ∧
    Real.sqrt ((n : ℝ) - 1) / (2 * Real.exp 1 * ((n : ℝ) + 1)) - 1 / (2 * ((n : ℝ) + 1)) <
      maxSimplexVol (n + 1) / maxSimplexVol n := by
  have hfac_n : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hhn : maxZeroOneDet n = (n.factorial : ℝ) * maxSimplexVol n :=
    maxZeroOneDet_eq_factorial_mul_maxSimplexVol n
  have hhn1 : maxZeroOneDet (n + 1) = ((n + 1).factorial : ℝ) * maxSimplexVol (n + 1) :=
    maxZeroOneDet_eq_factorial_mul_maxSimplexVol (n + 1)
  have hvol_eq : maxSimplexVol (n + 1) / maxSimplexVol n =
      maxZeroOneDet (n + 1) / (((n : ℝ) + 1) * maxZeroOneDet n) := by
    have hvol_n_pos : 0 < maxSimplexVol n := maxSimplexVol_pos n
    rw [hhn, hhn1, Nat.factorial_succ]
    push_cast
    field_simp [hfac_n.ne', hnp1_pos.ne', hvol_n_pos.ne']
  refine ⟨hvol_eq, ?_⟩
  rw [hvol_eq]
  have hh := (explicit_h_ratio_lower n).2
  have hdiv := div_lt_div_of_pos_right hh hnp1_pos
  have hlhs : (Real.sqrt ((n : ℝ) - 1) / (2 * Real.exp 1) - 1 / 2) / ((n : ℝ) + 1) =
      Real.sqrt ((n : ℝ) - 1) / (2 * Real.exp 1 * ((n : ℝ) + 1)) - 1 / (2 * ((n : ℝ) + 1)) := by
    field_simp [hnp1_pos.ne', (Real.exp_pos 1).ne']
  have hrhs : (maxZeroOneDet (n + 1) / maxZeroOneDet n) / ((n : ℝ) + 1) =
      maxZeroOneDet (n + 1) / (((n : ℝ) + 1) * maxZeroOneDet n) := by
    field_simp [hnp1_pos.ne', (maxZeroOneDet_pos n).ne']
  rwa [hlhs, hrhs] at hdiv

/-- Monotonicity $h_n \le h_{n+1}$ obtained by bordering a maximum-determinant $n \times n$
$0/1$ matrix with a last row and column $(0, \dots, 0, 1)$. -/
private lemma maxZeroOneDet_le_succ (n : ℕ) : maxZeroOneDet n ≤ maxZeroOneDet (n + 1) := by
  rcases exists_zeroOneMatrix_abs_det_eq n with ⟨A, hA⟩
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) Bool :=
    Matrix.of fun r c ↦
      Fin.lastCases
        (Fin.lastCases true (fun _ ↦ false) c)
        (fun i ↦ Fin.lastCases false (fun j ↦ A i j) c)
        r
  have hBdet : (zeroOneMatrix B).det = (zeroOneMatrix A).det := by
    rw [Matrix.det_succ_row (zeroOneMatrix B) (Fin.last n), Finset.sum_eq_single (Fin.last n)]
    · have hsign : (-1 : ℝ) ^ (n + n) = 1 := by rw [← two_mul, pow_mul]; norm_num
      simp only [Fin.val_last, Fin.succAbove_last, hsign, one_mul]
      have hlast1 : zeroOneMatrix B (Fin.last n) (Fin.last n) = 1 := by
        simp [zeroOneMatrix_apply, B]
      rw [hlast1, one_mul]
      congr 1
      ext i j
      simp [zeroOneMatrix_apply, B]
    · intro c _ hc
      rcases Fin.exists_castSucc_eq.mpr hc with ⟨k, rfl⟩
      have hzero : zeroOneMatrix B (Fin.last n) k.castSucc = 0 := by
        simp [zeroOneMatrix_apply, B]
      rw [hzero, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hA, ← hBdet]
  exact abs_det_zeroOneMatrix_le (n + 1) B

/-- **Corollary 2**: There exist positive constants $c, c_1 > 0$ independent of $n$ such that
for all $n \ge 1$, $h_{n+1} / h_n \ge c \sqrt{n}$ and $\nu_n / \nu_{n+1} \le c_1 \sqrt{n}$. -/
theorem corollary2_ratio_bounds :
    ∃ c c₁ : ℝ, 0 < c ∧ 0 < c₁ ∧ ∀ n : ℕ, 1 ≤ n →
      c * Real.sqrt (n : ℝ) ≤ maxZeroOneDet (n + 1) / maxZeroOneDet n ∧
      maxSimplexVol n / maxSimplexVol (n + 1) ≤ c₁ * Real.sqrt (n : ℝ) := by
  let c : ℝ := 1 / (4 * Real.exp 1)
  let c₁ : ℝ := 2 / c
  have hc_pos : 0 < c := by positivity
  have hc₁_pos : 0 < c₁ := by positivity
  refine ⟨c, c₁, hc_pos, hc₁_pos, fun n hn ↦ ?_⟩
  have h1 : c * Real.sqrt (n : ℝ) ≤ maxZeroOneDet (n + 1) / maxZeroOneDet n := by
    by_cases hsmall : n ≤ 36
    · have hsqrt_le : Real.sqrt (n : ℝ) ≤ 6 := by
        have hn36 : (n : ℝ) ≤ 6 ^ 2 := by
          have : (n : ℝ) ≤ 36 := by exact_mod_cast hsmall
          linarith
        exact (Real.sqrt_le_iff.mpr ⟨by norm_num, hn36⟩)
      have hexp_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hle_one : c * Real.sqrt (n : ℝ) ≤ 1 := by
        have hmul : c * Real.sqrt (n : ℝ) ≤ c * 6 := mul_le_mul_of_nonneg_left hsqrt_le hc_pos.le
        have hc6 : c * 6 ≤ 1 := by
          dsimp only [c]
          rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
          linarith
        exact hmul.trans hc6
      have hratio_ge_one : 1 ≤ maxZeroOneDet (n + 1) / maxZeroOneDet n :=
        (one_le_div (maxZeroOneDet_pos n)).mpr (maxZeroOneDet_le_succ n)
      exact hle_one.trans hratio_ge_one
    · have hbig : 37 ≤ n := by omega
      have hbigr : (37 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbig
      have hnm1_pos : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
      have hsqrt_ge6 : (6 : ℝ) ≤ Real.sqrt ((n : ℝ) - 1) :=
        (Real.le_sqrt (by norm_num) hnm1_pos).mpr (by linarith)
      have hsqrt_ratio : Real.sqrt (n : ℝ) ≤ 1.02 * Real.sqrt ((n : ℝ) - 1) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt hnm1_pos]
        nlinarith
      have hexp_lt : Real.exp 1 < 2.75 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hkey : c * Real.sqrt (n : ℝ) ≤
          Real.sqrt ((n : ℝ) - 1) / (2 * Real.exp 1) - 1 / 2 := by
        dsimp only [c]
        have hmul : Real.sqrt (n : ℝ) + 2 * Real.exp 1 ≤ 2 * Real.sqrt ((n : ℝ) - 1) := by
          nlinarith
        have hdiv := div_le_div_of_nonneg_right hmul (show (0 : ℝ) ≤ 4 * Real.exp 1 by positivity)
        have hlhs : (Real.sqrt (n : ℝ) + 2 * Real.exp 1) / (4 * Real.exp 1) =
            1 / (4 * Real.exp 1) * Real.sqrt (n : ℝ) + 1 / 2 := by
          field_simp [hexp_pos.ne']
          ring
        have hrhs : (2 * Real.sqrt ((n : ℝ) - 1)) / (4 * Real.exp 1) =
            Real.sqrt ((n : ℝ) - 1) / (2 * Real.exp 1) := by
          field_simp [hexp_pos.ne']
          ring
        rw [hlhs, hrhs] at hdiv
        linarith
      exact hkey.trans (explicit_h_ratio_lower n).2.le
  refine ⟨h1, ?_⟩
  have hnu_eq : maxSimplexVol n / maxSimplexVol (n + 1) =
      ((n : ℝ) + 1) / (maxZeroOneDet (n + 1) / maxZeroOneDet n) := by
    have heq := (explicit_nu_ratio_lower n).1
    have hvol_pos : 0 < maxSimplexVol n := maxSimplexVol_pos n
    have hvol1_pos : 0 < maxSimplexVol (n + 1) := maxSimplexVol_pos (n + 1)
    have hhn_pos : 0 < maxZeroOneDet n := maxZeroOneDet_pos n
    have hhn1_pos : 0 < maxZeroOneDet (n + 1) := maxZeroOneDet_pos (n + 1)
    have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hinv := congr_arg Inv.inv heq
    simp only [inv_div] at hinv
    rw [hinv]
    field_simp [hhn_pos.ne', hhn1_pos.ne', hnp1_pos.ne']
  rw [hnu_eq]
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hstep1 : ((n : ℝ) + 1) / (maxZeroOneDet (n + 1) / maxZeroOneDet n) ≤
      ((n : ℝ) + 1) / (c * Real.sqrt (n : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos hc_pos hsqrt_pos) h1
  have hstep2 : ((n : ℝ) + 1) / (c * Real.sqrt (n : ℝ)) ≤ c₁ * Real.sqrt (n : ℝ) := by
    have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    rw [div_le_iff₀ (mul_pos hc_pos hsqrt_pos)]
    dsimp only [c₁]
    have hrhs : 2 / c * Real.sqrt (n : ℝ) * (c * Real.sqrt (n : ℝ)) = 2 * (n : ℝ) := by
      calc 2 / c * Real.sqrt (n : ℝ) * (c * Real.sqrt (n : ℝ))
          = (2 / c * c) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = 2 * (n : ℝ) := by rw [div_mul_cancel₀ _ hc_pos.ne', hsq]
    rw [hrhs]
    linarith
  exact hstep1.trans hstep2

/-! ### Regular Simplices in $Q_n$, Corollary 3, and Corollary 4 -/

private lemma dist_unitToSymmCube {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    dist (unitToSymmCubeEquiv n x) (unitToSymmCubeEquiv n y) = 2 * dist x y := by
  have hsub : unitToSymmCubeEquiv n x - unitToSymmCubeEquiv n y = (2 : ℝ) • (x - y) := by
    ext i
    simp [unitToSymmCubeEquiv_apply]
    ring
  rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]

/-- Mapping a simplex via `unitToSymmCubeEquiv n` scales its vertex-matrix determinant by $2^n$. -/
private lemma det_vertexMatrix_unitToSymmCube {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    (vertexMatrix (s.map (unitToSymmCubeEquiv n).toAffineMap
      (unitToSymmCubeEquiv n).injective)).det =
        (vertexMatrix s).det * (2 : ℝ) ^ n := by
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun r c ↦
      if r = c then
        Fin.lastCases (1 : ℝ) (fun _ ↦ 2) c
      else if r = Fin.last n then
        Fin.lastCases (0 : ℝ) (fun _ ↦ -1) c
      else 0
  have hPT_tri : Pᵀ.BlockTriangular id := by
    intro c r hcr
    have hne : r ≠ c := ne_of_lt hcr
    have hrlast : r ≠ Fin.last n := ne_of_lt (lt_of_lt_of_le hcr (Fin.le_last c))
    simp [P, hne, hrlast]
  have hP_det : P.det = (2 : ℝ) ^ n := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hPT_tri, Fin.prod_univ_castSucc]
    have hlast : Pᵀ (Fin.last n) (Fin.last n) = 1 := by simp [P]
    rw [hlast, mul_one]
    calc ∏ i : Fin n, Pᵀ i.castSucc i.castSucc
        = ∏ _i : Fin n, (2 : ℝ) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            simp [P]
      _ = (2 : ℝ) ^ n := by simp
  have hmul : vertexMatrix (s.map (unitToSymmCubeEquiv n).toAffineMap
      (unitToSymmCubeEquiv n).injective) = vertexMatrix s * P := by
    ext r c
    rw [Matrix.mul_apply, vertexMatrix_apply]
    refine Fin.lastCases ?_ (fun k ↦ ?_) c
    · rw [augVec_last, Finset.sum_eq_single (Fin.last n)]
      · simp [P, vertexMatrix_apply, augVec_last]
      · intro l _ hl; simp [P, hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [augVec_castSucc, Finset.sum_eq_add k.castSucc (Fin.last n)]
      · have hkne : k.castSucc ≠ Fin.last n := Fin.ne_of_lt (Fin.castSucc_lt_last k)
        change unitToSymmCubeEquiv n (s.points r) k = _
        rw [unitToSymmCubeEquiv_apply]
        simp only [P, Matrix.of_apply, ite_true, hkne.symm, ite_false, Fin.lastCases_castSucc,
          vertexMatrix_apply, augVec_castSucc, augVec_last]
        ring
      · exact Fin.ne_of_lt (Fin.castSucc_lt_last k)
      · intro l _ hl; simp [P, hl.1, hl.2]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmul, Matrix.det_mul, hP_det]

/-- Every regular $n$-simplex whose vertices belong to $\mathrm{ver}(Q_n)$ attains the maximum
simplex volume $\nu_n$ in the unit cube $Q_n$. -/
theorem regularSimplex_unitCube_maxVolume {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hvert : ∀ j, s.points j ∈ unitCubeVertices n) (hreg : IsRegularSimplex s) :
    s.volume = maxSimplexVol n := by
  let e := unitToSymmCubeEquiv n
  let s' := s.map e.toAffineMap e.injective
  have hvert' : ∀ j, s'.points j ∈ symmCubeVertices n := fun j ↦ by
    have hm : e (s.points j) ∈ e '' (unitCubeVertices n : Set _) :=
      Set.mem_image_of_mem e (Finset.mem_coe.mpr (hvert j))
    rw [unitToSymmCubeEquiv_image_vertices] at hm
    exact Finset.mem_coe.mp hm
  have hreg' : IsRegularSimplex s' := by
    rw [isRegularSimplex_def] at hreg ⊢
    rcases hreg with ⟨d, hd, hdist⟩
    refine ⟨2 * d, by positivity, fun j k hjk ↦ ?_⟩
    change dist (e (s.points j)) (e (s.points k)) = 2 * d
    rw [dist_unitToSymmCube, hdist j k hjk]
  have hH : (vertexMatrix s').IsHadamard :=
    regularSimplex_symmCube_vertexMatrix_isHadamard s' hvert' hreg'
  have hHmul : vertexMatrix s' * (vertexMatrix s')ᵀ =
      ((n : ℝ) + 1) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Fintype.card_fin] using
      hH.mul_conjTranspose
  have hdet_sq : (vertexMatrix s').det ^ 2 = ((n : ℝ) + 1) ^ (n + 1) := by
    have hdet := congr_arg Matrix.det hHmul
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin, ← sq] at hdet
    exact hdet
  have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hrpow_sq : (((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2)) ^ 2 = ((n : ℝ) + 1) ^ (n + 1) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnp1_pos.le, Nat.cast_ofNat,
      div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), ← Nat.cast_add_one, Real.rpow_natCast]
  have habs_s' : |(vertexMatrix s').det| = ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) := by
    have hsq : |(vertexMatrix s').det| ^ 2 = (((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2)) ^ 2 := by
      rw [sq_abs, hdet_sq, hrpow_sq]
    nlinarith [abs_nonneg (vertexMatrix s').det,
      Real.rpow_nonneg hnp1_pos.le (((n : ℝ) + 1) / 2)]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have habs_s : |(vertexMatrix s).det| = ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) / (2 : ℝ) ^ n := by
    have hscale := det_vertexMatrix_unitToSymmCube s
    have hscale_abs : |(vertexMatrix s').det| = |(vertexMatrix s).det| * (2 : ℝ) ^ n := by
      rw [show s' = s.map e.toAffineMap e.injective from rfl, hscale, abs_mul, abs_of_pos h2pos]
    rw [habs_s'] at hscale_abs
    exact (eq_div_iff h2pos.ne').mpr hscale_abs.symm
  have hHnum : IsHadamardNumber (n + 1) :=
    (isHadamardNumber_iff_exists_regularSimplex_unitCube n).mpr ⟨s, hvert, hreg⟩
  have hhn_eq : maxZeroOneDet n = ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) / (2 : ℝ) ^ n :=
    (hadamard_det_bound_eq_iff n).mpr hHnum
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  rw [simplex_volume_eq_abs_det_div_factorial, habs_s, ← hhn_eq,
    maxZeroOneDet_eq_factorial_mul_maxSimplexVol, mul_div_cancel_left₀ _ hfac_pos.ne']

/-- **Corollary 3**: If $S$ is a regular $n$-simplex whose vertices belong to $\mathrm{ver}(Q_n)$,
then its interpolation projector on $Q_n$ satisfies $\|P\|_{Q_n} \le \sqrt{2 n + 3} + 1$. -/
theorem corollary3_regularSimplex_norm_le {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hvert : ∀ j, s.points j ∈ unitCubeVertices n) (hreg : IsRegularSimplex s) :
    ‖interpProjector (K := unitCube n) s
      (fun j ↦ unitCubeVertices_subset_unitCube n (Finset.mem_coe.mpr (hvert j)))‖ ≤
        Real.sqrt (2 * (n : ℝ) + 3) + 1 := by
  let hs : ∀ j, s.points j ∈ unitCube n := fun j ↦
    unitCubeVertices_subset_unitCube n (Finset.mem_coe.mpr (hvert j))
  by_cases hn0 : n = 0
  · subst hn0
    rw [norm_interpProjector_unitCube_eq_sup', Finset.sup'_le_iff]
    intro x _
    have hsum1 := sum_lagrangePoly_eq_one s x
    rw [Fin.sum_univ_one] at hsum1 ⊢
    rw [hsum1, abs_one]
    simp only [Nat.cast_zero, mul_zero, zero_add]
    linarith [Real.sqrt_nonneg (3 : ℝ)]
  · have hH : IsHadamardNumber (n + 1) :=
      (isHadamardNumber_iff_exists_regularSimplex_unitCube n).mpr ⟨s, hvert, hreg⟩
    have heven : Even (n + 1) := isHadamardNumber_even hH (by omega)
    have hvol : s.volume = maxSimplexVol n := regularSimplex_unitCube_maxVolume s hvert hreg
    have hth1 : ‖interpProjector (K := unitCube n) s hs‖ ≤
        2 * maxZeroOneDet (n + 1) / maxZeroOneDet n + 1 :=
      theorem1_maxVolume_norm_le s hs hvol ⟨Fin.last n, hvert (Fin.last n)⟩
    have hhn : maxZeroOneDet n = ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) / (2 : ℝ) ^ n :=
      (hadamard_det_bound_eq_iff n).mpr hH
    have hbarba : maxZeroOneDet (n + 1) ≤
        ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) * Real.sqrt (2 * (n : ℝ) + 3) / (2 : ℝ) ^ (n + 1) := by
      have hb := barba_det_bound heven
      push_cast at hb
      have harg : 2 * ((n : ℝ) + 1) + 1 = 2 * (n : ℝ) + 3 := by ring
      rwa [harg] at hb
    have hhn_pos : 0 < maxZeroOneDet n := maxZeroOneDet_pos n
    have hpow_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) := by positivity
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hratio : 2 * maxZeroOneDet (n + 1) / maxZeroOneDet n ≤
        Real.sqrt (2 * (n : ℝ) + 3) := by
      calc 2 * maxZeroOneDet (n + 1) / maxZeroOneDet n
          ≤ 2 * (((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) * Real.sqrt (2 * (n : ℝ) + 3) /
              (2 : ℝ) ^ (n + 1)) / maxZeroOneDet n := by
            gcongr
        _ = Real.sqrt (2 * (n : ℝ) + 3) := by
            rw [hhn, pow_succ]
            field_simp [hpow_pos.ne', h2pos.ne']
    linarith

/-- **Corollary 4**: If $n + 1$ is an Hadamard number, then
$\theta_n \le \sqrt{2 n + 3} + 1$. -/
theorem corollary4_theta_le (n : ℕ) (hH : IsHadamardNumber (n + 1)) :
    minProjectorNorm n ≤ Real.sqrt (2 * (n : ℝ) + 3) + 1 := by
  rcases (isHadamardNumber_iff_exists_regularSimplex_unitCube n).mp hH with ⟨s, hvert, hreg⟩
  let hs : ∀ j, s.points j ∈ unitCube n := fun j ↦
    unitCubeVertices_subset_unitCube n (Finset.mem_coe.mpr (hvert j))
  exact (minProjectorNorm_le s hs).trans (corollary3_regularSimplex_norm_le s hvert hreg)

end

end Papers.arxiv_2205_03658
