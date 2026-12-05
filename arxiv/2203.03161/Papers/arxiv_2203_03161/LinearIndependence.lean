module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Ling, Liqun Qi, Hong Yan, "Minimax
   principle for right eigenvalues of dual quaternion matrices and their generalized inverses"
   (v2 title: "Minimax principle for eigenvalues of dual quaternion Hermitian matrices and
   generalized inverses of dual quaternion matrices"), arXiv:2203.03161 (v2),
   https://arxiv.org/abs/2203.03161. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03161.DualQuaternionNorms

/-!
# Right Linear Independence, Rank, and Weak Rank of Dual Quaternion Matrices

Formalization of the first half of Section 3 of Chen Ling, Liqun Qi, and
Hong Yan, *Minimax principle for eigenvalues of dual quaternion Hermitian matrices and generalized
inverses of dual quaternion matrices* (`arXiv:2203.03161v2`).

## Main declarations

- **Right linear independence of dual quaternion vectors**: `IsDualQuatRightLinIndep`,
  `IsDualQuatAppreciablyRightLinIndep`, `IsDualQuatWeaklyRightLinIndep`,
  `isDualQuatRightLinIndep_cols_iff_mulVec_eq_zero`,
  `isDualQuatWeaklyRightLinIndep_cols_iff_mulVec_isInfinitesimalVec`,
  `IsDualQuatRightLinIndep.isDualQuatWeaklyRightLinIndep`,
  `isDualQuatWeaklyRightLinIndep_and_not_rightLinIndep_eps_basis`,
  `isDualQuatAppreciablyRightLinIndep_iff_quatRightLinIndep_dualVecSt`,
  `IsDualQuatAppreciablyRightLinIndep.isDualQuatRightLinIndep`,
  `isDualQuatRightLinIndep_iff_quatRightLinIndep_dualVecSt`,
  `isDualQuatRightLinIndep_iff_appreciably`.
- **Rank, weak rank, and rectangular homogeneous systems**:
  `mulVec_eq_zero_iff_eq_zero_iff_divRingRank_quatDualFst`, `dualQuatRank`, `dualQuatWeakRank`,
  `dualQuatRank_eq_divRingRank_quatDualFst`, `dualQuatRank_le_dualQuatWeakRank`,
  `dualQuatWeakRank_le_min`, `dualQuatRank_le_min`, `dualQuatRank_eq_cols_iff`,
  `dualQuatWeakRank_eq_cols_iff`, `exists_isAppreciableVec_mulVec_eq_zero_of_lt`,
  `exists_ne_zero_mulVec_eq_zero_of_lt`.

## Source correspondence

`main.tex` (, `arXiv:2203.03161v2`):
, ,
(`IsDualQuatRightLinIndep`, `IsDualQuatAppreciablyRightLinIndep`, `IsDualQuatWeaklyRightLinIndep`,
Example 3.4 `isDualQuatWeaklyRightLinIndep_and_not_rightLinIndep_eps_basis`),
(Proposition 3.5, `isDualQuatAppreciablyRightLinIndep_iff_quatRightLinIndep_dualVecSt`),
,  (Proposition 3.6,
`IsDualQuatAppreciablyRightLinIndep.isDualQuatRightLinIndep`), ,
 (Proposition 3.7, `mulVec_eq_zero_iff_eq_zero_iff_divRingRank_quatDualFst`,
`dualQuatRank`, `dualQuatWeakRank`), and  (Proposition 3.8,
`exists_isAppreciableVec_mulVec_eq_zero_of_lt`, `exists_ne_zero_mulVec_eq_zero_of_lt`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Quaternion Matrix DualNumber DualNumber.Order

namespace Papers.arxiv_2203_03161

/-! ### 1. Right, appreciable right, and weak right linear independence -/

private theorem sum_col_mul_eq_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]])
    (x : Fin n → ℍ[ℝ[ε]]) : (∑ j : Fin n, fun i : Fin m ↦ A i j * x j) = A *ᵥ x := by
  funext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply]

private theorem dualVecSt_sum_smul_right {m n : ℕ} (u : Fin n → Fin m → ℍ[ℝ[ε]])
    (α : Fin n → ℍ[ℝ[ε]]) :
    dualVecSt (∑ j : Fin n, fun i : Fin m ↦ u j i * α j) =
      ∑ j : Fin n, fun i : Fin m ↦ dualVecSt (u j) i * dualSt (α j) := by
  funext i
  simp only [dualVecSt_apply, Finset.sum_apply, dualSt_def, map_sum, TrivSqZeroExt.fst_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, TrivSqZeroExt.fst_mul]

private theorem dualVecInf_sum_smul_right {m n : ℕ} (u : Fin n → Fin m → ℍ[ℝ[ε]])
    (α : Fin n → ℍ[ℝ[ε]]) :
    dualVecInf (∑ j : Fin n, fun i : Fin m ↦ u j i * α j) =
      (∑ j : Fin n, fun i : Fin m ↦ dualVecSt (u j) i * dualInf (α j)) +
        ∑ j : Fin n, fun i : Fin m ↦ dualVecInf (u j) i * dualSt (α j) := by
  funext i
  simp only [dualVecInf_apply, Pi.add_apply, Finset.sum_apply, dualInf_def, dualVecSt_apply,
    dualSt_def, map_sum, TrivSqZeroExt.snd_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, DualNumber.snd_mul]

/-- A dual quaternion vector is infinitesimal iff every entry is infinitesimal. -/
theorem isInfinitesimalVec_iff_forall {m : ℕ} {x : Fin m → ℍ[ℝ[ε]]} :
    IsInfinitesimalVec x ↔ ∀ i, IsInfinitesimal (x i) := by
  rw [isInfinitesimalVec_iff, funext_iff]
  exact forall_congr' fun i ↦ by rw [dualVecSt_apply, Pi.zero_apply, isInfinitesimal_iff]

/-- A finite family `u : Fin n → Fin m → ℍ[ℝ[ε]]` of dual quaternion vectors is right linearly
independent if the only right `ℍ[ℝ[ε]]`-linear combination summing to `0` has all coefficients
equal to `0`. -/
def IsDualQuatRightLinIndep {m n : ℕ} (u : Fin n → Fin m → ℍ[ℝ[ε]]) : Prop :=
  ∀ α : Fin n → ℍ[ℝ[ε]], (∑ j, fun i ↦ u j i * α j) = 0 → ∀ j, α j = 0

/-- Definitional characterization of `IsDualQuatRightLinIndep`. -/
theorem isDualQuatRightLinIndep_def {m n : ℕ} (u : Fin n → Fin m → ℍ[ℝ[ε]]) :
    IsDualQuatRightLinIndep u ↔
      ∀ α : Fin n → ℍ[ℝ[ε]], (∑ j, fun i ↦ u j i * α j) = 0 → ∀ j, α j = 0 := Iff.rfl

/-- A finite family `u : Fin n → Fin m → ℍ[ℝ[ε]]` is appreciably right linearly independent if
whenever a right `ℍ[ℝ[ε]]`-linear combination is infinitesimal, all coefficients are
infinitesimal. -/
def IsDualQuatAppreciablyRightLinIndep {m n : ℕ} (u : Fin n → Fin m → ℍ[ℝ[ε]]) : Prop :=
  ∀ α : Fin n → ℍ[ℝ[ε]],
    IsInfinitesimalVec (∑ j, fun i ↦ u j i * α j) → ∀ j, IsInfinitesimal (α j)

/-- Definitional characterization of `IsDualQuatAppreciablyRightLinIndep`. -/
theorem isDualQuatAppreciablyRightLinIndep_def {m n : ℕ} (u : Fin n → Fin m → ℍ[ℝ[ε]]) :
    IsDualQuatAppreciablyRightLinIndep u ↔
      ∀ α : Fin n → ℍ[ℝ[ε]],
        IsInfinitesimalVec (∑ j, fun i ↦ u j i * α j) → ∀ j, IsInfinitesimal (α j) :=
  Iff.rfl

/-- A finite family `u : Fin n → Fin m → ℍ[ℝ[ε]]` is weakly right linearly independent if every
right `ℍ[ℝ[ε]]`-linear combination summing to `0` has all coefficients infinitesimal. -/
def IsDualQuatWeaklyRightLinIndep {m n : ℕ} (u : Fin n → Fin m → ℍ[ℝ[ε]]) : Prop :=
  ∀ α : Fin n → ℍ[ℝ[ε]],
    (∑ j, fun i ↦ u j i * α j) = 0 → ∀ j, IsInfinitesimal (α j)

/-- Definitional characterization of `IsDualQuatWeaklyRightLinIndep`. -/
theorem isDualQuatWeaklyRightLinIndep_def {m n : ℕ} (u : Fin n → Fin m → ℍ[ℝ[ε]]) :
    IsDualQuatWeaklyRightLinIndep u ↔
      ∀ α : Fin n → ℍ[ℝ[ε]],
        (∑ j, fun i ↦ u j i * α j) = 0 → ∀ j, IsInfinitesimal (α j) := Iff.rfl

@[simp] theorem isDualQuatRightLinIndep_fin_zero {m : ℕ} (u : Fin 0 → Fin m → ℍ[ℝ[ε]]) :
    IsDualQuatRightLinIndep u := fun _ _ j ↦ Fin.elim0 j

@[simp] theorem isDualQuatAppreciablyRightLinIndep_fin_zero {m : ℕ}
    (u : Fin 0 → Fin m → ℍ[ℝ[ε]]) : IsDualQuatAppreciablyRightLinIndep u :=
  fun _ _ j ↦ Fin.elim0 j

@[simp] theorem isDualQuatWeaklyRightLinIndep_fin_zero {m : ℕ}
    (u : Fin 0 → Fin m → ℍ[ℝ[ε]]) : IsDualQuatWeaklyRightLinIndep u := fun _ _ j ↦ Fin.elim0 j

private theorem sum_smul_comp_equiv {m n k : ℕ} (u : Fin n → Fin m → ℍ[ℝ[ε]])
    (e : Fin k ≃ Fin n) (α : Fin n → ℍ[ℝ[ε]]) :
    (∑ r : Fin k, fun i ↦ u (e r) i * α (e r)) = ∑ j : Fin n, fun i ↦ u j i * α j := by
  funext i; simp only [Finset.sum_apply]; exact e.sum_comp (fun j ↦ u j i * α j)

/-- Reindexing a tuple along an equivalence preserves `IsDualQuatRightLinIndep`. -/
theorem isDualQuatRightLinIndep_comp_equiv {m n k : ℕ} (u : Fin n → Fin m → ℍ[ℝ[ε]])
    (e : Fin k ≃ Fin n) :
    IsDualQuatRightLinIndep (fun r i ↦ u (e r) i) ↔ IsDualQuatRightLinIndep u := by
  rw [isDualQuatRightLinIndep_def, isDualQuatRightLinIndep_def]
  refine ⟨fun h α hα j ↦ by
      simpa using h (α ∘ e) (by simpa [Function.comp_def, sum_smul_comp_equiv] using hα) (e.symm j),
    fun h α hα r ↦ by
      have hsum := (sum_smul_comp_equiv u e (fun j ↦ α (e.symm j))).symm.trans
        (by simpa using hα)
      simpa using h (fun j ↦ α (e.symm j)) hsum (e r)⟩

/-- Reindexing a tuple along an equivalence preserves `IsDualQuatWeaklyRightLinIndep`. -/
theorem isDualQuatWeaklyRightLinIndep_comp_equiv {m n k : ℕ} (u : Fin n → Fin m → ℍ[ℝ[ε]])
    (e : Fin k ≃ Fin n) :
    IsDualQuatWeaklyRightLinIndep (fun r i ↦ u (e r) i) ↔ IsDualQuatWeaklyRightLinIndep u := by
  rw [isDualQuatWeaklyRightLinIndep_def, isDualQuatWeaklyRightLinIndep_def]
  refine ⟨fun h α hα j ↦ by
      simpa using h (α ∘ e) (by simpa [Function.comp_def, sum_smul_comp_equiv] using hα) (e.symm j),
    fun h α hα r ↦ by
      have hsum := (sum_smul_comp_equiv u e (fun j ↦ α (e.symm j))).symm.trans
        (by simpa using hα)
      simpa using h (fun j ↦ α (e.symm j)) hsum (e r)⟩

/-- The columns of `A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]` are right linearly independent iff
`A *ᵥ x = 0` has only the zero solution `x = 0`. -/
theorem isDualQuatRightLinIndep_cols_iff_mulVec_eq_zero {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]} :
    IsDualQuatRightLinIndep (fun j i ↦ A i j) ↔ ∀ x : Fin n → ℍ[ℝ[ε]], A *ᵥ x = 0 → x = 0 := by
  rw [isDualQuatRightLinIndep_def]
  refine ⟨fun h x hx ↦ funext fun j ↦ h x (by rwa [sum_col_mul_eq_mulVec]) j,
    fun h α hα j ↦ congrFun (h α (by rwa [← sum_col_mul_eq_mulVec])) j⟩

/-- The columns of `A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]` are weakly right linearly independent iff
every solution of `A *ᵥ x = 0` is infinitesimal. -/
theorem isDualQuatWeaklyRightLinIndep_cols_iff_mulVec_isInfinitesimalVec {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]} :
    IsDualQuatWeaklyRightLinIndep (fun j i ↦ A i j) ↔
      ∀ x : Fin n → ℍ[ℝ[ε]], A *ᵥ x = 0 → IsInfinitesimalVec x := by
  rw [isDualQuatWeaklyRightLinIndep_def]
  refine ⟨fun h x hx ↦ isInfinitesimalVec_iff_forall.mpr
      (h x (by rwa [sum_col_mul_eq_mulVec])),
    fun h α hα ↦ isInfinitesimalVec_iff_forall.mp
      (h α (by rwa [← sum_col_mul_eq_mulVec]))⟩

/-- Every right linearly independent tuple of dual quaternion vectors is weakly right linearly
independent. -/
theorem IsDualQuatRightLinIndep.isDualQuatWeaklyRightLinIndep {m n : ℕ}
    {u : Fin n → Fin m → ℍ[ℝ[ε]]} (h : IsDualQuatRightLinIndep u) :
    IsDualQuatWeaklyRightLinIndep u := by
  rw [isDualQuatWeaklyRightLinIndep_def]; intro α hα j
  rw [isInfinitesimal_iff, h α hα j, dualSt_zero]

/-- Counterexample showing weak right linear independence does not imply right linear independence:
`u₁ = ![(ε : ℍ[ℝ[ε]]), 0]` and `u₂ = ![0, (ε : ℍ[ℝ[ε]])]` in `Fin 2 → ℍ[ℝ[ε]]` are weakly right
linearly independent, yet `u₁ * ε + u₂ * ε = 0` with `ε ≠ 0`. -/
theorem isDualQuatWeaklyRightLinIndep_and_not_rightLinIndep_eps_basis :
    IsDualQuatWeaklyRightLinIndep
        ![(![((ε : ℝ[ε]) : ℍ[ℝ[ε]]), 0] : Fin 2 → ℍ[ℝ[ε]]), ![0, ((ε : ℝ[ε]) : ℍ[ℝ[ε]])]] ∧
      ¬ IsDualQuatRightLinIndep
        ![(![((ε : ℝ[ε]) : ℍ[ℝ[ε]]), 0] : Fin 2 → ℍ[ℝ[ε]]), ![0, ((ε : ℝ[ε]) : ℍ[ℝ[ε]])]] := by
  let e : ℍ[ℝ[ε]] := ((ε : ℝ[ε]) : ℍ[ℝ[ε]])
  have he_st : dualSt e = 0 := by
    rw [dualSt_coe_dualNumber, DualNumber.fst_eps, Quaternion.coe_zero]
  have he_inf : dualInf e = 1 := by
    rw [dualInf_coe_dualNumber, DualNumber.snd_eps, Quaternion.coe_one]
  have he_mul_inf : ∀ q : ℍ[ℝ[ε]], dualInf (e * q) = dualSt q := fun q ↦ by
    rw [dualInf_mul, he_st, he_inf, zero_mul, one_mul, zero_add]
  constructor
  · rw [isDualQuatWeaklyRightLinIndep_def]; intro α hα j; rw [isInfinitesimal_iff]
    fin_cases j
    · simpa [Fin.sum_univ_two, e, he_mul_inf] using congrArg dualInf (congrFun hα 0)
    · simpa [Fin.sum_univ_two, e, he_mul_inf] using congrArg dualInf (congrFun hα 1)
  · rw [isDualQuatRightLinIndep_def]; intro h
    have hee : e * e = 0 := by
      change ((ε : ℝ[ε]) : ℍ[ℝ[ε]]) * ((ε : ℝ[ε]) : ℍ[ℝ[ε]]) = 0
      rw [← Quaternion.coe_mul, DualNumber.eps_mul_eps, Quaternion.coe_zero]
    have hsum : (∑ j : Fin 2, fun i : Fin 2 ↦
        (![(![e, 0] : Fin 2 → ℍ[ℝ[ε]]), ![0, e]] j i) * e) = 0 := by
      funext i; fin_cases i <;> simp [Fin.sum_univ_two, hee]
    have h10 : (1 : ℍ[ℝ]) = 0 := by simpa [he_inf] using congrArg dualInf (h (fun _ ↦ e) hsum 0)
    exact one_ne_zero h10

/-- A tuple `u : Fin n → Fin m → ℍ[ℝ[ε]]` is appreciably right linearly independent if and only if
the tuple of standard parts `fun j ↦ dualVecSt (u j)` is right linearly independent over `ℍ[ℝ]`. -/
theorem isDualQuatAppreciablyRightLinIndep_iff_quatRightLinIndep_dualVecSt {m n : ℕ}
    (u : Fin n → Fin m → ℍ[ℝ[ε]]) :
    IsDualQuatAppreciablyRightLinIndep u ↔ IsQuatRightLinIndep (fun j ↦ dualVecSt (u j)) := by
  rw [isDualQuatAppreciablyRightLinIndep_def, isQuatRightLinIndep_def]
  refine ⟨fun h k hk j ↦ ?_, fun h α hinf j ↦ ?_⟩
  · let α : Fin n → ℍ[ℝ[ε]] := fun r ↦ dualMk (k r) 0
    have hinf : IsInfinitesimalVec (∑ r : Fin n, fun i ↦ u r i * α r) := by
      rw [isInfinitesimalVec_iff, dualVecSt_sum_smul_right]; simpa [α] using hk
    simpa [α, isInfinitesimal_iff] using h α hinf j
  · rw [isInfinitesimalVec_iff, dualVecSt_sum_smul_right] at hinf
    rw [isInfinitesimal_iff]; exact h (fun r ↦ dualSt (α r)) hinf j

/-- Every appreciably right linearly independent tuple of dual quaternion vectors is right linearly
independent. -/
theorem IsDualQuatAppreciablyRightLinIndep.isDualQuatRightLinIndep {m n : ℕ}
    {u : Fin n → Fin m → ℍ[ℝ[ε]]} (h : IsDualQuatAppreciablyRightLinIndep u) :
    IsDualQuatRightLinIndep u := by
  have hst := isQuatRightLinIndep_def _ |>.mp
    ((isDualQuatAppreciablyRightLinIndep_iff_quatRightLinIndep_dualVecSt u).mp h)
  rw [isDualQuatRightLinIndep_def]; intro α hα j
  have hst0 : ∀ r, dualSt (α r) = 0 :=
    hst (fun r ↦ dualSt (α r)) (by simpa [dualVecSt_sum_smul_right] using congrArg dualVecSt hα)
  have hinf_eq : (∑ r : Fin n, fun i ↦ dualVecSt (u r) i * dualInf (α r)) = 0 := by
    have h2 := congrArg dualVecInf hα; rw [dualVecInf_sum_smul_right, dualVecInf_zero] at h2
    have hzero : (∑ r : Fin n, fun i ↦ dualVecInf (u r) i * dualSt (α r)) = 0 := by
      funext i; simp [hst0]
    rwa [hzero, add_zero] at h2
  exact ext_dual (by rw [hst0 j, dualSt_zero]) (by rw [hst _ hinf_eq j, dualInf_zero])

/-! ### 2. Homogeneous systems, rank, weak rank, and rectangular nullvectors -/

/-- For `A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]`, the homogeneous system `A *ᵥ x = 0` has only the
zero solution in `Fin n → ℍ[ℝ[ε]]` if and only if `A.quatDualFst.divRingRank = n`. -/
theorem mulVec_eq_zero_iff_eq_zero_iff_divRingRank_quatDualFst {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    (∀ x : Fin n → ℍ[ℝ[ε]], A *ᵥ x = 0 → x = 0) ↔ A.quatDualFst.divRingRank = n := by
  rw [← isQuatRightLinIndep_cols_iff_divRingRank_eq, isQuatRightLinIndep_cols_iff_mulVec_eq_zero]
  constructor
  · intro h z hz
    have h0 : A *ᵥ dualVecMk 0 z = 0 := by
      refine ext_dualVec ?_ ?_
      · rw [dualVecSt_mulVec, dualVecSt_dualVecMk, Matrix.mulVec_zero, dualVecSt_zero]
      · rw [dualVecInf_mulVec, dualVecInf_dualVecMk, dualVecSt_dualVecMk, Matrix.mulVec_zero,
          add_zero, hz, dualVecInf_zero]
    simpa using congrArg dualVecInf (h (dualVecMk 0 z) h0)
  · intro h x hx
    have hst : dualVecSt x = 0 :=
      h (dualVecSt x) (by simpa [dualVecSt_mulVec] using congrArg dualVecSt hx)
    have hinf : dualVecInf x = 0 :=
      h (dualVecInf x) (by
        have h2 := congrArg dualVecInf hx
        rwa [dualVecInf_mulVec, hst, Matrix.mulVec_zero, add_zero, dualVecInf_zero] at h2)
    exact ext_dualVec (by simpa using hst) (by simpa using hinf)

/-- Right linear independence of a dual quaternion vector tuple `u` is equivalent to right linear
independence of its standard-part tuple `fun j ↦ dualVecSt (u j)` over `ℍ[ℝ]`. -/
theorem isDualQuatRightLinIndep_iff_quatRightLinIndep_dualVecSt {m n : ℕ}
    (u : Fin n → Fin m → ℍ[ℝ[ε]]) :
    IsDualQuatRightLinIndep u ↔ IsQuatRightLinIndep (fun j ↦ dualVecSt (u j)) := by
  let A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]] := Matrix.of fun i j ↦ u j i
  have hu : (fun j i ↦ A i j) = u := rfl
  have hst : (fun j i ↦ A.quatDualFst i j) = fun j ↦ dualVecSt (u j) := by
    funext j i; exact quatDualFst_apply_eq_dualSt A i j
  calc IsDualQuatRightLinIndep u
      ↔ IsDualQuatRightLinIndep (fun j i ↦ A i j) := by rw [hu]
    _ ↔ ∀ x : Fin n → ℍ[ℝ[ε]], A *ᵥ x = 0 → x = 0 :=
        isDualQuatRightLinIndep_cols_iff_mulVec_eq_zero
    _ ↔ A.quatDualFst.divRingRank = n :=
        mulVec_eq_zero_iff_eq_zero_iff_divRingRank_quatDualFst A
    _ ↔ IsQuatRightLinIndep (fun j i ↦ A.quatDualFst i j) :=
        isQuatRightLinIndep_cols_iff_divRingRank_eq.symm
    _ ↔ IsQuatRightLinIndep (fun j ↦ dualVecSt (u j)) := by rw [hst]

/-- Right linear independence and appreciable right linear independence coincide for finite tuples
of dual quaternion vectors. -/
theorem isDualQuatRightLinIndep_iff_appreciably {m n : ℕ} (u : Fin n → Fin m → ℍ[ℝ[ε]]) :
    IsDualQuatRightLinIndep u ↔ IsDualQuatAppreciablyRightLinIndep u := by
  rw [isDualQuatRightLinIndep_iff_quatRightLinIndep_dualVecSt,
    isDualQuatAppreciablyRightLinIndep_iff_quatRightLinIndep_dualVecSt]

private def quatPiOpEquivLocal (n : ℕ) : (Fin n → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin n → ℍ[ℝ]ᵐᵒᵖ) where
  toFun x i := MulOpposite.op (x i); invFun x i := MulOpposite.unop (x i)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl
  map_smul' c x := by
    funext i; change MulOpposite.op (x i * MulOpposite.unop c) = c * MulOpposite.op (x i)
    rw [MulOpposite.op_mul, MulOpposite.op_unop]

private theorem finrank_quatPiOp (n : ℕ) : Module.finrank ℍ[ℝ]ᵐᵒᵖ (Fin n → ℍ[ℝ]) = n :=
  (quatPiOpEquivLocal n).finrank_eq.trans ((Module.finrank_pi ℍ[ℝ]ᵐᵒᵖ).trans (Fintype.card_fin n))

/-- When `m < n`, every rectangular dual quaternion matrix `A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]`
admits an appreciable vector `x : Fin n → ℍ[ℝ[ε]]` satisfying `A *ᵥ x = 0`. -/
theorem exists_isAppreciableVec_mulVec_eq_zero_of_lt {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) (hmn : m < n) :
    ∃ x : Fin n → ℍ[ℝ[ε]], IsAppreciableVec x ∧ A *ᵥ x = 0 := by
  have hfin_n : Module.Finite ℍ[ℝ]ᵐᵒᵖ (Fin n → ℍ[ℝ]) :=
    Module.Finite.equiv (quatPiOpEquivLocal n).symm
  have hfin_m : Module.Finite ℍ[ℝ]ᵐᵒᵖ (Fin m → ℍ[ℝ]) :=
    Module.Finite.equiv (quatPiOpEquivLocal m).symm
  let A₀ := A.quatDualFst
  let A₁ := A.quatDualSnd
  let K : Submodule ℍ[ℝ]ᵐᵒᵖ (Fin n → ℍ[ℝ]) := LinearMap.ker A₀.rightMulVecLin
  let R : Submodule ℍ[ℝ]ᵐᵒᵖ (Fin m → ℍ[ℝ]) := A₀.rightColSpace
  have hfin_K : Module.Finite ℍ[ℝ]ᵐᵒᵖ K := Submodule.finiteDimensional_of_le le_top
  let φ : K →ₗ[ℍ[ℝ]ᵐᵒᵖ] ((Fin m → ℍ[ℝ]) ⧸ R) :=
    (Submodule.mkQ R).comp (A₁.rightMulVecLin.comp K.subtype)
  have hrn_K : Module.finrank ℍ[ℝ]ᵐᵒᵖ K + A₀.divRingRank = n := by
    simpa [K] using Matrix.finrank_ker_rightMulVecLin_add_divRingRank A₀
  have hrn_Q : Module.finrank ℍ[ℝ]ᵐᵒᵖ ((Fin m → ℍ[ℝ]) ⧸ R) + A₀.divRingRank = m := by
    rw [Matrix.divRingRank_def]
    exact (Submodule.finrank_quotient_add_finrank R).trans (finrank_quatPiOp m)
  have hrange_le : Module.finrank ℍ[ℝ]ᵐᵒᵖ (LinearMap.range φ) ≤
      Module.finrank ℍ[ℝ]ᵐᵒᵖ ((Fin m → ℍ[ℝ]) ⧸ R) := Submodule.finrank_le _
  have hrn_φ := LinearMap.finrank_range_add_finrank_ker φ
  have hker_pos : 0 < Module.finrank ℍ[ℝ]ᵐᵒᵖ (LinearMap.ker φ) := by omega
  have hker_ne : LinearMap.ker φ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos; exact lt_irrefl 0 hker_pos
  obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hu0 : u.1 ≠ 0 := fun h0 ↦ hu_ne (Subtype.ext h0)
  have hA₀u : A₀ *ᵥ u.1 = 0 := LinearMap.mem_ker.mp u.2
  have hA₁u_mem : -(A₁ *ᵥ u.1) ∈ R := by
    apply Submodule.neg_mem
    have hq : Submodule.Quotient.mk (p := R) (A₁ *ᵥ u.1) = 0 := by
      simpa [φ, Matrix.rightMulVecLin_apply] using LinearMap.mem_ker.mp hu_ker
    exact (Submodule.Quotient.mk_eq_zero R).mp hq
  obtain ⟨v, hv⟩ := (Matrix.mem_rightColSpace_iff A₀ _).mp hA₁u_mem
  refine ⟨dualVecMk u.1 v, ?_, ?_⟩
  · rw [isAppreciableVec_iff, dualVecSt_dualVecMk]
    exact hu0
  · refine ext_dualVec ?_ ?_
    · rw [dualVecSt_mulVec, dualVecSt_dualVecMk, dualVecSt_zero]
      exact hA₀u
    · rw [dualVecInf_mulVec, dualVecInf_dualVecMk, dualVecSt_dualVecMk, dualVecInf_zero]
      change A₀ *ᵥ v + A₁ *ᵥ u.1 = 0
      rw [hv, neg_add_cancel]

/-- When `m < n`, every rectangular dual quaternion matrix `A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]`
admits a nonzero solution `x ≠ 0` to `A *ᵥ x = 0`. -/
theorem exists_ne_zero_mulVec_eq_zero_of_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]])
    (hmn : m < n) : ∃ x : Fin n → ℍ[ℝ[ε]], x ≠ 0 ∧ A *ᵥ x = 0 := by
  obtain ⟨x, hx, hAx⟩ := exists_isAppreciableVec_mulVec_eq_zero_of_lt A hmn
  refine ⟨x, fun h0 ↦ ?_, hAx⟩
  rw [isAppreciableVec_iff, h0, dualVecSt_zero] at hx
  exact hx rfl

/-- Rank of a dual quaternion matrix `A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]`, defined as the maximum
cardinality of a subset of columns of `A` that is right linearly independent. -/
noncomputable def dualQuatRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) : ℕ :=
  (@Finset.filter (Finset (Fin n))
    (fun s ↦ IsDualQuatRightLinIndep (fun k i ↦ A i (s.orderEmbOfFin rfl k)))
    (Classical.decPred _) Finset.univ).sup Finset.card

/-- Definitional formula for `dualQuatRank`. -/
theorem dualQuatRank_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatRank A =
      (@Finset.filter (Finset (Fin n))
        (fun s ↦ IsDualQuatRightLinIndep (fun k i ↦ A i (s.orderEmbOfFin rfl k)))
        (Classical.decPred _) Finset.univ).sup Finset.card := rfl

/-- Weak rank of a dual quaternion matrix `A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]`, defined as the
maximum cardinality of a subset of columns of `A` that is weakly right linearly independent. -/
noncomputable def dualQuatWeakRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) : ℕ :=
  (@Finset.filter (Finset (Fin n))
    (fun s ↦ IsDualQuatWeaklyRightLinIndep (fun k i ↦ A i (s.orderEmbOfFin rfl k)))
    (Classical.decPred _) Finset.univ).sup Finset.card

/-- Definitional formula for `dualQuatWeakRank`. -/
theorem dualQuatWeakRank_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatWeakRank A =
      (@Finset.filter (Finset (Fin n))
        (fun s ↦ IsDualQuatWeaklyRightLinIndep (fun k i ↦ A i (s.orderEmbOfFin rfl k)))
        (Classical.decPred _) Finset.univ).sup Finset.card := rfl

private theorem isDualQuatRightLinIndep_orderEmbOfFin_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) (s : Finset (Fin n)) :
    IsDualQuatRightLinIndep (fun k i ↦ A i (s.orderEmbOfFin rfl k)) ↔
      LinearIndependent ℍ[ℝ]ᵐᵒᵖ (fun j : s ↦ A.quatDualFst.col j) := by
  rw [isDualQuatRightLinIndep_iff_quatRightLinIndep_dualVecSt,
    isQuatRightLinIndep_iff_linearIndependent]
  let e : Fin s.card ≃ s := (s.orderIsoOfFin rfl).toEquiv
  have hcomp : (fun k : Fin s.card ↦ dualVecSt (fun i ↦ A i (s.orderEmbOfFin rfl k))) =
      (fun j : s ↦ A.quatDualFst.col j) ∘ e := by
    funext k i
    change dualSt (A i (s.orderEmbOfFin rfl k)) = A.quatDualFst i (e k).1
    rw [quatDualFst_apply_eq_dualSt]
    rfl
  rw [hcomp]
  exact ⟨fun h ↦ by simpa [Function.comp_def] using h.comp e.symm e.symm.injective,
    fun h ↦ h.comp e e.injective⟩

/-- The rank of a dual quaternion matrix equals the division-ring rank of its standard quaternion
matrix part: `dualQuatRank A = A.quatDualFst.divRingRank`. -/
theorem dualQuatRank_eq_divRingRank_quatDualFst {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatRank A = A.quatDualFst.divRingRank := by
  classical
  rw [dualQuatRank_def]
  apply le_antisymm
  · refine Finset.sup_le fun s hs ↦ ?_
    have hli : LinearIndependent ℍ[ℝ]ᵐᵒᵖ (fun j : s ↦ A.quatDualFst.col j) :=
      (isDualQuatRightLinIndep_orderEmbOfFin_iff A s).mp ((Finset.mem_filter.mp hs).2)
    exact Matrix.card_le_divRingRank_of_linearIndependent_cols A.quatDualFst hli
  · obtain ⟨s, hcard, hli⟩ := Matrix.exists_linearIndependent_cols_card_eq_divRingRank A.quatDualFst
    rw [← hcard]
    refine Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_⟩)
    exact (isDualQuatRightLinIndep_orderEmbOfFin_iff A s).mpr hli

/-- The rank of any dual quaternion matrix is at most its weak rank. -/
theorem dualQuatRank_le_dualQuatWeakRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatRank A ≤ dualQuatWeakRank A := by
  classical
  rw [dualQuatRank_def, dualQuatWeakRank_def]
  refine Finset.sup_mono fun s hs ↦ ?_
  rw [Finset.mem_filter] at hs ⊢; exact ⟨hs.1, hs.2.isDualQuatWeaklyRightLinIndep⟩

/-- The weak rank of `A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]` is at most `min m n`. -/
theorem dualQuatWeakRank_le_min {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatWeakRank A ≤ min m n := by
  classical
  rw [dualQuatWeakRank_def]
  refine le_min (Finset.sup_le fun s hs ↦ ?_)
    (Finset.sup_le fun s _ ↦ by simpa using s.card_le_univ)
  by_contra hgt; push Not at hgt
  have hw : IsDualQuatWeaklyRightLinIndep
      (fun k i ↦ (A.submatrix id (s.orderEmbOfFin rfl)) i k) := (Finset.mem_filter.mp hs).2
  rw [isDualQuatWeaklyRightLinIndep_cols_iff_mulVec_isInfinitesimalVec] at hw
  obtain ⟨x, hx_app, hx0⟩ := exists_isAppreciableVec_mulVec_eq_zero_of_lt
    (A.submatrix id (s.orderEmbOfFin rfl)) hgt
  exact (isAppreciableVec_iff.mp hx_app) (isInfinitesimalVec_iff.mp (hw x hx0))

/-- The rank of `A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]` is at most `min m n`. -/
theorem dualQuatRank_le_min {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatRank A ≤ min m n :=
  (dualQuatRank_le_dualQuatWeakRank A).trans (dualQuatWeakRank_le_min A)

@[simp, grind =] theorem dualQuatRank_zero {m n : ℕ} :
    dualQuatRank (0 : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) = 0 := by
  rw [dualQuatRank_eq_divRingRank_quatDualFst, Matrix.quatDualFst_zero, Matrix.divRingRank_zero]

@[simp, grind =] theorem dualQuatRank_one {m : ℕ} :
    dualQuatRank (1 : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) = m := by
  rw [dualQuatRank_eq_divRingRank_quatDualFst, Matrix.quatDualFst_one, Matrix.divRingRank_one,
    Fintype.card_fin]

private theorem sum_neg_submatrix_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]])
    (s : Finset (Fin n)) (α : Fin s.card → ℍ[ℝ[ε]]) :
    (∑ j, fun i ↦ (-A) i (s.orderEmbOfFin rfl j) * α j) = 0 ↔
      (∑ j, fun i ↦ A i (s.orderEmbOfFin rfl j) * α j) = 0 := by
  have hneg : (∑ j, fun i ↦ (-A) i (s.orderEmbOfFin rfl j) * α j) =
      -(∑ j, fun i ↦ A i (s.orderEmbOfFin rfl j) * α j) := by funext i; simp
  rw [hneg, neg_eq_zero]

@[simp, grind =] theorem dualQuatRank_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatRank (-A) = dualQuatRank A := by
  classical
  rw [dualQuatRank_def, dualQuatRank_def]; congr 1; ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isDualQuatRightLinIndep_def,
    sum_neg_submatrix_eq_zero_iff]

@[simp, grind =] theorem dualQuatWeakRank_zero {m n : ℕ} :
    dualQuatWeakRank (0 : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) = 0 := by
  classical
  rw [dualQuatWeakRank_def]; apply Nat.eq_zero_of_le_zero; refine Finset.sup_le fun s hs ↦ ?_
  by_contra hpos; have hc : 0 < s.card := by omega
  have hw := (Finset.mem_filter.mp hs).2; rw [isDualQuatWeaklyRightLinIndep_def] at hw
  have h1 : IsInfinitesimal (1 : ℍ[ℝ[ε]]) :=
    hw (fun _ ↦ 1) (by funext i; simp) ⟨0, hc⟩
  rw [isInfinitesimal_iff, dualSt_one] at h1; exact one_ne_zero h1

@[simp, grind =] theorem dualQuatWeakRank_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatWeakRank (-A) = dualQuatWeakRank A := by
  classical
  rw [dualQuatWeakRank_def, dualQuatWeakRank_def]; congr 1; ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    isDualQuatWeaklyRightLinIndep_def, sum_neg_submatrix_eq_zero_iff]

/-- `dualQuatRank A = n` iff the columns of `A` are right linearly independent. -/
theorem dualQuatRank_eq_cols_iff_isDualQuatRightLinIndep {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]} :
    dualQuatRank A = n ↔ IsDualQuatRightLinIndep (fun j i ↦ A i j) := by
  rw [dualQuatRank_eq_divRingRank_quatDualFst,
    ← mulVec_eq_zero_iff_eq_zero_iff_divRingRank_quatDualFst,
    isDualQuatRightLinIndep_cols_iff_mulVec_eq_zero]

/-- `dualQuatRank A = n` iff `A *ᵥ x = 0` has only the zero solution `x = 0`. -/
theorem dualQuatRank_eq_cols_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]} :
    dualQuatRank A = n ↔ ∀ x : Fin n → ℍ[ℝ[ε]], A *ᵥ x = 0 → x = 0 := by
  rw [dualQuatRank_eq_divRingRank_quatDualFst,
    mulVec_eq_zero_iff_eq_zero_iff_divRingRank_quatDualFst]

/-- `dualQuatWeakRank A = n` iff the columns of `A` are weakly right linearly independent. -/
theorem dualQuatWeakRank_eq_cols_iff_isDualQuatWeaklyRightLinIndep {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]} :
    dualQuatWeakRank A = n ↔ IsDualQuatWeaklyRightLinIndep (fun j i ↦ A i j) := by
  classical
  let P : Finset (Fin n) → Prop :=
    fun s ↦ IsDualQuatWeaklyRightLinIndep (fun k i ↦ A i (s.orderEmbOfFin rfl k))
  let F : Finset (Finset (Fin n)) := Finset.univ.filter P
  have hempty : (∅ : Finset (Fin n)) ∈ F := by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    change IsDualQuatWeaklyRightLinIndep _
    rw [isDualQuatWeaklyRightLinIndep_def]
    exact fun _ _ k ↦ Fin.elim0 (Fin.cast Finset.card_empty k)
  constructor
  · intro hrank; rw [dualQuatWeakRank_def] at hrank
    obtain ⟨s, hsF, hscard⟩ := Finset.exists_mem_eq_sup F ⟨∅, hempty⟩ Finset.card
    have hcard : s.card = n := hscard.symm.trans hrank
    let e : Fin s.card ≃ Fin n := Equiv.ofBijective _
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨(s.orderEmbOfFin rfl).injective, by simp [hcard]⟩)
    exact (isDualQuatWeaklyRightLinIndep_comp_equiv
      (fun j i ↦ A i j) e).mp ((Finset.mem_filter.mp hsF).2)
  · intro hw
    apply le_antisymm ((dualQuatWeakRank_le_min A).trans (min_le_right m n))
    let u : Finset (Fin n) := Finset.univ
    let e : Fin u.card ≃ Fin n := Equiv.ofBijective _
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨(u.orderEmbOfFin rfl).injective, by simp [u]⟩)
    have huF : u ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ u,
      (isDualQuatWeaklyRightLinIndep_comp_equiv (fun j i ↦ A i j) e).mpr hw⟩
    rw [dualQuatWeakRank_def]; simpa [u] using Finset.le_sup (f := Finset.card) huF

/-- `dualQuatWeakRank A = n` iff every solution of `A *ᵥ x = 0` is infinitesimal. -/
theorem dualQuatWeakRank_eq_cols_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]} :
    dualQuatWeakRank A = n ↔
      ∀ x : Fin n → ℍ[ℝ[ε]], A *ᵥ x = 0 → IsInfinitesimalVec x := by
  rw [dualQuatWeakRank_eq_cols_iff_isDualQuatWeaklyRightLinIndep,
    isDualQuatWeaklyRightLinIndep_cols_iff_mulVec_isInfinitesimalVec]

@[simp, grind =] theorem dualQuatWeakRank_one {m : ℕ} :
    dualQuatWeakRank (1 : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) = m :=
  le_antisymm ((dualQuatWeakRank_le_min 1).trans (min_self m).le)
    (by simpa using dualQuatRank_le_dualQuatWeakRank (1 : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]))

end Papers.arxiv_2203_03161
