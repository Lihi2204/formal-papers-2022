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

public import Papers.arxiv_2203_03161.MinimaxPrinciple

/-!
# Standard-Part Minimax Principle and Infinitesimal Eigenvalue Bounds

Formalization of the standard-part Courant–Fischer characterization and infinitesimal eigenvalue
bounds of Theorem 4.6 (, , lines 761–775) in Section 4 of Chen
Ling, Liqun Qi, and Hong Yan, *Minimax principle for eigenvalues of dual quaternion Hermitian
matrices and generalized inverses of dual quaternion matrices* (`arXiv:2203.03161v2`).

## Main declarations

- **Real quaternion Rayleigh-quotient sets & standard-part bridge**: `quatRayleighSet`,
  `quatRayleighSet_def`, `mem_quatRayleighSet_iff`, `fst_dualQuatRayleigh_eq_quatRayleigh`.
- **Quaternion Hermitian eigenvalues & extremal bounds**: `isHermitian_quatDualMk_zero`,
  `quatHermitianEigenvalues`, `quatHermitianEigenvalues_def`, `quatHermitianEigenvalues_antitone`,
  `exists_unitary_eq_diagonal_quatHermitianEigenvalues`,
  `fst_dualQuatEigenvalues_eq_quatHermitianEigenvalues`,
  `setOf_isQuatRightEigenvalue_coe_eq_range_quatHermitianEigenvalues`, `quatLambdaMax`,
  `quatLambdaMax_def`, `quatLambdaMin`, `quatLambdaMin_def`,
  `isGreatest_and_isLeast_quatRightEigenvalue_quatLambda`, `isGreatest_quatRayleigh_univ`,
  `isLeast_quatRayleigh_univ`.
- **Theorem 4.6**:
  `isGreatest_quatRayleigh_quatDualFst_univ`,
  `exists_isGreatest_and_isLeast_quatRayleigh_nullspace`,
  `exists_isGreatest_quatRayleigh_quatDualFst_nullspace`,
  `isLeast_quatRayleigh_quatDualFst_minimax`, `snd_dualQuatEigenvalues_mem_Icc_quatLambda`.

## Source correspondence

`main.tex` (, lines 761–775,
`arXiv:2203.03161v2`):
- Theorem 4.6, equation (19) (, lines 761–766):
  `isGreatest_quatRayleigh_quatDualFst_univ`,
  `exists_isGreatest_quatRayleigh_quatDualFst_nullspace`,
  `isLeast_quatRayleigh_quatDualFst_minimax`.
- Theorem 4.6, equation (20) (, lines 767–775):
  `snd_dualQuatEigenvalues_mem_Icc_quatLambda`.
-/

public section

open scoped Quaternion Matrix DualNumber DualNumber.Order

namespace Papers.arxiv_2203_03161

/-! ### 1. Real quaternion Rayleigh-quotient sets and standard-part bridge -/

/-- Set of real Rayleigh quotients `quatRayleigh M x` as `x` ranges over nonzero vectors in
`S : Set (Fin m → ℍ[ℝ])`. -/
def quatRayleighSet {m : ℕ} (M : Matrix (Fin m) (Fin m) ℍ[ℝ])
    (S : Set (Fin m → ℍ[ℝ])) : Set ℝ :=
  { r | ∃ x ∈ S, x ≠ 0 ∧ r = quatRayleigh M x }

/-- Definitional formula for `quatRayleighSet`. -/
theorem quatRayleighSet_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℍ[ℝ])
    (S : Set (Fin m → ℍ[ℝ])) :
    quatRayleighSet M S = { r | ∃ x ∈ S, x ≠ 0 ∧ r = quatRayleigh M x } :=
  (rfl)

/-- Membership characterization for `quatRayleighSet`. -/
@[simp, grind =] theorem mem_quatRayleighSet_iff {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℍ[ℝ]) (S : Set (Fin m → ℍ[ℝ])) (r : ℝ) :
    r ∈ quatRayleighSet M S ↔ ∃ x ∈ S, x ≠ 0 ∧ r = quatRayleigh M x :=
  (Iff.rfl)

/-- For any appreciable dual quaternion vector `x`, the standard part of `dualQuatRayleigh A x`
equals `quatRayleigh A.quatDualFst (dualVecSt x)`. -/
theorem fst_dualQuatRayleigh_eq_quatRayleigh {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]])
    {x : Fin m → ℍ[ℝ[ε]]} (hx : IsAppreciableVec x) :
    (dualQuatRayleigh A x).fst = quatRayleigh A.quatDualFst (dualVecSt x) := by
  obtain ⟨_, _, happ⟩ := sq_dualQuatVecNorm_pos_and_isAppreciable hx
  rw [dualQuatRayleigh_def, quatRayleigh_def, TrivSqZeroExt.fst_mul,
    DualNumber.ringInverse_of_isAppreciable happ, TrivSqZeroExt.fst_mk,
    fst_sq_dualQuatVecNorm_eq, fst_re_eq_re_dualSt, dualSt_dualQuatInner,
    dualVecSt_mulVec, inv_mul_eq_div]

private theorem dualQuatRank_eq_of_conjTranspose_mul_self {m n : ℕ}
    {B : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]} (h : Bᴴ * B = 1) : dualQuatRank B = n := by
  rw [dualQuatRank_eq_cols_iff]
  intro v hv
  calc v = (Bᴴ * B) *ᵥ v := by rw [h, Matrix.one_mulVec]
    _ = Bᴴ *ᵥ (B *ᵥ v) := (Matrix.mulVec_mulVec v Bᴴ B).symm
    _ = 0 := by rw [hv, Matrix.mulVec_zero]

/-! ### 2. Standard-part minimax and infinitesimal eigenvalue bounds (Theorem 4.6) -/

/-- Lifting a quaternion Hermitian matrix `M` with zero dual part yields a dual quaternion
Hermitian matrix `Matrix.quatDualMk M 0`. -/
theorem isHermitian_quatDualMk_zero {m : ℕ} {M : Matrix (Fin m) (Fin m) ℍ[ℝ]}
    (hM : M.IsHermitian) : (Matrix.quatDualMk M 0).IsHermitian :=
  (Matrix.isHermitian_quatDual_iff (A := Matrix.quatDualMk M 0)).mpr
    ⟨by simpa using hM, by simp⟩

private theorem isGreatest_quatRayleigh_of_quatDualMk_zero {m r : ℕ}
    (M : Matrix (Fin m) (Fin m) ℍ[ℝ]) (D : Matrix (Fin m) (Fin r) ℍ[ℝ]) {μ : ℝ[ε]}
    (h : IsGreatest (dualQuatRayleighSet (Matrix.quatDualMk M 0)
      (dualQuatNullspace (Matrix.quatDualMk D 0)ᴴ)) μ) :
    IsGreatest (quatRayleighSet M { x | Dᴴ *ᵥ x = 0 }) μ.fst := by
  obtain ⟨hmem, hub⟩ := h
  obtain ⟨x, hxnull, hxapp, hxeq⟩ := (mem_dualQuatRayleighSet_iff _ _ _).mp hmem
  refine ⟨⟨dualVecSt x, ?_, isAppreciableVec_iff.mp hxapp, ?_⟩, ?_⟩
  · have hst := congrArg dualVecSt (mem_dualQuatNullspace_iff _ _ |>.mp hxnull)
    rwa [dualVecSt_mulVec, dualVecSt_zero, Matrix.quatDualFst_conjTranspose,
      Matrix.quatDualFst_quatDualMk] at hst
  · have hf := congrArg TrivSqZeroExt.fst hxeq
    rwa [fst_dualQuatRayleigh_eq_quatRayleigh _ hxapp, Matrix.quatDualFst_quatDualMk] at hf
  · rintro _ ⟨v, hvnull, hvne, rfl⟩
    have hvapp : IsAppreciableVec (dualVecMk v 0) := by
      rwa [isAppreciableVec_iff, dualVecSt_dualVecMk]
    have hv_dual : dualVecMk v 0 ∈ dualQuatNullspace (Matrix.quatDualMk D 0)ᴴ := by
      rw [mem_dualQuatNullspace_iff]; apply ext_dualVec
      · rwa [dualVecSt_mulVec, dualVecSt_zero, Matrix.quatDualFst_conjTranspose,
          Matrix.quatDualFst_quatDualMk, dualVecSt_dualVecMk]
      · rw [dualVecInf_mulVec, dualVecInf_zero, dualVecInf_dualVecMk, Matrix.mulVec_zero, zero_add,
          Matrix.quatDualSnd_conjTranspose, Matrix.quatDualSnd_quatDualMk,
          Matrix.conjTranspose_zero, Matrix.zero_mulVec]
    have hle := DualNumber.fst_mono
      (hub ((mem_dualQuatRayleighSet_iff _ _ _).mpr ⟨dualVecMk v 0, hv_dual, hvapp, rfl⟩))
    rwa [fst_dualQuatRayleigh_eq_quatRayleigh _ hvapp, Matrix.quatDualFst_quatDualMk,
      dualVecSt_dualVecMk] at hle

private theorem isLeast_quatRayleigh_of_quatDualMk_zero {m r : ℕ}
    (M : Matrix (Fin m) (Fin m) ℍ[ℝ]) (D : Matrix (Fin m) (Fin r) ℍ[ℝ]) {ν : ℝ[ε]}
    (h : IsLeast (dualQuatRayleighSet (Matrix.quatDualMk M 0)
      (dualQuatNullspace (Matrix.quatDualMk D 0)ᴴ)) ν) :
    IsLeast (quatRayleighSet M { x | Dᴴ *ᵥ x = 0 }) ν.fst := by
  obtain ⟨hmem, hlb⟩ := h
  obtain ⟨x, hxnull, hxapp, hxeq⟩ := (mem_dualQuatRayleighSet_iff _ _ _).mp hmem
  refine ⟨⟨dualVecSt x, ?_, isAppreciableVec_iff.mp hxapp, ?_⟩, ?_⟩
  · have hst := congrArg dualVecSt (mem_dualQuatNullspace_iff _ _ |>.mp hxnull)
    rwa [dualVecSt_mulVec, dualVecSt_zero, Matrix.quatDualFst_conjTranspose,
      Matrix.quatDualFst_quatDualMk] at hst
  · have hf := congrArg TrivSqZeroExt.fst hxeq
    rwa [fst_dualQuatRayleigh_eq_quatRayleigh _ hxapp, Matrix.quatDualFst_quatDualMk] at hf
  · rintro _ ⟨v, hvnull, hvne, rfl⟩
    have hvapp : IsAppreciableVec (dualVecMk v 0) := by
      rwa [isAppreciableVec_iff, dualVecSt_dualVecMk]
    have hv_dual : dualVecMk v 0 ∈ dualQuatNullspace (Matrix.quatDualMk D 0)ᴴ := by
      rw [mem_dualQuatNullspace_iff]; apply ext_dualVec
      · rwa [dualVecSt_mulVec, dualVecSt_zero, Matrix.quatDualFst_conjTranspose,
          Matrix.quatDualFst_quatDualMk, dualVecSt_dualVecMk]
      · rw [dualVecInf_mulVec, dualVecInf_zero, dualVecInf_dualVecMk, Matrix.mulVec_zero, zero_add,
          Matrix.quatDualSnd_conjTranspose, Matrix.quatDualSnd_quatDualMk,
          Matrix.conjTranspose_zero, Matrix.zero_mulVec]
    have hle := DualNumber.fst_mono
      (hlb ((mem_dualQuatRayleighSet_iff _ _ _).mpr ⟨dualVecMk v 0, hv_dual, hvapp, rfl⟩))
    rwa [fst_dualQuatRayleigh_eq_quatRayleigh _ hvapp, Matrix.quatDualFst_quatDualMk,
      dualVecSt_dualVecMk] at hle

/-- Canonical antitone real eigenvalue tuple of a quaternion Hermitian matrix
`M : Matrix (Fin m) (Fin m) ℍ[ℝ]`. -/
noncomputable def quatHermitianEigenvalues {m : ℕ} {M : Matrix (Fin m) (Fin m) ℍ[ℝ]}
    (hM : M.IsHermitian) : Fin m → ℝ :=
  fun i ↦ ((isHermitian_quatDualMk_zero hM).dualQuatEigenvalues i).fst

/-- Definitional formula for `quatHermitianEigenvalues`. -/
theorem quatHermitianEigenvalues_def {m : ℕ} {M : Matrix (Fin m) (Fin m) ℍ[ℝ]}
    (hM : M.IsHermitian) :
    quatHermitianEigenvalues hM =
      fun i ↦ ((isHermitian_quatDualMk_zero hM).dualQuatEigenvalues i).fst :=
  (rfl)

/-- `quatHermitianEigenvalues hM` is antitone. -/
theorem quatHermitianEigenvalues_antitone {m : ℕ} {M : Matrix (Fin m) (Fin m) ℍ[ℝ]}
    (hM : M.IsHermitian) : Antitone (quatHermitianEigenvalues hM) :=
  (isHermitian_quatDualMk_zero hM).fst_dualQuatEigenvalues.1

/-- Every quaternion Hermitian matrix `M` is unitarily diagonalizable by `quatHermitianEigenvalues`.
-/
theorem exists_unitary_eq_diagonal_quatHermitianEigenvalues {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℍ[ℝ]} (hM : M.IsHermitian) :
    ∃ U₀ ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]),
      M = U₀ * Matrix.diagonal (fun i ↦ (quatHermitianEigenvalues hM i : ℍ[ℝ])) * U₀ᴴ := by
  obtain ⟨U₀, hU₀, hEq⟩ := (isHermitian_quatDualMk_zero hM).fst_dualQuatEigenvalues.2
  rw [Matrix.quatDualFst_quatDualMk] at hEq; exact ⟨U₀, hU₀, hEq⟩

/-- The standard parts `(hA.dualQuatEigenvalues i).fst` coincide with the real eigenvalues
`quatHermitianEigenvalues` of `A.quatDualFst`. -/
theorem fst_dualQuatEigenvalues_eq_quatHermitianEigenvalues {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian) :
    (fun i ↦ (hA.dualQuatEigenvalues i).fst) =
      quatHermitianEigenvalues (Matrix.isHermitian_quatDual_iff.mp hA).1 := by
  obtain ⟨hanti₁, U₁, hU₁, hEq₁⟩ := hA.fst_dualQuatEigenvalues
  obtain ⟨U₂, hU₂, hEq₂⟩ :=
    exists_unitary_eq_diagonal_quatHermitianEigenvalues (Matrix.isHermitian_quatDual_iff.mp hA).1
  exact Matrix.eq_of_unitary_diagonal_quaternion hU₁ hU₂ hanti₁
    (quatHermitianEigenvalues_antitone _) (hEq₁.symm.trans hEq₂)

/-- The real right eigenvalues of a quaternion Hermitian matrix `M` are precisely the entries of
`quatHermitianEigenvalues hM`. -/
theorem setOf_isQuatRightEigenvalue_coe_eq_range_quatHermitianEigenvalues {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℍ[ℝ]} (hM : M.IsHermitian) :
    { μ : ℝ | IsQuatRightEigenvalue M (μ : ℍ[ℝ]) } = Set.range (quatHermitianEigenvalues hM) := by
  let hM₀ := isHermitian_quatDualMk_zero hM
  ext μ; simp only [Set.mem_ofPred_eq, Set.mem_range]
  refine ⟨fun ⟨v, hv_ne, hMv⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · have hx_app : IsAppreciableVec (dualVecMk v 0) := by
      rwa [isAppreciableVec_iff, dualVecSt_dualVecMk]
    have heig : IsDualQuatRightEigenvalue (Matrix.quatDualMk M 0)
        ((TrivSqZeroExt.inl μ : ℝ[ε]) : ℍ[ℝ[ε]]) := by
      refine ⟨dualVecMk v 0, hx_app, ext_dualVec ?_ ?_⟩
      · rw [dualVecSt_mulVec, Matrix.quatDualFst_quatDualMk, dualVecSt_dualVecMk]
        exact hMv.trans (funext fun i ↦ by simp [dualVecSt_apply])
      · rw [dualVecInf_mulVec, Matrix.quatDualSnd_quatDualMk, dualVecInf_dualVecMk,
          Matrix.mulVec_zero, Matrix.zero_mulVec, add_zero]
        funext i; simp [dualVecInf_apply]
    obtain ⟨i, hi⟩ := (isDualQuatRightEigenvalue_iff_mem_range_dualQuatEigenvalues hM₀ _).mp heig
    have hfst := congrArg (fun q : ℍ[ℝ[ε]] ↦ q.re.fst) hi
    simp only [Quaternion.re_coe, TrivSqZeroExt.fst_inl] at hfst; exact ⟨i, hfst.symm⟩
  · subst hi
    have heig := (exists_unitary_diagonal_of_isHermitian_dualQuat hM₀).2.2.2 i
    rwa [Matrix.quatDualFst_quatDualMk] at heig

/-- Largest real eigenvalue `λ_max(M)` of a quaternion Hermitian matrix `M` (`0 < m`). -/
noncomputable def quatLambdaMax {m : ℕ} {M : Matrix (Fin m) (Fin m) ℍ[ℝ]}
    (hM : M.IsHermitian) (hm : 0 < m) : ℝ :=
  quatHermitianEigenvalues hM ⟨0, hm⟩

/-- Definitional formula for `quatLambdaMax`. -/
theorem quatLambdaMax_def {m : ℕ} {M : Matrix (Fin m) (Fin m) ℍ[ℝ]}
    (hM : M.IsHermitian) (hm : 0 < m) :
    quatLambdaMax hM hm = quatHermitianEigenvalues hM ⟨0, hm⟩ :=
  (rfl)

/-- Smallest real eigenvalue `λ_min(M)` of a quaternion Hermitian matrix `M` (`0 < m`). -/
noncomputable def quatLambdaMin {m : ℕ} {M : Matrix (Fin m) (Fin m) ℍ[ℝ]}
    (hM : M.IsHermitian) (hm : 0 < m) : ℝ :=
  quatHermitianEigenvalues hM ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩

/-- Definitional formula for `quatLambdaMin`. -/
theorem quatLambdaMin_def {m : ℕ} {M : Matrix (Fin m) (Fin m) ℍ[ℝ]}
    (hM : M.IsHermitian) (hm : 0 < m) :
    quatLambdaMin hM hm = quatHermitianEigenvalues hM ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ :=
  (rfl)

/-- `quatLambdaMax hM hm` is the greatest real right eigenvalue of `M` and `quatLambdaMin hM hm` is
the least real right eigenvalue of `M`. -/
theorem isGreatest_and_isLeast_quatRightEigenvalue_quatLambda {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℍ[ℝ]} (hM : M.IsHermitian) (hm : 0 < m) :
    IsGreatest { μ : ℝ | IsQuatRightEigenvalue M (μ : ℍ[ℝ]) } (quatLambdaMax hM hm) ∧
      IsLeast { μ : ℝ | IsQuatRightEigenvalue M (μ : ℍ[ℝ]) } (quatLambdaMin hM hm) := by
  rw [setOf_isQuatRightEigenvalue_coe_eq_range_quatHermitianEigenvalues hM]
  refine ⟨⟨⟨⟨0, hm⟩, rfl⟩, fun _ ⟨i, hi⟩ ↦ hi ▸ quatHermitianEigenvalues_antitone hM
      (show (⟨0, hm⟩ : Fin m) ≤ i from Nat.zero_le i.1)⟩,
    ⟨⟨⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, rfl⟩,
      fun _ ⟨i, hi⟩ ↦ hi ▸ quatHermitianEigenvalues_antitone hM
        (show i ≤ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ from Nat.le_sub_one_of_lt i.2)⟩⟩

/-- `quatLambdaMax hM hm` is the maximum of `quatRayleigh M` on `ℍ[ℝ]^m \ {0}`. -/
theorem isGreatest_quatRayleigh_univ {m : ℕ} {M : Matrix (Fin m) (Fin m) ℍ[ℝ]}
    (hM : M.IsHermitian) (hm : 0 < m) :
    IsGreatest (quatRayleighSet M Set.univ) (quatLambdaMax hM hm) := by
  have h0 : dualQuatNullspace (Matrix.quatDualMk (0 : Matrix (Fin m) (Fin 0) ℍ[ℝ]) 0)ᴴ =
      Set.univ := Set.eq_univ_of_forall fun _ ↦ funext fun i ↦ i.elim0
  have h1 : { x : Fin m → ℍ[ℝ] | (0 : Matrix (Fin m) (Fin 0) ℍ[ℝ])ᴴ *ᵥ x = 0 } = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ funext fun i ↦ i.elim0
  rw [← h1]
  exact isGreatest_quatRayleigh_of_quatDualMk_zero M 0
    (h0.symm ▸ isGreatest_dualQuatRayleigh_univ (isHermitian_quatDualMk_zero hM) hm)

/-- `quatLambdaMin hM hm` is the minimum of `quatRayleigh M` on `ℍ[ℝ]^m \ {0}`. -/
theorem isLeast_quatRayleigh_univ {m : ℕ} {M : Matrix (Fin m) (Fin m) ℍ[ℝ]}
    (hM : M.IsHermitian) (hm : 0 < m) :
    IsLeast (quatRayleighSet M Set.univ) (quatLambdaMin hM hm) := by
  have h0 : dualQuatNullspace (Matrix.quatDualMk (0 : Matrix (Fin m) (Fin 0) ℍ[ℝ]) 0)ᴴ =
      Set.univ := Set.eq_univ_of_forall fun _ ↦ funext fun i ↦ i.elim0
  have h1 : { x : Fin m → ℍ[ℝ] | (0 : Matrix (Fin m) (Fin 0) ℍ[ℝ])ᴴ *ᵥ x = 0 } = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ funext fun i ↦ i.elim0
  rw [← h1]
  exact isLeast_quatRayleigh_of_quatDualMk_zero M 0
    (h0.symm ▸ isLeast_dualQuatRayleigh_univ (isHermitian_quatDualMk_zero hM) hm)

/-- **Theorem 4.6, equation (19), part 1**: for a Hermitian dual quaternion
matrix `A` with `0 < m`, `(hA.dualQuatEigenvalues ⟨0, hm⟩).fst` is the maximum of
`quatRayleigh A.quatDualFst` on `ℍ[ℝ]^m \ {0}`. -/
theorem isGreatest_quatRayleigh_quatDualFst_univ {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian) (hm : 0 < m) :
    IsGreatest (quatRayleighSet A.quatDualFst Set.univ)
      ((hA.dualQuatEigenvalues ⟨0, hm⟩).fst) := by
  rw [congrFun (fst_dualQuatEigenvalues_eq_quatHermitianEigenvalues hA) ⟨0, hm⟩]
  exact isGreatest_quatRayleigh_univ (Matrix.isHermitian_quatDual_iff.mp hA).1 hm

/-- Over `ℍ[ℝ]`, for any Hermitian `M : Matrix (Fin m) (Fin m) ℍ[ℝ]`, any `r < m`, and **every**
matrix `B : Matrix (Fin m) (Fin r) ℍ[ℝ]` (with no rank hypothesis needed), the constrained Rayleigh
quotient set `quatRayleighSet M { x | Bᴴ *ᵥ x = 0 }` admits both a greatest element and a least
element. -/
theorem exists_isGreatest_and_isLeast_quatRayleigh_nullspace {m r : ℕ}
    {M : Matrix (Fin m) (Fin m) ℍ[ℝ]} (hM : M.IsHermitian) (hr : r < m)
    (B : Matrix (Fin m) (Fin r) ℍ[ℝ]) :
    (∃ μ : ℝ, IsGreatest (quatRayleighSet M { x | Bᴴ *ᵥ x = 0 }) μ) ∧
      (∃ ν : ℝ, IsLeast (quatRayleighSet M { x | Bᴴ *ᵥ x = 0 }) ν) := by
  classical
  obtain ⟨W, V, σ, hW, hV, hσ_anti, hσ_nn, hB_svd⟩ := Matrix.exists_ordered_svd_quaternion B
  let s : ℕ := (Finset.univ.filter fun j : Fin (min m r) ↦ 0 < σ j).card
  have hs_le_r : s ≤ r :=
    (Finset.card_filter_le _ _).trans (by rw [Finset.card_fin]; exact Nat.min_le_right m r)
  have hs_lt_m : s < m := lt_of_le_of_lt hs_le_r hr
  have hpos_iff := Matrix.antitone_pos_iff_lt_card hσ_anti
  have hWHW : Wᴴ * W = 1 := by simpa [Matrix.star_eq_conjTranspose] using hW.1
  have hVHV : Vᴴ * V = 1 := by simpa [Matrix.star_eq_conjTranspose] using hV.1
  let W₁ : Matrix (Fin m) (Fin s) ℍ[ℝ] := Matrix.of fun i j ↦ W i ⟨j.1, lt_trans j.2 hs_lt_m⟩
  have hnull_eq : { x : Fin m → ℍ[ℝ] | Bᴴ *ᵥ x = 0 } = { x | W₁ᴴ *ᵥ x = 0 } := by
    ext x; simp only [Set.mem_ofPred_eq, hB_svd, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.rectDiagonal_conjTranspose, Matrix.mul_assoc]
    refine ⟨fun hx ↦ funext fun j ↦ ?_, fun hx ↦ ?_⟩
    · have h1 := congrArg (Vᴴ *ᵥ ·) hx
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ Vᴴ V, hVHV, Matrix.one_mulVec,
        Matrix.mulVec_zero, ← Matrix.mulVec_mulVec] at h1
      let k : Fin r := ⟨j.1, lt_of_lt_of_le j.2 hs_le_r⟩
      have hk_min : k.1 < min m r := lt_min (lt_trans k.2 hr) k.2
      have hk := congrFun h1 k
      rw [Pi.zero_apply, Matrix.mulVec, dotProduct,
        Finset.sum_eq_single (⟨j.1, lt_trans j.2 hs_lt_m⟩ : Fin m)
          (fun t _ ht ↦ by
            rw [Matrix.rectDiagonal_apply_ne r m _ (fun e ↦ ht (Fin.ext e.symm)), zero_mul])
          (fun hm ↦ (hm (Finset.mem_univ _)).elim),
        Matrix.rectDiagonal_apply_same r m _ k ⟨j.1, lt_trans j.2 hs_lt_m⟩ rfl hk_min] at hk
      have hσ_ne : star (fun i ↦ (σ i : ℍ[ℝ])) ⟨k.1, hk_min⟩ ≠ 0 := fun h0 ↦ by
        rw [Pi.star_apply, Quaternion.star_coe] at h0
        exact (ne_of_gt ((hpos_iff ⟨k.1, hk_min⟩).mpr j.2))
          (by simpa using congrArg QuaternionAlgebra.re h0)
      simpa [W₁, Matrix.mulVec, dotProduct] using (mul_eq_zero.mp hk).resolve_left hσ_ne
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      suffices hrect : Matrix.rectDiagonal r m (star fun j ↦ (σ j : ℍ[ℝ])) *ᵥ (Wᴴ *ᵥ x) = 0 by
        rw [hrect, Matrix.mulVec_zero]
      funext k; rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hki : k.1 = i.1
      · by_cases his : i.1 < s
        · have hj := congrFun hx ⟨i.1, his⟩
          have hi_eq : (Wᴴ *ᵥ x) i = (W₁ᴴ *ᵥ x) ⟨i.1, his⟩ := by
            simp [W₁, Matrix.mulVec, dotProduct]
          rw [hi_eq, hj, Pi.zero_apply, mul_zero]
        · have hk_min : k.1 < min m r := lt_min (lt_trans k.2 hr) k.2
          rw [Matrix.rectDiagonal_apply_same r m _ k i hki hk_min]
          have hσ0 : σ ⟨k.1, hk_min⟩ = 0 :=
            le_antisymm (not_lt.mp (by rw [hpos_iff]; dsimp; omega)) (hσ_nn _)
          simp [hσ0]
      · rw [Matrix.rectDiagonal_apply_ne r m _ hki, zero_mul]
  have hW₁_gram : (Matrix.quatDualMk W₁ 0)ᴴ * Matrix.quatDualMk W₁ 0 = 1 := by
    rw [Matrix.quatDualMk_conjTranspose, Matrix.quatDualMk_mul, Matrix.mul_zero,
      Matrix.conjTranspose_zero, Matrix.zero_mul, add_zero,
      show W₁ᴴ * W₁ = 1 from Matrix.ext fun j₁ j₂ ↦ by
        change (Wᴴ * W) ⟨j₁.1, lt_trans j₁.2 hs_lt_m⟩ ⟨j₂.1, lt_trans j₂.2 hs_lt_m⟩ = _
        rw [hWHW]; simp [Matrix.one_apply, Fin.ext_iff], Matrix.quatDualMk_one_zero]
  obtain ⟨⟨μ, hμ⟩, ⟨ν, hν⟩⟩ :=
    exists_isGreatest_and_isLeast_dualQuatRayleigh_nullspace_of_dualQuatRank_eq
      (isHermitian_quatDualMk_zero hM) hs_lt_m (dualQuatRank_eq_of_conjTranspose_mul_self hW₁_gram)
  rw [hnull_eq]
  exact ⟨⟨μ.fst, isGreatest_quatRayleigh_of_quatDualMk_zero M W₁ hμ⟩,
    ⟨ν.fst, isLeast_quatRayleigh_of_quatDualMk_zero M W₁ hν⟩⟩

/-- For any Hermitian dual quaternion matrix `A`, index `k : Fin m`, and **every** quaternion
matrix `B : Matrix (Fin m) (Fin k.1) ℍ[ℝ]`, the inner maximum in  exists. -/
theorem exists_isGreatest_quatRayleigh_quatDualFst_nullspace {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian) (k : Fin m)
    (B : Matrix (Fin m) (Fin k.1) ℍ[ℝ]) :
    ∃ μ : ℝ, IsGreatest (quatRayleighSet A.quatDualFst { x | Bᴴ *ᵥ x = 0 }) μ :=
  (exists_isGreatest_and_isLeast_quatRayleigh_nullspace
    (Matrix.isHermitian_quatDual_iff.mp hA).1 k.2 B).1

/-- **Theorem 4.6, equation (19), part 2**: for any Hermitian dual quaternion
matrix `A` and `k : Fin m`, `(hA.dualQuatEigenvalues k).fst` is the Courant–Fischer minimax of
`quatRayleigh A.quatDualFst` over **all** `B : Matrix (Fin m) (Fin k.1) ℍ[ℝ]`. -/
theorem isLeast_quatRayleigh_quatDualFst_minimax {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian) (k : Fin m) :
    IsLeast { μ : ℝ | ∃ B : Matrix (Fin m) (Fin k.1) ℍ[ℝ],
      IsGreatest (quatRayleighSet A.quatDualFst { x | Bᴴ *ᵥ x = 0 }) μ }
      ((hA.dualQuatEigenvalues k).fst) := by
  let hA₀_dual := isHermitian_quatDualMk_zero (Matrix.isHermitian_quatDual_iff.mp hA).1
  have hfst_all : ∀ i : Fin m,
      (hA.dualQuatEigenvalues i).fst = (hA₀_dual.dualQuatEigenvalues i).fst :=
    fun i ↦ congrFun (fst_dualQuatEigenvalues_eq_quatHermitianEigenvalues hA) i
  obtain ⟨U₀, hU₀, hAU₀⟩ := hA.fst_dualQuatEigenvalues.2
  refine ⟨?_, ?_⟩
  · let U_dual : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]] := Matrix.quatDualMk U₀ 0
    have hU_dual : U_dual ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) := by
      rw [Matrix.mem_unitary_quatDual_iff]; simp [U_dual, hU₀]
    have hAU_dual : Matrix.quatDualMk A.quatDualFst 0 =
        U_dual * Matrix.diagonal (fun i ↦ (hA₀_dual.dualQuatEigenvalues i : ℍ[ℝ[ε]])) *
          U_dualᴴ := by
      have hd_zero : ∀ i : Fin m, hA₀_dual.dualQuatEigenvalues i =
          TrivSqZeroExt.inl (hA.dualQuatEigenvalues i).fst := fun i ↦ by
        obtain ⟨V, hV, hAV⟩ := hA₀_dual.exists_unitary_eq_diagonal_dualQuatEigenvalues
        obtain ⟨_, _, heig, _⟩ := dualQuatRayleigh_col_unitary_diagonal hV hAV i
        obtain ⟨_, _, _, hsnd⟩ := heig.isHermitian_formulas hA₀_dual
        exact TrivSqZeroExt.ext (hfst_all i).symm
          (by simpa [Quaternion.re_coe, Matrix.quatDualSnd_quatDualMk] using hsnd)
      apply Matrix.ext_quatDual
      · rw [Matrix.quatDualFst_quatDualMk, Matrix.quatDualFst_mul, Matrix.quatDualFst_mul,
          Matrix.quatDualFst_conjTranspose, Matrix.quatDualFst_quatDualMk,
          Matrix.quatDualFst_diagonal]
        simpa [← hfst_all] using hAU₀
      · simp [U_dual, Matrix.quatDualSnd_mul, Matrix.quatDualSnd_diagonal, hd_zero]
    let B₀ : Matrix (Fin m) (Fin k.1) ℍ[ℝ] := Matrix.of fun i j ↦ U₀ i ⟨j.1, lt_trans j.2 k.2⟩
    have hB_mk : (Matrix.of fun i (j : Fin k.1) ↦ U_dual i ⟨j.1, lt_trans j.2 k.2⟩) =
        Matrix.quatDualMk B₀ 0 := Matrix.ext fun i j ↦ by simp [U_dual, B₀, Matrix.quatDualMk_apply]
    have hgreat := (isGreatest_dualQuatRayleigh_eigenbasisPrefix hA₀_dual hU_dual hAU_dual k).2
    rw [hB_mk] at hgreat
    exact ⟨B₀, hfst_all k ▸ isGreatest_quatRayleigh_of_quatDualMk_zero A.quatDualFst B₀ hgreat⟩
  · rintro μ ⟨B, _, hμ_ub⟩
    obtain ⟨x, hxnull, hxapp, hle⟩ :=
      exists_mem_nullspace_conjTranspose_le_dualQuatRayleigh hA k (Matrix.quatDualMk B 0)
    have hx0_null : Bᴴ *ᵥ dualVecSt x = 0 := by
      have hst := congrArg dualVecSt (mem_dualQuatNullspace_iff _ _ |>.mp hxnull)
      rwa [dualVecSt_mulVec, dualVecSt_zero, Matrix.quatDualFst_conjTranspose,
        Matrix.quatDualFst_quatDualMk] at hst
    have hfst_le := DualNumber.fst_mono hle
    rw [fst_dualQuatRayleigh_eq_quatRayleigh _ hxapp] at hfst_le
    exact hfst_le.trans (hμ_ub ⟨dualVecSt x, hx0_null, isAppreciableVec_iff.mp hxapp, rfl⟩)

/-- **Theorem 4.6, equation (20)**: for any Hermitian dual quaternion matrix
`A` with `0 < m` and every `k : Fin m`, the infinitesimal part `(hA.dualQuatEigenvalues k).snd` lies
between `quatLambdaMin` and `quatLambdaMax` of `A.quatDualSnd`. -/
theorem snd_dualQuatEigenvalues_mem_Icc_quatLambda {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian) (hm : 0 < m) (k : Fin m) :
    let hAI : A.quatDualSnd.IsHermitian := (Matrix.isHermitian_quatDual_iff.mp hA).2
    quatLambdaMin hAI hm ≤ (hA.dualQuatEigenvalues k).snd ∧
      (hA.dualQuatEigenvalues k).snd ≤ quatLambdaMax hAI hm := by
  intro hAI
  obtain ⟨U, hU, hAU⟩ := hA.exists_unitary_eq_diagonal_dualQuatEigenvalues
  obtain ⟨happ, _, heig, _⟩ := dualQuatRayleigh_col_unitary_diagonal hU hAU k
  obtain ⟨_, _, _, hsnd⟩ := heig.isHermitian_formulas hA
  rw [Quaternion.re_coe, ← quatRayleigh_def] at hsnd
  have hmem : (hA.dualQuatEigenvalues k).snd ∈ quatRayleighSet A.quatDualSnd Set.univ :=
    ⟨dualVecSt (fun i ↦ U i k), Set.mem_univ _, isAppreciableVec_iff.mp happ, hsnd⟩
  exact ⟨(isLeast_quatRayleigh_univ hAI hm).2 hmem, (isGreatest_quatRayleigh_univ hAI hm).2 hmem⟩

end Papers.arxiv_2203_03161
