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

public import Papers.arxiv_2203_03161.RayleighQuotient

/-!
# Courant–Fischer Minimax Principle and Source Counterexamples

Formalization of the variational characterizations of eigenvalues of dual quaternion Hermitian
matrices from the first half of Section 4 (, lines 648–737) of Chen Ling,
Liqun Qi, and Hong Yan, *Minimax principle for eigenvalues of dual quaternion Hermitian matrices
and generalized inverses of dual quaternion matrices* (`arXiv:2203.03161v2`), together with
genuine-carrier counterexamples and sharp repairs for the two mathematical inaccuracies in
Lemma 4.3 (`\label{Lambda^{(m-k)}}`) and Theorem 4.4 (, `\label{MLambda_{n-k}}`).

## Main declarations

- **Rayleigh-quotient feasible sets**: `dualQuatRayleighSet`, `dualQuatRayleighSet_def`,
  `mem_dualQuatRayleighSet_iff`.
- **Extremal Rayleigh quotients (Lemma 4.2)**: `isGreatest_dualQuatRayleigh_univ`,
  `isLeast_dualQuatRayleigh_univ`.
- **Eigenbasis orthogonal-complement extrema & Erratum 1 (Lemma 4.3)**:
  `isGreatest_dualQuatRayleigh_orthog_prefix`, `erratum1_lemma43_empty_fin2`,
  `erratum1_lemma43_wrong_min_fin4`, `isLeast_dualQuatRayleigh_orthog_suffix`,
  `isLeast_dualQuatRayleigh_orthog_suffix_oneIndexed`.
- **Courant–Fischer minimax principle & Erratum 2 (Theorem 4.4)**:
  `minimaxRankDeficientCounterexampleA`, `minimaxRankDeficientCounterexampleB`,
  `dualQuatRayleighSet_minimaxRankDeficient`, `not_exists_extrema_minimaxRankDeficient`,
  `exists_isGreatest_and_isLeast_dualQuatRayleigh_nullspace_of_dualQuatRank_eq`,
  `isGreatest_dualQuatRayleigh_eigenbasisPrefix`, `isLeast_dualQuatRayleigh_minimax_fullRank`,
  `isLeast_dualQuatRayleigh_minimax`, `isLeast_dualQuatRayleigh_eigenbasisSuffix`,
  `isGreatest_dualQuatRayleigh_maximin_fullRank`, `isGreatest_dualQuatRayleigh_maximin`.

## Source correspondence

`main.tex` (, lines 648–737,
`arXiv:2203.03161v2`):
- Lemma 4.2 (, , , lines 648–672):
  `isGreatest_dualQuatRayleigh_univ`, `isLeast_dualQuatRayleigh_univ`.
- Lemma 4.3 (, , `\label{Lambda^{(m-k)}}`, lines 681–698):
  `isGreatest_dualQuatRayleigh_orthog_prefix`, `isLeast_dualQuatRayleigh_orthog_suffix`,
  `isLeast_dualQuatRayleigh_orthog_suffix_oneIndexed`.
- Theorem 4.4 (, , `\label{MLambda_{n-k}}`, lines 702–737):
  `exists_isGreatest_and_isLeast_dualQuatRayleigh_nullspace_of_dualQuatRank_eq`,
  `isLeast_dualQuatRayleigh_minimax_fullRank`, `isLeast_dualQuatRayleigh_minimax`,
  `isGreatest_dualQuatRayleigh_maximin_fullRank`, `isGreatest_dualQuatRayleigh_maximin`.

## Formalization Notes

1. **Lemma 4.3, equation (14) (`\label{Lambda^{(m-k)}}`, `main.tex:688–690`,
   `arXiv:2203.03161v2`)**: The orthogonality index range for $\lambda^{(m-k)}$ ($1 \le k \le m-1$)
   is written $j = k, k+1, \dots, m$ (imposing $m - k + 1$ conditions rather than $k$ conditions, in
   contrast with $C = [u_{m-k+1}, \dots, u_m]$ in Theorem 4.4 on `main.tex:711`). For $m = 2, k = 1$
   on $A = \mathrm{diag}(2, 1)$ (`erratum1_lemma43_empty_fin2`), the literal feasible set is empty;
   for $m = 4, k = 2$ on $A = \mathrm{diag}(4, 3, 2, 1)$ (`erratum1_lemma43_wrong_min_fin4`), the
   literal feasible set is nonempty with minimum $4 \ne 3 = \lambda^{(2)}$. Replacing the range with
   $j = m - k + 1, \dots, m$ yields `isLeast_dualQuatRayleigh_orthog_suffix` and
   `isLeast_dualQuatRayleigh_orthog_suffix_oneIndexed`.
2. **Theorem 4.4, equations (15)–(16) (, `\label{MLambda_{n-k}}`,
   `main.tex:702–712`, `arXiv:2203.03161v2`)**: Because $\mathbb{D}$ is non-Archimedean and not
   Dedekind complete, the inner $\max_{x \in N(B^*) \setminus [0]}$ and
   $\min_{x \in N(C^*) \setminus [0]}$ need not exist (even as a least upper bound or greatest lower
   bound) when $B$ or $C$ lacks full column `dualQuatRank`, even if $A$ and $B$ are appreciable and
   $B$ has full weak column rank (`dualQuatRayleighSet_minimaxRankDeficient`,
   `not_exists_extrema_minimaxRankDeficient` on $m = 3, k = 3$). Restricting $B$ (resp. $C$) to full
   column rank `dualQuatRank B = k - 1` (resp. `dualQuatRank C = k`) guarantees existence of both
   inner extrema (`exists_isGreatest_and_isLeast_dualQuatRayleigh_nullspace_of_dualQuatRank_eq`),
   and both the full-rank and unrestricted partial-extrema formulations hold and attain equality at
   $B = [u_1, \dots, u_{k-1}]$ and $C = [u_{m-k+1}, \dots, u_m]$.
-/

public section

open scoped Quaternion Matrix DualNumber DualNumber.Order

namespace Papers.arxiv_2203_03161

/-! ### 1. Rayleigh-quotient feasible sets -/

/-- Set of dual-number Rayleigh quotients `dualQuatRayleigh A x` as `x` ranges over appreciable
vectors in `S : Set (Fin m → ℍ[ℝ[ε]])`. -/
def dualQuatRayleighSet {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]])
    (S : Set (Fin m → ℍ[ℝ[ε]])) : Set ℝ[ε] :=
  { q | ∃ x ∈ S, IsAppreciableVec x ∧ q = dualQuatRayleigh A x }

/-- Definitional formula for `dualQuatRayleighSet`. -/
theorem dualQuatRayleighSet_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]])
    (S : Set (Fin m → ℍ[ℝ[ε]])) :
    dualQuatRayleighSet A S = { q | ∃ x ∈ S, IsAppreciableVec x ∧ q = dualQuatRayleigh A x } :=
  (rfl)

/-- Membership characterization for `dualQuatRayleighSet`. -/
@[simp, grind =] theorem mem_dualQuatRayleighSet_iff {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) (S : Set (Fin m → ℍ[ℝ[ε]])) (q : ℝ[ε]) :
    q ∈ dualQuatRayleighSet A S ↔ ∃ x ∈ S, IsAppreciableVec x ∧ q = dualQuatRayleigh A x :=
  (Iff.rfl)

private theorem dq_star_zero : star (0 : ℍ[ℝ[ε]]) = 0 := by ext <;> simp

private theorem isAppreciableVec_conjTranspose_mulVec_of_unitary {m : ℕ}
    {U : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]))
    {x : Fin m → ℍ[ℝ[ε]]} (hx : IsAppreciableVec x) :
    IsAppreciableVec (Uᴴ *ᵥ x) := by
  have hUUH : U * Uᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.2
  rw [isAppreciableVec_iff] at hx ⊢
  intro hy0; apply hx
  have h1 : dualVecSt (U *ᵥ (Uᴴ *ᵥ x)) = 0 := by rw [dualVecSt_mulVec, hy0, Matrix.mulVec_zero]
  rwa [Matrix.mulVec_mulVec, hUUH, Matrix.one_mulVec] at h1

private theorem conjTranspose_mulVec_apply_eq_star_dualQuatInner {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) (x : Fin m → ℍ[ℝ[ε]]) (j : Fin n) :
    (Bᴴ *ᵥ x) j = star (dualQuatInner (fun i ↦ B i j) x) := by
  rw [star_dualQuatInner]; rfl

private theorem dualQuatRank_eq_of_conjTranspose_mul_self {m n : ℕ}
    {B : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]} (h : Bᴴ * B = 1) : dualQuatRank B = n := by
  rw [dualQuatRank_eq_cols_iff]
  intro v hv
  calc v = (Bᴴ * B) *ᵥ v := by rw [h, Matrix.one_mulVec]
    _ = Bᴴ *ᵥ (B *ᵥ v) := (Matrix.mulVec_mulVec v Bᴴ B).symm
    _ = 0 := by rw [hv, Matrix.mulVec_zero]

/-! ### 2. Extremal eigenvalues on `ℍ[ℝ[ε]]^m \ [0]` (Lemma 4.2) -/

/-- **Lemma 4.2, maximum formula**: for a Hermitian
matrix `A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]` with `0 < m`, `hA.dualQuatEigenvalues ⟨0, hm⟩` is the
maximum of `dualQuatRayleigh A` over all appreciable vectors in `Fin m → ℍ[ℝ[ε]]`. -/
theorem isGreatest_dualQuatRayleigh_univ {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian) (hm : 0 < m) :
    IsGreatest (dualQuatRayleighSet A Set.univ) (hA.dualQuatEigenvalues ⟨0, hm⟩) := by
  obtain ⟨U, hU, hAU⟩ := hA.exists_unitary_eq_diagonal_dualQuatEigenvalues
  obtain ⟨happ, _, _, hray⟩ := dualQuatRayleigh_col_unitary_diagonal hU hAU ⟨0, hm⟩
  refine ⟨⟨fun i ↦ U i ⟨0, hm⟩, Set.mem_univ _, happ, hray.symm⟩, ?_⟩
  rintro _ ⟨x, _, hx, rfl⟩
  have hy := isAppreciableVec_conjTranspose_mulVec_of_unitary hU hx
  conv_lhs => rw [hAU]
  rw [dualQuatRayleigh_unitary_mul_mul_conjTranspose hU, dualQuatRayleigh_le_iff _ hy]
  obtain ⟨hquad, hnorm⟩ := re_dualQuatInner_diagonal_mulVec hA.dualQuatEigenvalues (Uᴴ *ᵥ x)
  rw [hquad, ← hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ DualNumber.mul_le_mul_of_nonneg_right
    (hA.dualQuatEigenvalues_antitone (show (⟨0, hm⟩ : Fin m) ≤ i from Nat.zero_le i.1))
    (DualNumber.sq_nonneg _)

/-- **Lemma 4.2, minimum formula**: for a Hermitian
matrix `A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]` with `0 < m`, `hA.dualQuatEigenvalues ⟨m - 1, _⟩` is
the minimum of `dualQuatRayleigh A` over all appreciable vectors in `Fin m → ℍ[ℝ[ε]]`. -/
theorem isLeast_dualQuatRayleigh_univ {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian) (hm : 0 < m) :
    IsLeast (dualQuatRayleighSet A Set.univ)
      (hA.dualQuatEigenvalues ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) := by
  let last : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  obtain ⟨U, hU, hAU⟩ := hA.exists_unitary_eq_diagonal_dualQuatEigenvalues
  obtain ⟨happ, _, _, hray⟩ := dualQuatRayleigh_col_unitary_diagonal hU hAU last
  refine ⟨⟨fun i ↦ U i last, Set.mem_univ _, happ, hray.symm⟩, ?_⟩
  rintro _ ⟨x, _, hx, rfl⟩
  have hy := isAppreciableVec_conjTranspose_mulVec_of_unitary hU hx
  conv_rhs => rw [hAU]
  rw [dualQuatRayleigh_unitary_mul_mul_conjTranspose hU, le_dualQuatRayleigh_iff _ hy]
  obtain ⟨hquad, hnorm⟩ := re_dualQuatInner_diagonal_mulVec hA.dualQuatEigenvalues (Uᴴ *ᵥ x)
  rw [hquad, ← hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ DualNumber.mul_le_mul_of_nonneg_right
    (hA.dualQuatEigenvalues_antitone (show i ≤ last from Nat.le_sub_one_of_lt i.2))
    (DualNumber.sq_nonneg _)

/-! ### 3. Eigenbasis orthogonal-complement extrema and Erratum 1 (Lemma 4.3) -/

/-- **Lemma 4.3, equation (13)**: in any unitary
diagonalization `A = U * diag(λ) * Uᴴ` of a Hermitian matrix `A`, `hA.dualQuatEigenvalues k` is the
maximum of `dualQuatRayleigh A` over appreciable vectors orthogonal to columns `j < k` of `U`. -/
theorem isGreatest_dualQuatRayleigh_orthog_prefix {m : ℕ}
    {A U : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian)
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]))
    (hAU : A = U * Matrix.diagonal (fun i ↦ (hA.dualQuatEigenvalues i : ℍ[ℝ[ε]])) * Uᴴ)
    (k : Fin m) :
    IsGreatest
      (dualQuatRayleighSet A { x | ∀ j : Fin m, j < k → dualQuatInner (fun i ↦ U i j) x = 0 })
      (hA.dualQuatEigenvalues k) := by
  have horth := (mem_unitary_quatDual_iff_orthonormal_cols U).mp hU
  obtain ⟨happ, _, _, hray⟩ := dualQuatRayleigh_col_unitary_diagonal hU hAU k
  refine ⟨⟨fun i ↦ U i k, fun j hjk ↦ ?_, happ, hray.symm⟩, ?_⟩
  · simpa [ne_of_lt hjk] using (isDualQuatOrthonormalTuple_iff _).mp horth j k
  · rintro _ ⟨x, hx_orth, hx, rfl⟩
    let y : Fin m → ℍ[ℝ[ε]] := Uᴴ *ᵥ x
    have hy := isAppreciableVec_conjTranspose_mulVec_of_unitary hU hx
    conv_lhs => rw [hAU]
    rw [dualQuatRayleigh_unitary_mul_mul_conjTranspose hU, dualQuatRayleigh_le_iff _ hy]
    obtain ⟨hquad, hnorm⟩ := re_dualQuatInner_diagonal_mulVec hA.dualQuatEigenvalues y
    rw [hquad, ← hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hik : i < k
    · have hyi : y i = 0 := by
        rw [show y i = (Uᴴ *ᵥ x) i from rfl, conjTranspose_mulVec_apply_eq_star_dualQuatInner,
          hx_orth i hik, dq_star_zero]
      rw [hyi, dualQuatAbs_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
    · exact DualNumber.mul_le_mul_of_nonneg_right
        (hA.dualQuatEigenvalues_antitone (le_of_not_gt hik)) (DualNumber.sq_nonneg _)

/-- **Erratum 1 counterexample (a)** (`\label{Lambda^{(m-k)}}` at `m = 2, k = 1`): on the
appreciable Hermitian matrix `A = diag(2, 1)` diagonalized by `U = 1`, the literal orthogonality
condition `j = k, ..., m` (`0 ≤ j.1`) forces `x = 0`, leaving the feasible set empty so no minimum
exists. -/
theorem erratum1_lemma43_empty_fin2 :
    let d : Fin 2 → ℝ[ε] := ![2, 1]
    let A : Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]] := Matrix.diagonal fun i ↦ (d i : ℍ[ℝ[ε]])
    let U : Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]] := 1
    let S : Set (Fin 2 → ℍ[ℝ[ε]]) :=
      { x | ∀ j : Fin 2, 0 ≤ j.1 → dualQuatInner (fun i ↦ U i j) x = 0 }
    IsAppreciableMat A ∧ A.IsHermitian ∧ U ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]]) ∧
      dualQuatRayleighSet A S = ∅ ∧ ¬ ∃ μ : ℝ[ε], IsLeast (dualQuatRayleighSet A S) μ := by
  intro d A U S
  have happA : IsAppreciableMat A := by
    rw [isAppreciableMat_iff]; intro h0
    have h2 : TrivSqZeroExt.fst (2 : ℝ[ε]) = 0 := by
      simpa [A, d] using congrArg (fun q : ℍ[ℝ] ↦ q.re) (congr_fun₂ h0 0 0)
    change (2 : ℝ) = 0 at h2; norm_num at h2
  have hempty : dualQuatRayleighSet A S = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun q ⟨x, hxS, hxapp, _⟩ ↦ ?_
    have hx0 : x = 0 := funext fun j ↦ by
      have hj := congrArg star (hxS j (Nat.zero_le j.1))
      rw [← conjTranspose_mulVec_apply_eq_star_dualQuatInner, dq_star_zero] at hj
      simpa [U] using hj
    subst hx0; exact (isAppreciableVec_iff.mp hxapp) dualVecSt_zero
  exact ⟨happA, Matrix.isHermitian_diagonal_quatDual d, Submonoid.one_mem _, hempty,
    fun ⟨_, hμ, _⟩ ↦ by simp [hempty] at hμ⟩

/-- **Erratum 1 counterexample (b)** (`\label{Lambda^{(m-k)}}` at `m = 4, k = 2`): on the
appreciable Hermitian matrix `A = diag(4, 3, 2, 1)` diagonalized by `U = 1`, the literal condition
`j = k, ..., m` (`1 ≤ j.1`) yields a nonempty feasible set whose minimum is `4`, whereas the target
eigenvalue `λ^{(m-k)} = λ^{(2)}` (`hA.dualQuatEigenvalues 1`) equals `3 ≠ 4`. -/
theorem erratum1_lemma43_wrong_min_fin4 :
    let d : Fin 4 → ℝ[ε] := ![4, 3, 2, 1]
    let A : Matrix (Fin 4) (Fin 4) ℍ[ℝ[ε]] := Matrix.diagonal fun i ↦ (d i : ℍ[ℝ[ε]])
    let hA : A.IsHermitian := Matrix.isHermitian_diagonal_quatDual d
    let U : Matrix (Fin 4) (Fin 4) ℍ[ℝ[ε]] := 1
    let S : Set (Fin 4 → ℍ[ℝ[ε]]) :=
      { x | ∀ j : Fin 4, 1 ≤ j.1 → dualQuatInner (fun i ↦ U i j) x = 0 }
    IsAppreciableMat A ∧ U ∈ unitary (Matrix (Fin 4) (Fin 4) ℍ[ℝ[ε]]) ∧
      A = U * Matrix.diagonal (fun i ↦ (hA.dualQuatEigenvalues i : ℍ[ℝ[ε]])) * Uᴴ ∧
      hA.dualQuatEigenvalues 1 = 3 ∧ IsLeast (dualQuatRayleighSet A S) 4 ∧
      ¬ IsLeast (dualQuatRayleighSet A S) (hA.dualQuatEigenvalues 1) := by
  intro d A hA U S
  have happA : IsAppreciableMat A := by
    rw [isAppreciableMat_iff]; intro h0
    have h4 : TrivSqZeroExt.fst (4 : ℝ[ε]) = 0 := by
      simpa [A, d] using congrArg (fun q : ℍ[ℝ] ↦ q.re) (congr_fun₂ h0 0 0)
    change (4 : ℝ) = 0 at h4; norm_num at h4
  have hU : U ∈ unitary (Matrix (Fin 4) (Fin 4) ℍ[ℝ[ε]]) := Submonoid.one_mem _
  have hd_anti : Antitone d := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · refine (DualNumber.lt_of_fst_lt ?_).le
      have hf2 : TrivSqZeroExt.fst (2 : ℝ[ε]) = 2 := rfl
      have hf3 : TrivSqZeroExt.fst (3 : ℝ[ε]) = 3 := rfl
      have hf4 : TrivSqZeroExt.fst (4 : ℝ[ε]) = 4 := rfl
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hlt (by decide) | norm_num [d, hf2, hf3, hf4]
  have hAU_d : A = U * Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ[ε]])) * Uᴴ := by simp [A, U]
  have hd_eq : hA.dualQuatEigenvalues = d :=
    hA.dualQuatEigenvalues_eq_of_unitary_diagonal hU hd_anti hAU_d
  have heig1 : hA.dualQuatEigenvalues 1 = 3 := by simp [hd_eq, d]
  have hleast4 : IsLeast (dualQuatRayleighSet A S) 4 := by
    obtain ⟨happ0, _, _, hray0⟩ := dualQuatRayleigh_col_unitary_diagonal hU hAU_d 0
    refine ⟨⟨fun i ↦ U i 0, fun j hj1 ↦ ?_, happ0, by simpa [d] using hray0.symm⟩, ?_⟩
    · have hj0 : j ≠ 0 := fun h ↦ by subst h; simp at hj1
      simpa [hj0] using (isDualQuatOrthonormalTuple_iff _).mp
        ((mem_unitary_quatDual_iff_orthonormal_cols U).mp hU) j 0
    · rintro _ ⟨x, hxS, hxapp, rfl⟩
      have hx_tail : ∀ j : Fin 4, 1 ≤ j.1 → x j = 0 := fun j hj ↦ by
        have h := congrArg star (hxS j hj)
        rw [← conjTranspose_mulVec_apply_eq_star_dualQuatInner, dq_star_zero] at h
        simpa [U] using h
      rw [le_dualQuatRayleigh_iff A hxapp]
      obtain ⟨hquad, hnorm⟩ := re_dualQuatInner_diagonal_mulVec d x
      change 4 * dualQuatVecNorm x ^ 2 ≤
        (dualQuatInner (Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ[ε]])) *ᵥ x) x).re
      rw [hquad, ← hnorm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      fin_cases i <;> dsimp
      · simp [d]
      · rw [hx_tail 1 (by decide), dualQuatAbs_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
      · rw [hx_tail 2 (by decide), dualQuatAbs_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
      · rw [hx_tail 3 (by decide), dualQuatAbs_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
  have hnot3 : ¬ IsLeast (dualQuatRayleighSet A S) (hA.dualQuatEigenvalues 1) := fun hleast3 ↦ by
    have hfst : (3 : ℝ) = 4 := congrArg TrivSqZeroExt.fst (heig1 ▸ hleast3.unique hleast4)
    norm_num at hfst
  exact ⟨happA, hU, hd_eq.symm ▸ hAU_d, heig1, hleast4, hnot3⟩

/-- **Lemma 4.3, equation (14) repaired** (, `\label{Lambda^{(m-k)}}`): in any
unitary diagonalization `A = U * diag(λ) * Uᴴ` of a Hermitian matrix `A`, `hA.dualQuatEigenvalues r`
is the minimum of `dualQuatRayleigh A` over appreciable vectors orthogonal to columns `r < j` of
`U`. -/
theorem isLeast_dualQuatRayleigh_orthog_suffix {m : ℕ}
    {A U : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian)
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]))
    (hAU : A = U * Matrix.diagonal (fun i ↦ (hA.dualQuatEigenvalues i : ℍ[ℝ[ε]])) * Uᴴ)
    (r : Fin m) :
    IsLeast
      (dualQuatRayleighSet A { x | ∀ j : Fin m, r < j → dualQuatInner (fun i ↦ U i j) x = 0 })
      (hA.dualQuatEigenvalues r) := by
  have horth := (mem_unitary_quatDual_iff_orthonormal_cols U).mp hU
  obtain ⟨happ, _, _, hray⟩ := dualQuatRayleigh_col_unitary_diagonal hU hAU r
  refine ⟨⟨fun i ↦ U i r, fun j hrj ↦ ?_, happ, hray.symm⟩, ?_⟩
  · simpa [ne_of_gt hrj] using (isDualQuatOrthonormalTuple_iff _).mp horth j r
  · rintro _ ⟨x, hx_orth, hx, rfl⟩
    let y : Fin m → ℍ[ℝ[ε]] := Uᴴ *ᵥ x
    have hy := isAppreciableVec_conjTranspose_mulVec_of_unitary hU hx
    conv_rhs => rw [hAU]
    rw [dualQuatRayleigh_unitary_mul_mul_conjTranspose hU, le_dualQuatRayleigh_iff _ hy]
    obtain ⟨hquad, hnorm⟩ := re_dualQuatInner_diagonal_mulVec hA.dualQuatEigenvalues y
    rw [hquad, ← hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hri : r < i
    · have hyi : y i = 0 := by
        rw [show y i = (Uᴴ *ᵥ x) i from rfl, conjTranspose_mulVec_apply_eq_star_dualQuatInner,
          hx_orth i hri, dq_star_zero]
      rw [hyi, dualQuatAbs_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
    · exact DualNumber.mul_le_mul_of_nonneg_right
        (hA.dualQuatEigenvalues_antitone (le_of_not_gt hri)) (DualNumber.sq_nonneg _)

/-- One-indexed `k` form of repaired equation (14) (`\label{Lambda^{(m-k)}}`): for `1 ≤ k` and
`k < m`, the `(m - k)`-th eigenvalue (`0`-based index `m - 1 - k`) is the minimum of
`dualQuatRayleigh A` over appreciable vectors orthogonal to columns `j` with `m - k ≤ j.1`
(i.e. `1`-indexed `j = m - k + 1, ..., m`). -/
theorem isLeast_dualQuatRayleigh_orthog_suffix_oneIndexed {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m)
    {A U : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian)
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]))
    (hAU : A = U * Matrix.diagonal (fun i ↦ (hA.dualQuatEigenvalues i : ℍ[ℝ[ε]])) * Uᴴ) :
    IsLeast
      (dualQuatRayleighSet A { x | ∀ j : Fin m, m - k ≤ j.1 → dualQuatInner (fun i ↦ U i j) x = 0 })
      (hA.dualQuatEigenvalues ⟨m - 1 - k, by omega⟩) := by
  have hset : { x : Fin m → ℍ[ℝ[ε]] |
        ∀ j : Fin m, m - k ≤ j.1 → dualQuatInner (fun i ↦ U i j) x = 0 } =
      { x | ∀ j : Fin m, (⟨m - 1 - k, by omega⟩ : Fin m) < j →
        dualQuatInner (fun i ↦ U i j) x = 0 } := by
    ext x; simp only [Set.mem_ofPred_eq, Fin.lt_def]
    exact forall_congr' fun j ↦ imp_congr_left (by omega)
  rw [hset]
  exact isLeast_dualQuatRayleigh_orthog_suffix hA hU hAU ⟨m - 1 - k, by omega⟩

/-! ### 4. Courant–Fischer minimax principle and Erratum 2 (Theorem 4.4) -/

/-- Concrete appreciable `3 × 3` Hermitian matrix `A` (`A 0 1 = A 1 0 = 1`, `0` elsewhere) for the
rank-deficient Courant–Fischer inner-extremum counterexample (Erratum 2). -/
def minimaxRankDeficientCounterexampleA : Matrix (Fin 3) (Fin 3) ℍ[ℝ[ε]] :=
  Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]]

/-- Definitional formula for `minimaxRankDeficientCounterexampleA`. -/
theorem minimaxRankDeficientCounterexampleA_def :
    minimaxRankDeficientCounterexampleA = Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]] :=
  (rfl)

/-- Concrete appreciable `3 × 2` constraint matrix `B` (`B 0 0 = ε`, `B 2 1 = 1`, `0` elsewhere)
with `dualQuatWeakRank B = 2` and `dualQuatRank B = 1` for Erratum 2. -/
def minimaxRankDeficientCounterexampleB : Matrix (Fin 3) (Fin 2) ℍ[ℝ[ε]] :=
  Matrix.of ![![((ε : ℝ[ε]) : ℍ[ℝ[ε]]), 0], ![0, 0], ![0, 1]]

/-- Definitional formula for `minimaxRankDeficientCounterexampleB`. -/
theorem minimaxRankDeficientCounterexampleB_def :
    minimaxRankDeficientCounterexampleB =
      Matrix.of ![![((ε : ℝ[ε]) : ℍ[ℝ[ε]]), 0], ![0, 0], ![0, 1]] :=
  (rfl)

/-- **Erratum 2 counterexample, Part 1**: `A = minimaxRankDeficientCounterexampleA` is appreciable
and Hermitian, `B = minimaxRankDeficientCounterexampleB` is appreciable with full weak column rank
`dualQuatWeakRank B = 2` but `dualQuatRank B = 1 < 2`, and the Rayleigh-quotient set of `A` on
appreciable vectors in `dualQuatNullspace Bᴴ` equals the entire infinitesimal line
`Set.range TrivSqZeroExt.inr`. -/
theorem dualQuatRayleighSet_minimaxRankDeficient :
    let A := minimaxRankDeficientCounterexampleA
    let B := minimaxRankDeficientCounterexampleB
    IsAppreciableMat A ∧ A.IsHermitian ∧ IsAppreciableMat B ∧
      dualQuatWeakRank B = 2 ∧ dualQuatRank B = 1 ∧
      dualQuatRayleighSet A (dualQuatNullspace Bᴴ) = Set.range TrivSqZeroExt.inr := by
  intro A B
  have happA : IsAppreciableMat A := isAppreciableMat_iff _ |>.mpr fun h0 ↦ by
    have h01 := congr_fun₂ h0 0 1; simp [A, minimaxRankDeficientCounterexampleA_def] at h01
  have hA : A.IsHermitian := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A, minimaxRankDeficientCounterexampleA_def]
  have happB : IsAppreciableMat B := isAppreciableMat_iff _ |>.mpr fun h0 ↦ by
    have h21 := congr_fun₂ h0 2 1; simp [B, minimaxRankDeficientCounterexampleB_def] at h21
  have hweakB : dualQuatWeakRank B = 2 := by
    rw [dualQuatWeakRank_eq_cols_iff]; intro y hy; rw [isInfinitesimalVec_iff]; funext j
    have hy0 := congrArg dualInf (congrFun hy 0)
    have hy2 := congrArg dualSt (congrFun hy 2)
    fin_cases j
    · simpa [B, minimaxRankDeficientCounterexampleB_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using hy0
    · simpa [B, minimaxRankDeficientCounterexampleB_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using hy2
  have hrankB : dualQuatRank B = 1 := by
    have hle2 : dualQuatRank B ≤ 2 := by simpa using dualQuatRank_le_min B
    have hne2 : dualQuatRank B ≠ 2 := by
      rw [ne_eq, dualQuatRank_eq_cols_iff (A := B)]; push Not
      refine ⟨![((ε : ℝ[ε]) : ℍ[ℝ[ε]]), 0], funext fun i ↦ ?_, fun h0 ↦ ?_⟩
      · fin_cases i <;> simp [B, minimaxRankDeficientCounterexampleB_def, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, ← Quaternion.coe_mul]
      · have h00 := congrArg (fun q ↦ q.re.snd) (congrFun h0 0); simp at h00
    have hge1 : 1 ≤ dualQuatRank B := by
      classical
      rw [dualQuatRank_def]
      have hmem : ({1} : Finset (Fin 2)) ∈ Finset.univ.filter (fun s : Finset (Fin 2) ↦
          IsDualQuatRightLinIndep (fun k i ↦ B i (s.orderEmbOfFin rfl k))) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [isDualQuatRightLinIndep_iff_quatRightLinIndep_dualVecSt, isQuatRightLinIndep_def]
        intro c hc k; fin_cases k
        have h2 := congrFun hc 2
        have hidx : ({1} : Finset (Fin 2)).orderEmbOfFin rfl ⟨0, by simp⟩ = 1 :=
          Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem ({1} : Finset (Fin 2)) rfl ⟨0, by simp⟩)
        rw [Finset.sum_eq_single ⟨0, by simp⟩
          (fun j _ hj ↦ (hj (Fin.ext (by
            have hj2 : j.1 < 1 := j.2.trans_eq (Finset.card_singleton 1)
            dsimp; omega))).elim)
          (fun hm ↦ (hm (Finset.mem_univ _)).elim)] at h2
        simpa [hidx, B, minimaxRankDeficientCounterexampleB_def] using h2
      simpa using Finset.le_sup (f := Finset.card) hmem
    omega
  have hnull : ∀ x : Fin 3 → ℍ[ℝ[ε]], x ∈ dualQuatNullspace Bᴴ ↔ dualSt (x 0) = 0 ∧ x 2 = 0 := by
    intro x; rw [mem_dualQuatNullspace_iff]
    refine ⟨fun hx ↦ ⟨?_, ?_⟩, fun ⟨hx0, hx2⟩ ↦ funext fun j ↦ ?_⟩
    · simpa [B, minimaxRankDeficientCounterexampleB_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, dq_star_zero] using congrArg dualInf (congrFun hx 0)
    · simpa [B, minimaxRankDeficientCounterexampleB_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, dq_star_zero] using congrFun hx 1
    · fin_cases j
      · apply ext_dual
        · simp [B, minimaxRankDeficientCounterexampleB_def, Matrix.mulVec,
            dotProduct, Fin.sum_univ_three]
        · simp [B, minimaxRankDeficientCounterexampleB_def, Matrix.mulVec,
            dotProduct, Fin.sum_univ_three, hx0]
      · simp [B, minimaxRankDeficientCounterexampleB_def, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, hx2]
  have hset : dualQuatRayleighSet A (dualQuatNullspace Bᴴ) = Set.range TrivSqZeroExt.inr := by
    ext q; simp only [mem_dualQuatRayleighSet_iff, Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hxnull, _, rfl⟩
      obtain ⟨hx0, hx2⟩ := (hnull x).mp hxnull
      have hre_fst : (dualQuatInner (A *ᵥ x) x).re.fst = 0 := by
        rw [fst_re_eq_re_dualSt, dualSt_dualQuatInner, dualVecSt_mulVec]
        simp [quatVecInner_def, dotProduct, Fin.sum_univ_three, A,
          minimaxRankDeficientCounterexampleA_def, Matrix.mulVec, hx0, hx2]
      refine ⟨(dualQuatRayleigh A x).snd, TrivSqZeroExt.ext ?_ rfl⟩
      rw [TrivSqZeroExt.fst_inr, dualQuatRayleigh_def, TrivSqZeroExt.fst_mul, hre_fst, mul_zero]
    · rintro ⟨t, rfl⟩
      let x : Fin 3 → ℍ[ℝ[ε]] := ![(t / 2 : ℝ) • ((ε : ℝ[ε]) : ℍ[ℝ[ε]]), 1, 0]
      have hxapp : IsAppreciableVec x := isAppreciableVec_iff.mpr fun h0 ↦ by
        have h1 := congrFun h0 1; simp [x] at h1
      have hnorm1 : dualQuatVecNorm x ^ 2 = 1 := by
        rw [sq_dualQuatVecNorm_eq_re_dualQuatInner, dualQuatInner_eq_sum, Fin.sum_univ_three]
        have hx0_sq : star (x 0) * x 0 = 0 := by apply ext_dual <;> simp [x]
        have hx2_sq : star (x 2) * x 2 = 0 := by apply ext_dual <;> simp [x]
        rw [hx0_sq, hx2_sq]; simp [x]
      have hquad : (dualQuatInner (A *ᵥ x) x).re = TrivSqZeroExt.inr t := by
        have hAx : A *ᵥ x = ![1, x 0, 0] := funext fun i ↦ by
          fin_cases i <;> simp [A, minimaxRankDeficientCounterexampleA_def, x, Matrix.mulVec,
            dotProduct, Fin.sum_univ_three]
        have ht : (t / 2 : ℝ) + t / 2 = t := by ring
        have hsum : star (x 0) * 1 + star (1 : ℍ[ℝ[ε]]) * x 0 + star (x 2) * 0 =
            ((TrivSqZeroExt.inr t : ℝ[ε]) : ℍ[ℝ[ε]]) := by
          apply ext_dual
          · simp [x]
          · simp [x, ← add_smul, ht]
        rw [hAx, dualQuatInner_eq_sum, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        rw [show star (x 1) * x 0 = star (1 : ℍ[ℝ[ε]]) * x 0 by simp [x], hsum, Quaternion.re_coe]
      refine ⟨x, (hnull x).mpr (by simp [x]), hxapp, ?_⟩
      rw [dualQuatRayleigh_def, hnorm1, Ring.inverse_one, one_mul, hquad]
  exact ⟨happA, hA, happB, hweakB, hrankB, hset⟩

/-- **Erratum 2 counterexample, Part 2**: for `A = minimaxRankDeficientCounterexampleA` and
`B = minimaxRankDeficientCounterexampleB`, the feasible Rayleigh-quotient set
`dualQuatRayleighSet A (dualQuatNullspace Bᴴ)` has neither a greatest element, a least upper bound,
a least element, nor a greatest lower bound in `ℝ[ε]`. -/
theorem not_exists_extrema_minimaxRankDeficient :
    let S := dualQuatRayleighSet minimaxRankDeficientCounterexampleA
      (dualQuatNullspace minimaxRankDeficientCounterexampleBᴴ)
    (¬ ∃ μ : ℝ[ε], IsGreatest S μ) ∧ (¬ ∃ μ : ℝ[ε], IsLUB S μ) ∧
      (¬ ∃ ν : ℝ[ε], IsLeast S ν) ∧ (¬ ∃ ν : ℝ[ε], IsGLB S ν) := by
  intro S
  have hS : S = Set.range TrivSqZeroExt.inr := dualQuatRayleighSet_minimaxRankDeficient.2.2.2.2.2
  rw [hS]
  refine ⟨DualNumber.not_exists_isGreatest_range_inr, DualNumber.not_exists_isLUB_range_inr,
    ?_, ?_⟩
  · rintro ⟨_, ⟨⟨t, rfl⟩, hlb⟩⟩
    have hle : TrivSqZeroExt.inr t ≤ (TrivSqZeroExt.inr (t - 1) : ℝ[ε]) := hlb ⟨t - 1, rfl⟩
    rw [DualNumber.inr_le_inr_iff] at hle; linarith
  · rintro ⟨ν, hlb, hglb⟩
    have hν0 : ν.fst ≤ 0 := DualNumber.fst_mono (hlb ⟨0, rfl⟩)
    rcases lt_or_eq_of_le hν0 with hlt | heq
    · have hub_half : TrivSqZeroExt.inl (ν.fst / 2) ∈
          lowerBounds (Set.range (TrivSqZeroExt.inr : ℝ → ℝ[ε])) := by
        rintro _ ⟨t, rfl⟩
        exact (DualNumber.lt_of_fst_lt (show ν.fst / 2 < 0 by linarith)).le
      have hle : ν.fst / 2 ≤ ν.fst := DualNumber.fst_mono (hglb hub_half)
      linarith
    · have hle : ν ≤ TrivSqZeroExt.inr (ν.snd - 1) := hlb ⟨ν.snd - 1, rfl⟩
      rw [DualNumber.le_def, heq] at hle
      rcases hle with h | ⟨_, h⟩
      · exact absurd h (by simp)
      · linarith [show ν.snd ≤ ν.snd - 1 by simpa using h]

/-- **Inner extrema existence for full-column-rank constraint matrices**: if `A` is Hermitian,
`r < m`, and `B : Matrix (Fin m) (Fin r) ℍ[ℝ[ε]]` has full column rank `dualQuatRank B = r`, then
`dualQuatRayleighSet A (dualQuatNullspace Bᴴ)` possesses both a greatest element and a least
element in `ℝ[ε]`. -/
theorem exists_isGreatest_and_isLeast_dualQuatRayleigh_nullspace_of_dualQuatRank_eq {m r : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian) (hr : r < m)
    {B : Matrix (Fin m) (Fin r) ℍ[ℝ[ε]]} (hB : dualQuatRank B = r) :
    (∃ μ : ℝ[ε], IsGreatest (dualQuatRayleighSet A (dualQuatNullspace Bᴴ)) μ) ∧
      (∃ ν : ℝ[ε], IsLeast (dualQuatRayleighSet A (dualQuatNullspace Bᴴ)) ν) := by
  obtain ⟨W, V, hW, hV, hB_svd⟩ := Matrix.exists_unitary_eq_rectDiagonal_dualQuatSingularValue B
  let σ : Fin (min m r) → ℝ[ε] := B.dualQuatSingularValue
  have hσ_app : ∀ j : Fin (min m r), IsAppreciable (σ j : ℍ[ℝ[ε]]) := fun j ↦ by
    rw [isAppreciable_iff, dualSt_coe_dualNumber]; intro h0
    have hfst0 : (σ j).fst = 0 := by simpa using congrArg QuaternionAlgebra.re h0
    have hinj := isQuatRightLinIndep_cols_iff_mulVec_eq_zero.mp
      (isQuatRightLinIndep_cols_iff_divRingRank_eq.mpr
        ((dualQuatRank_eq_divRingRank_quatDualFst B).symm.trans hB))
    let j' : Fin r := ⟨j.1, (Nat.lt_min.mp j.2).2⟩
    have hV₀ := (Matrix.mem_unitary_quatDual_iff V).mp hV |>.1
    have hV₀H : V.quatDualFstᴴ * V.quatDualFst = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using hV₀.1
    let v₀ : Fin r → ℍ[ℝ] := V.quatDualFst *ᵥ Pi.single j' 1
    have hBv₀ : B.quatDualFst *ᵥ v₀ = 0 := by
      have hBfst := congrArg Matrix.quatDualFst hB_svd
      rw [Matrix.quatDualFst_mul, Matrix.quatDualFst_mul, Matrix.quatDualFst_conjTranspose,
        Matrix.quatDualFst_rectDiagonal] at hBfst
      rw [hBfst, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec _ V.quatDualFstᴴ V.quatDualFst, hV₀H, Matrix.one_mulVec]
      have hrect0 : Matrix.rectDiagonal m r (fun i ↦ ((σ i).fst : ℍ[ℝ])) *ᵥ
          Pi.single j' (1 : ℍ[ℝ]) = 0 := funext fun i ↦ by
        simp only [Matrix.mulVec, dotProduct, Matrix.rectDiagonal_def, Matrix.of_apply,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, Pi.zero_apply]
        split_ifs with h
        · simp [show (⟨i.1, h.2⟩ : Fin (min m r)) = j from Fin.ext h.1, hfst0]
        · rfl
      rw [hrect0, Matrix.mulVec_zero]
    have h1 : (V.quatDualFstᴴ *ᵥ v₀) j' = 0 := by rw [hinj v₀ hBv₀, Matrix.mulVec_zero]; rfl
    rw [Matrix.mulVec_mulVec, hV₀H, Matrix.one_mulVec, Pi.single_eq_same] at h1
    exact one_ne_zero h1
  have hWWH : W * Wᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using hW.2
  have hWHW : Wᴴ * W = 1 := by simpa [Matrix.star_eq_conjTranspose] using hW.1
  have hVHV : Vᴴ * V = 1 := by simpa [Matrix.star_eq_conjTranspose] using hV.1
  have hnull_iff : ∀ x : Fin m → ℍ[ℝ[ε]],
      x ∈ dualQuatNullspace Bᴴ ↔ ∀ k : Fin r, (Wᴴ *ᵥ x) ⟨k.1, lt_trans k.2 hr⟩ = 0 := by
    intro x; rw [mem_dualQuatNullspace_iff, hB_svd]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.rectDiagonal_quatDual_conjTranspose, Matrix.mul_assoc]
    refine ⟨fun hx k ↦ ?_, fun hx ↦ ?_⟩
    · have h1 := congrArg (Vᴴ *ᵥ ·) hx
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ Vᴴ V, hVHV, Matrix.one_mulVec,
        Matrix.mulVec_zero, ← Matrix.mulVec_mulVec] at h1
      have hk := congrFun h1 k
      have hk_min : k.1 < min m r := lt_min (lt_trans k.2 hr) k.2
      rw [Pi.zero_apply, Matrix.mulVec, dotProduct,
        Finset.sum_eq_single (⟨k.1, lt_trans k.2 hr⟩ : Fin m)
          (fun i _ hi ↦ by
            rw [Matrix.rectDiagonal_apply_ne r m _ (fun e ↦ hi (Fin.ext e.symm)), zero_mul])
          (fun hm ↦ (hm (Finset.mem_univ _)).elim),
        Matrix.rectDiagonal_apply_same r m _ k ⟨k.1, lt_trans k.2 hr⟩ rfl hk_min] at hk
      have hmul := congrArg (Ring.inverse (σ ⟨k.1, hk_min⟩ : ℍ[ℝ[ε]]) * ·) hk
      rwa [← mul_assoc, ringInverse_mul_dualQuat_of_isAppreciable (hσ_app ⟨k.1, hk_min⟩),
        one_mul, mul_zero] at hmul
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      suffices hrect : Matrix.rectDiagonal r m (fun j ↦ (σ j : ℍ[ℝ[ε]])) *ᵥ (Wᴴ *ᵥ x) = 0 by
        rw [hrect, Matrix.mulVec_zero]
      funext k; rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hki : k.1 = i.1
      · rw [show i = ⟨k.1, lt_trans k.2 hr⟩ from Fin.ext hki.symm, hx k, mul_zero]
      · rw [Matrix.rectDiagonal_apply_ne r m _ hki, zero_mul]
  let W₂ : Matrix (Fin m) (Fin (m - r)) ℍ[ℝ[ε]] := Matrix.of fun i j ↦ W i ⟨r + j.1, by omega⟩
  have hWH_W₂ : ∀ (i : Fin m) (z : Fin (m - r) → ℍ[ℝ[ε]]),
      (Wᴴ *ᵥ (W₂ *ᵥ z)) i = if hi : r ≤ i.1 then z ⟨i.1 - r, by omega⟩ else 0 := fun i z ↦ by
    rw [Matrix.mulVec_mulVec]
    have hrow : ∀ j : Fin (m - r), (Wᴴ * W₂) i j =
        (1 : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) i ⟨r + j.1, by omega⟩ := fun j ↦ by rw [← hWHW]; rfl
    simp only [Matrix.mulVec, dotProduct, hrow, Matrix.one_apply, Fin.ext_iff, ite_mul, one_mul,
      zero_mul]
    split_ifs with hi
    · rw [Finset.sum_eq_single (⟨i.1 - r, by omega⟩ : Fin (m - r))
        (fun j _ hj ↦ ite_eq_right (by intro heq; apply hj; ext; dsimp at heq ⊢; omega))
        (fun hm ↦ (hm (Finset.mem_univ _)).elim), ite_eq_left (by dsimp; omega)]
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
  have hW₂H_W₂ : W₂ᴴ * W₂ = 1 := Matrix.ext fun j₁ j₂ ↦ by
    change (Wᴴ * W) ⟨r + j₁.1, by omega⟩ ⟨r + j₂.1, by omega⟩ = _
    rw [hWHW]; simp [Matrix.one_apply, Fin.ext_iff]
  have hnorm_W₂ : ∀ z : Fin (m - r) → ℍ[ℝ[ε]],
      dualQuatVecNorm (W₂ *ᵥ z) ^ 2 = dualQuatVecNorm z ^ 2 := fun z ↦ by
    rw [sq_dualQuatVecNorm_eq_re_dualQuatInner, sq_dualQuatVecNorm_eq_re_dualQuatInner,
      dualQuatInner_mulVec, Matrix.mulVec_mulVec, hW₂H_W₂, Matrix.one_mulVec]
  have hray_W₂ : ∀ z : Fin (m - r) → ℍ[ℝ[ε]],
      dualQuatRayleigh A (W₂ *ᵥ z) = dualQuatRayleigh (W₂ᴴ * A * W₂) z := fun z ↦ by
    rw [dualQuatRayleigh_def, dualQuatRayleigh_def, hnorm_W₂]; congr 2; symm
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dualQuatInner_mulVec W₂ᴴ,
      Matrix.conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec]
  have happ_W₂ : ∀ z : Fin (m - r) → ℍ[ℝ[ε]],
      IsAppreciableVec (W₂ *ᵥ z) ↔ IsAppreciableVec z := fun z ↦ by
    rw [isAppreciableVec_iff, isAppreciableVec_iff]
    refine ⟨fun hz h0 ↦ hz (by rw [dualVecSt_mulVec, h0, Matrix.mulVec_zero]), fun hz h0 ↦ hz ?_⟩
    have h1 : dualVecSt (W₂ᴴ *ᵥ (W₂ *ᵥ z)) = 0 := by rw [dualVecSt_mulVec, h0, Matrix.mulVec_zero]
    rwa [Matrix.mulVec_mulVec, hW₂H_W₂, Matrix.one_mulVec] at h1
  have hset_eq : dualQuatRayleighSet A (dualQuatNullspace Bᴴ) =
      dualQuatRayleighSet (W₂ᴴ * A * W₂) Set.univ := by
    ext q; simp only [mem_dualQuatRayleighSet_iff, Set.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hxnull, hxapp, rfl⟩
      have hx_pre := (hnull_iff x).mp hxnull
      let z : Fin (m - r) → ℍ[ℝ[ε]] := fun j ↦ (Wᴴ *ᵥ x) ⟨r + j.1, by omega⟩
      have hx_eq : W₂ *ᵥ z = x := by
        have hWH_eq : Wᴴ *ᵥ (W₂ *ᵥ z) = Wᴴ *ᵥ x := funext fun i ↦ by
          rw [hWH_W₂]; split_ifs with hi
          · exact congrArg (Wᴴ *ᵥ x) (Fin.ext (by dsimp; omega))
          · exact (hx_pre ⟨i.1, not_le.mp hi⟩).symm
        calc W₂ *ᵥ z = (W * Wᴴ) *ᵥ (W₂ *ᵥ z) := by rw [hWWH, Matrix.one_mulVec]
          _ = W *ᵥ (Wᴴ *ᵥ (W₂ *ᵥ z)) := (Matrix.mulVec_mulVec _ W Wᴴ).symm
          _ = W *ᵥ (Wᴴ *ᵥ x) := by rw [hWH_eq]
          _ = x := by rw [Matrix.mulVec_mulVec, hWWH, Matrix.one_mulVec]
      exact ⟨z, (happ_W₂ z).mp (hx_eq ▸ hxapp), by rw [← hx_eq, hray_W₂]⟩
    · rintro ⟨z, hzapp, rfl⟩
      refine ⟨W₂ *ᵥ z, (hnull_iff _).mpr fun k ↦ ?_, (happ_W₂ z).mpr hzapp, (hray_W₂ z).symm⟩
      rw [hWH_W₂, dite_eq_right (not_le_of_gt k.2)]
  have hA₂ : (W₂ᴴ * A * W₂).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  rw [hset_eq]
  exact ⟨⟨_, isGreatest_dualQuatRayleigh_univ hA₂ (Nat.sub_pos_of_lt hr)⟩,
    ⟨_, isLeast_dualQuatRayleigh_univ hA₂ (Nat.sub_pos_of_lt hr)⟩⟩

/-- Explicit attainment in Theorem 4.4 at `B = [u_1, ..., u_{k-1}]`: for
any unitary diagonalization `A = U * diag(λ) * Uᴴ` and `k : Fin m`, the prefix submatrix `B` of the
first `k.1` columns of `U` has `dualQuatRank B = k.1` and attains maximum `hA.dualQuatEigenvalues k`
on `dualQuatNullspace Bᴴ`. -/
theorem isGreatest_dualQuatRayleigh_eigenbasisPrefix {m : ℕ}
    {A U : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian)
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]))
    (hAU : A = U * Matrix.diagonal (fun i ↦ (hA.dualQuatEigenvalues i : ℍ[ℝ[ε]])) * Uᴴ)
    (k : Fin m) :
    let B : Matrix (Fin m) (Fin k.1) ℍ[ℝ[ε]] :=
      Matrix.of fun i j ↦ U i ⟨j.1, lt_trans j.2 k.2⟩
    dualQuatRank B = k.1 ∧
      IsGreatest (dualQuatRayleighSet A (dualQuatNullspace Bᴴ)) (hA.dualQuatEigenvalues k) := by
  intro B
  have hUHU : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.1
  have hBHB : Bᴴ * B = 1 := Matrix.ext fun j₁ j₂ ↦ by
    change (Uᴴ * U) ⟨j₁.1, lt_trans j₁.2 k.2⟩ ⟨j₂.1, lt_trans j₂.2 k.2⟩ = _
    rw [hUHU]; simp [Matrix.one_apply, Fin.ext_iff]
  have hnull_eq : dualQuatNullspace Bᴴ =
      { x | ∀ j : Fin m, j < k → dualQuatInner (fun i ↦ U i j) x = 0 } := by
    ext x; rw [mem_dualQuatNullspace_iff, Set.mem_ofPred_eq]
    refine ⟨fun hx j hjk ↦ ?_, fun hx ↦ funext fun j ↦ ?_⟩
    · have hj := congrArg star (congrFun hx ⟨j.1, hjk⟩)
      rw [conjTranspose_mulVec_apply_eq_star_dualQuatInner B x ⟨j.1, hjk⟩, Pi.zero_apply,
        star_star, dq_star_zero] at hj
      simpa [B] using hj
    · rw [Pi.zero_apply, conjTranspose_mulVec_apply_eq_star_dualQuatInner]
      simp [B, hx ⟨j.1, lt_trans j.2 k.2⟩ j.2]
  rw [hnull_eq]
  exact ⟨dualQuatRank_eq_of_conjTranspose_mul_self hBHB,
    isGreatest_dualQuatRayleigh_orthog_prefix hA hU hAU k⟩

/-- **Theorem 4.4, full-rank Courant–Fischer minimax**:
for any Hermitian `A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]` and `k : Fin m`, `hA.dualQuatEigenvalues k`
is the minimum over full-column-rank `B : Matrix (Fin m) (Fin k.1) ℍ[ℝ[ε]]` (`dualQuatRank B = k.1`)
of the maximum of `dualQuatRayleigh A` on `dualQuatNullspace Bᴴ`. -/
theorem isLeast_dualQuatRayleigh_minimax_fullRank {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian) (k : Fin m) :
    IsLeast { μ : ℝ[ε] | ∃ B : Matrix (Fin m) (Fin k.1) ℍ[ℝ[ε]],
      dualQuatRank B = k.1 ∧ IsGreatest (dualQuatRayleighSet A (dualQuatNullspace Bᴴ)) μ }
      (hA.dualQuatEigenvalues k) := by
  obtain ⟨U, hU, hAU⟩ := hA.exists_unitary_eq_diagonal_dualQuatEigenvalues
  refine ⟨⟨_, isGreatest_dualQuatRayleigh_eigenbasisPrefix hA hU hAU k⟩, ?_⟩
  rintro μ ⟨B, _, _, hμ_ub⟩
  obtain ⟨x, hxnull, hxapp, hle⟩ := exists_mem_nullspace_conjTranspose_le_dualQuatRayleigh hA k B
  exact hle.trans (hμ_ub ⟨x, hxnull, hxapp, rfl⟩)

/-- **Theorem 4.4, unrestricted partial-extrema minimax**:
`hA.dualQuatEigenvalues k` is also the minimum over all `B : Matrix (Fin m) (Fin k.1) ℍ[ℝ[ε]]` for
which `dualQuatRayleighSet A (dualQuatNullspace Bᴴ)` admits a greatest element. -/
theorem isLeast_dualQuatRayleigh_minimax {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian) (k : Fin m) :
    IsLeast { μ : ℝ[ε] | ∃ B : Matrix (Fin m) (Fin k.1) ℍ[ℝ[ε]],
      IsGreatest (dualQuatRayleighSet A (dualQuatNullspace Bᴴ)) μ }
      (hA.dualQuatEigenvalues k) := by
  obtain ⟨U, hU, hAU⟩ := hA.exists_unitary_eq_diagonal_dualQuatEigenvalues
  refine ⟨⟨_, (isGreatest_dualQuatRayleigh_eigenbasisPrefix hA hU hAU k).2⟩, ?_⟩
  rintro μ ⟨B, _, hμ_ub⟩
  obtain ⟨x, hxnull, hxapp, hle⟩ := exists_mem_nullspace_conjTranspose_le_dualQuatRayleigh hA k B
  exact hle.trans (hμ_ub ⟨x, hxnull, hxapp, rfl⟩)

/-- Explicit attainment in Theorem 4.4 (`\label{MLambda_{n-k}}`) at `C = [u_{m-k+1}, ..., u_m]`:
for any unitary diagonalization `A = U * diag(λ) * Uᴴ` and `r : Fin m`, the suffix submatrix `C` of
the last `m - 1 - r.1` columns of `U` has `dualQuatRank C = m - 1 - r.1` and attains minimum
`hA.dualQuatEigenvalues r` on `dualQuatNullspace Cᴴ`. -/
theorem isLeast_dualQuatRayleigh_eigenbasisSuffix {m : ℕ}
    {A U : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian)
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]))
    (hAU : A = U * Matrix.diagonal (fun i ↦ (hA.dualQuatEigenvalues i : ℍ[ℝ[ε]])) * Uᴴ)
    (r : Fin m) :
    let C : Matrix (Fin m) (Fin (m - 1 - r.1)) ℍ[ℝ[ε]] :=
      Matrix.of fun i j ↦ U i ⟨r.1 + 1 + j.1, by omega⟩
    dualQuatRank C = m - 1 - r.1 ∧
      IsLeast (dualQuatRayleighSet A (dualQuatNullspace Cᴴ)) (hA.dualQuatEigenvalues r) := by
  intro C
  have hUHU : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.1
  have hCHC : Cᴴ * C = 1 := Matrix.ext fun j₁ j₂ ↦ by
    change (Uᴴ * U) ⟨r.1 + 1 + j₁.1, by omega⟩ ⟨r.1 + 1 + j₂.1, by omega⟩ = _
    rw [hUHU]; simp [Matrix.one_apply, Fin.ext_iff]
  have hnull_eq : dualQuatNullspace Cᴴ =
      { x | ∀ j : Fin m, r < j → dualQuatInner (fun i ↦ U i j) x = 0 } := by
    ext x; rw [mem_dualQuatNullspace_iff, Set.mem_ofPred_eq]
    refine ⟨fun hx j hrj ↦ ?_, fun hx ↦ funext fun j ↦ ?_⟩
    · let idx : Fin (m - 1 - r.1) := ⟨j.1 - r.1 - 1, by omega⟩
      have hj := congrArg star (congrFun hx idx)
      rw [conjTranspose_mulVec_apply_eq_star_dualQuatInner C x idx, Pi.zero_apply,
        star_star, dq_star_zero] at hj
      have hfin : (⟨r.1 + 1 + idx.1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp [idx]; omega)
      simpa [C, hfin] using hj
    · rw [Pi.zero_apply, conjTranspose_mulVec_apply_eq_star_dualQuatInner]
      have hrj : r < (⟨r.1 + 1 + j.1, by omega⟩ : Fin m) := by rw [Fin.lt_def]; dsimp; omega
      simp [C, hx _ hrj]
  rw [hnull_eq]
  exact ⟨dualQuatRank_eq_of_conjTranspose_mul_self hCHC,
    isLeast_dualQuatRayleigh_orthog_suffix hA hU hAU r⟩

/-- **Theorem 4.4, full-rank Courant–Fischer maximin** (, `\label{MLambda_{n-k}}`):
for any Hermitian `A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]` and `r : Fin m`, `hA.dualQuatEigenvalues r`
is the maximum over full-column-rank `C : Matrix (Fin m) (Fin (m - 1 - r.1)) ℍ[ℝ[ε]]`
(`dualQuatRank C = m - 1 - r.1`) of the minimum of `dualQuatRayleigh A` on `dualQuatNullspace Cᴴ`.
-/
theorem isGreatest_dualQuatRayleigh_maximin_fullRank {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian) (r : Fin m) :
    IsGreatest { ν : ℝ[ε] | ∃ C : Matrix (Fin m) (Fin (m - 1 - r.1)) ℍ[ℝ[ε]],
      dualQuatRank C = m - 1 - r.1 ∧ IsLeast (dualQuatRayleighSet A (dualQuatNullspace Cᴴ)) ν }
      (hA.dualQuatEigenvalues r) := by
  obtain ⟨U, hU, hAU⟩ := hA.exists_unitary_eq_diagonal_dualQuatEigenvalues
  refine ⟨⟨_, isLeast_dualQuatRayleigh_eigenbasisSuffix hA hU hAU r⟩, ?_⟩
  rintro ν ⟨C, _, _, hν_lb⟩
  obtain ⟨x, hxnull, hxapp, hge⟩ := exists_mem_nullspace_conjTranspose_ge_dualQuatRayleigh hA r C
  exact (hν_lb ⟨x, hxnull, hxapp, rfl⟩).trans hge

/-- **Theorem 4.4, unrestricted partial-extrema maximin** (,
`\label{MLambda_{n-k}}`): `hA.dualQuatEigenvalues r` is also the maximum over all
`C : Matrix (Fin m) (Fin (m - 1 - r.1)) ℍ[ℝ[ε]]` for which
`dualQuatRayleighSet A (dualQuatNullspace Cᴴ)` admits a least element. -/
theorem isGreatest_dualQuatRayleigh_maximin {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian) (r : Fin m) :
    IsGreatest { ν : ℝ[ε] | ∃ C : Matrix (Fin m) (Fin (m - 1 - r.1)) ℍ[ℝ[ε]],
      IsLeast (dualQuatRayleighSet A (dualQuatNullspace Cᴴ)) ν }
      (hA.dualQuatEigenvalues r) := by
  obtain ⟨U, hU, hAU⟩ := hA.exists_unitary_eq_diagonal_dualQuatEigenvalues
  refine ⟨⟨_, (isLeast_dualQuatRayleigh_eigenbasisSuffix hA hU hAU r).2⟩, ?_⟩
  rintro ν ⟨C, _, hν_lb⟩
  obtain ⟨x, hxnull, hxapp, hge⟩ := exists_mem_nullspace_conjTranspose_ge_dualQuatRayleigh hA r C
  exact (hν_lb ⟨x, hxnull, hxapp, rfl⟩).trans hge

end Papers.arxiv_2203_03161

