module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Cipolla, S. Pozza, M. Redivo-Zaglia, N.
   Van Buggenhout, "A Lanczos-type procedure for tensors", arXiv:2206.03730 (v1),
   https://arxiv.org/abs/2206.03730. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2206_03730.LanczosProcess

/-!
# Matching Moment Property and Block-Polynomial Interpretation of Tensor Lanczos

This file formalizes the matching moment property for the non-Hermitian tensor Lanczos process with
general invertible slice-matrix rescaling (Section 3.3 of `arXiv:2206.03730v1`) and the
sesquilinear block-form and biorthonormal matrix-polynomial framework of Appendix A.2, together
with statement repairs and genuine-carrier counterexamples under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_03730.unitHyperVec`, `Papers.arxiv_2206_03730.lanczos_matching_moment`:
  coordinate unit hypervectors and the matching moment property for general invertible `γ`.
* `Papers.arxiv_2206_03730.IsSesquilinearBlockForm`,
  `Papers.arxiv_2206_03730.IsShiftInvariantBlockForm`,
  `Papers.arxiv_2206_03730.blockFormMoment`, `Papers.arxiv_2206_03730.IsBiorthonormalPolyPair`:
  shift-invariant sesquilinear block forms, moments, uniqueness, and biorthonormal pairs.
* `Papers.arxiv_2206_03730.polyLanczosP`, `Papers.arxiv_2206_03730.polyLanczosQ`,
  `Papers.arxiv_2206_03730.polyLanczosAlpha`, `Papers.arxiv_2206_03730.polyLanczosBeta`,
  `Papers.arxiv_2206_03730.polyLanczos_isBiorthonormalPolyPair`: constructive polynomial Lanczos
  recurrence and biorthonormality.
* `Papers.arxiv_2206_03730.tensorBlockForm`, `Papers.arxiv_2206_03730.jacobiBlockForm`,
  `Papers.arxiv_2206_03730.unitHyperVec_eq_polyTensorEval_jacobiTensor`,
  `Papers.arxiv_2206_03730.jacobiBlockForm_isBiorthonormalPolyPair`,
  `Papers.arxiv_2206_03730.jacobiBlockForm_index_n_counterexample`: tensor/Jacobi block forms,
  unrescaled bridge, coordinate basis evaluation, `< n` biorthonormality, and `n` counterexample.
* `Papers.arxiv_2206_03730.moments_eq_of_isBiorthonormalPolyPair`,
  `Papers.arxiv_2206_03730.lanczos_matching_moment_via_polynomials`,
  `Papers.arxiv_2206_03730.lemma3_top_odd_moment_counterexample`: shared-polynomial moment
  matching, polynomial proof of unrescaled matching moments, and top-odd-moment counterexample.

## Source correspondence

* Section 3.3 (`thm:mmp`, lines 449–456 in `arXiv:2206.03730v1`): `unitHyperVec`,
  `jacobiTensor_pow_unitHyperVec_eq_zero_of_lt`, `unitHyperVec_jacobiTensor_pow_eq_zero_of_lt`,
  `lanczos_pow_vecToHyperVec_eq`, `lanczos_dualVecToHyperVec_pow_eq`, `lanczos_matching_moment`.
* Appendix A.2 (`appendix:mmp`, `eq:bfor:prop`, `eq:p:orth:cond`, `eq:p:rec`, `eq:p:coeff`,
  `lemma:op:basis`, `eq:lem:op:basis:Ei`, lines 1130–1278 in `arXiv:2206.03730v1`):
  `IsSesquilinearBlockForm`, `IsShiftInvariantBlockForm`, `blockFormMoment`,
  `blockForm_eq_sum_moments`, `eq_of_moments_eq`, `IsBiorthonormalPolyPair`, `polyLanczosP`,
  `polyLanczosQ`, `polyLanczosAlpha`, `polyLanczosBeta`, `polyLanczos_isBiorthonormalPolyPair`,
  `tensorBlockForm`, `jacobiBlockForm`, `unitHyperVec_eq_polyTensorEval_jacobiTensor`,
  `jacobiBlockForm_isBiorthonormalPolyPair`, `moments_eq_of_isBiorthonormalPolyPair`,
  `lanczos_matching_moment_via_polynomials`.

## Formalization Notes

* In Appendix A.2 (`lemma:op:basis`, lines 1217–1221 of `arXiv:2206.03730v1`), biorthonormality
  with respect to `[·, ·]_n` holds for `0 ≤ i, j ≤ n - 1` (Eq. `(eq:lem:op:basis:Ei)`), failing at
  `i = j = n` (`jacobiBlockForm_index_n_counterexample`).
* In Appendix A.2 (lines 1246–1251 of `arXiv:2206.03730v1`), shared biorthonormality up to
  `n - 1` with `[1, 1]_𝒜 = [1, 1]_ℬ = I_M` matches moments `0 ≤ k ≤ 2n - 2`; `k = 2n - 1` also
  requires `[q_{n-1}, X * p_{n-1}]_𝒜 = [q_{n-1}, X * p_{n-1}]_ℬ`, which holds for `[·, ·]_n`
  (`lemma3_top_odd_moment_counterexample`).
-/

public section

namespace Papers.arxiv_2206_03730

open scoped Matrix

/-! ### Standard Unit Hypervectors -/

section UnitHyperVec

variable {R : Type*} [Semiring R] {n N M : ℕ}

/-- The `i`-th standard coordinate unit hypervector `E_i = e_i ⊗ᵢ I_M` of shape `n × M × M`. -/
def unitHyperVec (n M : ℕ) (i : Fin n) : HyperVec R n M :=
  Pi.single i (1 : R) ⊗ᵢ (1 : Matrix (Fin M) (Fin M) R)

theorem unitHyperVec_def (n M : ℕ) (i : Fin n) :
    (unitHyperVec n M i : HyperVec R n M) =
      Pi.single i (1 : R) ⊗ᵢ (1 : Matrix (Fin M) (Fin M) R) := by rfl

@[simp, grind =] theorem unitHyperVec_apply (n M : ℕ) (i j : Fin n) :
    (unitHyperVec n M i : HyperVec R n M) j = if j = i then 1 else 0 := by
  rw [unitHyperVec_def, vecToHyperVec_apply]
  by_cases h : j = i
  · subst h; simp only [Pi.single_eq_same, one_smul, ↓reduceIte]
  · simp only [Pi.single_eq_of_ne h, zero_smul, h, ↓reduceIte]

/-- Lifting `Pi.single i 1` via `dualVecToHyperVec` yields `unitHyperVec n M i`. -/
theorem dualVecToHyperVec_single_one_eq_unitHyperVec [StarRing R] (n M : ℕ) (i : Fin n) :
    dualVecToHyperVec (Pi.single i (1 : R)) (1 : Matrix (Fin M) (Fin M) R) =
      unitHyperVec n M i := by
  ext j j₁ j₂; by_cases h : j = i
  · subst h; simp only [dualVecToHyperVec_apply, Pi.single_eq_same, star_one, one_smul,
      unitHyperVec_apply, ↓reduceIte]
  · simp only [dualVecToHyperVec_apply, Pi.single_eq_of_ne h, star_zero, zero_smul,
      unitHyperVec_apply, h, ↓reduceIte]

@[simp, grind =] theorem unitHyperVec_starHyperVecInner_unitHyperVec (n M : ℕ) (i j : Fin n) :
    (unitHyperVec n M i : HyperVec R n M) ⋆ₕ unitHyperVec n M j = if i = j then 1 else 0 := by
  rw [starHyperVecInner_eq_sum]
  simp_rw [unitHyperVec_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

@[simp, grind =] theorem basisTensorV_starTensorHyperVec_unitHyperVec
    (V : Fin n → HyperVec R N M) (i : Fin n) : basisTensorV V ⋆ᵥ unitHyperVec n M i = V i := by
  ext k j₁ j₂; simp only [starTensorHyperVec_apply, basisTensorV_apply, unitHyperVec_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

@[simp, grind =] theorem unitHyperVec_starHyperVecTensor_basisTensorW
    (W : Fin n → HyperVec R N M) (i : Fin n) : unitHyperVec n M i ᵥ⋆ basisTensorW W = W i := by
  ext k j₁ j₂; simp only [starHyperVecTensor_apply, basisTensorW_apply, unitHyperVec_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

@[simp, grind =] theorem unitHyperVec_starHyperVecInner_starTensorHyperVec_unitHyperVec
    (𝒯 : Tensor4 R n n M) (i j : Fin n) :
    unitHyperVec n M i ⋆ₕ (𝒯 ⋆ᵥ unitHyperVec n M j) = 𝒯 i j := by
  rw [starHyperVecInner_eq_sum]
  simp_rw [unitHyperVec_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, starTensorHyperVec_apply, unitHyperVec_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end UnitHyperVec

/-! ### Matching Moment Property for General Invertible Rescaling -/

section MatchingMoment

/-- Primal tridiagonal degree propagation: `(𝒯_n^{r_*} ⋆ᵥ E_1) j = 0` whenever `r < j`. -/
theorem jacobiTensor_pow_unitHyperVec_eq_zero_of_lt {R : Type*} [Semiring R] {n M : ℕ}
    (α β γ : ℕ → Matrix (Fin M) (Fin M) R) (hn : 1 ≤ n) :
    ∀ {r : ℕ} {j : Fin n}, r < j.1 →
      (starTensorPow (jacobiTensor n α β γ) r ⋆ᵥ unitHyperVec n M ⟨0, hn⟩) j = 0
  | 0, j, hj => by
    have hne : j ≠ ⟨0, hn⟩ := fun h ↦ by simp only [h] at hj; omega
    simp only [starTensorPow_zero, starTensorId_starTensorHyperVec, unitHyperVec_apply, hne,
      ↓reduceIte]
  | r + 1, j, hj => by
    rw [starTensorPow_succ', starTensorHyperVec_assoc, starTensorHyperVec_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hmr : r < m.1
    · rw [jacobiTensor_pow_unitHyperVec_eq_zero_of_lt α β γ hn hmr, mul_zero]
    · have hz : jacobiTensor n α β γ j m = 0 := by
        rw [jacobiTensor_apply]; split_ifs <;> first | omega | rfl
      rw [hz, zero_mul]

/-- Dual tridiagonal degree propagation: `(E_1^D ᵥ⋆ 𝒯_n^{s_*}) j = 0` whenever `s < j`. -/
theorem unitHyperVec_jacobiTensor_pow_eq_zero_of_lt {R : Type*} [Semiring R] {n M : ℕ}
    (α β γ : ℕ → Matrix (Fin M) (Fin M) R) (hn : 1 ≤ n) :
    ∀ {s : ℕ} {j : Fin n}, s < j.1 →
      (unitHyperVec n M ⟨0, hn⟩ ᵥ⋆ starTensorPow (jacobiTensor n α β γ) s) j = 0
  | 0, j, hj => by
    have hne : j ≠ ⟨0, hn⟩ := fun h ↦ by simp only [h] at hj; omega
    simp only [starTensorPow_zero, starHyperVecTensor_starTensorId, unitHyperVec_apply, hne,
      ↓reduceIte]
  | s + 1, j, hj => by
    rw [starTensorPow_succ, starHyperVecTensor_assoc, starHyperVecTensor_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hms : s < m.1
    · rw [unitHyperVec_jacobiTensor_pow_eq_zero_of_lt α β γ hn hms, zero_mul]
    · have hz : jacobiTensor n α β γ m j = 0 := by
        rw [jacobiTensor_apply]; split_ifs <;> first | omega | rfl
      rw [hz, mul_zero]

section Compression

variable {R : Type*} [CommRing R] [Star R] {N M n : ℕ}
  {𝒜 : Tensor4 R N N M} {v w : Fin N → R} {γ : ℕ → Matrix (Fin M) (Fin M) R}

/-- Primal Krylov power compression: for `r < n`,
`𝒜^{r_*} ⋆ᵥ (v ⊗ᵢ 1) = 𝒱_n ⋆ᵥ (𝒯_n^{r_*} ⋆ᵥ E_1)`. -/
theorem lanczos_pow_vecToHyperVec_eq (hbf : IsBreakdownFreeLanczos 𝒜 v w γ n) (hn : 1 ≤ n) :
    ∀ {r : ℕ}, r < n →
      starTensorPow 𝒜 r ⋆ᵥ (v ⊗ᵢ (1 : Matrix (Fin M) (Fin M) R)) =
        basisTensorV (fun i : Fin n ↦ lanczosV 𝒜 v w γ i.1) ⋆ᵥ
          (starTensorPow (jacobiTensor n (lanczosAlpha 𝒜 v w γ) (lanczosBeta 𝒜 v w γ) γ) r ⋆ᵥ
            unitHyperVec n M ⟨0, hn⟩)
  | 0, _ => by
    simp only [starTensorPow_zero, starTensorId_starTensorHyperVec,
      basisTensorV_starTensorHyperVec_unitHyperVec, lanczosV_zero]
  | r + 1, hr => by
    let 𝒯 := jacobiTensor n (lanczosAlpha 𝒜 v w γ) (lanczosBeta 𝒜 v w γ) γ
    have hres : residualTensorV n (lanczosVHat 𝒜 v w γ n) ⋆ᵥ
        (starTensorPow 𝒯 r ⋆ᵥ unitHyperVec n M ⟨0, hn⟩) = 0 := by
      funext i; rw [starTensorHyperVec_apply, Pi.zero_apply, Finset.sum_eq_zero]
      intro k _; rw [residualTensorV_apply]; split_ifs
      · rw [jacobiTensor_pow_unitHyperVec_eq_zero_of_lt _ _ _ hn (by omega : r < k.1), mul_zero]
      · exact zero_mul _
    rw [starTensorPow_succ', starTensorHyperVec_assoc,
      lanczos_pow_vecToHyperVec_eq hbf hn (Nat.lt_of_succ_lt hr), ← starTensorHyperVec_assoc,
      lanczos_three_term_recurrence_V hbf, add_starTensorHyperVec, hres, add_zero,
      starTensorHyperVec_assoc, ← starTensorHyperVec_assoc 𝒯, ← starTensorPow_succ']

/-- Dual Krylov power compression: for `s < n`, `W^D ᵥ⋆ 𝒜^{s_*} = (E_1^D ᵥ⋆ 𝒯_n^{s_*}) ᵥ⋆ 𝒲_n`. -/
theorem lanczos_dualVecToHyperVec_pow_eq (hbf : IsBreakdownFreeLanczos 𝒜 v w γ n) (hn : 1 ≤ n) :
    ∀ {s : ℕ}, s < n →
      dualVecToHyperVec w (1 : Matrix (Fin M) (Fin M) R) ᵥ⋆ starTensorPow 𝒜 s =
        (unitHyperVec n M ⟨0, hn⟩ ᵥ⋆
            starTensorPow (jacobiTensor n (lanczosAlpha 𝒜 v w γ) (lanczosBeta 𝒜 v w γ) γ) s) ᵥ⋆
          basisTensorW (fun i : Fin n ↦ lanczosW 𝒜 v w γ i.1)
  | 0, _ => by
    simp only [starTensorPow_zero, starHyperVecTensor_starTensorId,
      unitHyperVec_starHyperVecTensor_basisTensorW, lanczosW_zero]
  | s + 1, hs => by
    let 𝒯 := jacobiTensor n (lanczosAlpha 𝒜 v w γ) (lanczosBeta 𝒜 v w γ) γ
    have hres : (unitHyperVec n M ⟨0, hn⟩ ᵥ⋆ starTensorPow 𝒯 s) ᵥ⋆
        residualTensorW n (lanczosWHat 𝒜 v w γ n) = 0 := by
      funext i; rw [starHyperVecTensor_apply, Pi.zero_apply, Finset.sum_eq_zero]
      intro k _; rw [residualTensorW_apply]; split_ifs
      · rw [unitHyperVec_jacobiTensor_pow_eq_zero_of_lt _ _ _ hn (by omega : s < k.1), zero_mul]
      · exact mul_zero _
    rw [starTensorPow_succ, starHyperVecTensor_assoc,
      lanczos_dualVecToHyperVec_pow_eq hbf hn (Nat.lt_of_succ_lt hs), ← starHyperVecTensor_assoc,
      lanczos_three_term_recurrence_W hbf, starHyperVecTensor_add, hres, add_zero,
      starHyperVecTensor_assoc, ← starHyperVecTensor_assoc _ _ 𝒯, ← starTensorPow_succ]

/-- Matching moment property for non-Hermitian tensor Lanczos with invertible slice rescaling
`γ`: for all `0 ≤ k < 2n`, `W^D ⋆ₕ (𝒜^{k_*} ⋆ᵥ V) = E_1^D ⋆ₕ (𝒯_n^{k_*} ⋆ᵥ E_1)`. -/
theorem lanczos_matching_moment (hbf : IsBreakdownFreeLanczos 𝒜 v w γ n) (hn : 1 ≤ n) {k : ℕ}
    (hk : k < 2 * n) :
    dualVecToHyperVec w (1 : Matrix (Fin M) (Fin M) R) ⋆ₕ
        (starTensorPow 𝒜 k ⋆ᵥ (v ⊗ᵢ (1 : Matrix (Fin M) (Fin M) R))) =
      unitHyperVec n M ⟨0, hn⟩ ⋆ₕ
        (starTensorPow (jacobiTensor n (lanczosAlpha 𝒜 v w γ) (lanczosBeta 𝒜 v w γ) γ) k ⋆ᵥ
          unitHyperVec n M ⟨0, hn⟩) := by
  rcases k with _ | m
  · have hwv := ((isBreakdownFreeLanczos_def 𝒜 v w γ n).mp hbf).1
    simp only [starTensorPow_zero, starTensorId_starTensorHyperVec,
      starHyperVecInner_dualVecToHyperVec_vecToHyperVec_one, hwv, one_smul,
      unitHyperVec_starHyperVecInner_unitHyperVec, ↓reduceIte]
  · let s := min m (n - 1); let r := m - s
    rw [(by omega : m + 1 = s + (1 + r))]
    conv_lhs =>
      rw [starTensorPow_add, starTensorPow_add, starTensorPow_one, starTensorHyperVec_assoc,
        ← starHyperVec_assoc, lanczos_dualVecToHyperVec_pow_eq hbf hn (by omega),
        starTensorHyperVec_assoc, lanczos_pow_vecToHyperVec_eq hbf hn (by omega),
        starHyperVec_assoc, ← starTensorHyperVec_assoc, ← starTensorHyperVec_assoc,
        starTensorMul_assoc, lanczos_jacobiTensor_eq_proj hbf, starHyperVec_assoc,
        ← starTensorHyperVec_assoc, ← starTensorHyperVec_assoc]
    conv_rhs => rw [starTensorPow_add, starTensorPow_add, starTensorPow_one, ← starTensorMul_assoc]

end Compression

end MatchingMoment

/-! ### Sesquilinear Shift-Invariant Block Forms and Moments -/

section BlockForms

section ShiftDefs

variable {R : Type*} [Semiring R] {M : ℕ}

/-- Shift invariance `B (X * q) p = B q (X * p)` of a block form on `MatrixPoly R M`. -/
def IsShiftInvariantBlockForm
    (B : MatrixPoly R M → MatrixPoly R M → Matrix (Fin M) (Fin M) R) : Prop :=
  ∀ q p : MatrixPoly R M, B (Polynomial.X * q) p = B q (Polynomial.X * p)

theorem isShiftInvariantBlockForm_def
    (B : MatrixPoly R M → MatrixPoly R M → Matrix (Fin M) (Fin M) R) :
    IsShiftInvariantBlockForm B ↔
      ∀ q p : MatrixPoly R M, B (Polynomial.X * q) p = B q (Polynomial.X * p) := by rfl

/-- The `k`-th `M × M` moment `μ_k = B (X ^ k) 1` of a block form `B`. -/
noncomputable def blockFormMoment
    (B : MatrixPoly R M → MatrixPoly R M → Matrix (Fin M) (Fin M) R) (k : ℕ) :
    Matrix (Fin M) (Fin M) R := B (Polynomial.X ^ k) 1

theorem blockFormMoment_def
    (B : MatrixPoly R M → MatrixPoly R M → Matrix (Fin M) (Fin M) R) (k : ℕ) :
    blockFormMoment B k = B (Polynomial.X ^ k) 1 := by rfl

/-- Two sequences `p, q : ℕ → MatrixPoly R M` are biorthonormal up to length `m` with respect to
`B` if `B (q i) (p j) = δ_{i,j} I_M` for all `i, j < m`. -/
def IsBiorthonormalPolyPair
    (B : MatrixPoly R M → MatrixPoly R M → Matrix (Fin M) (Fin M) R)
    (p q : ℕ → MatrixPoly R M) (m : ℕ) : Prop :=
  ∀ i j, i < m → j < m → B (q i) (p j) = if i = j then 1 else 0

theorem isBiorthonormalPolyPair_def
    (B : MatrixPoly R M → MatrixPoly R M → Matrix (Fin M) (Fin M) R)
    (p q : ℕ → MatrixPoly R M) (m : ℕ) :
    IsBiorthonormalPolyPair B p q m ↔
      ∀ i j, i < m → j < m → B (q i) (p j) = if i = j then 1 else 0 := by rfl

variable {B : MatrixPoly R M → MatrixPoly R M → Matrix (Fin M) (Fin M) R}

/-- Iterated shift invariance `B (X ^ k * q) p = B q (X ^ k * p)`. -/
theorem IsShiftInvariantBlockForm.X_pow_mul (hshift : IsShiftInvariantBlockForm B) :
    ∀ (k : ℕ) (q p : MatrixPoly R M), B (Polynomial.X ^ k * q) p = B q (Polynomial.X ^ k * p)
  | 0, q, p => by simp only [pow_zero, one_mul]
  | k + 1, q, p => by
    conv_lhs => rw [pow_succ', mul_assoc, hshift, hshift.X_pow_mul k, ← mul_assoc, ← pow_succ]

/-- Symmetry of moments `B (X ^ k) 1 = B 1 (X ^ k)` under shift invariance. -/
theorem IsShiftInvariantBlockForm.blockFormMoment_eq_one_X_pow
    (hshift : IsShiftInvariantBlockForm B) (k : ℕ) :
    B (Polynomial.X ^ k) 1 = B 1 (Polynomial.X ^ k) := by
  simpa only [mul_one] using hshift.X_pow_mul k 1 1

/-- Evaluation on monomial powers `X ^ i`, `X ^ j` equals `blockFormMoment B (i + j)`. -/
theorem IsShiftInvariantBlockForm.apply_X_pow (hshift : IsShiftInvariantBlockForm B) (i j : ℕ) :
    B (Polynomial.X ^ i) (Polynomial.X ^ j) = blockFormMoment B (i + j) := by
  rw [blockFormMoment_def, add_comm i j, pow_add, hshift.X_pow_mul j (Polynomial.X ^ i) 1, mul_one]

private lemma monomial_eq_X_pow_mul_C (i : ℕ) (α : Matrix (Fin M) (Fin M) R) :
    Polynomial.monomial i α = (Polynomial.X : MatrixPoly R M) ^ i * Polynomial.C α := by
  rw [Polynomial.X_pow_eq_monomial, ← Polynomial.monomial_zero_left,
    Polynomial.monomial_mul_monomial, add_zero, one_mul]

end ShiftDefs

section SesquilinearSemiring

variable {R : Type*} [Semiring R] [StarAddMonoid R] {M : ℕ}

/-- A map `B : MatrixPoly R M → MatrixPoly R M → Matrix (Fin M) (Fin M) R` is a sesquilinear block
form if right multiplication by `C α`, `C β` pulls out `αᴴ` on the left and `β` on the right, and
`B` is biadditive. -/
def IsSesquilinearBlockForm
    (B : MatrixPoly R M → MatrixPoly R M → Matrix (Fin M) (Fin M) R) : Prop :=
  (∀ q p : MatrixPoly R M, ∀ α β : Matrix (Fin M) (Fin M) R,
      B (q * Polynomial.C α) (p * Polynomial.C β) = αᴴ * B q p * β) ∧
    (∀ q s p r : MatrixPoly R M, B (q + s) (p + r) = B q p + B s p + B q r + B s r)

theorem isSesquilinearBlockForm_def
    (B : MatrixPoly R M → MatrixPoly R M → Matrix (Fin M) (Fin M) R) :
    IsSesquilinearBlockForm B ↔
      (∀ q p : MatrixPoly R M, ∀ α β : Matrix (Fin M) (Fin M) R,
          B (q * Polynomial.C α) (p * Polynomial.C β) = αᴴ * B q p * β) ∧
        (∀ q s p r : MatrixPoly R M, B (q + s) (p + r) = B q p + B s p + B q r + B s r) := by rfl

variable {B : MatrixPoly R M → MatrixPoly R M → Matrix (Fin M) (Fin M) R}

theorem IsSesquilinearBlockForm.zero_left (hB : IsSesquilinearBlockForm B) (p : MatrixPoly R M) :
    B 0 p = 0 := by
  simpa only [zero_mul, Polynomial.C_1, mul_one, Matrix.conjTranspose_zero] using hB.1 0 p 0 1
theorem IsSesquilinearBlockForm.zero_right (hB : IsSesquilinearBlockForm B) (q : MatrixPoly R M) :
    B q 0 = 0 := by
  simpa only [Polynomial.C_1, mul_one, Polynomial.C_0, mul_zero] using hB.1 q 0 1 0
theorem IsSesquilinearBlockForm.add_left (hB : IsSesquilinearBlockForm B)
    (q s p : MatrixPoly R M) : B (q + s) p = B q p + B s p := by
  simpa only [add_zero, hB.zero_right] using hB.2 q s p 0
theorem IsSesquilinearBlockForm.add_right (hB : IsSesquilinearBlockForm B)
    (q p r : MatrixPoly R M) : B q (p + r) = B q p + B q r := by
  simpa only [add_zero, hB.zero_left] using hB.2 q 0 p r
theorem IsSesquilinearBlockForm.sum_left {ι : Type*} (hB : IsSesquilinearBlockForm B)
    (s : Finset ι) (f : ι → MatrixPoly R M) (p : MatrixPoly R M) :
    B (∑ i ∈ s, f i) p = ∑ i ∈ s, B (f i) p := by
  classical induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, hB.zero_left]
  | insert a s ha ih => simp only [Finset.sum_insert ha, hB.add_left, ih]
theorem IsSesquilinearBlockForm.sum_right {ι : Type*} (hB : IsSesquilinearBlockForm B)
    (q : MatrixPoly R M) (s : Finset ι) (g : ι → MatrixPoly R M) :
    B q (∑ j ∈ s, g j) = ∑ j ∈ s, B q (g j) := by
  classical induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, hB.zero_right]
  | insert a s ha ih => simp only [Finset.sum_insert ha, hB.add_right, ih]

/-- Expansion of any shift-invariant sesquilinear block form in terms of its moments `μ_{i+j}`. -/
theorem blockForm_eq_sum_moments (hB : IsSesquilinearBlockForm B)
    (hshift : IsShiftInvariantBlockForm B) (q p : MatrixPoly R M) :
    B q p = ∑ i ∈ q.support, ∑ j ∈ p.support,
      (q.coeff i)ᴴ * blockFormMoment B (i + j) * p.coeff j := by
  conv_lhs => rw [q.as_sum_support, p.as_sum_support]
  rw [hB.sum_left]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hB.sum_right]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [monomial_eq_X_pow_mul_C, monomial_eq_X_pow_mul_C, hB.1, hshift.apply_X_pow]

/-- Moment uniqueness: two shift-invariant sesquilinear block forms with identical moments agree. -/
theorem eq_of_moments_eq {B₁ B₂ : MatrixPoly R M → MatrixPoly R M → Matrix (Fin M) (Fin M) R}
    (hB₁ : IsSesquilinearBlockForm B₁) (hshift₁ : IsShiftInvariantBlockForm B₁)
    (hB₂ : IsSesquilinearBlockForm B₂) (hshift₂ : IsShiftInvariantBlockForm B₂)
    (hmom : ∀ k, blockFormMoment B₁ k = blockFormMoment B₂ k) : B₁ = B₂ := by
  funext q p; rw [blockForm_eq_sum_moments hB₁ hshift₁, blockForm_eq_sum_moments hB₂ hshift₂]
  simp_rw [hmom]

end SesquilinearSemiring

section SesquilinearStarRing

variable {R : Type*} [Semiring R] [StarRing R] {M : ℕ}
  {B : MatrixPoly R M → MatrixPoly R M → Matrix (Fin M) (Fin M) R}

theorem IsSesquilinearBlockForm.mul_C_left (hB : IsSesquilinearBlockForm B)
    (q p : MatrixPoly R M) (α : Matrix (Fin M) (Fin M) R) :
    B (q * Polynomial.C α) p = αᴴ * B q p := by
  simpa only [Polynomial.C_1, mul_one] using hB.1 q p α 1
theorem IsSesquilinearBlockForm.mul_C_right (hB : IsSesquilinearBlockForm B)
    (q p : MatrixPoly R M) (β : Matrix (Fin M) (Fin M) R) :
    B q (p * Polynomial.C β) = B q p * β := by
  have h := hB.1 q p 1 β; rwa [Polynomial.C_1, mul_one, Matrix.conjTranspose_one, one_mul] at h

end SesquilinearStarRing

section SesquilinearRing

variable {R : Type*} [Ring R] [StarAddMonoid R] {M : ℕ}
  {B : MatrixPoly R M → MatrixPoly R M → Matrix (Fin M) (Fin M) R}

theorem IsSesquilinearBlockForm.neg_left (hB : IsSesquilinearBlockForm B) (q p : MatrixPoly R M) :
    B (-q) p = -B q p :=
  eq_neg_of_add_eq_zero_left <| by rw [← hB.add_left, neg_add_cancel, hB.zero_left]
theorem IsSesquilinearBlockForm.neg_right (hB : IsSesquilinearBlockForm B) (q p : MatrixPoly R M) :
    B q (-p) = -B q p :=
  eq_neg_of_add_eq_zero_left <| by rw [← hB.add_right, neg_add_cancel, hB.zero_right]
theorem IsSesquilinearBlockForm.sub_left (hB : IsSesquilinearBlockForm B)
    (q s p : MatrixPoly R M) : B (q - s) p = B q p - B s p := by
  rw [sub_eq_add_neg, hB.add_left, hB.neg_left, sub_eq_add_neg]
theorem IsSesquilinearBlockForm.sub_right (hB : IsSesquilinearBlockForm B)
    (q p r : MatrixPoly R M) : B q (p - r) = B q p - B q r := by
  rw [sub_eq_add_neg, hB.add_right, hB.neg_right, sub_eq_add_neg]

end SesquilinearRing

end BlockForms

/-! ### Constructive Polynomial Three-Term Recurrence and Biorthonormality -/

private lemma mul_inv_of_isUnit {R : Type*} [CommRing R] {M : ℕ} {A : Matrix (Fin M) (Fin M) R}
    (hA : IsUnit A) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private lemma inv_mul_of_isUnit {R : Type*} [CommRing R] {M : ℕ} {A : Matrix (Fin M) (Fin M) R}
    (hA : IsUnit A) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

section PolyLanczos

variable {R : Type*} [CommRing R] [StarRing R] {M : ℕ}
  (B : MatrixPoly R M → MatrixPoly R M → Matrix (Fin M) (Fin M) R)

private noncomputable def polyLanczosState :
    ℕ → MatrixPoly R M × MatrixPoly R M × MatrixPoly R M × MatrixPoly R M ×
      Matrix (Fin M) (Fin M) R
  | 0 => (1, 1, 0, 0, 0)
  | k + 1 =>
    let st := polyLanczosState k
    let pk := st.1; let qk := st.2.1; let alphak := B qk (Polynomial.X * pk)
    let qNext := Polynomial.X * qk - qk * Polynomial.C alphakᴴ -
      (if k = 0 then 0 else st.2.2.2.1 * Polynomial.C (st.2.2.2.2)ᴴ)
    let betaNext := B qNext (Polynomial.X * pk)
    let pHatNext := Polynomial.X * pk - pk * Polynomial.C alphak - (if k = 0 then 0 else st.2.2.1)
    (pHatNext * Polynomial.C betaNext⁻¹, qNext, pk, qk, betaNext)

/-- Primal Lanczos matrix polynomial `p_k` generated constructively from a block form `B`. -/
noncomputable def polyLanczosP (k : ℕ) : MatrixPoly R M := (polyLanczosState B k).1

/-- Dual Lanczos matrix polynomial `q_k` generated constructively from a block form `B`. -/
noncomputable def polyLanczosQ (k : ℕ) : MatrixPoly R M := (polyLanczosState B k).2.1

/-- Diagonal recurrence matrix `α_k = B (q_k) (X * p_k)` of the polynomial Lanczos process. -/
noncomputable def polyLanczosAlpha (k : ℕ) : Matrix (Fin M) (Fin M) R :=
  B (polyLanczosQ B k) (Polynomial.X * polyLanczosP B k)

/-- Subdiagonal recurrence matrix `β_k` (`β_0 = 0`, `β_{k+1} = B (q_{k+1}) (X * p_k)`). -/
noncomputable def polyLanczosBeta (k : ℕ) : Matrix (Fin M) (Fin M) R :=
  (polyLanczosState B k).2.2.2.2

@[simp] theorem polyLanczosP_zero : polyLanczosP B 0 = 1 := by rfl
@[simp] theorem polyLanczosQ_zero : polyLanczosQ B 0 = 1 := by rfl
@[simp] theorem polyLanczosBeta_zero : polyLanczosBeta B 0 = 0 := by rfl
theorem polyLanczosAlpha_def (k : ℕ) :
    polyLanczosAlpha B k = B (polyLanczosQ B k) (Polynomial.X * polyLanczosP B k) := by rfl
theorem polyLanczosBeta_succ (k : ℕ) :
    polyLanczosBeta B (k + 1) = B (polyLanczosQ B (k + 1)) (Polynomial.X * polyLanczosP B k) := by
  rfl

/-- Dual polynomial three-term recurrence `q_{k+1} = X * q_k - q_k * C α_kᴴ - q_{k-1} * C β_kᴴ`. -/
theorem polyLanczosQ_succ (k : ℕ) :
    polyLanczosQ B (k + 1) = Polynomial.X * polyLanczosQ B k -
      polyLanczosQ B k * Polynomial.C (polyLanczosAlpha B k)ᴴ -
      (if k = 0 then 0 else polyLanczosQ B (k - 1) * Polynomial.C (polyLanczosBeta B k)ᴴ) := by
  cases k <;> rfl

/-- Primal unnormalized recurrence `p_{k+1} = (X * p_k - p_k * C α_k - p_{k-1}) * C β_{k+1}⁻¹`. -/
theorem polyLanczosP_succ (k : ℕ) :
    polyLanczosP B (k + 1) =
      (Polynomial.X * polyLanczosP B k - polyLanczosP B k * Polynomial.C (polyLanczosAlpha B k) -
          (if k = 0 then 0 else polyLanczosP B (k - 1))) *
        Polynomial.C (polyLanczosBeta B (k + 1))⁻¹ := by
  cases k <;> rfl

/-- Degree bound for `polyLanczosQ`: coefficients strictly above `k` vanish. -/
theorem polyLanczosQ_coeff_eq_zero_of_lt {k i : ℕ} (hki : k < i) :
    (polyLanczosQ B k).coeff i = 0 := by
  induction k using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    rcases k with _ | k
    · rw [polyLanczosQ_zero, Polynomial.coeff_one]; split_ifs <;> first | omega | rfl
    · rcases i with _ | i
      · omega
      · rw [polyLanczosQ_succ, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
          Polynomial.coeff_mul_C, ih k (Nat.lt_succ_self k) (by omega),
          ih k (Nat.lt_succ_self k) (by omega), zero_mul, sub_zero]
        split_ifs
        · simp only [Polynomial.coeff_zero, sub_zero]
        · rw [Polynomial.coeff_mul_C, ih (k - 1) (by omega) (by omega), zero_mul, sub_zero]

/-- Every dual Lanczos polynomial `polyLanczosQ B k` is monic at degree `k`. -/
@[simp] theorem polyLanczosQ_coeff_self (k : ℕ) : (polyLanczosQ B k).coeff k = 1 := by
  induction k with
  | zero => simp only [polyLanczosQ_zero, AddMonoidAlgebra.coeff_one_zero]
  | succ k ih =>
    rw [polyLanczosQ_succ, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_mul, ih,
      Polynomial.coeff_mul_C, polyLanczosQ_coeff_eq_zero_of_lt B (Nat.lt_succ_self k), zero_mul,
      sub_zero]
    split_ifs
    · simp only [Polynomial.coeff_zero, sub_zero]
    · rw [Polynomial.coeff_mul_C,
        polyLanczosQ_coeff_eq_zero_of_lt B (by omega : k - 1 < k + 1), zero_mul, sub_zero]

/-- Degree bound for `polyLanczosP`: coefficients strictly above `k` vanish. -/
theorem polyLanczosP_coeff_eq_zero_of_lt {k i : ℕ} (hki : k < i) :
    (polyLanczosP B k).coeff i = 0 := by
  induction k using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    rcases k with _ | k
    · rw [polyLanczosP_zero, Polynomial.coeff_one]; split_ifs <;> first | omega | rfl
    · rcases i with _ | i
      · omega
      · rw [polyLanczosP_succ, Polynomial.coeff_mul_C, Polynomial.coeff_sub, Polynomial.coeff_sub,
          Polynomial.coeff_X_mul, Polynomial.coeff_mul_C, ih k (Nat.lt_succ_self k) (by omega),
          ih k (Nat.lt_succ_self k) (by omega), zero_mul, sub_zero]
        split_ifs
        · simp only [Polynomial.coeff_zero, sub_zero, zero_mul]
        · rw [ih (k - 1) (by omega) (by omega), sub_zero, zero_mul]

/-- Stepwise formula for `(polyLanczosP B (k + 1)).coeff (k + 1)`. -/
theorem polyLanczosP_coeff_succ_self (k : ℕ) :
    (polyLanczosP B (k + 1)).coeff (k + 1) =
      (polyLanczosP B k).coeff k * (polyLanczosBeta B (k + 1))⁻¹ := by
  rw [polyLanczosP_succ, Polynomial.coeff_mul_C, Polynomial.coeff_sub, Polynomial.coeff_sub,
    Polynomial.coeff_X_mul, Polynomial.coeff_mul_C,
    polyLanczosP_coeff_eq_zero_of_lt B (Nat.lt_succ_self k), zero_mul, sub_zero]
  split_ifs
  · simp only [Polynomial.coeff_zero, sub_zero]
  · rw [polyLanczosP_coeff_eq_zero_of_lt B (by omega : k - 1 < k + 1), sub_zero]

end PolyLanczos

section PolyLanczosBiorth

variable {R : Type*} [CommRing R] [StarRing R] {M : ℕ}
  {B : MatrixPoly R M → MatrixPoly R M → Matrix (Fin M) (Fin M) R}

/-- Primal polynomial three-term recurrence `p_{k+1} * C β_{k+1} = X * p_k - p_k * C α_k - p_{k-1}`
whenever `β_{k+1}` is invertible. -/
theorem polyLanczosP_mul_C_beta {k : ℕ} (hβ : IsUnit (polyLanczosBeta B (k + 1))) :
    polyLanczosP B (k + 1) * Polynomial.C (polyLanczosBeta B (k + 1)) =
      Polynomial.X * polyLanczosP B k - polyLanczosP B k * Polynomial.C (polyLanczosAlpha B k) -
        (if k = 0 then 0 else polyLanczosP B (k - 1)) := by
  rw [polyLanczosP_succ, mul_assoc, ← Polynomial.C_mul, inv_mul_of_isUnit hβ, Polynomial.C_1,
    mul_one]

/-- Invertibility of `(polyLanczosP B k).coeff k` whenever `β_1, …, β_k` are invertible. -/
theorem isUnit_polyLanczosP_coeff_self {k : ℕ}
    (hunit : ∀ r, 1 ≤ r → r ≤ k → IsUnit (polyLanczosBeta B r)) :
    IsUnit ((polyLanczosP B k).coeff k) := by
  induction k with
  | zero => simp only [polyLanczosP_zero, AddMonoidAlgebra.coeff_one_zero, isUnit_one]
  | succ k ih =>
    have hβ := hunit (k + 1) (by omega) le_rfl
    rw [polyLanczosP_coeff_succ_self]
    exact (ih fun r hr1 hrk ↦ hunit r hr1 (by omega)).mul
      ⟨⟨(polyLanczosBeta B (k + 1))⁻¹, _, inv_mul_of_isUnit hβ, mul_inv_of_isUnit hβ⟩, rfl⟩

private lemma polyLanczosQ_orth_step (hB : IsSesquilinearBlockForm B)
    (hshift : IsShiftInvariantBlockForm B) {k : ℕ}
    (hbio : ∀ i j, i ≤ k → j ≤ k →
      B (polyLanczosQ B i) (polyLanczosP B j) = if i = j then 1 else 0)
    (hunit : ∀ r, 1 ≤ r → r ≤ k → IsUnit (polyLanczosBeta B r)) :
    ∀ j ≤ k, B (polyLanczosQ B (k + 1)) (polyLanczosP B j) = 0 := by
  intro j hj
  rw [polyLanczosQ_succ, hB.sub_left, hB.sub_left, hshift, hB.mul_C_left,
    Matrix.conjTranspose_conjTranspose]
  rcases eq_or_lt_of_le hj with rfl | hjlt
  · rw [← polyLanczosAlpha_def B, hbio j j le_rfl le_rfl]
    simp only [↓reduceIte, mul_one, sub_self, zero_sub, neg_eq_zero]
    split_ifs
    · exact hB.zero_left _
    · rw [hB.mul_C_left, Matrix.conjTranspose_conjTranspose, hbio (j - 1) j (by omega) le_rfl]
      split_ifs <;> first | omega | exact mul_zero _
  · have hrec : Polynomial.X * polyLanczosP B j =
        polyLanczosP B (j + 1) * Polynomial.C (polyLanczosBeta B (j + 1)) +
          polyLanczosP B j * Polynomial.C (polyLanczosAlpha B j) +
          (if j = 0 then 0 else polyLanczosP B (j - 1)) := by
      rw [polyLanczosP_mul_C_beta (hunit (j + 1) (by omega) (by omega))]; abel
    rw [hrec, hB.add_right, hB.add_right, hB.mul_C_right, hB.mul_C_right,
      hbio k j le_rfl (by omega), hbio k (j + 1) le_rfl (by omega)]
    have hmid : B (polyLanczosQ B k) (if j = 0 then 0 else polyLanczosP B (j - 1)) = 0 := by
      split_ifs
      · exact hB.zero_right _
      · rw [hbio k (j - 1) le_rfl (by omega)]; split_ifs <;> first | omega | rfl
    have hk0 : k ≠ 0 := by omega
    have hne : k ≠ j := by omega
    simp only [hmid, add_zero, hk0, hne, ↓reduceIte, zero_mul, mul_zero, sub_zero, hB.mul_C_left,
      Matrix.conjTranspose_conjTranspose, hbio (k - 1) j (by omega) (by omega)]
    rcases eq_or_ne k (j + 1) with rfl | hkj
    · simp only [add_tsub_cancel_right, ↓reduceIte, one_mul, mul_one, sub_self]
    · have hkj' : k - 1 ≠ j := by omega
      simp only [hkj, hkj', ↓reduceIte, zero_mul, mul_zero, sub_self]

private lemma polyLanczosPHat_orth_step (hB : IsSesquilinearBlockForm B)
    (hshift : IsShiftInvariantBlockForm B) {k : ℕ}
    (hbio : ∀ i j, i ≤ k → j ≤ k →
      B (polyLanczosQ B i) (polyLanczosP B j) = if i = j then 1 else 0) :
    ∀ i ≤ k, B (polyLanczosQ B i)
      (Polynomial.X * polyLanczosP B k - polyLanczosP B k * Polynomial.C (polyLanczosAlpha B k) -
        (if k = 0 then 0 else polyLanczosP B (k - 1))) = 0 := by
  intro i hi
  rw [hB.sub_right, hB.sub_right, hB.mul_C_right]
  rcases eq_or_lt_of_le hi with rfl | hilt
  · rw [← polyLanczosAlpha_def B, hbio i i le_rfl le_rfl]
    simp only [↓reduceIte, one_mul, sub_self, zero_sub, neg_eq_zero]
    split_ifs
    · exact hB.zero_right _
    · rw [hbio i (i - 1) le_rfl (by omega)]; split_ifs <;> first | omega | rfl
  · have hrec : Polynomial.X * polyLanczosQ B i =
        polyLanczosQ B (i + 1) + polyLanczosQ B i * Polynomial.C (polyLanczosAlpha B i)ᴴ +
          (if i = 0 then 0 else polyLanczosQ B (i - 1) * Polynomial.C (polyLanczosBeta B i)ᴴ) := by
      rw [polyLanczosQ_succ]; abel
    rw [← hshift, hrec, hB.add_left, hB.add_left, hB.mul_C_left,
      Matrix.conjTranspose_conjTranspose, hbio i k (by omega) le_rfl,
      hbio (i + 1) k (by omega) le_rfl]
    have hmid : B (if i = 0 then 0 else
        polyLanczosQ B (i - 1) * Polynomial.C (polyLanczosBeta B i)ᴴ) (polyLanczosP B k) = 0 := by
      split_ifs
      · exact hB.zero_left _
      · rw [hB.mul_C_left, Matrix.conjTranspose_conjTranspose, hbio (i - 1) k (by omega) le_rfl]
        split_ifs <;> first | omega | exact mul_zero _
    have hk0 : k ≠ 0 := by omega
    have hne : i ≠ k := by omega
    simp only [hmid, add_zero, hk0, hne, ↓reduceIte, mul_zero, zero_mul, sub_zero,
      hbio i (k - 1) (by omega) (by omega)]
    rcases eq_or_ne (i + 1) k with rfl | hik
    · simp only [add_tsub_cancel_right, ↓reduceIte, sub_self]
    · have hik' : i ≠ k - 1 := by omega
      simp only [hik, hik', ↓reduceIte, sub_self]

/-- Constructive existence of biorthonormal polynomials: if `B` is sesquilinear and shift-invariant
with `B 1 1 = 1` and `polyLanczosBeta B 1, …, polyLanczosBeta B n` are invertible, then
`polyLanczosP B` and `polyLanczosQ B` are biorthonormal up to length `n + 1` (`0 ≤ i, j ≤ n`). -/
theorem polyLanczos_isBiorthonormalPolyPair (hB : IsSesquilinearBlockForm B)
    (hshift : IsShiftInvariantBlockForm B) (h0 : B 1 1 = 1) {n : ℕ}
    (hunit : ∀ r, 1 ≤ r → r ≤ n → IsUnit (polyLanczosBeta B r)) :
    IsBiorthonormalPolyPair B (polyLanczosP B) (polyLanczosQ B) (n + 1) := by
  induction n with
  | zero =>
    intro i j hi hj
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    simp only [polyLanczosQ_zero, polyLanczosP_zero, h0, ↓reduceIte]
  | succ k ih =>
    have hbio : ∀ a b, a ≤ k → b ≤ k →
        B (polyLanczosQ B a) (polyLanczosP B b) = if a = b then 1 else 0 :=
      fun a b ha hb ↦ ih (fun r hr1 hrk ↦ hunit r hr1 (by omega)) a b (by omega) (by omega)
    have hQ := polyLanczosQ_orth_step hB hshift hbio fun r hr1 hrk ↦ hunit r hr1 (by omega)
    have hP := polyLanczosPHat_orth_step hB hshift hbio
    intro i j hi hj
    by_cases hik : i ≤ k
    · by_cases hjk : j ≤ k
      · exact hbio i j hik hjk
      · obtain rfl : j = k + 1 := by omega
        rw [polyLanczosP_succ, hB.mul_C_right, hP i hik, zero_mul]
        split_ifs <;> first | omega | rfl
    · obtain rfl : i = k + 1 := by omega
      by_cases hjk : j ≤ k
      · rw [hQ j hjk]; split_ifs <;> first | omega | rfl
      · obtain rfl : j = k + 1 := by omega
        rw [polyLanczosP_succ, hB.mul_C_right, hB.sub_right, hB.sub_right, hB.mul_C_right,
          hQ k le_rfl, zero_mul, sub_zero, ← polyLanczosBeta_succ B]
        have hlast : B (polyLanczosQ B (k + 1))
            (if k = 0 then 0 else polyLanczosP B (k - 1)) = 0 := by
          split_ifs; exacts [hB.zero_right _, hQ (k - 1) (by omega)]
        rw [hlast, sub_zero, mul_inv_of_isUnit (hunit (k + 1) (by omega) le_rfl)]
        simp only [↓reduceIte]

end PolyLanczosBiorth

/-! ### Tensor and Jacobi Block Forms and Unrescaled Bridge -/

section ConcreteBlockForms

/-- The tensor sesquilinear block form `[q, p]_𝒜 = (W ᵥ⋆ q^D(𝒜)) ⋆ₕ (p(𝒜) ⋆ᵥ V)`. -/
noncomputable def tensorBlockForm {R : Type*} [Semiring R] [StarAddMonoid R] {N M : ℕ}
    (𝒜 : Tensor4 R N N M) (V W : HyperVec R N M) (q p : MatrixPoly R M) :
    Matrix (Fin M) (Fin M) R :=
  (W ᵥ⋆ dualPolyTensorEval 𝒜 q) ⋆ₕ (polyTensorEval 𝒜 p ⋆ᵥ V)

theorem tensorBlockForm_def {R : Type*} [Semiring R] [StarAddMonoid R] {N M : ℕ}
    (𝒜 : Tensor4 R N N M) (V W : HyperVec R N M) (q p : MatrixPoly R M) :
    tensorBlockForm 𝒜 V W q p = (W ᵥ⋆ dualPolyTensorEval 𝒜 q) ⋆ₕ (polyTensorEval 𝒜 p ⋆ᵥ V) := by
  rfl

/-- The Jacobi sesquilinear block form `[q, p]_n = (E_1^D ᵥ⋆ q^D(𝒯)) ⋆ₕ (p(𝒯) ⋆ᵥ E_1)`. -/
noncomputable def jacobiBlockForm {R : Type*} [Semiring R] [StarAddMonoid R] {n M : ℕ}
    (𝒯 : Tensor4 R n n M) (hn : 1 ≤ n) :
    MatrixPoly R M → MatrixPoly R M → Matrix (Fin M) (Fin M) R :=
  tensorBlockForm 𝒯 (unitHyperVec n M ⟨0, hn⟩) (unitHyperVec n M ⟨0, hn⟩)

theorem jacobiBlockForm_def {R : Type*} [Semiring R] [StarAddMonoid R] {n M : ℕ}
    (𝒯 : Tensor4 R n n M) (hn : 1 ≤ n) :
    jacobiBlockForm 𝒯 hn =
      tensorBlockForm 𝒯 (unitHyperVec n M ⟨0, hn⟩) (unitHyperVec n M ⟨0, hn⟩) := by rfl

/-- Every `tensorBlockForm 𝒜 V W` is shift-invariant. -/
theorem tensorBlockForm_isShiftInvariantBlockForm {R : Type*} [Semiring R] [StarAddMonoid R]
    {N M : ℕ} (𝒜 : Tensor4 R N N M) (V W : HyperVec R N M) :
    IsShiftInvariantBlockForm (tensorBlockForm 𝒜 V W) := fun q p ↦ by
  simp only [tensorBlockForm_def, dualPolyTensorEval_X_mul, polyTensorEval_X_mul,
    starHyperVecTensor_assoc, starTensorHyperVec_assoc, starHyperVec_assoc]

/-- Every `jacobiBlockForm 𝒯 hn` is shift-invariant. -/
theorem jacobiBlockForm_isShiftInvariantBlockForm {R : Type*} [Semiring R] [StarAddMonoid R]
    {n M : ℕ} (𝒯 : Tensor4 R n n M) (hn : 1 ≤ n) :
    IsShiftInvariantBlockForm (jacobiBlockForm 𝒯 hn) :=
  tensorBlockForm_isShiftInvariantBlockForm 𝒯 _ _

/-- The `k`-th moment of `tensorBlockForm 𝒜 V W` is `W ⋆ₕ (𝒜^{k_*} ⋆ᵥ V)`. -/
@[simp] theorem blockFormMoment_tensorBlockForm {R : Type*} [Semiring R] [StarRing R] {N M : ℕ}
    (𝒜 : Tensor4 R N N M) (V W : HyperVec R N M) (k : ℕ) :
    blockFormMoment (tensorBlockForm 𝒜 V W) k = W ⋆ₕ (starTensorPow 𝒜 k ⋆ᵥ V) := by
  rw [blockFormMoment_def, tensorBlockForm_def, dualPolyTensorEval_X_pow, polyTensorEval_one,
    starTensorId_starTensorHyperVec, starHyperVec_assoc]

/-- The `k`-th moment of `jacobiBlockForm 𝒯 hn` is `E_1^D ⋆ₕ (𝒯^{k_*} ⋆ᵥ E_1)`. -/
@[simp] theorem blockFormMoment_jacobiBlockForm {R : Type*} [Semiring R] [StarRing R] {n M : ℕ}
    (𝒯 : Tensor4 R n n M) (hn : 1 ≤ n) (k : ℕ) :
    blockFormMoment (jacobiBlockForm 𝒯 hn) k =
      unitHyperVec n M ⟨0, hn⟩ ⋆ₕ (starTensorPow 𝒯 k ⋆ᵥ unitHyperVec n M ⟨0, hn⟩) :=
  blockFormMoment_tensorBlockForm 𝒯 _ _ k

/-- Sesquilinearity of `tensorBlockForm 𝒜 V W` when `M × M` matrices commute with `V` and `W`. -/
theorem tensorBlockForm_isSesquilinearBlockForm {R : Type*} [Semiring R] [StarRing R]
    {N M : ℕ} (𝒜 : Tensor4 R N N M) {V W : HyperVec R N M}
    (hV : ∀ β : Matrix (Fin M) (Fin M) R, β ᵥ× V = V ×ᵥ β)
    (hW : ∀ α : Matrix (Fin M) (Fin M) R, W ×ᵥ α = α ᵥ× W) :
    IsSesquilinearBlockForm (tensorBlockForm 𝒜 V W) := by
  refine ⟨fun q p α β ↦ ?_, fun q s p r ↦ ?_⟩
  · rw [tensorBlockForm_def, dualPolyTensorEval_mul_C, polyTensorEval_mul_C,
      starHyperVecTensor_tensorMatLeft, hW αᴴ, hyperVecMatLeft_starHyperVecTensor,
      tensorMatRight_starTensorHyperVec, hV β, starTensorHyperVec_hyperVecMatRight,
      hyperVecMatLeft_starHyperVecInner_hyperVecMatRight, ← tensorBlockForm_def]
  · simp only [tensorBlockForm_def, dualPolyTensorEval_add, polyTensorEval_add,
      starHyperVecTensor_add, add_starTensorHyperVec, add_starHyperVecInner, starHyperVecInner_add,
      add_assoc]

/-- Sesquilinearity of `tensorBlockForm 𝒜 (v ⊗ᵢ 1) (dualVecToHyperVec w 1)`. -/
theorem tensorBlockForm_vecToHyperVec_isSesquilinearBlockForm {R : Type*} [CommSemiring R]
    [StarRing R] {N M : ℕ} (𝒜 : Tensor4 R N N M) (v w : Fin N → R) :
    IsSesquilinearBlockForm
      (tensorBlockForm 𝒜 (v ⊗ᵢ (1 : Matrix (Fin M) (Fin M) R))
        (dualVecToHyperVec w (1 : Matrix (Fin M) (Fin M) R))) :=
  tensorBlockForm_isSesquilinearBlockForm 𝒜 (hyperVecMatLeft_vecToHyperVec_one v)
    fun α ↦ by rw [dualVecToHyperVec_eq_vecToHyperVec_star, hyperVecMatLeft_vecToHyperVec_one]

/-- Sesquilinearity of `jacobiBlockForm 𝒯 hn`. -/
theorem jacobiBlockForm_isSesquilinearBlockForm {R : Type*} [CommSemiring R] [StarRing R]
    {n M : ℕ} (𝒯 : Tensor4 R n n M) (hn : 1 ≤ n) :
    IsSesquilinearBlockForm (jacobiBlockForm 𝒯 hn) :=
  tensorBlockForm_isSesquilinearBlockForm 𝒯 (hyperVecMatLeft_vecToHyperVec_one _)
    fun α ↦ (hyperVecMatLeft_vecToHyperVec_one _ α).symm

end ConcreteBlockForms

private lemma inv_one_matrix {R : Type*} [CommRing R] {M : ℕ} :
    (1 : Matrix (Fin M) (Fin M) R)⁻¹ = 1 := by
  simpa only [mul_one] using inv_mul_of_isUnit (isUnit_one : IsUnit (1 : Matrix (Fin M) (Fin M) R))

section UnrescaledBridge

variable {R : Type*} [CommRing R] [StarRing R] {N M : ℕ}

private lemma unrescaled_bridge_aux (𝒜 : Tensor4 R N N M) (v w : Fin N → R) {n : ℕ}
    (hbf : IsBreakdownFreeLanczos 𝒜 v w (fun _ ↦ 1) n) :
    let B := tensorBlockForm 𝒜 (v ⊗ᵢ 1) (dualVecToHyperVec w 1)
    ∀ {k : ℕ}, k ≤ n →
      lanczosV 𝒜 v w (fun _ ↦ 1) k = polyTensorEval 𝒜 (polyLanczosP B k) ⋆ᵥ (v ⊗ᵢ 1) ∧
      lanczosW 𝒜 v w (fun _ ↦ 1) k =
        dualVecToHyperVec w 1 ᵥ⋆ dualPolyTensorEval 𝒜 (polyLanczosQ B k) ∧
      lanczosAlpha 𝒜 v w (fun _ ↦ 1) k = polyLanczosAlpha B k ∧
      lanczosBeta 𝒜 v w (fun _ ↦ 1) k = polyLanczosBeta B k := by
  intro B k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkn; rcases k with _ | m
    · exact ⟨by simp only [lanczosV_zero, polyLanczosP_zero, polyTensorEval_one,
          starTensorId_starTensorHyperVec],
        by simp only [lanczosW_zero, polyLanczosQ_zero, dualPolyTensorEval_one,
          starHyperVecTensor_starTensorId],
        by simp only [lanczosAlpha_def, lanczosW_zero, lanczosV_zero, polyLanczosAlpha_def,
          polyLanczosQ_zero, polyLanczosP_zero, mul_one, B, tensorBlockForm_def,
          dualPolyTensorEval_one, starHyperVecTensor_starTensorId, polyTensorEval_X],
        by simp only [lanczosBeta_zero, polyLanczosBeta_zero]⟩
    · obtain ⟨hVm, hWm, hαm, hβm⟩ := ih m (Nat.lt_succ_self m) (by omega)
      have hbf_m := hbf.mono hkn
      have hW_next : lanczosW 𝒜 v w (fun _ ↦ 1) (m + 1) =
          dualVecToHyperVec w 1 ᵥ⋆ dualPolyTensorEval 𝒜 (polyLanczosQ B (m + 1)) := by
        rw [lanczosW_succ, inv_one_matrix, one_hyperVecMatLeft, lanczosWHat_succ,
          polyLanczosQ_succ, dualPolyTensorEval_sub, dualPolyTensorEval_sub,
          dualPolyTensorEval_X_mul, dualPolyTensorEval_mul_C, Matrix.conjTranspose_conjTranspose,
          starHyperVecTensor_sub, starHyperVecTensor_sub, starHyperVecTensor_assoc,
          starHyperVecTensor_dualVecToHyperVec_tensorMatLeft, ← hWm, hαm]
        congr 1; by_cases hm0 : m = 0
        · simp only [hm0, ↓reduceIte, dualPolyTensorEval_zero, starHyperVecTensor_zero]
        · obtain ⟨_, hWm1, _, _⟩ := ih (m - 1) (by omega) (by omega)
          simp only [hm0, ↓reduceIte, dualPolyTensorEval_mul_C, Matrix.conjTranspose_conjTranspose,
            starHyperVecTensor_dualVecToHyperVec_tensorMatLeft, ← hWm1, hβm]
      have hβ_next : lanczosBeta 𝒜 v w (fun _ ↦ 1) (m + 1) = polyLanczosBeta B (m + 1) := by
        rw [lanczosBeta_succ, inv_one_matrix, one_mul, lanczosVHat_succ, starHyperVecInner_sub,
          starHyperVecInner_sub, starHyperVecInner_hyperVecMatRight,
          lanczosWHat_starHyperVecInner_lanczosV_eq_zero hbf_m (by omega) (Nat.lt_succ_self m),
          zero_mul, sub_zero]
        have hprev : lanczosWHat 𝒜 v w (fun _ ↦ 1) (m + 1) ⋆ₕ
            (if m = 0 then 0 else lanczosV 𝒜 v w (fun _ ↦ 1) (m - 1) ×ᵥ 1) = 0 := by
          split_ifs
          · exact starHyperVecInner_zero _
          · rw [starHyperVecInner_hyperVecMatRight,
              lanczosWHat_starHyperVecInner_lanczosV_eq_zero hbf_m (by omega) (by omega), zero_mul]
        rw [hprev, sub_zero, show lanczosWHat 𝒜 v w (fun _ ↦ 1) (m + 1) =
            lanczosW 𝒜 v w (fun _ ↦ 1) (m + 1) by
          rw [lanczosW_succ, inv_one_matrix, one_hyperVecMatLeft],
          hW_next, hVm, ← starTensorHyperVec_assoc, ← polyTensorEval_X_mul, ← tensorBlockForm_def]
        exact (polyLanczosBeta_succ B m).symm
      have hV_next : lanczosV 𝒜 v w (fun _ ↦ 1) (m + 1) =
          polyTensorEval 𝒜 (polyLanczosP B (m + 1)) ⋆ᵥ (v ⊗ᵢ 1) := by
        rw [lanczosV_succ, lanczosVHat_succ, polyLanczosP_succ, polyTensorEval_mul_C,
          starTensorHyperVec_tensorMatRight_vecToHyperVec, hβ_next]; congr 1
        rw [polyTensorEval_sub, polyTensorEval_sub, polyTensorEval_X_mul, polyTensorEval_mul_C,
          sub_starTensorHyperVec, sub_starTensorHyperVec, starTensorHyperVec_assoc,
          starTensorHyperVec_tensorMatRight_vecToHyperVec, ← hVm, hαm]; congr 1
        by_cases hm0 : m = 0
        · simp only [hm0, ↓reduceIte, polyTensorEval_zero, zero_starTensorHyperVec]
        · obtain ⟨hVm1, _, _, _⟩ := ih (m - 1) (by omega) (by omega)
          simp only [hm0, ↓reduceIte, hyperVecMatRight_one, hVm1]
      refine ⟨hV_next, hW_next, ?_, hβ_next⟩
      rw [lanczosAlpha_def, hW_next, hV_next, ← starTensorHyperVec_assoc, ← polyTensorEval_X_mul,
        ← tensorBlockForm_def]
      exact (polyLanczosAlpha_def B (m + 1)).symm

/-- Polynomial representation `V_k = p_k(𝒜) ⋆ᵥ (v ⊗ᵢ 1)` of unrescaled Lanczos vectors. -/
theorem lanczosV_unrescaled_eq_polyTensorEval {𝒜 : Tensor4 R N N M} {v w : Fin N → R} {n k : ℕ}
    (hbf : IsBreakdownFreeLanczos 𝒜 v w (fun _ ↦ 1) n) (hk : k ≤ n) :
    lanczosV 𝒜 v w (fun _ ↦ 1) k =
      polyTensorEval 𝒜
        (polyLanczosP (tensorBlockForm 𝒜 (v ⊗ᵢ 1) (dualVecToHyperVec w 1)) k) ⋆ᵥ (v ⊗ᵢ 1) :=
  (unrescaled_bridge_aux 𝒜 v w hbf hk).1

/-- Polynomial representation `W_k^D = W^D ᵥ⋆ q_k^D(𝒜)` of unrescaled dual Lanczos vectors. -/
theorem lanczosW_unrescaled_eq_dualPolyTensorEval {𝒜 : Tensor4 R N N M} {v w : Fin N → R} {n k : ℕ}
    (hbf : IsBreakdownFreeLanczos 𝒜 v w (fun _ ↦ 1) n) (hk : k ≤ n) :
    lanczosW 𝒜 v w (fun _ ↦ 1) k =
      dualVecToHyperVec w 1 ᵥ⋆
        dualPolyTensorEval 𝒜
          (polyLanczosQ (tensorBlockForm 𝒜 (v ⊗ᵢ 1) (dualVecToHyperVec w 1)) k) :=
  (unrescaled_bridge_aux 𝒜 v w hbf hk).2.1

/-- Agreement of `lanczosAlpha` and `polyLanczosAlpha` when `γ = fun _ ↦ 1`. -/
theorem lanczosAlpha_unrescaled_eq_polyLanczosAlpha {𝒜 : Tensor4 R N N M} {v w : Fin N → R}
    {n k : ℕ} (hbf : IsBreakdownFreeLanczos 𝒜 v w (fun _ ↦ 1) n) (hk : k ≤ n) :
    lanczosAlpha 𝒜 v w (fun _ ↦ 1) k =
      polyLanczosAlpha (tensorBlockForm 𝒜 (v ⊗ᵢ 1) (dualVecToHyperVec w 1)) k :=
  (unrescaled_bridge_aux 𝒜 v w hbf hk).2.2.1

/-- Agreement of `lanczosBeta` and `polyLanczosBeta` when `γ = fun _ ↦ 1`. -/
theorem lanczosBeta_unrescaled_eq_polyLanczosBeta {𝒜 : Tensor4 R N N M} {v w : Fin N → R}
    {n k : ℕ} (hbf : IsBreakdownFreeLanczos 𝒜 v w (fun _ ↦ 1) n) (hk : k ≤ n) :
    lanczosBeta 𝒜 v w (fun _ ↦ 1) k =
      polyLanczosBeta (tensorBlockForm 𝒜 (v ⊗ᵢ 1) (dualVecToHyperVec w 1)) k :=
  (unrescaled_bridge_aux 𝒜 v w hbf hk).2.2.2

end UnrescaledBridge

/-! ### Jacobi Basis Representation and Counterexamples -/

private lemma jacobi_step_primal {R : Type*} [Ring R] {M n : ℕ}
    (α β : ℕ → Matrix (Fin M) (Fin M) R) {k : ℕ} (hk : k + 1 < n) :
    jacobiTensor n α β (fun _ ↦ 1) ⋆ᵥ unitHyperVec n M ⟨k, by omega⟩ -
      unitHyperVec n M ⟨k, by omega⟩ ×ᵥ α k -
      (if h0 : k = 0 then 0 else unitHyperVec n M ⟨k - 1, by omega⟩) =
      unitHyperVec n M ⟨k + 1, hk⟩ ×ᵥ β (k + 1) := by
  funext j
  have hact : (jacobiTensor n α β (fun _ ↦ 1) ⋆ᵥ unitHyperVec n M ⟨k, by omega⟩) j =
      jacobiTensor n α β (fun _ ↦ 1) j ⟨k, by omega⟩ := by
    simp only [starTensorHyperVec_apply, unitHyperVec_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hprev : (if h0 : k = 0 then (0 : HyperVec R n M)
      else unitHyperVec n M ⟨k - 1, by omega⟩) j = if k = j.1 + 1 then 1 else 0 := by
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceDIte, Pi.zero_apply]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)).symm
    · simp only [hk0, ↓reduceDIte, unitHyperVec_apply, Fin.ext_iff]
      split_ifs <;> first | omega | rfl
  rw [Pi.sub_apply, Pi.sub_apply, hact, hyperVecMatRight_apply, hyperVecMatRight_apply,
    jacobiTensor_apply, hprev, unitHyperVec_apply, unitHyperVec_apply]
  simp only [Fin.ext_iff, ite_mul, one_mul, zero_mul]
  by_cases hj1 : j.1 = k
  · rw [hj1]; split_ifs <;> first | omega | abel_nf
  · by_cases hj2 : j.1 = k + 1
    · rw [hj2]; split_ifs <;> first | omega | abel_nf
    · split_ifs <;> first | omega | abel_nf

private lemma jacobi_step_dual {R : Type*} [Ring R] {M n : ℕ}
    (α β : ℕ → Matrix (Fin M) (Fin M) R) {k : ℕ} (hk : k + 1 < n) :
    unitHyperVec n M ⟨k, by omega⟩ ᵥ⋆ jacobiTensor n α β (fun _ ↦ 1) -
      α k ᵥ× unitHyperVec n M ⟨k, by omega⟩ -
      (if h0 : k = 0 then 0 else β k ᵥ× unitHyperVec n M ⟨k - 1, by omega⟩) =
      unitHyperVec n M ⟨k + 1, hk⟩ := by
  funext j
  have hact : (unitHyperVec n M ⟨k, by omega⟩ ᵥ⋆ jacobiTensor n α β (fun _ ↦ 1)) j =
      jacobiTensor n α β (fun _ ↦ 1) ⟨k, by omega⟩ j := by
    simp only [starHyperVecTensor_apply, unitHyperVec_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hprev : (if h0 : k = 0 then (0 : HyperVec R n M)
      else β k ᵥ× unitHyperVec n M ⟨k - 1, by omega⟩) j = if k = j.1 + 1 then β k else 0 := by
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceDIte, Pi.zero_apply]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)).symm
    · simp only [hk0, ↓reduceDIte, hyperVecMatLeft_apply, unitHyperVec_apply, Fin.ext_iff]
      split_ifs <;> first | omega | simp only [mul_one, mul_zero]
  rw [Pi.sub_apply, Pi.sub_apply, hact, hyperVecMatLeft_apply, jacobiTensor_apply, hprev,
    unitHyperVec_apply, unitHyperVec_apply]
  simp only [Fin.ext_iff, mul_ite, mul_one, mul_zero]
  by_cases hj1 : j.1 = k
  · rw [hj1]; split_ifs <;> first | omega | abel_nf
  · by_cases hj2 : j.1 = k + 1
    · rw [hj2]; split_ifs <;> first | omega | abel_nf
    · split_ifs <;> first | omega | abel_nf

private lemma tridiag3_step0 (δ : ℕ → Matrix (Fin 2) (Fin 2) ℂ) (hδ0 : δ 0 = 0) :
    jacobiTensor 3 δ (fun _ ↦ 1) (fun _ ↦ 1) ⋆ᵥ unitHyperVec 3 2 0 = unitHyperVec 3 2 1 ∧
      unitHyperVec 3 2 0 ᵥ⋆ jacobiTensor 3 δ (fun _ ↦ 1) (fun _ ↦ 1) = unitHyperVec 3 2 1 := by
  have hp := jacobi_step_primal δ (fun _ ↦ 1) (k := 0) (n := 3) (by omega)
  simp only [hδ0, hyperVecMatRight_zero, sub_zero, ↓reduceDIte, hyperVecMatRight_one] at hp
  have hd := jacobi_step_dual δ (fun _ ↦ 1) (k := 0) (n := 3) (by omega)
  simp only [hδ0, zero_hyperVecMatLeft, sub_zero, ↓reduceDIte] at hd
  exact ⟨hp, hd⟩

private lemma tridiag3_lanczos_data :
    let 𝒜 : Tensor4 ℂ 3 3 2 := jacobiTensor 3 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)
    let v : Fin 3 → ℂ := Pi.single 0 1
    let B := tensorBlockForm 𝒜 (v ⊗ᵢ 1) (dualVecToHyperVec v 1)
    (𝒜 ⋆ᵥ unitHyperVec 3 2 0 = unitHyperVec 3 2 1) ∧
    (unitHyperVec 3 2 0 ᵥ⋆ 𝒜 = unitHyperVec 3 2 1) ∧
    IsBreakdownFreeLanczos 𝒜 v v (fun _ ↦ 1) 3 ∧
    polyLanczosAlpha B 0 = 0 ∧ polyLanczosAlpha B 1 = 0 ∧
    polyLanczosBeta B 1 = 1 ∧ polyLanczosBeta B 2 = 1 ∧
    B 1 1 = 1 ∧ IsUnit (polyLanczosBeta B 1) ∧ IsUnit (polyLanczosBeta B 2) ∧
    IsBiorthonormalPolyPair B (polyLanczosP B) (polyLanczosQ B) 3 := by
  let 𝒜 : Tensor4 ℂ 3 3 2 := jacobiTensor 3 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)
  let v : Fin 3 → ℂ := Pi.single 0 1
  have hV0 : v ⊗ᵢ (1 : Matrix (Fin 2) (Fin 2) ℂ) = unitHyperVec 3 2 0 :=
    (unitHyperVec_def 3 2 0).symm
  have hW0 := dualVecToHyperVec_single_one_eq_unitHyperVec (R := ℂ) 3 2 0
  obtain ⟨hAE0, hE0A⟩ := tridiag3_step0 (fun _ ↦ 0) rfl
  have hα0 : lanczosAlpha 𝒜 v v (fun _ ↦ 1) 0 = 0 := by
    rw [lanczosAlpha_def, lanczosW_zero, lanczosV_zero, hW0, hV0, hAE0,
      unitHyperVec_starHyperVecInner_unitHyperVec]; simp
  have hVH1 : lanczosVHat 𝒜 v v (fun _ ↦ 1) 1 = unitHyperVec 3 2 1 := by
    rw [lanczosVHat_succ, lanczosV_zero, hV0, hAE0, hα0, hyperVecMatRight_zero]
    simp only [sub_zero, ↓reduceIte]
  have hWH1 : lanczosWHat 𝒜 v v (fun _ ↦ 1) 1 = unitHyperVec 3 2 1 := by
    rw [lanczosWHat_succ, lanczosW_zero, hW0, hE0A, hα0, zero_hyperVecMatLeft]
    simp only [sub_zero, ↓reduceIte]
  have hβ1 : lanczosBeta 𝒜 v v (fun _ ↦ 1) 1 = 1 := by
    rw [lanczosBeta_succ, inv_one_matrix, one_mul, hWH1, hVH1,
      unitHyperVec_starHyperVecInner_unitHyperVec]; simp
  have hV1 : lanczosV 𝒜 v v (fun _ ↦ 1) 1 = unitHyperVec 3 2 1 := by
    rw [lanczosV_succ, hVH1, hβ1, inv_one_matrix, hyperVecMatRight_one]
  have hW1 : lanczosW 𝒜 v v (fun _ ↦ 1) 1 = unitHyperVec 3 2 1 := by
    rw [lanczosW_succ, inv_one_matrix, one_hyperVecMatLeft, hWH1]
  have hAE1 : 𝒜 ⋆ᵥ unitHyperVec 3 2 1 - unitHyperVec 3 2 0 = unitHyperVec 3 2 2 := by
    have h1 := jacobi_step_primal (R := ℂ) (M := 2) (n := 3) (fun _ ↦ 0) (fun _ ↦ 1) (k := 1)
      (by omega)
    simp only [hyperVecMatRight_zero, sub_zero, one_ne_zero, ↓reduceDIte,
      hyperVecMatRight_one] at h1
    exact h1
  have hE1A : unitHyperVec 3 2 1 ᵥ⋆ 𝒜 - unitHyperVec 3 2 0 = unitHyperVec 3 2 2 := by
    have h1 := jacobi_step_dual (R := ℂ) (M := 2) (n := 3) (fun _ ↦ 0) (fun _ ↦ 1) (k := 1)
      (by omega)
    simp only [zero_hyperVecMatLeft, sub_zero, one_ne_zero, ↓reduceDIte,
      one_hyperVecMatLeft] at h1
    exact h1
  have hα1 : lanczosAlpha 𝒜 v v (fun _ ↦ 1) 1 = 0 := by
    rw [lanczosAlpha_def, hW1, hV1, sub_eq_iff_eq_add.mp hAE1, starHyperVecInner_add,
      unitHyperVec_starHyperVecInner_unitHyperVec, unitHyperVec_starHyperVecInner_unitHyperVec]
    simp
  have hVH2 : lanczosVHat 𝒜 v v (fun _ ↦ 1) 2 = unitHyperVec 3 2 2 := by
    rw [lanczosVHat_succ, hV1, hα1, hyperVecMatRight_zero, sub_zero]
    simpa only [one_ne_zero, ↓reduceIte, Nat.sub_self, lanczosV_zero, hV0, hyperVecMatRight_one]
      using hAE1
  have hWH2 : lanczosWHat 𝒜 v v (fun _ ↦ 1) 2 = unitHyperVec 3 2 2 := by
    rw [lanczosWHat_succ, hW1, hα1, zero_hyperVecMatLeft, sub_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, Nat.sub_self, hβ1, one_hyperVecMatLeft,
      lanczosW_zero, hW0]
    exact hE1A
  have hβ2 : lanczosBeta 𝒜 v v (fun _ ↦ 1) 2 = 1 := by
    rw [lanczosBeta_succ, inv_one_matrix, one_mul, hWH2, hVH2,
      unitHyperVec_starHyperVecInner_unitHyperVec]; simp
  have hbf : IsBreakdownFreeLanczos 𝒜 v v (fun _ ↦ 1) 3 := by
    rw [isBreakdownFreeLanczos_def]
    refine ⟨by simp [v, dotProduct, Fin.sum_univ_three], fun k hk1 hk3 ↦ ?_⟩
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
    · exact ⟨isUnit_one, by rw [hβ1]; exact isUnit_one⟩
    · exact ⟨isUnit_one, by rw [hβ2]; exact isUnit_one⟩
  let B := tensorBlockForm 𝒜 (v ⊗ᵢ 1) (dualVecToHyperVec v 1)
  have hpα0 : polyLanczosAlpha B 0 = 0 := by
    rw [← lanczosAlpha_unrescaled_eq_polyLanczosAlpha hbf (by omega), hα0]
  have hpα1 : polyLanczosAlpha B 1 = 0 := by
    rw [← lanczosAlpha_unrescaled_eq_polyLanczosAlpha hbf (by omega), hα1]
  have hpβ1 : polyLanczosBeta B 1 = 1 := by
    rw [← lanczosBeta_unrescaled_eq_polyLanczosBeta hbf (by omega), hβ1]
  have hpβ2 : polyLanczosBeta B 2 = 1 := by
    rw [← lanczosBeta_unrescaled_eq_polyLanczosBeta hbf (by omega), hβ2]
  have hu1 : IsUnit (polyLanczosBeta B 1) := by rw [hpβ1]; exact isUnit_one
  have hu2 : IsUnit (polyLanczosBeta B 2) := by rw [hpβ2]; exact isUnit_one
  have hB11 : B 1 1 = 1 := by
    dsimp only [B]
    rw [tensorBlockForm_def, hV0, hW0, dualPolyTensorEval_one, polyTensorEval_one,
      starHyperVecTensor_starTensorId, starTensorId_starTensorHyperVec,
      unitHyperVec_starHyperVecInner_unitHyperVec]; simp
  have hbio : IsBiorthonormalPolyPair B (polyLanczosP B) (polyLanczosQ B) 3 :=
    polyLanczos_isBiorthonormalPolyPair
      (tensorBlockForm_vecToHyperVec_isSesquilinearBlockForm 𝒜 v v)
      (tensorBlockForm_isShiftInvariantBlockForm 𝒜 _ _) hB11 fun r hr1 hr2 ↦ by
        obtain rfl | rfl : r = 1 ∨ r = 2 := by omega
        exacts [hu1, hu2]
  exact ⟨hAE0, hE0A, hbf, hpα0, hpα1, hpβ1, hpβ2, hB11, hu1, hu2, hbio⟩

section JacobiBasis

variable {R : Type*} [CommRing R] [StarRing R] {M : ℕ}

/-- Coordinate unit hypervector representation `E_{i+1} = p_i(𝒯_n) ⋆ᵥ E_1` and
`E_{i+1}^D = E_1^D ᵥ⋆ q_i^D(𝒯_n)` for `0 ≤ i < n`. -/
theorem unitHyperVec_eq_polyTensorEval_jacobiTensor
    (B : MatrixPoly R M → MatrixPoly R M → Matrix (Fin M) (Fin M) R) {n : ℕ} (hn : 1 ≤ n)
    (hunit : ∀ r, 1 ≤ r → r < n → IsUnit (polyLanczosBeta B r)) {i : ℕ} (hi : i < n) :
    let 𝒯 := jacobiTensor n (polyLanczosAlpha B) (polyLanczosBeta B) (fun _ ↦ 1)
    unitHyperVec n M ⟨i, hi⟩ = polyTensorEval 𝒯 (polyLanczosP B i) ⋆ᵥ unitHyperVec n M ⟨0, hn⟩ ∧
      unitHyperVec n M ⟨i, hi⟩ =
        unitHyperVec n M ⟨0, hn⟩ ᵥ⋆ dualPolyTensorEval 𝒯 (polyLanczosQ B i) := by
  intro 𝒯
  have hcommW : ∀ (μ : Matrix (Fin M) (Fin M) R) (𝒬 : Tensor4 R n n M),
      unitHyperVec n M ⟨0, hn⟩ ᵥ⋆ (μ ₜ× 𝒬) = μ ᵥ× (unitHyperVec n M ⟨0, hn⟩ ᵥ⋆ 𝒬) := fun μ 𝒬 ↦ by
    rw [← dualVecToHyperVec_single_one_eq_unitHyperVec,
      starHyperVecTensor_dualVecToHyperVec_tensorMatLeft]
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | k
    · exact ⟨by simp only [polyLanczosP_zero, polyTensorEval_one, starTensorId_starTensorHyperVec],
        by simp only [polyLanczosQ_zero, dualPolyTensorEval_one, starHyperVecTensor_starTensorId]⟩
    · obtain ⟨hPk, hQk⟩ := ih k (Nat.lt_succ_self k) (by omega)
      refine ⟨?_, ?_⟩
      · rw [polyLanczosP_succ, polyTensorEval_mul_C, unitHyperVec_def n M ⟨0, hn⟩,
          starTensorHyperVec_tensorMatRight_vecToHyperVec, ← unitHyperVec_def, polyTensorEval_sub,
          polyTensorEval_sub, polyTensorEval_X_mul, polyTensorEval_mul_C, sub_starTensorHyperVec,
          sub_starTensorHyperVec, starTensorHyperVec_assoc, unitHyperVec_def n M ⟨0, hn⟩,
          starTensorHyperVec_tensorMatRight_vecToHyperVec, ← unitHyperVec_def, ← hPk]
        have hmid : polyTensorEval 𝒯 (if k = 0 then 0 else polyLanczosP B (k - 1)) ⋆ᵥ
            unitHyperVec n M ⟨0, hn⟩ =
            if h0 : k = 0 then 0 else unitHyperVec n M ⟨k - 1, by omega⟩ := by
          by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceIte, ↓reduceDIte, polyTensorEval_zero, zero_starTensorHyperVec]
          · simp only [hk0, ↓reduceIte, ↓reduceDIte, ← (ih (k - 1) (by omega) (by omega)).1]
        rw [hmid, jacobi_step_primal _ _ hi, hyperVecMatRight_hyperVecMatRight,
          mul_inv_of_isUnit (hunit (k + 1) (by omega) hi), hyperVecMatRight_one]
      · rw [polyLanczosQ_succ, dualPolyTensorEval_sub, dualPolyTensorEval_sub,
          dualPolyTensorEval_X_mul, dualPolyTensorEval_mul_C, Matrix.conjTranspose_conjTranspose,
          starHyperVecTensor_sub, starHyperVecTensor_sub, starHyperVecTensor_assoc, hcommW, ← hQk]
        have hmid : unitHyperVec n M ⟨0, hn⟩ ᵥ⋆ dualPolyTensorEval 𝒯
            (if k = 0 then 0 else polyLanczosQ B (k - 1) * Polynomial.C (polyLanczosBeta B k)ᴴ) =
            if h0 : k = 0 then 0 else polyLanczosBeta B k ᵥ×
              unitHyperVec n M ⟨k - 1, by omega⟩ := by
          by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceIte, ↓reduceDIte, dualPolyTensorEval_zero,
              starHyperVecTensor_zero]
          · simp only [hk0, ↓reduceIte, ↓reduceDIte, dualPolyTensorEval_mul_C,
              Matrix.conjTranspose_conjTranspose, hcommW, ← (ih (k - 1) (by omega) (by omega)).2]
        rw [hmid, jacobi_step_dual _ _ hi]

/-- Biorthonormality of `polyLanczosP B` and `polyLanczosQ B` up to length `n` (`0 ≤ i, j < n`)
with respect to `jacobiBlockForm 𝒯_n hn`. -/
theorem jacobiBlockForm_isBiorthonormalPolyPair
    (B : MatrixPoly R M → MatrixPoly R M → Matrix (Fin M) (Fin M) R) {n : ℕ} (hn : 1 ≤ n)
    (hunit : ∀ r, 1 ≤ r → r < n → IsUnit (polyLanczosBeta B r)) :
    IsBiorthonormalPolyPair
      (jacobiBlockForm (jacobiTensor n (polyLanczosAlpha B) (polyLanczosBeta B) (fun _ ↦ 1)) hn)
      (polyLanczosP B) (polyLanczosQ B) n := by
  intro i j hi hj
  rw [jacobiBlockForm_def, tensorBlockForm_def,
    ← (unitHyperVec_eq_polyTensorEval_jacobiTensor B hn hunit hi).2,
    ← (unitHyperVec_eq_polyTensorEval_jacobiTensor B hn hunit hj).1,
    unitHyperVec_starHyperVecInner_unitHyperVec]
  simp only [Fin.ext_iff]

/-- Breakdown-free counterexample over `ℂ` (`N = 3, n = 2, M = 2`) showing that although
`p_0, p_1, p_2` and `q_0, q_1, q_2` are biorthonormal with respect to `[·, ·]_𝒜` with `β_1, β_2`
invertible, `[q_2, p_2]_2 = 0 ≠ I_2` at the boundary index `i = j = n = 2`. -/
theorem jacobiBlockForm_index_n_counterexample :
    ∃ (𝒜 : Tensor4 ℂ 3 3 2) (v w : Fin 3 → ℂ),
      IsBreakdownFreeLanczos 𝒜 v w (fun _ ↦ 1) 3 ∧
      let B := tensorBlockForm 𝒜 (v ⊗ᵢ 1) (dualVecToHyperVec w 1)
      IsBiorthonormalPolyPair B (polyLanczosP B) (polyLanczosQ B) 3 ∧
      IsUnit (polyLanczosBeta B 1) ∧ IsUnit (polyLanczosBeta B 2) ∧
      let 𝒯₂ := jacobiTensor 2 (polyLanczosAlpha B) (polyLanczosBeta B) (fun _ ↦ 1)
      jacobiBlockForm 𝒯₂ (by omega) (polyLanczosQ B 2) (polyLanczosP B 2) = 0 ∧
      jacobiBlockForm 𝒯₂ (by omega) (polyLanczosQ B 2) (polyLanczosP B 2) ≠ 1 := by
  let 𝒜 : Tensor4 ℂ 3 3 2 := jacobiTensor 3 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)
  let v : Fin 3 → ℂ := Pi.single 0 1
  obtain ⟨_, _, hbf, hpα0, hpα1, hpβ1, hpβ2, _, hu1, hu2, hbioB⟩ := tridiag3_lanczos_data
  let B := tensorBlockForm 𝒜 (v ⊗ᵢ 1) (dualVecToHyperVec v 1)
  let 𝒯₂ := jacobiTensor 2 (polyLanczosAlpha B) (polyLanczosBeta B) (fun _ ↦ 1)
  have hzero : jacobiBlockForm 𝒯₂ (by omega) (polyLanczosQ B 2) (polyLanczosP B 2) = 0 := by
    have hp1 : polyLanczosP B 1 = Polynomial.X := by
      rw [polyLanczosP_succ, polyLanczosP_zero, hpα0, hpβ1, inv_one_matrix]; simp
    have hp2 : polyLanczosP B 2 = Polynomial.X ^ 2 - 1 := by
      rw [polyLanczosP_succ, hp1, hpα1, hpβ2, inv_one_matrix, pow_two]; simp
    have hT0 : 𝒯₂ ⋆ᵥ unitHyperVec 2 2 0 = unitHyperVec 2 2 1 := by
      have h0 := jacobi_step_primal (polyLanczosAlpha B) (polyLanczosBeta B) (k := 0) (n := 2)
        (by omega)
      rw [hpα0, hyperVecMatRight_zero, sub_zero, dite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        sub_zero, hpβ1, hyperVecMatRight_one] at h0
      exact h0
    have hT1 : 𝒯₂ ⋆ᵥ unitHyperVec 2 2 1 = unitHyperVec 2 2 0 := by
      funext j
      rw [starTensorHyperVec_apply, Fin.sum_univ_two]
      fin_cases j
      · simp only [𝒯₂, unitHyperVec_apply, Fin.isValue, Fin.zero_eta, Fin.reduceEq, ↓reduceIte,
          mul_zero, zero_add, mul_one]
        exact jacobiTensor_superdiag (polyLanczosAlpha B) (polyLanczosBeta B) (fun _ ↦ 1) rfl
      · simp only [𝒯₂, unitHyperVec_apply, Fin.isValue, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
          mul_zero, zero_add, mul_one]
        rw [jacobiTensor_diag]
        exact hpα1
    have heval : polyTensorEval 𝒯₂ (polyLanczosP B 2) ⋆ᵥ unitHyperVec 2 2 ⟨0, by omega⟩ = 0 := by
      change polyTensorEval 𝒯₂ (polyLanczosP B 2) ⋆ᵥ unitHyperVec 2 2 0 = 0
      rw [hp2, polyTensorEval_sub, polyTensorEval_X_pow, polyTensorEval_one,
        sub_starTensorHyperVec, starTensorId_starTensorHyperVec, starTensorPow_succ',
        starTensorPow_one, starTensorHyperVec_assoc, hT0, hT1, sub_self]
    rw [jacobiBlockForm_def, tensorBlockForm_def, heval, starHyperVecInner_zero]
  exact ⟨𝒜, v, v, hbf, hbioB, hu1, hu2, hzero, fun h01 ↦
    zero_ne_one (congr_fun (congr_fun (hzero ▸ h01) 0) 0)⟩

end JacobiBasis

/-! ### Moment Matching for Shared Biorthonormal Polynomials -/

private lemma poly_eq_sum_range_of_coeff_zero {R : Type*} [Semiring R] {M : ℕ}
    {p : MatrixPoly R M} {m : ℕ} (hp : ∀ a, m < a → p.coeff a = 0) :
    p = ∑ a ∈ Finset.range (m + 1), Polynomial.monomial a (p.coeff a) := by
  conv_lhs => rw [p.as_sum_support]
  refine Finset.sum_subset (fun a ha ↦ Finset.mem_range.mpr ?_) fun a _ ha ↦ by
    rw [Polynomial.notMem_support_iff.mp ha, Polynomial.monomial_zero_right]
  by_contra! hle
  exact Polynomial.mem_support_iff.mp ha (hp a (by omega))

section MomentMatching

variable {R : Type*} [CommRing R] [StarRing R] {M : ℕ}

private lemma blockForm_X_mul_eq_sum_range
    {B B₀ : MatrixPoly R M → MatrixPoly R M → Matrix (Fin M) (Fin M) R}
    (hB : IsSesquilinearBlockForm B) (hshift : IsShiftInvariantBlockForm B) (i j : ℕ) :
    B (polyLanczosQ B₀ i) (Polynomial.X * polyLanczosP B₀ j) =
      ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        ((polyLanczosQ B₀ i).coeff a)ᴴ * blockFormMoment B (a + (b + 1)) *
          (polyLanczosP B₀ j).coeff b := by
  conv_lhs =>
    rw [poly_eq_sum_range_of_coeff_zero (fun a ha ↦ polyLanczosQ_coeff_eq_zero_of_lt B₀ ha),
      poly_eq_sum_range_of_coeff_zero (fun b hb ↦ polyLanczosP_coeff_eq_zero_of_lt B₀ hb),
      Finset.mul_sum]
  rw [hB.sum_left]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hB.sum_right]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [monomial_eq_X_pow_mul_C, monomial_eq_X_pow_mul_C, ← mul_assoc, ← pow_succ', hB.1,
    hshift.apply_X_pow]

private lemma moment_step_of_apply_X_mul_eq
    {B₁ B₂ : MatrixPoly R M → MatrixPoly R M → Matrix (Fin M) (Fin M) R}
    (hB₁ : IsSesquilinearBlockForm B₁) (hshift₁ : IsShiftInvariantBlockForm B₁)
    (hB₂ : IsSesquilinearBlockForm B₂) (hshift₂ : IsShiftInvariantBlockForm B₂) {i j : ℕ}
    (heq : B₁ (polyLanczosQ B₁ i) (Polynomial.X * polyLanczosP B₁ j) =
      B₂ (polyLanczosQ B₁ i) (Polynomial.X * polyLanczosP B₁ j))
    (hmom : ∀ m < i + j + 1, blockFormMoment B₁ m = blockFormMoment B₂ m)
    (hu : IsUnit ((polyLanczosP B₁ j).coeff j)) :
    blockFormMoment B₁ (i + j + 1) = blockFormMoment B₂ (i + j + 1) := by
  rw [blockForm_X_mul_eq_sum_range hB₁ hshift₁, blockForm_X_mul_eq_sum_range hB₂ hshift₂,
    Finset.sum_range_succ _ i, Finset.sum_range_succ _ i] at heq
  have hlow_a :
      (∑ a ∈ Finset.range i, ∑ b ∈ Finset.range (j + 1),
        ((polyLanczosQ B₁ i).coeff a)ᴴ * blockFormMoment B₁ (a + (b + 1)) *
          (polyLanczosP B₁ j).coeff b) =
      ∑ a ∈ Finset.range i, ∑ b ∈ Finset.range (j + 1),
        ((polyLanczosQ B₁ i).coeff a)ᴴ * blockFormMoment B₂ (a + (b + 1)) *
          (polyLanczosP B₁ j).coeff b :=
    Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ by
      rw [Finset.mem_range] at ha hb; rw [hmom (a + (b + 1)) (by omega)]
  rw [hlow_a] at heq
  replace heq := add_left_cancel heq
  rw [Finset.sum_range_succ _ j, Finset.sum_range_succ _ j] at heq
  have hlow_b :
      (∑ b ∈ Finset.range j, ((polyLanczosQ B₁ i).coeff i)ᴴ * blockFormMoment B₁ (i + (b + 1)) *
          (polyLanczosP B₁ j).coeff b) =
      ∑ b ∈ Finset.range j, ((polyLanczosQ B₁ i).coeff i)ᴴ * blockFormMoment B₂ (i + (b + 1)) *
          (polyLanczosP B₁ j).coeff b :=
    Finset.sum_congr rfl fun b hb ↦ by
      rw [Finset.mem_range] at hb; rw [hmom (i + (b + 1)) (by omega)]
  rw [hlow_b] at heq
  replace heq := add_left_cancel heq
  simp only [polyLanczosQ_coeff_self, Matrix.conjTranspose_one, one_mul, ← add_assoc] at heq
  simpa only [Matrix.mul_assoc, mul_inv_of_isUnit hu, mul_one] using
    congrArg (· * ((polyLanczosP B₁ j).coeff j)⁻¹) heq

/-- Moment-matching theorem for two shift-invariant sesquilinear block forms sharing the
biorthonormal polynomials `p_0, …, p_{n-1}` and `q_0, …, q_{n-1}`:
moments `0 ≤ k ≤ 2n - 2` always match, and all `2n` moments `0 ≤ k < 2n` match whenever
`[q_{n-1}, X * p_{n-1}]` agrees. -/
theorem moments_eq_of_isBiorthonormalPolyPair
    {B₁ B₂ : MatrixPoly R M → MatrixPoly R M → Matrix (Fin M) (Fin M) R}
    (hB₁ : IsSesquilinearBlockForm B₁) (hshift₁ : IsShiftInvariantBlockForm B₁)
    (hB₂ : IsSesquilinearBlockForm B₂) (hshift₂ : IsShiftInvariantBlockForm B₂)
    (h1 : B₁ 1 1 = 1) (h2 : B₂ 1 1 = 1) {n : ℕ} (hn : 1 ≤ n)
    (hunit : ∀ r, 1 ≤ r → r < n → IsUnit (polyLanczosBeta B₁ r))
    (hbio₂ : IsBiorthonormalPolyPair B₂ (polyLanczosP B₁) (polyLanczosQ B₁) n) :
    (∀ k, k + 1 < 2 * n → blockFormMoment B₁ k = blockFormMoment B₂ k) ∧
      (B₁ (polyLanczosQ B₁ (n - 1)) (Polynomial.X * polyLanczosP B₁ (n - 1)) =
          B₂ (polyLanczosQ B₁ (n - 1)) (Polynomial.X * polyLanczosP B₁ (n - 1)) →
        ∀ k < 2 * n, blockFormMoment B₁ k = blockFormMoment B₂ k) := by
  have hbio₁ : IsBiorthonormalPolyPair B₁ (polyLanczosP B₁) (polyLanczosQ B₁) n := by
    have h := polyLanczos_isBiorthonormalPolyPair hB₁ hshift₁ h1 (n := n - 1) fun r hr1 hrn ↦
      hunit r hr1 (by omega)
    rwa [Nat.sub_add_cancel hn] at h
  have hXeq : ∀ {i j : ℕ}, i < n → j + 1 < n →
      B₁ (polyLanczosQ B₁ i) (Polynomial.X * polyLanczosP B₁ j) =
        B₂ (polyLanczosQ B₁ i) (Polynomial.X * polyLanczosP B₁ j) := by
    intro i j hi hj
    have hrec : Polynomial.X * polyLanczosP B₁ j =
        polyLanczosP B₁ (j + 1) * Polynomial.C (polyLanczosBeta B₁ (j + 1)) +
          polyLanczosP B₁ j * Polynomial.C (polyLanczosAlpha B₁ j) +
          (if j = 0 then 0 else polyLanczosP B₁ (j - 1)) := by
      rw [polyLanczosP_mul_C_beta (hunit (j + 1) (by omega) hj)]; abel
    rw [hrec, hB₁.add_right, hB₁.add_right, hB₁.mul_C_right, hB₁.mul_C_right,
      hB₂.add_right, hB₂.add_right, hB₂.mul_C_right, hB₂.mul_C_right,
      hbio₁ i (j + 1) hi hj, hbio₂ i (j + 1) hi hj,
      hbio₁ i j hi (by omega), hbio₂ i j hi (by omega)]
    congr 1; split_ifs
    · rw [hB₁.zero_right, hB₂.zero_right]
    · rw [hbio₁ i (j - 1) hi (by omega), hbio₂ i (j - 1) hi (by omega)]
  have hpart1 : ∀ k, k + 1 < 2 * n → blockFormMoment B₁ k = blockFormMoment B₂ k := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; rcases k with _ | m
      · simp only [blockFormMoment_def, pow_zero, h1, h2]
      · rw [(by omega : m + 1 = (m + 1) / 2 + m / 2 + 1)]
        exact moment_step_of_apply_X_mul_eq hB₁ hshift₁ hB₂ hshift₂
          (hXeq (by omega) (by omega)) (fun l hl ↦ ih l (by omega) (by omega))
          (isUnit_polyLanczosP_coeff_self fun r hr1 hrj ↦ hunit r hr1 (by omega))
  refine ⟨hpart1, fun htop k hk ↦ ?_⟩
  by_cases hk' : k + 1 < 2 * n
  · exact hpart1 k hk'
  · rw [(by omega : k = (n - 1) + (n - 1) + 1)]
    exact moment_step_of_apply_X_mul_eq hB₁ hshift₁ hB₂ hshift₂ htop
      (fun l hl ↦ hpart1 l (by omega))
      (isUnit_polyLanczosP_coeff_self fun r hr1 hrn ↦ hunit r hr1 (by omega))

/-- For `𝒯_n = jacobiTensor n (polyLanczosAlpha B) (polyLanczosBeta B) (fun _ ↦ 1)`, the top
diagonal evaluation `[q_{n-1}, X * p_{n-1}]_n` automatically equals `polyLanczosAlpha B (n - 1)`. -/
theorem jacobiBlockForm_apply_top_eq
    (B : MatrixPoly R M → MatrixPoly R M → Matrix (Fin M) (Fin M) R) {n : ℕ} (hn : 1 ≤ n)
    (hunit : ∀ r, 1 ≤ r → r < n → IsUnit (polyLanczosBeta B r)) :
    let 𝒯 := jacobiTensor n (polyLanczosAlpha B) (polyLanczosBeta B) (fun _ ↦ 1)
    jacobiBlockForm 𝒯 hn (polyLanczosQ B (n - 1)) (Polynomial.X * polyLanczosP B (n - 1)) =
      B (polyLanczosQ B (n - 1)) (Polynomial.X * polyLanczosP B (n - 1)) := by
  intro 𝒯
  have hE := unitHyperVec_eq_polyTensorEval_jacobiTensor B hn hunit (by omega : n - 1 < n)
  rw [jacobiBlockForm_def, tensorBlockForm_def, polyTensorEval_X_mul, starTensorHyperVec_assoc,
    ← hE.2, ← hE.1, unitHyperVec_starHyperVecInner_starTensorHyperVec_unitHyperVec]
  dsimp only [𝒯]; rw [jacobiTensor_diag, polyLanczosAlpha_def]

/-- Polynomial proof of the unrescaled (`γ = fun _ ↦ 1`) matching moment property via biorthonormal
matrix polynomials and block forms. -/
theorem lanczos_matching_moment_via_polynomials {N n : ℕ}
    {𝒜 : Tensor4 R N N M} {v w : Fin N → R}
    (hbf : IsBreakdownFreeLanczos 𝒜 v w (fun _ ↦ 1) n) (hn : 1 ≤ n) {k : ℕ} (hk : k < 2 * n) :
    dualVecToHyperVec w (1 : Matrix (Fin M) (Fin M) R) ⋆ₕ
        (starTensorPow 𝒜 k ⋆ᵥ (v ⊗ᵢ (1 : Matrix (Fin M) (Fin M) R))) =
      unitHyperVec n M ⟨0, hn⟩ ⋆ₕ
        (starTensorPow
            (jacobiTensor n (lanczosAlpha 𝒜 v w (fun _ ↦ 1))
              (lanczosBeta 𝒜 v w (fun _ ↦ 1)) (fun _ ↦ 1)) k ⋆ᵥ
          unitHyperVec n M ⟨0, hn⟩) := by
  let B := tensorBlockForm 𝒜 (v ⊗ᵢ 1) (dualVecToHyperVec w 1)
  let 𝒯 := jacobiTensor n (polyLanczosAlpha B) (polyLanczosBeta B) (fun _ ↦ 1)
  have hT_eq : jacobiTensor n (lanczosAlpha 𝒜 v w (fun _ ↦ 1))
      (lanczosBeta 𝒜 v w (fun _ ↦ 1)) (fun _ ↦ 1) = 𝒯 := by
    ext i₁ i₂ j₁ j₂; simp only [𝒯, jacobiTensor_apply]
    split_ifs <;> first
      | rw [lanczosAlpha_unrescaled_eq_polyLanczosAlpha hbf (Nat.le_of_lt i₁.2)]
      | rw [lanczosBeta_unrescaled_eq_polyLanczosBeta hbf (Nat.le_of_lt i₁.2)]
      | rfl
  have hunit : ∀ r, 1 ≤ r → r < n → IsUnit (polyLanczosBeta B r) := fun r hr1 hrn ↦ by
    rw [← lanczosBeta_unrescaled_eq_polyLanczosBeta hbf (Nat.le_of_lt hrn)]
    exact (((isBreakdownFreeLanczos_def 𝒜 v w (fun _ ↦ 1) n).mp hbf).2 r hr1 hrn).2
  have hB1 : B 1 1 = 1 := by
    have hwv := ((isBreakdownFreeLanczos_def 𝒜 v w (fun _ ↦ 1) n).mp hbf).1
    simp only [B, tensorBlockForm_def, dualPolyTensorEval_one, polyTensorEval_one,
      starHyperVecTensor_starTensorId, starTensorId_starTensorHyperVec,
      starHyperVecInner_dualVecToHyperVec_vecToHyperVec_one, hwv, one_smul]
  have hJ1 : jacobiBlockForm 𝒯 hn 1 1 = 1 := by
    simp only [jacobiBlockForm_def, tensorBlockForm_def, dualPolyTensorEval_one, polyTensorEval_one,
      starHyperVecTensor_starTensorId, starTensorId_starTensorHyperVec,
      unitHyperVec_starHyperVecInner_unitHyperVec, ↓reduceIte]
  rw [hT_eq, ← blockFormMoment_tensorBlockForm, ← blockFormMoment_jacobiBlockForm]
  exact (moments_eq_of_isBiorthonormalPolyPair
    (tensorBlockForm_vecToHyperVec_isSesquilinearBlockForm 𝒜 v w)
    (tensorBlockForm_isShiftInvariantBlockForm 𝒜 _ _)
    (jacobiBlockForm_isSesquilinearBlockForm 𝒯 hn)
    (jacobiBlockForm_isShiftInvariantBlockForm 𝒯 hn)
    hB1 hJ1 hn hunit (jacobiBlockForm_isBiorthonormalPolyPair B hn hunit)).2
    (jacobiBlockForm_apply_top_eq B hn hunit).symm k hk

/-- Counterexample over `ℂ` (`N = 3, n = 2, M = 2`) showing that for two general tensor block forms
`[·, ·]_𝒜` and `[·, ·]_ℬ` normalized by `[1, 1]_𝒜 = [1, 1]_ℬ = I_2`, shared biorthonormality of
`p_0, p_1` and `q_0, q_1` does NOT force equality of the top odd moment `k = 2n - 1 = 3` without
matching `[q_1, X * p_1]`. -/
theorem lemma3_top_odd_moment_counterexample :
    ∃ (𝒜 ℬ : Tensor4 ℂ 3 3 2) (v w : Fin 3 → ℂ),
      let V := v ⊗ᵢ (1 : Matrix (Fin 2) (Fin 2) ℂ)
      let W := dualVecToHyperVec w (1 : Matrix (Fin 2) (Fin 2) ℂ)
      let B𝒜 := tensorBlockForm 𝒜 V W
      let Bℬ := tensorBlockForm ℬ V W
      B𝒜 1 1 = 1 ∧ Bℬ 1 1 = 1 ∧
      IsUnit (polyLanczosBeta B𝒜 1) ∧
      IsBiorthonormalPolyPair B𝒜 (polyLanczosP B𝒜) (polyLanczosQ B𝒜) 2 ∧
      IsBiorthonormalPolyPair Bℬ (polyLanczosP B𝒜) (polyLanczosQ B𝒜) 2 ∧
      blockFormMoment B𝒜 3 ≠ blockFormMoment Bℬ 3 := by
  let 𝒜 : Tensor4 ℂ 3 3 2 := jacobiTensor 3 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)
  let ℬ : Tensor4 ℂ 3 3 2 :=
    jacobiTensor 3 (fun k ↦ if k = 1 then 1 else 0) (fun _ ↦ 1) (fun _ ↦ 1)
  let v : Fin 3 → ℂ := Pi.single 0 1
  have hV : v ⊗ᵢ (1 : Matrix (Fin 2) (Fin 2) ℂ) = unitHyperVec 3 2 0 :=
    (unitHyperVec_def 3 2 0).symm
  have hW := dualVecToHyperVec_single_one_eq_unitHyperVec (R := ℂ) 3 2 0
  obtain ⟨hAE0, hE0A, _, hpα0, _, hpβ1, _, hA11, hu1, _, hbio3⟩ := tridiag3_lanczos_data
  obtain ⟨hBE0, hE0B⟩ := tridiag3_step0 (fun k ↦ if k = 1 then 1 else 0)
    (by simp only [zero_ne_one, ↓reduceIte])
  let B𝒜 := tensorBlockForm 𝒜 (v ⊗ᵢ 1) (dualVecToHyperVec v 1)
  let Bℬ := tensorBlockForm ℬ (v ⊗ᵢ 1) (dualVecToHyperVec v 1)
  have hB11 : Bℬ 1 1 = 1 := by
    dsimp only [Bℬ]
    rw [tensorBlockForm_def, hV, hW, dualPolyTensorEval_one, polyTensorEval_one,
      starHyperVecTensor_starTensorId, starTensorId_starTensorHyperVec,
      unitHyperVec_starHyperVecInner_unitHyperVec]; simp
  have hq1 : polyLanczosQ B𝒜 1 = Polynomial.X := by
    rw [polyLanczosQ_succ, polyLanczosQ_zero, hpα0]; simp
  have hp1 : polyLanczosP B𝒜 1 = Polynomial.X := by
    rw [polyLanczosP_succ, polyLanczosP_zero, hpα0, hpβ1, inv_one_matrix]; simp
  have hbioℬ : IsBiorthonormalPolyPair Bℬ (polyLanczosP B𝒜) (polyLanczosQ B𝒜) 2 := by
    intro i j hi hj
    have hQi : dualVecToHyperVec v 1 ᵥ⋆ dualPolyTensorEval ℬ (polyLanczosQ B𝒜 i) =
        unitHyperVec 3 2 ⟨i, by omega⟩ := by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · rw [hW, polyLanczosQ_zero, dualPolyTensorEval_one, starHyperVecTensor_starTensorId]; rfl
      · rw [hW, hq1, dualPolyTensorEval_X, hE0B]; rfl
    have hPj : polyTensorEval ℬ (polyLanczosP B𝒜 j) ⋆ᵥ (v ⊗ᵢ 1) =
        unitHyperVec 3 2 ⟨j, by omega⟩ := by
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · rw [hV, polyLanczosP_zero, polyTensorEval_one, starTensorId_starTensorHyperVec]; rfl
      · rw [hV, hp1, polyTensorEval_X, hBE0]; rfl
    simp only [Bℬ, tensorBlockForm_def, hQi, hPj, unitHyperVec_starHyperVecInner_unitHyperVec,
      Fin.ext_iff]
  have hmom3 : ∀ (𝒞 : Tensor4 ℂ 3 3 2),
      𝒞 ⋆ᵥ unitHyperVec 3 2 0 = unitHyperVec 3 2 1 →
      unitHyperVec 3 2 0 ᵥ⋆ 𝒞 = unitHyperVec 3 2 1 →
      blockFormMoment (tensorBlockForm 𝒞 (v ⊗ᵢ 1) (dualVecToHyperVec v 1)) 3 = 𝒞 1 1 :=
    fun 𝒞 h1 h2 ↦ by
      rw [blockFormMoment_tensorBlockForm, hV, hW, starTensorPow_succ', starTensorPow_succ',
        starTensorPow_one, starTensorHyperVec_assoc, starTensorHyperVec_assoc, h1,
        ← starHyperVec_assoc, h2, unitHyperVec_starHyperVecInner_starTensorHyperVec_unitHyperVec]
  refine ⟨𝒜, ℬ, v, v, hA11, hB11, hu1, fun i j hi hj ↦ hbio3 i j (by omega) (by omega), hbioℬ, ?_⟩
  rw [hmom3 𝒜 hAE0 hE0A, hmom3 ℬ hBE0 hE0B]
  intro heq
  have h01 := congr_fun (congr_fun heq 0) 0
  simp only [𝒜, ℬ, jacobiTensor_diag, Fin.val_one, ↓reduceIte, Matrix.zero_apply, Matrix.one_apply,
    zero_ne_one] at h01

end MomentMatching

end Papers.arxiv_2206_03730
