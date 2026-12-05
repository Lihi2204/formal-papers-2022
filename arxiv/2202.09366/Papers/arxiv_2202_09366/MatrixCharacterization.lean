module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. P. Singh, Oinam Nilbir Singh, "k^{th}
   order Slant Hankel Operators on the Polydisk", arXiv:2202.09366,
   https://arxiv.org/abs/2202.09366, DOI: https://doi.org/10.1063/5.0137024. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09366.Definitions

/-!
# Matrix Characterization of Slant Hankel Operators on the Polydisk

This module characterizes `k`-th order slant Hankel operators on `L²(𝕋ⁿ)` (for `2 ≤ k`) via
Fourier-basis matrix elements and recursive block matrices, formalizing the matrix characterization
of slant Hankel operators under standard Lean axioms.

## Main declarations

* `isSlantHankel_iff_inner_basis` and `inner_slantHankel_basis`: characterization of `k`-th order
  slant Hankel operators via shift invariance of Fourier-basis inner products
  `⟪e_{m' + ε_j}, S e_{m - k • ε_j}⟫ = ⟪e_{m'}, S e_m⟫`.
* `operatorMatrix`, `operatorMatrix_apply`, `operatorMatrix_injective`, and
  `operatorMatrix_slantHankel`: the Fourier-basis matrix representation of a bounded linear
  operator on `L²(𝕋ⁿ)` and its explicit formula for `slantHankel k n hk φ`.
* `IsSlantHankelMatrix`, `isSlantHankelMatrix_iff_shift`, and
  `isSlantHankel_iff_isSlantHankelMatrix`: inductive block-matrix definition of `k`-th order slant
  Hankel matrices of level `n`, equivalence with the shift identity
  `B (m' + ε_j) (m - k • ε_j) = B m' m`, and equivalence between `IsSlantHankel k n hk S` and
  `IsSlantHankelMatrix k (operatorMatrix n S)`.
* `IsLiteralDisplaySlantHankelMatrix` and `counterexample_literalDisplayMatrix_three_one`:
  formalization of the literal `-2k` row-step block-matrix display in Section 2 and an explicit
  counterexample on `L²(𝕋¹)` (`k = 3`, `n = 1`) with symbol `φ(z) = z⁻³`.

## Source correspondence

Formalizes the Section 2 matrix definitions, Theorem `\ref{thm01}`, Lemma `\ref{lemma3}`, and
Theorem `\ref{mythm8}` of M. P. Singh and O. N. Singh,
*k^{th} order Slant Hankel Operators on the Polydisk*, arXiv:2202.09366.

## Formalization Notes

In Section 2, the displayed matrices for levels `1`, `2`, and `n` print row-index steps of
`-2k, -4k, ...` instead of `-k, -2k, ...` (whereas Theorem `\ref{thm01}`, Lemma `\ref{lemma3}`,
and equation `(\ref{myeqn8})` in Theorem `\ref{mythm8}` use the true row step `-k`). The predicate
`IsLiteralDisplaySlantHankelMatrix` models the literal `-2k` display and
`counterexample_literalDisplayMatrix_three_one` proves that
`slantHankel 3 1 _ (torusMonomialLInf 1 (fun _ ↦ -3))` violates it.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace ComplexInnerProductSpace
open MeasureTheory

namespace Papers.arxiv_2202_09366

/-! ### Private Helper Lemmas -/

private theorem continuousLinearMap_ext_torusFourierBasis {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [T2Space E]
    {A B : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) →L[ℂ] E}
    (h : ∀ m : Fin n → ℤ, A (torusFourierBasis n m) = B (torusFourierBasis n m)) :
    A = B := by
  ext x
  have hmem : x ∈ (Submodule.span ℂ (Set.range (torusFourierBasis n))).topologicalClosure := by
    rw [(torusFourierBasis n).dense_span]
    trivial
  have hle : (Submodule.span ℂ (Set.range (torusFourierBasis n))).topologicalClosure ≤
      LinearMap.eqLocus A.toLinearMap B.toLinearMap := by
    refine Submodule.topologicalClosure_minimal
      (Submodule.span ℂ (Set.range (torusFourierBasis n)))
      (Submodule.span_le.mpr ?_) (isClosed_eq A.continuous B.continuous)
    rintro _ ⟨m, rfl⟩
    exact h m
  exact hle hmem

private theorem inner_multiplicationOperator_torusMonomialLInf_self {n : ℕ} (r : Fin n → ℤ)
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))) :
    ⟪MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n r) f,
      MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n r) g⟫_ℂ = ⟪f, g⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, MeasureTheory.Lp.adjoint_multiplicationOperator,
    torusMonomialLInf_star, ← ContinuousLinearMap.comp_apply,
    MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator, ← torusMonomialLInf_add,
    neg_add_cancel, torusMonomialLInf_zero,
    ← map_one (algebraMap ℂ (Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n))))),
    MeasureTheory.Lp.multiplicationOperator_algebraMap, one_smul, ContinuousLinearMap.id_apply]

private theorem inner_torusFourierBasis_add_left {n : ℕ} (r m' : Fin n → ℤ)
    (g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))) :
    ⟪torusFourierBasis n (m' + r),
      MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n r) g⟫_ℂ =
      ⟪torusFourierBasis n m', g⟫_ℂ := by
  rw [add_comm m' r, ← torusMonomialLInf_smul_torusFourierBasis,
    inner_multiplicationOperator_torusMonomialLInf_self]

private theorem snoc_add_single_castSucc {r : ℕ} (u : Fin r → ℤ) (p : ℤ) (i : Fin r) :
    (Fin.snoc u p : Fin (r + 1) → ℤ) + Pi.single i.castSucc (1 : ℤ) =
      Fin.snoc (u + Pi.single i 1) p := by
  ext j
  cases j using Fin.lastCases with
  | last =>
    simp [(Fin.castSucc_ne_last i).symm]
  | cast t =>
    simp [Pi.single_apply, Fin.castSucc_inj]

private theorem snoc_sub_smul_single_castSucc {r : ℕ} (u : Fin r → ℤ) (p : ℤ) (k : ℕ)
    (i : Fin r) :
    (Fin.snoc u p : Fin (r + 1) → ℤ) - (k : ℤ) • Pi.single i.castSucc (1 : ℤ) =
      Fin.snoc (u - (k : ℤ) • Pi.single i 1) p := by
  ext j
  cases j using Fin.lastCases with
  | last =>
    simp [(Fin.castSucc_ne_last i).symm]
  | cast t =>
    simp [Pi.single_apply, Fin.castSucc_inj]

private theorem snoc_add_single_last {r : ℕ} (u : Fin r → ℤ) (p : ℤ) :
    (Fin.snoc u p : Fin (r + 1) → ℤ) + Pi.single (Fin.last r) (1 : ℤ) =
      Fin.snoc u (p + 1) := by
  ext j
  cases j using Fin.lastCases with
  | last =>
    simp
  | cast t =>
    simp [Fin.castSucc_ne_last]

private theorem snoc_sub_smul_single_last {r : ℕ} (u : Fin r → ℤ) (p : ℤ) (k : ℕ) :
    (Fin.snoc u p : Fin (r + 1) → ℤ) - (k : ℤ) • Pi.single (Fin.last r) (1 : ℤ) =
      Fin.snoc u (p - (k : ℤ)) := by
  ext j
  cases j using Fin.lastCases with
  | last =>
    simp
  | cast t =>
    simp [Fin.castSucc_ne_last]

/-! ### Inner-Product Characterization and Matrix Elements -/

/-- A bounded linear operator `S` on `L²(𝕋ⁿ)` is a `k`-th order slant Hankel operator if and
only if its Fourier-basis inner products satisfy
`⟪e_{m' + ε_j}, S e_{m - k • ε_j}⟫ = ⟪e_{m'}, S e_m⟫` for all `m, m' ∈ ℤⁿ` and `j : Fin n`. -/
theorem isSlantHankel_iff_inner_basis (k n : ℕ) (hk : 2 ≤ k)
    (S : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))) :
    IsSlantHankel k n hk S ↔
      ∀ (m m' : Fin n → ℤ) (j : Fin n),
        ⟪torusFourierBasis n (m' + Pi.single j 1),
          S (torusFourierBasis n (m - (k : ℤ) • Pi.single j 1))⟫_ℂ =
          ⟪torusFourierBasis n m', S (torusFourierBasis n m)⟫_ℂ := by
  rw [isSlantHankel_iff_coordShift k n hk S]
  have hswap :
      (∀ (m m' : Fin n → ℤ) (j : Fin n),
        ⟪torusFourierBasis n (m' + Pi.single j 1),
          S (torusFourierBasis n (m - (k : ℤ) • Pi.single j 1))⟫_ℂ =
          ⟪torusFourierBasis n m', S (torusFourierBasis n m)⟫_ℂ) ↔
      (∀ (j : Fin n) (m m' : Fin n → ℤ),
        ⟪torusFourierBasis n (m' + Pi.single j 1),
          S (torusFourierBasis n (m - (k : ℤ) • Pi.single j 1))⟫_ℂ =
          ⟪torusFourierBasis n m', S (torusFourierBasis n m)⟫_ℂ) := by
    constructor
    · intro h j m m'
      exact h m m' j
    · intro h m m' j
      exact h j m m'
  rw [hswap]
  refine forall_congr' fun j ↦ ?_
  have hidx : ∀ m : Fin n → ℤ,
      MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n (Pi.single j (-k : ℤ)))
        (torusFourierBasis n m) =
        torusFourierBasis n (m - (k : ℤ) • Pi.single j 1) := by
    intro m
    rw [torusMonomialLInf_smul_torusFourierBasis]
    congr 1
    ext i
    by_cases hi : i = j <;> simp [hi]
    ring
  constructor
  · intro hj m m'
    have heval := ContinuousLinearMap.ext_iff.mp hj (torusFourierBasis n m)
    simp only [ContinuousLinearMap.comp_apply, hidx] at heval
    rw [← heval, inner_torusFourierBasis_add_left]
  · intro hj
    refine continuousLinearMap_ext_torusFourierBasis fun m ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, hidx]
    apply (torusFourierBasis n).repr.injective
    ext r
    rw [(torusFourierBasis n).repr_apply_apply, (torusFourierBasis n).repr_apply_apply]
    have hr : r = (r - Pi.single j 1) + Pi.single j 1 :=
      (sub_add_cancel r (Pi.single j 1)).symm
    rw [hr, inner_torusFourierBasis_add_left, hj m (r - Pi.single j 1)]

/-- Every `k`-th order slant Hankel operator `slantHankel k n hk φ` satisfies the Fourier-basis
shift identity `⟪e_{m' + ε_j}, S_φ^{k,n} e_{m - k • ε_j}⟫ = ⟪e_{m'}, S_φ^{k,n} e_m⟫`. -/
theorem inner_slantHankel_basis (k n : ℕ) (hk : 2 ≤ k)
    (φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) (m m' : Fin n → ℤ) (j : Fin n) :
    ⟪torusFourierBasis n (m' + Pi.single j 1),
      slantHankel k n hk φ (torusFourierBasis n (m - (k : ℤ) • Pi.single j 1))⟫_ℂ =
      ⟪torusFourierBasis n m', slantHankel k n hk φ (torusFourierBasis n m)⟫_ℂ :=
  (isSlantHankel_iff_inner_basis k n hk (slantHankel k n hk φ)).mp
    (isSlantHankel_slantHankel k n hk φ) m m' j

/-- Matrix representation of a bounded linear operator `S` on `L²(𝕋ⁿ)` with respect to the
orthonormal Fourier basis `torusFourierBasis n`, indexed by row `m'` and column `m`. -/
noncomputable def operatorMatrix (n : ℕ)
    (S : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))))
    (m' m : Fin n → ℤ) : ℂ :=
  ⟪torusFourierBasis n m', S (torusFourierBasis n m)⟫_ℂ

/-- Definitional unfolding of `operatorMatrix`. -/
theorem operatorMatrix_def (n : ℕ)
    (S : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))))
    (m' m : Fin n → ℤ) :
    operatorMatrix n S m' m = ⟪torusFourierBasis n m', S (torusFourierBasis n m)⟫_ℂ :=
  rfl

/-- Evaluation of the Fourier-basis matrix entry `operatorMatrix n S m' m`. -/
@[simp]
theorem operatorMatrix_apply (n : ℕ)
    (S : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))))
    (m' m : Fin n → ℤ) :
    operatorMatrix n S m' m = ⟪torusFourierBasis n m', S (torusFourierBasis n m)⟫_ℂ :=
  rfl

/-- Matrix entries of the zero operator on `L²(𝕋ⁿ)` vanish identically. -/
theorem operatorMatrix_zero (n : ℕ) (m' m : Fin n → ℤ) :
    operatorMatrix n 0 m' m = 0 := by
  simp

/-- Matrix entries of a sum of bounded operators on `L²(𝕋ⁿ)` add entrywise. -/
theorem operatorMatrix_add (n : ℕ)
    (S T : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))))
    (m' m : Fin n → ℤ) :
    operatorMatrix n (S + T) m' m = operatorMatrix n S m' m + operatorMatrix n T m' m := by
  simp [inner_add_right]

/-- Matrix entries of a scalar multiple of a bounded operator on `L²(𝕋ⁿ)` scale entrywise. -/
theorem operatorMatrix_smul (n : ℕ) (c : ℂ)
    (S : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))))
    (m' m : Fin n → ℤ) :
    operatorMatrix n (c • S) m' m = c * operatorMatrix n S m' m := by
  simp [inner_smul_right]

/-- The Fourier-basis matrix representation `operatorMatrix n` is injective on bounded linear
operators on `L²(𝕋ⁿ)`. -/
theorem operatorMatrix_injective (n : ℕ) :
    Function.Injective (operatorMatrix n) := by
  intro S T h
  refine continuousLinearMap_ext_torusFourierBasis fun m ↦ ?_
  apply (torusFourierBasis n).repr.injective
  ext m'
  rw [(torusFourierBasis n).repr_apply_apply, (torusFourierBasis n).repr_apply_apply]
  exact congr_fun (congr_fun h m') m

/-- Explicit matrix entries of a `k`-th order slant Hankel operator `slantHankel k n hk φ` in
terms of the Fourier coefficients of `φ`. -/
theorem operatorMatrix_slantHankel (k n : ℕ) (hk : 2 ≤ k)
    (φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) (m' m : Fin n → ℤ) :
    operatorMatrix n (slantHankel k n hk φ) m' m =
      ⟪torusFourierBasis n ((-k : ℤ) • m' - m),
        MeasureTheory.Lp.multiplicationOperator φ (torusFourierBasis n 0)⟫_ℂ := by
  rw [operatorMatrix_apply, slantHankel_def, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left, adjoint_slantFlipOp_basis,
    inner_torusFourierBasis_mul]

/-- Explicit `{0, 1}` matrix entries of `slantHankel k n hk (torusMonomialLInf n r)`. -/
theorem operatorMatrix_slantHankel_monomial (k n : ℕ) (hk : 2 ≤ k) (r m' m : Fin n → ℤ) :
    operatorMatrix n (slantHankel k n hk (torusMonomialLInf n r)) m' m =
      if (-k : ℤ) • m' - m = r then 1 else 0 := by
  classical
  rw [operatorMatrix_slantHankel, torusMonomialLInf_smul_torusFourierBasis, add_zero]
  exact orthonormal_iff_ite.mp (torusFourierBasis n).orthonormal ((-k : ℤ) • m' - m) r

/-- Matrix entries of `slantHankel k n hk (torusMonomialLInf n r)` equal `1` when
`(-k : ℤ) • m' - m = r`. -/
theorem operatorMatrix_slantHankel_monomial_eq_one {k n : ℕ} {hk : 2 ≤ k} {r m' m : Fin n → ℤ}
    (h : (-k : ℤ) • m' - m = r) :
    operatorMatrix n (slantHankel k n hk (torusMonomialLInf n r)) m' m = 1 := by
  rw [operatorMatrix_slantHankel_monomial, ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]

/-- Matrix entries of `slantHankel k n hk (torusMonomialLInf n r)` equal `0` when
`(-k : ℤ) • m' - m ≠ r`. -/
theorem operatorMatrix_slantHankel_monomial_eq_zero {k n : ℕ} {hk : 2 ≤ k} {r m' m : Fin n → ℤ}
    (h : (-k : ℤ) • m' - m ≠ r) :
    operatorMatrix n (slantHankel k n hk (torusMonomialLInf n r)) m' m = 0 := by
  rw [operatorMatrix_slantHankel_monomial, ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]

/-! ### Inductive Block-Matrix Characterization -/

/-- Inductive block-matrix predicate defining a `k`-th order slant Hankel matrix of level `n`:
for `n = 0` it holds trivially, and for `n = r + 1` each `(p', p)` block of size `ℤʳ × ℤʳ` is
a `k`-th order slant Hankel matrix of level `r` and depends only on `-(k : ℤ) * p' - p`. -/
def IsSlantHankelMatrix (k : ℕ) : ∀ {n : ℕ}, ((Fin n → ℤ) → (Fin n → ℤ) → ℂ) → Prop
  | 0, _ => True
  | r + 1, B =>
    (∀ p' p : ℤ,
      IsSlantHankelMatrix k (fun (u' u : Fin r → ℤ) ↦ B (Fin.snoc u' p') (Fin.snoc u p))) ∧
    ∃ C : ℤ → (Fin r → ℤ) → (Fin r → ℤ) → ℂ,
      (∀ s : ℤ, IsSlantHankelMatrix k (C s)) ∧
      ∀ (p' p : ℤ) (u' u : Fin r → ℤ),
        B (Fin.snoc u' p') (Fin.snoc u p) = C (-(k : ℤ) * p' - p) u' u

/-- Every `0`-dimensional matrix is vacuously a `k`-th order slant Hankel matrix of level `0`. -/
@[simp]
theorem isSlantHankelMatrix_zero (k : ℕ) (B : (Fin 0 → ℤ) → (Fin 0 → ℤ) → ℂ) :
    IsSlantHankelMatrix k B :=
  trivial

/-- Unfolding of `IsSlantHankelMatrix` at level `r + 1`. -/
theorem isSlantHankelMatrix_succ (k r : ℕ) (B : (Fin (r + 1) → ℤ) → (Fin (r + 1) → ℤ) → ℂ) :
    IsSlantHankelMatrix k B ↔
      (∀ p' p : ℤ,
        IsSlantHankelMatrix k (fun (u' u : Fin r → ℤ) ↦ B (Fin.snoc u' p') (Fin.snoc u p))) ∧
      ∃ C : ℤ → (Fin r → ℤ) → (Fin r → ℤ) → ℂ,
        (∀ s : ℤ, IsSlantHankelMatrix k (C s)) ∧
        ∀ (p' p : ℤ) (u' u : Fin r → ℤ),
          B (Fin.snoc u' p') (Fin.snoc u p) = C (-(k : ℤ) * p' - p) u' u :=
  Iff.rfl

/-- At level `1`, a matrix `B : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ` is a `k`-th order slant Hankel
matrix if and only if `B (fun _ ↦ p') (fun _ ↦ p) = a (-(k : ℤ) * p' - p)` for some scalar
sequence `a : ℤ → ℂ`. -/
theorem isSlantHankelMatrix_level_one_iff (k : ℕ) (B : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ) :
    IsSlantHankelMatrix k B ↔
      ∃ a : ℤ → ℂ, ∀ p' p : ℤ, B (fun _ ↦ p') (fun _ ↦ p) = a (-(k : ℤ) * p' - p) := by
  rw [isSlantHankelMatrix_succ]
  constructor
  · rintro ⟨_, C, _, hC⟩
    refine ⟨fun s ↦ C s (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i), fun p' p ↦ ?_⟩
    have hsnoc : ∀ x : ℤ, Fin.snoc (fun i : Fin 0 ↦ Fin.elim0 i) x = (fun _ : Fin 1 ↦ x) := by
      intro x
      ext i
      fin_cases i
      rfl
    simpa only [hsnoc] using hC p' p (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
  · rintro ⟨a, ha⟩
    refine ⟨fun _ _ ↦ trivial, fun s _ _ ↦ a s, fun _ ↦ trivial, fun p' p u' u ↦ ?_⟩
    have hsnoc : ∀ (v : Fin 0 → ℤ) (x : ℤ), Fin.snoc v x = (fun _ : Fin 1 ↦ x) := by
      intro v x
      ext i
      fin_cases i
      rfl
    rw [hsnoc u' p', hsnoc u p, ha p' p]

/-- A `ℤⁿ × ℤⁿ` matrix `B` is a `k`-th order slant Hankel matrix of level `n` if and only if
`B (m' + ε_j) (m - k • ε_j) = B m' m` for all `m, m' ∈ ℤⁿ` and `j : Fin n`. -/
theorem isSlantHankelMatrix_iff_shift (k n : ℕ) (hk : 2 ≤ k)
    (B : (Fin n → ℤ) → (Fin n → ℤ) → ℂ) :
    IsSlantHankelMatrix k B ↔
      ∀ (m m' : Fin n → ℤ) (j : Fin n),
        B (m' + Pi.single j 1) (m - (k : ℤ) • Pi.single j 1) = B m' m := by
  induction n with
  | zero =>
    constructor
    · intro _ _ _ j
      exact Fin.elim0 j
    · intro _
      exact isSlantHankelMatrix_zero k B
  | succ r ih =>
    have hshift_iff :
        (∀ (m m' : Fin (r + 1) → ℤ) (j : Fin (r + 1)),
          B (m' + Pi.single j 1) (m - (k : ℤ) • Pi.single j 1) = B m' m) ↔
        (∀ p' p : ℤ,
          ∀ (u u' : Fin r → ℤ) (i : Fin r),
            B (Fin.snoc (u' + Pi.single i 1) p') (Fin.snoc (u - (k : ℤ) • Pi.single i 1) p) =
              B (Fin.snoc u' p') (Fin.snoc u p)) ∧
        (∀ (p' p : ℤ) (u' u : Fin r → ℤ),
          B (Fin.snoc u' (p' + 1)) (Fin.snoc u (p - (k : ℤ))) =
            B (Fin.snoc u' p') (Fin.snoc u p)) := by
      constructor
      · intro h
        refine ⟨fun p' p u u' i ↦ ?_, fun p' p u' u ↦ ?_⟩
        · have hi := h (Fin.snoc u p) (Fin.snoc u' p') i.castSucc
          rwa [snoc_add_single_castSucc, snoc_sub_smul_single_castSucc] at hi
        · have hl := h (Fin.snoc u p) (Fin.snoc u' p') (Fin.last r)
          rwa [snoc_add_single_last, snoc_sub_smul_single_last] at hl
      · rintro ⟨hinner, hlast⟩ m m' j
        rw [← Fin.snoc_init_self m, ← Fin.snoc_init_self m']
        cases j using Fin.lastCases with
        | last =>
          rw [snoc_add_single_last, snoc_sub_smul_single_last]
          exact hlast (m' (Fin.last r)) (m (Fin.last r)) (Fin.init m') (Fin.init m)
        | cast i =>
          rw [snoc_add_single_castSucc, snoc_sub_smul_single_castSucc]
          exact hinner (m' (Fin.last r)) (m (Fin.last r)) (Fin.init m) (Fin.init m') i
    rw [isSlantHankelMatrix_succ, hshift_iff]
    have hblocks :
        (∀ p' p : ℤ,
          IsSlantHankelMatrix k (fun (u' u : Fin r → ℤ) ↦ B (Fin.snoc u' p') (Fin.snoc u p))) ↔
        (∀ p' p : ℤ,
          ∀ (u u' : Fin r → ℤ) (i : Fin r),
            B (Fin.snoc (u' + Pi.single i 1) p') (Fin.snoc (u - (k : ℤ) • Pi.single i 1) p) =
              B (Fin.snoc u' p') (Fin.snoc u p)) :=
      forall_congr' fun p' ↦ forall_congr' fun p ↦
        ih (fun (u' u : Fin r → ℤ) ↦ B (Fin.snoc u' p') (Fin.snoc u p))
    constructor
    · rintro ⟨h1, C, _, hC⟩
      refine ⟨hblocks.mp h1, fun p' p u' u ↦ ?_⟩
      rw [hC (p' + 1) (p - (k : ℤ)) u' u, hC p' p u' u]
      have hring : -(k : ℤ) * (p' + 1) - (p - (k : ℤ)) = -(k : ℤ) * p' - p := by ring
      rw [hring]
    · rintro ⟨h1, hlast⟩
      have hk_ne : (k : ℤ) ≠ 0 := by omega
      have h1' := hblocks.mpr h1
      refine ⟨h1', fun s u' u ↦ B (Fin.snoc u' (-(s / (k : ℤ)))) (Fin.snoc u (-(s % (k : ℤ)))),
        fun s ↦ h1' (-(s / (k : ℤ))) (-(s % (k : ℤ))), fun p' p u' u ↦ ?_⟩
      have hstep : ∀ (q' q : ℤ) (v' v : Fin r → ℤ),
          B (Fin.snoc v' q') (Fin.snoc v q) =
            B (Fin.snoc v' 0) (Fin.snoc v ((k : ℤ) * q' + q)) := by
        intro q'
        induction q' using Int.induction_on with
        | zero =>
          intro q v' v
          simp only [mul_zero, zero_add]
        | succ d ihd =>
          intro q v' v
          have hsucc := hlast (d : ℤ) (q + (k : ℤ)) v' v
          have hqk : (q + (k : ℤ)) - (k : ℤ) = q := add_sub_cancel_right q (k : ℤ)
          rw [hqk] at hsucc
          rw [hsucc, ihd (q + (k : ℤ)) v' v]
          have hring : (k : ℤ) * (d : ℤ) + (q + (k : ℤ)) = (k : ℤ) * ((d : ℤ) + 1) + q := by
            ring
          rw [hring]
        | pred d ihd =>
          intro q v' v
          have hpred := (hlast (-(d : ℤ) - 1) q v' v).symm
          have hd1 : (-(d : ℤ) - 1) + 1 = -(d : ℤ) := sub_add_cancel (-(d : ℤ)) 1
          rw [hd1] at hpred
          rw [hpred, ihd (q - (k : ℤ)) v' v]
          have hring : (k : ℤ) * (-(d : ℤ)) + (q - (k : ℤ)) = (k : ℤ) * (-(d : ℤ) - 1) + q := by
            ring
          rw [hring]
      dsimp only
      set s : ℤ := -(k : ℤ) * p' - p
      have hs_eq : s = (k : ℤ) * (-p') + (-p) := by
        dsimp only [s]
        ring
      have hdiv : s / (k : ℤ) = -p' + (-p) / (k : ℤ) := by
        rw [hs_eq]
        exact Int.mul_add_ediv_left (-p') (-p) hk_ne
      have hmod : s % (k : ℤ) = (-p) % (k : ℤ) := by
        rw [hs_eq]
        exact Int.mul_add_emod_self_left (k : ℤ) (-p') (-p)
      have hcomb : (k : ℤ) * (-(s / (k : ℤ))) + (-(s % (k : ℤ))) = (k : ℤ) * p' + p := by
        rw [hdiv, hmod]
        have heuclid : (k : ℤ) * ((-p) / (k : ℤ)) + (-p) % (k : ℤ) = -p :=
          Int.mul_ediv_add_emod (-p) (k : ℤ)
        linarith
      rw [hstep p' p u' u, hstep (-(s / (k : ℤ))) (-(s % (k : ℤ))) u' u, hcomb]

/-- A bounded linear operator `S` on `L²(𝕋ⁿ)` is a `k`-th order slant Hankel operator if and
only if its Fourier-basis matrix `operatorMatrix n S` is a `k`-th order slant Hankel matrix of
level `n`. -/
theorem isSlantHankel_iff_isSlantHankelMatrix (k n : ℕ) (hk : 2 ≤ k)
    (S : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))) :
    IsSlantHankel k n hk S ↔ IsSlantHankelMatrix k (operatorMatrix n S) :=
  (isSlantHankel_iff_inner_basis k n hk S).trans
    (isSlantHankelMatrix_iff_shift k n hk (operatorMatrix n S)).symm

/-- The Fourier-basis matrix of `slantHankel k n hk φ` is a `k`-th order slant Hankel matrix of
level `n`. -/
theorem isSlantHankelMatrix_operatorMatrix_slantHankel (k n : ℕ) (hk : 2 ≤ k)
    (φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    IsSlantHankelMatrix k (operatorMatrix n (slantHankel k n hk φ)) :=
  (isSlantHankel_iff_isSlantHankelMatrix k n hk (slantHankel k n hk φ)).mp
    (isSlantHankel_slantHankel k n hk φ)

/-! ### Section 2 Matrix Display Discrepancy Witness -/

/-- Literal block-matrix predicate matching the `-2k` row-index step written in the displayed
matrices of Section 2 (`-2 * (k : ℤ) * p' - p` in place of `-(k : ℤ) * p' - p`). -/
def IsLiteralDisplaySlantHankelMatrix (k : ℕ) :
    ∀ {n : ℕ}, ((Fin n → ℤ) → (Fin n → ℤ) → ℂ) → Prop
  | 0, _ => True
  | r + 1, B =>
    (∀ p' p : ℤ,
      IsLiteralDisplaySlantHankelMatrix k
        (fun (u' u : Fin r → ℤ) ↦ B (Fin.snoc u' p') (Fin.snoc u p))) ∧
    ∃ C : ℤ → (Fin r → ℤ) → (Fin r → ℤ) → ℂ,
      (∀ s : ℤ, IsLiteralDisplaySlantHankelMatrix k (C s)) ∧
      ∀ (p' p : ℤ) (u' u : Fin r → ℤ),
        B (Fin.snoc u' p') (Fin.snoc u p) = C (-2 * (k : ℤ) * p' - p) u' u

/-- Every `0`-dimensional matrix vacuously satisfies `IsLiteralDisplaySlantHankelMatrix`. -/
@[simp]
theorem isLiteralDisplaySlantHankelMatrix_zero (k : ℕ)
    (B : (Fin 0 → ℤ) → (Fin 0 → ℤ) → ℂ) :
    IsLiteralDisplaySlantHankelMatrix k B :=
  trivial

/-- Unfolding of `IsLiteralDisplaySlantHankelMatrix` at level `r + 1`. -/
theorem isLiteralDisplaySlantHankelMatrix_succ (k r : ℕ)
    (B : (Fin (r + 1) → ℤ) → (Fin (r + 1) → ℤ) → ℂ) :
    IsLiteralDisplaySlantHankelMatrix k B ↔
      (∀ p' p : ℤ,
        IsLiteralDisplaySlantHankelMatrix k
          (fun (u' u : Fin r → ℤ) ↦ B (Fin.snoc u' p') (Fin.snoc u p))) ∧
      ∃ C : ℤ → (Fin r → ℤ) → (Fin r → ℤ) → ℂ,
        (∀ s : ℤ, IsLiteralDisplaySlantHankelMatrix k (C s)) ∧
        ∀ (p' p : ℤ) (u' u : Fin r → ℤ),
          B (Fin.snoc u' p') (Fin.snoc u p) = C (-2 * (k : ℤ) * p' - p) u' u :=
  Iff.rfl

/-- On `L²(𝕋¹)` with `k = 3`, the slant Hankel operator with symbol `φ = torusMonomialLInf 1
(fun _ ↦ -3)` is a `3`-rd order slant Hankel operator whose matrix does not satisfy the literal
`-2k` row-step condition `IsLiteralDisplaySlantHankelMatrix 3`. -/
theorem counterexample_literalDisplayMatrix_three_one :
    ∃ φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin 1))),
      IsSlantHankel 3 1 (by omega) (slantHankel 3 1 (by omega) φ) ∧
        ¬ IsLiteralDisplaySlantHankelMatrix 3
          (operatorMatrix 1 (slantHankel 3 1 (by omega) φ)) := by
  refine ⟨torusMonomialLInf 1 (fun _ ↦ -3), isSlantHankel_slantHankel 3 1 (by omega) _, ?_⟩
  rw [isLiteralDisplaySlantHankelMatrix_succ]
  rintro ⟨_, C, _, hC⟩
  let u₀ : Fin 0 → ℤ := fun i ↦ Fin.elim0 i
  have h10 := hC 1 0 u₀ u₀
  have h06 := hC 0 6 u₀ u₀
  have hmat_eq :
      operatorMatrix 1 (slantHankel 3 1 (by omega) (torusMonomialLInf 1 (fun _ ↦ -3)))
        (Fin.snoc u₀ 1) (Fin.snoc u₀ 0) =
      operatorMatrix 1 (slantHankel 3 1 (by omega) (torusMonomialLInf 1 (fun _ ↦ -3)))
        (Fin.snoc u₀ 0) (Fin.snoc u₀ 6) := by
    rw [h10, h06]
    congr 1
  have h1_val :
      operatorMatrix 1 (slantHankel 3 1 (by omega) (torusMonomialLInf 1 (fun _ ↦ -3)))
        (Fin.snoc u₀ 1) (Fin.snoc u₀ 0) = 1 := by
    refine operatorMatrix_slantHankel_monomial_eq_one ?_
    ext i
    fin_cases i
    rfl
  have h2_val :
      operatorMatrix 1 (slantHankel 3 1 (by omega) (torusMonomialLInf 1 (fun _ ↦ -3)))
        (Fin.snoc u₀ 0) (Fin.snoc u₀ 6) = 0 := by
    refine operatorMatrix_slantHankel_monomial_eq_zero ?_
    intro h
    have hi := congr_fun h (Fin.last 0)
    have hi' : (-(3 * (0 : ℤ)) - 6 : ℤ) = -3 := hi
    omega
  rw [h1_val, h2_val] at hmat_eq
  exact one_ne_zero hmat_eq

end Papers.arxiv_2202_09366
