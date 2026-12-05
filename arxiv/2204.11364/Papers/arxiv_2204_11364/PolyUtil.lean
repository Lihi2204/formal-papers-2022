module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wan, Xin Yao, Hua Sun, Mingyue Ji,
   Giuseppe Caire, "On the Information Theoretic Secure Aggregation With Uncoded Groupwise
   Keys", arXiv:2204.11364, https://arxiv.org/abs/2204.11364, DOI:
   https://doi.org/10.1109/tit.2024.3422087. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.SchwartzZippel
import Mathlib.FieldTheory.Finite.Extension
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Polynomial, Finite-Field Extension, and Matrix-Rank Utilities

Reusable finite-field extension builders, simultaneous multivariate polynomial non-vanishing via
the Schwartz–Zippel bound, cofactor left null vectors for `(m + 1) × m` matrices, and matrix
rank–minor and polynomial-determinant degree lemmas supporting the achievability construction for
secure aggregation with uncoded groupwise keys (`arXiv:2204.11364`).

## Main declarations

- Finite-field extension builders:
  `ringChar_prime_of_fintype`, `exists_deg_pow_gt`, `fieldExtLinearEquiv`,
  `fieldExtLinearEquiv_def`, `exists_fieldExt_linearEquiv`.
- Simultaneous Schwartz–Zippel non-vanishing:
  `exists_eval_ne_zero_of_sum_totalDegree_lt`, `exists_eval_ne_zero_of_sum_totalDegree_lt'`.
- Cofactor left null vector and matrix-rank bridges:
  `cofactorNullVec`, `cofactorNullVec_def`, `cofactorNullVec_apply`,
  `cofactorNullVec_dotProduct_col`, `vecMul_cofactorNullVec`, `map_cofactorNullVec`,
  `cofactorNullVec_ne_zero_of_det_ne_zero`, `cofactorNullVec_ne_zero_iff`,
  `exists_ne_zero_mul_eq_of_vecMul_eq_zero`, `rank_eq_card_rows_iff_exists_det_ne_zero`,
  `rank_eq_of_det_submatrix_ne_zero`, `rank_eq_pred_of_vecMul_eq_zero`,
  `cofactorNullVec_succAbove_dotProduct_col`, `rank_submatrix_succAbove_of_det_ne_zero`,
  `mvPoly_matrix_eval_det`, `det_totalDegree_le`, `cofactorNullVec_totalDegree_le`.

## Source correspondence

- `secure_aggregation_with_groupwise_keys_v7.tex`:
  - `\label{sec:novel secure aggregation scheme}` (field extension over $\mathbb{F}_{\qsf}$):
    `ringChar_prime_of_fintype`, `exists_deg_pow_gt`, `fieldExtLinearEquiv`,
    `exists_fieldExt_linearEquiv`.
  - `\label{lem:from distributed computing}`,
    `\label{sec:decodability rank lemma}` (Schwartz–Zippel non-vanishing and polynomial
    determinant bounds): `exists_eval_ne_zero_of_sum_totalDegree_lt`,
    `exists_eval_ne_zero_of_sum_totalDegree_lt'`, `mvPoly_matrix_eval_det`, `det_totalDegree_le`.
  - `\label{eq:constraint of a for null space}`,
    `\label{sec:decodability rank lemma}` (left null vector via cofactors and rank–minor bridges):
    `cofactorNullVec`, `cofactorNullVec_dotProduct_col`, `vecMul_cofactorNullVec`,
    `map_cofactorNullVec`, `cofactorNullVec_ne_zero_of_det_ne_zero`, `cofactorNullVec_ne_zero_iff`,
    `exists_ne_zero_mul_eq_of_vecMul_eq_zero`, `rank_eq_card_rows_iff_exists_det_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_11364

/-! ### 1. Finite-field extension builders -/

section FieldExtensions

/-- The ring characteristic of any finite field is prime. -/
theorem ringChar_prime_of_fintype (F : Type*) [Field F] [Finite F] :
    Nat.Prime (ringChar F) :=
  CharP.prime_ringChar F

/-- For any finite field `F` and threshold `N`, every sufficiently large extension degree `d`
satisfies `N < Fintype.card F ^ d`. -/
theorem exists_deg_pow_gt (F : Type*) [Field F] [Fintype F] (N : ℕ) :
    ∃ d₀ > 0, ∀ d ≥ d₀, N < Fintype.card F ^ d := by
  refine ⟨N + 1, Nat.succ_pos N, fun d hd ↦ ?_⟩
  exact lt_of_lt_of_le (by omega) (Nat.lt_pow_self (Fintype.one_lt_card (α := F))).le

/-- An `F`-linear equivalence identifying a finite-dimensional extension `E / F` of degree `d`
with `Fin d → F`. -/
noncomputable def fieldExtLinearEquiv (F E : Type*) [Field F] [Field E] [Algebra F E] {d : ℕ}
    (hd : Module.finrank F E = d) [Module.Finite F E] : E ≃ₗ[F] (Fin d → F) :=
  (Module.finBasisOfFinrankEq F E hd).equivFun

/-- Unfolding formula for `fieldExtLinearEquiv`. -/
theorem fieldExtLinearEquiv_def (F E : Type*) [Field F] [Field E] [Algebra F E] {d : ℕ}
    (hd : Module.finrank F E = d) [Module.Finite F E] :
    fieldExtLinearEquiv F E hd = (Module.finBasisOfFinrankEq F E hd).equivFun :=
  rfl

/-- For any finite field `F` and threshold `N`, all sufficiently large degrees `d` admit a finite
field extension `E / F` with `N < Fintype.card E`, `Fintype.card E = Fintype.card F ^ d`, and
`E ≃ₗ[F] (Fin d → F)`. -/
theorem exists_fieldExt_linearEquiv (F : Type*) [Field F] [Fintype F] (N : ℕ) :
    ∃ d₀ > 0, ∀ d ≥ d₀,
      ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra F E),
        N < Fintype.card E ∧ Fintype.card E = Fintype.card F ^ d ∧
          Nonempty (E ≃ₗ[F] (Fin d → F)) := by
  obtain ⟨d₀, hd₀, hd⟩ := exists_deg_pow_gt F N
  refine ⟨d₀, hd₀, fun d hdd ↦ ?_⟩
  have hp : Fact (Nat.Prime (ringChar F)) := ⟨ringChar_prime_of_fintype F⟩
  have hchar : CharP F (ringChar F) := ringChar.charP F
  have hd_ne : NeZero d := ⟨by omega⟩
  let E : Type := FiniteField.Extension F (ringChar F) d
  let instFin : Fintype E := Fintype.ofFinite E
  have hcard : @Fintype.card E instFin = Fintype.card F ^ d := by
    rw [@Fintype.card_eq_nat_card E instFin, FiniteField.natCard_extension F (ringChar F) d,
      ← Fintype.card_eq_nat_card]
  have hrank : Module.finrank F E = d := FiniteField.finrank_extension F (ringChar F) d
  exact ⟨E, inferInstance, instFin, inferInstance, hcard ▸ hd d hdd, hcard,
    ⟨fieldExtLinearEquiv F E hrank⟩⟩

end FieldExtensions

/-! ### 2. Schwartz–Zippel simultaneous non-vanishing -/

section SchwartzZippel

/-- **Simultaneous polynomial non-vanishing.** Over a finite field `E`, if a finite family of
nonzero multivariate polynomials `(f i)_{i ∈ s}` has total-degree sum strictly less than
`Fintype.card E`, there is an assignment `v : σ → E` where none of the `f i` vanish. -/
theorem exists_eval_ne_zero_of_sum_totalDegree_lt {E σ ι : Type*} [Field E] [Fintype E]
    [Finite σ] (s : Finset ι) (f : ι → MvPolynomial σ E) (hf : ∀ i ∈ s, f i ≠ 0)
    (hdeg : ∑ i ∈ s, (f i).totalDegree < Fintype.card E) :
    ∃ v : σ → E, ∀ i ∈ s, MvPolynomial.eval v (f i) ≠ 0 := by
  classical
  have instFinσ : Fintype σ := Fintype.ofFinite σ
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · refine ⟨isEmptyElim, fun i hi h0 ↦ hf i hi ?_⟩
    rw [MvPolynomial.eq_C_of_isEmpty (f i)] at h0 ⊢
    simpa using h0
  · let Z : Finset (σ → E) :=
      Finset.univ.filter fun v ↦ ∃ i ∈ s, MvPolynomial.eval v (f i) = 0
    have hZ_sub : Z ⊆ s.biUnion fun i ↦
        Finset.univ.filter fun v : σ → E ↦ MvPolynomial.eval v (f i) = 0 := by
      intro v hv
      rw [Finset.mem_filter] at hv
      obtain ⟨i, hi, hiv⟩ := hv.2
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hiv⟩⟩
    have hcard_le :
        Z.card ≤ ∑ i ∈ s, (f i).totalDegree * Fintype.card E ^ (Fintype.card σ - 1) := by
      refine (Finset.card_le_card hZ_sub).trans (Finset.card_biUnion_le.trans ?_)
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [← Fintype.card_subtype]
      exact MvPolynomial.card_affineZero_le_totalDegree_mul_pow (hf i hi)
    have hpow_pos : 0 < Fintype.card E ^ (Fintype.card σ - 1) := pow_pos Fintype.card_pos _
    have hmul_lt := Nat.mul_lt_mul_of_pos_right hdeg hpow_pos
    rw [Finset.sum_mul] at hmul_lt
    have hcard_eq :
        Fintype.card E * Fintype.card E ^ (Fintype.card σ - 1) =
          (Finset.univ : Finset (σ → E)).card := by
      rw [← pow_succ', Nat.sub_add_cancel Fintype.card_pos, ← Fintype.card_fun, Finset.card_univ]
    have hcard_lt : Z.card < (Finset.univ : Finset (σ → E)).card :=
      hcard_le.trans_lt (hmul_lt.trans_eq hcard_eq)
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    refine ⟨v, fun i hi hiv ↦ hv ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, i, hi, hiv⟩

/-- Fintype-indexed variant of `exists_eval_ne_zero_of_sum_totalDegree_lt`. -/
theorem exists_eval_ne_zero_of_sum_totalDegree_lt' {E σ ι : Type*} [Field E] [Fintype E]
    [Finite σ] [Fintype ι] (f : ι → MvPolynomial σ E) (hf : ∀ i, f i ≠ 0)
    (hdeg : ∑ i, (f i).totalDegree < Fintype.card E) :
    ∃ v : σ → E, ∀ i, MvPolynomial.eval v (f i) ≠ 0 := by
  simpa using exists_eval_ne_zero_of_sum_totalDegree_lt Finset.univ f (fun i _ ↦ hf i) hdeg

end SchwartzZippel

/-! ### 3. Cofactor left null vectors and matrix-rank bridges -/

section CofactorNullVec

/-- Cofactor left-null vector of an `(m + 1) × m` matrix `M`, whose `i`-th coordinate is
`(-1) ^ i * det (M.submatrix i.succAbove id)`. -/
def cofactorNullVec {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (m + 1)) (Fin m) R) : Fin (m + 1) → R :=
  fun i ↦ (-1 : R) ^ (i : ℕ) * (M.submatrix i.succAbove id).det

/-- Unfolding formula for `cofactorNullVec`. -/
theorem cofactorNullVec_def {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (m + 1)) (Fin m) R) :
    cofactorNullVec M =
      fun i : Fin (m + 1) ↦ (-1 : R) ^ (i : ℕ) * (M.submatrix i.succAbove id).det :=
  rfl

@[simp, grind =]
theorem cofactorNullVec_apply {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (m + 1)) (Fin m) R) (i : Fin (m + 1)) :
    cofactorNullVec M i = (-1 : R) ^ (i : ℕ) * (M.submatrix i.succAbove id).det :=
  rfl

/-- The cofactor vector of an `(m + 1) × m` matrix `M` is orthogonal to every column of `M`. -/
@[simp]
theorem cofactorNullVec_dotProduct_col {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (m + 1)) (Fin m) R) (j : Fin m) :
    cofactorNullVec M ⬝ᵥ M.col j = 0 := by
  let N : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun i k ↦ Fin.cases (M i j) (fun l ↦ M i l) k
  have hdet0 : N.det = 0 :=
    Matrix.det_zero_of_column_eq (Fin.succ_ne_zero j).symm fun i ↦ by simp [N]
  have hlap := Matrix.det_succ_column_zero N
  rw [hdet0] at hlap
  have hsub (i : Fin (m + 1)) : N.submatrix i.succAbove Fin.succ = M.submatrix i.succAbove id := by
    ext a b
    simp [N]
  have hdot : cofactorNullVec M ⬝ᵥ M.col j =
      ∑ i : Fin (m + 1), (-1 : R) ^ (i : ℕ) * N i 0 * (N.submatrix i.succAbove Fin.succ).det := by
    simp only [dotProduct, cofactorNullVec_apply, Matrix.col_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsub i]
    simp [N, mul_right_comm]
  rw [hdot, ← hlap]

/-- The cofactor vector of an `(m + 1) × m` matrix `M` lies in the left null space of `M`. -/
@[simp]
theorem vecMul_cofactorNullVec {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (m + 1)) (Fin m) R) :
    Matrix.vecMul (cofactorNullVec M) M = 0 :=
  funext fun j ↦ cofactorNullVec_dotProduct_col M j

/-- Forming `cofactorNullVec` commutes with ring homomorphisms applied entrywise. -/
theorem map_cofactorNullVec {m : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (M : Matrix (Fin (m + 1)) (Fin m) R) (φ : R →+* S) (i : Fin (m + 1)) :
    cofactorNullVec (M.map φ) i = φ (cofactorNullVec M i) := by
  rw [cofactorNullVec_apply, cofactorNullVec_apply, map_mul, map_pow, map_neg, map_one,
    Matrix.submatrix_map]
  congr 1
  change (φ.mapMatrix (M.submatrix i.succAbove id)).det = _
  rw [← RingHom.map_det]

/-- If at least one `m × m` row minor of `M` has nonzero determinant, then `cofactorNullVec M`
is nonzero. -/
theorem cofactorNullVec_ne_zero_of_det_ne_zero {m : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin (m + 1)) (Fin m) R}
    (h : ∃ i : Fin (m + 1), (M.submatrix i.succAbove id).det ≠ 0) :
    cofactorNullVec M ≠ 0 := by
  obtain ⟨i, hi⟩ := h
  intro h0
  have hentry : (-1 : R) ^ (i : ℕ) * (M.submatrix i.succAbove id).det = 0 := by
    simpa [cofactorNullVec_apply] using congr_fun h0 i
  have hunit : IsUnit ((-1 : R) ^ (i : ℕ)) := isUnit_one.neg.pow (i : ℕ)
  exact hi (hunit.mul_right_eq_zero.mp hentry)

/-- Over a field, an `(m + 1) × m` matrix `M` has full column rank `m` if and only if
`cofactorNullVec M ≠ 0`. -/
theorem cofactorNullVec_ne_zero_iff {m : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin (m + 1)) (Fin m) K) :
    M.rank = m ↔ cofactorNullVec M ≠ 0 := by
  constructor
  · intro hrank
    obtain ⟨r, c, hdet⟩ :=
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (hrank.ge : m ≤ M.rank)
    have hnot_mem : ∃ i : Fin (m + 1), i ∉ Set.range r := by
      by_contra hsurj
      push Not at hsurj
      have hcard := Fintype.card_le_of_surjective r hsurj
      simp at hcard
    obtain ⟨i, hi⟩ := hnot_mem
    have hfac : ∀ k : Fin m, ∃ l : Fin m, i.succAbove l = r k := by
      intro k
      have hne : r k ≠ i := fun heq ↦ hi ⟨k, heq⟩
      exact Fin.exists_succAbove_eq hne
    let erFun : Fin m → Fin m := fun k ↦ (hfac k).choose
    have her_spec (k : Fin m) : i.succAbove (erFun k) = r k := (hfac k).choose_spec
    have her_inj : Function.Injective erFun := by
      intro a b hab
      apply r.injective
      rw [← her_spec a, ← her_spec b, hab]
    let er : Fin m ≃ Fin m :=
      Equiv.ofBijective erFun ((Fintype.bijective_iff_injective_and_card erFun).mpr ⟨her_inj, rfl⟩)
    let ec : Fin m ≃ Fin m :=
      Equiv.ofBijective c ((Fintype.bijective_iff_injective_and_card c).mpr ⟨c.injective, rfl⟩)
    have hsub_eq : M.submatrix r c = (M.submatrix i.succAbove id).submatrix er ec := by
      ext a b
      simp [er, ec, her_spec]
    rw [hsub_eq] at hdet
    change (((M.submatrix i.succAbove id).submatrix er id).submatrix id ec).det ≠ 0 at hdet
    rw [Matrix.det_permute', Matrix.det_permute] at hdet
    exact cofactorNullVec_ne_zero_of_det_ne_zero
      ⟨i, right_ne_zero_of_mul (right_ne_zero_of_mul hdet)⟩
  · intro hne
    have hex : ∃ i : Fin (m + 1), (M.submatrix i.succAbove id).det ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      ext i
      simp [cofactorNullVec_apply, hall i]
    obtain ⟨i, hi⟩ := hex
    refine le_antisymm (by simpa using M.rank_le_card_width) ?_
    have hrk : (M.submatrix i.succAbove id).rank = m := by
      simpa using Matrix.rank_of_det_ne_zero hi
    exact hrk.symm.trans_le (Matrix.rank_submatrix_le M i.succAbove id)

/-- Over a field, if an `(m + 1) × m` matrix `M` has rank `m`, then every nonzero left null
vector `v` of `M` is a nonzero scalar multiple of `cofactorNullVec M`. -/
theorem exists_ne_zero_mul_eq_of_vecMul_eq_zero {m : ℕ} {K : Type*} [Field K]
    {M : Matrix (Fin (m + 1)) (Fin m) K} (hM : M.rank = m) {v : Fin (m + 1) → K}
    (hv0 : v ≠ 0) (hvM : Matrix.vecMul v M = 0) :
    ∃ c : K, c ≠ 0 ∧ v = c • cofactorNullVec M := by
  have hker_dim : Module.finrank K (LinearMap.ker M.vecMulLinear) = 1 := by
    have hnull := LinearMap.finrank_range_add_finrank_ker M.vecMulLinear
    have hrange : Module.finrank K (LinearMap.range M.vecMulLinear) = m := by
      rw [range_vecMulLinear, ← Matrix.rank_eq_finrank_span_row, hM]
    rw [hrange, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hnull
    omega
  have hcof_mem : cofactorNullVec M ∈ LinearMap.ker M.vecMulLinear := by
    simp [LinearMap.mem_ker]
  have hcof_ne : (⟨cofactorNullVec M, hcof_mem⟩ : LinearMap.ker M.vecMulLinear) ≠ 0 := by
    intro h0
    exact (cofactorNullVec_ne_zero_iff M).mp hM (congrArg Subtype.val h0)
  have hv_mem : v ∈ LinearMap.ker M.vecMulLinear := by
    simpa [LinearMap.mem_ker, Matrix.vecMulLinear_apply] using hvM
  obtain ⟨c, hc⟩ :=
    exists_smul_eq_of_finrank_eq_one hker_dim hcof_ne ⟨v, hv_mem⟩
  have hveq : v = c • cofactorNullVec M := (congrArg Subtype.val hc).symm
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hveq
    exact hv0 hveq
  exact ⟨c, hc0, hveq⟩

/-- Over a field, a matrix `M : Matrix (Fin m) n K` has rank `m` if and only if some `m × m`
column submatrix has nonzero determinant. -/
theorem rank_eq_card_rows_iff_exists_det_ne_zero {m : ℕ} {n K : Type*} [Field K] [Fintype n]
    (M : Matrix (Fin m) n K) :
    M.rank = m ↔ ∃ c : Fin m ↪ n, (M.submatrix id c).det ≠ 0 := by
  have h1 := Matrix.rank_eq_card_iff_vecMul_injective M
  rw [Fintype.card_fin] at h1
  rw [h1, Matrix.vecMul_injective_iff,
    Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero]

/-- Determinant commutes with entrywise evaluation of multivariate polynomials. -/
theorem mvPoly_matrix_eval_det {m σ R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (M : Matrix m m (MvPolynomial σ R)) (v : σ → R) :
    (M.map (MvPolynomial.eval v)).det = MvPolynomial.eval v M.det := by
  change ((MvPolynomial.eval v).mapMatrix M).det = MvPolynomial.eval v M.det
  rw [← RingHom.map_det]

/-- If every entry of an `m × m` matrix over `MvPolynomial σ R` has total degree at most `d`,
then its determinant has total degree at most `m * d`. -/
theorem det_totalDegree_le {m : ℕ} {σ R : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin m) (MvPolynomial σ R)) {d : ℕ}
    (hdeg : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ m * d := by
  rw [Matrix.det_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun p _ ↦ ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_
  calc
    ∑ i : Fin m, (M (p i) i).totalDegree ≤ ∑ _ : Fin m, d :=
      Finset.sum_le_sum fun i _ ↦ hdeg (p i) i
    _ = m * d := by simp

/-- If every entry of an `(m + 1) × m` matrix `M` over `MvPolynomial σ R` has total degree at
most `d`, then every entry of `cofactorNullVec M` has total degree at most `m * d`. -/
theorem cofactorNullVec_totalDegree_le {m : ℕ} {σ R : Type*} [CommRing R]
    (M : Matrix (Fin (m + 1)) (Fin m) (MvPolynomial σ R)) {d : ℕ}
    (hdeg : ∀ i j, (M i j).totalDegree ≤ d) (i : Fin (m + 1)) :
    (cofactorNullVec M i).totalDegree ≤ m * d := by
  rw [cofactorNullVec_apply]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hconst : (-1 : MvPolynomial σ R) ^ (i : ℕ) = MvPolynomial.C ((-1 : R) ^ (i : ℕ)) := by
    simp
  rw [hconst, MvPolynomial.totalDegree_C, zero_add]
  exact det_totalDegree_le (M.submatrix i.succAbove id) fun a b ↦ hdeg (i.succAbove a) b

/-- Over a field, if an `m × n` matrix has a nonzero `m × m` column minor, its rank equals `m`. -/
theorem rank_eq_of_det_submatrix_ne_zero {m : ℕ} {n K : Type*} [Field K] [Fintype n]
    (M : Matrix (Fin m) n K) (c : Fin m ↪ n) (hc : (M.submatrix id c).det ≠ 0) :
    M.rank = m :=
  (rank_eq_card_rows_iff_exists_det_ne_zero M).mpr ⟨c, hc⟩

/-- Over a field, if an `(m + 1) × n` matrix `M` has a nonzero left null vector and an `m × m`
submatrix of nonzero determinant, then `M.rank = m`. -/
theorem rank_eq_pred_of_vecMul_eq_zero {m : ℕ} {n K : Type*} [Field K] [Fintype n]
    (M : Matrix (Fin (m + 1)) n K) {v : Fin (m + 1) → K} (hv0 : v ≠ 0)
    (hvM : Matrix.vecMul v M = 0) (r : Fin m ↪ Fin (m + 1)) (c : Fin m ↪ n)
    (hdet : (M.submatrix r c).det ≠ 0) :
    M.rank = m := by
  have hle : M.rank ≤ m := by
    have hnull := LinearMap.finrank_range_add_finrank_ker M.vecMulLinear
    have hv_mem : v ∈ LinearMap.ker M.vecMulLinear := by
      simpa [LinearMap.mem_ker, Matrix.vecMulLinear_apply] using hvM
    have hker_pos : 0 < Module.finrank K (LinearMap.ker M.vecMulLinear) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hv_mem⟩, by simpa using hv0⟩
    have hrange : Module.finrank K (LinearMap.range M.vecMulLinear) = M.rank := by
      rw [range_vecMulLinear, ← Matrix.rank_eq_finrank_span_row]
    rw [hrange, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hnull
    omega
  have hge : m ≤ M.rank := by
    have hrk : (M.submatrix r c).rank = m := by simpa using Matrix.rank_of_det_ne_zero hdet
    exact hrk.symm.trans_le (Matrix.rank_submatrix_le M r c)
  exact le_antisymm hle hge

/-- For any `(m + 1) × (m + 1)` matrix `G` and column index `k`, the cofactor null vector of the
matrix obtained by deleting column `k` has dot product with column `k` equal to `± G.det`. -/
theorem cofactorNullVec_succAbove_dotProduct_col {m : ℕ} {R : Type*} [CommRing R]
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (k : Fin (m + 1)) :
    ∃ ε : ℤˣ, cofactorNullVec (G.submatrix id k.succAbove) ⬝ᵥ G.col k = (ε : R) * G.det := by
  let f : Fin (m + 1) → Fin (m + 1) := Fin.cases k k.succAbove
  have hf_inj : Function.Injective f := by
    intro a b hab
    refine Fin.cases (fun b ↦ Fin.cases (fun _ ↦ rfl) (fun l h ↦ ?_) b)
      (fun l b ↦ Fin.cases (fun h ↦ ?_) (fun l' h ↦ ?_) b) a b hab
    · exact absurd h.symm (Fin.succAbove_ne k l)
    · exact absurd h (Fin.succAbove_ne k l)
    · exact congrArg Fin.succ (Fin.succAbove_right_injective h)
  let σ : Equiv.Perm (Fin (m + 1)) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  have hlap := Matrix.det_succ_column_zero (G.submatrix id σ)
  have hsub (i : Fin (m + 1)) :
      (G.submatrix id σ).submatrix i.succAbove Fin.succ =
        (G.submatrix id k.succAbove).submatrix i.succAbove id := by
    ext a b
    simp [σ, f]
  have hdot : cofactorNullVec (G.submatrix id k.succAbove) ⬝ᵥ G.col k =
      (G.submatrix id σ).det := by
    rw [hlap]
    simp only [dotProduct, cofactorNullVec_apply, Matrix.col_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsub i]
    have hσ0 : σ 0 = k := by simp [σ, f]
    simp only [Matrix.submatrix_apply, id_eq, hσ0]
    ring
  refine ⟨Equiv.Perm.sign σ, ?_⟩
  rw [hdot, Matrix.det_permute']

/-- Over a field, deleting any column from an invertible `(m + 1) × (m + 1)` matrix leaves a
matrix of rank `m`. -/
theorem rank_submatrix_succAbove_of_det_ne_zero {m : ℕ} {K : Type*} [Field K]
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (hG : G.det ≠ 0) (k : Fin (m + 1)) :
    (G.submatrix id k.succAbove).rank = m := by
  rw [cofactorNullVec_ne_zero_iff]
  intro h0
  obtain ⟨ε, hε⟩ := cofactorNullVec_succAbove_dotProduct_col G k
  rw [h0, zero_dotProduct] at hε
  have hunit : IsUnit (ε : K) := ε.isUnit.map (Int.castRingHom K)
  exact hG (hunit.mul_right_eq_zero.mp hε.symm)

end CofactorNullVec

end Papers.arxiv_2204_11364
