module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amartya Goswami, "Multidimensional population modeling with transition structures",
arXiv:2209.12514 (2022), https://arxiv.org/abs/2209.12514, Applicationes Mathematicae 49(2)
(2022) 165-174. Original paper copyright (c) 2022 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2209_12514.Defs

/-!
# Spectral Properties of Irreducible Transition Matrices (`arXiv:2209.12514`, Section 2.1)

Formalization of Section 2.1 of Amartya Goswami, *Multidimensional population modeling with
transition structures* (`main.tex`, `arXiv:2209.12514`):

* **Theorem `\ref{PF}`**: Perron–Frobenius theorem for irreducible nonnegative matrices.
* **Corollary `\ref{abc}`**: spectral bound, strictly positive eigenvector, strict dominance, and
  simplicity for Metzler (nonnegative off-diagonal) matrices, together with the unconditional
  general-Metzler part (see `Errata.lean` for why positivity of `v` requires irreducibility).
* **Theorem `\ref{402}`**: spectral properties of irreducible Kolmogorov transition matrices (`0` is
  a simple strictly dominant eigenvalue, all other eigenvalues satisfy `Re λ < 0`, `1` is a left
  `0`-eigenvector, and there is a unique normalized strictly positive right Perron vector).

## Main declarations

* `Papers.arxiv_2209_12514.perron_frobenius_irreducible` (Theorem `\ref{PF}`)
* `Papers.arxiv_2209_12514.perron_frobenius_blockIrreducible` (Theorem `\ref{PF}` under block
  irreducibility for `|ι| ≥ 2`)
* `Papers.arxiv_2209_12514.perron_frobenius_blockIrreducible_of_ne_zero`
  (Theorem `\ref{PF}` under block irreducibility for `A ≠ 0`)
* `Papers.arxiv_2209_12514.metzler_irreducible_spectral` (Corollary `\ref{abc}`, irreducible form)
* `Papers.arxiv_2209_12514.metzler_general_spectral` (unconditional Metzler spectrum part of
  Corollary `\ref{abc}`)
* `Papers.arxiv_2209_12514.irreducible_kolmogorov_spectral` (Theorem `\ref{402}`)

## Source correspondence

* Theorem `\ref{PF}` (`main.tex`, lines 140–143):
  `perron_frobenius_irreducible`, `perron_frobenius_blockIrreducible`,
  `perron_frobenius_blockIrreducible_of_ne_zero`.
* Corollary `\ref{abc}` (`main.tex`, lines 149–160):
  `metzler_irreducible_spectral`, `metzler_general_spectral`.
* Theorem `\ref{402}` (`main.tex`, lines 167–176):
  `irreducible_kolmogorov_spectral`.

## Formalization notes

* **Theorem `\ref{PF}` (`1 × 1` edge case)**: under Definition 2.4 (`main.tex`, lines 133–135),
  a `1 × 1` matrix cannot be decomposed into two nonempty square blocks, so the `1 × 1` zero
  matrix `[0]` is vacuously block-irreducible (`IsBlockIrreducible`) and entrywise nonnegative,
  yet has only eigenvalue `0` rather than `> 0`. Thus the block-irreducible form of
  Theorem `\ref{PF}` holds for `|ι| ≥ 2` (`perron_frobenius_blockIrreducible`) or `A ≠ 0`
  (`perron_frobenius_blockIrreducible_of_ne_zero`), while `IsIrreducible` excludes `[0]`
  automatically (`perron_frobenius_irreducible`).
* **Corollary `\ref{abc}`(i) (`main.tex`, lines 149–160)**: the existence of a strictly positive
  right eigenvector `v > 0` requires irreducibility; see `Errata.lean` and
  `Papers/arxiv_2209_12514/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2209_12514

section IrreducibleTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Perron–Frobenius theorem for irreducible nonnegative matrices**: an irreducible nonnegative
matrix `A` on a nonempty finite index set has a positive dominant, simple eigenvalue (namely
`A.perronRoot > 0`) and a corresponding right eigenvector `v > 0` with strictly positive
coordinates. -/
theorem perron_frobenius_irreducible [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    0 < A.perronRoot ∧ A.IsDominantEigenvalue A.perronRoot ∧
      A.IsSimpleEigenvalue (A.perronRoot : ℂ) ∧
      ∃ v : ι → ℝ, IsPosVec v ∧ A *ᵥ v = A.perronRoot • v := by
  obtain ⟨hpos, hdom, hsimp, v, hv, hAv⟩ := hA.perronFrobenius_real
  exact ⟨hpos, hdom, hsimp, v, hv, hAv⟩

/-- **Block-irreducible Perron–Frobenius theorem in dimension `≥ 2`**: every block-irreducible
entrywise nonnegative matrix on a nontrivial finite index type is irreducible in the
strongly-connected sense and satisfies the Perron–Frobenius conclusion. -/
theorem perron_frobenius_blockIrreducible [Nontrivial ι] {A : Matrix ι ι ℝ}
    (hnn : A.IsEntrywiseNonneg) (hirr : A.IsBlockIrreducible) :
    0 < A.perronRoot ∧ A.IsDominantEigenvalue A.perronRoot ∧
      A.IsSimpleEigenvalue (A.perronRoot : ℂ) ∧
      ∃ v : ι → ℝ, IsPosVec v ∧ A *ᵥ v = A.perronRoot • v :=
  perron_frobenius_irreducible ((Matrix.isIrreducible_iff_isBlockIrreducible hnn).mpr hirr)

/-- **Block-irreducible Perron–Frobenius theorem for nonzero matrices**: every nonzero
block-irreducible entrywise nonnegative matrix on a nonempty finite index type is irreducible
in the strongly-connected sense and satisfies the Perron–Frobenius conclusion (only the `1 × 1`
zero matrix `[0]` is excluded). -/
theorem perron_frobenius_blockIrreducible_of_ne_zero [Nonempty ι] {A : Matrix ι ι ℝ}
    (hnn : A.IsEntrywiseNonneg) (hirr : A.IsBlockIrreducible) (hne : A ≠ 0) :
    0 < A.perronRoot ∧ A.IsDominantEigenvalue A.perronRoot ∧
      A.IsSimpleEigenvalue (A.perronRoot : ℂ) ∧
      ∃ v : ι → ℝ, IsPosVec v ∧ A *ᵥ v = A.perronRoot • v := by
  rcases subsingleton_or_nontrivial ι with hsub | hnontriv
  · have hdiag : ∀ i : ι, 0 < A i i := by
      have hex : ∃ i₀ j₀ : ι, A i₀ j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne (Matrix.ext hall)
      obtain ⟨i₀, j₀, hij⟩ := hex
      intro i
      have hi : A i i = A i₀ j₀ := by congr <;> exact Subsingleton.elim _ _
      exact lt_of_le_of_ne (hnn.apply i i) (hi ▸ hij).symm
    exact perron_frobenius_irreducible
      (Matrix.isIrreducible_of_isBlockIrreducible_of_diag_pos hnn hdiag hirr)
  · exact perron_frobenius_blockIrreducible hnn hirr

/-- **Spectral properties of block-irreducible Metzler matrices**: a block-irreducible Metzler
matrix `A` (nonnegative off-diagonal entries) satisfies:
1. `A.spectralBound ∈ σ(A)` and there exists a strictly positive vector `v > 0` with
   `A *ᵥ v = A.spectralBound • v`;
2. `μ.re < A.spectralBound` for all `μ ∈ σ(A) \ {A.spectralBound}`;
3. `A.spectralBound` has algebraic multiplicity `1` (`A.IsSimpleEigenvalue`). -/
theorem metzler_irreducible_spectral {A : Matrix ι ι ℝ} (hA : A.IsMetzler)
    (hirr : A.IsBlockIrreducible) :
    ((A.spectralBound : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ∧
      ∃ v : ι → ℝ, IsPosVec v ∧ A *ᵥ v = A.spectralBound • v) ∧
      (∀ μ ∈ spectrum ℂ (A.map Complex.ofReal),
        μ ≠ (A.spectralBound : ℂ) → μ.re < A.spectralBound) ∧
      A.IsSimpleEigenvalue (A.spectralBound : ℂ) := by
  obtain ⟨hdom, hsimp, v, hv, hAv, _⟩ :=
    hA.exists_pos_mulVec_eq_smul_spectralBound_of_isBlockIrreducible hirr
  exact ⟨⟨hdom.1, v, hv, hAv⟩, hdom.2, hsimp⟩

/-- **Unconditional spectral bound and dominance for general Metzler matrices**: without assuming
irreducibility, `A.spectralBound` still belongs to `σ(A)` and satisfies `μ.re < A.spectralBound`
for all `μ ∈ σ(A) \ {A.spectralBound}`, with a nonzero nonnegative right eigenvector `v ≥ 0`
(which need not be strictly positive in the reducible case). -/
theorem metzler_general_spectral [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsMetzler) :
    (A.spectralBound : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ∧
      A.IsDominantEigenvalue A.spectralBound ∧
      (∀ μ ∈ spectrum ℂ (A.map Complex.ofReal),
        μ ≠ (A.spectralBound : ℂ) → μ.re < A.spectralBound) ∧
      ∃ v : ι → ℝ, IsNonnegVec v ∧ v ≠ 0 ∧ A *ᵥ v = A.spectralBound • v := by
  have hdom := hA.isDominantEigenvalue_spectralBound
  obtain ⟨_, v, hv, hvne, hAv⟩ := hA.exists_mulVec_eq_smul_spectralBound
  exact ⟨hdom.1, hdom, hdom.2, v, hv, hvne, hAv⟩

/-- **Spectral properties of an irreducible Kolmogorov transition matrix**: if `C` is a
block-irreducible Kolmogorov matrix, then:
1. `0` is a simple, strictly dominant eigenvalue of `C`, and every `μ ∈ σ(C) \ {0}` satisfies
   `μ.re < 0`;
2. the constant all-ones vector `1` is a left eigenvector for `0` (`(fun _ ↦ 1) ᵥ* C = 0`);
3. there exists a unique normalized strictly positive right Perron vector `k > 0` with
   `C *ᵥ k = 0` and `∑ i, k i = 1`, and `k` spans `ker C`. -/
theorem irreducible_kolmogorov_spectral {C : Matrix ι ι ℝ} (hC : C.IsKolmogorov)
    (hirr : C.IsBlockIrreducible) :
    C.IsDominantEigenvalue 0 ∧ C.IsSimpleEigenvalue 0 ∧
      (∀ μ ∈ spectrum ℂ (C.map Complex.ofReal), μ ≠ 0 → μ.re < 0) ∧
      (fun _ : ι ↦ (1 : ℝ)) ᵥ* C = 0 ∧
      ∃! k : ι → ℝ, (IsPosVec k ∧ C *ᵥ k = 0 ∧ ∑ i, k i = 1) ∧
        ∀ w : ι → ℝ, C *ᵥ w = 0 → w = (∑ i, w i) • k := by
  have _ : Nonempty ι := hirr.nonempty
  -- Apply the irreducible Metzler spectral theorem to obtain `v > 0` with `C *ᵥ v = s(C) • v`.
  obtain ⟨⟨hmem, v, hvpos, hCv⟩, hre_sb, hsimp_sb⟩ :=
    metzler_irreducible_spectral hC.isMetzler hirr
  -- Sum the system `C *ᵥ v = s(C) • v` over all coordinates; zero column sums force `0 = s(C) ∑ v`.
  have hcol_sum : ∑ i : ι, (C *ᵥ v) i = 0 := by
    calc ∑ i : ι, (C *ᵥ v) i
        = ∑ i : ι, ∑ j : ι, C i j * v j := by simp [Matrix.mulVec, dotProduct]
      _ = ∑ j : ι, (∑ i : ι, C i j) * v j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hC.colSum_eq_zero j, zero_mul]
  have hsum_v : 0 < ∑ i : ι, v i :=
    Finset.sum_pos (fun i _ ↦ hvpos i) Finset.univ_nonempty
  have hsb_eq : C.spectralBound = 0 := by
    have hrhs : ∑ i : ι, (C *ᵥ v) i = C.spectralBound * ∑ i : ι, v i := by
      rw [hCv]; simp [← Finset.mul_sum]
    rw [hcol_sum] at hrhs
    exact (mul_eq_zero.mp hrhs.symm).resolve_right hsum_v.ne'
  have hdom : C.IsDominantEigenvalue 0 := by
    refine ⟨by simpa [hsb_eq] using hmem, fun μ hμ hne ↦ ?_⟩
    simpa [hsb_eq] using hre_sb μ hμ (by simpa [hsb_eq] using hne)
  have hsimp : C.IsSimpleEigenvalue 0 := by
    simpa [hsb_eq] using hsimp_sb
  have hre : ∀ μ ∈ spectrum ℂ (C.map Complex.ofReal), μ ≠ 0 → μ.re < 0 := fun μ hμ hne ↦ by
    simpa using hdom.2 μ hμ (by simpa using hne)
  have hleft : (fun _ : ι ↦ (1 : ℝ)) ᵥ* C = 0 := by
    ext j
    simpa [Matrix.vecMul, dotProduct] using hC.colSum_eq_zero j
  -- Normalize `v > 0` by `∑ i, v i` to obtain the unique unit-sum right Perron vector `k > 0`.
  have hCv0 : C *ᵥ v = 0 := by simpa [hsb_eq] using hCv
  let k : ι → ℝ := (∑ i, v i)⁻¹ • v
  have hkpos : IsPosVec k := fun i ↦ mul_pos (inv_pos.mpr hsum_v) (hvpos i)
  have hCk : C *ᵥ k = 0 := by simp [k, Matrix.mulVec_smul, hCv0]
  have hksum : ∑ i, k i = 1 := by simp [k, ← Finset.mul_sum, inv_mul_cancel₀ hsum_v.ne']
  have hspan : ∀ w : ι → ℝ, C *ᵥ w = 0 → w = (∑ i, w i) • k := fun w hw ↦ by
    have hk_sb : C *ᵥ k = C.spectralBound • k := by rw [hsb_eq, zero_smul, hCk]
    have hw_sb : C *ᵥ w = C.spectralBound • w := by rw [hsb_eq, zero_smul, hw]
    obtain ⟨a, rfl⟩ :=
      hC.isMetzler.exists_pos_eq_smul_of_mulVec_eq_smul_of_isBlockIrreducible hirr hkpos hk_sb hw_sb
    have hsum_a : ∑ i, (a • k) i = a := by simp [← Finset.mul_sum, hksum]
    rw [hsum_a]
  refine ⟨hdom, hsimp, hre, hleft, k, ⟨⟨hkpos, hCk, hksum⟩, hspan⟩,
    fun k' ⟨⟨_, hCk', hk'sum⟩, _⟩ ↦ ?_⟩
  rw [hspan k' hCk', hk'sum, one_smul]

end IrreducibleTheory

end Papers.arxiv_2209_12514
