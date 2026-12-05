module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amartya Goswami, "Multidimensional population modeling with transition structures",
arXiv:2209.12514 (2022), https://arxiv.org/abs/2209.12514, Applicationes Mathematicae 49(2)
(2022) 165-174. Original paper copyright (c) 2022 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.LinearAlgebra.Matrix.KolmogorovEigenspace
public import Papers.arxiv_2209_12514.Defs

/-!
# Spectral Properties and Normal Form of Reducible Transition Matrices (`arXiv:2209.12514`, §2.2)

Formalization of Section 2.2 of Amartya Goswami, *Multidimensional population modeling with
transition structures* (`main.tex`, `arXiv:2209.12514`):

* **Theorem `\ref{P-F}`**: Perron–Frobenius theorem for general nonnegative matrices.
* **Corollary `\ref{ab}`**: spectral bound and nonnegative eigenvector for general Metzler matrices.
* **Theorem `\ref{Ma}`**: spectral properties of reducible Kolmogorov transition matrices (`0` is
  dominant, `Re λ < 0` for `λ ≠ 0`, and `1` is a left `0`-eigenvector).
* **Theorem `\ref{Ga}`**: Gantmacher's criterion — a reducible nonnegative matrix admits strictly
  positive left and right eigenvectors for `perronRoot A` only if it is block-diagonal.
* **Theorem `\ref{500}`**: every right Perron / `0`-eigenvector of a reducible non-block-diagonal
  Kolmogorov matrix must contain at least one zero coordinate.
* **Normal form (`\ref{nor}`, `\ref{Nor}`) and repaired Theorem `\ref{800}`**: block
  upper-triangular decomposition into closed irreducible Kolmogorov blocks `C_{n_i}` and transient
  irreducible Hurwitz-stable Metzler blocks `T_{j,j}`, characterization of the `0`-eigenspace
  (vanishing on all transient blocks and scalar multiples of component Perron vectors on each closed
  block), and existence of a nonnegative right Perron vector positive on all closed blocks and zero
  on all transient blocks (plus uniqueness of support when `numClosed = 1`).

## Main declarations

* `Papers.arxiv_2209_12514.perron_frobenius_nonneg` (Theorem `\ref{P-F}`)
* `Papers.arxiv_2209_12514.metzler_spectral_bound` (Corollary `\ref{ab}`)
* `Papers.arxiv_2209_12514.reducible_kolmogorov_spectral` (Theorem `\ref{Ma}`)
* `Papers.arxiv_2209_12514.reducible_nonneg_blockDiagonal_of_pos_eigenvectors`
  (Theorem `\ref{Ga}`)
* `Papers.arxiv_2209_12514.reducible_nonneg_exists_fromBlocks_of_pos_eigenvectors`
* `Papers.arxiv_2209_12514.reducible_kolmogorov_nonneg_perronVec_has_zero` (Theorem `\ref{500}`)
* `Papers.arxiv_2209_12514.reducible_kolmogorov_perronVec_has_zero`
* `Papers.arxiv_2209_12514.reducible_kolmogorov_normal_form` (Normal form `\ref{nor}`–`\ref{Nor}`)
* `Papers.arxiv_2209_12514.normalForm_submatrix_equiv_block_structure`
* `Papers.arxiv_2209_12514.normalForm_zero_eigenspace_and_perronVec`
  (repaired Theorem `\ref{800}`)

## Source correspondence

* Theorem `\ref{P-F}` (`main.tex`, lines 181–184): `perron_frobenius_nonneg`.
* Corollary `\ref{ab}` (`main.tex`, lines 188–191): `metzler_spectral_bound`.
* Theorem `\ref{Ma}` (`main.tex`, lines 197–200): `reducible_kolmogorov_spectral`.
* Theorem `\ref{Ga}` (`main.tex`, lines 209–212):
  `reducible_nonneg_blockDiagonal_of_pos_eigenvectors`,
  `reducible_nonneg_exists_fromBlocks_of_pos_eigenvectors`.
* Theorem `\ref{500}` (`main.tex`, lines 216–219):
  `reducible_kolmogorov_nonneg_perronVec_has_zero`, `reducible_kolmogorov_perronVec_has_zero`.
* Equations `\ref{nor}`–`\ref{Nor}` (`main.tex`, lines 247–262):
  `reducible_kolmogorov_normal_form`, `normalForm_submatrix_equiv_block_structure`.
* Theorem `\ref{800}` (`main.tex`, lines 269–281): `normalForm_zero_eigenspace_and_perronVec`.

## Formalization notes

See `Errata.lean` and `Papers/arxiv_2209_12514/README.md` (`## Formalization Notes`) regarding the
block-diagonal exclusion in `\ref{Nor}`, the intermediate two-block irreducibility clarification
in `\ref{nor}` (`main.tex`, lines 254–255), and the existence vs. universal quantification over
closed blocks in Theorem `\ref{800}` when `numClosed ≥ 2`.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2209_12514

section ReducibleTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Perron–Frobenius theorem for general nonnegative matrices**: for every entrywise nonnegative
matrix `A` on a nonempty finite index set, `A.perronRoot` is a dominant eigenvalue with a nonzero
nonnegative right eigenvector `k ≥ 0`. -/
theorem perron_frobenius_nonneg [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg) :
    A.IsDominantEigenvalue A.perronRoot ∧
      ∃ k : ι → ℝ, IsNonnegVec k ∧ k ≠ 0 ∧ A *ᵥ k = A.perronRoot • k := by
  have hdom := Matrix.isDominantEigenvalue_perronRoot_of_nonneg hA
  have hsb := (Matrix.spectralBound_eq_perronRoot_of_nonneg hA).1
  obtain ⟨_, k, hk0, hkne, hAk⟩ := hA.isMetzler.exists_mulVec_eq_smul_spectralBound
  rw [hsb] at hAk
  exact ⟨hdom, k, hk0, hkne, hAk⟩

/-- **Spectral bound of a Metzler matrix**: for every matrix `A` with nonnegative off-diagonal
entries on a nonempty finite index set, `A.spectralBound` is a dominant eigenvalue
(`(A.spectralBound : ℂ) ∈ σ(A)`) with a nonzero nonnegative right eigenvector `k ≥ 0`. -/
theorem metzler_spectral_bound [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsMetzler) :
    A.IsDominantEigenvalue A.spectralBound ∧
      (A.spectralBound : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ∧
      ∃ k : ι → ℝ, IsNonnegVec k ∧ k ≠ 0 ∧ A *ᵥ k = A.spectralBound • k := by
  have hdom := hA.isDominantEigenvalue_spectralBound
  obtain ⟨_, k, hk0, hkne, hAk⟩ := hA.exists_mulVec_eq_smul_spectralBound
  exact ⟨hdom, hdom.1, k, hk0, hkne, hAk⟩

/-- **Spectral properties of a reducible Kolmogorov transition matrix**: a reducible Kolmogorov
matrix `C` has `0` as a dominant eigenvalue (`0 ∈ σ(C)` and `Re μ < 0` for all `μ ∈ σ(C) \ {0}`),
and `1` is a left eigenvector for `0`. -/
theorem reducible_kolmogorov_spectral {C : Matrix ι ι ℝ} (hC : C.IsKolmogorov)
    (hred : C.IsBlockReducible) :
    C.IsDominantEigenvalue 0 ∧ (0 : ℂ) ∈ spectrum ℂ (C.map Complex.ofReal) ∧
      (∀ μ ∈ spectrum ℂ (C.map Complex.ofReal), μ ≠ 0 → μ.re < 0) ∧
      (fun _ : ι ↦ (1 : ℝ)) ᵥ* C = 0 := by
  have _ : Nonempty ι := let ⟨_, ⟨x, _⟩, _, _⟩ := hred; ⟨x⟩
  -- Follow the column-sum argument from Corollary `\ref{ab}` (`metzler_spectral_bound`).
  obtain ⟨hdom_sb, _, k, hk0, hkne, hCk⟩ := metzler_spectral_bound hC.isMetzler
  have hsum_pos : 0 < ∑ i : ι, k i := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hkne
    exact Finset.sum_pos' (fun i _ ↦ hk0 i)
      ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hk0 i₀) (Ne.symm hi₀)⟩
  have hcol_sum : ∑ i : ι, (C *ᵥ k) i = 0 := by
    calc ∑ i : ι, (C *ᵥ k) i
        = ∑ i : ι, ∑ j : ι, C i j * k j := by simp [Matrix.mulVec, dotProduct]
      _ = ∑ j : ι, (∑ i : ι, C i j) * k j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hC.colSum_eq_zero j, zero_mul]
  have hsb_eq : C.spectralBound = 0 := by
    have hrhs : ∑ i : ι, (C *ᵥ k) i = C.spectralBound * ∑ i : ι, k i := by
      rw [hCk]; simp [← Finset.mul_sum]
    rw [hcol_sum] at hrhs
    exact (mul_eq_zero.mp hrhs.symm).resolve_right hsum_pos.ne'
  have hdom : C.IsDominantEigenvalue 0 := by rwa [hsb_eq] at hdom_sb
  have hleft : (fun _ : ι ↦ (1 : ℝ)) ᵥ* C = 0 := by
    ext j
    simpa [Matrix.vecMul, dotProduct] using hC.colSum_eq_zero j
  exact ⟨hdom, hdom.1, hdom.2, hleft⟩

end ReducibleTheory

section ReducibleBlockDiagonal

variable {ι : Type*} [Fintype ι]

/-- **Gantmacher's block-diagonal criterion for reducible nonnegative matrices**: if a reducible
nonnegative matrix `A` admits both a strictly positive right eigenvector `v > 0` and a strictly
positive left eigenvector `w > 0` for its dominant eigenvalue `A.perronRoot`, then `A` is
block-diagonal (`A.IsBlockDiagonal`). -/
theorem reducible_nonneg_blockDiagonal_of_pos_eigenvectors {A : Matrix ι ι ℝ}
    (hnn : A.IsEntrywiseNonneg) (hred : A.IsBlockReducible) {v w : ι → ℝ}
    (hv : IsPosVec v) (hw : IsPosVec w) (hAv : A *ᵥ v = A.perronRoot • v)
    (hwA : w ᵥ* A = A.perronRoot • w) : A.IsBlockDiagonal :=
  Matrix.IsBlockReducible.isBlockDiagonal_of_pos_eigenvectors hnn hred hv hw hAv hwA

end ReducibleBlockDiagonal

section ReducibleBlockDiagonalFromBlocks

/-- **Explicit block-diagonal permutation form for reducible nonnegative matrices**: if a reducible
nonnegative matrix `A` admits strictly positive right and left eigenvectors for `A.perronRoot`,
then `A` is permutation-similar to `Matrix.fromBlocks A₁ 0 0 A₂` with nonempty blocks `A₁, A₂`. -/
theorem reducible_nonneg_exists_fromBlocks_of_pos_eigenvectors.{u} {ι : Type u} [Fintype ι]
    {A : Matrix ι ι ℝ} (hnn : A.IsEntrywiseNonneg) (hred : A.IsBlockReducible)
    {v w : ι → ℝ} (hv : IsPosVec v) (hw : IsPosVec w)
    (hAv : A *ᵥ v = A.perronRoot • v) (hwA : w ᵥ* A = A.perronRoot • w) :
    ∃ (κ₁ κ₂ : Type u), Nonempty κ₁ ∧ Nonempty κ₂ ∧
      ∃ (e : κ₁ ⊕ κ₂ ≃ ι) (A₁ : Matrix κ₁ κ₁ ℝ) (A₂ : Matrix κ₂ κ₂ ℝ),
        A.submatrix e e = Matrix.fromBlocks A₁ 0 0 A₂ :=
  Matrix.isBlockDiagonal_iff_exists_equiv_fromBlocks.mp
    (reducible_nonneg_blockDiagonal_of_pos_eigenvectors hnn hred hv hw hAv hwA)

end ReducibleBlockDiagonalFromBlocks

section ReducibleZeroEntry

variable {ι : Type*} [Fintype ι]

/-- **Zero-coordinate theorem for nonnegative right `0`-eigenvectors**: for a reducible
Kolmogorov matrix `C` that is not block-diagonal, every nonnegative right `0`-eigenvector `k ≥ 0`
must contain at least one zero entry `k i = 0`. -/
theorem reducible_kolmogorov_nonneg_perronVec_has_zero {C : Matrix ι ι ℝ} (hC : C.IsKolmogorov)
    (hred : C.IsBlockReducible) (hnbd : ¬ C.IsBlockDiagonal) {k : ι → ℝ}
    (hk : IsNonnegVec k) (hCk : C *ᵥ k = 0) : ∃ i : ι, k i = 0 := by
  by_contra hall
  push Not at hall
  have hkpos : IsPosVec k := fun i ↦ lt_of_le_of_ne (hk i) (Ne.symm (hall i))
  have h1pos : IsPosVec (fun _ : ι ↦ (1 : ℝ)) := fun _ ↦ zero_lt_one
  have hCk' : C *ᵥ k = (0 : ℝ) • k := by simp [hCk]
  have h1C : (fun _ : ι ↦ (1 : ℝ)) ᵥ* C = (0 : ℝ) • (fun _ : ι ↦ (1 : ℝ)) := by
    simp [hC.vecMul_ones_eq_zero]
  exact hnbd (hC.isMetzler.isBlockDiagonal_of_pos_eigenvectors hred hkpos h1pos hCk' h1C)

/-- **Unrestricted zero-coordinate theorem for right `0`-eigenvectors**: for a reducible
Kolmogorov matrix `C` that is not block-diagonal, **every** right `0`-eigenvector `k` (`C *ᵥ k = 0`,
even without sign hypotheses) must contain at least one zero entry `k i = 0`. -/
theorem reducible_kolmogorov_perronVec_has_zero {C : Matrix ι ι ℝ} (hC : C.IsKolmogorov)
    (hred : C.IsBlockReducible) (hnbd : ¬ C.IsBlockDiagonal) {k : ι → ℝ} (hCk : C *ᵥ k = 0) :
    ∃ i : ι, k i = 0 :=
  hC.exists_eq_zero_of_mulVec_eq_zero_of_not_isBlockDiagonal hred hnbd hCk

end ReducibleZeroEntry

section ReducibleNormalForm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Block upper-triangular normal form decomposition**: every Kolmogorov matrix `C` on a
nonempty finite index set admits a `Matrix.KolmogorovNormalForm` `nf` (with associated index
permutation `nf.equiv`) ordering closed components `nf.closedSet a` (`a : Fin nf.numClosed`) before
transient components `nf.transientSet b` (`b : Fin nf.numTransient`) such that:
1. each closed block `nf.closedBlock a` is a block-irreducible Kolmogorov matrix with `0` as a
   simple, strictly dominant eigenvalue;
2. each transient block `nf.transientBlock b` is a block-irreducible Metzler matrix with
   `spectralBound < 0`, invertible (`IsUnit`), and all eigenvalues in `{Re μ < 0}`;
3. off-diagonal closed-to-closed, closed-to-transient, and lower-triangular transient-to-transient
   entries vanish (so `C.submatrix nf.equiv nf.equiv` is block upper-triangular);
4. each transient block has at least one strictly positive outgoing entry strictly above it;
5. if `C` is reducible and not block-diagonal, then `0 < nf.numTransient` and every closed block
   row `a : Fin nf.numClosed` receives at least one strictly positive entry `0 < C i j` from some
   transient block `b` (`i ∈ nf.closedSet a`, `j ∈ nf.transientSet b`). -/
theorem reducible_kolmogorov_normal_form [Nonempty ι] {C : Matrix ι ι ℝ} (hC : C.IsKolmogorov) :
    ∃ nf : C.KolmogorovNormalForm,
      (∀ a : Fin nf.numClosed,
        (nf.closedBlock a).IsKolmogorov ∧ (nf.closedBlock a).IsBlockIrreducible ∧
        (nf.closedBlock a).IsDominantEigenvalue 0 ∧ (nf.closedBlock a).IsSimpleEigenvalue 0) ∧
      (∀ b : Fin nf.numTransient,
        (nf.transientBlock b).IsMetzler ∧ (nf.transientBlock b).IsBlockIrreducible ∧
        (nf.transientBlock b).spectralBound < 0 ∧ IsUnit (nf.transientBlock b) ∧
        ∀ μ ∈ spectrum ℂ ((nf.transientBlock b).map Complex.ofReal), μ.re < 0) ∧
      (∀ ⦃a₁ a₂ : Fin nf.numClosed⦄, a₁ ≠ a₂ →
        ∀ i ∈ nf.closedSet a₁, ∀ j ∈ nf.closedSet a₂, C i j = 0) ∧
      (∀ (a : Fin nf.numClosed) (b : Fin nf.numTransient),
        ∀ i ∈ nf.transientSet b, ∀ j ∈ nf.closedSet a, C i j = 0) ∧
      (∀ ⦃b b' : Fin nf.numTransient⦄, b < b' →
        ∀ i ∈ nf.transientSet b', ∀ j ∈ nf.transientSet b, C i j = 0) ∧
      (∀ b : Fin nf.numTransient, ∃ j ∈ nf.transientSet b, ∃ i ∉ nf.transientSet b, 0 < C i j ∧
        ((∃ a : Fin nf.numClosed, i ∈ nf.closedSet a) ∨
          ∃ b' : Fin nf.numTransient, b' < b ∧ i ∈ nf.transientSet b')) ∧
      (C.IsBlockReducible → ¬ C.IsBlockDiagonal → 0 < nf.numTransient ∧
        ∀ a : Fin nf.numClosed, ∃ (b : Fin nf.numTransient) (i : ι) (j : ι),
          i ∈ nf.closedSet a ∧ j ∈ nf.transientSet b ∧ 0 < C i j) := by
  obtain ⟨nf⟩ := hC.exists_normalForm
  refine ⟨nf, fun a ↦ ?_, fun b ↦ ?_, fun _ _ hne i hi j hj ↦ ?_,
    fun a b i hi j hj ↦ ?_, fun _ _ hlt i hi j hj ↦ ?_, fun b ↦ ?_, fun hred hnbd ↦ ?_⟩
  · have hKol := nf.isKolmogorov_closedBlock hC a
    have hIrr := nf.isBlockIrreducible_closedBlock hC a
    exact ⟨hKol, hIrr, hKol.isDominantEigenvalue_zero_of_isBlockIrreducible hIrr,
      hKol.isSimpleEigenvalue_zero_of_isBlockIrreducible hIrr⟩
  · have hsb := nf.spectralBound_transientBlock_lt_zero hC b
    exact ⟨nf.isMetzler_transientBlock hC b, nf.isBlockIrreducible_transientBlock hC b,
      hsb.1, nf.isUnit_transientBlock hC b, hsb.2⟩
  · exact nf.apply_eq_zero_closed_of_ne hne hi hj
  · exact nf.apply_eq_zero_transient_of_closed a b hi hj
  · exact nf.transient_upperTriangular hlt i hi j hj
  · exact nf.exists_pos_outgoing_of_transient hC b
  · have hnt : 0 < nf.numTransient :=
      nf.numTransient_pos_of_reducible_not_isBlockDiagonal hC hred hnbd
    refine ⟨hnt, fun a ↦ ?_⟩
    let s : Finset ι := nf.closedSet a
    obtain ⟨x, _, hxeq⟩ := nf.isClosed_closedSet a
    have hs_ne : s.Nonempty := ⟨x, by
      change x ∈ nf.closedSet a
      rw [hxeq]
      exact Matrix.self_mem_transitionClass C x⟩
    obtain ⟨y, hy_tr, hyeq⟩ := nf.isTransient_transientSet ⟨0, hnt⟩
    have hy_mem : y ∈ nf.transientSet ⟨0, hnt⟩ := by
      rw [hyeq]; exact Matrix.self_mem_transitionClass C y
    have hy_not : y ∉ s := fun hys ↦
      hy_tr ((nf.mem_closedSet_iff y).mp ⟨a, hys⟩)
    have hs_nu : s ≠ Finset.univ := fun huniv ↦ hy_not (huniv ▸ Finset.mem_univ y)
    have hcut1 : ∀ i ∉ s, ∀ j ∈ s, C i j = 0 := fun i hi j hj ↦
      nf.apply_eq_zero_of_notMem_closedSet a hi hj
    have hex : ∃ i ∈ s, ∃ j ∉ s, C i j ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hnbd ⟨s, hs_ne, hs_nu, hcut1, hno⟩
    obtain ⟨i, hi, j, hj_not, hij_ne⟩ := hex
    have hij : i ≠ j := fun h ↦ hj_not (h ▸ hi)
    have hpos : 0 < C i j := lt_of_le_of_ne (hC.isMetzler i j hij) (Ne.symm hij_ne)
    have hj_tr : Matrix.IsTransientState C j := by
      intro hj_cl
      obtain ⟨a', ha'⟩ := (nf.mem_closedSet_iff j).mpr hj_cl
      have hne : a' ≠ a := fun h ↦ hj_not (by change j ∈ nf.closedSet a; rw [← h]; exact ha')
      exact hpos.ne' (nf.apply_eq_zero_closed_of_ne hne.symm hi ha')
    obtain ⟨b, hb⟩ := (nf.mem_transientSet_iff j).mpr hj_tr
    exact ⟨b, i, j, hi, hb, hpos⟩

end ReducibleNormalForm

section NormalFormPermutationAndEigenspace

variable {ι : Type*} [Fintype ι]

/-- **Explicit block-upper-triangular permutation form**: reindexing `C` by `nf.equiv` places the
closed blocks `nf.closedBlock a` on the upper-left diagonal, zero off-diagonal closed blocks, zero
lower-left closed-to-transient block, and the transient blocks `nf.transientBlock b` on the
upper-triangular lower-right diagonal. -/
theorem normalForm_submatrix_equiv_block_structure {C : Matrix ι ι ℝ}
    (nf : C.KolmogorovNormalForm) :
    (∀ (a : Fin nf.numClosed) (i j : ↥(nf.closedSet a)),
      C.submatrix nf.equiv nf.equiv (Sum.inl ⟨a, i⟩) (Sum.inl ⟨a, j⟩) = nf.closedBlock a i j) ∧
    (∀ (b : Fin nf.numTransient) (i j : ↥(nf.transientSet b)),
      C.submatrix nf.equiv nf.equiv (Sum.inr ⟨b, i⟩) (Sum.inr ⟨b, j⟩) = nf.transientBlock b i j) ∧
    (∀ ⦃a₁ a₂ : Fin nf.numClosed⦄, a₁ ≠ a₂ →
      ∀ (i : ↥(nf.closedSet a₁)) (j : ↥(nf.closedSet a₂)),
        C.submatrix nf.equiv nf.equiv (Sum.inl ⟨a₁, i⟩) (Sum.inl ⟨a₂, j⟩) = 0) ∧
    (∀ (a : Fin nf.numClosed) (b : Fin nf.numTransient)
      (i : ↥(nf.transientSet b)) (j : ↥(nf.closedSet a)),
        C.submatrix nf.equiv nf.equiv (Sum.inr ⟨b, i⟩) (Sum.inl ⟨a, j⟩) = 0) ∧
    (∀ ⦃b b' : Fin nf.numTransient⦄, b < b' →
      ∀ (i : ↥(nf.transientSet b')) (j : ↥(nf.transientSet b)),
        C.submatrix nf.equiv nf.equiv (Sum.inr ⟨b', i⟩) (Sum.inr ⟨b, j⟩) = 0) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun _ _ hne i j ↦ nf.apply_eq_zero_closed_of_ne hne i.2 j.2,
    fun a b i j ↦ nf.apply_eq_zero_transient_of_closed a b i.2 j.2,
    fun _ _ hlt i j ↦ nf.transient_upperTriangular hlt i.1 i.2 j.1 j.2⟩

/-- **Support and `0`-eigenspace characterization in normal form**: for any Kolmogorov matrix `C`
with normal form `nf`:
1. Every right `0`-eigenvector `k` (`C *ᵥ k = 0`) vanishes on every transient block
   `nf.transientSet b` and restricts on each closed block `nf.closedSet a` to a scalar multiple of
   the unique normalized positive Perron vector of `nf.closedBlock a`.
2. There exists a nonnegative right Perron vector `k ≥ 0` (`k ≠ 0`, `C *ᵥ k = 0`) whose positive
   entries are precisely the closed states (`0 < k i ↔ IsClosedState C i`) and whose zero entries
   are precisely the transient states (`k i = 0 ↔ IsTransientState C i`).
3. When there is a unique closed block (`nf.numClosed = 1`), **every** nonzero nonnegative right
   Perron vector `k ≥ 0` (`k ≠ 0`, `C *ᵥ k = 0`) is strictly positive on all closed states and zero
   on all transient states. -/
theorem normalForm_zero_eigenspace_and_perronVec {C : Matrix ι ι ℝ}
    (hC : C.IsKolmogorov) (nf : C.KolmogorovNormalForm) :
    (∀ {k : ι → ℝ}, C *ᵥ k = 0 →
      (∀ (b : Fin nf.numTransient) (j : ι), j ∈ nf.transientSet b → k j = 0) ∧
      (∀ a : Fin nf.numClosed, ∃ v : ↥(nf.closedSet a) → ℝ,
        IsPosVec v ∧ nf.closedBlock a *ᵥ v = 0 ∧ ∑ i, v i = 1 ∧
        (fun i : ↥(nf.closedSet a) ↦ k i.1) = (∑ i : ↥(nf.closedSet a), k i.1) • v)) ∧
    (∃ k : ι → ℝ, IsNonnegVec k ∧ k ≠ 0 ∧ C *ᵥ k = 0 ∧
      (∀ i : ι, 0 < k i ↔ Matrix.IsClosedState C i) ∧
      (∀ i : ι, k i = 0 ↔ Matrix.IsTransientState C i)) ∧
    (nf.numClosed = 1 → ∀ {k : ι → ℝ}, IsNonnegVec k → k ≠ 0 → C *ᵥ k = 0 →
      (∀ i : ι, 0 < k i ↔ Matrix.IsClosedState C i) ∧
      (∀ i : ι, k i = 0 ↔ Matrix.IsTransientState C i)) := by
  refine ⟨fun {k} hCk ↦ ⟨(nf.apply_eq_zero_of_mulVec_eq_zero_transient hC hCk).1, fun a ↦ ?_⟩,
    nf.exists_nonneg_perronVec_support_eq_closed hC, fun hm1 {k} hk_nn hk_ne hCk ↦ ?_⟩
  · obtain ⟨v, hvpos, hCv, hvsum, hspan⟩ := nf.exists_smul_closedBlock_of_mulVec_eq_zero hC a
    exact ⟨v, hvpos, hCv, hvsum, hspan hCk⟩
  · have htr0 := (nf.apply_eq_zero_of_mulVec_eq_zero_transient hC hCk).2
    let a₀ : Fin nf.numClosed := ⟨0, nf.numClosed_pos⟩
    obtain ⟨v, hvpos, _, _, hspan⟩ := nf.exists_smul_closedBlock_of_mulVec_eq_zero hC a₀
    have hres := hspan hCk
    have hsum_pos : 0 < ∑ j : ↥(nf.closedSet a₀), k j.1 := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hk_ne
      have hi₀_cl : Matrix.IsClosedState C i₀ := by
        by_contra hnot_cl
        exact hi₀ (htr0 i₀ hnot_cl)
      obtain ⟨a, ha⟩ := (nf.mem_closedSet_iff i₀).mpr hi₀_cl
      have ha_eq : a = a₀ := Fin.ext (by have := a.isLt; omega)
      have hi₀_a0 : i₀ ∈ nf.closedSet a₀ := ha_eq ▸ ha
      exact Finset.sum_pos' (fun j _ ↦ hk_nn j.1)
        ⟨⟨i₀, hi₀_a0⟩, Finset.mem_univ _, lt_of_le_of_ne (hk_nn i₀) (Ne.symm hi₀)⟩
    have hk_pos_iff : ∀ i : ι, 0 < k i ↔ Matrix.IsClosedState C i := fun i ↦ by
      constructor
      · intro hpos
        by_contra htr
        exact hpos.ne' (htr0 i htr)
      · intro hcl
        obtain ⟨a, ha⟩ := (nf.mem_closedSet_iff i).mpr hcl
        have ha_eq : a = a₀ := Fin.ext (by have := a.isLt; omega)
        have hi_a0 : i ∈ nf.closedSet a₀ := ha_eq ▸ ha
        have hval := congrFun hres ⟨i, hi_a0⟩
        simp only [Pi.smul_apply, smul_eq_mul] at hval
        rw [hval]
        exact mul_pos hsum_pos (hvpos ⟨i, hi_a0⟩)
    refine ⟨hk_pos_iff, fun i ↦ ?_⟩
    rw [Matrix.isTransientState_def, ← hk_pos_iff i]
    exact ⟨fun h0 hpos ↦ hpos.ne' h0, fun hnotpos ↦ le_antisymm (not_lt.mp hnotpos) (hk_nn i)⟩

end NormalFormPermutationAndEigenspace

end Papers.arxiv_2209_12514
