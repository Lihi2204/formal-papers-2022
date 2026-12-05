module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Pascal Gollin, Attila Joó, "Matching
   variables to equations in infinite linear equation systems", arXiv:2211.12917 (v1),
   https://arxiv.org/abs/2211.12917. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12917.SaturatedRank

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finsupp.Encodable

/-!
# Variable-to-Equation Matchings and Diagonal Rearrangement for Infinite Thin Systems

Complete formalization (under standard Lean axioms) of the main theorems, corollaries, sharpness
counterexamples, and infinite non-degenerate witnesses of J. Pascal Gollin and Attila Joó,
*Matching variables to equations in infinite linear equation systems* (`arXiv:2211.12917v1`,
`Infinite_thin_linear_equation_systems.tex`):

1. **Main Theorem (`exists_isMatching_coversTop_supportBipartiteGraph`,
   `exists_injective_apply_ne_zero_of_rowThin`,
   `exists_injective_apply_ne_zero_of_rowThin_of_trivial_ker`,
   `exists_injective_mem_support_of_isThinlyIndependent`)**: if a row-thin homogeneous linear
   equation system $\sum_{j \in J} A_{i, j} x_j = 0$ ($i \in I$) over a field $F$ admits only the
   trivial solution $x = 0$, then its support bipartite graph $G_A = (J, I, E)$ admits a matching
   covering $J$, equivalently an injection $\varphi : J \to I$ with $A_{\varphi(j), j} \neq 0$ for
   every $j \in J$, and every thinly independent family admits a system of distinct representatives
   for its supports.
2. **Diagonal Rearrangement Corollary
   (`exists_isPerfectMatching_supportBipartiteGraph_of_isThinlyIndependent`,
   `exists_bijective_apply_ne_zero_of_isThinlyIndependent`,
   `exists_equiv_apply_ne_zero_of_isThinlyIndependent`,
   `exists_equiv_submatrix_diag_ne_zero_of_isThinlyIndependent`)**: when both the column family and
   the row family of $A : I \times J \to F$ are thinly independent, combining the main theorem on
   $A$ and $A^{\mathsf{T}}$ with the bipartite Cantor–Bernstein theorem yields a perfect matching in
   $G_A$, equivalently a bijection $\psi : J \to I$ reindexing the rows of $A$ so that every
   diagonal entry $A_{\psi(j), j}$ is non-zero.
3. **Sharpness of Thin Independence in $\mathrm{GF}(2)^{\mathbb{N}}$
   (`not_exists_injective_of_basis_nat_zmod2`, `exists_basis_nat_zmod2_not_injective_nat`,
   `not_exists_injective_apply_ne_zero_zmod2UnitOnesFamily`,
   `zmod2UnitOnesFamily_thin_linearIndependent_no_support_injection`)**: neither arbitrary vector
   space bases of $\mathrm{GF}(2)^{\mathbb{N}}$ nor thin finitarily linearly independent families
   (specifically the unit vectors together with the all-ones vector in
   $\mathrm{GF}(2)^{\mathbb{N}}$) admit support-selecting injections into $\mathbb{N}$.
4. **Non-Degenerate Infinite Intended-Domain Witnesses (`coupledSwapMatrix`,
   `duplicatedRowMatrix`)**: an infinite coupled non-monomial matrix over any field $F$ with
   identically zero diagonal and infinitely many multi-variable rows satisfying both hypotheses of
   the diagonal rearrangement corollary, and a one-sided infinite matrix with thinly independent
   columns (admitting a support injection) whose duplicated rows prevent any support bijection.

## Main declarations

* `Papers.arxiv_2211_12917.exists_isMatching_coversTop_supportBipartiteGraph`,
  `Papers.arxiv_2211_12917.exists_injective_apply_ne_zero_of_rowThin`,
  `Papers.arxiv_2211_12917.exists_injective_apply_ne_zero_of_rowThin_of_trivial_ker`,
  `Papers.arxiv_2211_12917.exists_injective_apply_ne_zero_of_isThinlyIndependent`,
  `Papers.arxiv_2211_12917.exists_injective_mem_support_of_isThinlyIndependent`.
* `Papers.arxiv_2211_12917.exists_isPerfectMatching_supportBipartiteGraph_of_isThinlyIndependent`,
  `Papers.arxiv_2211_12917.exists_bijective_apply_ne_zero_of_isThinlyIndependent`,
  `Papers.arxiv_2211_12917.exists_equiv_apply_ne_zero_of_isThinlyIndependent`,
  `Papers.arxiv_2211_12917.exists_equiv_submatrix_diag_ne_zero_of_isThinlyIndependent`.
* `Papers.arxiv_2211_12917.not_exists_injective_of_basis_nat_zmod2`,
  `Papers.arxiv_2211_12917.exists_basis_nat_zmod2_not_injective_nat`,
  `Papers.arxiv_2211_12917.not_exists_injective_apply_ne_zero_zmod2UnitOnesFamily`,
  `Papers.arxiv_2211_12917.zmod2UnitOnesFamily_thin_linearIndependent_no_support_injection`.
* `Papers.arxiv_2211_12917.coupledSwapMatrix`,
  `Papers.arxiv_2211_12917.coupledSwapMatrix_diag_eq_zero`,
  `Papers.arxiv_2211_12917.ncard_support_coupledSwapMatrix_even`,
  `Papers.arxiv_2211_12917.isThinlyIndependent_cols_coupledSwapMatrix`,
  `Papers.arxiv_2211_12917.isThinlyIndependent_rows_coupledSwapMatrix`,
  `Papers.arxiv_2211_12917.coupledSwapMatrix_joint_witness`,
  `Papers.arxiv_2211_12917.duplicatedRowMatrix`,
  `Papers.arxiv_2211_12917.isThinlyIndependent_cols_duplicatedRowMatrix`,
  `Papers.arxiv_2211_12917.not_isThinlyIndependent_rows_duplicatedRowMatrix`,
  `Papers.arxiv_2211_12917.not_exists_bijective_duplicatedRowMatrix`,
  `Papers.arxiv_2211_12917.duplicatedRowMatrix_one_sided_witness`.

## Source correspondence

Anchored to `Infinite_thin_linear_equation_systems.tex`:

* System of distinct representatives for thinly independent families (Section 1, line 216):
  `exists_injective_mem_support_of_isThinlyIndependent`,
  `exists_injective_apply_ne_zero_of_isThinlyIndependent`.
* Sharpness counterexamples in $\mathrm{GF}(2)^{\mathbb{N}}$ (Section 1, lines 217–221):
  `not_exists_injective_of_basis_nat_zmod2`, `exists_basis_nat_zmod2_not_injective_nat`,
  `not_exists_injective_apply_ne_zero_zmod2UnitOnesFamily`,
  `zmod2UnitOnesFamily_thin_linearIndependent_no_support_injection`.
* Theorem 1 (Section 1, lines 230–239) and Section 3 restatement and proof
  (lines 401–414): `exists_isMatching_coversTop_supportBipartiteGraph`,
  `exists_injective_apply_ne_zero_of_rowThin`,
  `exists_injective_apply_ne_zero_of_rowThin_of_trivial_ker`.
* Corollary 2 (Section 1, lines 242–248) and Section 3 restatement and proof
  (lines 418–429):
  `exists_isPerfectMatching_supportBipartiteGraph_of_isThinlyIndependent`,
  `exists_bijective_apply_ne_zero_of_isThinlyIndependent`,
  `exists_equiv_apply_ne_zero_of_isThinlyIndependent`,
  `exists_equiv_submatrix_diag_ne_zero_of_isThinlyIndependent`.
-/

public section

universe u v w

namespace Papers.arxiv_2211_12917

open scoped BigOperators Matrix
open Matrix BipartiteGraph

/-! ### 1. Main Theorem: Variable-to-Equation Matchings and Support Injections -/

section MainTheorem

/-- If `A : Matrix I J F` is row-thin over a field `F` and the homogeneous thin linear system
`A.thinMulVec x = 0` has only the trivial solution `x = 0`, then the support bipartite graph
`supportBipartiteGraph A` admits a matching covering the entire variable set `J`. -/
theorem exists_isMatching_coversTop_supportBipartiteGraph
    {I : Type u} {J : Type v} {F : Type w} [Field F]
    {A : Matrix I J F} (hA : A.IsRowThin)
    (htriv : ∀ x : J → F, A.thinMulVec x = 0 → x = 0) :
    ∃ M : Set (J × I), (supportBipartiteGraph A).IsMatching M ∧
      BipartiteGraph.CoversTop M Set.univ := by
  rw [BipartiteGraph.exists_isMatching_coversTop_univ_iff_isMuAdmissible
    (countable_botNeighborSet_supportBipartiteGraph hA)]
  refine
    (BipartiteGraph.isMuAdmissible_def (supportBipartiteGraph A)).mpr fun α f hf_inj hf_sat ↦ ?_
  by_contra hnot
  obtain ⟨β, hβ, hmu_neg, hmu_ne_top, hfin⟩ :=
    BipartiteGraph.exists_restrictLe_mu_lt_zero_minimal (lt_of_not_ge hnot)
  let f' := BipartiteGraph.restrictLe f hβ
  have hf'_inj : Function.Injective f' := BipartiteGraph.injective_restrictLe hf_inj hβ
  have hf'_sat : (supportBipartiteGraph A).IsSaturated f' := hf_sat.restrictLe hβ
  obtain ⟨I', J', _, _, _, hEq⟩ :=
    exists_finset_mu_eq_card_sub_rank hA htriv hf'_inj hf'_sat hfin hmu_ne_top ∅ (by simp)
  have hle : (A.submatrix (Subtype.val : I' → I) (Subtype.val : J' → J)).rank ≤ I'.card :=
    (Matrix.rank_le_card_height _).trans_eq (Fintype.card_coe I')
  have hnonneg : (0 : EInt) ≤ BipartiteGraph.mu f' := by
    rw [hEq]
    exact WithBotTop.coe_le_coe.mpr (sub_nonneg.mpr (Int.ofNat_le.mpr hle))
  exact hmu_neg.not_ge hnonneg

/-- If `A : Matrix I J F` is row-thin over a field `F` and the homogeneous thin linear equation
system `A.thinMulVec x = 0` has only the trivial solution `x = 0`, then there exists an injection
`φ : J → I` such that `A (φ j) j ≠ 0` for every variable `j : J`. -/
theorem exists_injective_apply_ne_zero_of_rowThin
    {I : Type u} {J : Type v} {F : Type w} [Field F]
    {A : Matrix I J F} (hA : A.IsRowThin)
    (htriv : ∀ x : J → F, A.thinMulVec x = 0 → x = 0) :
    ∃ φ : J → I, Function.Injective φ ∧ ∀ j : J, A (φ j) j ≠ 0 := by
  obtain ⟨φ, hφ_inj, hφ_adj⟩ :=
    (BipartiteGraph.exists_isMatching_coversTop_univ_iff (supportBipartiteGraph A)).mp
      (exists_isMatching_coversTop_supportBipartiteGraph hA htriv)
  exact ⟨φ, hφ_inj, fun j ↦ (supportBipartiteGraph_adj A j (φ j)).mp (hφ_adj j)⟩

/-- **Gollin–Joó Main Theorem**: let `I` and `J` be sets, `F` a field, and
`A : Matrix I J F` a matrix whose rows each have finite support. If the homogeneous linear equation
system `∑ᶠ j : J, A i j * x j = 0` (`i : I`) admits only the trivial solution `x = 0`, then there
exists an injection `φ : J → I` such that `A (φ j) j ≠ 0` for every `j : J`. -/
theorem exists_injective_apply_ne_zero_of_rowThin_of_trivial_ker
    {I : Type u} {J : Type v} {F : Type w} [Field F]
    (A : Matrix I J F)
    (hthin : ∀ i : I, (Function.support (A i)).Finite)
    (htriv : ∀ x : J → F, (∀ i : I, ∑ᶠ j : J, A i j * x j = 0) → x = 0) :
    ∃ φ : J → I, Function.Injective φ ∧ ∀ j : J, A (φ j) j ≠ 0 :=
  exists_injective_apply_ne_zero_of_rowThin ((isRowThin_def A).mpr hthin) fun x hx ↦
    htriv x fun i ↦ (thinMulVec_apply A x i).symm.trans (congr_fun hx i)

/-- Every thinly linearly independent family `f : J → I → F` over a field `F` admits an injection
`φ : J → I` selecting a coordinate where `f j (φ j) ≠ 0` for each `j : J`. -/
theorem exists_injective_apply_ne_zero_of_isThinlyIndependent
    {I : Type u} {J : Type v} {F : Type w} [Field F]
    {f : J → I → F} (hf : IsThinlyIndependent F f) :
    ∃ φ : J → I, Function.Injective φ ∧ ∀ j : J, f j (φ j) ≠ 0 := by
  obtain ⟨hA, htriv⟩ := (Matrix.isThinlyIndependent_cols_iff (A := fun i j ↦ f j i)).mp hf
  exact exists_injective_apply_ne_zero_of_rowThin hA htriv

/-- **System of Distinct Representatives for Thinly Independent Families**: every thinly linearly
independent family `f : J → I → F` over a field `F` admits an injective choice function `φ : J → I`
with `φ j ∈ Function.support (f j)` for all `j : J`. -/
theorem exists_injective_mem_support_of_isThinlyIndependent
    {I : Type u} {J : Type v} {F : Type w} [Field F]
    {f : J → I → F} (hf : IsThinlyIndependent F f) :
    ∃ φ : J → I, Function.Injective φ ∧ ∀ j : J, φ j ∈ Function.support (f j) :=
  exists_injective_apply_ne_zero_of_isThinlyIndependent hf

end MainTheorem

/-! ### 2. Diagonal Rearrangement Corollary -/

section DiagonalRearrangement

/-- If both the column family and the row family of `A : Matrix I J F` over a field `F` are thinly
linearly independent, then the support bipartite graph `supportBipartiteGraph A` admits a perfect
matching. -/
theorem exists_isPerfectMatching_supportBipartiteGraph_of_isThinlyIndependent
    {I : Type u} {J : Type v} {F : Type w} [Field F]
    (A : Matrix I J F)
    (hcols : IsThinlyIndependent F (fun j i ↦ A i j))
    (hrows : IsThinlyIndependent F (fun i j ↦ A i j)) :
    ∃ M : Set (J × I), (supportBipartiteGraph A).IsPerfectMatching M := by
  obtain ⟨hA_row, hA_triv⟩ := isThinlyIndependent_cols_iff.mp hcols
  obtain ⟨M₁, hM₁, hC₁⟩ := exists_isMatching_coversTop_supportBipartiteGraph hA_row hA_triv
  obtain ⟨hAT_row, hAT_triv⟩ := isThinlyIndependent_rows_iff.mp hrows
  obtain ⟨M₂', hM₂', hC₂'⟩ := exists_isMatching_coversTop_supportBipartiteGraph hAT_row hAT_triv
  rw [supportBipartiteGraph_transpose] at hM₂'
  have hM₂ : (supportBipartiteGraph A).IsMatching (Prod.swap '' M₂') := by
    simpa using (BipartiteGraph.isMatching_swap_iff (supportBipartiteGraph A).swap M₂').mpr hM₂'
  have hC₂ : BipartiteGraph.CoversBot (Prod.swap '' M₂') Set.univ :=
    (BipartiteGraph.coversBot_swap_iff M₂' Set.univ).mpr hC₂'
  obtain ⟨M, _, hPM⟩ :=
    BipartiteGraph.exists_isPerfectMatching_of_coversTop_coversBot hM₁ hC₁ hM₂ hC₂
  exact ⟨M, hPM⟩

/-- **Diagonal Rearrangement by Bijection**: if both the column family
`j ↦ (i ↦ A i j)` and the row family `i ↦ (j ↦ A i j)` of `A : Matrix I J F` over a field `F` are
thinly linearly independent, then there exists a bijection `ψ : J → I` such that `A (ψ j) j ≠ 0`
for every `j : J`. -/
theorem exists_bijective_apply_ne_zero_of_isThinlyIndependent
    {I : Type u} {J : Type v} {F : Type w} [Field F]
    (A : Matrix I J F)
    (hcols : IsThinlyIndependent F (fun j i ↦ A i j))
    (hrows : IsThinlyIndependent F (fun i j ↦ A i j)) :
    ∃ ψ : J → I, Function.Bijective ψ ∧ ∀ j : J, A (ψ j) j ≠ 0 := by
  obtain ⟨ψ, hψ_bij, hψ_adj⟩ :=
    (BipartiteGraph.exists_isPerfectMatching_iff_exists_bijective (supportBipartiteGraph A)).mp
      (exists_isPerfectMatching_supportBipartiteGraph_of_isThinlyIndependent A hcols hrows)
  exact ⟨ψ, hψ_bij, fun j ↦ (supportBipartiteGraph_adj A j (ψ j)).mp (hψ_adj j)⟩

/-- Bundled `Equiv` form of diagonal rearrangement: if both the column family and the row family of
`A : Matrix I J F` over a field `F` are thinly linearly independent, then there exists an
equivalence `ψ : J ≃ I` such that `A (ψ j) j ≠ 0` for every `j : J`. -/
theorem exists_equiv_apply_ne_zero_of_isThinlyIndependent
    {I : Type u} {J : Type v} {F : Type w} [Field F]
    (A : Matrix I J F)
    (hcols : IsThinlyIndependent F (fun j i ↦ A i j))
    (hrows : IsThinlyIndependent F (fun i j ↦ A i j)) :
    ∃ ψ : J ≃ I, ∀ j : J, A (ψ j) j ≠ 0 := by
  obtain ⟨ψ, hψ_bij, hψ⟩ := exists_bijective_apply_ne_zero_of_isThinlyIndependent A hcols hrows
  exact ⟨Equiv.ofBijective ψ hψ_bij, hψ⟩

/-- Explicit non-zero diagonal submatrix form of diagonal rearrangement: if both the column family
and the row family of `A : Matrix I J F` over a field `F` are thinly linearly independent, then
there exists an equivalence `ψ : J ≃ I` rearranging the rows of `A` so that every entry on the
diagonal `(A.submatrix ψ id).diag` is non-zero. -/
theorem exists_equiv_submatrix_diag_ne_zero_of_isThinlyIndependent
    {I : Type u} {J : Type v} {F : Type w} [Field F]
    (A : Matrix I J F)
    (hcols : IsThinlyIndependent F (fun j i ↦ A i j))
    (hrows : IsThinlyIndependent F (fun i j ↦ A i j)) :
    ∃ ψ : J ≃ I, ∀ j : J, (A.submatrix ψ id).diag j ≠ 0 := by
  obtain ⟨ψ, hψ⟩ := exists_equiv_apply_ne_zero_of_isThinlyIndependent A hcols hrows
  exact ⟨ψ, fun j ↦ hψ j⟩

end DiagonalRearrangement

/-! ### 3. Sharpness Counterexamples in $\mathrm{GF}(2)^{\mathbb{N}}$ -/

section SharpnessCounterexamples

/-- No vector space basis `b : Module.Basis J (ZMod 2) (ℕ → ZMod 2)` of
$\mathrm{GF}(2)^{\mathbb{N}}$ admits an injection `φ : J → ℕ`, since countability of `J` would make
`J →₀ ZMod 2` and hence `ℕ → ZMod 2` countable, contradicting Cantor's diagonal argument. -/
theorem not_exists_injective_of_basis_nat_zmod2 {J : Type v}
    (b : Module.Basis J (ZMod 2) (ℕ → ZMod 2)) :
    ¬ ∃ φ : J → ℕ, Function.Injective φ := by
  rintro ⟨φ, hφ⟩
  have : Countable J := hφ.countable
  have : Countable (ℕ → ZMod 2) := b.repr.injective.countable
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → ZMod 2)
  obtain ⟨k, hk⟩ := hg fun n ↦ g n n + 1
  have h01 : (0 : ZMod 2) = 1 := by
    have hkk : g k k = g k k + 1 := congr_fun hk k
    calc
      (0 : ZMod 2) = g k k - g k k := (sub_self _).symm
      _ = g k k + 1 - g k k := by nth_rw 1 [hkk]
      _ = 1 := add_sub_cancel_left _ _
  exact one_ne_zero h01.symm

/-- Explicit existence of a vector space basis of `ℕ → ZMod 2` over `ZMod 2` whose index type
cannot be injectively mapped into `ℕ` (and hence admits no injective non-zero coordinate
selection), witnessing the failure of support injections for arbitrary finitarily linearly
independent families. -/
theorem exists_basis_nat_zmod2_not_injective_nat :
    ∃ (J : Type) (b : Module.Basis J (ZMod 2) (ℕ → ZMod 2)),
      (¬ ∃ φ : J → ℕ, Function.Injective φ) ∧
        ¬ ∃ φ : J → ℕ, Function.Injective φ ∧ ∀ j : J, b j (φ j) ≠ 0 := by
  refine ⟨Module.Basis.ofVectorSpaceIndex (ZMod 2) (ℕ → ZMod 2),
    Module.Basis.ofVectorSpace (ZMod 2) (ℕ → ZMod 2), ?_, fun ⟨φ, hφ, _⟩ ↦ ?_⟩
  · exact not_exists_injective_of_basis_nat_zmod2
      (Module.Basis.ofVectorSpace (ZMod 2) (ℕ → ZMod 2))
  · exact not_exists_injective_of_basis_nat_zmod2
      (Module.Basis.ofVectorSpace (ZMod 2) (ℕ → ZMod 2)) ⟨φ, hφ⟩

/-- No injection `φ : Option ℕ → ℕ` can select a non-zero coordinate from every member of
`zmod2UnitOnesFamily` (the standard unit vectors `Pi.single n 1` together with the constant-`1`
sequence in `ℕ → ZMod 2`), since `φ none = n` collides with the unique support element of
`zmod2UnitOnesFamily (some n)`. -/
theorem not_exists_injective_apply_ne_zero_zmod2UnitOnesFamily :
    ¬ ∃ φ : Option ℕ → ℕ, Function.Injective φ ∧
      ∀ j : Option ℕ, zmod2UnitOnesFamily j (φ j) ≠ 0 := by
  rintro ⟨φ, hφ_inj, hφ_ne⟩
  let n : ℕ := φ none
  have hsome_ne : (Pi.single n (1 : ZMod 2) : ℕ → ZMod 2) (φ (some n)) ≠ 0 := hφ_ne (some n)
  have hEq : φ (some n) = φ none := by
    by_contra hne
    exact hsome_ne (Pi.single_eq_of_ne hne 1)
  nomatch hφ_inj hEq

/-- Sharpness of thin linear independence versus finitary linear independence on thin families:
`zmod2UnitOnesFamily` in `ℕ → ZMod 2` is a thin family and is finitarily linearly independent over
`ZMod 2`, yet admits no injective support selection `φ : Option ℕ → ℕ`. -/
theorem zmod2UnitOnesFamily_thin_linearIndependent_no_support_injection :
    IsThinFamily zmod2UnitOnesFamily ∧
      LinearIndependent (ZMod 2) zmod2UnitOnesFamily ∧
      ¬ ∃ φ : Option ℕ → ℕ, Function.Injective φ ∧
        ∀ j : Option ℕ, zmod2UnitOnesFamily j (φ j) ≠ 0 :=
  ⟨isThinFamily_zmod2UnitOnesFamily, linearIndependent_zmod2UnitOnesFamily,
    not_exists_injective_apply_ne_zero_zmod2UnitOnesFamily⟩

end SharpnessCounterexamples

/-! ### 4. Non-Degenerate Infinite Intended-Domain Joint Witnesses -/

section CoupledSwapWitness

/-- Infinite coupled matrix `Matrix ℕ ℕ F` over a field `F` whose even row `2 * k` encodes
`x (2 * k + 1) + x (2 * k + 2)` and whose odd row `2 * k + 1` encodes `x (2 * k)`. Every diagonal
entry vanishes and every even row has support of size `2`, while both columns and rows are thinly
linearly independent. -/
@[expose] def coupledSwapMatrix (F : Type w) [Field F] : Matrix ℕ ℕ F :=
  fun i j ↦
    if i % 2 = 0 then
      if j = i + 1 ∨ j = i + 2 then 1 else 0
    else
      if j = i - 1 then 1 else 0

/-- Definitional expansion of `coupledSwapMatrix`. -/
theorem coupledSwapMatrix_def (F : Type w) [Field F] :
    coupledSwapMatrix F = fun i j ↦
      if i % 2 = 0 then
        if j = i + 1 ∨ j = i + 2 then 1 else 0
      else
        if j = i - 1 then 1 else 0 := rfl

@[simp, grind =]
theorem coupledSwapMatrix_apply (F : Type w) [Field F] (i j : ℕ) :
    coupledSwapMatrix F i j =
      if i % 2 = 0 then
        if j = i + 1 ∨ j = i + 2 then 1 else 0
      else
        if j = i - 1 then 1 else 0 := rfl

/-- Every diagonal entry of `coupledSwapMatrix F` is zero, so the identity map fails the non-zero
diagonal condition at every index `n : ℕ`. -/
theorem coupledSwapMatrix_diag_eq_zero (F : Type w) [Field F] (n : ℕ) :
    coupledSwapMatrix F n n = 0 := by
  rw [coupledSwapMatrix_apply]
  split_ifs with h₁ h₂ h₃
  · omega
  · rfl
  · omega
  · rfl

private lemma support_coupledSwapMatrix_even_eq (F : Type w) [Field F] (k : ℕ) :
    Function.support (coupledSwapMatrix F (2 * k)) =
      (({2 * k + 1, 2 * k + 2} : Finset ℕ) : Set ℕ) := by
  ext j
  have hmod : (2 * k) % 2 = 0 := by omega
  simp only [Function.mem_support, coupledSwapMatrix_apply, hmod, ↓reduceIte, ne_eq,
    ite_eq_right_iff, one_ne_zero, imp_false, Decidable.not_not, Finset.coe_insert,
    Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma support_coupledSwapMatrix_odd_eq (F : Type w) [Field F] (k : ℕ) :
    Function.support (coupledSwapMatrix F (2 * k + 1)) =
      (({2 * k} : Finset ℕ) : Set ℕ) := by
  ext j
  have hsub : 2 * k + 1 - 1 = 2 * k := by omega
  simp [Function.mem_support, coupledSwapMatrix_apply, hsub]

/-- Every even row `2 * k` of `coupledSwapMatrix F` involves exactly `2` variables, witnessing
infinitely many multi-variable equations. -/
theorem ncard_support_coupledSwapMatrix_even (F : Type w) [Field F] (k : ℕ) :
    (Function.support (coupledSwapMatrix F (2 * k))).ncard = 2 := by
  rw [support_coupledSwapMatrix_even_eq, Set.ncard_coe_finset, Finset.card_pair (by omega)]

private lemma isRowThin_coupledSwapMatrix (F : Type w) [Field F] :
    (coupledSwapMatrix F).IsRowThin := by
  refine (isRowThin_def _).mpr fun i ↦ ?_
  by_cases h : i % 2 = 0
  · rw [show i = 2 * (i / 2) by omega, support_coupledSwapMatrix_even_eq]
    exact Finset.finite_toSet _
  · rw [show i = 2 * (i / 2) + 1 by omega, support_coupledSwapMatrix_odd_eq]
    exact Finset.finite_toSet _

private lemma thinMulVec_coupledSwapMatrix_even (F : Type w) [Field F] (x : ℕ → F) (k : ℕ) :
    (coupledSwapMatrix F).thinMulVec x (2 * k) = x (2 * k + 1) + x (2 * k + 2) := by
  have hsub : Function.support (coupledSwapMatrix F (2 * k)) ⊆
      ({2 * k + 1, 2 * k + 2} : Finset ℕ) :=
    (support_coupledSwapMatrix_even_eq F k).le
  have hmod : (2 * k) % 2 = 0 := by omega
  rw [thinMulVec_eq_sum_of_support_subset x hsub, Finset.sum_pair (by omega)]
  simp [coupledSwapMatrix_apply, hmod]

private lemma thinMulVec_coupledSwapMatrix_odd (F : Type w) [Field F] (x : ℕ → F) (k : ℕ) :
    (coupledSwapMatrix F).thinMulVec x (2 * k + 1) = x (2 * k) := by
  have hsub : Function.support (coupledSwapMatrix F (2 * k + 1)) ⊆ ({2 * k} : Finset ℕ) :=
    (support_coupledSwapMatrix_odd_eq F k).le
  have hm : 2 * k + 1 - 1 = 2 * k := by omega
  rw [thinMulVec_eq_sum_of_support_subset x hsub, Finset.sum_singleton]
  simp [coupledSwapMatrix_apply, hm]

/-- The column family of `coupledSwapMatrix F` is thinly linearly independent over any field `F`. -/
theorem isThinlyIndependent_cols_coupledSwapMatrix (F : Type w) [Field F] :
    IsThinlyIndependent F (fun j i ↦ coupledSwapMatrix F i j) := by
  rw [isThinlyIndependent_cols_iff]
  refine ⟨isRowThin_coupledSwapMatrix F, fun x hx ↦ ?_⟩
  have heven : ∀ k : ℕ, x (2 * k) = 0 := fun k ↦ by
    have h := congr_fun hx (2 * k + 1)
    rwa [thinMulVec_coupledSwapMatrix_odd, Pi.zero_apply] at h
  ext m
  by_cases hm : m % 2 = 0
  · rw [show m = 2 * (m / 2) by omega]
    exact heven (m / 2)
  · let k := m / 2
    have hrow := congr_fun hx (2 * k)
    rw [thinMulVec_coupledSwapMatrix_even, show 2 * k + 2 = 2 * (k + 1) by omega, heven (k + 1),
      add_zero, Pi.zero_apply] at hrow
    rwa [show m = 2 * k + 1 by omega]

private lemma support_col_coupledSwapMatrix_zero_subset (F : Type w) [Field F] :
    Function.support ((coupledSwapMatrix F)ᵀ 0) ⊆ ({1} : Finset ℕ) := by
  intro i hi
  rw [Finset.mem_coe, Finset.mem_singleton]
  rcases i with _ | _ | i
  · exact False.elim (hi (by simp [transpose_apply, coupledSwapMatrix_apply]))
  · rfl
  · exact False.elim (hi (by simp [transpose_apply, coupledSwapMatrix_apply]))

private lemma support_col_coupledSwapMatrix_odd_subset (F : Type w) [Field F] (k : ℕ) :
    Function.support ((coupledSwapMatrix F)ᵀ (2 * k + 1)) ⊆ ({2 * k} : Finset ℕ) := by
  intro i hi
  rw [Finset.mem_coe, Finset.mem_singleton]
  by_contra hne
  apply hi
  change coupledSwapMatrix F i (2 * k + 1) = 0
  rw [coupledSwapMatrix_apply]
  split_ifs with h₁ h₂ h₃ <;> first | rfl | omega

private lemma support_col_coupledSwapMatrix_even_succ_subset (F : Type w) [Field F] (k : ℕ) :
    Function.support ((coupledSwapMatrix F)ᵀ (2 * k + 2)) ⊆
      ({2 * k, 2 * k + 3} : Finset ℕ) := by
  intro i hi
  rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  by_contra hne
  push Not at hne
  apply hi
  change coupledSwapMatrix F i (2 * k + 2) = 0
  rw [coupledSwapMatrix_apply]
  split_ifs with h₁ h₂ h₃ <;> first | rfl | omega

/-- The row family of `coupledSwapMatrix F` is thinly linearly independent over any field `F`. -/
theorem isThinlyIndependent_rows_coupledSwapMatrix (F : Type w) [Field F] :
    IsThinlyIndependent F (fun i j ↦ coupledSwapMatrix F i j) := by
  rw [isThinlyIndependent_rows_iff]
  refine ⟨(isRowThin_def _).mpr fun j ↦ ?_, fun y hy ↦ ?_⟩
  · rcases j with _ | j
    · exact (Finset.finite_toSet _).subset (support_col_coupledSwapMatrix_zero_subset F)
    · by_cases hj : j % 2 = 0
      · rw [show j + 1 = 2 * (j / 2) + 1 by omega]
        exact (Finset.finite_toSet _).subset (support_col_coupledSwapMatrix_odd_subset F (j / 2))
      · rw [show j + 1 = 2 * (j / 2) + 2 by omega]
        exact (Finset.finite_toSet _).subset
          (support_col_coupledSwapMatrix_even_succ_subset F (j / 2))
  · have heven : ∀ k : ℕ, y (2 * k) = 0 := fun k ↦ by
      have h := congr_fun hy (2 * k + 1)
      rw [thinMulVec_eq_sum_of_support_subset y (support_col_coupledSwapMatrix_odd_subset F k),
        Finset.sum_singleton] at h
      have hmod : (2 * k) % 2 = 0 := by omega
      simpa [transpose_apply, coupledSwapMatrix_apply, hmod] using h
    have hy1 : y 1 = 0 := by
      have h := congr_fun hy 0
      rw [thinMulVec_eq_sum_of_support_subset y (support_col_coupledSwapMatrix_zero_subset F),
        Finset.sum_singleton] at h
      simpa [transpose_apply, coupledSwapMatrix_apply] using h
    ext i
    by_cases hi : i % 2 = 0
    · rw [show i = 2 * (i / 2) by omega]
      exact heven (i / 2)
    · by_cases hi1 : i = 1
      · subst hi1; exact hy1
      · let k := i / 2 - 1
        have hik : i = 2 * k + 3 := by omega
        have h := congr_fun hy (2 * k + 2)
        rw [thinMulVec_eq_sum_of_support_subset y
            (support_col_coupledSwapMatrix_even_succ_subset F k),
          Finset.sum_pair (by omega)] at h
        have hmod0 : (2 * k) % 2 = 0 := by omega
        have hmod3 : (2 * k + 3) % 2 ≠ 0 := by omega
        have hsub3 : 2 * k + 3 - 1 = 2 * k + 2 := by omega
        simp only [transpose_apply, coupledSwapMatrix_apply, hmod0, hmod3, hsub3, or_true,
          ↓reduceIte, one_mul, heven k, zero_add, Pi.zero_apply] at h
        rwa [hik]

/-- Joint non-vacuity witness on `coupledSwapMatrix F` over any field `F`: the matrix has
identically zero diagonal and infinitely many multi-variable equations, satisfies both thin
independence hypotheses, and therefore admits both an injective and a bijective non-zero support
selection. -/
theorem coupledSwapMatrix_joint_witness (F : Type w) [Field F] :
    (∀ n : ℕ, coupledSwapMatrix F n n = 0) ∧
      (∀ k : ℕ, (Function.support (coupledSwapMatrix F (2 * k))).ncard = 2) ∧
      IsThinlyIndependent F (fun j i ↦ coupledSwapMatrix F i j) ∧
      IsThinlyIndependent F (fun i j ↦ coupledSwapMatrix F i j) ∧
      (∃ φ : ℕ → ℕ, Function.Injective φ ∧ ∀ j : ℕ, coupledSwapMatrix F (φ j) j ≠ 0) ∧
      (∃ ψ : ℕ → ℕ, Function.Bijective ψ ∧ ∀ j : ℕ, coupledSwapMatrix F (ψ j) j ≠ 0) := by
  have hcols := isThinlyIndependent_cols_coupledSwapMatrix F
  have hrows := isThinlyIndependent_rows_coupledSwapMatrix F
  obtain ⟨hA_row, hA_triv⟩ := isThinlyIndependent_cols_iff.mp hcols
  refine ⟨coupledSwapMatrix_diag_eq_zero F, ncard_support_coupledSwapMatrix_even F, hcols, hrows,
    exists_injective_apply_ne_zero_of_rowThin_of_trivial_ker (coupledSwapMatrix F)
      ((isRowThin_def _).mp hA_row)
      (fun x hx ↦ hA_triv x (funext fun i ↦ (thinMulVec_apply _ x i).trans (hx i))),
    exists_bijective_apply_ne_zero_of_isThinlyIndependent (coupledSwapMatrix F) hcols hrows⟩

end CoupledSwapWitness

section DuplicatedRowWitness

/-- One-sided infinite witness matrix `Matrix ℕ ℕ F` with entry `1` when `j = i / 2` and `0`
otherwise, duplicating each unit equation `x k = 0` at rows `2 * k` and `2 * k + 1`. -/
@[expose] def duplicatedRowMatrix (F : Type w) [Field F] : Matrix ℕ ℕ F :=
  fun i j ↦ if j = i / 2 then 1 else 0

/-- Definitional expansion of `duplicatedRowMatrix`. -/
theorem duplicatedRowMatrix_def (F : Type w) [Field F] :
    duplicatedRowMatrix F = fun i j ↦ if j = i / 2 then 1 else 0 := rfl

@[simp, grind =]
theorem duplicatedRowMatrix_apply (F : Type w) [Field F] (i j : ℕ) :
    duplicatedRowMatrix F i j = if j = i / 2 then 1 else 0 := rfl

private lemma support_duplicatedRowMatrix_subset (F : Type w) [Field F] (i : ℕ) :
    Function.support (duplicatedRowMatrix F i) ⊆ ({i / 2} : Finset ℕ) := by
  intro j hj
  rw [Finset.mem_coe, Finset.mem_singleton]
  by_contra hne
  exact hj (by simp [duplicatedRowMatrix_apply, hne])

/-- The column family of `duplicatedRowMatrix F` is thinly linearly independent over any field
`F`. -/
theorem isThinlyIndependent_cols_duplicatedRowMatrix (F : Type w) [Field F] :
    IsThinlyIndependent F (fun j i ↦ duplicatedRowMatrix F i j) := by
  rw [isThinlyIndependent_cols_iff]
  refine ⟨(isRowThin_def _).mpr fun i ↦
    (Finset.finite_toSet _).subset (support_duplicatedRowMatrix_subset F i), fun x hx ↦ ?_⟩
  ext j
  have h := congr_fun hx (2 * j)
  rw [thinMulVec_eq_sum_of_support_subset x (support_duplicatedRowMatrix_subset F (2 * j)),
    Finset.sum_singleton] at h
  have hdiv : (2 * j) / 2 = j := by omega
  simpa [duplicatedRowMatrix_apply, hdiv] using h

/-- The row family of `duplicatedRowMatrix F` is not thinly linearly independent because rows `0`
and `1` coincide. -/
theorem not_isThinlyIndependent_rows_duplicatedRowMatrix (F : Type w) [Field F] :
    ¬ IsThinlyIndependent F (fun i j ↦ duplicatedRowMatrix F i j) := by
  intro hrows
  have h01 : (fun j ↦ duplicatedRowMatrix F 0 j) = (fun j ↦ duplicatedRowMatrix F 1 j) := by
    ext j; simp
  exact Nat.zero_ne_one (hrows.linearIndependent.injective h01)

/-- No bijection `ψ : ℕ → ℕ` satisfies `duplicatedRowMatrix F (ψ j) j ≠ 0` for all `j : ℕ`, since
`(ψ j) / 2 = j` prevents `ψ` from hitting both `0` and `1`. -/
theorem not_exists_bijective_duplicatedRowMatrix (F : Type w) [Field F] :
    ¬ ∃ ψ : ℕ → ℕ, Function.Bijective ψ ∧ ∀ j : ℕ, duplicatedRowMatrix F (ψ j) j ≠ 0 := by
  rintro ⟨ψ, ⟨_, hψ_surj⟩, hψ_ne⟩
  have hdiv : ∀ j : ℕ, j = ψ j / 2 := fun j ↦ by
    by_contra hne
    exact hψ_ne j (by simp [duplicatedRowMatrix_apply, hne])
  obtain ⟨j₀, hj₀⟩ := hψ_surj 0
  obtain ⟨j₁, hj₁⟩ := hψ_surj 1
  have hj_eq : j₀ = j₁ := by
    have h₀ := hdiv j₀
    have h₁ := hdiv j₁
    rw [hj₀] at h₀
    rw [hj₁] at h₁
    omega
  rw [hj_eq, hj₁] at hj₀
  exact Nat.one_ne_zero hj₀

/-- One-sided infinite witness summary on `duplicatedRowMatrix F`: its columns are thinly linearly
independent (so an injective support selection `φ : ℕ → ℕ` exists), whereas its rows are not thinly
linearly independent and no bijective support selection `ψ : ℕ → ℕ` exists. -/
theorem duplicatedRowMatrix_one_sided_witness (F : Type w) [Field F] :
    IsThinlyIndependent F (fun j i ↦ duplicatedRowMatrix F i j) ∧
      (∃ φ : ℕ → ℕ, Function.Injective φ ∧ ∀ j : ℕ, duplicatedRowMatrix F (φ j) j ≠ 0) ∧
      ¬ IsThinlyIndependent F (fun i j ↦ duplicatedRowMatrix F i j) ∧
      ¬ ∃ ψ : ℕ → ℕ, Function.Bijective ψ ∧ ∀ j : ℕ, duplicatedRowMatrix F (ψ j) j ≠ 0 := by
  have hcols := isThinlyIndependent_cols_duplicatedRowMatrix F
  exact ⟨hcols, exists_injective_apply_ne_zero_of_isThinlyIndependent hcols,
    not_isThinlyIndependent_rows_duplicatedRowMatrix F,
    not_exists_bijective_duplicatedRowMatrix F⟩

end DuplicatedRowWitness

end Papers.arxiv_2211_12917
