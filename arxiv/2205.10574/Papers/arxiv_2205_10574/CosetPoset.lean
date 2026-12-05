module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisbeth Danyeli Delgado Ordoñez, John H.
   Castillo, Alexander Holguín-Villa, "A graphical representation of binary linear codes",
   arXiv:2205.10574 (v1), https://arxiv.org/abs/2205.10574. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.InformationTheory.Coding.Binary.Basic
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import TauCeti.InformationTheory.Hamming

import Mathlib.Tactic.FinCases

/-!
# Coset Leader Partial Order and Hasse Diagram of Binary Linear Codes

This module formalizes the coding-theoretic preliminaries, the support partial order on binary
words, the induced coset-leader partial order on the quotient space `(ι → ZMod 2) ⧸ C` of a binary
linear code `C : LinearCode (ZMod 2) ι`, and its Hasse diagram `cosetGraph C` from Sections 1 and 2
of `arXiv:2205.10574v1`:

1. **Standard-form generator and parity-check matrices over $\mathbb{F}_2$**:
   for a binary linear code with standard-form generator matrix $G = [I_k \mid A]$, the matrix
   $H = [A^T \mid I_{n-k}]$ is a parity-check matrix for the same code, both on block-partitioned
   coordinates `ρ ⊕ τ` and after an arbitrary coordinate identification `e : ι ≃ ρ ⊕ τ`.
2. **Cosets, syndromes, error patterns, and coset leaders**:
   the quotient `(ι → ZMod 2) ⧸ C` has cardinality $2^{n-k}$, each coset has cardinality $2^k$,
   two words lie in the same coset if and only if their difference lies in `C` (equivalently, their
   syndromes under a parity-check matrix agree), full-row-rank parity-check matrices induce a
   linear equivalence `((ι → ZMod 2) ⧸ C) ≃ₗ[ZMod 2] (ρ → ZMod 2)`, the zero vector is the unique
   coset leader of the zero coset, and every coset of weight at most $t$ (when $2t + 1 \le d(C)$)
   has a unique coset leader.
3. **Support partial order on binary words and coset-leader partial order**:
   for $x, y \in \mathbb{F}_2^\iota$, `wordSupportLE x y` holds when
   $\mathrm{supp}(x) \subseteq \mathrm{supp}(y)$, equivalently
   $\mathrm{wt}(y) = \mathrm{wt}(x) + \mathrm{wt}(y - x) = \mathrm{wt}(x) + d(x, y)$.
   For cosets $u, v \in (\iota \to \mathbb{F}_2) \mathbin{/\!/} C$, `cosetLE C u v` holds when
   some coset leader $x_1$ of $u$ and some coset leader $x_2$ of $v$ satisfy
   $\mathrm{supp}(x_1) \subseteq \mathrm{supp}(x_2)$. We prove downward coset-leader heredity and
   upward coset-leader lifting, showing that `cosetLE C` defines a `PartialOrder` with unique
   minimal element `0` (`OrderBot (CosetPoset C)`) whose covering relation `CovBy` is characterized
   by `cosetLT C u v ∧ cosetWeight C u = cosetWeight C v - 1` (equivalently
   `cosetWeight C v = cosetWeight C u + 1`).
4. **Covering radius, Hasse diagram $\Gamma(\mathcal{C})$, and orphans**:
   we relate `coveringRadius` to unions of Hamming balls, max-min distance, and maximum coset
   weight, define `cosetGraph C : SimpleGraph ((ι → ZMod 2) ⧸ C)`, establish its isomorphism with
   `SimpleGraph.hasse (CosetPoset C)`, and characterize orphans (`IsOrphan C u`) as maximal
   elements of `(CosetPoset C, ≤)`.

## Main declarations

* `Papers.arxiv_2205_10574.generatedBy_one_fromCols_eq_checkedBy_fromCols_transpose_one`,
  `Papers.arxiv_2205_10574.isParityCheckMatrix_fromCols_transpose_one`,
  `Papers.arxiv_2205_10574.linearIndependent_row_fromCols_transpose_one`,
  `Papers.arxiv_2205_10574.isGeneratorMatrix_euclideanDual_fromCols_transpose_one`,
  `Papers.arxiv_2205_10574.isParityCheckMatrix_fromCols_transpose_one_submatrix`.
* `Papers.arxiv_2205_10574.natCard_cosets`, `Papers.arxiv_2205_10574.natCard_coset_fiber`,
  `Papers.arxiv_2205_10574.syndromeLinearEquiv`, `Papers.arxiv_2205_10574.cosetLeaders`,
  `Papers.arxiv_2205_10574.cosetLeaders_zero`,
  `Papers.arxiv_2205_10574.existsUnique_mem_cosetLeaders_of_cosetWeight_le`.
* `Papers.arxiv_2205_10574.wordSupportLE`, `Papers.arxiv_2205_10574.wordSupportLT`,
  `Papers.arxiv_2205_10574.wordSupportLE_iff_hammingNorm_eq_add_sub`,
  `Papers.arxiv_2205_10574.wordSupportLE_iff_hammingNorm_eq_add_hammingDist`,
  `Papers.arxiv_2205_10574.isCosetLeader_of_wordSupportLE`,
  `Papers.arxiv_2205_10574.cosetLE`, `Papers.arxiv_2205_10574.cosetLT`,
  `Papers.arxiv_2205_10574.exists_mem_cosetLeaders_wordSupportLE_of_cosetLE`,
  `Papers.arxiv_2205_10574.CosetPoset`, `Papers.arxiv_2205_10574.instPartialOrderCosetPoset`,
  `Papers.arxiv_2205_10574.instOrderBotCosetPoset`,
  `Papers.arxiv_2205_10574.covBy_cosetPoset_iff`.
* `Papers.arxiv_2205_10574.coveringRadius_eq_sInf_iUnion_hammingBall`,
  `Papers.arxiv_2205_10574.cosetGraph`, `Papers.arxiv_2205_10574.cosetGraphIsoHasse`,
  `Papers.arxiv_2205_10574.IsChild`, `Papers.arxiv_2205_10574.IsParent`,
  `Papers.arxiv_2205_10574.IsDescendant`, `Papers.arxiv_2205_10574.IsAncestor`,
  `Papers.arxiv_2205_10574.IsOrphan`, `Papers.arxiv_2205_10574.isOrphan_iff_isMax`,
  `Papers.arxiv_2205_10574.isOrphan_of_cosetWeight_eq_coveringRadius`,
  `Papers.arxiv_2205_10574.exists_isOrphan_cosetWeight_eq_coveringRadius`.

## Source correspondence

* `Graph_Codes_Final.tex` (`arXiv:2205.10574v1`):
  * Section 1, equations  (lines 134–136),
    (lines 141–143), and unlabelled Theorem 1.1 (lines 149–152):
    `generatedBy_one_fromCols_eq_checkedBy_fromCols_transpose_one`,
    `isParityCheckMatrix_fromCols_transpose_one`,
    `isParityCheckMatrix_fromCols_transpose_one_submatrix`.
  * Section 2, cosets, syndromes, error patterns, and coset leaders (lines 167–189):
    `natCard_cosets`, `natCard_coset_fiber`, `quotient_mk_eq_iff_sub_mem`,
    `syndrome_eq_iff_quotient_mk_eq`, `syndromeLinearEquiv`, `errorPattern_quotient_mk_eq`,
    `cosetLeaders`, `cosetLeaders_zero`, `existsUnique_mem_cosetLeaders_of_cosetWeight_le`.
  * Section 2, support partial order and coset poset $(\mathfrak{cl}(\mathcal{C}), \preceq)$
    (lines 191–203):
    `wordSupportLE`, `wordSupportLT`, `isCosetLeader_of_wordSupportLE`, `cosetLE`, `cosetLT`,
    `exists_mem_cosetLeaders_wordSupportLE_of_cosetLE`, `CosetPoset`,
    `instPartialOrderCosetPoset`, `instOrderBotCosetPoset`, `covBy_cosetPoset_iff`.
  * Section 2, covering radius $\rho(\mathcal{C})$ (lines 205–210):
    `coveringRadius_eq_sInf_iUnion_hammingBall`, `coveringRadius_eq_sSup_hammingDistInf`,
    `coveringRadius_eq_sSup_cosetWeight_binary`.
  * Section 2, Hasse graph $\Gamma(\mathcal{C})$ and Remark on descendants, ancestors, and orphans
    (lines 221–225, 253–255):
    `cosetGraph`, `cosetGraph_adj_iff_add_one`, `cosetGraphIsoHasse`, `IsChild`, `IsParent`,
    `IsDescendant`, `IsAncestor`, `IsOrphan`, `isOrphan_iff_isMax`,
    `isOrphan_of_cosetWeight_eq_coveringRadius`,
    `exists_isOrphan_cosetWeight_eq_coveringRadius`.

## Formalization Notes

No discrepancies in Sections 1 and 2.
-/

@[expose] public section

namespace Papers.arxiv_2205_10574

open Finset Function Matrix Set SimpleGraph
open TauCeti (LinearCode coveringRadius hammingBall hammingDistInf)
open TauCeti.LinearCode (IsCosetLeader IsGeneratorMatrix IsParityCheckMatrix cosetWeight)

/-! ### Section 1: Standard-form generator and parity-check matrices over $\mathbb{F}_2$ -/

section StandardForm

variable {ι ρ τ : Type*}

/-- Over `ZMod 2`, the negation of the transpose of a matrix is its transpose. -/
theorem neg_transpose_zmod_two (A : Matrix ρ τ (ZMod 2)) : -Aᵀ = Aᵀ := by
  ext i j
  have h (x : ZMod 2) : -x = x := by fin_cases x <;> rfl
  exact h (Aᵀ i j)

variable [Fintype ρ] [DecidableEq ρ] [DecidableEq τ]

/-- Over `ZMod 2`, the code generated by the standard-form matrix `[I_k | A]` equals the code
checked by `[Aᵀ | I_{n-k}]`. -/
theorem generatedBy_one_fromCols_eq_checkedBy_fromCols_transpose_one [Fintype τ]
    (A : Matrix ρ τ (ZMod 2)) :
    (fromCols (1 : Matrix ρ ρ (ZMod 2)) A).generatedBy =
      (fromCols Aᵀ (1 : Matrix τ τ (ZMod 2))).checkedBy := by
  simpa only [neg_transpose_zmod_two] using
    Matrix.generatedBy_one_fromCols_eq_checkedBy_fromCols_neg_transpose_one A

/-- If a binary linear code `C` has standard-form generator matrix `G = [I_k | A]`, then
`H = [Aᵀ | I_{n-k}]` is a parity-check matrix for `C`. -/
theorem isParityCheckMatrix_fromCols_transpose_one [Fintype τ]
    {C : LinearCode (ZMod 2) (ρ ⊕ τ)} {A : Matrix ρ τ (ZMod 2)}
    (hG : C.IsGeneratorMatrix (fromCols (1 : Matrix ρ ρ (ZMod 2)) A)) :
    C.IsParityCheckMatrix (fromCols Aᵀ (1 : Matrix τ τ (ZMod 2))) := by
  rw [LinearCode.isParityCheckMatrix_def]
  rw [LinearCode.isGeneratorMatrix_def] at hG
  exact (generatedBy_one_fromCols_eq_checkedBy_fromCols_transpose_one A).symm.trans hG

omit [Fintype ρ] [DecidableEq ρ] in
/-- The rows of the standard-form parity-check matrix `H = [Aᵀ | I_{n-k}]` over `ZMod 2` are
linearly independent (so they form a basis of `C.euclideanDual`). -/
theorem linearIndependent_row_fromCols_transpose_one (A : Matrix ρ τ (ZMod 2)) :
    LinearIndependent (ZMod 2) (fromCols Aᵀ (1 : Matrix τ τ (ZMod 2))).row := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hcoord := congrFun hg (Sum.inr i)
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply', Pi.zero_apply,
    Matrix.fromCols_apply_inr, Matrix.one_apply, smul_eq_mul] at hcoord
  have hsum : ∑ j ∈ s, g j * (if j = i then (1 : ZMod 2) else 0) = g i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hni
      exact absurd hi hni
  exact hsum.symm.trans hcoord

/-- If a binary linear code `C` has standard-form generator matrix `G = [I_k | A]`, then
`H = [Aᵀ | I_{n-k}]` is a generator matrix for the dual code `C.euclideanDual` with linearly
independent rows. -/
theorem isGeneratorMatrix_euclideanDual_fromCols_transpose_one [Fintype τ]
    {C : LinearCode (ZMod 2) (ρ ⊕ τ)} {A : Matrix ρ τ (ZMod 2)}
    (hG : C.IsGeneratorMatrix (fromCols (1 : Matrix ρ ρ (ZMod 2)) A)) :
    IsGeneratorMatrix C.euclideanDual (fromCols Aᵀ (1 : Matrix τ τ (ZMod 2))) ∧
      LinearIndependent (ZMod 2) (fromCols Aᵀ (1 : Matrix τ τ (ZMod 2))).row :=
  ⟨(LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual).mp
      (isParityCheckMatrix_fromCols_transpose_one hG),
    linearIndependent_row_fromCols_transpose_one A⟩

/-- Coordinate-reindexed form of `isParityCheckMatrix_fromCols_transpose_one`: if the coordinate
type `ι` is split into information and parity coordinates via `e : ι ≃ ρ ⊕ τ` and `C` has
generator matrix `[I_k | A]` along `e`, then `[Aᵀ | I_{n-k}]` along `e` is a parity-check matrix
for `C`. -/
theorem isParityCheckMatrix_fromCols_transpose_one_submatrix [Fintype ι]
    {C : LinearCode (ZMod 2) ι} (A : Matrix ρ τ (ZMod 2)) (e : ι ≃ ρ ⊕ τ)
    (hG : C.IsGeneratorMatrix ((fromCols (1 : Matrix ρ ρ (ZMod 2)) A).submatrix id e)) :
    C.IsParityCheckMatrix ((fromCols Aᵀ (1 : Matrix τ τ (ZMod 2))).submatrix id e) := by
  rw [LinearCode.isParityCheckMatrix_def]
  rw [LinearCode.isGeneratorMatrix_def] at hG
  have h := Matrix.generatedBy_one_fromCols_eq_checkedBy_fromCols_neg_transpose_one_submatrix A e
  rw [neg_transpose_zmod_two] at h
  exact h.symm.trans hG

end StandardForm

/-! ### Section 2: Cosets, syndromes, error patterns, and coset leaders -/

section CosetsGeneral

variable {ι : Type*}

/-- Two binary words determine the same coset in `(ι → ZMod 2) ⧸ C` if and only if their
difference lies in `C`. -/
theorem quotient_mk_eq_iff_sub_mem (C : LinearCode (ZMod 2) ι) (x y : ι → ZMod 2) :
    (Submodule.Quotient.mk x : (ι → ZMod 2) ⧸ C) = Submodule.Quotient.mk y ↔ y - x ∈ C := by
  rw [Submodule.Quotient.eq]
  constructor
  · intro h
    simpa only [neg_sub] using C.neg_mem h
  · intro h
    simpa only [neg_sub] using C.neg_mem h

/-- Over `ZMod 2`, subtraction and addition of words coincide. -/
theorem sub_eq_add_zmod_two (x y : ι → ZMod 2) : x - y = x + y := by
  ext i
  have h (a b : ZMod 2) : a - b = a + b := by fin_cases a <;> fin_cases b <;> rfl
  exact h (x i) (y i)

/-- If a codeword `v ∈ C` is transmitted and `w` is received, the error pattern `e = w - v` lies
in the same coset as the received word `w`. -/
theorem errorPattern_quotient_mk_eq {C : LinearCode (ZMod 2) ι} {v : ι → ZMod 2} (hv : v ∈ C)
    (w : ι → ZMod 2) :
    (Submodule.Quotient.mk (w - v) : (ι → ZMod 2) ⧸ C) = Submodule.Quotient.mk w := by
  rw [Submodule.Quotient.eq, sub_sub_cancel_left]
  exact C.neg_mem hv

/-- Each coset `u : (ι → ZMod 2) ⧸ C` of a binary linear code `C` has cardinality
`2 ^ Module.finrank (ZMod 2) C`. -/
theorem natCard_coset_fiber [Finite ι] (C : LinearCode (ZMod 2) ι) (u : (ι → ZMod 2) ⧸ C) :
    Nat.card {y : ι → ZMod 2 // Submodule.Quotient.mk y = u} =
      2 ^ Module.finrank (ZMod 2) C := by
  cases nonempty_fintype ι
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective C u
  let e : C ≃ {y : ι → ZMod 2 // (Submodule.Quotient.mk y : (ι → ZMod 2) ⧸ C) =
      Submodule.Quotient.mk x} :=
    { toFun := fun c ↦ ⟨x + c.1, by
        rw [Submodule.Quotient.eq, add_sub_cancel_left]
        exact c.2⟩
      invFun := fun y ↦ ⟨y.1 - x, (quotient_mk_eq_iff_sub_mem C x y.1).mp y.2.symm⟩
      left_inv := fun c ↦ Subtype.ext (add_sub_cancel_left x c.1)
      right_inv := fun y ↦ Subtype.ext (add_sub_cancel x y.1) }
  rw [← Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := C), Nat.card_zmod]

end CosetsGeneral

section CosetsAndSyndromes

variable {ι ρ : Type*} [Fintype ι]

/-- The number of distinct cosets of a binary linear code `C ≤ (ι → ZMod 2)` is
`2 ^ (Fintype.card ι - Module.finrank (ZMod 2) C)`. -/
theorem natCard_cosets (C : LinearCode (ZMod 2) ι) :
    Nat.card ((ι → ZMod 2) ⧸ C) = 2 ^ (Fintype.card ι - Module.finrank (ZMod 2) C) := by
  have hquot := Submodule.finrank_quotient_add_finrank C
  rw [Module.finrank_fintype_fun_eq_card] at hquot
  have hfin : Module.finrank (ZMod 2) ((ι → ZMod 2) ⧸ C) =
      Fintype.card ι - Module.finrank (ZMod 2) C := by omega
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := (ι → ZMod 2) ⧸ C), Nat.card_zmod, hfin]

/-- Two binary words belong to the same coset of `C` if and only if they have the same syndrome
under any parity-check matrix `H` for `C`. -/
theorem syndrome_eq_iff_quotient_mk_eq {C : LinearCode (ZMod 2) ι} {H : Matrix ρ ι (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) (y₁ y₂ : ι → ZMod 2) :
    H *ᵥ y₁ = H *ᵥ y₂ ↔
      (Submodule.Quotient.mk y₁ : (ι → ZMod 2) ⧸ C) = Submodule.Quotient.mk y₂ := by
  rw [← hH.sub_mem_iff_mulVec_eq, Submodule.Quotient.eq]

/-- When a parity-check matrix `H : Matrix ρ ι (ZMod 2)` for `C` has linearly independent rows,
the syndrome map `y + C ↦ H *ᵥ y` is a linear equivalence between the coset space
`(ι → ZMod 2) ⧸ C` and the full syndrome space `ρ → ZMod 2`. -/
noncomputable def syndromeLinearEquiv [Fintype ρ] {C : LinearCode (ZMod 2) ι}
    {H : Matrix ρ ι (ZMod 2)} (hH : C.IsParityCheckMatrix H)
    (hli : LinearIndependent (ZMod 2) H.row) :
    ((ι → ZMod 2) ⧸ C) ≃ₗ[ZMod 2] (ρ → ZMod 2) := by
  have hrange : LinearMap.range H.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hker : Module.finrank (ZMod 2) (LinearMap.ker H.mulVecLin) =
        Module.finrank (ZMod 2) C := by
      rw [← Matrix.checkedBy_def, (LinearCode.isParityCheckMatrix_def C H).mp hH]
    have hsum := H.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, hker] at hsum
    have hcard := LinearCode.card_eq_card_sub_finrank_of_isParityCheckMatrix_of_linearIndependent
      hH hli
    rw [Module.finrank_fintype_fun_eq_card]
    omega
  exact hH.syndromeQuotientEquiv.trans
    ((LinearEquiv.ofEq _ _ hrange).trans Submodule.topEquiv)

/-- Applying `syndromeLinearEquiv` to a coset `y + C` gives its syndrome `H *ᵥ y`. -/
@[simp]
theorem syndromeLinearEquiv_mk [Fintype ρ] {C : LinearCode (ZMod 2) ι}
    {H : Matrix ρ ι (ZMod 2)} (hH : C.IsParityCheckMatrix H)
    (hli : LinearIndependent (ZMod 2) H.row) (y : ι → ZMod 2) :
    syndromeLinearEquiv hH hli (Submodule.Quotient.mk y) = H *ᵥ y := by
  change (hH.syndromeQuotientEquiv (Submodule.Quotient.mk y) : ρ → ZMod 2) = H *ᵥ y
  exact hH.coe_syndromeQuotientEquiv_mk y

/-- The complete set of coset leaders `CL(u)` of a coset `u : (ι → ZMod 2) ⧸ C`. -/
def cosetLeaders (C : LinearCode (ZMod 2) ι) (u : (ι → ZMod 2) ⧸ C) : Set (ι → ZMod 2) :=
  {x : ι → ZMod 2 | Submodule.Quotient.mk x = u ∧ C.IsCosetLeader x}

/-- Definitional expansion of `cosetLeaders`. -/
theorem cosetLeaders_def (C : LinearCode (ZMod 2) ι) (u : (ι → ZMod 2) ⧸ C) :
    cosetLeaders C u = {x : ι → ZMod 2 | Submodule.Quotient.mk x = u ∧ C.IsCosetLeader x} :=
  rfl

/-- A word `x` belongs to `cosetLeaders C u` if and only if `x` represents `u` and is a coset
leader for `C`. -/
@[simp, grind =]
theorem mem_cosetLeaders_iff {C : LinearCode (ZMod 2) ι} {u : (ι → ZMod 2) ⧸ C}
    {x : ι → ZMod 2} :
    x ∈ cosetLeaders C u ↔ Submodule.Quotient.mk x = u ∧ C.IsCosetLeader x :=
  Iff.rfl

/-- Every coset `u` of `C` has a nonempty set of coset leaders. -/
theorem cosetLeaders_nonempty (C : LinearCode (ZMod 2) ι) (u : (ι → ZMod 2) ⧸ C) :
    (cosetLeaders C u).Nonempty :=
  C.exists_isCosetLeader_mk_eq u

/-- If `x ∈ cosetLeaders C u`, the Hamming weight of `x` equals `cosetWeight C u`. -/
theorem hammingNorm_eq_cosetWeight_of_mem_cosetLeaders {C : LinearCode (ZMod 2) ι}
    {u : (ι → ZMod 2) ⧸ C} {x : ι → ZMod 2} (hx : x ∈ cosetLeaders C u) :
    hammingNorm x = cosetWeight C u := by
  rw [← hx.1, ← LinearCode.isCosetLeader_iff_cosetWeight]
  exact hx.2

/-- A representative `x` of `u` is a coset leader of `u` if and only if its Hamming weight equals
`cosetWeight C u`. -/
theorem mem_cosetLeaders_iff_hammingNorm_eq {C : LinearCode (ZMod 2) ι}
    {u : (ι → ZMod 2) ⧸ C} {x : ι → ZMod 2} :
    x ∈ cosetLeaders C u ↔
      Submodule.Quotient.mk x = u ∧ hammingNorm x = cosetWeight C u := by
  rw [mem_cosetLeaders_iff, LinearCode.isCosetLeader_iff_cosetWeight]
  exact and_congr_right fun h ↦ by rw [h]

/-- The zero vector is the unique coset leader of the zero coset `0 : (ι → ZMod 2) ⧸ C`. -/
@[simp]
theorem cosetLeaders_zero (C : LinearCode (ZMod 2) ι) :
    cosetLeaders C 0 = {0} := by
  ext x
  rw [mem_cosetLeaders_iff_hammingNorm_eq, Set.mem_singleton_iff, LinearCode.cosetWeight_zero,
    hammingNorm_eq_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h, Submodule.Quotient.mk_zero], h⟩⟩

/-- A coset has weight zero if and only if it is the zero coset `0`. -/
theorem cosetWeight_eq_zero_iff {C : LinearCode (ZMod 2) ι} {u : (ι → ZMod 2) ⧸ C} :
    cosetWeight C u = 0 ↔ u = 0 := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := cosetLeaders_nonempty C u
    have h0 : x = 0 := hammingNorm_eq_zero.mp
      ((hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hx).trans h)
    rw [← hx.1, h0, Submodule.Quotient.mk_zero]
  · rintro rfl
    exact LinearCode.cosetWeight_zero C

/-- Every coset `u` of weight at most `t`
(where `2 * t + 1 ≤ (C : Set (ι → ZMod 2)).hammingMinDist`) has a unique coset leader. -/
theorem existsUnique_mem_cosetLeaders_of_cosetWeight_le {C : LinearCode (ZMod 2) ι} {t : ℕ}
    (hd : 2 * t + 1 ≤ (C : Set (ι → ZMod 2)).hammingMinDist) {u : (ι → ZMod 2) ⧸ C}
    (hu : cosetWeight C u ≤ t) :
    ∃! x : ι → ZMod 2, x ∈ cosetLeaders C u := by
  obtain ⟨x, hx⟩ := cosetLeaders_nonempty C u
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  have hwx : hammingNorm x = cosetWeight C u := hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hx
  have hwy : hammingNorm y = cosetWeight C u := hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hy
  have hsub : y - x ∈ C := (quotient_mk_eq_iff_sub_mem C x y).mp (hx.1.trans hy.1.symm)
  exact LinearCode.eq_of_sub_mem_of_hammingNorm_le hd (hwx.trans_le hu) hsub (by omega)

end CosetsAndSyndromes

/-! ### Section 2: Support partial order on $\mathbb{F}_2^n$ -/

section WordSupportOrder

variable {ι : Type*}

/-- The support partial order `x ≼ y` on binary words `x, y : ι → ZMod 2`, defined by support
inclusion `Function.support x ⊆ Function.support y`. -/
def wordSupportLE (x y : ι → ZMod 2) : Prop :=
  Function.support x ⊆ Function.support y

/-- The strict support partial order `x ≺ y` on binary words `x, y : ι → ZMod 2`, defined by
proper support inclusion `Function.support x ⊂ Function.support y`. -/
def wordSupportLT (x y : ι → ZMod 2) : Prop :=
  wordSupportLE x y ∧ x ≠ y

/-- Definitional expansion of `wordSupportLE`. -/
theorem wordSupportLE_def (x y : ι → ZMod 2) :
    wordSupportLE x y = (Function.support x ⊆ Function.support y) :=
  rfl

/-- Definitional expansion of `wordSupportLT`. -/
theorem wordSupportLT_def (x y : ι → ZMod 2) :
    wordSupportLT x y = (wordSupportLE x y ∧ x ≠ y) :=
  rfl

/-- Over `ZMod 2`, a nonzero element is equal to `1`. -/
theorem eq_one_of_ne_zero_zmod_two {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact False.elim (ha rfl)
  · rfl

/-- Over `ZMod 2`, two words have equal support if and only if they are equal. -/
theorem support_inj_zmod_two {x y : ι → ZMod 2} :
    Function.support x = Function.support y ↔ x = y := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hi := Set.ext_iff.mp h i
  simp only [Function.mem_support] at hi
  by_cases hx : x i = 0
  · have hy : y i = 0 := not_not.mp (mt hi.mpr (not_not.mpr hx))
    rw [hx, hy]
  · have hy : y i ≠ 0 := hi.mp hx
    rw [eq_one_of_ne_zero_zmod_two hx, eq_one_of_ne_zero_zmod_two hy]

/-- Pointwise characterization of `wordSupportLE x y`: at every coordinate `i`, `x i ≠ 0` implies
`y i = x i`. -/
theorem wordSupportLE_iff_forall_eq {x y : ι → ZMod 2} :
    wordSupportLE x y ↔ ∀ i, x i ≠ 0 → y i = x i := by
  rw [wordSupportLE_def, Set.subset_def]
  refine forall_congr' fun i ↦ ?_
  simp only [Function.mem_support]
  constructor
  · intro h hx
    rw [eq_one_of_ne_zero_zmod_two (h hx), eq_one_of_ne_zero_zmod_two hx]
  · intro h hx
    rw [h hx]
    exact hx

/-- `wordSupportLE` is reflexive. -/
@[refl]
theorem wordSupportLE_refl (x : ι → ZMod 2) : wordSupportLE x x :=
  Set.Subset.refl _

/-- `wordSupportLE` is antisymmetric on `ι → ZMod 2`. -/
theorem wordSupportLE_antisymm {x y : ι → ZMod 2} (hxy : wordSupportLE x y)
    (hyx : wordSupportLE y x) : x = y :=
  support_inj_zmod_two.mp (Set.Subset.antisymm hxy hyx)

/-- `wordSupportLE` is transitive. -/
@[trans]
theorem wordSupportLE_trans {x y z : ι → ZMod 2} (hxy : wordSupportLE x y)
    (hyz : wordSupportLE y z) : wordSupportLE x z :=
  Set.Subset.trans hxy hyz

/-- The zero word is below every binary word under `wordSupportLE`. -/
@[simp]
theorem zero_wordSupportLE (x : ι → ZMod 2) : wordSupportLE 0 x := by
  rw [wordSupportLE_def, Function.support_zero]
  exact Set.empty_subset _

/-- Only the zero word is below `0` under `wordSupportLE`. -/
@[simp]
theorem wordSupportLE_zero_iff {x : ι → ZMod 2} : wordSupportLE x 0 ↔ x = 0 :=
  ⟨fun h ↦ wordSupportLE_antisymm h (zero_wordSupportLE x),
    by rintro rfl; exact wordSupportLE_refl 0⟩

/-- If `wordSupportLE x y`, then `x` and `y - x` have disjoint supports. -/
theorem disjoint_support_of_wordSupportLE {x y : ι → ZMod 2} (hxy : wordSupportLE x y) :
    Disjoint (Function.support x) (Function.support (y - x)) := by
  rw [Set.disjoint_left]
  intro i hx
  have hyx := wordSupportLE_iff_forall_eq.mp hxy i hx
  simp [Function.mem_support, hyx]

/-- If `wordSupportLE x y`, then
`Function.support (y - x) = Function.support y \ Function.support x`. -/
theorem support_sub_eq_sdiff_of_wordSupportLE {x y : ι → ZMod 2} (hxy : wordSupportLE x y) :
    Function.support (y - x) = Function.support y \ Function.support x := by
  ext i
  simp only [Function.mem_support, Pi.sub_apply, Set.mem_sdiff]
  have hi := wordSupportLE_iff_forall_eq.mp hxy i
  by_cases hx : x i = 0
  · simp [hx]
  · simp [hx, hi hx]

/-- Whenever `wordSupportLE x y` and `z` lies in the support difference
`Function.support z ⊆ Function.support y \ Function.support x`, we have
`wordSupportLE (x + z) y` and `wordSupportLE x (x + z)`. -/
theorem wordSupportLE_add_of_support_subset_sdiff {x y z : ι → ZMod 2}
    (hxy : wordSupportLE x y) (hz : Function.support z ⊆ Function.support y \ Function.support x) :
    wordSupportLE x (x + z) ∧ wordSupportLE (x + z) y := by
  constructor
  · intro i hi
    have hzi : z i = 0 := not_not.mp fun hzne ↦ (hz hzne).2 hi
    simp [Function.mem_support, hzi, Function.mem_support.mp hi]
  · intro i hi
    simp only [Function.mem_support, Pi.add_apply] at hi
    by_cases hxi : x i = 0
    · rw [hxi, zero_add] at hi
      exact (hz hi).1
    · exact hxy hxi

variable [Fintype ι]

/-- Monotonicity of Hamming weight under `wordSupportLE`. -/
theorem hammingNorm_le_of_wordSupportLE {x y : ι → ZMod 2} (hxy : wordSupportLE x y) :
    hammingNorm x ≤ hammingNorm y :=
  TauCeti.hammingNorm_le_hammingNorm_of_support_subset hxy

/-- Strict monotonicity of Hamming weight under `wordSupportLT`. -/
theorem hammingNorm_lt_of_wordSupportLT {x y : ι → ZMod 2} (hxy : wordSupportLT x y) :
    hammingNorm x < hammingNorm y := by
  refine lt_of_le_of_ne (hammingNorm_le_of_wordSupportLE hxy.1) fun heq ↦ hxy.2 ?_
  rw [TauCeti.hammingNorm_eq_ncard_support, TauCeti.hammingNorm_eq_ncard_support] at heq
  exact support_inj_zmod_two.mp (Set.eq_of_subset_of_ncard_le hxy.1 heq.ge)

/-- Over `ZMod 2`, `wordSupportLE x y` holds if and only if
`hammingNorm y = hammingNorm x + hammingNorm (y - x)`. -/
theorem wordSupportLE_iff_hammingNorm_eq_add_sub {x y : ι → ZMod 2} :
    wordSupportLE x y ↔ hammingNorm y = hammingNorm x + hammingNorm (y - x) := by
  have hsum := TauCeti.hammingNorm_add_add_two_mul_card_support_inter x (y - x)
  rw [add_sub_cancel] at hsum
  have hinter :
      (Finset.univ.filter (fun i : ι ↦ x i ≠ 0 ∧ (y - x) i ≠ 0)).card =
        (Function.support x \ Function.support y).ncard := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter_univ]
    congr 1
    ext i
    simp only [Set.mem_ofPred_eq, Pi.sub_apply, Set.mem_sdiff, Function.mem_support]
    by_cases hx : x i = 0
    · simp [hx]
    · have hx1 := eq_one_of_ne_zero_zmod_two hx
      by_cases hy : y i = 0
      · simp [hx1, hy]
      · simp [hx1, eq_one_of_ne_zero_zmod_two hy]
  rw [hinter] at hsum
  rw [wordSupportLE_def, ← Set.sdiff_eq_empty,
    ← Set.ncard_eq_zero (s := Function.support x \ Function.support y)]
  omega

/-- Over `ZMod 2`, `wordSupportLE x y` holds if and only if
`hammingNorm y = hammingNorm x + hammingDist x y`. -/
theorem wordSupportLE_iff_hammingNorm_eq_add_hammingDist {x y : ι → ZMod 2} :
    wordSupportLE x y ↔ hammingNorm y = hammingNorm x + hammingDist x y := by
  rw [wordSupportLE_iff_hammingNorm_eq_add_sub, TauCeti.hammingDist_eq_hammingNorm_sub']

/-- The standard basis vector `Pi.single i 1 : ι → ZMod 2` has Hamming weight `1`. -/
theorem hammingNorm_single_one_zmod_two [DecidableEq ι] (i : ι) :
    hammingNorm (Pi.single i 1 : ι → ZMod 2) = 1 := by
  rw [hammingNorm]
  refine Finset.card_eq_one.mpr ⟨i, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  by_cases hji : j = i
  · subst hji
    simp
  · simp [hji]

/-- If `i ∈ Function.support y`, subtracting/adding `Pi.single i 1` produces a word strictly below
`y` in the support order with Hamming weight `hammingNorm y - 1`. -/
theorem wordSupportLE_add_single_of_mem_support [DecidableEq ι] {y : ι → ZMod 2} {i : ι}
    (hi : i ∈ Function.support y) :
    wordSupportLE (y + Pi.single i 1) y ∧
      hammingNorm (y + Pi.single i 1) + 1 = hammingNorm y := by
  have hyi : y i = 1 := eq_one_of_ne_zero_zmod_two hi
  have hle : wordSupportLE (y + Pi.single i 1) y := by
    intro j hj
    simp only [Function.mem_support, Pi.add_apply] at hj ⊢
    by_cases hji : j = i
    · subst hji
      rw [hyi, Pi.single_eq_same] at hj
      exact False.elim (hj rfl)
    · simpa [Pi.single_eq_of_ne hji] using hj
  have hsub : y - (y + Pi.single i 1) = (Pi.single i 1 : ι → ZMod 2) := by
    ext j
    rw [sub_eq_add_zmod_two, Pi.add_apply, Pi.add_apply, ← add_assoc]
    have h2 (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl
    rw [h2 (y j), zero_add]
  have hw := (wordSupportLE_iff_hammingNorm_eq_add_sub.mp hle).symm
  rw [hsub, hammingNorm_single_one_zmod_two] at hw
  exact ⟨hle, hw⟩

end WordSupportOrder

/-! ### Section 2: Coset-leader partial order and Hasse diagram $\Gamma(\mathcal{C})$ -/

section CosetOrder

variable {ι : Type*} [Fintype ι]

/-- **Downward coset-leader heredity**: if `y` is a coset leader for a binary linear code `C` and
`wordSupportLE x y`, then `x` is also a coset leader for `C`. -/
theorem isCosetLeader_of_wordSupportLE {C : LinearCode (ZMod 2) ι} {x y : ι → ZMod 2}
    (hy : C.IsCosetLeader y) (hxy : wordSupportLE x y) : C.IsCosetLeader x := by
  rw [LinearCode.isCosetLeader_iff] at hy ⊢
  intro c hc
  have hwy := wordSupportLE_iff_hammingNorm_eq_add_sub.mp hxy
  have hdecomp : y + c = (x + c) + (y - x) := by abel
  have htri : hammingNorm (y + c) ≤ hammingNorm (x + c) + hammingNorm (y - x) := by
    rw [hdecomp]
    exact TauCeti.hammingNorm_add_le (x + c) (y - x)
  have hyc := hy c hc
  omega

/-- The coset partial order `u ≼ v` on `(ι → ZMod 2) ⧸ C`: `cosetLE C u v` holds when there exist
coset leaders `x₁ ∈ cosetLeaders C u` and `x₂ ∈ cosetLeaders C v` with `wordSupportLE x₁ x₂`. -/
def cosetLE (C : LinearCode (ZMod 2) ι) (u v : (ι → ZMod 2) ⧸ C) : Prop :=
  ∃ x₁ ∈ cosetLeaders C u, ∃ x₂ ∈ cosetLeaders C v, wordSupportLE x₁ x₂

/-- The strict coset order `u ≺ v` on `(ι → ZMod 2) ⧸ C`: `cosetLT C u v` holds when
`cosetLE C u v` and `u ≠ v`. -/
def cosetLT (C : LinearCode (ZMod 2) ι) (u v : (ι → ZMod 2) ⧸ C) : Prop :=
  cosetLE C u v ∧ u ≠ v

/-- Definitional expansion of `cosetLE`. -/
theorem cosetLE_def (C : LinearCode (ZMod 2) ι) (u v : (ι → ZMod 2) ⧸ C) :
    cosetLE C u v = (∃ x₁ ∈ cosetLeaders C u, ∃ x₂ ∈ cosetLeaders C v, wordSupportLE x₁ x₂) :=
  rfl

/-- Definitional expansion of `cosetLT`. -/
theorem cosetLT_def (C : LinearCode (ZMod 2) ι) (u v : (ι → ZMod 2) ⧸ C) :
    cosetLT C u v = (cosetLE C u v ∧ u ≠ v) :=
  rfl

/-- If `x₁` and `x₂` are coset leaders for `C` with `wordSupportLE x₁ x₂`, then their cosets
satisfy `cosetLE C (Submodule.Quotient.mk x₁) (Submodule.Quotient.mk x₂)`. -/
theorem cosetLE_mk_of_wordSupportLE {C : LinearCode (ZMod 2) ι} {x₁ x₂ : ι → ZMod 2}
    (hx₂ : C.IsCosetLeader x₂) (h12 : wordSupportLE x₁ x₂) :
    cosetLE C (Submodule.Quotient.mk x₁) (Submodule.Quotient.mk x₂) :=
  ⟨x₁, ⟨rfl, isCosetLeader_of_wordSupportLE hx₂ h12⟩, x₂, ⟨rfl, hx₂⟩, h12⟩

/-- **Upward coset-leader lifting**: if `cosetLE C u v`, then for *every* coset leader
`x₁ ∈ cosetLeaders C u` there exists a coset leader `x₂ ∈ cosetLeaders C v` such that
`wordSupportLE x₁ x₂`. -/
theorem exists_mem_cosetLeaders_wordSupportLE_of_cosetLE {C : LinearCode (ZMod 2) ι}
    {u v : (ι → ZMod 2) ⧸ C} (huv : cosetLE C u v) {x₁ : ι → ZMod 2}
    (hx₁ : x₁ ∈ cosetLeaders C u) :
    ∃ x₂ ∈ cosetLeaders C v, wordSupportLE x₁ x₂ := by
  obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := huv
  let x₂ : ι → ZMod 2 := x₁ + (y₂ - y₁)
  have hmk : (Submodule.Quotient.mk x₂ : (ι → ZMod 2) ⧸ C) = v := by
    rw [← hy₂.1, Submodule.Quotient.eq]
    have h1 : x₁ - y₁ ∈ C := (Submodule.Quotient.eq C).mp (hx₁.1.trans hy₁.1.symm)
    simpa [x₂, add_sub_right_comm] using h1
  have hwy12 : hammingNorm y₂ = hammingNorm y₁ + hammingNorm (y₂ - y₁) :=
    wordSupportLE_iff_hammingNorm_eq_add_sub.mp hy12
  have hwx1 : hammingNorm x₁ = cosetWeight C u := hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hx₁
  have hwy1 : hammingNorm y₁ = cosetWeight C u := hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hy₁
  have hwy2 : hammingNorm y₂ = cosetWeight C v := hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hy₂
  have hle : cosetWeight C v ≤ hammingNorm x₂ := by
    rw [← hmk]
    exact LinearCode.cosetWeight_mk_le C x₂
  have htri : hammingNorm x₂ ≤ hammingNorm x₁ + hammingNorm (y₂ - y₁) :=
    TauCeti.hammingNorm_add_le x₁ (y₂ - y₁)
  have hwx2 : hammingNorm x₂ = cosetWeight C v := by omega
  have hx12 : wordSupportLE x₁ x₂ := by
    rw [wordSupportLE_iff_hammingNorm_eq_add_sub]
    have hsub : x₂ - x₁ = y₂ - y₁ := add_sub_cancel_left x₁ (y₂ - y₁)
    rw [hsub]
    omega
  exact ⟨x₂, mem_cosetLeaders_iff_hammingNorm_eq.mpr ⟨hmk, hwx2⟩, hx12⟩

/-- `cosetLE C` is monotone with respect to `cosetWeight C`. -/
theorem cosetWeight_le_of_cosetLE {C : LinearCode (ZMod 2) ι} {u v : (ι → ZMod 2) ⧸ C}
    (huv : cosetLE C u v) : cosetWeight C u ≤ cosetWeight C v := by
  obtain ⟨x₁, hx₁, x₂, hx₂, h12⟩ := huv
  rw [← hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hx₁,
    ← hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hx₂]
  exact hammingNorm_le_of_wordSupportLE h12

/-- `cosetLT C` is strictly monotone with respect to `cosetWeight C`. -/
theorem cosetWeight_lt_of_cosetLT {C : LinearCode (ZMod 2) ι} {u v : (ι → ZMod 2) ⧸ C}
    (huv : cosetLT C u v) : cosetWeight C u < cosetWeight C v := by
  obtain ⟨⟨x₁, hx₁, x₂, hx₂, h12⟩, hne⟩ := huv
  rw [← hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hx₁,
    ← hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hx₂]
  refine hammingNorm_lt_of_wordSupportLT ⟨h12, fun heq ↦ hne ?_⟩
  rw [← hx₁.1, ← hx₂.1, heq]

/-- `cosetLE C` is reflexive. -/
@[refl]
theorem cosetLE_refl (C : LinearCode (ZMod 2) ι) (u : (ι → ZMod 2) ⧸ C) : cosetLE C u u := by
  obtain ⟨x, hx⟩ := cosetLeaders_nonempty C u
  exact ⟨x, hx, x, hx, wordSupportLE_refl x⟩

/-- `cosetLE C` is antisymmetric. -/
theorem cosetLE_antisymm {C : LinearCode (ZMod 2) ι} {u v : (ι → ZMod 2) ⧸ C}
    (huv : cosetLE C u v) (hvu : cosetLE C v u) : u = v := by
  by_contra hne
  have h1 : cosetWeight C u < cosetWeight C v := cosetWeight_lt_of_cosetLT ⟨huv, hne⟩
  have h2 : cosetWeight C v ≤ cosetWeight C u := cosetWeight_le_of_cosetLE hvu
  omega

/-- `cosetLE C` is transitive. -/
@[trans]
theorem cosetLE_trans {C : LinearCode (ZMod 2) ι} {u v w : (ι → ZMod 2) ⧸ C}
    (huv : cosetLE C u v) (hvw : cosetLE C v w) : cosetLE C u w := by
  obtain ⟨x₁, hx₁, x₂, hx₂, h12⟩ := huv
  obtain ⟨x₃, hx₃, h23⟩ := exists_mem_cosetLeaders_wordSupportLE_of_cosetLE hvw hx₂
  exact ⟨x₁, hx₁, x₃, hx₃, wordSupportLE_trans h12 h23⟩

/-- If `cosetLE C u v` and `cosetWeight C u = cosetWeight C v`, then `u = v`. -/
theorem eq_of_cosetLE_of_cosetWeight_eq {C : LinearCode (ZMod 2) ι} {u v : (ι → ZMod 2) ⧸ C}
    (huv : cosetLE C u v) (hw : cosetWeight C u = cosetWeight C v) : u = v := by
  by_contra hne
  exact (cosetWeight_lt_of_cosetLT ⟨huv, hne⟩).ne hw

/-- The zero coset `0` is below every coset `u` under `cosetLE C`. -/
@[simp]
theorem zero_cosetLE (C : LinearCode (ZMod 2) ι) (u : (ι → ZMod 2) ⧸ C) : cosetLE C 0 u := by
  obtain ⟨x, hx⟩ := cosetLeaders_nonempty C u
  exact ⟨0, ⟨Submodule.Quotient.mk_zero C, C.isCosetLeader_zero⟩, x, hx, zero_wordSupportLE x⟩

/-- Only the zero coset `0` is below `0` under `cosetLE C`. -/
@[simp]
theorem cosetLE_zero_iff {C : LinearCode (ZMod 2) ι} {u : (ι → ZMod 2) ⧸ C} :
    cosetLE C u 0 ↔ u = 0 :=
  ⟨fun h ↦ cosetLE_antisymm h (zero_cosetLE C u), fun h ↦ h ▸ cosetLE_refl C 0⟩

/-- Wrapper structure around the coset space `(ι → ZMod 2) ⧸ C` equipping it with the coset-leader
`PartialOrder` and `OrderBot`. -/
@[ext]
structure CosetPoset (C : LinearCode (ZMod 2) ι) where
  /-- The underlying coset in `(ι → ZMod 2) ⧸ C`. -/
  ofCosetPoset : (ι → ZMod 2) ⧸ C

/-- Equivalence identifying `(ι → ZMod 2) ⧸ C` with `CosetPoset C`. -/
def toCosetPoset (C : LinearCode (ZMod 2) ι) : ((ι → ZMod 2) ⧸ C) ≃ CosetPoset C where
  toFun u := ⟨u⟩
  invFun u := u.ofCosetPoset
  left_inv _ := rfl
  right_inv _ := rfl

/-- Partial order instance on `CosetPoset C` given by `cosetLE C` and `cosetLT C`. -/
instance instPartialOrderCosetPoset (C : LinearCode (ZMod 2) ι) :
    PartialOrder (CosetPoset C) where
  le u v := cosetLE C u.ofCosetPoset v.ofCosetPoset
  lt u v := cosetLT C u.ofCosetPoset v.ofCosetPoset
  le_refl u := cosetLE_refl C u.ofCosetPoset
  le_trans _ _ _ := cosetLE_trans
  lt_iff_le_not_ge u v := by
    rw [cosetLT_def]
    exact ⟨fun ⟨huv, hne⟩ ↦ ⟨huv, fun hvu ↦ hne (cosetLE_antisymm huv hvu)⟩,
      fun ⟨huv, hnvu⟩ ↦ ⟨huv, fun heq ↦ hnvu (heq ▸ cosetLE_refl C u.ofCosetPoset)⟩⟩
  le_antisymm _ _ huv hvu := CosetPoset.ext (cosetLE_antisymm huv hvu)

/-- `CosetPoset C` has a unique minimal (bottom) element, namely the zero coset `0 = C`. -/
instance instOrderBotCosetPoset (C : LinearCode (ZMod 2) ι) :
    OrderBot (CosetPoset C) where
  bot := ⟨0⟩
  bot_le u := zero_cosetLE C u.ofCosetPoset

/-- `Fintype` instance on `CosetPoset C`. -/
noncomputable instance instFintypeCosetPoset (C : LinearCode (ZMod 2) ι) :
    Fintype (CosetPoset C) := by
  classical
  exact Fintype.ofEquiv ((ι → ZMod 2) ⧸ C) (toCosetPoset C)

/-- In `CosetPoset C`, `u ≤ v` unfolds to `cosetLE C u v`. -/
@[simp]
theorem toCosetPoset_le_iff {C : LinearCode (ZMod 2) ι} {u v : (ι → ZMod 2) ⧸ C} :
    toCosetPoset C u ≤ toCosetPoset C v ↔ cosetLE C u v :=
  Iff.rfl

/-- In `CosetPoset C`, `u < v` unfolds to `cosetLT C u v`. -/
@[simp]
theorem toCosetPoset_lt_iff {C : LinearCode (ZMod 2) ι} {u v : (ι → ZMod 2) ⧸ C} :
    toCosetPoset C u < toCosetPoset C v ↔ cosetLT C u v :=
  Iff.rfl

/-- The bottom element of `CosetPoset C` is the zero coset `0`. -/
@[simp]
theorem bot_cosetPoset (C : LinearCode (ZMod 2) ι) :
    (⊥ : CosetPoset C) = toCosetPoset C 0 :=
  rfl

/-- If `cosetLT C u v` and `cosetWeight C u + 1 < cosetWeight C v`, then there exists an
intermediate coset `w` with `cosetLT C u w` and `cosetLT C w v`. -/
theorem exists_intermediate_of_cosetLT_of_add_one_lt {C : LinearCode (ZMod 2) ι}
    {u v : (ι → ZMod 2) ⧸ C} (huv : cosetLT C u v)
    (hw : cosetWeight C u + 1 < cosetWeight C v) :
    ∃ w : (ι → ZMod 2) ⧸ C, cosetLT C u w ∧ cosetLT C w v := by
  classical
  obtain ⟨⟨x₁, hx₁, x₂, hx₂, h12⟩, _⟩ := huv
  have hwx₁ : hammingNorm x₁ = cosetWeight C u := hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hx₁
  have hwx₂ : hammingNorm x₂ = cosetWeight C v := hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hx₂
  have hdiff : 1 < hammingNorm (x₂ - x₁) := by
    have hsum := wordSupportLE_iff_hammingNorm_eq_add_sub.mp h12
    omega
  have hne_zero : x₂ - x₁ ≠ 0 := by
    intro h0
    rw [h0, hammingNorm_zero] at hdiff
    omega
  obtain ⟨i, hi⟩ : (Function.support (x₂ - x₁)).Nonempty :=
    Function.support_nonempty_iff.mpr hne_zero
  have hisdiff : i ∈ Function.support x₂ \ Function.support x₁ := by
    rwa [← support_sub_eq_sdiff_of_wordSupportLE h12]
  let y : ι → ZMod 2 := x₂ + Pi.single i 1
  obtain ⟨hy2, hwy⟩ := wordSupportLE_add_single_of_mem_support hisdiff.1
  change hammingNorm y + 1 = hammingNorm x₂ at hwy
  have h1y : wordSupportLE x₁ y := by
    intro j hj
    have hji : j ≠ i := fun h ↦ hisdiff.2 (h ▸ hj)
    simp [y, Function.mem_support, Pi.single_eq_of_ne hji, Function.mem_support.mp (h12 hj)]
  have hy_leader : C.IsCosetLeader y := isCosetLeader_of_wordSupportLE hx₂.2 hy2
  let w : (ι → ZMod 2) ⧸ C := Submodule.Quotient.mk y
  have hy_mem : y ∈ cosetLeaders C w := ⟨rfl, hy_leader⟩
  have hww : cosetWeight C w = hammingNorm y :=
    (hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hy_mem).symm
  have huw_le : cosetLE C u w := ⟨x₁, hx₁, y, hy_mem, h1y⟩
  have hwv_le : cosetLE C w v := ⟨y, hy_mem, x₂, hx₂, hy2⟩
  refine ⟨w, ⟨huw_le, fun heq ↦ ?_⟩, ⟨hwv_le, fun heq ↦ ?_⟩⟩
  · have : cosetWeight C u = cosetWeight C w := congrArg (cosetWeight C) heq
    omega
  · have : cosetWeight C w = cosetWeight C v := congrArg (cosetWeight C) heq
    omega

/-- In `CosetPoset C`, `v` covers `u` (`u ⋖ v`) if and only if `cosetLT C u v` and
`cosetWeight C v = cosetWeight C u + 1` (equivalently `cosetWeight C u = cosetWeight C v - 1`). -/
theorem covBy_cosetPoset_iff {C : LinearCode (ZMod 2) ι} {u v : (ι → ZMod 2) ⧸ C} :
    toCosetPoset C u ⋖ toCosetPoset C v ↔
      cosetLT C u v ∧ cosetWeight C u = cosetWeight C v - 1 := by
  constructor
  · rintro ⟨huv, hno⟩
    change cosetLT C u v at huv
    refine ⟨huv, ?_⟩
    have hlt : cosetWeight C u < cosetWeight C v := cosetWeight_lt_of_cosetLT huv
    by_contra hne
    have hgt : cosetWeight C u + 1 < cosetWeight C v := by omega
    obtain ⟨w, huw, hwv⟩ := exists_intermediate_of_cosetLT_of_add_one_lt huv hgt
    exact hno (c := toCosetPoset C w) huw hwv
  · rintro ⟨huv, hw⟩
    have hlt : cosetWeight C u < cosetWeight C v := cosetWeight_lt_of_cosetLT huv
    refine ⟨huv, fun w huw hwv ↦ ?_⟩
    have h1 : cosetWeight C u < cosetWeight C w.ofCosetPoset := cosetWeight_lt_of_cosetLT huw
    have h2 : cosetWeight C w.ofCosetPoset < cosetWeight C v := cosetWeight_lt_of_cosetLT hwv
    omega

end CosetOrder

/-! ### Section 2: Covering radius, Hasse graph $\Gamma(\mathcal{C})$, and orphans -/

section CoveringRadiusAndCosetGraph

variable {ι : Type*} [Fintype ι]

/-- The covering radius of a binary linear code `C` is the smallest integer `s` such that the union
of the closed Hamming spheres (balls) of radius `s` centered at the codewords of `C` covers
`ι → ZMod 2`. -/
theorem coveringRadius_eq_sInf_iUnion_hammingBall (C : LinearCode (ZMod 2) ι) :
    coveringRadius (C : Set (ι → ZMod 2)) =
      sInf {s : ℕ | (⋃ c ∈ C, (hammingBall c s : Set (ι → ZMod 2))) = Set.univ} := by
  have hne : (C : Set (ι → ZMod 2)).Nonempty := ⟨0, C.zero_mem⟩
  apply le_antisymm
  · refine le_csInf ⟨Fintype.card ι, ?_⟩ fun s hs ↦ ?_
    · exact (TauCeti.coveringRadius_le_iff_iUnion_eq_univ hne).mp
        (TauCeti.coveringRadius_le_card (C : Set (ι → ZMod 2)))
    · exact (TauCeti.coveringRadius_le_iff_iUnion_eq_univ hne).mpr hs
  · refine Nat.sInf_le ?_
    exact (TauCeti.coveringRadius_le_iff_iUnion_eq_univ hne).mp le_rfl

/-- The covering radius of a binary linear code `C` equals the maximum over `x : ι → ZMod 2` of the
minimum Hamming distance `hammingDistInf x C` from `x` to `C`. -/
theorem coveringRadius_eq_sSup_hammingDistInf (C : LinearCode (ZMod 2) ι) :
    coveringRadius (C : Set (ι → ZMod 2)) =
      sSup (Set.range fun x : ι → ZMod 2 ↦ hammingDistInf x C) := by
  have hne : (C : Set (ι → ZMod 2)).Nonempty := ⟨0, C.zero_mem⟩
  rw [TauCeti.coveringRadius_def]
  simp [hne]

/-- The covering radius of a binary linear code `C` equals the largest coset weight among all
cosets of `C`. -/
theorem coveringRadius_eq_sSup_cosetWeight_binary (C : LinearCode (ZMod 2) ι) :
    coveringRadius (C : Set (ι → ZMod 2)) = sSup (Set.range (cosetWeight C)) :=
  LinearCode.coveringRadius_eq_sSup_cosetWeight C

/-- Every coset of a binary linear code `C` has weight at most `coveringRadius C`. -/
theorem cosetWeight_le_coveringRadius (C : LinearCode (ZMod 2) ι) (u : (ι → ZMod 2) ⧸ C) :
    cosetWeight C u ≤ coveringRadius (C : Set (ι → ZMod 2)) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective C u
  rw [LinearCode.cosetWeight_mk_eq_hammingDistInf]
  exact TauCeti.hammingDistInf_le_coveringRadius ⟨0, C.zero_mem⟩ y

/-- There exists a coset `u` of `C` whose coset weight attains `coveringRadius C`. -/
theorem exists_cosetWeight_eq_coveringRadius (C : LinearCode (ZMod 2) ι) :
    ∃ u : (ι → ZMod 2) ⧸ C, cosetWeight C u = coveringRadius (C : Set (ι → ZMod 2)) := by
  classical
  obtain ⟨u, -, hmax⟩ := Finset.univ.exists_max_image (cosetWeight C) ⟨0, Finset.mem_univ 0⟩
  refine ⟨u, le_antisymm (cosetWeight_le_coveringRadius C u) ?_⟩
  rw [coveringRadius_eq_sSup_cosetWeight_binary]
  refine csSup_le ⟨cosetWeight C 0, 0, rfl⟩ ?_
  rintro _ ⟨v, rfl⟩
  exact hmax v (Finset.mem_univ v)

/-- The Hasse graph $\Gamma(\mathcal{C})$ of a binary linear code `C`: vertices are the cosets
`u, v : (ι → ZMod 2) ⧸ C`, and `u` and `v` are adjacent when one strictly precedes the other in
`cosetLT C` and their coset weights differ by `1`. -/
def cosetGraph (C : LinearCode (ZMod 2) ι) : SimpleGraph ((ι → ZMod 2) ⧸ C) where
  Adj u v :=
    (cosetLT C u v ∧ cosetWeight C u = cosetWeight C v - 1) ∨
      (cosetLT C v u ∧ cosetWeight C v = cosetWeight C u - 1)
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ h1.1.2 rfl) (fun h2 ↦ h2.1.2 rfl)⟩

/-- Definitional adjacency characterization of `cosetGraph C`. -/
@[simp, grind =]
theorem cosetGraph_adj {C : LinearCode (ZMod 2) ι} {u v : (ι → ZMod 2) ⧸ C} :
    (cosetGraph C).Adj u v ↔
      (cosetLT C u v ∧ cosetWeight C u = cosetWeight C v - 1) ∨
        (cosetLT C v u ∧ cosetWeight C v = cosetWeight C u - 1) :=
  Iff.rfl

/-- Subtraction-free adjacency characterization of `cosetGraph C`: `u` and `v` are adjacent if and
only if `(cosetLE C u v ∧ cosetWeight C v = cosetWeight C u + 1)` or
`(cosetLE C v u ∧ cosetWeight C u = cosetWeight C v + 1)`. -/
theorem cosetGraph_adj_iff_add_one {C : LinearCode (ZMod 2) ι} {u v : (ι → ZMod 2) ⧸ C} :
    (cosetGraph C).Adj u v ↔
      (cosetLE C u v ∧ cosetWeight C v = cosetWeight C u + 1) ∨
        (cosetLE C v u ∧ cosetWeight C u = cosetWeight C v + 1) := by
  rw [cosetGraph_adj]
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨huv, hw⟩
      have hlt := cosetWeight_lt_of_cosetLT huv
      exact ⟨huv.1, by omega⟩
    · rintro ⟨huv, hw⟩
      refine ⟨⟨huv, fun heq ↦ ?_⟩, by omega⟩
      have : cosetWeight C u = cosetWeight C v := congrArg (cosetWeight C) heq
      omega
  · constructor
    · rintro ⟨hvu, hw⟩
      have hlt := cosetWeight_lt_of_cosetLT hvu
      exact ⟨hvu.1, by omega⟩
    · rintro ⟨hvu, hw⟩
      refine ⟨⟨hvu, fun heq ↦ ?_⟩, by omega⟩
      have : cosetWeight C v = cosetWeight C u := congrArg (cosetWeight C) heq
      omega

/-- The coset graph `cosetGraph C` is canonically isomorphic to the Hasse diagram
`SimpleGraph.hasse (CosetPoset C)` of the poset `(CosetPoset C, ≤)`. -/
def cosetGraphIsoHasse (C : LinearCode (ZMod 2) ι) :
    cosetGraph C ≃g SimpleGraph.hasse (CosetPoset C) where
  toEquiv := toCosetPoset C
  map_rel_iff' {u v} := by
    rw [SimpleGraph.hasse_adj, covBy_cosetPoset_iff, covBy_cosetPoset_iff, cosetGraph_adj]

/-- A coset `u` is a *child* of `v` in $\Gamma(\mathcal{C})$ if `u ≺ v` and
`cosetWeight C u = cosetWeight C v - 1`. -/
def IsChild (C : LinearCode (ZMod 2) ι) (u v : (ι → ZMod 2) ⧸ C) : Prop :=
  cosetLT C u v ∧ cosetWeight C u = cosetWeight C v - 1

/-- A coset `v` is a *parent* of `u` in $\Gamma(\mathcal{C})$ if `u` is a child of `v`. -/
def IsParent (C : LinearCode (ZMod 2) ι) (v u : (ι → ZMod 2) ⧸ C) : Prop :=
  IsChild C u v

/-- A coset `u` is a *descendant* of `v` if `u ≺ v` (`cosetLT C u v`). -/
def IsDescendant (C : LinearCode (ZMod 2) ι) (u v : (ι → ZMod 2) ⧸ C) : Prop :=
  cosetLT C u v

/-- A coset `v` is an *ancestor* of `u` if `u ≺ v` (`cosetLT C u v`). -/
def IsAncestor (C : LinearCode (ZMod 2) ι) (v u : (ι → ZMod 2) ⧸ C) : Prop :=
  cosetLT C u v

/-- A coset `u` is an *orphan* of `C` if it has no parent in $\Gamma(\mathcal{C})$. -/
def IsOrphan (C : LinearCode (ZMod 2) ι) (u : (ι → ZMod 2) ⧸ C) : Prop :=
  ∀ v : (ι → ZMod 2) ⧸ C, ¬ IsParent C v u

/-- Unfolding characterization of `IsChild`. -/
@[simp, grind =]
theorem isChild_iff {C : LinearCode (ZMod 2) ι} {u v : (ι → ZMod 2) ⧸ C} :
    IsChild C u v ↔ cosetLT C u v ∧ cosetWeight C u = cosetWeight C v - 1 :=
  Iff.rfl

/-- Unfolding characterization of `IsParent`. -/
@[simp, grind =]
theorem isParent_iff {C : LinearCode (ZMod 2) ι} {v u : (ι → ZMod 2) ⧸ C} :
    IsParent C v u ↔ IsChild C u v :=
  Iff.rfl

/-- Unfolding characterization of `IsDescendant`. -/
@[simp, grind =]
theorem isDescendant_iff {C : LinearCode (ZMod 2) ι} {u v : (ι → ZMod 2) ⧸ C} :
    IsDescendant C u v ↔ cosetLT C u v :=
  Iff.rfl

/-- Unfolding characterization of `IsAncestor`. -/
@[simp, grind =]
theorem isAncestor_iff {C : LinearCode (ZMod 2) ι} {v u : (ι → ZMod 2) ⧸ C} :
    IsAncestor C v u ↔ cosetLT C u v :=
  Iff.rfl

/-- Unfolding characterization of `IsOrphan`. -/
@[simp, grind =]
theorem isOrphan_iff {C : LinearCode (ZMod 2) ι} {u : (ι → ZMod 2) ⧸ C} :
    IsOrphan C u ↔ ∀ v : (ι → ZMod 2) ⧸ C, ¬ IsChild C u v :=
  Iff.rfl

/-- Every nonzero coset `u ≠ 0` has the zero coset `0 = C` as a descendant. -/
theorem isDescendant_zero_of_ne_zero {C : LinearCode (ZMod 2) ι} {u : (ι → ZMod 2) ⧸ C}
    (hu : u ≠ 0) : IsDescendant C 0 u :=
  ⟨zero_cosetLE C u, hu.symm⟩

/-- If `cosetLT C u v`, then `u` has at least one parent `w` with `cosetLE C w v`. -/
theorem exists_isChild_of_cosetLT {C : LinearCode (ZMod 2) ι} {u v : (ι → ZMod 2) ⧸ C}
    (huv : cosetLT C u v) :
    ∃ w : (ι → ZMod 2) ⧸ C, IsChild C u w ∧ cosetLE C w v := by
  classical
  obtain ⟨x₁, hx₁⟩ := cosetLeaders_nonempty C u
  obtain ⟨x₂, hx₂, h12⟩ := exists_mem_cosetLeaders_wordSupportLE_of_cosetLE huv.1 hx₁
  have hlt : hammingNorm x₁ < hammingNorm x₂ := by
    rw [hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hx₁,
      hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hx₂]
    exact cosetWeight_lt_of_cosetLT huv
  have hne : x₂ - x₁ ≠ 0 := by
    have hsum := wordSupportLE_iff_hammingNorm_eq_add_sub.mp h12
    intro h0
    rw [h0, hammingNorm_zero] at hsum
    omega
  obtain ⟨i, hi⟩ : (Function.support (x₂ - x₁)).Nonempty :=
    Function.support_nonempty_iff.mpr hne
  have hisdiff : i ∈ Function.support x₂ \ Function.support x₁ := by
    rwa [← support_sub_eq_sdiff_of_wordSupportLE h12]
  let y : ι → ZMod 2 := x₁ + Pi.single i 1
  have h1y : wordSupportLE x₁ y := by
    intro j hj
    have hji : j ≠ i := fun h ↦ hisdiff.2 (h ▸ hj)
    simp [y, Function.mem_support, Pi.single_eq_of_ne hji, Function.mem_support.mp hj]
  have hy2 : wordSupportLE y x₂ := by
    intro j hj
    simp only [y, Function.mem_support, Pi.add_apply] at hj
    by_cases hji : j = i
    · subst hji
      exact hisdiff.1
    · rw [Pi.single_eq_of_ne hji, add_zero] at hj
      exact h12 hj
  have hy_leader : C.IsCosetLeader y := isCosetLeader_of_wordSupportLE hx₂.2 hy2
  let w : (ι → ZMod 2) ⧸ C := Submodule.Quotient.mk y
  have hy_mem : y ∈ cosetLeaders C w := ⟨rfl, hy_leader⟩
  have hwy : hammingNorm y = hammingNorm x₁ + 1 := by
    have hsum := wordSupportLE_iff_hammingNorm_eq_add_sub.mp h1y
    have hsub : y - x₁ = (Pi.single i 1 : ι → ZMod 2) := add_sub_cancel_left x₁ (Pi.single i 1)
    rw [hsub, hammingNorm_single_one_zmod_two] at hsum
    exact hsum
  have hww : cosetWeight C w = cosetWeight C u + 1 := by
    rw [← hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hy_mem,
      ← hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hx₁, hwy]
  refine ⟨w, ⟨⟨⟨x₁, hx₁, y, hy_mem, h1y⟩, fun heq ↦ ?_⟩, by omega⟩, ⟨y, hy_mem, x₂, hx₂, hy2⟩⟩
  have : cosetWeight C u = cosetWeight C w := congrArg (cosetWeight C) heq
  omega

/-- A coset `u` is an orphan (has no parents in $\Gamma(\mathcal{C})$) if and only if `u` is a
maximal element of the poset `(CosetPoset C, ≤)`. -/
theorem isOrphan_iff_isMax {C : LinearCode (ZMod 2) ι} {u : (ι → ZMod 2) ⧸ C} :
    IsOrphan C u ↔ IsMax (toCosetPoset C u) := by
  rw [IsOrphan, isMax_iff_forall_not_lt]
  constructor
  · intro h v huv
    obtain ⟨w, hchild, _⟩ := exists_isChild_of_cosetLT (v := v.ofCosetPoset) huv
    exact h w hchild
  · intro h v hchild
    exact h (toCosetPoset C v) hchild.1

/-- Every coset `u` whose weight equals the covering radius `coveringRadius C` is an orphan. -/
theorem isOrphan_of_cosetWeight_eq_coveringRadius {C : LinearCode (ZMod 2) ι}
    {u : (ι → ZMod 2) ⧸ C} (hu : cosetWeight C u = coveringRadius (C : Set (ι → ZMod 2))) :
    IsOrphan C u := by
  rw [isOrphan_iff_isMax, isMax_iff_forall_not_lt]
  intro v huv
  have hlt : cosetWeight C u < cosetWeight C v.ofCosetPoset := cosetWeight_lt_of_cosetLT huv
  have hle : cosetWeight C v.ofCosetPoset ≤ coveringRadius (C : Set (ι → ZMod 2)) :=
    cosetWeight_le_coveringRadius C v.ofCosetPoset
  omega

/-- Every binary linear code `C` admits at least one orphan `u` whose coset weight equals
`coveringRadius C`. -/
theorem exists_isOrphan_cosetWeight_eq_coveringRadius (C : LinearCode (ZMod 2) ι) :
    ∃ u : (ι → ZMod 2) ⧸ C,
      IsOrphan C u ∧ cosetWeight C u = coveringRadius (C : Set (ι → ZMod 2)) := by
  obtain ⟨u, hu⟩ := exists_cosetWeight_eq_coveringRadius C
  exact ⟨u, isOrphan_of_cosetWeight_eq_coveringRadius hu, hu⟩

end CoveringRadiusAndCosetGraph

end Papers.arxiv_2205_10574
