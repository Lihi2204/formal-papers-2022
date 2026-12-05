module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Braunstein, Louise Budzynski,
   Stefano Crotti, Federico Ricci-Tersenghi, "The closest vector problem and the
   zero-temperature p-spin landscape for lossy compression", arXiv:2207.00504 (v1),
   https://arxiv.org/abs/2207.00504, DOI: https://doi.org/10.1103/PhysRevE.106.054101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.TannerGraph.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.InformationTheory.Hamming

/-!
# Sparse Bases, Path-Connectedness, and 1-Reduction of Binary Linear Codes

This module formalizes two structural results from Braunstein–Budzynski–Crotti–Ricci-Tersenghi
(`arXiv:2207.00504v1`):

1. **Sparse bases and `k`-path connectedness (`sections/introduction.tex`, §1.2)**:
   For a binary linear code `C : TauCeti.LinearCode (ZMod 2) V` on a finite coordinate type `V`,
   `C` has a basis of maximum Hamming weight at most `k` (`basisWeight ≤ k`) iff every pair of
   codewords is joined by a path of codewords with consecutive Hamming steps at most `k`
   (`IsPathConnectedCode C k`), equivalently iff every codeword is joined to `0` by such a path
   (`IsZeroPathConnectedCode C k`). Both directions handle `dim = 0` (`C = ⊥`) and `k = 0`
   without special-casing. We also formalize the cluster-separation consequence: if `C ≠ ⊥` has
   minimum basis weight `k`, then `C` splits into a nonempty proper subset separated by Hamming
   distance at least `k` from the rest of `C`.

2. **Effect of `1`-reduction under even variable degrees (`sections/sparsebasis.tex`, App. C.5)**:
   If every variable node in a finite Tanner graph `G : CodingTheory.TannerGraph V F` has even
   degree, then the rows of `G.toBinaryMatrix` sum to `0` over `ZMod 2`, every row equals the sum
   of the remaining rows, and removing any single check node `a₀ : F` preserves both the row space
   `generatedBy` and the checked codebook `checkedBy` (`checkedBy_erase_eq_of_even_vnDegree` and
   `eraseCheck`).

## Main declarations

* `Papers.arxiv_2207_00504.basisWeight`: maximum Hamming weight of a family of binary vectors.
* `Papers.arxiv_2207_00504.IsPathConnectedCode`: `k`-step Hamming path connectedness of a binary
  linear code.
* `Papers.arxiv_2207_00504.IsZeroPathConnectedCode`: `0`-anchored `k`-step path connectedness.
* `Papers.arxiv_2207_00504.isPathConnectedCode_iff_zero`: equivalence between pairwise and
  `0`-anchored `k`-path connectedness.
* `Papers.arxiv_2207_00504.exists_basis_weight_le_iff_isPathConnectedCode`,
  `Papers.arxiv_2207_00504.exists_fin_basis_weight_le_iff_isPathConnectedCode`,
  `Papers.arxiv_2207_00504.exists_basis_hammingNorm_le_iff_isPathConnectedCode`: equivalence
  between possessing a basis of weight at most `k` and `k`-path connectedness.
* `Papers.arxiv_2207_00504.exists_separated_subset_of_minBasisWeight`: cluster separation at
  minimum basis weight.
* `Papers.arxiv_2207_00504.sum_rows_toBinaryMatrix_eq_zero_of_even_vnDegree`,
  `Papers.arxiv_2207_00504.checkedBy_erase_eq_of_even_vnDegree`,
  `Papers.arxiv_2207_00504.eraseCheck`: `1`-reduction invariance of the codebook under even
  variable-node degrees.

All proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2207_00504

open CodingTheory Finset Matrix TauCeti

/-! ### 1. Basis Weight and Path Connectedness -/

section BasisWeight

variable {V ι : Type*} [Fintype V] [Fintype ι]

/-- The maximum Hamming weight of a finite family of binary vectors `B : ι → V → ZMod 2`.
When `ι` is empty, `Finset.univ.sup` evaluates to `0`. -/
def basisWeight (B : ι → V → ZMod 2) : ℕ :=
  Finset.univ.sup fun i ↦ hammingNorm (B i)

/-- Definitional unfolding of `basisWeight`. -/
theorem basisWeight_def (B : ι → V → ZMod 2) :
    basisWeight B = Finset.univ.sup fun i ↦ hammingNorm (B i) := by
  rfl

/-- The basis weight of `B` is at most `k` iff every vector in `B` has Hamming weight at most
`k`. -/
@[simp, grind =]
theorem basisWeight_le_iff (B : ι → V → ZMod 2) (k : ℕ) :
    basisWeight B ≤ k ↔ ∀ i, hammingNorm (B i) ≤ k := by
  simp only [basisWeight_def, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]

/-- Every vector in `B` has Hamming weight at most `basisWeight B`. -/
theorem hammingNorm_le_basisWeight (B : ι → V → ZMod 2) (i : ι) :
    hammingNorm (B i) ≤ basisWeight B := by
  rw [basisWeight_def]
  exact Finset.le_sup (f := fun j ↦ hammingNorm (B j)) (Finset.mem_univ i)

/-- An empty family of binary vectors has basis weight `0`. -/
@[simp]
theorem basisWeight_eq_zero_of_isEmpty [IsEmpty ι] (B : ι → V → ZMod 2) :
    basisWeight B = 0 := by
  rw [basisWeight_def]
  simp

/-- A family of binary vectors has basis weight `0` iff all of its vectors vanish. -/
@[simp, grind =]
theorem basisWeight_eq_zero_iff (B : ι → V → ZMod 2) :
    basisWeight B = 0 ↔ ∀ i, B i = 0 := by
  rw [← Nat.le_zero, basisWeight_le_iff]
  simp [hammingNorm_eq_zero]

/-- Reindexing a family of binary vectors along an equivalence preserves its basis weight. -/
@[simp]
theorem basisWeight_comp_equiv {κ : Type*} [Fintype κ] (B : ι → V → ZMod 2) (e : κ ≃ ι) :
    basisWeight (B ∘ e) = basisWeight B := by
  refine le_antisymm ?_ ?_
  · rw [basisWeight_le_iff]
    intro j
    exact hammingNorm_le_basisWeight B (e j)
  · rw [basisWeight_le_iff]
    intro i
    simpa [Function.comp_apply, e.apply_symm_apply] using
      hammingNorm_le_basisWeight (B ∘ e) (e.symm i)

end BasisWeight

section PathConnected

variable {V : Type*} [Fintype V]

/-- A binary linear code `C` is `k`-path-connected if any two codewords `u, v ∈ C` are joined
by a finite sequence of codewords whose consecutive Hamming distances are at most `k`. -/
def IsPathConnectedCode (C : LinearCode (ZMod 2) V) (k : ℕ) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, ∃ (r : ℕ) (seq : Fin (r + 1) → V → ZMod 2),
    seq 0 = u ∧ seq (Fin.last r) = v ∧ (∀ j, seq j ∈ C) ∧
      ∀ j : Fin r, hammingDist (seq j.castSucc) (seq j.succ) ≤ k

/-- Definitional unfolding of `IsPathConnectedCode`. -/
theorem isPathConnectedCode_def (C : LinearCode (ZMod 2) V) (k : ℕ) :
    IsPathConnectedCode C k ↔
      ∀ u ∈ C, ∀ v ∈ C, ∃ (r : ℕ) (seq : Fin (r + 1) → V → ZMod 2),
        seq 0 = u ∧ seq (Fin.last r) = v ∧ (∀ j, seq j ∈ C) ∧
          ∀ j : Fin r, hammingDist (seq j.castSucc) (seq j.succ) ≤ k := by
  rfl

/-- A binary linear code `C` is `0`-anchored `k`-path-connected if every codeword `v ∈ C` is
joined to `0` by a finite sequence of codewords with consecutive Hamming steps at most `k`. -/
def IsZeroPathConnectedCode (C : LinearCode (ZMod 2) V) (k : ℕ) : Prop :=
  ∀ v ∈ C, ∃ (r : ℕ) (seq : Fin (r + 1) → V → ZMod 2),
    seq 0 = 0 ∧ seq (Fin.last r) = v ∧ (∀ j, seq j ∈ C) ∧
      ∀ j : Fin r, hammingDist (seq j.castSucc) (seq j.succ) ≤ k

/-- Definitional unfolding of `IsZeroPathConnectedCode`. -/
theorem isZeroPathConnectedCode_def (C : LinearCode (ZMod 2) V) (k : ℕ) :
    IsZeroPathConnectedCode C k ↔
      ∀ v ∈ C, ∃ (r : ℕ) (seq : Fin (r + 1) → V → ZMod 2),
        seq 0 = 0 ∧ seq (Fin.last r) = v ∧ (∀ j, seq j ∈ C) ∧
          ∀ j : Fin r, hammingDist (seq j.castSucc) (seq j.succ) ≤ k := by
  rfl

/-- Monotonicity of `IsPathConnectedCode` in the step bound `k`. -/
theorem IsPathConnectedCode.mono {C : LinearCode (ZMod 2) V} {k k' : ℕ} (hk : k ≤ k')
    (h : IsPathConnectedCode C k) : IsPathConnectedCode C k' := by
  rw [isPathConnectedCode_def] at h ⊢
  intro u hu v hv
  obtain ⟨r, seq, h0, hl, hmem, hstep⟩ := h u hu v hv
  exact ⟨r, seq, h0, hl, hmem, fun j ↦ (hstep j).trans hk⟩

/-- Monotonicity of `IsZeroPathConnectedCode` in the step bound `k`. -/
theorem IsZeroPathConnectedCode.mono {C : LinearCode (ZMod 2) V} {k k' : ℕ} (hk : k ≤ k')
    (h : IsZeroPathConnectedCode C k) : IsZeroPathConnectedCode C k' := by
  rw [isZeroPathConnectedCode_def] at h ⊢
  intro v hv
  obtain ⟨r, seq, h0, hl, hmem, hstep⟩ := h v hv
  exact ⟨r, seq, h0, hl, hmem, fun j ↦ (hstep j).trans hk⟩

/-- The trivial code `⊥` is `k`-path-connected for every `k`. -/
@[simp]
theorem isPathConnectedCode_bot (k : ℕ) :
    IsPathConnectedCode (⊥ : LinearCode (ZMod 2) V) k := by
  rw [isPathConnectedCode_def]
  intro u hu v hv
  rw [Submodule.mem_bot] at hu hv
  subst hu hv
  refine ⟨0, fun _ ↦ 0, rfl, rfl, fun _ ↦ Submodule.zero_mem ⊥, fun j ↦ Fin.elim0 j⟩

/-- The trivial code `⊥` is `0`-anchored `k`-path-connected for every `k`. -/
@[simp]
theorem isZeroPathConnectedCode_bot (k : ℕ) :
    IsZeroPathConnectedCode (⊥ : LinearCode (ZMod 2) V) k := by
  rw [isZeroPathConnectedCode_def]
  intro v hv
  rw [Submodule.mem_bot] at hv
  subst hv
  refine ⟨0, fun _ ↦ 0, rfl, rfl, fun _ ↦ Submodule.zero_mem ⊥, fun j ↦ Fin.elim0 j⟩

private theorem hammingDist_add_left (u x y : V → ZMod 2) :
    hammingDist (u + x) (u + y) = hammingDist x y := by
  simp only [hammingDist_eq_hammingNorm]
  have h : -(u + x) + (u + y) = -x + y := by
    ext i
    simp only [Pi.add_apply, Pi.neg_apply]
    abel
  rw [h]

/-- A binary linear code is `k`-path-connected iff every codeword is connected to `0` by steps
of Hamming distance at most `k`. -/
theorem isPathConnectedCode_iff_zero (C : LinearCode (ZMod 2) V) (k : ℕ) :
    IsPathConnectedCode C k ↔ IsZeroPathConnectedCode C k := by
  rw [isPathConnectedCode_def, isZeroPathConnectedCode_def]
  constructor
  · intro h v hv
    exact h 0 C.zero_mem v hv
  · intro h u hu v hv
    obtain ⟨r, seq, h0, hl, hmem, hstep⟩ := h (v - u) (C.sub_mem hv hu)
    refine ⟨r, fun j ↦ u + seq j, ?_, ?_, fun j ↦ C.add_mem hu (hmem j), fun j ↦ ?_⟩
    · simp [h0]
    · simp [hl]
    · rw [hammingDist_add_left]
      exact hstep j

/-- Every binary linear code on `V` is `(Fintype.card V)`-path-connected. -/
theorem isPathConnectedCode_card (C : LinearCode (ZMod 2) V) :
    IsPathConnectedCode C (Fintype.card V) := by
  rw [isPathConnectedCode_def]
  intro u hu v hv
  refine ⟨1, ![u, v], rfl, rfl, ?_, fun _ ↦ hammingDist_le_card_fintype⟩
  intro j
  fin_cases j <;> assumption

private theorem sum_fin_succ_sub_castSucc {M : Type*} [AddCommGroup M] :
    ∀ (r : ℕ) (seq : Fin (r + 1) → M),
      ∑ j : Fin r, (seq j.succ - seq j.castSucc) = seq (Fin.last r) - seq 0
  | 0, seq => by simp
  | r + 1, seq => by
    rw [Fin.sum_univ_castSucc]
    have hstep : ∀ j : Fin r, j.castSucc.succ = j.succ.castSucc := fun j ↦ by
      ext
      simp
    have hsum :
        (∑ j : Fin r, (seq j.castSucc.succ - seq j.castSucc.castSucc)) =
          ∑ j : Fin r, (seq j.succ.castSucc - seq j.castSucc.castSucc) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hstep j]
    rw [hsum, sum_fin_succ_sub_castSucc r (fun j ↦ seq j.castSucc)]
    have h0 : (0 : Fin (r + 1)).castSucc = (0 : Fin (r + 2)) := rfl
    have hlast : (Fin.last r).succ = Fin.last (r + 1) := rfl
    rw [h0, hlast]
    abel

private theorem sum_zmod_two_smul_eq_sum_filter {V' ι : Type*} [Fintype ι]
    (c : ι → ZMod 2) (w : ι → V' → ZMod 2) :
    ∑ i : ι, c i • w i = ∑ i ∈ Finset.univ.filter (fun i ↦ c i = 1), w i := by
  classical
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : c i = 0 ∨ c i = 1 := by
    generalize c i = x
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hc with h | h <;> simp [h]

private theorem isPathConnectedCode_of_basis {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) V} {k : ℕ} (b : Module.Basis ι (ZMod 2) C)
    (hb : basisWeight (fun i ↦ (b i : V → ZMod 2)) ≤ k) :
    IsPathConnectedCode C k := by
  classical
  rw [isPathConnectedCode_def]
  intro u hu v hv
  let d : C := ⟨v - u, C.sub_mem hv hu⟩
  let S : Finset ι := Finset.univ.filter fun i ↦ b.repr d i = 1
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let w : Fin S.card → V → ZMod 2 := fun t ↦ (b (e t).1 : V → ZMod 2)
  let seq : Fin (S.card + 1) → V → ZMod 2 :=
    fun j ↦ u + ∑ t : Fin S.card, if (t : ℕ) < (j : ℕ) then w t else 0
  have hsum_w : ∑ t : Fin S.card, w t = v - u := by
    calc
      ∑ t : Fin S.card, w t
          = ∑ s : S, (b s.1 : V → ZMod 2) := Fintype.sum_equiv e _ (fun s ↦ (b s.1 : V → ZMod 2))
              fun _ ↦ rfl
      _ = ∑ i ∈ S, (b i : V → ZMod 2) := Finset.sum_coe_sort S fun i ↦ (b i : V → ZMod 2)
      _ = ∑ i : ι, b.repr d i • (b i : V → ZMod 2) :=
            (sum_zmod_two_smul_eq_sum_filter (fun i ↦ b.repr d i)
              (fun i ↦ (b i : V → ZMod 2))).symm
      _ = ((∑ i : ι, b.repr d i • b i : C) : V → ZMod 2) := by
            simp only [Submodule.coe_sum, SetLike.val_smul]
      _ = (d : V → ZMod 2) := by rw [b.sum_repr d]
      _ = v - u := rfl
  refine ⟨S.card, seq, ?_, ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · simp [seq]
  · have hlt : ∀ t : Fin S.card, (t : ℕ) < (Fin.last S.card : ℕ) := fun t ↦ t.isLt
    simp only [seq, hlt, ↓reduceIte, hsum_w, add_sub_cancel]
  · refine C.add_mem hu (C.sum_mem fun t _ ↦ ?_)
    split_ifs
    · exact (b (e t).1).2
    · exact C.zero_mem
  · have hdiff : seq j.succ - seq j.castSucc = w j := by
      dsimp only [seq]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single j]
      · simp
      · intro t _ htj
        by_cases ht : t < j
        · have hle : t ≤ j := le_of_lt ht
          simp [ht, hle]
        · have hle : ¬ t ≤ j := fun h ↦ ht (lt_of_le_of_ne h htj)
          simp [ht, hle]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [TauCeti.hammingDist_eq_hammingNorm_sub', hdiff]
    exact (basisWeight_le_iff _ k).mp hb (e j).1

private theorem span_weight_le_eq_top_of_isZeroPathConnectedCode
    {C : LinearCode (ZMod 2) V} {k : ℕ} (h : IsZeroPathConnectedCode C k) :
    ⊤ ≤ Submodule.span (ZMod 2) {w : C | hammingNorm (w : V → ZMod 2) ≤ k} := by
  rw [isZeroPathConnectedCode_def] at h
  intro v _
  obtain ⟨r, seq, h0, hl, hmem, hstep⟩ := h (v : V → ZMod 2) v.2
  let δ : Fin r → C := fun j ↦ ⟨seq j.succ - seq j.castSucc, C.sub_mem (hmem j.succ)
    (hmem j.castSucc)⟩
  have hv_eq : v = ∑ j : Fin r, δ j := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, δ]
    rw [sum_fin_succ_sub_castSucc r seq, h0, hl, sub_zero]
  rw [hv_eq]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span ?_
  change hammingNorm ((δ j : C) : V → ZMod 2) ≤ k
  dsimp only [δ]
  rw [← TauCeti.hammingDist_eq_hammingNorm_sub']
  exact hstep j

private theorem exists_fin_basis_weight_le_of_isZeroPathConnectedCode
    {C : LinearCode (ZMod 2) V} {k : ℕ} (h : IsZeroPathConnectedCode C k) :
    ∃ b : Module.Basis (Fin (Module.finrank (ZMod 2) C)) (ZMod 2) C,
      basisWeight (fun i ↦ (b i : V → ZMod 2)) ≤ k := by
  classical
  let S : Set C := {w : C | hammingNorm (w : V → ZMod 2) ≤ k}
  have hspan : ⊤ ≤ Submodule.span (ZMod 2) S :=
    span_weight_le_eq_top_of_isZeroPathConnectedCode h
  let b₀ := Module.Basis.ofSpan hspan
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype ((linearIndepOn_empty (ZMod 2) (@id C)).extend (Set.empty_subset S)) :=
    Subtype.fintype _
  have hcard :
      Fintype.card ((linearIndepOn_empty (ZMod 2) (@id C)).extend (Set.empty_subset S)) =
        Module.finrank (ZMod 2) C :=
    (Module.finrank_eq_card_basis b₀).symm
  let e : ((linearIndepOn_empty (ZMod 2) (@id C)).extend (Set.empty_subset S)) ≃
      Fin (Module.finrank (ZMod 2) C) :=
    Fintype.equivFinOfCardEq hcard
  refine ⟨b₀.reindex e, ?_⟩
  rw [basisWeight_le_iff]
  intro i
  have hmem : b₀ (e.symm i) ∈ Set.range b₀ := Set.mem_range_self (e.symm i)
  have hmemS : b₀ (e.symm i) ∈ S := Module.Basis.ofSpan_subset hspan hmem
  rw [Module.Basis.reindex_apply]
  exact hmemS

/-- A binary linear code `C` admits a basis of length `finrank C` with basis weight at most `k`
iff `C` is `k`-path-connected. -/
theorem exists_fin_basis_weight_le_iff_isPathConnectedCode
    (C : LinearCode (ZMod 2) V) (k : ℕ) :
    (∃ b : Module.Basis (Fin (Module.finrank (ZMod 2) C)) (ZMod 2) C,
      basisWeight (fun i ↦ (b i : V → ZMod 2)) ≤ k) ↔ IsPathConnectedCode C k := by
  constructor
  · rintro ⟨b, hb⟩
    exact isPathConnectedCode_of_basis b hb
  · intro h
    exact exists_fin_basis_weight_le_of_isZeroPathConnectedCode
      ((isPathConnectedCode_iff_zero C k).mp h)

/-- A binary linear code `C` admits a finite basis with basis weight at most `k` iff `C` is
`k`-path-connected. -/
theorem exists_basis_weight_le_iff_isPathConnectedCode
    (C : LinearCode (ZMod 2) V) (k : ℕ) :
    (∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι (ZMod 2) C),
      basisWeight (fun i ↦ (b i : V → ZMod 2)) ≤ k) ↔ IsPathConnectedCode C k := by
  constructor
  · rintro ⟨ι, _, b, hb⟩
    exact isPathConnectedCode_of_basis b hb
  · intro h
    obtain ⟨b, hb⟩ := (exists_fin_basis_weight_le_iff_isPathConnectedCode C k).mpr h
    exact ⟨Fin (Module.finrank (ZMod 2) C), inferInstance, b, hb⟩

/-- Elementwise Hamming-weight formulation of `exists_basis_weight_le_iff_isPathConnectedCode`. -/
theorem exists_basis_hammingNorm_le_iff_isPathConnectedCode
    (C : LinearCode (ZMod 2) V) (k : ℕ) :
    (∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι (ZMod 2) C),
      ∀ i, hammingNorm (b i : V → ZMod 2) ≤ k) ↔ IsPathConnectedCode C k := by
  simp_rw [← basisWeight_le_iff]
  exact exists_basis_weight_le_iff_isPathConnectedCode C k

/-- A zero-dimensional binary linear code is `k`-path-connected for every `k : ℕ` (including
`k = 0`). -/
theorem isPathConnectedCode_of_finrank_eq_zero {C : LinearCode (ZMod 2) V}
    (hdim : Module.finrank (ZMod 2) C = 0) (k : ℕ) :
    IsPathConnectedCode C k := by
  have hbot : C = ⊥ := Submodule.finrank_eq_zero.mp hdim
  subst hbot
  exact isPathConnectedCode_bot k

/-- Every finite basis of a nontrivial binary linear code has strictly positive basis weight. -/
theorem basisWeight_pos_of_ne_bot {ι : Type*} [Fintype ι] {C : LinearCode (ZMod 2) V}
    (hC : C ≠ ⊥) (b : Module.Basis ι (ZMod 2) C) :
    0 < basisWeight (fun i ↦ (b i : V → ZMod 2)) := by
  by_contra hle
  rw [not_lt, Nat.le_zero, basisWeight_eq_zero_iff] at hle
  have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  have hdim : 0 < Module.finrank (ZMod 2) C := Module.finrank_pos
  rw [Module.finrank_eq_card_basis b, Fintype.card_pos_iff] at hdim
  obtain ⟨i⟩ := hdim
  have hbi : (b i : V → ZMod 2) = 0 := hle i
  have hzero : b i = 0 := Subtype.ext hbi
  exact b.ne_zero i hzero

/-- If `C` is `k`-path-connected and not `(k - 1)`-path-connected, then `C` admits a nonempty
proper subset separated from its complement in `C` by Hamming distance at least `k`, with at least
one pair across the boundary at exact distance `k`. -/
theorem exists_separated_subset_of_not_isPathConnectedCode {C : LinearCode (ZMod 2) V} {k : ℕ}
    (hnot : ¬ IsPathConnectedCode C (k - 1)) (hconn : IsPathConnectedCode C k) :
    ∃ A : Set (V → ZMod 2),
      A ⊆ (C : Set (V → ZMod 2)) ∧ A.Nonempty ∧ (∃ w ∈ C, w ∉ A) ∧
        (∀ u ∈ A, ∀ w ∈ C, w ∉ A → k ≤ hammingDist u w) ∧
        (∃ u ∈ A, ∃ w ∈ C, w ∉ A ∧ hammingDist u w = k) := by
  let A : Set (V → ZMod 2) :=
    {u | u ∈ C ∧ ∃ (r : ℕ) (seq : Fin (r + 1) → V → ZMod 2),
      seq 0 = 0 ∧ seq (Fin.last r) = u ∧ (∀ j, seq j ∈ C) ∧
        ∀ j : Fin r, hammingDist (seq j.castSucc) (seq j.succ) ≤ k - 1}
  have hA_sub : A ⊆ (C : Set (V → ZMod 2)) := fun _ hu ↦ hu.1
  have h0_mem : (0 : V → ZMod 2) ∈ A :=
    ⟨C.zero_mem, 0, fun _ ↦ 0, rfl, rfl, fun _ ↦ C.zero_mem, fun j ↦ Fin.elim0 j⟩
  have hnot0 : ¬ IsZeroPathConnectedCode C (k - 1) := by
    rwa [← isPathConnectedCode_iff_zero]
  rw [isZeroPathConnectedCode_def] at hnot0
  push Not at hnot0
  obtain ⟨w₀, hw₀C, hw₀not⟩ := hnot0
  have hw₀notA : w₀ ∉ A := by
    rintro ⟨_, r, seq, h0, hl, hmem, hstep⟩
    obtain ⟨j, hj⟩ := hw₀not r seq h0 hl hmem
    exact absurd (hstep j) (not_le.mpr hj)
  have hsep : ∀ u ∈ A, ∀ w ∈ C, w ∉ A → k ≤ hammingDist u w := by
    intro u hu w hwC hwnotA
    by_contra hlt
    rw [not_le] at hlt
    have hle : hammingDist u w ≤ k - 1 := Nat.le_pred_of_lt hlt
    obtain ⟨_, r, seq, h0, hl, hmem, hstep⟩ := hu
    let seq' : Fin (r + 2) → V → ZMod 2 :=
      fun j ↦ if hj : (j : ℕ) < r + 1 then seq ⟨j, hj⟩ else w
    have hmem' : ∀ j : Fin (r + 2), seq' j ∈ C := fun j ↦ by
      dsimp only [seq']
      split_ifs
      · exact hmem _
      · exact hwC
    have h0' : seq' 0 = 0 := by
      simp [seq', h0]
    have hl' : seq' (Fin.last (r + 1)) = w := by
      simp [seq']
    have hstep' : ∀ j : Fin (r + 1), hammingDist (seq' j.castSucc) (seq' j.succ) ≤ k - 1 := by
      intro j
      by_cases hj : (j : ℕ) < r
      · have hj1 : (j.castSucc : ℕ) < r + 1 := Nat.lt_trans hj (Nat.lt_succ_self r)
        have hj2 : (j.succ : ℕ) < r + 1 := Nat.succ_lt_succ hj
        have hcast : (⟨(j.castSucc : ℕ), hj1⟩ : Fin (r + 1)) = (⟨j, hj⟩ : Fin r).castSucc := rfl
        have hsucc : (⟨(j.succ : ℕ), hj2⟩ : Fin (r + 1)) = (⟨j, hj⟩ : Fin r).succ := rfl
        simp only [seq', hj1, ↓reduceDIte, hj2, hcast, hsucc]
        exact hstep ⟨j, hj⟩
      · have hjeq : (j : ℕ) = r := Nat.le_antisymm (Nat.lt_succ_iff.mp j.isLt) (not_lt.mp hj)
        have hj1 : (j.castSucc : ℕ) < r + 1 := by simp [hjeq]
        have hj2 : ¬ (j.succ : ℕ) < r + 1 := by simp [hjeq]
        have hcast : (⟨(j.castSucc : ℕ), hj1⟩ : Fin (r + 1)) = Fin.last r := by
          ext
          simpa using hjeq
        simp only [seq', hj1, ↓reduceDIte, hj2, hcast, hl]
        exact hle
    exact hwnotA ⟨hwC, r + 1, seq', h0', hl', hmem', hstep'⟩
  have hconn0 : IsZeroPathConnectedCode C k := (isPathConnectedCode_iff_zero C k).mp hconn
  rw [isZeroPathConnectedCode_def] at hconn0
  obtain ⟨r, seq, h0, hl, hmem, hstep⟩ := hconn0 w₀ hw₀C
  have hex : ∃ m : ℕ, ∃ hm : m < r + 1, seq ⟨m, hm⟩ ∉ A := by
    refine ⟨r, Nat.lt_succ_self r, ?_⟩
    change seq (Fin.last r) ∉ A
    rwa [hl]
  classical
  let m := Nat.find hex
  have hm_spec : ∃ hm : m < r + 1, seq ⟨m, hm⟩ ∉ A := Nat.find_spec hex
  obtain ⟨hm, hm_notA⟩ := hm_spec
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm0
    have hmem0 : seq ⟨0, Nat.succ_pos r⟩ ∈ A := by simpa [← h0] using h0_mem
    have hnot0' : seq ⟨0, Nat.succ_pos r⟩ ∉ A := by simpa [hm_zero] using hm_notA
    exact hnot0' hmem0
  let j : Fin r := ⟨m - 1, by omega⟩
  have hj_lt_m : j.1 < m := Nat.sub_lt hm_pos Nat.one_pos
  have hj_memA : seq j.castSucc ∈ A := by
    by_contra hnotj
    have hle := Nat.find_min' hex ⟨Nat.lt_succ_of_lt j.isLt, hnotj⟩
    omega
  have hjsucc_eq : j.succ = ⟨m, hm⟩ := by
    ext
    dsimp [j]
    omega
  have hjsucc_notA : seq j.succ ∉ A := by
    rw [hjsucc_eq]
    exact hm_notA
  have hdist_ge : k ≤ hammingDist (seq j.castSucc) (seq j.succ) :=
    hsep _ hj_memA _ (hmem j.succ) hjsucc_notA
  have hdist_eq : hammingDist (seq j.castSucc) (seq j.succ) = k :=
    le_antisymm (hstep j) hdist_ge
  exact ⟨A, hA_sub, ⟨0, h0_mem⟩, ⟨w₀, hw₀C, hw₀notA⟩, hsep,
    ⟨seq j.castSucc, hj_memA, seq j.succ, hmem j.succ, hjsucc_notA, hdist_eq⟩⟩

/-- If `C ≠ ⊥` has a basis of minimum weight `k`, then `0 < k` and `C` admits a nonempty proper
subset separated from its complement in `C` by Hamming distance at least `k`, with a boundary pair
at exact distance `k`. -/
theorem exists_separated_subset_of_minBasisWeight {C : LinearCode (ZMod 2) V} {k : ℕ}
    (hC : C ≠ ⊥) (b : Module.Basis (Fin (Module.finrank (ZMod 2) C)) (ZMod 2) C)
    (hb : basisWeight (fun i ↦ (b i : V → ZMod 2)) = k)
    (hmin : ∀ (ι : Type) [Fintype ι] (b' : Module.Basis ι (ZMod 2) C),
      k ≤ basisWeight (fun i ↦ (b' i : V → ZMod 2))) :
    0 < k ∧
      ∃ A : Set (V → ZMod 2),
        A ⊆ (C : Set (V → ZMod 2)) ∧ A.Nonempty ∧ (∃ w ∈ C, w ∉ A) ∧
          (∀ u ∈ A, ∀ w ∈ C, w ∉ A → k ≤ hammingDist u w) ∧
          (∃ u ∈ A, ∃ w ∈ C, w ∉ A ∧ hammingDist u w = k) := by
  have hk_pos : 0 < k := by
    rw [← hb]
    exact basisWeight_pos_of_ne_bot hC b
  have hconn : IsPathConnectedCode C k :=
    (exists_fin_basis_weight_le_iff_isPathConnectedCode C k).mp ⟨b, hb.le⟩
  have hnot : ¬ IsPathConnectedCode C (k - 1) := by
    intro hconn'
    obtain ⟨ι, _, b', hb'⟩ :=
      (exists_basis_weight_le_iff_isPathConnectedCode C (k - 1)).mpr hconn'
    have hle := hmin ι b'
    omega
  exact ⟨hk_pos, exists_separated_subset_of_not_isPathConnectedCode hnot hconn⟩

end PathConnected

/-! ### 2. 1-Reduction of Even-Degree Tanner Graphs -/

section OneReduction

variable {V F : Type*} [Fintype V] [Fintype F]

/-- If every variable node in `G` has even degree, then the rows of `G.toBinaryMatrix` sum to
`0` over `ZMod 2`. -/
theorem sum_rows_toBinaryMatrix_eq_zero_of_even_vnDegree
    (G : TannerGraph V F) (heven : ∀ v : V, Even (G.vnDegree v)) :
    ∑ a : F, G.toBinaryMatrix a = 0 := by
  let R : F → V → ZMod 2 := fun a ↦ G.toBinaryMatrix a
  change ∑ a : F, R a = 0
  ext v
  simp only [Pi.zero_apply]
  rw [Finset.sum_apply]
  have hboole :
      (∑ a : F, R a v) = ((G.vnDegree v : ℕ) : ZMod 2) := by
    simp only [R, TannerGraph.toBinaryMatrix_apply]
    rw [Finset.sum_boole, G.vnDegree_def, G.checkNeighbors_def]
  rw [hboole]
  obtain ⟨m, hm⟩ := heven v
  have hm' : G.vnDegree v = 2 * m := by omega
  rw [hm', Nat.cast_mul]
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]

/-- If every variable node in `G` has even degree, then any check row `a₀` of `G.toBinaryMatrix`
equals the sum of all remaining check rows over `ZMod 2`. -/
theorem row_toBinaryMatrix_eq_sum_erase_of_even_vnDegree [DecidableEq F]
    (G : TannerGraph V F) (heven : ∀ v : V, Even (G.vnDegree v)) (a₀ : F) :
    G.toBinaryMatrix a₀ = ∑ a : {a : F // a ≠ a₀}, G.toBinaryMatrix a.1 := by
  have hsum := sum_rows_toBinaryMatrix_eq_zero_of_even_vnDegree G heven
  let R : F → V → ZMod 2 := fun a ↦ G.toBinaryMatrix a
  have hsum' : R a₀ + ∑ a ∈ Finset.univ.erase a₀, R a = 0 := by
    change G.toBinaryMatrix a₀ + ∑ a ∈ Finset.univ.erase a₀, G.toBinaryMatrix a = 0
    rw [Finset.add_sum_erase Finset.univ G.toBinaryMatrix (Finset.mem_univ a₀)]
    exact hsum
  have herase :
      (∑ a ∈ Finset.univ.erase a₀, R a) = ∑ a : {a : F // a ≠ a₀}, R a.1 := by
    have hfilt : Finset.univ.erase a₀ = Finset.univ.filter (fun a : F ↦ a ≠ a₀) := by
      ext a
      simp [and_comm]
    rw [hfilt, ← Finset.sum_coe_sort (Finset.univ.filter (fun a : F ↦ a ≠ a₀))]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun a ↦ by simp) _ _ fun _ ↦ rfl
  rw [herase] at hsum'
  ext v
  have hv := congrFun hsum' v
  simp only [Pi.add_apply, Pi.zero_apply] at hv
  have hneg := eq_neg_of_add_eq_zero_left hv
  change R a₀ v = (∑ a : {a : F // a ≠ a₀}, R a.1) v
  rw [hneg]
  generalize (∑ a : {a : F // a ≠ a₀}, R a.1) v = x
  fin_cases x <;> rfl

/-- If every variable node in `G` has even degree, deleting any single check row `a₀` from
`G.toBinaryMatrix` preserves the generated row space. -/
theorem generatedBy_erase_eq_of_even_vnDegree [DecidableEq F]
    (G : TannerGraph V F) (heven : ∀ v : V, Even (G.vnDegree v)) (a₀ : F) :
    (G.toBinaryMatrix.submatrix (Subtype.val : {a : F // a ≠ a₀} → F) id).generatedBy =
      G.toBinaryMatrix.generatedBy := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.generatedBy_le_iff]
    intro a
    exact G.toBinaryMatrix.row_mem_generatedBy a.1
  · rw [Matrix.generatedBy_le_iff]
    intro a
    by_cases ha : a = a₀
    · subst ha
      have hrow :
          G.toBinaryMatrix.row a =
            ∑ b : {b : F // b ≠ a},
              (G.toBinaryMatrix.submatrix (Subtype.val : {b : F // b ≠ a} → F) id).row b :=
        row_toBinaryMatrix_eq_sum_erase_of_even_vnDegree G heven a
      rw [hrow]
      exact Submodule.sum_mem _ fun b _ ↦ Matrix.row_mem_generatedBy _ b
    · exact Matrix.row_mem_generatedBy
        (G.toBinaryMatrix.submatrix (Subtype.val : {b : F // b ≠ a₀} → F) id) ⟨a, ha⟩

/-- If every variable node in `G` has even degree, deleting any single check row `a₀` from
`G.toBinaryMatrix` leaves the checked codebook `checkedBy` unchanged. -/
theorem checkedBy_erase_eq_of_even_vnDegree
    (G : TannerGraph V F) (heven : ∀ v : V, Even (G.vnDegree v)) (a₀ : F) :
    (G.toBinaryMatrix.submatrix (Subtype.val : {a : F // a ≠ a₀} → F) id).checkedBy =
      G.toBinaryMatrix.checkedBy := by
  classical
  exact Matrix.checkedBy_eq_of_generatedBy_eq
    (generatedBy_erase_eq_of_even_vnDegree G heven a₀)

/-- Delete check node `a₀` from the Tanner graph `G`, preserving incidences on the remaining
check nodes `{a : F // a ≠ a₀}`. -/
def eraseCheck (G : TannerGraph V F) [DecidableEq F] (a₀ : F) :
    TannerGraph V {a : F // a ≠ a₀} where
  adj v a := G.adj v a.1
  decAdj v a := G.decAdj v a.1

/-- Definitional unfolding of `eraseCheck`. -/
theorem eraseCheck_def (G : TannerGraph V F) [DecidableEq F] (a₀ : F) :
    (eraseCheck G a₀).adj = fun v a ↦ G.adj v a.1 := by
  rfl

/-- Variable node `v` is adjacent to check node `a` in `eraseCheck G a₀` iff `G.adj v a.1`. -/
@[simp, grind =]
theorem eraseCheck_adj (G : TannerGraph V F) [DecidableEq F] (a₀ : F)
    (v : V) (a : {a : F // a ≠ a₀}) :
    (eraseCheck G a₀).adj v a ↔ G.adj v a.1 := by
  rw [eraseCheck_def]

/-- The binary parity-check matrix of `eraseCheck G a₀` is the submatrix of `G.toBinaryMatrix`
with row `a₀` removed. -/
@[simp, grind =]
theorem toBinaryMatrix_eraseCheck (G : TannerGraph V F) [DecidableEq F] (a₀ : F) :
    (eraseCheck G a₀).toBinaryMatrix = G.toBinaryMatrix.submatrix Subtype.val id := by
  ext a v
  simp [TannerGraph.toBinaryMatrix_apply]

/-- Variable neighbors of a remaining check node `a` are unchanged by `eraseCheck`. -/
@[simp]
theorem vnNeighbors_eraseCheck (G : TannerGraph V F) [DecidableEq F] (a₀ : F)
    (a : {a : F // a ≠ a₀}) :
    (eraseCheck G a₀).vnNeighbors a = G.vnNeighbors a.1 := by
  ext v
  simp

/-- Check degrees of remaining check nodes are unchanged by `eraseCheck`. -/
@[simp]
theorem checkDegree_eraseCheck (G : TannerGraph V F) [DecidableEq F] (a₀ : F)
    (a : {a : F // a ≠ a₀}) :
    (eraseCheck G a₀).checkDegree a = G.checkDegree a.1 := by
  simp [TannerGraph.checkDegree_def]

/-- Removing check node `a₀` reduces the degree of each neighbor of `a₀` by `1` and preserves all
other variable degrees. -/
theorem vnDegree_eraseCheck (G : TannerGraph V F) [DecidableEq F] (a₀ : F) (v : V) :
    (eraseCheck G a₀).vnDegree v =
      if G.adj v a₀ then G.vnDegree v - 1 else G.vnDegree v := by
  rw [TannerGraph.vnDegree_def, TannerGraph.vnDegree_def]
  have hcard :
      ((eraseCheck G a₀).checkNeighbors v).card = ((G.checkNeighbors v).erase a₀).card := by
    refine Finset.card_bij (fun a _ ↦ a.1) ?_ ?_ ?_
    · intro a ha
      rw [TannerGraph.mem_checkNeighbors, eraseCheck_adj] at ha
      exact Finset.mem_erase.mpr ⟨a.2, (G.mem_checkNeighbors v a.1).mpr ha⟩
    · intro a₁ _ a₂ _ h
      exact Subtype.ext h
    · intro b hb
      obtain ⟨hbne, hbmem⟩ := Finset.mem_erase.mp hb
      exact ⟨⟨b, hbne⟩, (eraseCheck G a₀).mem_checkNeighbors v ⟨b, hbne⟩ |>.mpr
        ((G.mem_checkNeighbors v b).mp hbmem), rfl⟩
  rw [hcard]
  by_cases hadj : G.adj v a₀
  · simp [hadj, Finset.card_erase_of_mem]
  · simp [hadj]

/-- Removing any single check node `a₀` from an even-variable-degree Tanner graph preserves its
checked binary linear code. -/
theorem checkedBy_eraseCheck_eq_of_even_vnDegree (G : TannerGraph V F) [DecidableEq F]
    (heven : ∀ v : V, Even (G.vnDegree v)) (a₀ : F) :
    (eraseCheck G a₀).toBinaryMatrix.checkedBy = G.toBinaryMatrix.checkedBy := by
  rw [toBinaryMatrix_eraseCheck]
  exact checkedBy_erase_eq_of_even_vnDegree G heven a₀

/-- Membership in the checked binary code is invariant under `eraseCheck` when all variable
degrees are even. -/
theorem mem_checkedBy_eraseCheck_iff_of_even_vnDegree (G : TannerGraph V F) [DecidableEq F]
    (heven : ∀ v : V, Even (G.vnDegree v)) (a₀ : F) (x : V → ZMod 2) :
    x ∈ (eraseCheck G a₀).toBinaryMatrix.checkedBy ↔ x ∈ G.toBinaryMatrix.checkedBy := by
  rw [checkedBy_eraseCheck_eq_of_even_vnDegree G heven a₀]

end OneReduction

end Papers.arxiv_2207_00504
