module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitya Mani, Edward Yu, "Turán problems for
   mixed graphs", arXiv:2210.12888, https://arxiv.org/abs/2210.12888, DOI:
   https://doi.org/10.1016/j.jctb.2024.02.004. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12888.ESSAnalogue
public import Papers.arxiv_2210_12888.Zarankiewicz

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Extremal Mixed Adjacency Matrices

Formalizes Appendix A.3 of Mani and Yu, *Turán Problems for Mixed Graphs* (`arXiv:2210.12888`),
for arbitrary indexed families `ℱ : (i : ι) → MixedGraph (U i)` with
`1 < familyTuranDensityCoeff ℱ < ⊤`, under standard Lean axioms:

1. **Reversal invariance and size-2 mixed adjacency matrices**:
   `familyTuranDensityCoeff_reverse`,
   `familyTuranDensityCoeff_eq_one_of_free_mxn_reverse`,
   `MixedAdjMatrix.cliqueDirTwo`, and `MixedAdjMatrix.cliqueDirTwoRev`.
2. **Diagonal-one collapse and `cliqueOne` convergence**:
   `size_eq_one_of_diag_one_of_isContainedInSeq` and
   `tendsto_maxMinWeightedDegree_div_of_cliqueOne_contained`.
3. **Augmentation-reachable matrix families**: `ReachableFromZero`,
   `augFamily`, `finite_augFamily_of_not_cliqueOne`, and
   `exists_max_augFamily_and_tendsto`.
4. **Extremal mixed adjacency matrices and asymptotic extremality**:
   `extremalMatrix`, `tendsto_maxMinWeightedDegree_div_extremalMatrix`,
   `isAsymptoticallyExtremal_extremalMatrix`, `maxWeightedDensity`,
   `tendsto_maxWeightedDensity_extremalMatrix`, and
   `limsup_max_weightedDensity_eq_extremalMatrix`.

## Main declarations

All declarations reside in `Papers.arxiv_2210_12888` (with matrix API nested in
`Papers.arxiv_2210_12888.MixedAdjMatrix`):

- `isValidFamilyDensityCoeff_reverse`,
  `familyTuranDensityCoeff_reverse`,
  `familyTuranDensityCoeff_eq_one_of_free_mxn_reverse`,
  `MixedAdjMatrix.cliqueDirTwo`, `MixedAdjMatrix.cliqueDirTwoRev`
- `transportToFin`, `MixedAdjMatrix.maxMatrixGraphFin`,
  `MixedAdjMatrix.maxMatrixGraphFinIso`,
  `one_sub_one_div_le_maxMinWeightedDegree_div`
- `size_eq_one_of_diag_one_of_isContainedInSeq`,
  `tendsto_maxMinWeightedDegree_div_of_cliqueOne_contained`
- `ReachableFromZero`, `augFamily`, `finite_setOf_size_le`,
  `finite_augFamily_of_not_cliqueOne`, `exists_max_augFamily_and_tendsto`
- `extremalMatrix`, `tendsto_maxMinWeightedDegree_div_extremalMatrix`,
  `isAsymptoticallyExtremal_extremalMatrix`, `maxWeightedDensity`,
  `tendsto_maxWeightedDensity_extremalMatrix`,
  `limsup_max_weightedDensity_eq_extremalMatrix`,
  `density_le_extremalMatrix_of_isFamilyFree`

## Source correspondence

- `arxiv_submission.tex`:
  - `\label{prop.theta1r1}` (Prop. A.19): `size_eq_one_of_diag_one_of_isContainedInSeq`.
  - `\label{prop.mat-max-min-deg-conv-d1}` (Prop. A.20):
    `tendsto_maxMinWeightedDegree_div_of_cliqueOne_contained`.
  - `\label{def.b-family-ext}` (Def. A.21): `ReachableFromZero`, `augFamily`.
  - `\label{prop.bf-finite}` (Prop. A.22): `finite_augFamily_of_not_cliqueOne`.
  - `\label{prop.mat-max-min-deg-conv-theta}` (Prop. A.23): `exists_max_augFamily_and_tendsto`.
  - `\label{def.ext-matrix}` (Def. A.24): `extremalMatrix`.
  - `\label{prop.df-converge-ext}` (Cor. A.25): `tendsto_maxMinWeightedDegree_div_extremalMatrix`.
  - `\label{lem.extremal}` (Lem. A.27): `isAsymptoticallyExtremal_extremalMatrix`,
    `tendsto_maxWeightedDensity_extremalMatrix`, `limsup_max_weightedDensity_eq_extremalMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_12888

open Combinatorics Combinatorics.MixedGraph Filter Finset Function Matrix Set
open scoped Combinatorics.MixedGraph ENNReal NNReal Topology

section ReverseMxnAndSizeTwo
variable {ι : Type*} {U : ι → Type*}

/-- Reversing every forbidden mixed graph in a family preserves valid density coefficients. -/
theorem isValidFamilyDensityCoeff_reverse (ℱ : (i : ι) → MixedGraph (U i)) (ρ : ℝ) :
    IsValidFamilyDensityCoeff (fun i ↦ (ℱ i).reverse) ρ ↔ IsValidFamilyDensityCoeff ℱ ρ := by
  have hrev (n : ℕ) (G : MixedGraph (Fin n)) :
      IsFamilyFree (fun i ↦ (ℱ i).reverse) G ↔ IsFamilyFree ℱ G.reverse :=
    forall_congr' fun i ↦ by simpa using free_reverse_iff (F := ℱ i) (G := G.reverse)
  simp only [isValidFamilyDensityCoeff_def]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · filter_upwards [h ε hε] with n hn G hG
    simpa [undirDensity_reverse, dirDensity_reverse] using hn G.reverse
      (by rw [hrev n G.reverse, reverse_reverse]; exact hG)
  · filter_upwards [h ε hε] with n hn G hG
    simpa [undirDensity_reverse, dirDensity_reverse] using hn G.reverse ((hrev n G).mp hG)

/-- Reversing every forbidden mixed graph in a family preserves `familyTuranDensityCoeff`. -/
@[simp] theorem familyTuranDensityCoeff_reverse (ℱ : (i : ι) → MixedGraph (U i)) :
    familyTuranDensityCoeff (fun i ↦ (ℱ i).reverse) = familyTuranDensityCoeff ℱ := by
  simp [familyTuranDensityCoeff_def, isValidFamilyDensityCoeff_reverse]

/-- **Reverse `M(x, n)` criterion**: if `(mxnGraph x n).reverse` is `ℱ`-free for every `n ≥ 1`
and `x ∈ (0, 1)`, then `familyTuranDensityCoeff ℱ = 1`. -/
theorem familyTuranDensityCoeff_eq_one_of_free_mxn_reverse {ℱ : (i : ι) → MixedGraph (U i)}
    (h : ∀ n ≥ 1, ∀ x ∈ Set.Ioo (0 : ℝ) 1, IsFamilyFree ℱ (mxnGraph x n).reverse) :
    familyTuranDensityCoeff ℱ = 1 := by
  rw [← familyTuranDensityCoeff_reverse ℱ]
  refine familyTuranDensityCoeff_eq_one_of_free_mxn fun n hn x hx i ↦ ?_
  have hfree := (free_reverse_iff (F := ℱ i) (G := (mxnGraph x n).reverse)).mpr (h n hn x hx i)
  rwa [reverse_reverse] at hfree

namespace MixedAdjMatrix

/-- Size-2 mixed adjacency matrix `([[1, 0], [0, 0]], [[0, 2], [0, 0]])`. -/
def cliqueDirTwo : MixedAdjMatrix 2 where
  U := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  D := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 else 0
  U_symm i j := by fin_cases i <;> fin_cases j <;> rfl
  U_mem i j := by fin_cases i <;> fin_cases j <;> simp
  D_mem i j := by fin_cases i <;> fin_cases j <;> simp
  D_asymm i j h := by fin_cases i <;> fin_cases j <;> simp at h ⊢
  disjoint_U_D i j := by fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem cliqueDirTwo_U (i j : Fin 2) :
    cliqueDirTwo.U i j = if i = 0 ∧ j = 0 then 1 else 0 := rfl
@[simp, grind =] theorem cliqueDirTwo_D (i j : Fin 2) :
    cliqueDirTwo.D i j = if i = 0 ∧ j = 1 then 2 else 0 := rfl

/-- Size-2 mixed adjacency matrix `([[1, 0], [0, 0]], [[0, 0], [2, 0]])`. -/
def cliqueDirTwoRev : MixedAdjMatrix 2 where
  U := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  D := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 2 else 0
  U_symm i j := by fin_cases i <;> fin_cases j <;> rfl
  U_mem i j := by fin_cases i <;> fin_cases j <;> simp
  D_mem i j := by fin_cases i <;> fin_cases j <;> simp
  D_asymm i j h := by fin_cases i <;> fin_cases j <;> simp at h ⊢
  disjoint_U_D i j := by fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem cliqueDirTwoRev_U (i j : Fin 2) :
    cliqueDirTwoRev.U i j = if i = 0 ∧ j = 0 then 1 else 0 := rfl
@[simp, grind =] theorem cliqueDirTwoRev_D (i j : Fin 2) :
    cliqueDirTwoRev.D i j = if i = 1 ∧ j = 0 then 2 else 0 := rfl

/-- Canonical isomorphism between `cliqueDirTwoRev.matrixGraph x` and
`(cliqueDirTwo.matrixGraph x).reverse`. -/
def matrixGraphCliqueDirTwoRevIsoReverse (x : Fin 2 → ℕ) :
    cliqueDirTwoRev.matrixGraph x ≃ₘ (cliqueDirTwo.matrixGraph x).reverse where
  toEquiv := Equiv.refl _
  map_undir_iff' := by rintro ⟨i, a⟩ ⟨j, b⟩; simp
  map_dir_iff' := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    simp only [reverse_dir, Digraph.reverse_adj, matrixGraph_dir_adj, cliqueDirTwo_D,
      cliqueDirTwoRev_D]
    fin_cases i <;> fin_cases j <;> simp

/-- Entrywise weak-containment comparison for mixed matrix graphs on a common size `r`. -/
theorem matrixGraph_isContained_of_entrywise {r : ℕ} {A B : MixedAdjMatrix r}
    (hU : ∀ i j, A.U i j = 1 → B.U i j = 1 ∨ B.D i j = 2 ∨ B.D j i = 2)
    (hD : ∀ i j, A.D i j = 2 → B.D i j = 2) (x : Fin r → ℕ) :
    A.matrixGraph x ⊑ₘ B.matrixGraph x :=
  isContained_iff_exists_injective.mpr ⟨_root_.id, injective_id, fun u v huv ↦
    (hU u.1 v.1 huv.2).elim (fun h ↦ .of_undir ⟨huv.1, h⟩)
      (fun h ↦ h.elim (fun h1 ↦ .of_dir ((B.matrixGraph_dir_adj x u v).mpr h1))
        (fun h2 ↦ .of_dir_symm ((B.matrixGraph_dir_adj x v u).mpr h2))),
    fun u v huv ↦ hD u.1 v.1 huv⟩

/-- Every `mxnGraph x n` embeds into `cliqueDirTwo.matrixGraph (fun _ ↦ n)`. -/
theorem mxnGraph_isContained_cliqueDirTwo (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    mxnGraph x n ⊑ₘ cliqueDirTwo.matrixGraph (fun _ ↦ n) := by
  have hsum : ⌊(n : ℝ) * x⌋₊ + ⌈(n : ℝ) * (1 - x)⌉₊ = n := floor_add_ceil_sub_eq hx.1 hx.2
  have ha : ⌊(n : ℝ) * x⌋₊ ≤ n := by omega
  have hb : ⌈(n : ℝ) * (1 - x)⌉₊ ≤ n := by omega
  let f : Fin ⌊(n : ℝ) * x⌋₊ ⊕ Fin ⌈(n : ℝ) * (1 - x)⌉₊ → Σ _ : Fin 2, Fin n :=
    fun | .inl i => ⟨0, Fin.castLE ha i⟩ | .inr j => ⟨1, Fin.castLE hb j⟩
  have hf_inj : Injective f := by
    rintro (i₁ | j₁) (i₂ | j₂) h
    · exact congrArg Sum.inl (Fin.castLE_injective ha
        (Fin.ext (congrArg (fun p : Σ _ : Fin 2, Fin n ↦ p.2.1) h)))
    · have h01 := congrArg Sigma.fst h; simp [f] at h01
    · have h10 := congrArg Sigma.fst h; simp [f] at h10
    · exact congrArg Sum.inr (Fin.castLE_injective hb
        (Fin.ext (congrArg (fun p : Σ _ : Fin 2, Fin n ↦ p.2.1) h)))
  rw [mxnGraph_def]
  refine isContained_iff_exists_injective.mpr ⟨f, hf_inj, fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
  · rcases (cliqueIndepDir_undir_adj _ _ u v).mp huv with ⟨i₁, i₂, hne, rfl, rfl⟩
    exact .of_undir ⟨hf_inj.ne fun h ↦ hne (Sum.inl.inj h), by simp [f]⟩
  · rcases (cliqueIndepDir_dir_adj _ _ u v).mp huv with ⟨i, j, rfl, rfl⟩
    exact (cliqueDirTwo.matrixGraph_dir_adj (fun _ ↦ n) _ _).mpr (by simp [f])

/-- Every `(mxnGraph x n).reverse` embeds into `cliqueDirTwoRev.matrixGraph (fun _ ↦ n)`. -/
theorem mxnGraph_reverse_isContained_cliqueDirTwoRev (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (mxnGraph x n).reverse ⊑ₘ cliqueDirTwoRev.matrixGraph (fun _ ↦ n) :=
  ((isContained_reverse_iff).mpr (mxnGraph_isContained_cliqueDirTwo n hx)).trans
    (matrixGraphCliqueDirTwoRevIsoReverse (fun _ ↦ n)).symm.isContained

/-- If `cliqueDirTwo` is `ℱ`-free, then `familyTuranDensityCoeff ℱ = 1`. -/
theorem familyTuranDensityCoeff_eq_one_of_isFamilyFree_cliqueDirTwo
    {ℱ : (i : ι) → MixedGraph (U i)} (h : cliqueDirTwo.IsFamilyFree ℱ) :
    familyTuranDensityCoeff ℱ = 1 :=
  familyTuranDensityCoeff_eq_one_of_free_mxn fun n hn _ hx i ↦
    (h n hn i).anti (mxnGraph_isContained_cliqueDirTwo n hx)

/-- If `cliqueDirTwoRev` is `ℱ`-free, then `familyTuranDensityCoeff ℱ = 1`. -/
theorem familyTuranDensityCoeff_eq_one_of_isFamilyFree_cliqueDirTwoRev
    {ℱ : (i : ι) → MixedGraph (U i)} (h : cliqueDirTwoRev.IsFamilyFree ℱ) :
    familyTuranDensityCoeff ℱ = 1 :=
  familyTuranDensityCoeff_eq_one_of_free_mxn_reverse fun n hn _ hx i ↦
    (h n hn i).anti (mxnGraph_reverse_isContained_cliqueDirTwoRev n hx)

end MixedAdjMatrix

end ReverseMxnAndSizeTwo

section TransportAndSequenceHelpers

/-- Relabels a finite mixed graph `G : MixedGraph V` onto `Fin n` via
`Fintype.equivFinOfCardEq hcard`. -/
noncomputable def transportToFin {V : Type*} [Fintype V] {n : ℕ} (G : MixedGraph V)
    (hcard : Fintype.card V = n) : MixedGraph (Fin n) :=
  let e := Fintype.equivFinOfCardEq hcard
  { undir := G.undir.comap e.symm
    dir := ⟨fun x y ↦ G.dir.Adj (e.symm x) (e.symm y)⟩
    isOriented_dir := fun _ _ h₁ h₂ ↦ G.dir_asymm h₁ h₂
    disjoint_undir_dir := fun _ _ h₁ h₂ ↦ G.not_dir_adj_of_undir_adj h₁ h₂ }

@[simp, grind =] theorem transportToFin_undir_adj {V : Type*} [Fintype V] {n : ℕ}
    (G : MixedGraph V) (hcard : Fintype.card V = n) (x y : Fin n) :
    (transportToFin G hcard).undir.Adj x y ↔
      G.undir.Adj ((Fintype.equivFinOfCardEq hcard).symm x)
        ((Fintype.equivFinOfCardEq hcard).symm y) := .rfl

@[simp, grind =] theorem transportToFin_dir_adj {V : Type*} [Fintype V] {n : ℕ}
    (G : MixedGraph V) (hcard : Fintype.card V = n) (x y : Fin n) :
    (transportToFin G hcard).dir.Adj x y ↔
      G.dir.Adj ((Fintype.equivFinOfCardEq hcard).symm x)
        ((Fintype.equivFinOfCardEq hcard).symm y) := .rfl

/-- Relabels `A.maxMatrixGraph ρ n` onto `Fin n` (returning `empty (Fin n)` when `r = 0`). -/
noncomputable def MixedAdjMatrix.maxMatrixGraphFin {r : ℕ} (A : MixedAdjMatrix r) (ρ : ℝ)
    (n : ℕ) : MixedGraph (Fin n) :=
  if hr : 0 < r then transportToFin (A.maxMatrixGraph ρ n) (A.card_maxMatrixGraph hr ρ n)
  else empty (Fin n)

lemma MixedAdjMatrix.maxMatrixGraphFin_def {r : ℕ} (A : MixedAdjMatrix r) (ρ : ℝ) (n : ℕ) :
    A.maxMatrixGraphFin ρ n =
      if hr : 0 < r then transportToFin (A.maxMatrixGraph ρ n) (A.card_maxMatrixGraph hr ρ n)
      else empty (Fin n) := rfl

/-- Canonical isomorphism `A.maxMatrixGraph ρ n ≃ₘ A.maxMatrixGraphFin ρ n` when `0 < r`. -/
noncomputable def MixedAdjMatrix.maxMatrixGraphFinIso {r : ℕ} (hr : 0 < r) (A : MixedAdjMatrix r)
    (ρ : ℝ) (n : ℕ) : A.maxMatrixGraph ρ n ≃ₘ A.maxMatrixGraphFin ρ n where
  toEquiv := Fintype.equivFinOfCardEq (A.card_maxMatrixGraph hr ρ n)
  map_undir_iff' := by simp [MixedAdjMatrix.maxMatrixGraphFin, hr]
  map_dir_iff' := by simp [MixedAdjMatrix.maxMatrixGraphFin, hr]

private lemma exists_isAugmentation_and_matrixGraph_isContained_inSeq
    {ι : Type*} {U : ι → Type*} {ℱ : (i : ι) → MixedGraph (U i)} {ρ a : ℝ}
    (hρ : 1 < ρ) (hfin : familyTuranDensityCoeff ℱ ≠ ⊤) {N : ℕ → ℕ} (hNmono : StrictMono N)
    (hNlim : Tendsto (fun j ↦ maxMinWeightedDegree ρ ℱ (N j) / (N j : ℝ)) atTop (𝓝 a))
    {r : ℕ} {A : MixedAdjMatrix r} (hA : A.IsCondensed ρ)
    (hcont : A.IsContainedInSeq ρ (fun k ↦ extremalMinDegGraph ρ ℱ (N k)))
    (hlt : A.density ρ < a) (m : ℕ) :
    ∃ B : MixedAdjMatrix (r + 1), MixedAdjMatrix.IsAugmentation ρ A B ∧
      ∃ k : ℕ, B.matrixGraph (fun _ ↦ m) ⊑ₘ extremalMinDegGraph ρ ℱ (N k) := by
  let Zseq : (k : ℕ) → MixedGraph (Fin (N k)) := fun k ↦ extremalMinDegGraph ρ ℱ (N k)
  let ε : ℝ := (a - A.density ρ) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp
    (hNlim.eventually (Ici_mem_nhds (by dsimp only [ε]; linarith : A.density ρ + ε < a)))
  obtain ⟨Naug, _, n₀, haug⟩ :=
    MixedAdjMatrix.exists_isAugmentation_and_matrixGraph_isContained hρ hA hε m
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (MixedAdjMatrix.eventually_matrixGraph_const_isContained_maxMatrixGraph hA Naug)
  let T : ℕ := max 1 (max M₀ (max n₀ (N j₀ + 1)))
  have hTM₀ : M₀ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTn₀ : n₀ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hTNj₀ : N j₀ + 1 ≤ T :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨k, hk⟩ := hcont T (le_max_left _ _)
  have hT_le_Nk : T ≤ N k := by
    have hcard := hk.card_le; rwa [A.card_maxMatrixGraph hA.1 ρ T, Fintype.card_fin] at hcard
  have hjk : j₀ ≤ k := (hNmono.lt_iff_lt.mp (by omega : N j₀ < N k)).le
  have hNk_pos : 0 < N k := by omega
  have : Nonempty (Fin (N k)) := ⟨⟨0, hNk_pos⟩⟩
  have hdeg_k : ∀ v : Fin (N k),
      (A.density ρ + ε) * (Fintype.card (Fin (N k)) : ℝ) ≤ weightedDegree ρ (Zseq k) v := fun v ↦ by
    have hdiv := (le_div_iff₀ (Nat.cast_pos.mpr hNk_pos : (0 : ℝ) < (N k : ℝ))).mp (hj₀ k hjk)
    have hmin := minWeightedDegree_le ρ (Zseq k) v
    have heq := minWeightedDegree_extremalMinDegGraph_of_ne_top ρ hfin (N k)
    rw [Fintype.card_fin]; linarith
  obtain ⟨B, hBaug, hBsub⟩ := haug (Fin (N k))
    (by simpa [Fintype.card_fin] using hTn₀.trans hT_le_Nk) (Zseq k) hdeg_k
    ((A.maxMatrixGraph_isContained_matrixGraph_const hA.1 ρ Naug).trans ((hM₀ T hTM₀).trans hk))
  exact ⟨B, hBaug, k, hBsub⟩

private lemma tendsto_of_limsup_le_of_eventually_ge {f g : ℕ → ℝ} {a : ℝ}
    (hbdd : IsBoundedUnder (· ≤ ·) atTop f) (hlim : limsup f atTop ≤ a)
    (hg : Tendsto g atTop (𝓝 a)) (hle : ∀ᶠ n in atTop, g n ≤ f n) :
    Tendsto f atTop (𝓝 a) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_lt_of_limsup_lt
    (lt_of_le_of_lt hlim (by linarith : a < a + ε)) hbdd).and
    ((hg.eventually (Ioi_mem_nhds (by linarith : a - ε < a))).and hle))
  exact ⟨N, fun n hn ↦ by
    obtain ⟨h1, h2, h3⟩ := hN n hn
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩⟩

/-- Whenever `cliqueOne` is `ℱ`-free, eventually `1 - 1 / n ≤ maxMinWeightedDegree ρ ℱ n / n`. -/
theorem one_sub_one_div_le_maxMinWeightedDegree_div {ι : Type*} {U : ι → Type*}
    {ℱ : (i : ι) → MixedGraph (U i)} (hK : MixedAdjMatrix.cliqueOne.IsFamilyFree ℱ) (ρ : ℝ) :
    ∀ᶠ n : ℕ in atTop, (1 : ℝ) - 1 / (n : ℝ) ≤ maxMinWeightedDegree ρ ℱ n / (n : ℝ) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hKn_free : IsFamilyFree ℱ (ofSimpleGraph (⊤ : SimpleGraph (Fin n))) := fun i ↦
    (hK n hn i).anti (MixedAdjMatrix.matrixGraphCliqueOneIsoComplete n).symm.isContained
  have hge := maxMinWeightedDegree_ge_of_isFamilyFree (ρ := ρ) (d := (n : ℝ) - 1) hn
    (Fintype.card_fin n) hKn_free fun v ↦ by
      have hnb : (⊤ : SimpleGraph (Fin n)).neighborFinset v = Finset.univ.erase v := by
        ext w; simp [ne_comm]
      rw [weightedDegree_def, undirDegree_ofSimpleGraph, dirDegree_ofSimpleGraph,
        ← SimpleGraph.card_neighborFinset_eq_degree, hnb,
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
        Nat.cast_zero, mul_zero, add_zero, Nat.cast_sub hn, Nat.cast_one]
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < (n : ℝ))]
  calc ((1 : ℝ) - 1 / (n : ℝ)) * (n : ℝ) = (n : ℝ) - 1 := by field_simp
    _ ≤ maxMinWeightedDegree ρ ℱ n := hge

end TransportAndSequenceHelpers

section PropA16AndA17
variable {ι : Type*} {U : ι → Type*}

/-- If `1 < familyTuranDensityCoeff ℱ`, then any condensed mixed adjacency matrix `A` with all
diagonal entries of `A.U` equal to `1` sequentially contained in an `ℱ`-free sequence `Zseq` has
size `1`. -/
theorem size_eq_one_of_diag_one_of_isContainedInSeq {ℱ : (i : ι) → MixedGraph (U i)}
    (hgt1 : 1 < familyTuranDensityCoeff ℱ) {ρ : ℝ} {r : ℕ} {A : MixedAdjMatrix r}
    (hA : A.IsCondensed ρ) (hdiag : ∀ i, A.U i i = 1) {v : ℕ → ℕ}
    {Zseq : (k : ℕ) → MixedGraph (Fin (v k))} (hfree : ∀ k, IsFamilyFree ℱ (Zseq k))
    (hcont : A.IsContainedInSeq ρ Zseq) : r = 1 := by
  by_contra hr1
  have hr2 : 2 ≤ r := by have := hA.1; omega
  let i₀ : Fin r := ⟨0, by omega⟩; let i₁ : Fin r := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  have hlt := MixedAdjMatrix.diag_lt_symWeightedMat_of_eq hA hne (by rw [hdiag i₀, hdiag i₁])
  rw [hdiag i₀, Nat.cast_one] at hlt
  have hAfree := MixedAdjMatrix.isFamilyFree_of_isContainedInSeq hA hfree hcont
  let f : Fin 2 ↪ Fin r := ⟨fun a ↦ if a = 0 then i₀ else i₁, fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [hne.symm]⟩
  have hf_free : (A.restrict f).IsFamilyFree ℱ := fun t ht i hsub ↦
    hAfree t ht i (hsub.trans (A.matrixGraph_restrict_isContained f _ _ fun _ ↦ le_rfl))
  have hf00 : (A.restrict f).U 0 0 = 1 := hdiag i₀
  rcases A.entry_cases i₀ i₁ with ⟨hU, _, _⟩ | ⟨_, hD, _⟩ | ⟨_, _, hD⟩ | ⟨hU, hD₁, hD₂⟩
  · rw [A.symWeightedMat_eq_one_of_U_eq_one ρ hU] at hlt; exact lt_irrefl 1 hlt
  · have hc2 : MixedAdjMatrix.cliqueDirTwo.IsFamilyFree ℱ := fun t ht i hsub ↦
      hf_free t ht i (hsub.trans (MixedAdjMatrix.matrixGraph_isContained_of_entrywise
        (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab; exact .inl hf00)
        (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab; exact hD) _))
    rw [MixedAdjMatrix.familyTuranDensityCoeff_eq_one_of_isFamilyFree_cliqueDirTwo hc2] at hgt1
    exact lt_irrefl 1 hgt1
  · have hc2r : MixedAdjMatrix.cliqueDirTwoRev.IsFamilyFree ℱ := fun t ht i hsub ↦
      hf_free t ht i (hsub.trans (MixedAdjMatrix.matrixGraph_isContained_of_entrywise
        (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab; exact .inl hf00)
        (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab; exact hD) _))
    rw [MixedAdjMatrix.familyTuranDensityCoeff_eq_one_of_isFamilyFree_cliqueDirTwoRev hc2r] at hgt1
    exact lt_irrefl 1 hgt1
  · rw [A.symWeightedMat_eq_zero ρ hU hD₁ hD₂] at hlt; linarith

/-- Any size-1 mixed adjacency matrix `A` with `A.U 0 0 = 1` equals `MixedAdjMatrix.cliqueOne`. -/
theorem eq_cliqueOne_of_diag_one {A : MixedAdjMatrix 1} (h : A.U 0 0 = 1) :
    A = MixedAdjMatrix.cliqueOne := by
  ext i j <;> (fin_cases i; fin_cases j; simp [h])

private lemma isAugmentation_cliqueOne_cases {ρ : ℝ} {B : MixedAdjMatrix 2}
    (haug : MixedAdjMatrix.cliqueOne.IsAugmentation ρ B) :
    B = MixedAdjMatrix.cliqueDirTwo ∨ B = MixedAdjMatrix.cliqueDirTwoRev := by
  have hU11 : B.U 1 1 = 0 := haug.diag_last_eq_zero
  have hU00 : B.U 0 0 = 1 := by
    simpa [MixedAdjMatrix.restrict_U] using
      (congrArg (fun M : MixedAdjMatrix 1 ↦ M.U 0 0) haug.restrict_eq).symm
  have hlt := haug.density_lt_sum
  have hopt : MixedAdjMatrix.cliqueOne.optVec ρ 0 = 1 := by
    have hs := MixedAdjMatrix.sum_optVec
      (MixedAdjMatrix.isCondensed_of_size_one MixedAdjMatrix.cliqueOne ρ)
    rwa [Fin.sum_univ_one] at hs
  rw [MixedAdjMatrix.density_cliqueOne, Fin.sum_univ_one, hopt, mul_one,
    show (Fin.last 1 : Fin 2) = 1 from rfl, show (0 : Fin 1).castSucc = 0 from rfl,
    B.symWeightedMat_symm] at hlt
  rcases B.entry_cases 0 1 with ⟨hU, _, _⟩ | ⟨hU, hD₁, hD₂⟩ | ⟨hU, hD₁, hD₂⟩ | ⟨hU, hD₁, hD₂⟩
  · rw [B.symWeightedMat_eq_one_of_U_eq_one ρ hU] at hlt; exact (lt_irrefl 1 hlt).elim
  · left; ext i j <;> fin_cases i <;> fin_cases j <;> simp [hU00, hU11, hU, B.U_symm 1 0, hD₁, hD₂]
  · right; ext i j <;> fin_cases i <;> fin_cases j <;> simp [hU00, hU11, hU, B.U_symm 1 0, hD₁, hD₂]
  · rw [B.symWeightedMat_eq_zero ρ hU hD₁ hD₂] at hlt; linarith

/-- If `1 < familyTuranDensityCoeff ℱ`, `familyTuranDensityCoeff ℱ ≠ ⊤`, `1 < ρ`, and `cliqueOne`
is sequentially contained in the extremal minimum-degree subsequence `Zseq`, then
`maxMinWeightedDegree ρ ℱ n / n` converges to `1`. -/
theorem tendsto_maxMinWeightedDegree_div_of_cliqueOne_contained
    {ℱ : (i : ι) → MixedGraph (U i)} (hgt1 : 1 < familyTuranDensityCoeff ℱ)
    (hfin : familyTuranDensityCoeff ℱ ≠ ⊤) {ρ : ℝ} (hρ : 1 < ρ) {N : ℕ → ℕ} (hNmono : StrictMono N)
    (hNlim : Tendsto (fun j ↦ maxMinWeightedDegree ρ ℱ (N j) / (N j : ℝ))
      atTop (𝓝 (maxMinWeightedDegreeLimsup ρ ℱ)))
    (hcont : MixedAdjMatrix.cliqueOne.IsContainedInSeq ρ
      (fun k ↦ extremalMinDegGraph ρ ℱ (N k))) :
    Tendsto (fun n : ℕ ↦ maxMinWeightedDegree ρ ℱ n / (n : ℝ)) atTop (𝓝 1) := by
  have hKfree := MixedAdjMatrix.isFamilyFree_of_isContainedInSeq
    (MixedAdjMatrix.isCondensed_of_size_one _ ρ)
    (fun k ↦ isFamilyFree_extremalMinDegGraph_of_ne_top ρ hfin (N k)) hcont
  have hupper : maxMinWeightedDegreeLimsup ρ ℱ ≤ 1 := by
    by_contra hgt; push Not at hgt; rw [← MixedAdjMatrix.density_cliqueOne ρ] at hgt
    have hex_free : MixedAdjMatrix.cliqueDirTwo.IsFamilyFree ℱ ∨
        MixedAdjMatrix.cliqueDirTwoRev.IsFamilyFree ℱ := by
      by_contra hboth; push Not at hboth; rcases hboth with ⟨h1, h2⟩
      simp only [MixedAdjMatrix.isFamilyFree_iff, Papers.arxiv_2210_12888.isFamilyFree_iff,
        free_iff] at h1 h2
      push Not at h1 h2; rcases h1 with ⟨t₁, _, i₁, hsub₁⟩; rcases h2 with ⟨t₂, _, i₂, hsub₂⟩
      obtain ⟨B, hBaug, k, hBk⟩ := exists_isAugmentation_and_matrixGraph_isContained_inSeq
        hρ hfin hNmono hNlim (MixedAdjMatrix.isCondensed_of_size_one _ ρ) hcont hgt (max t₁ t₂)
      have hZk := isFamilyFree_extremalMinDegGraph_of_ne_top ρ hfin (N k)
      rcases isAugmentation_cliqueOne_cases hBaug with rfl | rfl
      · exact hZk i₁ (hsub₁.trans ((MixedAdjMatrix.cliqueDirTwo.matrixGraph_isContained_of_le
          (fun _ ↦ le_max_left t₁ t₂)).trans hBk))
      · exact hZk i₂ (hsub₂.trans ((MixedAdjMatrix.cliqueDirTwoRev.matrixGraph_isContained_of_le
          (fun _ ↦ le_max_right t₁ t₂)).trans hBk))
    rcases hex_free with hfree | hfree
    · rw [MixedAdjMatrix.familyTuranDensityCoeff_eq_one_of_isFamilyFree_cliqueDirTwo hfree] at hgt1
      exact lt_irrefl 1 hgt1
    · rw [MixedAdjMatrix.familyTuranDensityCoeff_eq_one_of_isFamilyFree_cliqueDirTwoRev hfree]
        at hgt1
      exact lt_irrefl 1 hgt1
  have h1lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  exact tendsto_of_limsup_le_of_eventually_ge
    (isBoundedUnder_maxMinWeightedDegree_div hρ.le ℱ)
    (by simpa [maxMinWeightedDegreeLimsup_def] using hupper) h1lim
    (one_sub_one_div_le_maxMinWeightedDegree_div hKfree ρ)

end PropA16AndA17

section AugmentationFamily

/-- Inductive reachability predicate from `zeroOne` by alternating augmentation and condensing
principal-submatrix steps. -/
inductive ReachableFromZero (ρ : ℝ) : (Σ r : ℕ, MixedAdjMatrix r) → Prop
  | zero : ReachableFromZero ρ ⟨1, MixedAdjMatrix.zeroOne⟩
  | step {r s : ℕ} {A : MixedAdjMatrix r} {B' : MixedAdjMatrix (r + 1)}
      (hA : ReachableFromZero ρ ⟨r, A⟩) (haug : A.IsAugmentation ρ B')
      (f : Fin s ↪o Fin (r + 1)) (hcond : (B'.restrict f.toEmbedding).IsCondensed ρ)
      (hdens : (B'.restrict f.toEmbedding).density ρ = B'.density ρ) :
      ReachableFromZero ρ ⟨s, B'.restrict f.toEmbedding⟩

/-- Every matrix reachable from `zeroOne` has all undirected diagonal entries `0` and is condensed
with respect to `ρ`. -/
theorem diag_eq_zero_of_reachableFromZero {ρ : ℝ} {p : Σ r : ℕ, MixedAdjMatrix r}
    (hp : ReachableFromZero ρ p) : (∀ i, p.2.U i i = 0) ∧ p.2.IsCondensed ρ := by
  induction hp with
  | zero => exact ⟨fun _ ↦ rfl, MixedAdjMatrix.isCondensed_of_size_one _ ρ⟩
  | @step r s A B' _ haug f hcond _ ih =>
    refine ⟨fun i ↦ ?_, hcond⟩
    rw [MixedAdjMatrix.restrict_U]
    refine Fin.lastCases haug.diag_last_eq_zero (fun j ↦ ?_) (f i)
    have heq := congrArg (fun M : MixedAdjMatrix r ↦ M.U j j) haug.restrict_eq
    simp only [MixedAdjMatrix.restrict_U, Fin.castSuccEmb_apply] at heq
    rw [← heq, ih.1 j]

/-- Negative witness for `ReachableFromZero`: `⟨1, cliqueOne⟩` is never reachable from `zeroOne`. -/
theorem not_reachableFromZero_cliqueOne (ρ : ℝ) :
    ¬ ReachableFromZero ρ ⟨1, MixedAdjMatrix.cliqueOne⟩ := fun h ↦ by
  have h0 := (diag_eq_zero_of_reachableFromZero h).1 0
  simp at h0

/-- The family of condensed mixed adjacency matrices sequentially contained in `Zseq` and reachable
from `zeroOne` by augmentation and condensing steps. -/
def augFamily (ρ : ℝ) {v : ℕ → ℕ} (Zseq : (k : ℕ) → MixedGraph (Fin (v k))) :
    Set (Σ r : ℕ, MixedAdjMatrix r) :=
  {p | p.2.IsCondensed ρ ∧ p.2.IsContainedInSeq ρ Zseq ∧ ReachableFromZero ρ p}

lemma augFamily_def (ρ : ℝ) {v : ℕ → ℕ} (Zseq : (k : ℕ) → MixedGraph (Fin (v k))) :
    augFamily ρ Zseq =
      {p | p.2.IsCondensed ρ ∧ p.2.IsContainedInSeq ρ Zseq ∧ ReachableFromZero ρ p} := rfl

@[simp, grind =] theorem mem_augFamily {ρ : ℝ} {v : ℕ → ℕ}
    {Zseq : (k : ℕ) → MixedGraph (Fin (v k))} {p : Σ r : ℕ, MixedAdjMatrix r} :
    p ∈ augFamily ρ Zseq ↔
      p.2.IsCondensed ρ ∧ p.2.IsContainedInSeq ρ Zseq ∧ ReachableFromZero ρ p := .rfl

/-- Whenever vertex counts `v k → ∞`, `⟨1, zeroOne⟩ ∈ augFamily ρ Zseq`. -/
theorem zeroOne_mem_augFamily (ρ : ℝ) {v : ℕ → ℕ} (hv : Tendsto v atTop atTop)
    (Zseq : (k : ℕ) → MixedGraph (Fin (v k))) :
    ⟨1, MixedAdjMatrix.zeroOne⟩ ∈ augFamily ρ Zseq :=
  ⟨MixedAdjMatrix.isCondensed_of_size_one _ ρ, MixedAdjMatrix.isContainedInSeq_zeroOne ρ hv Zseq,
    ReachableFromZero.zero⟩

/-- The set of sized mixed adjacency matrices of size at most `R` is finite. -/
theorem finite_setOf_size_le (R : ℕ) :
    {p : Σ r : ℕ, MixedAdjMatrix r | p.1 ≤ R}.Finite :=
  (Set.finite_range fun x : Σ i : Fin (R + 1), MixedAdjMatrix i.1 ↦
    (⟨x.1.1, x.2⟩ : Σ r : ℕ, MixedAdjMatrix r)).subset fun p hp ↦
    ⟨⟨⟨p.1, Nat.lt_succ_of_le hp⟩, p.2⟩, rfl⟩

/-- If `cliqueOne` is not sequentially contained in `Zseq`, then all matrices in `augFamily ρ Zseq`
have uniformly bounded size. -/
theorem exists_size_bound_augFamily_of_not_cliqueOne {ρ : ℝ} {v : ℕ → ℕ}
    {Zseq : (k : ℕ) → MixedGraph (Fin (v k))}
    (hnot : ¬ MixedAdjMatrix.cliqueOne.IsContainedInSeq ρ Zseq) :
    ∃ R : ℕ, ∀ p ∈ augFamily ρ Zseq, p.1 ≤ R := by
  rw [MixedAdjMatrix.isContainedInSeq_iff_forall_matrixGraph_const
    (MixedAdjMatrix.isCondensed_of_size_one _ ρ)] at hnot
  push Not at hnot; obtain ⟨t, _, ht⟩ := hnot
  refine ⟨t, fun ⟨r, B⟩ hp ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hdiag : ∀ i, B.U i i = 0 := (diag_eq_zero_of_reachableFromZero hp.2.2).1
  let φ : Fin t → Σ _ : Fin r, Fin 1 := fun a ↦ ⟨Fin.castLE hlt.le a, 0⟩
  have hφ_inj : Injective φ := fun a b hab ↦
    Fin.castLE_injective hlt.le (by simpa [φ] using hab)
  have hKt_sub : ofSimpleGraph (⊤ : SimpleGraph (Fin t)) ⊑ₘ B.matrixGraph (fun _ ↦ 1) := by
    refine isContained_iff_exists_injective.mpr ⟨φ, hφ_inj, fun a b hab ↦ ?_, fun _ _ h ↦ h.elim⟩
    have hij : Fin.castLE hlt.le a ≠ Fin.castLE hlt.le b := fun h ↦
      hab (Fin.castLE_injective hlt.le h)
    have hpos : 0 < B.U (Fin.castLE hlt.le a) (Fin.castLE hlt.le b) +
        B.U (Fin.castLE hlt.le b) (Fin.castLE hlt.le a) +
        B.D (Fin.castLE hlt.le a) (Fin.castLE hlt.le b) +
        B.D (Fin.castLE hlt.le b) (Fin.castLE hlt.le a) :=
      MixedAdjMatrix.pos_sum_entries_of_diag_zero hp.1 hdiag hij
    have hUs : B.U (Fin.castLE hlt.le a) (Fin.castLE hlt.le b) =
        B.U (Fin.castLE hlt.le b) (Fin.castLE hlt.le a) := B.U_symm _ _
    rcases B.entry_cases (Fin.castLE hlt.le a) (Fin.castLE hlt.le b) with
      ⟨hU, _, _⟩ | ⟨_, hD, _⟩ | ⟨_, _, hD⟩ | ⟨hU, hD₁, hD₂⟩
    · exact .of_undir ⟨hφ_inj.ne hab, hU⟩
    · exact .of_dir hD
    · exact .of_dir_symm hD
    · rw [hU, ← hUs, hU, hD₁, hD₂] at hpos; omega
  obtain ⟨k, hk⟩ := (MixedAdjMatrix.isContainedInSeq_iff_forall_matrixGraph_const hp.1).mp
    hp.2.1 1 le_rfl
  exact ht k <|
    (MixedAdjMatrix.matrixGraphCliqueOneIsoComplete t).isContained.trans (hKt_sub.trans hk)

/-- If `cliqueOne` is not sequentially contained in `Zseq`, then `augFamily ρ Zseq` is finite. -/
theorem finite_augFamily_of_not_cliqueOne {ρ : ℝ} {v : ℕ → ℕ}
    {Zseq : (k : ℕ) → MixedGraph (Fin (v k))}
    (hnot : ¬ MixedAdjMatrix.cliqueOne.IsContainedInSeq ρ Zseq) :
    (augFamily ρ Zseq).Finite := by
  obtain ⟨R, hR⟩ := exists_size_bound_augFamily_of_not_cliqueOne hnot
  exact (finite_setOf_size_le R).subset hR

/-- If `1 < ρ`, `familyTuranDensityCoeff ℱ ≠ ⊤`, and `cliqueOne` is not sequentially contained in
the extremal subsequence `Zseq`, then `augFamily ρ Zseq` admits a `ρ`-density maximizer `p` and
`maxMinWeightedDegree ρ ℱ n / n` converges to `p.2.density ρ`. -/
theorem exists_max_augFamily_and_tendsto {ι : Type*} {U : ι → Type*}
    {ℱ : (i : ι) → MixedGraph (U i)} (hfin : familyTuranDensityCoeff ℱ ≠ ⊤)
    {ρ : ℝ} (hρ : 1 < ρ) {N : ℕ → ℕ} (hNmono : StrictMono N)
    (hNlim : Tendsto (fun j ↦ maxMinWeightedDegree ρ ℱ (N j) / (N j : ℝ))
      atTop (𝓝 (maxMinWeightedDegreeLimsup ρ ℱ)))
    (hnot : ¬ MixedAdjMatrix.cliqueOne.IsContainedInSeq ρ
      (fun k ↦ extremalMinDegGraph ρ ℱ (N k))) :
    ∃ p ∈ augFamily ρ (fun k ↦ extremalMinDegGraph ρ ℱ (N k)),
      (∀ q ∈ augFamily ρ (fun k ↦ extremalMinDegGraph ρ ℱ (N k)),
        q.2.density ρ ≤ p.2.density ρ) ∧
      Tendsto (fun n : ℕ ↦ maxMinWeightedDegree ρ ℱ n / (n : ℝ)) atTop (𝓝 (p.2.density ρ)) := by
  classical
  let Zseq : (k : ℕ) → MixedGraph (Fin (N k)) := fun k ↦ extremalMinDegGraph ρ ℱ (N k)
  have hfin_aug : (augFamily ρ Zseq).Finite := finite_augFamily_of_not_cliqueOne hnot
  have hne_aug : (augFamily ρ Zseq).Nonempty :=
    ⟨⟨1, MixedAdjMatrix.zeroOne⟩, zeroOne_mem_augFamily ρ hNmono.tendsto_atTop Zseq⟩
  obtain ⟨p, hpS, hpmax⟩ :=
    Finset.exists_max_image hfin_aug.toFinset (fun q ↦ q.2.density ρ) (by simpa)
  have hp : p ∈ augFamily ρ Zseq := (Set.Finite.mem_toFinset hfin_aug).mp hpS
  have hp_max : ∀ q ∈ augFamily ρ Zseq, q.2.density ρ ≤ p.2.density ρ := fun q hq ↦
    hpmax q ((Set.Finite.mem_toFinset hfin_aug).mpr hq)
  have hp_free := MixedAdjMatrix.isFamilyFree_of_isContainedInSeq hp.1
    (fun k ↦ isFamilyFree_extremalMinDegGraph_of_ne_top ρ hfin (N k)) hp.2.1
  have hlower : ∀ᶠ n : ℕ in atTop,
      2 * (weightedEdgeCount ρ (p.2.maxMatrixGraph ρ n) / (n : ℝ) ^ 2) - ρ / (n : ℝ) ≤
        maxMinWeightedDegree ρ ℱ n / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    let G := p.2.maxMatrixGraph ρ n
    have hcard := p.2.card_maxMatrixGraph hp.1.1 ρ n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdeg_lb : ∀ v, (2 * weightedEdgeCount ρ G - (n : ℝ) * ρ) / (n : ℝ) ≤
        weightedDegree ρ G v := fun v ↦ by
      rw [div_le_iff₀ hn_pos]
      have hsum : ∑ w : Σ i : Fin p.1, Fin (p.2.maxVec ρ n i), (weightedDegree ρ G w - ρ) ≤
          ∑ _w : Σ i : Fin p.1, Fin (p.2.maxVec ρ n i), weightedDegree ρ G v :=
        Finset.sum_le_sum fun w _ ↦ by
          have habs := p.2.abs_weightedDegree_sub_le_maxMatrixGraph hp.1.1 hρ.le n w v
          linarith [(abs_le.mp habs).2]
      rw [Finset.sum_sub_distrib, sum_weightedDegree ρ G, Finset.sum_const, Finset.card_univ,
        hcard, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, nsmul_eq_mul] at hsum
      linarith
    have hfree_G := hp_free.isFamilyFree_matrixGraph (p.2.maxVec ρ n)
    have hdiv := div_le_div_of_nonneg_right
      (maxMinWeightedDegree_ge_of_isFamilyFree hn hcard hfree_G hdeg_lb) hn_pos.le
    rwa [show (2 * weightedEdgeCount ρ G - (n : ℝ) * ρ) / (n : ℝ) / (n : ℝ) =
      2 * (weightedEdgeCount ρ G / (n : ℝ) ^ 2) - ρ / (n : ℝ) by field_simp] at hdiv
  have hupper : maxMinWeightedDegreeLimsup ρ ℱ ≤ p.2.density ρ := by
    by_contra hgt; push Not at hgt
    have haug_m : ∀ m : ℕ, ∃ (s : ℕ) (f : Fin s ↪o Fin (p.1 + 1)) (B' : MixedAdjMatrix (p.1 + 1))
        (k : ℕ), p.2.IsAugmentation ρ B' ∧ (B'.restrict f.toEmbedding).IsCondensed ρ ∧
          (B'.restrict f.toEmbedding).density ρ = B'.density ρ ∧
          s ≤ p.1 + 1 ∧ B'.matrixGraph (fun _ ↦ m + 1) ⊑ₘ Zseq k := fun m ↦ by
      obtain ⟨B', hB'aug, k, hBk⟩ := exists_isAugmentation_and_matrixGraph_isContained_inSeq
        hρ hfin hNmono hNlim hp.1 hp.2.1 hgt (m + 1)
      obtain ⟨s, f, _, hf_cond, hf_dens⟩ :=
        MixedAdjMatrix.exists_condensed_principal_submatrix (Nat.succ_pos p.1) B' ρ
      exact ⟨s, f, B', k, hB'aug, hf_cond, hf_dens,
        by simpa [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective, hBk⟩
    choose s f B' k haug hcond hdens hs_le hBk using haug_m
    let C : ℕ → Σ i : Fin (p.1 + 2), MixedAdjMatrix i.1 :=
      fun m ↦ ⟨⟨s m, Nat.lt_succ_of_le (hs_le m)⟩, (B' m).restrict (f m).toEmbedding⟩
    obtain ⟨c₀, hc₀_inf⟩ := Finite.exists_infinite_fiber C
    have hc₀_set : (C ⁻¹' {c₀}).Infinite := Set.infinite_coe_iff.mp hc₀_inf
    let proj : (Σ i : Fin (p.1 + 2), MixedAdjMatrix i.1) → Σ s : ℕ, MixedAdjMatrix s :=
      fun x ↦ ⟨x.1.1, x.2⟩
    let q : Σ s : ℕ, MixedAdjMatrix s := proj c₀
    have hq_fiber : ∀ m ∈ C ⁻¹' {c₀}, (⟨s m, (B' m).restrict (f m).toEmbedding⟩ :
        Σ r : ℕ, MixedAdjMatrix r) = q := fun _ hm ↦ congrArg proj hm
    obtain ⟨m₀, hm₀⟩ := hc₀_set.nonempty
    have hq0 := hq_fiber m₀ hm₀
    have hq_cond : q.2.IsCondensed ρ :=
      (congrArg (fun x : Σ r : ℕ, MixedAdjMatrix r ↦ x.2.IsCondensed ρ) hq0).mp (hcond m₀)
    have hq_reach : ReachableFromZero ρ q :=
      (congrArg (fun x : Σ r : ℕ, MixedAdjMatrix r ↦ ReachableFromZero ρ x) hq0).mp
        (ReachableFromZero.step hp.2.2 (haug m₀) (f m₀) (hcond m₀) (hdens m₀))
    have hq_cont : q.2.IsContainedInSeq ρ Zseq := by
      rw [MixedAdjMatrix.isContainedInSeq_iff_forall_matrixGraph_const hq_cond]
      intro t _
      obtain ⟨m, hm_mem, _⟩ := hc₀_set.exists_gt t
      have hm_eq := congrArg (fun x : Σ r : ℕ, MixedAdjMatrix r ↦
        x.2.matrixGraph (fun _ ↦ m + 1) ⊑ₘ (B' m).matrixGraph (fun _ ↦ m + 1))
        (hq_fiber m hm_mem)
      exact ⟨k m, (q.2.matrixGraph_isContained_of_le fun _ ↦ by omega).trans
        ((hm_eq.mp ((B' m).matrixGraph_restrict_isContained (f m).toEmbedding
          (fun _ ↦ m + 1) (fun _ ↦ m + 1) fun _ ↦ le_rfl)).trans (hBk m))⟩
    have hq_lt : p.2.density ρ < q.2.density ρ := by
      have heq := congrArg (fun x : Σ r : ℕ, MixedAdjMatrix r ↦ x.2.density ρ) hq0
      have hlt' := MixedAdjMatrix.density_lt_of_isAugmentation (haug m₀)
      rw [← hdens m₀, heq] at hlt'; exact hlt'
    exact not_le_of_gt hq_lt (hp_max q ⟨hq_cond, hq_cont, hq_reach⟩)
  have hlower_lim : Tendsto
      (fun n : ℕ ↦ 2 * (weightedEdgeCount ρ (p.2.maxMatrixGraph ρ n) / (n : ℝ) ^ 2) -
        ρ / (n : ℝ)) atTop (𝓝 (p.2.density ρ)) := by
    have h1 := ((p.2.tendsto_weightedEdgeCount_maxMatrixGraph_div_sq hp.1.1 ρ).const_mul 2).sub
      ((tendsto_const_nhds (x := ρ)).div_atTop tendsto_natCast_atTop_atTop)
    simpa [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using h1
  exact ⟨p, hp, hp_max, tendsto_of_limsup_le_of_eventually_ge
    (isBoundedUnder_maxMinWeightedDegree_div hρ.le ℱ)
    (by simpa [maxMinWeightedDegreeLimsup_def] using hupper) hlower_lim hlower⟩

end AugmentationFamily

section ExtremalMatrixAndLimsup
variable {ι : Type*} {U : ι → Type*}

/-- The **extremal mixed adjacency matrix** associated with `ρ` and `ℱ`: equals `⟨1, cliqueOne⟩`
when `cliqueOne` is sequentially contained in the chosen extremal minimum-degree subsequence (or
outside the regime `1 < ρ` and `1 < familyTuranDensityCoeff ℱ < ⊤`), and a `ρ`-density maximizer of
`augFamily ρ Zseq` otherwise. -/
noncomputable def extremalMatrix (ρ : ℝ) (ℱ : (i : ι) → MixedGraph (U i)) :
    Σ r : ℕ, MixedAdjMatrix r := by
  classical
  exact if h : 1 < ρ ∧ 1 < familyTuranDensityCoeff ℱ ∧ familyTuranDensityCoeff ℱ ≠ ⊤ then
    if hK : MixedAdjMatrix.cliqueOne.IsContainedInSeq ρ
        (fun k ↦ extremalMinDegGraph ρ ℱ
          (Classical.choose
            (exists_strictMono_tendsto_maxMinWeightedDegreeLimsup h.1.le ℱ) k)) then
      ⟨1, MixedAdjMatrix.cliqueOne⟩
    else Classical.choose (exists_max_augFamily_and_tendsto h.2.2 h.1
      (Classical.choose_spec
        (exists_strictMono_tendsto_maxMinWeightedDegreeLimsup h.1.le ℱ)).1
      (Classical.choose_spec
        (exists_strictMono_tendsto_maxMinWeightedDegreeLimsup h.1.le ℱ)).2.2 hK)
  else ⟨1, MixedAdjMatrix.cliqueOne⟩

private lemma extremalMatrix_spec {ℱ : (i : ι) → MixedGraph (U i)}
    (hgt1 : 1 < familyTuranDensityCoeff ℱ) (hfin : familyTuranDensityCoeff ℱ ≠ ⊤)
    {ρ : ℝ} (hρ : 1 < ρ) :
    (extremalMatrix ρ ℱ).2.IsCondensed ρ ∧
      (extremalMatrix ρ ℱ).2.IsFamilyFree ℱ ∧
      ((extremalMatrix ρ ℱ = ⟨1, MixedAdjMatrix.cliqueOne⟩) ∨
        (∀ i, (extremalMatrix ρ ℱ).2.U i i = 0)) ∧
      Tendsto (fun n : ℕ ↦ maxMinWeightedDegree ρ ℱ n / (n : ℝ))
        atTop (𝓝 ((extremalMatrix ρ ℱ).2.density ρ)) := by
  classical
  have hcond : 1 < ρ ∧ 1 < familyTuranDensityCoeff ℱ ∧ familyTuranDensityCoeff ℱ ≠ ⊤ :=
    ⟨hρ, hgt1, hfin⟩
  let hseq := exists_strictMono_tendsto_maxMinWeightedDegreeLimsup hρ.le ℱ
  let N := Classical.choose hseq
  have hNspec := Classical.choose_spec hseq
  let Zseq := fun k ↦ extremalMinDegGraph ρ ℱ (N k)
  by_cases hK : MixedAdjMatrix.cliqueOne.IsContainedInSeq ρ Zseq
  · have hex : extremalMatrix ρ ℱ = ⟨1, MixedAdjMatrix.cliqueOne⟩ := by
      rw [extremalMatrix, dite_eq_left hcond, dite_eq_left hK]
    rw [hex]
    have hKc := MixedAdjMatrix.isCondensed_of_size_one MixedAdjMatrix.cliqueOne ρ
    have hKf := MixedAdjMatrix.isFamilyFree_of_isContainedInSeq hKc
      (fun k ↦ isFamilyFree_extremalMinDegGraph_of_ne_top ρ hfin (N k)) hK
    have hlim := tendsto_maxMinWeightedDegree_div_of_cliqueOne_contained hgt1 hfin hρ
      hNspec.1 hNspec.2.2 hK
    rw [← MixedAdjMatrix.density_cliqueOne ρ] at hlim
    exact ⟨hKc, hKf, .inl rfl, hlim⟩
  · have hex_prop := exists_max_augFamily_and_tendsto hfin hρ hNspec.1 hNspec.2.2 hK
    have hspec := Classical.choose_spec hex_prop
    have hex : extremalMatrix ρ ℱ = Classical.choose hex_prop := by
      rw [extremalMatrix, dite_eq_left hcond, dite_eq_right hK]
    rw [hex]
    have hpc := hspec.1.1
    have hpf := MixedAdjMatrix.isFamilyFree_of_isContainedInSeq hpc
      (fun k ↦ isFamilyFree_extremalMinDegGraph_of_ne_top ρ hfin (N k)) hspec.1.2.1
    exact ⟨hpc, hpf, .inr (diag_eq_zero_of_reachableFromZero hspec.1.2.2).1, hspec.2.2⟩

/-- The extremal matrix `extremalMatrix ρ ℱ` has positive size. -/
theorem pos_size_extremalMatrix {ℱ : (i : ι) → MixedGraph (U i)}
    (hgt1 : 1 < familyTuranDensityCoeff ℱ) (hfin : familyTuranDensityCoeff ℱ ≠ ⊤)
    {ρ : ℝ} (hρ : 1 < ρ) : 0 < (extremalMatrix ρ ℱ).1 :=
  (extremalMatrix_spec hgt1 hfin hρ).1.1

/-- The extremal matrix `extremalMatrix ρ ℱ` is condensed with respect to `ρ`. -/
theorem isCondensed_extremalMatrix {ℱ : (i : ι) → MixedGraph (U i)}
    (hgt1 : 1 < familyTuranDensityCoeff ℱ) (hfin : familyTuranDensityCoeff ℱ ≠ ⊤)
    {ρ : ℝ} (hρ : 1 < ρ) : (extremalMatrix ρ ℱ).2.IsCondensed ρ :=
  (extremalMatrix_spec hgt1 hfin hρ).1

/-- The extremal matrix `extremalMatrix ρ ℱ` is `ℱ`-free. -/
theorem isFamilyFree_extremalMatrix {ℱ : (i : ι) → MixedGraph (U i)}
    (hgt1 : 1 < familyTuranDensityCoeff ℱ) (hfin : familyTuranDensityCoeff ℱ ≠ ⊤)
    {ρ : ℝ} (hρ : 1 < ρ) : (extremalMatrix ρ ℱ).2.IsFamilyFree ℱ :=
  (extremalMatrix_spec hgt1 hfin hρ).2.1

/-- Every maximal matrix graph `(extremalMatrix ρ ℱ).2.maxMatrixGraph ρ n` is `ℱ`-free. -/
theorem isFamilyFree_maxMatrixGraph_extremalMatrix {ℱ : (i : ι) → MixedGraph (U i)}
    (hgt1 : 1 < familyTuranDensityCoeff ℱ) (hfin : familyTuranDensityCoeff ℱ ≠ ⊤)
    {ρ : ℝ} (hρ : 1 < ρ) (n : ℕ) :
    IsFamilyFree ℱ ((extremalMatrix ρ ℱ).2.maxMatrixGraph ρ n) :=
  (isFamilyFree_extremalMatrix hgt1 hfin hρ).isFamilyFree_matrixGraph _

/-- Either `extremalMatrix ρ ℱ = ⟨1, cliqueOne⟩` or every diagonal entry of its undirected part
is `0`. -/
theorem extremalMatrix_eq_cliqueOne_or_diag_zero {ℱ : (i : ι) → MixedGraph (U i)}
    (hgt1 : 1 < familyTuranDensityCoeff ℱ) (hfin : familyTuranDensityCoeff ℱ ≠ ⊤)
    {ρ : ℝ} (hρ : 1 < ρ) :
    extremalMatrix ρ ℱ = ⟨1, MixedAdjMatrix.cliqueOne⟩ ∨
      ∀ i, (extremalMatrix ρ ℱ).2.U i i = 0 :=
  (extremalMatrix_spec hgt1 hfin hρ).2.2.1

/-- When `1 < familyTuranDensityCoeff ℱ < ⊤` and `1 < ρ`, `maxMinWeightedDegree ρ ℱ n / n`
converges to `(extremalMatrix ρ ℱ).2.density ρ`. -/
theorem tendsto_maxMinWeightedDegree_div_extremalMatrix {ℱ : (i : ι) → MixedGraph (U i)}
    (hgt1 : 1 < familyTuranDensityCoeff ℱ) (hfin : familyTuranDensityCoeff ℱ ≠ ⊤)
    {ρ : ℝ} (hρ : 1 < ρ) :
    Tendsto (fun n : ℕ ↦ maxMinWeightedDegree ρ ℱ n / (n : ℝ))
      atTop (𝓝 ((extremalMatrix ρ ℱ).2.density ρ)) :=
  (extremalMatrix_spec hgt1 hfin hρ).2.2.2

/-- **Extremal matrix lemma**: when `1 < familyTuranDensityCoeff ℱ < ⊤` and `1 < ρ`, the sequence of
maximal matrix graphs of `extremalMatrix ρ ℱ` (relabeled onto `Fin n`) is asymptotically extremal
for `ℱ` with respect to `ρ`. -/
theorem isAsymptoticallyExtremal_extremalMatrix {ℱ : (i : ι) → MixedGraph (U i)}
    (hgt1 : 1 < familyTuranDensityCoeff ℱ) (hfin : familyTuranDensityCoeff ℱ ≠ ⊤)
    {ρ : ℝ} (hρ : 1 < ρ) :
    IsAsymptoticallyExtremal ρ ℱ
      (fun n : ℕ ↦ (extremalMatrix ρ ℱ).2.maxMatrixGraphFin ρ n) := by
  let B := extremalMatrix ρ ℱ
  have hr_pos : 0 < B.1 := pos_size_extremalMatrix hgt1 hfin hρ
  refine ⟨fun n _ ↦ (Iso.isFamilyFree_iff (B.2.maxMatrixGraphFinIso hr_pos ρ n)).mp
    (isFamilyFree_maxMatrixGraph_extremalMatrix hgt1 hfin hρ n), fun ε hε ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := exists_induce_minWeightedDegree_gt hρ (B.2.density_nonneg ρ) hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((B.2.tendsto_weightedEdgeCount_maxMatrixGraph_div_sq hr_pos ρ).eventually
      (Ioi_mem_nhds (by linarith : (B.2.density ρ - ε / 2) / 2 < B.2.density ρ / 2)))
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    ((tendsto_maxMinWeightedDegree_div_extremalMatrix hgt1 hfin hρ).eventually
      (Iic_mem_nhds (by linarith : B.2.density ρ < B.2.density ρ + ε / 2)))
  let c₀ : ℝ := Real.sqrt (ε / (2 * ρ))
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (div_pos hε (by linarith))
  let N₂ : ℕ := ⌈((max K₁ 1 : ℕ) : ℝ) / c₀⌉₊ + 1
  filter_upwards [eventually_ge_atTop (max N₁ (max n₀ (max N₂ 1)))] with n hn G hwt hG_free
  have hnN₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hnn₀ : n₀ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnN₂ : N₂ ≤ n :=
    ((le_max_left N₂ 1).trans (le_max_right _ _)).trans (le_max_right _ _) |>.trans hn
  have hB_wt_lb : (B.2.density ρ - ε / 2) * ((n : ℝ) ^ 2 / 2) <
      weightedEdgeCount ρ (B.2.maxMatrixGraphFin ρ n) := by
    rw [← (Iso.weightedEdgeCount_eq (B.2.maxMatrixGraphFinIso hr_pos ρ n) ρ)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith [(lt_div_iff₀ (sq_pos_of_pos hn_pos)).mp (hN₁ n hnN₁)]
  obtain ⟨S, hSne, hS_card, hS_deg⟩ := hn₀ (Fin n) (by simpa [Fintype.card_fin] using hnn₀) G
    (by rw [Fintype.card_fin]; linarith)
  have hK₁_le_S : max K₁ 1 ≤ S.card := by
    have h1 : ((max K₁ 1 : ℕ) : ℝ) ≤ c₀ * (N₂ : ℝ) :=
      (div_le_iff₀' hc₀).mp ((Nat.le_ceil _).trans (by dsimp only [N₂]; push_cast; linarith))
    have h2 : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN₂
    have hcard_n : c₀ * (n : ℝ) ≤ (S.card : ℝ) := by simpa [Fintype.card_fin] using hS_card
    exact_mod_cast h1.trans ((mul_le_mul_of_nonneg_left h2 hc₀.le).trans hcard_n)
  have hS_pos : 0 < S.card := by omega
  have : Nonempty S := Finset.Nonempty.coe_sort hSne
  obtain ⟨v, hv_min⟩ := exists_weightedDegree_eq_minWeightedDegree ρ (G.induce (S : Set (Fin n)))
  have hS_min : (B.2.density ρ + ε / 2) * (S.card : ℝ) < maxMinWeightedDegree ρ ℱ S.card :=
    lt_of_lt_of_le (hv_min ▸ hS_deg v) (maxMinWeightedDegree_ge_of_isFamilyFree hS_pos
      (Fintype.card_coe S) (fun i ↦ (hG_free i).anti (G.induce_isContained (S : Set (Fin n))))
      fun w ↦ minWeightedDegree_le ρ (G.induce (S : Set (Fin n))) w)
  have hdiv_gt := (lt_div_iff₀ (Nat.cast_pos.mpr hS_pos : (0 : ℝ) < (S.card : ℝ))).mpr hS_min
  linarith [hK₁ S.card ((le_max_left K₁ 1).trans hK₁_le_S)]

/-- Maximum `ρ`-weighted edge density `max_{v(G) = n, ℱ-free} w_ρ(G) / binom(n, 2)` (`0` when no
`n`-vertex `ℱ`-free mixed graph exists). -/
noncomputable def maxWeightedDensity (ρ : ℝ) (ℱ : (i : ι) → MixedGraph (U i)) (n : ℕ) : ℝ := by
  classical
  let S : Finset (MixedGraph (Fin n)) := Finset.univ.filter (IsFamilyFree ℱ)
  exact if h : S.Nonempty then S.sup' h (fun G ↦ weightedDensity ρ G) else 0

lemma maxWeightedDensity_def (ρ : ℝ) (ℱ : (i : ι) → MixedGraph (U i)) (n : ℕ) :
    maxWeightedDensity ρ ℱ n =
      sSup ((fun G : MixedGraph (Fin n) ↦ weightedDensity ρ G) ''
        {G : MixedGraph (Fin n) | IsFamilyFree ℱ G}) := by
  classical
  let S : Finset (MixedGraph (Fin n)) := Finset.univ.filter (IsFamilyFree ℱ)
  change (if h : S.Nonempty then S.sup' h (fun G ↦ weightedDensity ρ G) else 0) = _
  split_ifs with hS
  · obtain ⟨G₀, hG₀S, hG₀max⟩ := Finset.exists_max_image S (fun G ↦ weightedDensity ρ G) hS
    rw [le_antisymm (Finset.sup'_le hS _ fun G hG ↦ hG₀max G hG) (Finset.le_sup' _ hG₀S)]
    exact le_antisymm
      (le_csSup ⟨weightedDensity ρ G₀, fun _ ⟨G, hG, hEq⟩ ↦ hEq ▸ hG₀max G
        (Finset.mem_filter.mpr ⟨Finset.mem_univ G, hG⟩)⟩ ⟨G₀, (Finset.mem_filter.mp hG₀S).2, rfl⟩)
      (csSup_le ⟨_, ⟨G₀, (Finset.mem_filter.mp hG₀S).2, rfl⟩⟩ fun _ ⟨G, hG, hEq⟩ ↦
        hEq ▸ hG₀max G (Finset.mem_filter.mpr ⟨Finset.mem_univ G, hG⟩))
  · have hemp : ((fun G : MixedGraph (Fin n) ↦ weightedDensity ρ G) ''
        {G : MixedGraph (Fin n) | IsFamilyFree ℱ G}) = ∅ := by
      ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨G, hG, -⟩; exact hS ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ G, hG⟩⟩
    rw [hemp, Real.sSup_empty]

/-- Every `ℱ`-free `G : MixedGraph (Fin n)` satisfies
`weightedDensity ρ G ≤ maxWeightedDensity ρ ℱ n`. -/
theorem weightedDensity_le_maxWeightedDensity (ρ : ℝ) {ℱ : (i : ι) → MixedGraph (U i)}
    {n : ℕ} {G : MixedGraph (Fin n)} (hG : IsFamilyFree ℱ G) :
    weightedDensity ρ G ≤ maxWeightedDensity ρ ℱ n := by
  classical
  let S : Finset (MixedGraph (Fin n)) := Finset.univ.filter (IsFamilyFree ℱ)
  have hmem : G ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ G, hG⟩
  change weightedDensity ρ G ≤ if h : S.Nonempty then S.sup' h _ else 0
  split_ifs with hS
  exacts [Finset.le_sup' (fun H ↦ weightedDensity ρ H) hmem, absurd ⟨G, hmem⟩ hS]

/-- Whenever an `n`-vertex `ℱ`-free mixed graph exists, some `G : MixedGraph (Fin n)` attains
`maxWeightedDensity ρ ℱ n`. -/
theorem exists_isFamilyFree_weightedDensity_eq_maxWeightedDensity (ρ : ℝ)
    {ℱ : (i : ι) → MixedGraph (U i)} {n : ℕ}
    (hex : ∃ G : MixedGraph (Fin n), IsFamilyFree ℱ G) :
    ∃ G : MixedGraph (Fin n),
      IsFamilyFree ℱ G ∧ weightedDensity ρ G = maxWeightedDensity ρ ℱ n := by
  classical
  obtain ⟨G₁, hG₁⟩ := hex
  let S : Finset (MixedGraph (Fin n)) := Finset.univ.filter (IsFamilyFree ℱ)
  have hS : S.Nonempty := ⟨G₁, Finset.mem_filter.mpr ⟨Finset.mem_univ G₁, hG₁⟩⟩
  obtain ⟨G, hGS, hGmax⟩ := Finset.exists_max_image S (fun H ↦ weightedDensity ρ H) hS
  refine ⟨G, (Finset.mem_filter.mp hGS).2, ?_⟩
  change weightedDensity ρ G = if h : S.Nonempty then S.sup' h _ else 0
  simp only [hS, ↓reduceDIte]
  exact le_antisymm (Finset.le_sup' _ hGS) (Finset.sup'_le hS _ fun H hH ↦ hGmax H hH)

/-- For every `ε > 0`, eventually every `ℱ`-free `G : MixedGraph (Fin n)` satisfies
`weightedDensity ρ G ≤ (extremalMatrix ρ ℱ).2.density ρ + ε`. -/
theorem weightedDensity_eventually_le_extremalMatrix {ℱ : (i : ι) → MixedGraph (U i)}
    (hgt1 : 1 < familyTuranDensityCoeff ℱ) (hfin : familyTuranDensityCoeff ℱ ≠ ⊤)
    {ρ : ℝ} (hρ : 1 < ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ G : MixedGraph (Fin n),
      IsFamilyFree ℱ G → weightedDensity ρ G ≤ (extremalMatrix ρ ℱ).2.density ρ + ε := by
  let B := extremalMatrix ρ ℱ
  have hr_pos : 0 < B.1 := pos_size_extremalMatrix hgt1 hfin hρ
  obtain ⟨_, hExt⟩ := isAsymptoticallyExtremal_extremalMatrix hgt1 hfin hρ
  have hlim : Tendsto (fun n : ℕ ↦ weightedDensity ρ (B.2.maxMatrixGraphFin ρ n))
      atTop (𝓝 (B.2.density ρ)) :=
    (B.2.tendsto_weightedDensity_maxMatrixGraph hr_pos ρ).congr fun n ↦
      Iso.weightedDensity_eq (B.2.maxMatrixGraphFinIso hr_pos ρ n) ρ
  filter_upwards [hExt (ε / 8) (by positivity),
    hlim.eventually (Iic_mem_nhds (by linarith : B.2.density ρ < B.2.density ρ + ε / 2)),
    eventually_ge_atTop 2] with n hn1 hn2 hn_ge2 G hG
  have hwt : weightedEdgeCount ρ G ≤
      weightedEdgeCount ρ (B.2.maxMatrixGraphFin ρ n) + (ε / 8) * (n : ℝ) ^ 2 := by
    by_contra hlt; push Not at hlt; exact hn1 G hlt hG
  have hchoose_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn_ge2)
  have hsq_le : (n : ℝ) ^ 2 ≤ 4 * (n.choose 2 : ℝ) := by
    have hch : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have h2 : n * n ≤ n * (2 * (n - 1)) := Nat.mul_le_mul_left n (by omega)
    exact_mod_cast (by rw [sq]; linarith : n ^ 2 ≤ 4 * n.choose 2)
  rw [weightedDensity_def, Fintype.card_fin, div_le_iff₀ hchoose_pos]
  have hB_eq : weightedEdgeCount ρ (B.2.maxMatrixGraphFin ρ n) =
      weightedDensity ρ (B.2.maxMatrixGraphFin ρ n) * (n.choose 2 : ℝ) := by
    simpa [Fintype.card_fin] using
      (weightedDensity_mul_choose_two ρ (B.2.maxMatrixGraphFin ρ n) (by simpa using hn_ge2)).symm
  nlinarith

/-- For every `ε > 0`, eventually there exists an `ℱ`-free `G : MixedGraph (Fin n)` with
`(extremalMatrix ρ ℱ).2.density ρ - ε ≤ weightedDensity ρ G`. -/
theorem exists_isFamilyFree_weightedDensity_ge_extremalMatrix {ℱ : (i : ι) → MixedGraph (U i)}
    (hgt1 : 1 < familyTuranDensityCoeff ℱ) (hfin : familyTuranDensityCoeff ℱ ≠ ⊤)
    {ρ : ℝ} (hρ : 1 < ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ G : MixedGraph (Fin n),
      IsFamilyFree ℱ G ∧ (extremalMatrix ρ ℱ).2.density ρ - ε ≤ weightedDensity ρ G := by
  let B := extremalMatrix ρ ℱ
  have hr_pos : 0 < B.1 := pos_size_extremalMatrix hgt1 hfin hρ
  have hlim : Tendsto (fun n : ℕ ↦ weightedDensity ρ (B.2.maxMatrixGraphFin ρ n))
      atTop (𝓝 (B.2.density ρ)) :=
    (B.2.tendsto_weightedDensity_maxMatrixGraph hr_pos ρ).congr fun n ↦
      Iso.weightedDensity_eq (B.2.maxMatrixGraphFinIso hr_pos ρ n) ρ
  filter_upwards [hlim.eventually
    (Ici_mem_nhds (by linarith : B.2.density ρ - ε < B.2.density ρ))] with n hn
  exact ⟨B.2.maxMatrixGraphFin ρ n,
    (Iso.isFamilyFree_iff (B.2.maxMatrixGraphFinIso hr_pos ρ n)).mp
      (isFamilyFree_maxMatrixGraph_extremalMatrix hgt1 hfin hρ n), hn⟩

/-- `maxWeightedDensity ρ ℱ n` converges to `(extremalMatrix ρ ℱ).2.density ρ`. -/
theorem tendsto_maxWeightedDensity_extremalMatrix {ℱ : (i : ι) → MixedGraph (U i)}
    (hgt1 : 1 < familyTuranDensityCoeff ℱ) (hfin : familyTuranDensityCoeff ℱ ≠ ⊤)
    {ρ : ℝ} (hρ : 1 < ρ) :
    Tendsto (fun n : ℕ ↦ maxWeightedDensity ρ ℱ n) atTop
      (𝓝 ((extremalMatrix ρ ℱ).2.density ρ)) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((weightedDensity_eventually_le_extremalMatrix hgt1 hfin hρ (ε := ε / 2) (by positivity)).and
      (exists_isFamilyFree_weightedDensity_ge_extremalMatrix hgt1 hfin hρ (ε := ε / 2)
        (by positivity)))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hub, G₀, hG₀free, hG₀lb⟩ := hN n hn
  obtain ⟨G₁, hG₁free, hG₁eq⟩ := exists_isFamilyFree_weightedDensity_eq_maxWeightedDensity ρ
    (exists_isFamilyFree_of_familyTuranDensityCoeff_ne_top hfin n)
  have hle_max := weightedDensity_le_maxWeightedDensity ρ hG₀free
  have hmax_le := hG₁eq ▸ hub G₁ hG₁free
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Extremal density limit**: when `1 < familyTuranDensityCoeff ℱ < ⊤` and `1 < ρ`,
`limsup_{n → ∞} maxWeightedDensity ρ ℱ n = (extremalMatrix ρ ℱ).2.density ρ`. -/
theorem limsup_max_weightedDensity_eq_extremalMatrix {ℱ : (i : ι) → MixedGraph (U i)}
    (hgt1 : 1 < familyTuranDensityCoeff ℱ) (hfin : familyTuranDensityCoeff ℱ ≠ ⊤)
    {ρ : ℝ} (hρ : 1 < ρ) :
    limsup (fun n : ℕ ↦ maxWeightedDensity ρ ℱ n) atTop =
      (extremalMatrix ρ ℱ).2.density ρ :=
  (tendsto_maxWeightedDensity_extremalMatrix hgt1 hfin hρ).limsup_eq

/-- Every `ℱ`-free mixed adjacency matrix `B` satisfies
`B.density ρ ≤ (extremalMatrix ρ ℱ).2.density ρ`. -/
theorem density_le_extremalMatrix_of_isFamilyFree {ℱ : (i : ι) → MixedGraph (U i)}
    (hgt1 : 1 < familyTuranDensityCoeff ℱ) (hfin : familyTuranDensityCoeff ℱ ≠ ⊤)
    {ρ : ℝ} (hρ : 1 < ρ) {s : ℕ} {B : MixedAdjMatrix s} (hB : B.IsFamilyFree ℱ) :
    B.density ρ ≤ (extremalMatrix ρ ℱ).2.density ρ := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hemp : Set.range (fun y : Convexity.StdSimplex ℝ (Fin 0) ↦ B.quadForm ρ y.weights) =
        ∅ := by
      ext x; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
      rintro ⟨y, _⟩; exact Fin.elim0 y.nonempty.some
    rw [MixedAdjMatrix.density_def, hemp, Real.sSup_empty]
    exact (extremalMatrix ρ ℱ).2.density_nonneg ρ
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨n, hn1, hn2⟩ := ((B.tendsto_weightedDensity_maxMatrixGraph hs ρ).eventually
      (Ioi_mem_nhds (by linarith : B.density ρ - ε / 2 < B.density ρ))).and
      ((weightedDensity_eventually_le_extremalMatrix hgt1 hfin hρ (ε := ε / 2)
        (by positivity)).and (eventually_ge_atTop 1)) |>.exists
    have hle := hn2.1 (B.maxMatrixGraphFin ρ n)
      ((Iso.isFamilyFree_iff (B.maxMatrixGraphFinIso hs ρ n)).mp (hB.isFamilyFree_matrixGraph _))
    rw [← Iso.weightedDensity_eq (B.maxMatrixGraphFinIso hs ρ n) ρ] at hle
    linarith

end ExtremalMatrixAndLimsup

end Papers.arxiv_2210_12888
