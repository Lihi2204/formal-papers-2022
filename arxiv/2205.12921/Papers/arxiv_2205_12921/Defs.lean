module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Bowen, "Monochromatic products and
   sums in 2-colorings of N", arXiv:2205.12921, https://arxiv.org/abs/2205.12921, DOI:
   https://doi.org/10.1016/j.aim.2024.110095. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.Folkman
public import PaperLib.Combinatorics.Ramsey.ProductSumHindman

/-!
# Shared Definitions and Background Statements for arXiv:2205.12921

Formalizes the core predicates, configuration statements, and Section 1–3 background wrappers for
Matt Bowen, *"Monochromatic products and sums in $2$-colorings of $\mathbb{N}$"*
(`arXiv:2205.12921`, *Advances in Mathematics*, 2025; note that $\mathbb{N}$ in the paper denotes
the positive integers $\mathbb{N}^+$, modeled canonically as `ℕ+`).

## Main declarations

- `HasMonoQuad`, `HasMonoSumProdChain`, `HasMonoMoreiraConfig`, `IsLocallyBalanced`,
  `IsLocallyBalancedColoring`: canonical predicates on `ℕ+` for monochromatic `{x, y, x*y, x+y}`
  configurations, `{x_i, ∏_{j ≤ i} x_j, ∑ x_j}` chains, Moreira configurations, and locally
  balanced 2-colorings.
- `HasLiteralLocalConfigZero`, `HasLiteralLocalConfigOne`: literal 0-indexed and 1-indexed forms of
  the misprinted configuration in `Theorem 1.6` (`\label{thm:local}`, `main.tex:142`).
- `Conjecture1PNat`, `conjecture1PNat_iff_hindmanPairSumProdConjecture`: Hindman's sum-product
  conjecture on `ℕ+` and equivalence with
  `Combinatorics.HindmanPairSumProdConjecture`.
- `isLocallyBalancedColoring_or_exists_isThickSet`,
  `IsLocallyBalanced.exists_isMinimalMulLeftIdeal_mem`,
  `isAddSemigroupPiecewiseSyndetic_of_isSyndeticSet`: locally balanced 2-coloring decomposition and
  multiplicative-syndetic to additive-piecewise-syndetic bridge.
- `thm_1_3_moreira`, `thm_1_4_pos`, `lem_2_1_mi`, `def_2_2_repaired`, `lem_2_3_ps_1`,
  `lem_2_3_ps_1_cover`, `lem_2_3_ps_2`, `lem_2_3_ps_3`, `thm_2_4_ip_vdw`, `thm_3_1_pos_plus`,
  `thm_3_2_pos_plus_plus`, `cor_3_3_central_pos`: Section 1–3 background theorems from
  `StoneCechSemigroup` and `ProductSumHindman` instantiated inside `Papers.arxiv_2205_12921`.

## Source correspondence

- `Conjecture 1` (`\label{conjecture}`, `main.tex:88-90`): `Conjecture1PNat`,
  `conjecture1PNat_iff_hindmanPairSumProdConjecture`.
- `Theorem 1.3` (`\label{M}`, Moreira's Theorem, `main.tex:116-118`): `HasMonoMoreiraConfig`,
  `thm_1_3_moreira`.
- `Theorem 1.4` (`\label{pos}`, `main.tex:122-124`): `thm_1_4_pos`.
- Locally balanced definition (`main.tex:128`): `IsLocallyBalanced`, `IsLocallyBalancedColoring`,
  `isLocallyBalancedColoring_or_exists_isThickSet`.
- `Theorem 1.6` (`\label{thm:local}`, `main.tex:141-143`): `HasLiteralLocalConfigZero`,
  `HasLiteralLocalConfigOne`.
- `Lemma 2.1` (`\label{mi}`, `main.tex:161-163`): `lem_2_1_mi`.
- `Definition 2.2` (`main.tex:167-178`): `def_2_2_repaired`.
- `Lemma 2.3` (`\label{lem:ps}`, `main.tex:182-193`): `lem_2_3_ps_1`, `lem_2_3_ps_1_cover`,
  `lem_2_3_ps_2`, `lem_2_3_ps_3`.
- `Theorem 2.4` (`\label{thm:poly}`, `main.tex:197-200`): `thm_2_4_ip_vdw`.
- `Theorem 3.1` (`\label{pos+}`, `main.tex:211-227`): `thm_3_1_pos_plus`.
- `Theorem 3.2` (`\label{pos++}`, `main.tex:230-238`): `thm_3_2_pos_plus_plus`.
- `Corollary 3.3` (`\label{central pos}`, `main.tex:242-250`): `cor_3_3_central_pos`.

## Formalization Notes

- `Definition 2.2(3)` (`main.tex:172`) prints "intersection of a thick set and a *piecewise
  syndetic* set" instead of *syndetic* set; `def_2_2_repaired` exposes the standard characterization
  with `Set.IsSyndeticSet` and `Set.IsThickSet`, and `ErrataWitness.lean` refutes the literal
  wording.
- `Theorem 1.6` (`\label{thm:local}`, `main.tex:142`) has literal index typos
  (`\prod_{j≤i} x_i + \sum_{j<i≤n} c_j x_j`) and omitted universal quantifiers (`∀ n k`), captured
  verbatim by `HasLiteralLocalConfigZero` and `HasLiteralLocalConfigOne` and refuted in
  `ErrataWitness.lean`; `LocallyBalanced.lean` proves the repaired version `thm_1_6_local_repaired`.
-/

public section

namespace Papers.arxiv_2205_12921

open Filter Function Set

/-! ### 1. Core Configuration Predicates and Locally Balanced Colorings -/

/-- Monochromaticity of `{x, y, x * y, x + y}` in color `col` for `c : ℕ+ → κ`. -/
def HasMonoQuad {κ : Type*} (c : ℕ+ → κ) (col : κ) (x y : ℕ+) : Prop :=
  c x = col ∧ c y = col ∧ c (x * y) = col ∧ c (x + y) = col

/-- Definitional unfolding of `HasMonoQuad`. -/
lemma hasMonoQuad_def {κ : Type*} (c : ℕ+ → κ) (col : κ) (x y : ℕ+) :
    HasMonoQuad c col x y =
      (c x = col ∧ c y = col ∧ c (x * y) = col ∧ c (x + y) = col) := by rfl

/-- Characterization of `HasMonoQuad`. -/
@[simp, grind =]
lemma hasMonoQuad_iff {κ : Type*} {c : ℕ+ → κ} {col : κ} {x y : ℕ+} :
    HasMonoQuad c col x y ↔ c x = col ∧ c y = col ∧ c (x * y) = col ∧ c (x + y) = col := Iff.rfl

/-- Monochromaticity of `{x i, ∏_{j ≤ i} x j, ∑ j, x j : i : Fin n}` in color `col` for
`c : ℕ+ → κ` (`1 ≤ n` ensures `∑ j, x j` lies in `ℕ+`). -/
def HasMonoSumProdChain {κ : Type*} (c : ℕ+ → κ) (col : κ) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → ℕ+) : Prop :=
  (∀ i : Fin n, c (x i) = col) ∧
    (∀ i : Fin n, c (∏ j ∈ Finset.univ.filter (· ≤ i), x j) = col) ∧
    c ⟨∑ j : Fin n, (x j : ℕ), Finset.sum_pos (fun j _ ↦ (x j).pos)
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩⟩ = col

/-- Definitional unfolding of `HasMonoSumProdChain`. -/
lemma hasMonoSumProdChain_def {κ : Type*} (c : ℕ+ → κ) (col : κ) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → ℕ+) :
    HasMonoSumProdChain c col hn x =
      ((∀ i : Fin n, c (x i) = col) ∧
        (∀ i : Fin n, c (∏ j ∈ Finset.univ.filter (· ≤ i), x j) = col) ∧
        c ⟨∑ j : Fin n, (x j : ℕ), Finset.sum_pos (fun j _ ↦ (x j).pos)
          ⟨⟨0, hn⟩, Finset.mem_univ _⟩⟩ = col) := by rfl

/-- Characterization of `HasMonoSumProdChain`. -/
@[simp, grind =]
lemma hasMonoSumProdChain_iff {κ : Type*} {c : ℕ+ → κ} {col : κ} {n : ℕ} {hn : 1 ≤ n}
    {x : Fin n → ℕ+} :
    HasMonoSumProdChain c col hn x ↔
      (∀ i : Fin n, c (x i) = col) ∧
        (∀ i : Fin n, c (∏ j ∈ Finset.univ.filter (· ≤ i), x j) = col) ∧
        c ⟨∑ j : Fin n, (x j : ℕ), Finset.sum_pos (fun j _ ↦ (x j).pos)
          ⟨⟨0, hn⟩, Finset.mem_univ _⟩⟩ = col := Iff.rfl

/-- Monochromaticity of the Moreira configuration
`{∏_{j ≤ i} x j + ∑_{i < j} d j * x j : i : Fin n, ∀ j, d j ≤ k}` in color `col`. -/
def HasMonoMoreiraConfig {κ : Type*} (c : ℕ+ → κ) (col : κ) {n : ℕ} (k : ℕ)
    (x : Fin n → ℕ+) : Prop :=
  ∀ (i : Fin n) (d : Fin n → ℕ), (∀ j, d j ≤ k) →
    c ⟨((∏ j ∈ Finset.univ.filter (· ≤ i), x j : ℕ+) : ℕ) +
        ∑ j ∈ Finset.univ.filter (i < ·), d j * (x j : ℕ),
      Nat.add_pos_left (∏ j ∈ Finset.univ.filter (· ≤ i), x j).pos _⟩ = col

/-- Definitional unfolding of `HasMonoMoreiraConfig`. -/
lemma hasMonoMoreiraConfig_def {κ : Type*} (c : ℕ+ → κ) (col : κ) {n : ℕ} (k : ℕ)
    (x : Fin n → ℕ+) :
    HasMonoMoreiraConfig c col k x =
      (∀ (i : Fin n) (d : Fin n → ℕ), (∀ j, d j ≤ k) →
        c ⟨((∏ j ∈ Finset.univ.filter (· ≤ i), x j : ℕ+) : ℕ) +
            ∑ j ∈ Finset.univ.filter (i < ·), d j * (x j : ℕ),
          Nat.add_pos_left (∏ j ∈ Finset.univ.filter (· ≤ i), x j).pos _⟩ = col) := by rfl

/-- Characterization of `HasMonoMoreiraConfig`. -/
@[simp, grind =]
lemma hasMonoMoreiraConfig_iff {κ : Type*} {c : ℕ+ → κ} {col : κ} {n : ℕ} {k : ℕ}
    {x : Fin n → ℕ+} :
    HasMonoMoreiraConfig c col k x ↔
      ∀ (i : Fin n) (d : Fin n → ℕ), (∀ j, d j ≤ k) →
        c ⟨((∏ j ∈ Finset.univ.filter (· ≤ i), x j : ℕ+) : ℕ) +
            ∑ j ∈ Finset.univ.filter (i < ·), d j * (x j : ℕ),
          Nat.add_pos_left (∏ j ∈ Finset.univ.filter (· ≤ i), x j).pos _⟩ = col := Iff.rfl

/-- A 2-covering `C₀ ∪ C₁ = Set.univ` of `ℕ+` is locally balanced if there exist a
multiplicatively thick set `T` and multiplicatively syndetic sets `S₀, S₁` with
`S₀ ∩ T ⊆ C₀` and `S₁ ∩ T ⊆ C₁`. -/
def IsLocallyBalanced (C₀ C₁ : Set ℕ+) : Prop :=
  C₀ ∪ C₁ = Set.univ ∧
    ∃ T S₀ S₁ : Set ℕ+,
      Set.IsThickSet T ∧ Set.IsSyndeticSet S₀ ∧ Set.IsSyndeticSet S₁ ∧
        S₀ ∩ T ⊆ C₀ ∧ S₁ ∩ T ⊆ C₁

/-- Definitional unfolding of `IsLocallyBalanced`. -/
lemma isLocallyBalanced_def (C₀ C₁ : Set ℕ+) :
    IsLocallyBalanced C₀ C₁ =
      (C₀ ∪ C₁ = Set.univ ∧
        ∃ T S₀ S₁ : Set ℕ+,
          Set.IsThickSet T ∧ Set.IsSyndeticSet S₀ ∧ Set.IsSyndeticSet S₁ ∧
            S₀ ∩ T ⊆ C₀ ∧ S₁ ∩ T ⊆ C₁) := by rfl

/-- Characterization of `IsLocallyBalanced`. -/
@[simp, grind =]
lemma isLocallyBalanced_iff {C₀ C₁ : Set ℕ+} :
    IsLocallyBalanced C₀ C₁ ↔
      C₀ ∪ C₁ = Set.univ ∧
        ∃ T S₀ S₁ : Set ℕ+,
          Set.IsThickSet T ∧ Set.IsSyndeticSet S₀ ∧ Set.IsSyndeticSet S₁ ∧
            S₀ ∩ T ⊆ C₀ ∧ S₁ ∩ T ⊆ C₁ := Iff.rfl

/-- Symmetry of `IsLocallyBalanced` in its two color classes. -/
theorem IsLocallyBalanced.symm {C₀ C₁ : Set ℕ+} (h : IsLocallyBalanced C₀ C₁) :
    IsLocallyBalanced C₁ C₀ := by
  obtain ⟨hcov, T, S₀, S₁, hT, hS₀, hS₁, h0, h1⟩ := isLocallyBalanced_iff.mp h
  exact isLocallyBalanced_iff.mpr
    ⟨Set.union_comm C₀ C₁ ▸ hcov, T, S₁, S₀, hT, hS₁, hS₀, h1, h0⟩

/-- A 2-coloring `c : ℕ+ → Fin 2` is locally balanced if its color classes
`{n | c n = 0}` and `{n | c n = 1}` satisfy `IsLocallyBalanced`. -/
def IsLocallyBalancedColoring (c : ℕ+ → Fin 2) : Prop :=
  IsLocallyBalanced {n : ℕ+ | c n = 0} {n : ℕ+ | c n = 1}

/-- Definitional unfolding of `IsLocallyBalancedColoring`. -/
lemma isLocallyBalancedColoring_def (c : ℕ+ → Fin 2) :
    IsLocallyBalancedColoring c =
      IsLocallyBalanced {n : ℕ+ | c n = 0} {n : ℕ+ | c n = 1} := by rfl

/-- Characterization of `IsLocallyBalancedColoring`. -/
@[simp, grind =]
lemma isLocallyBalancedColoring_iff {c : ℕ+ → Fin 2} :
    IsLocallyBalancedColoring c ↔
      IsLocallyBalanced {n : ℕ+ | c n = 0} {n : ℕ+ | c n = 1} := Iff.rfl

/-- Every 2-coloring `c : ℕ+ → Fin 2` either has a multiplicatively thick color class or is
locally balanced. -/
theorem isLocallyBalancedColoring_or_exists_isThickSet (c : ℕ+ → Fin 2) :
    IsLocallyBalancedColoring c ∨
      Set.IsThickSet {n : ℕ+ | c n = 0} ∨ Set.IsThickSet {n : ℕ+ | c n = 1} := by
  by_cases h0 : Set.IsThickSet {n : ℕ+ | c n = 0}
  · exact Or.inr (Or.inl h0)
  · by_cases h1 : Set.IsThickSet {n : ℕ+ | c n = 1}
    · exact Or.inr (Or.inr h1)
    · left
      have hc0 : ({n : ℕ+ | c n = 0} : Set ℕ+)ᶜ = {n : ℕ+ | c n = 1} := by
        ext n; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Fin.ext_iff]
        have hlt := (c n).isLt; change (c n).1 ≠ 0 ↔ (c n).1 = 1; omega
      have hc1 : ({n : ℕ+ | c n = 1} : Set ℕ+)ᶜ = {n : ℕ+ | c n = 0} := by
        ext n; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Fin.ext_iff]
        have hlt := (c n).isLt; change (c n).1 ≠ 1 ↔ (c n).1 = 0; omega
      have hs0 : Set.IsSyndeticSet {n : ℕ+ | c n = 0} :=
        Set.isSyndeticSet_iff_not_isThickSet_compl.mpr (hc0 ▸ h1)
      have hs1 : Set.IsSyndeticSet {n : ℕ+ | c n = 1} :=
        Set.isSyndeticSet_iff_not_isThickSet_compl.mpr (hc1 ▸ h0)
      have hcov : {n : ℕ+ | c n = 0} ∪ {n : ℕ+ | c n = 1} = Set.univ := by
        ext n; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, Fin.ext_iff]
        have hlt := (c n).isLt; change (c n).1 = 0 ∨ (c n).1 = 1; omega
      exact isLocallyBalancedColoring_iff.mpr
        (isLocallyBalanced_iff.mpr ⟨hcov, Set.univ, {n | c n = 0}, {n | c n = 1},
          Set.isThickSet_univ, hs0, hs1, Set.inter_subset_left, Set.inter_subset_left⟩)

/-- For any locally balanced 2-covering `C₀ ∪ C₁ = Set.univ` of `ℕ+`, there exist a minimal
multiplicative left ideal `L` and an idempotent `e ∈ L` such that either `C₀ ∈ e` and `C₁ ∈ p`
for some `p ∈ L`, or `C₁ ∈ e` and `C₀ ∈ p` for some `p ∈ L`. -/
theorem IsLocallyBalanced.exists_isMinimalMulLeftIdeal_mem {C₀ C₁ : Set ℕ+}
    (hbal : IsLocallyBalanced C₀ C₁) :
    ∃ (L : Set (Ultrafilter ℕ+)) (e : Ultrafilter ℕ+),
      Ultrafilter.IsMinimalMulLeftIdeal L ∧
      e ∈ L ∧ Ultrafilter.IsUltraMulIdempotent e ∧
      ((C₀ ∈ e ∧ ∃ p ∈ L, C₁ ∈ p) ∨ (C₁ ∈ e ∧ ∃ p ∈ L, C₀ ∈ p)) := by
  obtain ⟨hcov, T, S₀, S₁, hT, hS₀, hS₁, h0, h1⟩ := isLocallyBalanced_iff.mp hbal
  obtain ⟨L, hL, hLT⟩ := Set.isThickSet_iff_exists_isMinimalMulLeftIdeal_subset.mp hT
  obtain ⟨e, heL, he⟩ := hL.exists_isUltraMulIdempotent_mem
  obtain ⟨p, hpL, hpS₀⟩ := Set.isSyndeticSet_iff_forall_isMinimalMulLeftIdeal.mp hS₀ L hL
  obtain ⟨q, hqL, hqS₁⟩ := Set.isSyndeticSet_iff_forall_isMinimalMulLeftIdeal.mp hS₁ L hL
  have hpC₀ : C₀ ∈ p := Filter.mem_of_superset (Filter.inter_mem hpS₀ (hLT p hpL)) h0
  have hqC₁ : C₁ ∈ q := Filter.mem_of_superset (Filter.inter_mem hqS₁ (hLT q hqL)) h1
  have he_cov : C₀ ∪ C₁ ∈ e := hcov.symm ▸ Filter.univ_mem
  rcases Ultrafilter.union_mem_iff.mp he_cov with heC₀ | heC₁
  · exact ⟨L, e, hL, heL, he, Or.inl ⟨heC₀, q, hqL, hqC₁⟩⟩
  · exact ⟨L, e, hL, heL, he, Or.inr ⟨heC₁, p, hpL, hpC₀⟩⟩

/-- Every multiplicatively syndetic subset of `ℕ+` is additively piecewise syndetic. -/
theorem isAddSemigroupPiecewiseSyndetic_of_isSyndeticSet {S : Set ℕ+} (hS : Set.IsSyndeticSet S) :
    Set.IsAddSemigroupPiecewiseSyndetic S := by
  obtain ⟨F, hF⟩ := Set.isSyndeticSet_iff.mp hS
  have huniv : (Set.univ : Set ℕ+) ⊆ ⋃ f ∈ F, Set.leftPreimageSet f S := fun s _ ↦ by
    obtain ⟨f, hf, hfs⟩ := hF s
    exact Set.mem_iUnion₂.mpr ⟨f, hf, hfs⟩
  obtain ⟨f, _, hf⟩ := Set.exists_isAddSemigroupPiecewiseSyndetic_of_biUnion_eq
    Set.isAddSemigroupPiecewiseSyndetic_univ huniv
  have hf_img :
      Set.IsAddSemigroupPiecewiseSyndetic ((f * ·) '' (Set.univ ∩ Set.leftPreimageSet f S)) :=
    (Set.isAddSemigroupPiecewiseSyndetic_pnat_image_mul_left_iff f).mpr hf
  exact hf_img.mono fun x ⟨y, hy, hyx⟩ ↦ hyx ▸ hy.2

/-! ### 2. Literal Misprinted Predicates for the Local Moreira Statement (`ErrataWitness.lean`) -/

/-- 0-indexed literal reading of the misprinted display replacing `\prod_{j ≤ i} x_j +
\sum_{i < j ≤ n} c_j x_j` with `\prod_{j ≤ i} x_i + \sum_{j < i} c_j x_j` (plus `x_i` in the
same color `col`), for `i : Fin (n + 1)` and coefficients `0 ≤ coeff j ≤ k`. -/
def HasLiteralLocalConfigZero {κ : Type*} (c : ℕ+ → κ) (col : κ) (n k : ℕ)
    (x : Fin (n + 1) → ℕ+) : Prop :=
  (∀ i : Fin (n + 1), c (x i) = col) ∧
    ∀ (i : Fin (n + 1)) (coeff : Fin (n + 1) → ℕ), (∀ j, coeff j ≤ k) →
      c ⟨((x i : ℕ) ^ (i.1 + 1)) + ∑ j ∈ Finset.univ.filter (· < i), coeff j * (x j : ℕ),
        Nat.add_pos_left (Nat.pow_pos (x i).pos) _⟩ = col

/-- Definitional unfolding of `HasLiteralLocalConfigZero`. -/
lemma hasLiteralLocalConfigZero_def {κ : Type*} (c : ℕ+ → κ) (col : κ) (n k : ℕ)
    (x : Fin (n + 1) → ℕ+) :
    HasLiteralLocalConfigZero c col n k x =
      ((∀ i : Fin (n + 1), c (x i) = col) ∧
        ∀ (i : Fin (n + 1)) (coeff : Fin (n + 1) → ℕ), (∀ j, coeff j ≤ k) →
          c ⟨((x i : ℕ) ^ (i.1 + 1)) + ∑ j ∈ Finset.univ.filter (· < i), coeff j * (x j : ℕ),
            Nat.add_pos_left (Nat.pow_pos (x i).pos) _⟩ = col) := by rfl

/-- Characterization of `HasLiteralLocalConfigZero`. -/
@[simp, grind =]
lemma hasLiteralLocalConfigZero_iff {κ : Type*} {c : ℕ+ → κ} {col : κ} {n k : ℕ}
    {x : Fin (n + 1) → ℕ+} :
    HasLiteralLocalConfigZero c col n k x ↔
      (∀ i : Fin (n + 1), c (x i) = col) ∧
        ∀ (i : Fin (n + 1)) (coeff : Fin (n + 1) → ℕ), (∀ j, coeff j ≤ k) →
          c ⟨((x i : ℕ) ^ (i.1 + 1)) + ∑ j ∈ Finset.univ.filter (· < i), coeff j * (x j : ℕ),
            Nat.add_pos_left (Nat.pow_pos (x i).pos) _⟩ = col := Iff.rfl

/-- 1-indexed literal reading of the misprinted display: for `n ≥ 1` and `i : Fin n`
(representing `1 ≤ i + 1 ≤ n`), asks for `x i` and `(x i)^(i + 1) + ∑_{j < i} coeff j * x j`
to have color `col` for all `0 ≤ coeff j ≤ k`. -/
def HasLiteralLocalConfigOne {κ : Type*} (c : ℕ+ → κ) (col : κ) {n : ℕ} (k : ℕ)
    (x : Fin n → ℕ+) : Prop :=
  (∀ i : Fin n, c (x i) = col) ∧
    ∀ (i : Fin n) (coeff : Fin n → ℕ), (∀ j, coeff j ≤ k) →
      c ⟨((x i : ℕ) ^ (i.1 + 1)) + ∑ j ∈ Finset.univ.filter (· < i), coeff j * (x j : ℕ),
        Nat.add_pos_left (Nat.pow_pos (x i).pos) _⟩ = col

/-- Definitional unfolding of `HasLiteralLocalConfigOne`. -/
lemma hasLiteralLocalConfigOne_def {κ : Type*} (c : ℕ+ → κ) (col : κ) {n : ℕ} (k : ℕ)
    (x : Fin n → ℕ+) :
    HasLiteralLocalConfigOne c col k x =
      ((∀ i : Fin n, c (x i) = col) ∧
        ∀ (i : Fin n) (coeff : Fin n → ℕ), (∀ j, coeff j ≤ k) →
          c ⟨((x i : ℕ) ^ (i.1 + 1)) + ∑ j ∈ Finset.univ.filter (· < i), coeff j * (x j : ℕ),
            Nat.add_pos_left (Nat.pow_pos (x i).pos) _⟩ = col) := by rfl

/-- Characterization of `HasLiteralLocalConfigOne`. -/
@[simp, grind =]
lemma hasLiteralLocalConfigOne_iff {κ : Type*} {c : ℕ+ → κ} {col : κ} {n : ℕ} {k : ℕ}
    {x : Fin n → ℕ+} :
    HasLiteralLocalConfigOne c col k x ↔
      (∀ i : Fin n, c (x i) = col) ∧
        ∀ (i : Fin n) (coeff : Fin n → ℕ), (∀ j, coeff j ≤ k) →
          c ⟨((x i : ℕ) ^ (i.1 + 1)) + ∑ j ∈ Finset.univ.filter (· < i), coeff j * (x j : ℕ),
            Nat.add_pos_left (Nat.pow_pos (x i).pos) _⟩ = col := Iff.rfl

/-! ### 3. Hindman's Sum-Product Conjecture and Section 1–3 Background Statements -/

/-- Hindman's sum-product conjecture on `ℕ+`: every finite coloring of `ℕ+` contains a
monochromatic quadruple `{x, y, x * y, x + y}`. -/
def Conjecture1PNat : Prop :=
  ∀ (κ : Type) [Finite κ] (c : ℕ+ → κ), ∃ (col : κ) (x y : ℕ+), HasMonoQuad c col x y

/-- Definitional unfolding of `Conjecture1PNat`. -/
lemma conjecture1PNat_def :
    Conjecture1PNat =
      (∀ (κ : Type) [Finite κ] (c : ℕ+ → κ), ∃ (col : κ) (x y : ℕ+), HasMonoQuad c col x y) := by
  rfl

/-- Characterization of `Conjecture1PNat`. -/
@[simp, grind =]
lemma conjecture1PNat_iff :
    Conjecture1PNat ↔
      ∀ (κ : Type) [Finite κ] (c : ℕ+ → κ), ∃ (col : κ) (x y : ℕ+), HasMonoQuad c col x y :=
  Iff.rfl

/-- `Conjecture1PNat` is equivalent to the canonical `Combinatorics.HindmanPairSumProdConjecture`
on `ℕ`. -/
theorem conjecture1PNat_iff_hindmanPairSumProdConjecture :
    Conjecture1PNat ↔ Combinatorics.HindmanPairSumProdConjecture := by
  rw [conjecture1PNat_iff, Combinatorics.hindmanPairSumProdConjecture_def]
  constructor
  · intro h κ _ c
    let c' : ℕ+ → κ := fun n ↦ c (n : ℕ)
    obtain ⟨col, x, y, hx, hy, hxy, hsum⟩ := h κ c'
    exact ⟨col, (x : ℕ), (y : ℕ), x.pos, y.pos, hx, hy, hsum, hxy⟩
  · intro h κ _ c
    let c' : ℕ → κ := fun n ↦ if hn : 0 < n then c ⟨n, hn⟩ else c 1
    obtain ⟨col, x, y, hxpos, hypos, hx, hy, hsum, hxy⟩ := h κ c'
    let xp : ℕ+ := ⟨x, hxpos⟩
    let yp : ℕ+ := ⟨y, hypos⟩
    refine ⟨col, xp, yp, hasMonoQuad_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · simpa [c', xp, hxpos] using hx
    · simpa [c', yp, hypos] using hy
    · have hmul : xp * yp = ⟨x * y, Nat.mul_pos hxpos hypos⟩ := PNat.eq rfl
      rw [hmul]
      simpa [c', Nat.mul_pos hxpos hypos] using hxy
    · have hadd : xp + yp = ⟨x + y, Nat.add_pos_left hxpos y⟩ := PNat.eq rfl
      rw [hadd]
      simpa [c', Nat.add_pos_left hxpos y] using hsum

/-- Moreira's polynomial-linear Ramsey theorem: every finite coloring of `ℕ+` contains a
monochromatic Moreira configuration for any `n ≥ 1`, coefficient bound `k`, and lower bound `M`. -/
theorem thm_1_3_moreira {κ : Type*} [Finite κ] (c : ℕ+ → κ) {n : ℕ} (hn : 1 ≤ n) (k M : ℕ) :
    ∃ (col : κ) (x : Fin n → ℕ+),
      Function.Injective x ∧ (∀ i, M < (x i : ℕ)) ∧ HasMonoMoreiraConfig c col k x := by
  obtain ⟨col, x, hinj, hgt, hmem⟩ := Combinatorics.exists_mono_moreira_config c hn k M
  exact ⟨col, x, hinj, hgt, hasMonoMoreiraConfig_iff.mpr hmem⟩

/-- Monochromatic product-of-sums Hindman theorem on `ℕ+` (with `F.Nonempty` explicit). -/
theorem thm_1_4_pos {κ : Type*} [Finite κ] (c : ℕ+ → κ) (f : ℕ → ℕ) :
    ∃ (col : κ) (S : ℕ → Finset ℕ+),
      (∀ i, (S i).card = f i) ∧ Pairwise (Disjoint on S) ∧
      ∀ F : Finset ℕ+, F.Nonempty → (F : Set ℕ+) ⊆ ⋃ i, (S i : Set ℕ+) →
        c (Combinatorics.prodOfSums S F) = col :=
  Combinatorics.exists_mono_prodOfSums c f

/-- Every multiplicative left ideal in `Ultrafilter ℕ+` contains a minimal left ideal `L`
containing a multiplicative idempotent, and `betaMul p e = p` for every multiplicative idempotent
`e ∈ L` and every `p ∈ L`. -/
theorem lem_2_1_mi {I : Set (Ultrafilter ℕ+)} (hI : Ultrafilter.IsMulLeftIdeal I) :
    ∃ L ⊆ I, Ultrafilter.IsMinimalMulLeftIdeal L ∧
      (∃ e ∈ L, Ultrafilter.IsUltraMulIdempotent e) ∧
      ∀ e ∈ L, Ultrafilter.IsUltraMulIdempotent e →
        ∀ p ∈ L, Ultrafilter.betaMul p e = p := by
  obtain ⟨L, hLI, hL, e, heL, he⟩ := Ultrafilter.exists_isMinimalMulLeftIdeal_subset hI
  exact ⟨L, hLI, hL, ⟨e, heL, he⟩, fun e' he'L he' p hp ↦
    Ultrafilter.betaMul_eq_self_of_mem_isMinimalMulLeftIdeal hL hp he'L he'⟩

/-- Repaired characterization of piecewise syndeticity: a subset of a semigroup `S` is piecewise
syndetic if and only if it is the intersection of a syndetic set and a thick set. -/
theorem def_2_2_repaired {S : Type*} [Semigroup S] (A : Set S) :
    Set.IsSemigroupPiecewiseSyndetic A ↔
      ∃ Y Z : Set S, Set.IsSyndeticSet Y ∧ Set.IsThickSet Z ∧ A = Y ∩ Z :=
  Set.isSemigroupPiecewiseSyndetic_iff_exists_isSyndeticSet_inter_isThickSet

/-- Finite-union partition regularity of additively piecewise syndetic sets in `ℕ+`. -/
theorem lem_2_3_ps_1 {ι : Type*} {s : Finset ι} {f : ι → Set ℕ+} {A : Set ℕ+}
    (hA : Set.IsAddSemigroupPiecewiseSyndetic A) (hcov : A = ⋃ i ∈ s, f i) :
    ∃ i ∈ s, Set.IsAddSemigroupPiecewiseSyndetic (f i) := by
  obtain ⟨i, his, hAi⟩ := Set.exists_isAddSemigroupPiecewiseSyndetic_of_biUnion_eq hA hcov.subset
  exact ⟨i, his, hAi.mono Set.inter_subset_right⟩

/-- Finite-cover partition regularity of additively piecewise syndetic sets in `ℕ+` for a finite
coloring `c : ℕ+ → κ`. -/
theorem lem_2_3_ps_1_cover {κ : Type*} [Finite κ] {A : Set ℕ+}
    (hA : Set.IsAddSemigroupPiecewiseSyndetic A) (c : ℕ+ → κ) :
    ∃ k : κ, Set.IsAddSemigroupPiecewiseSyndetic (A ∩ {s : ℕ+ | c s = k}) :=
  Set.exists_isAddSemigroupPiecewiseSyndetic_inter_of_finite_cover hA c

/-- Positive-dilation invariance of additive piecewise syndeticity on `ℕ+`. -/
theorem lem_2_3_ps_2 (k : ℕ+) (A : Set ℕ+) :
    Set.IsAddSemigroupPiecewiseSyndetic ((k * ·) '' A) ↔
      Set.IsAddSemigroupPiecewiseSyndetic A :=
  Set.isAddSemigroupPiecewiseSyndetic_pnat_image_mul_left_iff k

/-- Every multiplicatively piecewise syndetic subset of `ℕ+` contains all nonempty finite sums of
an arbitrarily large finite set `S` above `M`. -/
theorem lem_2_3_ps_3 {C : Set ℕ+} (hC : Set.IsSemigroupPiecewiseSyndetic C) (k M : ℕ) :
    ∃ S : Finset ℕ+, S.card = k ∧ (∀ s ∈ S, M < (s : ℕ)) ∧ S.pnatNonemptySums ⊆ C :=
  hC.exists_finset_pnatNonemptySums_subset_gt k M

/-- Additively piecewise syndetic $\mathrm{IP}^*_r$ van der Waerden theorem on `ℕ+`. -/
theorem thm_2_4_ip_vdw {A : Set ℕ+} (hA : Set.IsAddSemigroupPiecewiseSyndetic A) (k : ℕ) :
    ∃ n : ℕ, ∀ S : Finset ℕ+, n ≤ S.card →
      ∃ d ∈ S.pnatNonemptySums,
        Set.IsAddSemigroupPiecewiseSyndetic
          (A ∩ ⋂ (i : ℕ+) (_ : (i : ℕ) ≤ k), Set.leftAddPreimageSet (i * d) A) :=
  hA.exists_ip_vdw_pnat k

/-- Central product-of-sums Hindman theorem on `ℕ+`. -/
theorem thm_3_1_pos_plus {A : Set ℕ+} (hA : Set.IsSemigroupCentral A) (f : ℕ → ℕ) (M : ℕ) :
    ∃ S : ℕ → Finset ℕ+,
      (∀ i, (S i).card = f i) ∧
      (∀ i, ∀ s ∈ S i, M < (s : ℕ)) ∧
      (∀ i j, i < j → ∀ x ∈ (S i).pnatNonemptySums, ∀ y ∈ S j, x < y) ∧
      Pairwise (Disjoint on S) ∧
      ∀ F : Finset ℕ+, F.Nonempty → (F : Set ℕ+) ⊆ ⋃ i, (S i : Set ℕ+) →
        Combinatorics.prodOfSums S F ∈ A :=
  hA.exists_prodOfSums_subset_gt f M

/-- Two-ultrafilter product-of-sums dichotomy inside a minimal multiplicative left ideal of
`Ultrafilter ℕ+`. -/
theorem thm_3_2_pos_plus_plus {L : Set (Ultrafilter ℕ+)}
    (hL : Ultrafilter.IsMinimalMulLeftIdeal L) {e p : Ultrafilter ℕ+} (heL : e ∈ L)
    (he : Ultrafilter.IsUltraMulIdempotent e) (hpL : p ∈ L) {A B : Set ℕ+} (hAp : A ∈ p)
    (hBe : B ∈ e) (f : ℕ → ℕ) (M : ℕ) :
    ∃ S : ℕ → Finset ℕ+,
      (∀ i, (S i).card = f i) ∧
      (∀ i, ∀ s ∈ S i, M < (s : ℕ)) ∧
      (∀ i j, i < j → ∀ x ∈ (S i).pnatNonemptySums, ∀ y ∈ S j, x < y) ∧
      Pairwise (Disjoint on S) ∧
      ∀ F : Finset ℕ+, F.Nonempty → (F : Set ℕ+) ⊆ ⋃ i, (S i : Set ℕ+) →
        ((S 0 ∩ F).Nonempty → Combinatorics.prodOfSums S F ∈ A) ∧
        (Disjoint (S 0) F → Combinatorics.prodOfSums S F ∈ B) :=
  hL.exists_prodOfSums_dichotomy_gt heL he hpL hAp hBe f M

/-- Every multiplicatively central subset of `ℕ+` contains finite sets `F` (`|F| = m ≥ 1`) and
`G` (`|G| = n ≥ 1`) with `F.pnatNonemptySums ⊆ A`, `G.nonemptyProds ⊆ A`, and
`∑ s ∈ F, s = ∏ g ∈ G, g`. -/
theorem cor_3_3_central_pos {A : Set ℕ+} (hA : Set.IsSemigroupCentral A) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ F G : Finset ℕ+, F.card = m ∧ G.card = n ∧
      F.pnatNonemptySums ⊆ A ∧ G.nonemptyProds ⊆ A ∧
      ∑ s ∈ F, (s : ℕ) = ((∏ g ∈ G, g : ℕ+) : ℕ) :=
  hA.exists_finset_sum_eq_prod hm hn

end Papers.arxiv_2205_12921
