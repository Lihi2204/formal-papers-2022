module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, Anh N. Le, Thái Hoàng Lê,
   "Bohr sets in sumsets II: countable abelian groups", arXiv:2207.04150 (v3),
   https://arxiv.org/abs/2207.04150, DOI: https://doi.org/10.1017/fms.2023.49. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BohrRank.SumsetConjectures
public import PaperLib.Dynamics.Amenable.FolnerDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2207_04150.DensitySumsets
public import Papers.arxiv_2207_04150.PartitionSumsets

/-!
# Open Questions, Conjectures, and Partial Reductions (§1.1 `q:kr`, §11)

Formalization of Question 1.1 and all open problems and conjectures in Section 11
(`\label{sec:open_question}`, `main.tex` lines 2635–2720) of Griesmer–Le–Lê, *Bohr sets in sumsets
II: countable abelian groups* (`arXiv:2207.04150v3`):

1. **Question 1.1**: Katznelson–Ruzsa question (`katznelsonRuzsaQuestion`,
   `katznelsonRuzsaGroupQuestion`, and unconditional `r = 1` and `ZMod n` resolutions).
2. **Question 11.1 (`main.tex:2640–2642`)**: whether commutativity of the `φ_j` can be omitted in
   Theorems 1.2 and 1.4 (`bohrNoncommutingTripleDensityQuestion`,
   `bohrNoncommutingTriplePartitionQuestion`, omitting countability for Theorem 1.4).
3. **Question 11.2 (`\label{q:optimal}`, `main.tex:2665–2669`)**: whether the rank bound in
   Theorem 1.7 can be improved to `k ≪ α⁻¹ = (δ₁ δ₂ r⁻¹)^{-1/3}` where `α = (δ₁ δ₂ r⁻¹)^{1/3}`
   (`bohrSumsetLinearRankBoundQuestion`).
4. **Question 11.3 (`main.tex:2672–2674`)**: whether `B + {c} + A_i` contains a Bohr set for some
   `c ∈ C` and `i ∈ [r]` (`bohrSingleElementPartitionQuestion`).
5. **Question 11.4 (`\label{q:SyndeticSummand}`, `main.tex:2697–2699`)**: sufficient conditions on
   `D ⊆ G` so that every finite partition `G = ⋃ i, A_i` has a cell `A_i` with `D + A_i` containing
   a Bohr set or a translate of a Bohr set (`HasPartitionBohrSummand`,
   `HasPartitionBohrTranslateSummand`, `PiecewiseSyndeticPartitionBohrTranslateQuestion`,
   `PosUpperBanachDensityPartitionBohrQuestion`, `PrimesPartitionBohrTranslateQuestion`, and
   `SquaresPartitionBohrTranslateQuestion`).
6. **Conjecture 11.5 (`\label{conj:Full}`, `main.tex:2703–2705`) & partial reduction
   (`main.tex:2707–2711`)**: multi-term endomorphism density conjecture
   (`bohrEndomorphismDensityConjecture`), unconditional proof when `ψ = ∑_{j ≥ 2} φ_j` has finite
   index (`bohrEndomorphismDensity_of_tail_finiteIndex`), and the `d = 4` obstruction
   `φ = ![id, -id, id, -id]` (`exists_four_endomorphisms_int_sum_zero_not_finiteIndex_pair`).
7. **Conjecture 11.6 (`main.tex:2715–2719`)**: multi-term endomorphism partition conjecture
   (`bohrEndomorphismPartitionConjecture`).

## Source correspondence
`main.tex` lines 347–349 and lines 2635–2720.
-/

public section
noncomputable section

namespace Papers.arxiv_2207_04150

open Finset Set TopologicalAddGroup TopologicalSpace
open scoped BigOperators Pointwise

universe u

section OpenQuestions

/-- **Question 1.1 (`\label{q:kr}`, `main.tex:347–349`)**: Katznelson–Ruzsa question on `ℤ`:
if `ℤ = ⋃ i : Fin r, A i`, must some `A i - A i` contain a Bohr set? -/
abbrev katznelsonRuzsaQuestion : Prop :=
  TopologicalAddGroup.KatznelsonRuzsaQuestion

/-- **Katznelson–Ruzsa question on a topological abelian group `G`** (`main.tex:347–350`). -/
abbrev katznelsonRuzsaGroupQuestion (G : Type*) [AddCommGroup G] [TopologicalSpace G] : Prop :=
  TopologicalAddGroup.KatznelsonRuzsaGroupQuestion G

/-- **Base case `r = 1` of Question 1.1**. -/
theorem katznelsonRuzsa_one_color {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (A : Fin 1 → Set G) (hA : (⋃ i, A i) = Set.univ) :
    ContainsBohrSetOfRank 0 1 (A 0 - A 0) :=
  TopologicalAddGroup.containsBohrSet_diff_of_cover_fin_one A hA

/-- **Finite cyclic group case of Question 1.1** (`\label{q:kr}` on `ZMod n`, `n ≥ 1`). -/
theorem katznelsonRuzsa_zmod (n : ℕ) [NeZero n] :
    katznelsonRuzsaGroupQuestion (ZMod n) :=
  TopologicalAddGroup.katznelsonRuzsaGroupQuestion_zmod n

/-- **Question 11.1 (density version, `main.tex:2640–2642`)**: whether commutativity of
`φ₁, φ₂, φ₃` can be omitted in Theorem 1.2 (`th:main-density`). -/
abbrev bohrNoncommutingTripleDensityQuestion : Prop :=
  TopologicalAddGroup.BohrNoncommutingTripleDensityQuestion.{u}

/-- **Question 11.1 (partition version, `main.tex:2640–2642`)**: whether commutativity of
`φ₁, φ₂` can be omitted in Theorem 1.4 (`th:main-partition`), for arbitrary (not necessarily
countable) discrete abelian groups `G`. -/
@[expose] def bohrNoncommutingTriplePartitionQuestion : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (m₁ m₂ : ℕ),
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ (G : Type u) [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
        (φ₁ φ₂ : G →+ G),
        φ₁.range.FiniteIndex → φ₂.range.FiniteIndex →
        φ₁.range.index ≤ m₁ → φ₂.range.index ≤ m₂ →
        ∀ (A : Fin r → Set G), (⋃ i, A i) = Set.univ →
          ∃ i : Fin r, ContainsBohrSetOfRank k η (φ₁ '' (A i) + φ₂ '' (A i) - φ₂ '' (A i))

/-- **Question 11.2 (`\label{q:optimal}`, `main.tex:2665–2669`)**: whether the rank bound in
Theorem 1.7 (`thm_B_add_C_add_Ai_discrete`) can be improved to `k ≪ α⁻¹`, where
`α = (δ₁ * δ₂ * r⁻¹) ^ (1 / 3)`, i.e., `k ≤ ⌊C₀ * ((δ₁ * δ₂ * r⁻¹) ^ (1 / 3))⁻¹⌋₊` for an
absolute constant `C₀ > 0`. -/
@[expose] def bohrSumsetLinearRankBoundQuestion : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (δ₁ δ₂ : ℝ), 0 < δ₁ → 0 < δ₂ → ∀ (r : ℕ), 0 < r →
      ∃ η : ℝ, 0 < η ∧
        ∀ (G : Type u) [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G] [Countable G]
          (B C : Set G) (A : Fin r → Set G),
          δ₁ ≤ upperBanachDensity B → δ₂ ≤ upperBanachDensity C →
          (⋃ i, A i) = Set.univ →
          ∃ i : Fin r,
            ContainsBohrSetOfRank
              ⌊C₀ * ((δ₁ * δ₂ * (r : ℝ)⁻¹) ^ ((1 : ℝ) / 3))⁻¹⌋₊ η (B + C + A i)

/-- **Question 11.3 (`main.tex:2672–2674`)**: whether `B + {c} + A i` contains a Bohr set for some
`c ∈ C` and `i : Fin r`. -/
abbrev bohrSingleElementPartitionQuestion : Prop :=
  TopologicalAddGroup.BohrSingleElementPartitionQuestion.{u}

/-- Property of `D ⊆ G` in **Question 11.4** (`\label{q:SyndeticSummand}`, `main.tex:2697–2699`):
for every finite cover `G = ⋃ i : Fin r, A i`, some `D + A i` contains a Bohr set. -/
@[expose] def HasPartitionBohrSummand {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (D : Set G) : Prop :=
  ∀ (r : ℕ) (A : Fin r → Set G), (⋃ i, A i) = Set.univ → ∃ i : Fin r, ContainsBohrSet (D + A i)

/-- Translate variant of **Question 11.4** (`\label{q:SyndeticSummand}`, `main.tex:2697–2699`):
for every finite cover `G = ⋃ i : Fin r, A i`, some `D + A i` contains a translate of a Bohr set. -/
@[expose] def HasPartitionBohrTranslateSummand {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (D : Set G) : Prop :=
  ∀ (r : ℕ) (A : Fin r → Set G), (⋃ i, A i) = Set.univ →
    ∃ (i : Fin r) (x : G), ContainsBohrSet ((-x) +ᵥ (D + A i))

/-- **Question 11.4 (piecewise syndetic subquestion, `main.tex:2698`)**: whether every piecewise
syndetic subset `D ⊆ G` satisfies `HasPartitionBohrTranslateSummand D`. -/
@[expose] def PiecewiseSyndeticPartitionBohrTranslateQuestion : Prop :=
  ∀ (G : Type u) [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G] [Countable G]
    (D : Set G), AddCommGroup.IsPiecewiseSyndetic D → HasPartitionBohrTranslateSummand D

/-- **Question 11.4 (positive upper Banach density subquestion, `main.tex:2698`)**: whether every
subset `D ⊆ G` of positive upper Banach density satisfies `HasPartitionBohrSummand D` (or
`HasPartitionBohrTranslateSummand D`). -/
@[expose] def PosUpperBanachDensityPartitionBohrQuestion : Prop :=
  ∀ (G : Type u) [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G] [Countable G]
    (D : Set G), 0 < upperBanachDensity D → HasPartitionBohrTranslateSummand D

/-- **Question 11.4 (primes subquestion on `ℤ`, `main.tex:2699`)**: whether the set of prime
numbers `D = {n : ℤ | 0 ≤ n ∧ Nat.Prime n.toNat}` satisfies `HasPartitionBohrTranslateSummand D`. -/
@[expose] def PrimesPartitionBohrTranslateQuestion : Prop :=
  HasPartitionBohrTranslateSummand {n : ℤ | 0 ≤ n ∧ Nat.Prime n.toNat}

/-- **Question 11.4 (squares subquestion on `ℤ`, `main.tex:2699`)**: whether the set of squares
`D = {n : ℤ | ∃ m : ℕ, n = (m : ℤ) ^ 2}` satisfies `HasPartitionBohrTranslateSummand D`. -/
@[expose] def SquaresPartitionBohrTranslateQuestion : Prop :=
  HasPartitionBohrTranslateSummand {n : ℤ | ∃ m : ℕ, n = (m : ℤ) ^ 2}

/-- **Conjecture 11.5 (`\label{conj:Full}`, `main.tex:2703–2705`)**: multi-term endomorphism
density conjecture for `d ≥ 3` finite-index endomorphisms summing to `0`. -/
abbrev bohrEndomorphismDensityConjecture : Prop :=
  TopologicalAddGroup.BohrEndomorphismDensityConjecture.{u}

/-- **Section 11 set inclusion (`main.tex:2707–2710`)**: for `d ≥ 3` endomorphisms
`φ : Fin d → (G →+ G)` and `ψ := ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ 2 ≤ j.1), φ j`,
`φ 0 '' A + φ 1 '' A + ψ '' A ⊆ ∑ j : Fin d, (φ j) '' A`. -/
theorem sum_three_subset_sum_fin {G : Type*} [AddCommGroup G] {d : ℕ} (hd : 3 ≤ d)
    (φ : Fin d → (G →+ G)) (A : Set G) :
    let tail : Finset (Fin d) := Finset.univ.filter (fun j : Fin d ↦ 2 ≤ j.1)
    let ψ : G →+ G := ∑ j ∈ tail, φ j
    (φ ⟨0, by omega⟩) '' A + (φ ⟨1, by omega⟩) '' A + ψ '' A ⊆
      ∑ j : Fin d, (φ j) '' A := by
  intro tail ψ
  rintro _ ⟨_, ⟨_, ⟨a₀, ha₀, rfl⟩, _, ⟨a₁, ha₁, rfl⟩, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, rfl⟩
  let x : Fin d → G := fun j ↦
    if j = ⟨0, by omega⟩ then a₀ else if j = ⟨1, by omega⟩ then a₁ else a₂
  have hxA : ∀ j : Fin d, x j ∈ A := fun j ↦ by
    dsimp only [x]
    split_ifs <;> assumption
  have hsum_eq : (∑ j : Fin d, φ j (x j)) =
      φ ⟨0, by omega⟩ a₀ + φ ⟨1, by omega⟩ a₁ + ψ a₂ := by
    have hsplit : (Finset.univ : Finset (Fin d)) =
        insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩ tail) := by
      ext j
      simp only [tail, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      rcases j with ⟨k, hk⟩
      have : k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
      rcases this with rfl | rfl | hk2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hk2)
    have h0_not : (⟨0, by omega⟩ : Fin d) ∉ insert (⟨1, by omega⟩ : Fin d) tail := by
      simp [tail]
    have h1_not : (⟨1, by omega⟩ : Fin d) ∉ tail := by
      simp [tail]
    rw [hsplit, Finset.sum_insert h0_not, Finset.sum_insert h1_not]
    have h0_val : x ⟨0, by omega⟩ = a₀ := by simp [x]
    have h1_val : x ⟨1, by omega⟩ = a₁ := by
      have hne : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by simp
      simp [x, hne]
    have htail_val : ∀ j ∈ tail, φ j (x j) = φ j a₂ := fun j hj ↦ by
      have hj2 : 2 ≤ j.1 := (Finset.mem_filter.mp hj).2
      have hne0 : j ≠ ⟨0, by omega⟩ := fun h ↦ by simp [h] at hj2
      have hne1 : j ≠ ⟨1, by omega⟩ := fun h ↦ by simp [h] at hj2
      simp [x, hne0, hne1]
    rw [h0_val, h1_val, Finset.sum_congr rfl htail_val]
    have hψ_app : ψ a₂ = ∑ j ∈ tail, φ j a₂ := by
      dsimp only [ψ]
      induction tail using Finset.induction_on with
      | empty => simp
      | @insert b s hb ih => simp [Finset.sum_insert hb, ih]
    rw [hψ_app, add_assoc]
  change (φ ⟨0, by omega⟩) a₀ + (φ ⟨1, by omega⟩) a₁ + ψ a₂ ∈ ∑ j : Fin d, (φ j) '' A
  rw [← hsum_eq]
  suffices ∀ (s : Finset (Fin d)), ∑ j ∈ s, (φ j) (x j) ∈ ∑ j ∈ s, (φ j) '' A from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    exact Set.add_mem_add ⟨x b, hxA b, rfl⟩ ih

/-- **Section 11 partial verification of Conjecture 11.5 (`main.tex:2707–2711`)**: whenever `G` is
countable, the `φ_j` commute, `∑ j, φ j = 0`, and the tail sum `ψ = ∑_{j ≥ 2} φ_j` has finite-index
range of index `≤ m_ψ`, `∑ j, (φ j) '' A` contains a Bohr-`(k, η)` set depending only on
`δ, m 0, m 1, m_ψ`. -/
theorem bohrEndomorphismDensity_of_tail_finiteIndex {d : ℕ} (hd : 3 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    {m₀ m₁ mψ : ℕ} (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (hmψ : 0 < mψ) :
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ {G : Type u} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G] [Countable G]
        (φ : Fin d → (G →+ G)),
        (∀ j, (φ j).range.FiniteIndex) →
        (φ ⟨0, by omega⟩).range.index ≤ m₀ →
        (φ ⟨1, by omega⟩).range.index ≤ m₁ →
        (∀ i j, (φ i).comp (φ j) = (φ j).comp (φ i)) →
        (∑ j : Fin d, φ j) = 0 →
        let tail : Finset (Fin d) := Finset.univ.filter (fun j : Fin d ↦ 2 ≤ j.1)
        let ψ : G →+ G := ∑ j ∈ tail, φ j
        ∀ [ψ.range.FiniteIndex], ψ.range.index ≤ mψ →
        ∀ {A : Set G}, δ ≤ upperBanachDensity A →
          ContainsBohrSetOfRank k η (∑ j : Fin d, (φ j) '' A) := by
  obtain ⟨k, η, hη, hmain⟩ := th_main_density.{u} hδ hm₀ hm₁ hmψ
  refine ⟨k, η, hη, ?_⟩
  intro G _ _ _ _ φ hfi hm₀_le hm₁_le hcomm hsum tail ψ _ hmψ_le A hA
  have hsum3 : ∀ g : G, φ ⟨0, by omega⟩ g + φ ⟨1, by omega⟩ g + ψ g = 0 := fun g ↦ by
    have hsplit : (Finset.univ : Finset (Fin d)) =
        insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩ tail) := by
      ext j
      simp only [tail, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      rcases j with ⟨r, hr⟩
      have : r = 0 ∨ r = 1 ∨ 2 ≤ r := by omega
      rcases this with rfl | rfl | hr2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hr2)
    have h0_not : (⟨0, by omega⟩ : Fin d) ∉ insert (⟨1, by omega⟩ : Fin d) tail := by
      simp [tail]
    have h1_not : (⟨1, by omega⟩ : Fin d) ∉ tail := by
      simp [tail]
    have h0 := DFunLike.congr_fun hsum g
    rw [hsplit, Finset.sum_insert h0_not, Finset.sum_insert h1_not] at h0
    simp only [AddMonoidHom.add_apply, AddMonoidHom.zero_apply] at h0
    rw [add_assoc]
    exact h0
  have hcomm1ψ : (φ ⟨1, by omega⟩).comp ψ = ψ.comp (φ ⟨1, by omega⟩) := by
    dsimp only [ψ]
    induction tail using Finset.induction_on with
    | empty => simp
    | @insert b s hb ih =>
      rw [Finset.sum_insert hb, AddMonoidHom.comp_add, AddMonoidHom.add_comp, hcomm ⟨1, by omega⟩ b,
        ih]
  have : (φ ⟨0, by omega⟩).range.FiniteIndex := hfi ⟨0, by omega⟩
  have : (φ ⟨1, by omega⟩).range.FiniteIndex := hfi ⟨1, by omega⟩
  have hbohr := hmain _ _ ψ hm₀_le hm₁_le hmψ_le hsum3 hcomm1ψ hA
  exact hbohr.mono le_rfl hη le_rfl (sum_three_subset_sum_fin hd φ A)

/-- **Section 11 obstruction (`main.tex:2710–2711`)**: on `G = ℤ` with `d = 4` and
`φ = ![id, -id, id, -id]`, every `φ j` has finite index `1` and `∑ j, φ j = 0`, yet `φ 2 + φ 3 = 0`
does not have finite index in `ℤ`. -/
theorem exists_four_endomorphisms_int_sum_zero_not_finiteIndex_pair :
    ∃ φ : Fin 4 → (ℤ →+ ℤ),
      (∀ j, (φ j).range.FiniteIndex) ∧
      (∀ j, (φ j).range.index = 1) ∧
      (∑ j : Fin 4, φ j) = 0 ∧
      ¬ (φ 2 + φ 3).range.FiniteIndex :=
  TopologicalAddGroup.exists_four_endomorphisms_int_sum_zero_not_finiteIndex_pair

/-- **Conjecture 11.6 (`main.tex:2715–2719`)**: multi-term endomorphism partition conjecture for
`d ≥ 3` finite-index endomorphisms with a nonempty subset summing to `0`. -/
abbrev bohrEndomorphismPartitionConjecture : Prop :=
  TopologicalAddGroup.BohrEndomorphismPartitionConjecture.{u}

end OpenQuestions

end Papers.arxiv_2207_04150
end
