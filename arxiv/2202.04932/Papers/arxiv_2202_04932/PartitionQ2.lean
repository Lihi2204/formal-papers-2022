module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shir Peleg, Amir Shpilka, "Robust
   Sylvester-Gallai type theorem for quadratic polynomials", arXiv:2202.04932,
   https://arxiv.org/abs/2202.04932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04932.RobustSG
public import Papers.arxiv_2202_04932.RobustSGLinear
public import Papers.arxiv_2202_04932.QuadraticClaims
public import Papers.arxiv_2202_04932.StructureUnique
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Section 5 PSG Partition Definitions and `𝒬₂` Cover Bounds

This module formalizes the Polynomial Sylvester-Gallai (PSG) configuration definitions
(`def:PSG-condition`, `def:delta-PSG-condition`), the Section 5 partition `𝒬 = 𝒬₁ ∪ 𝒬₂ ∪ 𝒬₃`,
Observation 5.1 (`obs:graph`), Claim 5.2 (`cla:edge-removal`), and Section 5.1 (`cla:case_rk1-dim`,
`cla:Q_2-dim`) of Peleg–Shpilka (arXiv:2202.04932).

## Main definitions

* `Papers.arxiv_2202_04932.SatisfiesPSG`: pairwise PSG condition `∃ T ∈ 𝒬 \ {P, Q}, T ∈ √⟨P, Q⟩`.
* `Papers.arxiv_2202_04932.IsPSGConfig`: exact PSG configuration (`def:PSG-condition`).
* `Papers.arxiv_2202_04932.IsDeltaPSGConfig`: robust `δ`-PSG configuration
  (`def:delta-PSG-condition`).
* `Papers.arxiv_2202_04932.psgNeighbors`, `psgNeighborsI`, `psgNeighborsII`, `psgNeighborsIII`:
  neighborhood sets `Γ(P)`, `Γ_{(i)}(P)`, `Γ_{(ii)}(P)`, `Γ_{(iii)}(P)`.
* `Papers.arxiv_2202_04932.partQ1`, `partQ2`, `partQ3`: partition `𝒬 = 𝒬₁ ∪ 𝒬₂ ∪ 𝒬₃`.

## Main results

* `Papers.arxiv_2202_04932.card_psgNeighborsI_sdiff_le`: Claim 5.2 (`cla:edge-removal`).
* `Papers.arxiv_2202_04932.exists_case_rk1_cover`: Claim 5.10 (`cla:case_rk1-dim`, repaired with
  `1 < δ * |ℬ|`) and counterexample `case_rk1_dim_counterexample_small`.
* `Papers.arxiv_2202_04932.exists_partQ2_cover`: Claim 5.3 (`cla:Q_2-dim`, unconditional).
-/

public section

namespace Papers.arxiv_2202_04932

open Finset MvPolynomial

/-! ### PSG configuration definitions and neighborhood graphs -/

/-- Two polynomials `P, Q ∈ 𝒬` satisfy the Polynomial Sylvester-Gallai (PSG) condition if there is
a third polynomial `T ∈ 𝒬 \ {P, Q}` vanishing whenever `P` and `Q` vanish, equivalently
`T ∈ √⟨P, Q⟩` by Hilbert's Nullstellensatz (`def:PSG-condition`). -/
@[expose] def SatisfiesPSG {n : ℕ} (𝒬 : Finset (MvPolynomial (Fin n) ℂ))
    (P Q : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ T ∈ 𝒬, T ≠ P ∧ T ≠ Q ∧ T ∈ (Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) ℂ))).radical

/-- A finite set `𝒬` of pairwise linearly independent irreducible homogeneous quadratic polynomials
is a PSG-configuration (`def:PSG-condition`) if every distinct pair `P, Q ∈ 𝒬` satisfies the PSG
condition. -/
@[expose] def IsPSGConfig {n : ℕ} (𝒬 : Finset (MvPolynomial (Fin n) ℂ)) : Prop :=
  (∀ Q ∈ 𝒬, Q.IsHomogeneous 2 ∧ Irreducible Q) ∧
  PairwiseLinIndep 𝒬 ∧
  ∀ P ∈ 𝒬, ∀ Q ∈ 𝒬, P ≠ Q → SatisfiesPSG 𝒬 P Q

/-- A finite set `𝒬` of pairwise linearly independent irreducible homogeneous quadratic polynomials
is a `δ`-PSG configuration (`def:delta-PSG-condition`) if every `P ∈ 𝒬` satisfies the PSG condition
with at least `δ * |𝒬|` polynomials `Q ∈ 𝒬 \ {P}`. -/
@[expose] def IsDeltaPSGConfig {n : ℕ} (𝒬 : Finset (MvPolynomial (Fin n) ℂ)) (δ : ℝ) : Prop :=
  (∀ Q ∈ 𝒬, Q.IsHomogeneous 2 ∧ Irreducible Q) ∧
  PairwiseLinIndep 𝒬 ∧
  ∀ P ∈ 𝒬, δ * (𝒬.card : ℝ) ≤
    ({Q : MvPolynomial (Fin n) ℂ | Q ∈ 𝒬 ∧ Q ≠ P ∧ SatisfiesPSG 𝒬 P Q}).ncard

/-- Total PSG neighborhood `Γ(P)` of `P` in `𝒬`. -/
@[expose] def psgNeighbors {n : ℕ} (𝒬 : Finset (MvPolynomial (Fin n) ℂ))
    (P : MvPolynomial (Fin n) ℂ) : Set (MvPolynomial (Fin n) ℂ) :=
  {Q | Q ∈ 𝒬 ∧ Q ≠ P ∧ SatisfiesPSG 𝒬 P Q}

/-- Case-(i) neighborhood `Γ_{(i)}(P)`: polynomials `Q ∈ 𝒬 \ {P}` spanning a third `T ∈ 𝒬`. -/
@[expose] def psgNeighborsI {n : ℕ} (𝒬 : Finset (MvPolynomial (Fin n) ℂ))
    (P : MvPolynomial (Fin n) ℂ) : Set (MvPolynomial (Fin n) ℂ) :=
  {Q | Q ∈ 𝒬 ∧ Q ≠ P ∧ ∃ T ∈ 𝒬, T ≠ P ∧ T ≠ Q ∧ StructureCaseI P Q T}

/-- Case-(ii) neighborhood `Γ_{(ii)}(P)`: PSG neighbors `Q` satisfying `StructureCaseII P Q`. -/
@[expose] def psgNeighborsII {n : ℕ} (𝒬 : Finset (MvPolynomial (Fin n) ℂ))
    (P : MvPolynomial (Fin n) ℂ) : Set (MvPolynomial (Fin n) ℂ) :=
  {Q | Q ∈ 𝒬 ∧ Q ≠ P ∧ SatisfiesPSG 𝒬 P Q ∧ StructureCaseII P Q}

/-- Case-(iii) neighborhood `Γ_{(iii)}(P)`: PSG neighbors `Q` witnessed by `StructureCaseIII`. -/
@[expose] def psgNeighborsIII {n : ℕ} (𝒬 : Finset (MvPolynomial (Fin n) ℂ))
    (P : MvPolynomial (Fin n) ℂ) : Set (MvPolynomial (Fin n) ℂ) :=
  {Q | Q ∈ 𝒬 ∧ Q ≠ P ∧ ∃ T ∈ 𝒬, T ≠ P ∧ T ≠ Q ∧
    T ∈ (Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) ℂ))).radical ∧ StructureCaseIII P Q T}

/-- The subset `𝒬₂` of `𝒬` (`eq:Q_2`): polynomials with `|Γ_{(ii)}(Q)| ≥ (δ / 100) * |𝒬|`. -/
@[expose] def partQ2 {n : ℕ} (𝒬 : Finset (MvPolynomial (Fin n) ℂ)) (δ : ℝ) :
    Set (MvPolynomial (Fin n) ℂ) :=
  {Q | Q ∈ 𝒬 ∧ (δ / 100) * (𝒬.card : ℝ) ≤ (psgNeighborsII 𝒬 Q).ncard}

/-- The subset `𝒬₃` of `𝒬` (`eq:Q_3`): polynomials with `|Γ_{(iii)}(Q)| ≥ (δ / 100) * |𝒬|`. -/
@[expose] def partQ3 {n : ℕ} (𝒬 : Finset (MvPolynomial (Fin n) ℂ)) (δ : ℝ) :
    Set (MvPolynomial (Fin n) ℂ) :=
  {Q | Q ∈ 𝒬 ∧ (δ / 100) * (𝒬.card : ℝ) ≤ (psgNeighborsIII 𝒬 Q).ncard}

/-- The subset `𝒬₁ = 𝒬 \ (𝒬₂ ∪ 𝒬₃)` (`eq:Q_1`). -/
@[expose] def partQ1 {n : ℕ} (𝒬 : Finset (MvPolynomial (Fin n) ℂ)) (δ : ℝ) :
    Set (MvPolynomial (Fin n) ℂ) :=
  {Q | Q ∈ 𝒬 ∧ Q ∉ partQ2 𝒬 δ ∧ Q ∉ partQ3 𝒬 δ}

/-- Observation 5.1 (`obs:graph`): the PSG relation is symmetric. -/
lemma satisfiesPSG_symm {n : ℕ} {𝒬 : Finset (MvPolynomial (Fin n) ℂ)}
    {P Q : MvPolynomial (Fin n) ℂ} (h : SatisfiesPSG 𝒬 P Q) : SatisfiesPSG 𝒬 Q P := by
  rcases h with ⟨T, hT, hTP, hTQ, hrad⟩
  exact ⟨T, hT, hTQ, hTP, by simpa [Set.pair_comm] using hrad⟩

/-- Observation 5.1 (`obs:graph`): `Q ∈ Γ(P) ↔ P ∈ Γ(Q)` for `P, Q ∈ 𝒬`. -/
lemma mem_psgNeighbors_symm {n : ℕ} {𝒬 : Finset (MvPolynomial (Fin n) ℂ)}
    {P Q : MvPolynomial (Fin n) ℂ} (hP : P ∈ 𝒬) (hQ : Q ∈ 𝒬) :
    Q ∈ psgNeighbors 𝒬 P ↔ P ∈ psgNeighbors 𝒬 Q :=
  ⟨fun ⟨_, hne, h⟩ => ⟨hP, hne.symm, satisfiesPSG_symm h⟩,
   fun ⟨_, hne, h⟩ => ⟨hQ, hne.symm, satisfiesPSG_symm h⟩⟩

/-- Symmetry of `Γ_{(i)}` (`obs:graph`). -/
lemma mem_psgNeighborsI_symm {n : ℕ} {𝒬 : Finset (MvPolynomial (Fin n) ℂ)}
    {P Q : MvPolynomial (Fin n) ℂ} (hP : P ∈ 𝒬) (hQ : Q ∈ 𝒬) :
    Q ∈ psgNeighborsI 𝒬 P ↔ P ∈ psgNeighborsI 𝒬 Q :=
  ⟨fun ⟨_, hne, T, hT, hTP, hTQ, hI⟩ => ⟨hP, hne.symm, T, hT, hTQ, hTP, structureCaseI_symm hI⟩,
   fun ⟨_, hne, T, hT, hTQ, hTP, hI⟩ => ⟨hQ, hne.symm, T, hT, hTP, hTQ, structureCaseI_symm hI⟩⟩

/-- Symmetry of `Γ_{(ii)}` (`obs:graph`). -/
lemma mem_psgNeighborsII_symm {n : ℕ} {𝒬 : Finset (MvPolynomial (Fin n) ℂ)}
    {P Q : MvPolynomial (Fin n) ℂ} (hP : P ∈ 𝒬) (hQ : Q ∈ 𝒬) :
    Q ∈ psgNeighborsII 𝒬 P ↔ P ∈ psgNeighborsII 𝒬 Q :=
  ⟨fun ⟨_, hne, hpsg, hII⟩ => ⟨hP, hne.symm, satisfiesPSG_symm hpsg, structureCaseII_symm hII⟩,
   fun ⟨_, hne, hpsg, hII⟩ => ⟨hQ, hne.symm, satisfiesPSG_symm hpsg, structureCaseII_symm hII⟩⟩

/-- Symmetry of `Γ_{(iii)}` (`obs:graph`). -/
lemma mem_psgNeighborsIII_symm {n : ℕ} {𝒬 : Finset (MvPolynomial (Fin n) ℂ)}
    {P Q : MvPolynomial (Fin n) ℂ} (hP : P ∈ 𝒬) (hQ : Q ∈ 𝒬) :
    Q ∈ psgNeighborsIII 𝒬 P ↔ P ∈ psgNeighborsIII 𝒬 Q :=
  ⟨fun ⟨_, hne, T, hT, hTP, hTQ, hrad, hIII⟩ =>
      ⟨hP, hne.symm, T, hT, hTQ, hTP, by simpa [Set.pair_comm] using hrad,
        structureCaseIII_symm hIII⟩,
   fun ⟨_, hne, T, hT, hTQ, hTP, hrad, hIII⟩ =>
      ⟨hQ, hne.symm, T, hT, hTP, hTQ, by simpa [Set.pair_comm] using hrad,
        structureCaseIII_symm hIII⟩⟩

/-- Pairwise linear independence allows swapping the spanned polynomial: if `T ∈ span {P, Q}`
with `P, Q, T` pairwise linearly independent, then `Q ∈ span {P, T}` and `P ∈ span {Q, T}`. -/
lemma mem_span_pair_swap {V : Type*} [AddCommGroup V] [Module ℂ V]
    {P Q T : V} (hPT : LinearIndependent ℂ ![P, T])
    (hmem : T ∈ Submodule.span ℂ ({P, Q} : Set V)) :
    Q ∈ Submodule.span ℂ ({P, T} : Set V) := by
  rw [Submodule.mem_span_pair] at hmem ⊢
  rcases hmem with ⟨a, b, hab⟩
  have hb : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_smul, add_zero] at hab
    have h0 := (Fintype.linearIndependent_iff.mp hPT) ![a, -1] (by
      simp [Fin.sum_univ_two, hab]) 1
    simp at h0
  refine ⟨-(b⁻¹ * a), b⁻¹, ?_⟩
  have h1 : b • Q = T - a • P := by rw [← hab]; abel
  have h2 := congrArg (b⁻¹ • ·) h1
  rw [smul_smul, inv_mul_cancel₀ hb, one_smul, smul_sub, smul_smul] at h2
  rw [h2, neg_smul]; abel

/-- Claim 5.2 (`cla:edge-removal`): removing a single polynomial `T` from `𝒬` removes at most `2`
polynomials from `Γ_{(i)}(P)` (and `0` unless `T ∈ Γ_{(i)}(P)` and `|𝒬 ∩ span {P, T}| = 3`). -/
theorem card_psgNeighborsI_sdiff_le {n : ℕ} {𝒬 : Finset (MvPolynomial (Fin n) ℂ)}
    (h𝒬_pw : PairwiseLinIndep 𝒬) {P T : MvPolynomial (Fin n) ℂ} (hP : P ∈ 𝒬) :
    (psgNeighborsI 𝒬 P \ psgNeighborsI (𝒬.erase T) P).ncard ≤ 2 := by
  classical
  let S := psgNeighborsI 𝒬 P \ psgNeighborsI (𝒬.erase T) P
  have hS_sub : S ⊆ (𝒬 : Set _) := fun _ hx => hx.1.1
  have hS_fin : S.Finite := 𝒬.finite_toSet.subset hS_sub
  -- Every `Q ∈ S` with `Q ≠ T` satisfies `T ∈ span {P, Q}`.
  have hT_span : ∀ Q ∈ S, Q ≠ T → T ∈ Submodule.span ℂ ({P, Q} : Set _) := by
    intro Q hQ hQT
    rcases hQ with ⟨⟨hQ_mem, hQP, R, hR_mem, hRP, hRQ, hRI⟩, hnot⟩
    by_cases hRT : R = T
    · exact hRT ▸ hRI
    · exfalso
      apply hnot
      exact ⟨Finset.mem_erase.mpr ⟨hQT, hQ_mem⟩, hQP, R,
        Finset.mem_erase.mpr ⟨hRT, hR_mem⟩, hRP, hRQ, hRI⟩
  -- Any two `Q₁, Q₂ ∈ S \ {T}` must coincide; otherwise each witnesses the other in `𝒬.erase T`.
  have huniq : ∀ Q₁ ∈ S, Q₁ ≠ T → ∀ Q₂ ∈ S, Q₂ ≠ T → Q₁ = Q₂ := by
    intro Q₁ hQ₁ hQ₁T Q₂ hQ₂ hQ₂T
    by_contra h12
    have hT1 := hT_span Q₁ hQ₁ hQ₁T
    have hT2 := hT_span Q₂ hQ₂ hQ₂T
    have hT_mem : T ∈ 𝒬 := by
      rcases hQ₁.1 with ⟨hQ₁m, hQ₁P, R, hRm, hRP, hRQ₁, hRI⟩
      by_cases hRT : R = T
      · exact hRT ▸ hRm
      · exfalso; exact hQ₁.2 ⟨Finset.mem_erase.mpr ⟨hQ₁T, hQ₁m⟩, hQ₁P, R,
          Finset.mem_erase.mpr ⟨hRT, hRm⟩, hRP, hRQ₁, hRI⟩
    have hTP : T ≠ P := by
      intro hTP; subst hTP
      rcases hQ₁.1 with ⟨hQ₁m, hQ₁P, R, hRm, hRP, hRQ₁, hRI⟩
      exact hQ₁.2 ⟨Finset.mem_erase.mpr ⟨hQ₁P, hQ₁m⟩, hQ₁P, R,
        Finset.mem_erase.mpr ⟨hRP, hRm⟩, hRP, hRQ₁, hRI⟩
    have hQ₂_sp : Q₂ ∈ Submodule.span ℂ ({P, T} : Set _) :=
      mem_span_pair_swap (h𝒬_pw.2 P hP T hT_mem hTP.symm) hT2
    have hPT_le : Submodule.span ℂ ({P, T} : Set _) ≤ Submodule.span ℂ ({P, Q₁} : Set _) := by
      rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · exact hT1
    exact hQ₁.2 ⟨Finset.mem_erase.mpr ⟨hQ₁T, hQ₁.1.1⟩, hQ₁.1.2.1, Q₂,
      Finset.mem_erase.mpr ⟨hQ₂T, hQ₂.1.1⟩, hQ₂.1.2.1, Ne.symm h12, hPT_le hQ₂_sp⟩
  by_cases hex : ∃ Q₀ ∈ S, Q₀ ≠ T
  · rcases hex with ⟨Q₀, hQ₀, hQ₀T⟩
    have hle : S ⊆ ({T, Q₀} : Set _) := by
      intro Q hQ
      by_cases hQT : Q = T
      · exact hQT ▸ Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (huniq Q hQ hQT Q₀ hQ₀ hQ₀T))
    exact (Set.ncard_le_ncard hle (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (by simp))
  · push Not at hex
    have hle : S ⊆ ({T} : Set _) := fun Q hQ => Set.mem_singleton_iff.mpr (hex Q hQ)
    exact (Set.ncard_le_ncard hle (Set.finite_singleton T)).trans (by simp)

/-- Every `P ∈ 𝒬₁` has at least `(98 / 100) * δ * |𝒬|` Case-(i) neighbors in `𝒬`. -/
lemma partQ1_psgNeighborsI_ge {n : ℕ} {𝒬 : Finset (MvPolynomial (Fin n) ℂ)} {δ : ℝ}
    (h𝒬 : IsDeltaPSGConfig 𝒬 δ) {P : MvPolynomial (Fin n) ℂ} (hP : P ∈ partQ1 𝒬 δ) :
    (98 / 100) * δ * (𝒬.card : ℝ) ≤ (psgNeighborsI 𝒬 P).ncard := by
  have hP_mem : P ∈ 𝒬 := hP.1
  have hdeg : δ * (𝒬.card : ℝ) ≤ (psgNeighbors 𝒬 P).ncard := h𝒬.2.2 P hP_mem
  have hsub : psgNeighbors 𝒬 P ⊆
      psgNeighborsI 𝒬 P ∪ psgNeighborsII 𝒬 P ∪ psgNeighborsIII 𝒬 P := by
    intro Q hQ
    rcases hQ with ⟨hQm, hQP, T, hTm, hTP, hTQ, hrad⟩
    rcases shpilka_structure_theorem (h𝒬.1 P hP_mem).1 (h𝒬.1 Q hQm).1 (h𝒬.1 T hTm).1 hrad with
      h1 | h2 | h3
    · exact Or.inl (Or.inl ⟨hQm, hQP, T, hTm, hTP, hTQ, h1⟩)
    · exact Or.inl (Or.inr ⟨hQm, hQP, ⟨T, hTm, hTP, hTQ, hrad⟩, h2⟩)
    · exact Or.inr ⟨hQm, hQP, T, hTm, hTP, hTQ, hrad, h3⟩
  have hfinI : (psgNeighborsI 𝒬 P).Finite := 𝒬.finite_toSet.subset fun _ h => h.1
  have hfinII : (psgNeighborsII 𝒬 P).Finite := 𝒬.finite_toSet.subset fun _ h => h.1
  have hfinIII : (psgNeighborsIII 𝒬 P).Finite := 𝒬.finite_toSet.subset fun _ h => h.1
  have hcard_le : (psgNeighbors 𝒬 P).ncard ≤
      (psgNeighborsI 𝒬 P).ncard + (psgNeighborsII 𝒬 P).ncard + (psgNeighborsIII 𝒬 P).ncard := by
    calc (psgNeighbors 𝒬 P).ncard
        ≤ (psgNeighborsI 𝒬 P ∪ psgNeighborsII 𝒬 P ∪ psgNeighborsIII 𝒬 P).ncard :=
          Set.ncard_le_ncard hsub ((hfinI.union hfinII).union hfinIII)
      _ ≤ (psgNeighborsI 𝒬 P ∪ psgNeighborsII 𝒬 P).ncard + (psgNeighborsIII 𝒬 P).ncard :=
          Set.ncard_union_le _ _
      _ ≤ (psgNeighborsI 𝒬 P).ncard + (psgNeighborsII 𝒬 P).ncard + (psgNeighborsIII 𝒬 P).ncard :=
          Nat.add_le_add_right (Set.ncard_union_le _ _) _
  have hcard_R : ((psgNeighbors 𝒬 P).ncard : ℝ) ≤
      ((psgNeighborsI 𝒬 P).ncard : ℝ) + ((psgNeighborsII 𝒬 P).ncard : ℝ) +
        ((psgNeighborsIII 𝒬 P).ncard : ℝ) := by exact_mod_cast hcard_le
  have hlt2 : ((psgNeighborsII 𝒬 P).ncard : ℝ) < (δ / 100) * (𝒬.card : ℝ) := by
    by_contra hge
    exact hP.2.1 ⟨hP_mem, not_lt.mp hge⟩
  have hlt3 : ((psgNeighborsIII 𝒬 P).ncard : ℝ) < (δ / 100) * (𝒬.card : ℝ) := by
    by_contra hge
    exact hP.2.2 ⟨hP_mem, not_lt.mp hge⟩
  linarith

/-! ### Section 5.1: Bounding `𝒬₂` (`cla:case_rk1-dim`, `cla:Q_2-dim`) -/

/-- For irreducible homogeneous quadratics `Q, P`, `StructureCaseII Q P` yields nonzero `c : ℂ`
and a linear form `ℓ` such that `P = c • Q + ℓ ^ 2`. -/
lemma structureCaseII_eq_smul_add_sq {n : ℕ} {Q P : MvPolynomial (Fin n) ℂ}
    (hQ : Q.IsHomogeneous 2) (hP : P.IsHomogeneous 2)
    (hQ_irr : Irreducible Q) (hP_irr : Irreducible P) (hII : StructureCaseII Q P) :
    ∃ (c : ℂ) (ℓ : MvPolynomial (Fin n) ℂ), c ≠ 0 ∧ ℓ ∈ LinearForms n ∧ P = c • Q + ℓ ^ 2 := by
  rcases hII with ⟨α, β, hne, ℓ, hℓ, heq⟩
  have hβ : β ≠ 0 := by
    intro hβ0
    have hα : α ≠ 0 := hne.resolve_right (not_not.mpr hβ0)
    rw [hβ0, zero_smul, add_zero] at heq
    have hsr : sRank Q ≤ 1 := by
      rw [← sRank_smul hα hQ, heq, sq]
      exact sRank_mul_le_one hℓ hℓ
    have h2 : 2 ≤ sRank Q := (irreducible_iff_two_le_sRank hQ).mp hQ_irr
    omega
  have hα : α ≠ 0 := by
    intro hα0
    rw [hα0, zero_smul, zero_add] at heq
    have hsr : sRank P ≤ 1 := by
      rw [← sRank_smul hβ hP, heq, sq]
      exact sRank_mul_le_one hℓ hℓ
    have h2 : 2 ≤ sRank P := (irreducible_iff_two_le_sRank hP).mp hP_irr
    omega
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq β⁻¹ (show 0 < 2 by omega)
  refine ⟨-(β⁻¹ * α), s • ℓ, neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hβ) hα),
    Submodule.smul_mem _ s hℓ, ?_⟩
  have h1 : β • P = (-α) • Q + ℓ ^ 2 := by rw [← heq, neg_smul]; abel
  have h2 := congrArg (β⁻¹ • ·) h1
  rw [smul_smul, inv_mul_cancel₀ hβ, one_smul, smul_add, smul_smul, mul_neg] at h2
  rwa [show β⁻¹ • ℓ ^ 2 = (s • ℓ) ^ 2 by rw [smul_pow, hs]] at h2

/-- Helper for `cla:IfarV`: iteratively shrink `ℐ'` and enlarge `V` (increasing `dim V` by at
most `2` per removed element) until no nonzero `R ∈ span ℐ''` has the form `F + ℓ₁ * ℓ₂` with
`F ∈ quadInSubspace V'`. -/
private lemma shrink_span_far_from_quadInSubspace {n : ℕ}
    (ℐ : Finset (MvPolynomial (Fin n) ℂ)) (V₀ : Submodule ℂ (MvPolynomial (Fin n) ℂ)) :
    ∀ k : ℕ, ∀ (ℐ' : Finset (MvPolynomial (Fin n) ℂ))
      (V : Submodule ℂ (MvPolynomial (Fin n) ℂ)),
      ℐ' ⊆ ℐ → ℐ'.card ≤ k → V ≤ LinearForms n →
      Module.finrank ℂ V + 2 * ℐ'.card ≤ Module.finrank ℂ V₀ + 2 * ℐ.card →
      Submodule.span ℂ (ℐ : Set _) ⊔ quadInSubspace V₀ ≤
        Submodule.span ℂ (ℐ' : Set _) ⊔ quadInSubspace V →
      ∃ (ℐ'' : Finset (MvPolynomial (Fin n) ℂ)) (V' : Submodule ℂ (MvPolynomial (Fin n) ℂ)),
        ℐ'' ⊆ ℐ ∧ V' ≤ LinearForms n ∧
        Module.finrank ℂ V' ≤ Module.finrank ℂ V₀ + 2 * ℐ.card ∧
        Submodule.span ℂ (ℐ : Set _) ⊔ quadInSubspace V₀ ≤
          Submodule.span ℂ (ℐ'' : Set _) ⊔ quadInSubspace V' ∧
        ∀ R ∈ Submodule.span ℂ (ℐ'' : Set _), R ≠ 0 →
          ∀ F ∈ quadInSubspace V', ∀ ℓ₁ ∈ LinearForms n, ∀ ℓ₂ ∈ LinearForms n,
            R ≠ F + ℓ₁ * ℓ₂ := by
  classical
  have := finiteDimensional_linearForms n
  intro k
  induction k with
  | zero =>
    intro ℐ' V hsub hk hV_le hdim hcov
    have h0 : ℐ' = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨ℐ', V, hsub, hV_le, by omega, hcov, fun R hR hR0 => ?_⟩
    rw [h0, Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] at hR
    exact absurd hR hR0
  | succ k ih =>
    intro ℐ' V hsub hk hV_le hdim hcov
    by_cases hex : ∃ R ∈ Submodule.span ℂ (ℐ' : Set _), R ≠ 0 ∧
        ∃ F ∈ quadInSubspace V, ∃ ℓ₁ ∈ LinearForms n, ∃ ℓ₂ ∈ LinearForms n,
          R = F + ℓ₁ * ℓ₂
    · rcases hex with ⟨R, hR, hR0, F, hF, ℓ₁, hℓ₁, ℓ₂, hℓ₂, hReq⟩
      rw [Submodule.mem_span_finset] at hR
      rcases hR with ⟨c, _, hRsum⟩
      have hex_i : ∃ Q₀ ∈ ℐ', c Q₀ ≠ 0 := by
        by_contra hall; push Not at hall
        apply hR0
        rw [← hRsum]
        exact Finset.sum_eq_zero fun x hx => by simp [hall x hx]
      rcases hex_i with ⟨Q₀, hQ₀, hc0⟩
      let ℐ₁ := ℐ'.erase Q₀
      let V₁ : Submodule ℂ (MvPolynomial (Fin n) ℂ) :=
        V ⊔ Submodule.span ℂ ({ℓ₁, ℓ₂} : Set _)
      have hV₁_le : V₁ ≤ LinearForms n := sup_le hV_le (Submodule.span_le.mpr (by
        rintro _ (rfl | rfl)
        exacts [hℓ₁, hℓ₂]))
      have hV₁_dim : Module.finrank ℂ V₁ ≤ Module.finrank ℂ V + 2 := by
        have := finiteDimensional_of_le_linearForms hV_le
        have hsp_le : Submodule.span ℂ ({ℓ₁, ℓ₂} : Set _) ≤ LinearForms n :=
          Submodule.span_le.mpr (by rintro _ (rfl | rfl); exacts [hℓ₁, hℓ₂])
        have := finiteDimensional_of_le_linearForms hsp_le
        have hsp_dim : Module.finrank ℂ (Submodule.span ℂ ({ℓ₁, ℓ₂} : Set _)) ≤ 2 := by
          let s : Finset (MvPolynomial (Fin n) ℂ) := {ℓ₁, ℓ₂}
          have hcoe : (s : Set (MvPolynomial (Fin n) ℂ)) = {ℓ₁, ℓ₂} := by simp [s]
          rw [← hcoe]
          exact (finrank_span_finset_le_card s).trans
            ((Finset.card_insert_le _ _).trans (by simp))
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq V
          (Submodule.span ℂ ({ℓ₁, ℓ₂} : Set _))
        change Module.finrank ℂ V₁ + _ = _ at hsup
        omega
      have hcard1 : ℐ₁.card + 1 = ℐ'.card := Finset.card_erase_add_one hQ₀
      have hR_in : R ∈ quadInSubspace V₁ := by
        rw [hReq]
        refine Submodule.add_mem (quadInSubspace V₁)
          ⟨Algebra.adjoin_mono (fun _ hx => Submodule.mem_sup_left hx) hF.1, hF.2⟩
          ⟨?_, hℓ₁.mul hℓ₂⟩
        change ℓ₁ * ℓ₂ ∈ polySubalg V₁
        exact mul_mem
          (Algebra.subset_adjoin (Submodule.mem_sup_right
            (Submodule.subset_span (Set.mem_insert _ _))))
          (Algebra.subset_adjoin (Submodule.mem_sup_right
            (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))))
      have hQ₀_in : Q₀ ∈ Submodule.span ℂ (ℐ₁ : Set _) ⊔ quadInSubspace V₁ := by
        have hsum_eq : c Q₀ • Q₀ + ∑ x ∈ ℐ₁, c x • x = R := by
          rw [← Finset.add_sum_erase _ _ hQ₀] at hRsum
          exact hRsum
        have hQ₀_eq : Q₀ = (c Q₀)⁻¹ • R - ∑ x ∈ ℐ₁, ((c Q₀)⁻¹ * c x) • x := by
          have h1 : c Q₀ • Q₀ = R - ∑ x ∈ ℐ₁, c x • x := by rw [← hsum_eq]; abel
          have h2 := congrArg ((c Q₀)⁻¹ • ·) h1
          rw [smul_smul, inv_mul_cancel₀ hc0, one_smul, smul_sub, Finset.smul_sum] at h2
          simpa [smul_smul] using h2
        rw [hQ₀_eq, sub_eq_add_neg, add_comm]
        refine Submodule.add_mem_sup (neg_mem (Submodule.sum_mem _ fun x hx =>
          Submodule.smul_mem _ _ (Submodule.subset_span hx)))
          (Submodule.smul_mem _ _ hR_in)
      have hstep_cov : Submodule.span ℂ (ℐ' : Set _) ⊔ quadInSubspace V ≤
          Submodule.span ℂ (ℐ₁ : Set _) ⊔ quadInSubspace V₁ := by
        refine sup_le (Submodule.span_le.mpr fun x hx => ?_) ?_
        · by_cases hx0 : x = Q₀
          · exact hx0 ▸ hQ₀_in
          · exact Submodule.mem_sup_left (Submodule.subset_span
              (Finset.mem_erase.mpr ⟨hx0, hx⟩))
        · intro x hx
          exact Submodule.mem_sup_right
            ⟨Algebra.adjoin_mono (fun _ h => Submodule.mem_sup_left h) hx.1, hx.2⟩
      exact ih ℐ₁ V₁ ((Finset.erase_subset _ _).trans hsub) (by omega) hV₁_le (by omega)
        (hcov.trans hstep_cov)
    · push Not at hex
      exact ⟨ℐ', V, hsub, hV_le, by omega, hcov, fun R hR hR0 F hF ℓ₁ hℓ₁ ℓ₂ hℓ₂ =>
        hex R hR hR0 F hF ℓ₁ hℓ₁ ℓ₂ hℓ₂⟩

/-- Claim 5.10 (`cla:case_rk1-dim`, repaired with sharp threshold `1 < δ * |ℬ|`):
if every `Q ∈ 𝒜` satisfies `StructureCaseII` with at least `δ * |ℬ|` elements of `ℬ` and
`1 < δ * |ℬ|`, then there exist `ℐ ⊆ 𝒜` with `|ℐ| < 6 / δ` and `V ≤ LinearForms n` with
`dim V ≤ 288 / δ ^ 2 + 12 / δ` such that `𝒜 ⊆ span ℐ ⊔ ℂ[V]₂`. -/
theorem exists_case_rk1_cover {n : ℕ} {𝒜 ℬ : Finset (MvPolynomial (Fin n) ℂ)} {δ : ℝ}
    (hδ0 : 0 < δ)
    (hquad : ∀ Q ∈ 𝒜 ∪ ℬ, Q.IsHomogeneous 2 ∧ Irreducible Q)
    (hpw : PairwiseLinIndep (𝒜 ∪ ℬ))
    (hB_large : 1 < δ * (ℬ.card : ℝ))
    (hdeg : ∀ Q ∈ 𝒜, δ * (ℬ.card : ℝ) ≤
      ({P : MvPolynomial (Fin n) ℂ | P ∈ ℬ ∧ P ≠ Q ∧ StructureCaseII Q P}).ncard) :
    ∃ (ℐ : Finset (MvPolynomial (Fin n) ℂ)) (V : Submodule ℂ (MvPolynomial (Fin n) ℂ)),
      ℐ ⊆ 𝒜 ∧ (ℐ.card : ℝ) < 6 / δ ∧ V ≤ LinearForms n ∧
      (Module.finrank ℂ V : ℝ) ≤ 288 / δ ^ 2 + 12 / δ ∧
      ∀ Q ∈ 𝒜, Q ∈ Submodule.span ℂ (ℐ : Set (MvPolynomial (Fin n) ℂ)) ⊔ quadInSubspace V := by
  classical
  have := finiteDimensional_linearForms n
  let Γ₂ : MvPolynomial (Fin n) ℂ → Finset (MvPolynomial (Fin n) ℂ) :=
    fun Q => ℬ.filter fun P => P ≠ Q ∧ StructureCaseII Q P
  have hΓ₂_card : ∀ Q ∈ 𝒜, δ * (ℬ.card : ℝ) ≤ ((Γ₂ Q).card : ℝ) := by
    intro Q hQ
    have hset : ({P : MvPolynomial (Fin n) ℂ | P ∈ ℬ ∧ P ≠ Q ∧ StructureCaseII Q P}) =
        (Γ₂ Q : Set _) := by
      ext P; simp [Γ₂]
    have hdegQ := hdeg Q hQ
    rwa [hset, Set.ncard_coe_finset] at hdegQ
  -- Potential `Φ(S) = ∑ P ∈ ℬ, min (deg_S(P)) 2`.
  let degIn : Finset (MvPolynomial (Fin n) ℂ) → MvPolynomial (Fin n) ℂ → ℕ :=
    fun S P => (S.filter fun Q => P ∈ Γ₂ Q).card
  let Φ : Finset (MvPolynomial (Fin n) ℂ) → ℕ :=
    fun S => ∑ P ∈ ℬ, min (degIn S P) 2
  have hΦ_le : ∀ S, Φ S ≤ 2 * ℬ.card := fun S => by
    calc Φ S ≤ ∑ _P ∈ ℬ, 2 := Finset.sum_le_sum fun _ _ => min_le_right _ _
      _ = 2 * ℬ.card := by simp [mul_comm]
  -- Each greedy step adding `Q ∉ S` with `≤ 1` neighbor in `ℬ_{≥ 2}` grows `Φ` by `≥ |Γ₂ Q| - 1`.
  have hstep_Φ : ∀ (S : Finset (MvPolynomial (Fin n) ℂ)) (Q : MvPolynomial (Fin n) ℂ),
      Q ∉ S →
      ((Γ₂ Q).filter fun P => 2 ≤ degIn S P).card ≤ 1 →
      Φ S + ((Γ₂ Q).card - 1) ≤ Φ (insert Q S) := by
    intro S Q hQS hle1
    let low := (Γ₂ Q).filter fun P => degIn S P < 2
    have hlow_sub : low ⊆ ℬ := fun P hP => (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1
    have hlow_card : (Γ₂ Q).card - 1 ≤ low.card := by
      have hsplit :=
        Finset.card_filter_add_card_filter_not (s := Γ₂ Q) (p := fun P => 2 ≤ degIn S P)
      have hlow_eq : low = (Γ₂ Q).filter fun P => ¬ (2 ≤ degIn S P) := by
        ext P; simp [low, not_le]
      rw [hlow_eq]; omega
    have hdeg_inc : ∀ P ∈ low, min (degIn S P) 2 + 1 ≤ min (degIn (insert Q S) P) 2 := by
      intro P hP
      have hPQ : P ∈ Γ₂ Q := (Finset.mem_filter.mp hP).1
      have hlt2 : degIn S P < 2 := (Finset.mem_filter.mp hP).2
      have hfilt : (insert Q S).filter (fun Q' => P ∈ Γ₂ Q') =
          insert Q (S.filter fun Q' => P ∈ Γ₂ Q') := by
        simp only [Finset.filter_insert, hPQ, ↓reduceIte]
      have hcard : degIn (insert Q S) P = degIn S P + 1 := by
        simp only [degIn, hfilt,
          Finset.card_insert_of_notMem (fun h => hQS (Finset.mem_filter.mp h).1)]
      omega
    have hdeg_mono : ∀ P ∈ ℬ, min (degIn S P) 2 ≤ min (degIn (insert Q S) P) 2 := by
      intro P _
      refine min_le_min_right 2 (Finset.card_le_card (Finset.filter_subset_filter _ ?_))
      exact Finset.subset_insert Q S
    have hsum_add : Φ S + low.card ≤ Φ (insert Q S) := by
      calc Φ S + low.card
          = ∑ P ∈ ℬ, (min (degIn S P) 2 + if P ∈ low then 1 else 0) := by
            dsimp only [Φ]
            rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr hlow_sub]
            simp
        _ ≤ ∑ P ∈ ℬ, min (degIn (insert Q S) P) 2 := by
            refine Finset.sum_le_sum fun P hP => ?_
            split_ifs with hPl
            · exact hdeg_inc P hPl
            · simpa using hdeg_mono P hP
    omega
  -- Per-step potential lower bound `stepLb`: `1` if `δ|ℬ| < 2`, `(δ/2)|ℬ|` if `2 ≤ δ|ℬ|`.
  have hstep_real : ∀ Q ∈ 𝒜, (δ * (ℬ.card : ℝ)) / 2 ≤ (((Γ₂ Q).card - 1 : ℕ) : ℝ) ∨
      (δ * (ℬ.card : ℝ) < 2 ∧ 1 ≤ (Γ₂ Q).card - 1) := by
    intro Q hQ
    have hge := hΓ₂_card Q hQ
    have hge2 : 2 ≤ (Γ₂ Q).card := by
      have h1 : (1 : ℝ) < ((Γ₂ Q).card : ℝ) := lt_of_lt_of_le hB_large hge
      have h1' : 1 < (Γ₂ Q).card := by exact_mod_cast h1
      omega
    by_cases h2 : 2 ≤ δ * (ℬ.card : ℝ)
    · left
      have hsub : (((Γ₂ Q).card - 1 : ℕ) : ℝ) = ((Γ₂ Q).card : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hsub]; linarith
    · right
      exact ⟨lt_of_not_ge h2, by omega⟩
  -- Build greedy maximal `ℐ ⊆ 𝒜` by induction on `𝒜.card - S.card`.
  have hgreedy : ∃ ℐ : Finset (MvPolynomial (Fin n) ℂ),
      ℐ ⊆ 𝒜 ∧
      (∀ Q ∈ 𝒜, Q ∉ ℐ → 2 ≤ ((Γ₂ Q).filter fun P => 2 ≤ degIn ℐ P).card) ∧
      ((2 ≤ δ * (ℬ.card : ℝ) → (ℐ.card : ℝ) * (δ * (ℬ.card : ℝ) / 2) ≤ (Φ ℐ : ℝ)) ∧
       (δ * (ℬ.card : ℝ) < 2 → ℐ.card ≤ Φ ℐ)) := by
    suffices ∀ k : ℕ, ∀ S : Finset (MvPolynomial (Fin n) ℂ),
        S ⊆ 𝒜 → 𝒜.card - S.card ≤ k →
        (2 ≤ δ * (ℬ.card : ℝ) → (S.card : ℝ) * (δ * (ℬ.card : ℝ) / 2) ≤ (Φ S : ℝ)) →
        (δ * (ℬ.card : ℝ) < 2 → S.card ≤ Φ S) →
        ∃ ℐ : Finset (MvPolynomial (Fin n) ℂ),
          ℐ ⊆ 𝒜 ∧
          (∀ Q ∈ 𝒜, Q ∉ ℐ → 2 ≤ ((Γ₂ Q).filter fun P => 2 ≤ degIn ℐ P).card) ∧
          ((2 ≤ δ * (ℬ.card : ℝ) → (ℐ.card : ℝ) * (δ * (ℬ.card : ℝ) / 2) ≤ (Φ ℐ : ℝ)) ∧
           (δ * (ℬ.card : ℝ) < 2 → ℐ.card ≤ Φ ℐ)) by
      exact this 𝒜.card ∅ (Finset.empty_subset _) (by simp) (by simp) (by simp)
    intro k
    induction k with
    | zero =>
      intro S hSA hk h1 h2
      have hSeq : S = 𝒜 := Finset.eq_of_subset_of_card_le hSA (by omega)
      refine ⟨S, hSA, fun Q hQ hQS => absurd (hSeq ▸ hQ) hQS, h1, h2⟩
    | succ k ih =>
      intro S hSA hk h1 h2
      by_cases hex : ∃ Q ∈ 𝒜, Q ∉ S ∧ ((Γ₂ Q).filter fun P => 2 ≤ degIn S P).card ≤ 1
      · rcases hex with ⟨Q, hQA, hQS, hle1⟩
        have hS'A : insert Q S ⊆ 𝒜 := Finset.insert_subset hQA hSA
        have hk' : 𝒜.card - (insert Q S).card ≤ k := by
          rw [Finset.card_insert_of_notMem hQS]; omega
        have hΦinc := hstep_Φ S Q hQS hle1
        have h1' : 2 ≤ δ * (ℬ.card : ℝ) →
            ((insert Q S).card : ℝ) * (δ * (ℬ.card : ℝ) / 2) ≤ (Φ (insert Q S) : ℝ) := by
          intro h2B
          have hstep := (hstep_real Q hQA).resolve_right (fun ⟨hlt, _⟩ => not_lt.mpr h2B hlt)
          have hΦR : (Φ S : ℝ) + (((Γ₂ Q).card - 1 : ℕ) : ℝ) ≤ (Φ (insert Q S) : ℝ) := by
            exact_mod_cast hΦinc
          rw [Finset.card_insert_of_notMem hQS, Nat.cast_add, Nat.cast_one]
          have := h1 h2B
          linarith
        have h2' : δ * (ℬ.card : ℝ) < 2 → (insert Q S).card ≤ Φ (insert Q S) := by
          intro hlt2
          have hge1 : (1 : ℝ) < ((Γ₂ Q).card : ℝ) := lt_of_lt_of_le hB_large (hΓ₂_card Q hQA)
          have hcard_gt1 : 1 < (Γ₂ Q).card := by exact_mod_cast hge1
          rw [Finset.card_insert_of_notMem hQS]
          have := h2 hlt2
          omega
        exact ih (insert Q S) hS'A hk' h1' h2'
      · push Not at hex
        exact ⟨S, hSA, fun Q hQ hQS => Nat.succ_le_of_lt (hex Q hQ hQS), h1, h2⟩
  obtain ⟨ℐ, hℐA, hℐ_max, hℐ_bd1, hℐ_bd2⟩ := hgreedy
  -- Claim `cla:sizeI`: `|ℐ| < 6 / δ` (in fact `|ℐ| ≤ 4 / δ`).
  have hℐ_card : (ℐ.card : ℝ) < 6 / δ := by
    have hΦR : (Φ ℐ : ℝ) ≤ 2 * (ℬ.card : ℝ) := by exact_mod_cast hΦ_le ℐ
    have hBpos : (0 : ℝ) < (ℬ.card : ℝ) := by
      have : (0 : ℝ) < δ * (ℬ.card : ℝ) := by linarith
      exact pos_of_mul_pos_right this (le_of_lt hδ0)
    by_cases h2B : 2 ≤ δ * (ℬ.card : ℝ)
    · have hle : (ℐ.card : ℝ) * (δ * (ℬ.card : ℝ) / 2) ≤ 2 * (ℬ.card : ℝ) :=
        (hℐ_bd1 h2B).trans hΦR
      have h4 : (ℐ.card : ℝ) * δ ≤ 4 := by nlinarith
      have h4' : (ℐ.card : ℝ) ≤ 4 / δ := (le_div_iff₀ hδ0).mpr h4
      have hlt : 4 / δ < 6 / δ := div_lt_div_of_pos_right (by norm_num) hδ0
      exact lt_of_le_of_lt h4' hlt
    · have hlt2 : δ * (ℬ.card : ℝ) < 2 := lt_of_not_ge h2B
      have hle : (ℐ.card : ℝ) ≤ 2 * (ℬ.card : ℝ) :=
        (by exact_mod_cast hℐ_bd2 hlt2 : (ℐ.card : ℝ) ≤ (Φ ℐ : ℝ)).trans hΦR
      have h4 : (ℐ.card : ℝ) * δ < 4 := by nlinarith
      have h4' : (ℐ.card : ℝ) < 4 / δ := (lt_div_iff₀ hδ0).mpr h4
      have hlt : 4 / δ < 6 / δ := div_lt_div_of_pos_right (by norm_num) hδ0
      exact h4'.trans hlt
  -- Claim `cla:b_2b3`: for each pair `Q₁ ≠ Q₂ ∈ ℐ`, there is `V₁₂` of dim `≤ 8` covering
  -- `Γ₂ Q₁ ∩ Γ₂ Q₂` inside `span ℐ ⊔ ℂ[V₁₂]₂`.
  have hpair : ∀ Q₁ ∈ ℐ, ∀ Q₂ ∈ ℐ, Q₁ ≠ Q₂ →
      ∃ V₁₂ : Submodule ℂ (MvPolynomial (Fin n) ℂ),
        V₁₂ ≤ LinearForms n ∧ Module.finrank ℂ V₁₂ ≤ 8 ∧
        ∀ P ∈ Γ₂ Q₁ ∩ Γ₂ Q₂,
          P ∈ Submodule.span ℂ ({Q₁} : Set (MvPolynomial (Fin n) ℂ)) ⊔ quadInSubspace V₁₂ := by
    intro Q₁ hQ₁ Q₂ hQ₂ h12
    have hQ₁_info := hquad Q₁ (Finset.mem_union_left _ (hℐA hQ₁))
    have hQ₂_info := hquad Q₂ (Finset.mem_union_left _ (hℐA hQ₂))
    obtain ⟨V₁₂, hV₁₂_le, hV₁₂_dim, hV₁₂_spec⟩ :=
      exists_subspace_minSpace_le_of_sRank_le hQ₁_info.1 hQ₂_info.1 1
    refine ⟨V₁₂, hV₁₂_le, by omega, fun P hP => ?_⟩
    have hP1 : P ∈ Γ₂ Q₁ := (Finset.mem_inter.mp hP).1
    have hP2 : P ∈ Γ₂ Q₂ := (Finset.mem_inter.mp hP).2
    have hPm : P ∈ ℬ := (Finset.mem_filter.mp hP1).1
    have hP_info := hquad P (Finset.mem_union_right _ hPm)
    obtain ⟨c₁, ℓ₁, hc₁0, hℓ₁, hP_eq1⟩ := structureCaseII_eq_smul_add_sq hQ₁_info.1 hP_info.1
      hQ₁_info.2 hP_info.2 (Finset.mem_filter.mp hP1).2.2
    obtain ⟨c₂, ℓ₂, hc₂0, hℓ₂, hP_eq2⟩ := structureCaseII_eq_smul_add_sq hQ₂_info.1 hP_info.1
      hQ₂_info.2 hP_info.2 (Finset.mem_filter.mp hP2).2.2
    have hdiff : c₁ • Q₁ + (-c₂) • Q₂ = (ℓ₂ - ℓ₁) * (ℓ₂ + ℓ₁) := by
      have : c₁ • Q₁ - c₂ • Q₂ = ℓ₂ ^ 2 - ℓ₁ ^ 2 := by
        linear_combination hP_eq2 - hP_eq1
      rw [neg_smul, ← sub_eq_add_neg, this]; ring
    have hdiff_ne : c₁ • Q₁ + (-c₂) • Q₂ ≠ 0 := by
      intro h0
      have hli := hpw.2 Q₁ (Finset.mem_union_left _ (hℐA hQ₁))
        Q₂ (Finset.mem_union_left _ (hℐA hQ₂)) h12
      have := (Fintype.linearIndependent_iff.mp hli) ![c₁, -c₂] (by
        simpa [Fin.sum_univ_two] using h0) 0
      exact hc₁0 (by simpa using this)
    have hs1 : sRank (c₁ • Q₁ + (-c₂) • Q₂) ≤ 1 := by
      rw [hdiff]
      exact sRank_mul_le_one (sub_mem hℓ₂ hℓ₁) (add_mem hℓ₂ hℓ₁)
    have hMS_le : minSpace (c₁ • Q₁ + (-c₂) • Q₂) ≤ V₁₂ := hV₁₂_spec c₁ (-c₂) hs1
    have hmul_ne : (ℓ₂ - ℓ₁) * (ℓ₂ + ℓ₁) ≠ 0 := hdiff ▸ hdiff_ne
    have hMS_eq : minSpace ((ℓ₂ - ℓ₁) * (ℓ₂ + ℓ₁)) =
        Submodule.span ℂ ({ℓ₂ - ℓ₁, ℓ₂ + ℓ₁} : Set _) :=
      minSpace_mul_eq_span (sub_mem hℓ₂ hℓ₁) (add_mem hℓ₂ hℓ₁)
        (left_ne_zero_of_mul hmul_ne) (right_ne_zero_of_mul hmul_ne)
    rw [hdiff, hMS_eq] at hMS_le
    have hsub_mem : ℓ₂ - ℓ₁ ∈ V₁₂ := hMS_le (Submodule.subset_span (Set.mem_insert _ _))
    have hadd_mem : ℓ₂ + ℓ₁ ∈ V₁₂ := hMS_le (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    have hℓ₁_V : ℓ₁ ∈ V₁₂ := by
      have h2ℓ : (2 : ℂ) • ℓ₁ = (ℓ₂ + ℓ₁) - (ℓ₂ - ℓ₁) := by
        rw [show (2 : ℂ) • ℓ₁ = ℓ₁ + ℓ₁ by rw [two_smul]]; ring
      have := Submodule.smul_mem V₁₂ (2 : ℂ)⁻¹ (h2ℓ ▸ sub_mem hadd_mem hsub_mem)
      simpa [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)] using this
    rw [hP_eq1]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ c₁ (Submodule.subset_span rfl)) ?_
    refine ⟨?_, hℓ₁.pow 2⟩
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin hℓ₁_V) 2
  -- Combine `V₁₂` over all pairs in `ℐ ×ˢ ℐ` with `Q₁ ≠ Q₂`.
  let pairs := (ℐ ×ˢ ℐ).filter fun p => p.1 ≠ p.2
  have hV_ex : ∃ V₀ : Submodule ℂ (MvPolynomial (Fin n) ℂ),
      V₀ ≤ LinearForms n ∧ Module.finrank ℂ V₀ ≤ 8 * pairs.card ∧
      ∀ P ∈ ℬ, 2 ≤ degIn ℐ P →
        P ∈ Submodule.span ℂ (ℐ : Set (MvPolynomial (Fin n) ℂ)) ⊔ quadInSubspace V₀ := by
    have hpair_fn : ∀ p : MvPolynomial (Fin n) ℂ × MvPolynomial (Fin n) ℂ,
        ∃ W : Submodule ℂ (MvPolynomial (Fin n) ℂ),
          W ≤ LinearForms n ∧ Module.finrank ℂ W ≤ 8 ∧
          (p ∈ pairs → ∀ P ∈ Γ₂ p.1 ∩ Γ₂ p.2,
            P ∈ Submodule.span ℂ ({p.1} : Set _) ⊔ quadInSubspace W) := by
      intro p
      by_cases hp : p ∈ pairs
      · have hp1 : p.1 ∈ ℐ := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        have hp2 : p.2 ∈ ℐ := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        obtain ⟨W, hW1, hW2, hW3⟩ := hpair p.1 hp1 p.2 hp2 hne
        exact ⟨W, hW1, hW2, fun _ => hW3⟩
      · exact ⟨⊥, bot_le, by simp, fun h => absurd h hp⟩
    choose Wf hWf_le hWf_dim hWf_spec using hpair_fn
    let V₀ : Submodule ℂ (MvPolynomial (Fin n) ℂ) := ⨆ p ∈ pairs, Wf p
    have hV₀_le : V₀ ≤ LinearForms n := iSup₂_le fun p _ => hWf_le p
    have hV₀_dim : Module.finrank ℂ V₀ ≤ 8 * pairs.card := by
      have haux : ∀ s : Finset (MvPolynomial (Fin n) ℂ × MvPolynomial (Fin n) ℂ),
          Module.finrank ℂ (⨆ p ∈ s, Wf p : Submodule ℂ _) ≤ 8 * s.card := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          have hbot : (⨆ p ∈ (∅ : Finset _), Wf p : Submodule ℂ _) = ⊥ := by simp
          rw [hbot, finrank_bot]
          simp
        | @insert a s ha ih =>
          rw [Finset.card_insert_of_notMem ha]
          have heq : (⨆ p ∈ insert a s, Wf p : Submodule ℂ _) =
              Wf a ⊔ (⨆ p ∈ s, Wf p : Submodule ℂ _) := by rw [Finset.iSup_insert]
          rw [heq]
          have := finiteDimensional_of_le_linearForms (hWf_le a)
          have hsub_s : (⨆ p ∈ s, Wf p : Submodule ℂ _) ≤ LinearForms n :=
            iSup₂_le fun p _ => hWf_le p
          have := finiteDimensional_of_le_linearForms hsub_s
          have := Submodule.finrank_sup_add_finrank_inf_eq (Wf a) (⨆ p ∈ s, Wf p)
          have := hWf_dim a
          omega
      exact haux pairs
    refine ⟨V₀, hV₀_le, hV₀_dim, fun P _ hdeg2 => ?_⟩
    dsimp only [degIn] at hdeg2
    obtain ⟨Q₁, hQ₁, Q₂, hQ₂, h12⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (ℐ.filter fun Q => P ∈ Γ₂ Q).card)
    have hQ₁I : Q₁ ∈ ℐ := (Finset.mem_filter.mp hQ₁).1
    have hQ₂I : Q₂ ∈ ℐ := (Finset.mem_filter.mp hQ₂).1
    have hp_mem : (Q₁, Q₂) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hQ₁I, hQ₂I⟩, h12⟩
    have hPin := hWf_spec (Q₁, Q₂) hp_mem P
      (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hQ₁).2, (Finset.mem_filter.mp hQ₂).2⟩)
    have hmono : Submodule.span ℂ ({Q₁} : Set _) ⊔ quadInSubspace (Wf (Q₁, Q₂)) ≤
        Submodule.span ℂ (ℐ : Set _) ⊔ quadInSubspace V₀ := by
      refine sup_le_sup (Submodule.span_mono (Set.singleton_subset_iff.mpr hQ₁I)) ?_
      intro x hx
      refine ⟨Algebra.adjoin_mono ?_ hx.1, hx.2⟩
      exact le_iSup₂ (f := fun p (_ : p ∈ pairs) => Wf p) (Q₁, Q₂) hp_mem
    exact hmono hPin
  obtain ⟨V₀, hV₀_le, hV₀_dim, hB2_cov⟩ := hV_ex
  -- Claim `cla:IfarV`: shrink `ℐ` and enlarge `V` until no `R ≠ 0` in `span ℐ` has `R = F + ℓ₁ ℓ₂`.
  obtain ⟨ℐ', V', hℐ'_sub, hV'_le, hV'_dim, hV'_cov, hfar⟩ :=
    shrink_span_far_from_quadInSubspace ℐ V₀ ℐ.card ℐ V₀
      (Finset.Subset.refl _) le_rfl hV₀_le le_rfl le_rfl
  refine ⟨ℐ', V', hℐ'_sub.trans hℐA, ?_, hV'_le, ?_, ?_⟩
  · exact lt_of_le_of_lt (by exact_mod_cast Finset.card_le_card hℐ'_sub) hℐ_card
  · have hp_le : pairs.card ≤ ℐ.card * ℐ.card :=
      (Finset.card_filter_le _ _).trans (by simp [Finset.card_product])
    have hpR : (pairs.card : ℝ) ≤ (ℐ.card : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast hp_le
    have hV'R : (Module.finrank ℂ V' : ℝ) ≤ 8 * (ℐ.card : ℝ) ^ 2 + 2 * (ℐ.card : ℝ) := by
      have h1 : (Module.finrank ℂ V' : ℝ) ≤ (Module.finrank ℂ V₀ : ℝ) + 2 * (ℐ.card : ℝ) := by
        exact_mod_cast hV'_dim
      have h2 : (Module.finrank ℂ V₀ : ℝ) ≤ 8 * (pairs.card : ℝ) := by exact_mod_cast hV₀_dim
      linarith
    have hℐ_sq : (ℐ.card : ℝ) ^ 2 ≤ (6 / δ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) ℐ.card]
    have hsq_eq : (6 / δ) ^ 2 = 36 / δ ^ 2 := by ring
    rw [hsq_eq] at hℐ_sq
    have h8 : 8 * (36 / δ ^ 2) + 2 * (6 / δ) = 288 / δ ^ 2 + 12 / δ := by ring
    linarith
  · intro Q hQA
    by_cases hQI : Q ∈ ℐ
    · exact hV'_cov (Submodule.mem_sup_left (Submodule.subset_span hQI))
    · have h2 := hℐ_max Q hQA hQI
      obtain ⟨P₁, hP₁, P₂, hP₂, h12⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < ((Γ₂ Q).filter fun P => 2 ≤ degIn ℐ P).card)
      have hP₁G : P₁ ∈ Γ₂ Q := (Finset.mem_filter.mp hP₁).1
      have hP₂G : P₂ ∈ Γ₂ Q := (Finset.mem_filter.mp hP₂).1
      have hP₁m : P₁ ∈ ℬ := (Finset.mem_filter.mp hP₁G).1
      have hP₂m : P₂ ∈ ℬ := (Finset.mem_filter.mp hP₂G).1
      have hP₁_in : P₁ ∈ Submodule.span ℂ (ℐ' : Set _) ⊔ quadInSubspace V' :=
        hV'_cov (hB2_cov P₁ hP₁m (Finset.mem_filter.mp hP₁).2)
      have hP₂_in : P₂ ∈ Submodule.span ℂ (ℐ' : Set _) ⊔ quadInSubspace V' :=
        hV'_cov (hB2_cov P₂ hP₂m (Finset.mem_filter.mp hP₂).2)
      have hQ_info := hquad Q (Finset.mem_union_left _ hQA)
      have hP₁_info := hquad P₁ (Finset.mem_union_right _ hP₁m)
      have hP₂_info := hquad P₂ (Finset.mem_union_right _ hP₂m)
      obtain ⟨c₁, ℓ₁, hc₁0, hℓ₁, hQ_eq1⟩ := structureCaseII_eq_smul_add_sq hP₁_info.1 hQ_info.1
        hP₁_info.2 hQ_info.2 (structureCaseII_symm (Finset.mem_filter.mp hP₁G).2.2)
      obtain ⟨c₂, ℓ₂, hc₂0, hℓ₂, hQ_eq2⟩ := structureCaseII_eq_smul_add_sq hP₂_info.1 hQ_info.1
        hP₂_info.2 hQ_info.2 (structureCaseII_symm (Finset.mem_filter.mp hP₂G).2.2)
      have hdiff_in : c₁ • P₁ - c₂ • P₂ ∈ Submodule.span ℂ (ℐ' : Set _) ⊔ quadInSubspace V' :=
        sub_mem (Submodule.smul_mem _ c₁ hP₁_in) (Submodule.smul_mem _ c₂ hP₂_in)
      rcases Submodule.mem_sup.mp hdiff_in with ⟨R, hR, F, hF, hRF⟩
      have hdiff_eq : c₁ • P₁ - c₂ • P₂ = (ℓ₂ - ℓ₁) * (ℓ₂ + ℓ₁) := by
        have : c₁ • P₁ - c₂ • P₂ = ℓ₂ ^ 2 - ℓ₁ ^ 2 := by linear_combination hQ_eq2 - hQ_eq1
        rw [this]; ring
      have hdiff_ne : c₁ • P₁ - c₂ • P₂ ≠ 0 := by
        intro h0
        have hli := hpw.2 P₁ (Finset.mem_union_right _ hP₁m)
          P₂ (Finset.mem_union_right _ hP₂m) h12
        have := (Fintype.linearIndependent_iff.mp hli) ![c₁, -c₂] (by
          simp [Fin.sum_univ_two, neg_smul, ← sub_eq_add_neg, h0]) 0
        exact hc₁0 (by simpa using this)
      have hR0 : R = 0 := by
        by_contra hRne
        have hReq : R = (-F) + (ℓ₂ - ℓ₁) * (ℓ₂ + ℓ₁) := by
          rw [← hdiff_eq, ← hRF]; abel
        exact hfar R hR hRne (-F) (neg_mem hF) (ℓ₂ - ℓ₁) (sub_mem hℓ₂ hℓ₁)
          (ℓ₂ + ℓ₁) (add_mem hℓ₂ hℓ₁) hReq
      rw [hR0, zero_add, hdiff_eq] at hRF
      have hmul_V : (ℓ₂ - ℓ₁) * (ℓ₂ + ℓ₁) ∈ quadInSubspace V' := hRF ▸ hF
      have hmul_ne : (ℓ₂ - ℓ₁) * (ℓ₂ + ℓ₁) ≠ 0 := hdiff_eq ▸ hdiff_ne
      have hadd_V : ℓ₂ + ℓ₁ ∈ V' :=
        mem_of_mul_mem_quadInSubspace hV'_le (sub_mem hℓ₂ hℓ₁) (add_mem hℓ₂ hℓ₁)
          (left_ne_zero_of_mul hmul_ne) hmul_V
      have hsub_V : ℓ₂ - ℓ₁ ∈ V' :=
        mem_of_mul_mem_quadInSubspace hV'_le (add_mem hℓ₂ hℓ₁) (sub_mem hℓ₂ hℓ₁)
          (right_ne_zero_of_mul hmul_ne) (by rwa [mul_comm])
      have hℓ₁_V : ℓ₁ ∈ V' := by
        have h2ℓ : (2 : ℂ) • ℓ₁ = (ℓ₂ + ℓ₁) - (ℓ₂ - ℓ₁) := by
          rw [show (2 : ℂ) • ℓ₁ = ℓ₁ + ℓ₁ by rw [two_smul]]; ring
        have := Submodule.smul_mem V' (2 : ℂ)⁻¹ (h2ℓ ▸ sub_mem hadd_V hsub_V)
        simpa [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)] using this
      rw [hQ_eq1]
      refine Submodule.add_mem _ (Submodule.smul_mem _ c₁ hP₁_in) (Submodule.mem_sup_right ?_)
      exact ⟨Subalgebra.pow_mem _ (Algebra.subset_adjoin hℓ₁_V) 2, hℓ₁.pow 2⟩

/-- Compiling counterexample showing that the literal statement of Claim 5.10 (`cla:case_rk1-dim`,
`main-amir.tex:1690-1696`) fails when `δ * |ℬ| = 1`: for every `M : ℕ`, with `δ = 1` and `|ℬ| = 1`,
there exist `𝒜, ℬ` of pairwise linearly independent irreducible quadratics where every `Q ∈ 𝒜`
satisfies `StructureCaseII` with `100%` of `ℬ`, yet `dim(span 𝒜) > M`. -/
theorem case_rk1_dim_counterexample_small (M : ℕ) :
    ∃ (n : ℕ) (𝒜 ℬ : Finset (MvPolynomial (Fin n) ℂ)),
      (∀ Q ∈ 𝒜 ∪ ℬ, Q.IsHomogeneous 2 ∧ Irreducible Q) ∧
      PairwiseLinIndep (𝒜 ∪ ℬ) ∧
      (∀ Q ∈ 𝒜, (1 : ℝ) * (ℬ.card : ℝ) ≤
        ({P : MvPolynomial (Fin n) ℂ | P ∈ ℬ ∧ P ≠ Q ∧ StructureCaseII Q P}).ncard) ∧
      M < Module.finrank ℂ (Submodule.span ℂ (𝒜 : Set (MvPolynomial (Fin n) ℂ))) := by
  classical
  let n : ℕ := M + 5
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩
  let B : MvPolynomial (Fin n) ℂ := X i0 * X i1 + X i2 * X i3
  let Qfn : Fin (M + 1) → MvPolynomial (Fin n) ℂ := fun t =>
    B + X (⟨t.val + 4, by omega⟩ : Fin n) ^ 2
  have hB2 : B.IsHomogeneous 2 :=
    ((isHomogeneous_X ℂ i0).mul (isHomogeneous_X ℂ i1)).add
      ((isHomogeneous_X ℂ i2).mul (isHomogeneous_X ℂ i3))
  have hB_pd : ∀ k : Fin 4,
      pderiv (⟨k.val, by omega⟩ : Fin n) B =
        X (⟨if k.val = 0 then 1 else if k.val = 1 then 0 else if k.val = 2 then 3 else 2,
          by split_ifs <;> omega⟩ : Fin n) := by
    intro k
    fin_cases k <;> simp [B, i0, i1, i2, i3, pderiv_X, Fin.ext_iff]
  have hX_in_ms : ∀ (P : MvPolynomial (Fin n) ℂ),
      (∀ k : Fin 4, X (⟨k.val, by omega⟩ : Fin n) ∈ minSpace P) →
      P.IsHomogeneous 2 → Irreducible P := by
    intro P hmem hP2
    rw [irreducible_iff_two_le_sRank hP2]
    have hli : LinearIndependent ℂ (fun k : Fin 4 =>
        (X (⟨k.val, by omega⟩ : Fin n) : MvPolynomial (Fin n) ℂ)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      have h0 := congrArg (eval (Pi.single (⟨k.val, by omega⟩ : Fin n) (1 : ℂ))) hc
      simp only [map_sum, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, eval_C, eval_X,
        map_zero] at h0
      rw [Finset.sum_eq_single k] at h0
      · simpa [Pi.single_apply] using h0
      · intro j _ hjk
        have hne : (⟨j.val, by omega⟩ : Fin n) ≠ ⟨k.val, by omega⟩ := fun h =>
          hjk (Fin.ext (Fin.mk.inj h))
        simp [hne]
      · intro hnot; exact absurd (mem_univ k) hnot
    have hle : Submodule.span ℂ (Set.range fun k : Fin 4 =>
        (X (⟨k.val, by omega⟩ : Fin n) : MvPolynomial (Fin n) ℂ)) ≤ minSpace P := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hmem k
    have := finiteDimensional_linearForms n
    have := finiteDimensional_of_le_linearForms (minSpace_le_linearForms hP2)
    have h4 : 4 ≤ Module.finrank ℂ (minSpace P) := by
      calc 4 = Fintype.card (Fin 4) := by simp
        _ = Module.finrank ℂ (Submodule.span ℂ (Set.range fun k : Fin 4 =>
              (X (⟨k.val, by omega⟩ : Fin n) : MvPolynomial (Fin n) ℂ))) :=
            (finrank_span_eq_card hli).symm
        _ ≤ Module.finrank ℂ (minSpace P) := Submodule.finrank_mono hle
    have hle2 := finrank_minSpace_le_two_mul_sRank hP2
    omega
  have hB_irr : Irreducible B := hX_in_ms B (fun k => by
    fin_cases k
    · have h := hB_pd 1; dsimp at h; exact h ▸ Submodule.subset_span ⟨i1, rfl⟩
    · have h := hB_pd 0; dsimp at h; exact h ▸ Submodule.subset_span ⟨i0, rfl⟩
    · have h := hB_pd 3; dsimp at h; exact h ▸ Submodule.subset_span ⟨i3, rfl⟩
    · have h := hB_pd 2; dsimp at h; exact h ▸ Submodule.subset_span ⟨i2, rfl⟩) hB2
  have hQ_hom : ∀ t : Fin (M + 1), (Qfn t).IsHomogeneous 2 := fun t =>
    hB2.add ((isHomogeneous_X ℂ _).pow 2)
  have hQ_irr : ∀ t : Fin (M + 1), Irreducible (Qfn t) := fun t =>
    hX_in_ms (Qfn t) (fun k => by
      have hpd_eq : ∀ j : Fin 4, pderiv (⟨j.val, by omega⟩ : Fin n) (Qfn t) =
          pderiv (⟨j.val, by omega⟩ : Fin n) B := fun j => by
        have hne : (⟨t.val + 4, by omega⟩ : Fin n) ≠ ⟨j.val, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [Qfn, sq, pderiv_X, hne]
      fin_cases k
      · have h := (hpd_eq 1).trans (hB_pd 1); dsimp at h; exact h ▸ Submodule.subset_span ⟨i1, rfl⟩
      · have h := (hpd_eq 0).trans (hB_pd 0); dsimp at h; exact h ▸ Submodule.subset_span ⟨i0, rfl⟩
      · have h := (hpd_eq 3).trans (hB_pd 3); dsimp at h; exact h ▸ Submodule.subset_span ⟨i3, rfl⟩
      · have h := (hpd_eq 2).trans (hB_pd 2); dsimp at h; exact h ▸ Submodule.subset_span ⟨i2, rfl⟩)
      (hQ_hom t)
  -- `B` and `Qfn 0, ..., Qfn M` are jointly linearly independent.
  let allVec : Fin (M + 2) → MvPolynomial (Fin n) ℂ := Fin.cons B Qfn
  have hall_li : LinearIndependent ℂ allVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsucc : ∀ t : Fin (M + 1), c t.succ = 0 := by
      intro t
      let wt : Fin n → ℂ := Pi.single (⟨t.val + 4, by omega⟩ : Fin n) 1
      have hev := congrArg (eval wt) hc
      rw [Fin.sum_univ_succ] at hev
      simp only [allVec, Fin.cons_zero, Fin.cons_succ, map_add, map_sum, Algebra.smul_def,
        MvPolynomial.algebraMap_eq, map_mul, eval_C, map_zero] at hev
      have hBwt : eval wt B = 0 := by
        have hne0 : i0 ≠ ⟨t.val + 4, by omega⟩ := fun h => by
          have := Fin.mk.inj h; omega
        have hne2 : i2 ≠ ⟨t.val + 4, by omega⟩ := fun h => by
          have := Fin.mk.inj h; omega
        have h0 : wt i0 = 0 := Pi.single_eq_of_ne hne0 _
        have h2 : wt i2 = 0 := Pi.single_eq_of_ne hne2 _
        simp [B, h0, h2]
      have hQwt : ∀ s : Fin (M + 1), eval wt (Qfn s) = if s = t then 1 else 0 := fun s => by
        simp only [Qfn, map_add, map_pow, eval_X, hBwt, zero_add]
        by_cases hst : s = t
        · subst hst; simp [wt]
        · have hne : (⟨s.val + 4, by omega⟩ : Fin n) ≠ ⟨t.val + 4, by omega⟩ := fun h =>
            hst (Fin.ext (by have := Fin.mk.inj h; omega))
          simp [hst, wt, Pi.single_eq_of_ne hne]
      simp only [hBwt, mul_zero, zero_add, hQwt, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', mem_univ, ↓reduceIte] at hev
      exact hev
    have h0 : c 0 = 0 := by
      simp only [Fin.sum_univ_succ, allVec, Fin.cons_zero, Fin.cons_succ, hsucc, zero_smul,
        Finset.sum_const_zero, add_zero] at hc
      exact (smul_eq_zero.mp hc).resolve_right hB_irr.ne_zero
    intro j
    refine Fin.cases h0 hsucc j
  let 𝒜 : Finset (MvPolynomial (Fin n) ℂ) := univ.image Qfn
  let ℬ : Finset (MvPolynomial (Fin n) ℂ) := {B}
  refine ⟨n, 𝒜, ℬ, ?_, ?_, ?_, ?_⟩
  · intro Q hQ
    rcases Finset.mem_union.mp hQ with hQA | hQB
    · rcases Finset.mem_image.mp hQA with ⟨t, _, rfl⟩
      exact ⟨hQ_hom t, hQ_irr t⟩
    · rw [Finset.mem_singleton.mp hQB]; exact ⟨hB2, hB_irr⟩
  · refine ⟨fun Q hQ => ?_, fun P hP Q hQ hPQ => ?_⟩
    · rcases Finset.mem_union.mp hQ with hQA | hQB
      · rcases Finset.mem_image.mp hQA with ⟨t, _, rfl⟩; exact (hQ_irr t).ne_zero
      · rw [Finset.mem_singleton.mp hQB]; exact hB_irr.ne_zero
    · have hmem : ∀ R ∈ 𝒜 ∪ ℬ, ∃ j : Fin (M + 2), allVec j = R := by
        intro R hR
        rcases Finset.mem_union.mp hR with hRA | hRB
        · rcases Finset.mem_image.mp hRA with ⟨t, _, rfl⟩; exact ⟨t.succ, rfl⟩
        · exact ⟨0, (Finset.mem_singleton.mp hRB).symm⟩
      rcases hmem P hP with ⟨i, rfl⟩
      rcases hmem Q hQ with ⟨j, rfl⟩
      have hij : i ≠ j := fun h => hPQ (congrArg allVec h)
      have hpair_li : LinearIndependent ℂ (allVec ∘ ![i, j]) :=
        hall_li.comp ![i, j] (by
          intro a b hab
          fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab hij |
            exact absurd hab.symm hij)
      have heq : allVec ∘ ![i, j] = ![allVec i, allVec j] := by
        ext k; fin_cases k <;> rfl
      rwa [heq] at hpair_li
  · intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨t, _, rfl⟩
    have hBQ : B ≠ Qfn t := fun h => by
      have := hall_li.injective (show allVec 0 = allVec t.succ from h)
      exact Fin.succ_ne_zero t this.symm
    have hII : StructureCaseII (Qfn t) B :=
      ⟨1, -1, Or.inl one_ne_zero, X ⟨t.val + 4, by omega⟩, isHomogeneous_X ℂ _,
        by simp [Qfn]⟩
    have hB_in : B ∈ {P : MvPolynomial (Fin n) ℂ | P ∈ ℬ ∧ P ≠ Qfn t ∧ StructureCaseII (Qfn t) P} :=
      ⟨Finset.mem_singleton_self B, hBQ, hII⟩
    have hpos : 1 ≤ ({P : MvPolynomial (Fin n) ℂ |
        P ∈ ℬ ∧ P ≠ Qfn t ∧ StructureCaseII (Qfn t) P}).ncard :=
      Nat.succ_le_of_lt ((Set.ncard_pos
        (s := {P : MvPolynomial (Fin n) ℂ | P ∈ ℬ ∧ P ≠ Qfn t ∧ StructureCaseII (Qfn t) P})
        (ℬ.finite_toSet.subset fun _ h => h.1)).mpr ⟨B, hB_in⟩)
    simp only [ℬ, Finset.card_singleton, Nat.cast_one, mul_one]
    exact_mod_cast hpos
  · have hQ_li : LinearIndependent ℂ Qfn := hall_li.comp Fin.succ (Fin.succ_injective _)
    have hspan_eq : Submodule.span ℂ (𝒜 : Set (MvPolynomial (Fin n) ℂ)) =
        Submodule.span ℂ (Set.range Qfn) := by simp [𝒜]
    rw [hspan_eq, finrank_span_eq_card hQ_li, Fintype.card_fin]
    omega

/-- Claim 5.3 (`cla:Q_2-dim`, unconditional): for any `δ`-PSG configuration `𝒬`, there exist
`ℐ ⊆ 𝒬` with `|ℐ| < 600 / δ` and `V' ≤ LinearForms n` with `dim V' ≤ 3000000 / δ ^ 2` such that
`𝒬₂ ⊆ span ℐ ⊔ ℂ[V']₂`. -/
theorem exists_partQ2_cover {n : ℕ} {𝒬 : Finset (MvPolynomial (Fin n) ℂ)} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (h𝒬 : IsDeltaPSGConfig 𝒬 δ) :
    ∃ (ℐ : Finset (MvPolynomial (Fin n) ℂ)) (V' : Submodule ℂ (MvPolynomial (Fin n) ℂ)),
      ℐ ⊆ 𝒬 ∧ (ℐ.card : ℝ) < 600 / δ ∧ V' ≤ LinearForms n ∧
      (Module.finrank ℂ V' : ℝ) ≤ 3000000 / δ ^ 2 ∧
      ∀ Q ∈ partQ2 𝒬 δ,
        Q ∈ Submodule.span ℂ (ℐ : Set (MvPolynomial (Fin n) ℂ)) ⊔ quadInSubspace V' := by
  classical
  let 𝒬₂ : Finset (MvPolynomial (Fin n) ℂ) := 𝒬.filter fun Q => Q ∈ partQ2 𝒬 δ
  by_cases hlarge : 1 < (δ / 100) * (𝒬.card : ℝ)
  · have hunion : 𝒬₂ ∪ 𝒬 = 𝒬 := Finset.union_eq_right.mpr (Finset.filter_subset _ _)
    obtain ⟨ℐ, V', hℐ_sub, hℐ_card, hV'_le, hV'_dim, hcov⟩ :=
      exists_case_rk1_cover (𝒜 := 𝒬₂) (ℬ := 𝒬) (δ := δ / 100)
        (by linarith)
        (by rw [hunion]; exact h𝒬.1)
        (by rw [hunion]; exact h𝒬.2.1)
        hlarge
        (fun Q hQ => by
          have hQ2 : Q ∈ partQ2 𝒬 δ := (Finset.mem_filter.mp hQ).2
          have hsub : psgNeighborsII 𝒬 Q ⊆
              {P : MvPolynomial (Fin n) ℂ | P ∈ 𝒬 ∧ P ≠ Q ∧ StructureCaseII Q P} :=
            fun P hP => ⟨hP.1, hP.2.1, hP.2.2.2⟩
          have hle_nc : (psgNeighborsII 𝒬 Q).ncard ≤
              ({P : MvPolynomial (Fin n) ℂ | P ∈ 𝒬 ∧ P ≠ Q ∧ StructureCaseII Q P}).ncard :=
            Set.ncard_le_ncard hsub (𝒬.finite_toSet.subset fun _ h => h.1)
          exact hQ2.2.trans (by exact_mod_cast hle_nc))
    refine ⟨ℐ, V', hℐ_sub.trans (Finset.filter_subset _ _), by linarith, hV'_le, ?_, ?_⟩
    · have h1 : 288 / (δ / 100) ^ 2 + 12 / (δ / 100) = 2880000 / δ ^ 2 + 1200 / δ := by
        field_simp; ring
      have h2 : 1200 / δ ≤ 1200 / δ ^ 2 := by
        rw [div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]
        nlinarith
      have h3 : (2880000 : ℝ) / δ ^ 2 + 1200 / δ ^ 2 ≤ 3000000 / δ ^ 2 := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg δ)
      linarith
    · intro Q hQ
      exact hcov Q (Finset.mem_filter.mpr ⟨hQ.1, hQ⟩)
  · have hle : (𝒬.card : ℝ) ≤ 100 / δ := by
      have : (δ / 100) * (𝒬.card : ℝ) ≤ 1 := not_lt.mp hlarge
      rw [le_div_iff₀ hδ0]; linarith
    refine ⟨𝒬₂, ⊥, Finset.filter_subset _ _, ?_, bot_le, ?_, ?_⟩
    · have hc : (𝒬₂.card : ℝ) ≤ (𝒬.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have hlt : 100 / δ < 600 / δ := div_lt_div_of_pos_right (by norm_num) hδ0
      linarith
    · simp only [finrank_bot, Nat.cast_zero]
      exact div_nonneg (by norm_num) (sq_nonneg δ)
    · intro Q hQ
      exact Submodule.mem_sup_left (Submodule.subset_span (Finset.mem_filter.mpr ⟨hQ.1, hQ⟩))


end Papers.arxiv_2202_04932

end
