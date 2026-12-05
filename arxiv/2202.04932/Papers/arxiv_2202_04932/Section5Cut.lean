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

public import Papers.arxiv_2202_04932.PartitionBounds
public import Papers.arxiv_2202_04932.ProjectionMapBounds
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Section 5.4 Four-Way Partition, Cut Lemmas, Uniqueness, and Projection Linearization

This module formalizes the four-way partition `𝒬 = LRV ∪ LRIdealV ∪ HRV ∪ HRIdealV`
(`eq:Q_v`, `eq:Q_ideal`, `eq:v`, `eq:J_ideal`), Observation 5.6 (`obs:cut-case-1`),
Claim 5.7 (`cla:C-unique`), Claim 5.8 (`cla:J-unique`), Claim 5.9 (`cla:C,J-large`), and the
projection-map factoring and linearization lemmas used in Claim 5.12 (`cla:B2`) of
Peleg–Shpilka (arXiv:2202.04932).

## Main definitions

* `Papers.arxiv_2202_04932.LRV`: `{Q ∈ 𝒬 | Q ∈ quadInSubspace V}` (`eq:Q_v`).
* `Papers.arxiv_2202_04932.LRIdealV`: `{Q ∈ 𝒬 | Q ∈ idealOf V ∧ Q ∉ quadInSubspace V}`
  (`eq:Q_ideal`).
* `Papers.arxiv_2202_04932.HRV`: `{Q ∈ 𝒬 | Q ∈ span 𝒥 ⊔ quadInSubspace V ∧ Q ∉ quadInSubspace V}`
  (`eq:v`).
* `Papers.arxiv_2202_04932.HRIdealV`: `{Q ∈ 𝒬 | Q ∈ span 𝒥 ⊔ idealOf V ∧ Q ∉ idealOf V ∧
  Q ∉ HRV}` (`eq:J_ideal`).

## Main results

* `Papers.arxiv_2202_04932.obs_cut_case_1_part1`, `obs_cut_case_1_part2`: Observation 5.6
  (`obs:cut-case-1`).
* `Papers.arxiv_2202_04932.claim_C_unique_part1`, `claim_C_unique_part2`: Claim 5.7
  (`cla:C-unique`).
* `Papers.arxiv_2202_04932.claim_J_unique`: Claim 5.8 (`cla:J-unique`).
* `Papers.arxiv_2202_04932.claim_CJ_large`: Claim 5.9 (`cla:C,J-large`).
* `Papers.arxiv_2202_04932.projMap_mem_idealOf_exists_linear`,
  `projMap_radical_third_linear_of_lrv`, `projMap_radical_third_linear_of_ideal`,
  `projMap_radical_lrv_span_z_lP`: projection factoring and linearization lemmas for `cla:B2`.
-/

public section

namespace Papers.arxiv_2202_04932

open Finset MvPolynomial MeasureTheory

/-! ### Four-way partition `LRV`, `LRIdealV`, `HRV`, `HRIdealV` -/

/-- Quadratics in `𝒬` lying purely in `ℂ[V]₂` (`eq:Q_v`). -/
@[expose] def LRV {n : ℕ} (𝒬 : Finset (MvPolynomial (Fin n) ℂ))
    (V : Submodule ℂ (MvPolynomial (Fin n) ℂ)) : Set (MvPolynomial (Fin n) ℂ) :=
  {Q | Q ∈ 𝒬 ∧ Q ∈ quadInSubspace V}

/-- Quadratics in `𝒬` lying in `⟨V⟩ \ ℂ[V]₂` (`eq:Q_ideal`). -/
@[expose] def LRIdealV {n : ℕ} (𝒬 : Finset (MvPolynomial (Fin n) ℂ))
    (V : Submodule ℂ (MvPolynomial (Fin n) ℂ)) : Set (MvPolynomial (Fin n) ℂ) :=
  {Q | Q ∈ 𝒬 ∧ Q ∈ idealOf V ∧ Q ∉ quadInSubspace V}

/-- Quadratics in `𝒬` lying in `span(𝒥, ℂ[V]₂) \ ℂ[V]₂` (`eq:v`). -/
@[expose] def HRV {n : ℕ} (𝒬 𝒥 : Finset (MvPolynomial (Fin n) ℂ))
    (V : Submodule ℂ (MvPolynomial (Fin n) ℂ)) : Set (MvPolynomial (Fin n) ℂ) :=
  {Q | Q ∈ 𝒬 ∧ Q ∈ Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ)) ⊔ quadInSubspace V ∧
    Q ∉ quadInSubspace V}

/-- Quadratics in `𝒬` lying in `(span(𝒥, ⟨V⟩) \ ⟨V⟩) \ HRV` (`eq:J_ideal`). -/
@[expose] def HRIdealV {n : ℕ} (𝒬 𝒥 : Finset (MvPolynomial (Fin n) ℂ))
    (V : Submodule ℂ (MvPolynomial (Fin n) ℂ)) : Set (MvPolynomial (Fin n) ℂ) :=
  {Q | Q ∈ 𝒬 ∧
    Q ∈ Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ)) ⊔ (idealOf V).restrictScalars ℂ ∧
    Q ∉ idealOf V ∧ Q ∉ HRV 𝒬 𝒥 V}

/-- Restricting modulo `V` does not increase quadratic rank `sRank`. -/
lemma sRank_restrictPerp_le {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) {Q : MvPolynomial (Fin n) ℂ} (hQ : Q.IsHomogeneous 2) :
    sRank (restrictPerp V hV Q) ≤ sRank Q := by
  obtain ⟨a, b, ha, hb, hrep⟩ := hasQuadRep_sRank hQ
  refine sRank_le_of_hasQuadRep ⟨fun k => restrictPerp V hV (a k), fun k => restrictPerp V hV (b k),
    fun k => restrictPerp_isHomogeneous hV (ha k),
    fun k => restrictPerp_isHomogeneous hV (hb k), ?_⟩
  conv_lhs => rw [hrep]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => map_mul _ _ _

/-- Under the rank-distance guarantee on `(V, 𝒥)`, no element of `HRV` belongs to `idealOf V`. -/
lemma hrv_not_mem_idealOf {n : ℕ} {𝒬 𝒥 : Finset (MvPolynomial (Fin n) ℂ)}
    {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)} (hV : V ≤ LinearForms n)
    (hrank : ∀ R ∈ Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ)), R ≠ 0 →
      2 < sRank (restrictPerp V hV R))
    {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ∈ HRV 𝒬 𝒥 V) : Q ∉ idealOf V := by
  intro hQid
  rcases Submodule.mem_sup.mp hQ.2.1 with ⟨R, hR, F, hF, hRF⟩
  have hFid : F ∈ idealOf V := quadInSubspace_le_idealOf hV hF
  have hRid : R ∈ idealOf V := by
    have : R = Q - F := by rw [← hRF]; abel
    rw [this]; exact Ideal.sub_mem _ hQid hFid
  have hR0 : R = 0 := by
    by_contra hRne
    have h0 : restrictPerp V hV R = 0 := (restrictPerp_eq_zero_iff hV R).mpr hRid
    have hgt := hrank R hR hRne
    rw [h0] at hgt
    have hsr0 : sRank (0 : MvPolynomial (Fin n) ℂ) = 0 :=
      (sRank_eq_zero_iff (isHomogeneous_zero (Fin n) ℂ 2)).mpr rfl
    omega
  rw [hR0, zero_add] at hRF
  exact hQ.2.2 (hRF ▸ hF)

/-- Every `Q ∈ 𝒬` covered by `span 𝒥 ⊔ idealOf V` falls into one of the four sets
`LRV`, `LRIdealV`, `HRV`, `HRIdealV`. -/
lemma mem_four_way_partition {n : ℕ} {𝒬 𝒥 : Finset (MvPolynomial (Fin n) ℂ)}
    {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hcov : ∀ Q ∈ 𝒬, Q ∈ Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ)) ⊔
      (idealOf V).restrictScalars ℂ)
    {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ∈ 𝒬) :
    Q ∈ LRV 𝒬 V ∨ Q ∈ LRIdealV 𝒬 V ∨ Q ∈ HRV 𝒬 𝒥 V ∨ Q ∈ HRIdealV 𝒬 𝒥 V := by
  by_cases hQV : Q ∈ quadInSubspace V
  · exact Or.inl ⟨hQ, hQV⟩
  by_cases hQid : Q ∈ idealOf V
  · exact Or.inr (Or.inl ⟨hQ, hQid, hQV⟩)
  by_cases hQhrv : Q ∈ HRV 𝒬 𝒥 V
  · exact Or.inr (Or.inr (Or.inl hQhrv))
  · exact Or.inr (Or.inr (Or.inr ⟨hQ, hcov Q hQ, hQid, hQhrv⟩))

/-- Every `Q ∈ HRV ∪ HRIdealV` satisfies `2 < sRank (restrictPerp V hV Q)` and hence
`2 < sRank Q`. -/
lemma sRank_restrictPerp_gt_two_of_mem_hr {n : ℕ} {𝒬 𝒥 : Finset (MvPolynomial (Fin n) ℂ)}
    {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)} (hV : V ≤ LinearForms n)
    (hrank : ∀ R ∈ Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ)), R ≠ 0 →
      2 < sRank (restrictPerp V hV R))
    {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ∈ HRV 𝒬 𝒥 V ∪ HRIdealV 𝒬 𝒥 V) :
    2 < sRank (restrictPerp V hV Q) := by
  have hQnot : Q ∉ idealOf V := by
    rcases hQ with h | h
    · exact hrv_not_mem_idealOf hV hrank h
    · exact h.2.2.1
  have hQmem : Q ∈ Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ)) ⊔
      (idealOf V).restrictScalars ℂ := by
    rcases hQ with h | h
    · have hq_le : quadInSubspace V ≤ (idealOf V).restrictScalars ℂ :=
        fun _ hx => quadInSubspace_le_idealOf hV hx
      exact (sup_le_sup le_rfl hq_le) h.2.1
    · exact h.2.1
  rcases Submodule.mem_sup.mp hQmem with ⟨R, hR, I, hI, hRI⟩
  have hR0 : R ≠ 0 := by
    rintro rfl; rw [zero_add] at hRI; exact hQnot (hRI ▸ hI)
  have heq : restrictPerp V hV Q = restrictPerp V hV R := by
    rw [← hRI, map_add, (restrictPerp_eq_zero_iff hV I).mpr hI, add_zero]
  rw [heq]
  exact hrank R hR hR0

/-- Helper: if `Q` is homogeneous of degree 2 and `Q ∈ idealOf (span {v₁, v₂})`,
then `sRank Q ≤ 2`. -/
lemma sRank_le_two_of_structureCaseIII_left {n : ℕ} {P Q T : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous 2) (hIII : StructureCaseIII P Q T) : sRank P ≤ 2 := by
  rcases hIII with ⟨v₁, hv₁, v₂, hv₂, hPid, _, _⟩
  obtain ⟨u₁, hu₁, u₂, hu₂, hPeq⟩ := exists_quad_eq_mul_add_mul_of_mem_ideal_pair hP hv₁ hv₂ hPid
  refine sRank_le_of_hasQuadRep ⟨![v₁, v₂], ![u₁, u₂], ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> assumption
  · intro k; fin_cases k <;> assumption
  · simp [Fin.sum_univ_two, hPeq]

/-! ### Observation 5.6 (`obs:cut-case-1`) -/

/-- Observation 5.6 (`obs:cut-case-1`), part 1: if `P ∈ LRIdealV ∪ LRV` and
`Q ∈ HRIdealV ∪ HRV` have a third polynomial `T ∈ √⟨P, Q⟩` (`T` homogeneous quadratic), then
`StructureCaseI P Q T` holds. -/
theorem obs_cut_case_1_part1 {n : ℕ} {𝒬 𝒥 : Finset (MvPolynomial (Fin n) ℂ)}
    {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)} (hV : V ≤ LinearForms n)
    (hquad : ∀ F ∈ 𝒬, F.IsHomogeneous 2 ∧ Irreducible F)
    (hrank : ∀ R ∈ Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ)), R ≠ 0 →
      2 < sRank (restrictPerp V hV R))
    {P Q T : MvPolynomial (Fin n) ℂ}
    (hP : P ∈ LRIdealV 𝒬 V ∪ LRV 𝒬 V) (hQ : Q ∈ HRIdealV 𝒬 𝒥 V ∪ HRV 𝒬 𝒥 V)
    (hT : T.IsHomogeneous 2)
    (hTrad : T ∈ (Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) ℂ))).radical) :
    StructureCaseI P Q T := by
  have hPm : P ∈ 𝒬 := by rcases hP with h | h <;> exact h.1
  have hQm : Q ∈ 𝒬 := by rcases hQ with h | h <;> exact h.1
  have hPid : P ∈ idealOf V := by
    rcases hP with h | h
    · exact h.2.1
    · exact quadInSubspace_le_idealOf hV h.2
  have hQsr : 2 < sRank (restrictPerp V hV Q) :=
    sRank_restrictPerp_gt_two_of_mem_hr hV hrank hQ.symm
  rcases shpilka_structure_theorem (hquad P hPm).1 (hquad Q hQm).1 hT hTrad with h1 | h2 | h3
  · exact h1
  · exfalso
    rcases h2 with ⟨α, β, hne, ℓ, hℓ, heq⟩
    have hβ0 : β ≠ 0 := by
      intro h0; rw [h0, zero_smul, add_zero] at heq
      have hα0 : α ≠ 0 := hne.resolve_right (not_not.mpr h0)
      have hPsq : P = α⁻¹ • ℓ ^ 2 := by
        rw [← heq, smul_smul, inv_mul_cancel₀ hα0, one_smul]
      have hsr : sRank P ≤ 1 := by
        rw [hPsq, sRank_smul (inv_ne_zero hα0) (hℓ.pow 2), sq]
        exact sRank_mul_le_one hℓ hℓ
      have hge := (irreducible_iff_two_le_sRank (hquad P hPm).1).mp (hquad P hPm).2
      omega
    have hrp : restrictPerp V hV (β • Q) = (restrictPerp V hV ℓ) ^ 2 := by
      have h1 := congrArg (restrictPerp V hV) heq
      rw [map_add, map_smul, (restrictPerp_eq_zero_iff hV P).mpr hPid, smul_zero, zero_add,
        map_pow] at h1
      exact h1
    have hsr_le : sRank (restrictPerp V hV Q) ≤ 1 := by
      have h1 : sRank (restrictPerp V hV (β • Q)) = sRank (restrictPerp V hV Q) := by
        rw [map_smul]
        exact sRank_smul hβ0 (restrictPerp_isHomogeneous hV (hquad Q hQm).1)
      rw [← h1, hrp, sq]
      exact sRank_mul_le_one (restrictPerp_isHomogeneous hV hℓ) (restrictPerp_isHomogeneous hV hℓ)
    omega
  · exfalso
    have hle := sRank_le_two_of_structureCaseIII_left (hquad Q hQm).1 (structureCaseIII_symm h3)
    have hle' := sRank_restrictPerp_le hV (hquad Q hQm).1
    omega

/-- Observation 5.6 (`obs:cut-case-1`), part 2: if `P ∈ HRIdealV` and
`Q ∈ LRIdealV ∪ LRV ∪ HRV` have a third polynomial `T ∈ √⟨P, Q⟩` (`T` homogeneous quadratic), then
`StructureCaseI P Q T` holds. -/
theorem obs_cut_case_1_part2 {n : ℕ} {𝒬 𝒥 : Finset (MvPolynomial (Fin n) ℂ)}
    {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)} (hV : V ≤ LinearForms n)
    (hquad : ∀ F ∈ 𝒬, F.IsHomogeneous 2 ∧ Irreducible F)
    (hrank : ∀ R ∈ Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ)), R ≠ 0 →
      2 < sRank (restrictPerp V hV R))
    {P Q T : MvPolynomial (Fin n) ℂ}
    (hP : P ∈ HRIdealV 𝒬 𝒥 V)
    (hQ : Q ∈ LRIdealV 𝒬 V ∪ LRV 𝒬 V ∪ HRV 𝒬 𝒥 V)
    (hT : T.IsHomogeneous 2)
    (hTrad : T ∈ (Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) ℂ))).radical) :
    StructureCaseI P Q T := by
  rcases hQ with hQL | hQhrv
  · exact structureCaseI_symm (obs_cut_case_1_part1 hV hquad hrank hQL (Or.inl hP) hT
      (by simpa [Set.pair_comm] using hTrad))
  · have hPm : P ∈ 𝒬 := hP.1
    have hQm : Q ∈ 𝒬 := hQhrv.1
    have hPsr : 2 < sRank (restrictPerp V hV P) :=
      sRank_restrictPerp_gt_two_of_mem_hr hV hrank (Or.inr hP)
    rcases shpilka_structure_theorem (hquad P hPm).1 (hquad Q hQm).1 hT hTrad with h1 | h2 | h3
    · exact h1
    · exfalso
      rcases h2 with ⟨α, β, hne, ℓ, hℓ, heq⟩
      have hα0 : α ≠ 0 := by
        intro h0; rw [h0, zero_smul, zero_add] at heq
        have hβ0 : β ≠ 0 := hne.resolve_left (not_not.mpr h0)
        have hQsq : Q = β⁻¹ • ℓ ^ 2 := by
          rw [← heq, smul_smul, inv_mul_cancel₀ hβ0, one_smul]
        have hsr : sRank Q ≤ 1 := by
          rw [hQsq, sRank_smul (inv_ne_zero hβ0) (hℓ.pow 2), sq]
          exact sRank_mul_le_one hℓ hℓ
        have hge := (irreducible_iff_two_le_sRank (hquad Q hQm).1).mp (hquad Q hQm).2
        omega
      rcases Submodule.mem_sup.mp hP.2.1 with ⟨RP, hRP, IP, hIP, hPeq⟩
      rcases Submodule.mem_sup.mp hQhrv.2.1 with ⟨RQ, hRQ, FQ, hFQ, hQeq⟩
      let Rcomb := α • RP + β • RQ
      have hRcomb_sp : Rcomb ∈ Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ)) :=
        add_mem (Submodule.smul_mem _ α hRP) (Submodule.smul_mem _ β hRQ)
      have hrp : restrictPerp V hV Rcomb = (restrictPerp V hV ℓ) ^ 2 := by
        have h1 := congrArg (restrictPerp V hV) heq
        rw [← hPeq, ← hQeq] at h1
        simp only [map_add, map_smul, map_pow, (restrictPerp_eq_zero_iff hV IP).mpr hIP,
          (restrictPerp_eq_zero_iff hV FQ).mpr (quadInSubspace_le_idealOf hV hFQ),
          add_zero] at h1
        simpa [Rcomb, map_add, map_smul] using h1
      have hRcomb0 : Rcomb = 0 := by
        by_contra hRne
        have hgt := hrank Rcomb hRcomb_sp hRne
        rw [hrp, sq] at hgt
        have hle := sRank_mul_le_one (restrictPerp_isHomogeneous hV hℓ)
          (restrictPerp_isHomogeneous hV hℓ)
        omega
      rw [hRcomb0, map_zero] at hrp
      have hℓ_rp0 : restrictPerp V hV ℓ = 0 := eq_zero_of_pow_eq_zero hrp.symm
      have hℓ_V : ℓ ∈ V :=
        mem_of_mem_idealOf_of_linear hV hℓ
          ((restrictPerp_eq_zero_iff hV ℓ).mp hℓ_rp0)
      have hℓsq_V : ℓ ^ 2 ∈ quadInSubspace V :=
        ⟨Subalgebra.pow_mem _ (Algebra.subset_adjoin hℓ_V) 2, hℓ.pow 2⟩
      have hP_in : P ∈ Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ)) ⊔ quadInSubspace V := by
        have hP_expr : P = α⁻¹ • (ℓ ^ 2 - β • Q) := by
          have : α • P = ℓ ^ 2 - β • Q := by rw [← heq]; abel
          rw [← this, smul_smul, inv_mul_cancel₀ hα0, one_smul]
        rw [hP_expr]
        exact Submodule.smul_mem _ α⁻¹
          (sub_mem (Submodule.mem_sup_right hℓsq_V) (Submodule.smul_mem _ β hQhrv.2.1))
      have hP_notV : P ∉ quadInSubspace V := fun hPV =>
        hP.2.2.1 (quadInSubspace_le_idealOf hV hPV)
      exact hP.2.2.2 ⟨hPm, hP_in, hP_notV⟩
    · exfalso
      have hle := sRank_le_two_of_structureCaseIII_left (hquad P hPm).1 h3
      have hle' := sRank_restrictPerp_le hV (hquad P hPm).1
      omega

/-! ### Claims 5.7, 5.8, and 5.9 (`cla:C-unique`, `cla:J-unique`, `cla:C,J-large`) -/

/-- Claim 5.7 (`cla:C-unique`), part 1: for `P ∈ LRIdealV` and `Q₁ ∈ Γ(P) ∩ HRV`, there exists
`T ∈ HRIdealV` with `T ∈ span {P, Q₁}`, and no other `Q₂ ∈ HRV` has `T ∈ span {P, Q₂}`. -/
theorem claim_C_unique_part1 {n : ℕ} {𝒬 𝒥 : Finset (MvPolynomial (Fin n) ℂ)}
    {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)} (hV : V ≤ LinearForms n)
    (hquad : ∀ F ∈ 𝒬, F.IsHomogeneous 2 ∧ Irreducible F)
    (hpw : PairwiseLinIndep 𝒬)
    (hcov : ∀ Q ∈ 𝒬, Q ∈ Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ)) ⊔
      (idealOf V).restrictScalars ℂ)
    (hrank : ∀ R ∈ Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ)), R ≠ 0 →
      2 < sRank (restrictPerp V hV R))
    {P Q₁ : MvPolynomial (Fin n) ℂ}
    (hP : P ∈ LRIdealV 𝒬 V) (hQ₁ : Q₁ ∈ psgNeighbors 𝒬 P ∩ HRV 𝒬 𝒥 V) :
    ∃ T ∈ HRIdealV 𝒬 𝒥 V, T ≠ P ∧ T ≠ Q₁ ∧
      T ∈ Submodule.span ℂ ({P, Q₁} : Set (MvPolynomial (Fin n) ℂ)) ∧
      ∀ Q₂ ∈ HRV 𝒬 𝒥 V, T ∈ Submodule.span ℂ ({P, Q₂} : Set (MvPolynomial (Fin n) ℂ)) →
        Q₂ = Q₁ := by
  rcases hQ₁.1.2.2 with ⟨T, hTm, hTP, hTQ₁, hTrad⟩
  have hI : StructureCaseI P Q₁ T :=
    obs_cut_case_1_part1 hV hquad hrank (Or.inl hP) (Or.inr hQ₁.2) (hquad T hTm).1 hTrad
  have hQ₁_in : Q₁ ∈ Submodule.span ℂ ({P, T} : Set _) :=
    mem_span_pair_swap (hpw.2 P hP.1 T hTm hTP.symm) hI
  have hP_in : P ∈ Submodule.span ℂ ({Q₁, T} : Set _) :=
    mem_span_pair_swap (hpw.2 Q₁ hQ₁.2.1 T hTm hTQ₁.symm) (structureCaseI_symm hI)
  have hT_notId : T ∉ idealOf V := by
    intro hTid
    have hle : Submodule.span ℂ ({P, T} : Set _) ≤ (idealOf V).restrictScalars ℂ := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl)
      · exact hP.2.1
      · exact hTid
    exact hrv_not_mem_idealOf hV hrank hQ₁.2 (hle hQ₁_in)
  have hT_notHRV : T ∉ HRV 𝒬 𝒥 V := by
    intro hThrv
    have hle : Submodule.span ℂ ({Q₁, T} : Set _) ≤
        Submodule.span ℂ (𝒥 : Set _) ⊔ quadInSubspace V := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl)
      · exact hQ₁.2.2.1
      · exact hThrv.2.1
    have hP_sup : P ∈ Submodule.span ℂ (𝒥 : Set _) ⊔ quadInSubspace V := hle hP_in
    exact hrv_not_mem_idealOf hV hrank ⟨hP.1, hP_sup, hP.2.2⟩ hP.2.1
  refine ⟨T, ⟨hTm, hcov T hTm, hT_notId, hT_notHRV⟩, hTP, hTQ₁, hI, fun Q₂ hQ₂ hT2 => ?_⟩
  by_contra hne
  have hP_sp : P ∈ Submodule.span ℂ ({Q₁, Q₂} : Set _) := by
    rcases Submodule.mem_span_pair.mp hI with ⟨a₁, b₁, hab₁⟩
    rcases Submodule.mem_span_pair.mp hT2 with ⟨a₂, b₂, hab₂⟩
    have hb₁ : b₁ ≠ 0 := by
      intro h0; rw [h0, zero_smul, add_zero] at hab₁
      have := (Fintype.linearIndependent_iff.mp (hpw.2 P hP.1 T hTm hTP.symm)) ![a₁, -1]
        (by simp [Fin.sum_univ_two, hab₁]) 1
      simp at this
    have ha_ne : a₁ - a₂ ≠ 0 := by
      intro h0
      have haeq : a₁ = a₂ := sub_eq_zero.mp h0
      have hcomb : b₁ • Q₁ + (-b₂) • Q₂ = 0 := by
        have : a₁ • P + b₁ • Q₁ = a₂ • P + b₂ • Q₂ := hab₁.trans hab₂.symm
        rw [haeq] at this
        rw [neg_smul]
        linear_combination this
      have := (Fintype.linearIndependent_iff.mp (hpw.2 Q₁ hQ₁.2.1 Q₂ hQ₂.1 (Ne.symm hne)))
        ![b₁, -b₂] (by simpa [Fin.sum_univ_two] using hcomb) 0
      exact hb₁ this
    have hPeq : P = ((a₁ - a₂)⁻¹ * (-b₁)) • Q₁ + ((a₁ - a₂)⁻¹ * b₂) • Q₂ := by
      have h1 : (a₁ - a₂) • P = (-b₁) • Q₁ + b₂ • Q₂ := by
        have : a₁ • P + b₁ • Q₁ = a₂ • P + b₂ • Q₂ := hab₁.trans hab₂.symm
        rw [sub_smul, neg_smul]; linear_combination this
      have h2 := congrArg ((a₁ - a₂)⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ ha_ne, one_smul, smul_add, smul_smul, smul_smul] at h2
      exact h2
    rw [hPeq]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hle : Submodule.span ℂ ({Q₁, Q₂} : Set _) ≤
      Submodule.span ℂ (𝒥 : Set _) ⊔ quadInSubspace V := by
    rw [Submodule.span_le]; rintro _ (rfl | rfl)
    · exact hQ₁.2.2.1
    · exact hQ₂.2.1
  exact hrv_not_mem_idealOf hV hrank ⟨hP.1, hle hP_sp, hP.2.2⟩ hP.2.1

/-- Claim 5.7 (`cla:C-unique`), part 2: for `P ∈ LRIdealV` and `Q₁ ∈ Γ(P) ∩ LRV`, there exists
`T ∈ LRIdealV` with `T ∈ √⟨P, Q₁⟩`, and no other `Q₂ ∈ LRV` has `T ∈ √⟨P, Q₂⟩`. -/
theorem claim_C_unique_part2 {n : ℕ} {𝒬 : Finset (MvPolynomial (Fin n) ℂ)}
    {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)} (hV : V ≤ LinearForms n)
    (hquad : ∀ F ∈ 𝒬, F.IsHomogeneous 2 ∧ Irreducible F)
    (hpw : PairwiseLinIndep 𝒬)
    {P Q₁ : MvPolynomial (Fin n) ℂ}
    (hP : P ∈ LRIdealV 𝒬 V) (hQ₁ : Q₁ ∈ psgNeighbors 𝒬 P ∩ LRV 𝒬 V) :
    ∃ T ∈ LRIdealV 𝒬 V, T ≠ P ∧ T ≠ Q₁ ∧
      T ∈ (Ideal.span ({P, Q₁} : Set (MvPolynomial (Fin n) ℂ))).radical ∧
      ∀ Q₂ ∈ LRV 𝒬 V, T ∈ (Ideal.span ({P, Q₂} : Set (MvPolynomial (Fin n) ℂ))).radical →
        Q₂ = Q₁ := by
  rcases hQ₁.1.2.2 with ⟨T, hTm, hTP, hTQ₁, hTrad⟩
  have hTid : T ∈ idealOf V := by
    have hle : Ideal.span ({P, Q₁} : Set (MvPolynomial (Fin n) ℂ)) ≤ idealOf V := by
      rw [Ideal.span_le]; rintro _ (rfl | rfl)
      · exact hP.2.1
      · exact quadInSubspace_le_idealOf hV hQ₁.2.2
    have hrad : T ∈ (idealOf V).radical := Ideal.radical_mono hle hTrad
    rwa [(isPrime_idealOf hV).radical] at hrad
  have hP_notMS : ¬ minSpace P ≤ V := by
    rw [← mem_quadInSubspace_iff_minSpace_le hV (hquad P hP.1).1]
    exact hP.2.2
  have hQ₁_MS : minSpace Q₁ ≤ V :=
    (mem_quadInSubspace_iff_minSpace_le hV (hquad Q₁ hQ₁.2.1).1).mp hQ₁.2.2
  have hT_notV : T ∉ quadInSubspace V := by
    intro hTV
    have hT_MS : minSpace T ≤ V :=
      (mem_quadInSubspace_iff_minSpace_le hV (hquad T hTm).1).mp hTV
    have hPQ₁ : LinearIndependent ℂ ![P, Q₁] := hpw.2 P hP.1 Q₁ hQ₁.2.1 hQ₁.1.2.1.symm
    have hTP_li : LinearIndependent ℂ ![T, P] := hpw.2 T hTm P hP.1 hTP
    have hTQ₁_li : LinearIndependent ℂ ![T, Q₁] := hpw.2 T hTm Q₁ hQ₁.2.1 hTQ₁
    rcases shpilka_structure_theorem_strong (hquad P hP.1).1 (hquad Q₁ hQ₁.2.1).1
        (hquad T hTm).1 (hquad P hP.1).2 (hquad Q₁ hQ₁.2.1).2 hTrad with h1 | h2 | ⟨_, h3⟩
    · have hP_sp : P ∈ Submodule.span ℂ ({Q₁, T} : Set _) :=
        mem_span_pair_swap (hpw.2 Q₁ hQ₁.2.1 T hTm hTQ₁.symm) (structureCaseI_symm h1)
      have hle : Submodule.span ℂ ({Q₁, T} : Set _) ≤ quadInSubspace V := by
        rw [Submodule.span_le]; rintro _ (rfl | rfl)
        · exact hQ₁.2.2
        · exact hTV
      exact hP.2.2 (hle hP_sp)
    · rcases h2 with ⟨α, β, hne, ℓ, hℓ, heq⟩
      have hα0 : α ≠ 0 := by
        intro h0; rw [h0, zero_smul, zero_add] at heq
        have hβ0 : β ≠ 0 := hne.resolve_left (not_not.mpr h0)
        have hQsq : Q₁ = β⁻¹ • ℓ ^ 2 := by
          rw [← heq, smul_smul, inv_mul_cancel₀ hβ0, one_smul]
        have hsr : sRank Q₁ ≤ 1 := by
          rw [hQsq, sRank_smul (inv_ne_zero hβ0) (hℓ.pow 2), sq]
          exact sRank_mul_le_one hℓ hℓ
        have hge := (irreducible_iff_two_le_sRank (hquad Q₁ hQ₁.2.1).1).mp (hquad Q₁ hQ₁.2.1).2
        omega
      have hℓ_V : ℓ ∈ V := by
        have hsq : ℓ ^ 2 ∈ idealOf V := by
          rw [← heq]
          exact Ideal.add_mem _ (by rw [← C_mul']; exact Ideal.mul_mem_left _ _ hP.2.1)
            (by rw [← C_mul']; exact Ideal.mul_mem_left _ _ (quadInSubspace_le_idealOf hV hQ₁.2.2))
        have hℓ_id : ℓ ∈ idealOf V := by
          have : ℓ ∈ (idealOf V).radical := ⟨2, hsq⟩
          rwa [(isPrime_idealOf hV).radical] at this
        exact mem_of_mem_idealOf_of_linear hV hℓ hℓ_id
      have hP_V : P ∈ quadInSubspace V := by
        have hPeq : P = α⁻¹ • (ℓ ^ 2 - β • Q₁) := by
          have : α • P = ℓ ^ 2 - β • Q₁ := by rw [← heq]; abel
          rw [← this, smul_smul, inv_mul_cancel₀ hα0, one_smul]
        rw [hPeq]
        exact Submodule.smul_mem _ α⁻¹
          (sub_mem ⟨Subalgebra.pow_mem _ (Algebra.subset_adjoin hℓ_V) 2, hℓ.pow 2⟩
            (Submodule.smul_mem _ β hQ₁.2.2))
      exact hP.2.2 hP_V
    · rcases h3 with hms | ⟨ℓ₁, ℓ₂, a, b, cQ, cT, α, β, hℓ₁, hℓ₂, ha, hb, hcQ, hcT,
          hPeq, hQeq, hTeq⟩
      · exact hP_notMS (hms.trans hQ₁_MS)
      · have hQ_irr : Irreducible (cQ • Q₁) := irreducible_smul hcQ (hquad Q₁ hQ₁.2.1).2
        have hQ_eq' : cQ • Q₁ = ℓ₁ * b + (-ℓ₂) * ℓ₂ := by rw [hQeq]; ring
        have hQ_ms := minSpace_eq_span_four_of_irreducible hQ_irr hℓ₁ (neg_mem hℓ₂) hb hℓ₂ hQ_eq'
        have hQ_ms' : minSpace (cQ • Q₁) ≤ V := by rw [minSpace_smul hcQ Q₁]; exact hQ₁_MS
        have hℓ₁_V : ℓ₁ ∈ V := hQ_ms' (hQ_ms ▸ Submodule.subset_span (by simp))
        have hℓ₂_V : ℓ₂ ∈ V := hQ_ms' (hQ_ms ▸ Submodule.subset_span (by simp))
        have hb_V : b ∈ V := hQ_ms' (hQ_ms ▸ Submodule.subset_span (by simp))
        have ha_notV : a ∉ V := by
          intro haV
          apply hP.2.2
          rw [hPeq]
          exact add_mem
            ⟨Subalgebra.mul_mem _ (Algebra.subset_adjoin hℓ₁_V) (Algebra.subset_adjoin haV),
              hℓ₁.mul ha⟩
            ⟨Subalgebra.pow_mem _ (Algebra.subset_adjoin hℓ₂_V) 2, hℓ₂.pow 2⟩
        -- Since `cT • T = ℓ₂ * (a + b) + α • P + β • Q₁`, evaluate `minSpace`:
        -- `cT • T - β • Q₁ ∈ quadInSubspace V`, whereas `ℓ₂ * (a + b) + α • P` gives `a ∈ V`!
        have hT_sub : ℓ₂ * a + α • (ℓ₁ * a) ∈ quadInSubspace V := by
          have heq : ℓ₂ * a + α • (ℓ₁ * a) =
              cT • T - β • Q₁ - ℓ₂ * b - α • ℓ₂ ^ 2 := by
            rw [hTeq, hPeq, mul_add, smul_add]; abel
          rw [heq]
          exact sub_mem (sub_mem (sub_mem (Submodule.smul_mem _ cT hTV)
              (Submodule.smul_mem _ β hQ₁.2.2))
            ⟨Subalgebra.mul_mem _ (Algebra.subset_adjoin hℓ₂_V) (Algebra.subset_adjoin hb_V),
              hℓ₂.mul hb⟩)
            (Submodule.smul_mem _ α
              ⟨Subalgebra.pow_mem _ (Algebra.subset_adjoin hℓ₂_V) 2, hℓ₂.pow 2⟩)
        have hfac : (ℓ₂ + α • ℓ₁) * a ∈ quadInSubspace V := by
          have : (ℓ₂ + α • ℓ₁) * a = ℓ₂ * a + α • (ℓ₁ * a) := by
            rw [add_mul, Algebra.smul_mul_assoc]
          rwa [this]
        have hlin_ne : ℓ₂ + α • ℓ₁ ≠ 0 := by
          intro h0
          have hℓ₂_eq : ℓ₂ = -(α • ℓ₁) := eq_neg_of_add_eq_zero_left h0
          have hQ_fac : cQ • Q₁ = ℓ₁ * (b - α ^ 2 • ℓ₁) := by
            rw [hQeq, hℓ₂_eq]
            simp only [Algebra.smul_def, map_pow]; ring
          have hsr : sRank (cQ • Q₁) ≤ 1 := by
            rw [hQ_fac]
            exact sRank_mul_le_one hℓ₁ (sub_mem hb (Submodule.smul_mem _ _ hℓ₁))
          have hge := (irreducible_iff_two_le_sRank
            (Submodule.smul_mem (QuadForms n) cQ (hquad Q₁ hQ₁.2.1).1)).mp hQ_irr
          omega
        exact ha_notV (mem_of_mul_mem_quadInSubspace hV (add_mem hℓ₂ (Submodule.smul_mem _ α hℓ₁))
          ha hlin_ne hfac)
  refine ⟨T, ⟨hTm, hTid, hT_notV⟩, hTP, hTQ₁, hTrad, fun Q₂ hQ₂ hT2 => ?_⟩
  by_contra hne
  have hQ₂_MS : minSpace Q₂ ≤ V :=
    (mem_quadInSubspace_iff_minSpace_le hV (hquad Q₂ hQ₂.1).1).mp hQ₂.2
  have hu := unique_radical_third_of_subspace hV (hquad P hP.1).1 (hquad Q₁ hQ₁.2.1).1
    (hquad Q₂ hQ₂.1).1 (hquad T hTm).1 (hquad P hP.1).2 (hquad Q₁ hQ₁.2.1).2 (hquad Q₂ hQ₂.1).2
    hQ₁_MS hQ₂_MS hP.2.1 hP_notMS
    (hpw.2 Q₁ hQ₁.2.1 Q₂ hQ₂.1 (Ne.symm hne))
    (hpw.2 T hTm P hP.1 hTP)
    (hpw.2 T hTm Q₁ hQ₁.2.1 hTQ₁)
    hTrad
  exact hu.2 hT2

/-- Claim 5.8 (`cla:J-unique`): for `P ∈ HRIdealV` and `Q₁ ∈ Γ(P) ∩ (HRV ∪ LRV)`, there exists
`T ∈ HRIdealV ∪ LRIdealV` with `T ∈ span {P, Q₁}`, and no other `Q₂ ∈ HRV ∪ LRV` has
`T ∈ span {P, Q₂}`. -/
theorem claim_J_unique {n : ℕ} {𝒬 𝒥 : Finset (MvPolynomial (Fin n) ℂ)}
    {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)} (hV : V ≤ LinearForms n)
    (hquad : ∀ F ∈ 𝒬, F.IsHomogeneous 2 ∧ Irreducible F)
    (hpw : PairwiseLinIndep 𝒬)
    (hcov : ∀ Q ∈ 𝒬, Q ∈ Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ)) ⊔
      (idealOf V).restrictScalars ℂ)
    (hrank : ∀ R ∈ Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ)), R ≠ 0 →
      2 < sRank (restrictPerp V hV R))
    {P Q₁ : MvPolynomial (Fin n) ℂ}
    (hP : P ∈ HRIdealV 𝒬 𝒥 V)
    (hQ₁ : Q₁ ∈ psgNeighbors 𝒬 P ∩ (HRV 𝒬 𝒥 V ∪ LRV 𝒬 V)) :
    ∃ T ∈ HRIdealV 𝒬 𝒥 V ∪ LRIdealV 𝒬 V, T ≠ P ∧ T ≠ Q₁ ∧
      T ∈ Submodule.span ℂ ({P, Q₁} : Set (MvPolynomial (Fin n) ℂ)) ∧
      ∀ Q₂ ∈ HRV 𝒬 𝒥 V ∪ LRV 𝒬 V,
        T ∈ Submodule.span ℂ ({P, Q₂} : Set (MvPolynomial (Fin n) ℂ)) → Q₂ = Q₁ := by
  rcases hQ₁.1.2.2 with ⟨T, hTm, hTP, hTQ₁, hTrad⟩
  have hQ₁_in_3 : Q₁ ∈ LRIdealV 𝒬 V ∪ LRV 𝒬 V ∪ HRV 𝒬 𝒥 V := by
    rcases hQ₁.2 with h | h
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hQ₁m : Q₁ ∈ 𝒬 := hQ₁.1.1
  have hI : StructureCaseI P Q₁ T :=
    obs_cut_case_1_part2 hV hquad hrank hP hQ₁_in_3 (hquad T hTm).1 hTrad
  have hP_in : P ∈ Submodule.span ℂ ({Q₁, T} : Set _) :=
    mem_span_pair_swap (hpw.2 Q₁ hQ₁m T hTm hTQ₁.symm) (structureCaseI_symm hI)
  have hQ₁_sup : Q₁ ∈ Submodule.span ℂ (𝒥 : Set _) ⊔ quadInSubspace V := by
    rcases hQ₁.2 with h | h
    · exact h.2.1
    · exact Submodule.mem_sup_right h.2
  have hP_not_sup : P ∉ Submodule.span ℂ (𝒥 : Set _) ⊔ quadInSubspace V := fun h =>
    hP.2.2.2 ⟨hP.1, h, fun hPV => hP.2.2.1 (quadInSubspace_le_idealOf hV hPV)⟩
  have hT_not_sup : T ∉ Submodule.span ℂ (𝒥 : Set _) ⊔ quadInSubspace V := by
    intro hTsup
    have hle : Submodule.span ℂ ({Q₁, T} : Set _) ≤
        Submodule.span ℂ (𝒥 : Set _) ⊔ quadInSubspace V := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
    exact hP_not_sup (hle hP_in)
  have hT_mem : T ∈ HRIdealV 𝒬 𝒥 V ∪ LRIdealV 𝒬 V := by
    rcases mem_four_way_partition hcov hTm with h1 | h2 | h3 | h4
    · exact absurd (Submodule.mem_sup_right h1.2) hT_not_sup
    · exact Or.inr h2
    · exact absurd h3.2.1 hT_not_sup
    · exact Or.inl h4
  refine ⟨T, hT_mem, hTP, hTQ₁, hI, fun Q₂ hQ₂ hT2 => ?_⟩
  by_contra hne
  have hQ₂m : Q₂ ∈ 𝒬 := by rcases hQ₂ with h | h <;> exact h.1
  have hQ₂_sup : Q₂ ∈ Submodule.span ℂ (𝒥 : Set _) ⊔ quadInSubspace V := by
    rcases hQ₂ with h | h
    · exact h.2.1
    · exact Submodule.mem_sup_right h.2
  rcases Submodule.mem_span_pair.mp hI with ⟨a₁, b₁, hab₁⟩
  rcases Submodule.mem_span_pair.mp hT2 with ⟨a₂, b₂, hab₂⟩
  have hb₁ : b₁ ≠ 0 := by
    intro h0; rw [h0, zero_smul, add_zero] at hab₁
    have := (Fintype.linearIndependent_iff.mp (hpw.2 P hP.1 T hTm hTP.symm)) ![a₁, -1]
      (by simp [Fin.sum_univ_two, hab₁]) 1
    simp at this
  have ha_ne : a₁ - a₂ ≠ 0 := by
    intro h0
    have haeq : a₁ = a₂ := sub_eq_zero.mp h0
    have hcomb : b₁ • Q₁ + (-b₂) • Q₂ = 0 := by
      have : a₁ • P + b₁ • Q₁ = a₂ • P + b₂ • Q₂ := hab₁.trans hab₂.symm
      rw [haeq] at this
      rw [neg_smul]
      linear_combination this
    have := (Fintype.linearIndependent_iff.mp (hpw.2 Q₁ hQ₁m Q₂ hQ₂m (Ne.symm hne)))
      ![b₁, -b₂] (by simpa [Fin.sum_univ_two] using hcomb) 0
    exact hb₁ this
  have hPeq : P = ((a₁ - a₂)⁻¹ * (-b₁)) • Q₁ + ((a₁ - a₂)⁻¹ * b₂) • Q₂ := by
    have h1 : (a₁ - a₂) • P = (-b₁) • Q₁ + b₂ • Q₂ := by
      have : a₁ • P + b₁ • Q₁ = a₂ • P + b₂ • Q₂ := hab₁.trans hab₂.symm
      rw [sub_smul, neg_smul]; linear_combination this
    have h2 := congrArg ((a₁ - a₂)⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ ha_ne, one_smul, smul_add, smul_smul, smul_smul] at h2
    exact h2
  exact hP_not_sup (hPeq ▸ add_mem (Submodule.smul_mem _ _ hQ₁_sup)
    (Submodule.smul_mem _ _ hQ₂_sup))

/-- If `f` maps a finite set `S` injectively into a finite set `T`, then `S.ncard ≤ T.ncard`. -/
lemma ncard_le_ncard_of_injOn {α β : Type*} {S : Set α} {T : Set β} {f : α → β}
    (hS : S.Finite) (hT : T.Finite) (hmap : ∀ x ∈ S, f x ∈ T) (hinj : Set.InjOn f S) :
    S.ncard ≤ T.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card S hS, Set.ncard_eq_toFinset_card T hT]
  rw [← Finset.card_image_of_injOn (by simpa [hS.coe_toFinset] using hinj)]
  exact Finset.card_le_card fun y hy => by
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact hT.mem_toFinset.mpr (hmap x (hS.mem_toFinset.mp hx))

/-- Claim 5.9 (`cla:C,J-large`): if both `|HRIdealV| ≤ (δ / 10) * |𝒬|` and
`|LRIdealV| ≤ (δ / 10) * |𝒬|`, then both `HRIdealV` and `LRIdealV` are empty. -/
theorem claim_CJ_large {n : ℕ} {𝒬 𝒥 : Finset (MvPolynomial (Fin n) ℂ)}
    {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)} {δ : ℝ} (hδ0 : 0 < δ)
    (hV : V ≤ LinearForms n) (h𝒬 : IsDeltaPSGConfig 𝒬 δ)
    (hcov : ∀ Q ∈ 𝒬, Q ∈ Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ)) ⊔
      (idealOf V).restrictScalars ℂ)
    (hrank : ∀ R ∈ Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ)), R ≠ 0 →
      2 < sRank (restrictPerp V hV R))
    (hHR_sm : ((HRIdealV 𝒬 𝒥 V).ncard : ℝ) ≤ (δ / 10) * (𝒬.card : ℝ))
    (hLR_sm : ((LRIdealV 𝒬 V).ncard : ℝ) ≤ (δ / 10) * (𝒬.card : ℝ)) :
    HRIdealV 𝒬 𝒥 V = ∅ ∧ LRIdealV 𝒬 V = ∅ := by
  classical
  have hboth_empty : HRIdealV 𝒬 𝒥 V ∪ LRIdealV 𝒬 V = ∅ := by
    by_contra hne
    obtain ⟨P, hP⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hPm : P ∈ 𝒬 := by rcases hP with h | h <;> exact h.1
    have hQpos : (0 : ℝ) < (𝒬.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨P, hPm⟩
    -- Partition `psgNeighbors 𝒬 P` into `(HRV ∪ LRV)` and `(HRIdealV ∪ LRIdealV)`.
    have hsub : psgNeighbors 𝒬 P ⊆
        (psgNeighbors 𝒬 P ∩ (HRV 𝒬 𝒥 V ∪ LRV 𝒬 V)) ∪ (HRIdealV 𝒬 𝒥 V ∪ LRIdealV 𝒬 V) := by
      intro Q hQ
      rcases mem_four_way_partition hcov hQ.1 with h1 | h2 | h3 | h4
      · exact Or.inl ⟨hQ, Or.inr h1⟩
      · exact Or.inr (Or.inr h2)
      · exact Or.inl ⟨hQ, Or.inl h3⟩
      · exact Or.inr (Or.inl h4)
    have hfin1 : (psgNeighbors 𝒬 P ∩ (HRV 𝒬 𝒥 V ∪ LRV 𝒬 V)).Finite :=
      𝒬.finite_toSet.subset fun _ h => h.1.1
    have hfin2 : (HRIdealV 𝒬 𝒥 V ∪ LRIdealV 𝒬 V).Finite :=
      𝒬.finite_toSet.subset fun _ h => by rcases h with h | h <;> exact h.1
    have hle_deg : (psgNeighbors 𝒬 P).ncard ≤
        (psgNeighbors 𝒬 P ∩ (HRV 𝒬 𝒥 V ∪ LRV 𝒬 V)).ncard +
          (HRIdealV 𝒬 𝒥 V ∪ LRIdealV 𝒬 V).ncard :=
      (Set.ncard_le_ncard hsub (hfin1.union hfin2)).trans (Set.ncard_union_le _ _)
    have hcard_un : (HRIdealV 𝒬 𝒥 V ∪ LRIdealV 𝒬 V).ncard ≤
        (HRIdealV 𝒬 𝒥 V).ncard + (LRIdealV 𝒬 V).ncard :=
      Set.ncard_union_le _ _
    have hdegP : δ * (𝒬.card : ℝ) ≤ ((psgNeighbors 𝒬 P).ncard : ℝ) := h𝒬.2.2 P hPm
    have hgood_ge : (8 * δ / 10) * (𝒬.card : ℝ) ≤
        ((psgNeighbors 𝒬 P ∩ (HRV 𝒬 𝒥 V ∪ LRV 𝒬 V)).ncard : ℝ) := by
      have h1 : ((psgNeighbors 𝒬 P).ncard : ℝ) ≤
          ((psgNeighbors 𝒬 P ∩ (HRV 𝒬 𝒥 V ∪ LRV 𝒬 V)).ncard : ℝ) +
          ((HRIdealV 𝒬 𝒥 V ∪ LRIdealV 𝒬 V).ncard : ℝ) := by exact_mod_cast hle_deg
      have h2 : ((HRIdealV 𝒬 𝒥 V ∪ LRIdealV 𝒬 V).ncard : ℝ) ≤
          ((HRIdealV 𝒬 𝒥 V).ncard : ℝ) + ((LRIdealV 𝒬 V).ncard : ℝ) := by exact_mod_cast hcard_un
      linarith
    -- Inject `psgNeighbors 𝒬 P ∩ (HRV ∪ LRV)` into `HRIdealV ∪ LRIdealV`.
    have hinj_le : (psgNeighbors 𝒬 P ∩ (HRV 𝒬 𝒥 V ∪ LRV 𝒬 V)).ncard ≤
        (HRIdealV 𝒬 𝒥 V ∪ LRIdealV 𝒬 V).ncard := by
      rcases hP with hPH | hPL
      · have hwit : ∀ Q, ∃ T, Q ∈ psgNeighbors 𝒬 P ∩ (HRV 𝒬 𝒥 V ∪ LRV 𝒬 V) →
            T ∈ HRIdealV 𝒬 𝒥 V ∪ LRIdealV 𝒬 V ∧ T ≠ P ∧ T ≠ Q ∧
            T ∈ Submodule.span ℂ ({P, Q} : Set (MvPolynomial (Fin n) ℂ)) ∧
            ∀ Q₂ ∈ HRV 𝒬 𝒥 V ∪ LRV 𝒬 V,
              T ∈ Submodule.span ℂ ({P, Q₂} : Set (MvPolynomial (Fin n) ℂ)) → Q₂ = Q := fun Q =>
          if hQ : Q ∈ psgNeighbors 𝒬 P ∩ (HRV 𝒬 𝒥 V ∪ LRV 𝒬 V) then
            let ⟨T, h⟩ := claim_J_unique hV h𝒬.1 h𝒬.2.1 hcov hrank hPH hQ
            ⟨T, fun _ => h⟩
          else ⟨0, fun h => absurd h hQ⟩
        choose f hf using hwit
        refine ncard_le_ncard_of_injOn hfin1 hfin2 (fun Q hQ => (hf Q hQ).1) ?_
        intro Q₁ hQ₁ Q₂ hQ₂ heq
        exact ((hf Q₁ hQ₁).2.2.2.2 Q₂ hQ₂.2 (heq ▸ (hf Q₂ hQ₂).2.2.2.1)).symm
      · -- Split `HRV ∪ LRV`: `HRV` injects into `HRIdealV` and `LRV` injects into `LRIdealV`.
        have hfinH : (HRIdealV 𝒬 𝒥 V).Finite := 𝒬.finite_toSet.subset fun _ h => h.1
        have hfinL : (LRIdealV 𝒬 V).Finite := 𝒬.finite_toSet.subset fun _ h => h.1
        have hleH : (psgNeighbors 𝒬 P ∩ HRV 𝒬 𝒥 V).ncard ≤ (HRIdealV 𝒬 𝒥 V).ncard := by
          have hwit : ∀ Q, ∃ T, Q ∈ psgNeighbors 𝒬 P ∩ HRV 𝒬 𝒥 V →
              T ∈ HRIdealV 𝒬 𝒥 V ∧ T ≠ P ∧ T ≠ Q ∧
              T ∈ Submodule.span ℂ ({P, Q} : Set (MvPolynomial (Fin n) ℂ)) ∧
              ∀ Q₂ ∈ HRV 𝒬 𝒥 V,
                T ∈ Submodule.span ℂ ({P, Q₂} : Set (MvPolynomial (Fin n) ℂ)) → Q₂ = Q := fun Q =>
            if hQ : Q ∈ psgNeighbors 𝒬 P ∩ HRV 𝒬 𝒥 V then
              let ⟨T, h⟩ := claim_C_unique_part1 hV h𝒬.1 h𝒬.2.1 hcov hrank hPL hQ
              ⟨T, fun _ => h⟩
            else ⟨0, fun h => absurd h hQ⟩
          choose f hf using hwit
          refine ncard_le_ncard_of_injOn (𝒬.finite_toSet.subset fun _ h => h.1.1) hfinH
            (fun Q hQ => (hf Q hQ).1) ?_
          intro Q₁ hQ₁ Q₂ hQ₂ heq
          exact ((hf Q₁ hQ₁).2.2.2.2 Q₂ hQ₂.2 (heq ▸ (hf Q₂ hQ₂).2.2.2.1)).symm
        have hleL : (psgNeighbors 𝒬 P ∩ LRV 𝒬 V).ncard ≤ (LRIdealV 𝒬 V).ncard := by
          have hwit : ∀ Q, ∃ T, Q ∈ psgNeighbors 𝒬 P ∩ LRV 𝒬 V →
              T ∈ LRIdealV 𝒬 V ∧ T ≠ P ∧ T ≠ Q ∧
              T ∈ (Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) ℂ))).radical ∧
              ∀ Q₂ ∈ LRV 𝒬 V,
                T ∈ (Ideal.span ({P, Q₂} : Set (MvPolynomial (Fin n) ℂ))).radical → Q₂ = Q :=
            fun Q =>
            if hQ : Q ∈ psgNeighbors 𝒬 P ∩ LRV 𝒬 V then
              let ⟨T, h⟩ := claim_C_unique_part2 hV h𝒬.1 h𝒬.2.1 hPL hQ
              ⟨T, fun _ => h⟩
            else ⟨0, fun h => absurd h hQ⟩
          choose f hf using hwit
          refine ncard_le_ncard_of_injOn (𝒬.finite_toSet.subset fun _ h => h.1.1) hfinL
            (fun Q hQ => (hf Q hQ).1) ?_
          intro Q₁ hQ₁ Q₂ hQ₂ heq
          exact ((hf Q₁ hQ₁).2.2.2.2 Q₂ hQ₂.2 (heq ▸ (hf Q₂ hQ₂).2.2.2.1)).symm
        have hdisj : Disjoint (HRIdealV 𝒬 𝒥 V) (LRIdealV 𝒬 V) :=
          Set.disjoint_left.mpr fun _ h1 h2 => h1.2.2.1 h2.2.1
        rw [Set.inter_union_distrib_left, Set.ncard_union_eq hdisj hfinH hfinL]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add hleH hleL)
    have hinjR : ((psgNeighbors 𝒬 P ∩ (HRV 𝒬 𝒥 V ∪ LRV 𝒬 V)).ncard : ℝ) ≤
        ((HRIdealV 𝒬 𝒥 V ∪ LRIdealV 𝒬 V).ncard : ℝ) := by exact_mod_cast hinj_le
    have h2 : ((HRIdealV 𝒬 𝒥 V ∪ LRIdealV 𝒬 V).ncard : ℝ) ≤
        ((HRIdealV 𝒬 𝒥 V).ncard : ℝ) + ((LRIdealV 𝒬 V).ncard : ℝ) := by exact_mod_cast hcard_un
    have hδQ : (0 : ℝ) < δ * (𝒬.card : ℝ) := mul_pos hδ0 hQpos
    linarith
  exact ⟨Set.eq_empty_of_subset_empty (hboth_empty ▸ Set.subset_union_left),
    Set.eq_empty_of_subset_empty (hboth_empty ▸ Set.subset_union_right)⟩

/-! ### Projection factoring, measure-zero avoidance, and radical linearization lemmas -/

/-- Every linear form `v ∈ V` maps under `projMap V hV b α` to a scalar multiple of `zVar n`. -/
lemma projMap_mem_V_eq_C_mul_zVar {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    (α : Fin (Module.finrank ℂ V) → ℂ) {v : MvPolynomial (Fin n) ℂ} (hv : v ∈ V) :
    ∃ c : ℂ, projMap V hV b α v = C c * zVar n := by
  have hv_exp : v = ∑ k : Fin (Module.finrank ℂ V), b.repr ⟨v, hv⟩ k • (b k).1 := by
    have h1 : (∑ k : Fin (Module.finrank ℂ V), b.repr ⟨v, hv⟩ k • b k : V) = ⟨v, hv⟩ :=
      b.sum_repr ⟨v, hv⟩
    simpa only [Submodule.coe_sum, SetLike.val_smul] using (congrArg Subtype.val h1).symm
  refine ⟨∑ k : Fin (Module.finrank ℂ V), b.repr ⟨v, hv⟩ k * α k, ?_⟩
  conv_lhs => rw [hv_exp]
  rw [map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, projMap_apply_basis hV b α k, ← C_mul', ← mul_assoc, ← map_mul]

/-- Every homogeneous quadratic `P ∈ idealOf V` maps under `projMap V hV b α` to `zVar n * ℓ` for
a unique linear form `ℓ ∈ LinearForms (n + 1)`. -/
lemma projMap_mem_idealOf_exists_linear {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    (α : Fin (Module.finrank ℂ V) → ℂ) {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous 2) (hPid : P ∈ idealOf V) :
    ∃ ℓ : MvPolynomial (Fin (n + 1)) ℂ, ℓ ∈ LinearForms (n + 1) ∧
      projMap V hV b α P = zVar n * ℓ := by
  have hdvd : zVar n ∣ projMap V hV b α P := by
    have hle : idealOf V ≤ Ideal.comap (projMap V hV b α).toRingHom
        (Ideal.span ({zVar n} : Set (MvPolynomial (Fin (n + 1)) ℂ))) := by
      rw [idealOf_le_iff]
      intro v hv
      obtain ⟨c, hc⟩ := projMap_mem_V_eq_C_mul_zVar hV b α hv
      change projMap V hV b α v ∈ Ideal.span ({zVar n} : Set _)
      rw [Ideal.mem_span_singleton, hc]
      exact ⟨C c, mul_comm _ _⟩
    exact Ideal.mem_span_singleton.mp (hle hPid)
  rcases hdvd with ⟨q, hq⟩
  refine ⟨q, ?_, hq⟩
  have hP2 : (zVar n * q).IsHomogeneous 2 := hq ▸ projMap_isHomogeneous hV b α hP
  intro m hm
  have hcoeff : (zVar n * q).coeff (Finsupp.single (Fin.last n) 1 + m) = q.coeff m := by
    have hz : zVar n = monomial (Finsupp.single (Fin.last n) 1) 1 := zVar_eq_monomial n
    rw [hz, q.as_sum, Finset.mul_sum, coeff_sum]
    simp_rw [monomial_mul_monomial, one_mul, coeff_monomial]
    rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm
      have hne : Finsupp.single (Fin.last n) 1 + k ≠ Finsupp.single (Fin.last n) 1 + m :=
        fun h => hkm (add_left_cancel h)
      simp [hne]
    · intro hnot; exact absurd (MvPolynomial.mem_support_iff.mpr hm) hnot
  have hne : (zVar n * q).coeff (Finsupp.single (Fin.last n) 1 + m) ≠ 0 := by
    rwa [hcoeff]
  have hw := hP2 hne
  rw [map_add] at hw
  have h1 : (Finsupp.weight (1 : Fin (n + 1) → ℕ)) (Finsupp.single (Fin.last n) 1) = 1 := by
    simp [Finsupp.weight_apply]
  omega

/-- Every `Q ∈ quadInSubspace V` maps under `projMap V hV b α` to `C c * zVar n ^ 2`. -/
lemma projMap_mem_quadInSubspace_eq_C_mul_zVar_sq {n : ℕ}
    {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)} (hV : V ≤ LinearForms n)
    (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    (α : Fin (Module.finrank ℂ V) → ℂ) {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ∈ quadInSubspace V) :
    ∃ c : ℂ, projMap V hV b α Q = C c * zVar n ^ 2 := by
  have hsub : projMap V hV b α Q ∈
      polySubalg (Submodule.span ℂ ({zVar n} : Set (MvPolynomial (Fin (n + 1)) ℂ))) := by
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hQ.1
    · intro v hv
      obtain ⟨c, hc⟩ := projMap_mem_V_eq_C_mul_zVar hV b α hv
      rw [hc, C_mul']
      exact Algebra.subset_adjoin (Submodule.smul_mem _ c (Submodule.subset_span rfl))
    · intro r; rw [(projMap V hV b α).commutes]; exact Subalgebra.algebraMap_mem _ r
    · intro _ _ _ _ ha hb; rw [map_add]; exact add_mem ha hb
    · intro _ _ _ _ ha hb; rw [map_mul]; exact mul_mem ha hb
  have hpd0 : ∀ i : Fin n, pderiv i.castSucc (projMap V hV b α Q) = 0 := by
    intro i
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hsub
    · intro x hx
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      rw [← C_mul', pderiv_C_mul, pderiv_castSucc_zVar, mul_zero]
    · intro r; simp
    · intro _ _ _ _ ha hb; rw [map_add, ha, hb, add_zero]
    · intro _ _ _ _ ha hb; rw [pderiv_mul, ha, hb, zero_mul, mul_zero, add_zero]
  have hQ2 : (projMap V hV b α Q).IsHomogeneous 2 := projMap_isHomogeneous hV b α hQ.2
  refine ⟨(projMap V hV b α Q).coeff (Finsupp.single (Fin.last n) 2), ?_⟩
  ext m
  rw [zVar_pow_eq_monomial, C_mul_monomial, mul_one, coeff_monomial]
  by_cases hm : Finsupp.single (Fin.last n) 2 = m
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    by_contra hne
    have hcast0 : ∀ i : Fin n, m i.castSucc = 0 := by
      intro i
      by_contra hi
      have hpos : 0 < m i.castSucc := Nat.pos_of_ne_zero hi
      have hcp := congrArg (fun p : MvPolynomial (Fin (n + 1)) ℂ =>
        p.coeff (m - Finsupp.single i.castSucc 1)) (hpd0 i)
      rw [MvPolynomial.coeff_pderiv, Finsupp.sub_add_single_one_cancel hi,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcp
      have hm_nat : ((m i.castSucc : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hi
      have hsub1 :
          (((m - Finsupp.single i.castSucc 1 : Fin (n + 1) →₀ ℕ) i.castSucc : ℕ) : ℂ) + 1 =
          (m i.castSucc : ℂ) := by
        exact_mod_cast (by simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]; omega
          : ((m - Finsupp.single i.castSucc 1 : Fin (n + 1) →₀ ℕ) i.castSucc) + 1 = m i.castSucc)
      rw [hsub1] at hcp
      exact hne ((mul_eq_zero.mp hcp).resolve_right hm_nat)
    have hlast : m (Fin.last n) = 2 := by
      have hw := hQ2 hne
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
        Fin.sum_univ_castSucc] at hw
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
      have hsum0 : ∑ i : Fin n, m i.castSucc = 0 := Finset.sum_eq_zero fun i _ => hcast0 i
      rw [hsum0, zero_add] at hw
      exact hw
    apply hm
    ext j
    cases j using Fin.lastCases with
    | last => simp [hlast]
    | cast i => simp [hcast0 i]

/-- For any nonzero `P ∈ ℂ[x₁,...,xₙ]`, the set of `α ∈ ℝ^Δ` with `projMap V hV b α P = 0` has
Lebesgue measure zero. -/
lemma volume_projMap_eq_zero {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    {P : MvPolynomial (Fin n) ℂ} (hP0 : P ≠ 0) :
    volume {α : Fin (Module.finrank ℂ V) → ℝ |
      projMap V hV b (fun k => (α k : ℂ)) P = 0} = 0 := by
  have := finiteDimensional_linearForms n
  have := finiteDimensional_of_le_linearForms hV
  have hΔ : Module.finrank ℂ V ≤ n := (Submodule.finrank_mono hV).trans_eq (linearForms_finrank n)
  let e := adaptedEquiv hV b
  have hP'0 : algEquivOfLinearEquiv e P ≠ 0 := fun h0 =>
    hP0 ((algEquivOfLinearEquiv e).injective (by rw [h0, map_zero]))
  have hsub : {α : Fin (Module.finrank ℂ V) → ℝ | projMap V hV b (fun k => (α k : ℂ)) P = 0} ⊆
      {α : Fin (Module.finrank ℂ V) → ℝ |
        coordProj (fun k => (α k : ℂ)) (algEquivOfLinearEquiv e P) = 0} := by
    intro α hα
    change coordProj (fun k => (α k : ℂ)) (algEquivOfLinearEquiv e P) = 0
    rw [← extendAlgEquiv_comp_projMap hV b hΔ]
    have h0 : projMap V hV b (fun k => (α k : ℂ)) P = 0 := hα
    rw [h0, map_zero]
  exact measure_mono_null hsub (volume_coordProj_eq_zero hΔ hP'0)

/-- For any homogeneous quadratic `P` with `¬ minSpace P ≤ V`, the set of `α ∈ ℝ^Δ` such that
`projMap V hV b α P ∈ ℂ[z]` has Lebesgue measure zero. -/
lemma volume_projMap_mem_polySubalg_zVar {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    {P : MvPolynomial (Fin n) ℂ} (hP2 : P.IsHomogeneous 2) (hPV : ¬ minSpace P ≤ V) :
    volume {α : Fin (Module.finrank ℂ V) → ℝ |
      projMap V hV b (fun k => (α k : ℂ)) P ∈
        polySubalg (Submodule.span ℂ ({zVar n} : Set (MvPolynomial (Fin (n + 1)) ℂ)))} = 0 := by
  have := finiteDimensional_linearForms n
  have := finiteDimensional_of_le_linearForms hV
  let Δ := Module.finrank ℂ V
  have hΔ : Δ ≤ n := (Submodule.finrank_mono hV).trans_eq (linearForms_finrank n)
  let e := adaptedEquiv hV b
  let E := algEquivOfLinearEquiv e
  let Eext := extendAlgEquiv e
  let P' := E P
  have hP'_notV : ∃ j : Fin n, Δ ≤ j.val ∧ pderiv j P' ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hPV
    rw [← mem_quadInSubspace_iff_minSpace_le hV hP2]
    refine ⟨?_, hP2⟩
    have hP'2 : P'.IsHomogeneous 2 := algEquivOfLinearEquiv_isHomogeneous e hP2
    have hP'_in : P' ∈ polySubalg (Submodule.span ℂ {p | ∃ k : Fin Δ, p = X ⟨k.val,
        lt_of_lt_of_le k.isLt hΔ⟩}) := by
      have heuler := hP'2.sum_X_mul_pderiv
      have h2P' : P' = ((2 : ℂ)⁻¹) • ∑ i : Fin n, X i * pderiv i P' := by
        rw [heuler, ← Nat.cast_smul_eq_nsmul ℂ 2 P', Nat.cast_ofNat, smul_smul,
          inv_mul_cancel₀ two_ne_zero, one_smul]
      rw [h2P']
      refine Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun i _ => ?_) _
      by_cases hi : i.val < Δ
      · refine Subalgebra.mul_mem _
          (Algebra.subset_adjoin (Submodule.subset_span ⟨⟨i.val, hi⟩, rfl⟩)) ?_
        have hpd_lin : pderiv i P' ∈ LinearForms n := hP'2.pderiv
        rw [← mkLinearForm_linearVec hpd_lin, mkLinearForm_apply]
        refine Subalgebra.sum_mem _ fun k _ => ?_
        by_cases hk : k.val < Δ
        · exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
            (Algebra.subset_adjoin (Submodule.subset_span ⟨⟨k.val, hk⟩, rfl⟩))
        · have hcoeff0 : linearVec (pderiv i P') k = 0 := by
            have h1 : pderiv k (pderiv i P') = pderiv i (pderiv k P') := pderiv_comm _ _ _
            rw [hall k (Nat.le_of_not_lt hk), map_zero] at h1
            have h2 := pderiv_linearForm hpd_lin k
            rw [h1] at h2
            exact MvPolynomial.C_injective (Fin n) ℂ (h2.symm.trans (map_zero _).symm)
          rw [hcoeff0, map_zero, zero_mul]
          exact Subalgebra.zero_mem _
      · rw [hall i (Nat.le_of_not_lt hi), mul_zero]; exact Subalgebra.zero_mem _
    have hmap : ∀ q ∈ polySubalg (Submodule.span ℂ {p | ∃ k : Fin Δ, p = X ⟨k.val,
        lt_of_lt_of_le k.isLt hΔ⟩}), E.symm q ∈ polySubalg V := by
      intro q hq
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hq
      · intro x hx
        refine Submodule.span_induction ?_ (by rw [map_zero]; exact Subalgebra.zero_mem _)
          (fun _ _ _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
          (fun c _ _ ha => by rw [map_smul]; exact Subalgebra.smul_mem _ ha c) hx
        rintro _ ⟨k, rfl⟩
        have hXk : E (b k).1 = X ⟨k.val, lt_of_lt_of_le k.isLt hΔ⟩ := by
          rw [algEquivOfLinearEquiv_apply_linear e (hV (b k).2), adaptedEquiv_apply_basis hV b hΔ k]
        rw [← hXk, AlgEquiv.symm_apply_apply]
        exact Algebra.subset_adjoin (b k).2
      · intro r; rw [AlgEquiv.commutes]; exact Subalgebra.algebraMap_mem _ r
      · intro _ _ _ _ ha hb; rw [map_add]; exact add_mem ha hb
      · intro _ _ _ _ ha hb; rw [map_mul]; exact mul_mem ha hb
    simpa [P', E] using hmap P' hP'_in
  rcases hP'_notV with ⟨j, hj, hpdj⟩
  have hsub : {α : Fin Δ → ℝ | projMap V hV b (fun k => (α k : ℂ)) P ∈
      polySubalg (Submodule.span ℂ ({zVar n} : Set (MvPolynomial (Fin (n + 1)) ℂ)))} ⊆
      {α : Fin Δ → ℝ | coordProj (fun k => (α k : ℂ)) (pderiv j P') = 0} := by
    intro α hα
    have hEext_in : coordProj (fun k => (α k : ℂ)) P' ∈
        polySubalg (Submodule.span ℂ ({zVar n} : Set (MvPolynomial (Fin (n + 1)) ℂ))) := by
      rw [← extendAlgEquiv_comp_projMap hV b hΔ]
      have hpres : ∀ p ∈ polySubalg
            (Submodule.span ℂ ({zVar n} : Set (MvPolynomial (Fin (n + 1)) ℂ))),
          extendAlgEquiv (adaptedEquiv hV b) p ∈
            polySubalg (Submodule.span ℂ ({zVar n} : Set (MvPolynomial (Fin (n + 1)) ℂ))) := by
        intro p hp
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
        · intro x hx
          rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
          rw [map_smul, extendAlgEquiv_zVar]
          exact Algebra.subset_adjoin (Submodule.smul_mem _ c (Submodule.subset_span rfl))
        · intro r; rw [AlgEquiv.commutes]; exact Subalgebra.algebraMap_mem _ r
        · intro _ _ _ _ ha hb; rw [map_add]; exact add_mem ha hb
        · intro _ _ _ _ ha hb; rw [map_mul]; exact mul_mem ha hb
      exact hpres _ hα
    have hpd_zero : pderiv j.castSucc (coordProj (fun k => (α k : ℂ)) P') = 0 := by
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hEext_in
      · intro x hx
        rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
        rw [← C_mul', pderiv_C_mul, pderiv_castSucc_zVar, mul_zero]
      · intro r; simp
      · intro _ _ _ _ ha hb; rw [map_add, ha, hb, add_zero]
      · intro _ _ _ _ ha hb; rw [pderiv_mul, ha, hb, zero_mul, mul_zero, add_zero]
    have hcomm : ∀ p : MvPolynomial (Fin n) ℂ,
        pderiv j.castSucc (coordProj (fun k => (α k : ℂ)) p) =
          coordProj (fun k => (α k : ℂ)) (pderiv j p) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p k hp =>
        rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hp]
        congr 1
        by_cases hk : k.val < Δ
        · have hkj : k ≠ j := fun h => by subst h; omega
          simp [coordProj_X, pderiv_castSucc_zVar, hk, pderiv_X, hkj]
        · by_cases hkj : k = j
          · subst hkj; simp [coordProj_X, hk, pderiv_X]
          · have hne : k.castSucc ≠ j.castSucc := fun h => hkj (Fin.castSucc_injective _ h)
            simp [coordProj_X, hk, pderiv_X, hne, hkj]
    change coordProj (fun k => (α k : ℂ)) (pderiv j P') = 0
    rwa [← hcomm P']
  exact measure_mono_null hsub (volume_coordProj_eq_zero hΔ hpdj)

/-- Radical-linearization lemma (Case `T ∈ LRV`): if `P, Q ∈ idealOf V`, `T ∈ quadInSubspace V`,
`T ∈ √⟨P, Q⟩`, `projMap P = z * ℓP`, `projMap Q = z * ℓQ`, and `projMap T ≠ 0`, then
`zVar n ∈ span {ℓP, ℓQ}`. -/
lemma projMap_radical_third_linear_of_lrv {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    (α : Fin (Module.finrank ℂ V) → ℂ) {P Q T : MvPolynomial (Fin n) ℂ}
    {ℓP ℓQ : MvPolynomial (Fin (n + 1)) ℂ}
    (hℓP : ℓP ∈ LinearForms (n + 1)) (hℓQ : ℓQ ∈ LinearForms (n + 1))
    (hPeq : projMap V hV b α P = zVar n * ℓP) (hQeq : projMap V hV b α Q = zVar n * ℓQ)
    (hTV : T ∈ quadInSubspace V) (hT0 : projMap V hV b α T ≠ 0)
    (hTrad : T ∈ (Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) ℂ))).radical) :
    zVar n ∈ Submodule.span ℂ ({ℓP, ℓQ} : Set (MvPolynomial (Fin (n + 1)) ℂ)) := by
  obtain ⟨cT, hcT⟩ := projMap_mem_quadInSubspace_eq_C_mul_zVar_sq hV b α hTV
  have hcT0 : cT ≠ 0 := fun h0 => hT0 (by rw [hcT, h0, map_zero, zero_mul])
  have hU_le : Submodule.span ℂ ({ℓP, ℓQ} : Set (MvPolynomial (Fin (n + 1)) ℂ)) ≤
      LinearForms (n + 1) := by
    rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
  by_contra hznot
  obtain ⟨x, hxU, hxz⟩ := exists_eval_eq_one_and_zero_on hU_le (zVar_mem_linearForms n) hznot
  rcases hTrad with ⟨k, hk⟩
  have hk_map : projMap V hV b α (T ^ k) ∈
      Ideal.span ({projMap V hV b α P, projMap V hV b α Q} :
        Set (MvPolynomial (Fin (n + 1)) ℂ)) := by
    have hmem := Ideal.mem_map_of_mem (projMap V hV b α).toRingHom hk
    rw [Ideal.map_span, Set.image_pair] at hmem
    exact hmem
  have hev0 : eval x (projMap V hV b α (T ^ k)) = 0 := by
    have hrad : projMap V hV b α (T ^ k) ∈
        (Ideal.span ({projMap V hV b α P, projMap V hV b α Q} : Set _)).radical :=
      Ideal.le_radical hk_map
    refine eval_eq_zero_of_mem_radical_span hrad fun g hg => ?_
    rcases hg with rfl | rfl
    · rw [hPeq, map_mul, hxU ℓP (Submodule.subset_span (Set.mem_insert _ _)), mul_zero]
    · rw [hQeq, map_mul, hxU ℓQ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)), mul_zero]
  rw [map_pow, hcT, map_pow, map_mul, eval_C, map_pow, hxz, one_pow, mul_one] at hev0
  exact hcT0 (eq_zero_of_pow_eq_zero hev0)

/-- Radical-linearization lemma (Case `T ∈ LRIdealV`): if `projMap P = z * ℓP`,
`projMap Q = z * ℓQ`, `projMap T = z * ℓT`, and `T ∈ √⟨P, Q⟩`, then
`zVar n ∈ span {ℓP, ℓQ}` or `ℓT ∈ span {ℓP, ℓQ}`. -/
lemma projMap_radical_third_linear_of_ideal {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    (α : Fin (Module.finrank ℂ V) → ℂ) {P Q T : MvPolynomial (Fin n) ℂ}
    {ℓP ℓQ ℓT : MvPolynomial (Fin (n + 1)) ℂ}
    (hℓP : ℓP ∈ LinearForms (n + 1)) (hℓQ : ℓQ ∈ LinearForms (n + 1))
    (hℓT : ℓT ∈ LinearForms (n + 1))
    (hPeq : projMap V hV b α P = zVar n * ℓP) (hQeq : projMap V hV b α Q = zVar n * ℓQ)
    (hTeq : projMap V hV b α T = zVar n * ℓT)
    (hTrad : T ∈ (Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) ℂ))).radical) :
    zVar n ∈ Submodule.span ℂ ({ℓP, ℓQ} : Set (MvPolynomial (Fin (n + 1)) ℂ)) ∨
    ℓT ∈ Submodule.span ℂ ({ℓP, ℓQ} : Set (MvPolynomial (Fin (n + 1)) ℂ)) := by
  let U : Submodule ℂ (MvPolynomial (Fin (n + 1)) ℂ) :=
    Submodule.span ℂ ({ℓP, ℓQ} : Set (MvPolynomial (Fin (n + 1)) ℂ))
  have hU_le : U ≤ LinearForms (n + 1) := by
    rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
  by_contra hnot
  push Not at hnot
  obtain ⟨x₁, hx₁U, hx₁z⟩ := exists_eval_eq_one_and_zero_on hU_le (zVar_mem_linearForms n) hnot.1
  obtain ⟨x₂, hx₂U, hx₂T⟩ := exists_eval_eq_one_and_zero_on hU_le hℓT hnot.2
  -- Find `t : ℂ` such that `x = x₁ + t • x₂` satisfies `eval x z ≠ 0` and `eval x ℓT ≠ 0`.
  have hev_lin : ∀ (t : ℂ) (u : MvPolynomial (Fin (n + 1)) ℂ), u ∈ LinearForms (n + 1) →
      eval (x₁ + t • x₂) u = eval x₁ u + t * eval x₂ u := fun t u hu => by
    rw [eval_linearForm hu, eval_linearForm hu, eval_linearForm hu]
    simp [dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
  have hex_t : ∃ t : ℂ, 1 + t * eval x₂ (zVar n) ≠ 0 ∧ eval x₁ ℓT + t ≠ 0 := by
    by_cases h1 : eval x₁ ℓT ≠ 0
    · exact ⟨0, by simp, by simpa using h1⟩
    · push Not at h1
      by_cases h2 : 1 + eval x₂ (zVar n) ≠ 0
      · exact ⟨1, by simpa using h2, by simp [h1]⟩
      · push Not at h2
        refine ⟨2, ?_, by simp [h1]⟩
        have ha : eval x₂ (zVar n) = -1 := by linear_combination h2
        rw [ha]; norm_num
  rcases hex_t with ⟨t, htz, htT⟩
  let x : Fin (n + 1) → ℂ := x₁ + t • x₂
  have hxU : ∀ u ∈ U, eval x u = 0 := fun u hu => by
    rw [hev_lin t u (hU_le hu), hx₁U u hu, hx₂U u hu, mul_zero, add_zero]
  rcases hTrad with ⟨k, hk⟩
  have hk_map : projMap V hV b α (T ^ k) ∈
      Ideal.span ({projMap V hV b α P, projMap V hV b α Q} :
        Set (MvPolynomial (Fin (n + 1)) ℂ)) := by
    have hmem := Ideal.mem_map_of_mem (projMap V hV b α).toRingHom hk
    rw [Ideal.map_span, Set.image_pair] at hmem
    exact hmem
  have hev0 : eval x (projMap V hV b α (T ^ k)) = 0 := by
    refine eval_eq_zero_of_mem_radical_span (Ideal.le_radical hk_map) fun g hg => ?_
    rcases hg with rfl | rfl
    · rw [hPeq, map_mul, hxU ℓP (Submodule.subset_span (Set.mem_insert _ _)), mul_zero]
    · rw [hQeq, map_mul, hxU ℓQ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)), mul_zero]
  rw [map_pow, hTeq, map_pow, map_mul] at hev0
  have hprod0 : eval x (zVar n) * eval x ℓT = 0 := eq_zero_of_pow_eq_zero hev0
  have hxz : eval x (zVar n) = 1 + t * eval x₂ (zVar n) := by
    rw [hev_lin t (zVar n) (zVar_mem_linearForms n), hx₁z]
  have hxT : eval x ℓT = eval x₁ ℓT + t := by
    rw [hev_lin t ℓT hℓT, hx₂T, mul_one]
  rw [hxz, hxT] at hprod0
  exact (mul_eq_zero.mp hprod0).elim htz htT

/-- Linearization lemma for `P ∈ LRIdealV`, `Q ∈ LRV`, `T ∈ LRIdealV` with `T ∈ √⟨P, Q⟩`:
under `projMap V hV b α` with `projMap P ∉ ℂ[z]`, we have `ℓT ∈ span {zVar n, ℓP}`. -/
lemma projMap_radical_lrv_span_z_lP {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    (α : Fin (Module.finrank ℂ V) → ℂ) {P Q T : MvPolynomial (Fin n) ℂ}
    {ℓP ℓT : MvPolynomial (Fin (n + 1)) ℂ}
    (hP2 : P.IsHomogeneous 2) (hQ2 : Q.IsHomogeneous 2) (hT2 : T.IsHomogeneous 2)
    (hP_irr : Irreducible P) (hQ_irr : Irreducible Q)
    (hP_id : P ∈ idealOf V) (hP_notV : P ∉ quadInSubspace V) (hQ_V : Q ∈ quadInSubspace V)
    (hPeq : projMap V hV b α P = zVar n * ℓP) (hTeq : projMap V hV b α T = zVar n * ℓT)
    (hP_notZ : projMap V hV b α P ∉
      polySubalg (Submodule.span ℂ ({zVar n} : Set (MvPolynomial (Fin (n + 1)) ℂ))))
    (hTrad : T ∈ (Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) ℂ))).radical) :
    ℓT ∈ Submodule.span ℂ ({zVar n, ℓP} : Set (MvPolynomial (Fin (n + 1)) ℂ)) := by
  obtain ⟨cQ, hcQ⟩ := projMap_mem_quadInSubspace_eq_C_mul_zVar_sq hV b α hQ_V
  have hz0 : zVar n ≠ 0 := X_ne_zero (Fin.last n)
  rcases shpilka_structure_theorem_strong hP2 hQ2 hT2 hP_irr hQ_irr hTrad with
      h1 | h2 | ⟨_, h3⟩
  · rcases Submodule.mem_span_pair.mp h1 with ⟨u, v, huv⟩
    have hmap := congrArg (projMap V hV b α) huv
    rw [map_add, map_smul, map_smul, hPeq, hcQ, hTeq] at hmap
    have hmul : zVar n * ℓT = zVar n * (u • ℓP + (v * cQ) • zVar n) := by
      rw [← hmap, mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm, ← C_mul', sq]
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]; ring
    have heq : ℓT = u • ℓP + (v * cQ) • zVar n := mul_left_cancel₀ hz0 hmul
    rw [heq]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
  · exfalso
    rcases h2 with ⟨a, c, hne, ℓ, hℓ, heq⟩
    have ha0 : a ≠ 0 := by
      intro h0; rw [h0, zero_smul, zero_add] at heq
      have hc0 : c ≠ 0 := hne.resolve_left (not_not.mpr h0)
      have hQsq : Q = c⁻¹ • ℓ ^ 2 := by
        rw [← heq, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      have hsr : sRank Q ≤ 1 := by
        rw [hQsq, sRank_smul (inv_ne_zero hc0) (hℓ.pow 2), sq]
        exact sRank_mul_le_one hℓ hℓ
      have hge := (irreducible_iff_two_le_sRank hQ2).mp hQ_irr
      omega
    have hℓ_V : ℓ ∈ V := by
      have hsq : ℓ ^ 2 ∈ idealOf V := by
        rw [← heq]
        exact Ideal.add_mem _ (by rw [← C_mul']; exact Ideal.mul_mem_left _ _ hP_id)
          (by rw [← C_mul']; exact Ideal.mul_mem_left _ _ (quadInSubspace_le_idealOf hV hQ_V))
      have hℓ_id : ℓ ∈ idealOf V := by
        have : ℓ ∈ (idealOf V).radical := ⟨2, hsq⟩
        rwa [(isPrime_idealOf hV).radical] at this
      exact mem_of_mem_idealOf_of_linear hV hℓ hℓ_id
    apply hP_notV
    have hPeq' : P = a⁻¹ • (ℓ ^ 2 - c • Q) := by
      have : a • P = ℓ ^ 2 - c • Q := by rw [← heq]; abel
      rw [← this, smul_smul, inv_mul_cancel₀ ha0, one_smul]
    rw [hPeq']
    exact Submodule.smul_mem _ a⁻¹
      (sub_mem ⟨Subalgebra.pow_mem _ (Algebra.subset_adjoin hℓ_V) 2, hℓ.pow 2⟩
        (Submodule.smul_mem _ c hQ_V))
  · rcases h3 with hms | ⟨ℓ₁, ℓ₂, a, d, sQ, sT, u, v, hℓ₁, hℓ₂, _, hd, hsQ, hsT,
        hPeq', hQeq', hTeq'⟩
    · exfalso
      have hQms : minSpace Q ≤ V := (mem_quadInSubspace_iff_minSpace_le hV hQ2).mp hQ_V
      exact hP_notV ((mem_quadInSubspace_iff_minSpace_le hV hP2).mpr (hms.trans hQms))
    · have hQ_irr' : Irreducible (sQ • Q) := irreducible_smul hsQ hQ_irr
      have hQ_eq2 : sQ • Q = ℓ₁ * d + (-ℓ₂) * ℓ₂ := by rw [hQeq']; ring
      have hQ_ms := minSpace_eq_span_four_of_irreducible hQ_irr' hℓ₁ (neg_mem hℓ₂) hd hℓ₂ hQ_eq2
      have hQ_msV : minSpace (sQ • Q) ≤ V := by
        rw [minSpace_smul hsQ Q]
        exact (mem_quadInSubspace_iff_minSpace_le hV hQ2).mp hQ_V
      have hℓ₁_V : ℓ₁ ∈ V := hQ_msV (hQ_ms ▸ Submodule.subset_span (by simp))
      have hℓ₂_V : ℓ₂ ∈ V := hQ_msV (hQ_ms ▸ Submodule.subset_span (by simp))
      have hd_V : d ∈ V := hQ_msV (hQ_ms ▸ Submodule.subset_span (by simp))
      obtain ⟨r₁, hr₁⟩ := projMap_mem_V_eq_C_mul_zVar hV b α hℓ₁_V
      obtain ⟨r₂, hr₂⟩ := projMap_mem_V_eq_C_mul_zVar hV b α hℓ₂_V
      obtain ⟨rd, hrd⟩ := projMap_mem_V_eq_C_mul_zVar hV b α hd_V
      have hP_proj := congrArg (projMap V hV b α) hPeq'
      rw [hPeq, map_add, map_mul, map_pow, hr₁, hr₂] at hP_proj
      have hr₁0 : r₁ ≠ 0 := by
        intro h0
        apply hP_notZ
        rw [hPeq, hP_proj, h0, map_zero, zero_mul, zero_mul, zero_add]
        have hr2_mem : C r₂ * zVar n ∈
            polySubalg (Submodule.span ℂ ({zVar n} : Set (MvPolynomial (Fin (n + 1)) ℂ))) := by
          rw [C_mul']
          exact Algebra.subset_adjoin (Submodule.smul_mem _ r₂ (Submodule.subset_span rfl))
        exact Subalgebra.pow_mem _ hr2_mem 2
      have hℓP_eq : ℓP = r₁ • projMap V hV b α a + (r₂ ^ 2) • zVar n := by
        apply mul_left_cancel₀ hz0
        rw [hP_proj, mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm]
        simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow]; ring
      have ha_sp : projMap V hV b α a ∈
          Submodule.span ℂ ({zVar n, ℓP} : Set (MvPolynomial (Fin (n + 1)) ℂ)) := by
        have ha_eq : projMap V hV b α a = r₁⁻¹ • (ℓP - (r₂ ^ 2) • zVar n) := by
          have : r₁ • projMap V hV b α a = ℓP - (r₂ ^ 2) • zVar n := by rw [hℓP_eq]; abel
          rw [← this, smul_smul, inv_mul_cancel₀ hr₁0, one_smul]
        rw [ha_eq]
        exact Submodule.smul_mem _ _
          (sub_mem (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))))
      have hT_proj := congrArg (projMap V hV b α) hTeq'
      rw [map_smul, hTeq, map_add, map_add, map_mul, map_add, map_smul, map_smul,
        hr₂, hrd, hPeq, hcQ] at hT_proj
      have hℓT_eq : sT • ℓT = r₂ • (projMap V hV b α a + rd • zVar n) +
          u • ℓP + (v * cQ) • zVar n := by
        apply mul_left_cancel₀ hz0
        have h1 : zVar n * (sT • ℓT) = sT • (zVar n * ℓT) := Algebra.mul_smul_comm _ _ _
        rw [h1, hT_proj]
        simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]; ring
      have hℓT_sol : ℓT = sT⁻¹ • (r₂ • (projMap V hV b α a + rd • zVar n) +
          u • ℓP + (v * cQ) • zVar n) := by
        rw [← hℓT_eq, smul_smul, inv_mul_cancel₀ hsT, one_smul]
      rw [hℓT_sol]
      exact Submodule.smul_mem _ _
        (add_mem (add_mem (Submodule.smul_mem _ _
            (add_mem ha_sp (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))))

end Papers.arxiv_2202_04932

end
