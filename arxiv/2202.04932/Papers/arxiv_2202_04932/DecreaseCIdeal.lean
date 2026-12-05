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

public import Papers.arxiv_2202_04932.Section5Cut
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Section 5.4 Low-Rank Ideal Covering (`cla:decreaseCideal` and `cla:B2`)

This module formalizes the bipartite extraction on `ℬ₁` and the projection-map dimension bound on
`ℬ₂ ∪ ℬ'₁` (Claims 5.11–5.12, `cla:decreaseCideal` and `cla:B2`) of Peleg–Shpilka
(arXiv:2202.04932), covering all but at most `(δ / 10) |𝒬|` elements of `LRIdealV` inside
`quadInSubspace V'` with `dim(V') ≤ (480100 / δ⁴ + 2) * dim(V)`.

## Main results

* `Papers.arxiv_2202_04932.bipartite_extract_B1`: iterative bipartite extraction on `ℬ₁`.
* `Papers.arxiv_2202_04932.claim_decrease_C_ideal`: Claims 5.11–5.12 (`cla:decreaseCideal` and
  `cla:B2`).
-/

public section

namespace Papers.arxiv_2202_04932

open Finset MvPolynomial MeasureTheory

/-! ### Iterative bipartite extraction on `ℬ₁` (`cla:decreaseCideal`, Part 1) -/

/-- Iterative bipartite extraction on `ℬ₁`: given `ℬ₁ ⊆ LRIdealV` whose elements each have at least
`(δ / 10) |𝒬|` PSG neighbors in `HRIdealV ∪ HRV`, there exists `ℬ'₁ ⊆ ℬ₁` with
`|ℬ₁ \ ℬ'₁| ≤ (δ / 10) |𝒬|` and `dim(span ℬ'₁) ≤ 480000 / δ⁴`. -/
theorem bipartite_extract_B1 {n : ℕ} {𝒬 𝒥 : Finset (MvPolynomial (Fin n) ℂ)}
    {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hV : V ≤ LinearForms n) (h𝒬 : IsDeltaPSGConfig 𝒬 δ)
    (hrank : ∀ R ∈ Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ)), R ≠ 0 →
      2 < sRank (restrictPerp V hV R))
    (ℬ₁ : Finset (MvPolynomial (Fin n) ℂ))
    (hB1_sub : ∀ Q ∈ ℬ₁, Q ∈ LRIdealV 𝒬 V)
    (hB1_deg : ∀ Q ∈ ℬ₁, (δ / 10) * (𝒬.card : ℝ) ≤
      ((psgNeighbors 𝒬 Q ∩ (HRIdealV 𝒬 𝒥 V ∪ HRV 𝒬 𝒥 V)).ncard : ℝ)) :
    ∃ ℬ'₁ ⊆ ℬ₁, ((ℬ₁ \ ℬ'₁).card : ℝ) ≤ (δ / 10) * (𝒬.card : ℝ) ∧
      (Module.finrank ℂ (Submodule.span ℂ (ℬ'₁ : Set (MvPolynomial (Fin n) ℂ))) : ℝ) ≤
        480000 / δ ^ 4 := by
  classical
  rcases 𝒬.eq_empty_or_nonempty with rfl | hQne
  · refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
    · have h0 : ℬ₁ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun Q hQ =>
        Finset.notMem_empty Q (hB1_sub Q hQ).1
      simp [h0]
    · have hbot : Submodule.span ℂ
          ((∅ : Finset (MvPolynomial (Fin n) ℂ)) : Set (MvPolynomial (Fin n) ℂ)) = ⊥ := by simp
      rw [hbot, finrank_bot, Nat.cast_zero]
      positivity
  have hQpos : (0 : ℝ) < (𝒬.card : ℝ) := by exact_mod_cast hQne.card_pos
  have hB1_Q : ℬ₁ ⊆ 𝒬 := fun Q hQ => (hB1_sub Q hQ).1
  -- Induction on `k ≥ (ℬ₁ \ ℬ'₁).card` with linear invariant
  -- `dim(span ℬ'₁) * (δ⁴ * |𝒬|) ≤ 480000 * |ℬ'₁|`.
  suffices ∀ k : ℕ, ∀ ℬ'₁ : Finset (MvPolynomial (Fin n) ℂ),
      ℬ'₁ ⊆ ℬ₁ → (ℬ₁ \ ℬ'₁).card ≤ k →
      (Module.finrank ℂ (Submodule.span ℂ (ℬ'₁ : Set (MvPolynomial (Fin n) ℂ))) : ℝ) *
          (δ ^ 4 * (𝒬.card : ℝ)) ≤ 480000 * (ℬ'₁.card : ℝ) →
      ∃ ℬ' : Finset (MvPolynomial (Fin n) ℂ), ℬ' ⊆ ℬ₁ ∧
        ((ℬ₁ \ ℬ').card : ℝ) ≤ (δ / 10) * (𝒬.card : ℝ) ∧
        (Module.finrank ℂ (Submodule.span ℂ (ℬ' : Set (MvPolynomial (Fin n) ℂ))) : ℝ) *
          (δ ^ 4 * (𝒬.card : ℝ)) ≤ 480000 * (ℬ'.card : ℝ) by
    have h0 : (Module.finrank ℂ (Submodule.span ℂ
        ((∅ : Finset (MvPolynomial (Fin n) ℂ)) : Set (MvPolynomial (Fin n) ℂ))) : ℝ) *
        (δ ^ 4 * (𝒬.card : ℝ)) ≤
        480000 * ((∅ : Finset (MvPolynomial (Fin n) ℂ)).card : ℝ) := by
      have hbot : Submodule.span ℂ
          ((∅ : Finset (MvPolynomial (Fin n) ℂ)) : Set (MvPolynomial (Fin n) ℂ)) = ⊥ := by simp
      rw [hbot, finrank_bot, Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero]
    obtain ⟨ℬ', hsub, hrem, hinv⟩ := this ℬ₁.card ∅ (Finset.empty_subset _) (by simp) h0
    refine ⟨ℬ', hsub, hrem, ?_⟩
    have hcard_le : (ℬ'.card : ℝ) ≤ (𝒬.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (hsub.trans hB1_Q)
    have hδ4 : (0 : ℝ) < δ ^ 4 := pow_pos hδ0 4
    rw [le_div_iff₀ hδ4]
    have hmul : (Module.finrank ℂ (Submodule.span ℂ (ℬ' : Set (MvPolynomial (Fin n) ℂ))) : ℝ) *
        δ ^ 4 * (𝒬.card : ℝ) ≤ 480000 * (𝒬.card : ℝ) := by nlinarith
    exact le_of_mul_le_mul_right hmul hQpos
  intro k
  induction k with
  | zero =>
    intro ℬ'₁ hsub hk hinv
    have hemp : (ℬ₁ \ ℬ'₁).card = 0 := by omega
    refine ⟨ℬ'₁, hsub, ?_, hinv⟩
    rw [hemp, Nat.cast_zero]; positivity
  | succ k ih =>
    intro ℬ'₁ hsub hk hinv
    let ℬ_cur : Finset (MvPolynomial (Fin n) ℂ) := ℬ₁ \ ℬ'₁
    by_cases hsmall : (ℬ_cur.card : ℝ) ≤ (δ / 10) * (𝒬.card : ℝ)
    · exact ⟨ℬ'₁, hsub, hsmall, hinv⟩
    push Not at hsmall
    -- Count pairs in `ℬ_cur × (𝒬 \ ℬ_cur)` spanning a third element of `𝒬`.
    let Eset : Set (MvPolynomial (Fin n) ℂ × MvPolynomial (Fin n) ℂ) :=
      {p | p.1 ∈ ℬ_cur ∧ p.2 ∈ 𝒬 ∧ p.2 ∉ ℬ_cur ∧
        ∃ z ∈ 𝒬, z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ Submodule.span ℂ ({p.1, p.2} : Set _)}
    let Efin : Finset (MvPolynomial (Fin n) ℂ × MvPolynomial (Fin n) ℂ) :=
      ℬ_cur.biUnion fun P =>
        (𝒬.filter fun Q => Q ∈ psgNeighbors 𝒬 P ∩ (HRIdealV 𝒬 𝒥 V ∪ HRV 𝒬 𝒥 V)).image
          fun Q => (P, Q)
    have hEfin_sub : (Efin : Set _) ⊆ Eset := by
      rintro ⟨P, Q⟩ hp
      simp only [Efin, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Prod.mk.injEq] at hp
      rcases hp with ⟨P', hP', Q', ⟨hQ'm, hQ'psg, hQ'hr⟩, rfl, rfl⟩
      have hP_LR : P' ∈ LRIdealV 𝒬 V := hB1_sub P' (Finset.sdiff_subset hP')
      have hQ_notB : Q' ∉ ℬ_cur := fun hQB => by
        have hQ_LR := hB1_sub Q' (Finset.sdiff_subset hQB)
        rcases hQ'hr with hH | hH
        · exact hH.2.2.1 hQ_LR.2.1
        · exact hrv_not_mem_idealOf hV hrank hH hQ_LR.2.1
      rcases hQ'psg.2.2 with ⟨T, hTm, hTP, hTQ, hTrad⟩
      have hI : StructureCaseI P' Q' T :=
        obs_cut_case_1_part1 hV h𝒬.1 hrank (Or.inl hP_LR) hQ'hr (h𝒬.1 T hTm).1 hTrad
      exact ⟨hP', hQ'm, hQ_notB, T, hTm, hTP, hTQ, hI⟩
    have hEfin_card : (δ ^ 2 / 100) * (𝒬.card : ℝ) ^ 2 ≤ (Efin.card : ℝ) := by
      have hcard_eq : Efin.card = ∑ P ∈ ℬ_cur,
          (𝒬.filter fun Q => Q ∈ psgNeighbors 𝒬 P ∩ (HRIdealV 𝒬 𝒥 V ∪ HRV 𝒬 𝒥 V)).card := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun P _ =>
            Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
        · intro P₁ _ P₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨_, _, h⟩
          exact hne (Prod.mk.inj h).1.symm
      rw [hcard_eq, Nat.cast_sum]
      have hterm : ∀ P ∈ ℬ_cur, (δ / 10) * (𝒬.card : ℝ) ≤
          ((𝒬.filter fun Q => Q ∈ psgNeighbors 𝒬 P ∩ (HRIdealV 𝒬 𝒥 V ∪ HRV 𝒬 𝒥 V)).card : ℝ) := by
        intro P hP
        have hcoe : ((𝒬.filter fun Q =>
            Q ∈ psgNeighbors 𝒬 P ∩ (HRIdealV 𝒬 𝒥 V ∪ HRV 𝒬 𝒥 V) : Finset _) : Set _) =
            psgNeighbors 𝒬 P ∩ (HRIdealV 𝒬 𝒥 V ∪ HRV 𝒬 𝒥 V) := by
          ext Q; simp only [Finset.mem_coe, Finset.mem_filter, and_iff_right_iff_imp]
          exact fun h => h.1.1
        have hd := hB1_deg P (Finset.sdiff_subset hP)
        rwa [← hcoe, Set.ncard_coe_finset] at hd
      have hsum : (ℬ_cur.card : ℝ) * ((δ / 10) * (𝒬.card : ℝ)) ≤
          ∑ P ∈ ℬ_cur, ((𝒬.filter fun Q =>
            Q ∈ psgNeighbors 𝒬 P ∩ (HRIdealV 𝒬 𝒥 V ∪ HRV 𝒬 𝒥 V)).card : ℝ) := by
        calc (ℬ_cur.card : ℝ) * ((δ / 10) * (𝒬.card : ℝ))
            = ∑ _P ∈ ℬ_cur, ((δ / 10) * (𝒬.card : ℝ)) := by simp
          _ ≤ _ := Finset.sum_le_sum hterm
      have hmul : (δ ^ 2 / 100) * (𝒬.card : ℝ) ^ 2 ≤
          (ℬ_cur.card : ℝ) * ((δ / 10) * (𝒬.card : ℝ)) := by
        have hpos : 0 ≤ (δ / 10) * (𝒬.card : ℝ) := by positivity
        have h1 := mul_le_mul_of_nonneg_right (le_of_lt hsmall) hpos
        have h2 : ((δ / 10) * (𝒬.card : ℝ)) * ((δ / 10) * (𝒬.card : ℝ)) =
            (δ ^ 2 / 100) * (𝒬.card : ℝ) ^ 2 := by ring
        linarith
      exact hmul.trans hsum
    have hEfin_le : (Efin.card : ℝ) ≤ (Eset.ncard : ℝ) := by
      rw [← Set.ncard_coe_finset]
      exact_mod_cast Set.ncard_le_ncard hEfin_sub
        ((𝒬 ×ˢ 𝒬).finite_toSet.subset fun p hp =>
          Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hB1_Q (Finset.sdiff_subset hp.1), hp.2.1⟩))
    have hδsq0 : 0 < δ ^ 2 / 100 := by positivity
    have hδsq1 : δ ^ 2 / 100 ≤ 1 := by nlinarith
    obtain ⟨ℬ', hB'_sub, hB'_card, hB'_dim⟩ :=
      bipartite_robust_sg_vectors 𝒬 ℬ_cur (Finset.sdiff_subset.trans hB1_Q) h𝒬.2.1 hδsq0 hδsq1
        (hEfin_card.trans hEfin_le)
    have hB'_ne : 0 < ℬ'.card := by
      have hpos : (0 : ℝ) < (ℬ'.card : ℝ) := by
        have : 0 < (δ ^ 2 / 100 / 2) * (𝒬.card : ℝ) := by positivity
        linarith
      exact_mod_cast hpos
    have hdisj : Disjoint ℬ'₁ ℬ' :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp (hB'_sub hx2)).2 hx1
    have hunion_sub : ℬ'₁ ∪ ℬ' ⊆ ℬ₁ := Finset.union_subset hsub (hB'_sub.trans Finset.sdiff_subset)
    have hsdiff_card : (ℬ₁ \ (ℬ'₁ ∪ ℬ')).card ≤ k := by
      have h1 : (ℬ₁ \ (ℬ'₁ ∪ ℬ')) = ℬ_cur \ ℬ' := by
        ext x; simp only [ℬ_cur, Finset.mem_sdiff, Finset.mem_union]; tauto
      rw [h1, Finset.card_sdiff_of_subset hB'_sub]
      change ℬ_cur.card ≤ k + 1 at hk
      omega
    have hdim_un : (Module.finrank ℂ (Submodule.span ℂ
          ((ℬ'₁ ∪ ℬ' : Finset (MvPolynomial (Fin n) ℂ)) : Set (MvPolynomial (Fin n) ℂ))) : ℝ) ≤
        (Module.finrank ℂ (Submodule.span ℂ (ℬ'₁ : Set (MvPolynomial (Fin n) ℂ))) : ℝ) +
          (Module.finrank ℂ (Submodule.span ℂ (ℬ' : Set (MvPolynomial (Fin n) ℂ))) : ℝ) := by
      have hcoe : ((ℬ'₁ ∪ ℬ' : Finset (MvPolynomial (Fin n) ℂ)) : Set (MvPolynomial (Fin n) ℂ)) =
          (ℬ'₁ : Set (MvPolynomial (Fin n) ℂ)) ∪ (ℬ' : Set (MvPolynomial (Fin n) ℂ)) :=
        Finset.coe_union _ _
      rw [hcoe, Submodule.span_union]
      have : Module.Finite ℂ (Submodule.span ℂ (ℬ'₁ : Set (MvPolynomial (Fin n) ℂ))) :=
        Module.Finite.span_of_finite ℂ ℬ'₁.finite_toSet
      have : Module.Finite ℂ (Submodule.span ℂ (ℬ' : Set (MvPolynomial (Fin n) ℂ))) :=
        Module.Finite.span_of_finite ℂ ℬ'.finite_toSet
      have hle := Submodule.finrank_sup_add_finrank_inf_eq
        (Submodule.span ℂ (ℬ'₁ : Set (MvPolynomial (Fin n) ℂ)))
        (Submodule.span ℂ (ℬ' : Set (MvPolynomial (Fin n) ℂ)))
      exact_mod_cast (show Module.finrank ℂ (Submodule.span ℂ (ℬ'₁ : Set (MvPolynomial (Fin n) ℂ)) ⊔
          Submodule.span ℂ (ℬ' : Set (MvPolynomial (Fin n) ℂ)) : Submodule ℂ _) ≤ _ by omega)
    have hB'_step : (Module.finrank ℂ (Submodule.span ℂ (ℬ' : Set (MvPolynomial (Fin n) ℂ))) : ℝ) *
        (δ ^ 4 * (𝒬.card : ℝ)) ≤ 480000 * (ℬ'.card : ℝ) := by
      have h2400 : 24 / (δ ^ 2 / 100) = 2400 / δ ^ 2 := by field_simp; ring
      rw [h2400] at hB'_dim
      have hmul1 : (Module.finrank ℂ (Submodule.span ℂ (ℬ' : Set (MvPolynomial (Fin n) ℂ))) : ℝ) *
          δ ^ 2 ≤ 2400 := by
        rwa [le_div_iff₀ (sq_pos_of_pos hδ0)] at hB'_dim
      have hmul2 : (Module.finrank ℂ (Submodule.span ℂ (ℬ' : Set (MvPolynomial (Fin n) ℂ))) : ℝ) *
          (δ ^ 4 * (𝒬.card : ℝ)) ≤ 2400 * (δ ^ 2 * (𝒬.card : ℝ)) := by
        have hsq : (0 : ℝ) ≤ δ ^ 2 * (𝒬.card : ℝ) := by positivity
        calc (Module.finrank ℂ (Submodule.span ℂ (ℬ' : Set (MvPolynomial (Fin n) ℂ))) : ℝ) *
              (δ ^ 4 * (𝒬.card : ℝ))
            = ((Module.finrank ℂ (Submodule.span ℂ (ℬ' : Set (MvPolynomial (Fin n) ℂ))) : ℝ) *
                δ ^ 2) * (δ ^ 2 * (𝒬.card : ℝ)) := by ring
          _ ≤ 2400 * (δ ^ 2 * (𝒬.card : ℝ)) := mul_le_mul_of_nonneg_right hmul1 hsq
      linarith
    have hinv' : (Module.finrank ℂ (Submodule.span ℂ
          ((ℬ'₁ ∪ ℬ' : Finset (MvPolynomial (Fin n) ℂ)) : Set (MvPolynomial (Fin n) ℂ))) : ℝ) *
        (δ ^ 4 * (𝒬.card : ℝ)) ≤ 480000 * ((ℬ'₁ ∪ ℬ').card : ℝ) := by
      rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]
      have hpos4 : (0 : ℝ) ≤ δ ^ 4 * (𝒬.card : ℝ) := by positivity
      have h1 := mul_le_mul_of_nonneg_right hdim_un hpos4
      linarith
    exact ih (ℬ'₁ ∪ ℬ') hunion_sub hsdiff_card hinv'

/-! ### Per-projection dimension bound for `ℬ'₁ ∪ ℬ₂` (`cla:B2`) -/

/-- Helper for `cla:B2`: for a single generic projection `αc : Fin (dim V) → ℂ`, the image of
`ℬ'₁ ∪ ℬ₂` has `minSpaceSet` dimension at most `⌊480100 / δ⁴⌋`. -/
private lemma projMap_minSpaceSet_finrank_le {n : ℕ} {𝒬 𝒥 : Finset (MvPolynomial (Fin n) ℂ)}
    {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hV : V ≤ LinearForms n) (h𝒬 : IsDeltaPSGConfig 𝒬 δ)
    (hcov : ∀ Q ∈ 𝒬, Q ∈ Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ)) ⊔
      (idealOf V).restrictScalars ℂ)
    (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    (αc : Fin (Module.finrank ℂ V) → ℂ)
    (LRF ℬ₁ ℬ'₁ ℬ₂ ℬ_rem : Finset (MvPolynomial (Fin n) ℂ))
    (hLRF : ∀ Q, Q ∈ LRF ↔ Q ∈ 𝒬 ∧ Q ∈ LRIdealV 𝒬 V)
    (hB1_LR : ∀ Q ∈ ℬ₁, Q ∈ LRIdealV 𝒬 V)
    (hB1_mem : ∀ Q, Q ∈ ℬ₁ ↔ Q ∈ LRF ∧
      (δ / 10) * (𝒬.card : ℝ) ≤ ((psgNeighbors 𝒬 Q ∩ (HRIdealV 𝒬 𝒥 V ∪ HRV 𝒬 𝒥 V)).ncard : ℝ))
    (hB2_mem : ∀ Q, Q ∈ ℬ₂ ↔ Q ∈ LRF ∧ Q ∉ ℬ₁)
    (hB'1_sub : ℬ'₁ ⊆ ℬ₁)
    (hB1_rem_card : (ℬ_rem.card : ℝ) ≤ (δ / 10) * (𝒬.card : ℝ))
    (hB'1_dim : (Module.finrank ℂ (Submodule.span ℂ (ℬ'₁ : Set (MvPolynomial (Fin n) ℂ))) : ℝ) ≤
      480000 / δ ^ 4)
    (hrem_sub : ℬ_rem ⊆ ℬ₁)
    (hrem_eq : LRIdealV 𝒬 V \ ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set _) = (ℬ_rem : Set _))
    (hun_LR : ∀ Q ∈ ℬ'₁ ∪ ℬ₂, Q ∈ LRIdealV 𝒬 V)
    (hQ3 : 3 ≤ 𝒬.card)
    (hnot1 : ∀ P ∈ LRF, projMap V hV b αc P ∉
      polySubalg (Submodule.span ℂ ({zVar n} : Set (MvPolynomial (Fin (n + 1)) ℂ))))
    (hnot2 : ∀ Q ∈ 𝒬, Q ∈ LRV 𝒬 V → projMap V hV b αc Q ≠ 0)
    (hnot3 : ∀ P ∈ LRF, ∀ Q ∈ LRF, P ≠ Q →
      LinearIndependent ℂ ![projMap V hV b αc P, projMap V hV b αc Q]) :
    Module.finrank ℂ (minSpaceSet (projMap V hV b αc ''
      ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set (MvPolynomial (Fin n) ℂ)))) ≤ Nat.floor (480100 / δ ^ 4) := by
  classical
  let Φ := projMap V hV b αc
  -- Extract linear factor `ℓ Q` for every `Q ∈ LRF` with `Φ Q = zVar n * ℓ Q`.
  have hℓ_ex : ∀ Q : MvPolynomial (Fin n) ℂ, ∃ u : MvPolynomial (Fin (n + 1)) ℂ,
      Q ∈ LRF → u ∈ LinearForms (n + 1) ∧ Φ Q = zVar n * u := fun Q =>
    if hQ : Q ∈ LRF then
      let ⟨u, hu⟩ := projMap_mem_idealOf_exists_linear hV b αc
        (h𝒬.1 Q ((hLRF Q).mp hQ).1).1 ((hLRF Q).mp hQ).2.2.1
      ⟨u, fun _ => hu⟩
    else ⟨0, fun h => absurd h hQ⟩
  choose ℓ hℓ_spec using hℓ_ex
  have hℓ_notZ : ∀ Q ∈ LRF,
      ℓ Q ∉ Submodule.span ℂ ({zVar n} : Set (MvPolynomial (Fin (n + 1)) ℂ)) := by
    intro Q hQ hmem
    apply hnot1 Q hQ
    rw [(hℓ_spec Q hQ).2]
    exact mul_mem (Algebra.subset_adjoin (Submodule.subset_span rfl))
      (Algebra.subset_adjoin hmem)
  have hz0 : zVar n ≠ 0 := X_ne_zero (Fin.last n)
  have hℓ_ne0 : ∀ Q ∈ LRF, ℓ Q ≠ 0 := fun Q hQ h0 => hℓ_notZ Q hQ (h0 ▸ zero_mem _)
  have hℓ_li_pair : ∀ P ∈ LRF, ∀ Q ∈ LRF, P ≠ Q → LinearIndependent ℂ ![ℓ P, ℓ Q] := by
    intro P hP Q hQ hne
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : ∑ i : Fin 2, c i • ![Φ P, Φ Q] i = 0 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        (hℓ_spec P hP).2, (hℓ_spec Q hQ).2] at hc ⊢
      have h1 : zVar n * (c 0 • ℓ P + c 1 • ℓ Q) = 0 := by
        rw [show c 0 • ℓ P + c 1 • ℓ Q = 0 from by simpa [Fin.sum_univ_two] using hc, mul_zero]
      rw [← h1, mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm]
    exact (Fintype.linearIndependent_iff.mp (hnot3 P hP Q hQ hne)) c hmul
  have hℓ_inj : Set.InjOn ℓ (LRF : Set (MvPolynomial (Fin n) ℂ)) := by
    intro P hP Q hQ heq
    by_contra hne
    have h0 := (Fintype.linearIndependent_iff.mp (hℓ_li_pair P hP Q hQ hne)) ![1, -1]
      (by simp [Fin.sum_univ_two, heq]) 0
    simp at h0
  have hℓ_li_z : ∀ Q ∈ LRF, LinearIndependent ℂ ![zVar n, ℓ Q] := by
    intro Q hQ
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcomb : c 0 • zVar n + c 1 • ℓ Q = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      apply hℓ_notZ Q hQ
      have heq : ℓ Q = (-(c 1)⁻¹ * c 0) • zVar n := by
        have h2 : c 1 • ℓ Q = (-c 0) • zVar n := by
          simp only [Algebra.smul_def, map_neg] at hcomb ⊢; linear_combination hcomb
        have h3 := congrArg ((c 1)⁻¹ • ·) h2
        rw [smul_smul, inv_mul_cancel₀ h1, one_smul, smul_smul] at h3
        simpa [neg_mul] using h3
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, add_zero] at hcomb
      exact (smul_eq_zero.mp hcomb).resolve_right hz0
    intro i; fin_cases i <;> assumption
  let 𝒯 : Finset (MvPolynomial (Fin (n + 1)) ℂ) := insert (zVar n) ((ℬ'₁ ∪ ℬ₂).image ℓ)
  have hT_pw : PairwiseLinIndep 𝒯 := by
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hz0
      · rcases Finset.mem_image.mp hx' with ⟨Q, hQ, rfl⟩
        exact hℓ_ne0 Q ((hLRF Q).mpr ⟨(hun_LR Q hQ).1, hun_LR Q hQ⟩)
    · rcases Finset.mem_insert.mp hx with rfl | hx' <;>
          rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · rcases Finset.mem_image.mp hy' with ⟨Q, hQ, rfl⟩
        exact hℓ_li_z Q ((hLRF Q).mpr ⟨(hun_LR Q hQ).1, hun_LR Q hQ⟩)
      · rcases Finset.mem_image.mp hx' with ⟨P, hP, rfl⟩
        have hli := hℓ_li_z P ((hLRF P).mpr ⟨(hun_LR P hP).1, hun_LR P hP⟩)
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h0 := (Fintype.linearIndependent_iff.mp hli) ![c 1, c 0] (by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc ⊢
          exact (add_comm _ _).trans hc)
        intro i; fin_cases i; exacts [h0 1, h0 0]
      · rcases Finset.mem_image.mp hx' with ⟨P, hP, rfl⟩
        rcases Finset.mem_image.mp hy' with ⟨Q, hQ, rfl⟩
        have hPQ : P ≠ Q := fun h => hxy (congrArg ℓ h)
        exact hℓ_li_pair P ((hLRF P).mpr ⟨(hun_LR P hP).1, hun_LR P hP⟩)
          Q ((hLRF Q).mpr ⟨(hun_LR Q hQ).1, hun_LR Q hQ⟩) hPQ
  -- Bound `Big := {P ∈ ℬ₂ | (δ / 10) * |𝒬| < |Γ(P) ∩ LRV|}` using maximal disjoint `B(P)`.
  let Big : Finset (MvPolynomial (Fin n) ℂ) := ℬ₂.filter fun P =>
    (δ / 10) * (𝒬.card : ℝ) < ((psgNeighbors 𝒬 P ∩ LRV 𝒬 V).ncard : ℝ)
  let B : MvPolynomial (Fin n) ℂ → Finset (MvPolynomial (Fin n) ℂ) := fun P =>
    LRF.filter fun T => ℓ T ∈ Submodule.span ℂ ({zVar n, ℓ P} : Set _)
  have hB_big : ∀ P ∈ Big, (δ / 10) * (𝒬.card : ℝ) < ((B P).card : ℝ) := by
    intro P hP
    have hP2 : P ∈ ℬ₂ := (Finset.mem_filter.mp hP).1
    have hPLRF : P ∈ LRF := ((hB2_mem P).mp hP2).1
    have hPLR : P ∈ LRIdealV 𝒬 V := ((hLRF P).mp hPLRF).2
    have hgt : (δ / 10) * (𝒬.card : ℝ) < ((psgNeighbors 𝒬 P ∩ LRV 𝒬 V).ncard : ℝ) :=
      (Finset.mem_filter.mp hP).2
    have hwit : ∀ Q, ∃ T, Q ∈ psgNeighbors 𝒬 P ∩ LRV 𝒬 V →
        T ∈ LRIdealV 𝒬 V ∧ T ≠ P ∧ T ≠ Q ∧
        T ∈ (Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) ℂ))).radical ∧
        ∀ Q₂ ∈ LRV 𝒬 V,
          T ∈ (Ideal.span ({P, Q₂} : Set (MvPolynomial (Fin n) ℂ))).radical → Q₂ = Q := fun Q =>
      if hQ : Q ∈ psgNeighbors 𝒬 P ∩ LRV 𝒬 V then
        let ⟨T, h⟩ := claim_C_unique_part2 hV h𝒬.1 h𝒬.2.1 hPLR hQ
        ⟨T, fun _ => h⟩
      else ⟨0, fun h => absurd h hQ⟩
    choose f hf using hwit
    have hfinj : Set.InjOn f (psgNeighbors 𝒬 P ∩ LRV 𝒬 V) := by
      intro Q₁ hQ₁ Q₂ hQ₂ heq
      exact ((hf Q₁ hQ₁).2.2.2.2 Q₂ hQ₂.2 (heq ▸ (hf Q₂ hQ₂).2.2.2.1)).symm
    have hmap : ∀ Q ∈ psgNeighbors 𝒬 P ∩ LRV 𝒬 V, f Q ∈ (B P : Set _) := by
      intro Q hQ
      have h1 := hf Q hQ
      have hTLRF : f Q ∈ LRF := (hLRF (f Q)).mpr ⟨h1.1.1, h1.1⟩
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hTLRF, ?_⟩)
      exact projMap_radical_lrv_span_z_lP hV b αc
        (h𝒬.1 P hPLR.1).1 (h𝒬.1 Q hQ.2.1).1 (h𝒬.1 (f Q) h1.1.1).1
        (h𝒬.1 P hPLR.1).2 (h𝒬.1 Q hQ.2.1).2
        hPLR.2.1 hPLR.2.2 hQ.2.2
        (hℓ_spec P hPLRF).2 (hℓ_spec (f Q) hTLRF).2
        (hnot1 P hPLRF) h1.2.2.2.1
    have hle : (psgNeighbors 𝒬 P ∩ LRV 𝒬 V).ncard ≤ (B P).card := by
      rw [← Set.ncard_coe_finset]
      exact ncard_le_ncard_of_injOn (𝒬.finite_toSet.subset fun _ h => h.1.1)
        (B P).finite_toSet hmap hfinj
    exact lt_of_lt_of_le hgt (by exact_mod_cast hle)
  -- Choose a maximal pairwise-`B`-disjoint subset `S_big ⊆ Big`.
  let goodS : Finset (Finset (MvPolynomial (Fin n) ℂ)) :=
    Big.powerset.filter fun S => Set.Pairwise (S : Set _) fun P₁ P₂ => Disjoint (B P₁) (B P₂)
  have hgoodS_ne : goodS.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by
    simp⟩⟩
  obtain ⟨S_big, hS_mem, hS_max⟩ := Finset.exists_max_image goodS Finset.card hgoodS_ne
  have hS_sub : S_big ⊆ Big := Finset.mem_powerset.mp (Finset.mem_filter.mp hS_mem).1
  have hS_pw : Set.Pairwise (S_big : Set _) fun P₁ P₂ => Disjoint (B P₁) (B P₂) :=
    (Finset.mem_filter.mp hS_mem).2
  have hS_card : (S_big.card : ℝ) ≤ 10 / δ := by
    have hdisj_un : (S_big.biUnion B).card = ∑ P ∈ S_big, (B P).card :=
      Finset.card_biUnion fun P₁ hP₁ P₂ hP₂ hne => hS_pw hP₁ hP₂ hne
    have hsub_Q : S_big.biUnion B ⊆ 𝒬 := by
      intro T hT; rcases Finset.mem_biUnion.mp hT with ⟨_, _, hTB⟩
      exact ((hLRF T).mp (Finset.mem_filter.mp hTB).1).1
    have hsum_ge : (S_big.card : ℝ) * ((δ / 10) * (𝒬.card : ℝ)) ≤ (𝒬.card : ℝ) := by
      have h1 : (S_big.card : ℝ) * ((δ / 10) * (𝒬.card : ℝ)) ≤
          ∑ P ∈ S_big, ((B P).card : ℝ) := by
        calc (S_big.card : ℝ) * ((δ / 10) * (𝒬.card : ℝ))
            = ∑ _P ∈ S_big, ((δ / 10) * (𝒬.card : ℝ)) := by simp
          _ ≤ _ := Finset.sum_le_sum fun P hP => le_of_lt (hB_big P (hS_sub hP))
      have h2 : (∑ P ∈ S_big, ((B P).card : ℝ)) ≤ (𝒬.card : ℝ) := by
        rw [← Nat.cast_sum, ← hdisj_un]
        exact_mod_cast Finset.card_le_card hsub_Q
      exact h1.trans h2
    have hQpos : (0 : ℝ) < (𝒬.card : ℝ) := by exact_mod_cast (show 0 < 𝒬.card by omega)
    rw [le_div_iff₀ hδ0]
    have h3 : (S_big.card : ℝ) * δ * (𝒬.card : ℝ) ≤ 10 * (𝒬.card : ℝ) := by linarith
    exact le_of_mul_le_mul_right h3 hQpos
  let W₀ : Submodule ℂ (MvPolynomial (Fin (n + 1)) ℂ) :=
    Submodule.span ℂ ((insert (zVar n) (S_big.image ℓ) : Finset _) : Set _)
  have hBig_in_W0 : ∀ P ∈ Big, ℓ P ∈ W₀ := by
    intro P hP
    by_cases hPS : P ∈ S_big
    · exact Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ℓ hPS)))
    · have hnot_good : insert P S_big ∉ goodS := fun hmem => by
        have hle := hS_max (insert P S_big) hmem
        rw [Finset.card_insert_of_notMem hPS] at hle; omega
      have hnot_pw : ¬ Set.Pairwise ((insert P S_big : Finset _) : Set _)
          (fun P₁ P₂ => Disjoint (B P₁) (B P₂)) := fun hpw =>
        hnot_good (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset hP hS_sub), hpw⟩)
      have hex_inter : ∃ P₁ ∈ S_big, ¬ Disjoint (B P) (B P₁) := by
        by_contra hall; push Not at hall
        apply hnot_pw
        intro x hx y hy hxy
        rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
        rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
        · exact absurd rfl hxy
        · exact hall y hyS
        · exact (hall x hxS).symm
        · exact hS_pw hxS hyS hxy
      rcases hex_inter with ⟨P₁, hP₁S, hnd⟩
      obtain ⟨T, hTP, hTP₁⟩ := Finset.not_disjoint_iff.mp hnd
      have hTLRF : T ∈ LRF := (Finset.mem_filter.mp hTP).1
      have hT_spP : ℓ T ∈ Submodule.span ℂ ({zVar n, ℓ P} : Set _) :=
        (Finset.mem_filter.mp hTP).2
      have hT_spP₁ : ℓ T ∈ Submodule.span ℂ ({zVar n, ℓ P₁} : Set _) :=
        (Finset.mem_filter.mp hTP₁).2
      have hP_spT : ℓ P ∈ Submodule.span ℂ ({zVar n, ℓ T} : Set _) :=
        mem_span_pair_swap (hℓ_li_z T hTLRF) hT_spP
      have hle : Submodule.span ℂ ({zVar n, ℓ T} : Set _) ≤
          Submodule.span ℂ ({zVar n, ℓ P₁} : Set _) := by
        rw [Submodule.span_le]; rintro _ (rfl | rfl)
        · exact Submodule.subset_span (Set.mem_insert _ _)
        · exact hT_spP₁
      have hle2 : Submodule.span ℂ ({zVar n, ℓ P₁} : Set _) ≤ W₀ := by
        rw [Submodule.span_le]; rintro _ (rfl | rfl)
        · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
        · exact Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ℓ hP₁S)))
      exact hle2 (hle hP_spT)
  -- Bound `dim(span (ℬ'₁.image ℓ)) ≤ dim(span ℬ'₁) ≤ 480000 / δ⁴`.
  let W₁ : Submodule ℂ (MvPolynomial (Fin (n + 1)) ℂ) :=
    Submodule.span ℂ ((ℬ'₁.image ℓ : Finset _) : Set _)
  have hW1_dim : (Module.finrank ℂ W₁ : ℝ) ≤ 480000 / δ ^ 4 := by
    let μ : MvPolynomial (Fin (n + 1)) ℂ →ₗ[ℂ] MvPolynomial (Fin (n + 1)) ℂ :=
      LinearMap.mulLeft ℂ (zVar n)
    have hμ_inj : Function.Injective μ := fun x y h => mul_left_cancel₀ hz0 h
    have hmap_le : W₁.map μ ≤ (Submodule.span ℂ (ℬ'₁ : Set _)).map Φ.toLinearMap := by
      rw [Submodule.map_span]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, hw, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hw) with ⟨Q, hQ, rfl⟩
      have hQLRF : Q ∈ LRF := (hLRF Q).mpr ⟨(hB1_LR Q (hB'1_sub hQ)).1, hB1_LR Q (hB'1_sub hQ)⟩
      refine ⟨Q, Submodule.subset_span hQ, ?_⟩
      change Φ Q = zVar n * ℓ Q
      exact (hℓ_spec Q hQLRF).2
    have : Module.Finite ℂ (Submodule.span ℂ (ℬ'₁ : Set (MvPolynomial (Fin n) ℂ))) :=
      Module.Finite.span_of_finite ℂ ℬ'₁.finite_toSet
    have : Module.Finite ℂ
        ((Submodule.span ℂ (ℬ'₁ : Set (MvPolynomial (Fin n) ℂ))).map Φ.toLinearMap) :=
      Module.Finite.map _ _
    have hdim_eq : Module.finrank ℂ (W₁.map μ) = Module.finrank ℂ W₁ :=
      (Submodule.equivMapOfInjective μ hμ_inj W₁).finrank_eq.symm
    have hle : Module.finrank ℂ W₁ ≤
        Module.finrank ℂ (Submodule.span ℂ (ℬ'₁ : Set (MvPolynomial (Fin n) ℂ))) := by
      rw [← hdim_eq]
      exact (Submodule.finrank_mono hmap_le).trans (Submodule.finrank_map_le _ _)
    exact (by exact_mod_cast hle : (Module.finrank ℂ W₁ : ℝ) ≤ _).trans hB'1_dim
  let W_tot : Submodule ℂ (MvPolynomial (Fin (n + 1)) ℂ) := W₀ ⊔ W₁
  have : Module.Finite ℂ W₀ := Module.Finite.span_of_finite ℂ (Finset.finite_toSet _)
  have : Module.Finite ℂ W₁ := Module.Finite.span_of_finite ℂ (Finset.finite_toSet _)
  have : Module.Finite ℂ W_tot := Submodule.finite_sup W₀ W₁
  have hWtot_dim : (Module.finrank ℂ W_tot : ℝ) ≤ 10 / δ + 1 + 480000 / δ ^ 4 := by
    have hW0_dim : (Module.finrank ℂ W₀ : ℝ) ≤ 10 / δ + 1 := by
      have h1 : Module.finrank ℂ W₀ ≤ (insert (zVar n) (S_big.image ℓ)).card :=
        finrank_span_finset_le_card _
      have h2 : (insert (zVar n) (S_big.image ℓ)).card ≤ S_big.card + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
      have h3 : (Module.finrank ℂ W₀ : ℝ) ≤ (S_big.card : ℝ) + 1 := by
        exact_mod_cast h1.trans h2
      linarith
    have hsup : Module.finrank ℂ W_tot ≤ Module.finrank ℂ W₀ + Module.finrank ℂ W₁ := by
      have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq W₀ W₁
      change Module.finrank ℂ W_tot + _ = _ at hsup_eq
      omega
    have hsupR : (Module.finrank ℂ W_tot : ℝ) ≤
        (Module.finrank ℂ W₀ : ℝ) + (Module.finrank ℂ W₁ : ℝ) := by exact_mod_cast hsup
    linarith
  -- Verify SG-degree condition for every `x ∈ 𝒯 \ W_tot` with `δ' = 0.3 * δ`.
  have hdeg_T : ∀ x ∈ 𝒯, x ∉ W_tot → (3 * δ / 10) * (𝒯.card : ℝ) ≤
      (({y : MvPolynomial (Fin (n + 1)) ℂ | y ∈ 𝒯 ∧ y ≠ x ∧
        ∃ w ∈ 𝒯, w ≠ x ∧ w ≠ y ∧ w ∈ Submodule.span ℂ ({x, y} : Set _)}).ncard : ℝ) := by
    intro x hx hxW
    have hx_nez : x ≠ zVar n := fun h =>
      hxW (Submodule.mem_sup_left (Submodule.subset_span
        (Finset.mem_coe.mpr (h ▸ Finset.mem_insert_self _ _))))
    have hx_img := (Finset.mem_insert.mp hx).resolve_left hx_nez
    rcases Finset.mem_image.mp hx_img with ⟨P, hPun, rfl⟩
    have hP_notB'1 : P ∉ ℬ'₁ := fun h1 =>
      hxW (Submodule.mem_sup_right (Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem ℓ h1))))
    have hP2 : P ∈ ℬ₂ := (Finset.mem_union.mp hPun).resolve_left hP_notB'1
    have hPLRF : P ∈ LRF := ((hB2_mem P).mp hP2).1
    have hPLR : P ∈ LRIdealV 𝒬 V := ((hLRF P).mp hPLRF).2
    have hP_notB1 : P ∉ ℬ₁ := ((hB2_mem P).mp hP2).2
    have hP_notBig : P ∉ Big := fun hB => hxW (Submodule.mem_sup_left (hBig_in_W0 P hB))
    have hHR_lt : ((psgNeighbors 𝒬 P ∩ (HRIdealV 𝒬 𝒥 V ∪ HRV 𝒬 𝒥 V)).ncard : ℝ) <
        (δ / 10) * (𝒬.card : ℝ) := by
      by_contra hge; push Not at hge
      exact hP_notB1 ((hB1_mem P).mpr ⟨hPLRF, hge⟩)
    have hLRV_le : ((psgNeighbors 𝒬 P ∩ LRV 𝒬 V).ncard : ℝ) ≤ (δ / 10) * (𝒬.card : ℝ) := by
      by_contra hgt; push Not at hgt
      exact hP_notBig (Finset.mem_filter.mpr ⟨hP2, hgt⟩)
    have hpart_nb : psgNeighbors 𝒬 P ⊆
        (psgNeighbors 𝒬 P ∩ (HRIdealV 𝒬 𝒥 V ∪ HRV 𝒬 𝒥 V)) ∪
        (psgNeighbors 𝒬 P ∩ LRV 𝒬 V) ∪
        (ℬ_rem : Set _) ∪
        (psgNeighbors 𝒬 P ∩ ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set _)) := by
      intro Q hQ
      rcases mem_four_way_partition hcov hQ.1 with h1 | h2 | h3 | h4
      · exact Or.inl (Or.inl (Or.inr ⟨hQ, h1⟩))
      · by_cases hQu : Q ∈ ℬ'₁ ∪ ℬ₂
        · exact Or.inr ⟨hQ, Finset.mem_coe.mpr hQu⟩
        · exact Or.inl (Or.inr (hrem_eq ▸ ⟨h2, by simpa using hQu⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨hQ, Or.inr h3⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨hQ, Or.inl h4⟩))
    have hfin_a : (psgNeighbors 𝒬 P ∩ (HRIdealV 𝒬 𝒥 V ∪ HRV 𝒬 𝒥 V)).Finite :=
      𝒬.finite_toSet.subset fun _ h => h.1.1
    have hfin_b : (psgNeighbors 𝒬 P ∩ LRV 𝒬 V).Finite :=
      𝒬.finite_toSet.subset fun _ h => h.1.1
    have hfin_c : (ℬ_rem : Set (MvPolynomial (Fin n) ℂ)).Finite := ℬ_rem.finite_toSet
    have hfin_d : (psgNeighbors 𝒬 P ∩ ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set _)).Finite :=
      𝒬.finite_toSet.subset fun _ h => h.1.1
    have hnb_le : (psgNeighbors 𝒬 P).ncard ≤
        (psgNeighbors 𝒬 P ∩ (HRIdealV 𝒬 𝒥 V ∪ HRV 𝒬 𝒥 V)).ncard +
        (psgNeighbors 𝒬 P ∩ LRV 𝒬 V).ncard + ℬ_rem.card +
        (psgNeighbors 𝒬 P ∩ ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set _)).ncard := by
      have h1 := Set.ncard_le_ncard hpart_nb (((hfin_a.union hfin_b).union hfin_c).union hfin_d)
      have h2 := Set.ncard_union_le
        ((psgNeighbors 𝒬 P ∩ (HRIdealV 𝒬 𝒥 V ∪ HRV 𝒬 𝒥 V)) ∪ (psgNeighbors 𝒬 P ∩ LRV 𝒬 V) ∪
          (ℬ_rem : Set _))
        (psgNeighbors 𝒬 P ∩ ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set _))
      have h3 := Set.ncard_union_le
        ((psgNeighbors 𝒬 P ∩ (HRIdealV 𝒬 𝒥 V ∪ HRV 𝒬 𝒥 V)) ∪ (psgNeighbors 𝒬 P ∩ LRV 𝒬 V))
        (ℬ_rem : Set _)
      have h4 := Set.ncard_union_le
        (psgNeighbors 𝒬 P ∩ (HRIdealV 𝒬 𝒥 V ∪ HRV 𝒬 𝒥 V))
        (psgNeighbors 𝒬 P ∩ LRV 𝒬 V)
      rw [Set.ncard_coe_finset] at h3
      omega
    let goodT : Set (MvPolynomial (Fin (n + 1)) ℂ) :=
      {y | y ∈ 𝒯 ∧ y ≠ ℓ P ∧
        ∃ w ∈ 𝒯, w ≠ ℓ P ∧ w ≠ y ∧ w ∈ Submodule.span ℂ ({ℓ P, y} : Set _)}
    let badQ : Set (MvPolynomial (Fin n) ℂ) :=
      {Q | Q ∈ psgNeighbors 𝒬 P ∩ ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set _) ∧ ℓ Q ∉ goodT}
    have hbadQ_wit : ∀ Q ∈ badQ, ∃ T ∈ ℬ_rem,
        ℓ T ∈ Submodule.span ℂ ({ℓ P, ℓ Q} : Set _) := by
      intro Q ⟨⟨hQpsg, hQun⟩, hQnot⟩
      have hQun' : Q ∈ ℬ'₁ ∪ ℬ₂ := Finset.mem_coe.mp hQun
      have hQLR : Q ∈ LRIdealV 𝒬 V := hun_LR Q hQun'
      have hQLRF : Q ∈ LRF := (hLRF Q).mpr ⟨hQLR.1, hQLR⟩
      have hℓQ_in : ℓ Q ∈ 𝒯 :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem ℓ hQun')
      have hℓQ_ne : ℓ Q ≠ ℓ P := fun h => hQpsg.2.1 (hℓ_inj hQLRF hPLRF h)
      rcases hQpsg.2.2 with ⟨T, hTm, hTP, hTQ, hTrad⟩
      have hTid : T ∈ idealOf V := by
        have hle : Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) ℂ)) ≤ idealOf V := by
          rw [Ideal.span_le]; rintro _ (rfl | rfl)
          · exact hPLR.2.1
          · exact hQLR.2.1
        have hrad := Ideal.radical_mono hle hTrad
        rwa [(isPrime_idealOf hV).radical] at hrad
      by_cases hTV : T ∈ quadInSubspace V
      · exfalso
        have hzsp := projMap_radical_third_linear_of_lrv hV b αc
          (hℓ_spec P hPLRF).1 (hℓ_spec Q hQLRF).1 (hℓ_spec P hPLRF).2 (hℓ_spec Q hQLRF).2
          hTV (hnot2 T hTm ⟨hTm, hTV⟩) hTrad
        exact hQnot ⟨hℓQ_in, hℓQ_ne, zVar n, Finset.mem_insert_self _ _,
          fun h => hℓ_notZ P hPLRF (h ▸ Submodule.subset_span rfl),
          fun h => hℓ_notZ Q hQLRF (h ▸ Submodule.subset_span rfl), hzsp⟩
      · have hTLR : T ∈ LRIdealV 𝒬 V := ⟨hTm, hTid, hTV⟩
        have hTLRF : T ∈ LRF := (hLRF T).mpr ⟨hTm, hTLR⟩
        rcases projMap_radical_third_linear_of_ideal hV b αc
            (hℓ_spec P hPLRF).1 (hℓ_spec Q hQLRF).1 (hℓ_spec T hTLRF).1
            (hℓ_spec P hPLRF).2 (hℓ_spec Q hQLRF).2 (hℓ_spec T hTLRF).2 hTrad with hzsp | hTsp
        · exfalso
          exact hQnot ⟨hℓQ_in, hℓQ_ne, zVar n, Finset.mem_insert_self _ _,
            fun h => hℓ_notZ P hPLRF (h ▸ Submodule.subset_span rfl),
            fun h => hℓ_notZ Q hQLRF (h ▸ Submodule.subset_span rfl), hzsp⟩
        · by_cases hTun : T ∈ ℬ'₁ ∪ ℬ₂
          · exfalso
            exact hQnot ⟨hℓQ_in, hℓQ_ne, ℓ T,
              Finset.mem_insert_of_mem (Finset.mem_image_of_mem ℓ hTun),
              fun h => hTP (hℓ_inj hTLRF hPLRF h),
              fun h => hTQ (hℓ_inj hTLRF hQLRF h), hTsp⟩
          · have hTrem : T ∈ ℬ_rem := by
              have : T ∈ LRIdealV 𝒬 V \ ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set _) :=
                ⟨hTLR, by simpa using hTun⟩
              rwa [hrem_eq, Finset.mem_coe] at this
            exact ⟨T, hTrem, hTsp⟩
    have hbadQ_wit' : ∀ Q, ∃ T, Q ∈ badQ →
        T ∈ ℬ_rem ∧ ℓ T ∈ Submodule.span ℂ ({ℓ P, ℓ Q} : Set _) := fun Q =>
      if hQ : Q ∈ badQ then let ⟨T, h1, h2⟩ := hbadQ_wit Q hQ; ⟨T, fun _ => ⟨h1, h2⟩⟩
      else ⟨0, fun h => absurd h hQ⟩
    choose g hg using hbadQ_wit'
    have hginj : Set.InjOn g badQ := by
      intro Q₁ hQ₁ Q₂ hQ₂ heq
      by_contra h12
      have h1 := hg Q₁ hQ₁
      have h2 := hg Q₂ hQ₂
      have hTLRF : g Q₁ ∈ LRF :=
        (hLRF (g Q₁)).mpr ⟨(hB1_LR (g Q₁) (hrem_sub h1.1)).1, hB1_LR (g Q₁) (hrem_sub h1.1)⟩
      have hQ₁un : Q₁ ∈ ℬ'₁ ∪ ℬ₂ := Finset.mem_coe.mp hQ₁.1.2
      have hQ₂un : Q₂ ∈ ℬ'₁ ∪ ℬ₂ := Finset.mem_coe.mp hQ₂.1.2
      have hQ₁LRF : Q₁ ∈ LRF := (hLRF Q₁).mpr ⟨(hun_LR Q₁ hQ₁un).1, hun_LR Q₁ hQ₁un⟩
      have hQ₂LRF : Q₂ ∈ LRF := (hLRF Q₂).mpr ⟨(hun_LR Q₂ hQ₂un).1, hun_LR Q₂ hQ₂un⟩
      have hTP : g Q₁ ≠ P := fun h => hP_notB1 (hrem_sub (h ▸ h1.1))
      have hQ₂_sp : ℓ Q₂ ∈ Submodule.span ℂ ({ℓ P, ℓ (g Q₁)} : Set _) :=
        mem_span_pair_swap (hℓ_li_pair P hPLRF (g Q₁) hTLRF hTP.symm) (heq ▸ h2.2)
      have hle : Submodule.span ℂ ({ℓ P, ℓ (g Q₁)} : Set _) ≤
          Submodule.span ℂ ({ℓ P, ℓ Q₁} : Set _) := by
        rw [Submodule.span_le]; rintro _ (rfl | rfl)
        · exact Submodule.subset_span (Set.mem_insert _ _)
        · exact h1.2
      exact hQ₁.2 ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem ℓ hQ₁un),
        fun h => hQ₁.1.1.2.1 (hℓ_inj hQ₁LRF hPLRF h),
        ℓ Q₂, Finset.mem_insert_of_mem (Finset.mem_image_of_mem ℓ hQ₂un),
        fun h => hQ₂.1.1.2.1 (hℓ_inj hQ₂LRF hPLRF h),
        fun h => h12 (hℓ_inj hQ₁LRF hQ₂LRF h.symm), hle hQ₂_sp⟩
    have hbad_le : badQ.ncard ≤ ℬ_rem.card := by
      rw [← Set.ncard_coe_finset]
      exact ncard_le_ncard_of_injOn (hfin_d.subset fun _ h => h.1) ℬ_rem.finite_toSet
        (fun Q hQ => Finset.mem_coe.mpr (hg Q hQ).1) hginj
    have hgood_ge : (psgNeighbors 𝒬 P ∩ ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set _)).ncard ≤
        badQ.ncard + goodT.ncard := by
      let goodQ := {Q | Q ∈ psgNeighbors 𝒬 P ∩ ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set _) ∧ ℓ Q ∈ goodT}
      have hsub_bg : psgNeighbors 𝒬 P ∩ ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set _) ⊆ badQ ∪ goodQ := by
        intro Q hQ; by_cases h : ℓ Q ∈ goodT
        · exact Or.inr ⟨hQ, h⟩
        · exact Or.inl ⟨hQ, h⟩
      have hfin_bq : badQ.Finite := hfin_d.subset fun _ h => h.1
      have hfin_gq : goodQ.Finite := hfin_d.subset fun _ h => h.1
      have hgq_le : goodQ.ncard ≤ goodT.ncard := by
        have hinj_gq : Set.InjOn ℓ goodQ := fun Q₁ h1 Q₂ h2 heq =>
          hℓ_inj ((hLRF Q₁).mpr ⟨(hun_LR Q₁ (Finset.mem_coe.mp h1.1.2)).1,
              hun_LR Q₁ (Finset.mem_coe.mp h1.1.2)⟩)
            ((hLRF Q₂).mpr ⟨(hun_LR Q₂ (Finset.mem_coe.mp h2.1.2)).1,
              hun_LR Q₂ (Finset.mem_coe.mp h2.1.2)⟩) heq
        exact ncard_le_ncard_of_injOn hfin_gq (𝒯.finite_toSet.subset fun _ h => h.1)
          (fun Q hQ => hQ.2) hinj_gq
      exact ((Set.ncard_le_ncard hsub_bg (hfin_bq.union hfin_gq)).trans
        (Set.ncard_union_le _ _)).trans (Nat.add_le_add_left hgq_le _)
    have hdegP : δ * (𝒬.card : ℝ) ≤ ((psgNeighbors 𝒬 P).ncard : ℝ) := h𝒬.2.2 P hPLR.1
    have hTcard_le : (𝒯.card : ℝ) ≤ 2 * (𝒬.card : ℝ) := by
      have h1 : 𝒯.card ≤ (ℬ'₁ ∪ ℬ₂).card + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
      have h2 : (ℬ'₁ ∪ ℬ₂).card ≤ 𝒬.card := Finset.card_le_card fun Q hQ => (hun_LR Q hQ).1
      have hQpos : 1 ≤ 𝒬.card := Finset.card_pos.mpr ⟨P, hPLR.1⟩
      have h3 : 𝒯.card ≤ 2 * 𝒬.card := by omega
      exact_mod_cast h3
    have hnb_R : ((psgNeighbors 𝒬 P).ncard : ℝ) ≤
        ((psgNeighbors 𝒬 P ∩ (HRIdealV 𝒬 𝒥 V ∪ HRV 𝒬 𝒥 V)).ncard : ℝ) +
        ((psgNeighbors 𝒬 P ∩ LRV 𝒬 V).ncard : ℝ) + (ℬ_rem.card : ℝ) +
        ((psgNeighbors 𝒬 P ∩ ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set _)).ncard : ℝ) := by
      exact_mod_cast hnb_le
    have hgood_R : ((psgNeighbors 𝒬 P ∩ ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set _)).ncard : ℝ) ≤
        (badQ.ncard : ℝ) + (goodT.ncard : ℝ) := by exact_mod_cast hgood_ge
    have hbad_R : (badQ.ncard : ℝ) ≤ (ℬ_rem.card : ℝ) := by exact_mod_cast hbad_le
    have hgood_6 : (6 * δ / 10) * (𝒬.card : ℝ) ≤ (goodT.ncard : ℝ) := by linarith
    have hδ3 : (0 : ℝ) ≤ 3 * δ / 10 := by positivity
    calc (3 * δ / 10) * (𝒯.card : ℝ)
        ≤ (3 * δ / 10) * (2 * (𝒬.card : ℝ)) := mul_le_mul_of_nonneg_left hTcard_le hδ3
      _ = (6 * δ / 10) * (𝒬.card : ℝ) := by ring
      _ ≤ (goodT.ncard : ℝ) := hgood_6
  have hT_dim := robust_sg_mod_subspace W_tot 𝒯 (by positivity : 0 < 3 * δ / 10)
    (by linarith : 3 * δ / 10 ≤ 1) hT_pw hdeg_T
  have hms_le : minSpaceSet (Φ '' ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set (MvPolynomial (Fin n) ℂ))) ≤
      Submodule.span ℂ (𝒯 : Set (MvPolynomial (Fin (n + 1)) ℂ)) := by
    refine iSup₂_le ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have hQ' : Q ∈ ℬ'₁ ∪ ℬ₂ := Finset.mem_coe.mp hQ
    have hQLRF : Q ∈ LRF := (hLRF Q).mpr ⟨(hun_LR Q hQ').1, hun_LR Q hQ'⟩
    rw [(hℓ_spec Q hQLRF).2]
    refine (minSpace_mul_le (zVar_mem_linearForms n) (hℓ_spec Q hQLRF).1).trans ?_
    rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    · exact Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ℓ hQ')))
  have : Module.Finite ℂ (Submodule.span ℂ (𝒯 : Set (MvPolynomial (Fin (n + 1)) ℂ))) :=
    Module.Finite.span_of_finite ℂ 𝒯.finite_toSet
  have hfin_le : (Module.finrank ℂ (minSpaceSet (Φ '' ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set _))) : ℝ) ≤
      (Module.finrank ℂ (Submodule.span ℂ (𝒯 : Set (MvPolynomial (Fin (n + 1)) ℂ))) : ℝ) := by
    exact_mod_cast Submodule.finrank_mono hms_le
  have hδ_le1 : 1 ≤ 1 / δ ^ 4 := by
    rw [le_div_iff₀ (pow_pos hδ0 4), one_mul]
    exact pow_le_one₀ (le_of_lt hδ0) hδ1
  have hδ_le_inv : 1 / δ ≤ 1 / δ ^ 4 := by
    rw [div_le_div_iff₀ hδ0 (pow_pos hδ0 4), one_mul, one_mul]
    have h3 : δ ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hδ0) hδ1
    nlinarith [pow_succ δ 3]
  have h25 : 25 / (3 * δ / 10) = (250 / 3) * (1 / δ) := by field_simp; ring
  have hbd_real : (Module.finrank ℂ (minSpaceSet (Φ '' ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set _))) : ℝ) ≤
      480100 / δ ^ 4 := by
    have h10 : 10 / δ = 10 * (1 / δ) := by ring
    have h48 : 480000 / δ ^ 4 = 480000 * (1 / δ ^ 4) := by ring
    have h481 : 480100 / δ ^ 4 = 480100 * (1 / δ ^ 4) := by ring
    nlinarith
  exact Nat.le_floor hbd_real

/-! ### Claims 5.11–5.12 (`cla:decreaseCideal` and `cla:B2`): covering `LRIdealV` -/

/-- Claims 5.11–5.12 (`cla:decreaseCideal` and `cla:B2`): given `(V, 𝒥)` covering `𝒬` with
rank-distance `> 2`, there exist subsets `ℬ'₁, ℬ₂ ⊆ 𝒬` inside `LRIdealV 𝒬 V` and a linear
subspace `V' ≥ V` of dimension at most `(480100 / δ⁴ + 2) * dim(V)` such that:
1. every `Q ∈ ℬ'₁ ∪ ℬ₂` lies in `quadInSubspace V'`;
2. the remaining set `ℬ_rem := LRIdealV 𝒬 V \ (ℬ'₁ ∪ ℬ₂)` has size at most `(δ / 10) * |𝒬|`;
3. every `Q ∈ ℬ_rem` has at least `(δ / 10) * |𝒬|` PSG neighbors in `HRIdealV ∪ HRV`. -/
theorem claim_decrease_C_ideal {n : ℕ} {𝒬 𝒥 : Finset (MvPolynomial (Fin n) ℂ)}
    {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hV : V ≤ LinearForms n) (h𝒬 : IsDeltaPSGConfig 𝒬 δ)
    (hcov : ∀ Q ∈ 𝒬, Q ∈ Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ)) ⊔
      (idealOf V).restrictScalars ℂ)
    (hrank : ∀ R ∈ Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ)), R ≠ 0 →
      2 < sRank (restrictPerp V hV R)) :
    ∃ (ℬ'₁ ℬ₂ : Finset (MvPolynomial (Fin n) ℂ))
      (V' : Submodule ℂ (MvPolynomial (Fin n) ℂ)),
      (∀ Q ∈ ℬ'₁ ∪ ℬ₂, Q ∈ LRIdealV 𝒬 V) ∧
      V ≤ V' ∧ V' ≤ LinearForms n ∧
      (Module.finrank ℂ V' : ℝ) ≤ (480100 / δ ^ 4 + 2) * (Module.finrank ℂ V : ℝ) ∧
      (∀ Q ∈ ℬ'₁ ∪ ℬ₂, Q ∈ quadInSubspace V') ∧
      ((LRIdealV 𝒬 V \ ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set _)).ncard : ℝ) ≤ (δ / 10) * (𝒬.card : ℝ) ∧
      (∀ Q ∈ LRIdealV 𝒬 V \ ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set _),
        (δ / 10) * (𝒬.card : ℝ) ≤
          ((psgNeighbors 𝒬 Q ∩ (HRIdealV 𝒬 𝒥 V ∪ HRV 𝒬 𝒥 V)).ncard : ℝ)) := by
  classical
  have := finiteDimensional_linearForms n
  have := finiteDimensional_of_le_linearForms hV
  let Δ := Module.finrank ℂ V
  by_cases hΔ0 : Δ = 0
  · -- If `V = ⊥`, then `idealOf V = ⊥`, so `LRIdealV 𝒬 V = ∅`!
    have hVbot : V = ⊥ := Submodule.finrank_eq_zero.mp hΔ0
    have hLR_emp : LRIdealV 𝒬 V = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun Q hQ =>
        (h𝒬.1 Q hQ.1).2.ne_zero (Ideal.mem_bot.mp (idealOf_bot (n := n) ▸ hVbot ▸ hQ.2.1))
    refine ⟨∅, ∅, V, by simp, le_rfl, hV, ?_, by simp, ?_, by simp [hLR_emp]⟩
    · rw [show Module.finrank ℂ V = 0 from hΔ0, Nat.cast_zero, mul_zero]
    · simp only [hLR_emp, Set.empty_sdiff, Set.ncard_empty, Nat.cast_zero]; positivity
  have hΔpos : 0 < Δ := Nat.pos_of_ne_zero hΔ0
  let LRF : Finset (MvPolynomial (Fin n) ℂ) := 𝒬.filter fun Q => Q ∈ LRIdealV 𝒬 V
  let ℬ₁ : Finset (MvPolynomial (Fin n) ℂ) := LRF.filter fun Q =>
    (δ / 10) * (𝒬.card : ℝ) ≤ ((psgNeighbors 𝒬 Q ∩ (HRIdealV 𝒬 𝒥 V ∪ HRV 𝒬 𝒥 V)).ncard : ℝ)
  let ℬ₂ : Finset (MvPolynomial (Fin n) ℂ) := LRF.filter fun Q => Q ∉ ℬ₁
  have hB1_LR : ∀ Q ∈ ℬ₁, Q ∈ LRIdealV 𝒬 V := fun Q hQ =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).2
  have hB1_deg : ∀ Q ∈ ℬ₁, (δ / 10) * (𝒬.card : ℝ) ≤
      ((psgNeighbors 𝒬 Q ∩ (HRIdealV 𝒬 𝒥 V ∪ HRV 𝒬 𝒥 V)).ncard : ℝ) := fun Q hQ =>
    (Finset.mem_filter.mp hQ).2
  obtain ⟨ℬ'₁, hB'1_sub, hB1_rem_card, hB'1_dim⟩ :=
    bipartite_extract_B1 hδ0 hδ1 hV h𝒬 hrank ℬ₁ hB1_LR hB1_deg
  let ℬ_rem : Finset (MvPolynomial (Fin n) ℂ) := ℬ₁ \ ℬ'₁
  have hrem_eq : LRIdealV 𝒬 V \ ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set _) = (ℬ_rem : Set _) := by
    ext Q
    simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_union, ℬ_rem, Finset.mem_sdiff]
    constructor
    · rintro ⟨hLR, hnot⟩
      by_cases h1 : Q ∈ ℬ₁
      · exact ⟨h1, fun h => hnot (Or.inl h)⟩
      · exact absurd (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hLR.1, hLR⟩, h1⟩)) hnot
    · rintro ⟨h1, hnot'⟩
      refine ⟨hB1_LR Q h1, ?_⟩
      rintro (h | h)
      · exact hnot' h
      · exact (Finset.mem_filter.mp h).2 h1
  have hrem_card : ((LRIdealV 𝒬 V \ ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set _)).ncard : ℝ) ≤
      (δ / 10) * (𝒬.card : ℝ) := by
    rw [hrem_eq, Set.ncard_coe_finset]; exact hB1_rem_card
  have hrem_deg : ∀ Q ∈ LRIdealV 𝒬 V \ ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set _),
      (δ / 10) * (𝒬.card : ℝ) ≤
        ((psgNeighbors 𝒬 Q ∩ (HRIdealV 𝒬 𝒥 V ∪ HRV 𝒬 𝒥 V)).ncard : ℝ) := by
    intro Q hQ; rw [hrem_eq, Finset.mem_coe] at hQ
    exact hB1_deg Q (Finset.sdiff_subset hQ)
  have hun_LR : ∀ Q ∈ ℬ'₁ ∪ ℬ₂, Q ∈ LRIdealV 𝒬 V := by
    intro Q hQ
    rcases Finset.mem_union.mp hQ with h1 | h2
    · exact hB1_LR Q (hB'1_sub h1)
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
  -- If `ℬ'₁ ∪ ℬ₂` is empty, return `V' = V`.
  by_cases hun_emp : (ℬ'₁ ∪ ℬ₂) = ∅
  · refine ⟨ℬ'₁, ℬ₂, V, hun_LR, le_rfl, hV, ?_, by simp [hun_emp], hrem_card, hrem_deg⟩
    have hge1 : (1 : ℝ) ≤ 480100 / δ ^ 4 + 2 := by
      have : (0 : ℝ) ≤ 480100 / δ ^ 4 := by positivity
      linarith
    have hnn : (0 : ℝ) ≤ (Module.finrank ℂ V : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hQ3 : 3 ≤ 𝒬.card := by
    obtain ⟨Q₀, hQ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hun_emp
    have hQ₀m : Q₀ ∈ 𝒬 := (hun_LR Q₀ hQ₀).1
    have hQpos : (0 : ℝ) < (𝒬.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨Q₀, hQ₀m⟩
    have hdeg := h𝒬.2.2 Q₀ hQ₀m
    have hnc : 0 < (psgNeighbors 𝒬 Q₀).ncard := by
      have : (0 : ℝ) < ((psgNeighbors 𝒬 Q₀).ncard : ℝ) := lt_of_lt_of_le (mul_pos hδ0 hQpos) hdeg
      exact_mod_cast this
    obtain ⟨Q₁, hQ₁m, hQ₁ne, T, hTm, hTP, hTQ, _⟩ := (Set.ncard_pos
      (s := psgNeighbors 𝒬 Q₀) (𝒬.finite_toSet.subset fun _ h => h.1)).mp hnc
    have hsub3 : ({Q₀, Q₁, T} : Finset _) ⊆ 𝒬 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard3 : ({Q₀, Q₁, T} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hTQ.symm]
      simp [hQ₁ne.symm, hTP.symm]
    exact hcard3 ▸ Finset.card_le_card hsub3
  -- Build basis `b` of `V` and measure-zero bad set `Bad ⊆ ℝ^Δ`.
  let b : Module.Basis (Fin Δ) ℂ V := Module.finBasisOfFinrankEq ℂ V rfl
  let Bad1 : Set (Fin Δ → ℝ) := ⋃ P ∈ (LRF : Set (MvPolynomial (Fin n) ℂ)),
    {α : Fin Δ → ℝ | projMap V hV b (fun k => (α k : ℂ)) P ∈
      polySubalg (Submodule.span ℂ ({zVar n} : Set (MvPolynomial (Fin (n + 1)) ℂ)))}
  let Bad2 : Set (Fin Δ → ℝ) :=
    ⋃ Q ∈ ((𝒬.filter fun Q => Q ∈ LRV 𝒬 V : Finset (MvPolynomial (Fin n) ℂ)) :
      Set (MvPolynomial (Fin n) ℂ)),
    {α : Fin Δ → ℝ | projMap V hV b (fun k => (α k : ℂ)) Q = 0}
  let Bad3 : Set (Fin Δ → ℝ) :=
    ⋃ p ∈ (((LRF ×ˢ LRF).filter fun p => p.1 ≠ p.2 :
      Finset (MvPolynomial (Fin n) ℂ × MvPolynomial (Fin n) ℂ)) :
      Set (MvPolynomial (Fin n) ℂ × MvPolynomial (Fin n) ℂ)),
    {α : Fin Δ → ℝ | ¬ LinearIndependent ℂ
      ![projMap V hV b (fun k => (α k : ℂ)) p.1, projMap V hV b (fun k => (α k : ℂ)) p.2]}
  have hBad1 : volume Bad1 = 0 := by
    refine (MeasureTheory.measure_biUnion_null_iff LRF.countable_toSet).mpr fun P hP => ?_
    have hPLR := (Finset.mem_filter.mp (Finset.mem_coe.mp hP)).2
    have hPnot : ¬ minSpace P ≤ V := by
      rw [← mem_quadInSubspace_iff_minSpace_le hV (h𝒬.1 P hPLR.1).1]
      exact hPLR.2.2
    exact volume_projMap_mem_polySubalg_zVar hV b (h𝒬.1 P hPLR.1).1 hPnot
  have hBad2 : volume Bad2 = 0 := by
    refine (MeasureTheory.measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun Q hQ => ?_
    exact volume_projMap_eq_zero hV b
      (h𝒬.1 Q (Finset.mem_filter.mp (Finset.mem_coe.mp hQ)).1).2.ne_zero
  have hBad3 : volume Bad3 = 0 := by
    refine (MeasureTheory.measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun p hp => ?_
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp) with ⟨hprod, hne⟩
    rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    have hn1 : ¬ minSpace p.1 ≤ V := by
      rw [← mem_quadInSubspace_iff_minSpace_le hV (h𝒬.1 p.1 h1.1).1]; exact h1.2.2
    have hn2 : ¬ minSpace p.2 ≤ V := by
      rw [← mem_quadInSubspace_iff_minSpace_le hV (h𝒬.1 p.2 h2.1).1]; exact h2.2.2
    exact projMap_linearIndependent_ae hV b (h𝒬.1 p.1 h1.1).1 (h𝒬.1 p.2 h2.1).1
      (h𝒬.1 p.1 h1.1).2 (h𝒬.1 p.2 h2.1).2 (h𝒬.2.1.2 p.1 h1.1 p.2 h2.1 hne) hn1 hn2
  have hBad : volume (Bad1 ∪ Bad2 ∪ Bad3) = 0 :=
    measure_union_null (measure_union_null hBad1 hBad2) hBad3
  obtain ⟨α, _, hα_good, hα_li⟩ := exists_linIndep_unitCube_avoiding hBad
  let σ : ℕ := Nat.floor (480100 / δ ^ 4)
  have hσ_bd : ∀ t : Fin Δ,
      Module.finrank ℂ (minSpaceSet (projMap V hV b (fun k => (α t k : ℂ)) ''
        ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set (MvPolynomial (Fin n) ℂ)))) ≤ σ := fun t =>
    projMap_minSpaceSet_finrank_le hδ0 hδ1 hV h𝒬 hcov b (fun k => (α t k : ℂ))
      LRF ℬ₁ ℬ'₁ ℬ₂ ℬ_rem
      (fun Q => Finset.mem_filter) hB1_LR (fun Q => Finset.mem_filter) (fun Q => Finset.mem_filter)
      hB'1_sub hB1_rem_card hB'1_dim Finset.sdiff_subset hrem_eq hun_LR hQ3
      (fun P hP hmem => hα_good t (Or.inl (Or.inl
        (Set.mem_iUnion₂.mpr ⟨P, Finset.mem_coe.mpr hP, hmem⟩))))
      (fun Q hQm hQLRV h0 => hα_good t (Or.inl (Or.inr
        (Set.mem_iUnion₂.mpr ⟨Q, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hQm, hQLRV⟩), h0⟩))))
      (fun P hP Q hQ hne => by
        by_contra hdep
        have hp : (P, Q) ∈ (LRF ×ˢ LRF).filter fun p => p.1 ≠ p.2 :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hP, hQ⟩, hne⟩
        exact hα_good t (Or.inr (Set.mem_iUnion₂.mpr ⟨(P, Q), Finset.mem_coe.mpr hp, hdep⟩)))
  -- Apply Claim 2.19 (`finrank_minSpaceSet_le_of_projMap`)!
  have hun_quad : ∀ Q ∈ ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set (MvPolynomial (Fin n) ℂ)),
      Q.IsHomogeneous 2 := fun Q hQ => (h𝒬.1 Q (hun_LR Q (Finset.mem_coe.mp hQ)).1).1
  have hms_bd := finrank_minSpaceSet_le_of_projMap hV b hΔpos hun_quad
    (fun t k => (α t k : ℂ)) hα_li σ hσ_bd
  let V' : Submodule ℂ (MvPolynomial (Fin n) ℂ) :=
    V ⊔ minSpaceSet ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set (MvPolynomial (Fin n) ℂ))
  have hV'_le : V' ≤ LinearForms n := sup_le hV (minSpaceSet_le_linearForms hun_quad)
  have hV'_dim : (Module.finrank ℂ V' : ℝ) ≤
      (480100 / δ ^ 4 + 2) * (Module.finrank ℂ V : ℝ) := by
    let S_un : Set (MvPolynomial (Fin n) ℂ) :=
      ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set (MvPolynomial (Fin n) ℂ))
    have := finiteDimensional_of_le_linearForms (minSpaceSet_le_linearForms hun_quad)
    have hsup : Module.finrank ℂ V' ≤
        Module.finrank ℂ V + Module.finrank ℂ (minSpaceSet S_un) := by
      have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq V (minSpaceSet S_un)
      change Module.finrank ℂ V' + _ = _ at hsup_eq
      omega
    have hσ_le : (σ : ℝ) ≤ 480100 / δ ^ 4 := Nat.floor_le (by positivity)
    have hms_R : (Module.finrank ℂ (minSpaceSet S_un) : ℝ) ≤
        ((σ : ℝ) + 1) * (Module.finrank ℂ V : ℝ) := by exact_mod_cast hms_bd
    have hsup_R : (Module.finrank ℂ V' : ℝ) ≤ (Module.finrank ℂ V : ℝ) +
        (Module.finrank ℂ (minSpaceSet S_un) : ℝ) := by
      exact_mod_cast hsup
    have hnn : (0 : ℝ) ≤ (Module.finrank ℂ V : ℝ) := Nat.cast_nonneg _
    nlinarith
  refine ⟨ℬ'₁, ℬ₂, V', hun_LR, le_sup_left, hV'_le, hV'_dim, ?_, hrem_card, hrem_deg⟩
  intro Q hQ
  rw [mem_quadInSubspace_iff_minSpace_le hV'_le (h𝒬.1 Q (hun_LR Q hQ).1).1]
  exact le_sup_of_le_right (le_iSup₂
    (f := fun P (_ : P ∈ ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set (MvPolynomial (Fin n) ℂ))) => minSpace P)
    Q (Finset.mem_coe.mpr hQ))

end Papers.arxiv_2202_04932

end
