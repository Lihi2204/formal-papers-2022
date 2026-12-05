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

public import Papers.arxiv_2202_04932.StructureStrong
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Uniqueness of Radical Thirds and Strengthened Structure Corollary

This module completes Section 4 of Peleg–Shpilka (`arXiv:2202.04932`), proving Corollary 4.3
(`cor:unique-T`) together with its subspace-generalized form, the repaired Corollary 4.4
(`cor:case-3-strong`), and the compiling counterexample showing that irreducibility is necessary
in the literal statement of Corollary 4.4.

## Main results

* `Papers.arxiv_2202_04932.unique_radical_third_of_subspace`: subspace-generalized uniqueness
  and non-containment of radical thirds.
* `Papers.arxiv_2202_04932.unique_radical_third`: Corollary `cor:unique-T`.
* `Papers.arxiv_2202_04932.shpilka_structure_theorem_strong`: repaired Corollary
  `cor:case-3-strong`.
* `Papers.arxiv_2202_04932.case_3_strong_counterexample_reducible`: compiling counterexample
  for Corollary `cor:case-3-strong` without irreducibility.
-/

public section

namespace Papers.arxiv_2202_04932

open Finset MvPolynomial

/-- Scaling an irreducible multivariate polynomial by a nonzero complex scalar preserves
irreducibility. -/
lemma irreducible_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) {Q : MvPolynomial (Fin n) ℂ}
    (hQ : Irreducible Q) : Irreducible (c • Q) := by
  have hu : IsUnit (C c : MvPolynomial (Fin n) ℂ) := isUnit_mvPoly_iff.mpr ⟨c, hc, rfl⟩
  rw [← C_mul']
  have hassoc : Associated Q (C c * Q) := ⟨hu.unit, mul_comm Q (C c)⟩
  exact hassoc.irreducible_iff.mp hQ

/-- Every homogeneous quadratic in `quadInSubspace V` lies in `idealOf V`. -/
lemma quadInSubspace_le_idealOf {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ∈ quadInSubspace V) :
    Q ∈ idealOf V := by
  have hQ2 : Q.IsHomogeneous 2 := hQ.2
  have hMS : minSpace Q ≤ V := (mem_quadInSubspace_iff_minSpace_le hV hQ2).mp hQ
  have h2Q : (2 : ℂ) • Q = ∑ i : Fin n, X i * pderiv i Q := by
    have heul := hQ2.sum_X_mul_pderiv
    rw [← Nat.cast_smul_eq_nsmul ℂ 2 Q, Nat.cast_ofNat] at heul
    exact heul.symm
  have h2mem : (2 : ℂ) • Q ∈ idealOf V := by
    rw [h2Q]
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ (X i) ?_
    exact Ideal.subset_span (hMS (Submodule.subset_span ⟨i, rfl⟩))
  have hmul := Ideal.mul_mem_left (idealOf V) (C ((2 : ℂ)⁻¹)) h2mem
  rw [C_mul', smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at hmul
  exact hmul

/-! ### Corollary 4.3 (`cor:unique-T`): uniqueness and non-containment of radical thirds -/

/-- Subspace-generalized version of Corollary 4.3 (`cor:unique-T`), used both for `cor:unique-T`
itself (`V = minSpace Q ⊔ minSpace Q'`) and for Section 5 (`cla:C-unique` / `cla:J-unique`):
if `Q, Q' ∈ quadInSubspace V`, `P ∈ idealOf V` with `¬ minSpace P ≤ V`, `P, Q, Q'` are
irreducible and pairwise linearly independent, and `T` is a quadratic linearly independent of
`P, Q, Q'` with `T ∈ √⟨P, Q⟩`, then:
1. `¬ minSpace T ≤ V`, and
2. `T ∉ √⟨P, Q'⟩`. -/
theorem unique_radical_third_of_subspace {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) {P Q Q' T : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous 2) (hQ : Q.IsHomogeneous 2) (hQ' : Q'.IsHomogeneous 2)
    (hT : T.IsHomogeneous 2)
    (hP_irr : Irreducible P) (hQ_irr : Irreducible Q) (hQ'_irr : Irreducible Q')
    (hQ_inV : minSpace Q ≤ V) (hQ'_inV : minSpace Q' ≤ V)
    (hP_idV : P ∈ idealOf V) (hP_notV : ¬ minSpace P ≤ V)
    (hQQ'_li : LinearIndependent ℂ ![Q, Q'])
    (hTP_li : LinearIndependent ℂ ![T, P]) (hTQ_li : LinearIndependent ℂ ![T, Q])
    (hTrad : T ∈ (Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) ℂ))).radical) :
    (¬ minSpace T ≤ V) ∧
      T ∉ (Ideal.span ({P, Q'} : Set (MvPolynomial (Fin n) ℂ))).radical := by
  -- Helper: `(P, R)` cannot satisfy `StructureCaseII` for any irreducible `R` with `minSpace R ≤
  -- V`.
  have hnot_case2 : ∀ {R : MvPolynomial (Fin n) ℂ}, R.IsHomogeneous 2 → Irreducible R →
      minSpace R ≤ V → ¬ StructureCaseII P R := by
    intro R hR hR_irr hRV ⟨α, β, hne, ℓ, hℓ, heq⟩
    have hR_idV : R ∈ idealOf V :=
      quadInSubspace_le_idealOf hV ((mem_quadInSubspace_iff_minSpace_le hV hR).mpr hRV)
    have hℓ2_id : ℓ ^ 2 ∈ idealOf V := by
      rw [← heq]
      exact Ideal.add_mem _
        (by rw [← C_mul']; exact Ideal.mul_mem_left _ (C α) hP_idV)
        (by rw [← C_mul']; exact Ideal.mul_mem_left _ (C β) hR_idV)
    have hℓ_V : ℓ ∈ V :=
      mem_of_mem_idealOf_of_linear hV hℓ ((isPrime_idealOf hV).mem_of_pow_mem 2 hℓ2_id)
    have hα0 : α ≠ 0 := by
      intro h0
      have hβ0 : β ≠ 0 := hne.resolve_left (not_not.mpr h0)
      rw [h0, zero_smul, zero_add] at heq
      have hR_eq : R = (β⁻¹ • ℓ) * ℓ := by
        rw [smul_mul_assoc, ← sq, ← heq, smul_smul, inv_mul_cancel₀ hβ0, one_smul]
      have hsr : sRank R ≤ 1 := by
        rw [hR_eq]; exact sRank_mul_le_one (Submodule.smul_mem _ _ hℓ) hℓ
      have h2 := (irreducible_iff_two_le_sRank hR).mp hR_irr
      omega
    apply hP_notV
    have hP_eq : P = α⁻¹ • ℓ ^ 2 + (-(α⁻¹ * β)) • R := by
      have h1 : α • P = ℓ ^ 2 + (-β) • R := by
        simp only [Algebra.smul_def, map_neg] at heq ⊢; linear_combination heq
      have h2 := congrArg (α⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hα0, one_smul, smul_add, smul_smul] at h2
      simpa [neg_mul] using h2
    rw [hP_eq]
    refine (minSpace_add_le _ _).trans (sup_le ?_ ?_)
    · refine (minSpace_smul (inv_ne_zero hα0) (ℓ ^ 2)).le.trans ?_
      rw [sq]
      exact (minSpace_mul_le hℓ hℓ).trans
        (by rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> exact hℓ_V)
    · by_cases hβ0 : -(α⁻¹ * β) = 0
      · rw [hβ0, zero_smul, minSpace_zero]; exact bot_le
      · exact (minSpace_smul hβ0 R).le.trans hRV
  -- Helper: if `T ∈ √⟨P, R⟩` with `T ≁ R` and `R` irreducible with `minSpace R ≤ V`, then `¬
  -- minSpace T ≤ V`.
  have hT_notV : ¬ minSpace T ≤ V := by
    intro hTV
    rcases shpilka_structure_theorem hP hQ hT hTrad with h1 | h2 | h3
    · rcases Submodule.mem_span_pair.mp h1 with ⟨α, β, hαβ⟩
      have hα0 : α ≠ 0 := by
        intro h0
        rw [h0, zero_smul, zero_add] at hαβ
        have := (Fintype.linearIndependent_iff.mp hTQ_li) ![1, -β] (by
          simp [Fin.sum_univ_two, ← hαβ]) 0
        simp at this
      apply hP_notV
      have hP_eq : P = α⁻¹ • T + (-(α⁻¹ * β)) • Q := by
        have h1' : α • P = T + (-β) • Q := by
          simp only [Algebra.smul_def, map_neg] at hαβ ⊢; linear_combination hαβ
        have h2' := congrArg (α⁻¹ • ·) h1'
        rw [smul_smul, inv_mul_cancel₀ hα0, one_smul, smul_add, smul_smul] at h2'
        simpa [neg_mul] using h2'
      rw [hP_eq]
      refine (minSpace_add_le _ _).trans (sup_le ?_ ?_)
      · exact (minSpace_smul (inv_ne_zero hα0) T).le.trans hTV
      · by_cases hβ0 : -(α⁻¹ * β) = 0
        · rw [hβ0, zero_smul, minSpace_zero]; exact bot_le
        · exact (minSpace_smul hβ0 Q).le.trans hQ_inV
    · exact hnot_case2 hQ hQ_irr hQ_inV h2
    · rcases h3 with ⟨v₁, hv₁, v₂, hv₂, hP_id, hQ_id, hT_id⟩
      by_cases h1 : StructureCaseI P Q T
      · rcases Submodule.mem_span_pair.mp h1 with ⟨α, β, hαβ⟩
        have hα0 : α ≠ 0 := by
          intro h0
          rw [h0, zero_smul, zero_add] at hαβ
          have := (Fintype.linearIndependent_iff.mp hTQ_li) ![1, -β] (by
            simp [Fin.sum_univ_two, ← hαβ]) 0
          simp at this
        apply hP_notV
        have hP_eq : P = α⁻¹ • T + (-(α⁻¹ * β)) • Q := by
          have h1' : α • P = T + (-β) • Q := by
            simp only [Algebra.smul_def, map_neg] at hαβ ⊢; linear_combination hαβ
          have h2' := congrArg (α⁻¹ • ·) h1'
          rw [smul_smul, inv_mul_cancel₀ hα0, one_smul, smul_add, smul_smul] at h2'
          simpa [neg_mul] using h2'
        rw [hP_eq]
        refine (minSpace_add_le _ _).trans (sup_le ?_ ?_)
        · exact (minSpace_smul (inv_ne_zero hα0) T).le.trans hTV
        · by_cases hβ0 : -(α⁻¹ * β) = 0
          · rw [hβ0, zero_smul, minSpace_zero]; exact bot_le
          · exact (minSpace_smul hβ0 Q).le.trans hQ_inV
      · have hMS : ¬ minSpace P ≤ minSpace Q := fun h => hP_notV (h.trans hQ_inV)
        obtain ⟨v₁', v₂', ℓ, u, cQ, cT, α, β, hv₁', hv₂', hℓ, hu, hcQ0, hcT0, hP_eq, hQ_eq,
          hT_eq⟩ :=
          structure_case_iii_strong hP hQ hT hP_irr hQ_irr hTrad h1 hv₁ hv₂ hP_id hQ_id hT_id hMS
        have hv₁'_lin : v₁' ∈ LinearForms n := by
          rcases Submodule.mem_span_pair.mp hv₁' with ⟨a, b, rfl⟩
          exact add_mem (Submodule.smul_mem _ _ hv₁) (Submodule.smul_mem _ _ hv₂)
        have hv₂'_lin : v₂' ∈ LinearForms n := by
          rcases Submodule.mem_span_pair.mp hv₂' with ⟨a, b, rfl⟩
          exact add_mem (Submodule.smul_mem _ _ hv₁) (Submodule.smul_mem _ _ hv₂)
        have hQ_ms := minSpace_eq_span_four_of_irreducible (irreducible_smul hcQ0 hQ_irr) hv₁'_lin
          hv₂'_lin hu (neg_mem hv₂'_lin) (by rw [hQ_eq]; ring)
        rw [minSpace_smul hcQ0 Q] at hQ_ms
        have hv₁'_V : v₁' ∈ V := hQ_inV (hQ_ms ▸ Submodule.subset_span (Or.inl rfl))
        have hv₂'_V : v₂' ∈ V := hQ_inV (hQ_ms ▸ Submodule.subset_span (Or.inr (Or.inl rfl)))
        have hu_V : u ∈ V := hQ_inV (hQ_ms ▸ Submodule.subset_span (Or.inr (Or.inr (Or.inl rfl))))
        have hℓ_notV : ℓ ∉ V := by
          intro hℓV
          apply hP_notV
          rw [hP_eq]
          have hle1 : minSpace (v₁' * ℓ) ≤ V := (minSpace_mul_le hv₁'_lin hℓ).trans
            (by rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption)
          have hle2 : minSpace (v₂' ^ 2) ≤ V := by
            rw [sq]
            exact (minSpace_mul_le hv₂'_lin hv₂'_lin).trans
              (by rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> exact hv₂'_V)
          exact (minSpace_add_le _ _).trans (sup_le hle1 hle2)
        have hv'_li : LinearIndependent ℂ ![v₁', v₂'] :=
          linearIndependent_pair_of_irreducible_sum hP_irr hv₁'_lin hv₂'_lin hℓ hv₂'_lin
            (by rw [hP_eq, sq])
        have hcoeff_ne : v₂' + α • v₁' ≠ 0 := by
          intro h0
          have := (Fintype.linearIndependent_iff.mp hv'_li) ![α, 1] (by
            simp [Fin.sum_univ_two]; linear_combination h0) 1
          simp at this
        have hprod_inV : (v₂' + α • v₁') * ℓ ∈ quadInSubspace V := by
          have hT_q := (mem_quadInSubspace_iff_minSpace_le hV hT).mpr hTV
          have hQ_q := (mem_quadInSubspace_iff_minSpace_le hV hQ).mpr hQ_inV
          have hrew : (v₂' + α • v₁') * ℓ =
              cT • T - (v₂' * u + α • v₂' ^ 2 + β • Q) := by
            rw [hT_eq, hP_eq]; simp only [Algebra.smul_def]; ring
          refine ⟨?_, (add_mem hv₂'_lin (Submodule.smul_mem _ α hv₁'_lin)).mul hℓ⟩
          change _ ∈ polySubalg V
          rw [hrew]
          exact sub_mem (Subalgebra.smul_mem _ hT_q.1 cT)
            (add_mem (add_mem (mul_mem (Algebra.subset_adjoin hv₂'_V) (Algebra.subset_adjoin hu_V))
              (Subalgebra.smul_mem _ (pow_mem (Algebra.subset_adjoin hv₂'_V) 2) α))
              (Subalgebra.smul_mem _ hQ_q.1 β))
        exact hℓ_notV (mem_of_mul_mem_quadInSubspace hV
          (add_mem hv₂'_lin (Submodule.smul_mem _ α hv₁'_lin)) hℓ hcoeff_ne hprod_inV)
  refine ⟨hT_notV, ?_⟩
  -- Part 2: assume `T ∈ √⟨P, Q'⟩` and derive a contradiction.
  intro hTrad'
  -- First rule out `T ∈ span {P, Q}` AND `T ∈ span {P, Q'}`.
  have hnot_both_span : ¬ (StructureCaseI P Q T ∧ StructureCaseI P Q' T) := by
    rintro ⟨h1, h2⟩
    rcases Submodule.mem_span_pair.mp h1 with ⟨α₁, β₁, h1⟩
    rcases Submodule.mem_span_pair.mp h2 with ⟨α₂, β₂, h2⟩
    have hβ₁ : β₁ ≠ 0 := by
      intro h0; rw [h0, zero_smul, add_zero] at h1
      have := (Fintype.linearIndependent_iff.mp hTP_li) ![1, -α₁] (by
        simp [Fin.sum_univ_two, ← h1]) 0
      simp at this
    by_cases hα : α₁ = α₂
    · subst hα
      have hQeq : β₁ • Q + (-β₂) • Q' = 0 := by
        simp only [Algebra.smul_def, map_neg] at h1 h2 ⊢; linear_combination h1 - h2
      have := (Fintype.linearIndependent_iff.mp hQQ'_li) ![β₁, -β₂] (by
        simpa [Fin.sum_univ_two] using hQeq) 0
      exact hβ₁ this
    · apply hP_notV
      have hP_eq : P = ((α₁ - α₂)⁻¹ * β₂) • Q' + (-((α₁ - α₂)⁻¹ * β₁)) • Q := by
        have hdiff : (α₁ - α₂) • P = β₂ • Q' + (-β₁) • Q := by
          simp only [Algebra.smul_def, map_sub, map_neg] at h1 h2 ⊢; linear_combination h1 - h2
        have hmul := congrArg ((α₁ - α₂)⁻¹ • ·) hdiff
        rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hα), one_smul, smul_add, smul_smul,
          smul_smul] at hmul
        simpa [neg_mul] using hmul
      rw [hP_eq]
      refine (minSpace_add_le _ _).trans (sup_le ?_ ?_)
      · by_cases hc : (α₁ - α₂)⁻¹ * β₂ = 0
        · rw [hc, zero_smul, minSpace_zero]; exact bot_le
        · exact (minSpace_smul hc Q').le.trans hQ'_inV
      · by_cases hc : -((α₁ - α₂)⁻¹ * β₁) = 0
        · rw [hc, zero_smul, minSpace_zero]; exact bot_le
        · exact (minSpace_smul hc Q).le.trans hQ_inV
  -- WLOG `¬ StructureCaseI P Q T` by symmetry between `Q` and `Q'`.
  suffices hmain : ∀ {R₁ R₂ : MvPolynomial (Fin n) ℂ},
      R₁.IsHomogeneous 2 → R₂.IsHomogeneous 2 →
      Irreducible R₁ → Irreducible R₂ →
      minSpace R₁ ≤ V → minSpace R₂ ≤ V →
      LinearIndependent ℂ ![R₁, R₂] →
      T ∈ (Ideal.span ({P, R₁} : Set _)).radical →
      T ∈ (Ideal.span ({P, R₂} : Set _)).radical →
      ¬ StructureCaseI P R₁ T → False by
    by_cases h1 : StructureCaseI P Q T
    · have h2 : ¬ StructureCaseI P Q' T := fun h2 => hnot_both_span ⟨h1, h2⟩
      have hQ'Q_li : LinearIndependent ℂ ![Q', Q] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h0 := (Fintype.linearIndependent_iff.mp hQQ'_li) ![c 1, c 0] (by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc ⊢
          rw [add_comm]; exact hc)
        intro i; fin_cases i
        · exact h0 1
        · exact h0 0
      exact hmain hQ' hQ hQ'_irr hQ_irr hQ'_inV hQ_inV hQ'Q_li hTrad' hTrad h2
    · exact hmain hQ hQ' hQ_irr hQ'_irr hQ_inV hQ'_inV hQQ'_li hTrad hTrad' h1
  intro R₁ R₂ hR₁ hR₂ hR₁_irr hR₂_irr hR₁V hR₂V hR_li hT1 hT2 hnot1
  -- Apply `shpilka_structure_theorem` + `structure_case_iii_strong` to `(P, R₁, T)`.
  have hcase3_1 : StructureCaseIII P R₁ T :=
    ((shpilka_structure_theorem hP hR₁ hT hT1).resolve_left hnot1).resolve_left
      (hnot_case2 hR₁ hR₁_irr hR₁V)
  rcases hcase3_1 with ⟨a₁, ha₁, a₂, ha₂, hP_a, hR1_a, hT_a⟩
  obtain ⟨v₁, v₂, ℓ, u, c₁, cT₁, α₁, β₁, hv₁_sp, hv₂_sp, hℓ_lin, hu_lin, hc₁0, hcT₁0,
    hP_v, hR₁_v, hT_v⟩ :=
    structure_case_iii_strong hP hR₁ hT hP_irr hR₁_irr hT1 hnot1 ha₁ ha₂ hP_a hR1_a hT_a
      (fun h => hP_notV (h.trans hR₁V))
  have hv₁_lin : v₁ ∈ LinearForms n := by
    rcases Submodule.mem_span_pair.mp hv₁_sp with ⟨x, y, rfl⟩
    exact add_mem (Submodule.smul_mem _ _ ha₁) (Submodule.smul_mem _ _ ha₂)
  have hv₂_lin : v₂ ∈ LinearForms n := by
    rcases Submodule.mem_span_pair.mp hv₂_sp with ⟨x, y, rfl⟩
    exact add_mem (Submodule.smul_mem _ _ ha₁) (Submodule.smul_mem _ _ ha₂)
  have hR₁_ms := minSpace_eq_span_four_of_irreducible (irreducible_smul hc₁0 hR₁_irr) hv₁_lin
    hv₂_lin hu_lin (neg_mem hv₂_lin) (by rw [hR₁_v]; ring)
  rw [minSpace_smul hc₁0 R₁] at hR₁_ms
  have hv₁_V : v₁ ∈ V := hR₁V (hR₁_ms ▸ Submodule.subset_span (Or.inl rfl))
  have hv₂_V : v₂ ∈ V := hR₁V (hR₁_ms ▸ Submodule.subset_span (Or.inr (Or.inl rfl)))
  have hu_V : u ∈ V := hR₁V (hR₁_ms ▸ Submodule.subset_span (Or.inr (Or.inr (Or.inl rfl))))
  have hv_li : LinearIndependent ℂ ![v₁, v₂] :=
    linearIndependent_pair_of_irreducible_sum hP_irr hv₁_lin hv₂_lin hℓ_lin hv₂_lin (by rw [hP_v,
      sq])
  have hℓ_notV : ℓ ∉ V := by
    intro hℓV; apply hP_notV; rw [hP_v]
    have hle1 : minSpace (v₁ * ℓ) ≤ V := (minSpace_mul_le hv₁_lin hℓ_lin).trans
      (by rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption)
    have hle2 : minSpace (v₂ ^ 2) ≤ V := by
      rw [sq]
      exact (minSpace_mul_le hv₂_lin hv₂_lin).trans
        (by rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> exact hv₂_V)
    exact (minSpace_add_le _ _).trans (sup_le hle1 hle2)
  -- Next show `¬ StructureCaseI P R₂ T`.
  have hnot2 : ¬ StructureCaseI P R₂ T := by
    intro hspan2
    rcases Submodule.mem_span_pair.mp hspan2 with ⟨γ, δ, hγδ⟩
    have hcoeff_ne : v₂ + (α₁ - cT₁ * γ) • v₁ ≠ 0 := by
      intro h0
      have := (Fintype.linearIndependent_iff.mp hv_li) ![α₁ - cT₁ * γ, 1] (by
        simp [Fin.sum_univ_two]; linear_combination h0) 1
      simp at this
    have hR₁_q := (mem_quadInSubspace_iff_minSpace_le hV hR₁).mpr hR₁V
    have hR₂_q := (mem_quadInSubspace_iff_minSpace_le hV hR₂).mpr hR₂V
    have hprod_inV : (v₂ + (α₁ - cT₁ * γ) • v₁) * ℓ ∈ quadInSubspace V := by
      have hrew : (v₂ + (α₁ - cT₁ * γ) • v₁) * ℓ =
          (cT₁ * δ) • R₂ - (v₂ * u + (α₁ - cT₁ * γ) • v₂ ^ 2 + β₁ • R₁) := by
        have hT_eq2 : cT₁ • T = (cT₁ * γ) • P + (cT₁ * δ) • R₂ := by
          rw [← hγδ, smul_add, smul_smul, smul_smul]
        have hdiff : v₂ * (ℓ + u) + α₁ • P + β₁ • R₁ = (cT₁ * γ) • P + (cT₁ * δ) • R₂ :=
          hT_v.symm.trans hT_eq2
        rw [hP_v] at hdiff
        simp only [Algebra.smul_def, map_mul, map_sub] at hdiff ⊢
        linear_combination hdiff
      refine ⟨?_, (add_mem hv₂_lin (Submodule.smul_mem _ _ hv₁_lin)).mul hℓ_lin⟩
      change _ ∈ polySubalg V
      rw [hrew]
      exact sub_mem (Subalgebra.smul_mem _ hR₂_q.1 _)
        (add_mem (add_mem (mul_mem (Algebra.subset_adjoin hv₂_V) (Algebra.subset_adjoin hu_V))
          (Subalgebra.smul_mem _ (pow_mem (Algebra.subset_adjoin hv₂_V) 2) _))
          (Subalgebra.smul_mem _ hR₁_q.1 _))
    exact hℓ_notV (mem_of_mul_mem_quadInSubspace hV
      (add_mem hv₂_lin (Submodule.smul_mem _ _ hv₁_lin)) hℓ_lin hcoeff_ne hprod_inV)
  -- Apply `shpilka_structure_theorem` + `structure_case_iii_strong` to `(P, R₂, T)`.
  have hcase3_2 : StructureCaseIII P R₂ T :=
    ((shpilka_structure_theorem hP hR₂ hT hT2).resolve_left hnot2).resolve_left
      (hnot_case2 hR₂ hR₂_irr hR₂V)
  rcases hcase3_2 with ⟨b₁, hb₁, b₂, hb₂, hP_b, hR2_b, hT_b⟩
  obtain ⟨u₁_raw, u₂_raw, ℓ'_raw, u'_raw, c₂, cT₂, α₂_raw, β₂_raw, hu₁_sp, hu₂_sp, hℓ'_raw_lin,
    hu'_raw_lin, hc₂0, hcT₂0, hP_u_raw, hR₂_u_raw, hT_u_raw⟩ :=
    structure_case_iii_strong hP hR₂ hT hP_irr hR₂_irr hT2 hnot2 hb₁ hb₂ hP_b hR2_b hT_b
      (fun h => hP_notV (h.trans hR₂V))
  have hu₁_raw_lin : u₁_raw ∈ LinearForms n := by
    rcases Submodule.mem_span_pair.mp hu₁_sp with ⟨x, y, rfl⟩
    exact add_mem (Submodule.smul_mem _ _ hb₁) (Submodule.smul_mem _ _ hb₂)
  have hu₂_raw_lin : u₂_raw ∈ LinearForms n := by
    rcases Submodule.mem_span_pair.mp hu₂_sp with ⟨x, y, rfl⟩
    exact add_mem (Submodule.smul_mem _ _ hb₁) (Submodule.smul_mem _ _ hb₂)
  have hR₂_ms := minSpace_eq_span_four_of_irreducible (irreducible_smul hc₂0 hR₂_irr) hu₁_raw_lin
    hu₂_raw_lin hu'_raw_lin (neg_mem hu₂_raw_lin) (by rw [hR₂_u_raw]; ring)
  rw [minSpace_smul hc₂0 R₂] at hR₂_ms
  have hu₁_raw_V : u₁_raw ∈ V := hR₂V (hR₂_ms ▸ Submodule.subset_span (Or.inl rfl))
  have hu₂_raw_V : u₂_raw ∈ V := hR₂V (hR₂_ms ▸ Submodule.subset_span (Or.inr (Or.inl rfl)))
  have hu'_raw_V : u'_raw ∈ V :=
    hR₂V (hR₂_ms ▸ Submodule.subset_span (Or.inr (Or.inr (Or.inl rfl))))
  have hu_raw_li : LinearIndependent ℂ ![u₁_raw, u₂_raw] :=
    linearIndependent_pair_of_irreducible_sum hP_irr hu₁_raw_lin hu₂_raw_lin hℓ'_raw_lin
      hu₂_raw_lin (by rw [hP_u_raw, sq])
  -- Step 1: show `v₁, v₂ ∈ span {u₁_raw, u₂_raw}` by reducing `v₁ ℓ + v₂² = u₁_raw ℓ'_raw +
  -- u₂_raw²`
  -- modulo `U = span {u₁_raw, u₂_raw}`.
  let U : Submodule ℂ (MvPolynomial (Fin n) ℂ) := Submodule.span ℂ ({u₁_raw, u₂_raw} : Set _)
  have hU : U ≤ LinearForms n := by
    rw [Submodule.span_le]; rintro _ (rfl | rfl); exacts [hu₁_raw_lin, hu₂_raw_lin]
  have hU_le_V : U ≤ V := by
    rw [Submodule.span_le]; rintro _ (rfl | rfl); exacts [hu₁_raw_V, hu₂_raw_V]
  have hv_modU : restrictPerp U hU v₁ * restrictPerp U hU ℓ + restrictPerp U hU v₂ ^ 2 = 0 := by
    have h0 : restrictPerp U hU P = 0 := by
      rw [restrictPerp_eq_zero_iff hU, hP_u_raw, sq]
      exact Ideal.add_mem _
        (Ideal.mul_mem_right ℓ'_raw _
          (Ideal.subset_span (Submodule.subset_span (Set.mem_insert _ _))))
        (Ideal.mul_mem_right u₂_raw _
          (Ideal.subset_span (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))))
    simpa [hP_v, map_add, map_mul, map_pow] using h0
  have hv₁_inU : v₁ ∈ U := by
    by_contra hnot
    have hv1b : restrictPerp U hU v₁ ≠ 0 := fun h0 =>
      hnot (mem_of_mem_idealOf_of_linear hU hv₁_lin ((restrictPerp_eq_zero_iff hU v₁).mp h0))
    have hℓ_modU_inV : restrictPerp U hU ℓ ∈ V := by
      have hprod : restrictPerp U hU v₁ * restrictPerp U hU ℓ ∈ quadInSubspace V := by
        have h1 : restrictPerp U hU v₁ * restrictPerp U hU ℓ = -(restrictPerp U hU v₂ ^ 2) :=
          eq_neg_of_add_eq_zero_left hv_modU
        have hv2b_V : restrictPerp U hU v₂ ∈ V := by
          have hsub := sub_restrictPerp_mem_idealOf hU v₂
          have hlin_sub : v₂ - restrictPerp U hU v₂ ∈ U :=
            mem_of_mem_idealOf_of_linear hU
              (sub_mem hv₂_lin (restrictPerp_isHomogeneous hU hv₂_lin)) hsub
          simpa using sub_mem hv₂_V (hU_le_V hlin_sub)
        refine ⟨?_, (restrictPerp_isHomogeneous hU hv₁_lin).mul
          (restrictPerp_isHomogeneous hU hℓ_lin)⟩
        rw [h1]
        exact neg_mem (pow_mem (Algebra.subset_adjoin hv2b_V) 2)
      exact mem_of_mul_mem_quadInSubspace hV (restrictPerp_isHomogeneous hU hv₁_lin)
        (restrictPerp_isHomogeneous hU hℓ_lin) hv1b hprod
    have hsub := sub_restrictPerp_mem_idealOf hU ℓ
    have hlin_sub : ℓ - restrictPerp U hU ℓ ∈ U :=
      mem_of_mem_idealOf_of_linear hU (sub_mem hℓ_lin (restrictPerp_isHomogeneous hU hℓ_lin)) hsub
    exact hℓ_notV (by simpa using add_mem (hU_le_V hlin_sub) hℓ_modU_inV)
  have hv₂_inU : v₂ ∈ U := by
    have hv1_0 : restrictPerp U hU v₁ = 0 :=
      (restrictPerp_eq_zero_iff hU v₁).mpr (Ideal.subset_span hv₁_inU)
    rw [hv1_0, zero_mul, zero_add] at hv_modU
    exact mem_of_mem_idealOf_of_linear hU hv₂_lin
      ((restrictPerp_eq_zero_iff hU v₂).mp (eq_zero_of_pow_eq_zero hv_modU))
  -- Expand `v₁ = δ' u₁_raw + γ' u₂_raw`, `v₂ = δ_raw u₁_raw + γ u₂_raw` and deduce `γ' = 0, γ² =
  -- 1`.
  rcases Submodule.mem_span_pair.mp hv₁_inU with ⟨δ', γ', hv₁_exp⟩
  rcases Submodule.mem_span_pair.mp hv₂_inU with ⟨δ_raw, γ, hv₂_exp⟩
  have hP_comp : u₁_raw * (ℓ'_raw - (δ' • ℓ + (δ_raw ^ 2) • u₁_raw + (2 * δ_raw * γ) • u₂_raw)) =
      u₂_raw * (γ' • ℓ + (γ ^ 2 - 1) • u₂_raw) := by
    have h1 : u₁_raw * ℓ'_raw + u₂_raw ^ 2 = v₁ * ℓ + v₂ ^ 2 := hP_u_raw.symm.trans hP_v
    rw [← hv₁_exp, ← hv₂_exp] at h1
    simp only [Algebra.smul_def, map_sub, map_mul, map_pow, map_ofNat, map_one] at h1 ⊢
    linear_combination h1
  have hu₁_raw0 : u₁_raw ≠ 0 := by
    intro h0; have :=
      (Fintype.linearIndependent_iff.mp hu_raw_li) ![1, 0] (by simp [h0]) 0; simp at this
  have hu₁_prime : Prime u₁_raw :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (irreducible_of_mem_linearForms hu₁_raw_lin hu₁_raw0)
  have hu₁_not_u₂ : ¬ (u₁_raw ∣ u₂_raw) := by
    intro hdvd
    obtain ⟨c, hc⟩ := exists_smul_eq_of_dvd_same_deg hu₂_raw_lin hu₁_raw_lin hu₁_raw0 hdvd
    have := (Fintype.linearIndependent_iff.mp hu_raw_li) ![c, -1] (by
      simp [Fin.sum_univ_two, hc]) 1
    simp at this
  have hdvd_rhs : u₁_raw ∣ γ' • ℓ + (γ ^ 2 - 1) • u₂_raw :=
    (hu₁_prime.dvd_or_dvd ⟨ℓ'_raw - (δ' • ℓ + (δ_raw ^ 2) • u₁_raw + (2 * δ_raw * γ) • u₂_raw),
      by rw [hP_comp]⟩).resolve_left hu₁_not_u₂
  obtain ⟨μ₀, hμ₀⟩ := exists_smul_eq_of_dvd_same_deg
    (add_mem (Submodule.smul_mem _ _ hℓ_lin) (Submodule.smul_mem _ _ hu₂_raw_lin))
    hu₁_raw_lin hu₁_raw0 hdvd_rhs
  have hγ'0 : γ' = 0 := by
    by_contra hne
    apply hℓ_notV
    have h1 : ℓ = γ'⁻¹ • (μ₀ • u₁_raw - (γ ^ 2 - 1) • u₂_raw) := by
      have h2 : γ' • ℓ = μ₀ • u₁_raw - (γ ^ 2 - 1) • u₂_raw := by linear_combination hμ₀
      rw [← h2, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [h1]
    exact Submodule.smul_mem V _ (sub_mem (Submodule.smul_mem V _ hu₁_raw_V)
      (Submodule.smul_mem V _ hu₂_raw_V))
  rw [hγ'0, zero_smul, zero_add] at hμ₀
  have hγ2 : γ ^ 2 = 1 := by
    have h0 := (Fintype.linearIndependent_iff.mp hu_raw_li) ![μ₀, -(γ ^ 2 - 1)] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul]
      linear_combination -hμ₀) 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h0
    linear_combination -h0
  have hδ'0 : δ' ≠ 0 := by
    intro h0
    simp only [h0, hγ'0, zero_smul, add_zero] at hv₁_exp
    have := (Fintype.linearIndependent_iff.mp hv_li) ![1, 0] (by simp [← hv₁_exp]) 0
    simp at this
  have hγ0 : γ ≠ 0 := fun h0 => one_ne_zero (by rw [← hγ2, h0, zero_pow two_ne_zero])
  -- Rescale `u₁ := v₁ = δ' u₁_raw`, `u₂ := γ u₂_raw`, `ℓ' := δ'⁻¹ ℓ'_raw`, `u' := δ'⁻¹ u'_raw`.
  let u₁ : MvPolynomial (Fin n) ℂ := v₁
  let u₂ : MvPolynomial (Fin n) ℂ := γ • u₂_raw
  let ℓ' : MvPolynomial (Fin n) ℂ := δ'⁻¹ • ℓ'_raw
  let u' : MvPolynomial (Fin n) ℂ := δ'⁻¹ • u'_raw
  let δ : ℂ := δ_raw * δ'⁻¹
  have hu₁_eq_raw : u₁ = δ' • u₁_raw := by
    have : δ' • u₁_raw = v₁ := by simpa [hγ'0] using hv₁_exp
    exact this.symm
  have hv₂_eq_u : v₂ = δ • u₁ + u₂ := by
    rw [← hv₂_exp, hu₁_eq_raw, smul_smul]
    have : δ * δ' = δ_raw := by dsimp [δ]; field_simp
    rw [this]
  have hu_li : LinearIndependent ℂ ![u₁, u₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := (Fintype.linearIndependent_iff.mp hu_raw_li) ![c 0 * δ', c 1 * γ] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_smul] at hc ⊢
      simpa [hu₁_eq_raw, u₂] using hc)
    intro i; fin_cases i
    · exact (mul_eq_zero.mp (h0 0)).resolve_right hδ'0
    · exact (mul_eq_zero.mp (h0 1)).resolve_right hγ0
  have hu₁0 : u₁ ≠ 0 := by
    intro h0; have :=
      (Fintype.linearIndependent_iff.mp hu_li) ![1, 0] (by simp [h0]) 0; simp at this
  have hu₂_lin : u₂ ∈ LinearForms n := Submodule.smul_mem _ γ hu₂_raw_lin
  have hu₂_V : u₂ ∈ V := Submodule.smul_mem V γ hu₂_raw_V
  have hu'_lin : u' ∈ LinearForms n := Submodule.smul_mem _ δ'⁻¹ hu'_raw_lin
  have hu'_V : u' ∈ V := Submodule.smul_mem V δ'⁻¹ hu'_raw_V
  have hℓ'_eq : ℓ' = ℓ + (δ ^ 2) • u₁ + (2 * δ) • u₂ := by
    have h1 : u₁ * (ℓ' - (ℓ + (δ ^ 2) • u₁ + (2 * δ) • u₂)) = 0 := by
      have h2 : u₁ * ℓ' + u₂ ^ 2 = P := by
        rw [hu₁_eq_raw, smul_mul_smul_comm, mul_inv_cancel₀ hδ'0, one_smul, smul_pow, hγ2,
          one_smul, ← hP_u_raw]
      have h3 : u₁ * ℓ + v₂ ^ 2 = P := hP_v.symm
      rw [hv₂_eq_u] at h3
      simp only [Algebra.smul_def, map_pow, map_mul, map_ofNat] at h2 h3 ⊢
      linear_combination h2 - h3
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hu₁0)
  -- Normalize `Q₀ := c₁ • R₁ = u₁ * u - v₂ ^ 2`, `Q'₀ := c₂ • R₂ = u₁ * u' - u₂ ^ 2`, `T₀ := cT₁ •
  -- T`.
  let Q₀ : MvPolynomial (Fin n) ℂ := c₁ • R₁
  let Q'₀ : MvPolynomial (Fin n) ℂ := c₂ • R₂
  let β₀ : ℂ := β₁ * c₁⁻¹
  let ν : ℂ := (cT₁ * cT₂⁻¹) * (γ⁻¹ * δ')
  let α'₀ : ℂ := (cT₁ * cT₂⁻¹) * α₂_raw
  let β'₀ : ℂ := (cT₁ * cT₂⁻¹) * (β₂_raw * c₂⁻¹)
  have hQ₀_eq : Q₀ = u₁ * u - v₂ ^ 2 := hR₁_v
  have hQ'₀_eq : Q'₀ = u₁ * u' - u₂ ^ 2 := by
    change c₂ • R₂ = u₁ * u' - u₂ ^ 2
    rw [hR₂_u_raw, hu₁_eq_raw, smul_mul_smul_comm, mul_inv_cancel₀ hδ'0, one_smul, smul_pow, hγ2,
      one_smul]
  have hT₀_1 : cT₁ • T = v₂ * (ℓ + u) + α₁ • P + β₀ • Q₀ := by
    rw [hT_v]; simp only [Q₀, β₀, smul_smul, mul_assoc, inv_mul_cancel₀ hc₁0, mul_one]
  have hT₀_2 : cT₁ • T = ν • (u₂ * (ℓ' + u')) + α'₀ • P + β'₀ • Q'₀ := by
    have hmul := congrArg ((cT₁ * cT₂⁻¹) • ·) hT_u_raw
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ hcT₂0, mul_one, smul_add, smul_add, smul_smul,
      smul_smul] at hmul
    rw [hmul]
    congr 1
    · congr 1
      have h1 : u₂ * (ℓ' + u') = (γ * δ'⁻¹) • (u₂_raw * (ℓ'_raw + u'_raw)) := by
        simp only [u₂, ℓ', u', Algebra.smul_def, map_mul]; ring
      rw [h1, smul_smul]
      congr 1
      dsimp [ν]; field_simp
    · simp only [Q'₀, β'₀, smul_smul, mul_assoc, inv_mul_cancel₀ hc₂0, mul_one]
  -- Step 2: collect the coefficient of `ℓ ∉ V` in `hT₀_1 = hT₀_2` to get `ν = 1` and `α'₀ = α₁ +
  -- δ`.
  have hQ₀_q := (mem_quadInSubspace_iff_minSpace_le hV
    (Submodule.smul_mem (QuadForms n) c₁ hR₁)).mpr ((minSpace_smul hc₁0 R₁).le.trans hR₁V)
  have hQ'₀_q := (mem_quadInSubspace_iff_minSpace_le hV
    (Submodule.smul_mem (QuadForms n) c₂ hR₂)).mpr ((minSpace_smul hc₂0 R₂).le.trans hR₂V)
  have hℓ_coeff_inV : ((ν - 1) • u₂ + (α'₀ - α₁ - δ) • u₁) * ℓ ∈ quadInSubspace V := by
    have hdiff : ν • (u₂ * (ℓ' + u')) + α'₀ • P + β'₀ • Q'₀ = v₂ * (ℓ + u) + α₁ • P + β₀ • Q₀ :=
      hT₀_2.symm.trans hT₀_1
    have hrew : ((ν - 1) • u₂ + (α'₀ - α₁ - δ) • u₁) * ℓ =
        v₂ * u + β₀ • Q₀ -
          (ν • (u₂ * ((δ ^ 2) • u₁ + (2 * δ) • u₂ + u')) + (α'₀ - α₁) • v₂ ^ 2 + β'₀ • Q'₀) := by
      rw [hP_v, hℓ'_eq] at hdiff
      rw [hv₂_eq_u] at hdiff ⊢
      simp only [Algebra.smul_def, map_sub, map_mul, map_pow, map_ofNat,
        map_one] at hdiff ⊢
      linear_combination hdiff
    refine ⟨?_, (add_mem (Submodule.smul_mem _ _ hu₂_lin) (Submodule.smul_mem _ _ hv₁_lin)).mul
      hℓ_lin⟩
    change _ ∈ polySubalg V
    rw [hrew]
    refine sub_mem (add_mem (mul_mem (Algebra.subset_adjoin hv₂_V) (Algebra.subset_adjoin hu_V))
        (Subalgebra.smul_mem _ hQ₀_q.1 β₀))
      (add_mem (add_mem (Subalgebra.smul_mem _ (mul_mem (Algebra.subset_adjoin hu₂_V)
          (add_mem (add_mem (Subalgebra.smul_mem _ (Algebra.subset_adjoin hv₁_V) _)
            (Subalgebra.smul_mem _ (Algebra.subset_adjoin hu₂_V) _))
            (Algebra.subset_adjoin hu'_V))) ν)
        (Subalgebra.smul_mem _ (pow_mem (Algebra.subset_adjoin hv₂_V) 2) _))
        (Subalgebra.smul_mem _ hQ'₀_q.1 β'₀))
  have hcoeff0 : (ν - 1) • u₂ + (α'₀ - α₁ - δ) • u₁ = 0 := by
    by_contra hne
    exact hℓ_notV (mem_of_mul_mem_quadInSubspace hV
      (add_mem (Submodule.smul_mem _ _ hu₂_lin) (Submodule.smul_mem _ _ hv₁_lin))
      hℓ_lin hne hℓ_coeff_inV)
  have hν1 : ν = 1 := by
    have h0 := (Fintype.linearIndependent_iff.mp hu_li) ![α'₀ - α₁ - δ, ν - 1] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [add_comm]; exact hcoeff0) 1
    exact sub_eq_zero.mp h0
  have hα' : α'₀ = α₁ + δ := by
    have h0 := (Fintype.linearIndependent_iff.mp hu_li) ![α'₀ - α₁ - δ, ν - 1] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [add_comm]; exact hcoeff0) 0
    simp only [Matrix.cons_val_zero] at h0
    linear_combination h0
  -- Step 3: substitute `ν = 1, α'₀ = α₁ + δ` to get `u' * a' - u * a ∈ quadInSubspace (span {u₁,
  -- u₂})`.
  let a' : MvPolynomial (Fin n) ℂ := u₂ + β'₀ • u₁
  let a : MvPolynomial (Fin n) ℂ := u₂ + (δ + β₀) • u₁
  let U12 : Submodule ℂ (MvPolynomial (Fin n) ℂ) := Submodule.span ℂ ({u₁, u₂} : Set _)
  have hU12 : U12 ≤ LinearForms n := by
    rw [Submodule.span_le]; rintro _ (rfl | rfl); exacts [hv₁_lin, hu₂_lin]
  have ha'_lin : a' ∈ LinearForms n := add_mem hu₂_lin (Submodule.smul_mem _ _ hv₁_lin)
  have ha_lin : a ∈ LinearForms n := add_mem hu₂_lin (Submodule.smul_mem _ _ hv₁_lin)
  have ha'_U12 : a' ∈ U12 :=
    add_mem (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
  have ha_U12 : a ∈ U12 :=
    add_mem (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
  have ha_ne : a ≠ 0 := by
    intro h0
    have := (Fintype.linearIndependent_iff.mp hu_li) ![δ + β₀, 1] (by
      simp [Fin.sum_univ_two]; linear_combination h0) 1
    simp at this
  let F : MvPolynomial (Fin n) ℂ := u' * a' - u * a
  have hF_quad : F.IsHomogeneous 2 := (hu'_lin.mul ha'_lin).sub (hu_lin.mul ha_lin)
  have hF_eq : F = -((β₀ + δ) • v₂ ^ 2 + u₂ * (δ • (v₂ + u₂) - β'₀ • u₂)) := by
    have hdiff : ν • (u₂ * (ℓ' + u')) + α'₀ • P + β'₀ • Q'₀ = v₂ * (ℓ + u) + α₁ • P + β₀ • Q₀ :=
      hT₀_2.symm.trans hT₀_1
    rw [hν1, one_smul, hα', hP_v, hQ₀_eq, hQ'₀_eq, hℓ'_eq, hv₂_eq_u] at hdiff
    simp only [F, a', a, hv₂_eq_u, Algebra.smul_def, map_add, map_mul, map_pow,
      map_ofNat] at hdiff ⊢
    linear_combination hdiff
  have hF_inU12 : F ∈ quadInSubspace U12 := by
    refine ⟨?_, hF_quad⟩
    change F ∈ polySubalg U12
    rw [hF_eq]
    have hv₂_U12 : v₂ ∈ U12 := by
      rw [hv₂_eq_u]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    exact neg_mem (add_mem (Subalgebra.smul_mem _ (pow_mem (Algebra.subset_adjoin hv₂_U12) 2) _)
      (mul_mem (Algebra.subset_adjoin (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
        (sub_mem (Subalgebra.smul_mem _ (add_mem (Algebra.subset_adjoin hv₂_U12)
            (Algebra.subset_adjoin (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))) _)
          (Subalgebra.smul_mem _
            (Algebra.subset_adjoin (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))) _))))
  -- Directional derivative along any `w` killing `U12` gives `eval w u' • a' = eval w u • a`.
  have hdir : ∀ w : Fin n → ℂ, (∀ y ∈ U12, eval w y = 0) →
      eval w u' • a' - eval w u • a = 0 := by
    intro w hw
    have hmsF : minSpace F ≤ U12 := (mem_quadInSubspace_iff_minSpace_le hU12 hF_quad).mp hF_inU12
    have hsum0 : ∑ i : Fin n, w i • pderiv i F = 0 :=
      sum_smul_pderiv_eq_zero_of_eval_minSpace hF_quad fun y hy => hw y (hmsF hy)
    have hcalc : ∑ i : Fin n, w i • pderiv i F = eval w u' • a' - eval w u • a := by
      have hterm : ∀ {g h : MvPolynomial (Fin n) ℂ}, g ∈ LinearForms n → h ∈ LinearForms n →
          eval w h = 0 → ∑ i : Fin n, w i • pderiv i (g * h) = eval w g • h := by
        intro g h hg hh hwh
        have hpd : ∀ i : Fin n, pderiv i (g * h) = linearVec g i • h + linearVec h i • g := by
          intro i
          rw [pderiv_mul, pderiv_linearForm hg i, pderiv_linearForm hh i, C_mul', mul_comm g,
            C_mul']
        simp_rw [hpd, smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul]
        have hg_dot : ∑ i : Fin n, w i * linearVec g i = eval w g := by
          rw [eval_linearForm hg, dotProduct]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        have hh_dot : ∑ i : Fin n, w i * linearVec h i = eval w h := by
          rw [eval_linearForm hh, dotProduct]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hg_dot, hh_dot, hwh, zero_smul, add_zero]
      simp only [F, map_sub, smul_sub, Finset.sum_sub_distrib]
      rw [hterm hu'_lin ha'_lin (hw a' ha'_U12), hterm hu_lin ha_lin (hw a ha_U12)]
    rwa [hcalc] at hsum0
  -- Since `Q₀ = u₁ u - v₂²` is irreducible, `u ∉ U12`.
  have hu_notU12 : u ∉ U12 := by
    intro huU
    have hms_le : minSpace Q₀ ≤ U12 := by
      rw [hQ₀_eq]
      have hv₂_U12 : v₂ ∈ U12 := by
        rw [hv₂_eq_u]
        exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
      have hle1 : minSpace (v₁ * u) ≤ U12 :=
        (minSpace_mul_le hv₁_lin hu_lin).trans (by
          rw [Submodule.span_le]
          rintro _ (rfl | rfl)
          · exact Submodule.subset_span (Set.mem_insert _ _)
          · exact huU)
      have hle2 : minSpace (v₂ ^ 2) ≤ U12 := by
        rw [sq]
        exact (minSpace_mul_le hv₂_lin hv₂_lin).trans
          (by rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> exact hv₂_U12)
      exact (minSpace_sub_le _ _).trans (sup_le hle1 hle2)
    have := finiteDimensional_of_le_linearForms hU12
    have hU12_dim : Module.finrank ℂ U12 ≤ 2 := by
      classical
      let s : Finset (MvPolynomial (Fin n) ℂ) := {u₁, u₂}
      have hcoe : (s : Set _) = {u₁, u₂} := by simp [s]
      change Module.finrank ℂ (Submodule.span ℂ ({u₁, u₂} : Set _)) ≤ 2
      rw [← hcoe]
      exact (finrank_span_finset_le_card s).trans ((Finset.card_insert_le _ _).trans (by simp))
    have hQ₀_dim : 3 ≤ Module.finrank ℂ (minSpace Q₀) := by
      have hQ₀_2 : Q₀.IsHomogeneous 2 := Submodule.smul_mem (QuadForms n) c₁ hR₁
      have hsr := (irreducible_iff_two_le_sRank hQ₀_2).mp (irreducible_smul hc₁0 hR₁_irr)
      rw [sRank_eq_rank_quadMatrix hQ₀_2, ← finrank_minSpace_eq_rank hQ₀_2] at hsr
      omega
    have := Submodule.finrank_mono hms_le
    omega
  obtain ⟨w₁, hw₁_U12, hw₁_u⟩ := exists_eval_eq_one_and_zero_on hU12 hu_lin hu_notU12
  have ha_eq : eval w₁ u' • a' - a = 0 := by simpa [hw₁_u] using hdir w₁ hw₁_U12
  have hβ'₀ : β'₀ = δ + β₀ := by
    have hcomb : (eval w₁ u' * β'₀ - (δ + β₀)) • u₁ + (eval w₁ u' - 1) • u₂ = 0 := by
      simp only [a', a, smul_add, smul_smul, sub_smul, one_smul] at ha_eq ⊢
      linear_combination ha_eq
    have h1 := (Fintype.linearIndependent_iff.mp hu_li)
      ![eval w₁ u' * β'₀ - (δ + β₀), eval w₁ u' - 1]
      (by simpa [Fin.sum_univ_two] using hcomb) 1
    have h0 := (Fintype.linearIndependent_iff.mp hu_li)
      ![eval w₁ u' * β'₀ - (δ + β₀), eval w₁ u' - 1]
      (by simpa [Fin.sum_univ_two] using hcomb) 0
    have hev1 : eval w₁ u' = 1 := sub_eq_zero.mp h1
    rw [hev1, one_mul] at h0
    exact sub_eq_zero.mp h0
  have ha'_eq_a : a' = a := by simp [a', a, hβ'₀]
  let u₃ : MvPolynomial (Fin n) ℂ := u' - u
  have hu₃_U12 : u₃ ∈ U12 := by
    by_contra hnot
    obtain ⟨w, hw_U12, hw_u3⟩ := exists_eval_eq_one_and_zero_on hU12 (sub_mem hu'_lin hu_lin) hnot
    have h0 : eval w u₃ • a = 0 := by
      have hd := hdir w hw_U12
      rw [ha'_eq_a, ← sub_smul] at hd
      simpa [u₃, map_sub] using hd
    rw [hw_u3, one_smul] at h0
    exact ha_ne h0
  -- Step 4: substitute `β'₀ = δ + β₀` and `u' = u + u₃` into `hF_eq`: it factors directly!
  have hfac : (u₃ + δ • (δ • u₁ + (2 : ℂ) • u₂)) * a = 0 := by
    have h1 : u₃ * a = -((β₀ + δ) • v₂ ^ 2 + u₂ * (δ • (v₂ + u₂) - (δ + β₀) • u₂)) := by
      have : u₃ * a = F := by simp [F, u₃, ha'_eq_a, sub_mul]
      rw [this, hF_eq, hβ'₀]
    rw [hv₂_eq_u] at h1
    simp only [a, Algebra.smul_def, map_add, map_ofNat] at h1 ⊢
    linear_combination h1
  have hu₃_val : u₃ = -(δ • (δ • u₁ + (2 : ℂ) • u₂)) :=
    eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_right ha_ne)
  -- Conclude `Q'₀ = Q₀`, contradicting `LinearIndependent ℂ ![R₁, R₂]`!
  have hQQ'_eq : c₂ • R₂ = c₁ • R₁ := by
    change Q'₀ = Q₀
    rw [hQ'₀_eq, hQ₀_eq, hv₂_eq_u, show u' = u + u₃ by simp [u₃], hu₃_val]
    simp only [Algebra.smul_def, map_ofNat]
    ring
  have h0 := (Fintype.linearIndependent_iff.mp hR_li) ![c₁, -c₂] (by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul]
    linear_combination -hQQ'_eq) 0
  exact hc₁0 h0

/-- **Corollary 4.3 (`cor:unique-T`)**: literal specialization of `unique_radical_third_of_subspace`
to `V = minSpace Q ⊔ minSpace Q'`. -/
theorem unique_radical_third {n : ℕ} {P Q Q' T T' : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous 2) (hQ : Q.IsHomogeneous 2) (hQ' : Q'.IsHomogeneous 2)
    (hT : T.IsHomogeneous 2) (hT' : T'.IsHomogeneous 2)
    (hP_irr : Irreducible P) (hQ_irr : Irreducible Q) (hQ'_irr : Irreducible Q')
    (hQQ'_li : LinearIndependent ℂ ![Q, Q'])
    (hTP_li : LinearIndependent ℂ ![T, P]) (hTQ_li : LinearIndependent ℂ ![T, Q])
    (hT'P_li : LinearIndependent ℂ ![T', P]) (hT'Q'_li : LinearIndependent ℂ ![T', Q'])
    (hP_id : P ∈ idealOf (minSpace Q ⊔ minSpace Q'))
    (hP_not : ¬ minSpace P ≤ minSpace Q ⊔ minSpace Q')
    (hTrad : T ∈ (Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) ℂ))).radical)
    (hT'rad : T' ∈ (Ideal.span ({P, Q'} : Set (MvPolynomial (Fin n) ℂ))).radical) :
    T ≠ T' ∧ ¬ minSpace T ≤ minSpace Q ⊔ minSpace Q' ∧
      ¬ minSpace T' ≤ minSpace Q ⊔ minSpace Q' := by
  have hV : minSpace Q ⊔ minSpace Q' ≤ LinearForms n :=
    sup_le (minSpace_le_linearForms hQ) (minSpace_le_linearForms hQ')
  have h1 := unique_radical_third_of_subspace hV hP hQ hQ' hT hP_irr hQ_irr hQ'_irr
    le_sup_left le_sup_right hP_id hP_not hQQ'_li hTP_li hTQ_li hTrad
  have hQ'Q_li : LinearIndependent ℂ ![Q', Q] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := (Fintype.linearIndependent_iff.mp hQQ'_li) ![c 1, c 0] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc ⊢
      rw [add_comm]; exact hc)
    intro i; fin_cases i
    · exact h0 1
    · exact h0 0
  have h2 := unique_radical_third_of_subspace hV hP hQ' hQ hT' hP_irr hQ'_irr hQ_irr
    le_sup_right le_sup_left hP_id hP_not hQ'Q_li hT'P_li hT'Q'_li hT'rad
  refine ⟨fun heq => h1.2 (heq ▸ hT'rad), h1.1, h2.1⟩

/-! ### Corollary 4.4 (`cor:case-3-strong`) and compiling counterexample without irreducibility -/

/-- **Corollary 4.4 (`cor:case-3-strong`, repaired)**: for irreducible homogeneous quadratics
`A, B` and a homogeneous quadratic `C ∈ √⟨A, B⟩`, either `StructureCaseI A B C`, or
`StructureCaseII A B`, or `StructureCaseIII A B C` holds together with either `Lin(A) ⊆ Lin(B)` or
the strengthened normal form of `cla:case3-strong` (up to nonzero scalars `cB, cC`). -/
theorem shpilka_structure_theorem_strong {n : ℕ} {A B C : MvPolynomial (Fin n) ℂ}
    (hA : A.IsHomogeneous 2) (hB : B.IsHomogeneous 2) (hC : C.IsHomogeneous 2)
    (hA_irr : Irreducible A) (hB_irr : Irreducible B)
    (hCrad : C ∈ (Ideal.span ({A, B} : Set (MvPolynomial (Fin n) ℂ))).radical) :
    StructureCaseI A B C ∨ StructureCaseII A B ∨
      (StructureCaseIII A B C ∧
        (minSpace A ≤ minSpace B ∨
          ∃ (ℓ₁ ℓ₂ a b : MvPolynomial (Fin n) ℂ) (cB cC α β : ℂ),
            ℓ₁ ∈ LinearForms n ∧ ℓ₂ ∈ LinearForms n ∧
            a ∈ LinearForms n ∧ b ∈ LinearForms n ∧
            cB ≠ 0 ∧ cC ≠ 0 ∧
            A = ℓ₁ * a + ℓ₂ ^ 2 ∧
            cB • B = ℓ₁ * b - ℓ₂ ^ 2 ∧
            cC • C = ℓ₂ * (a + b) + α • A + β • B)) := by
  by_cases h1 : StructureCaseI A B C
  · exact Or.inl h1
  by_cases h2 : StructureCaseII A B
  · exact Or.inr (Or.inl h2)
  have h3 : StructureCaseIII A B C :=
    ((shpilka_structure_theorem hA hB hC hCrad).resolve_left h1).resolve_left h2
  right; right
  refine ⟨h3, ?_⟩
  by_cases hMS : minSpace A ≤ minSpace B
  · exact Or.inl hMS
  · right
    rcases h3 with ⟨v₁, hv₁, v₂, hv₂, hA_id, hB_id, hC_id⟩
    obtain ⟨ℓ₁, ℓ₂, a, b, cB, cC, α, β, hℓ₁_sp, hℓ₂_sp, ha, hb, hcB0, hcC0, hA_eq, hB_eq, hC_eq⟩ :=
      structure_case_iii_strong hA hB hC hA_irr hB_irr hCrad h1 hv₁ hv₂ hA_id hB_id hC_id hMS
    have hℓ₁ : ℓ₁ ∈ LinearForms n := by
      rcases Submodule.mem_span_pair.mp hℓ₁_sp with ⟨x, y, rfl⟩
      exact add_mem (Submodule.smul_mem _ _ hv₁) (Submodule.smul_mem _ _ hv₂)
    have hℓ₂ : ℓ₂ ∈ LinearForms n := by
      rcases Submodule.mem_span_pair.mp hℓ₂_sp with ⟨x, y, rfl⟩
      exact add_mem (Submodule.smul_mem _ _ hv₁) (Submodule.smul_mem _ _ hv₂)
    exact ⟨ℓ₁, ℓ₂, a, b, cB, cC, α, β, hℓ₁, hℓ₂, ha, hb, hcB0, hcC0, hA_eq, hB_eq, hC_eq⟩

/-- Compiling counterexample showing that the literal statement of Corollary 4.4
(`cor:case-3-strong`, `main-amir.tex:1200-1215`) fails without assuming irreducibility of `B`:
taking `A = X 0 * X 2 + X 1 * X 3` (irreducible, `dim Lin(A) = 4`), `B = X 0 * X 1` (reducible,
`dim Lin(B) = 2`), and `C = X 0 * X 2` in `ℂ[x₀, x₁, x₂, x₃]`, we have `C² ∈ ⟨A, B⟩` (hence
`C ∈ √⟨A, B⟩`), none of Case (i), Case (ii), or `Lin(A) ⊆ Lin(B)` holds, yet `A` cannot equal
`ℓ₁ * a + ℓ₂ ^ 2` (even up to a nonzero scalar) because `dim Lin(ℓ₁ * a + ℓ₂ ^ 2) ≤ 3 < 4`. -/
theorem case_3_strong_counterexample_reducible :
    ∃ A B C : MvPolynomial (Fin 4) ℂ,
      A.IsHomogeneous 2 ∧ B.IsHomogeneous 2 ∧ C.IsHomogeneous 2 ∧
      C ∈ (Ideal.span ({A, B} : Set (MvPolynomial (Fin 4) ℂ))).radical ∧
      ¬ StructureCaseI A B C ∧ ¬ StructureCaseII A B ∧
      ¬ minSpace A ≤ minSpace B ∧
      ∀ (ℓ₁ ℓ₂ a : MvPolynomial (Fin 4) ℂ) (cA : ℂ),
        ℓ₁ ∈ LinearForms 4 → ℓ₂ ∈ LinearForms 4 → a ∈ LinearForms 4 → cA ≠ 0 →
        cA • A ≠ ℓ₁ * a + ℓ₂ ^ 2 := by
  let A : MvPolynomial (Fin 4) ℂ := X 0 * X 2 + X 1 * X 3
  let B : MvPolynomial (Fin 4) ℂ := X 0 * X 1
  let C : MvPolynomial (Fin 4) ℂ := X 0 * X 2
  have hA : A.IsHomogeneous 2 :=
    ((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 2)).add
      ((isHomogeneous_X ℂ 1).mul (isHomogeneous_X ℂ 3))
  have hB : B.IsHomogeneous 2 := (isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 1)
  have hC : C.IsHomogeneous 2 := (isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 2)
  have hmsA : minSpace A = LinearForms 4 := by
    refine le_antisymm (minSpace_le_linearForms hA) ?_
    intro f hf
    rw [← mkLinearForm_linearVec hf, mkLinearForm_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hXi : (X i : MvPolynomial (Fin 4) ℂ) ∈ minSpace A := by
      fin_cases i
      · have : pderiv (2 : Fin 4) A = X 0 := by simp [A, pderiv_X]
        exact this ▸ Submodule.subset_span ⟨2, rfl⟩
      · have : pderiv (3 : Fin 4) A = X 1 := by simp [A, pderiv_X]
        exact this ▸ Submodule.subset_span ⟨3, rfl⟩
      · have : pderiv (0 : Fin 4) A = X 2 := by simp [A, pderiv_X]
        exact this ▸ Submodule.subset_span ⟨0, rfl⟩
      · have : pderiv (1 : Fin 4) A = X 3 := by simp [A, pderiv_X]
        exact this ▸ Submodule.subset_span ⟨1, rfl⟩
    rw [C_mul']
    exact Submodule.smul_mem _ _ hXi
  have hdimA : Module.finrank ℂ (minSpace A) = 4 := by rw [hmsA, linearForms_finrank]
  refine ⟨A, B, C, hA, hB, hC, ?_, ?_, ?_, ?_, ?_⟩
  · -- `C ^ 2 = C * A - (X 2 * X 3) * B ∈ Ideal.span {A, B}`.
    refine ⟨2, ?_⟩
    have heq : C ^ 2 = C * A - (X 2 * X 3) * B := by simp only [A, B, C]; ring
    rw [heq]
    exact Ideal.sub_mem _
      (Ideal.mul_mem_left _ C (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ (X 2 * X 3) (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  · -- `¬ StructureCaseI A B C`.
    intro h1
    rcases Submodule.mem_span_pair.mp h1 with ⟨α, β, heq⟩
    have h13 := congrArg (eval ![0, 1, 0, 1]) heq
    simp only [A, B, C, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_add, map_mul, eval_C,
      eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_add,
      mul_one, add_zero] at h13
    have h02 := congrArg (eval ![1, 0, 1, 0]) heq
    simp only [A, B, C, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_add, map_mul, eval_C,
      eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero,
      mul_one, h13] at h02
    exact zero_ne_one h02
  · -- `¬ StructureCaseII A B`: every nontrivial `α • A + β • B` has `finrank (minSpace _) ≥ 2`.
    rintro ⟨α, β, hne, ℓ, hℓ, heq⟩
    have hℓ_dim : Module.finrank ℂ (minSpace (ℓ ^ 2)) ≤ 1 := by
      have hle : minSpace (ℓ ^ 2) ≤ Submodule.span ℂ ({ℓ} : Set _) := by
        rw [sq]
        exact (minSpace_mul_le hℓ hℓ).trans
          (by rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> exact Submodule.subset_span rfl)
      have := finiteDimensional_of_le_linearForms
        (by rw [Submodule.span_singleton_le_iff_mem]; exact hℓ)
      have hsp : Module.finrank ℂ (Submodule.span ℂ ({ℓ} : Set (MvPolynomial (Fin 4) ℂ))) ≤ 1 := by
        have hcoe : (({ℓ} : Finset (MvPolynomial (Fin 4) ℂ)) : Set _) = {ℓ} := by simp
        rw [← hcoe]
        exact (finrank_span_finset_le_card _).trans (by simp)
      exact (Submodule.finrank_mono hle).trans hsp
    have hcomb_dim : 2 ≤ Module.finrank ℂ (minSpace (α • A + β • B)) := by
      by_cases hα : α = 0
      · have hβ : β ≠ 0 := hne.resolve_left (not_not.mpr hα)
        rw [hα, zero_smul, zero_add, minSpace_smul hβ B,
          minSpace_mul_eq_span (isHomogeneous_X ℂ 0) (isHomogeneous_X ℂ 1) (X_ne_zero 0)
            (X_ne_zero 1)]
        have hli : LinearIndependent ℂ ![(X 0 : MvPolynomial (Fin 4) ℂ), X 1] := by
          rw [Fintype.linearIndependent_iff]
          intro c hc i
          have h0 := congrArg (eval (Pi.single (0 : Fin 4) 1)) hc
          have h1 := congrArg (eval (Pi.single (1 : Fin 4) 1)) hc
          fin_cases i
          · simpa [Fin.sum_univ_two, Algebra.smul_def] using h0
          · simpa [Fin.sum_univ_two, Algebra.smul_def] using h1
        have hrg : Set.range ![(X 0 : MvPolynomial (Fin 4) ℂ), X 1] = {X 0, X 1} := by
          ext z
          simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto
        rw [← hrg, finrank_span_eq_card hli, Fintype.card_fin]
      · have hpd2 : pderiv (2 : Fin 4) (α • A + β • B) = α • X 0 := by simp [A, B, pderiv_X]
        have hpd3 : pderiv (3 : Fin 4) (α • A + β • B) = α • X 1 := by simp [A, B, pderiv_X]
        have hsub : Submodule.span ℂ ({X 0, X 1} : Set (MvPolynomial (Fin 4) ℂ)) ≤
            minSpace (α • A + β • B) := by
          rw [Submodule.span_le]
          rintro _ (rfl | rfl)
          · have h1 : (X 0 : MvPolynomial (Fin 4) ℂ) = α⁻¹ • pderiv 2 (α • A + β • B) := by
              rw [hpd2, smul_smul, inv_mul_cancel₀ hα, one_smul]
            rw [h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
          · have h1 : (X 1 : MvPolynomial (Fin 4) ℂ) = α⁻¹ • pderiv 3 (α • A + β • B) := by
              rw [hpd3, smul_smul, inv_mul_cancel₀ hα, one_smul]
            rw [h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩)
        have hli : LinearIndependent ℂ ![(X 0 : MvPolynomial (Fin 4) ℂ), X 1] := by
          rw [Fintype.linearIndependent_iff]
          intro c hc i
          have h0 := congrArg (eval (Pi.single (0 : Fin 4) 1)) hc
          have h1 := congrArg (eval (Pi.single (1 : Fin 4) 1)) hc
          fin_cases i
          · simpa [Fin.sum_univ_two, Algebra.smul_def] using h0
          · simpa [Fin.sum_univ_two, Algebra.smul_def] using h1
        have hrg : Set.range ![(X 0 : MvPolynomial (Fin 4) ℂ), X 1] = {X 0, X 1} := by
          ext z
          simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto
        have := finiteDimensional_of_le_linearForms
          (minSpace_le_linearForms ((Submodule.smul_mem (QuadForms 4) α hA).add
            (Submodule.smul_mem (QuadForms 4) β hB)))
        have hle := Submodule.finrank_mono hsub
        rw [← hrg, finrank_span_eq_card hli, Fintype.card_fin] at hle
        exact hle
    rw [heq] at hcomb_dim
    omega
  · -- `¬ minSpace A ≤ minSpace B`.
    intro hle
    have hmsB : minSpace B ≤ Submodule.span ℂ ({X 0, X 1} : Set (MvPolynomial (Fin 4) ℂ)) :=
      minSpace_mul_le (isHomogeneous_X ℂ 0) (isHomogeneous_X ℂ 1)
    have hU : Submodule.span ℂ ({X 0, X 1} : Set (MvPolynomial (Fin 4) ℂ)) ≤ LinearForms 4 := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> exact isHomogeneous_X ℂ _
    have := finiteDimensional_of_le_linearForms hU
    have hdimU : Module.finrank ℂ (Submodule.span ℂ ({X 0, X 1} : Set (MvPolynomial (Fin 4) ℂ))) ≤
        2 := by
      classical
      let s : Finset (MvPolynomial (Fin 4) ℂ) := {X 0, X 1}
      have hcoe : (s : Set (MvPolynomial (Fin 4) ℂ)) = {X 0, X 1} := by simp [s]
      rw [← hcoe]
      exact (finrank_span_finset_le_card s).trans ((Finset.card_insert_le _ _).trans (by simp))
    have hle' := Submodule.finrank_mono (hle.trans hmsB)
    omega
  · -- `cA • A ≠ ℓ₁ * a + ℓ₂ ^ 2` by comparing `finrank (minSpace _)`.
    intro ℓ₁ ℓ₂ a cA hℓ₁ hℓ₂ ha hcA heq
    have hle : minSpace (ℓ₁ * a + ℓ₂ ^ 2) ≤ Submodule.span ℂ ({ℓ₁, a, ℓ₂} : Set _) := by
      refine (minSpace_add_le _ _).trans (sup_le ?_ ?_)
      · exact (minSpace_mul_le hℓ₁ ha).trans
          (Submodule.span_mono (by rintro _ (rfl | rfl) <;> simp))
      · rw [sq]
        exact (minSpace_mul_le hℓ₂ hℓ₂).trans
          (Submodule.span_mono (by rintro _ (rfl | rfl) <;> simp))
    have hU : Submodule.span ℂ ({ℓ₁, a, ℓ₂} : Set (MvPolynomial (Fin 4) ℂ)) ≤ LinearForms 4 := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl) <;> assumption
    have := finiteDimensional_of_le_linearForms hU
    have hdim3 : Module.finrank ℂ (Submodule.span ℂ ({ℓ₁, a, ℓ₂} : Set (MvPolynomial (Fin 4) ℂ))) ≤
        3 := by
      classical
      let s : Finset (MvPolynomial (Fin 4) ℂ) := {ℓ₁, a, ℓ₂}
      have hcoe : (s : Set (MvPolynomial (Fin 4) ℂ)) = {ℓ₁, a, ℓ₂} := by simp [s]
      rw [← hcoe]
      exact (finrank_span_finset_le_card s).trans ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1))
    have hdim_rhs := (Submodule.finrank_mono hle).trans hdim3
    rw [← heq, minSpace_smul hcA A, hdimA] at hdim_rhs
    omega

end Papers.arxiv_2202_04932

end
