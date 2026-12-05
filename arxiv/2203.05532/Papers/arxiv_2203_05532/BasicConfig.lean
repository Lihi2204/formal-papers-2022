module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhibhav Garg, Rafael Oliveira, Akash
   Sengupta, "Robust Radical Sylvester-Gallai Theorem for Quadratics", arXiv:2203.05532,
   https://arxiv.org/abs/2203.05532. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05532.Reduction

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Base Configuration LCC Bound (`sg-proof.tex`, §5.5, Part 2)

Formalizes Case 4 (`lcc_case_linear_quad`) and **Lemma (,
`sg-proof.tex:101-176`)** (`basic_sg_configuration`) of `arXiv:2203.05532`, combining Cases 1–4
with `[BDWY11]` (`barak_dvir_wigderson_yehudayoff_lcc_bound`) to lift a `O(1 / δ ^ 27)`-dimensional
linear subspace `U ≤ linearForms σ K` with `F ⊆ (V.addLinear hU).subalgebra`.
-/

public section

noncomputable section

universe u v

namespace Papers.arxiv_2203_05532

open MvPolynomial PaperLib Module

section BasicSGConfigPart2

/-- Helper: Case 4 (`ℓ ∈ F₁ \ V.subalgebra`, `≥ (δ / 4) * F.card` quadratic SG neighbors) of
`basic_sg_configuration`. -/
private lemma lcc_case_linear_quad {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {δ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    {V : GradedPair σ K} (hcl : IsCleanSpace 17 ((δ / 1000) ^ 3) F V)
    (huniv : ∀ Q ∈ F, Q ∈ V.subalgebra ∨ IsUnivariateOver V Q)
    {zForm : MvPolynomial σ K → MvPolynomial σ K}
    (hzForm_lin : ∀ Q ∈ F, Q ∉ V.subalgebra → zForm Q ∈ linearForms σ K)
    (hzForm_span : ∀ Q (hQ : Q ∈ F) (hnot : Q ∉ V.subalgebra),
      relLinQuot V Q = K ∙ V.toLinearQuot (hzForm_lin Q hQ hnot))
    (hzForm_aug : ∀ Q (hQ : Q ∈ F) (hnot : Q ∉ V.subalgebra),
      Q ∈ (V.addLinear
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (hzForm_lin Q hQ hnot))).subalgebra)
    {ℓ : MvPolynomial σ K} (hℓF : ℓ ∈ F) (hℓF1 : ℓ ∈ F1 F) (hℓ_not : ℓ ∉ V.subalgebra)
    (hcard_ge : (δ / 4) * (F.card : ℝ) ≤ ((F2Rel F ℓ).card : ℝ))
    {ΓF : Finset (MvPolynomial σ K)}
    (hΓ : (ΓF.card : ℝ) ≤ (δ / 1000) ^ 3 / 4 * (F.card : ℝ)) :
    ∃ (A : MvPolynomial σ K) (hAF : A ∈ F) (hAnot : A ∉ V.subalgebra), A ∉ ΓF ∧
      ∃ (B : MvPolynomial σ K) (hBF : B ∈ F) (hBnot : B ∉ V.subalgebra), B ∉ ΓF ∧
        V.toLinearQuot (hzForm_lin ℓ hℓF hℓ_not) ∈
          Submodule.span K ({V.toLinearQuot (hzForm_lin A hAF hAnot),
            V.toLinearQuot (hzForm_lin B hBF hBnot)} : Set (LinearQuot V)) := by
  classical
  set γ := (δ / 1000) ^ 3
  set lam := γ / 4
  have hδ0 : 0 < δ := (isDeltaRadSG2Config_iff.mp hcfg).1
  have hδ1 : δ ≤ 1 := (isDeltaRadSG2Config_iff.mp hcfg).2.1
  have hrob : IsRobustSpace 17 V := (isCleanSpace_iff.mp hcl).2.2.2.1
  have hℓ_lin : ℓ ∈ linearForms σ K := (Finset.mem_filter.mp hℓF1).2
  have hℓ_notV : ℓ ∉ V.V₁ := fun h ↦ hℓ_not (V.V₁_le_subalgebra h)
  have hFne : F.Nonempty := ⟨ℓ, hℓF⟩
  have hℓ_univ : IsUnivariateOver V ℓ := (huniv ℓ hℓF).resolve_left hℓ_not
  let Zspan : Submodule K (MvPolynomial σ K) := K ∙ ℓ
  have hZspan_lin : Zspan ≤ linearForms σ K := by
    rw [Submodule.span_le, Set.singleton_subset_iff]; exact hℓ_lin
  have hZspan_dim : Module.finrank K Zspan ≤ 8 := by
    have h1 := finrank_span_le_card (R := K) ({ℓ} : Set (MvPolynomial σ K))
    have h2 : (({ℓ} : Set (MvPolynomial σ K)).toFinset).card ≤ 1 := by simp
    exact (h1.trans h2).trans (by omega)
  have hbad_lt : ((cleanBadSet V hZspan_lin F).card : ℝ) < γ * (F.card : ℝ) :=
    hcl.card_cleanBadSet_lt hFne hZspan_lin hZspan_dim
  -- Split off `BadNR := {Q ∈ F2Rel F ℓ | ¬ (Ideal.span {Q, ℓ}).IsRadical}`.
  let BadNR := (F2Rel F ℓ).filter fun Q ↦ ¬ (Ideal.span ({Q, ℓ} : Set (MvPolynomial σ K))).IsRadical
  have hBadNR_lt : (BadNR.card : ℝ) < γ * (F.card : ℝ) := by
    have hsub : BadNR ⊆ cleanBadSet V hZspan_lin F := by
      intro Q hQ
      have hQRel := (Finset.mem_filter.mp hQ).1
      have hnr := (Finset.mem_filter.mp hQ).2
      have hQF2 := (Finset.mem_filter.mp hQRel).1
      have hQF := (Finset.mem_filter.mp hQF2).1
      have hQq := (Finset.mem_filter.mp hQF2).2
      have hQirr : Irreducible Q := (isDeltaRadSG2Config_iff.mp hcfg).2.2.1 Q hQF
      obtain ⟨hrk2, -, hℓ_in_lin⟩ :=
        (irreducible_quad_not_isRadical_span_pair hQq hQirr).1 ⟨ℓ, hℓ_lin, hnr⟩
      have hℓ_old : ℓ ∈ linSpaceOld Q := by
        have h1 := hℓ_in_lin ℓ hℓ_lin hnr
        rw [linSpace_of_mem_quadForms hQq, hrk2] at h1
        simpa using h1
      have hQnot : Q ∉ V.subalgebra := fun hQV ↦ hℓ_notV (linSpaceOld_le_of_mem_adjoin V.hV₁
        (lowRank_quad_in_robust_subalgebra hrob hQq hQV (by omega)) hℓ_old)
      have hQuniv : IsUnivariateOver V Q := (huniv Q hQF).resolve_left hQnot
      have hzQ_lin := hzForm_lin Q hQF hQnot
      have hzQ_span_le : K ∙ zForm Q ≤ linearForms σ K := by
        rw [Submodule.span_le, Set.singleton_subset_iff]; exact hzQ_lin
      have hVz_rob : IsRobustSpace 16 (V.addLinear hzQ_span_le) :=
        (IsRobustSpace.addLinear hrob hzQ_span_le).mono (by
          have h1 := finrank_span_le_card (R := K) ({zForm Q} : Set (MvPolynomial σ K))
          have h2 : (({zForm Q} : Set (MvPolynomial σ K)).toFinset).card ≤ 1 := by simp
          omega)
      have hℓ_sup : ℓ ∈ V.V₁ ⊔ (K ∙ zForm Q) :=
        linSpaceOld_le_of_mem_adjoin (sup_le V.hV₁ hzQ_span_le)
          (lowRank_quad_in_robust_subalgebra hVz_rob hQq (hzForm_aug Q hQF hQnot) (by omega)) hℓ_old
      rcases Submodule.mem_sup.mp hℓ_sup with ⟨v₀, hv₀, u₀, hu₀, hvu⟩
      obtain ⟨c₀, rfl⟩ := Submodule.mem_span_singleton.mp hu₀
      have hc₀0 : c₀ ≠ 0 := by
        rintro rfl; rw [zero_smul, add_zero] at hvu; exact hℓ_notV (hvu ▸ hv₀)
      have hzQ_in : zForm Q ∈ V.V₁ ⊔ Zspan := by
        have heq : zForm Q = c₀⁻¹ • (ℓ - v₀) := by
          have h1 : c₀ • zForm Q = ℓ - v₀ := by rw [← hvu]; abel
          rw [← h1, inv_smul_smul₀ hc₀0]
        rw [heq]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self ℓ))
            (Submodule.mem_sup_left hv₀))
      exact mem_cleanBadSet_of_univ_mem_addLinear hZspan_lin hQF (Or.inr hQq) hQuniv
        (mem_addLinear_span_of_zForm_mem (hzA := hzQ_lin) hℓ_lin (hzForm_aug Q hQF hQnot) hzQ_in)
    exact lt_of_le_of_lt (Nat.cast_le.mpr (Finset.card_le_card hsub)) hbad_lt
  -- On `Srad := F2Rel F ℓ \ BadNR`, `(Q, ℓ)` is radical, so the third form `H ∈ (Q, ℓ) ∩ F` lies
  -- in `F2 F` and satisfies `H = c • Q + ℓ * h` (`c ≠ 0`, `h ∈ S_1`, `h ≠ 0`).
  let Srad := F2Rel F ℓ \ BadNR
  have hex_R : ∀ Q ∈ Srad, ∃ H ∈ F2 F, H ≠ ℓ ∧ H ≠ Q ∧
      ∃ (c : K) (h : MvPolynomial σ K), c ≠ 0 ∧ h ∈ linearForms σ K ∧ h ≠ 0 ∧
        H = c • Q + ℓ * h := by
    intro Q hQ
    have hQRel := (Finset.mem_sdiff.mp hQ).1
    have hrad : (Ideal.span ({Q, ℓ} : Set (MvPolynomial σ K))).IsRadical := by
      by_contra hnr
      exact (Finset.mem_sdiff.mp hQ).2 (Finset.mem_filter.mpr ⟨hQRel, hnr⟩)
    have hQF2 := (Finset.mem_filter.mp hQRel).1
    have hQF := (Finset.mem_filter.mp hQF2).1
    have hQq := (Finset.mem_filter.mp hQF2).2
    obtain ⟨-, H, hHF, hHℓ, hHQ, hHrad⟩ := (Finset.mem_filter.mp hQRel).2
    have hpair_comm : ({ℓ, Q} : Set (MvPolynomial σ K)) = {Q, ℓ} := Set.pair_comm ℓ Q
    rw [hpair_comm, hrad.radical] at hHrad
    obtain ⟨r₁, r₂, hr⟩ := Ideal.mem_span_pair.mp hHrad
    have hH2 : H ∈ quadForms σ K := by
      rcases (isDeltaRadSG2Config_iff.mp hcfg).2.2.2.1 H hHF with hH1 | hH2
      · exfalso
        have hcomp := congrArg (homogeneousComponent 1) hr
        have hQ_hom : Q.IsHomogeneous 2 := hQq
        have hℓ_hom : ℓ.IsHomogeneous 1 := hℓ_lin
        have hH_hom : H.IsHomogeneous 1 := hH1
        rw [map_add, hQ_hom.homogeneousComponent_mul_right r₁ 1,
          hℓ_hom.homogeneousComponent_mul_right r₂ 1, homogeneousComponent_eq_self hH_hom] at hcomp
        simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte, le_refl, zero_add] at hcomp
        exact (isDeltaRadSG2Config_iff.mp hcfg).2.2.2.2.1 H hHF ℓ hℓF hHℓ
          (hcomp.symm ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton ℓ)))
      · exact hH2
    have hcomp := congrArg (homogeneousComponent 2) hr
    have hQ_hom : Q.IsHomogeneous 2 := hQq
    have hℓ_hom : ℓ.IsHomogeneous 1 := hℓ_lin
    have hH_hom : H.IsHomogeneous 2 := hH2
    rw [map_add, hQ_hom.homogeneousComponent_mul_right r₁ 2,
      hℓ_hom.homogeneousComponent_mul_right r₂ 2, homogeneousComponent_eq_self hH_hom] at hcomp
    simp only [le_refl, ↓reduceIte, Nat.sub_self, show 1 ≤ 2 by omega,
      homogeneousComponent_zero, ← MvPolynomial.constantCoeff_eq,
      ← MvPolynomial.smul_eq_C_mul] at hcomp
    set c := constantCoeff r₁
    set h := homogeneousComponent 1 r₂
    have hh_lin : h ∈ linearForms σ K := homogeneousComponent_isHomogeneous 1 r₂
    have hH_eq : H = c • Q + ℓ * h := by
      have h1 : H = c • Q + h * ℓ := by
        simpa only [MvPolynomial.smul_eq_C_mul] using hcomp.symm
      rw [h1, mul_comm h ℓ]
    have hc0 : c ≠ 0 := by
      intro hc; rw [hc, zero_smul, zero_add] at hH_eq
      exact (isDeltaRadSG2Config_iff.mp hcfg).2.2.2.2.1 H hHF ℓ hℓF hHℓ
        (hH_eq ▸ Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton ℓ)))
    have hh0 : h ≠ 0 := by
      intro hh; rw [hh, mul_zero, add_zero] at hH_eq
      have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hQF hHF hHQ.symm
      exact (linearIndependent_pair_iff_not_proportional
        ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 Q hQF).ne_zero).mp hind c hH_eq
    exact ⟨H, Finset.mem_filter.mpr ⟨hHF, hH2⟩, hHℓ, hHQ, c, h, hc0, hh_lin, hh0, hH_eq⟩
  let Rof : MvPolynomial σ K → MvPolynomial σ K := fun Q ↦
    if hQ : Q ∈ Srad then (hex_R Q hQ).choose else 0
  have hRof_spec : ∀ Q (hQ : Q ∈ Srad),
      Rof Q ∈ F2 F ∧ Rof Q ≠ ℓ ∧ Rof Q ≠ Q ∧
      ∃ (c : K) (h : MvPolynomial σ K), c ≠ 0 ∧ h ∈ linearForms σ K ∧ h ≠ 0 ∧
        Rof Q = c • Q + ℓ * h := by
    intro Q hQ
    simpa only [Rof, hQ, ↓reduceDIte] using (hex_R Q hQ).choose_spec
  -- Helper: if `A ∈ F2 F` satisfies `A - G = ℓ * u` with `G ∈ V.subalgebra ∩ S_2`, `u ∈ S_1`, `u ≠
  -- 0`,
  -- then `A ∉ V.subalgebra` and `zForm A ∈ V.V₁ ⊔ Zspan`.
  have hdiff_ℓ_forces_bad : ∀ {A G u : MvPolynomial σ K}, A ∈ F2 F →
      G ∈ V.subalgebra → G ∈ quadForms σ K → u ∈ linearForms σ K → u ≠ 0 →
      A - G = ℓ * u → A ∉ V.subalgebra ∧ A ∈ cleanBadSet V hZspan_lin F := by
    intro A G u hAF2 hGV hGq hu hu0 hdiff
    have hAF := (Finset.mem_filter.mp hAF2).1
    have hAq := (Finset.mem_filter.mp hAF2).2
    have hℓu_ne : ℓ * u ≠ 0 := mul_ne_zero
      ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 ℓ hℓF).ne_zero hu0
    have hℓu_q : ℓ * u ∈ quadForms σ K := mul_mem_quadForms hℓ_lin hu
    have hℓu_rk1 : quadRank (ℓ * u) = 1 :=
      (quadRank_eq_one_iff hℓu_q).mpr ⟨hℓu_ne, ℓ, hℓ_lin, u, hu, rfl⟩
    have hdec : IsQuadDecomp (ℓ * u) 1 ![ℓ] ![u] :=
      ⟨fun i ↦ by fin_cases i; exact hℓ_lin, fun i ↦ by fin_cases i; exact hu, by simp⟩
    have hℓ_old : ℓ ∈ linSpaceOld (ℓ * u) :=
      minimal_repr_span_eq_linSpaceOld_of_eq hdec hℓu_rk1 ▸ Submodule.subset_span (Or.inl ⟨0, rfl⟩)
    have hAnot : A ∉ V.subalgebra := fun hAV ↦ by
      have hℓu_alg : ℓ * u ∈ V.subalgebra := hdiff ▸ Subalgebra.sub_mem _ hAV hGV
      exact hℓ_notV (linSpaceOld_le_of_mem_adjoin V.hV₁
        (lowRank_quad_in_robust_subalgebra hrob hℓu_q hℓu_alg (by omega)) hℓ_old)
    have hAuniv := (huniv A hAF).resolve_left hAnot
    have hzA_lin := hzForm_lin A hAF hAnot
    have hzA_span_le : K ∙ zForm A ≤ linearForms σ K := by
      rw [Submodule.span_le, Set.singleton_subset_iff]; exact hzA_lin
    have hVz_rob : IsRobustSpace 16 (V.addLinear hzA_span_le) :=
      (IsRobustSpace.addLinear hrob hzA_span_le).mono (by
        have h1 := finrank_span_le_card (R := K) ({zForm A} : Set (MvPolynomial σ K))
        have h2 : (({zForm A} : Set (MvPolynomial σ K)).toFinset).card ≤ 1 := by simp
        omega)
    have hℓu_aug : ℓ * u ∈ (V.addLinear hzA_span_le).subalgebra :=
      hdiff ▸ Subalgebra.sub_mem _ (hzForm_aug A hAF hAnot) (V.subalgebra_le_addLinear _ hGV)
    have hℓ_sup : ℓ ∈ V.V₁ ⊔ (K ∙ zForm A) :=
      linSpaceOld_le_of_mem_adjoin (sup_le V.hV₁ hzA_span_le)
        (lowRank_quad_in_robust_subalgebra hVz_rob hℓu_q hℓu_aug (by omega)) hℓ_old
    rcases Submodule.mem_sup.mp hℓ_sup with ⟨v₀, hv₀, u₀, hu₀, hvu⟩
    obtain ⟨c₀, rfl⟩ := Submodule.mem_span_singleton.mp hu₀
    have hc₀0 : c₀ ≠ 0 := by rintro rfl; rw [zero_smul, add_zero] at hvu; exact hℓ_notV (hvu ▸ hv₀)
    have hzA_in : zForm A ∈ V.V₁ ⊔ Zspan := by
      have heq : zForm A = c₀⁻¹ • (ℓ - v₀) := by
        have h1 : c₀ • zForm A = ℓ - v₀ := by rw [← hvu]; abel
        rw [← h1, inv_smul_smul₀ hc₀0]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self ℓ))
          (Submodule.mem_sup_left hv₀))
    exact ⟨hAnot, mem_cleanBadSet_of_univ_mem_addLinear hZspan_lin hAF (Or.inr hAq) hAuniv
      (mem_addLinear_span_of_zForm_mem (hzA := hzA_lin) hℓ_lin (hzForm_aug A hAF hAnot) hzA_in)⟩
  let BadV := Srad.filter fun Q ↦ Q ∈ V.subalgebra
  let BadCol := Srad.filter fun Q ↦ Q ∉ V.subalgebra ∧ zForm Q ∈ V.V₁ ⊔ Zspan
  have hBadV_lt : (BadV.card : ℝ) < γ * (F.card : ℝ) := by
    have hinj : Set.InjOn Rof (BadV : Set (MvPolynomial σ K)) := by
      intro Q₁ hQ₁ Q₂ hQ₂ heq
      by_contra hne
      obtain ⟨-, -, -, c₁, h₁, hc₁0, hh₁, -, hR₁⟩ := hRof_spec Q₁ (Finset.mem_filter.mp hQ₁).1
      obtain ⟨-, -, -, c₂, h₂, hc₂0, hh₂, -, hR₂⟩ := hRof_spec Q₂ (Finset.mem_filter.mp hQ₂).1
      have hQ₁V := (Finset.mem_filter.mp hQ₁).2
      have hQ₂V := (Finset.mem_filter.mp hQ₂).2
      have hQ₁F : Q₁ ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hQ₁).1).1).1).1
      have hQ₂F : Q₂ ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hQ₂).1).1).1).1
      have hdiff : ℓ * (h₁ - h₂) = c₂ • Q₂ - c₁ • Q₁ := by
        have h1 : c₁ • Q₁ + ℓ * h₁ = c₂ • Q₂ + ℓ * h₂ := by rw [← hR₁, heq, hR₂]
        simp only [MvPolynomial.smul_eq_C_mul] at h1 ⊢; linear_combination h1
      have hh_ne : h₁ - h₂ ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hdiff
        have hQ_eq : Q₁ = (c₁⁻¹ * c₂) • Q₂ := by
          have h1 : c₁ • Q₁ = c₂ • Q₂ := (sub_eq_zero.mp hdiff.symm).symm
          calc
            Q₁ = c₁⁻¹ • (c₁ • Q₁) := (inv_smul_smul₀ hc₁0 _).symm
            _ = (c₁⁻¹ * c₂) • Q₂ := by rw [h1, smul_smul]
        have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hQ₂F hQ₁F (Ne.symm hne)
        exact (linearIndependent_pair_iff_not_proportional
          ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 Q₂ hQ₂F).ne_zero).mp hind _ hQ_eq
      have hℓu_q : ℓ * (h₁ - h₂) ∈ quadForms σ K :=
        mul_mem_quadForms hℓ_lin (Submodule.sub_mem _ hh₁ hh₂)
      have hℓu_alg : ℓ * (h₁ - h₂) ∈ V.subalgebra :=
        hdiff ▸ Subalgebra.sub_mem _ (Subalgebra.smul_mem _ hQ₂V _) (Subalgebra.smul_mem _ hQ₁V _)
      have hℓu_rk1 : quadRank (ℓ * (h₁ - h₂)) = 1 :=
        (quadRank_eq_one_iff hℓu_q).mpr
          ⟨mul_ne_zero ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 ℓ hℓF).ne_zero hh_ne,
           ℓ, hℓ_lin, h₁ - h₂, Submodule.sub_mem _ hh₁ hh₂, rfl⟩
      have hdec : IsQuadDecomp (ℓ * (h₁ - h₂)) 1 ![ℓ] ![h₁ - h₂] :=
        ⟨fun i ↦ by fin_cases i; exact hℓ_lin,
         fun i ↦ by fin_cases i; exact Submodule.sub_mem _ hh₁ hh₂, by simp⟩
      exact hℓ_notV (linSpaceOld_le_of_mem_adjoin V.hV₁
        (lowRank_quad_in_robust_subalgebra hrob hℓu_q hℓu_alg (by omega))
        (minimal_repr_span_eq_linSpaceOld_of_eq hdec hℓu_rk1 ▸ Submodule.subset_span (Or.inl ⟨0,
          rfl⟩)))
    have hsub : BadV.image Rof ⊆ cleanBadSet V hZspan_lin F := by
      intro H hHimg
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hHimg
      have hQS := (Finset.mem_filter.mp hQ).1
      have hQV := (Finset.mem_filter.mp hQ).2
      have hQq : Q ∈ quadForms σ K :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hQS).1).1).2
      obtain ⟨hHF2, -, -, c, h, -, hh, hh0, hReq⟩ := hRof_spec Q hQS
      exact (hdiff_ℓ_forces_bad hHF2 (Subalgebra.smul_mem _ hQV c) (Submodule.smul_mem _ c hQq)
        hh hh0 (by rw [hReq]; abel)).2
    have hle : BadV.card ≤ (cleanBadSet V hZspan_lin F).card := by
      rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
    exact lt_of_le_of_lt (Nat.cast_le.mpr hle) hbad_lt
  have hBadCol_lt : (BadCol.card : ℝ) < γ * (F.card : ℝ) := by
    have hsub : BadCol ⊆ cleanBadSet V hZspan_lin F := by
      intro Q hQ
      have hQS := (Finset.mem_filter.mp hQ).1
      have hQF2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hQS).1).1
      have hQF := (Finset.mem_filter.mp hQF2).1
      have hQq := (Finset.mem_filter.mp hQF2).2
      have hQnot := (Finset.mem_filter.mp hQ).2.1
      exact mem_cleanBadSet_of_univ_mem_addLinear hZspan_lin hQF (Or.inr hQq)
        ((huniv Q hQF).resolve_left hQnot)
        (mem_addLinear_span_of_zForm_mem (hzA := hzForm_lin Q hQF hQnot) hℓ_lin
          (hzForm_aug Q hQF hQnot) (Finset.mem_filter.mp hQ).2.2)
    exact lt_of_le_of_lt (Nat.cast_le.mpr (Finset.card_le_card hsub)) hbad_lt
  let F' := F.filter (· ∉ V.subalgebra)
  let Good := Srad \ (BadV ∪ BadCol)
  have hGood_sub : Good ⊆ F' := fun Q hQ ↦ by
    have hQS := (Finset.mem_sdiff.mp hQ).1
    have hnot := (Finset.mem_sdiff.mp hQ).2
    have hQF : Q ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp
      (Finset.mem_sdiff.mp hQS).1).1).1
    have hQnot : Q ∉ V.subalgebra := fun hQV ↦
      hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hQS, hQV⟩))
    exact Finset.mem_filter.mpr ⟨hQF, hQnot⟩
  have hGood_gt : 2 * lam * (F.card : ℝ) < (Good.card : ℝ) := by
    have hSrad_card : Srad.card + BadNR.card = (F2Rel F ℓ).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hsub : Srad ⊆ Good ∪ (BadV ∪ BadCol) := fun x hx ↦ by
      by_cases h : x ∈ BadV ∪ BadCol
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
    have hcard : (F2Rel F ℓ).card ≤ Good.card + BadV.card + BadCol.card + BadNR.card := by
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le BadV BadCol
      omega
    have hcard_r : ((F2Rel F ℓ).card : ℝ) ≤
        (Good.card : ℝ) + (BadV.card : ℝ) + (BadCol.card : ℝ) + (BadNR.card : ℝ) := by
      exact_mod_cast hcard
    have hmargin : 2 * lam + 3 * γ < δ / 4 := by
      dsimp only [lam, γ]
      have hδ3 : δ ^ 3 ≤ δ := by have := pow_le_one₀ (n := 2) hδ0.le hδ1; nlinarith
      have h1 : (δ / 1000) ^ 3 = δ ^ 3 / 1000000000 := by ring
      linarith
    have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFne.card_pos
    nlinarith
  have hRof_mem : ∀ Q ∈ Good, Rof Q ∈ F' := by
    intro Q hQ
    have hQS := (Finset.mem_sdiff.mp hQ).1
    have hnot := (Finset.mem_sdiff.mp hQ).2
    have hQF2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hQS).1).1
    have hQF := (Finset.mem_filter.mp hQF2).1
    have hQnot := (Finset.mem_filter.mp (hGood_sub hQ)).2
    obtain ⟨hHF2, -, -, c, h, hc0, hh, hh0, hReq⟩ := hRof_spec Q hQS
    have hHF := (Finset.mem_filter.mp hHF2).1
    have hHq := (Finset.mem_filter.mp hHF2).2
    refine Finset.mem_filter.mpr ⟨hHF, fun hHV ↦ hnot (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hQS, hQnot, ?_⟩))⟩
    have hdiff : Q - c⁻¹ • Rof Q = ℓ * ((-c⁻¹) • h) := by
      have h1 : c • Q = Rof Q - ℓ * h := by rw [hReq]; abel
      calc
        Q - c⁻¹ • Rof Q = c⁻¹ • (c • Q) - c⁻¹ • Rof Q := by rw [inv_smul_smul₀ hc0]
        _ = c⁻¹ • (Rof Q - ℓ * h) - c⁻¹ • Rof Q := by rw [h1]
        _ = ℓ * ((-c⁻¹) • h) := by
          simp only [MvPolynomial.smul_eq_C_mul, map_neg]; ring
    have hu0 : (-c⁻¹) • h ≠ 0 := smul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hc0)) hh0
    have hQbad := (hdiff_ℓ_forces_bad hQF2 (Subalgebra.smul_mem _ hHV c⁻¹)
      (Submodule.smul_mem _ c⁻¹ hHq) (Submodule.smul_mem _ _ hh) hu0 hdiff).2
    -- `Q ∈ cleanBadSet V hZspan_lin F` means `relLinQuot (V + Zspan) Q = ⊥` -> `zForm Q ∈ V.V₁ ⊔
    -- Zspan`.
    have hQ_aug_Z : Q ∈ (V.addLinear hZspan_lin).subalgebra := by
      have hQq := (Finset.mem_filter.mp hQF2).2
      have hlt := (mem_cleanBadSet_iff_finrank_lt V hZspan_lin hQF (Or.inr hQq)).mp hQbad
      have hdimV : Module.finrank K (relLinQuot V Q) = 1 :=
        (isUnivariateOver_iff.mp ((huniv Q hQF).resolve_left hQnot)).2
      have hdim0 : Module.finrank K (relLinQuot (V.addLinear hZspan_lin) Q) = 0 := by omega
      by_contra hnotZ
      have hd_pos : 1 ≤ quadDist (V.addLinear hZspan_lin) Q := by
        have hne0 : quadDist (V.addLinear hZspan_lin) Q ≠ 0 :=
          fun h0 ↦ hnotZ ((quadDist_eq_zero_iff (V.addLinear hZspan_lin) hQq).mp h0)
        omega
      have hd_le1 : quadDist (V.addLinear hZspan_lin) Q ≤ 1 := by
        have h1 := ((isUnivariateOver_quad_iff V hQq).mp ((huniv Q hQF).resolve_left hQnot)).1
        exact (quadDist_mono_of_subalgebra_le
          (V.subalgebra_le_addLinear hZspan_lin) hQq).trans h1.le
      have hge1 := (one_le_finrank_relLinQuot_iff (V.addLinear hZspan_lin) (Or.inr hQq)).mpr
        ⟨1, le_rfl, by norm_num, isFormClose_iff.mpr (Or.inr
          ((isQuadClose_iff_quadDist_eq (V.addLinear hZspan_lin) 1 Q).mpr ⟨hQq, by omega⟩))⟩
      omega
    exact zForm_mem_sup_of_mem_addLinear_subalgebra hrob hZspan_lin hZspan_dim
      (Or.inr (Finset.mem_filter.mp hQF2).2) hQnot ((huniv Q hQF).resolve_left hQnot)
      (hzForm_lin Q hQF hQnot) (hzForm_span Q hQF hQnot) hQ_aug_Z
  let zMap : MvPolynomial σ K → LinearQuot V := fun Q ↦
    if h : Q ∈ F ∧ Q ∉ V.subalgebra then V.toLinearQuot (hzForm_lin Q h.1 h.2) else 0
  -- Shared span helper: if `ℓ * u ∈ span {B₁, B₂}` (`u ∈ S_1 \ {0}`, `B₁, B₂ ∈ F'`), then
  -- `zMap ℓ ∈ span {zMap B₁, zMap B₂}`!
  have hmul_span : ∀ B₁ ∈ F', ∀ B₂ ∈ F', ∀ u ∈ linearForms σ K, u ≠ 0 →
      ℓ * u ∈ Submodule.span K ({B₁, B₂} : Set (MvPolynomial σ K)) →
      zMap ℓ ∈ Submodule.span K ({zMap B₁, zMap B₂} : Set (LinearQuot V)) := by
    intro B₁ hB₁ B₂ hB₂ u hu hu0 hsp
    have h1F := (Finset.mem_filter.mp hB₁).1
    have h1n := (Finset.mem_filter.mp hB₁).2
    have h2F := (Finset.mem_filter.mp hB₂).1
    have h2n := (Finset.mem_filter.mp hB₂).2
    let W12 : Submodule K (MvPolynomial σ K) := Submodule.span K ({zForm B₁, zForm B₂} : Set _)
    have : Module.Finite K W12 := FiniteDimensional.span_of_finite K (Set.toFinite _)
    have hW12_lin : W12 ≤ linearForms σ K := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl)
      · exact hzForm_lin B₁ h1F h1n
      · exact hzForm_lin B₂ h2F h2n
    have hW12_dim : Module.finrank K W12 ≤ 8 := by
      have h1 := finrank_span_le_card (R := K) ({zForm B₁, zForm B₂} : Set (MvPolynomial σ K))
      have h2 : (({zForm B₁, zForm B₂} : Set (MvPolynomial σ K)).toFinset).card ≤ 2 := by
        simpa using Finset.card_insert_le (zForm B₁) {zForm B₂}
      exact (h1.trans h2).trans (by omega)
    have hB1_aug : B₁ ∈ (V.addLinear hW12_lin).subalgebra :=
      mem_addLinear_pair_of_mem_addLinear_single (hzForm_lin B₁ h1F h1n) (hzForm_lin B₂ h2F h2n)
        (hzForm_aug B₁ h1F h1n)
    have hB2_aug : B₂ ∈ (V.addLinear hW12_lin).subalgebra := by
      have hsym : ({zForm B₂, zForm B₁} : Set (MvPolynomial σ K)) = {zForm B₁, zForm B₂} :=
        Set.pair_comm _ _
      have h := mem_addLinear_pair_of_mem_addLinear_single (hzForm_lin B₂ h2F h2n)
        (hzForm_lin B₁ h1F h1n) (hzForm_aug B₂ h2F h2n)
      simpa only [hsym] using h
    have hℓu_aug : ℓ * u ∈ (V.addLinear hW12_lin).subalgebra := by
      obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp hsp
      rw [← hc]
      exact Subalgebra.add_mem _ (Subalgebra.smul_mem _ hB1_aug _) (Subalgebra.smul_mem _ hB2_aug _)
    have hℓu_q : ℓ * u ∈ quadForms σ K := mul_mem_quadForms hℓ_lin hu
    have hℓu_rk1 : quadRank (ℓ * u) = 1 :=
      (quadRank_eq_one_iff hℓu_q).mpr
        ⟨mul_ne_zero ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 ℓ hℓF).ne_zero hu0,
         ℓ, hℓ_lin, u, hu, rfl⟩
    have hdec : IsQuadDecomp (ℓ * u) 1 ![ℓ] ![u] :=
      ⟨fun i ↦ by fin_cases i; exact hℓ_lin, fun i ↦ by fin_cases i; exact hu, by simp⟩
    have hVW_rob : IsRobustSpace 9 (V.addLinear hW12_lin) :=
      (IsRobustSpace.addLinear hrob hW12_lin).mono (by omega)
    have hℓ_mem : ℓ ∈ V.V₁ ⊔ W12 :=
      linSpaceOld_le_of_mem_adjoin (sup_le V.hV₁ hW12_lin)
        (lowRank_quad_in_robust_subalgebra hVW_rob hℓu_q hℓu_aug (by omega))
        (minimal_repr_span_eq_linSpaceOld_of_eq hdec hℓu_rk1 ▸ Submodule.subset_span (Or.inl ⟨0,
          rfl⟩))
    have hℓ_aug : ℓ ∈ (V.addLinear hW12_lin).subalgebra :=
      (V.addLinear hW12_lin).V₁_le_subalgebra hℓ_mem
    have hzℓ_mem := zForm_mem_sup_of_mem_addLinear_subalgebra hrob hW12_lin hW12_dim
      (Or.inl hℓ_lin) hℓ_not hℓ_univ (hzForm_lin ℓ hℓF hℓ_not)
      (hzForm_span ℓ hℓF hℓ_not) hℓ_aug
    have hq := toLinearQuot_mem_span_pair_of_mem_sup V (hzForm_lin ℓ hℓF hℓ_not)
      (hzForm_lin B₁ h1F h1n) (hzForm_lin B₂ h2F h2n) hzℓ_mem
    simpa only [zMap, hℓF, hℓ_not, h1F, h1n, h2F, h2n, not_false_eq_true, and_self,
      ↓reduceDIte] using hq
  obtain ⟨A, hA, hAnotΓ, B, hB, hBnotΓ, hsp⟩ := lcc_pigeonhole (z := zMap) (zP := zMap ℓ)
    hGood_sub hΓ hGood_gt hRof_mem
    (fun Q hQ ↦ by
      obtain ⟨-, -, -, c, h, -, hh, hh0, hReq⟩ := hRof_spec Q (Finset.mem_sdiff.mp hQ).1
      refine hmul_span Q (hGood_sub hQ) (Rof Q) (hRof_mem Q hQ) h hh hh0 ?_
      have heq : ℓ * h = (-c) • Q + (1 : K) • Rof Q := by rw [hReq, one_smul, neg_smul]; abel
      rw [heq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
    (fun Q₁ hQ₁ Q₂ hQ₂ hne heq ↦ by
      obtain ⟨-, -, -, c₁, h₁, hc₁0, hh₁, -, hR₁⟩ := hRof_spec Q₁ (Finset.mem_sdiff.mp hQ₁).1
      obtain ⟨-, -, -, c₂, h₂, -, hh₂, -, hR₂⟩ := hRof_spec Q₂ (Finset.mem_sdiff.mp hQ₂).1
      have hQ₁F := (Finset.mem_filter.mp (hGood_sub hQ₁)).1
      have hQ₂F := (Finset.mem_filter.mp (hGood_sub hQ₂)).1
      have hdiff : ℓ * (h₁ - h₂) = (-c₁) • Q₁ + c₂ • Q₂ := by
        have h1 : c₁ • Q₁ + ℓ * h₁ = c₂ • Q₂ + ℓ * h₂ := by rw [← hR₁, heq, hR₂]
        simp only [MvPolynomial.smul_eq_C_mul, map_neg] at h1 ⊢; linear_combination h1
      have hh_ne : h₁ - h₂ ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hdiff
        have hQ_eq : Q₁ = (c₁⁻¹ * c₂) • Q₂ := by
          have h1 : c₁ • Q₁ = c₂ • Q₂ := by
            simp only [MvPolynomial.smul_eq_C_mul, map_neg] at hdiff ⊢; linear_combination hdiff
          calc
            Q₁ = c₁⁻¹ • (c₁ • Q₁) := (inv_smul_smul₀ hc₁0 _).symm
            _ = (c₁⁻¹ * c₂) • Q₂ := by rw [h1, smul_smul]
        have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hQ₂F hQ₁F (Ne.symm hne)
        exact (linearIndependent_pair_iff_not_proportional
          ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 Q₂ hQ₂F).ne_zero).mp hind _ hQ_eq
      refine hmul_span Q₁ (hGood_sub hQ₁) Q₂ (hGood_sub hQ₂) (h₁ - h₂)
        (Submodule.sub_mem _ hh₁ hh₂) hh_ne ?_
      rw [hdiff]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
  have hAF := (Finset.mem_filter.mp hA).1
  have hAnot := (Finset.mem_filter.mp hA).2
  have hBF := (Finset.mem_filter.mp hB).1
  have hBnot := (Finset.mem_filter.mp hB).2
  refine ⟨A, hAF, hAnot, hAnotΓ, B, hBF, hBnot, hBnotΓ, ?_⟩
  simpa only [zMap, hℓF, hℓ_not, hAF, hAnot, hBF, hBnot, not_false_eq_true, and_self,
    ↓reduceDIte] using hsp

/-- **Lemma (, `sg-proof.tex:101-176`)**:
There exists a universal constant `C > 0` such that if `F` is a `(δ, 2)`-rad-SG configuration
(`0 < δ ≤ 1`, `ε = δ / 10`, `γ = (δ / 1000) ^ 3`) and `V` is a `(17, γ)`-clean graded pair
satisfying the conclusions of `reduction_to_basic`, then there exists a finite-dimensional linear
subspace `U ≤ linearForms σ K` with `dim U ≤
  C / δ ^ 27` such that `F ⊆ (V.addLinear hU).subalgebra`. -/
theorem basic_sg_configuration :
    ∃ C : ℝ, 0 < C ∧
      ∀ {σ : Type u} [Finite σ] {K : Type v} [Field K] [CharZero K] [IsAlgClosed K]
        {δ : ℝ} {F : Finset (MvPolynomial σ K)},
        IsDeltaRadSG2Config δ F →
        ∀ {V : GradedPair σ K},
        IsCleanSpace 17 ((δ / 1000) ^ 3) F V →
        (∀ P ∈ F, P ∈ V.subalgebra ∨ IsUnivariateOver V P) →
        (∀ Q, (Q ∈ FSquare F (δ / 10) ∨ Q ∈ FLinear F (δ / 10)) → Q ∈ V.subalgebra) →
        (∀ P ∈ FDeg F (δ / 10), P ∉ V.subalgebra →
          ∀ (zP : LinearQuot V), relLinQuot V P = K ∙ zP →
            ∃ (t : ℕ) (x a : Fin t → MvPolynomial σ K),
              (δ / 1000) ^ 3 * (F.card : ℝ) ≤ (t : ℝ) ∧
              Function.Injective x ∧ Function.Injective a ∧
              ∀ i : Fin t,
                x i ∈ F1 F ∧ a i ∈ F1 F ∧ x i ∉ V.V₁ ∧ a i ∉ V.V₁ ∧
                ∃ (hx : x i ∈ linearForms σ K) (ha : a i ∈ linearForms σ K),
                  LinearIndependent K ![zP, V.toLinearQuot hx] ∧
                  LinearIndependent K ![zP, V.toLinearQuot ha] ∧
                  LinearIndependent K ![V.toLinearQuot hx, V.toLinearQuot ha] ∧
                  zP ∈ Submodule.span K
                    ({V.toLinearQuot hx, V.toLinearQuot ha} : Set (LinearQuot V))) →
        ∃ U : Submodule K (MvPolynomial σ K),
          ∃ hU : U ≤ linearForms σ K,
            Module.Finite K U ∧
            (Module.finrank K U : ℝ) ≤ C / δ ^ 27 ∧
            ∀ P ∈ F, P ∈ (V.addLinear hU).subalgebra := by
  classical
  obtain ⟨C₀, hC₀_pos, hBDWY⟩ := barak_dvir_wigderson_yehudayoff_lcc_bound.{v, max u v}
  refine ⟨max 1 (C₀ * (4000000000 : ℝ) ^ 9), by positivity, ?_⟩
  intro σ _ K _ _ _ δ F hcfg V hcl huniv hsq_lin hdeg
  set C := max 1 (C₀ * (4000000000 : ℝ) ^ 9)
  set γ := (δ / 1000) ^ 3
  set lam := γ / 4
  have hδ0 : 0 < δ := (isDeltaRadSG2Config_iff.mp hcfg).1
  have hδ1 : δ ≤ 1 := (isDeltaRadSG2Config_iff.mp hcfg).2.1
  have hrob : IsRobustSpace 17 V := (isCleanSpace_iff.mp hcl).2.2.2.1
  -- Extract canonical representative `zForm P ∈ S_1 \ V_1` for every `P ∈ F \ V.subalgebra`.
  have hex_z : ∀ P ∈ F, P ∉ V.subalgebra →
      ∃ (z : MvPolynomial σ K) (hz : z ∈ linearForms σ K),
        z ∉ V.V₁ ∧ relLinQuot V P = K ∙ V.toLinearQuot hz ∧
        P ∈ (V.addLinear ((Submodule.span_singleton_le_iff_mem _ _).mpr hz)).subalgebra := by
    intro P hPF hPnot
    rcases (isDeltaRadSG2Config_iff.mp hcfg).2.2.2.1 P hPF with h1 | h2
    · refine ⟨P, h1, fun h ↦ hPnot (V.V₁_le_subalgebra h),
        relLinQuot_of_mem_linearForms V h1,
        (V.addLinear _).V₁_le_subalgebra
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self P))⟩
    · have hPuniv := (huniv P hPF).resolve_left hPnot
      obtain ⟨z, hz, hznot, hspan⟩ := (univariate_quad_decomp (by omega) hrob h2 hPuniv).1
      obtain ⟨-, -, -, -, -, -, -, haug, -⟩ :=
        (univariate_quad_decomp (by omega) hrob h2 hPuniv).2 hz hspan
      exact ⟨z, hz, hznot, hspan, haug⟩
  let zForm : MvPolynomial σ K → MvPolynomial σ K := fun P ↦
    if h : P ∈ F ∧ P ∉ V.subalgebra then (hex_z P h.1 h.2).choose else 0
  have hzForm_spec : ∀ P (hP : P ∈ F) (hnot : P ∉ V.subalgebra),
      ∃ hz : zForm P ∈ linearForms σ K,
        zForm P ∉ V.V₁ ∧ relLinQuot V P = K ∙ V.toLinearQuot hz ∧
        P ∈ (V.addLinear ((Submodule.span_singleton_le_iff_mem _ _).mpr hz)).subalgebra := by
    intro P hP hnot
    simpa only [zForm, hP, hnot, not_false_eq_true, and_self, ↓reduceDIte] using
      (hex_z P hP hnot).choose_spec
  have hzForm_lin : ∀ P ∈ F, P ∉ V.subalgebra → zForm P ∈ linearForms σ K :=
    fun P hP hnot ↦ (hzForm_spec P hP hnot).choose
  have hzForm_notV : ∀ P (hP : P ∈ F) (hnot : P ∉ V.subalgebra), zForm P ∉ V.V₁ :=
    fun P hP hnot ↦ (hzForm_spec P hP hnot).choose_spec.1
  have hzForm_span : ∀ P (hP : P ∈ F) (hnot : P ∉ V.subalgebra),
      relLinQuot V P = K ∙ V.toLinearQuot (hzForm_lin P hP hnot) :=
    fun P hP hnot ↦ (hzForm_spec P hP hnot).choose_spec.2.1
  have hzForm_aug : ∀ P (hP : P ∈ F) (hnot : P ∉ V.subalgebra),
      P ∈ (V.addLinear
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (hzForm_lin P hP hnot))).subalgebra :=
    fun P hP hnot ↦ (hzForm_spec P hP hnot).choose_spec.2.2
  let F' := F.filter (· ∉ V.subalgebra)
  by_cases hm2 : F.card < 2
  · -- At most 1 element in `F`, hence `F'.card ≤ 1` -> `dim U ≤ 1 ≤ C / δ ^ 27`.
    let U : Submodule K (MvPolynomial σ K) :=
      Submodule.span K ((F'.image zForm : Finset (MvPolynomial σ K)) : Set (MvPolynomial σ K))
    have : Module.Finite K U := FiniteDimensional.span_of_finite K (Set.toFinite _)
    have hU_lin : U ≤ linearForms σ K := by
      rw [Submodule.span_le]
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨P, hP', rfl⟩
      exact hzForm_lin P (Finset.mem_filter.mp hP').1 (Finset.mem_filter.mp hP').2
    have hU_dim : (Module.finrank K U : ℝ) ≤ C / δ ^ 27 := by
      have h1 : Module.finrank K U ≤ (F'.image zForm).card := by
        simpa using finrank_span_le_card (R := K)
          ((F'.image zForm : Finset (MvPolynomial σ K)) : Set (MvPolynomial σ K))
      have h2 : (F'.image zForm).card ≤ F.card :=
        Finset.card_image_le.trans (Finset.card_filter_le _ _)
      have hle1 : (Module.finrank K U : ℝ) ≤ 1 := by
        exact_mod_cast (show Module.finrank K U ≤ 1 by omega)
      have hC1 : 1 ≤ C := le_max_left _ _
      have hδ27 : δ ^ 27 ≤ 1 := pow_le_one₀ hδ0.le hδ1
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < δ ^ 27)]
      nlinarith
    refine ⟨U, hU_lin, inferInstance, hU_dim, fun P hPF ↦ ?_⟩
    by_cases hPV : P ∈ V.subalgebra
    · exact V.subalgebra_le_addLinear hU_lin hPV
    · have hzP_in : zForm P ∈ U :=
        Submodule.subset_span (Finset.mem_image_of_mem zForm (Finset.mem_filter.mpr ⟨hPF, hPV⟩))
      have hle : V.V₁ ⊔ (K ∙ zForm P) ≤ V.V₁ ⊔ U :=
        sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr
          (Submodule.mem_sup_right hzP_in))
      exact GradedPair.subalgebra_mono (V := V.addLinear _) (W := V.addLinear hU_lin) hle le_rfl
        (hzForm_aug P hPF hPV)
  · push Not at hm2
    -- Index `F'` by `Fin F'.card` and prove `zVec : Fin F'.card → LinearQuot V` is `lam`-LCC!
    let e : Fin F'.card ≃ F' := F'.equivFin.symm
    let zVec : Fin F'.card → LinearQuot V := fun i ↦
      V.toLinearQuot (hzForm_lin (e i).1 (Finset.mem_filter.mp (e i).2).1
        (Finset.mem_filter.mp (e i).2).2)
    have hlam0 : 0 < lam := by positivity
    have hlam1 : lam ≤ 1 := by
      dsimp only [lam, γ]
      have h1 : (δ / 1000) ^ 3 ≤ (1 / 1000 : ℝ) ^ 3 := by
        have h' : δ / 1000 ≤ 1 / 1000 := by linarith
        nlinarith [sq_nonneg (δ / 1000)]
      linarith [show ((1 / 1000 : ℝ) ^ 3) / 4 ≤ 1 by norm_num]
    have hlcc : IsDeltaLCCFormConfig K lam zVec := by
      change PaperLib.Configuration.IsDeltaLCCConfig K lam zVec
      rw [PaperLib.Configuration.isDeltaLCCConfig_iff]
      refine ⟨fun i h0 ↦ ?_, fun i Γ hΓcard ↦ ?_⟩
      · exact hzForm_notV (e i).1 (Finset.mem_filter.mp (e i).2).1
          (Finset.mem_filter.mp (e i).2).2 ((V.toLinearQuot_eq_zero_iff _).mp h0)
      · let ΓF : Finset (MvPolynomial σ K) := Γ.image (fun j ↦ (e j).1)
        have hΓF_le : (ΓF.card : ℝ) ≤ lam * (F.card : ℝ) := by
          have h1 : ΓF.card ≤ Γ.card := Finset.card_image_le
          have h2 : F'.card ≤ F.card := Finset.card_filter_le _ _
          have h1r : (ΓF.card : ℝ) ≤ (Γ.card : ℝ) := by exact_mod_cast h1
          have h2r : (F'.card : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast h2
          nlinarith
        let P := (e i).1
        have hPF : P ∈ F := (Finset.mem_filter.mp (e i).2).1
        have hPnot : P ∉ V.subalgebra := (Finset.mem_filter.mp (e i).2).2
        -- Helper to convert `(A, B) ∈ F' \ ΓF` back to `Fin F'.card \ Γ`.
        have hret : (∃ (A : MvPolynomial σ K) (hAF : A ∈ F) (hAnot : A ∉ V.subalgebra), A ∉ ΓF ∧
            ∃ (B : MvPolynomial σ K) (hBF : B ∈ F) (hBnot : B ∉ V.subalgebra), B ∉ ΓF ∧
              V.toLinearQuot (hzForm_lin P hPF hPnot) ∈
                Submodule.span K ({V.toLinearQuot (hzForm_lin A hAF hAnot),
                  V.toLinearQuot (hzForm_lin B hBF hBnot)} : Set (LinearQuot V))) →
            ∃ j ∉ Γ, ∃ k ∉ Γ, zVec i ∈ Submodule.span K ({zVec j,
              zVec k} : Set (LinearQuot V)) := by
          rintro ⟨A, hAF, hAnot, hAnotΓ, B, hBF, hBnot, hBnotΓ, hsp⟩
          let j := e.symm ⟨A, Finset.mem_filter.mpr ⟨hAF, hAnot⟩⟩
          let k := e.symm ⟨B, Finset.mem_filter.mpr ⟨hBF, hBnot⟩⟩
          have hjnot : j ∉ Γ := fun hj ↦ hAnotΓ
            (Finset.mem_image.mpr ⟨j, hj, by simp [j]⟩)
          have hknot : k ∉ Γ := fun hk ↦ hBnotΓ
            (Finset.mem_image.mpr ⟨k, hk, by simp [k]⟩)
          refine ⟨j, hjnot, k, hknot, ?_⟩
          have hej : (e j).1 = A := by simp [j]
          have hek : (e k).1 = B := by simp [k]
          have hzj : zVec j = V.toLinearQuot (hzForm_lin A hAF hAnot) := by
            dsimp only [zVec]; congr 1; exact congrArg zForm hej
          have hzk : zVec k = V.toLinearQuot (hzForm_lin B hBF hBnot) := by
            dsimp only [zVec]; congr 1; exact congrArg zForm hek
          rw [hzj, hzk]; exact hsp
        apply hret
        rcases (isDeltaRadSG2Config_iff.mp hcfg).2.2.2.1 P hPF with hP1 | hP2
        · -- `P ∈ F₁`: split by `|F1Rel F P| ≥ (δ / 4) * m` vs `|F2Rel F P| ≥ (δ / 4) * m`.
          have hPF1 : P ∈ F1 F := Finset.mem_filter.mpr ⟨hPF, hP1⟩
          obtain ⟨S, hSF, hPS, hScard, hSrad⟩ := (isDeltaRadSG2Config_iff.mp hcfg).2.2.2.2.2 P hPF
          have hS_sub : S ⊆ F1Rel F P ∪ F2Rel F P := by
            intro g hg
            have hgF := hSF hg
            have hgP : g ≠ P := fun h0 ↦ hPS (h0 ▸ hg)
            obtain ⟨H, hHF, hHP, hHg, hHrad⟩ := hSrad g hg
            rcases (isDeltaRadSG2Config_iff.mp hcfg).2.2.2.1 g hgF with hg1 | hg2
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨hgF, hg1⟩, hgP, H, hHF, hHP, hHg, hHrad⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨hgF, hg2⟩, hgP, H, hHF, hHP, hHg, hHrad⟩)
          have hsum_ge : (δ / 2) * (F.card : ℝ) ≤
              ((F1Rel F P).card : ℝ) + ((F2Rel F P).card : ℝ) := by
            have h1 : S.card ≤ (F1Rel F P).card + (F2Rel F P).card :=
              (Finset.card_le_card hS_sub).trans (Finset.card_union_le _ _)
            have h1r : (S.card : ℝ) ≤ ((F1Rel F P).card : ℝ) + ((F2Rel F P).card : ℝ) := by
              exact_mod_cast h1
            have hm2r : (2 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hm2
            nlinarith
          by_cases hlin_many : (δ / 4) * (F.card : ℝ) ≤ ((F1Rel F P).card : ℝ)
          · exact lcc_case_linear_linear hcfg hcl huniv hzForm_lin hzForm_span hzForm_aug
              hPF hPF1 hPnot hlin_many hΓF_le
          · exact lcc_case_linear_quad hcfg hcl huniv hzForm_lin hzForm_span hzForm_aug
              hPF hPF1 hPnot (by linarith) hΓF_le
        · -- `P ∈ F₂ \ V.subalgebra`: since `FSquare ∪ FLinear ⊆ V.subalgebra`, `P ∈ FSpan ∪ FDeg`.
          have hPF2 : P ∈ F2 F := Finset.mem_filter.mpr ⟨hPF, hP2⟩
          by_cases hsp : P ∈ FSpan F (δ / 10)
          · exact lcc_case_fspan hcfg hcl huniv hzForm_lin hzForm_span hzForm_aug
              hPF hsp hPnot hΓF_le
          · have hnot_lin : P ∉ FLinear F (δ / 10) :=
              fun h ↦ hPnot (hsq_lin P (Or.inr h))
            have hnot_sq : P ∉ FSquare F (δ / 10) :=
              fun h ↦ hPnot (hsq_lin P (Or.inl h))
            have hPdeg : P ∈ FDeg F (δ / 10) := by
              by_contra hnot_deg
              exact hnot_sq (mem_FSquare_of_not_mem hPF2 hsp hnot_lin hnot_deg)
            -- Case 2 (`P ∈ FDeg`): direct counting on the `t ≥ γ * m` injective triples `(x_i,
            -- a_i)`.
            obtain ⟨t, x, a, ht_ge, hx_inj, ha_inj, htri⟩ :=
              hdeg P hPdeg hPnot (V.toLinearQuot (hzForm_lin P hPF hPnot)) (hzForm_span P hPF hPnot)
            let Ix := (Finset.univ : Finset (Fin t)).filter fun r ↦ x r ∈ ΓF
            let Ia := (Finset.univ : Finset (Fin t)).filter fun r ↦ a r ∈ ΓF
            have hIx_le : Ix.card ≤ ΓF.card := by
              have h1 : Ix.image x ⊆ ΓF := fun u hu ↦ by
                obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
                exact (Finset.mem_filter.mp hr).2
              rw [← Finset.card_image_of_injective Ix hx_inj]
              exact Finset.card_le_card h1
            have hIa_le : Ia.card ≤ ΓF.card := by
              have h1 : Ia.image a ⊆ ΓF := fun u hu ↦ by
                obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
                exact (Finset.mem_filter.mp hr).2
              rw [← Finset.card_image_of_injective Ia ha_inj]
              exact Finset.card_le_card h1
            have hsurv : ((Finset.univ : Finset (Fin t)) \ (Ix ∪ Ia)).Nonempty := by
              apply Finset.card_pos.mp
              have h1 : (Ix ∪ Ia).card ≤ 2 * ΓF.card :=
                (Finset.card_union_le Ix Ia).trans (by omega)
              have h1r : ((Ix ∪ Ia).card : ℝ) ≤ 2 * (ΓF.card : ℝ) := by exact_mod_cast h1
              have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (by omega)
              have hlt : ((Ix ∪ Ia).card : ℝ) < (t : ℝ) := by
                have hγpos : 0 < γ * (F.card : ℝ) := by positivity
                dsimp only [lam] at hΓF_le
                linarith
              have hlt_n : (Ix ∪ Ia).card < t := by exact_mod_cast hlt
              have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Ix ∪ Ia))
              simp only [Finset.card_univ, Fintype.card_fin] at hcard
              omega
            obtain ⟨r, hr⟩ := hsurv
            have hr_not : r ∉ Ix ∪ Ia := (Finset.mem_sdiff.mp hr).2
            have hxr_notΓ : x r ∉ ΓF :=
              fun h ↦ hr_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r,
                h⟩))
            have har_notΓ : a r ∉ ΓF :=
              fun h ↦ hr_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r,
                h⟩))
            obtain ⟨hxF1, haF1, hxnotV, hanotV, hx_lin, ha_lin, -, -, -, hz_in_xa⟩ := htri r
            have hxF := (Finset.mem_filter.mp hxF1).1
            have haF := (Finset.mem_filter.mp haF1).1
            have hxnotA : x r ∉ V.subalgebra :=
              fun h ↦ hxnotV ((mem_subalgebra_linearForms_iff V hx_lin).mp h)
            have hanotA : a r ∉ V.subalgebra :=
              fun h ↦ hanotV ((mem_subalgebra_linearForms_iff V ha_lin).mp h)
            -- Since `x r, a r ∈ F₁`, `zForm (x r)` spans the same line in `LinearQuot V` as `x r`!
            have hline_eq : ∀ {u : MvPolynomial σ K} (huF : u ∈ F) (hu_lin : u ∈ linearForms σ K)
                (hunot : u ∉ V.subalgebra),
                V.toLinearQuot hu_lin ∈ K ∙ V.toLinearQuot (hzForm_lin u huF hunot) := by
              intro u huF hu_lin hunot
              rw [← hzForm_span u huF hunot, relLinQuot_of_mem_linearForms V hu_lin]
              exact Submodule.mem_span_singleton_self _
            have hle_sp : Submodule.span K ({V.toLinearQuot hx_lin, V.toLinearQuot ha_lin} :
                Set (LinearQuot V)) ≤
                Submodule.span K ({V.toLinearQuot (hzForm_lin (x r) hxF hxnotA),
                  V.toLinearQuot (hzForm_lin (a r) haF hanotA)} : Set (LinearQuot V)) := by
              rw [Submodule.span_le]
              rintro _ (rfl | rfl)
              · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hline_eq hxF hx_lin hxnotA)
                rw [← hc]
                exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
              · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hline_eq haF ha_lin hanotA)
                rw [← hc]
                exact Submodule.smul_mem _ _
                  (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            exact ⟨x r, hxF, hxnotA, hxr_notΓ, a r, haF, hanotA, har_notΓ, hle_sp hz_in_xa⟩
    -- Apply `[BDWY11]` to `zVec` and lift a basis of `span K (Set.range zVec)` to `U ≤
    -- linearForms`.
    have hdim_quot : (Module.finrank K (Submodule.span K (Set.range zVec)) : ℝ) ≤ C / δ ^ 27 := by
      have h1 := hBDWY zVec hlam0 hlam1 hlcc
      have hlam_eq : C₀ / lam ^ 9 = C₀ * (4000000000 : ℝ) ^ 9 / δ ^ 27 := by
        dsimp only [lam, γ]; field_simp; ring
      have hC_ge : C₀ * (4000000000 : ℝ) ^ 9 ≤ C := le_max_right _ _
      exact h1.trans (by rw [hlam_eq]; exact div_le_div_of_nonneg_right hC_ge (by positivity))
    let Zquot := Submodule.span K (Set.range zVec)
    have : Module.Finite K Zquot := FiniteDimensional.span_of_finite K (Set.finite_range zVec)
    have : FiniteDimensional K Zquot := inferInstance
    let b := Module.finBasis K Zquot
    have hlift_ex : ∀ j : Fin (Module.finrank K Zquot),
        ∃ (u : MvPolynomial σ K) (hu : u ∈ linearForms σ K),
          V.mkLinearQuot ⟨u, hu⟩ = (b j : LinearQuot V) := fun j ↦ by
      obtain ⟨⟨u, hu⟩, heq⟩ := Submodule.Quotient.mk_surjective _ (b j : LinearQuot V)
      exact ⟨u, hu, heq⟩
    choose uVec huVec_lin huVec_eq using hlift_ex
    let U : Submodule K (MvPolynomial σ K) := Submodule.span K (Set.range uVec)
    have : Module.Finite K U := FiniteDimensional.span_of_finite K (Set.finite_range uVec)
    have hU_lin : U ≤ linearForms σ K := by
      rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact huVec_lin j
    have hU_dim : (Module.finrank K U : ℝ) ≤ C / δ ^ 27 := by
      have h1 := finrank_span_le_card (R := K) (Set.range uVec)
      have h2 : (Set.range uVec).toFinset.card ≤ Module.finrank K Zquot := by
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans (by simp)
      exact (Nat.cast_le.mpr (h1.trans h2)).trans hdim_quot
    refine ⟨U, hU_lin, inferInstance, hU_dim, fun P hPF ↦ ?_⟩
    by_cases hPV : P ∈ V.subalgebra
    · exact V.subalgebra_le_addLinear hU_lin hPV
    · let i := e.symm ⟨P, Finset.mem_filter.mpr ⟨hPF, hPV⟩⟩
      have hei : (e i).1 = P := by simp [i]
      have hzP_in_Zquot : V.toLinearQuot (hzForm_lin P hPF hPV) ∈ Zquot := by
        have heq : zVec i = V.toLinearQuot (hzForm_lin P hPF hPV) := by
          dsimp only [zVec]; congr 1; exact congrArg zForm hei
        rw [← heq]
        exact Submodule.subset_span ⟨i, rfl⟩
      -- Expand `V.toLinearQuot (hzForm_lin P hPF hPV)` in the basis `b`, hence `zForm P ∈ V.V₁ ⊔
      -- U`.
      have hzP_in_sup : zForm P ∈ V.V₁ ⊔ U := by
        let w : MvPolynomial σ K := ∑ j, b.repr ⟨_, hzP_in_Zquot⟩ j • uVec j
        have hwU : w ∈ U := Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        have hw_lin : w ∈ linearForms σ K := hU_lin hwU
        have hdiff_lin := Submodule.sub_mem _ (hzForm_lin P hPF hPV) hw_lin
        have hdiff_V : zForm P - w ∈ V.V₁ := by
          rw [← V.toLinearQuot_eq_zero_iff hdiff_lin]
          have hsub : (⟨zForm P - w, hdiff_lin⟩ : linearForms σ K) =
              ⟨zForm P, hzForm_lin P hPF hPV⟩ -
                ∑ j, b.repr ⟨_, hzP_in_Zquot⟩ j • ⟨uVec j, huVec_lin j⟩ := by
            apply Subtype.ext
            simp [w]
          change V.mkLinearQuot _ = 0
          rw [hsub, map_sub, map_sum]
          have hsum : ∑ j, V.mkLinearQuot (b.repr ⟨_, hzP_in_Zquot⟩ j • ⟨uVec j, huVec_lin j⟩) =
              V.toLinearQuot (hzForm_lin P hPF hPV) := by
            have h1 := congrArg Subtype.val (b.sum_repr ⟨_, hzP_in_Zquot⟩)
            rw [Submodule.coe_sum] at h1
            convert h1 using 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_smul, huVec_eq j]; rfl
          rw [hsum]; exact sub_self _
        have heq : zForm P = (zForm P - w) + w := by abel
        rw [heq]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hdiff_V) (Submodule.mem_sup_right hwU)
      have hle : V.V₁ ⊔ (K ∙ zForm P) ≤ V.V₁ ⊔ U :=
        sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hzP_in_sup)
      exact GradedPair.subalgebra_mono (V := V.addLinear _) (W := V.addLinear hU_lin) hle le_rfl
        (hzForm_aug P hPF hPV)

end BasicSGConfigPart2

end Papers.arxiv_2203_05532

end
