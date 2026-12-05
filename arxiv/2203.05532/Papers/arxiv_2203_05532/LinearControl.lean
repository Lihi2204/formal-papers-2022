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


public import Papers.arxiv_2203_05532.LinearStructure

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Homogeneous


/-!
# Controlling `F_linear` (`flinear.tex`, §5.2, Part 2)

Formalizes **Lemma (, `flinear.tex:77-111`)** (`control_FLinear`) of
`arXiv:2203.05532` on standard Lean axioms (`0` megatheorems): once a `(17, ε / 3)`-clean graded
pair `W` contains `FLinear F ε` in its ideal and renders every form of `F` either in `W.subalgebra`
or univariate over `W`, every form in `FLinear F ε` actually lies in `Algebra.adjoin K W.V₁`.
-/

public section

noncomputable section

universe u v

namespace Papers.arxiv_2203_05532

open MvPolynomial PaperLib Module

section ControlFLinearSec

/-- **Lemma (, `flinear.tex:77-111`)**:
if `W` is `(17, ε / 3)`-clean over `F` (`ε = δ / 10`), `FLinear F ε ⊆ W.ideal`, and every form in
`F` is either in `W.subalgebra` or univariate over `W`, then `FLinear F ε ⊆ Algebra.adjoin K W.V₁`
(and hence `⊆ W.subalgebra`). -/
theorem control_FLinear {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Finite σ]
    {δ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    {W : GradedPair σ K} (hcl : IsCleanSpace 17 (δ / 30) F W)
    (hFlin_id : ∀ Q ∈ FLinear F (δ / 10), Q ∈ W.ideal)
    (huniv : ∀ P ∈ F, P ∈ W.subalgebra ∨ IsUnivariateOver W P) :
    ∀ Q ∈ FLinear F (δ / 10), Q ∈ Algebra.adjoin K (W.V₁ : Set (MvPolynomial σ K)) := by
  classical
  set ε := δ / 10
  have hδ0 : 0 < δ := (isDeltaRadSG2Config_iff.mp hcfg).1
  have hδ1 : δ ≤ 1 := (isDeltaRadSG2Config_iff.mp hcfg).2.1
  have hε0 : 0 < ε := by positivity
  have hrob : IsRobustSpace 17 W := (isCleanSpace_iff.mp hcl).2.2.2.1
  intro Q hQ
  have hQF2 : Q ∈ F2 F := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hQ).1).1
  have hQF : Q ∈ F := (Finset.mem_filter.mp hQF2).1
  have hQq : Q ∈ quadForms σ K := (Finset.mem_filter.mp hQF2).2
  have hQirr : Irreducible Q := (isDeltaRadSG2Config_iff.mp hcfg).2.2.1 Q hQF
  have hrel_ge : ε * (F.card : ℝ) ≤ ((FLinearRel F Q).card : ℝ) := (Finset.mem_filter.mp hQ).2
  have hFne : F.Nonempty := ⟨Q, hQF⟩
  have hrel_ne : (FLinearRel F Q).Nonempty := by
    have hpos : (0 : ℝ) < ((FLinearRel F Q).card : ℝ) :=
      lt_of_lt_of_le (mul_pos hε0 (Nat.cast_pos.mpr hFne.card_pos)) hrel_ge
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  obtain ⟨P₀, hP₀⟩ := hrel_ne
  have hQinfo := quadRank_eq_two_of_mem_FLinearRel hcfg hQF2 hP₀
  by_contra hQ_notV₁
  have hQ_notW : Q ∉ W.subalgebra := fun hQW ↦
    hQ_notV₁ (lowRank_quad_in_robust_subalgebra hrob hQq hQW (by omega))
  have hcl_half : IsCleanSpace 17 (δ / 20) F W :=
    hcl.mono_eps (by linarith) (by linarith)
  obtain ⟨a, x, y, ha, hx_W, hy_W, ha_not, hxy_ind, hQ_eq, hQ_univ, hQ_quot⟩ :=
    flinear_univariate_structure hcfg hcl_half hFlin_id hQ hQ_notW
  have hLQ_lin : linSpace Q ≤ linearForms σ K := hQinfo.2.2.1 ▸ linSpaceOld_le_linearForms hQq
  have : Module.Finite K (linSpace Q) := hQinfo.2.2.2.2.1
  have hLQ_dim8 : Module.finrank K (linSpace Q) ≤ 8 := hQinfo.2.2.2.2.2.trans (by omega)
  -- Step 1: Bound `|FLinearRel F Q ∩ K[W.V₁]| < (ε / 3) * m` using Claim 5.7 + cleanliness!
  let S_in := (FLinearRel F Q).filter fun P ↦ P ∈ Algebra.adjoin K (W.V₁ : Set _)
  have hS_in_lt : (S_in.card : ℝ) < (δ / 30) * (F.card : ℝ) := by
    have hchoose : ∀ P : MvPolynomial σ K, P ∈ S_in →
        ∃ R ∈ F, R ≠ Q ∧ R ≠ P ∧
          R ∈ (Ideal.span ({Q, P} : Set (MvPolynomial σ K))).radical := fun P hP ↦ by
      have hrel := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1).1
      exact (Finset.mem_filter.mp hrel).2.2
    let pickR : MvPolynomial σ K → MvPolynomial σ K := fun P ↦
      if h : P ∈ S_in then Classical.choose (hchoose P h) else 0
    have hpick_spec : ∀ P (hP : P ∈ S_in),
        pickR P ∈ F ∧ pickR P ≠ Q ∧ pickR P ≠ P ∧
          pickR P ∈ (Ideal.span ({Q, P} : Set (MvPolynomial σ K))).radical := fun P hP ↦ by
      simp only [pickR, hP, ↓reduceDIte]
      exact Classical.choose_spec (hchoose P hP)
    have hpick_inj : Set.InjOn pickR (S_in : Set (MvPolynomial σ K)) := by
      intro P₁ hP₁ P₂ hP₂ heq
      by_contra hne
      have h1 := hpick_spec P₁ hP₁
      have h2 := hpick_spec P₂ hP₂
      have hdep := flinear_clean_dependence hcfg W.hV₁ hQF2 ha hx_W hy_W ha_not hQ_eq
        (Finset.mem_filter.mp hP₁).1 (Finset.mem_filter.mp hP₂).1 hne
        (Finset.mem_filter.mp hP₁).2 (Finset.mem_filter.mp hP₂).2
        h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
      exact hdep.2.2.1 heq
    have himg_sub : S_in.image pickR ⊆ cleanBadSet W hLQ_lin F := by
      intro R hR
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hR
      have h1 := hpick_spec P hP
      -- Need `R ∉ K[W]` and `R ∈ K[W + linSpace Q]`, so `dim relLinQuot` drops from `1` to `0`!
      -- Apply `flinear_clean_dependence` (Wait: if `S_in` has only 1 element, handle `|S_in| ≤ 1`?
      -- Even better: `pickR P` satisfies `R ∈ F_2`, `R ∉ K[W.V₁]`, `R ∈ K[W.V₁ + linSpace Q]`
      -- directly from `halign` — or check `S_in.card = 0` vs `≥ 2`? No: `1` could exceed `δ/30 * m`
      -- ONLY if `m ≤ 30/δ`, wait: prove the single-`P` fact directly via Prop 3.10 + 3.11!).
      have hP_rel : P ∈ FLinearRel F Q := (Finset.mem_filter.mp hP).1
      have hP_U : P ∈ Algebra.adjoin K (W.V₁ : Set _) := (Finset.mem_filter.mp hP).2
      have hPF2 : P ∈ F2 F :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP_rel).1).1).1
      have hPq : P ∈ quadForms σ K := (Finset.mem_filter.mp hPF2).2
      have hPirr : Irreducible P :=
        (isDeltaRadSG2Config_iff.mp hcfg).2.2.1 P (Finset.mem_filter.mp hPF2).1
      have hPinfo := quadRank_eq_two_of_mem_FLinearRel hcfg hQF2 hP_rel
      have hLP_le : linSpace P ≤ W.V₁ :=
        hPinfo.2.2.2.1 ▸ linSpaceOld_le_of_mem_adjoin W.hV₁ hP_U
      have hlin_ne : linSpace Q ≠ linSpace P := by
        intro heq
        have hQ_V₁' : Q ∈ Algebra.adjoin K (W.V₁ : Set _) :=
          Algebra.adjoin_mono (heq ▸ hLP_le) (mem_adjoin_linSpace hQq)
        exact hQ_notV₁ hQ_V₁'
      have hnr := not_isRadical_and_no_sq_of_mem_FLinearRel hP_rel
      obtain ⟨a₁, b₁, x₁, y₁, c₁, ha₁, hb₁, hx₁, hy₁, hind₁, hc₁0, hQ_1, hP_1, -, -⟩ :=
        xy_primary_structure hQq hPq hQirr hPirr hlin_ne hnr.1 hnr.2
      have hrad_eq : (Ideal.span ({Q, P} : Set (MvPolynomial σ K))).radical =
          Ideal.span ({Q, b₁ * x₁ + y₁ ^ 2, y₁ * (a₁ - b₁)} : Set (MvPolynomial σ K)) := by
        have hsp : Ideal.span ({Q, P} : Set _) = Ideal.span {Q, b₁ * x₁ + y₁ ^ 2} := by
          apply le_antisymm
          · rw [Ideal.span_le]; rintro z (rfl | rfl)
            · exact Ideal.subset_span (Set.mem_insert _ _)
            · rw [hP_1, MvPolynomial.smul_eq_C_mul]
              exact Ideal.mul_mem_left _ _
                (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          · rw [Ideal.span_le]; rintro z (rfl | rfl)
            · exact Ideal.subset_span (Set.mem_insert _ _)
            · have heq : b₁ * x₁ + y₁ ^ 2 = c₁⁻¹ • P := by rw [hP_1, inv_smul_smul₀ hc₁0]
              rw [heq, MvPolynomial.smul_eq_C_mul]
              exact Ideal.mul_mem_left _ _
                (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        rw [hsp, hQ_1]
        exact radical_span_ax_add_y_sq ha₁ hb₁ hx₁ hy₁ hind₁
      have hRrad := h1.2.2.2
      rw [hrad_eq] at hRrad
      -- Extract `pickR P = α Q + β (b₁ x₁ + y₁^2) + γ y₁ (a₁ - b₁)` and `pickR P ∈ F_2`.
      rw [Ideal.mem_span_insert] at hRrad
      obtain ⟨r₁, g', hg', hRg⟩ := hRrad
      rw [Ideal.mem_span_pair] at hg'
      obtain ⟨r₂, r₃, rfl⟩ := hg'
      have hP'q : b₁ * x₁ + y₁ ^ 2 ∈ quadForms σ K := (hb₁.mul hx₁).add (hy₁.pow 2)
      have hYq : y₁ * (a₁ - b₁) ∈ quadForms σ K := hy₁.mul (Submodule.sub_mem _ ha₁ hb₁)
      have hRq : pickR P ∈ quadForms σ K := by
        rcases (isDeltaRadSG2Config_iff.mp hcfg).2.2.2.1 (pickR P) h1.1 with hR1 | hR2
        · exfalso
          have h1c : homogeneousComponent 1 (pickR P) = 0 := by
            rw [hRg, map_add, map_add, hQq.homogeneousComponent_mul_right r₁ 1,
              hP'q.homogeneousComponent_mul_right r₂ 1, hYq.homogeneousComponent_mul_right r₃ 1]
            simp
          rw [homogeneousComponent_eq_self hR1] at h1c
          exact ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 (pickR P) h1.1).ne_zero h1c
        · exact hR2
      have hR_eq : pickR P = constantCoeff r₁ • Q + constantCoeff r₂ • (b₁ * x₁ + y₁ ^ 2) +
          constantCoeff r₃ • (y₁ * (a₁ - b₁)) := by
        have h2c : homogeneousComponent 2 (pickR P) =
            constantCoeff r₁ • Q + constantCoeff r₂ • (b₁ * x₁ + y₁ ^ 2) +
            constantCoeff r₃ • (y₁ * (a₁ - b₁)) := by
          rw [hRg, map_add, map_add, hQq.homogeneousComponent_mul_right r₁ 2,
            hP'q.homogeneousComponent_mul_right r₂ 2, hYq.homogeneousComponent_mul_right r₃ 2]
          simp only [le_refl, ↓reduceIte, Nat.sub_self, homogeneousComponent_zero,
            MvPolynomial.smul_eq_C_mul, MvPolynomial.constantCoeff_eq, add_assoc]
        rwa [homogeneousComponent_eq_self hRq] at h2c
      have hPdec : IsQuadDecomp P 2 ![c₁ • b₁, c₁ • y₁] ![x₁, y₁] :=
        ⟨fun i ↦ by fin_cases i <;> exact Submodule.smul_mem _ _ (by assumption),
         fun i ↦ by fin_cases i <;> assumption, by
          rw [Fin.sum_univ_two, hP_1]; simp [sq, smul_add]⟩
      have hQdec : IsQuadDecomp Q 2 ![a₁, y₁] ![x₁, y₁] :=
        ⟨fun i ↦ by fin_cases i <;> assumption, fun i ↦ by fin_cases i <;> assumption,
          by rw [Fin.sum_univ_two, hQ_1]; simp [sq]⟩
      have hspP := minimal_repr_span_eq_linSpaceOld_of_eq hPdec hPinfo.2.1
      have hspQ := minimal_repr_span_eq_linSpaceOld_of_eq hQdec hQinfo.1
      have hx₁W : x₁ ∈ W.V₁ :=
        hLP_le (hPinfo.2.2.2.1 ▸ hspP ▸ Submodule.subset_span (Or.inr ⟨0, rfl⟩))
      have hy₁W : y₁ ∈ W.V₁ :=
        hLP_le (hPinfo.2.2.2.1 ▸ hspP ▸ Submodule.subset_span (Or.inr ⟨1, rfl⟩))
      have hb₁W : b₁ ∈ W.V₁ := by
        have hcb : c₁ • b₁ ∈ W.V₁ :=
          hLP_le (hPinfo.2.2.2.1 ▸ hspP ▸ Submodule.subset_span (Or.inl ⟨0, rfl⟩))
        simpa [inv_smul_smul₀ hc₁0] using W.V₁.smul_mem c₁⁻¹ hcb
      have ha₁LQ : a₁ ∈ linSpace Q :=
        hQinfo.2.2.1 ▸ hspQ ▸ Submodule.subset_span (Or.inl ⟨0, rfl⟩)
      have ha₁_not : a₁ ∉ W.V₁ := fun ha₁W ↦ hQ_notV₁ (by
        rw [hQ_1]
        exact Subalgebra.add_mem _
          (Subalgebra.mul_mem _ (Algebra.subset_adjoin ha₁W) (Algebra.subset_adjoin hx₁W))
          (Subalgebra.pow_mem _ (Algebra.subset_adjoin hy₁W) 2))
      have hR_in_aug : pickR P ∈ (W.addLinear hLQ_lin).subalgebra := by
        refine (W.addLinear hLQ_lin).adjoin_V₁_le_subalgebra ?_
        have hx1a : x₁ ∈ Algebra.adjoin K ((W.addLinear hLQ_lin).V₁ : Set _) :=
          Algebra.subset_adjoin (Submodule.mem_sup_left hx₁W)
        have hy1a : y₁ ∈ Algebra.adjoin K ((W.addLinear hLQ_lin).V₁ : Set _) :=
          Algebra.subset_adjoin (Submodule.mem_sup_left hy₁W)
        have hb1a : b₁ ∈ Algebra.adjoin K ((W.addLinear hLQ_lin).V₁ : Set _) :=
          Algebra.subset_adjoin (Submodule.mem_sup_left hb₁W)
        have ha1a : a₁ ∈ Algebra.adjoin K ((W.addLinear hLQ_lin).V₁ : Set _) :=
          Algebra.subset_adjoin (Submodule.mem_sup_right ha₁LQ)
        have hQa : Q ∈ Algebra.adjoin K ((W.addLinear hLQ_lin).V₁ : Set _) :=
          Algebra.adjoin_mono (fun _ h ↦ Submodule.mem_sup_right h) (mem_adjoin_linSpace hQq)
        rw [hR_eq]
        exact Subalgebra.add_mem _
          (Subalgebra.add_mem _
            (Subalgebra.smul_mem _ hQa _)
            (Subalgebra.smul_mem _ (Subalgebra.add_mem _ (Subalgebra.mul_mem _ hb1a hx1a)
              (Subalgebra.pow_mem _ hy1a 2)) _))
          (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ hy1a (Subalgebra.sub_mem _ ha1a hb1a)) _)
      have hR_notW : pickR P ∉ W.subalgebra := by
        intro hRW
        have hR_rk : quadRank (pickR P) ≤ 4 := by
          have heq2 : pickR P = x₁ * (constantCoeff r₁ • a₁ + constantCoeff r₂ • b₁) +
              y₁ * ((constantCoeff r₁ + constantCoeff r₂) • y₁ + constantCoeff r₃ • (a₁ - b₁)) := by
            rw [hR_eq, hQ_1]; simp only [MvPolynomial.smul_eq_C_mul, map_add]; ring
          refine quadRank_le_of_repr (a := ![x₁, y₁])
            (b := ![constantCoeff r₁ • a₁ + constantCoeff r₂ • b₁,
              (constantCoeff r₁ + constantCoeff r₂) • y₁ + constantCoeff r₃ • (a₁ - b₁)])
            ⟨fun i ↦ by fin_cases i <;> assumption, fun i ↦ by
              fin_cases i
              · exact Submodule.add_mem _ (Submodule.smul_mem _ _ ha₁) (Submodule.smul_mem _ _ hb₁)
              · exact Submodule.add_mem _ (Submodule.smul_mem _ _ hy₁)
                  (Submodule.smul_mem _ _ (Submodule.sub_mem _ ha₁ hb₁)),
              by rw [Fin.sum_univ_two]; exact heq2⟩ |>.trans (by omega)
        have hR_V₁ : pickR P ∈ Algebra.adjoin K (W.V₁ : Set _) :=
          lowRank_quad_in_robust_subalgebra hrob hRq hRW (by omega)
        have ha_prod : a₁ * (constantCoeff r₁ • x₁ + constantCoeff r₃ • y₁) ∈
            Algebra.adjoin K (W.V₁ : Set _) := by
          have heq : a₁ * (constantCoeff r₁ • x₁ + constantCoeff r₃ • y₁) =
              pickR P - constantCoeff r₂ • (b₁ * x₁ + y₁ ^ 2) - constantCoeff r₁ • y₁ ^ 2 +
                constantCoeff r₃ • (y₁ * b₁) := by
            rw [hR_eq, hQ_1]; simp only [MvPolynomial.smul_eq_C_mul]; ring
          rw [heq]
          exact Subalgebra.add_mem _ (Subalgebra.sub_mem _ (Subalgebra.sub_mem _ hR_V₁
            (Subalgebra.smul_mem _ (Subalgebra.add_mem _ (Subalgebra.mul_mem _
              (Algebra.subset_adjoin hb₁W) (Algebra.subset_adjoin hx₁W))
              (Subalgebra.pow_mem _ (Algebra.subset_adjoin hy₁W) 2)) _))
            (Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Algebra.subset_adjoin hy₁W) 2) _))
            (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (Algebra.subset_adjoin hy₁W)
              (Algebra.subset_adjoin hb₁W)) _)
        by_cases hc0 : constantCoeff r₁ • x₁ + constantCoeff r₃ • y₁ = 0
        · have h4 := Fintype.linearIndependent_iff.mp hind₁
            ![0, 0, constantCoeff r₁, constantCoeff r₃] (by
              simpa [Fin.sum_univ_four] using hc0)
          have h42 := h4 2
          have h43 := h4 3
          simp only [Matrix.cons_val] at h42 h43
          rw [h42, h43, zero_smul, zero_smul, zero_add, add_zero] at hR_eq
          have hRP_prop : pickR P = (constantCoeff r₂ * c₁⁻¹) • P := by
            rw [hR_eq, hP_1, smul_smul, mul_assoc, inv_mul_cancel₀ hc₁0, mul_one]
          have hindRP := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg h1.1
            (Finset.mem_filter.mp hPF2).1 h1.2.2.1
          have hr2_ne : constantCoeff r₂ ≠ 0 := fun h0 ↦
            ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 (pickR P) h1.1).ne_zero (by rw [hR_eq, h0,
              zero_smul])
          exact (linearIndependent_pair_iff_not_proportional
            ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 (pickR P) h1.1).ne_zero).mp hindRP
            (constantCoeff r₂ * c₁⁻¹)⁻¹ (by
            rw [hRP_prop, inv_smul_smul₀ (mul_ne_zero hr2_ne (inv_ne_zero hc₁0))])
        · have ha₁_old : a₁ ∈ linSpaceOld (a₁ * (constantCoeff r₁ • x₁ +
          constantCoeff r₃ • y₁)) := by
            have ha₁0 : a₁ ≠ 0 := fun h0 ↦ ha₁_not (h0 ▸ W.V₁.zero_mem)
            have hlin_c : constantCoeff r₁ • x₁ + constantCoeff r₃ • y₁ ∈ linearForms σ K :=
              Submodule.add_mem _ (Submodule.smul_mem _ _ hx₁) (Submodule.smul_mem _ _ hy₁)
            have hrk1 : quadRank (a₁ * (constantCoeff r₁ • x₁ + constantCoeff r₃ • y₁)) = 1 :=
              (quadRank_eq_one_iff (mul_mem_quadForms ha₁ hlin_c)).mpr
                ⟨mul_ne_zero ha₁0 hc0, a₁, ha₁, _, hlin_c, rfl⟩
            have hdec : IsQuadDecomp (a₁ * (constantCoeff r₁ • x₁ + constantCoeff r₃ • y₁)) 1
                ![a₁] ![constantCoeff r₁ • x₁ + constantCoeff r₃ • y₁] :=
              ⟨fun i ↦ by fin_cases i; exact ha₁, fun i ↦ by fin_cases i; exact hlin_c, by simp⟩
            rw [← minimal_repr_span_eq_linSpaceOld_of_eq hdec hrk1]
            exact Submodule.subset_span (Or.inl ⟨0, rfl⟩)
          exact ha₁_not (linSpaceOld_le_of_mem_adjoin W.hV₁ ha_prod ha₁_old)
      rw [mem_cleanBadSet_iff_finrank_lt W hLQ_lin h1.1 (Or.inr hRq)]
      have hR_univ : IsUnivariateOver W (pickR P) := (huniv (pickR P) h1.1).resolve_left hR_notW
      have hd0 : quadDist (W.addLinear hLQ_lin) (pickR P) = 0 :=
        (quadDist_eq_zero_iff _ hRq).mpr hR_in_aug
      rw [relLinQuot_of_quadDist_eq_zero _ hRq hd0, finrank_bot,
        (isUnivariateOver_iff.mp hR_univ).2]
      omega
    have hlt := hcl.card_cleanBadSet_lt hFne hLQ_lin hLQ_dim8
    have hcard_eq : (S_in.image pickR).card = S_in.card := Finset.card_image_of_injOn hpick_inj
    have hle : (S_in.card : ℝ) ≤ ((cleanBadSet W hLQ_lin F).card : ℝ) := by
      rw [← hcard_eq]; exact_mod_cast Finset.card_le_card himg_sub
    linarith
  -- Step 2: Bound `|{P ∈ FLinearRel F Q \ K[W.V₁] | relLinQuot W P = relLinQuot W Q}| < (ε/3) m`!
  let S_same := (FLinearRel F Q).filter fun P ↦
    P ∉ Algebra.adjoin K (W.V₁ : Set _) ∧ relLinQuot W P = relLinQuot W Q
  have hS_same_lt : (S_same.card : ℝ) < (δ / 30) * (F.card : ℝ) := by
    have hsub : S_same ⊆ cleanBadSet W hLQ_lin F := by
      intro P hP
      have hP_rel : P ∈ FLinearRel F Q := (Finset.mem_filter.mp hP).1
      have hP_notV₁ : P ∉ Algebra.adjoin K (W.V₁ : Set _) := (Finset.mem_filter.mp hP).2.1
      have hP_qeq : relLinQuot W P = relLinQuot W Q := (Finset.mem_filter.mp hP).2.2
      have hPF2 : P ∈ F2 F :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP_rel).1).1).1
      have hPF : P ∈ F := (Finset.mem_filter.mp hPF2).1
      have hPq : P ∈ quadForms σ K := (Finset.mem_filter.mp hPF2).2
      have hPinfo := quadRank_eq_two_of_mem_FLinearRel hcfg hQF2 hP_rel
      have hP_notW : P ∉ W.subalgebra := fun hPW ↦
        hP_notV₁ (lowRank_quad_in_robust_subalgebra hrob hPq hPW (by omega))
      have hP_univ : IsUnivariateOver W P := (huniv P hPF).resolve_left hP_notW
      have ha_LQ : a ∈ linSpace Q := by
        have hdec : IsQuadDecomp Q 2 ![a, y] ![x, y] :=
          ⟨fun i ↦ by fin_cases i <;> first | exact ha | exact W.hV₁ hy_W,
           fun i ↦ by fin_cases i <;> first | exact W.hV₁ hx_W | exact W.hV₁ hy_W,
           by rw [Fin.sum_univ_two, hQ_eq]; simp [sq]⟩
        rw [hQinfo.2.2.1, ← minimal_repr_span_eq_linSpaceOld_of_eq hdec hQinfo.1]
        exact Submodule.subset_span (Or.inl ⟨0, rfl⟩)
      have ha_span_le : K ∙ a ≤ linearForms σ K := by
        rw [Submodule.span_le, Set.singleton_subset_iff]; exact ha
      have hP_in_a :=
        (univariate_quad_decomp (by omega) hrob hPq hP_univ).2 ha (hP_qeq.trans hQ_quot)
      obtain ⟨-, -, -, -, -, -, -, hP_aug_a, -⟩ := hP_in_a
      have hP_aug : P ∈ (W.addLinear hLQ_lin).subalgebra := by
        refine Algebra.adjoin_mono ?_ hP_aug_a
        intro z hz
        rcases Submodule.mem_sup.mp hz with ⟨v, hv, w, hw, rfl⟩
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (sup_le_sup_left
            ((Submodule.span_singleton_le_iff_mem _ _).mpr ha_LQ) W.V₁ hv))
          (Submodule.mem_sup_right hw)
      rw [mem_cleanBadSet_iff_finrank_lt W hLQ_lin hPF (Or.inr hPq)]
      have hd0 : quadDist (W.addLinear hLQ_lin) P = 0 := (quadDist_eq_zero_iff _ hPq).mpr hP_aug
      rw [relLinQuot_of_quadDist_eq_zero _ hPq hd0, finrank_bot,
        (isUnivariateOver_iff.mp hP_univ).2]
      omega
    have hlt := hcl.card_cleanBadSet_lt hFne hLQ_lin hLQ_dim8
    have hle : (S_same.card : ℝ) ≤ ((cleanBadSet W hLQ_lin F).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith
  -- Step 3: Pick `P ∈ FLinearRel F Q \ (S_in ∪ S_same)`!
  have hex_P : ∃ P ∈ FLinearRel F Q,
      P ∉ Algebra.adjoin K (W.V₁ : Set _) ∧ relLinQuot W P ≠ relLinQuot W Q := by
    by_contra! hall
    have hsub : FLinearRel F Q ⊆ S_in ∪ S_same := by
      intro P hP
      by_cases h1 : P ∈ Algebra.adjoin K (W.V₁ : Set _)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h1, hall P hP h1⟩)
    have hle : ((FLinearRel F Q).card : ℝ) ≤ (S_in.card : ℝ) + (S_same.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFne.card_pos
    have : (δ / 30) * (F.card : ℝ) + (δ / 30) * (F.card : ℝ) < ε * (F.card : ℝ) := by
      dsimp only [ε]; nlinarith
    linarith
  obtain ⟨P, hP, hP_notV₁, hP_qne⟩ := hex_P
  have hPF2 : P ∈ F2 F :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP).1).1).1
  have hPF : P ∈ F := (Finset.mem_filter.mp hPF2).1
  have hPq : P ∈ quadForms σ K := (Finset.mem_filter.mp hPF2).2
  have hPirr : Irreducible P := (isDeltaRadSG2Config_iff.mp hcfg).2.2.1 P hPF
  have hPinfo := quadRank_eq_two_of_mem_FLinearRel hcfg hQF2 hP
  have hP_notW : P ∉ W.subalgebra := fun hPW ↦
    hP_notV₁ (lowRank_quad_in_robust_subalgebra hrob hPq hPW (by omega))
  have hP_univ : IsUnivariateOver W P := (huniv P hPF).resolve_left hP_notW
  -- Show `linSpace Q ≠ linSpace P` (otherwise `relLinQuot W Q = relLinQuot W P`!).
  -- First note: for ANY rank-2 univariate quadratic `A` with `relLinQuot W A = K ∙ W.toLinearQuot
  -- hz`,
  -- we have `linSpace A ≤ W.V₁ ⊔ (K ∙ z)`!
  have hlin_le_sup_z : ∀ {A z : MvPolynomial σ K} (hA : A ∈ quadForms σ K)
      (hrk : quadRank A = 2) (hAu : IsUnivariateOver W A) (hz : z ∈ linearForms σ K),
      relLinQuot W A = K ∙ W.toLinearQuot hz →
      linSpace A ≤ W.V₁ ⊔ (K ∙ z) := by
    intro A z hA hrk hAu hz hspan
    obtain ⟨A₀, hA₀_alg, hA₀_q, α, v, hvW, hA_eq, -, -⟩ :=
      (univariate_quad_decomp (by omega) hrob hA hAu).2 hz hspan
    have hA₀_rk : quadRank A₀ < 17 := by
      have heq : A₀ = A - z * (α • z + v) := by rw [hA_eq]; ring
      rw [heq]
      have hzv_lin : α • z + v ∈ linearForms σ K :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ hz) (W.hV₁ hvW)
      have h1 := quadRank_sub_le hA (mul_mem_quadForms hz hzv_lin)
      have h2 := quadRank_mul_le_one hz hzv_lin
      omega
    have hA₀_V₁ : A₀ ∈ Algebra.adjoin K (W.V₁ : Set _) :=
      lowRank_quad_in_robust_subalgebra hrob hA₀_q hA₀_alg hA₀_rk
    have hA_in : A ∈ Algebra.adjoin K ((W.V₁ ⊔ (K ∙ z) : Submodule K _) : Set _) := by
      rw [hA_eq]
      exact Subalgebra.add_mem _
        (Algebra.adjoin_mono (fun _ hx ↦ Submodule.mem_sup_left hx) hA₀_V₁)
        (Subalgebra.mul_mem _
          (Algebra.subset_adjoin (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z)))
          (Subalgebra.add_mem _
            (Subalgebra.smul_mem _ (Algebra.subset_adjoin
              (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))) α)
            (Algebra.subset_adjoin (Submodule.mem_sup_left hvW))))
    rw [linSpace_of_mem_quadForms hA, hrk]; simp only [Nat.reduceLeDiff, ↓reduceIte]
    exact linSpaceOld_le_of_mem_adjoin
      (sup_le W.hV₁ (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact hz)) hA_in
  obtain ⟨zP, hzP, hzP_not, hP_quot⟩ := (univariate_quad_decomp (by omega) hrob hPq hP_univ).1
  have hQ_lin_le : linSpace Q ≤ W.V₁ ⊔ (K ∙ a) := hlin_le_sup_z hQq hQinfo.1 hQ_univ ha hQ_quot
  have hP_lin_le : linSpace P ≤ W.V₁ ⊔ (K ∙ zP) := hlin_le_sup_z hPq hPinfo.2.1 hP_univ hzP hP_quot
  have hlin_ne : linSpace Q ≠ linSpace P := by
    intro heq
    have hP_in_Qa : P ∈ Algebra.adjoin K ((W.V₁ ⊔ (K ∙ a) : Submodule K _) : Set _) :=
      Algebra.adjoin_mono (heq ▸ hQ_lin_le) (mem_adjoin_linSpace hPq)
    -- Then `relLinQuot W P ≤ K ∙ W.toLinearQuot ha`, contradicting `hP_qne`!
    have hPz_le : relLinQuot W P ≤ relLinQuot W Q := by
      rw [hP_quot, hQ_quot, Submodule.span_singleton_le_iff_mem]
      obtain ⟨P₀, hP₀_alg, hP₀_q, αP, vP, hvPW, hP_eq', -, -⟩ :=
        (univariate_quad_decomp (by omega) hrob hPq hP_univ).2 hzP hP_quot
      have hP₀_V₁ : P₀ ∈ Algebra.adjoin K (W.V₁ : Set _) := by
        have hP₀_rk : quadRank P₀ < 17 := by
          have heq' : P₀ = P - zP * (αP • zP + vP) := by rw [hP_eq']; ring
          rw [heq']
          have hzv : αP • zP + vP ∈ linearForms σ K :=
            Submodule.add_mem _ (Submodule.smul_mem _ _ hzP) (W.hV₁ hvPW)
          have h1 := quadRank_sub_le hPq (mul_mem_quadForms hzP hzv)
          have h2 := quadRank_mul_le_one hzP hzv
          omega
        exact lowRank_quad_in_robust_subalgebra hrob hP₀_q hP₀_alg hP₀_rk
      have hprod_in : zP * (αP • zP +
        vP) ∈ Algebra.adjoin K ((W.V₁ ⊔ (K ∙ a) : Submodule K _) : Set _) := by
        have heq' : zP * (αP • zP + vP) = P - P₀ := by rw [hP_eq']; ring
        rw [heq']
        exact Subalgebra.sub_mem _ hP_in_Qa
          (Algebra.adjoin_mono (fun _ hx ↦ Submodule.mem_sup_left hx) hP₀_V₁)
      have hprod_ne : zP * (αP • zP + vP) ≠ 0 := by
        intro h0; rw [h0, add_zero] at hP_eq'; exact hP_notW (hP_eq' ▸ hP₀_alg)
      have hzv : αP • zP + vP ∈ linearForms σ K :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ hzP) (W.hV₁ hvPW)
      have hrk1 : quadRank (zP * (αP • zP + vP)) = 1 :=
        (quadRank_eq_one_iff (mul_mem_quadForms hzP hzv)).mpr ⟨hprod_ne, zP, hzP, _, hzv, rfl⟩
      have hdec : IsQuadDecomp (zP * (αP • zP + vP)) 1 ![zP] ![αP • zP + vP] :=
        ⟨fun i ↦ by fin_cases i; exact hzP, fun i ↦ by fin_cases i; exact hzv, by simp⟩
      have hzP_old : zP ∈ linSpaceOld (zP * (αP • zP + vP)) := by
        rw [← minimal_repr_span_eq_linSpaceOld_of_eq hdec hrk1]
        exact Submodule.subset_span (Or.inl ⟨0, rfl⟩)
      have hzP_sup : zP ∈ W.V₁ ⊔ (K ∙ a) :=
        linSpaceOld_le_of_mem_adjoin
          (sup_le W.hV₁ (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact ha))
          hprod_in hzP_old
      rcases Submodule.mem_sup.mp hzP_sup with ⟨w, hwW, u, hu_a, hwu⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu_a
      have hmk : W.toLinearQuot hzP = c • W.toLinearQuot ha := by
        have h1 : (⟨zP, hzP⟩ : linearForms σ K) = ⟨w, W.hV₁ hwW⟩ + c • ⟨a, ha⟩ :=
          Subtype.ext hwu.symm
        change W.mkLinearQuot ⟨zP, hzP⟩ = c • W.mkLinearQuot ⟨a, ha⟩
        rw [h1, map_add, map_smul]
        have hw0 : W.mkLinearQuot ⟨w, W.hV₁ hwW⟩ = 0 :=
          (W.toLinearQuot_eq_zero_iff (W.hV₁ hwW)).mpr hwW
        rw [hw0, zero_add]
      rw [hmk]; exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
    have : FiniteDimensional K (relLinQuot W Q) := (finrank_relLinQuot_le_eight W Q).1
    exact hP_qne (Submodule.eq_of_le_of_finrank_eq hPz_le
      (by rw [(isUnivariateOver_iff.mp hP_univ).2, (isUnivariateOver_iff.mp hQ_univ).2]))
  -- Step 4: Apply Proposition 3.10 to `(Q, P)` -> `Q = a' * x' + y' ^ 2`, `P = c • (b' * x' + y' ^
  -- 2)`.
  have hnr := not_isRadical_and_no_sq_of_mem_FLinearRel hP
  obtain ⟨a', b', x', y', c, ha', hb', hx', hy', hind', hc0, hQ_eq', hP_eq', -, -⟩ :=
    xy_primary_structure hQq hPq hQirr hPirr hlin_ne hnr.1 hnr.2
  have hQdec' : IsQuadDecomp Q 2 ![a', y'] ![x', y'] :=
    ⟨fun i ↦ by fin_cases i <;> assumption, fun i ↦ by fin_cases i <;> assumption,
      by rw [Fin.sum_univ_two, hQ_eq']; simp [sq]⟩
  have hPdec' : IsQuadDecomp P 2 ![c • b', c • y'] ![x', y'] :=
    ⟨fun i ↦ by fin_cases i <;> exact Submodule.smul_mem _ _ (by assumption),
     fun i ↦ by fin_cases i <;> assumption, by
      rw [Fin.sum_univ_two, hP_eq']; simp [sq, smul_add]⟩
  have hspQ' := minimal_repr_span_eq_linSpaceOld_of_eq hQdec' hQinfo.1
  have hspP' := minimal_repr_span_eq_linSpaceOld_of_eq hPdec' hPinfo.2.1
  -- Show `linSpace Q ⊓ linSpace P ≤ W.V₁`, so `x', y' ∈ W.V₁`!
  have hinf_le_W : linSpace Q ⊓ linSpace P ≤ W.V₁ := by
    intro u ⟨huQ, huP⟩
    have hu_lin : u ∈ linearForms σ K := hLQ_lin huQ
    have hq_mem1 : W.toLinearQuot hu_lin ∈ relLinQuot W Q := by
      rcases Submodule.mem_sup.mp (hQ_lin_le huQ) with ⟨w, hwW, v, hva, hwu⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hva
      rw [hQ_quot]
      have h1 : (⟨u, hu_lin⟩ : linearForms σ K) = ⟨w, W.hV₁ hwW⟩ + r • ⟨a, ha⟩ :=
        Subtype.ext hwu.symm
      have hw0 : W.mkLinearQuot ⟨w, W.hV₁ hwW⟩ = 0 :=
        (W.toLinearQuot_eq_zero_iff (W.hV₁ hwW)).mpr hwW
      change W.mkLinearQuot ⟨u, hu_lin⟩ ∈ _
      rw [h1, map_add, map_smul, hw0, zero_add]
      exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)
    have hq_mem2 : W.toLinearQuot hu_lin ∈ relLinQuot W P := by
      rcases Submodule.mem_sup.mp (hP_lin_le huP) with ⟨w, hwW, v, hvz, hwu⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hvz
      rw [hP_quot]
      have h1 : (⟨u, hu_lin⟩ : linearForms σ K) = ⟨w, W.hV₁ hwW⟩ + r • ⟨zP, hzP⟩ :=
        Subtype.ext hwu.symm
      have hw0 : W.mkLinearQuot ⟨w, W.hV₁ hwW⟩ = 0 :=
        (W.toLinearQuot_eq_zero_iff (W.hV₁ hwW)).mpr hwW
      change W.mkLinearQuot ⟨u, hu_lin⟩ ∈ _
      rw [h1, map_add, map_smul, hw0, zero_add]
      exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)
    by_contra hu_notW
    have huq_ne : W.toLinearQuot hu_lin ≠ 0 :=
      fun h0 ↦ hu_notW ((W.toLinearQuot_eq_zero_iff hu_lin).mp h0)
    have hleQ : K ∙ W.toLinearQuot hu_lin ≤ relLinQuot W Q :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr hq_mem1
    have hleP : K ∙ W.toLinearQuot hu_lin ≤ relLinQuot W P :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr hq_mem2
    have : FiniteDimensional K (relLinQuot W Q) := (finrank_relLinQuot_le_eight W Q).1
    have : FiniteDimensional K (relLinQuot W P) := (finrank_relLinQuot_le_eight W P).1
    have heqQ : K ∙ W.toLinearQuot hu_lin = relLinQuot W Q :=
      Submodule.eq_of_le_of_finrank_eq hleQ (by rw [finrank_span_singleton huq_ne,
        (isUnivariateOver_iff.mp hQ_univ).2])
    have heqP : K ∙ W.toLinearQuot hu_lin = relLinQuot W P :=
      Submodule.eq_of_le_of_finrank_eq hleP (by rw [finrank_span_singleton huq_ne,
        (isUnivariateOver_iff.mp hP_univ).2])
    exact hP_qne (heqP.symm.trans heqQ)
  have hx'W : x' ∈ W.V₁ := hinf_le_W
    ⟨hQinfo.2.2.1 ▸ hspQ' ▸ Submodule.subset_span (Or.inr ⟨0, rfl⟩),
     hPinfo.2.2.2.1 ▸ hspP' ▸ Submodule.subset_span (Or.inr ⟨0, rfl⟩)⟩
  have hy'W : y' ∈ W.V₁ := hinf_le_W
    ⟨hQinfo.2.2.1 ▸ hspQ' ▸ Submodule.subset_span (Or.inr ⟨1, rfl⟩),
     hPinfo.2.2.2.1 ▸ hspP' ▸ Submodule.subset_span (Or.inr ⟨1, rfl⟩)⟩
  have ha'LQ : a' ∈ linSpace Q := hQinfo.2.2.1 ▸ hspQ' ▸ Submodule.subset_span (Or.inl ⟨0, rfl⟩)
  have hb'LP : b' ∈ linSpace P := by
    have hcb : c • b' ∈ linSpace P :=
      hPinfo.2.2.2.1 ▸ hspP' ▸ Submodule.subset_span (Or.inl ⟨0, rfl⟩)
    simpa [inv_smul_smul₀ hc0] using (linSpace P).smul_mem c⁻¹ hcb
  -- Show `W.toLinearQuot ha'` and `W.toLinearQuot hb'` are linearly independent!
  have ha'b'_quot_ind : LinearIndependent K ![W.toLinearQuot ha', W.toLinearQuot hb'] := by
    have ha'_not : a' ∉ W.V₁ := fun h ↦ hQ_notV₁ (by
      rw [hQ_eq']; exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Algebra.subset_adjoin h)
        (Algebra.subset_adjoin hx'W)) (Subalgebra.pow_mem _ (Algebra.subset_adjoin hy'W) 2))
    have hb'_not : b' ∉ W.V₁ := fun h ↦ hP_notV₁ (by
      rw [hP_eq']; exact Subalgebra.smul_mem _ (Subalgebra.add_mem _ (Subalgebra.mul_mem _
        (Algebra.subset_adjoin h) (Algebra.subset_adjoin hx'W))
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin hy'W) 2)) _)
    have ha'q_ne : W.toLinearQuot ha' ≠ 0 :=
      fun h0 ↦ ha'_not ((W.toLinearQuot_eq_zero_iff ha').mp h0)
    have hb'q_ne : W.toLinearQuot hb' ≠ 0 :=
      fun h0 ↦ hb'_not ((W.toLinearQuot_eq_zero_iff hb').mp h0)
    have ha'q_mem : W.toLinearQuot ha' ∈ relLinQuot W Q := by
      rcases Submodule.mem_sup.mp (hQ_lin_le ha'LQ) with ⟨w, hwW, v, hva, hwu⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hva
      rw [hQ_quot]
      have h1 : (⟨a', ha'⟩ : linearForms σ K) = ⟨w, W.hV₁ hwW⟩ + r • ⟨a, ha⟩ := Subtype.ext hwu.symm
      have hw0 : W.mkLinearQuot ⟨w, W.hV₁ hwW⟩ = 0 :=
        (W.toLinearQuot_eq_zero_iff (W.hV₁ hwW)).mpr hwW
      change W.mkLinearQuot ⟨a', ha'⟩ ∈ _
      rw [h1, map_add, map_smul, hw0, zero_add]
      exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)
    have hb'q_mem : W.toLinearQuot hb' ∈ relLinQuot W P := by
      rcases Submodule.mem_sup.mp (hP_lin_le hb'LP) with ⟨w, hwW, v, hvz, hwu⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hvz
      rw [hP_quot]
      have h1 : (⟨b', hb'⟩ : linearForms σ K) = ⟨w, W.hV₁ hwW⟩ + r • ⟨zP, hzP⟩ :=
        Subtype.ext hwu.symm
      have hw0 : W.mkLinearQuot ⟨w, W.hV₁ hwW⟩ = 0 :=
        (W.toLinearQuot_eq_zero_iff (W.hV₁ hwW)).mpr hwW
      change W.mkLinearQuot ⟨b', hb'⟩ ∈ _
      rw [h1, map_add, map_smul, hw0, zero_add]
      exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)
    have : FiniteDimensional K (relLinQuot W Q) := (finrank_relLinQuot_le_eight W Q).1
    have : FiniteDimensional K (relLinQuot W P) := (finrank_relLinQuot_le_eight W P).1
    have hspQ_eq : K ∙ W.toLinearQuot ha' = relLinQuot W Q :=
      Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr ha'q_mem)
        (by rw [finrank_span_singleton ha'q_ne, (isUnivariateOver_iff.mp hQ_univ).2])
    have hspP_eq : K ∙ W.toLinearQuot hb' = relLinQuot W P :=
      Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hb'q_mem)
        (by rw [finrank_span_singleton hb'q_ne, (isUnivariateOver_iff.mp hP_univ).2])
    rw [Fintype.linearIndependent_iff]
    intro r hr
    rw [Fin.sum_univ_two] at hr
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hr
    by_cases hr1 : r 1 = 0
    · rw [hr1, zero_smul, add_zero, smul_eq_zero] at hr
      have hr0 : r 0 = 0 := hr.resolve_right ha'q_ne
      intro i; fin_cases i <;> assumption
    · exfalso
      have hb'_in_Q : W.toLinearQuot hb' ∈ relLinQuot W Q := by
        rw [← hspQ_eq]
        have h1 : W.toLinearQuot hb' = (-(r 1)⁻¹ * r 0) • W.toLinearQuot ha' := by
          have h2 : r 1 • W.toLinearQuot hb' = -(r 0 • W.toLinearQuot ha') :=
            eq_neg_of_add_eq_zero_right hr
          calc
            W.toLinearQuot hb' = (r 1)⁻¹ • (r 1 • W.toLinearQuot hb') :=
              (inv_smul_smul₀ hr1 _).symm
            _ = (-(r 1)⁻¹ * r 0) • W.toLinearQuot ha' := by
              rw [h2, smul_neg, smul_smul, ← neg_smul, neg_mul]
        rw [h1]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      have hle : relLinQuot W P ≤ relLinQuot W Q := by
        rw [← hspP_eq, Submodule.span_singleton_le_iff_mem]; exact hb'_in_Q
      exact hP_qne (Submodule.eq_of_le_of_finrank_eq hle
        (by rw [(isUnivariateOver_iff.mp hP_univ).2, (isUnivariateOver_iff.mp hQ_univ).2]))
  -- Step 5: Pick `R ∈ √(Q, P) ∩ F \ {Q, P}` and derive a contradiction (`flinear.tex:101-110`)!
  have hrelP : P ∈ F2Rel F Q := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP).1).1
  obtain ⟨-, R, hRF, hRQ, hRP, hRrad⟩ := (Finset.mem_filter.mp hrelP).2
  let P' := b' * x' + y' ^ 2
  have hrad_eq : (Ideal.span ({Q, P} : Set (MvPolynomial σ K))).radical =
      Ideal.span ({Q, P', y' * (a' - b')} : Set (MvPolynomial σ K)) := by
    have hsp : Ideal.span ({Q, P} : Set _) = Ideal.span {Q, P'} := by
      apply le_antisymm
      · rw [Ideal.span_le]; rintro z (rfl | rfl)
        · exact Ideal.subset_span (Set.mem_insert _ _)
        · rw [hP_eq', MvPolynomial.smul_eq_C_mul]
          exact Ideal.mul_mem_left _ _
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      · rw [Ideal.span_le]; rintro z (rfl | rfl)
        · exact Ideal.subset_span (Set.mem_insert _ _)
        · have heq : P' = c⁻¹ • P := by rw [hP_eq', inv_smul_smul₀ hc0]
          rw [heq, MvPolynomial.smul_eq_C_mul]
          exact Ideal.mul_mem_left _ _
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rw [hsp, hQ_eq']
    exact radical_span_ax_add_y_sq ha' hb' hx' hy' hind'
  rw [hrad_eq, Ideal.mem_span_insert] at hRrad
  obtain ⟨r₁, g', hg', hRg⟩ := hRrad
  rw [Ideal.mem_span_pair] at hg'
  obtain ⟨r₂, r₃, rfl⟩ := hg'
  have hP'q : P' ∈ quadForms σ K := (hb'.mul hx').add (hy'.pow 2)
  have hYq : y' * (a' - b') ∈ quadForms σ K := hy'.mul (Submodule.sub_mem _ ha' hb')
  have hRq : R ∈ quadForms σ K := by
    rcases (isDeltaRadSG2Config_iff.mp hcfg).2.2.2.1 R hRF with hR1 | hR2
    · exfalso
      have h1c : homogeneousComponent 1 R = 0 := by
        rw [hRg, map_add, map_add, hQq.homogeneousComponent_mul_right r₁ 1,
          hP'q.homogeneousComponent_mul_right r₂ 1, hYq.homogeneousComponent_mul_right r₃ 1]
        simp
      rw [homogeneousComponent_eq_self hR1] at h1c
      exact ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 R hRF).ne_zero h1c
    · exact hR2
  set α := constantCoeff r₁
  set β := constantCoeff r₂
  set γ := constantCoeff r₃
  have hR_eq : R = α • Q + β • P' + γ • (y' * (a' - b')) := by
    have h2c : homogeneousComponent 2 R = α • Q + β • P' + γ • (y' * (a' - b')) := by
      rw [hRg, map_add, map_add, hQq.homogeneousComponent_mul_right r₁ 2,
        hP'q.homogeneousComponent_mul_right r₂ 2, hYq.homogeneousComponent_mul_right r₃ 2]
      simp only [α, β, γ, le_refl, ↓reduceIte, Nat.sub_self, homogeneousComponent_zero,
        MvPolynomial.smul_eq_C_mul, ← MvPolynomial.constantCoeff_eq, add_assoc]
    rwa [homogeneousComponent_eq_self hRq] at h2c
  have hγ0 : γ ≠ 0 := by
    intro hγ_eq
    rw [hγ_eq, zero_smul, add_zero] at hR_eq
    have hnot_sp : P ∉ FSpanRel F Q :=
      fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP).1).2 (Finset.mem_union_left _ h)
    apply hnot_sp
    refine Finset.mem_filter.mpr ⟨hrelP, R, hRF, hRQ, hRP, ?_⟩
    rw [hR_eq]
    have hP'_in : P' ∈ Ideal.span ({Q, P} : Set _) := by
      have heq : P' = c⁻¹ • P := by rw [hP_eq', inv_smul_smul₀ hc0]
      rw [heq, MvPolynomial.smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hQ_id : α • Q ∈ Ideal.span ({Q, P} : Set (MvPolynomial σ K)) := by
      rw [MvPolynomial.smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
    have hP'_id : β • P' ∈ Ideal.span ({Q, P} : Set (MvPolynomial σ K)) := by
      rw [MvPolynomial.smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _ hP'_in
    exact Ideal.add_mem _ hQ_id hP'_id
  by_cases hαβ : α + β = 0
  · -- `R = (α • x' + γ • y') * (a' - b')`, contradicting `Irreducible R`!
    have hR_red : R = (α • x' + γ • y') * (a' - b') := by
      have hβ_eq : β = -α := eq_neg_of_add_eq_zero_right hαβ
      rw [hR_eq, hQ_eq', hβ_eq]; dsimp only [P']
      simp only [MvPolynomial.smul_eq_C_mul, map_neg]; ring
    exact (not_irreducible_quadForm_iff_exists_mul hRq
      ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 R hRF).ne_zero).mpr
      ⟨α • x' + γ • y', a' - b',
        Submodule.add_mem _ (Submodule.smul_mem _ _ hx') (Submodule.smul_mem _ _ hy'),
        Submodule.sub_mem _ ha' hb', hR_red⟩ ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 R hRF)
  · -- `α + β ≠ 0` and `γ ≠ 0`: `R' = x' * (α a' + β b') + y' * (γ (a' - b'))` has rank 2 and
    -- `linSpaceOld R' = span {x', y', a', b'}`, forcing `finrank (relLinQuot W R) = 2`,
    -- contradicting `R ∈ W.subalgebra ∨ IsUnivariateOver W R`!
    let R' := x' * (α • a' + β • b') + y' * (γ • (a' - b'))
    have hR'_eq : R - (α + β) • y' ^ 2 = R' := by
      rw [hR_eq, hQ_eq']; dsimp only [P', R']
      simp only [MvPolynomial.smul_eq_C_mul, map_add]; ring
    have hu_lin : α • a' + β • b' ∈ linearForms σ K :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ ha') (Submodule.smul_mem _ _ hb')
    have hv_lin : γ • (a' - b') ∈ linearForms σ K :=
      Submodule.smul_mem _ _ (Submodule.sub_mem _ ha' hb')
    have hR'_q : R' ∈ quadForms σ K := (hx'.mul hu_lin).add (hy'.mul hv_lin)
    -- `x', y', α a' + β b', γ (a' - b')` are linearly independent (`det = -γ (α + β) ≠ 0`),
    -- so `quadRank R' = 2`!
    have hind_R' : LinearIndependent K ![x', y', α • a' + β • b', γ • (a' - b')] := by
      rw [Fintype.linearIndependent_iff]
      intro w hw
      rw [Fin.sum_univ_four] at hw
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hw
      have h4 := Fintype.linearIndependent_iff.mp hind'
        ![w 2 * α + w 3 * γ, w 2 * β - w 3 * γ, w 0, w 1] (by
          rw [Fin.sum_univ_four]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          simp only [MvPolynomial.smul_eq_C_mul, map_add, map_sub, map_mul] at hw ⊢
          linear_combination hw)
      have hw0 : w 0 = 0 := h4 2
      have hw1 : w 1 = 0 := h4 3
      have h2 := h4 0
      have h3 := h4 1
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2 h3
      have hw2 : w 2 = 0 := (mul_eq_zero.mp (by linear_combination h2 + h3 :
        w 2 * (α + β) = 0)).resolve_right hαβ
      have hw3 : w 3 = 0 := by
        rw [hw2, zero_mul, zero_add] at h2
        exact (mul_eq_zero.mp h2).resolve_right hγ0
      intro i; fin_cases i <;> assumption
    have hR'_rk2 : quadRank R' = 2 := by
      have hle2 : quadRank R' ≤ 2 := quadRank_le_of_repr (a := ![x', y'])
        (b := ![α • a' + β • b', γ • (a' - b')])
        ⟨fun i ↦ by fin_cases i <;> assumption, fun i ↦ by fin_cases i <;> assumption,
          by rw [Fin.sum_univ_two]; rfl⟩
      have hge2 : 2 ≤ quadRank R' := by
        by_contra hlt
        have hrk1 : quadRank R' ≤ 1 := by omega
        -- `linSpaceOld R'` has dimension `≤ 2`, yet `R' = x' u + y' v` with 4 independent forms
        -- cannot be `s * t` (`s, t ∈ S_1`): projecting mod `s` leaves `x' u + y' v = 0` on a
        -- ≥ 3-dim space!
        have hR'0 : R' ≠ 0 := by
          intro h0
          -- `x' * (α a' + β b') = -(y' * (γ (a' - b')))` with `x', y', u, v` lin indep ->
          -- impossible!
          have hx'0 : x' ≠ 0 := by simpa using hind_R'.ne_zero 0
          have hxp : Prime x' := UniqueFactorizationMonoid.irreducible_iff_prime.mp
            (irreducible_of_mem_linearForms hx' hx'0)
          have hprop : ∀ z ∈ linearForms σ K, x' ∣ z → ∃ t : K, z = t • x' := by
            intro z hz ⟨q, hq⟩
            by_cases hz0 : z = 0
            · exact ⟨0, by simp [hz0]⟩
            · have hz_hom : z.IsHomogeneous 1 := hz
              have hdq : q.IsHomogeneous q.totalDegree := (hq ▸ hz_hom).of_mul_right hx'0
              set dq := q.totalDegree
              have hsum : 1 + dq = 1 :=
                MvPolynomial.IsHomogeneous.inj_right (hq ▸ hx'.mul hdq) hz_hom hz0
              have hqC : q = C (constantCoeff q) := by
                have h1 := (homogeneousComponent_eq_self ((show dq = 0 by omega) ▸ hdq :
                  q.IsHomogeneous 0)).symm.trans (homogeneousComponent_zero q)
                rwa [← MvPolynomial.constantCoeff_eq] at h1
              exact ⟨constantCoeff q, by
                conv_lhs => rw [hq, hqC, mul_comm, ← MvPolynomial.smul_eq_C_mul]⟩
          rcases hxp.dvd_or_dvd (show x' ∣ y' * (γ • (a' - b')) from
              ⟨-(α • a' + β • b'), by dsimp only [R'] at h0; linear_combination h0⟩)
            with hd | hd
          · obtain ⟨t, ht⟩ := hprop y' hy' hd
            have h4 := Fintype.linearIndependent_iff.mp hind_R' ![t, -1, 0, 0] (by
              simp [Fin.sum_univ_four, ht])
            exact one_ne_zero (neg_eq_zero.mp (h4 1))
          · obtain ⟨t, ht⟩ := hprop _ hv_lin hd
            have h4 := Fintype.linearIndependent_iff.mp hind_R' ![t, 0, 0, -1] (by
              simp [Fin.sum_univ_four, ht])
            exact one_ne_zero (neg_eq_zero.mp (h4 3))
        have hrk_eq1 : quadRank R' = 1 := by
          have : quadRank R' ≠ 0 := fun h0 ↦ hR'0 ((quadRank_eq_zero_iff hR'_q).mp h0)
          omega
        obtain ⟨-, s, hs, t, ht, hst⟩ := (quadRank_eq_one_iff hR'_q).mp hrk_eq1
        obtain ⟨φ, hφs, -, hφ_lin, -, -, hφ_ker⟩ := exists_modLinearEnd hs
        have hφ0 : φ x' * φ (α • a' + β • b') + φ y' * φ (γ • (a' - b')) = 0 := by
          have h := congrArg φ hst
          dsimp only [R'] at h
          rw [map_add, map_mul, map_mul, map_mul, hφs, zero_mul] at h
          exact h
        have hdim_ker : ∀ (r₁ r₂ : Fin 4 → K),
            (∑ j : Fin 4, r₁ j • φ (![x', y', α • a' + β • b', γ • (a' - b')] j) = 0) →
            (∑ j : Fin 4, r₂ j • φ (![x', y', α • a' + β • b', γ • (a' - b')] j) = 0) →
            LinearIndependent K ![r₁, r₂] → False := by
          intro r₁ r₂ hr₁ hr₂ hrind
          have hmk_t : ∀ r : Fin 4 → K,
              (∑ j : Fin 4, r j • φ (![x', y', α • a' + β • b', γ • (a' - b')] j) = 0) →
              ∃ t : K, ∑ j : Fin 4, r j • ![x', y', α • a' + β • b', γ • (a' - b')] j = t • s := by
            intro r hr
            have hker : ∑ j : Fin 4, r j • ![x', y', α • a' + β • b', γ • (a' - b')] j ∈
                Ideal.span {s} := by
              rw [hφ_ker, map_sum]; simpa [map_smul] using hr
            have hlin : ∑ j : Fin 4, r j • ![x', y', α • a' + β • b', γ • (a' - b')] j ∈
                linearForms σ K :=
              Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (by fin_cases j <;> assumption)
            obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp ((mem_ideal_span_subspace_iff_mem
              (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact hs) hlin).mp
              (by rwa [ideal_span_coe_submodule_eq]))
            exact ⟨t, ht.symm⟩
          obtain ⟨t₁, ht₁⟩ := hmk_t r₁ hr₁
          obtain ⟨t₂, ht₂⟩ := hmk_t r₂ hr₂
          by_cases ht₁0 : t₁ = 0
          · rw [ht₁0, zero_smul] at ht₁
            exact (hrind.ne_zero 0) (funext (Fintype.linearIndependent_iff.mp hind_R' r₁ ht₁))
          · have hcomb0 : ∑ j : Fin 4, (t₂ * r₁ j - t₁ * r₂ j) •
                ![x', y', α • a' + β • b', γ • (a' - b')] j = 0 := by
              have h1 : t₂ • (∑ j : Fin 4, r₁ j • ![x', y', α • a' + β • b', γ • (a' - b')] j) -
                  t₁ • (∑ j : Fin 4, r₂ j • ![x', y', α • a' + β • b', γ • (a' - b')] j) = 0 := by
                rw [ht₁, ht₂, smul_smul, smul_smul, mul_comm t₂ t₁, sub_self]
              rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at h1
              convert h1 using 2 with j; rw [smul_smul, smul_smul, sub_smul]
            have hall0 := Fintype.linearIndependent_iff.mp hind_R' _ hcomb0
            have hdep := Fintype.linearIndependent_iff.mp hrind ![t₂, -t₁] (by
              ext j; have hj := hall0 j
              simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
                Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, Pi.zero_apply]
              linear_combination hj)
            exact ht₁0 (neg_eq_zero.mp (hdep 1))
        by_cases hφx0 : φ x' = 0
        · rw [hφx0, zero_mul, zero_add] at hφ0
          rcases mul_eq_zero.mp hφ0 with hφy0 | hφv0
          · exact hdim_ker ![1, 0, 0, 0] ![0, 1, 0, 0] (by simpa [Fin.sum_univ_four] using hφx0)
              (by simpa [Fin.sum_univ_four] using hφy0) (by
                rw [Fintype.linearIndependent_iff]; intro w hw
                have h0 : w 0 = 0 := by simpa [Fin.sum_univ_two] using congrFun hw 0
                have h1 : w 1 = 0 := by simpa [Fin.sum_univ_two] using congrFun hw 1
                intro k; fin_cases k <;> assumption)
          · exact hdim_ker ![1, 0, 0, 0] ![0, 0, 0, 1] (by simpa [Fin.sum_univ_four] using hφx0)
              (by simpa [Fin.sum_univ_four] using hφv0) (by
                rw [Fintype.linearIndependent_iff]; intro w hw
                have h0 : w 0 = 0 := by simpa [Fin.sum_univ_two] using congrFun hw 0
                have h3 : w 1 = 0 := by simpa [Fin.sum_univ_two] using congrFun hw 3
                intro k; fin_cases k <;> assumption)
        · have hp : Prime (φ x') := UniqueFactorizationMonoid.irreducible_iff_prime.mp
            (irreducible_of_mem_linearForms (hφ_lin x' hx').1 hφx0)
          have hprop : ∀ z ∈ linearForms σ K, φ x' ∣ z → ∃ μ : K, z = μ • φ x' := by
            intro z hz ⟨q, hq⟩
            by_cases hz0 : z = 0
            · exact ⟨0, by simp [hz0]⟩
            · have hz_hom : z.IsHomogeneous 1 := hz
              have hdq : q.IsHomogeneous q.totalDegree := (hq ▸ hz_hom).of_mul_right hφx0
              set dq := q.totalDegree
              have hsum : 1 + dq = 1 :=
                MvPolynomial.IsHomogeneous.inj_right (hq ▸ (hφ_lin x' hx').1.mul hdq) hz_hom hz0
              have hqC : q = C (constantCoeff q) := by
                have h1 := (homogeneousComponent_eq_self ((show dq = 0 by omega) ▸ hdq :
                  q.IsHomogeneous 0)).symm.trans (homogeneousComponent_zero q)
                rwa [← MvPolynomial.constantCoeff_eq] at h1
              exact ⟨constantCoeff q, by
                conv_lhs => rw [hq, hqC, mul_comm, ← MvPolynomial.smul_eq_C_mul]⟩
          rcases hp.dvd_or_dvd (show φ x' ∣ φ y' * φ (γ • (a' - b')) from
              ⟨-φ (α • a' + β • b'), by linear_combination hφ0⟩) with hd | hd
          · obtain ⟨μ, hμ⟩ := hprop _ (hφ_lin y' hy').1 hd
            have hother : φ (α • a' + β • b') + μ • φ (γ • (a' - b')) = 0 := by
              apply mul_left_cancel₀ hφx0
              rw [mul_zero, mul_add, mul_smul_comm, ← smul_mul_assoc, ← hμ, hφ0]
            exact hdim_ker ![μ, -1, 0, 0] ![0, 0, 1, μ]
              (by simp [Fin.sum_univ_four, sub_eq_add_neg, hμ])
              (by simpa [Fin.sum_univ_four] using hother) (by
                rw [Fintype.linearIndependent_iff]; intro w hw
                have h1 : -w 0 = 0 := by simpa [Fin.sum_univ_two] using congrFun hw 1
                have h2 : w 1 = 0 := by simpa [Fin.sum_univ_two] using congrFun hw 2
                intro k; fin_cases k
                · exact neg_eq_zero.mp h1
                · exact h2)
          · obtain ⟨μ, hμ⟩ := hprop _ (hφ_lin _ hv_lin).1 hd
            have hother : φ (α • a' + β • b') + μ • φ y' = 0 := by
              apply mul_left_cancel₀ hφx0
              rw [mul_zero]
              simp only [MvPolynomial.smul_eq_C_mul] at hμ hφ0 ⊢
              linear_combination hφ0 - φ y' * hμ
            exact hdim_ker ![μ, 0, 0, -1] ![0, μ, 1, 0]
              (by
                simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val, zero_smul, neg_smul, one_smul, add_zero, hμ]
                abel)
              (by simpa [Fin.sum_univ_four, add_comm] using hother) (by
                rw [Fintype.linearIndependent_iff]; intro w hw
                have h3 : -w 0 = 0 := by simpa [Fin.sum_univ_two] using congrFun hw 3
                have h2 : w 1 = 0 := by simpa [Fin.sum_univ_two] using congrFun hw 2
                intro k; fin_cases k
                · exact neg_eq_zero.mp h3
                · exact h2)
      exact le_antisymm hle2 hge2
    -- `R'` has rank 2 with `linSpaceOld R' = span {x', y', α a' + β b', γ (a' - b')}` containing
    -- `a', b'`, so `R` cannot be in `W.subalgebra` or `IsUnivariateOver W R`!
    have hR'_dec : IsQuadDecomp R' 2 ![x', y'] ![α • a' + β • b', γ • (a' - b')] :=
      ⟨fun i ↦ by fin_cases i <;> assumption, fun i ↦ by fin_cases i <;> assumption,
        by rw [Fin.sum_univ_two]; rfl⟩
    have hspR' := minimal_repr_span_eq_linSpaceOld_of_eq hR'_dec hR'_rk2
    have ha'_old : a' ∈ linSpaceOld R' := by
      have hu_m : α • a' + β • b' ∈ linSpaceOld R' :=
        hspR' ▸ Submodule.subset_span (Or.inr ⟨0, rfl⟩)
      have hv_m : γ • (a' - b') ∈ linSpaceOld R' :=
        hspR' ▸ Submodule.subset_span (Or.inr ⟨1, rfl⟩)
      have heq : a' = (α + β)⁻¹ • ((α • a' + β • b') + (β * γ⁻¹) • (γ • (a' - b'))) := by
        simp only [MvPolynomial.smul_eq_C_mul, map_mul]
        have h1 : (C (α + β)⁻¹ : MvPolynomial σ K) * (C α + C β) = 1 := by
          rw [← (MvPolynomial.C : K →+* MvPolynomial σ K).map_add, ← map_mul,
            inv_mul_cancel₀ hαβ, map_one]
        have h2 : (C γ⁻¹ : MvPolynomial σ K) * C γ = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hγ0, map_one]
        linear_combination -a' * h1 - C (α + β)⁻¹ * C β * (a' - b') * h2
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ hu_m (Submodule.smul_mem _ _ hv_m))
    have hb'_old : b' ∈ linSpaceOld R' := by
      have hu_m : α • a' + β • b' ∈ linSpaceOld R' :=
        hspR' ▸ Submodule.subset_span (Or.inr ⟨0, rfl⟩)
      have hv_m : γ • (a' - b') ∈ linSpaceOld R' :=
        hspR' ▸ Submodule.subset_span (Or.inr ⟨1, rfl⟩)
      have heq : b' = (α + β)⁻¹ • ((α • a' + β • b') - (α * γ⁻¹) • (γ • (a' - b'))) := by
        simp only [MvPolynomial.smul_eq_C_mul, map_mul]
        have h1 : (C (α + β)⁻¹ : MvPolynomial σ K) * (C α + C β) = 1 := by
          rw [← (MvPolynomial.C : K →+* MvPolynomial σ K).map_add, ← map_mul,
            inv_mul_cancel₀ hαβ, map_one]
        have h2 : (C γ⁻¹ : MvPolynomial σ K) * C γ = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hγ0, map_one]
        linear_combination -b' * h1 + C (α + β)⁻¹ * C α * (a' - b') * h2
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hu_m (Submodule.smul_mem _ _ hv_m))
    -- Now `R = (α + β) • y' ^ 2 + R'` with `(α + β) • y' ^ 2 ∈ W.subalgebra` and `quadRank R' = 2`.
    have hy2W_alg : (α + β) • y' ^ 2 ∈ W.subalgebra :=
      W.adjoin_V₁_le_subalgebra
        (Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Algebra.subset_adjoin hy'W) 2) _)
    have hy2W_q : (α + β) • y' ^ 2 ∈ quadForms σ K := Submodule.smul_mem _ _ (sq_mem_quadForms hy')
    have hR_le2 : quadDist W R ≤ 2 := by
      have h1 := quadDist_le_of_mem W R hy2W_alg hy2W_q
      rw [hR'_eq, hR'_rk2] at h1; exact h1
    have hrel_R : relLinSpace W R = linSpaceOld R' ⊔ W.V₁ := by
      obtain ⟨FR, hFR_alg, hFR_q, hFR_rk⟩ := exists_quadDist_repr W hRq
      have h1 := (relLinSpace_of_mem_quadForms_le_four (by omega) hrob hRq (by omega)
        hFR_alg hFR_q hFR_rk).1
      have h2 := uniqueness_decomp_robust_space (r := 17) (s := 2) (by omega) hrob hRq
        hFR_alg hFR_q (hFR_rk.le.trans hR_le2) hy2W_alg hy2W_q (by rw [hR'_eq, hR'_rk2])
      rw [h1, h2, hR'_eq]
    have hquot_R := relLinQuot_eq_map_linSpaceOld W hRq hy2W_q (by omega) (hR'_eq ▸ hrel_R)
    rw [hR'_eq] at hquot_R
    have hge2_dim : 2 ≤ Module.finrank K (relLinQuot W R) := by
      have hsub2 : Submodule.span K (Set.range ![W.toLinearQuot ha', W.toLinearQuot hb']) ≤
          relLinQuot W R := by
        rw [Submodule.span_le, hquot_R]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact ⟨⟨a', ha'⟩, ha'_old, rfl⟩
        · exact ⟨⟨b', hb'⟩, hb'_old, rfl⟩
      have : FiniteDimensional K (relLinQuot W R) := (finrank_relLinQuot_le_eight W R).1
      have h1 := Submodule.finrank_mono hsub2
      rw [finrank_span_eq_card ha'b'_quot_ind, Fintype.card_fin] at h1
      exact h1
    rcases huniv R hRF with hRW | hRuniv
    · have hd0 : quadDist W R = 0 := (quadDist_eq_zero_iff W hRq).mpr hRW
      rw [relLinQuot_of_quadDist_eq_zero W hRq hd0, finrank_bot] at hge2_dim
      omega
    · have hdim1 := (isUnivariateOver_iff.mp hRuniv).2
      omega

end ControlFLinearSec

end Papers.arxiv_2203_05532

end
