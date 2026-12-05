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

public import Papers.arxiv_2203_05532.DegSetup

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
# Controlling `F_deg`: Item 1, Setup, and Case (a) (`fdeg.tex`, §5.3)

Formalizes Item 1 (`aux_control_FDeg_item1`), the common triple-intersection reduction
(`aux_control_FDeg_setup`), and Case (a) (`aux_control_FDeg_caseA`) of
**Lemma (, `fdeg.tex:77-186`)** of `arXiv:2203.05532` on standard
Lean axioms.
-/

public section

noncomputable section

universe u v

namespace Papers.arxiv_2203_05532

open MvPolynomial PaperLib Module

section DegAuxSec

/-- Helper: if `a, b ∈ S_1` with `a ≠ 0` and `a ∣ b`, then `b = c • a` for some `c : K`. -/
theorem exists_smul_eq_of_dvd_linearForms {σ K : Type*} [Field K]
    {a b : MvPolynomial σ K} (ha : a ∈ linearForms σ K) (hb : b ∈ linearForms σ K)
    (ha0 : a ≠ 0) (hd : a ∣ b) : ∃ c : K, b = c • a := by
  obtain ⟨q, hq⟩ := hd
  by_cases hb0 : b = 0
  · exact ⟨0, by simp [hb0]⟩
  · have hdq : q.IsHomogeneous q.totalDegree :=
      (hq ▸ (hb : b.IsHomogeneous 1)).of_mul_right ha0
    have hsum := MvPolynomial.IsHomogeneous.inj_right
      (hq ▸ (ha : a.IsHomogeneous 1).mul hdq) hb hb0
    have hqC : q = C (constantCoeff q) := by
      have h1 := (homogeneousComponent_eq_self ((show q.totalDegree = 0 by omega) ▸ hdq :
        q.IsHomogeneous 0)).symm.trans (homogeneousComponent_zero q)
      rwa [← MvPolynomial.constantCoeff_eq] at h1
    exact ⟨constantCoeff q, by
      conv_lhs => rw [hq, hqC, mul_comm, ← MvPolynomial.smul_eq_C_mul]⟩

/-- Helper: if `R ∈ FdegRel δ F P`, extract the corresponding `x ∈ F1Rel F P` and linear form `y`
with `R = α • P - x * y` (`α ≠ 0`, `y ≠ 0`). -/
theorem extract_Gdeg_triple {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {δ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    {P R : MvPolynomial σ K} (hP : P ∈ FDegRem F (δ / 10)) (hR : R ∈ FdegRel δ F P) :
    ∃ (α : K) (x y : MvPolynomial σ K),
      (R, x) ∈ Gdeg δ F P ∧ x ∈ F1Rel F P ∧ x ∈ F1 F ∧ x ∈ linearForms σ K ∧ x ≠ 0 ∧
      α ≠ 0 ∧ y ∈ linearForms σ K ∧ y ≠ 0 ∧ R = α • P - x * y := by
  classical
  have hsp := Gdeg_spec hcfg hP
  obtain ⟨qx, hqx, hfst⟩ := Finset.mem_image.mp hR
  rcases qx with ⟨R', x⟩
  dsimp only at hfst
  obtain rfl : R = R' := hfst.symm
  have htau := Finset.mem_filter.mp (hsp.1 hqx)
  have hRF2 : R ∈ F2 F := (Finset.mem_product.mp htau.1).1
  have hxRel : x ∈ F1Rel F P := (Finset.mem_product.mp htau.1).2
  have hxF1 : x ∈ F1 F := (Finset.mem_filter.mp hxRel).1
  have hPF2 : P ∈ F2 F :=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hP).1).1).1
  have hRP : R ≠ P := (hsp.2.1 (R, x) hqx).2
  have hind : LinearIndependent K ![P, R] :=
    pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg
      (Finset.mem_filter.mp hPF2).1 (Finset.mem_filter.mp hRF2).1 hRP.symm
  obtain ⟨α, y, hα0, hy_lin, hy0, hR_eq⟩ :=
    quad_eq_smul_sub_mul_of_mem_span_pair (Finset.mem_filter.mp hPF2).2
      (Finset.mem_filter.mp hRF2).2 (Finset.mem_filter.mp hxF1).2
      ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 R (Finset.mem_filter.mp hRF2).1) hind htau.2.1
  exact ⟨α, x, y, hqx, hxRel, hxF1, (Finset.mem_filter.mp hxF1).2,
    ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 x (Finset.mem_filter.mp hxF1).1).ne_zero,
    hα0, hy_lin, hy0, hR_eq⟩

/-- **Lemma (, Item 1, `fdeg.tex:81, 109-124`)**:
if `P₃ ∈ FDegRem F (δ / 10)` and `V` is `(17, γ)`-clean over `F` with `P₃ ∉ V.subalgebra`, then
`|(FdegRel δ F P₃).filter (· ∈ V.subalgebra)| ≤ γ * F.card`. -/
theorem aux_control_FDeg_item1 {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {δ γ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    {V : GradedPair σ K} (hcl : IsCleanSpace 17 γ F V)
    [DecidablePred (· ∈ V.subalgebra)]
    {P₃ : MvPolynomial σ K} (hP₃ : P₃ ∈ FDegRem F (δ / 10)) (hP₃_not : P₃ ∉ V.subalgebra) :
    (((FdegRel δ F P₃).filter (· ∈ V.subalgebra)).card : ℝ) ≤ γ * (F.card : ℝ) := by
  classical
  have hrob : IsRobustSpace 17 V := (isCleanSpace_iff.mp hcl).2.2.2.1
  have hP₃F2 : P₃ ∈ F2 F :=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hP₃).1).1).1
  have hP₃F : P₃ ∈ F := (Finset.mem_filter.mp hP₃F2).1
  have hP₃q : P₃ ∈ quadForms σ K := (Finset.mem_filter.mp hP₃F2).2
  have hFne : F.Nonempty := ⟨P₃, hP₃F⟩
  have hsp3 := Gdeg_spec hcfg hP₃
  let S := (FdegRel δ F P₃).filter (· ∈ V.subalgebra)
  by_contra! hgt
  change γ * (F.card : ℝ) < (S.card : ℝ) at hgt
  have hSpos : 0 < S.card := by
    have hγ0 : 0 ≤ γ := by
      by_contra hlt; push Not at hlt
      have hbot : (⊥ : Submodule K (MvPolynomial σ K)) ≤ linearForms σ K := bot_le
      have hbad := hcl.card_cleanBadSet_lt hFne hbot (by simp)
      have hnn : (0 : ℝ) ≤ ((cleanBadSet V hbot F).card : ℝ) := Nat.cast_nonneg _
      have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFne.card_pos
      nlinarith
    have : (0 : ℝ) < (S.card : ℝ) := lt_of_le_of_lt (mul_nonneg hγ0 (Nat.cast_nonneg _)) hgt
    exact_mod_cast this
  have hrepr : ∀ R ∈ S, ∃ (α : K) (a b : MvPolynomial σ K),
      (R, a) ∈ Gdeg δ F P₃ ∧ a ∈ F1 F ∧ a ∈ linearForms σ K ∧ a ≠ 0 ∧
      α ≠ 0 ∧ b ∈ linearForms σ K ∧ b ≠ 0 ∧ α⁻¹ • R = P₃ - a * b := by
    intro R hRS
    obtain ⟨α, a, b', hG, -, haF1, ha_lin, ha0, hα0, hb'_lin, hb'0, hReq⟩ :=
      extract_Gdeg_triple hcfg hP₃ (Finset.mem_filter.mp hRS).1
    refine ⟨α, a, α⁻¹ • b', hG, haF1, ha_lin, ha0, hα0, Submodule.smul_mem _ _ hb'_lin,
      smul_ne_zero (inv_ne_zero hα0) hb'0, ?_⟩
    rw [hReq, smul_sub, inv_smul_smul₀ hα0, mul_smul_comm]
  let aOf : MvPolynomial σ K → MvPolynomial σ K := fun R ↦
    if hR : R ∈ S then Classical.choose (Classical.choose_spec (hrepr R hR)) else 0
  have haOf_spec : ∀ R ∈ S, ∃ (α : K) (b : MvPolynomial σ K),
      (R, aOf R) ∈ Gdeg δ F P₃ ∧ aOf R ∈ F1 F ∧ aOf R ∈ linearForms σ K ∧ aOf R ≠ 0 ∧
      α ≠ 0 ∧ b ∈ linearForms σ K ∧ b ≠ 0 ∧ α⁻¹ • R = P₃ - aOf R * b := fun R hR ↦ by
    have h1 := Classical.choose_spec (Classical.choose_spec (hrepr R hR))
    have h2 : aOf R = Classical.choose (Classical.choose_spec (hrepr R hR)) := by
      simp only [aOf, hR, ↓reduceDIte]
    rw [h2]
    exact ⟨Classical.choose (hrepr R hR), h1⟩
  have haOf_inj : Set.InjOn aOf (S : Set (MvPolynomial σ K)) := by
    intro R₁ h1 R₂ h2 heq
    obtain ⟨-, -, hG1, -⟩ := haOf_spec R₁ h1
    obtain ⟨-, -, hG2, -⟩ := haOf_spec R₂ h2
    by_contra hne
    exact (hsp3.2.2.1 (R₁, aOf R₁) hG1 (R₂, aOf R₂) hG2 (fun h ↦ hne (congrArg Prod.fst h))).2 heq
  have haOf_not_prop : ∀ {R₁ R₂ : MvPolynomial σ K}, R₁ ∈ S → R₂ ∈ S → R₁ ≠ R₂ →
      aOf R₂ ∉ K ∙ aOf R₁ := by
    intro R₁ R₂ h1 h2 h12 hmem
    obtain ⟨-, -, -, ha1F1, -, ha10, -⟩ := haOf_spec R₁ h1
    obtain ⟨-, -, -, ha2F1, -⟩ := haOf_spec R₂ h2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hane : aOf R₁ ≠ aOf R₂ := fun h ↦ h12 (haOf_inj h1 h2 h)
    have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg
      (Finset.mem_filter.mp ha1F1).1 (Finset.mem_filter.mp ha2F1).1 hane
    exact (linearIndependent_pair_iff_not_proportional ha10).mp hind c hc.symm
  by_cases hex_V₁ : ∃ R₁ ∈ S, aOf R₁ ∈ V.V₁
  · obtain ⟨R₁, hR₁S, ha₁V⟩ := hex_V₁
    obtain ⟨α₁, b₁, -, -, ha₁_lin, ha₁0, -, hb₁_lin, hb₁0, hR₁_eq⟩ := haOf_spec R₁ hR₁S
    have hR₁_alg : α₁⁻¹ • R₁ ∈ V.subalgebra :=
      Subalgebra.smul_mem _ (Finset.mem_filter.mp hR₁S).2 _
    have hb₁_notV : b₁ ∉ V.V₁ := by
      intro hb₁V
      apply hP₃_not
      have heq : P₃ = α₁⁻¹ • R₁ + aOf R₁ * b₁ := by rw [hR₁_eq]; ring
      rw [heq]
      exact Subalgebra.add_mem _ hR₁_alg
        (V.adjoin_V₁_le_subalgebra (Subalgebra.mul_mem _ (Algebra.subset_adjoin ha₁V)
          (Algebra.subset_adjoin hb₁V)))
    have hb₁_le : K ∙ b₁ ≤ linearForms σ K := by
      rw [Submodule.span_le, Set.singleton_subset_iff]; exact hb₁_lin
    have hb₁_dim : Module.finrank K (K ∙ b₁) ≤ 8 :=
      (finrank_span_singleton hb₁0).le.trans (by norm_num)
    have hP₃_bad : P₃ ∈ cleanBadSet V hb₁_le F := by
      rw [mem_cleanBadSet_iff_finrank_lt V hb₁_le hP₃F (Or.inr hP₃q)]
      have hP₃_dist1 : quadDist V P₃ = 1 := by
        have hle : quadDist V P₃ ≤ 1 := by
          have h1 := quadDist_le_of_mem V P₃ hR₁_alg
            (Submodule.smul_mem _ _ (Finset.mem_filter.mp (hsp3.2.2.2.2.2
              (Finset.mem_filter.mp hR₁S).1)).2)
          have hsub : P₃ - α₁⁻¹ • R₁ = aOf R₁ * b₁ := by rw [hR₁_eq]; ring
          rw [hsub] at h1
          exact h1.trans (quadRank_mul_le_one ha₁_lin hb₁_lin)
        have hne0 : quadDist V P₃ ≠ 0 := fun h0 ↦ hP₃_not ((quadDist_eq_zero_iff V hP₃q).mp h0)
        omega
      have hpos : 1 ≤ Module.finrank K (relLinQuot V P₃) :=
        (one_le_finrank_relLinQuot_iff V (Or.inr hP₃q)).mpr
          ⟨1, le_rfl, by norm_num, isFormClose_iff.mpr (Or.inr
            ((isQuadClose_iff_quadDist_eq V 1 P₃).mpr ⟨hP₃q, hP₃_dist1⟩))⟩
      have hP₃_aug : P₃ ∈ (V.addLinear hb₁_le).subalgebra := by
        have heq : P₃ = α₁⁻¹ • R₁ + aOf R₁ * b₁ := by rw [hR₁_eq]; ring
        rw [heq]
        exact Subalgebra.add_mem _ (V.subalgebra_le_addLinear hb₁_le hR₁_alg)
          ((V.addLinear hb₁_le).adjoin_V₁_le_subalgebra (Subalgebra.mul_mem _
            (Algebra.subset_adjoin (Submodule.mem_sup_left ha₁V))
            (Algebra.subset_adjoin (Submodule.mem_sup_right
              (Submodule.mem_span_singleton_self b₁)))))
      have hd0 : quadDist (V.addLinear hb₁_le) P₃ = 0 := (quadDist_eq_zero_iff _ hP₃q).mpr hP₃_aug
      rw [relLinQuot_of_quadDist_eq_zero _ hP₃q hd0, finrank_bot]
      omega
    have ha_bad : ∀ R ∈ S.erase R₁, aOf R ∈ cleanBadSet V hb₁_le F := by
      intro R hR
      have hRR₁ : R ≠ R₁ := (Finset.mem_erase.mp hR).1
      have hRS : R ∈ S := (Finset.mem_erase.mp hR).2
      obtain ⟨α, b, -, haF1, ha_lin, ha0, hα0, hb_lin, hb0, hR_eq⟩ := haOf_spec R hRS
      have hR_alg : α⁻¹ • R ∈ V.subalgebra :=
        Subalgebra.smul_mem _ (Finset.mem_filter.mp hRS).2 _
      have hdiff_alg : aOf R₁ * b₁ - aOf R * b ∈ V.subalgebra := by
        have heq : aOf R₁ * b₁ - aOf R * b = α⁻¹ • R - α₁⁻¹ • R₁ := by rw [hR_eq, hR₁_eq]; ring
        rw [heq]; exact Subalgebra.sub_mem _ hR_alg hR₁_alg
      have hdiff_V₁ : aOf R₁ * b₁ - aOf R * b ∈ Algebra.adjoin K (V.V₁ : Set _) := by
        have hq : aOf R₁ * b₁ - aOf R * b ∈ quadForms σ K :=
          Submodule.sub_mem _ (mul_mem_quadForms ha₁_lin hb₁_lin) (mul_mem_quadForms ha_lin hb_lin)
        have hrk : quadRank (aOf R₁ * b₁ - aOf R * b) < 17 := by
          have h1 := quadRank_sub_le (mul_mem_quadForms ha₁_lin hb₁_lin)
            (mul_mem_quadForms ha_lin hb_lin)
          have h2 := quadRank_mul_le_one ha₁_lin hb₁_lin
          have h3 := quadRank_mul_le_one ha_lin hb_lin
          omega
        exact lowRank_quad_in_robust_subalgebra hrob hq hdiff_alg hrk
      have hneq_prod : aOf R₁ * b₁ ≠ aOf R * b := by
        intro heq
        have hR_prop : R = (α * α₁⁻¹) • R₁ := by
          have h1 : α⁻¹ • R = α₁⁻¹ • R₁ := by rw [hR_eq, hR₁_eq, heq]
          calc
            R = α • (α⁻¹ • R) := (smul_inv_smul₀ hα0 R).symm
            _ = (α * α₁⁻¹) • R₁ := by rw [h1, smul_smul]
        have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg
          (Finset.mem_filter.mp (hsp3.2.2.2.2.2 (Finset.mem_filter.mp hR₁S).1)).1
          (Finset.mem_filter.mp (hsp3.2.2.2.2.2 (Finset.mem_filter.mp hRS).1)).1 hRR₁.symm
        exact (linearIndependent_pair_iff_not_proportional
          ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 R₁ (Finset.mem_filter.mp (hsp3.2.2.2.2.2
            (Finset.mem_filter.mp hR₁S).1)).1).ne_zero).mp hind (α * α₁⁻¹) hR_prop
      have hcoll := almost_minimal_collapse_poly_ring V.hV₁ ha₁_lin hb₁_lin ha_lin hb_lin
        ha₁0 hb₁0 ha0 hb0 hneq_prod hdiff_V₁
      obtain ⟨ℓ, -, -, -, hb₁_in, ha_in, hb_in⟩ :=
        hcoll.resolve_left (fun h ↦ hb₁_notV h.2.1)
      have hsup_eq : V.V₁ ⊔ (K ∙ ℓ) = V.V₁ ⊔ (K ∙ b₁) := by
        rcases Submodule.mem_sup.mp hb₁_in with ⟨w, hw, u, hu, hwu⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
        have hc0 : c ≠ 0 := by
          rintro rfl; rw [zero_smul, add_zero] at hwu; exact hb₁_notV (hwu ▸ hw)
        apply le_antisymm
        · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
          have hℓeq : ℓ = c⁻¹ • b₁ - c⁻¹ • w := by
            have h1 : c • ℓ = b₁ - w := eq_sub_of_add_eq' hwu
            rw [← inv_smul_smul₀ hc0 ℓ, h1, smul_sub]
          rw [hℓeq]
          exact Submodule.sub_mem _
            (Submodule.mem_sup_right (Submodule.smul_mem _ _
              (Submodule.mem_span_singleton_self b₁)))
            (Submodule.mem_sup_left (V.V₁.smul_mem _ hw))
        · exact sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hb₁_in)
      rw [hsup_eq] at ha_in hb_in
      have ha_notV : aOf R ∉ V.V₁ := by
        intro haV
        rcases Submodule.mem_sup.mp hb_in with ⟨w, hw, u, hu, hwu⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
        have hprod_V₁ : (aOf R₁ - c • aOf R) * b₁ ∈ Algebra.adjoin K (V.V₁ : Set _) := by
          have heq : (aOf R₁ - c • aOf R) * b₁ = (aOf R₁ * b₁ - aOf R * b) + aOf R * w := by
            rw [← hwu]; simp only [MvPolynomial.smul_eq_C_mul]; ring
          rw [heq]
          exact Subalgebra.add_mem _ hdiff_V₁
            (Subalgebra.mul_mem _ (Algebra.subset_adjoin haV) (Algebra.subset_adjoin hw))
        have hsub0 : aOf R₁ - c • aOf R = 0 := by
          by_contra hne
          have hlin_s : aOf R₁ - c • aOf R ∈ linearForms σ K :=
            Submodule.sub_mem _ ha₁_lin (Submodule.smul_mem _ _ ha_lin)
          have hrk1 : quadRank ((aOf R₁ - c • aOf R) * b₁) = 1 :=
            (quadRank_eq_one_iff (mul_mem_quadForms hlin_s hb₁_lin)).mpr
              ⟨mul_ne_zero hne hb₁0, _, hlin_s, b₁, hb₁_lin, rfl⟩
          have hdec : IsQuadDecomp ((aOf R₁ - c • aOf R) * b₁) 1 ![aOf R₁ - c • aOf R] ![b₁] :=
            ⟨fun i ↦ by fin_cases i; exact hlin_s, fun i ↦ by fin_cases i; exact hb₁_lin, by simp⟩
          have hb₁_old : b₁ ∈ linSpaceOld ((aOf R₁ - c • aOf R) * b₁) := by
            rw [← minimal_repr_span_eq_linSpaceOld_of_eq hdec hrk1]
            exact Submodule.subset_span (Or.inr ⟨0, rfl⟩)
          exact hb₁_notV (linSpaceOld_le_of_mem_adjoin V.hV₁ hprod_V₁ hb₁_old)
        have hc0 : c ≠ 0 := by
          rintro rfl; rw [zero_smul, sub_zero] at hsub0; exact ha₁0 hsub0
        have heq_a : aOf R = c⁻¹ • aOf R₁ := by
          have h1 : c • aOf R = aOf R₁ := (sub_eq_zero.mp hsub0).symm
          rw [← inv_smul_smul₀ hc0 (aOf R), h1]
        exact haOf_not_prop hR₁S hRS hRR₁.symm
          (heq_a ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      rw [mem_cleanBadSet_iff_finrank_lt V hb₁_le (Finset.mem_filter.mp haF1).1 (Or.inl ha_lin)]
      rw [relLinQuot_of_mem_linearForms V ha_lin,
        relLinQuot_of_mem_linearForms (V.addLinear hb₁_le) ha_lin]
      have hz1 : V.toLinearQuot ha_lin ≠ 0 :=
        fun h0 ↦ ha_notV ((V.toLinearQuot_eq_zero_iff ha_lin).mp h0)
      have hz2 : (V.addLinear hb₁_le).toLinearQuot ha_lin = 0 :=
        ((V.addLinear hb₁_le).toLinearQuot_eq_zero_iff ha_lin).mpr ha_in
      rw [finrank_span_singleton hz1, hz2, Submodule.span_zero_singleton, finrank_bot]
      norm_num
    let T := insert P₃ ((S.erase R₁).image aOf)
    have hP₃_not_img : P₃ ∉ (S.erase R₁).image aOf := by
      intro hmem
      obtain ⟨R, hR, hRa⟩ := Finset.mem_image.mp hmem
      obtain ⟨-, -, -, -, ha_lin, -⟩ := haOf_spec R (Finset.mem_erase.mp hR).2
      rw [hRa] at ha_lin
      have h0 : P₃ = 0 := by
        have hm : P₃ ∈ linearForms σ K ⊓ quadForms σ K := ⟨ha_lin, hP₃q⟩
        rwa [linearForms_inf_quadForms, Submodule.mem_bot] at hm
      exact ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 P₃ hP₃F).ne_zero h0
    have hT_sub : T ⊆ cleanBadSet V hb₁_le F := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | himg
      · exact hP₃_bad
      · obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp himg
        exact ha_bad R hR
    have hT_card : T.card = S.card := by
      rw [Finset.card_insert_of_notMem hP₃_not_img,
        Finset.card_image_of_injOn (haOf_inj.mono (by simp)),
        Finset.card_erase_of_mem hR₁S]
      omega
    have hlt := hcl.card_cleanBadSet_lt hFne hb₁_le hb₁_dim
    have hle : (S.card : ℝ) ≤ ((cleanBadSet V hb₁_le F).card : ℝ) := by
      rw [← hT_card]; exact_mod_cast Finset.card_le_card hT_sub
    linarith
  · push Not at hex_V₁
    obtain ⟨R₁, hR₁S⟩ := Finset.card_pos.mp hSpos
    obtain ⟨α₁, b₁, -, -, ha₁_lin, ha₁0, -, hb₁_lin, hb₁0, hR₁_eq⟩ := haOf_spec R₁ hR₁S
    have hR₁_alg : α₁⁻¹ • R₁ ∈ V.subalgebra :=
      Subalgebra.smul_mem _ (Finset.mem_filter.mp hR₁S).2 _
    have ha₁_le : K ∙ aOf R₁ ≤ linearForms σ K := by
      rw [Submodule.span_le, Set.singleton_subset_iff]; exact ha₁_lin
    have ha₁_dim : Module.finrank K (K ∙ aOf R₁) ≤ 8 :=
      (finrank_span_singleton ha₁0).le.trans (by norm_num)
    have ha_bad : ∀ R ∈ S, aOf R ∈ cleanBadSet V ha₁_le F := by
      intro R hRS
      obtain ⟨α, b, -, haF1, ha_lin, ha0, hα0, hb_lin, hb0, hR_eq⟩ := haOf_spec R hRS
      have ha_notV : aOf R ∉ V.V₁ := hex_V₁ R hRS
      have ha_in_sup : aOf R ∈ V.V₁ ⊔ (K ∙ aOf R₁) := by
        by_cases hRR₁ : R = R₁
        · subst hRR₁; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
        · have hR_alg : α⁻¹ • R ∈ V.subalgebra :=
            Subalgebra.smul_mem _ (Finset.mem_filter.mp hRS).2 _
          have hdiff_alg : aOf R₁ * b₁ - aOf R * b ∈ V.subalgebra := by
            have heq : aOf R₁ * b₁ - aOf R * b = α⁻¹ • R - α₁⁻¹ • R₁ := by rw [hR_eq, hR₁_eq]; ring
            rw [heq]; exact Subalgebra.sub_mem _ hR_alg hR₁_alg
          have hneq_prod : aOf R₁ * b₁ ≠ aOf R * b := by
            intro heq
            have hR_prop : R = (α * α₁⁻¹) • R₁ := by
              have h1 : α⁻¹ • R = α₁⁻¹ • R₁ := by rw [hR_eq, hR₁_eq, heq]
              calc
                R = α • (α⁻¹ • R) := (smul_inv_smul₀ hα0 R).symm
                _ = (α * α₁⁻¹) • R₁ := by rw [h1, smul_smul]
            have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg
              (Finset.mem_filter.mp (hsp3.2.2.2.2.2 (Finset.mem_filter.mp hR₁S).1)).1
              (Finset.mem_filter.mp (hsp3.2.2.2.2.2 (Finset.mem_filter.mp hRS).1)).1 (Ne.symm hRR₁)
            exact (linearIndependent_pair_iff_not_proportional
              ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 R₁ (Finset.mem_filter.mp (hsp3.2.2.2.2.2
                (Finset.mem_filter.mp hR₁S).1)).1).ne_zero).mp hind (α * α₁⁻¹) hR_prop
          have hcoll := two_collapse_robust (by omega) hrob ha₁_lin hb₁_lin ha_lin hb_lin
            ha₁0 hb₁0 ha0 hb0 hneq_prod hdiff_alg
          obtain ⟨ℓ, -, -, ha₁_in, -, ha_in, -⟩ :=
            hcoll.resolve_left (fun h ↦ hex_V₁ R₁ hR₁S h.1)
          rcases Submodule.mem_sup.mp ha₁_in with ⟨w, hw, u, hu, hwu⟩
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
          have hc0 : c ≠ 0 := by
            rintro rfl; rw [zero_smul, add_zero] at hwu; exact hex_V₁ R₁ hR₁S (hwu ▸ hw)
          have hsup_le : V.V₁ ⊔ (K ∙ ℓ) ≤ V.V₁ ⊔ (K ∙ aOf R₁) := by
            refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
            have hℓeq : ℓ = c⁻¹ • aOf R₁ - c⁻¹ • w := by
              have h1 : c • ℓ = aOf R₁ - w := eq_sub_of_add_eq' hwu
              rw [← inv_smul_smul₀ hc0 ℓ, h1, smul_sub]
            rw [hℓeq]
            exact Submodule.sub_mem _
              (Submodule.mem_sup_right (Submodule.smul_mem _ _
                (Submodule.mem_span_singleton_self _)))
              (Submodule.mem_sup_left (V.V₁.smul_mem _ hw))
          exact hsup_le ha_in
      rw [mem_cleanBadSet_iff_finrank_lt V ha₁_le (Finset.mem_filter.mp haF1).1 (Or.inl ha_lin)]
      rw [relLinQuot_of_mem_linearForms V ha_lin,
        relLinQuot_of_mem_linearForms (V.addLinear ha₁_le) ha_lin]
      have hz1 : V.toLinearQuot ha_lin ≠ 0 :=
        fun h0 ↦ ha_notV ((V.toLinearQuot_eq_zero_iff ha_lin).mp h0)
      have hz2 : (V.addLinear ha₁_le).toLinearQuot ha_lin = 0 :=
        ((V.addLinear ha₁_le).toLinearQuot_eq_zero_iff ha_lin).mpr ha_in_sup
      rw [finrank_span_singleton hz1, hz2, Submodule.span_zero_singleton, finrank_bot]
      norm_num
    have hsub : S.image aOf ⊆ cleanBadSet V ha₁_le F := by
      intro z hz
      obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hz
      exact ha_bad R hR
    have hcard_eq : (S.image aOf).card = S.card := Finset.card_image_of_injOn haOf_inj
    have hlt := hcl.card_cleanBadSet_lt hFne ha₁_le ha₁_dim
    have hle : (S.card : ℝ) ≤ ((cleanBadSet V ha₁_le F).card : ℝ) := by
      rw [← hcard_eq]; exact_mod_cast Finset.card_le_card hsub
    linarith

/-- Helper: given a `17`-robust graded pair `V`, `P₃ ∉ V.subalgebra`, `P₁ ∈ V.subalgebra`,
and `P₃ = α • P₁ + z * w` (`z ∈ S_1 \ V.V₁`, `w ∈ V.V₁ ⊔ K ∙ z`), `P₃` is univariate over `V`
with `relLinQuot V P₃ = K ∙ V.toLinearQuot hz`. -/
theorem isUnivariateOver_of_rank_one_diff {σ K : Type*} [Field K]
    {V : GradedPair σ K} (hrob : IsRobustSpace 17 V)
    {P₁ P₃ z w : MvPolynomial σ K}
    (hP₁_alg : P₁ ∈ V.subalgebra) (hP₁q : P₁ ∈ quadForms σ K)
    (hP₃q : P₃ ∈ quadForms σ K) (hP₃_not : P₃ ∉ V.subalgebra)
    (hz : z ∈ linearForms σ K) (hz_not : z ∉ V.V₁)
    (hw : w ∈ linearForms σ K) (hw_in : w ∈ V.V₁ ⊔ (K ∙ z))
    {α : K} (heq : P₃ = α • P₁ + z * w) :
    IsUnivariateOver V P₃ ∧ relLinQuot V P₃ = K ∙ V.toLinearQuot hz := by
  have hαP₁_alg : α • P₁ ∈ V.subalgebra := Subalgebra.smul_mem _ hP₁_alg α
  have hαP₁q : α • P₁ ∈ quadForms σ K := Submodule.smul_mem _ α hP₁q
  have hsub : P₃ - α • P₁ = z * w := by rw [heq]; ring
  have hzw_ne : z * w ≠ 0 := by
    intro h0; rw [h0, add_zero] at heq; exact hP₃_not (heq ▸ hαP₁_alg)
  have hzw_rk : quadRank (P₃ - α • P₁) = 1 := by
    rw [hsub]
    exact (quadRank_eq_one_iff (mul_mem_quadForms hz hw)).mpr ⟨hzw_ne, z, hz, w, hw, rfl⟩
  have hd1 : quadDist V P₃ = 1 := by
    have hle : quadDist V P₃ ≤ 1 := by
      have h1 := quadDist_le_of_mem V P₃ hαP₁_alg hαP₁q
      omega
    have hne0 : quadDist V P₃ ≠ 0 := fun h0 ↦ hP₃_not ((quadDist_eq_zero_iff V hP₃q).mp h0)
    omega
  have hrel := relLinSpace_of_mem_quadForms_le_one (by omega) hrob hP₃q (le_of_eq hd1)
    hαP₁_alg hαP₁q (hd1.symm ▸ hzw_rk)
  have hquot := relLinQuot_eq_map_linSpaceOld V hP₃q hαP₁q (by omega) hrel
  have hdec : IsQuadDecomp (P₃ - α • P₁) 1 ![z] ![w] :=
    ⟨fun i ↦ by fin_cases i; exact hz, fun i ↦ by fin_cases i; exact hw, by simpa using hsub⟩
  have hold : linSpaceOld (P₃ - α • P₁) = Submodule.span K ({z, w} : Set _) := by
    rw [← minimal_repr_span_eq_linSpaceOld_of_eq hdec hzw_rk]
    congr 1; ext q
    simp only [Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inr ⟨0, rfl⟩
  have hquot_eq : relLinQuot V P₃ = K ∙ V.toLinearQuot hz := by
    rw [hquot]
    apply le_antisymm
    · rintro _ ⟨⟨u, hu⟩, hu_old, rfl⟩
      rw [hold] at hu_old
      obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp hu_old
      rcases Submodule.mem_sup.mp hw_in with ⟨v₀, hv₀, v₁, hv₁, hvw⟩
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
      have hmk : V.mkLinearQuot ⟨u, hu⟩ = (c₁ + c₂ * d) • V.toLinearQuot hz := by
        have h1 : (⟨u, hu⟩ : linearForms σ K) =
            (c₁ + c₂ * d) • ⟨z, hz⟩ + c₂ • ⟨v₀, V.hV₁ hv₀⟩ := by
          apply Subtype.ext
          change u = (c₁ + c₂ * d) • z + c₂ • v₀
          change c₁ • z + c₂ • w = u at hc
          rw [← hc, ← hvw, smul_add, smul_smul, add_smul]
          abel
        rw [h1, map_add, map_smul, map_smul]
        have hv0 : V.mkLinearQuot ⟨v₀, V.hV₁ hv₀⟩ = 0 :=
          (V.toLinearQuot_eq_zero_iff (V.hV₁ hv₀)).mpr hv₀
        rw [hv0, smul_zero, add_zero]; rfl
      rw [hmk]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨⟨z, hz⟩, hold ▸ Submodule.subset_span (Set.mem_insert _ _), rfl⟩
  have hdim1 : Module.finrank K (relLinQuot V P₃) = 1 := by
    rw [hquot_eq]
    exact finrank_span_singleton (fun h0 ↦ hz_not ((V.toLinearQuot_eq_zero_iff hz).mp h0))
  exact ⟨(isUnivariateOver_quad_iff V hP₃q).mpr ⟨hd1, hdim1⟩, hquot_eq⟩

/-- Helper: from linearly independent `V.toLinearQuot hz, hx` and a non-degenerate linear
combination `V.toLinearQuot ha = c₁ • V.toLinearQuot hz + c₂ • V.toLinearQuot hx` (`c₁, c₂ ≠ 0`),
derive `a ∉ V.V₁`, pairwise linear independence, and `V.toLinearQuot hz ∈ span {hx, ha}`. -/
theorem build_quot_triple_of_comb {σ K : Type*} [Field K] {V : GradedPair σ K}
    {z x a : MvPolynomial σ K} (hz : z ∈ linearForms σ K)
    (hx : x ∈ linearForms σ K) (ha : a ∈ linearForms σ K) {c₁ c₂ : K}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hind : LinearIndependent K ![V.toLinearQuot hz, V.toLinearQuot hx])
    (hcomb : V.toLinearQuot ha = c₁ • V.toLinearQuot hz + c₂ • V.toLinearQuot hx) :
    a ∉ V.V₁ ∧
      LinearIndependent K ![V.toLinearQuot hz, V.toLinearQuot hx] ∧
      LinearIndependent K ![V.toLinearQuot hz, V.toLinearQuot ha] ∧
      LinearIndependent K ![V.toLinearQuot hx, V.toLinearQuot ha] ∧
      V.toLinearQuot hz ∈ Submodule.span K
        ({V.toLinearQuot hx, V.toLinearQuot ha} : Set (LinearQuot V)) := by
  have ha_notV : a ∉ V.V₁ := by
    intro haV
    have h0 : V.toLinearQuot ha = 0 := (V.toLinearQuot_eq_zero_iff ha).mpr haV
    rw [h0] at hcomb
    have h2 := Fintype.linearIndependent_iff.mp hind ![c₁, c₂] (by
      simpa [Fin.sum_univ_two] using hcomb.symm)
    exact hc₁ (h2 0)
  have hind_za : LinearIndependent K ![V.toLinearQuot hz, V.toLinearQuot ha] := by
    rw [Fintype.linearIndependent_iff]; intro w hw
    rw [Fin.sum_univ_two] at hw
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hcomb, smul_add, smul_smul] at hw
    have h2 := Fintype.linearIndependent_iff.mp hind ![w 0 + w 1 * c₁, w 1 * c₂] (by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_smul]
      rw [← hw]; abel)
    have hw1 : w 1 = 0 := (mul_eq_zero.mp (h2 1)).resolve_right hc₂
    have hw0 : w 0 = 0 := by have := h2 0; rw [hw1, zero_mul, add_zero] at this; exact this
    intro i; fin_cases i <;> assumption
  have hind_xa : LinearIndependent K ![V.toLinearQuot hx, V.toLinearQuot ha] := by
    rw [Fintype.linearIndependent_iff]; intro w hw
    rw [Fin.sum_univ_two] at hw
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hcomb, smul_add, smul_smul] at hw
    have h2 := Fintype.linearIndependent_iff.mp hind ![w 1 * c₁, w 0 + w 1 * c₂] (by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_smul]
      rw [← hw]; abel)
    have hw1 : w 1 = 0 := (mul_eq_zero.mp (h2 0)).resolve_right hc₁
    have hw0 : w 0 = 0 := by
      have := h2 1
      simp only [Matrix.cons_val_one, hw1, zero_mul, add_zero] at this
      exact this
    intro i; fin_cases i <;> assumption
  have hz_in : V.toLinearQuot hz ∈ Submodule.span K
      ({V.toLinearQuot hx, V.toLinearQuot ha} : Set (LinearQuot V)) := by
    have hz_eq : V.toLinearQuot hz =
        (-(c₁⁻¹ * c₂)) • V.toLinearQuot hx + c₁⁻¹ • V.toLinearQuot ha := by
      rw [hcomb, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hc₁, one_smul, neg_smul]
      abel
    rw [hz_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  exact ⟨ha_notV, hind, hind_za, hind_xa, hz_in⟩

/-- Helper: if `R ∈ Bset := FdegRel P₁ ∩ FdegRel P₂ ∩ FdegRel P₃`, `R ∉ V.subalgebra`, and
`R ∈ (V.addLinear hL).subalgebra` while `cR • R = α • P₁ - x * y` (`P₁ ∈ V.subalgebra`), then
`R ∈ cleanBadSet V hL F`. -/
theorem mem_cleanBadSet_of_rank_one_aug {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {δ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    {V : GradedPair σ K} {P₁ P₃ R x y : MvPolynomial σ K} {cR α : K}
    (hP₁q : P₁ ∈ quadForms σ K) (hP₁_alg : P₁ ∈ V.subalgebra)
    (hP₃ : P₃ ∈ FDegRem F (δ / 10)) (hR3 : R ∈ FdegRel δ F P₃) (hR_not : R ∉ V.subalgebra)
    (hcR : cR ≠ 0) (hx : x ∈ linearForms σ K) (hy : y ∈ linearForms σ K)
    (h1 : cR • R = α • P₁ - x * y)
    {L : Submodule K (MvPolynomial σ K)} (hL : L ≤ linearForms σ K)
    (hR_aug : R ∈ (V.addLinear hL).subalgebra) :
    R ∈ cleanBadSet V hL F := by
  classical
  have hRF2 : R ∈ F2 F := (Gdeg_spec hcfg hP₃).2.2.2.2.2 hR3
  have hRF : R ∈ F := (Finset.mem_filter.mp hRF2).1
  have hRq : R ∈ quadForms σ K := (Finset.mem_filter.mp hRF2).2
  have hdist1 : quadDist V R = 1 := by
    have hle : quadDist V R ≤ 1 := by
      have hm := quadDist_le_of_mem V R (Subalgebra.smul_mem _ hP₁_alg (cR⁻¹ * α))
        (Submodule.smul_mem _ _ hP₁q)
      have hsub : R - (cR⁻¹ * α) • P₁ = (-(cR⁻¹ • x)) * y := by
        have h2 := congrArg (cR⁻¹ • ·) h1
        rw [inv_smul_smul₀ hcR, smul_sub, smul_smul] at h2
        rw [h2]; simp only [neg_mul, smul_mul_assoc]; abel
      rw [hsub] at hm
      exact hm.trans (quadRank_mul_le_one (Submodule.neg_mem _ (Submodule.smul_mem _ _ hx)) hy)
    have hne0 : quadDist V R ≠ 0 := fun h0 ↦ hR_not ((quadDist_eq_zero_iff V hRq).mp h0)
    omega
  have hpos : 1 ≤ Module.finrank K (relLinQuot V R) :=
    (one_le_finrank_relLinQuot_iff V (Or.inr hRq)).mpr
      ⟨1, le_rfl, by norm_num, isFormClose_iff.mpr (Or.inr
        ((isQuadClose_iff_quadDist_eq V 1 R).mpr ⟨hRq, hdist1⟩))⟩
  have hd0 : quadDist (V.addLinear hL) R = 0 := (quadDist_eq_zero_iff _ hRq).mpr hR_aug
  rw [mem_cleanBadSet_iff_finrank_lt V hL hRF (Or.inr hRq),
    relLinQuot_of_quadDist_eq_zero _ hRq hd0, finrank_bot]
  omega

/-- Common Steps 1–3 of **Lemma (, Item 2, `fdeg.tex:125-160`)**:
extracts `B₂ ⊆ Bset := FdegRel P₁ ∩ FdegRel P₂ ∩ FdegRel P₃` of cardinality
`≥ Bset.card - 2 * γ * F.card`, uniform `α : K` and `p₀, q₀ ∈ S_1` with `P₃ - α • P₁ = p₀ * q₀`,
and per-form witnesses `cR, βOf, xOf, yOf, uOf, vOf, aOf, bOf, zOf` on `B₂`. -/
theorem aux_control_FDeg_setup {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [DecidableEq (MvPolynomial σ K)]
    {δ γ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    {V : GradedPair σ K} (hcl : IsCleanSpace 17 γ F V)
    {P₁ P₂ P₃ : MvPolynomial σ K}
    (hP₁ : P₁ ∈ FDegRem F (δ / 10)) (hP₂ : P₂ ∈ FDegRem F (δ / 10)) (hP₃ : P₃ ∈ FDegRem F (δ / 10))
    (hP12 : P₁ ≠ P₂) (hlin13 : linSpace P₁ ≠ linSpace P₃)
    (hP₁_alg : P₁ ∈ V.subalgebra) (hP₂_alg : P₂ ∈ V.subalgebra) (hP₃_not : P₃ ∉ V.subalgebra)
    (hB : 4 * γ * (F.card : ℝ) + 2 <
      ((FdegRel δ F P₁ ∩ FdegRel δ F P₂ ∩ FdegRel δ F P₃).card : ℝ)) :
    ∃ (B₂ : Finset (MvPolynomial σ K)) (α : K) (p₀ q₀ : MvPolynomial σ K)
      (cR : MvPolynomial σ K → K) (xOf yOf aOf bOf zOf : MvPolynomial σ K → MvPolynomial σ K),
      B₂ ⊆ FdegRel δ F P₁ ∩ FdegRel δ F P₂ ∩ FdegRel δ F P₃ ∧
      ((FdegRel δ F P₁ ∩ FdegRel δ F P₂ ∩ FdegRel δ F P₃).card : ℝ) -
          2 * γ * (F.card : ℝ) ≤ (B₂.card : ℝ) ∧
      p₀ ∈ linearForms σ K ∧ q₀ ∈ linearForms σ K ∧ P₃ - α • P₁ ≠ 0 ∧
      P₃ - α • P₁ = p₀ * q₀ ∧
      ∀ R ∈ B₂,
        R ∉ V.subalgebra ∧ cR R ≠ 0 ∧
        (R, xOf R) ∈ Gdeg δ F P₁ ∧ (R, aOf R) ∈ Gdeg δ F P₃ ∧
        xOf R ∈ F1Rel F P₁ ∧ aOf R ∈ F1Rel F P₃ ∧ xOf R ∈ F1 F ∧ aOf R ∈ F1 F ∧
        xOf R ∈ linearForms σ K ∧ yOf R ∈ linearForms σ K ∧
        aOf R ∈ linearForms σ K ∧ bOf R ∈ linearForms σ K ∧
        xOf R ≠ 0 ∧ yOf R ≠ 0 ∧ aOf R ≠ 0 ∧ bOf R ≠ 0 ∧
        cR R • R = α • P₁ - xOf R * yOf R ∧ cR R • R = P₃ - aOf R * bOf R ∧
        zOf R ∈ linearForms σ K ∧ zOf R ∉ V.V₁ ∧
        xOf R ∈ V.V₁ ⊔ (K ∙ zOf R) ∧ yOf R ∈ V.V₁ ⊔ (K ∙ zOf R) := by
  classical
  have hrob : IsRobustSpace 17 V := (isCleanSpace_iff.mp hcl).2.2.2.1
  have hP₁F2 : P₁ ∈ F2 F := mem_F2_of_mem_FDegRem hP₁
  have hP₂F2 : P₂ ∈ F2 F := mem_F2_of_mem_FDegRem hP₂
  have hP₃F2 : P₃ ∈ F2 F := mem_F2_of_mem_FDegRem hP₃
  have hP₁F : P₁ ∈ F := (Finset.mem_filter.mp hP₁F2).1
  have hP₂F : P₂ ∈ F := (Finset.mem_filter.mp hP₂F2).1
  have hP₃F : P₃ ∈ F := (Finset.mem_filter.mp hP₃F2).1
  have hP₁q : P₁ ∈ quadForms σ K := (Finset.mem_filter.mp hP₁F2).2
  have hP₃q : P₃ ∈ quadForms σ K := (Finset.mem_filter.mp hP₃F2).2
  have hP₁irr : Irreducible P₁ := (isDeltaRadSG2Config_iff.mp hcfg).2.2.1 P₁ hP₁F
  have hP₃irr : Irreducible P₃ := (isDeltaRadSG2Config_iff.mp hcfg).2.2.1 P₃ hP₃F
  have hFne : F.Nonempty := ⟨P₃, hP₃F⟩
  let Bset := FdegRel δ F P₁ ∩ FdegRel δ F P₂ ∩ FdegRel δ F P₃
  have hex_rep : ∀ R ∈ Bset, ∃ (cR α β : K) (x y u v a b : MvPolynomial σ K),
      cR ≠ 0 ∧ α ≠ 0 ∧ β ≠ 0 ∧
      (R, x) ∈ Gdeg δ F P₁ ∧ (R, u) ∈ Gdeg δ F P₂ ∧ (R, a) ∈ Gdeg δ F P₃ ∧
      x ∈ F1Rel F P₁ ∧ a ∈ F1Rel F P₃ ∧ x ∈ F1 F ∧ a ∈ F1 F ∧
      x ∈ linearForms σ K ∧ y ∈ linearForms σ K ∧ u ∈ linearForms σ K ∧
      v ∈ linearForms σ K ∧ a ∈ linearForms σ K ∧ b ∈ linearForms σ K ∧
      x ≠ 0 ∧ y ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧
      cR • R = α • P₁ - x * y ∧ cR • R = β • P₂ - u * v ∧ cR • R = P₃ - a * b := by
    intro R hR
    have hR1 := (Finset.mem_inter.mp (Finset.mem_inter.mp hR).1).1
    have hR2 := (Finset.mem_inter.mp (Finset.mem_inter.mp hR).1).2
    have hR3 := (Finset.mem_inter.mp hR).2
    obtain ⟨α₁, x, y₁, hG1, hxRel, hxF1, hx_lin, hx0, hα₁0, hy₁_lin, hy₁0, h1⟩ :=
      extract_Gdeg_triple hcfg hP₁ hR1
    obtain ⟨α₂, u, v₁, hG2, -, -, hu_lin, hu0, hα₂0, hv₁_lin, hv₁0, h2⟩ :=
      extract_Gdeg_triple hcfg hP₂ hR2
    obtain ⟨α₃, a, b₁, hG3, haRel, haF1, ha_lin, ha0, hα₃0, hb₁_lin, hb₁0, h3⟩ :=
      extract_Gdeg_triple hcfg hP₃ hR3
    refine ⟨α₃⁻¹, α₃⁻¹ * α₁, α₃⁻¹ * α₂, x, α₃⁻¹ • y₁, u, α₃⁻¹ • v₁, a, α₃⁻¹ • b₁,
      inv_ne_zero hα₃0, mul_ne_zero (inv_ne_zero hα₃0) hα₁0, mul_ne_zero (inv_ne_zero hα₃0) hα₂0,
      hG1, hG2, hG3, hxRel, haRel, hxF1, haF1,
      hx_lin, Submodule.smul_mem _ _ hy₁_lin, hu_lin, Submodule.smul_mem _ _ hv₁_lin,
      ha_lin, Submodule.smul_mem _ _ hb₁_lin,
      hx0, smul_ne_zero (inv_ne_zero hα₃0) hy₁0, hu0, smul_ne_zero (inv_ne_zero hα₃0) hv₁0,
      ha0, smul_ne_zero (inv_ne_zero hα₃0) hb₁0, ?_, ?_, ?_⟩
    · rw [h1, smul_sub, smul_smul, mul_smul_comm]
    · rw [h2, smul_sub, smul_smul, mul_smul_comm]
    · rw [h3, smul_sub, inv_smul_smul₀ hα₃0, mul_smul_comm]
  have hex_rep' : ∀ R : MvPolynomial σ K,
      ∃ (cR α β : K) (x y u v a b : MvPolynomial σ K), R ∈ Bset →
        cR ≠ 0 ∧ α ≠ 0 ∧ β ≠ 0 ∧
        (R, x) ∈ Gdeg δ F P₁ ∧ (R, u) ∈ Gdeg δ F P₂ ∧ (R, a) ∈ Gdeg δ F P₃ ∧
        x ∈ F1Rel F P₁ ∧ a ∈ F1Rel F P₃ ∧ x ∈ F1 F ∧ a ∈ F1 F ∧
        x ∈ linearForms σ K ∧ y ∈ linearForms σ K ∧ u ∈ linearForms σ K ∧
        v ∈ linearForms σ K ∧ a ∈ linearForms σ K ∧ b ∈ linearForms σ K ∧
        x ≠ 0 ∧ y ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧
        cR • R = α • P₁ - x * y ∧ cR • R = β • P₂ - u * v ∧ cR • R = P₃ - a * b := fun R ↦ by
    by_cases hR : R ∈ Bset
    · obtain ⟨cR, α, β, x, y, u, v, a, b, h⟩ := hex_rep R hR
      exact ⟨cR, α, β, x, y, u, v, a, b, fun _ ↦ h⟩
    · exact ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, fun h ↦ (hR h).elim⟩
  choose cR αOf βOf xOf yOf uOf vOf aOf bOf hrep using hex_rep'
  -- Step 1: `B₁ := Bset.filter (· ∉ V.subalgebra)` has size `≥ B - γ m`.
  let B₁ := Bset.filter (· ∉ V.subalgebra)
  have hB₁_ge : (Bset.card : ℝ) - γ * (F.card : ℝ) ≤ (B₁.card : ℝ) := by
    have hin_le : ((Bset.filter (· ∈ V.subalgebra)).card : ℝ) ≤ γ * (F.card : ℝ) := by
      have hsub : Bset.filter (· ∈ V.subalgebra) ⊆ (FdegRel δ F P₃).filter (· ∈ V.subalgebra) :=
        fun R hR ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hR).1).2, (Finset.mem_filter.mp hR).2⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (aux_control_FDeg_item1 hcfg hcl hP₃ hP₃_not)
    have hsum : (Bset.filter (· ∈ V.subalgebra)).card + B₁.card = Bset.card :=
      card_filter_add_card_filter_not Bset (· ∈ V.subalgebra)
    have hsum_r : ((Bset.filter (· ∈ V.subalgebra)).card : ℝ) + (B₁.card : ℝ) =
      (Bset.card : ℝ) := by
      exact_mod_cast hsum
    linarith
  -- Step 2: `Lset := B₁.filter (quadRank (P₃ - αOf R • P₁) = 2)` has size `≤ γ m`.
  let Lset := B₁.filter fun R ↦ quadRank (P₃ - αOf R • P₁) = 2
  have hLset_le : (Lset.card : ℝ) ≤ γ * (F.card : ℝ) := by
    by_cases hLemp : Lset = ∅
    · rw [hLemp, Finset.card_empty, Nat.cast_zero]
      by_contra hlt; push Not at hlt
      have hbot : (⊥ : Submodule K (MvPolynomial σ K)) ≤ linearForms σ K := bot_le
      have hbad := hcl.card_cleanBadSet_lt hFne hbot (by simp)
      have hnn : (0 : ℝ) ≤ ((cleanBadSet V hbot F).card : ℝ) := Nat.cast_nonneg _
      have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFne.card_pos
      nlinarith
    · obtain ⟨R₁, hR₁L⟩ := Finset.nonempty_iff_ne_empty.mpr hLemp
      have hR₁B : R₁ ∈ Bset := (Finset.mem_filter.mp (Finset.mem_filter.mp hR₁L).1).1
      have hr1 := hrep R₁ hR₁B
      have hdiff_eq : ∀ R (hR : R ∈ Bset), P₃ - αOf R • P₁ = aOf R * bOf R - xOf R * yOf R := by
        intro R hR
        have hr := hrep R hR
        have h1 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have h3 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        linear_combination h1 - h3
      have hmem_W_bad : ∀ {W : Submodule K (MvPolynomial σ K)} (hW : W ≤ linearForms σ K),
          Module.Finite K W → Module.finrank K W ≤ 8 →
          (∀ R ∈ Lset, P₃ - αOf R • P₁ ∈ Algebra.adjoin K (W : Set (MvPolynomial σ K))) →
          (Lset.card : ℝ) ≤ γ * (F.card : ℝ) := by
        intro W hW _ hWdim hWmem
        have hsub : Lset ⊆ cleanBadSet V hW F := by
          intro R hRL
          have hRB₁ := (Finset.mem_filter.mp hRL).1
          have hRB := (Finset.mem_filter.mp hRB₁).1
          have hR_not := (Finset.mem_filter.mp hRB₁).2
          have hrk2 := (Finset.mem_filter.mp hRL).2
          have hr := hrep R hRB
          have hdec : IsQuadDecomp (P₃ - αOf R • P₁) 2 ![aOf R, -xOf R] ![bOf R, yOf R] :=
            ⟨fun i ↦ by fin_cases i
                        · exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                        · exact Submodule.neg_mem _ hr.2.2.2.2.2.2.2.2.2.2.1,
             fun i ↦ by fin_cases i
                        · exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                        · exact hr.2.2.2.2.2.2.2.2.2.2.2.1,
             by rw [Fin.sum_univ_two, hdiff_eq R hRB]; simp [sub_eq_add_neg]⟩
          have hsp := minimal_repr_span_eq_linSpaceOld_of_eq hdec hrk2
          have hleW : linSpaceOld (P₃ - αOf R • P₁) ≤ W :=
            linSpaceOld_le_of_mem_adjoin hW (hWmem R hRL)
          have hxW : xOf R ∈ W := by
            have hneg : -xOf R ∈ W := hleW (hsp ▸ Submodule.subset_span (Or.inl ⟨1, rfl⟩))
            simpa using W.neg_mem hneg
          have hyW : yOf R ∈ W := hleW (hsp ▸ Submodule.subset_span (Or.inr ⟨1, rfl⟩))
          have hR_aug : R ∈ (V.addLinear hW).subalgebra := by
            have hR_eq' : R = (cR R)⁻¹ • (αOf R • P₁ - xOf R * yOf R) := by
              rw [← hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, inv_smul_smul₀ hr.1]
            rw [hR_eq']
            exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _
              (V.subalgebra_le_addLinear hW (Subalgebra.smul_mem _ hP₁_alg _))
              ((V.addLinear hW).adjoin_V₁_le_subalgebra (Subalgebra.mul_mem _
                (Algebra.subset_adjoin (Submodule.mem_sup_right hxW))
                (Algebra.subset_adjoin (Submodule.mem_sup_right hyW))))) _
          exact mem_cleanBadSet_of_rank_one_aug hcfg hP₁q hP₁_alg hP₃ (Finset.mem_inter.mp hRB).2
            hR_not hr.1 hr.2.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.2.1
            hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hW hR_aug
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
          (hcl.card_cleanBadSet_lt hFne hW hWdim).le
      by_cases hex_diff : ∃ R₂ ∈ Lset, αOf R₂ ≠ αOf R₁
      · obtain ⟨R₂, hR₂L, hα12⟩ := hex_diff
        have hR₂B : R₂ ∈ Bset := (Finset.mem_filter.mp (Finset.mem_filter.mp hR₂L).1).1
        have hr2 := hrep R₂ hR₂B
        let G8 : Finset (MvPolynomial σ K) :=
          {xOf R₁, yOf R₁, aOf R₁, bOf R₁, xOf R₂, yOf R₂, aOf R₂, bOf R₂}
        let W := Submodule.span K (G8 : Set (MvPolynomial σ K))
        have hW_lin : W ≤ linearForms σ K := by
          rw [Submodule.span_le]
          intro z hz; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, G8] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hr1.2.2.2.2.2.2.2.2.2.2.1
          · exact hr1.2.2.2.2.2.2.2.2.2.2.2.1
          · exact hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          · exact hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          · exact hr2.2.2.2.2.2.2.2.2.2.2.1
          · exact hr2.2.2.2.2.2.2.2.2.2.2.2.1
          · exact hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          · exact hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hW_fin : Module.Finite K W :=
          FiniteDimensional.span_of_finite K (Finset.finite_toSet _)
        have hW_dim : Module.finrank K W ≤ 8 := by
          have h1 : Module.finrank K W ≤ G8.card := by
            simpa [W] using finrank_span_le_card (R := K) (G8 : Set (MvPolynomial σ K))
          have h2 : G8.card ≤ 8 := by
            dsimp only [G8]
            exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
              ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                  ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                        (Finset.card_insert_le _ _) 1)) 1)) 1)) 1)) 1)) 1)
          omega
        have hd1W : P₃ - αOf R₁ • P₁ ∈ Algebra.adjoin K (W : Set _) := by
          rw [hdiff_eq R₁ hR₁B]
          exact Subalgebra.sub_mem _
            (Subalgebra.mul_mem _ (Algebra.subset_adjoin (Submodule.subset_span (by simp [G8])))
              (Algebra.subset_adjoin (Submodule.subset_span (by simp [G8]))))
            (Subalgebra.mul_mem _ (Algebra.subset_adjoin (Submodule.subset_span (by simp [G8])))
              (Algebra.subset_adjoin (Submodule.subset_span (by simp [G8]))))
        have hd2W : P₃ - αOf R₂ • P₁ ∈ Algebra.adjoin K (W : Set _) := by
          rw [hdiff_eq R₂ hR₂B]
          exact Subalgebra.sub_mem _
            (Subalgebra.mul_mem _ (Algebra.subset_adjoin (Submodule.subset_span (by simp [G8])))
              (Algebra.subset_adjoin (Submodule.subset_span (by simp [G8]))))
            (Subalgebra.mul_mem _ (Algebra.subset_adjoin (Submodule.subset_span (by simp [G8])))
              (Algebra.subset_adjoin (Submodule.subset_span (by simp [G8]))))
        have hP₁W : P₁ ∈ Algebra.adjoin K (W : Set _) := by
          have hsub : αOf R₁ - αOf R₂ ≠ 0 := sub_ne_zero.mpr hα12.symm
          have heq : P₁ = (αOf R₁ - αOf R₂)⁻¹ • ((P₃ - αOf R₂ • P₁) - (P₃ - αOf R₁ • P₁)) := by
            have h1 : (P₃ - αOf R₂ • P₁) - (P₃ - αOf R₁ • P₁) = (αOf R₁ - αOf R₂) • P₁ := by
              rw [sub_smul]; abel
            rw [h1, inv_smul_smul₀ hsub]
          rw [heq]; exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _ hd2W hd1W) _
        have hP₃W : P₃ ∈ Algebra.adjoin K (W : Set _) := by
          have heq : P₃ = (P₃ - αOf R₁ • P₁) + αOf R₁ • P₁ := by abel
          rw [heq]; exact Subalgebra.add_mem _ hd1W (Subalgebra.smul_mem _ hP₁W _)
        exact hmem_W_bad hW_lin hW_fin hW_dim fun R _ ↦
          Subalgebra.sub_mem _ hP₃W (Subalgebra.smul_mem _ hP₁W _)
      · push Not at hex_diff
        let G4 : Finset (MvPolynomial σ K) := {xOf R₁, yOf R₁, aOf R₁, bOf R₁}
        let W := Submodule.span K (G4 : Set (MvPolynomial σ K))
        have hW_lin : W ≤ linearForms σ K := by
          rw [Submodule.span_le]
          intro z hz; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, G4] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact hr1.2.2.2.2.2.2.2.2.2.2.1
          · exact hr1.2.2.2.2.2.2.2.2.2.2.2.1
          · exact hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          · exact hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hW_fin : Module.Finite K W :=
          FiniteDimensional.span_of_finite K (Finset.finite_toSet _)
        have hW_dim : Module.finrank K W ≤ 8 := by
          have h1 : Module.finrank K W ≤ G4.card := by
            simpa [W] using finrank_span_le_card (R := K) (G4 : Set (MvPolynomial σ K))
          have h2 : G4.card ≤ 4 := by
            dsimp only [G4]
            exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
              ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                (Finset.card_insert_le _ _) 1)) 1)
          omega
        exact hmem_W_bad hW_lin hW_fin hW_dim fun R hRL ↦ by
          rw [hex_diff R hRL, hdiff_eq R₁ hR₁B]
          exact Subalgebra.sub_mem _
            (Subalgebra.mul_mem _ (Algebra.subset_adjoin (Submodule.subset_span (by simp [G4])))
              (Algebra.subset_adjoin (Submodule.subset_span (by simp [G4]))))
            (Subalgebra.mul_mem _ (Algebra.subset_adjoin (Submodule.subset_span (by simp [G4])))
              (Algebra.subset_adjoin (Submodule.subset_span (by simp [G4]))))
  -- Step 3: `B₂ := B₁ \ Lset` has size `≥ B - 2 γ m`, uniform `α`, and `zOf R`!
  let B₂ := B₁ \ Lset
  have hB₂_sub : B₂ ⊆ Bset := fun R hR ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).1
  have hB₂_ge : (Bset.card : ℝ) - 2 * γ * (F.card : ℝ) ≤ (B₂.card : ℝ) := by
    have hcard : B₂.card + Lset.card = B₁.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hcard_r : (B₂.card : ℝ) + (Lset.card : ℝ) = (B₁.card : ℝ) := by exact_mod_cast hcard
    linarith
  have hB₂_ne : B₂.Nonempty := by
    have hγnn : 0 ≤ γ * (F.card : ℝ) := by
      by_contra hlt; push Not at hlt
      have hbot : (⊥ : Submodule K (MvPolynomial σ K)) ≤ linearForms σ K := bot_le
      have hbad := hcl.card_cleanBadSet_lt hFne hbot (by simp)
      have hnn : (0 : ℝ) ≤ ((cleanBadSet V hbot F).card : ℝ) := Nat.cast_nonneg _
      linarith
    have hpos : (0 : ℝ) < (B₂.card : ℝ) := by linarith
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  have hB₂_rk1 : ∀ R ∈ B₂, quadRank (P₃ - αOf R • P₁) = 1 := by
    intro R hR
    have hRB₁ := (Finset.mem_sdiff.mp hR).1
    have hRB := (Finset.mem_filter.mp hRB₁).1
    have hnotL := (Finset.mem_sdiff.mp hR).2
    have hne2 : quadRank (P₃ - αOf R • P₁) ≠ 2 := fun h2 ↦ hnotL (Finset.mem_filter.mpr ⟨hRB₁, h2⟩)
    have hr := hrep R hRB
    have hdiff : P₃ - αOf R • P₁ = aOf R * bOf R - xOf R * yOf R := by
      have h1 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h3 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      linear_combination h1 - h3
    have hle2 : quadRank (P₃ - αOf R • P₁) ≤ 2 := by
      rw [hdiff]
      have h1 := quadRank_sub_le
        (mul_mem_quadForms hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (mul_mem_quadForms hr.2.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.2.1)
      have h2 := quadRank_mul_le_one hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h3 := quadRank_mul_le_one hr.2.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.2.1
      omega
    have hne0 : quadRank (P₃ - αOf R • P₁) ≠ 0 := by
      intro h0
      have hsub0 : P₃ - αOf R • P₁ = 0 :=
        (quadRank_eq_zero_iff (Submodule.sub_mem _ hP₃q (Submodule.smul_mem _ _ hP₁q))).mp h0
      exact hP₃_not (sub_eq_zero.mp hsub0 ▸ Subalgebra.smul_mem _ hP₁_alg _)
    omega
  obtain ⟨R₀, hR₀B₂⟩ := hB₂_ne
  set α := αOf R₀
  have hα_const : ∀ R ∈ B₂, αOf R = α := by
    intro R hR
    by_contra hne
    have h1' : quadRank (P₃ + (-αOf R) • P₁) = 1 := by
      rw [neg_smul, ← sub_eq_add_neg]; exact hB₂_rk1 R hR
    have h2' : quadRank (P₃ + (-α) • P₁) = 1 := by
      rw [neg_smul, ← sub_eq_add_neg]; exact hB₂_rk1 R₀ hR₀B₂
    have hlin_eq := (quadRank_eq_two_and_linSpace_eq_of_two_rank_one_in_pencil hP₃q hP₁q
      hP₃irr hP₁irr (fun h0 ↦ hne (neg_inj.mp h0)) h1' h2').2.2
    exact hlin13 hlin_eq.symm
  have hex_zR : ∀ R ∈ B₂, ∃ zR ∈ linearForms σ K, zR ∉ V.V₁ ∧
      xOf R ∈ V.V₁ ⊔ (K ∙ zR) ∧ yOf R ∈ V.V₁ ⊔ (K ∙ zR) := by
    intro R hR
    have hRB₁ := (Finset.mem_sdiff.mp hR).1
    have hRB := (Finset.mem_filter.mp hRB₁).1
    have hR_not := (Finset.mem_filter.mp hRB₁).2
    have hr := hrep R hRB
    have hdiff_alg : xOf R * yOf R - uOf R * vOf R ∈ V.subalgebra := by
      have heq : xOf R * yOf R - uOf R * vOf R = αOf R • P₁ - βOf R • P₂ := by
        have h1 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have h2 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        linear_combination h1 - h2
      rw [heq]
      exact Subalgebra.sub_mem _ (Subalgebra.smul_mem _ hP₁_alg _) (Subalgebra.smul_mem _ hP₂_alg _)
    have hneq_prod : xOf R * yOf R ≠ uOf R * vOf R := by
      intro heq
      have hP12_dep : αOf R • P₁ = βOf R • P₂ := by
        have h1 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have h2 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        linear_combination h2 - h1 + heq
      have hP₂_eq : P₂ = ((βOf R)⁻¹ * αOf R) • P₁ := by
        calc
          P₂ = (βOf R)⁻¹ • (βOf R • P₂) := (inv_smul_smul₀ hr.2.2.1 _).symm
          _ = ((βOf R)⁻¹ * αOf R) • P₁ := by rw [← hP12_dep, smul_smul]
      have hind12 := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hP₁F hP₂F hP12
      exact (linearIndependent_pair_iff_not_proportional hP₁irr.ne_zero).mp hind12 _ hP₂_eq
    have hcoll := two_collapse_robust (by omega) hrob
      hr.2.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.2.1
      hr.2.2.2.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hneq_prod hdiff_alg
    obtain ⟨zR, hzR, hzR_not, hx_in, hy_in, -, -⟩ := hcoll.resolve_left fun hV₁ ↦ hR_not (by
      have hR_eq' : R = (cR R)⁻¹ • (αOf R • P₁ - xOf R * yOf R) := by
        rw [← hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, inv_smul_smul₀ hr.1]
      rw [hR_eq']
      exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (Subalgebra.smul_mem _ hP₁_alg _)
        (V.adjoin_V₁_le_subalgebra (Subalgebra.mul_mem _ (Algebra.subset_adjoin hV₁.1)
          (Algebra.subset_adjoin hV₁.2.1)))) _)
    exact ⟨zR, hzR, hzR_not, hx_in, hy_in⟩
  let zOf : MvPolynomial σ K → MvPolynomial σ K := fun R ↦
    if h : R ∈ B₂ then Classical.choose (hex_zR R h) else 0
  have hzOf_spec : ∀ R ∈ B₂, zOf R ∈ linearForms σ K ∧ zOf R ∉ V.V₁ ∧
      xOf R ∈ V.V₁ ⊔ (K ∙ zOf R) ∧ yOf R ∈ V.V₁ ⊔ (K ∙ zOf R) := fun R hR ↦ by
    have hdef : zOf R = Classical.choose (hex_zR R hR) := by
      simp only [zOf, hR, ↓reduceDIte]
    rw [hdef]; exact Classical.choose_spec (hex_zR R hR)
  obtain ⟨hdiff_ne, p₀, hp₀, q₀, hq₀, hP₃_pq⟩ :=
    (quadRank_eq_one_iff (Submodule.sub_mem _ hP₃q (Submodule.smul_mem _ α hP₁q))).mp
      (hB₂_rk1 R₀ hR₀B₂)
  refine ⟨B₂, α, p₀, q₀, cR, xOf, yOf, aOf, bOf, zOf, hB₂_sub, hB₂_ge, hp₀, hq₀, hdiff_ne, hP₃_pq,
    fun R hR ↦ ?_⟩
  have hRB₁ := (Finset.mem_sdiff.mp hR).1
  have hRB := (Finset.mem_filter.mp hRB₁).1
  have hr := hrep R hRB
  have hzs := hzOf_spec R hR
  exact ⟨(Finset.mem_filter.mp hRB₁).2, hr.1, hr.2.2.2.1, hr.2.2.2.2.2.1,
    hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.1,
    hr.2.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.2.1,
    hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hα_const R hR ▸ hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hzs.1, hzs.2.1, hzs.2.2.1, hzs.2.2.2⟩

/-- Case (a) (`P₃ ∈ V.ideal`) of **Lemma (, Item 2,
`fdeg.tex:161-186`)**. -/
theorem aux_control_FDeg_caseA {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [DecidableEq (MvPolynomial σ K)]
    {δ γ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    {V : GradedPair σ K} (hcl : IsCleanSpace 17 γ F V)
    {P₁ P₂ P₃ : MvPolynomial σ K}
    (hP₁ : P₁ ∈ FDegRem F (δ / 10)) (hP₃ : P₃ ∈ FDegRem F (δ / 10))
    (hP₁_alg : P₁ ∈ V.subalgebra) (hP₃_not : P₃ ∉ V.subalgebra) (hP₃_id : P₃ ∈ V.ideal)
    {B₂ : Finset (MvPolynomial σ K)} {α : K} {p₀ q₀ : MvPolynomial σ K}
    {cR : MvPolynomial σ K → K} {xOf yOf aOf bOf zOf : MvPolynomial σ K → MvPolynomial σ K}
    (hB₂_sub : B₂ ⊆ FdegRel δ F P₁ ∩ FdegRel δ F P₂ ∩ FdegRel δ F P₃)
    (hB₂_ge : ((FdegRel δ F P₁ ∩ FdegRel δ F P₂ ∩ FdegRel δ F P₃).card : ℝ) -
        2 * γ * (F.card : ℝ) ≤ (B₂.card : ℝ))
    (hp₀ : p₀ ∈ linearForms σ K) (hq₀ : q₀ ∈ linearForms σ K)
    (hdiff_ne : P₃ - α • P₁ ≠ 0) (hP₃_pq : P₃ - α • P₁ = p₀ * q₀)
    (hB₂_spec : ∀ R ∈ B₂,
      R ∉ V.subalgebra ∧ cR R ≠ 0 ∧
      (R, xOf R) ∈ Gdeg δ F P₁ ∧ (R, aOf R) ∈ Gdeg δ F P₃ ∧
      xOf R ∈ F1Rel F P₁ ∧ aOf R ∈ F1Rel F P₃ ∧ xOf R ∈ F1 F ∧ aOf R ∈ F1 F ∧
      xOf R ∈ linearForms σ K ∧ yOf R ∈ linearForms σ K ∧
      aOf R ∈ linearForms σ K ∧ bOf R ∈ linearForms σ K ∧
      xOf R ≠ 0 ∧ yOf R ≠ 0 ∧ aOf R ≠ 0 ∧ bOf R ≠ 0 ∧
      cR R • R = α • P₁ - xOf R * yOf R ∧ cR R • R = P₃ - aOf R * bOf R ∧
      zOf R ∈ linearForms σ K ∧ zOf R ∉ V.V₁ ∧
      xOf R ∈ V.V₁ ⊔ (K ∙ zOf R) ∧ yOf R ∈ V.V₁ ⊔ (K ∙ zOf R)) :
    IsUnivariateOver V P₃ ∧
      ∃ (z : MvPolynomial σ K) (hz : z ∈ linearForms σ K),
        z ∉ V.V₁ ∧ relLinQuot V P₃ = K ∙ V.toLinearQuot hz ∧
        ∃ (t : ℕ) (x a : Fin t → MvPolynomial σ K),
          ((FdegRel δ F P₁ ∩ FdegRel δ F P₂ ∩ FdegRel δ F P₃).card : ℝ) -
              3 * γ * (F.card : ℝ) - 2 ≤ (t : ℝ) ∧
          Function.Injective x ∧ Function.Injective a ∧
          ∀ i : Fin t,
            x i ∈ F1Rel F P₁ ∧ a i ∈ F1Rel F P₃ ∧
            x i ∈ F1 F ∧ a i ∈ F1 F ∧ x i ∉ V.V₁ ∧ a i ∉ V.V₁ ∧
            ∃ (hx : x i ∈ linearForms σ K) (ha : a i ∈ linearForms σ K),
              LinearIndependent K ![V.toLinearQuot hz, V.toLinearQuot hx] ∧
              LinearIndependent K ![V.toLinearQuot hz, V.toLinearQuot ha] ∧
              LinearIndependent K ![V.toLinearQuot hx, V.toLinearQuot ha] ∧
              V.toLinearQuot hz ∈ Submodule.span K
                ({V.toLinearQuot hx, V.toLinearQuot ha} : Set (LinearQuot V)) := by
  classical
  have hrob : IsRobustSpace 17 V := (isCleanSpace_iff.mp hcl).2.2.2.1
  have hP₁F2 : P₁ ∈ F2 F := mem_F2_of_mem_FDegRem hP₁
  have hP₃F2 : P₃ ∈ F2 F := mem_F2_of_mem_FDegRem hP₃
  have hP₁q : P₁ ∈ quadForms σ K := (Finset.mem_filter.mp hP₁F2).2
  have hP₃F : P₃ ∈ F := (Finset.mem_filter.mp hP₃F2).1
  have hP₃q : P₃ ∈ quadForms σ K := (Finset.mem_filter.mp hP₃F2).2
  have hFne : F.Nonempty := ⟨P₃, hP₃F⟩
  have hsp1 := Gdeg_spec hcfg hP₁
  have hsp3 := Gdeg_spec hcfg hP₃
  have hpq_V₁ : p₀ * q₀ ∈ Ideal.span (V.V₁ : Set (MvPolynomial σ K)) := by
    have hid : p₀ * q₀ ∈ V.ideal := by
      rw [← hP₃_pq]
      exact Ideal.sub_mem _ hP₃_id
        (mem_ideal_of_mem_subalgebra_quadForms V (Submodule.smul_mem _ α hP₁q)
          (Subalgebra.smul_mem _ hP₁_alg α))
    exact lowRank_quad_in_robust_ideal hrob (mul_mem_quadForms hp₀ hq₀) hid
      ((quadRank_mul_le_one hp₀ hq₀).trans_lt (by norm_num))
  have hprime_V₁ : (Ideal.span (V.V₁ : Set (MvPolynomial σ K))).IsPrime :=
    isPrime_span_subspace_linearForms V.hV₁
  have hex_za : ∃ (z a : MvPolynomial σ K),
      z ∈ linearForms σ K ∧ z ∉ V.V₁ ∧ a ∈ V.V₁ ∧ a ≠ 0 ∧ P₃ = α • P₁ + z * a := by
    rcases hprime_V₁.mem_or_mem hpq_V₁ with hpV | hqV
    · have hpV' : p₀ ∈ V.V₁ := (mem_ideal_span_subspace_iff_mem V.hV₁ hp₀).mp hpV
      have hq_not : q₀ ∉ V.V₁ := fun hqV' ↦ hP₃_not (by
        have heq : P₃ = α • P₁ + p₀ * q₀ := by rw [← hP₃_pq]; abel
        rw [heq]
        exact Subalgebra.add_mem _ (Subalgebra.smul_mem _ hP₁_alg α)
          (V.adjoin_V₁_le_subalgebra (Subalgebra.mul_mem _ (Algebra.subset_adjoin hpV')
            (Algebra.subset_adjoin hqV'))))
      have hp0 : p₀ ≠ 0 := fun h0 ↦ hdiff_ne (by rw [hP₃_pq, h0, zero_mul])
      exact ⟨q₀, p₀, hq₀, hq_not, hpV', hp0, by rw [mul_comm, ← hP₃_pq]; abel⟩
    · have hqV' : q₀ ∈ V.V₁ := (mem_ideal_span_subspace_iff_mem V.hV₁ hq₀).mp hqV
      have hp_not : p₀ ∉ V.V₁ := fun hpV' ↦ hP₃_not (by
        have heq : P₃ = α • P₁ + p₀ * q₀ := by rw [← hP₃_pq]; abel
        rw [heq]
        exact Subalgebra.add_mem _ (Subalgebra.smul_mem _ hP₁_alg α)
          (V.adjoin_V₁_le_subalgebra (Subalgebra.mul_mem _ (Algebra.subset_adjoin hpV')
            (Algebra.subset_adjoin hqV'))))
      have hq0 : q₀ ≠ 0 := fun h0 ↦ hdiff_ne (by rw [hP₃_pq, h0, mul_zero])
      exact ⟨p₀, q₀, hp₀, hp_not, hqV', hq0, by rw [← hP₃_pq]; abel⟩
  obtain ⟨z, a, hz, hz_not, haV, ha0, hP₃_za⟩ := hex_za
  have ha_lin : a ∈ linearForms σ K := V.hV₁ haV
  have huniv := isUnivariateOver_of_rank_one_diff hrob hP₁_alg hP₁q hP₃q hP₃_not hz hz_not
    ha_lin (Submodule.mem_sup_left haV) hP₃_za
  let Lz := B₂.filter fun R ↦ zOf R ∈ V.V₁ ⊔ (K ∙ z)
  have hLz_le : (Lz.card : ℝ) ≤ γ * (F.card : ℝ) := by
    have hz_le : K ∙ z ≤ linearForms σ K := by
      rw [Submodule.span_le, Set.singleton_subset_iff]; exact hz
    have hz_dim : Module.finrank K (K ∙ z) ≤ 8 :=
      (finrank_span_singleton (fun h0 : z = 0 ↦ hz_not (h0 ▸ V.V₁.zero_mem))).le.trans
        (by norm_num)
    have hsub : Lz ⊆ cleanBadSet V hz_le F := by
      intro R hRLz
      have hRB₂ := (Finset.mem_filter.mp hRLz).1
      have hz_in := (Finset.mem_filter.mp hRLz).2
      obtain ⟨hR_not, hcR0, -, -, -, -, -, -, hx_lin, hy_lin, -, -, -, -, -, -, h1, -,
        -, -, hx_z, hy_z⟩ := hB₂_spec R hRB₂
      have hle_sup : V.V₁ ⊔ (K ∙ zOf R) ≤ V.V₁ ⊔ (K ∙ z) :=
        sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hz_in)
      have hR_aug : R ∈ (V.addLinear hz_le).subalgebra := by
        have hR_eq' : R = (cR R)⁻¹ • (α • P₁ - xOf R * yOf R) := by
          rw [← h1, inv_smul_smul₀ hcR0]
        rw [hR_eq']
        exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _
          (V.subalgebra_le_addLinear hz_le (Subalgebra.smul_mem _ hP₁_alg _))
          ((V.addLinear hz_le).adjoin_V₁_le_subalgebra (Subalgebra.mul_mem _
            (Algebra.subset_adjoin (hle_sup hx_z))
            (Algebra.subset_adjoin (hle_sup hy_z))))) _
      exact mem_cleanBadSet_of_rank_one_aug hcfg hP₁q hP₁_alg hP₃
        (Finset.mem_inter.mp (hB₂_sub hRB₂)).2 hR_not hcR0 hx_lin hy_lin h1 hz_le hR_aug
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (hcl.card_cleanBadSet_lt hFne hz_le hz_dim).le
  let B₃ := B₂ \ Lz
  let Bx := B₃.filter fun R ↦ xOf R ∈ K ∙ a
  let Ba := B₃.filter fun R ↦ aOf R ∈ K ∙ a
  have hBx_le1 : Bx.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro R₁ h1 R₂ h2; by_contra h12
    have hs1 := hB₂_spec R₁ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1
    have hs2 := hB₂_spec R₂ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1
    obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp (Finset.mem_filter.mp h1).2
    obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp (Finset.mem_filter.mp h2).2
    have hc₁0 : c₁ ≠ 0 := fun h0 ↦ hs1.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [← hc₁, h0, zero_smul])
    have hx_ne : xOf R₁ ≠ xOf R₂ :=
      (hsp1.2.2.1 _ hs1.2.2.1 _ hs2.2.2.1 (fun h ↦ h12 (congrArg Prod.fst h))).2
    have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg
      (Finset.mem_filter.mp hs1.2.2.2.2.2.2.1).1 (Finset.mem_filter.mp hs2.2.2.2.2.2.2.1).1 hx_ne
    exact (linearIndependent_pair_iff_not_proportional hs1.2.2.2.2.2.2.2.2.2.2.2.2.1).mp
      hind (c₂ * c₁⁻¹) (by rw [← hc₁, ← hc₂, smul_smul, mul_assoc, inv_mul_cancel₀ hc₁0, mul_one])
  have hBa_le1 : Ba.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro R₁ h1 R₂ h2; by_contra h12
    have hs1 := hB₂_spec R₁ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1
    have hs2 := hB₂_spec R₂ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1
    obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp (Finset.mem_filter.mp h1).2
    obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp (Finset.mem_filter.mp h2).2
    have hc₁0 : c₁ ≠ 0 := fun h0 ↦ hs1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [← hc₁, h0, zero_smul])
    have ha_ne : aOf R₁ ≠ aOf R₂ :=
      (hsp3.2.2.1 _ hs1.2.2.2.1 _ hs2.2.2.2.1 (fun h ↦ h12 (congrArg Prod.fst h))).2
    have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg
      (Finset.mem_filter.mp hs1.2.2.2.2.2.2.2.1).1
      (Finset.mem_filter.mp hs2.2.2.2.2.2.2.2.1).1 ha_ne
    exact (linearIndependent_pair_iff_not_proportional hs1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).mp
      hind (c₂ * c₁⁻¹) (by rw [← hc₁, ← hc₂, smul_smul, mul_assoc, inv_mul_cancel₀ hc₁0, mul_one])
  let B₄ := B₃ \ (Bx ∪ Ba)
  have hB₄_ge : ((FdegRel δ F P₁ ∩ FdegRel δ F P₂ ∩ FdegRel δ F P₃).card : ℝ) -
      3 * γ * (F.card : ℝ) - 2 ≤ (B₄.card : ℝ) := by
    have h3 : B₃.card + Lz.card = B₂.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have h4 : B₃.card ≤ B₄.card + (Bx ∪ Ba).card := by
      have hsub : B₃ ⊆ B₄ ∪ (Bx ∪ Ba) := fun R hR ↦ by
        by_cases hm : R ∈ Bx ∪ Ba
        · exact Finset.mem_union_right _ hm
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hR, hm⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hu : (Bx ∪ Ba).card ≤ 2 := (Finset.card_union_le _ _).trans (by omega)
    have h3r : (B₃.card : ℝ) + (Lz.card : ℝ) = (B₂.card : ℝ) := by exact_mod_cast h3
    have h4r : (B₃.card : ℝ) ≤ (B₄.card : ℝ) + 2 := by
      exact_mod_cast (by omega : B₃.card ≤ B₄.card + 2)
    linarith
  obtain ⟨φa, hφa_0, -, hφa_lin, -, -, hφa_ker⟩ := exists_modLinearEnd ha_lin
  have hB₄_prop : ∀ R ∈ B₄,
      xOf R ∈ F1Rel F P₁ ∧ aOf R ∈ F1Rel F P₃ ∧
      xOf R ∈ F1 F ∧ aOf R ∈ F1 F ∧ xOf R ∉ V.V₁ ∧ aOf R ∉ V.V₁ ∧
      ∃ (hx : xOf R ∈ linearForms σ K) (ha : aOf R ∈ linearForms σ K),
        LinearIndependent K ![V.toLinearQuot hz, V.toLinearQuot hx] ∧
        LinearIndependent K ![V.toLinearQuot hz, V.toLinearQuot ha] ∧
        LinearIndependent K ![V.toLinearQuot hx, V.toLinearQuot ha] ∧
        V.toLinearQuot hz ∈ Submodule.span K
          ({V.toLinearQuot hx, V.toLinearQuot ha} : Set (LinearQuot V)) := by
    intro R hR
    have hRB₃ := (Finset.mem_sdiff.mp hR).1
    have hRnot := (Finset.mem_sdiff.mp hR).2
    have hRB₂ := (Finset.mem_sdiff.mp hRB₃).1
    have hnotLz := (Finset.mem_sdiff.mp hRB₃).2
    obtain ⟨hR_notV, hcR0, -, -, hxRel, haRel, hxF1, haF1, hx_lin, hy_lin, ha_linR, hb_linR,
      -, hy0, -, hb0, h1, h3, -, -, hx_z, hy_z⟩ := hB₂_spec R hRB₂
    have hzR_not : zOf R ∉ V.V₁ ⊔ (K ∙ z) := fun h ↦ hnotLz (Finset.mem_filter.mpr ⟨hRB₂, h⟩)
    have hx_not_a : xOf R ∉ K ∙ a := fun h ↦
      hRnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hRB₃, h⟩))
    have ha_not_a : aOf R ∉ K ∙ a := fun h ↦
      hRnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hRB₃, h⟩))
    have hab_xy : aOf R * bOf R - xOf R * yOf R = z * a := by
      linear_combination h3 - h1 + hP₃_za
    have hy_in_a : yOf R ∈ K ∙ a := by
      by_contra hy_not_a
      have hφx0 : φa (xOf R) ≠ 0 := by
        intro h0
        have hsp := (mem_ideal_span_subspace_iff_mem
          (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact ha_lin) hx_lin).mp
          (by rw [ideal_span_coe_submodule_eq]; exact (hφa_ker _).mpr h0)
        exact hx_not_a hsp
      have hφy0 : φa (yOf R) ≠ 0 := by
        intro h0
        have hsp := (mem_ideal_span_subspace_iff_mem
          (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact ha_lin) hy_lin).mp
          (by rw [ideal_span_coe_submodule_eq]; exact (hφa_ker _).mpr h0)
        exact hy_not_a hsp
      have hφeq : φa (aOf R) * φa (bOf R) = φa (xOf R) * φa (yOf R) := by
        have h := congrArg φa hab_xy
        rw [map_sub, map_mul, map_mul, map_mul, hφa_0, mul_zero] at h
        exact sub_eq_zero.mp h
      have hxp : Prime (φa (xOf R)) := UniqueFactorizationMonoid.irreducible_iff_prime.mp
        (irreducible_of_mem_linearForms (hφa_lin _ hx_lin).1 hφx0)
      have huse : ∀ {u₁ u₂ : MvPolynomial σ K}, u₁ ∈ linearForms σ K → u₂ ∈ linearForms σ K →
          aOf R * bOf R = u₁ * u₂ → φa (xOf R) ∣ φa u₁ → False := by
        intro u₁ u₂ hu₁ hu₂ hu_eq hd
        obtain ⟨μ, hμ⟩ := exists_smul_eq_of_dvd_linearForms
          (hφa_lin _ hx_lin).1 (hφa_lin u₁ hu₁).1 hφx0 hd
        have hφ_u : φa u₁ * φa u₂ = φa (xOf R) * φa (yOf R) := by
          rw [← map_mul, ← hu_eq, map_mul, hφeq]
        have hμ0 : μ ≠ 0 := fun h0 ↦ mul_ne_zero hφx0 hφy0 (by
          rw [← hφ_u, hμ, h0, zero_smul, zero_mul])
        have hφu₂ : φa u₂ = μ⁻¹ • φa (yOf R) := by
          apply mul_left_cancel₀ hφx0
          rw [mul_smul_comm]
          have h' := congrArg (μ⁻¹ • ·) hφ_u
          rw [hμ, ← smul_mul_assoc, smul_smul, inv_mul_cancel₀ hμ0, one_smul] at h'
          exact h'
        have hker_a : ∀ {w : MvPolynomial σ K}, w ∈ linearForms σ K → φa w = 0 →
            ∃ t : K, w = t • a := fun {w} hw h0 ↦ by
          have hsp := (mem_ideal_span_subspace_iff_mem
            (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact ha_lin) hw).mp
            (by rw [ideal_span_coe_submodule_eq]; exact (hφa_ker w).mpr h0)
          obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hsp
          exact ⟨t, ht.symm⟩
        obtain ⟨t₁, ht₁⟩ := hker_a (Submodule.sub_mem _ hu₁ (Submodule.smul_mem _ μ hx_lin))
          (by rw [map_sub, map_smul, hμ, sub_self])
        obtain ⟨t₂, ht₂⟩ := hker_a (Submodule.sub_mem _ hu₂ (Submodule.smul_mem _ μ⁻¹ hy_lin))
          (by rw [map_sub, map_smul, hφu₂, sub_self])
        have hu₁_eq : u₁ = μ • xOf R + t₁ • a := by linear_combination ht₁
        have hu₂_eq : u₂ = μ⁻¹ • yOf R + t₂ • a := by linear_combination ht₂
        have hza_eq : z * a = ((μ * t₂) • xOf R + (μ⁻¹ * t₁) • yOf R + (t₁ * t₂) • a) * a := by
          have h' : u₁ * u₂ - xOf R * yOf R = z * a := by rw [← hu_eq, hab_xy]
          rw [← h', hu₁_eq, hu₂_eq]
          simp only [MvPolynomial.smul_eq_C_mul, map_mul]
          have hinv : (C μ : MvPolynomial σ K) * C μ⁻¹ = 1 := by
            rw [← map_mul, mul_inv_cancel₀ hμ0, map_one]
          linear_combination (xOf R * yOf R) * hinv
        have hz_eq : z = (μ * t₂) • xOf R + (μ⁻¹ * t₁) • yOf R + (t₁ * t₂) • a :=
          mul_right_cancel₀ ha0 hza_eq
        have hz_in : z ∈ V.V₁ ⊔ (K ∙ zOf R) := by
          rw [hz_eq]
          exact Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ hx_z) (Submodule.smul_mem _ _ hy_z))
            (Submodule.smul_mem _ _ (Submodule.mem_sup_left haV))
        rcases Submodule.mem_sup.mp hz_in with ⟨w, hw, u, hu, hwu⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
        have hc0 : c ≠ 0 := by
          rintro rfl; rw [zero_smul, add_zero] at hwu; exact hz_not (hwu ▸ hw)
        apply hzR_not
        have hzR_eq : zOf R = c⁻¹ • z - c⁻¹ • w := by
          have h' : c • zOf R = z - w := eq_sub_of_add_eq' hwu
          rw [← inv_smul_smul₀ hc0 (zOf R), h', smul_sub]
        rw [hzR_eq]
        exact Submodule.sub_mem _
          (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z)))
          (Submodule.mem_sup_left (V.V₁.smul_mem _ hw))
      rcases hxp.dvd_or_dvd ⟨φa (yOf R), hφeq⟩ with hd1 | hd2
      · exact huse ha_linR hb_linR rfl hd1
      · exact huse hb_linR ha_linR (mul_comm _ _) hd2
    obtain ⟨cy, hcy⟩ := Submodule.mem_span_singleton.mp hy_in_a
    have hcy0 : cy ≠ 0 := fun h0 ↦ hy0 (by rw [← hcy, h0, zero_smul])
    have hb_in_a : bOf R ∈ K ∙ a := by
      have hab_eq : aOf R * bOf R = (z + cy • xOf R) * a := by
        rw [← hcy] at hab_xy
        simp only [MvPolynomial.smul_eq_C_mul] at hab_xy ⊢
        linear_combination hab_xy
      have hap : Prime a := UniqueFactorizationMonoid.irreducible_iff_prime.mp
        (irreducible_of_mem_linearForms ha_lin ha0)
      rcases hap.dvd_or_dvd ⟨z + cy • xOf R, by rw [hab_eq, mul_comm]⟩ with hd1 | hd2
      · exfalso
        obtain ⟨c, hc⟩ := exists_smul_eq_of_dvd_linearForms ha_lin ha_linR ha0 hd1
        exact ha_not_a (hc ▸ Submodule.smul_mem _ c (Submodule.mem_span_singleton_self a))
      · obtain ⟨c, hc⟩ := exists_smul_eq_of_dvd_linearForms ha_lin hb_linR ha0 hd2
        exact hc ▸ Submodule.smul_mem _ c (Submodule.mem_span_singleton_self a)
    obtain ⟨cb, hcb⟩ := Submodule.mem_span_singleton.mp hb_in_a
    have hcb0 : cb ≠ 0 := fun h0 ↦ hb0 (by rw [← hcb, h0, zero_smul])
    have hx_notV : xOf R ∉ V.V₁ := by
      intro hxV
      apply hR_notV
      have hR_eq' : R = (cR R)⁻¹ • (α • P₁ - xOf R * yOf R) := by
        rw [← h1, inv_smul_smul₀ hcR0]
      rw [hR_eq', ← hcy]
      exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (Subalgebra.smul_mem _ hP₁_alg _)
        (V.adjoin_V₁_le_subalgebra (Subalgebra.mul_mem _ (Algebra.subset_adjoin hxV)
          (Algebra.subset_adjoin (V.V₁.smul_mem cy haV))))) _
    have hx_not_Vz : xOf R ∉ V.V₁ ⊔ (K ∙ z) := by
      intro hx_in
      rcases Submodule.mem_sup.mp hx_z with ⟨w, hw, u, hu, hwu⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      have hc0 : c ≠ 0 := by
        rintro rfl; rw [zero_smul, add_zero] at hwu; exact hx_notV (hwu ▸ hw)
      apply hzR_not
      have hzR_eq : zOf R = c⁻¹ • xOf R - c⁻¹ • w := by
        have h' : c • zOf R = xOf R - w := eq_sub_of_add_eq' hwu
        rw [← inv_smul_smul₀ hc0 (zOf R), h', smul_sub]
      rw [hzR_eq]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hx_in)
        (Submodule.smul_mem _ _ (Submodule.mem_sup_left hw))
    have hzx_ind : LinearIndependent K ![V.toLinearQuot hz, V.toLinearQuot hx_lin] := by
      rw [Fintype.linearIndependent_iff]
      intro w hw
      rw [Fin.sum_univ_two] at hw
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hw
      have hw1 : w 1 = 0 := by
        by_contra h1ne
        apply hx_not_Vz
        have hsub0 : V.toLinearQuot (Submodule.sub_mem _ hx_lin
            (Submodule.smul_mem _ (-(w 1)⁻¹ * w 0) hz)) = 0 := by
          change V.mkLinearQuot (⟨xOf R, hx_lin⟩ - (-(w 1)⁻¹ * w 0) • ⟨z, hz⟩) = 0
          rw [map_sub, map_smul, sub_eq_zero]
          have h1 : w 1 • V.toLinearQuot hx_lin = (-w 0) • V.toLinearQuot hz := by
            rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hw
          calc
            V.toLinearQuot hx_lin = (w 1)⁻¹ • (w 1 • V.toLinearQuot hx_lin) :=
              (inv_smul_smul₀ h1ne _).symm
            _ = (-(w 1)⁻¹ * w 0) • V.toLinearQuot hz := by
              rw [h1, smul_smul]; congr 1; ring
        have hmemV := (V.toLinearQuot_eq_zero_iff _).mp hsub0
        have heq : xOf R = (xOf R - (-(w 1)⁻¹ * w 0) • z) + (-(w 1)⁻¹ * w 0) • z := by abel
        rw [heq]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hmemV)
          (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z)))
      have hw0 : w 0 = 0 := by
        rw [hw1, zero_smul, add_zero, smul_eq_zero] at hw
        exact hw.resolve_right (fun h0 ↦ hz_not ((V.toLinearQuot_eq_zero_iff hz).mp h0))
      intro i; fin_cases i <;> assumption
    have ha_comb : aOf R = cb⁻¹ • z + (cb⁻¹ * cy) • xOf R := by
      have hza : (cb • aOf R - cy • xOf R) * a = z * a := by
        rw [← hcb, ← hcy] at hab_xy
        simp only [MvPolynomial.smul_eq_C_mul] at hab_xy ⊢
        linear_combination hab_xy
      have h' : cb • aOf R = z + cy • xOf R := by linear_combination mul_right_cancel₀ ha0 hza
      rw [← inv_smul_smul₀ hcb0 (aOf R), h', smul_add, smul_smul]
    have ha_qcomb : V.toLinearQuot ha_linR =
        cb⁻¹ • V.toLinearQuot hz + (cb⁻¹ * cy) • V.toLinearQuot hx_lin := by
      have h' : (⟨aOf R, ha_linR⟩ : linearForms σ K) =
          cb⁻¹ • ⟨z, hz⟩ + (cb⁻¹ * cy) • ⟨xOf R, hx_lin⟩ := Subtype.ext ha_comb
      change V.mkLinearQuot _ = _
      rw [h', map_add, map_smul, map_smul]; rfl
    have htri := build_quot_triple_of_comb hz hx_lin ha_linR
      (inv_ne_zero hcb0) (mul_ne_zero (inv_ne_zero hcb0) hcy0) hzx_ind ha_qcomb
    exact ⟨hxRel, haRel, hxF1, haF1, hx_notV, htri.1, hx_lin, ha_linR, htri.2⟩
  let e4 := B₄.equivFin.symm
  refine ⟨huniv.1, z, hz, hz_not, huniv.2, B₄.card, fun i ↦ xOf (e4 i).1, fun i ↦ aOf (e4 i).1,
    hB₄_ge, ?_, ?_, fun i ↦ hB₄_prop (e4 i).1 (e4 i).2⟩
  · intro i j hij
    by_contra hne
    have hRne : (e4 i).1 ≠ (e4 j).1 := fun h ↦ hne (e4.injective (Subtype.ext h))
    have hi := hB₂_spec _ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (e4 i).2).1).1
    have hj := hB₂_spec _ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (e4 j).2).1).1
    exact (hsp1.2.2.1 _ hi.2.2.1 _ hj.2.2.1 (fun h ↦ hRne (congrArg Prod.fst h))).2 hij
  · intro i j hij
    by_contra hne
    have hRne : (e4 i).1 ≠ (e4 j).1 := fun h ↦ hne (e4.injective (Subtype.ext h))
    have hi := hB₂_spec _ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (e4 i).2).1).1
    have hj := hB₂_spec _ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (e4 j).2).1).1
    exact (hsp3.2.2.1 _ hi.2.2.2.1 _ hj.2.2.2.1 (fun h ↦ hRne (congrArg Prod.fst h))).2 hij

end DegAuxSec

end Papers.arxiv_2203_05532

end
