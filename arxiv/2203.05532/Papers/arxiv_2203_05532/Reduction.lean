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

public import Papers.arxiv_2203_05532.DegControl
public import Papers.arxiv_2203_05532.LinearControl
public import Papers.arxiv_2203_05532.SpanControl
public import Papers.arxiv_2203_05532.SquareControl

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Quotient.Basic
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
# Reduction to Base Configuration and LCC Bound (`sg-proof.tex`, §5.5)

Formalizes the two core lemmas of Subsection 5.5 (`sg-proof.tex:66-176`) of `arXiv:2203.05532`:

* **Lemma 5.21 (, `sg-proof.tex:66-99`)**:
  `reduction_to_basic` combines `control_FSquare`, `flinear_subset_ideal_linear`, `control_FDeg`,
  `ideal_cleanup`, `control_FSpan`, and `control_FLinear` to produce a `(17, (δ / 1000) ^ 3)`-clean
  graded pair `V` of dimension `O(1 / δ ^ 4)` containing `FSquare ∪ FLinear` in `K[V]`, rendering
  every form in `F` either in `K[V]` or univariate over `V`, and supplying the linear-triple
  witnesses on `FDeg \ K[V]`.
* **Lemma 5.22 (, `sg-proof.tex:101-176`)**:
  `basic_sg_configuration` shows that the nonzero relative linear forms `z_P` (`P ∈ F \ K[V]`) form
  a `((δ / 1000) ^ 3 / 4)`-LCC configuration in `S_1 / V_1`, then invokes `[BDWY11]`
  (`barak_dvir_wigderson_yehudayoff_lcc_bound`) to lift a `O(1 / δ ^ 27)`-dimensional linear
  subspace `U ≤ S_1` with `F ⊆ K[V, U]`.
-/

public section

noncomputable section

universe u v

namespace Papers.arxiv_2203_05532

open MvPolynomial PaperLib Module

section ReductionToBasic

/-- Monotonicity of `IsCleanSpace` in the density parameter `ε`. -/
private lemma isCleanSpace_mono_eps {σ K : Type*} [Field K] {r : ℕ} {ε₁ ε₂ : ℝ}
    {F : Finset (MvPolynomial σ K)} {V : GradedPair σ K}
    (hcl : IsCleanSpace r ε₁ F V) (h12 : ε₁ ≤ ε₂) (hε₂1 : ε₂ < 1) :
    IsCleanSpace r ε₂ F V := by
  have h := isCleanSpace_iff.mp hcl
  refine isCleanSpace_iff.mpr ⟨h.1, lt_of_lt_of_le h.2.1 h12, hε₂1, h.2.2.2.1,
    fun hFne U hU hdim hbad_ne ↦ ?_⟩
  have hlt := h.2.2.2.2 hFne U hU hdim hbad_ne
  have hFnn : (0 : ℝ) ≤ (F.card : ℝ) := Nat.cast_nonneg _
  exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right h12 hFnn)

/-- Pure arithmetic helper for `reduction_to_basic` in the large-`m` regime. -/
private lemma reduction_to_basic_arith {δ v1_1 v1_2 ulin v4_1 v4_2 v5_1 v5_2 v_1 v_2 : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hv1_1 : v1_1 ≤ 20800 / δ ^ 2) (hv1_2 : v1_2 ≤ 1800 / δ ^ 2)
    (hulin : ulin ≤ 80 / δ)
    (hv4_1 : v4_1 ≤ 128 / (δ / 1000) ^ 3 + 180 / δ + 11640000 / δ ^ 2)
    (hv4_2 : v4_2 ≤ 170000 / δ ^ 2)
    (hv5_2 : v5_2 ≤ v1_2 + v4_2)
    (hv5_1 : v5_1 ≤ 128 / (δ / 1000) ^ 3 + (v1_1 + ulin + v4_1) + 4 * (v1_2 + v4_2) * 17)
    (hv_2 : v_2 ≤ v5_2 + 430 / δ)
    (hv_1 : v_1 ≤ v5_1 + 3400 * v5_2 / δ + 6500000000000 / δ ^ 4) :
    v_1 ≤ 10000000000000 / δ ^ 4 ∧ v_2 ≤ 1000000000 / δ ^ 3 := by
  have hγ : 128 / (δ / 1000) ^ 3 = 128000000000 / δ ^ 3 := by field_simp; ring
  have hp1_3 : 1 / δ ≤ 1 / δ ^ 3 := by
    rw [div_le_div_iff₀ hδ0 (by positivity)]
    have := pow_le_one₀ (n := 2) hδ0.le hδ1; nlinarith [sq_nonneg δ]
  have hp2_3 : 1 / δ ^ 2 ≤ 1 / δ ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : δ ^ 3 = δ ^ 2 * δ := by ring
    nlinarith [sq_nonneg δ]
  have hp1_4 : 1 / δ ≤ 1 / δ ^ 4 := by
    rw [div_le_div_iff₀ hδ0 (by positivity)]
    have := pow_le_one₀ (n := 3) hδ0.le hδ1; nlinarith
  have hp2_4 : 1 / δ ^ 2 ≤ 1 / δ ^ 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := pow_le_one₀ (n := 2) hδ0.le hδ1; nlinarith [sq_nonneg δ]
  have hp3_4 : 1 / δ ^ 3 ≤ 1 / δ ^ 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : δ ^ 4 = δ ^ 3 * δ := by ring
    nlinarith [show (0 : ℝ) ≤ δ ^ 3 by positivity]
  have hv5_2_le : v5_2 ≤ 171800 / δ ^ 2 := by
    have h' : 1800 / δ ^ 2 + 170000 / δ ^ 2 = 171800 / δ ^ 2 := by ring
    linarith
  have hv5_2_div : 3400 * v5_2 / δ ≤ 584120000 / δ ^ 3 := by
    have h1 : 3400 * v5_2 ≤ 584120000 / δ ^ 2 := by
      have h' : 3400 * (171800 / δ ^ 2) = 584120000 / δ ^ 2 := by ring
      linarith
    have h2 := div_le_div_of_nonneg_right h1 hδ0.le
    have h3 : 584120000 / δ ^ 2 / δ = 584120000 / δ ^ 3 := by field_simp
    linarith
  have hpos3 : (0 : ℝ) ≤ (δ ^ 3)⁻¹ := by positivity
  have hpos4 : (0 : ℝ) ≤ (δ ^ 4)⁻¹ := by positivity
  rw [hγ] at hv4_1 hv5_1
  simp only [div_eq_mul_inv, one_mul] at hp1_3 hp2_3 hp1_4 hp2_4 hp3_4 hv1_1 hv1_2 hulin hv4_1 hv4_2
  simp only [div_eq_mul_inv] at hv5_2 hv5_1 hv_2 hv_1 hv5_2_le hv5_2_div ⊢
  exact ⟨by linarith, by linarith⟩

/-- **Lemma (, `sg-proof.tex:66-99`)**:
Given a `(δ, 2)`-rad-SG configuration `F` (`0 < δ ≤ 1`, `ε = δ / 10`, `γ = (δ / 1000) ^ 3`),
there exists a `(17, γ)`-clean finite-dimensional graded pair `V` of dimension
`dim V₁ ≤ 10 ^ 13 / δ ^ 4` and `dim V₂ ≤ 10 ^ 9 / δ ^ 3` such that:
1. every form in `F` lies in `V.subalgebra` or is univariate over `V`;
2. `FSquare F ε ∪ FLinear F ε ⊆ V.subalgebra`;
3. every form `P ∈ FDeg F ε \ V.subalgebra` admits at least `γ * F.card` linear-triple
   dependencies in `LinearQuot V` with distinct `x_i, a_i ∈ F₁ \ V₁`. -/
theorem reduction_to_basic {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Finite σ]
    {δ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F) :
    ∃ V : GradedPair σ K,
      IsCleanSpace 17 ((δ / 1000) ^ 3) F V ∧
      Module.Finite K V.V₁ ∧ Module.Finite K V.V₂ ∧
      (Module.finrank K V.V₁ : ℝ) ≤ 10000000000000 / δ ^ 4 ∧
      (Module.finrank K V.V₂ : ℝ) ≤ 1000000000 / δ ^ 3 ∧
      (∀ P ∈ F, P ∈ V.subalgebra ∨ IsUnivariateOver V P) ∧
      (∀ Q, (Q ∈ FSquare F (δ / 10) ∨ Q ∈ FLinear F (δ / 10)) → Q ∈ V.subalgebra) ∧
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
                  ({V.toLinearQuot hx, V.toLinearQuot ha} : Set (LinearQuot V))) := by
  classical
  set ε := δ / 10
  set γ := (δ / 1000) ^ 3
  have hδ0 : 0 < δ := (isDeltaRadSG2Config_iff.mp hcfg).1
  have hδ1 : δ ≤ 1 := (isDeltaRadSG2Config_iff.mp hcfg).2.1
  have hγ0 : 0 < γ := by positivity
  have hγ_le_30 : γ ≤ δ / 30 := by
    dsimp only [γ]
    have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
    have h1 : δ ^ 3 ≤ δ := by nlinarith
    have h2 : (δ / 1000) ^ 3 = δ ^ 3 / 1000000000 := by ring
    linarith
  have hγ_le_20 : γ ≤ δ / 20 := hγ_le_30.trans (by linarith)
  have hγ1 : γ < 1 := lt_of_le_of_lt hγ_le_30 (by linarith)
  by_cases hm : (δ / 1000) ^ 3 * (F.card : ℝ) ≤ 1
  · -- Small configuration: `|F| ≤ 10 ^ 9 / δ ^ 3`, so clean up `span F₁ + span F₂`.
    have hF_le : (F.card : ℝ) ≤ 1000000000 / δ ^ 3 := by
      have h1 : (δ / 1000) ^ 3 = δ ^ 3 / 1000000000 := by ring
      rw [h1] at hm
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < δ ^ 3)]
      linarith
    let J0 : GradedPair σ K :=
      ⟨Submodule.span K (F1 F : Set (MvPolynomial σ K)),
       Submodule.span K (F2 F : Set (MvPolynomial σ K)),
       by rw [Submodule.span_le]; intro x hx; exact (Finset.mem_filter.mp hx).2,
       by rw [Submodule.span_le]; intro x hx; exact (Finset.mem_filter.mp hx).2⟩
    have : Module.Finite K J0.V₁ := FiniteDimensional.span_of_finite K (Set.toFinite _)
    have : Module.Finite K J0.V₂ := FiniteDimensional.span_of_finite K (Set.toFinite _)
    have hJ0_d1 : (Module.finrank K J0.V₁ : ℝ) ≤ (F.card : ℝ) := by
      have h1 : Module.finrank K J0.V₁ ≤ (F1 F).card := by
        simpa using finrank_span_le_card (R := K) (F1 F : Set (MvPolynomial σ K))
      have h2 : (F1 F).card ≤ F.card := Finset.card_filter_le _ _
      exact_mod_cast h1.trans h2
    have hJ0_d2 : (Module.finrank K J0.V₂ : ℝ) ≤ (F.card : ℝ) := by
      have h1 : Module.finrank K J0.V₂ ≤ (F2 F).card := by
        simpa using finrank_span_le_card (R := K) (F2 F : Set (MvPolynomial σ K))
      have h2 : (F2 F).card ≤ F.card := Finset.card_filter_le _ _
      exact_mod_cast h1.trans h2
    obtain ⟨V, hVcl, hVf1, hVf2, hJ0_alg, -, hVV₂, -, hV_d1⟩ :=
      ideal_cleanup F J0 (r := 17) le_rfl hγ0 hγ1
    have hF_in_V : ∀ P ∈ F, P ∈ V.subalgebra := by
      intro P hPF
      rcases (isDeltaRadSG2Config_iff.mp hcfg).2.2.2.1 P hPF with h1 | h2
      · exact hJ0_alg (J0.V₁_le_subalgebra
          (Submodule.subset_span (Finset.mem_filter.mpr ⟨hPF, h1⟩)))
      · exact hJ0_alg (J0.V₂_le_subalgebra
          (Submodule.subset_span (Finset.mem_filter.mpr ⟨hPF, h2⟩)))
    have hV_d2 : (Module.finrank K V.V₂ : ℝ) ≤ 1000000000 / δ ^ 3 := by
      have hle : Module.finrank K V.V₂ ≤ Module.finrank K J0.V₂ := Submodule.finrank_mono hVV₂
      exact (Nat.cast_le.mpr hle).trans (hJ0_d2.trans hF_le)
    have hV_d1' : (Module.finrank K V.V₁ : ℝ) ≤ 10000000000000 / δ ^ 4 := by
      have hγ_eq : 128 / γ = 128000000000 / δ ^ 3 := by dsimp only [γ]; field_simp; ring
      have hp3_4 : 1 / δ ^ 3 ≤ 1 / δ ^ 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : δ ^ 4 = δ ^ 3 * δ := by ring
        nlinarith [show (0 : ℝ) ≤ δ ^ 3 by positivity]
      have hpos4 : (0 : ℝ) ≤ (δ ^ 4)⁻¹ := by positivity
      rw [hγ_eq] at hV_d1
      simp only [div_eq_mul_inv, one_mul] at hp3_4 hF_le hV_d1 ⊢
      linarith
    refine ⟨V, hVcl, hVf1, hVf2, hV_d1', hV_d2,
      fun P hP ↦ Or.inl (hF_in_V P hP),
      fun Q hQ ↦ hF_in_V Q ?_,
      fun P hP hnot ↦ (hnot (hF_in_V P (mem_F_of_mem_F2 (mem_F2_of_mem_FDeg hP)))).elim⟩
    rcases hQ with hsq | hlin
    · exact mem_F_of_mem_F2 (mem_F2_of_mem_FSquare hsq)
    · exact mem_F_of_mem_F2 (mem_F2_of_mem_FLinear hlin)
  · push Not at hm
    have hm128 : 128 ≤ (δ / 10) ^ 3 * (F.card : ℝ) := by
      have h1 : (δ / 10) ^ 3 * (F.card : ℝ) = 1000000 * ((δ / 1000) ^ 3 * (F.card : ℝ)) := by ring
      linarith
    obtain ⟨V1, hV1f1, hV1f2, hV1_d1, hV1_d2, hV1_sq⟩ := control_FSquare hcfg hm128
    obtain ⟨Ulin, hUlin_le, hUlin_f, hUlin_d, hUlin_id⟩ := flinear_subset_ideal_linear hcfg
    obtain ⟨V4, -, hV4f1, hV4f2, hV4_d1, hV4_d2, hV4_deg⟩ := control_FDeg hcfg hm
    let J5 : GradedPair σ K := (V1.addLinear hUlin_le).sup V4
    have : Module.Finite K V1.V₁ := hV1f1
    have : Module.Finite K V1.V₂ := hV1f2
    have : Module.Finite K Ulin := hUlin_f
    have : Module.Finite K V4.V₁ := hV4f1
    have : Module.Finite K V4.V₂ := hV4f2
    have : Module.Finite K J5.V₁ := by
      change Module.Finite K ↥((V1.V₁ ⊔ Ulin) ⊔ V4.V₁); infer_instance
    have : Module.Finite K J5.V₂ := by
      change Module.Finite K ↥(V1.V₂ ⊔ V4.V₂); infer_instance
    have hJ5_d1 : (Module.finrank K J5.V₁ : ℝ) ≤
        (Module.finrank K V1.V₁ : ℝ) + (Module.finrank K Ulin : ℝ) +
          (Module.finrank K V4.V₁ : ℝ) := by
      have h1 := Submodule.finrank_add_le_finrank_add_finrank (V1.V₁ ⊔ Ulin) V4.V₁
      have h2 := Submodule.finrank_add_le_finrank_add_finrank V1.V₁ Ulin
      have h3 : Module.finrank K J5.V₁ ≤
          Module.finrank K V1.V₁ + Module.finrank K Ulin + Module.finrank K V4.V₁ := by
        change Module.finrank K ↥((V1.V₁ ⊔ Ulin) ⊔ V4.V₁) ≤ _
        omega
      exact_mod_cast h3
    have hJ5_d2 : (Module.finrank K J5.V₂ : ℝ) ≤
        (Module.finrank K V1.V₂ : ℝ) + (Module.finrank K V4.V₂ : ℝ) := by
      have h1 := Submodule.finrank_add_le_finrank_add_finrank V1.V₂ V4.V₂
      exact_mod_cast h1
    obtain ⟨V5, hV5cl, hV5f1, hV5f2, hJ5_alg, hJ5_id, hV5_V2_le, -, hV5_d1⟩ :=
      ideal_cleanup F J5 (r := 17) le_rfl hγ0 hγ1
    have : Module.Finite K V5.V₁ := hV5f1
    have : Module.Finite K V5.V₂ := hV5f2
    have hV1_le_J5 : V1.subalgebra ≤ J5.subalgebra :=
      GradedPair.subalgebra_mono (le_sup_left.trans le_sup_left) le_sup_left
    have hV4_le_J5 : V4.subalgebra ≤ J5.subalgebra :=
      GradedPair.subalgebra_mono le_sup_right le_sup_right
    have hUlin_le_J5id : Ideal.span (Ulin : Set (MvPolynomial σ K)) ≤ J5.ideal :=
      Ideal.span_mono fun x hx ↦
        Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right hx))
    have hV5_sq : ∀ Q ∈ FSquare F ε, Q ∈ V5.subalgebra :=
      fun Q hQ ↦ hJ5_alg (hV1_le_J5 (hV1_sq Q hQ))
    have hV5_Flin_id : ∀ Q ∈ FLinear F ε, Q ∈ V5.ideal :=
      fun Q hQ ↦ hJ5_id (hUlin_le_J5id (hUlin_id Q hQ))
    have hV5_lin_deg : ∀ Q, (Q ∈ FLinear F ε ∨ Q ∈ FDeg F ε) → Q ∈ F2Univ V5 F := by
      intro Q hQ
      rcases hQ with hlin | hdeg
      · have hQF2 : Q ∈ F2 F := mem_F2_of_mem_FLinear hlin
        refine Finset.mem_filter.mpr ⟨hQF2, ?_⟩
        by_cases hQW : Q ∈ V5.subalgebra
        · exact Or.inl hQW
        · right
          have hcl20 : IsCleanSpace 17 (δ / 20) F V5 :=
            isCleanSpace_mono_eps hV5cl hγ_le_20 (by linarith)
          exact (flinear_univariate_structure hcfg hcl20 hV5_Flin_id hlin hQW).choose_spec
            |>.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
      · have hQF2 : Q ∈ F2 F := mem_F2_of_mem_FDeg hdeg
        refine Finset.mem_filter.mpr ⟨hQF2, ?_⟩
        rcases hV4_deg V5 hV5cl (hV4_le_J5.trans hJ5_alg) Q hdeg with hQW | ⟨huniv, -⟩
        · exact Or.inl hQW
        · exact Or.inr huniv
    obtain ⟨V, hVcl, hVf1, hVf2, hV5_alg, hV5_id, -, hV_F2, hV_d2, hV_d1⟩ :=
      control_FSpan hcfg hV5cl hV5_sq hV5_lin_deg
    have hV5_d2_le : (Module.finrank K V5.V₂ : ℝ) ≤
        (Module.finrank K V1.V₂ : ℝ) + (Module.finrank K V4.V₂ : ℝ) :=
      (Nat.cast_le.mpr (Submodule.finrank_mono hV5_V2_le)).trans hJ5_d2
    have hV_dims := reduction_to_basic_arith hδ0 hδ1 hV1_d1 hV1_d2 hUlin_d hV4_d1 hV4_d2
      hV5_d2_le (by linarith) hV_d2 hV_d1
    have hV_univ : ∀ P ∈ F, P ∈ V.subalgebra ∨ IsUnivariateOver V P := by
      intro P hPF
      rcases (isDeltaRadSG2Config_iff.mp hcfg).2.2.2.1 P hPF with h1 | h2
      · exact mem_subalgebra_or_isUnivariateOver_of_mem_linearForms V h1
      · exact (Finset.mem_filter.mp (hV_F2 P (Finset.mem_filter.mpr ⟨hPF, h2⟩))).2
    have hV_Flin_alg : ∀ Q ∈ FLinear F ε, Q ∈ V.subalgebra := by
      intro Q hQ
      have hcl30 : IsCleanSpace 17 (δ / 30) F V :=
        isCleanSpace_mono_eps hVcl hγ_le_30 (by linarith)
      exact V.adjoin_V₁_le_subalgebra
        (control_FLinear hcfg hcl30 (fun P hP ↦ hV5_id (hV5_Flin_id P hP)) hV_univ Q hQ)
    refine ⟨V, hVcl, hVf1, hVf2, hV_dims.1, hV_dims.2, hV_univ, ?_, ?_⟩
    · intro Q hQ
      rcases hQ with hsq | hlin
      · exact hV5_alg (hV5_sq Q hsq)
      · exact hV_Flin_alg Q hlin
    · intro P hP hP_not zP hzP
      rcases hV4_deg V hVcl ((hV4_le_J5.trans hJ5_alg).trans hV5_alg) P hP with hPV | ⟨-, htri⟩
      · exact (hP_not hPV).elim
      · exact htri zP hzP

end ReductionToBasic

section BasicSGConfig

/-- Abstract pigeonhole step for Cases 1, 3, and 4 of `basic_sg_configuration`:
given `Good ⊆ F'` with `2 * λ * m < Good.card` and a pairing `Rof : Good → F'` such that `zP` lies
in `span {z A, z (Rof A)}` and any collision `Rof A₁ = Rof A₂` (`A₁ ≠ A₂`) puts `zP` in
`span {z A₁, z A₂}`, any puncture set `ΓF` of size `≤ λ * m` leaves a spanning pair in `F' \ ΓF`. -/
theorem lcc_pigeonhole {K E α : Type*} [Field K] [AddCommGroup E] [Module K E]
    {F' Good ΓF : Finset α} {z : α → E} {zP : E} {Rof : α → α} {lam m : ℝ}
    (hGood_sub : Good ⊆ F') (hΓ_le : (ΓF.card : ℝ) ≤ lam * m)
    (hGood_gt : 2 * lam * m < (Good.card : ℝ))
    (hRof_mem : ∀ A ∈ Good, Rof A ∈ F')
    (hRof_span : ∀ A ∈ Good, zP ∈ Submodule.span K ({z A, z (Rof A)} : Set E))
    (hRof_coll : ∀ A₁ ∈ Good, ∀ A₂ ∈ Good, A₁ ≠ A₂ → Rof A₁ = Rof A₂ →
      zP ∈ Submodule.span K ({z A₁, z A₂} : Set E)) :
    ∃ A ∈ F', A ∉ ΓF ∧ ∃ B ∈ F', B ∉ ΓF ∧ zP ∈ Submodule.span K ({z A, z B} : Set E) := by
  classical
  let Good₁ := Good \ ΓF
  have hGood₁_gt : (ΓF.card : ℝ) < (Good₁.card : ℝ) := by
    have h1 : Good.card ≤ Good₁.card + ΓF.card := by
      have hsub : Good ⊆ Good₁ ∪ ΓF := fun x hx ↦ by
        by_cases h : x ∈ ΓF
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h1r : (Good.card : ℝ) ≤ (Good₁.card : ℝ) + (ΓF.card : ℝ) := by exact_mod_cast h1
    linarith
  by_cases hinj : Set.InjOn Rof (Good₁ : Set α)
  · have himg_card : (Good₁.image Rof).card = Good₁.card := Finset.card_image_of_injOn hinj
    have hnot_sub : ¬ Good₁.image Rof ⊆ ΓF := fun hsub ↦ by
      have hle : (Good₁.image Rof).card ≤ ΓF.card := Finset.card_le_card hsub
      have hler : (Good₁.card : ℝ) ≤ (ΓF.card : ℝ) := by rw [← himg_card]; exact_mod_cast hle
      linarith
    obtain ⟨B, hBimg, hBnot⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨A, hAG₁, rfl⟩ := Finset.mem_image.mp hBimg
    have hAG := (Finset.mem_sdiff.mp hAG₁).1
    exact ⟨A, hGood_sub hAG, (Finset.mem_sdiff.mp hAG₁).2,
      Rof A, hRof_mem A hAG, hBnot, hRof_span A hAG⟩
  · simp only [Set.InjOn, Finset.mem_coe, not_forall] at hinj
    obtain ⟨A₁, hA₁, A₂, hA₂, heq, hne⟩ := hinj
    exact ⟨A₁, hGood_sub (Finset.mem_sdiff.mp hA₁).1, (Finset.mem_sdiff.mp hA₁).2,
      A₂, hGood_sub (Finset.mem_sdiff.mp hA₂).1, (Finset.mem_sdiff.mp hA₂).2,
      hRof_coll A₁ (Finset.mem_sdiff.mp hA₁).1 A₂ (Finset.mem_sdiff.mp hA₂).1 hne heq⟩

/-- Core algebraic helper for `basic_sg_configuration`: if `V` is `17`-robust, `W ≤ S_1` has
dimension `≤ 8`, and `P ∈ (F \ K[V])` is univariate over `V` with `relLinQuot V P = K ∙ z_P`
(`z_P ∈ S_1 \ V_1`) and `P ∈ (V.addLinear hW).subalgebra`, then `z_P ∈ V.V₁ ⊔ W`. -/
theorem zForm_mem_sup_of_mem_addLinear_subalgebra {σ K : Type*} [Field K]
    {V : GradedPair σ K} (hrob : IsRobustSpace 17 V)
    {W : Submodule K (MvPolynomial σ K)} (hW : W ≤ linearForms σ K)
    [Module.Finite K W] (hWdim : Module.finrank K W ≤ 8)
    {P zP : MvPolynomial σ K} (hP_deg : P ∈ linearForms σ K ∨ P ∈ quadForms σ K)
    (hP_not : P ∉ V.subalgebra) (hP_univ : IsUnivariateOver V P)
    (hzP : zP ∈ linearForms σ K) (hzP_span : relLinQuot V P = K ∙ V.toLinearQuot hzP)
    (hP_aug : P ∈ (V.addLinear hW).subalgebra) :
    zP ∈ V.V₁ ⊔ W := by
  have hVW_rob : IsRobustSpace 9 (V.addLinear hW) :=
    (IsRobustSpace.addLinear hrob hW).mono (by omega)
  rcases hP_deg with hP1 | hP2
  · have hPVW : P ∈ V.V₁ ⊔ W := (mem_subalgebra_linearForms_iff (V.addLinear hW) hP1).mp hP_aug
    have hP_in_span : V.toLinearQuot hP1 ∈ K ∙ V.toLinearQuot hzP := by
      rw [← hzP_span, relLinQuot_of_mem_linearForms V hP1]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hP_in_span
    have hc0 : c ≠ 0 := by
      rintro rfl; rw [zero_smul] at hc
      exact hP_not (V.V₁_le_subalgebra ((V.toLinearQuot_eq_zero_iff hP1).mp hc.symm))
    have hdiff_lin : P - c • zP ∈ linearForms σ K :=
      Submodule.sub_mem _ hP1 (Submodule.smul_mem _ c hzP)
    have hdiff_V : P - c • zP ∈ V.V₁ := by
      rw [← V.toLinearQuot_eq_zero_iff hdiff_lin]
      change V.mkLinearQuot (⟨P, hP1⟩ - c • ⟨zP, hzP⟩) = 0
      rw [map_sub, map_smul]; exact sub_eq_zero.mpr hc.symm
    have hz_eq : zP = c⁻¹ • (P - (P - c • zP)) := by
      have h1 : P - (P - c • zP) = c • zP := by abel
      rw [h1, inv_smul_smul₀ hc0]
    rw [hz_eq]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hPVW (Submodule.mem_sup_left hdiff_V))
  · obtain ⟨Q₀, hQ₀_alg, hQ₀q, α, v, hvV, hP_eq, -, -⟩ :=
      (univariate_quad_decomp (by omega) hrob hP2 hP_univ).2 hzP hzP_span
    have hzw_alg : zP * (α • zP + v) ∈ (V.addLinear hW).subalgebra := by
      have heq : zP * (α • zP + v) = P - Q₀ := by linear_combination -hP_eq
      rw [heq]; exact Subalgebra.sub_mem _ hP_aug (V.subalgebra_le_addLinear hW hQ₀_alg)
    have hzv_lin : α • zP + v ∈ linearForms σ K :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ hzP) (V.hV₁ hvV)
    have hzw_q : zP * (α • zP + v) ∈ quadForms σ K := mul_mem_quadForms hzP hzv_lin
    have hzw_ne : zP * (α • zP + v) ≠ 0 := by
      intro h0; rw [h0, add_zero] at hP_eq; exact hP_not (hP_eq ▸ hQ₀_alg)
    have hzw_rk1 : quadRank (zP * (α • zP + v)) = 1 :=
      (quadRank_eq_one_iff hzw_q).mpr ⟨hzw_ne, zP, hzP, _, hzv_lin, rfl⟩
    have hzw_adj : zP * (α • zP + v) ∈ Algebra.adjoin K ((V.V₁ ⊔ W : Submodule K _) : Set _) :=
      lowRank_quad_in_robust_subalgebra hVW_rob hzw_q hzw_alg (by omega)
    have hdec : IsQuadDecomp (zP * (α • zP + v)) 1 ![zP] ![α • zP + v] :=
      ⟨fun i ↦ by fin_cases i; exact hzP, fun i ↦ by fin_cases i; exact hzv_lin, by simp⟩
    exact linSpaceOld_le_of_mem_adjoin (sup_le V.hV₁ hW) hzw_adj
      (minimal_repr_span_eq_linSpaceOld_of_eq hdec hzw_rk1 ▸ Submodule.subset_span (Or.inl ⟨0,
        rfl⟩))

/-- Lifting `zP ∈ V.V₁ ⊔ span {zA, zB}` into `LinearQuot V`:
`V.toLinearQuot hzP ∈ span {V.toLinearQuot hzA, V.toLinearQuot hzB}`. -/
theorem toLinearQuot_mem_span_pair_of_mem_sup {σ K : Type*} [Field K]
    (V : GradedPair σ K) {zP zA zB : MvPolynomial σ K}
    (hzP : zP ∈ linearForms σ K) (hzA : zA ∈ linearForms σ K) (hzB : zB ∈ linearForms σ K)
    (hmem : zP ∈ V.V₁ ⊔ Submodule.span K ({zA, zB} : Set (MvPolynomial σ K))) :
    V.toLinearQuot hzP ∈
      Submodule.span K ({V.toLinearQuot hzA, V.toLinearQuot hzB} : Set (LinearQuot V)) := by
  rcases Submodule.mem_sup.mp hmem with ⟨v, hvV, w, hw, hvw⟩
  obtain ⟨c₁, c₂, hcw⟩ := Submodule.mem_span_pair.mp hw
  have h' : (⟨zP, hzP⟩ : linearForms σ K) =
      ⟨v, V.hV₁ hvV⟩ + c₁ • ⟨zA, hzA⟩ + c₂ • ⟨zB, hzB⟩ := by
    apply Subtype.ext
    change zP = v + c₁ • zA + c₂ • zB
    rw [← hvw, ← hcw]; abel
  have hv0 : V.mkLinearQuot ⟨v, V.hV₁ hvV⟩ = 0 := (V.toLinearQuot_eq_zero_iff (V.hV₁ hvV)).mpr hvV
  change V.mkLinearQuot ⟨zP, hzP⟩ ∈ _
  rw [h', map_add, map_add, map_smul, map_smul, hv0, zero_add]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

/-- Helper: if `A ∈ F \ V.subalgebra` is univariate over `V` and lies in
`(V.addLinear hW).subalgebra` for `W ≤ S_1`, then `A ∈ cleanBadSet V hW F`. -/
theorem mem_cleanBadSet_of_univ_mem_addLinear {σ K : Type*} [Field K]
    {V : GradedPair σ K} {W : Submodule K (MvPolynomial σ K)} (hW : W ≤ linearForms σ K)
    {F : Finset (MvPolynomial σ K)} {A : MvPolynomial σ K}
    (hAF : A ∈ F) (hA_deg : A ∈ linearForms σ K ∨ A ∈ quadForms σ K)
    (hA_univ : IsUnivariateOver V A) (hA_aug : A ∈ (V.addLinear hW).subalgebra) :
    A ∈ cleanBadSet V hW F := by
  rw [mem_cleanBadSet_iff_finrank_lt V hW hAF hA_deg]
  have hdimV : Module.finrank K (relLinQuot V A) = 1 := (isUnivariateOver_iff.mp hA_univ).2
  have hdimW : Module.finrank K (relLinQuot (V.addLinear hW) A) = 0 := by
    rcases hA_deg with h1 | h2
    · have hAV : A ∈ (V.addLinear hW).V₁ :=
        (mem_subalgebra_linearForms_iff (V.addLinear hW) h1).mp hA_aug
      rw [relLinQuot_of_mem_linearForms (V.addLinear hW) h1,
        (V.addLinear hW).toLinearQuot_eq_zero_iff h1 |>.mpr hAV,
        Submodule.span_zero_singleton, finrank_bot]
    · have hd0 : quadDist (V.addLinear hW) A = 0 :=
        (quadDist_eq_zero_iff (V.addLinear hW) h2).mpr hA_aug
      rw [relLinQuot_of_quadDist_eq_zero (V.addLinear hW) h2 hd0, finrank_bot]
  omega

/-- Helper: if `A ∈ F \ V.subalgebra` has `zForm A ∈ V.V₁ ⊔ K ∙ zP`, then
`A ∈ (V.addLinear (K ∙ zP)).subalgebra` (hence `A ∈ cleanBadSet V _ F`). -/
theorem mem_addLinear_span_of_zForm_mem {σ K : Type*} [Field K]
    {V : GradedPair σ K} {A zA zP : MvPolynomial σ K}
    {hzA : zA ∈ linearForms σ K} (hzP : zP ∈ linearForms σ K)
    (hA_in_zA : A ∈ (V.addLinear ((Submodule.span_singleton_le_iff_mem zA _).mpr hzA)).subalgebra)
    (hzA_mem : zA ∈ V.V₁ ⊔ (K ∙ zP)) :
    A ∈ (V.addLinear ((Submodule.span_singleton_le_iff_mem zP _).mpr hzP)).subalgebra := by
  have hle : V.V₁ ⊔ (K ∙ zA) ≤ V.V₁ ⊔ (K ∙ zP) :=
    sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hzA_mem)
  exact GradedPair.subalgebra_mono (V := V.addLinear _) (W := V.addLinear _) hle le_rfl hA_in_zA

/-- Helper: for any `A, B ∈ F \ V.subalgebra` with `A ∈ (V + zA)` and `B ∈ (V + zB)`, both lie in
`(V + span {zA, zB}).subalgebra`. -/
theorem mem_addLinear_pair_of_mem_addLinear_single {σ K : Type*} [Field K]
    {V : GradedPair σ K} {A zA zB : MvPolynomial σ K}
    (hzA : zA ∈ linearForms σ K) (hzB : zB ∈ linearForms σ K)
    (hA : A ∈ (V.addLinear ((Submodule.span_singleton_le_iff_mem zA _).mpr hzA)).subalgebra) :
    A ∈ (V.addLinear (by rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption :
      Submodule.span K ({zA, zB} : Set (MvPolynomial σ K)) ≤ linearForms σ K)).subalgebra := by
  have hle : V.V₁ ⊔ (K ∙ zA) ≤ V.V₁ ⊔ Submodule.span K ({zA, zB} : Set (MvPolynomial σ K)) :=
    sup_le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (Submodule.subset_span (Set.mem_insert _ _))) V.V₁
  exact GradedPair.subalgebra_mono (V := V.addLinear _) (W := V.addLinear _) hle le_rfl hA

/-- Helper: Case 1 (`P ∈ FSpan F (δ / 10)`) of `basic_sg_configuration`. -/
theorem lcc_case_fspan {σ K : Type*} [Field K]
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
    {P : MvPolynomial σ K} (hPF : P ∈ F) (hP : P ∈ FSpan F (δ / 10)) (hP_not : P ∉ V.subalgebra)
    {ΓF : Finset (MvPolynomial σ K)}
    (hΓ : (ΓF.card : ℝ) ≤ (δ / 1000) ^ 3 / 4 * (F.card : ℝ)) :
    ∃ (A : MvPolynomial σ K) (hAF : A ∈ F) (hAnot : A ∉ V.subalgebra), A ∉ ΓF ∧
      ∃ (B : MvPolynomial σ K) (hBF : B ∈ F) (hBnot : B ∉ V.subalgebra), B ∉ ΓF ∧
        V.toLinearQuot (hzForm_lin P hPF hP_not) ∈
          Submodule.span K ({V.toLinearQuot (hzForm_lin A hAF hAnot),
            V.toLinearQuot (hzForm_lin B hBF hBnot)} : Set (LinearQuot V)) := by
  classical
  set γ := (δ / 1000) ^ 3
  set lam := γ / 4
  have hδ0 : 0 < δ := (isDeltaRadSG2Config_iff.mp hcfg).1
  have hδ1 : δ ≤ 1 := (isDeltaRadSG2Config_iff.mp hcfg).2.1
  have hrob : IsRobustSpace 17 V := (isCleanSpace_iff.mp hcl).2.2.2.1
  have hPF2 : P ∈ F2 F := (Finset.mem_filter.mp hP).1
  have hPF : P ∈ F := (Finset.mem_filter.mp hPF2).1
  have hFne : F.Nonempty := ⟨P, hPF⟩
  have hP_univ : IsUnivariateOver V P := (huniv P hPF).resolve_left hP_not
  have hzP_lin := hzForm_lin P hPF hP_not
  let Zspan : Submodule K (MvPolynomial σ K) := K ∙ zForm P
  have hZspan_lin : Zspan ≤ linearForms σ K := by
    rw [Submodule.span_le, Set.singleton_subset_iff]; exact hzP_lin
  have hZspan_dim : Module.finrank K Zspan ≤ 8 := by
    have h1 := finrank_span_le_card (R := K) ({zForm P} : Set (MvPolynomial σ K))
    have h2 : (({zForm P} : Set (MvPolynomial σ K)).toFinset).card ≤ 1 := by simp
    exact (h1.trans h2).trans (by omega)
  have hbad_lt : ((cleanBadSet V hZspan_lin F).card : ℝ) < γ * (F.card : ℝ) :=
    hcl.card_cleanBadSet_lt hFne hZspan_lin hZspan_dim
  -- Choose a third form `Rof A ∈ F2 F` for each `A ∈ FSpanRel F P`.
  let Rof : MvPolynomial σ K → MvPolynomial σ K := fun A ↦
    if hA : A ∈ FSpanRel F P then
      (exists_third_in_span_of_mem_FSpanRel hcfg hPF2 hA).choose
    else 0
  have hRof_spec : ∀ A (hA : A ∈ FSpanRel F P),
      Rof A ∈ F2 F ∧ Rof A ≠ P ∧ Rof A ≠ A ∧
      Rof A ∈ Submodule.span K ({P, A} : Set (MvPolynomial σ K)) ∧
      P ∈ Submodule.span K ({A, Rof A} : Set (MvPolynomial σ K)) := by
    intro A hA
    have h := (exists_third_in_span_of_mem_FSpanRel hcfg hPF2 hA).choose_spec
    set R := (exists_third_in_span_of_mem_FSpanRel hcfg hPF2 hA).choose
    have hR_eq : Rof A = R := by simp only [Rof, R, hA, ↓reduceDIte]
    rw [hR_eq]
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ?_⟩
    obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp h.2.2.2
    have hAF : A ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp hA).1).1).1
    have hRF : R ∈ F := (Finset.mem_filter.mp h.1).1
    have hc₁0 : c₁ ≠ 0 := by
      rintro rfl; rw [zero_smul, zero_add] at hc
      have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hAF hRF h.2.2.1.symm
      exact (linearIndependent_pair_iff_not_proportional
        ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 A hAF).ne_zero).mp hind c₂ hc.symm
    have hP_eq : P = (-c₁⁻¹ * c₂) • A + c₁⁻¹ • R := by
      have h1 : c₁ • P = R - c₂ • A := by rw [← hc]; abel
      calc
        P = c₁⁻¹ • (c₁ • P) := (inv_smul_smul₀ hc₁0 P).symm
        _ = c₁⁻¹ • (R - c₂ • A) := by rw [h1]
        _ = (-c₁⁻¹ * c₂) • A + c₁⁻¹ • R := by
          rw [smul_sub, smul_smul]; simp [sub_eq_add_neg, add_comm]
    have hmem : (-c₁⁻¹ * c₂) • A + c₁⁻¹ • R ∈ Submodule.span K ({A, R} : Set (MvPolynomial σ K)) :=
      Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    rwa [← hP_eq] at hmem
  have hcoll_P : ∀ A₁ ∈ FSpanRel F P, ∀ A₂ ∈ FSpanRel F P, A₁ ≠ A₂ → Rof A₁ = Rof A₂ →
      P ∈ Submodule.span K ({A₁, A₂} : Set (MvPolynomial σ K)) := by
    intro A₁ hA₁ A₂ hA₂ hne heq
    obtain ⟨c₁, d₁, hc₁⟩ := Submodule.mem_span_pair.mp (hRof_spec A₁ hA₁).2.2.2.1
    obtain ⟨c₂, d₂, hc₂⟩ := Submodule.mem_span_pair.mp (hRof_spec A₂ hA₂).2.2.2.1
    have hAF₁ : A₁ ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp hA₁).1).1).1
    have hAF₂ : A₂ ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp hA₂).1).1).1
    have hd₁0 : d₁ ≠ 0 := by
      rintro rfl; rw [zero_smul, add_zero] at hc₁
      have hRF := (Finset.mem_filter.mp (hRof_spec A₁ hA₁).1).1
      have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hPF hRF
        (hRof_spec A₁ hA₁).2.1.symm
      exact (linearIndependent_pair_iff_not_proportional
        ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 P hPF).ne_zero).mp hind c₁ hc₁.symm
    have hcd : c₁ ≠ c₂ := by
      intro hceq
      have h1 : d₁ • A₁ = d₂ • A₂ := by
        have h2 : c₁ • P + d₁ • A₁ = c₂ • P + d₂ • A₂ := by rw [hc₁, heq, hc₂]
        rw [hceq] at h2; exact add_left_cancel h2
      have hA₁_eq : A₁ = (d₁⁻¹ * d₂) • A₂ := by
        calc
          A₁ = d₁⁻¹ • (d₁ • A₁) := (inv_smul_smul₀ hd₁0 A₁).symm
          _ = (d₁⁻¹ * d₂) • A₂ := by rw [h1, smul_smul]
      have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hAF₂ hAF₁ hne.symm
      exact (linearIndependent_pair_iff_not_proportional
        ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 A₂ hAF₂).ne_zero).mp hind _ hA₁_eq
    have hcsub : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hcd
    have hP_eq : P = (-(c₁ - c₂)⁻¹ * d₁) • A₁ + ((c₁ - c₂)⁻¹ * d₂) • A₂ := by
      have h1 : (c₁ - c₂) • P = d₂ • A₂ - d₁ • A₁ := by
        have h2 : c₁ • P + d₁ • A₁ = c₂ • P + d₂ • A₂ := by rw [hc₁, heq, hc₂]
        rw [sub_smul]
        apply eq_sub_of_add_eq
        have h3 : c₁ • P - c₂ • P + d₁ • A₁ = (c₁ • P + d₁ • A₁) - c₂ • P := by abel
        rw [h3, h2]; abel
      calc
        P = (c₁ - c₂)⁻¹ • ((c₁ - c₂) • P) := (inv_smul_smul₀ hcsub P).symm
        _ = (c₁ - c₂)⁻¹ • (d₂ • A₂ - d₁ • A₁) := by rw [h1]
        _ = (-(c₁ - c₂)⁻¹ * d₁) • A₁ + ((c₁ - c₂)⁻¹ * d₂) • A₂ := by
          rw [smul_sub, smul_smul, smul_smul]; simp [sub_eq_add_neg, add_comm]
    rw [hP_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  let Bad₁ := (FSpanRel F P).filter fun A ↦ A ∈ V.subalgebra
  let Bad₂ := (FSpanRel F P).filter fun A ↦ A ∉ V.subalgebra ∧ zForm A ∈ V.V₁ ⊔ Zspan
  have hBad₁_le : (Bad₁.card : ℝ) < γ * (F.card : ℝ) := by
    have hinj : Set.InjOn Rof (Bad₁ : Set (MvPolynomial σ K)) := by
      intro A₁ hA₁ A₂ hA₂ heq
      by_contra hne
      have hPsp := hcoll_P A₁ (Finset.mem_filter.mp hA₁).1 A₂ (Finset.mem_filter.mp hA₂).1 hne heq
      obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp hPsp
      exact hP_not (hc ▸ Subalgebra.add_mem _
        (Subalgebra.smul_mem _ (Finset.mem_filter.mp hA₁).2 _)
        (Subalgebra.smul_mem _ (Finset.mem_filter.mp hA₂).2 _))
    have hsub : Bad₁.image Rof ⊆ cleanBadSet V hZspan_lin F := by
      intro B hBimg
      obtain ⟨A, hAB₁, rfl⟩ := Finset.mem_image.mp hBimg
      have hAsp := (Finset.mem_filter.mp hAB₁).1
      have hAV := (Finset.mem_filter.mp hAB₁).2
      have hRs := hRof_spec A hAsp
      have hRF : Rof A ∈ F := (Finset.mem_filter.mp hRs.1).1
      have hRnot : Rof A ∉ V.subalgebra := fun hRV ↦ by
        obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp hRs.2.2.2.2
        exact hP_not (hc ▸ Subalgebra.add_mem _ (Subalgebra.smul_mem _ hAV _)
          (Subalgebra.smul_mem _ hRV _))
      have hRaug : Rof A ∈ (V.addLinear hZspan_lin).subalgebra := by
        obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp hRs.2.2.2.1
        rw [← hc]
        exact Subalgebra.add_mem _ (Subalgebra.smul_mem _ (hzForm_aug P hPF hP_not) _)
          (Subalgebra.smul_mem _ (V.subalgebra_le_addLinear hZspan_lin hAV) _)
      exact mem_cleanBadSet_of_univ_mem_addLinear hZspan_lin hRF
        ((isDeltaRadSG2Config_iff.mp hcfg).2.2.2.1 _ hRF)
        ((huniv _ hRF).resolve_left hRnot) hRaug
    have hle : Bad₁.card ≤ (cleanBadSet V hZspan_lin F).card := by
      rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
    exact lt_of_le_of_lt (Nat.cast_le.mpr hle) hbad_lt
  have hBad₂_le : (Bad₂.card : ℝ) < γ * (F.card : ℝ) := by
    have hsub : Bad₂ ⊆ cleanBadSet V hZspan_lin F := by
      intro A hAB₂
      have hAsp := (Finset.mem_filter.mp hAB₂).1
      have hAF : A ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hAsp).1).1).1
      have hAnot := (Finset.mem_filter.mp hAB₂).2.1
      have hzA_in := (Finset.mem_filter.mp hAB₂).2.2
      exact mem_cleanBadSet_of_univ_mem_addLinear hZspan_lin hAF
        ((isDeltaRadSG2Config_iff.mp hcfg).2.2.2.1 A hAF)
        ((huniv A hAF).resolve_left hAnot)
        (mem_addLinear_span_of_zForm_mem (hzA := hzForm_lin A hAF hAnot) hzP_lin
          (hzForm_aug A hAF hAnot) hzA_in)
    exact lt_of_le_of_lt (Nat.cast_le.mpr (Finset.card_le_card hsub)) hbad_lt
  let F' := F.filter (· ∉ V.subalgebra)
  let Good := FSpanRel F P \ (Bad₁ ∪ Bad₂)
  have hGood_sub : Good ⊆ F' := fun A hA ↦ by
    have hAsp := (Finset.mem_sdiff.mp hA).1
    have hnot := (Finset.mem_sdiff.mp hA).2
    have hAF : A ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp hAsp).1).1).1
    have hAnot : A ∉ V.subalgebra := fun hAV ↦
      hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hAsp, hAV⟩))
    exact Finset.mem_filter.mpr ⟨hAF, hAnot⟩
  have hGood_gt : 2 * lam * (F.card : ℝ) < (Good.card : ℝ) := by
    have hrel_ge : (δ / 10) * (F.card : ℝ) ≤ ((FSpanRel F P).card : ℝ) :=
      (Finset.mem_filter.mp hP).2
    have hsub : FSpanRel F P ⊆ Good ∪ (Bad₁ ∪ Bad₂) := fun x hx ↦ by
      by_cases h : x ∈ Bad₁ ∪ Bad₂
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
    have hcard : (FSpanRel F P).card ≤ Good.card + Bad₁.card + Bad₂.card := by
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le Bad₁ Bad₂
      omega
    have hcard_r : ((FSpanRel F P).card : ℝ) ≤
      (Good.card : ℝ) + (Bad₁.card : ℝ) + (Bad₂.card : ℝ) :=
      by exact_mod_cast hcard
    have hmargin : 2 * lam + 2 * γ < δ / 10 := by
      dsimp only [lam, γ]
      have hδ3 : δ ^ 3 ≤ δ := by have := pow_le_one₀ (n := 2) hδ0.le hδ1; nlinarith
      have h1 : (δ / 1000) ^ 3 = δ ^ 3 / 1000000000 := by ring
      linarith
    have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFne.card_pos
    nlinarith
  let zMap : MvPolynomial σ K → LinearQuot V := fun Q ↦
    if h : Q ∈ F ∧ Q ∉ V.subalgebra then V.toLinearQuot (hzForm_lin Q h.1 h.2) else 0
  have hpair_span : ∀ B₁ ∈ F', ∀ B₂ ∈ F',
      P ∈ Submodule.span K ({B₁, B₂} : Set (MvPolynomial σ K)) →
      zMap P ∈ Submodule.span K ({zMap B₁, zMap B₂} : Set (LinearQuot V)) := by
    intro B₁ hB₁ B₂ hB₂ hPsp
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
    have hP_aug : P ∈ (V.addLinear hW12_lin).subalgebra := by
      obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp hPsp
      rw [← hc]
      exact Subalgebra.add_mem _ (Subalgebra.smul_mem _ hB1_aug _) (Subalgebra.smul_mem _ hB2_aug _)
    have hzP_mem := zForm_mem_sup_of_mem_addLinear_subalgebra hrob hW12_lin hW12_dim
      ((isDeltaRadSG2Config_iff.mp hcfg).2.2.2.1 P hPF) hP_not hP_univ hzP_lin
      (hzForm_span P hPF hP_not) hP_aug
    have hq := toLinearQuot_mem_span_pair_of_mem_sup V hzP_lin
      (hzForm_lin B₁ h1F h1n) (hzForm_lin B₂ h2F h2n) hzP_mem
    simpa only [zMap, hPF, hP_not, h1F, h1n, h2F, h2n, not_false_eq_true, and_self,
      ↓reduceDIte] using hq
  have hRof_mem : ∀ A ∈ Good, Rof A ∈ F' := by
    intro A hA
    have hAsp := (Finset.mem_sdiff.mp hA).1
    have hnot := (Finset.mem_sdiff.mp hA).2
    have hAF := (Finset.mem_filter.mp (hGood_sub hA)).1
    have hAnot := (Finset.mem_filter.mp (hGood_sub hA)).2
    have hRs := hRof_spec A hAsp
    have hRF := (Finset.mem_filter.mp hRs.1).1
    refine Finset.mem_filter.mpr ⟨hRF, fun hRV ↦ hnot (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hAsp, hAnot, ?_⟩))⟩
    obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp hRs.2.2.2.1
    have hc₂0 : c₂ ≠ 0 := by
      rintro rfl; rw [zero_smul, add_zero] at hc
      have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hPF hRF hRs.2.1.symm
      exact (linearIndependent_pair_iff_not_proportional
        ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 P hPF).ne_zero).mp hind c₁ hc.symm
    have hA_aug : A ∈ (V.addLinear hZspan_lin).subalgebra := by
      have hA_eq : A = c₂⁻¹ • (Rof A - c₁ • P) := by
        have h1 : c₂ • A = Rof A - c₁ • P := by rw [← hc]; abel
        rw [← h1, inv_smul_smul₀ hc₂0]
      rw [hA_eq]
      exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _
        (V.subalgebra_le_addLinear hZspan_lin hRV)
        (Subalgebra.smul_mem _ (hzForm_aug P hPF hP_not) _)) _
    exact zForm_mem_sup_of_mem_addLinear_subalgebra hrob hZspan_lin hZspan_dim
      ((isDeltaRadSG2Config_iff.mp hcfg).2.2.2.1 A hAF) hAnot ((huniv A hAF).resolve_left hAnot)
      (hzForm_lin A hAF hAnot) (hzForm_span A hAF hAnot) hA_aug
  obtain ⟨A, hA, hAnotΓ, B, hB, hBnotΓ, hsp⟩ := lcc_pigeonhole (z := zMap) (zP := zMap P)
    hGood_sub hΓ hGood_gt hRof_mem
    (fun A hAG ↦ hpair_span A (hGood_sub hAG) (Rof A) (hRof_mem A hAG)
      (hRof_spec A (Finset.mem_sdiff.mp hAG).1).2.2.2.2)
    (fun A₁ hA₁ A₂ hA₂ hne heq ↦ hpair_span A₁ (hGood_sub hA₁) A₂ (hGood_sub hA₂)
      (hcoll_P A₁ (Finset.mem_sdiff.mp hA₁).1 A₂ (Finset.mem_sdiff.mp hA₂).1 hne heq))
  have hAF := (Finset.mem_filter.mp hA).1
  have hAnot := (Finset.mem_filter.mp hA).2
  have hBF := (Finset.mem_filter.mp hB).1
  have hBnot := (Finset.mem_filter.mp hB).2
  refine ⟨A, hAF, hAnot, hAnotΓ, B, hBF, hBnot, hBnotΓ, ?_⟩
  simpa only [zMap, hPF, hP_not, hAF, hAnot, hBF, hBnot, not_false_eq_true, and_self,
    ↓reduceDIte] using hsp

/-- Helper: Case 3 (`ℓ ∈ F₁ \ V.subalgebra`, `≥ (δ / 4) * F.card` linear SG neighbors) of
`basic_sg_configuration`. -/
theorem lcc_case_linear_linear {σ K : Type*} [Field K]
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
    (hcard_ge : (δ / 4) * (F.card : ℝ) ≤ ((F1Rel F ℓ).card : ℝ))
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
  -- Choose witness `Rof g ∈ F \ {ℓ, g}` in `Ideal.span {ℓ, g}` for each `g ∈ F1Rel F ℓ`.
  have hex_R : ∀ g ∈ F1Rel F ℓ, ∃ H ∈ F, H ≠ ℓ ∧ H ≠ g ∧
      H ∈ Ideal.span ({ℓ, g} : Set (MvPolynomial σ K)) := by
    intro g hg
    have hg_lin : g ∈ linearForms σ K := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
    obtain ⟨-, H, hHF, hHℓ, hHg, hHrad⟩ := (Finset.mem_filter.mp hg).2
    rw [(isPrime_span_pair_linearForms hℓ_lin hg_lin).isRadical.radical] at hHrad
    exact ⟨H, hHF, hHℓ, hHg, hHrad⟩
  let Rof : MvPolynomial σ K → MvPolynomial σ K := fun g ↦
    if hg : g ∈ F1Rel F ℓ then (hex_R g hg).choose else 0
  have hRof_spec : ∀ g (hg : g ∈ F1Rel F ℓ),
      Rof g ∈ F ∧ Rof g ≠ ℓ ∧ Rof g ≠ g ∧
      Rof g ∈ Ideal.span ({ℓ, g} : Set (MvPolynomial σ K)) := by
    intro g hg
    have h := (hex_R g hg).choose_spec
    simpa only [Rof, hg, ↓reduceDIte] using h
  -- Partition `BadQuad := {g ∈ F1Rel F ℓ | Rof g ∈ quadForms}` into `g ∉ V.V₁` (`< γ m`) and
  -- `g ∈ V.V₁` (`≤ 2 * |cleanBadSet| < 2 γ m`, since `φ_ℓ (Rof g)` has at most 2 linear factors).
  let BadQuad := (F1Rel F ℓ).filter fun g ↦ Rof g ∈ quadForms σ K
  let BadQuad₁ := BadQuad.filter fun g ↦ g ∉ V.V₁
  let BadQuad₂ := BadQuad.filter fun g ↦ g ∈ V.V₁
  have hquad_lin_mem : ∀ g ∈ BadQuad,
      Rof g ∉ V.subalgebra ∧ Rof g ∈ cleanBadSet V hZspan_lin F ∧ g ∈ V.V₁ ⊔ Zspan := by
    intro g hgBQ
    have hgRel := (Finset.mem_filter.mp hgBQ).1
    have hHq := (Finset.mem_filter.mp hgBQ).2
    have hg_lin : g ∈ linearForms σ K := (Finset.mem_filter.mp (Finset.mem_filter.mp hgRel).1).2
    obtain ⟨hHF, -, -, hHid⟩ := hRof_spec g hgRel
    have hHirr : Irreducible (Rof g) := (isDeltaRadSG2Config_iff.mp hcfg).2.2.1 _ hHF
    -- Write `Rof g = ℓ * a + g * b` with `a, b ∈ S_1`, so `quadRank (Rof g) = 2` and
    -- `ℓ, g ∈ linSpaceOld (Rof g)`.
    obtain ⟨r₁, r₂, hr⟩ := Ideal.mem_span_pair.mp hHid
    have hcomp := congrArg (homogeneousComponent 2) hr
    have hℓ_hom : ℓ.IsHomogeneous 1 := hℓ_lin
    have hg_hom : g.IsHomogeneous 1 := hg_lin
    have hH_hom : (Rof g).IsHomogeneous 2 := hHq
    rw [map_add, hℓ_hom.homogeneousComponent_mul_right r₁ 2,
      hg_hom.homogeneousComponent_mul_right r₂ 2, homogeneousComponent_eq_self hH_hom] at hcomp
    simp only [show 1 ≤ 2 by omega, ↓reduceIte] at hcomp
    let a := homogeneousComponent 1 r₁
    let b := homogeneousComponent 1 r₂
    have ha : a ∈ linearForms σ K := homogeneousComponent_isHomogeneous 1 r₁
    have hb : b ∈ linearForms σ K := homogeneousComponent_isHomogeneous 1 r₂
    have hdec : IsQuadDecomp (Rof g) 2 ![ℓ, g] ![a, b] :=
      ⟨fun i ↦ by fin_cases i <;> assumption, fun i ↦ by fin_cases i <;> assumption, by
        rw [Fin.sum_univ_two]; simpa [mul_comm] using hcomp.symm⟩
    have hrk2 : quadRank (Rof g) = 2 :=
      le_antisymm (quadRank_le_of_repr hdec) (two_le_quadRank_of_irreducible hHq hHirr)
    have hsp := minimal_repr_span_eq_linSpaceOld_of_eq hdec hrk2
    have hℓ_old : ℓ ∈ linSpaceOld (Rof g) := hsp ▸ Submodule.subset_span (Or.inl ⟨0, rfl⟩)
    have hg_old : g ∈ linSpaceOld (Rof g) := hsp ▸ Submodule.subset_span (Or.inl ⟨1, rfl⟩)
    have hHnot : Rof g ∉ V.subalgebra := fun hHV ↦ hℓ_notV (linSpaceOld_le_of_mem_adjoin V.hV₁
      (lowRank_quad_in_robust_subalgebra hrob hHq hHV (by omega)) hℓ_old)
    have hHuniv : IsUnivariateOver V (Rof g) := (huniv _ hHF).resolve_left hHnot
    have hzH_lin := hzForm_lin _ hHF hHnot
    have hH_aug_z := hzForm_aug _ hHF hHnot
    have hH_in_sup : linSpaceOld (Rof g) ≤ V.V₁ ⊔ (K ∙ zForm (Rof g)) := by
      have hzH_span_le : K ∙ zForm (Rof g) ≤ linearForms σ K := by
        rw [Submodule.span_le, Set.singleton_subset_iff]; exact hzH_lin
      have hVz_rob : IsRobustSpace 16 (V.addLinear hzH_span_le) :=
        (IsRobustSpace.addLinear hrob hzH_span_le).mono (by
          have h1 := finrank_span_le_card (R := K) ({zForm (Rof g)} : Set (MvPolynomial σ K))
          have h2 : (({zForm (Rof g)} : Set (MvPolynomial σ K)).toFinset).card ≤ 1 := by simp
          omega)
      exact linSpaceOld_le_of_mem_adjoin (sup_le V.hV₁ hzH_span_le)
        (lowRank_quad_in_robust_subalgebra hVz_rob hHq hH_aug_z (by omega))
    have hℓ_in : ℓ ∈ V.V₁ ⊔ (K ∙ zForm (Rof g)) := hH_in_sup hℓ_old
    have hg_in : g ∈ V.V₁ ⊔ (K ∙ zForm (Rof g)) := hH_in_sup hg_old
    -- Since `ℓ ∉ V.V₁`, `V.V₁ ⊔ K ∙ zForm (Rof g) = V.V₁ ⊔ K ∙ ℓ`.
    rcases Submodule.mem_sup.mp hℓ_in with ⟨v₀, hv₀, u₀, hu₀, hvu⟩
    obtain ⟨c₀, rfl⟩ := Submodule.mem_span_singleton.mp hu₀
    have hc₀0 : c₀ ≠ 0 := by rintro rfl; rw [zero_smul, add_zero] at hvu; exact hℓ_notV (hvu ▸ hv₀)
    have hzH_in_Z : zForm (Rof g) ∈ V.V₁ ⊔ Zspan := by
      have heq : zForm (Rof g) = c₀⁻¹ • (ℓ - v₀) := by
        have h1 : c₀ • zForm (Rof g) = ℓ - v₀ := by rw [← hvu]; abel
        rw [← h1, inv_smul_smul₀ hc₀0]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self ℓ))
          (Submodule.mem_sup_left hv₀))
    have hHbad : Rof g ∈ cleanBadSet V hZspan_lin F :=
      mem_cleanBadSet_of_univ_mem_addLinear hZspan_lin hHF (Or.inr hHq) hHuniv
        (mem_addLinear_span_of_zForm_mem (hzA := hzH_lin) hℓ_lin hH_aug_z hzH_in_Z)
    have hg_Z : g ∈ V.V₁ ⊔ Zspan :=
      (sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hzH_in_Z)) hg_in
    exact ⟨hHnot, hHbad, hg_Z⟩
  have hBQ₁_lt : (BadQuad₁.card : ℝ) < γ * (F.card : ℝ) := by
    have hsub : BadQuad₁ ⊆ cleanBadSet V hZspan_lin F := by
      intro g hg
      have hgBQ := (Finset.mem_filter.mp hg).1
      have hgRel := (Finset.mem_filter.mp hgBQ).1
      have hgF : g ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp hgRel).1).1
      have hg_lin : g ∈ linearForms σ K := (Finset.mem_filter.mp (Finset.mem_filter.mp hgRel).1).2
      have hg_notV := (Finset.mem_filter.mp hg).2
      have hg_notA : g ∉ V.subalgebra :=
        fun h ↦ hg_notV ((mem_subalgebra_linearForms_iff V hg_lin).mp h)
      exact mem_cleanBadSet_of_univ_mem_addLinear hZspan_lin hgF (Or.inl hg_lin)
        ((huniv g hgF).resolve_left hg_notA)
        ((V.addLinear hZspan_lin).V₁_le_subalgebra (hquad_lin_mem g hgBQ).2.2)
    exact lt_of_le_of_lt (Nat.cast_le.mpr (Finset.card_le_card hsub)) hbad_lt
  have hBQ₂_lt : (BadQuad₂.card : ℝ) < 2 * γ * (F.card : ℝ) := by
    obtain ⟨φ, hφℓ, -, hφ_lin, -, -, hφ_ker⟩ := exists_modLinearEnd hℓ_lin
    -- For every `H ∈ BadQuad₂.image Rof`, the fiber `{g ∈ BadQuad₂ | Rof g = H}` has card `≤ 2`.
    have hfiber_le : ∀ H ∈ BadQuad₂.image Rof, (BadQuad₂.filter fun g ↦ Rof g = H).card ≤ 2 := by
      intro H hHimg
      by_contra! hgt2
      obtain ⟨g₁, hg₁, g₂, hg₂, g₃, hg₃, h12, h13, h23⟩ :=
        Finset.two_lt_card.mp hgt2
      have hspec : ∀ g ∈ BadQuad₂.filter fun g ↦ Rof g = H,
          g ∈ F1 F ∧ g ∈ V.V₁ ∧ g ∈ linearForms σ K ∧ φ g ≠ 0 ∧ Prime (φ g) ∧ φ g ∣ φ H := by
        intro g hg
        have hgBQ₂ := (Finset.mem_filter.mp hg).1
        have hRg : Rof g = H := (Finset.mem_filter.mp hg).2
        have hgBQ := (Finset.mem_filter.mp hgBQ₂).1
        have hgV := (Finset.mem_filter.mp hgBQ₂).2
        have hgRel := (Finset.mem_filter.mp hgBQ).1
        have hgF1 := (Finset.mem_filter.mp hgRel).1
        have hgF := (Finset.mem_filter.mp hgF1).1
        have hg_lin := (Finset.mem_filter.mp hgF1).2
        have hφg0 : φ g ≠ 0 := by
          intro h0
          have hg_id : g ∈ Ideal.span ({ℓ} : Set (MvPolynomial σ K)) := (hφ_ker g).mpr h0
          exact (isDeltaRadSG2Config_iff.mp hcfg).2.2.2.2.1 g hgF ℓ hℓF
            (Finset.mem_filter.mp hgRel).2.1 hg_id
        have hpg : Prime (φ g) := UniqueFactorizationMonoid.irreducible_iff_prime.mp
          (irreducible_of_mem_linearForms (hφ_lin g hg_lin).1 hφg0)
        have hdvd : φ g ∣ φ H := by
          obtain ⟨r₁, r₂, hr⟩ := Ideal.mem_span_pair.mp (hRof_spec g hgRel).2.2.2
          rw [← hRg]
          refine ⟨φ r₂, ?_⟩
          have h := congrArg φ hr
          rw [map_add, map_mul, map_mul, hφℓ, mul_zero, zero_add] at h
          exact h.symm.trans (mul_comm _ _)
        exact ⟨hgF1, hgV, hg_lin, hφg0, hpg, hdvd⟩
      have hs1 := hspec g₁ hg₁
      have hs2 := hspec g₂ hg₂
      have hs3 := hspec g₃ hg₃
      -- `φ H = φ g₁ * φ b₁` where `b₁ ∈ linearForms`, so `φ g₂` and `φ g₃` divide `φ g₁` or `φ b₁`.
      have hg₁Rel := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg₁).1).1).1
      have hHq : H ∈ quadForms σ K :=
        (Finset.mem_filter.mp hg₁).2 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp hg₁).1).1).2
      obtain ⟨r₁, r₂, hr⟩ := Ideal.mem_span_pair.mp (hRof_spec g₁ hg₁Rel).2.2.2
      have hcomp := congrArg (homogeneousComponent 2) hr
      have hℓ_hom : ℓ.IsHomogeneous 1 := hℓ_lin
      have hg₁_hom : g₁.IsHomogeneous 1 := hs1.2.2.1
      have hH_hom : (Rof g₁).IsHomogeneous 2 := (Finset.mem_filter.mp hg₁).2.symm ▸ hHq
      rw [map_add, hℓ_hom.homogeneousComponent_mul_right r₁ 2,
        hg₁_hom.homogeneousComponent_mul_right r₂ 2, homogeneousComponent_eq_self hH_hom] at hcomp
      simp only [show 1 ≤ 2 by omega, ↓reduceIte] at hcomp
      let b₁ := homogeneousComponent 1 r₂
      have hb₁ : b₁ ∈ linearForms σ K := homogeneousComponent_isHomogeneous 1 r₂
      have hφH_eq : φ H = φ g₁ * φ b₁ := by
        have h1 := congrArg φ hcomp
        rw [(Finset.mem_filter.mp hg₁).2, map_add, map_mul, map_mul, hφℓ, mul_zero, zero_add] at h1
        exact h1.symm.trans (mul_comm _ _)
      have hnot_dvd : ∀ {u v : MvPolynomial σ K}, u ∈ F1 F → v ∈ F1 F → u ∈ V.V₁ → v ∈ V.V₁ →
          u ≠ v → ¬ φ u ∣ φ v := by
        intro u v huF1 hvF1 huV hvV huv hd
        have hu_lin := (Finset.mem_filter.mp huF1).2
        have hv_lin := (Finset.mem_filter.mp hvF1).2
        have hφu0 : φ u ≠ 0 := by
          intro h0
          have hu_id : u ∈ Ideal.span ({ℓ} : Set (MvPolynomial σ K)) := (hφ_ker u).mpr h0
          exact hℓ_notV (by
            obtain ⟨c, hc⟩ := (mem_ideal_span_subspace_iff_mem
              (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact hℓ_lin) hu_lin).mp
              (by rwa [ideal_span_coe_submodule_eq]) |> Submodule.mem_span_singleton.mp
            have hc0 : c ≠ 0 := by
              rintro rfl; rw [zero_smul] at hc
              exact ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 u
                (Finset.mem_filter.mp huF1).1).ne_zero
                hc.symm
            have hℓ_eq : ℓ = c⁻¹ • u := by rw [← hc, inv_smul_smul₀ hc0]
            exact hℓ_eq ▸ V.V₁.smul_mem _ huV)
        obtain ⟨t, ht⟩ := exists_smul_eq_of_dvd_linearForms
          (hφ_lin u hu_lin).1 (hφ_lin v hv_lin).1 hφu0 hd
        have hdiff_ker : v - t • u ∈ Ideal.span ({ℓ} : Set (MvPolynomial σ K)) := by
          rw [hφ_ker, map_sub, map_smul, ht, sub_self]
        have hdiff_lin := Submodule.sub_mem _ hv_lin (Submodule.smul_mem _ t hu_lin)
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
          ((mem_ideal_span_subspace_iff_mem
            (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact hℓ_lin) hdiff_lin).mp
            (by rwa [ideal_span_coe_submodule_eq]))
        have hc0 : c = 0 := by
          by_contra hne0
          have hℓ_eq : ℓ = c⁻¹ • (v - t • u) := by rw [← hc, inv_smul_smul₀ hne0]
          exact hℓ_notV (hℓ_eq ▸ V.V₁.smul_mem _ (V.V₁.sub_mem hvV (V.V₁.smul_mem _ huV)))
        rw [hc0, zero_smul] at hc
        have hvu : v = t • u := sub_eq_zero.mp hc.symm
        have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg
          (Finset.mem_filter.mp huF1).1 (Finset.mem_filter.mp hvF1).1 huv
        exact (linearIndependent_pair_iff_not_proportional
          ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 u (Finset.mem_filter.mp huF1).1).ne_zero).mp
          hind t hvu
      have h2_b₁ : φ g₂ ∣ φ b₁ :=
        (hs2.2.2.2.2.1.dvd_or_dvd (hφH_eq ▸ hs2.2.2.2.2.2)).resolve_left
          (hnot_dvd hs2.1 hs1.1 hs2.2.1 hs1.2.1 h12.symm)
      have h3_b₁ : φ g₃ ∣ φ b₁ :=
        (hs3.2.2.2.2.1.dvd_or_dvd (hφH_eq ▸ hs3.2.2.2.2.2)).resolve_left
          (hnot_dvd hs3.1 hs1.1 hs3.2.1 hs1.2.1 h13.symm)
      obtain ⟨t₂, ht₂⟩ := exists_smul_eq_of_dvd_linearForms
        (hφ_lin g₂ hs2.2.2.1).1 (hφ_lin b₁ hb₁).1 hs2.2.2.2.1 h2_b₁
      obtain ⟨t₃, ht₃⟩ := exists_smul_eq_of_dvd_linearForms
        (hφ_lin g₃ hs3.2.2.1).1 (hφ_lin b₁ hb₁).1 hs3.2.2.2.1 h3_b₁
      have hφb₁0 : φ b₁ ≠ 0 := by
        intro h0
        have hH_id : H ∈ Ideal.span ({ℓ} : Set (MvPolynomial σ K)) := by
          rw [hφ_ker, hφH_eq, h0, mul_zero]
        have hHF := (hRof_spec g₁ hg₁Rel).1
        rw [(Finset.mem_filter.mp hg₁).2] at hHF
        exact (isDeltaRadSG2Config_iff.mp hcfg).2.2.2.2.1 H hHF ℓ hℓF
          ((Finset.mem_filter.mp hg₁).2 ▸ (hRof_spec g₁ hg₁Rel).2.1) hH_id
      have ht₂0 : t₂ ≠ 0 := fun h0 ↦ hφb₁0 (by rw [ht₂, h0, zero_smul])
      exact hnot_dvd hs3.1 hs2.1 hs3.2.1 hs2.2.1 h23.symm
        ⟨C (t₂⁻¹ * t₃), by
          rw [mul_comm, ← MvPolynomial.smul_eq_C_mul]
          calc
            φ g₂ = t₂⁻¹ • (t₂ • φ g₂) := (inv_smul_smul₀ ht₂0 _).symm
            _ = t₂⁻¹ • (t₃ • φ g₃) := by rw [← ht₂, ht₃]
            _ = (t₂⁻¹ * t₃) • φ g₃ := smul_smul _ _ _⟩
    have hcard_le : BadQuad₂.card ≤ 2 * (BadQuad₂.image Rof).card := by
      have heq : BadQuad₂ = (BadQuad₂.image Rof).biUnion fun H ↦ BadQuad₂.filter (Rof · = H) := by
        ext g; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨Rof g, ⟨g, h, rfl⟩, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
      conv_lhs => rw [heq]
      calc
        ((BadQuad₂.image Rof).biUnion fun H ↦ BadQuad₂.filter (Rof · = H)).card
            ≤ ∑ H ∈ BadQuad₂.image Rof, (BadQuad₂.filter fun g ↦ Rof g = H).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _H ∈ BadQuad₂.image Rof, 2 := Finset.sum_le_sum hfiber_le
        _ = 2 * (BadQuad₂.image Rof).card := by simp [mul_comm]
    have himg_sub : BadQuad₂.image Rof ⊆ cleanBadSet V hZspan_lin F := by
      intro H hHimg
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hHimg
      exact (hquad_lin_mem g (Finset.mem_filter.mp hg).1).2.1
    have hle : BadQuad₂.card ≤ 2 * (cleanBadSet V hZspan_lin F).card :=
      hcard_le.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card himg_sub))
    have hler : (BadQuad₂.card : ℝ) ≤ 2 * ((cleanBadSet V hZspan_lin F).card : ℝ) := by
      exact_mod_cast hle
    linarith
  -- Remaining `Slin := F1Rel F ℓ \ BadQuad` have `Rof g ∈ F1 F` and `Rof g ∈ span {ℓ, g}`.
  let Slin := F1Rel F ℓ \ BadQuad
  have hSlin_spec : ∀ g ∈ Slin,
      Rof g ∈ F1 F ∧ Rof g ≠ ℓ ∧ Rof g ≠ g ∧
      Rof g ∈ Submodule.span K ({ℓ, g} : Set (MvPolynomial σ K)) ∧
      ℓ ∈ Submodule.span K ({g, Rof g} : Set (MvPolynomial σ K)) := by
    intro g hg
    have hgRel := (Finset.mem_sdiff.mp hg).1
    have hnotQ : Rof g ∉ quadForms σ K :=
      fun hq ↦ (Finset.mem_sdiff.mp hg).2 (Finset.mem_filter.mpr ⟨hgRel, hq⟩)
    obtain ⟨hHF, hHℓ, hHg, hHid⟩ := hRof_spec g hgRel
    have hHlin : Rof g ∈ linearForms σ K :=
      ((isDeltaRadSG2Config_iff.mp hcfg).2.2.2.1 _ hHF).resolve_right hnotQ
    have hg_lin : g ∈ linearForms σ K := (Finset.mem_filter.mp (Finset.mem_filter.mp hgRel).1).2
    have hgF : g ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp hgRel).1).1
    have hHsp := (mem_ideal_span_pair_iff_mem_span hℓ_lin hg_lin hHlin).mp hHid
    refine ⟨Finset.mem_filter.mpr ⟨hHF, hHlin⟩, hHℓ, hHg, hHsp, ?_⟩
    obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp hHsp
    have hc₁0 : c₁ ≠ 0 := by
      rintro rfl; rw [zero_smul, zero_add] at hc
      have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hgF hHF hHg.symm
      exact (linearIndependent_pair_iff_not_proportional
        ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 g hgF).ne_zero).mp hind c₂ hc.symm
    have hℓ_eq : ℓ = (-c₁⁻¹ * c₂) • g + c₁⁻¹ • Rof g := by
      have h1 : c₁ • ℓ = Rof g - c₂ • g := by rw [← hc]; abel
      calc
        ℓ = c₁⁻¹ • (c₁ • ℓ) := (inv_smul_smul₀ hc₁0 ℓ).symm
        _ = c₁⁻¹ • (Rof g - c₂ • g) := by rw [h1]
        _ = (-c₁⁻¹ * c₂) • g + c₁⁻¹ • Rof g := by
          rw [smul_sub, smul_smul]; simp [sub_eq_add_neg, add_comm]
    rw [hℓ_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hcoll_ℓ : ∀ g₁ ∈ Slin, ∀ g₂ ∈ Slin, g₁ ≠ g₂ → Rof g₁ = Rof g₂ →
      ℓ ∈ Submodule.span K ({g₁, g₂} : Set (MvPolynomial σ K)) := by
    intro g₁ hg₁ g₂ hg₂ hne heq
    obtain ⟨c₁, d₁, hc₁⟩ := Submodule.mem_span_pair.mp (hSlin_spec g₁ hg₁).2.2.2.1
    obtain ⟨c₂, d₂, hc₂⟩ := Submodule.mem_span_pair.mp (hSlin_spec g₂ hg₂).2.2.2.1
    have hg₁F : g₁ ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp
      (Finset.mem_sdiff.mp hg₁).1).1).1
    have hg₂F : g₂ ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp
      (Finset.mem_sdiff.mp hg₂).1).1).1
    have hd₁0 : d₁ ≠ 0 := by
      rintro rfl; rw [zero_smul, add_zero] at hc₁
      have hRF := (Finset.mem_filter.mp (hSlin_spec g₁ hg₁).1).1
      have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hℓF hRF
        (hSlin_spec g₁ hg₁).2.1.symm
      exact (linearIndependent_pair_iff_not_proportional
        ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 ℓ hℓF).ne_zero).mp hind c₁ hc₁.symm
    have hcd : c₁ ≠ c₂ := by
      intro hceq
      have h1 : d₁ • g₁ = d₂ • g₂ := by
        have h2 : c₁ • ℓ + d₁ • g₁ = c₂ • ℓ + d₂ • g₂ := by rw [hc₁, heq, hc₂]
        rw [hceq] at h2; exact add_left_cancel h2
      have hA₁_eq : g₁ = (d₁⁻¹ * d₂) • g₂ := by
        calc
          g₁ = d₁⁻¹ • (d₁ • g₁) := (inv_smul_smul₀ hd₁0 g₁).symm
          _ = (d₁⁻¹ * d₂) • g₂ := by rw [h1, smul_smul]
      have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hg₂F hg₁F hne.symm
      exact (linearIndependent_pair_iff_not_proportional
        ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 g₂ hg₂F).ne_zero).mp hind _ hA₁_eq
    have hcsub : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hcd
    have hℓ_eq : ℓ = (-(c₁ - c₂)⁻¹ * d₁) • g₁ + ((c₁ - c₂)⁻¹ * d₂) • g₂ := by
      have h1 : (c₁ - c₂) • ℓ = d₂ • g₂ - d₁ • g₁ := by
        have h2 : c₁ • ℓ + d₁ • g₁ = c₂ • ℓ + d₂ • g₂ := by rw [hc₁, heq, hc₂]
        rw [sub_smul]
        apply eq_sub_of_add_eq
        have h3 : c₁ • ℓ - c₂ • ℓ + d₁ • g₁ = (c₁ • ℓ + d₁ • g₁) - c₂ • ℓ := by abel
        rw [h3, h2]; abel
      calc
        ℓ = (c₁ - c₂)⁻¹ • ((c₁ - c₂) • ℓ) := (inv_smul_smul₀ hcsub ℓ).symm
        _ = (c₁ - c₂)⁻¹ • (d₂ • g₂ - d₁ • g₁) := by rw [h1]
        _ = (-(c₁ - c₂)⁻¹ * d₁) • g₁ + ((c₁ - c₂)⁻¹ * d₂) • g₂ := by
          rw [smul_sub, smul_smul, smul_smul]; simp [sub_eq_add_neg, add_comm]
    rw [hℓ_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  let BadV₁ := Slin.filter fun g ↦ g ∈ V.V₁
  let BadCol := Slin.filter fun g ↦ g ∉ V.V₁ ∧ g ∈ V.V₁ ⊔ Zspan
  have hBadV₁_lt : (BadV₁.card : ℝ) < γ * (F.card : ℝ) := by
    have hinj : Set.InjOn Rof (BadV₁ : Set (MvPolynomial σ K)) := by
      intro g₁ hg₁ g₂ hg₂ heq
      by_contra hne
      obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp
        (hcoll_ℓ g₁ (Finset.mem_filter.mp hg₁).1 g₂ (Finset.mem_filter.mp hg₂).1 hne heq)
      exact hℓ_notV (hc ▸ V.V₁.add_mem (V.V₁.smul_mem _ (Finset.mem_filter.mp hg₁).2)
        (V.V₁.smul_mem _ (Finset.mem_filter.mp hg₂).2))
    have hsub : BadV₁.image Rof ⊆ cleanBadSet V hZspan_lin F := by
      intro H hHimg
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hHimg
      have hgS := (Finset.mem_filter.mp hg).1
      have hgV := (Finset.mem_filter.mp hg).2
      have hs := hSlin_spec g hgS
      have hHF := (Finset.mem_filter.mp hs.1).1
      have hHlin := (Finset.mem_filter.mp hs.1).2
      have hHnot : Rof g ∉ V.subalgebra := fun hHV ↦ by
        have hHV₁ := (mem_subalgebra_linearForms_iff V hHlin).mp hHV
        obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp hs.2.2.2.2
        exact hℓ_notV (hc ▸ V.V₁.add_mem (V.V₁.smul_mem _ hgV) (V.V₁.smul_mem _ hHV₁))
      have hHaug : Rof g ∈ (V.addLinear hZspan_lin).subalgebra := by
        obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp hs.2.2.2.1
        rw [← hc]
        exact (V.addLinear hZspan_lin).V₁_le_subalgebra
          (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_sup_right
            (Submodule.mem_span_singleton_self ℓ)))
            (Submodule.smul_mem _ _ (Submodule.mem_sup_left hgV)))
      exact mem_cleanBadSet_of_univ_mem_addLinear hZspan_lin hHF (Or.inl hHlin)
        ((huniv _ hHF).resolve_left hHnot) hHaug
    have hle : BadV₁.card ≤ (cleanBadSet V hZspan_lin F).card := by
      rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
    exact lt_of_le_of_lt (Nat.cast_le.mpr hle) hbad_lt
  have hBadCol_lt : (BadCol.card : ℝ) < γ * (F.card : ℝ) := by
    have hsub : BadCol ⊆ cleanBadSet V hZspan_lin F := by
      intro g hg
      have hgS := (Finset.mem_filter.mp hg).1
      have hgF1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hgS).1).1
      have hgF := (Finset.mem_filter.mp hgF1).1
      have hg_lin := (Finset.mem_filter.mp hgF1).2
      have hg_notV := (Finset.mem_filter.mp hg).2.1
      have hg_notA : g ∉ V.subalgebra :=
        fun h ↦ hg_notV ((mem_subalgebra_linearForms_iff V hg_lin).mp h)
      exact mem_cleanBadSet_of_univ_mem_addLinear hZspan_lin hgF (Or.inl hg_lin)
        ((huniv g hgF).resolve_left hg_notA)
        ((V.addLinear hZspan_lin).V₁_le_subalgebra (Finset.mem_filter.mp hg).2.2)
    exact lt_of_le_of_lt (Nat.cast_le.mpr (Finset.card_le_card hsub)) hbad_lt
  let F' := F.filter (· ∉ V.subalgebra)
  let Good := Slin \ (BadV₁ ∪ BadCol)
  have hGood_sub : Good ⊆ F' := fun g hg ↦ by
    have hgS := (Finset.mem_sdiff.mp hg).1
    have hnot := (Finset.mem_sdiff.mp hg).2
    have hgF1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hgS).1).1
    have hgF := (Finset.mem_filter.mp hgF1).1
    have hg_lin := (Finset.mem_filter.mp hgF1).2
    have hg_notA : g ∉ V.subalgebra := fun h ↦ hnot (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨hgS, (mem_subalgebra_linearForms_iff V hg_lin).mp h⟩))
    exact Finset.mem_filter.mpr ⟨hgF, hg_notA⟩
  have hGood_gt : 2 * lam * (F.card : ℝ) < (Good.card : ℝ) := by
    have hBQ_card : BadQuad.card = BadQuad₁.card + BadQuad₂.card := by
      have h := card_filter_add_card_filter_not BadQuad (· ∈ V.V₁)
      dsimp only [BadQuad₁, BadQuad₂]; omega
    have hSlin_card : Slin.card + BadQuad.card = (F1Rel F ℓ).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hsub : Slin ⊆ Good ∪ (BadV₁ ∪ BadCol) := fun x hx ↦ by
      by_cases h : x ∈ BadV₁ ∪ BadCol
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
    have hcard : (F1Rel F ℓ).card ≤
        Good.card + BadV₁.card + BadCol.card + BadQuad₁.card + BadQuad₂.card := by
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le BadV₁ BadCol
      omega
    have hcard_r : ((F1Rel F ℓ).card : ℝ) ≤
        (Good.card : ℝ) + (BadV₁.card : ℝ) + (BadCol.card : ℝ) +
          (BadQuad₁.card : ℝ) + (BadQuad₂.card : ℝ) := by exact_mod_cast hcard
    have hmargin : 2 * lam + 5 * γ < δ / 4 := by
      dsimp only [lam, γ]
      have hδ3 : δ ^ 3 ≤ δ := by have := pow_le_one₀ (n := 2) hδ0.le hδ1; nlinarith
      have h1 : (δ / 1000) ^ 3 = δ ^ 3 / 1000000000 := by ring
      linarith
    have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFne.card_pos
    nlinarith
  let zMap : MvPolynomial σ K → LinearQuot V := fun Q ↦
    if h : Q ∈ F ∧ Q ∉ V.subalgebra then V.toLinearQuot (hzForm_lin Q h.1 h.2) else 0
  have hRof_mem : ∀ g ∈ Good, Rof g ∈ F' := by
    intro g hg
    have hgS := (Finset.mem_sdiff.mp hg).1
    have hnot := (Finset.mem_sdiff.mp hg).2
    have hs := hSlin_spec g hgS
    have hHF := (Finset.mem_filter.mp hs.1).1
    have hHlin := (Finset.mem_filter.mp hs.1).2
    have hgF1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hgS).1).1
    have hg_notV : g ∉ V.V₁ :=
      fun h ↦ hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hgS, h⟩))
    refine Finset.mem_filter.mpr ⟨hHF, fun hHV ↦ hnot (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hgS, hg_notV, ?_⟩))⟩
    have hHV₁ := (mem_subalgebra_linearForms_iff V hHlin).mp hHV
    obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp hs.2.2.2.1
    have hc₂0 : c₂ ≠ 0 := by
      rintro rfl; rw [zero_smul, add_zero] at hc
      have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hℓF hHF hs.2.1.symm
      exact (linearIndependent_pair_iff_not_proportional
        ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 ℓ hℓF).ne_zero).mp hind c₁ hc.symm
    have hg_eq : g = c₂⁻¹ • (Rof g - c₁ • ℓ) := by
      have h1 : c₂ • g = Rof g - c₁ • ℓ := by rw [← hc]; abel
      rw [← h1, inv_smul_smul₀ hc₂0]
    rw [hg_eq]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_left hHV₁)
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self ℓ))))
  have hpair_span : ∀ B₁ ∈ F', ∀ B₂ ∈ F',
      ℓ ∈ Submodule.span K ({B₁, B₂} : Set (MvPolynomial σ K)) →
      zMap ℓ ∈ Submodule.span K ({zMap B₁, zMap B₂} : Set (LinearQuot V)) := by
    intro B₁ hB₁ B₂ hB₂ hℓsp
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
    have hℓ_aug : ℓ ∈ (V.addLinear hW12_lin).subalgebra := by
      obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp hℓsp
      rw [← hc]
      exact Subalgebra.add_mem _ (Subalgebra.smul_mem _ hB1_aug _) (Subalgebra.smul_mem _ hB2_aug _)
    have hzℓ_mem := zForm_mem_sup_of_mem_addLinear_subalgebra hrob hW12_lin hW12_dim
      (Or.inl hℓ_lin) hℓ_not hℓ_univ (hzForm_lin ℓ hℓF hℓ_not)
      (hzForm_span ℓ hℓF hℓ_not) hℓ_aug
    have hq := toLinearQuot_mem_span_pair_of_mem_sup V (hzForm_lin ℓ hℓF hℓ_not)
      (hzForm_lin B₁ h1F h1n) (hzForm_lin B₂ h2F h2n) hzℓ_mem
    simpa only [zMap, hℓF, hℓ_not, h1F, h1n, h2F, h2n, not_false_eq_true, and_self,
      ↓reduceDIte] using hq
  obtain ⟨A, hA, hAnotΓ, B, hB, hBnotΓ, hsp⟩ := lcc_pigeonhole (z := zMap) (zP := zMap ℓ)
    hGood_sub hΓ hGood_gt hRof_mem
    (fun g hg ↦ hpair_span g (hGood_sub hg) (Rof g) (hRof_mem g hg)
      (hSlin_spec g (Finset.mem_sdiff.mp hg).1).2.2.2.2)
    (fun g₁ hg₁ g₂ hg₂ hne heq ↦ hpair_span g₁ (hGood_sub hg₁) g₂ (hGood_sub hg₂)
      (hcoll_ℓ g₁ (Finset.mem_sdiff.mp hg₁).1 g₂ (Finset.mem_sdiff.mp hg₂).1 hne heq))
  have hAF := (Finset.mem_filter.mp hA).1
  have hAnot := (Finset.mem_filter.mp hA).2
  have hBF := (Finset.mem_filter.mp hB).1
  have hBnot := (Finset.mem_filter.mp hB).2
  refine ⟨A, hAF, hAnot, hAnotΓ, B, hBF, hBnot, hBnotΓ, ?_⟩
  simpa only [zMap, hℓF, hℓ_not, hAF, hAnot, hBF, hBnot, not_false_eq_true, and_self,
    ↓reduceDIte] using hsp


end BasicSGConfig

end Papers.arxiv_2203_05532

end
