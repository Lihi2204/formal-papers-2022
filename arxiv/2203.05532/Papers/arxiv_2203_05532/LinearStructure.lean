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


public import Papers.arxiv_2203_05532.Partition

import Mathlib.Algebra.Order.Archimedean.Real.Basic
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
# Structure of `F_linear` (`flinear.tex`, §5.2, Part 1)

Formalizes the first three results of Subsection 5.2 (`flinear.tex`) of `arXiv:2203.05532` on
standard Lean axioms (`0` megatheorems):

* **Proposition (`[PS20a, Claim 4.4]`, )**:
  `flinear_subset_ideal_linear` (`∃ V ≤ S_1, FLinear ⊆ (V)` with `dim V ≤ 80 / δ`, proved directly
  via a potential-function argument).
* **Lemma**: `flinear_univariate_structure`.
* **Claim**: `flinear_clean_dependence`.
-/

public section

noncomputable section

universe u v

namespace Papers.arxiv_2203_05532

open MvPolynomial PaperLib Module

section LinearStructureSec

private lemma exists_smul_of_dvd_linearForm {σ K : Type*} [Field K]
    {a b : MvPolynomial σ K} (ha : a ∈ linearForms σ K) (ha0 : a ≠ 0)
    (hb : b ∈ linearForms σ K) (hd : a ∣ b) : ∃ c : K, b = c • a := by
  obtain ⟨q, hq⟩ := hd
  by_cases hb0 : b = 0
  · exact ⟨0, by simp [hb0]⟩
  · have hb_hom : b.IsHomogeneous 1 := hb
    have hdq : q.IsHomogeneous q.totalDegree := (hq ▸ hb_hom).of_mul_right ha0
    set dq := q.totalDegree
    have hsum : 1 + dq = 1 :=
      MvPolynomial.IsHomogeneous.inj_right (hq ▸ ha.mul hdq) hb_hom hb0
    have hqC : q = C (constantCoeff q) :=
      (homogeneousComponent_eq_self ((show dq = 0 by omega) ▸ hdq :
        q.IsHomogeneous 0)).symm.trans (homogeneousComponent_zero q)
    exact ⟨constantCoeff q, by
      rw [hq, hqC, MvPolynomial.constantCoeff_C, mul_comm, ← MvPolynomial.smul_eq_C_mul]⟩

/-- **Proposition (`[PS20a, Claim 4.4]`, , `flinear.tex:3-5`)**:
for every `(δ, 2)`-rad-SG configuration `F` (`ε = δ / 10`), there exists a finite-dimensional
subspace `V ≤ S_1` of dimension at most `80 / δ` such that `FLinear F ε ⊆ Ideal.span V`.
Proved directly on standard Lean axioms (`0` megatheorems) via the potential
`Φ(V) = |F_2 ∩ Ideal.span V| + |F_2 ∩ K[V]| ≤ 2 |F|`. -/
theorem flinear_subset_ideal_linear {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Finite σ]
    {δ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F) :
    ∃ V : Submodule K (MvPolynomial σ K),
      V ≤ linearForms σ K ∧ Module.Finite K V ∧
      (Module.finrank K V : ℝ) ≤ 80 / δ ∧
      ∀ Q ∈ FLinear F (δ / 10), Q ∈ Ideal.span (V : Set (MvPolynomial σ K)) := by
  classical
  set ε := δ / 10
  have hδ0 : 0 < δ := (isDeltaRadSG2Config_iff.mp hcfg).1
  have hε0 : 0 < ε := by positivity
  let Φ : Submodule K (MvPolynomial σ K) → ℕ := fun V ↦
    ((F2 F).filter (· ∈ Ideal.span (V : Set (MvPolynomial σ K)))).card +
    ((F2 F).filter (· ∈ Algebra.adjoin K (V : Set (MvPolynomial σ K)))).card
  have hΦ_le : ∀ V, Φ V ≤ 2 * F.card := fun V ↦ by
    have h1 : ((F2 F).filter (· ∈ Ideal.span (V : Set _))).card ≤ F.card :=
      (Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)
    have h2 : ((F2 F).filter (· ∈ Algebra.adjoin K (V : Set _))).card ≤ F.card :=
      (Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)
    dsimp only [Φ]
    omega
  -- Key step: if `Q ∈ FLinear F ε` and `Q ∉ Ideal.span V`, then `V' = V ⊔ linSpace Q` raises
  -- `Φ` by at least `|FLinearRel F Q| ≥ ε |F|` and `finrank` by at most `4`!
  have hstep : ∀ (V : Submodule K (MvPolynomial σ K)), V ≤ linearForms σ K → Module.Finite K V →
      ∀ Q ∈ FLinear F ε, Q ∉ Ideal.span (V : Set (MvPolynomial σ K)) →
      ∃ V' : Submodule K (MvPolynomial σ K),
        V' ≤ linearForms σ K ∧ Module.Finite K V' ∧
        Module.finrank K V' ≤ Module.finrank K V + 4 ∧
        (Φ V : ℝ) + ε * (F.card : ℝ) ≤ (Φ V' : ℝ) := by
    intro V hV_lin hV_fin Q hQ hQ_not
    have hQF2 : Q ∈ F2 F := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hQ).1).1
    have hQF : Q ∈ F := (Finset.mem_filter.mp hQF2).1
    have hQq : Q ∈ quadForms σ K := (Finset.mem_filter.mp hQF2).2
    have hQirr : Irreducible Q := (isDeltaRadSG2Config_iff.mp hcfg).2.2.1 Q hQF
    have hrel_ge : ε * (F.card : ℝ) ≤ ((FLinearRel F Q).card : ℝ) := (Finset.mem_filter.mp hQ).2
    have hrel_ne : (FLinearRel F Q).Nonempty := by
      have hFpos : 0 < F.card := Finset.card_pos.mpr ⟨Q, hQF⟩
      have hpos : (0 : ℝ) < ((FLinearRel F Q).card : ℝ) :=
        lt_of_lt_of_le (mul_pos hε0 (Nat.cast_pos.mpr hFpos)) hrel_ge
      exact Finset.card_pos.mp (by exact_mod_cast hpos)
    obtain ⟨P₀, hP₀⟩ := hrel_ne
    have hQinfo := quadRank_eq_two_of_mem_FLinearRel hcfg hQF2 hP₀
    have hLQ_lin : linSpace Q ≤ linearForms σ K := hQinfo.2.2.1 ▸ linSpaceOld_le_linearForms hQq
    let V' : Submodule K (MvPolynomial σ K) := V ⊔ linSpace Q
    have : FiniteDimensional K V := hV_fin
    have : FiniteDimensional K (linSpace Q) := hQinfo.2.2.2.2.1
    have hV'_lin : V' ≤ linearForms σ K := sup_le hV_lin hLQ_lin
    have hV'_fin : Module.Finite K V' := inferInstance
    have hV'_dim : Module.finrank K V' ≤ Module.finrank K V + 4 := by
      have h1 := Submodule.finrank_add_le_finrank_add_finrank V (linSpace Q)
      have h2 := hQinfo.2.2.2.2.2
      dsimp only [V']
      omega
    -- Partition `FLinearRel F Q` into `A := {P | P ∉ Ideal.span V}` and `B := {P | P ∈ Ideal.span
    -- V}`.
    let A := (FLinearRel F Q).filter fun P ↦ P ∉ Ideal.span (V : Set (MvPolynomial σ K))
    let B := (FLinearRel F Q).filter fun P ↦ P ∈ Ideal.span (V : Set (MvPolynomial σ K))
    have hA_gain : ∀ P ∈ A, P ∈ (F2 F).filter (· ∈ Ideal.span (V' : Set _)) ∧
        P ∉ (F2 F).filter (· ∈ Ideal.span (V : Set _)) := by
      intro P hPA
      have hP_rel : P ∈ FLinearRel F Q := (Finset.mem_filter.mp hPA).1
      have hP_notV : P ∉ Ideal.span (V : Set _) := (Finset.mem_filter.mp hPA).2
      have hPF2 : P ∈ F2 F :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP_rel).1).1).1
      have hPq : P ∈ quadForms σ K := (Finset.mem_filter.mp hPF2).2
      have hPirr : Irreducible P :=
        (isDeltaRadSG2Config_iff.mp hcfg).2.2.1 P (Finset.mem_filter.mp hPF2).1
      refine ⟨Finset.mem_filter.mpr ⟨hPF2, ?_⟩, fun h ↦ hP_notV (Finset.mem_filter.mp h).2⟩
      by_cases hleq : linSpace Q = linSpace P
      · have hPadj : P ∈ Algebra.adjoin K (V' : Set (MvPolynomial σ K)) :=
          Algebra.adjoin_mono (fun _ hx ↦ Submodule.mem_sup_right (hleq ▸ hx))
            (mem_adjoin_linSpace hPq)
        have h := mem_ideal_of_mem_subalgebra_quadForms (GradedPair.ofLinear hV'_lin) hPq
          (by rwa [GradedPair.ofLinear_subalgebra])
        rwa [GradedPair.ofLinear_ideal] at h
      · have hnr := not_isRadical_and_no_sq_of_mem_FLinearRel hP_rel
        obtain ⟨a, b, x, y, c, ha, hb, hx, hy, -, -, hQ_eq, hP_eq, -, -⟩ :=
          xy_primary_structure hQq hPq hQirr hPirr hleq hnr.1 hnr.2
        have hQdec : IsQuadDecomp Q 2 ![a, y] ![x, y] :=
          ⟨fun i ↦ by fin_cases i <;> assumption, fun i ↦ by fin_cases i <;> assumption,
            by rw [Fin.sum_univ_two, hQ_eq]; simp [sq]⟩
        have hspQ := minimal_repr_span_eq_linSpaceOld_of_eq hQdec hQinfo.1
        have hxV' : x ∈ V' := Submodule.mem_sup_right (hQinfo.2.2.1 ▸ hspQ ▸
          Submodule.subset_span (Or.inr ⟨0, rfl⟩))
        have hyV' : y ∈ V' := Submodule.mem_sup_right (hQinfo.2.2.1 ▸ hspQ ▸
          Submodule.subset_span (Or.inr ⟨1, rfl⟩))
        rw [hP_eq, MvPolynomial.smul_eq_C_mul]
        exact Ideal.mul_mem_left _ _ (Ideal.add_mem _
          (Ideal.mul_mem_left _ b (Ideal.subset_span hxV'))
          (by rw [sq]; exact Ideal.mul_mem_left _ y (Ideal.subset_span hyV')))
    have hB_gain : ∀ P ∈ B, P ∈ (F2 F).filter (· ∈ Algebra.adjoin K (V' : Set _)) ∧
        P ∉ (F2 F).filter (· ∈ Algebra.adjoin K (V : Set _)) := by
      intro P hPB
      have hP_rel : P ∈ FLinearRel F Q := (Finset.mem_filter.mp hPB).1
      have hP_inV : P ∈ Ideal.span (V : Set _) := (Finset.mem_filter.mp hPB).2
      have hPF2 : P ∈ F2 F :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP_rel).1).1).1
      have hPq : P ∈ quadForms σ K := (Finset.mem_filter.mp hPF2).2
      have hPirr : Irreducible P :=
        (isDeltaRadSG2Config_iff.mp hcfg).2.2.1 P (Finset.mem_filter.mp hPF2).1
      have hPinfo := quadRank_eq_two_of_mem_FLinearRel hcfg hQF2 hP_rel
      by_cases hleq : linSpace Q = linSpace P
      · refine ⟨Finset.mem_filter.mpr ⟨hPF2,
          Algebra.adjoin_mono (fun _ hx ↦ Submodule.mem_sup_right (hleq ▸ hx))
            (mem_adjoin_linSpace hPq)⟩, fun hmem ↦ ?_⟩
        have hPadj := (Finset.mem_filter.mp hmem).2
        have hLP_le : linSpace P ≤ V :=
          hPinfo.2.2.2.1 ▸ linSpaceOld_le_of_mem_adjoin hV_lin hPadj
        have hQadj : Q ∈ Algebra.adjoin K (V : Set _) :=
          Algebra.adjoin_mono (hleq.symm ▸ hLP_le) (mem_adjoin_linSpace hQq)
        have hQid := mem_ideal_of_mem_subalgebra_quadForms (GradedPair.ofLinear hV_lin) hQq
          (by rwa [GradedPair.ofLinear_subalgebra])
        rw [GradedPair.ofLinear_ideal] at hQid
        exact hQ_not hQid
      · have hnr := not_isRadical_and_no_sq_of_mem_FLinearRel hP_rel
        obtain ⟨a, b, x, y, c, ha, hb, hx, hy, -, hc0, hQ_eq, hP_eq, -, -⟩ :=
          xy_primary_structure hQq hPq hQirr hPirr hleq hnr.1 hnr.2
        have hQdec : IsQuadDecomp Q 2 ![a, y] ![x, y] :=
          ⟨fun i ↦ by fin_cases i <;> assumption, fun i ↦ by fin_cases i <;> assumption,
            by rw [Fin.sum_univ_two, hQ_eq]; simp [sq]⟩
        have hPdec : IsQuadDecomp P 2 ![c • b, c • y] ![x, y] :=
          ⟨fun i ↦ by fin_cases i <;> exact Submodule.smul_mem _ _ (by assumption),
           fun i ↦ by fin_cases i <;> assumption, by
            rw [Fin.sum_univ_two, hP_eq]; simp [sq, smul_add]⟩
        have hspQ := minimal_repr_span_eq_linSpaceOld_of_eq hQdec hQinfo.1
        have hspP := minimal_repr_span_eq_linSpaceOld_of_eq hPdec hPinfo.2.1
        have hxLQ : x ∈ linSpace Q := hQinfo.2.2.1 ▸ hspQ ▸ Submodule.subset_span (Or.inr ⟨0, rfl⟩)
        have hyLQ : y ∈ linSpace Q := hQinfo.2.2.1 ▸ hspQ ▸ Submodule.subset_span (Or.inr ⟨1, rfl⟩)
        have hxLP : x ∈ linSpace P :=
          hPinfo.2.2.2.1 ▸ hspP ▸ Submodule.subset_span (Or.inr ⟨0, rfl⟩)
        have hyLP : y ∈ linSpace P :=
          hPinfo.2.2.2.1 ▸ hspP ▸ Submodule.subset_span (Or.inr ⟨1, rfl⟩)
        have hP_not_adj : P ∉ Algebra.adjoin K (V : Set _) := by
          intro hPadj
          have hleV : linSpace P ≤ V :=
            hPinfo.2.2.2.1 ▸ linSpaceOld_le_of_mem_adjoin hV_lin hPadj
          apply hQ_not
          rw [hQ_eq]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ a (Ideal.subset_span (hleV hxLP)))
            (by rw [sq]; exact Ideal.mul_mem_left _ y (Ideal.subset_span (hleV hyLP)))
        -- Show `b ∈ V'`, so `P = c • (b * x + y^2) ∈ K[V']`!
        obtain ⟨φ, hφV, -, hφ_lin, -, -, hφ_ker⟩ := exists_modSubspaceEnd hV_lin
        have hφP0 : φ b * φ x + φ y ^ 2 = 0 := by
          have h0 : φ P = 0 := (hφ_ker P).mp hP_inV
          rw [hP_eq, map_smul, map_add, map_mul, map_pow, smul_eq_zero] at h0
          exact h0.resolve_left hc0
        have hφx0 : φ x ≠ 0 := by
          intro hx0
          rw [hx0, mul_zero, zero_add, sq_eq_zero_iff] at hφP0
          have hxV : x ∈ V := by
            have := (hφ_lin x hx).2; rwa [hx0, sub_zero] at this
          have hyV : y ∈ V := by
            have := (hφ_lin y hy).2; rwa [hφP0, sub_zero] at this
          apply hQ_not
          rw [hQ_eq]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ a (Ideal.subset_span hxV))
            (by rw [sq]; exact Ideal.mul_mem_left _ y (Ideal.subset_span hyV))
        have hφx_p : Prime (φ x) := UniqueFactorizationMonoid.irreducible_iff_prime.mp
          (irreducible_of_mem_linearForms (hφ_lin x hx).1 hφx0)
        have hφx_dvd_y : φ x ∣ φ y := by
          have hd : φ x ∣ φ y * φ y := ⟨-φ b, by linear_combination hφP0⟩
          exact (hφx_p.dvd_or_dvd hd).elim id id
        obtain ⟨μ, hμ⟩ : ∃ μ : K, φ y = μ • φ x :=
          exists_smul_of_dvd_linearForm (hφ_lin x hx).1 hφx0 (hφ_lin y hy).1 hφx_dvd_y
        have hφb_eq : φ b = (-(μ ^ 2)) • φ x := by
          have hfac : φ x * (φ b + (μ ^ 2) • φ x) = 0 := by
            rw [hμ] at hφP0
            simp only [MvPolynomial.smul_eq_C_mul, mul_pow, ← C_pow] at hφP0 ⊢
            linear_combination hφP0
          have hlin0 := (mul_eq_zero.mp hfac).resolve_left hφx0
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hlin0
        have hbV' : b ∈ V' := by
          have hb_sub : b - φ b ∈ V := (hφ_lin b hb).2
          have hb_eq : b = (b - φ b) + (-(μ ^ 2)) • x - (-(μ ^ 2)) • (x - φ x) := by
            rw [hφb_eq, smul_sub]; abel
          rw [hb_eq]
          exact Submodule.sub_mem _
            (Submodule.add_mem _ (Submodule.mem_sup_left hb_sub)
              (Submodule.smul_mem _ _ (Submodule.mem_sup_right hxLQ)))
            (Submodule.smul_mem _ _ (Submodule.mem_sup_left (hφ_lin x hx).2))
        refine ⟨Finset.mem_filter.mpr ⟨hPF2, ?_⟩, fun h ↦ hP_not_adj (Finset.mem_filter.mp h).2⟩
        rw [hP_eq]
        exact Subalgebra.smul_mem _ (Subalgebra.add_mem _
          (Subalgebra.mul_mem _ (Algebra.subset_adjoin hbV')
            (Algebra.subset_adjoin (Submodule.mem_sup_right hxLQ)))
          (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Submodule.mem_sup_right hyLQ)) 2)) _
    have hV_le_V' : (V : Set (MvPolynomial σ K)) ⊆ (V' : Set (MvPolynomial σ K)) :=
      fun _ hx ↦ Submodule.mem_sup_left hx
    have hΦ1 : ((F2 F).filter (· ∈ Ideal.span (V : Set _))).card + A.card ≤
        ((F2 F).filter (· ∈ Ideal.span (V' : Set _))).card := by
      have hdisj : Disjoint ((F2 F).filter (· ∈ Ideal.span (V : Set _))) A := by
        rw [Finset.disjoint_left]; intro P h1 h2; exact (hA_gain P h2).2 h1
      have hsub : ((F2 F).filter (· ∈ Ideal.span (V : Set _))) ∪ A ⊆
          (F2 F).filter (· ∈ Ideal.span (V' : Set _)) := by
        intro P hP
        rcases Finset.mem_union.mp hP with h1 | h2
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1,
            Ideal.span_mono hV_le_V' (Finset.mem_filter.mp h1).2⟩
        · exact (hA_gain P h2).1
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hsub
    have hΦ2 : ((F2 F).filter (· ∈ Algebra.adjoin K (V : Set _))).card + B.card ≤
        ((F2 F).filter (· ∈ Algebra.adjoin K (V' : Set _))).card := by
      have hdisj : Disjoint ((F2 F).filter (· ∈ Algebra.adjoin K (V : Set _))) B := by
        rw [Finset.disjoint_left]; intro P h1 h2; exact (hB_gain P h2).2 h1
      have hsub : ((F2 F).filter (· ∈ Algebra.adjoin K (V : Set _))) ∪ B ⊆
          (F2 F).filter (· ∈ Algebra.adjoin K (V' : Set _)) := by
        intro P hP
        rcases Finset.mem_union.mp hP with h1 | h2
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1,
            Algebra.adjoin_mono hV_le_V' (Finset.mem_filter.mp h1).2⟩
        · exact (hB_gain P h2).1
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hsub
    have hAB_sum : A.card + B.card = (FLinearRel F Q).card := by
      rw [add_comm]
      exact card_filter_add_card_filter_not _ _
    have hΦ_nat : Φ V + (FLinearRel F Q).card ≤ Φ V' := by
      dsimp only [Φ]; omega
    have hΦ_r : (Φ V : ℝ) + ((FLinearRel F Q).card : ℝ) ≤ (Φ V' : ℝ) := by exact_mod_cast hΦ_nat
    exact ⟨V', hV'_lin, hV'_fin, hV'_dim, by linarith⟩
  -- Iterate `hstep` at most `k` times until `FLinear F ε ⊆ Ideal.span V`.
  have hloop : ∀ k : ℕ, ∃ V : Submodule K (MvPolynomial σ K),
      V ≤ linearForms σ K ∧ Module.Finite K V ∧
      Module.finrank K V ≤ 4 * k ∧
      ((k : ℝ) * (ε * (F.card : ℝ)) ≤ (Φ V : ℝ) ∨
        ∀ Q ∈ FLinear F ε, Q ∈ Ideal.span (V : Set (MvPolynomial σ K))) := by
    intro k
    induction k with
    | zero => exact ⟨⊥, bot_le, inferInstance, by simp, Or.inl (by simp)⟩
    | succ k ih =>
      obtain ⟨V, hV_lin, hV_fin, hV_dim, hdone⟩ := ih
      rcases hdone with hΦk | hall
      · by_cases hcov : ∀ Q ∈ FLinear F ε, Q ∈ Ideal.span (V : Set (MvPolynomial σ K))
        · exact ⟨V, hV_lin, hV_fin, by omega, Or.inr hcov⟩
        · push Not at hcov
          obtain ⟨Q, hQ, hQ_not⟩ := hcov
          obtain ⟨V', hV'_lin, hV'_fin, hV'_dim, hΦ'⟩ := hstep V hV_lin hV_fin Q hQ hQ_not
          refine ⟨V', hV'_lin, hV'_fin, by omega, Or.inl ?_⟩
          push_cast
          linarith
      · exact ⟨V, hV_lin, hV_fin, by omega, Or.inr hall⟩
  by_cases hF0 : F.card = 0
  · refine ⟨⊥, bot_le, inferInstance,
      by simp only [finrank_bot, CharP.cast_eq_zero]; positivity, fun Q hQ ↦ ?_⟩
    have hQF : Q ∈ F := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hQ).1).1).1
    rw [Finset.card_eq_zero.mp hF0] at hQF
    exact (Finset.notMem_empty _ hQF).elim
  · have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hF0)
    let k : ℕ := Nat.floor (2 / ε) + 1
    have hk_gt : 2 / ε < (k : ℝ) := by
      dsimp only [k]; push_cast; exact Nat.lt_floor_add_one (2 / ε)
    have hk_le : (k - 1 : ℕ) ≤ 2 / ε := by
      have : k - 1 = Nat.floor (2 / ε) := Nat.add_sub_cancel _ 1
      rw [this]; exact Nat.floor_le (by positivity)
    -- Run `hloop (k - 1)`: wait — if `k - 1` steps already finished, `dim ≤ 4(k-1) ≤ 8/ε = 80/δ`;
    -- if `k` steps is needed, `Φ V ≥ k ε m > 2 m`, impossible! So `k - 1` ALREADY suffices?
    -- Wait: after `k - 1` steps, if not done, one more step gives `k * ε * m > 2 * m`,
    -- contradiction!
    -- Wait: what if `2 / ε` is an integer `N`, so `N` steps gives `Φ = 2 m` and STILL not done?
    -- On step `N + 1`, `Φ ≥ (N + 1) ε m > 2 m`, contradiction — so at step `N = ⌊2/ε⌋`, EVERY `Q ∈
    -- FLinear`
    -- MUST ALREADY BE IN `Ideal.span V`!
    obtain ⟨V, hV_lin, hV_fin, hV_dim, hdone⟩ := hloop (Nat.floor (2 / ε))
    have hcov : ∀ Q ∈ FLinear F ε, Q ∈ Ideal.span (V : Set (MvPolynomial σ K)) := by
      rcases hdone with hΦ | hall
      · by_contra hnot
        push Not at hnot
        obtain ⟨Q, hQ, hQ_not⟩ := hnot
        obtain ⟨V', -, -, -, hΦ'⟩ := hstep V hV_lin hV_fin Q hQ hQ_not
        have hle2m : (Φ V' : ℝ) ≤ 2 * (F.card : ℝ) := by exact_mod_cast hΦ_le V'
        have hgt2m : 2 * (F.card : ℝ) < ((Nat.floor (2 / ε) : ℝ) + 1) * (ε * (F.card : ℝ)) := by
          have h1 : 2 < ((Nat.floor (2 / ε) : ℝ) + 1) * ε := by
            have := (div_lt_iff₀ hε0).mp (Nat.lt_floor_add_one (2 / ε))
            linarith
          nlinarith
        linarith
      · exact hall
    refine ⟨V, hV_lin, hV_fin, ?_, hcov⟩
    have hdim_r : (Module.finrank K V : ℝ) ≤ 4 * (Nat.floor (2 / ε) : ℝ) := by exact_mod_cast hV_dim
    have hfl : (Nat.floor (2 / ε) : ℝ) ≤ 2 / ε := Nat.floor_le (by positivity)
    have h80 : 4 * (2 / ε) = 80 / δ := by dsimp only [ε]; field_simp; ring
    linarith

/-- **Lemma (, `flinear.tex:12-34`)**:
if `W` is `(17, ε / 2)`-clean over `F` (`ε = δ / 10`), `FLinear F ε ⊆ W.ideal`, and
`Q ∈ FLinear F ε \ K[W]`, then there exist `a, x, y ∈ S_1` with `x, y ∈ W.V₁`, `a ∉ W.V₁`,
`LinearIndependent K ![x, y]`, and `Q = a * x + y ^ 2`. In particular `IsUnivariateOver W Q` and
`relLinQuot W Q = K ∙ W.toLinearQuot ha`. -/
theorem flinear_univariate_structure {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Finite σ]
    {δ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    {W : GradedPair σ K} (hcl : IsCleanSpace 17 (δ / 20) F W)
    (hFlin_id : ∀ Q ∈ FLinear F (δ / 10), Q ∈ W.ideal)
    {Q : MvPolynomial σ K} (hQ : Q ∈ FLinear F (δ / 10)) (hQ_not : Q ∉ W.subalgebra) :
    ∃ (a x y : MvPolynomial σ K) (ha : a ∈ linearForms σ K),
      x ∈ W.V₁ ∧ y ∈ W.V₁ ∧ a ∉ W.V₁ ∧
      LinearIndependent K ![x, y] ∧
      Q = a * x + y ^ 2 ∧
      IsUnivariateOver W Q ∧
      relLinQuot W Q = K ∙ W.toLinearQuot ha := by
  classical
  set ε := δ / 10
  have hδ0 : 0 < δ := (isDeltaRadSG2Config_iff.mp hcfg).1
  have hε0 : 0 < ε := by positivity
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
  have hrob : IsRobustSpace 17 W := (isCleanSpace_iff.mp hcl).2.2.2.1
  -- Since `quadRank Q = 2 < 17` and `Q ∈ W.ideal`, `Q ∈ Ideal.span W.V₁`.
  have hQ_V₁ : Q ∈ Ideal.span (W.V₁ : Set (MvPolynomial σ K)) :=
    lowRank_quad_in_robust_ideal hrob hQq (hFlin_id Q hQ) (by omega)
  -- Show there exists `P ∈ FLinearRel F Q` with `linSpace P ≠ linSpace Q` using cleanliness!
  have hex_P : ∃ P ∈ FLinearRel F Q, linSpace P ≠ linSpace Q := by
    by_contra! hall_eq
    have hLQ_lin : linSpace Q ≤ linearForms σ K := hQinfo.2.2.1 ▸ linSpaceOld_le_linearForms hQq
    have : Module.Finite K (linSpace Q) := hQinfo.2.2.2.2.1
    have hdim8 : Module.finrank K (linSpace Q) ≤ 8 := hQinfo.2.2.2.2.2.trans (by omega)
    have hsub_bad : FLinearRel F Q ⊆ cleanBadSet W hLQ_lin F := by
      intro P hP
      have hPF2 : P ∈ F2 F :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP).1).1).1
      have hPF : P ∈ F := (Finset.mem_filter.mp hPF2).1
      have hPq : P ∈ quadForms σ K := (Finset.mem_filter.mp hPF2).2
      have hPinfo := quadRank_eq_two_of_mem_FLinearRel hcfg hQF2 hP
      rw [mem_cleanBadSet_iff_finrank_lt W hLQ_lin hPF (Or.inr hPq)]
      have hP_notW : P ∉ W.subalgebra := by
        intro hPW
        have hP_V₁ : P ∈ Algebra.adjoin K (W.V₁ : Set _) :=
          lowRank_quad_in_robust_subalgebra hrob hPq hPW (by omega)
        have hLP_le : linSpace P ≤ W.V₁ :=
          hPinfo.2.2.2.1 ▸ linSpaceOld_le_of_mem_adjoin W.hV₁ hP_V₁
        have hQ_inW : Q ∈ W.subalgebra :=
          W.adjoin_V₁_le_subalgebra (Algebra.adjoin_mono (hall_eq P hP ▸ hLP_le)
            (mem_adjoin_linSpace hQq))
        exact hQ_not hQ_inW
      have hpos : 0 < Module.finrank K (relLinQuot W P) := by
        have hd_pos : 1 ≤ quadDist W P := by
          by_contra h0
          have hd0 : quadDist W P = 0 := by omega
          exact hP_notW ((quadDist_eq_zero_iff W hPq).mp hd0)
        have hd_le2 : quadDist W P ≤ 2 := by
          have := quadDist_le_quadRank W hPq; omega
        have hge1 := (one_le_finrank_relLinQuot_iff W (Or.inr hPq)).mpr
          ⟨quadDist W P, hd_pos, by omega, isFormClose_iff.mpr (Or.inr
            ((isQuadClose_iff_quadDist_eq W (quadDist W P) P).mpr ⟨hPq, rfl⟩))⟩
        omega
      have hP_in_aug : P ∈ (W.addLinear hLQ_lin).subalgebra :=
        (W.addLinear hLQ_lin).adjoin_V₁_le_subalgebra
          (Algebra.adjoin_mono (fun _ hx ↦ Submodule.mem_sup_right (hall_eq P hP ▸ hx))
            (mem_adjoin_linSpace hPq))
      have hd0 : quadDist (W.addLinear hLQ_lin) P = 0 :=
        (quadDist_eq_zero_iff _ hPq).mpr hP_in_aug
      have hzero : Module.finrank K (relLinQuot (W.addLinear hLQ_lin) P) = 0 := by
        rw [relLinQuot_of_quadDist_eq_zero _ hPq hd0, finrank_bot]
      omega
    have hlt := hcl.card_cleanBadSet_lt hFne hLQ_lin hdim8
    have hle : ((FLinearRel F Q).card : ℝ) ≤ ((cleanBadSet W hLQ_lin F).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_bad
    have hhalf : δ / 20 < ε := by dsimp only [ε]; linarith
    have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFne.card_pos
    nlinarith
  obtain ⟨P, hP, hlin_ne⟩ := hex_P
  have hPF2 : P ∈ F2 F :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP).1).1).1
  have hPq : P ∈ quadForms σ K := (Finset.mem_filter.mp hPF2).2
  have hPirr : Irreducible P :=
    (isDeltaRadSG2Config_iff.mp hcfg).2.2.1 P (Finset.mem_filter.mp hPF2).1
  have hnr := not_isRadical_and_no_sq_of_mem_FLinearRel hP
  obtain ⟨a₀, b₀, x₀, y₀, -, ha₀, -, hx₀, hy₀, -, -, hQ_eq0, -, -, -⟩ :=
    xy_primary_structure hQq hPq hQirr hPirr hlin_ne.symm hnr.1 hnr.2
  -- Extract `a, x, y` with `x, y ∈ W.V₁` and `Q = a * x + y ^ 2` by reducing mod `W.V₁`!
  obtain ⟨a, x, y, ha, hx_W, hy_W, hQ_eq⟩ : ∃ a x y : MvPolynomial σ K,
      a ∈ linearForms σ K ∧ x ∈ W.V₁ ∧ y ∈ W.V₁ ∧ Q = a * x + y ^ 2 := by
    obtain ⟨φ, hφW, -, hφ_lin, -, -, hφ_ker⟩ := exists_modSubspaceEnd W.hV₁
    have hφQ0 : φ a₀ * φ x₀ + φ y₀ ^ 2 = 0 := by
      have h0 := (hφ_ker Q).mp hQ_V₁
      rwa [hQ_eq0, map_add, map_mul, map_pow] at h0
    by_cases hφy0 : φ y₀ = 0
    · have hyW : y₀ ∈ W.V₁ := by
        have := (hφ_lin y₀ hy₀).2; rwa [hφy0, sub_zero] at this
      rw [hφy0, zero_pow two_ne_zero, add_zero] at hφQ0
      rcases mul_eq_zero.mp hφQ0 with hφa0 | hφx0
      · have haW : a₀ ∈ W.V₁ := by
          have := (hφ_lin a₀ ha₀).2; rwa [hφa0, sub_zero] at this
        exact ⟨x₀, a₀, y₀, hx₀, haW, hyW, by rw [hQ_eq0, mul_comm]⟩
      · have hxW : x₀ ∈ W.V₁ := by
          have := (hφ_lin x₀ hx₀).2; rwa [hφx0, sub_zero] at this
        exact ⟨a₀, x₀, y₀, ha₀, hxW, hyW, hQ_eq0⟩
    · have hφy_p : Prime (φ y₀) := UniqueFactorizationMonoid.irreducible_iff_prime.mp
        (irreducible_of_mem_linearForms (hφ_lin y₀ hy₀).1 hφy0)
      have hdvd : φ y₀ ∣ φ a₀ ∨ φ y₀ ∣ φ x₀ :=
        hφy_p.dvd_or_dvd ⟨-φ y₀, by linear_combination hφQ0⟩
      have hprop : ∀ z ∈ linearForms σ K, φ y₀ ∣ z → ∃ γ : K, z = γ • φ y₀ :=
        fun _ hz hd ↦ exists_smul_of_dvd_linearForm (hφ_lin y₀ hy₀).1 hφy0 hz hd
      have hcomplete : ∀ (u v : MvPolynomial σ K), u ∈ linearForms σ K → v ∈ linearForms σ K →
          Q = u * v + y₀ ^ 2 → φ y₀ ∣ φ u →
          ∃ a x y : MvPolynomial σ K, a ∈ linearForms σ K ∧ x ∈ W.V₁ ∧ y ∈ W.V₁ ∧
            Q = a * x + y ^ 2 := by
        intro u v hu hv hQuv hdu
        obtain ⟨γ, hγ⟩ := hprop (φ u) (hφ_lin u hu).1 hdu
        have hφuv : φ u * φ v + φ y₀ ^ 2 = 0 := by
          have h0 := (hφ_ker Q).mp hQ_V₁
          rwa [hQuv, map_add, map_mul, map_pow] at h0
        have hγ_ne : γ ≠ 0 := by
          rintro rfl
          rw [hγ, zero_smul, zero_mul, zero_add, sq_eq_zero_iff] at hφuv
          exact hφy0 hφuv
        have hfac : φ y₀ * (γ • φ v + φ y₀) = 0 := by
          rw [hγ] at hφuv
          simp only [MvPolynomial.smul_eq_C_mul] at hφuv ⊢
          linear_combination hφuv
        have hlin0 : φ (y₀ + γ • v) = 0 := by
          rw [map_add, map_smul, add_comm]
          exact (mul_eq_zero.mp hfac).resolve_left hφy0
        have hy'_W : y₀ + γ • v ∈ W.V₁ := by
          have hsub := (hφ_lin _ (Submodule.add_mem _ hy₀ (Submodule.smul_mem _ γ hv))).2
          rwa [hlin0, sub_zero] at hsub
        -- `Q = (y₀ + γ v)^2 + v * (u - 2 γ y₀ - γ^2 v)`: now check `(u - 2 γ y₀ - γ^2 v) * v ∈
        -- (W.V₁)`!
        let y' := y₀ + γ • v
        let a' := u - (2 * γ) • y₀ - (γ ^ 2) • v
        have ha'_lin : a' ∈ linearForms σ K :=
          Submodule.sub_mem _ (Submodule.sub_mem _ hu (Submodule.smul_mem _ _ hy₀))
            (Submodule.smul_mem _ _ hv)
        have hQ_new : Q = a' * v + y' ^ 2 := by
          rw [hQuv]
          dsimp only [a', y']
          simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_pow, map_ofNat]
          ring
        have hφa'v : φ a' * φ v = 0 := by
          have h0 := (hφ_ker Q).mp hQ_V₁
          rw [hQ_new, map_add, map_mul, map_pow, hφW y' hy'_W, zero_pow two_ne_zero, add_zero] at h0
          exact h0
        rcases mul_eq_zero.mp hφa'v with hφa'0 | hφv0
        · have ha'W : a' ∈ W.V₁ := by
            have := (hφ_lin a' ha'_lin).2; rwa [hφa'0, sub_zero] at this
          exact ⟨v, a', y', hv, ha'W, hy'_W, by rw [hQ_new, mul_comm]⟩
        · have hvW : v ∈ W.V₁ := by
            have := (hφ_lin v hv).2; rwa [hφv0, sub_zero] at this
          exact ⟨a', v, y', ha'_lin, hvW, hy'_W, hQ_new⟩
      rcases hdvd with hda | hdx
      · exact hcomplete a₀ x₀ ha₀ hx₀ hQ_eq0 hda
      · exact hcomplete x₀ a₀ hx₀ ha₀ (by rw [hQ_eq0, mul_comm]) hdx
  have hx_lin : x ∈ linearForms σ K := W.hV₁ hx_W
  have hy_lin : y ∈ linearForms σ K := W.hV₁ hy_W
  have ha_not : a ∉ W.V₁ := by
    intro haW
    apply hQ_not
    rw [hQ_eq]
    exact W.adjoin_V₁_le_subalgebra (Subalgebra.add_mem _
      (Subalgebra.mul_mem _ (Algebra.subset_adjoin haW) (Algebra.subset_adjoin hx_W))
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin hy_W) 2))
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [mul_zero, zero_add] at hQ_eq
    exact (not_irreducible_quadForm_iff_exists_mul hQq hQirr.ne_zero).mpr
      ⟨y, y, hy_lin, hy_lin, by rw [hQ_eq, sq]⟩ hQirr
  have hxy_ind : LinearIndependent K ![x, y] := by
    rw [linearIndependent_pair_iff_not_proportional hx0]
    intro c hc
    rw [hc] at hQ_eq
    have hred : Q = (a + (c ^ 2) • x) * x := by
      rw [hQ_eq]; simp only [MvPolynomial.smul_eq_C_mul, map_pow]; ring
    exact (not_irreducible_quadForm_iff_exists_mul hQq hQirr.ne_zero).mpr
      ⟨a + (c ^ 2) • x, x, Submodule.add_mem _ ha (Submodule.smul_mem _ _ hx_lin), hx_lin, hred⟩
      hQirr
  -- Prove `quadDist W Q = 1` and `relLinQuot W Q = K ∙ W.toLinearQuot ha`.
  have hy2_alg : y ^ 2 ∈ W.subalgebra :=
    W.adjoin_V₁_le_subalgebra (Subalgebra.pow_mem _ (Algebra.subset_adjoin hy_W) 2)
  have hy2_q : y ^ 2 ∈ quadForms σ K := sq_mem_quadForms hy_lin
  have hdiff_eq : Q - y ^ 2 = a * x := by rw [hQ_eq]; ring
  have hdiff_rk : quadRank (Q - y ^ 2) = 1 := by
    rw [hdiff_eq]
    refine (quadRank_eq_one_iff (mul_mem_quadForms ha hx_lin)).mpr
      ⟨mul_ne_zero (fun h0 ↦ ha_not (h0 ▸ W.V₁.zero_mem)) hx0, a, ha, x, hx_lin, rfl⟩
  have hdist1 : quadDist W Q = 1 := by
    have hle : quadDist W Q ≤ 1 := by
      have := quadDist_le_of_mem W Q hy2_alg hy2_q; omega
    have hne0 : quadDist W Q ≠ 0 := fun h0 ↦ hQ_not ((quadDist_eq_zero_iff W hQq).mp h0)
    omega
  have hrel_sp := relLinSpace_of_mem_quadForms_le_one (by omega) hrob hQq (le_of_eq hdist1)
    hy2_alg hy2_q (hdist1.symm ▸ hdiff_rk)
  have hquot_eq := relLinQuot_eq_map_linSpaceOld W hQq hy2_q (by omega) hrel_sp
  have hdec1 : IsQuadDecomp (Q - y ^ 2) 1 ![a] ![x] :=
    ⟨fun i ↦ by fin_cases i; exact ha, fun i ↦ by fin_cases i; exact hx_lin,
      by simpa using hdiff_eq⟩
  have hold_ax : linSpaceOld (Q - y ^ 2) = Submodule.span K ({a, x} : Set _) := by
    rw [← minimal_repr_span_eq_linSpaceOld_of_eq hdec1 hdiff_rk]
    congr 1; ext z; simp [or_comm]
  have hquot_span : relLinQuot W Q = K ∙ W.toLinearQuot ha := by
    rw [hquot_eq]
    apply le_antisymm
    · rintro _ ⟨⟨u, hu⟩, hu_old, rfl⟩
      rw [hold_ax] at hu_old
      obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp hu_old
      have hmk : W.mkLinearQuot ⟨u, hu⟩ = c₁ • W.toLinearQuot ha := by
        have h1 : (⟨u, hu⟩ : linearForms σ K) =
            c₁ • ⟨a, ha⟩ + c₂ • ⟨x, hx_lin⟩ := Subtype.ext hc.symm
        rw [h1, map_add, map_smul, map_smul]
        have hx0q : W.mkLinearQuot ⟨x, hx_lin⟩ = 0 := (W.toLinearQuot_eq_zero_iff hx_lin).mpr hx_W
        rw [hx0q, smul_zero, add_zero]
        rfl
      rw [hmk]
      exact Submodule.smul_mem _ c₁ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨⟨a, ha⟩, hold_ax ▸ Submodule.subset_span (Set.mem_insert _ _), rfl⟩
  have hdim1 : Module.finrank K (relLinQuot W Q) = 1 := by
    rw [hquot_span]
    exact finrank_span_singleton (fun h0 ↦ ha_not ((W.toLinearQuot_eq_zero_iff ha).mp h0))
  exact ⟨a, x, y, ha, hx_W, hy_W, ha_not, hxy_ind, hQ_eq,
    (isUnivariateOver_quad_iff W hQq).mpr ⟨hdist1, hdim1⟩, hquot_span⟩

private lemma ax_add_y_sq_indep {σ K : Type*} [Field K]
    {δ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    {U : Submodule K (MvPolynomial σ K)} (hU : U ≤ linearForms σ K)
    {Q a x y : MvPolynomial σ K}
    (hQ : Q ∈ F2 F) (ha : a ∈ linearForms σ K) (hx : x ∈ U) (hy : y ∈ U)
    (hQ_eq : Q = a * x + y ^ 2) :
    Q ∈ F ∧ Q ∈ quadForms σ K ∧ Irreducible Q ∧
      x ∈ linearForms σ K ∧ y ∈ linearForms σ K ∧
      x ≠ 0 ∧ LinearIndependent K ![x, y] := by
  classical
  have hQF : Q ∈ F := (Finset.mem_filter.mp hQ).1
  have hQq : Q ∈ quadForms σ K := (Finset.mem_filter.mp hQ).2
  have hQirr : Irreducible Q := (isDeltaRadSG2Config_iff.mp hcfg).2.2.1 Q hQF
  have hx_lin : x ∈ linearForms σ K := hU hx
  have hy_lin : y ∈ linearForms σ K := hU hy
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [mul_zero, zero_add] at hQ_eq
    exact (not_irreducible_quadForm_iff_exists_mul hQq hQirr.ne_zero).mpr
      ⟨y, y, hy_lin, hy_lin, by rw [hQ_eq, sq]⟩ hQirr
  have hxy_ind : LinearIndependent K ![x, y] := by
    rw [linearIndependent_pair_iff_not_proportional hx0]
    intro c hc; rw [hc] at hQ_eq
    exact (not_irreducible_quadForm_iff_exists_mul hQq hQirr.ne_zero).mpr
      ⟨a + (c ^ 2) • x, x, Submodule.add_mem _ ha (Submodule.smul_mem _ _ hx_lin), hx_lin,
        by rw [hQ_eq]; simp only [MvPolynomial.smul_eq_C_mul, map_pow]; ring⟩ hQirr
  exact ⟨hQF, hQq, hQirr, hx_lin, hy_lin, hx0, hxy_ind⟩

/-- Helper for `flinear_clean_dependence_align`: aligns a partner `P ∈ FLinearRel F Q ∩ K[U]` to
`P = c • (b * x + y ^ 2)` with `b ∈ U` and `LinearIndependent K ![a, b, x, y]`. -/
private lemma flinear_clean_dependence_align_P {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [Finite σ] {δ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    {U : Submodule K (MvPolynomial σ K)} (hU : U ≤ linearForms σ K)
    {Q a x y P : MvPolynomial σ K}
    (hQ : Q ∈ F2 F) (ha : a ∈ linearForms σ K) (hx : x ∈ U) (hy : y ∈ U) (ha_not : a ∉ U)
    (hQ_eq : Q = a * x + y ^ 2)
    (hP : P ∈ FLinearRel F Q) (hPU : P ∈ Algebra.adjoin K (U : Set (MvPolynomial σ K))) :
    ∃ (b : MvPolynomial σ K) (c : K),
      b ∈ U ∧ c ≠ 0 ∧ LinearIndependent K ![a, b, x, y] ∧ P = c • (b * x + y ^ 2) := by
  classical
  obtain ⟨hQF, hQq, hQirr, hx_lin, hy_lin, hx0, hxy_ind⟩ :=
    ax_add_y_sq_indep hcfg hU hQ ha hx hy hQ_eq
  have ha_in_LQ : a ∈ linSpace Q := by
    have hinfo := quadRank_eq_two_of_mem_FLinearRel hcfg hQ hP
    have hdec : IsQuadDecomp Q 2 ![a, y] ![x, y] :=
      ⟨fun i ↦ by fin_cases i <;> assumption, fun i ↦ by fin_cases i <;> assumption,
        by rw [Fin.sum_univ_two, hQ_eq]; simp [sq]⟩
    rw [hinfo.2.2.1, ← minimal_repr_span_eq_linSpaceOld_of_eq hdec hinfo.1]
    exact Submodule.subset_span (Or.inl ⟨0, rfl⟩)
  have hres : ∃ (b : MvPolynomial σ K) (c : K),
      b ∈ U ∧ c ≠ 0 ∧ LinearIndependent K ![a, b, x, y] ∧ P = c • (b * x + y ^ 2) := by
    have hPF2 : P ∈ F2 F :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP).1).1).1
    have hPq : P ∈ quadForms σ K := (Finset.mem_filter.mp hPF2).2
    have hPirr : Irreducible P :=
      (isDeltaRadSG2Config_iff.mp hcfg).2.2.1 P (Finset.mem_filter.mp hPF2).1
    have hinfo := quadRank_eq_two_of_mem_FLinearRel hcfg hQ hP
    have hLP_le_U : linSpace P ≤ U :=
      hinfo.2.2.2.1 ▸ linSpaceOld_le_of_mem_adjoin hU hPU
    have hlin_ne : linSpace Q ≠ linSpace P := fun h0 ↦ ha_not (hLP_le_U (h0 ▸ ha_in_LQ))
    have hnr := not_isRadical_and_no_sq_of_mem_FLinearRel hP
    obtain ⟨aᵢ, bᵢ, xᵢ, yᵢ, cᵢ, haᵢ, hbᵢ, hxᵢ, hyᵢ, hindᵢ, hcᵢ0, hQ_i, hP_i, -, -⟩ :=
      xy_primary_structure hQq hPq hQirr hPirr hlin_ne hnr.1 hnr.2
    have hPdec : IsQuadDecomp P 2 ![cᵢ • bᵢ, cᵢ • yᵢ] ![xᵢ, yᵢ] :=
      ⟨fun i ↦ by fin_cases i <;> exact Submodule.smul_mem _ _ (by assumption),
       fun i ↦ by fin_cases i <;> assumption, by
        rw [Fin.sum_univ_two, hP_i]; simp [sq, smul_add]⟩
    have hspP := minimal_repr_span_eq_linSpaceOld_of_eq hPdec hinfo.2.1
    have hxᵢU : xᵢ ∈ U := hLP_le_U (hinfo.2.2.2.1 ▸ hspP ▸ Submodule.subset_span (Or.inr ⟨0, rfl⟩))
    have hyᵢU : yᵢ ∈ U := hLP_le_U (hinfo.2.2.2.1 ▸ hspP ▸ Submodule.subset_span (Or.inr ⟨1, rfl⟩))
    have hbᵢU : bᵢ ∈ U := by
      have hcb : cᵢ • bᵢ ∈ U :=
        hLP_le_U (hinfo.2.2.2.1 ▸ hspP ▸ Submodule.subset_span (Or.inl ⟨0, rfl⟩))
      simpa [inv_smul_smul₀ hcᵢ0] using U.smul_mem cᵢ⁻¹ hcb
    -- Show `xᵢ = r • x` (`r ≠ 0`) by reducing `a x + y^2 = aᵢ xᵢ + yᵢ^2` mod `(x)`.
    obtain ⟨r, hr0, hxᵢ_eq⟩ : ∃ r : K, r ≠ 0 ∧ xᵢ = r • x := by
      obtain ⟨φ, hφx, -, hφ_lin, -, -, hφ_ker⟩ := exists_modLinearEnd hx_lin
      have hφeq : φ aᵢ * φ xᵢ = (φ y - φ yᵢ) * (φ y + φ yᵢ) := by
        have h := congrArg φ (hQ_i.symm.trans hQ_eq)
        rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, hφx, mul_zero, zero_add] at h
        linear_combination h
      have hφxᵢ0 : φ xᵢ = 0 := by
        by_contra hne
        have haᵢ_U : aᵢ ∈ U := by
          have hp : Prime (φ xᵢ) := UniqueFactorizationMonoid.irreducible_iff_prime.mp
            (irreducible_of_mem_linearForms (hφ_lin xᵢ hxᵢ).1 hne)
          by_cases hprod0 : (φ y - φ yᵢ) * (φ y + φ yᵢ) = 0
          · rw [hprod0] at hφeq
            have hφa0 : φ aᵢ = 0 := (mul_eq_zero.mp hφeq).resolve_right hne
            have := (hφ_lin aᵢ haᵢ).2
            rw [hφa0, sub_zero] at this
            exact (Submodule.span_singleton_le_iff_mem _ _).mpr hx this
          · have hdvd : φ xᵢ ∣ (φ y - φ yᵢ) ∨ φ xᵢ ∣ (φ y + φ yᵢ) :=
              hp.dvd_or_dvd ⟨φ aᵢ, by linear_combination -hφeq⟩
            have hprop : ∀ z ∈ linearForms σ K, φ xᵢ ∣ z → ∃ μ : K, z = μ • φ xᵢ :=
              fun _ hz hd ↦ exists_smul_of_dvd_linearForm (hφ_lin xᵢ hxᵢ).1 hne hz hd
            have hφa_in : ∃ μ : K, φ aᵢ = μ • (φ y + φ yᵢ) ∨ φ aᵢ = μ • (φ y - φ yᵢ) := by
              rcases hdvd with hd | hd
              · obtain ⟨μ, hμ⟩ := hprop _
                  (Submodule.sub_mem _ (hφ_lin y hy_lin).1 (hφ_lin yᵢ hyᵢ).1) hd
                refine ⟨μ, Or.inl (mul_right_cancel₀ hne ?_)⟩
                rw [hφeq, hμ, smul_mul_assoc, mul_comm (φ xᵢ), smul_mul_assoc]
              · obtain ⟨μ, hμ⟩ := hprop _
                  (Submodule.add_mem _ (hφ_lin y hy_lin).1 (hφ_lin yᵢ hyᵢ).1) hd
                refine ⟨μ, Or.inr (mul_right_cancel₀ hne ?_)⟩
                rw [hφeq, hμ, mul_smul_comm, smul_mul_assoc]
            obtain ⟨μ, hμ⟩ := hφa_in
            have hlin_sub : aᵢ - φ aᵢ ∈ U :=
              (Submodule.span_singleton_le_iff_mem _ _).mpr hx (hφ_lin aᵢ haᵢ).2
            have hφy_U : φ y ∈ U := by
              have h1 := (Submodule.span_singleton_le_iff_mem _ _).mpr hx (hφ_lin y hy_lin).2
              have heq : φ y = y - (y - φ y) := by abel
              rw [heq]; exact U.sub_mem hy h1
            have hφyᵢ_U : φ yᵢ ∈ U := by
              have h1 := (Submodule.span_singleton_le_iff_mem _ _).mpr hx (hφ_lin yᵢ hyᵢ).2
              have heq : φ yᵢ = yᵢ - (yᵢ - φ yᵢ) := by abel
              rw [heq]; exact U.sub_mem hyᵢU h1
            have hφa_U : φ aᵢ ∈ U := by
              rcases hμ with h | h <;> rw [h]
              · exact U.smul_mem μ (U.add_mem hφy_U hφyᵢ_U)
              · exact U.smul_mem μ (U.sub_mem hφy_U hφyᵢ_U)
            have heq : aᵢ = (aᵢ - φ aᵢ) + φ aᵢ := by abel
            rw [heq]; exact U.add_mem hlin_sub hφa_U
        -- Now `aᵢ, xᵢ, yᵢ ∈ U` forces `Q ∈ K[U]`, hence `a ∈ linSpace Q ≤ U`, contradiction!
        have hQU : Q ∈ Algebra.adjoin K (U : Set _) := by
          rw [hQ_i]
          exact Subalgebra.add_mem _
            (Subalgebra.mul_mem _ (Algebra.subset_adjoin haᵢ_U) (Algebra.subset_adjoin hxᵢU))
            (Subalgebra.pow_mem _ (Algebra.subset_adjoin hyᵢU) 2)
        have hLQ_le_U : linSpace Q ≤ U :=
          hinfo.2.2.1 ▸ linSpaceOld_le_of_mem_adjoin hU hQU
        exact ha_not (hLQ_le_U ha_in_LQ)
      have hxᵢ_sp := (hφ_lin xᵢ hxᵢ).2
      rw [hφxᵢ0, sub_zero] at hxᵢ_sp
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hxᵢ_sp
      have hxᵢ0 : xᵢ ≠ 0 := by simpa using hindᵢ.ne_zero 2
      have hr0 : r ≠ 0 := fun h0 ↦ hxᵢ0 (by rw [← hr, h0, zero_smul])
      exact ⟨r, hr0, hr.symm⟩
    -- Next, `(yᵢ - y) * (yᵢ + y) = x * (a - r • aᵢ)` gives `yᵢ = s • y + t • x` (`s ∈ {1, -1}`).
    obtain ⟨s, t, hs, hyᵢ_eq⟩ : ∃ s t : K, (s = 1 ∨ s = -1) ∧ yᵢ = s • y + t • x := by
      have hprod : (yᵢ - y) * (yᵢ + y) = x * (a - r • aᵢ) := by
        have h := hQ_i.symm.trans hQ_eq
        rw [hxᵢ_eq] at h
        simp only [MvPolynomial.smul_eq_C_mul] at h ⊢
        linear_combination h
      have hxp : Prime x := UniqueFactorizationMonoid.irreducible_iff_prime.mp
        (irreducible_of_mem_linearForms hx_lin hx0)
      have hprop_x : ∀ z ∈ linearForms σ K, x ∣ z → ∃ t : K, z = t • x := by
        intro z hz ⟨q, hq⟩
        by_cases hz0 : z = 0
        · exact ⟨0, by simp [hz0]⟩
        · have hz_hom : z.IsHomogeneous 1 := hz
          have hdq : q.IsHomogeneous q.totalDegree := (hq ▸ hz_hom).of_mul_right hx0
          set dq := q.totalDegree
          have hsum : 1 + dq = 1 :=
            MvPolynomial.IsHomogeneous.inj_right (hq ▸ hx_lin.mul hdq) hz_hom hz0
          have hqC : q = C (constantCoeff q) :=
            (homogeneousComponent_eq_self ((show dq = 0 by omega) ▸ hdq :
              q.IsHomogeneous 0)).symm.trans (homogeneousComponent_zero q)
          exact ⟨constantCoeff q, by
            rw [hq, hqC, MvPolynomial.constantCoeff_C, mul_comm, ← MvPolynomial.smul_eq_C_mul]⟩
      rcases hxp.dvd_or_dvd ⟨a - r • aᵢ, hprod⟩ with hd | hd
      · obtain ⟨t, ht⟩ := hprop_x _ (Submodule.sub_mem _ hyᵢ hy_lin) hd
        exact ⟨1, t, Or.inl rfl, by rw [one_smul]; linear_combination ht⟩
      · obtain ⟨t, ht⟩ := hprop_x _ (Submodule.add_mem _ hyᵢ hy_lin) hd
        exact ⟨-1, t, Or.inr rfl, by rw [neg_smul, one_smul]; linear_combination ht⟩
    -- Define `b := r • bᵢ + (2 * s * t) • y + (t ^ 2) • x ∈ U`!
    let b := r • bᵢ + (2 * s * t) • y + (t ^ 2) • x
    have hbU : b ∈ U :=
      U.add_mem (U.add_mem (U.smul_mem r hbᵢU) (U.smul_mem _ hy)) (U.smul_mem _ hx)
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have ha_eq : a = r • aᵢ + (2 * s * t) • y + (t ^ 2) • x := by
      apply mul_right_cancel₀ hx0
      have h := hQ_eq.symm.trans hQ_i
      rw [hxᵢ_eq, hyᵢ_eq] at h
      simp only [MvPolynomial.smul_eq_C_mul, map_pow, map_mul, map_ofNat] at h ⊢
      have hs2C : (C s : MvPolynomial σ K) ^ 2 = 1 := by rw [← map_pow, hs2, map_one]
      linear_combination h + y ^ 2 * hs2C
    have hP_eq : P = cᵢ • (b * x + y ^ 2) := by
      rw [hP_i, hxᵢ_eq, hyᵢ_eq]
      dsimp only [b]
      simp only [MvPolynomial.smul_eq_C_mul, map_pow, map_mul, map_ofNat]
      have hs2C : (C s : MvPolynomial σ K) ^ 2 = 1 := by rw [← map_pow, hs2, map_one]
      linear_combination (C cᵢ * y ^ 2) * hs2C
    have hind4 : LinearIndependent K ![a, b, x, y] := by
      rw [Fintype.linearIndependent_iff]
      intro w hw
      rw [Fin.sum_univ_four] at hw
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hw
      have h4 := Fintype.linearIndependent_iff.mp hindᵢ
        ![w 0 * r, w 1 * r,
          (w 0 * t ^ 2 + w 1 * t ^ 2 + w 2 - (w 0 * (2 * s * t) + w 1 * (2 * s * t) +
            w 3) * (s * t)) *
            r⁻¹,
          (w 0 * (2 * s * t) + w 1 * (2 * s * t) + w 3) * s] (by
        rw [Fin.sum_univ_four]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [ha_eq] at hw
        rw [hxᵢ_eq, hyᵢ_eq]
        dsimp only [b] at hw
        simp only [MvPolynomial.smul_eq_C_mul, map_add, map_sub, map_mul, map_pow,
          map_ofNat] at hw ⊢
        have hrC : (C r⁻¹ : MvPolynomial σ K) * C r = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hr0, map_one]
        have hs2C : (C s : MvPolynomial σ K) * C s = 1 := by
          rw [← map_mul, ← sq, hs2, map_one]
        linear_combination hw +
          (C (w 0) * C t ^ 2 + C (w 1) * C t ^ 2 + C (w 2) -
            (C (w 0) * (2 * C s * C t) + C (w 1) * (2 * C s * C t) + C (w 3)) * (C s * C t)) *
            x * hrC +
          (C (w 0) * (2 * C s * C t) + C (w 1) * (2 * C s * C t) + C (w 3)) * y * hs2C)
      have hw0 : w 0 = 0 := (mul_eq_zero.mp (h4 0)).resolve_right hr0
      have hw1 : w 1 = 0 := (mul_eq_zero.mp (h4 1)).resolve_right hr0
      have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      have hw3 : w 3 = 0 := by
        have := h4 3; rw [hw0, hw1] at this; simp at this
        exact this.resolve_right hs0
      have hw2 : w 2 = 0 := by
        have := h4 2
        simp only [Matrix.cons_val, hw0, hw1, hw3, zero_mul, add_zero, zero_add, sub_zero] at this
        exact (mul_eq_zero.mp this).resolve_right (inv_ne_zero hr0)
      intro i; fin_cases i <;> assumption
    exact ⟨b, cᵢ, hbU, hcᵢ0, hind4, hP_eq⟩
  exact hres

/-- Helper for `flinear_clean_dependence`: extracts the representation and non-containment of
`R ∈ √(Q, P) ∩ F \ {Q, P}` for one partner `P ∈ FLinearRel F Q ∩ K[U]`. -/
private lemma flinear_clean_dependence_align {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [Finite σ] {δ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    {U : Submodule K (MvPolynomial σ K)} (hU : U ≤ linearForms σ K)
    {Q a x y P R : MvPolynomial σ K}
    (hQ : Q ∈ F2 F) (ha : a ∈ linearForms σ K) (hx : x ∈ U) (hy : y ∈ U) (ha_not : a ∉ U)
    (hQ_eq : Q = a * x + y ^ 2)
    (hP : P ∈ FLinearRel F Q) (hPU : P ∈ Algebra.adjoin K (U : Set (MvPolynomial σ K)))
    (hRF : R ∈ F) (hRQ : R ≠ Q) (hRP : R ≠ P)
    (hRrad : R ∈ (Ideal.span ({Q, P} : Set (MvPolynomial σ K))).radical) :
    ∃ (b : MvPolynomial σ K) (c α β γ : K),
      b ∈ U ∧ c ≠ 0 ∧ LinearIndependent K ![a, b, x, y] ∧
      P = c • (b * x + y ^ 2) ∧
      R ∈ F2 F ∧
      R = α • Q + β • (b * x + y ^ 2) + γ • (y * (a - b)) ∧
      R ∉ Algebra.adjoin K (U : Set (MvPolynomial σ K)) ∧
      R ∈ Algebra.adjoin K ((U ⊔ linSpace Q : Submodule K (MvPolynomial σ K)) : Set _) := by
  classical
  obtain ⟨hQF, hQq, hQirr, hx_lin, hy_lin, hx0, hxy_ind⟩ :=
    ax_add_y_sq_indep hcfg hU hQ ha hx hy hQ_eq
  have ha_in_LQ : a ∈ linSpace Q := by
    have hinfo := quadRank_eq_two_of_mem_FLinearRel hcfg hQ hP
    have hdec : IsQuadDecomp Q 2 ![a, y] ![x, y] :=
      ⟨fun i ↦ by fin_cases i <;> assumption, fun i ↦ by fin_cases i <;> assumption,
        by rw [Fin.sum_univ_two, hQ_eq]; simp [sq]⟩
    rw [hinfo.2.2.1, ← minimal_repr_span_eq_linSpaceOld_of_eq hdec hinfo.1]
    exact Submodule.subset_span (Or.inl ⟨0, rfl⟩)
  have hPF2 : P ∈ F2 F :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP).1).1).1
  obtain ⟨b, cᵢ, hbU, hcᵢ0, hind4, hP_eq⟩ :=
    flinear_clean_dependence_align_P hcfg hU hQ ha hx hy ha_not hQ_eq hP hPU
  have hres : ∃ (b : MvPolynomial σ K) (c α β γ : K),
      b ∈ U ∧ c ≠ 0 ∧ LinearIndependent K ![a, b, x, y] ∧
      P = c • (b * x + y ^ 2) ∧
      R ∈ F2 F ∧
      R = α • Q + β • (b * x + y ^ 2) + γ • (y * (a - b)) ∧
      R ∉ Algebra.adjoin K (U : Set (MvPolynomial σ K)) ∧
      R ∈ Algebra.adjoin K ((U ⊔ linSpace Q : Submodule K (MvPolynomial σ K)) : Set _) := by
    -- Now apply Proposition 3.11 (`radical_span_ax_add_y_sq`)!
    let P' := b * x + y ^ 2
    have hrad_eq : (Ideal.span ({Q, P} : Set (MvPolynomial σ K))).radical =
        Ideal.span ({Q, P', y * (a - b)} : Set (MvPolynomial σ K)) := by
      have hspan_eq : Ideal.span ({Q, P} : Set (MvPolynomial σ K)) = Ideal.span {Q, P'} := by
        apply le_antisymm
        · rw [Ideal.span_le]; rintro z (rfl | rfl)
          · exact Ideal.subset_span (Set.mem_insert _ _)
          · rw [hP_eq, MvPolynomial.smul_eq_C_mul]
            exact Ideal.mul_mem_left _ _
              (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        · rw [Ideal.span_le]; rintro z (rfl | rfl)
          · exact Ideal.subset_span (Set.mem_insert _ _)
          · have heq : P' = cᵢ⁻¹ • P := by rw [hP_eq, inv_smul_smul₀ hcᵢ0]
            rw [heq, MvPolynomial.smul_eq_C_mul]
            exact Ideal.mul_mem_left _ _
              (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      rw [hspan_eq, hQ_eq]
      exact radical_span_ax_add_y_sq ha (hU hbU) hx_lin hy_lin hind4
    rw [hrad_eq] at hRrad
    have hP'q : P' ∈ quadForms σ K := ((hU hbU).mul hx_lin).add (hy_lin.pow 2)
    have hyab_q : y * (a - b) ∈ quadForms σ K := hy_lin.mul (Submodule.sub_mem _ ha (hU hbU))
    -- Degree-2 homogeneous projection: `R` cannot be in `F_1` (`S_1`), so `R ∈ F_2` and
    -- `R ∈ span_K {Q, P', y * (a - b)}`!
    have hR_in_span3 : ∀ {g : MvPolynomial σ K}, g ∈ Ideal.span ({Q, P', y * (a - b)} : Set _) →
        (g ∈ linearForms σ K → g = 0) ∧
        (g ∈ quadForms σ K → ∃ α β γ : K, g = α • Q + β • P' + γ • (y * (a - b))) := by
      intro g hg
      rw [Ideal.mem_span_insert] at hg
      obtain ⟨r₁, g', hg', rfl⟩ := hg
      rw [Ideal.mem_span_pair] at hg'
      obtain ⟨r₂, r₃, rfl⟩ := hg'
      have hQ' : Q.IsHomogeneous 2 := hQq
      have hP'' : P'.IsHomogeneous 2 := hP'q
      have hY' : (y * (a - b)).IsHomogeneous 2 := hyab_q
      refine ⟨fun hlin ↦ ?_, fun hquad ↦ ?_⟩
      · have h1 : homogeneousComponent 1 (r₁ * Q + (r₂ * P' + r₃ * (y * (a - b)))) = 0 := by
          rw [map_add, map_add, hQ'.homogeneousComponent_mul_right r₁ 1,
            hP''.homogeneousComponent_mul_right r₂ 1, hY'.homogeneousComponent_mul_right r₃ 1]
          simp
        rwa [homogeneousComponent_eq_self hlin] at h1
      · have h2 : homogeneousComponent 2 (r₁ * Q + (r₂ * P' + r₃ * (y * (a - b)))) =
            constantCoeff r₁ • Q + constantCoeff r₂ • P' + constantCoeff r₃ • (y * (a - b)) := by
          rw [map_add, map_add, hQ'.homogeneousComponent_mul_right r₁ 2,
            hP''.homogeneousComponent_mul_right r₂ 2, hY'.homogeneousComponent_mul_right r₃ 2]
          simp only [le_refl, ↓reduceIte, Nat.sub_self, homogeneousComponent_zero,
            MvPolynomial.smul_eq_C_mul, MvPolynomial.constantCoeff_eq, add_assoc]
        rw [homogeneousComponent_eq_self hquad] at h2
        exact ⟨constantCoeff r₁, constantCoeff r₂, constantCoeff r₃, h2⟩
    have hRq : R ∈ quadForms σ K := by
      rcases (isDeltaRadSG2Config_iff.mp hcfg).2.2.2.1 R hRF with hR1 | hR2
      · exact (((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 R hRF).ne_zero
          ((hR_in_span3 hRrad).1 hR1)).elim
      · exact hR2
    obtain ⟨α, β, γ, hR_eq⟩ := (hR_in_span3 hRrad).2 hRq
    have hR_notU : R ∉ Algebra.adjoin K (U : Set _) := by
      intro hRU
      have ha_prod : a * (α • x + γ • y) ∈ Algebra.adjoin K (U : Set _) := by
        have heq : a * (α • x + γ • y) =
            R - β • P' - α • y ^ 2 + γ • (y * b) := by
          rw [hR_eq, hQ_eq]
          dsimp only [P']
          simp only [MvPolynomial.smul_eq_C_mul]
          ring
        rw [heq]
        have hP'U : P' ∈ Algebra.adjoin K (U : Set _) :=
          Subalgebra.add_mem _
            (Subalgebra.mul_mem _ (Algebra.subset_adjoin hbU) (Algebra.subset_adjoin hx))
            (Subalgebra.pow_mem _ (Algebra.subset_adjoin hy) 2)
        exact Subalgebra.add_mem _ (Subalgebra.sub_mem _ (Subalgebra.sub_mem _ hRU
          (Subalgebra.smul_mem _ hP'U _))
          (Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Algebra.subset_adjoin hy) 2) _))
          (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (Algebra.subset_adjoin hy)
            (Algebra.subset_adjoin hbU)) _)
      by_cases hcomb0 : α • x + γ • y = 0
      · have h2 := Fintype.linearIndependent_iff.mp hxy_ind ![α, γ] (by
          simpa [Fin.sum_univ_two] using hcomb0)
        have hα0 : α = 0 := h2 0
        have hγ0 : γ = 0 := h2 1
        rw [hα0, hγ0, zero_smul, zero_smul, zero_add, add_zero] at hR_eq
        have hRP_prop : R = (β * cᵢ⁻¹) • P := by
          rw [hR_eq, hP_eq, smul_smul, mul_assoc, inv_mul_cancel₀ hcᵢ0, mul_one]
        have hindRP := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hRF
          (Finset.mem_filter.mp hPF2).1 hRP
        exact (linearIndependent_pair_iff_not_proportional
          ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 R hRF).ne_zero).mp
          hindRP (β * cᵢ⁻¹)⁻¹ (by
            have hβ0 : β ≠ 0 :=
              fun h0 ↦ ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 R hRF).ne_zero (by rw [hR_eq, h0,
                zero_smul])
            have hbc0 : β * cᵢ⁻¹ ≠ 0 := mul_ne_zero hβ0 (inv_ne_zero hcᵢ0)
            rw [hRP_prop, inv_smul_smul₀ hbc0])
      · have ha_old : a ∈ linSpaceOld (a * (α • x + γ • y)) := by
          have ha0 : a ≠ 0 := fun h0 ↦ ha_not (h0 ▸ U.zero_mem)
          have hlin_c : α • x + γ • y ∈ linearForms σ K :=
            Submodule.add_mem _ (Submodule.smul_mem _ _ hx_lin) (Submodule.smul_mem _ _ hy_lin)
          have hrk1 : quadRank (a * (α • x + γ • y)) = 1 :=
            (quadRank_eq_one_iff (mul_mem_quadForms ha hlin_c)).mpr
              ⟨mul_ne_zero ha0 hcomb0, a, ha, α • x + γ • y, hlin_c, rfl⟩
          have hdec : IsQuadDecomp (a * (α • x + γ • y)) 1 ![a] ![α • x + γ • y] :=
            ⟨fun i ↦ by fin_cases i; exact ha, fun i ↦ by fin_cases i; exact hlin_c, by simp⟩
          rw [← minimal_repr_span_eq_linSpaceOld_of_eq hdec hrk1]
          exact Submodule.subset_span (Or.inl ⟨0, rfl⟩)
        exact ha_not (linSpaceOld_le_of_mem_adjoin hU ha_prod ha_old)
    have hR_in_aug : R ∈ Algebra.adjoin K
        ((U ⊔ linSpace Q : Submodule K (MvPolynomial σ K)) : Set _) := by
      have ha_a : a ∈ Algebra.adjoin K ((U ⊔ linSpace Q : Submodule K _) : Set _) :=
        Algebra.subset_adjoin (Submodule.mem_sup_right ha_in_LQ)
      have hx_a : x ∈ Algebra.adjoin K ((U ⊔ linSpace Q : Submodule K _) : Set _) :=
        Algebra.subset_adjoin (Submodule.mem_sup_left hx)
      have hy_a : y ∈ Algebra.adjoin K ((U ⊔ linSpace Q : Submodule K _) : Set _) :=
        Algebra.subset_adjoin (Submodule.mem_sup_left hy)
      have hb_a : b ∈ Algebra.adjoin K ((U ⊔ linSpace Q : Submodule K _) : Set _) :=
        Algebra.subset_adjoin (Submodule.mem_sup_left hbU)
      have hQ_a : Q ∈ Algebra.adjoin K ((U ⊔ linSpace Q : Submodule K _) : Set _) :=
        Algebra.adjoin_mono (fun _ h ↦ Submodule.mem_sup_right h) (mem_adjoin_linSpace hQq)
      rw [hR_eq]; dsimp only [P']
      exact Subalgebra.add_mem _
        (Subalgebra.add_mem _
          (Subalgebra.smul_mem _ hQ_a α)
          (Subalgebra.smul_mem _ (Subalgebra.add_mem _ (Subalgebra.mul_mem _ hb_a hx_a)
            (Subalgebra.pow_mem _ hy_a 2)) β))
        (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ hy_a (Subalgebra.sub_mem _ ha_a hb_a)) γ)
    exact ⟨b, cᵢ, α, β, γ, hbU, hcᵢ0, hind4, hP_eq, Finset.mem_filter.mpr ⟨hRF, hRq⟩,
      hR_eq, hR_notU, hR_in_aug⟩
  exact hres

/-- **Claim (, `flinear.tex:36-74`)**:
let `U ≤ S_1`, `Q = a * x + y ^ 2` with `x, y ∈ U`, `a ∉ U`, `P₁ ≠ P₂ ∈ FLinearRel F Q` with
`P₁, P₂ ∈ K[U]`, and `R₁ ∈ √(Q, P₁) ∩ F \ {Q, P₁}`, `R₂ ∈ √(Q, P₂) ∩ F \ {Q, P₂}`.
Then `R₁, R₂ ∈ F_2`, `R₁ ≠ R₂`, `R₁ ∉ K[U]`, `R₂ ∉ K[U]`, and `R₁, R₂ ∈ K[U ⊔ linSpace Q]`. -/
theorem flinear_clean_dependence {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Finite σ]
    {δ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    {U : Submodule K (MvPolynomial σ K)} (hU : U ≤ linearForms σ K)
    {Q a x y P₁ P₂ R₁ R₂ : MvPolynomial σ K}
    (hQ : Q ∈ F2 F) (ha : a ∈ linearForms σ K) (hx : x ∈ U) (hy : y ∈ U) (ha_not : a ∉ U)
    (hQ_eq : Q = a * x + y ^ 2)
    (hP₁ : P₁ ∈ FLinearRel F Q) (hP₂ : P₂ ∈ FLinearRel F Q) (hP12 : P₁ ≠ P₂)
    (hP₁_U : P₁ ∈ Algebra.adjoin K (U : Set (MvPolynomial σ K)))
    (hP₂_U : P₂ ∈ Algebra.adjoin K (U : Set (MvPolynomial σ K)))
    (hR₁F : R₁ ∈ F) (hR₁Q : R₁ ≠ Q) (hR₁P₁ : R₁ ≠ P₁)
    (hR₁_rad : R₁ ∈ (Ideal.span ({Q, P₁} : Set (MvPolynomial σ K))).radical)
    (hR₂F : R₂ ∈ F) (hR₂Q : R₂ ≠ Q) (hR₂P₂ : R₂ ≠ P₂)
    (hR₂_rad : R₂ ∈ (Ideal.span ({Q, P₂} : Set (MvPolynomial σ K))).radical) :
    R₁ ∈ F2 F ∧ R₂ ∈ F2 F ∧ R₁ ≠ R₂ ∧
      R₁ ∉ Algebra.adjoin K (U : Set (MvPolynomial σ K)) ∧
      R₂ ∉ Algebra.adjoin K (U : Set (MvPolynomial σ K)) ∧
      R₁ ∈ Algebra.adjoin K ((U ⊔ linSpace Q : Submodule K (MvPolynomial σ K)) : Set _) ∧
      R₂ ∈ Algebra.adjoin K ((U ⊔ linSpace Q : Submodule K (MvPolynomial σ K)) : Set _) := by
  classical
  obtain ⟨hQF, hQq, hQirr, hx_lin, hy_lin, hx0, hxy_ind⟩ :=
    ax_add_y_sq_indep hcfg hU hQ ha hx hy hQ_eq
  obtain ⟨b, c₁, α₁, β₁, δ₁, hbU, hc₁0, hindb, hP₁_eq, hR₁F2, hR₁_eq, hR₁_notU, hR₁_aug⟩ :=
    flinear_clean_dependence_align hcfg hU hQ ha hx hy ha_not hQ_eq hP₁ hP₁_U hR₁F hR₁Q hR₁P₁
      hR₁_rad
  obtain ⟨c, c₂, α₂, β₂, δ₂, hcU, hc₂0, -, hP₂_eq, hR₂F2, hR₂_eq, hR₂_notU, hR₂_aug⟩ :=
    flinear_clean_dependence_align hcfg hU hQ ha hx hy ha_not hQ_eq hP₂ hP₂_U hR₂F hR₂Q hR₂P₂
      hR₂_rad
  refine ⟨hR₁F2, hR₂F2, ?_, hR₁_notU, hR₂_notU, hR₁_aug, hR₂_aug⟩
  -- Prove `R₁ ≠ R₂` (`flinear.tex:61-73`)!
  rintro rfl
  have hdiff_U : a * ((α₁ - α₂) • x + (δ₁ - δ₂) • y) ∈ Algebra.adjoin K (U : Set _) := by
    have heq : a * ((α₁ - α₂) • x + (δ₁ - δ₂) • y) =
        ((β₂ - β₁) + (α₂ - α₁)) • y ^ 2 + (β₂ • c - β₁ • b) * x + y * (δ₁ • b - δ₂ • c) := by
      have h := hR₁_eq.symm.trans hR₂_eq
      rw [hQ_eq] at h
      simp only [MvPolynomial.smul_eq_C_mul, map_sub, map_add] at h ⊢
      linear_combination h
    rw [heq]
    have hx_a : x ∈ Algebra.adjoin K (U : Set _) := Algebra.subset_adjoin hx
    have hy_a : y ∈ Algebra.adjoin K (U : Set _) := Algebra.subset_adjoin hy
    have hb_a : b ∈ Algebra.adjoin K (U : Set _) := Algebra.subset_adjoin hbU
    have hc_a : c ∈ Algebra.adjoin K (U : Set _) := Algebra.subset_adjoin hcU
    exact Subalgebra.add_mem _
      (Subalgebra.add_mem _ (Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hy_a 2) _)
        (Subalgebra.mul_mem _ (Subalgebra.sub_mem _ (Subalgebra.smul_mem _ hc_a _)
          (Subalgebra.smul_mem _ hb_a _)) hx_a))
      (Subalgebra.mul_mem _ hy_a (Subalgebra.sub_mem _ (Subalgebra.smul_mem _ hb_a _)
        (Subalgebra.smul_mem _ hc_a _)))
  have hcomb0 : (α₁ - α₂) • x + (δ₁ - δ₂) • y = 0 := by
    by_contra hne
    have ha0 : a ≠ 0 := fun h0 ↦ ha_not (h0 ▸ U.zero_mem)
    have hlin_c : (α₁ - α₂) • x + (δ₁ - δ₂) • y ∈ linearForms σ K :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ hx_lin) (Submodule.smul_mem _ _ hy_lin)
    have hrk1 : quadRank (a * ((α₁ - α₂) • x + (δ₁ - δ₂) • y)) = 1 :=
      (quadRank_eq_one_iff (mul_mem_quadForms ha hlin_c)).mpr
        ⟨mul_ne_zero ha0 hne, a, ha, (α₁ - α₂) • x + (δ₁ - δ₂) • y, hlin_c, rfl⟩
    have hdec : IsQuadDecomp (a * ((α₁ - α₂) • x + (δ₁ - δ₂) • y)) 1
        ![a] ![(α₁ - α₂) • x + (δ₁ - δ₂) • y] :=
      ⟨fun i ↦ by fin_cases i; exact ha, fun i ↦ by fin_cases i; exact hlin_c, by simp⟩
    have ha_old : a ∈ linSpaceOld (a * ((α₁ - α₂) • x + (δ₁ - δ₂) • y)) := by
      rw [← minimal_repr_span_eq_linSpaceOld_of_eq hdec hrk1]
      exact Submodule.subset_span (Or.inl ⟨0, rfl⟩)
    exact ha_not (linSpaceOld_le_of_mem_adjoin hU hdiff_U ha_old)
  have h2 := Fintype.linearIndependent_iff.mp hxy_ind ![α₁ - α₂, δ₁ - δ₂] (by
    simpa [Fin.sum_univ_two] using hcomb0)
  have hαeq : α₁ = α₂ := sub_eq_zero.mp (h2 0)
  have hδeq : δ₁ = δ₂ := sub_eq_zero.mp (h2 1)
  subst hαeq
  subst hδeq
  have hxy_rel : x * (β₁ • b - β₂ • c) = y * (δ₁ • (b - c) - (β₁ - β₂) • y) := by
    have h := hR₁_eq.symm.trans hR₂_eq
    simp only [MvPolynomial.smul_eq_C_mul, map_sub] at h ⊢
    linear_combination h
  have hxp : Prime x := UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (irreducible_of_mem_linearForms hx_lin hx0)
  have hnot_xdvd_y : ¬ x ∣ y := fun hd ↦ by
    obtain ⟨c, hc⟩ := exists_smul_of_dvd_linearForm hx_lin hx0 hy_lin hd
    exact (linearIndependent_pair_iff_not_proportional hx0).mp hxy_ind c hc
  have hxdvd : x ∣ δ₁ • (b - c) - (β₁ - β₂) • y :=
    (hxp.dvd_or_dvd ⟨β₁ • b - β₂ • c, hxy_rel.symm⟩).resolve_left hnot_xdvd_y
  have hprop_x : ∀ z ∈ linearForms σ K, x ∣ z → ∃ t : K, z = t • x :=
    fun _ hz hd ↦ exists_smul_of_dvd_linearForm hx_lin hx0 hz hd
  obtain ⟨t, ht⟩ := hprop_x _
    (Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hU hbU) (hU hcU)))
      (Submodule.smul_mem _ _ hy_lin)) hxdvd
  have hleft_eq : β₁ • b - β₂ • c = t • y := by
    apply mul_left_cancel₀ hx0
    rw [hxy_rel, ht]
    simp only [MvPolynomial.smul_eq_C_mul]
    ring
  -- Eliminate `c` from `β₁ b - β₂ c = t y` and `δ₁ (b - c) - (β₁ - β₂) y = t x`:
  -- `(β₁ δ₁ - β₂ δ₁) b + (β₂ (β₁ - β₂) - δ₁ t) y + (β₂ t) x = 0`, contradicting `hindb`!
  have hdep_bxy : (δ₁ * (β₁ - β₂)) • b + (β₂ * t) • x + (β₂ * (β₁ - β₂) - δ₁ * t) • y = 0 := by
    simp only [MvPolynomial.smul_eq_C_mul, map_sub, map_mul] at hleft_eq ht ⊢
    linear_combination C δ₁ * hleft_eq - C β₂ * ht
  have h4 := Fintype.linearIndependent_iff.mp hindb
    ![0, δ₁ * (β₁ - β₂), β₂ * t, β₂ * (β₁ - β₂) - δ₁ * t] (by
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul, zero_add]
      exact hdep_bxy)
  have hβ12_0 : β₁ = β₂ := by
    by_contra hne
    have hδ1_0 : δ₁ = 0 := (mul_eq_zero.mp (h4 1)).resolve_right (sub_ne_zero.mpr hne)
    have hβ2_0 : β₂ = 0 := by
      have h3 : β₂ * (β₁ - β₂) - δ₁ * t = 0 := h4 3
      rw [hδ1_0, zero_mul, sub_zero] at h3
      exact (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr hne)
    -- Then `δ₁ = 0`, `β₂ = 0`, so `R₁ = α₁ Q`, contradicting `R₁ ≠ Q`!
    rw [hβ2_0, hδ1_0, zero_smul, zero_smul, add_zero, add_zero] at hR₂_eq
    have hα₂0 : α₁ ≠ 0 :=
      fun h0 ↦ ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 R₁ hR₁F).ne_zero (by rw [hR₂_eq, h0,
        zero_smul])
    have hindRQ := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hR₁F hQF hR₁Q
    exact (linearIndependent_pair_iff_not_proportional
      ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 R₁ hR₁F).ne_zero).mp
      hindRQ α₁⁻¹ (by rw [hR₂_eq, inv_smul_smul₀ hα₂0])
  -- Now `β₁ = β₂`! If `β₁ = 0`, then `hleft_eq` gives `t = 0`, hence `δ₁ (b - c) = 0`, and `δ₁ ≠ 0`
  -- (since `P₁ ∉ FSpanRel F Q`!), forcing `b = c`, contradicting `P₁ ≠ P₂`!
  have hδ1_ne : δ₁ ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hR₁_eq
    have hnot_sp : P₁ ∉ FSpanRel F Q :=
      fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP₁).1).2 (Finset.mem_union_left _ h)
    apply hnot_sp
    refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hP₁).1).1,
      R₁, hR₁F, hR₁Q, hR₁P₁, ?_⟩
    rw [hR₁_eq]
    have hP'_in : b * x + y ^ 2 ∈ Ideal.span ({Q, P₁} : Set _) := by
      have heq : b * x + y ^ 2 = c₁⁻¹ • P₁ := by rw [hP₁_eq, inv_smul_smul₀ hc₁0]
      rw [heq, MvPolynomial.smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hQ_in : α₁ • Q ∈ Ideal.span ({Q, P₁} : Set (MvPolynomial σ K)) := by
      rw [MvPolynomial.smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
    have hP_in : β₁ • (b * x + y ^ 2) ∈ Ideal.span ({Q, P₁} : Set (MvPolynomial σ K)) := by
      rw [MvPolynomial.smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _ hP'_in
    exact Ideal.add_mem _ hQ_in hP_in
  have ht0 : t = 0 := by
    have h3 : β₂ * (β₁ - β₂) - δ₁ * t = 0 := h4 3
    rw [hβ12_0, sub_self, mul_zero, zero_sub, neg_eq_zero] at h3
    exact (mul_eq_zero.mp h3).resolve_left hδ1_ne
  rw [hβ12_0, sub_self, zero_smul, sub_zero, ht0, zero_smul] at ht
  have hbc : b = c := sub_eq_zero.mp ((smul_eq_zero.mp ht).resolve_left hδ1_ne)
  have hindP12 := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg
    (Finset.mem_filter.mp (Finset.mem_filter.mp
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP₁).1).1).1).1
    (Finset.mem_filter.mp (Finset.mem_filter.mp
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP₂).1).1).1).1 hP12
  exact (linearIndependent_pair_iff_not_proportional
    ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 P₁ (Finset.mem_filter.mp (Finset.mem_filter.mp
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP₁).1).1).1).1).ne_zero).mp
    hindP12 (c₂ * c₁⁻¹) (by rw [hP₁_eq, hP₂_eq, hbc, smul_smul, mul_assoc, inv_mul_cancel₀ hc₁0,
      mul_one])


end LinearStructureSec

end Papers.arxiv_2203_05532

end
