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
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlling `F_span` (`fspan.tex`, §5.4)

Formalizes Subsection 5.4 (`fspan.tex`) of `arXiv:2203.05532`:

* `F2Univ` (`\cH`) and `F2NonUniv` (`\cG`): quadratic forms in `F_2` that are in `K[W]` or
  univariate over `W`, versus the complement.
* **Proposition**: `fspan_two_far_triples` (standard Lean axioms).
* **Proposition**: `fspan_one_two_close_triples` (standard Lean
  axioms).
* **Lemma**: `control_FSpan` (depends on `[DSW14]` via
  `exists_spanning_subset_of_linear_sg`).
-/

public section

noncomputable section

universe u v

namespace Papers.arxiv_2203_05532

open MvPolynomial PaperLib Module

section SpanControlSec

/-- Subset `\cH ⊆ F_2` of quadratic forms in `F_2` that lie in `W.subalgebra` or are univariate
over `W` (`fspan.tex:6`). -/
@[expose]
def F2Univ {σ K : Type*} [CommRing K] (W : GradedPair σ K) (F : Finset (MvPolynomial σ K)) :
    Finset (MvPolynomial σ K) := by
  classical
  exact (F2 F).filter fun Q ↦ Q ∈ W.subalgebra ∨ IsUnivariateOver W Q

/-- Complement `\cG = F_2 \ \cH` (`fspan.tex:6`). -/
@[expose]
def F2NonUniv {σ K : Type*} [CommRing K] (W : GradedPair σ K) (F : Finset (MvPolynomial σ K)) :
    Finset (MvPolynomial σ K) := by
  classical
  exact F2 F \ F2Univ W F

/-- Helper: a singleton span in a vector space has finrank at most `1`. -/
private lemma finrank_span_singleton_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (v : V) : Module.finrank K (K ∙ v) ≤ 1 := by
  by_cases hv : v = 0
  · subst hv; rw [Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
  · exact (finrank_span_singleton hv).le

/-- Helper: every `Q ∈ F2Univ W F` has `quadDist W Q ≤ 1`. -/
private lemma quadDist_le_one_of_mem_F2Univ {σ K : Type*} [CommRing K]
    {W : GradedPair σ K} {F : Finset (MvPolynomial σ K)} {Q : MvPolynomial σ K}
    (hQ : Q ∈ F2Univ W F) : quadDist W Q ≤ 1 := by
  classical
  have hQq : Q ∈ quadForms σ K := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).2
  rcases (Finset.mem_filter.mp hQ).2 with hW | huniv
  · rw [(quadDist_eq_zero_iff W hQq).mpr hW]; omega
  · have := ((isUnivariateOver_quad_iff W hQq).mp huniv).1; omega

/-- Helper: if `Q ∈ S_2`, `quadDist W Q ≤ 4`, and `Module.finrank K (relLinQuot W Q) = 1`, then
`quadDist W Q = 1` (and hence `IsUnivariateOver W Q`). -/
theorem quadDist_eq_one_of_finrank_relLinQuot_eq_one {σ K : Type*} [Field K]
    {W : GradedPair σ K} (hrob : IsRobustSpace 17 W)
    {Q : MvPolynomial σ K} (hQq : Q ∈ quadForms σ K)
    (hd4 : quadDist W Q ≤ 4) (hdim1 : Module.finrank K (relLinQuot W Q) = 1) :
    quadDist W Q = 1 ∧ IsUnivariateOver W Q := by
  have hne0 : quadDist W Q ≠ 0 := by
    intro h0
    rw [relLinQuot_of_quadDist_eq_zero W hQq h0, finrank_bot] at hdim1
    omega
  have : Module.Finite K (relLinQuot W Q) := (finrank_relLinQuot_le_eight W Q).1
  have : FiniteDimensional K (relLinQuot W Q) := inferInstance
  let b := Module.finBasisOfFinrankEq K (relLinQuot W Q) hdim1
  obtain ⟨⟨z, hz⟩, hz_mk⟩ := Submodule.Quotient.mk_surjective _ (b 0 : LinearQuot W)
  have hspan : relLinQuot W Q = K ∙ W.toLinearQuot hz := by
    have htop : (⊤ : Submodule K (relLinQuot W Q)) = K ∙ b 0 := by
      rw [← b.span_eq]; congr 1; ext x; simp [eq_comm]
    apply le_antisymm
    · intro x hx
      have ht : (⟨x, hx⟩ : relLinQuot W Q) ∈ (⊤ : Submodule K (relLinQuot W Q)) := trivial
      rw [htop] at ht
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ht
      have hval := congrArg Subtype.val hc
      change c • (b 0 : LinearQuot W) = x at hval
      rw [← hz_mk] at hval
      exact hval ▸ Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_singleton_le_iff_mem]
      change Submodule.Quotient.mk ⟨z, hz⟩ ∈ relLinQuot W Q
      rw [hz_mk]; exact (b 0).2
  obtain ⟨F₀, hF₀_alg, hF₀q, hF₀_rk⟩ := exists_quadDist_repr W hQq
  have hrel := relLinSpace_of_mem_quadForms_le_four (by omega) hrob hQq hd4 hF₀_alg hF₀q hF₀_rk
  have hquot := relLinQuot_eq_map_linSpaceOld W hQq hF₀q hd4 hrel.1
  have hE_q : Q - F₀ ∈ quadForms σ K := Submodule.sub_mem _ hQq hF₀q
  have hlin_le : linSpaceOld (Q - F₀) ≤ W.V₁ ⊔ (K ∙ z) := by
    intro u hu
    have hu_lin : u ∈ linearForms σ K := linSpaceOld_le_linearForms hE_q hu
    have hu_q : W.toLinearQuot hu_lin ∈ relLinQuot W Q := by
      rw [hquot]; exact ⟨⟨u, hu_lin⟩, hu, rfl⟩
    rw [hspan] at hu_q
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu_q
    have hsub_lin := Submodule.sub_mem _ hu_lin (Submodule.smul_mem _ c hz)
    have hsubV : u - c • z ∈ W.V₁ := by
      rw [← W.toLinearQuot_eq_zero_iff hsub_lin]
      change W.mkLinearQuot (⟨u, hu_lin⟩ - c • ⟨z, hz⟩) = 0
      rw [map_sub, map_smul]; exact sub_eq_zero.mpr hc.symm
    have heq : u = (u - c • z) + c • z := by abel
    rw [heq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hsubV)
      (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self z)))
  obtain ⟨fa, fb, ha, hb, hE_eq⟩ := exists_quadRank_repr hE_q
  have ha_in : ∀ i, fa i ∈ W.V₁ ⊔ (K ∙ z) := fun i ↦
    hlin_le (minimal_repr_span_eq_linSpaceOld ⟨ha, hb, hE_eq⟩ ▸
      Submodule.subset_span (Or.inl ⟨i, rfl⟩))
  have hb_in : ∀ i, fb i ∈ W.V₁ ⊔ (K ∙ z) := fun i ↦
    hlin_le (minimal_repr_span_eq_linSpaceOld ⟨ha, hb, hE_eq⟩ ▸
      Submodule.subset_span (Or.inr ⟨i, rfl⟩))
  have hsplit : ∀ u ∈ W.V₁ ⊔ (K ∙ z), ∃ v ∈ W.V₁, ∃ c : K, u = v + c • z := by
    intro u hu
    rcases Submodule.mem_sup.mp hu with ⟨v, hv, w, hw, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨v, hv, c, rfl⟩
  choose va hva ca hca using fun i ↦ hsplit (fa i) (ha_in i)
  choose vb hvb cb hcb using fun i ↦ hsplit (fb i) (hb_in i)
  let G₀ : MvPolynomial σ K := ∑ i, va i * vb i
  let w : MvPolynomial σ K := ∑ i, (ca i • vb i + cb i • va i + (ca i * cb i) • z)
  have hG₀_alg : G₀ ∈ W.subalgebra :=
    W.adjoin_V₁_le_subalgebra (Subalgebra.sum_mem _ fun i _ ↦
      Subalgebra.mul_mem _ (Algebra.subset_adjoin (hva i)) (Algebra.subset_adjoin (hvb i)))
  have hG₀q : G₀ ∈ quadForms σ K :=
    Submodule.sum_mem _ fun i _ ↦ mul_mem_quadForms (W.hV₁ (hva i)) (W.hV₁ (hvb i))
  have hw_lin : w ∈ linearForms σ K :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (W.hV₁ (hvb i)))
        (Submodule.smul_mem _ _ (W.hV₁ (hva i))))
      (Submodule.smul_mem _ _ hz)
  have hE_split : Q - F₀ = G₀ + z * w := by
    rw [hE_eq]; dsimp only [G₀, w]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hca i, hcb i]
    simp only [MvPolynomial.smul_eq_C_mul, map_mul]
    ring
  have hle1 : quadDist W Q ≤ 1 := by
    have h1 := quadDist_le_of_mem W Q (Subalgebra.add_mem _ hF₀_alg hG₀_alg)
      (Submodule.add_mem _ hF₀q hG₀q)
    have hsub : Q - (F₀ + G₀) = z * w := by linear_combination hE_split
    rw [hsub] at h1
    exact h1.trans (quadRank_mul_le_one hz hw_lin)
  have hd1 : quadDist W Q = 1 := by omega
  exact ⟨hd1, (isUnivariateOver_quad_iff W hQq).mpr ⟨hd1, hdim1⟩⟩

/-- Helper: if `Q ∉ U.subalgebra` has `Q - Q₀ = z * (c • z + v)` (`Q₀ ∈ U.subalgebra ∩ S_2`,
`z ∈ S_1`, `v ∈ U.V₁`), then `IsUnivariateOver U Q`. -/
private lemma isUnivariateOver_of_sub_eq_mul {σ K : Type*} [Field K]
    {U : GradedPair σ K} (hUrob : IsRobustSpace 17 U)
    {Q Q₀ z v : MvPolynomial σ K} {c : K}
    (hQq : Q ∈ quadForms σ K) (hQU : Q ∉ U.subalgebra)
    (hQ₀_alg : Q₀ ∈ U.subalgebra) (hQ₀q : Q₀ ∈ quadForms σ K)
    (hz : z ∈ linearForms σ K) (hvU : v ∈ U.V₁)
    (hsub : Q - Q₀ = z * (c • z + v)) : IsUnivariateOver U Q := by
  have hzv_lin : c • z + v ∈ linearForms σ K :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hz) (U.hV₁ hvU)
  have hzw_ne : z * (c • z + v) ≠ 0 := by
    intro h0; exact hQU (sub_eq_zero.mp (hsub.trans h0) ▸ hQ₀_alg)
  have hzw_rk : quadRank (Q - Q₀) = 1 := by
    rw [hsub]
    exact (quadRank_eq_one_iff (mul_mem_quadForms hz hzv_lin)).mpr ⟨hzw_ne, z, hz, _, hzv_lin, rfl⟩
  have hd1 : quadDist U Q = 1 := by
    have hle := quadDist_le_of_mem U Q hQ₀_alg hQ₀q
    have hne0 : quadDist U Q ≠ 0 := fun h0 ↦ hQU ((quadDist_eq_zero_iff U hQq).mp h0)
    omega
  have hrel := relLinSpace_of_mem_quadForms_le_one (by omega) hUrob hQq (le_of_eq hd1)
    hQ₀_alg hQ₀q (hd1.symm ▸ hzw_rk)
  have hquot := relLinQuot_eq_map_linSpaceOld U hQq hQ₀q (by omega) hrel
  have hdec : IsQuadDecomp (Q - Q₀) 1 ![z] ![c • z + v] :=
    ⟨fun i ↦ by fin_cases i; exact hz, fun i ↦ by fin_cases i; exact hzv_lin, by simpa using hsub⟩
  have hold : linSpaceOld (Q - Q₀) = Submodule.span K ({z, c • z + v} : Set _) := by
    rw [← minimal_repr_span_eq_linSpaceOld_of_eq hdec hzw_rk]
    congr 1; ext q
    simp only [Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inr ⟨0, rfl⟩
  have hquot_le : relLinQuot U Q ≤ K ∙ U.toLinearQuot hz := by
    rw [hquot]
    rintro _ ⟨⟨u, hu⟩, hu_old, rfl⟩
    rw [hold] at hu_old
    obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp hu_old
    have h1 : (⟨u, hu⟩ : linearForms σ K) =
        (c₁ + c₂ * c) • ⟨z, hz⟩ + c₂ • ⟨v, U.hV₁ hvU⟩ := by
      apply Subtype.ext; change u = (c₁ + c₂ * c) • z + c₂ • v
      change c₁ • z + c₂ • (c • z + v) = u at hc
      rw [← hc, smul_add, smul_smul, add_smul]; abel
    have hv0 : U.mkLinearQuot ⟨v, U.hV₁ hvU⟩ = 0 := (U.toLinearQuot_eq_zero_iff (U.hV₁ hvU)).mpr hvU
    rw [h1, map_add, map_smul, map_smul, hv0, smul_zero, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hdim_ge : 1 ≤ Module.finrank K (relLinQuot U Q) :=
    (one_le_finrank_relLinQuot_iff U (Or.inr hQq)).mpr
      ⟨1, le_rfl, by norm_num, isFormClose_iff.mpr (Or.inr
        ((isQuadClose_iff_quadDist_eq U 1 Q).mpr ⟨hQq, hd1⟩))⟩
  have : FiniteDimensional K (K ∙ U.toLinearQuot hz) :=
    FiniteDimensional.span_of_finite K (Set.toFinite _)
  have hdim_le : Module.finrank K (relLinQuot U Q) ≤ 1 :=
    (Submodule.finrank_mono hquot_le).trans (finrank_span_singleton_le _)
  exact (isUnivariateOver_quad_iff U hQq).mpr ⟨hd1, by omega⟩

/-- Helper: monotonicity of `F2Univ` under `W.subalgebra ≤ U.subalgebra` and `W.V₁ ≤ U.V₁`. -/
theorem F2Univ_subset_of_le {σ K : Type*} [Field K]
    {W U : GradedPair σ K} (hWrob : IsRobustSpace 17 W) (hUrob : IsRobustSpace 17 U)
    (halg : W.subalgebra ≤ U.subalgebra) (hV₁ : W.V₁ ≤ U.V₁)
    (F : Finset (MvPolynomial σ K)) :
    F2Univ W F ⊆ F2Univ U F := by
  classical
  intro Q hQ
  have hQF2 : Q ∈ F2 F := (Finset.mem_filter.mp hQ).1
  have hQq : Q ∈ quadForms σ K := (Finset.mem_filter.mp hQF2).2
  refine Finset.mem_filter.mpr ⟨hQF2, ?_⟩
  rcases (Finset.mem_filter.mp hQ).2 with hQW | huniv
  · exact Or.inl (halg hQW)
  · by_cases hQU : Q ∈ U.subalgebra
    · exact Or.inl hQU
    · refine Or.inr ?_
      obtain ⟨z, hz, -, hspan⟩ := (univariate_quad_decomp (by omega) hWrob hQq huniv).1
      obtain ⟨Q₀, hQ₀_alg, hQ₀q, α, v, hvW, hQ_eq, -, -⟩ :=
        (univariate_quad_decomp (by omega) hWrob hQq huniv).2 hz hspan
      exact isUnivariateOver_of_sub_eq_mul hUrob hQq hQU (halg hQ₀_alg) hQ₀q hz (hV₁ hvW)
        (by rw [hQ_eq]; ring)

/-- **Proposition (, `fspan.tex:9-36`)**:
if `Q ∈ FSpan F (δ / 10)` is `2`-far from `W`, then either:
1. there exist `t ≥ (δ / 10) * F.card / 3` and injective `f : Fin t → F2Univ W F`,
   `g : Fin t → F2NonUniv W F` with `g i ∈ span {Q, f i}` (`f i, g i, Q` distinct), OR
2. at least `(δ / 10) * F.card / 3` forms `P ∈ F2NonUniv W F \ {Q}` satisfy
   `∃ R ∈ F2NonUniv W F, R ≠ Q ∧ R ≠ P ∧ R ∈ span {Q, P}`. -/
theorem fspan_two_far_triples {σ K : Type*} [Field K] {δ : ℝ} {F : Finset (MvPolynomial σ K)}
    (hcfg : IsDeltaRadSG2Config δ F) (W : GradedPair σ K)
    {Q : MvPolynomial σ K} (hQ : Q ∈ FSpan F (δ / 10)) (hfar : IsQuadFar W 2 Q)
    [DecidablePred fun P ↦ P ≠ Q ∧ ∃ R ∈ F2NonUniv W F,
      R ≠ Q ∧ R ≠ P ∧ R ∈ Submodule.span K ({Q, P} : Set (MvPolynomial σ K))] :
    (∃ (t : ℕ) (f g : Fin t → MvPolynomial σ K),
        (δ / 10) * (F.card : ℝ) / 3 ≤ (t : ℝ) ∧
        Function.Injective f ∧ Function.Injective g ∧
        ∀ i : Fin t, f i ∈ F2Univ W F ∧ g i ∈ F2NonUniv W F ∧
          f i ≠ Q ∧ g i ≠ Q ∧ g i ≠ f i ∧
          g i ∈ Submodule.span K ({Q, f i} : Set (MvPolynomial σ K))) ∨
      (δ / 10) * (F.card : ℝ) / 3 ≤
        (((F2NonUniv W F).filter fun P ↦ P ≠ Q ∧ ∃ R ∈ F2NonUniv W F,
          R ≠ Q ∧ R ≠ P ∧ R ∈ Submodule.span K ({Q, P} : Set (MvPolynomial σ K))).card : ℝ) := by
  classical
  set ε := δ / 10
  have hQF2 : Q ∈ F2 F := (Finset.mem_filter.mp hQ).1
  have hQF : Q ∈ F := (Finset.mem_filter.mp hQF2).1
  have hQq : Q ∈ quadForms σ K := (Finset.mem_filter.mp hQF2).2
  have hQ0 : Q ≠ 0 := ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 Q hQF).ne_zero
  have hsp_ge : ε * (F.card : ℝ) ≤ ((FSpanRel F Q).card : ℝ) := (Finset.mem_filter.mp hQ).2
  -- Key observation: `Q` cannot lie in `Submodule.span K {A, B}` for any `A, B ∈ F2Univ W F`!
  have hnot_span_univ : ∀ {A B : MvPolynomial σ K}, A ∈ F2Univ W F → B ∈ F2Univ W F →
      Q ∉ Submodule.span K ({A, B} : Set (MvPolynomial σ K)) := by
    intro A B hA hB hQsp
    obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp hQsp
    have hAq : A ∈ quadForms σ K := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
    have hBq : B ∈ quadForms σ K := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
    obtain ⟨A₀, hA₀_alg, hA₀q, hA₀_rk⟩ := exists_quadDist_repr W hAq
    obtain ⟨B₀, hB₀_alg, hB₀q, hB₀_rk⟩ := exists_quadDist_repr W hBq
    have hAd := quadDist_le_one_of_mem_F2Univ hA
    have hBd := quadDist_le_one_of_mem_F2Univ hB
    have hQ₀_alg : c₁ • A₀ + c₂ • B₀ ∈ W.subalgebra :=
      Subalgebra.add_mem _ (Subalgebra.smul_mem _ hA₀_alg _) (Subalgebra.smul_mem _ hB₀_alg _)
    have hQ₀q : c₁ • A₀ + c₂ • B₀ ∈ quadForms σ K :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ hA₀q) (Submodule.smul_mem _ _ hB₀q)
    have hgt2 : 2 < quadRank (Q - (c₁ • A₀ + c₂ • B₀)) :=
      (isQuadFar_iff W 2 hQq).mp hfar _ hQ₀_alg hQ₀q
    have hle2 : quadRank (Q - (c₁ • A₀ + c₂ • B₀)) ≤ 2 := by
      have heq : Q - (c₁ • A₀ + c₂ • B₀) = c₁ • (A - A₀) + c₂ • (B - B₀) := by
        rw [← hc, smul_sub, smul_sub]; abel
      rw [heq]
      have h1 := quadRank_add_le
        (Submodule.smul_mem _ c₁ (Submodule.sub_mem _ hAq hA₀q))
        (Submodule.smul_mem _ c₂ (Submodule.sub_mem _ hBq hB₀q))
      have h2 := quadRank_smul_le c₁ (Submodule.sub_mem _ hAq hA₀q)
      have h3 := quadRank_smul_le c₂ (Submodule.sub_mem _ hBq hB₀q)
      omega
    omega
  -- Choose third form `Rof P ∈ F2 F` for each `P ∈ FSpanRel F Q`.
  let Rof : MvPolynomial σ K → MvPolynomial σ K := fun P ↦
    if hP : P ∈ FSpanRel F Q then
      Classical.choose (exists_third_in_span_of_mem_FSpanRel hcfg hQF2 hP)
    else 0
  have hRof_spec : ∀ P ∈ FSpanRel F Q, Rof P ∈ F2 F ∧ Rof P ≠ Q ∧ Rof P ≠ P ∧
      Rof P ∈ Submodule.span K ({Q, P} : Set (MvPolynomial σ K)) := fun P hP ↦ by
    have hdef : Rof P = Classical.choose (exists_third_in_span_of_mem_FSpanRel hcfg hQF2 hP) := by
      simp only [Rof, hP, ↓reduceDIte]
    rw [hdef]
    exact Classical.choose_spec (exists_third_in_span_of_mem_FSpanRel hcfg hQF2 hP)
  have hP_ne_Q : ∀ P ∈ FSpanRel F Q, P ≠ Q := fun P hP ↦
    (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2.1
  -- For `P ∈ FSpanRel F Q`, `Q ∈ span {P, Rof P}` as well!
  have hQ_in_PR : ∀ P ∈ FSpanRel F Q,
      Q ∈ Submodule.span K ({P, Rof P} : Set (MvPolynomial σ K)) := by
    intro P hP
    have hRs := hRof_spec P hP
    obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp hRs.2.2.2
    have hα0 : α ≠ 0 := by
      rintro rfl; rw [zero_smul, zero_add] at hαβ
      have hPF : P ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hP).1).1).1
      have hRF : Rof P ∈ F := (Finset.mem_filter.mp hRs.1).1
      have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hPF hRF hRs.2.2.1.symm
      exact (linearIndependent_pair_iff_not_proportional
        ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 P hPF).ne_zero).mp hind β hαβ.symm
    have hQeq : Q = (-(α⁻¹ * β)) • P + α⁻¹ • Rof P := by
      have h1 : α • Q = Rof P - β • P := eq_sub_of_add_eq hαβ
      rw [← inv_smul_smul₀ hα0 Q, h1, smul_sub, smul_smul, neg_smul]; abel
    rw [hQeq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  let SH := (FSpanRel F Q).filter (· ∈ F2Univ W F)
  let SG := (FSpanRel F Q).filter (· ∈ F2NonUniv W F)
  by_cases hSH_ge : ε * (F.card : ℝ) / 3 ≤ (SH.card : ℝ)
  · -- Case 1: `|FSpanRel F Q ∩ F2Univ W F| ≥ ε m / 3`.
    left
    let eH := SH.equivFin.symm
    refine ⟨SH.card, fun i ↦ (eH i).1, fun i ↦ Rof (eH i).1, hSH_ge,
      fun i j h ↦ eH.injective (Subtype.ext h), ?_, fun i ↦ ?_⟩
    · intro i j hij
      by_contra hne
      have hP12 : (eH i).1 ≠ (eH j).1 := fun h ↦ hne (eH.injective (Subtype.ext h))
      have hPi := (Finset.mem_filter.mp (eH i).2).1
      have hPj := (Finset.mem_filter.mp (eH j).2).1
      have hPiH := (Finset.mem_filter.mp (eH i).2).2
      have hPjH := (Finset.mem_filter.mp (eH j).2).2
      obtain ⟨α₁, β₁, h1⟩ := Submodule.mem_span_pair.mp (hRof_spec _ hPi).2.2.2
      obtain ⟨α₂, β₂, h2⟩ := Submodule.mem_span_pair.mp (hRof_spec _ hPj).2.2.2
      have hα_ne : α₁ ≠ α₂ := by
        rintro rfl
        have hcomb : β₁ • (eH i).1 = β₂ • (eH j).1 := by
          have : α₁ • Q + β₁ • (eH i).1 = α₁ • Q + β₂ • (eH j).1 := h1.trans (hij.trans h2.symm)
          exact add_left_cancel this
        have hPiF : (eH i).1 ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp hPiH).1).1
        have hPjF : (eH j).1 ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp hPjH).1).1
        have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hPiF hPjF hP12
        have h0 := Fintype.linearIndependent_iff.mp hind ![β₁, -β₂] (by
          simpa [Fin.sum_univ_two, neg_smul, ← sub_eq_add_neg] using sub_eq_zero.mpr hcomb)
        have hβ₁0 : β₁ = 0 := h0 0
        rw [hβ₁0, zero_smul, add_zero] at h1
        have hRF : Rof (eH i).1 ∈ F := (Finset.mem_filter.mp (hRof_spec _ hPi).1).1
        have hindQ := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hQF hRF
          (hRof_spec _ hPi).2.1.symm
        exact (linearIndependent_pair_iff_not_proportional hQ0).mp hindQ α₁ h1.symm
      have hQsp : Q ∈ Submodule.span K ({(eH i).1, (eH j).1} : Set _) := by
        have hsub : (α₁ - α₂) • Q = β₂ • (eH j).1 - β₁ • (eH i).1 := by
          have : α₁ • Q + β₁ • (eH i).1 = α₂ • Q + β₂ • (eH j).1 := h1.trans (hij.trans h2.symm)
          rw [sub_smul]; linear_combination this
        have hQeq : Q = (-(α₁ - α₂)⁻¹ * β₁) • (eH i).1 + ((α₁ - α₂)⁻¹ * β₂) • (eH j).1 := by
          rw [← inv_smul_smul₀ (sub_ne_zero.mpr hα_ne) Q, hsub, smul_sub, smul_smul, smul_smul,
            neg_mul, neg_smul]; abel
        rw [hQeq]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      exact hnot_span_univ hPiH hPjH hQsp
    · have hPi := (Finset.mem_filter.mp (eH i).2).1
      have hPiH := (Finset.mem_filter.mp (eH i).2).2
      have hRs := hRof_spec _ hPi
      have hRG : Rof (eH i).1 ∈ F2NonUniv W F :=
        Finset.mem_sdiff.mpr ⟨hRs.1, fun hRH ↦ hnot_span_univ hPiH hRH (hQ_in_PR _ hPi)⟩
      exact ⟨hPiH, hRG, hP_ne_Q _ hPi, hRs.2.1, hRs.2.2.1, hRs.2.2.2⟩
  · -- Case 2: `|SH| < ε m / 3`, so `|SG| ≥ 2 ε m / 3`.
    right
    push Not at hSH_ge
    have hSG_ge : 2 * ε * (F.card : ℝ) / 3 ≤ (SG.card : ℝ) := by
      have hsub : FSpanRel F Q ⊆ SH ∪ SG := by
        intro P hP
        have hPF2 : P ∈ F2 F := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1
        by_cases hm : P ∈ F2Univ W F
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, hm⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hP, Finset.mem_sdiff.mpr ⟨hPF2, hm⟩⟩)
      have hle : ((FSpanRel F Q).card : ℝ) ≤ (SH.card : ℝ) + (SG.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      linarith
    let Bad := SG.filter fun P ↦ ∀ R ∈ F2NonUniv W F, R ≠ Q → R ≠ P →
      R ∉ Submodule.span K ({Q, P} : Set (MvPolynomial σ K))
    let Good := SG \ Bad
    have hBad_lt : (Bad.card : ℝ) < ε * (F.card : ℝ) / 3 := by
      -- Map `Bad` injectively into `SH` via `Rof`!
      have himg_sub : Bad.image Rof ⊆ SH := by
        intro R hR
        obtain ⟨P, hPBad, rfl⟩ := Finset.mem_image.mp hR
        have hPSG := (Finset.mem_filter.mp hPBad).1
        have hPsp := (Finset.mem_filter.mp hPSG).1
        have hPbad := (Finset.mem_filter.mp hPBad).2
        have hRs := hRof_spec P hPsp
        have hRH : Rof P ∈ F2Univ W F := by
          by_contra hnot
          exact hPbad (Rof P) (Finset.mem_sdiff.mpr ⟨hRs.1, hnot⟩) hRs.2.1 hRs.2.2.1 hRs.2.2.2
        have hPF2 : P ∈ F2 F := (Finset.mem_filter.mp (Finset.mem_filter.mp hPsp).1).1
        have hPF : P ∈ F := (Finset.mem_filter.mp hPF2).1
        -- `P ∈ span {Q, Rof P} ≤ Ideal.span {Q, Rof P}`!
        have hP_id : P ∈ Ideal.span ({Q, Rof P} : Set (MvPolynomial σ K)) := by
          obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp hRs.2.2.2
          have hβ0 : β ≠ 0 := by
            rintro rfl; rw [zero_smul, add_zero] at hαβ
            have hRF : Rof P ∈ F := (Finset.mem_filter.mp hRs.1).1
            have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hQF hRF hRs.2.1.symm
            exact (linearIndependent_pair_iff_not_proportional hQ0).mp hind α hαβ.symm
          have hPeq : P = (-(β⁻¹ * α)) • Q + β⁻¹ • Rof P := by
            have h1 : β • P = Rof P - α • Q := eq_sub_of_add_eq' hαβ
            calc
              P = β⁻¹ • (β • P) := (inv_smul_smul₀ hβ0 P).symm
              _ = β⁻¹ • (Rof P - α • Q) := by rw [h1]
              _ = (-(β⁻¹ * α)) • Q + β⁻¹ • Rof P := by rw [smul_sub, smul_smul, neg_smul]; abel
          have hP_in : (-(β⁻¹ * α)) • Q + β⁻¹ • Rof P ∈
              Ideal.span ({Q, Rof P} : Set (MvPolynomial σ K)) := by
            rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
            exact Ideal.add_mem _
              (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
              (Ideal.mul_mem_left _ _ (Ideal.subset_span
                (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
          rwa [← hPeq] at hP_in
        have hRrel : Rof P ∈ FSpanRel F Q :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hRs.1, hRs.2.1, P, hPF, hP_ne_Q P hPsp,
            hRs.2.2.1.symm, Ideal.le_radical hP_id⟩, P, hPF, hP_ne_Q P hPsp,
            hRs.2.2.1.symm, hP_id⟩
        exact Finset.mem_filter.mpr ⟨hRrel, hRH⟩
      have hinj : Set.InjOn Rof (Bad : Set (MvPolynomial σ K)) := by
        intro P₁ h1 P₂ h2 heq
        by_contra h12
        have hP₁sp := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
        have hP₂sp := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
        have hP₂G := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
        have hP₁bad := (Finset.mem_filter.mp h1).2
        obtain ⟨α₁, β₁, h1'⟩ := Submodule.mem_span_pair.mp (hRof_spec P₁ hP₁sp).2.2.2
        obtain ⟨α₂, β₂, h2'⟩ := Submodule.mem_span_pair.mp (hRof_spec P₂ hP₂sp).2.2.2
        have hβ₂0 : β₂ ≠ 0 := by
          rintro rfl; rw [zero_smul, add_zero] at h2'
          have hRF : Rof P₂ ∈ F := (Finset.mem_filter.mp (hRof_spec P₂ hP₂sp).1).1
          have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hQF hRF
            (hRof_spec P₂ hP₂sp).2.1.symm
          exact (linearIndependent_pair_iff_not_proportional hQ0).mp hind α₂ h2'.symm
        have hP₂_in : P₂ ∈ Submodule.span K ({Q, P₁} : Set _) := by
          have hcomb : β₂ • P₂ = (α₁ - α₂) • Q + β₁ • P₁ := by
            have : α₁ • Q + β₁ • P₁ = α₂ • Q + β₂ • P₂ := h1'.trans (heq.trans h2'.symm)
            rw [sub_smul]; linear_combination -this
          have hP₂eq : P₂ = (β₂⁻¹ * (α₁ - α₂)) • Q + (β₂⁻¹ * β₁) • P₁ := by
            rw [← inv_smul_smul₀ hβ₂0 P₂, hcomb, smul_add, smul_smul, smul_smul]
          rw [hP₂eq]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.smul_mem _ _ (Submodule.subset_span
              (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        exact hP₁bad P₂ hP₂G (hP_ne_Q P₂ hP₂sp) (Ne.symm h12) hP₂_in
      have hle : (Bad.card : ℝ) ≤ (SH.card : ℝ) := by
        rw [← Finset.card_image_of_injOn hinj]; exact_mod_cast Finset.card_le_card himg_sub
      linarith
    have hGood_sub : Good ⊆ (F2NonUniv W F).filter fun P ↦ P ≠ Q ∧ ∃ R ∈ F2NonUniv W F,
        R ≠ Q ∧ R ≠ P ∧ R ∈ Submodule.span K ({Q, P} : Set (MvPolynomial σ K)) := by
      intro P hP
      have hPSG := (Finset.mem_sdiff.mp hP).1
      have hnotBad := (Finset.mem_sdiff.mp hP).2
      have hPsp := (Finset.mem_filter.mp hPSG).1
      have hPG := (Finset.mem_filter.mp hPSG).2
      have hex : ∃ R ∈ F2NonUniv W F, R ≠ Q ∧ R ≠ P ∧
          R ∈ Submodule.span K ({Q, P} : Set (MvPolynomial σ K)) := by
        by_contra! hall
        exact hnotBad (Finset.mem_filter.mpr ⟨hPSG, hall⟩)
      exact Finset.mem_filter.mpr ⟨hPG, hP_ne_Q P hPsp, hex⟩
    have hGood_ge : ε * (F.card : ℝ) / 3 ≤ (Good.card : ℝ) := by
      have hcard : Good.card + Bad.card = SG.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
      have hcard_r : (Good.card : ℝ) + (Bad.card : ℝ) = (SG.card : ℝ) := by exact_mod_cast hcard
      linarith
    exact hGood_ge.trans (Nat.cast_le.mpr (Finset.card_le_card hGood_sub))

/-- **Proposition (, `fspan.tex:39-81`)**:
if `W` is `(17, γ)`-clean over `F`, `Q ∈ FSpan F (δ / 10)` satisfies `1 ≤ quadDist W Q`,
`quadDist W Q ≤ 2`, and `2 ≤ Module.finrank K (relLinQuot W Q)`, then at least
`((δ / 10) - 2 * γ) * F.card` forms `P ∈ F2NonUniv W F \ {Q}` satisfy
`∃ R ∈ F2NonUniv W F, R ≠ Q ∧ R ≠ P ∧ R ∈ span {Q, P}`. -/
theorem fspan_one_two_close_triples {σ K : Type*} [Field K] {δ γ : ℝ}
    {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    {W : GradedPair σ K} (hcl : IsCleanSpace 17 γ F W)
    {Q : MvPolynomial σ K} (hQ : Q ∈ FSpan F (δ / 10))
    (hd1 : 1 ≤ quadDist W Q) (hd2 : quadDist W Q ≤ 2)
    (hdimQ : 2 ≤ Module.finrank K (relLinQuot W Q))
    [DecidablePred fun P ↦ P ≠ Q ∧ ∃ R ∈ F2NonUniv W F,
      R ≠ Q ∧ R ≠ P ∧ R ∈ Submodule.span K ({Q, P} : Set (MvPolynomial σ K))] :
    (δ / 10 - 2 * γ) * (F.card : ℝ) ≤
      (((F2NonUniv W F).filter fun P ↦ P ≠ Q ∧ ∃ R ∈ F2NonUniv W F,
        R ≠ Q ∧ R ≠ P ∧ R ∈ Submodule.span K ({Q, P} : Set (MvPolynomial σ K))).card : ℝ) := by
  classical
  set ε := δ / 10
  have hrob : IsRobustSpace 17 W := (isCleanSpace_iff.mp hcl).2.2.2.1
  have hQF2 : Q ∈ F2 F := (Finset.mem_filter.mp hQ).1
  have hQF : Q ∈ F := (Finset.mem_filter.mp hQF2).1
  have hQq : Q ∈ quadForms σ K := (Finset.mem_filter.mp hQF2).2
  have hQ0 : Q ≠ 0 := ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 Q hQF).ne_zero
  have hFne : F.Nonempty := ⟨Q, hQF⟩
  have hsp_ge : ε * (F.card : ℝ) ≤ ((FSpanRel F Q).card : ℝ) := (Finset.mem_filter.mp hQ).2
  -- Write `Q = F_Q + E_Q` with `F_Q ∈ W.subalgebra ∩ S_2`, `quadRank E_Q = quadDist W Q ≤ 2`.
  obtain ⟨FQ, hFQ_alg, hFQq, hFQ_rk⟩ := exists_quadDist_repr W hQq
  let EQ := Q - FQ
  have hEQq : EQ ∈ quadForms σ K := Submodule.sub_mem _ hQq hFQq
  have hEQ_rk : quadRank EQ ≤ 2 := hFQ_rk.le.trans hd2
  let LQ := linSpaceOld EQ
  have hLQ_lin : LQ ≤ linearForms σ K := linSpaceOld_le_linearForms hEQq
  have hLQ_fin : Module.Finite K LQ := finiteDimensional_linSpaceOld hEQq
  have hLQ_dim4 : Module.finrank K LQ ≤ 4 := by
    have h1 := finrank_linSpaceOld_le hEQq
    dsimp only [LQ]; omega
  have hLQ_dim : Module.finrank K LQ ≤ 8 := by omega
  let Z := W.addLinear hLQ_lin
  have hZrob : IsRobustSpace 13 Z := (IsRobustSpace.addLinear hrob hLQ_lin).mono (by omega)
  have hrelQ := relLinSpace_of_mem_quadForms_le_four (by omega) hrob hQq (by omega)
    hFQ_alg hFQq hFQ_rk
  have hquotQ : relLinQuot W Q = (LQ.comap (linearForms σ K).subtype).map W.mkLinearQuot :=
    relLinQuot_eq_map_linSpaceOld W hQq hFQq (by omega) hrelQ.1
  -- Helper: if `A ∈ F2Univ W F`, extract `FA ∈ W.subalgebra ∩ S_2`, `EA = A - FA`, `zA ∈ S_1`
  -- with `quadRank EA ≤ 1` and `linSpaceOld EA ≤ W.V₁ ⊔ K ∙ zA`.
  have hdecom_univ : ∀ {A : MvPolynomial σ K}, A ∈ F2Univ W F →
      ∃ (FA zA : MvPolynomial σ K) (hzA : zA ∈ linearForms σ K),
        FA ∈ W.subalgebra ∧ FA ∈ quadForms σ K ∧ quadRank (A - FA) ≤ 1 ∧
        linSpaceOld (A - FA) ≤ W.V₁ ⊔ (K ∙ zA) ∧
        (A ∉ W.subalgebra → IsUnivariateOver W A ∧ relLinQuot W A = K ∙ W.toLinearQuot hzA) := by
    intro A hA
    have hAq : A ∈ quadForms σ K := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
    rcases (Finset.mem_filter.mp hA).2 with hAW | hAu
    · exact ⟨A, 0, Submodule.zero_mem _, hAW, hAq, by simp [quadRank_zero],
      by simp [linSpaceOld_zero],
        fun hnot ↦ (hnot hAW).elim⟩
    · obtain ⟨zA, hzA, -, hspA⟩ := (univariate_quad_decomp (by omega) hrob hAq hAu).1
      obtain ⟨FA, hFA_alg, hFAq, αA, vA, hvAW, hA_eq, -, -⟩ :=
        (univariate_quad_decomp (by omega) hrob hAq hAu).2 hzA hspA
      have hsub : A - FA = zA * (αA • zA + vA) := by rw [hA_eq]; ring
      have hzv : αA • zA + vA ∈ linearForms σ K :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ hzA) (W.hV₁ hvAW)
      have hle : linSpaceOld (A - FA) ≤ W.V₁ ⊔ (K ∙ zA) := by
        apply linSpaceOld_le_of_mem_adjoin
          (sup_le W.hV₁ (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact hzA))
        rw [hsub]
        exact Subalgebra.mul_mem _
          (Algebra.subset_adjoin (Submodule.mem_sup_right (Submodule.mem_span_singleton_self zA)))
          (Subalgebra.add_mem _
            (Subalgebra.smul_mem _ (Algebra.subset_adjoin
              (Submodule.mem_sup_right (Submodule.mem_span_singleton_self zA))) _)
            (Algebra.subset_adjoin (Submodule.mem_sup_left hvAW)))
      exact ⟨FA, zA, hzA, hFA_alg, hFAq, hsub ▸ quadRank_mul_le_one hzA hzv, hle,
        fun _ ↦ ⟨hAu, hspA⟩⟩
  -- Key claim A: if `A, B ∈ F2Univ W F` and `Q ∈ span {A, B}`, then `A, B ∈ cleanBadSet W hLQ_lin
  -- F`!
  have hcaseA : ∀ {A B : MvPolynomial σ K}, A ∈ F2Univ W F → B ∈ F2Univ W F →
      Q ∈ Submodule.span K ({A, B} : Set (MvPolynomial σ K)) →
      A ∈ cleanBadSet W hLQ_lin F ∧ B ∈ cleanBadSet W hLQ_lin F := by
    intro A B hA hB hQsp
    obtain ⟨cA, cB, hc⟩ := Submodule.mem_span_pair.mp hQsp
    have hAF : A ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1
    have hBF : B ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1
    have hAq : A ∈ quadForms σ K := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
    have hBq : B ∈ quadForms σ K := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
    obtain ⟨FA, zA, hzA, hFA_alg, hFAq, hEA_rk, hEA_le, hA_u⟩ := hdecom_univ hA
    obtain ⟨FB, zB, hzB, hFB_alg, hFBq, hEB_rk, hEB_le, hB_u⟩ := hdecom_univ hB
    -- `EQ - cA (A - FA) - cB (B - FB) = cA FA + cB FB - FQ ∈ W.subalgebra` has rank `≤ 4`, so `∈
    -- K[W.V₁]`!
    have hdiff_V₁ : EQ - cA • (A - FA) - cB • (B - FB) ∈ Algebra.adjoin K (W.V₁ : Set _) := by
      have heq : EQ - cA • (A - FA) - cB • (B - FB) = cA • FA + cB • FB - FQ := by
        dsimp only [EQ]; rw [← hc, smul_sub, smul_sub]; abel
      have halg : EQ - cA • (A - FA) - cB • (B - FB) ∈ W.subalgebra := by
        rw [heq]; exact Subalgebra.sub_mem _ (Subalgebra.add_mem _
          (Subalgebra.smul_mem _ hFA_alg _) (Subalgebra.smul_mem _ hFB_alg _)) hFQ_alg
      have hq : EQ - cA • (A - FA) - cB • (B - FB) ∈ quadForms σ K := by
        rw [heq]; exact Submodule.sub_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ hFAq) (Submodule.smul_mem _ _ hFBq)) hFQq
      have hrk : quadRank (EQ - cA • (A - FA) - cB • (B - FB)) < 17 := by
        have h1 := quadRank_sub_le (Submodule.sub_mem _ hEQq
          (Submodule.smul_mem _ cA (Submodule.sub_mem _ hAq hFAq)))
          (Submodule.smul_mem _ cB (Submodule.sub_mem _ hBq hFBq))
        have h2 := quadRank_sub_le hEQq (Submodule.smul_mem _ cA (Submodule.sub_mem _ hAq hFAq))
        have h3 := quadRank_smul_le cA (Submodule.sub_mem _ hAq hFAq)
        have h4 := quadRank_smul_le cB (Submodule.sub_mem _ hBq hFBq)
        omega
      exact lowRank_quad_in_robust_subalgebra hrob hq halg hrk
    have hLQ_le_AB : LQ ≤ W.V₁ ⊔ Submodule.span K ({zA, zB} : Set _) := by
      apply linSpaceOld_le_of_mem_adjoin (sup_le W.hV₁ (by
        rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption))
      have heq : EQ = (EQ - cA • (A - FA) - cB • (B - FB)) + cA • (A - FA) + cB • (B - FB) := by
        abel
      rw [heq]
      have hleA : linSpaceOld (A - FA) ≤ W.V₁ ⊔ Submodule.span K ({zA, zB} : Set _) :=
        hEA_le.trans (sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr
          (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_insert _ _)))))
      have hleB : linSpaceOld (B - FB) ≤ W.V₁ ⊔ Submodule.span K ({zA, zB} : Set _) :=
        hEB_le.trans (sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr
          (Submodule.mem_sup_right (Submodule.subset_span
            (Set.mem_insert_of_mem _ (Set.mem_singleton _))))))
      exact Subalgebra.add_mem _ (Subalgebra.add_mem _
        (Algebra.adjoin_mono (fun _ hx ↦ Submodule.mem_sup_left hx) hdiff_V₁)
        (Subalgebra.smul_mem _ (Algebra.adjoin_mono hleA
          (mem_adjoin_linSpaceOld (Submodule.sub_mem _ hAq hFAq))) _))
        (Subalgebra.smul_mem _ (Algebra.adjoin_mono hleB
          (mem_adjoin_linSpaceOld (Submodule.sub_mem _ hBq hFBq))) _)
    have hq_le_sp : relLinQuot W Q ≤
        Submodule.span K ({W.toLinearQuot hzA, W.toLinearQuot hzB} : Set (LinearQuot W)) := by
      rw [hquotQ]
      rintro _ ⟨⟨u, hu⟩, huLQ, rfl⟩
      rcases Submodule.mem_sup.mp (hLQ_le_AB huLQ) with ⟨v, hvW, w, hw, hvw⟩
      obtain ⟨r₁, r₂, hr⟩ := Submodule.mem_span_pair.mp hw
      have h1 : (⟨u, hu⟩ : linearForms σ K) =
          ⟨v, W.hV₁ hvW⟩ + r₁ • ⟨zA, hzA⟩ + r₂ • ⟨zB, hzB⟩ := by
        apply Subtype.ext; change u = v + r₁ • zA + r₂ • zB
        change v + w = u at hvw; rw [← hvw, ← hr]; abel
      have hv0 : W.mkLinearQuot ⟨v, W.hV₁ hvW⟩ = 0 :=
        (W.toLinearQuot_eq_zero_iff (W.hV₁ hvW)).mpr hvW
      rw [h1, map_add, map_add, map_smul, map_smul, hv0, zero_add]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span
          (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    have : FiniteDimensional K (Submodule.span K
        ({W.toLinearQuot hzA, W.toLinearQuot hzB} : Set (LinearQuot W))) :=
      FiniteDimensional.span_of_finite K (Set.toFinite _)
    have hfin_sp : Module.finrank K (Submodule.span K
        ({W.toLinearQuot hzA, W.toLinearQuot hzB} : Set (LinearQuot W))) ≤ 2 := by
      have h1 := finrank_span_le_card (R := K)
        ({W.toLinearQuot hzA, W.toLinearQuot hzB} : Set (LinearQuot W))
      have h2 : (({W.toLinearQuot hzA, W.toLinearQuot hzB} :
          Set (LinearQuot W)).toFinset).card ≤ 2 := by
        simpa using Finset.card_insert_le (W.toLinearQuot hzA) {W.toLinearQuot hzB}
      exact h1.trans h2
    have hq_eq : relLinQuot W Q =
        Submodule.span K ({W.toLinearQuot hzA, W.toLinearQuot hzB} : Set (LinearQuot W)) :=
      Submodule.eq_of_le_of_finrank_le hq_le_sp (by omega)
    have hnotW_aux : ∀ {X Y FY zY : MvPolynomial σ K} {cX cY : K},
        X ∈ quadForms σ K → Y ∈ quadForms σ K → FY ∈ W.subalgebra → FY ∈ quadForms σ K →
        quadRank (Y - FY) ≤ 1 → zY ∈ linearForms σ K →
        linSpaceOld (Y - FY) ≤ W.V₁ ⊔ (K ∙ zY) → cX • X + cY • Y = Q →
        X ∉ W.subalgebra := by
      intro X Y FY zY cX cY hXq hYq hFY_alg hFYq hEY_rk hzY hEY_le hXY hXW
      have hdiffY : EQ - cY • (Y - FY) ∈ Algebra.adjoin K (W.V₁ : Set _) := by
        have heq : EQ - cY • (Y - FY) = cX • X + cY • FY - FQ := by
          dsimp only [EQ]; rw [← hXY, smul_sub]; abel
        have halg : EQ - cY • (Y - FY) ∈ W.subalgebra := by
          rw [heq]; exact Subalgebra.sub_mem _ (Subalgebra.add_mem _
            (Subalgebra.smul_mem _ hXW _) (Subalgebra.smul_mem _ hFY_alg _)) hFQ_alg
        have hq : EQ - cY • (Y - FY) ∈ quadForms σ K := by
          rw [heq]; exact Submodule.sub_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ hXq) (Submodule.smul_mem _ _ hFYq)) hFQq
        have hrk : quadRank (EQ - cY • (Y - FY)) < 17 := by
          have h1 := quadRank_sub_le hEQq (Submodule.smul_mem _ cY (Submodule.sub_mem _ hYq hFYq))
          have h2 := quadRank_smul_le cY (Submodule.sub_mem _ hYq hFYq)
          omega
        exact lowRank_quad_in_robust_subalgebra hrob hq halg hrk
      have hLQ_le_Y : LQ ≤ W.V₁ ⊔ (K ∙ zY) := by
        apply linSpaceOld_le_of_mem_adjoin
          (sup_le W.hV₁ (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact hzY))
        have heq : EQ = (EQ - cY • (Y - FY)) + cY • (Y - FY) := by abel
        rw [heq]
        exact Subalgebra.add_mem _
          (Algebra.adjoin_mono (fun _ hx ↦ Submodule.mem_sup_left hx) hdiffY)
          (Subalgebra.smul_mem _ (Algebra.adjoin_mono hEY_le
            (mem_adjoin_linSpaceOld (Submodule.sub_mem _ hYq hFYq))) _)
      have hq_le_Y : relLinQuot W Q ≤ K ∙ W.toLinearQuot hzY := by
        rw [hquotQ]
        rintro _ ⟨⟨u, hu⟩, huLQ, rfl⟩
        rcases Submodule.mem_sup.mp (hLQ_le_Y huLQ) with ⟨v, hvW, w, hw, hvw⟩
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
        have h1 : (⟨u, hu⟩ : linearForms σ K) = ⟨v, W.hV₁ hvW⟩ + r • ⟨zY, hzY⟩ :=
          Subtype.ext hvw.symm
        have hv0 : W.mkLinearQuot ⟨v, W.hV₁ hvW⟩ = 0 :=
          (W.toLinearQuot_eq_zero_iff (W.hV₁ hvW)).mpr hvW
        rw [h1, map_add, map_smul, hv0, zero_add]
        exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)
      have : FiniteDimensional K (K ∙ W.toLinearQuot hzY) :=
        FiniteDimensional.span_of_finite K (Set.toFinite _)
      have hle1 := (Submodule.finrank_mono hq_le_Y).trans (finrank_span_singleton_le _)
      omega
    have hA_notW : A ∉ W.subalgebra := hnotW_aux hAq hBq hFB_alg hFBq hEB_rk hzB hEB_le hc
    have hB_notW : B ∉ W.subalgebra :=
      hnotW_aux hBq hAq hFA_alg hFAq hEA_rk hzA hEA_le (by rw [add_comm]; exact hc)
    -- Both `zA, zB ∈ W.V₁ ⊔ LQ = Z.V₁`, so `A, B ∈ Z.subalgebra`!
    have hz_in_Z : ∀ {z : MvPolynomial σ K} (hz : z ∈ linearForms σ K),
        W.toLinearQuot hz ∈ relLinQuot W Q → z ∈ Z.V₁ := by
      intro z hz hmem
      rw [hquotQ] at hmem
      obtain ⟨⟨u, hu⟩, huLQ, hu_eq⟩ := hmem
      have hsub_lin := Submodule.sub_mem _ hz hu
      have hsubW : z - u ∈ W.V₁ := by
        rw [← W.toLinearQuot_eq_zero_iff hsub_lin]
        change W.mkLinearQuot (⟨z, hz⟩ - ⟨u, hu⟩) = 0
        rw [map_sub]; exact sub_eq_zero.mpr hu_eq.symm
      have heq : z = (z - u) + u := by abel
      rw [heq]; exact Submodule.add_mem _ (Submodule.mem_sup_left hsubW)
        (Submodule.mem_sup_right huLQ)
    have hzA_Z : zA ∈ Z.V₁ := hz_in_Z hzA (hq_eq.symm ▸ Submodule.subset_span (Set.mem_insert _ _))
    have hzB_Z : zB ∈ Z.V₁ := hz_in_Z hzB (hq_eq.symm ▸ Submodule.subset_span
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hA_Z : A ∈ Z.subalgebra := by
      have heq : A = FA + (A - FA) := by abel
      rw [heq]
      have hle : linSpaceOld (A - FA) ≤ Z.V₁ :=
        hEA_le.trans (sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hzA_Z))
      exact Subalgebra.add_mem _ (W.subalgebra_le_addLinear hLQ_lin hFA_alg)
        (Z.adjoin_V₁_le_subalgebra (Algebra.adjoin_mono hle
          (mem_adjoin_linSpaceOld (Submodule.sub_mem _ hAq hFAq))))
    have hB_Z : B ∈ Z.subalgebra := by
      have heq : B = FB + (B - FB) := by abel
      rw [heq]
      have hle : linSpaceOld (B - FB) ≤ Z.V₁ :=
        hEB_le.trans (sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hzB_Z))
      exact Subalgebra.add_mem _ (W.subalgebra_le_addLinear hLQ_lin hFB_alg)
        (Z.adjoin_V₁_le_subalgebra (Algebra.adjoin_mono hle
          (mem_adjoin_linSpaceOld (Submodule.sub_mem _ hBq hFBq))))
    refine ⟨?_, ?_⟩
    · rw [mem_cleanBadSet_iff_finrank_lt W hLQ_lin hAF (Or.inr hAq),
        relLinQuot_of_quadDist_eq_zero Z hAq ((quadDist_eq_zero_iff Z hAq).mpr hA_Z), finrank_bot,
        ((isUnivariateOver_quad_iff W hAq).mp (hA_u hA_notW).1).2]
      norm_num
    · rw [mem_cleanBadSet_iff_finrank_lt W hLQ_lin hBF (Or.inr hBq),
        relLinQuot_of_quadDist_eq_zero Z hBq ((quadDist_eq_zero_iff Z hBq).mpr hB_Z), finrank_bot,
        ((isUnivariateOver_quad_iff W hBq).mp (hB_u hB_notW).1).2]
      norm_num
  -- Key claim B: if `A ∈ F2Univ W F`, `B ∈ F2NonUniv W F`, and `B ∈ span {Q, A}`, then
  -- `B ∈ cleanBadSet W hLQ_lin F`!
  have hcaseB : ∀ {A B : MvPolynomial σ K}, A ∈ F2Univ W F → B ∈ F2NonUniv W F →
      B ≠ Q → B ≠ A → B ∈ Submodule.span K ({Q, A} : Set (MvPolynomial σ K)) →
      B ∈ cleanBadSet W hLQ_lin F := by
    intro A B hA hB hBQ hBA hBsp
    obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp hBsp
    have hAF : A ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1
    have hBF : B ∈ F := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hB).1).1
    have hAq : A ∈ quadForms σ K := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
    have hBq : B ∈ quadForms σ K := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hB).1).2
    have hB_notH : B ∉ F2Univ W F := (Finset.mem_sdiff.mp hB).2
    have hα0 : α ≠ 0 := by
      rintro rfl; rw [zero_smul, zero_add] at hαβ
      have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hAF hBF hBA.symm
      exact (linearIndependent_pair_iff_not_proportional
        ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 A hAF).ne_zero).mp hind β hαβ.symm
    obtain ⟨FA, zA, hzA, hFA_alg, hFAq, hEA_rk, hEA_le, -⟩ := hdecom_univ hA
    -- `quadDist W B ≤ 3`!
    have hdB_le3 : quadDist W B ≤ 3 := by
      have h1 := quadDist_le_of_mem W B
        (Subalgebra.add_mem _ (Subalgebra.smul_mem _ hFQ_alg α) (Subalgebra.smul_mem _ hFA_alg β))
        (Submodule.add_mem _ (Submodule.smul_mem _ α hFQq) (Submodule.smul_mem _ β hFAq))
      have heq : B - (α • FQ + β • FA) = α • EQ + β • (A - FA) := by
        dsimp only [EQ]; rw [← hαβ, smul_sub, smul_sub]; abel
      rw [heq] at h1
      have h2 := quadRank_add_le (Submodule.smul_mem _ α hEQq)
        (Submodule.smul_mem _ β (Submodule.sub_mem _ hAq hFAq))
      have h3 := quadRank_smul_le α hEQq
      have h4 := quadRank_smul_le β (Submodule.sub_mem _ hAq hFAq)
      omega
    have hB_notW : B ∉ W.subalgebra := fun hBW ↦
      hB_notH (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hB).1, Or.inl hBW⟩)
    have hB_notU : ¬ IsUnivariateOver W B := fun hBu ↦
      hB_notH (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hB).1, Or.inr hBu⟩)
    have hdB_ge1 : 1 ≤ quadDist W B := by
      by_contra h0; exact hB_notW ((quadDist_eq_zero_iff W hBq).mp (by omega))
    have hdimB_ge2 : 2 ≤ Module.finrank K (relLinQuot W B) := by
      have hge1 : 1 ≤ Module.finrank K (relLinQuot W B) :=
        (one_le_finrank_relLinQuot_iff W (Or.inr hBq)).mpr
          ⟨quadDist W B, hdB_ge1, by omega, isFormClose_iff.mpr (Or.inr
            ((isQuadClose_iff_quadDist_eq W _ B).mpr ⟨hBq, rfl⟩))⟩
      by_contra hlt
      have heq1 : Module.finrank K (relLinQuot W B) = 1 := by omega
      exact hB_notU (quadDist_eq_one_of_finrank_relLinQuot_eq_one hrob hBq (by omega) heq1).2
    obtain ⟨FB, hFB_alg, hFBq, hFB_rk⟩ := exists_quadDist_repr W hBq
    let EB := B - FB
    have hEBq : EB ∈ quadForms σ K := Submodule.sub_mem _ hBq hFBq
    have hEB_rk : quadRank EB ≤ 3 := hFB_rk.le.trans hdB_le3
    have hrelB := relLinSpace_of_mem_quadForms_le_four (by omega) hrob hBq (by omega)
      hFB_alg hFBq hFB_rk
    have hquotB : relLinQuot W B =
        ((linSpaceOld EB).comap (linearForms σ K).subtype).map W.mkLinearQuot :=
      relLinQuot_eq_map_linSpaceOld W hBq hFBq (by omega) hrelB.1
    have hdiff_V₁ : EB - α • EQ - β • (A - FA) ∈ Algebra.adjoin K (W.V₁ : Set _) := by
      have heq : EB - α • EQ - β • (A - FA) = α • FQ + β • FA - FB := by
        dsimp only [EB, EQ]; rw [← hαβ, smul_sub, smul_sub]; abel
      have halg : EB - α • EQ - β • (A - FA) ∈ W.subalgebra := by
        rw [heq]; exact Subalgebra.sub_mem _ (Subalgebra.add_mem _
          (Subalgebra.smul_mem _ hFQ_alg _) (Subalgebra.smul_mem _ hFA_alg _)) hFB_alg
      have hq : EB - α • EQ - β • (A - FA) ∈ quadForms σ K := by
        rw [heq]; exact Submodule.sub_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ hFQq) (Submodule.smul_mem _ _ hFAq)) hFBq
      have hrk : quadRank (EB - α • EQ - β • (A - FA)) < 17 := by
        have h1 := quadRank_sub_le (Submodule.sub_mem _ hEBq (Submodule.smul_mem _ α hEQq))
          (Submodule.smul_mem _ β (Submodule.sub_mem _ hAq hFAq))
        have h2 := quadRank_sub_le hEBq (Submodule.smul_mem _ α hEQq)
        have h3 := quadRank_smul_le α hEQq
        have h4 := quadRank_smul_le β (Submodule.sub_mem _ hAq hFAq)
        omega
      exact lowRank_quad_in_robust_subalgebra hrob hq halg hrk
    have hLQ_le_BA : LQ ≤ W.V₁ ⊔ linSpaceOld EB ⊔ (K ∙ zA) := by
      have hlin_sup : W.V₁ ⊔ linSpaceOld EB ⊔ (K ∙ zA) ≤ linearForms σ K :=
        sup_le (sup_le W.hV₁ (linSpaceOld_le_linearForms hEBq))
          (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact hzA)
      apply linSpaceOld_le_of_mem_adjoin hlin_sup
      have heq : EQ = α⁻¹ • (EB - β • (A - FA) - (EB - α • EQ - β • (A - FA))) := by
        have h1 : EB - β • (A - FA) - (EB - α • EQ - β • (A - FA)) = α • EQ := by abel
        rw [h1, inv_smul_smul₀ hα0]
      rw [heq]
      exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (Subalgebra.sub_mem _
        (Algebra.adjoin_mono (fun _ hx ↦ Submodule.mem_sup_left (Submodule.mem_sup_right hx))
          (mem_adjoin_linSpaceOld hEBq))
        (Subalgebra.smul_mem _ (Algebra.adjoin_mono
          (hEA_le.trans (sup_le (le_trans le_sup_left le_sup_left) le_sup_right))
          (mem_adjoin_linSpaceOld (Submodule.sub_mem _ hAq hFAq))) _))
        (Algebra.adjoin_mono (fun _ hx ↦ Submodule.mem_sup_left (Submodule.mem_sup_left hx))
          hdiff_V₁)) _
    have hq_le_Bz : relLinQuot W Q ≤ relLinQuot W B ⊔ (K ∙ W.toLinearQuot hzA) := by
      rw [hquotQ]
      rintro _ ⟨⟨u, hu⟩, huLQ, rfl⟩
      rcases Submodule.mem_sup.mp (hLQ_le_BA huLQ) with ⟨u₁, hu₁, u₂, hu₂, h12⟩
      rcases Submodule.mem_sup.mp hu₁ with ⟨v, hvW, w, hwB, rfl⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
      have hw_lin : w ∈ linearForms σ K := linSpaceOld_le_linearForms hEBq hwB
      have h1 : (⟨u, hu⟩ : linearForms σ K) =
          ⟨v, W.hV₁ hvW⟩ + ⟨w, hw_lin⟩ + r • ⟨zA, hzA⟩ := Subtype.ext h12.symm
      have hv0 : W.mkLinearQuot ⟨v, W.hV₁ hvW⟩ = 0 :=
        (W.toLinearQuot_eq_zero_iff (W.hV₁ hvW)).mpr hvW
      rw [h1, map_add, map_add, map_smul, hv0, zero_add]
      exact Submodule.add_mem_sup (hquotB.symm ▸ ⟨⟨w, hw_lin⟩, hwB, rfl⟩)
        (Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _))
    have hinf_pos : 1 ≤
      Module.finrank K (relLinQuot W Q ⊓ relLinQuot W B : Submodule K (LinearQuot W)) := by
      have : FiniteDimensional K (relLinQuot W Q) := (finrank_relLinQuot_le_eight W Q).1
      have : FiniteDimensional K (relLinQuot W B) := (finrank_relLinQuot_le_eight W B).1
      have : FiniteDimensional K (K ∙ W.toLinearQuot hzA) :=
        FiniteDimensional.span_of_finite K (Set.toFinite _)
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (relLinQuot W Q) (relLinQuot W B)
      have hsup_le : relLinQuot W Q ⊔ relLinQuot W B ≤ relLinQuot W B ⊔ (K ∙ W.toLinearQuot hzA) :=
        sup_le hq_le_Bz le_sup_left
      have h2 := Submodule.finrank_mono hsup_le
      have h3 := Submodule.finrank_add_le_finrank_add_finrank (relLinQuot W B)
        (K ∙ W.toLinearQuot hzA)
      have h4 := finrank_span_singleton_le (K := K) (W.toLinearQuot hzA)
      omega
    let q : LinearQuot W →ₗ[K] LinearQuot Z :=
      Submodule.liftQ (W.V₁.comap (linearForms σ K).subtype) Z.mkLinearQuot (by
        intro x hx
        rw [LinearMap.mem_ker]
        exact (Z.toLinearQuot_eq_zero_iff x.2).mpr (Submodule.mem_sup_left hx))
    have hq_comp : ∀ (x : linearForms σ K), q (W.mkLinearQuot x) = Z.mkLinearQuot x := fun x ↦ rfl
    have hker_q : LinearMap.ker q = relLinQuot W Q := by
      apply le_antisymm
      · intro v hv
        obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        have h0 : Z.toLinearQuot hx = 0 := hv
        have hxZ : x ∈ W.V₁ ⊔ LQ := (Z.toLinearQuot_eq_zero_iff hx).mp h0
        rcases Submodule.mem_sup.mp hxZ with ⟨w, hwW, u, huLQ, rfl⟩
        have hu_lin : u ∈ linearForms σ K := hLQ_lin huLQ
        have h1 : (⟨w + u, hx⟩ : linearForms σ K) = ⟨w, W.hV₁ hwW⟩ + ⟨u, hu_lin⟩ := rfl
        have hw0 : W.mkLinearQuot ⟨w, W.hV₁ hwW⟩ = 0 :=
          (W.toLinearQuot_eq_zero_iff (W.hV₁ hwW)).mpr hwW
        change W.mkLinearQuot ⟨w + u, hx⟩ ∈ relLinQuot W Q
        rw [h1, map_add, hw0, zero_add, hquotQ]
        exact ⟨⟨u, hu_lin⟩, huLQ, rfl⟩
      · rw [hquotQ]
        rintro _ ⟨⟨u, hu⟩, huLQ, rfl⟩
        rw [LinearMap.mem_ker, hq_comp]
        exact (Z.toLinearQuot_eq_zero_iff hu).mpr (Submodule.mem_sup_right huLQ)
    have hdB_Z_le3 : quadDist Z B ≤ 3 :=
      (quadDist_mono_of_subalgebra_le (W.subalgebra_le_addLinear hLQ_lin) hBq).trans hdB_le3
    have hZ_le_map : relLinQuot Z B ≤ (relLinQuot W B).map q := by
      obtain ⟨FB', hFB'_alg, hFB'q, hFB'_rk⟩ := exists_quadDist_repr Z hBq
      have hrelZB := relLinSpace_of_mem_quadForms_le_four (by omega) hZrob hBq (by omega)
        hFB'_alg hFB'q hFB'_rk
      have hquotZB := relLinQuot_eq_map_linSpaceOld Z hBq hFB'q (by omega) hrelZB.1
      have huniq := uniqueness_decomp_robust_space (r := 13) (s := 3) (by omega) hZrob hBq
        hFB'_alg hFB'q (hFB'_rk.le.trans hdB_Z_le3)
        (W.subalgebra_le_addLinear hLQ_lin hFB_alg) hFBq hEB_rk
      rw [hquotZB]
      rintro _ ⟨⟨u, hu⟩, hu_old, rfl⟩
      have hu_sup : u ∈ linSpaceOld EB ⊔ Z.V₁ := huniq ▸ Submodule.mem_sup_left hu_old
      rcases Submodule.mem_sup.mp hu_sup with ⟨v, hv_old, w, hwZ, rfl⟩
      have hv_lin : v ∈ linearForms σ K := linSpaceOld_le_linearForms hEBq hv_old
      have hw_lin : w ∈ linearForms σ K := Z.hV₁ hwZ
      have h1 : (⟨v + w, hu⟩ : linearForms σ K) = ⟨v, hv_lin⟩ + ⟨w, hw_lin⟩ := rfl
      have hw0 : Z.mkLinearQuot ⟨w, hw_lin⟩ = 0 := (Z.toLinearQuot_eq_zero_iff hw_lin).mpr hwZ
      rw [h1, map_add, hw0, add_zero]
      exact ⟨W.mkLinearQuot ⟨v, hv_lin⟩, hquotB.symm ▸ ⟨⟨v, hv_lin⟩, hv_old, rfl⟩, rfl⟩
    have hlt_dim : Module.finrank K (relLinQuot Z B) < Module.finrank K (relLinQuot W B) := by
      have : FiniteDimensional K (relLinQuot W B) := (finrank_relLinQuot_le_eight W B).1
      let qR : relLinQuot W B →ₗ[K] LinearQuot Z := q.domRestrict (relLinQuot W B)
      have hrg : LinearMap.range qR = (relLinQuot W B).map q := by
        ext x; simp [qR]
      have hker_R : Module.finrank K (LinearMap.ker qR) =
          Module.finrank K (relLinQuot W Q ⊓ relLinQuot W B : Submodule K (LinearQuot W)) := by
        have hker_eq : (LinearMap.ker qR).map (relLinQuot W B).subtype =
            relLinQuot W Q ⊓ relLinQuot W B := by
          ext v
          simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf,
            qR, LinearMap.domRestrict_apply]
          constructor
          · rintro ⟨⟨x, hx⟩, hqx, rfl⟩
            exact ⟨hker_q ▸ hqx, hx⟩
          · rintro ⟨hvQ, hvB⟩
            have hv_ker : v ∈ LinearMap.ker q := hker_q.symm ▸ hvQ
            exact ⟨⟨v, hvB⟩, hv_ker, rfl⟩
        rw [← hker_eq]
        exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (relLinQuot W B).subtype
          (Submodule.subtype_injective _) (LinearMap.ker qR))
      have hrn := LinearMap.finrank_range_add_finrank_ker qR
      rw [hrg, hker_R] at hrn
      have hmono : Module.finrank K (relLinQuot Z B) ≤ Module.finrank K ((relLinQuot W B).map q) :=
        Submodule.finrank_mono hZ_le_map
      omega
    exact (mem_cleanBadSet_iff_finrank_lt W hLQ_lin hBF (Or.inr hBq)).mpr hlt_dim
  let Rof : MvPolynomial σ K → MvPolynomial σ K := fun P ↦
    if hP : P ∈ FSpanRel F Q then
      Classical.choose (exists_third_in_span_of_mem_FSpanRel hcfg hQF2 hP)
    else 0
  have hRof_spec : ∀ P ∈ FSpanRel F Q, Rof P ∈ F2 F ∧ Rof P ≠ Q ∧ Rof P ≠ P ∧
      Rof P ∈ Submodule.span K ({Q, P} : Set (MvPolynomial σ K)) := fun P hP ↦ by
    have hdef : Rof P = Classical.choose (exists_third_in_span_of_mem_FSpanRel hcfg hQF2 hP) := by
      simp only [Rof, hP, ↓reduceDIte]
    rw [hdef]
    exact Classical.choose_spec (exists_third_in_span_of_mem_FSpanRel hcfg hQF2 hP)
  have hP_ne_Q : ∀ P ∈ FSpanRel F Q, P ≠ Q := fun P hP ↦
    (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2.1
  let S_HG := (FSpanRel F Q).filter fun P ↦ P ∈ F2Univ W F ∧ Rof P ∈ F2NonUniv W F
  let S_RH := (FSpanRel F Q).filter fun P ↦ Rof P ∈ F2Univ W F
  -- Bound `S_HG.card < γ * F.card` via disjoint split into unique-`Rof` (in `F2NonUniv`) and
  -- duplicate-`Rof` (in `F2Univ`)!
  have hS_HG_lt : (S_HG.card : ℝ) < γ * (F.card : ℝ) := by
    let S_dup := S_HG.filter fun P ↦ ∃ P' ∈ S_HG, P' ≠ P ∧ Rof P' = Rof P
    let S_uniq := S_HG \ S_dup
    have hdup_sub : S_dup ⊆ cleanBadSet W hLQ_lin F ∩ F2Univ W F := by
      intro P hP
      have hPHG := (Finset.mem_filter.mp hP).1
      obtain ⟨P', hP'HG, hne, heq⟩ := (Finset.mem_filter.mp hP).2
      have hPsp := (Finset.mem_filter.mp hPHG).1
      have hP'sp := (Finset.mem_filter.mp hP'HG).1
      have hPH := (Finset.mem_filter.mp hPHG).2.1
      have hP'H := (Finset.mem_filter.mp hP'HG).2.1
      obtain ⟨α₁, β₁, h1⟩ := Submodule.mem_span_pair.mp (hRof_spec P hPsp).2.2.2
      obtain ⟨α₂, β₂, h2⟩ := Submodule.mem_span_pair.mp (hRof_spec P' hP'sp).2.2.2
      have hα_ne : α₁ ≠ α₂ := by
        rintro rfl
        have hcomb : β₁ • P = β₂ • P' := add_left_cancel (h1.trans (heq.symm.trans h2.symm))
        have hPF : P ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp hPH).1).1
        have hP'F : P' ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp hP'H).1).1
        have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hPF hP'F hne.symm
        have h0 := Fintype.linearIndependent_iff.mp hind ![β₁, -β₂] (by
          simpa [Fin.sum_univ_two, neg_smul, ← sub_eq_add_neg] using sub_eq_zero.mpr hcomb)
        have hβ₁0 : β₁ = 0 := h0 0
        rw [hβ₁0, zero_smul, add_zero] at h1
        have hRF : Rof P ∈ F := (Finset.mem_filter.mp (hRof_spec P hPsp).1).1
        have hindQ := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hQF hRF
          (hRof_spec P hPsp).2.1.symm
        exact (linearIndependent_pair_iff_not_proportional hQ0).mp hindQ α₁ h1.symm
      have hQsp : Q ∈ Submodule.span K ({P, P'} : Set _) := by
        have hsub : (α₁ - α₂) • Q = β₂ • P' - β₁ • P := by
          have : α₁ • Q + β₁ • P = α₂ • Q + β₂ • P' := h1.trans (heq.symm.trans h2.symm)
          rw [sub_smul]; linear_combination this
        have hQeq : Q = (-(α₁ - α₂)⁻¹ * β₁) • P + ((α₁ - α₂)⁻¹ * β₂) • P' := by
          rw [← inv_smul_smul₀ (sub_ne_zero.mpr hα_ne) Q, hsub, smul_sub, smul_smul, smul_smul,
            neg_mul, neg_smul]; abel
        rw [hQeq]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      exact Finset.mem_inter.mpr ⟨(hcaseA hPH hP'H hQsp).1, hPH⟩
    have huniq_sub : S_uniq.image Rof ⊆ cleanBadSet W hLQ_lin F ∩ F2NonUniv W F := by
      intro R hR
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hR
      have hPHG := (Finset.mem_sdiff.mp hP).1
      have hPsp := (Finset.mem_filter.mp hPHG).1
      have hPH := (Finset.mem_filter.mp hPHG).2.1
      have hRG := (Finset.mem_filter.mp hPHG).2.2
      have hRs := hRof_spec P hPsp
      exact Finset.mem_inter.mpr ⟨hcaseB hPH hRG hRs.2.1 hRs.2.2.1 hRs.2.2.2, hRG⟩
    have huniq_inj : Set.InjOn Rof (S_uniq : Set (MvPolynomial σ K)) := by
      intro P₁ h1 P₂ h2 heq
      by_contra h12
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp h1).1, P₂, (Finset.mem_sdiff.mp h2).1, Ne.symm h12, heq.symm⟩)
    have hdisj : Disjoint (cleanBadSet W hLQ_lin F ∩ F2Univ W F)
        (cleanBadSet W hLQ_lin F ∩ F2NonUniv W F) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
    have hcard_le : S_HG.card ≤ (cleanBadSet W hLQ_lin F).card := by
      have h1 : S_uniq.card + S_dup.card = S_HG.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
      have h2 : S_dup.card ≤ (cleanBadSet W hLQ_lin F ∩ F2Univ W F).card :=
        Finset.card_le_card hdup_sub
      have h3 : S_uniq.card ≤ (cleanBadSet W hLQ_lin F ∩ F2NonUniv W F).card := by
        rw [← Finset.card_image_of_injOn huniq_inj]; exact Finset.card_le_card huniq_sub
      have h4 : (cleanBadSet W hLQ_lin F ∩ F2Univ W F).card +
          (cleanBadSet W hLQ_lin F ∩ F2NonUniv W F).card ≤ (cleanBadSet W hLQ_lin F).card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset
          Finset.inter_subset_left Finset.inter_subset_left)
      omega
    have hlt := hcl.card_cleanBadSet_lt hFne hLQ_lin hLQ_dim
    exact (Nat.cast_le.mpr hcard_le).trans_lt hlt
  -- Bound `S_RH.card < γ * F.card` via `S_RH ⊆ cleanBadSet W hLQ_lin F`!
  have hS_RH_lt : (S_RH.card : ℝ) < γ * (F.card : ℝ) := by
    have hsub : S_RH ⊆ cleanBadSet W hLQ_lin F := by
      intro P hP
      have hPsp := (Finset.mem_filter.mp hP).1
      have hRH := (Finset.mem_filter.mp hP).2
      have hRs := hRof_spec P hPsp
      have hPF2 : P ∈ F2 F := (Finset.mem_filter.mp (Finset.mem_filter.mp hPsp).1).1
      have hPF : P ∈ F := (Finset.mem_filter.mp hPF2).1
      have hRF : Rof P ∈ F := (Finset.mem_filter.mp hRs.1).1
      obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp hRs.2.2.2
      have hα0 : α ≠ 0 := by
        rintro rfl; rw [zero_smul, zero_add] at hαβ
        have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hPF hRF hRs.2.2.1.symm
        exact (linearIndependent_pair_iff_not_proportional
          ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 P hPF).ne_zero).mp hind β hαβ.symm
      have hβ0 : β ≠ 0 := by
        rintro rfl; rw [zero_smul, add_zero] at hαβ
        have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hQF hRF hRs.2.1.symm
        exact (linearIndependent_pair_iff_not_proportional hQ0).mp hind α hαβ.symm
      by_cases hPH : P ∈ F2Univ W F
      · have hQsp : Q ∈ Submodule.span K ({P, Rof P} : Set _) := by
          have h1 : α • Q = Rof P - β • P := eq_sub_of_add_eq hαβ
          have hQeq : Q = (-(α⁻¹ * β)) • P + α⁻¹ • Rof P := by
            rw [← inv_smul_smul₀ hα0 Q, h1, smul_sub, smul_smul, neg_smul]; abel
          rw [hQeq]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.smul_mem _ _ (Submodule.subset_span
              (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        exact (hcaseA hPH hRH hQsp).1
      · have hPG : P ∈ F2NonUniv W F := Finset.mem_sdiff.mpr ⟨hPF2, hPH⟩
        have hPsp' : P ∈ Submodule.span K ({Q, Rof P} : Set _) := by
          have h1 : β • P = Rof P - α • Q := eq_sub_of_add_eq' hαβ
          have hPeq : P = (-(β⁻¹ * α)) • Q + β⁻¹ • Rof P := by
            calc
              P = β⁻¹ • (β • P) := (inv_smul_smul₀ hβ0 P).symm
              _ = β⁻¹ • (Rof P - α • Q) := by rw [h1]
              _ = (-(β⁻¹ * α)) • Q + β⁻¹ • Rof P := by rw [smul_sub, smul_smul, neg_smul]; abel
          have hP_in : (-(β⁻¹ * α)) • Q + β⁻¹ • Rof P ∈
              Submodule.span K ({Q, Rof P} : Set (MvPolynomial σ K)) :=
            Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
              (Submodule.smul_mem _ _ (Submodule.subset_span
                (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
          rwa [← hPeq] at hP_in
        exact hcaseB hRH hPG (hP_ne_Q P hPsp) hRs.2.2.1.symm hPsp'
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans_lt
      (hcl.card_cleanBadSet_lt hFne hLQ_lin hLQ_dim)
  let Good := FSpanRel F Q \ (S_HG ∪ S_RH)
  have hGood_sub : Good ⊆ (F2NonUniv W F).filter fun P ↦ P ≠ Q ∧ ∃ R ∈ F2NonUniv W F,
      R ≠ Q ∧ R ≠ P ∧ R ∈ Submodule.span K ({Q, P} : Set (MvPolynomial σ K)) := by
    intro P hP
    have hPsp := (Finset.mem_sdiff.mp hP).1
    have hnot := (Finset.mem_sdiff.mp hP).2
    have hPF2 : P ∈ F2 F := (Finset.mem_filter.mp (Finset.mem_filter.mp hPsp).1).1
    have hRs := hRof_spec P hPsp
    have hRnotH : Rof P ∉ F2Univ W F := fun h ↦
      hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hPsp, h⟩))
    have hRG : Rof P ∈ F2NonUniv W F := Finset.mem_sdiff.mpr ⟨hRs.1, hRnotH⟩
    have hPnotH : P ∉ F2Univ W F := fun h ↦
      hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hPsp, h, hRG⟩))
    have hPG : P ∈ F2NonUniv W F := Finset.mem_sdiff.mpr ⟨hPF2, hPnotH⟩
    exact Finset.mem_filter.mpr ⟨hPG, hP_ne_Q P hPsp, Rof P, hRG, hRs.2.1, hRs.2.2.1, hRs.2.2.2⟩
  have hGood_ge : (ε - 2 * γ) * (F.card : ℝ) ≤ (Good.card : ℝ) := by
    have hsub : FSpanRel F Q ⊆ Good ∪ (S_HG ∪ S_RH) := by
      intro P hP
      by_cases hm : P ∈ S_HG ∪ S_RH
      · exact Finset.mem_union_right _ hm
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hP, hm⟩)
    have hle : (FSpanRel F Q).card ≤ Good.card + S_HG.card + S_RH.card := by
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le S_HG S_RH
      omega
    have hler : ((FSpanRel F Q).card : ℝ) ≤
      (Good.card : ℝ) + (S_HG.card : ℝ) + (S_RH.card : ℝ) := by
      exact_mod_cast hle
    linarith
  exact hGood_ge.trans (Nat.cast_le.mpr (Finset.card_le_card hGood_sub))

/-- Helper: if `Q ∈ U.subalgebra ∩ S_2`, `Fi ∈ F2Univ U F`, and `Gi ∈ span {Q, Fi}` (`Gi ∈ F2 F`),
then `Gi ∈ F2Univ U F`. -/
private lemma mem_F2Univ_of_mem_span_subalgebra {σ K : Type*} [Field K]
    {F : Finset (MvPolynomial σ K)} {U : GradedPair σ K} (hUrob : IsRobustSpace 17 U)
    {Q Fi Gi : MvPolynomial σ K} (hQq : Q ∈ quadForms σ K) (hQU : Q ∈ U.subalgebra)
    (hFi : Fi ∈ F2Univ U F) (hGi : Gi ∈ F2 F)
    (hGsp : Gi ∈ Submodule.span K ({Q, Fi} : Set (MvPolynomial σ K))) : Gi ∈ F2Univ U F := by
  classical
  have hGiq : Gi ∈ quadForms σ K := (Finset.mem_filter.mp hGi).2
  refine Finset.mem_filter.mpr ⟨hGi, ?_⟩
  by_cases hGiU : Gi ∈ U.subalgebra
  · exact Or.inl hGiU
  · refine Or.inr ?_
    obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp hGsp
    have hFiq : Fi ∈ quadForms σ K := (Finset.mem_filter.mp (Finset.mem_filter.mp hFi).1).2
    rcases (Finset.mem_filter.mp hFi).2 with hFiU | hFiu
    · exfalso; exact hGiU (hαβ ▸ Subalgebra.add_mem _ (Subalgebra.smul_mem _ hQU α)
        (Subalgebra.smul_mem _ hFiU β))
    · obtain ⟨z, hz, -, hspF⟩ := (univariate_quad_decomp (by omega) hUrob hFiq hFiu).1
      obtain ⟨F₀, hF₀_alg, hF₀q, c, v, hvU, hFi_eq, -, -⟩ :=
        (univariate_quad_decomp (by omega) hUrob hFiq hFiu).2 hz hspF
      have hG₀_alg : α • Q + β • F₀ ∈ U.subalgebra :=
        Subalgebra.add_mem _ (Subalgebra.smul_mem _ hQU α) (Subalgebra.smul_mem _ hF₀_alg β)
      have hG₀q : α • Q + β • F₀ ∈ quadForms σ K :=
        Submodule.add_mem _ (Submodule.smul_mem _ α hQq) (Submodule.smul_mem _ β hF₀q)
      exact isUnivariateOver_of_sub_eq_mul (c := β * c) hUrob hGiq hGiU hG₀_alg hG₀q hz
        (U.V₁.smul_mem β hvU) (by
          rw [← hαβ, hFi_eq]; simp only [MvPolynomial.smul_eq_C_mul, map_mul]; ring)

/-- Helper: iterative cleanup loop for `control_FSpan` (`fspan.tex:91-103`). -/
private lemma control_FSpan_loop {σ K : Type*} [Field K]
    {ε γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {F : Finset (MvPolynomial σ K)}
    {W : GradedPair σ K} (hcl : IsCleanSpace 17 γ F W)
    [Module.Finite K W.V₁] [Module.Finite K W.V₂] (k : ℕ) :
    ∃ U : GradedPair σ K,
      IsCleanSpace 17 γ F U ∧
      Module.Finite K U.V₁ ∧ Module.Finite K U.V₂ ∧
      W.subalgebra ≤ U.subalgebra ∧ W.ideal ≤ U.ideal ∧ W.V₁ ≤ U.V₁ ∧
      (Module.finrank K U.V₂ : ℝ) ≤ (Module.finrank K W.V₂ : ℝ) + (k : ℝ) ∧
      (Module.finrank K U.V₁ : ℝ) ≤ (Module.finrank K W.V₁ : ℝ) +
        (k : ℝ) * (128 / γ) + 68 * (k : ℝ) * (Module.finrank K W.V₂ : ℝ) +
        34 * (k : ℝ) * ((k : ℝ) + 1) ∧
      ((k : ℝ) * (ε * (F.card : ℝ) / 3) ≤ ((F2Univ U F).card : ℝ) ∨
        ¬ (∃ Q ∈ F2NonUniv U F, ∃ (t : ℕ) (f g : Fin t → MvPolynomial σ K),
          ε * (F.card : ℝ) / 3 ≤ (t : ℝ) ∧ Function.Injective f ∧ Function.Injective g ∧
          ∀ i : Fin t, f i ∈ F2Univ U F ∧ g i ∈ F2NonUniv U F ∧
            g i ∈ Submodule.span K ({Q, f i} : Set (MvPolynomial σ K)))) := by
  classical
  induction k with
  | zero =>
    refine ⟨W, hcl, inferInstance, inferInstance, le_rfl, le_rfl, le_rfl, by simp, by simp,
      Or.inl (by simp)⟩
  | succ k ih =>
    obtain ⟨U, hUcl, hUf1, hUf2, hWalg, hWid, hWV₁, hdim2, hdim1, hdone⟩ := ih
    rcases hdone with hcard_k | hno1
    · by_cases hc1 : ∃ Q ∈ F2NonUniv U F, ∃ (t : ℕ) (f g : Fin t → MvPolynomial σ K),
          ε * (F.card : ℝ) / 3 ≤ (t : ℝ) ∧ Function.Injective f ∧ Function.Injective g ∧
          ∀ i : Fin t, f i ∈ F2Univ U F ∧ g i ∈ F2NonUniv U F ∧
            g i ∈ Submodule.span K ({Q, f i} : Set (MvPolynomial σ K))
      · obtain ⟨Q, hQG, t, f, g, ht_ge, -, hg_inj, hfg⟩ := hc1
        have hQF2 : Q ∈ F2 F := (Finset.mem_sdiff.mp hQG).1
        have hQq : Q ∈ quadForms σ K := (Finset.mem_filter.mp hQF2).2
        let U' : GradedPair σ K :=
          ⟨U.V₁, U.V₂ ⊔ (K ∙ Q), U.hV₁,
            sup_le U.hV₂ (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact hQq)⟩
        have : Module.Finite K U.V₁ := hUf1
        have : Module.Finite K U.V₂ := hUf2
        have : Module.Finite K (K ∙ Q) := FiniteDimensional.span_of_finite K (Set.toFinite _)
        have hU'f1 : Module.Finite K U'.V₁ := hUf1
        have hU'f2 : Module.Finite K U'.V₂ := inferInstance
        have hU'_dim2 : Module.finrank K U'.V₂ ≤ Module.finrank K U.V₂ + 1 := by
          have h1 := Submodule.finrank_add_le_finrank_add_finrank U.V₂ (K ∙ Q)
          have h2 := finrank_span_singleton_le (K := K) Q
          exact h1.trans (Nat.add_le_add_left h2 _)
        obtain ⟨U₁, hU₁cl, hU₁f1, hU₁f2, hU'alg, hU'id, hU₁V₂_le, hU'V₁_le, hU₁_dim1⟩ :=
          ideal_cleanup F U' (r := 17) le_rfl hγ0 hγ1
        have hU_le_U' : U.subalgebra ≤ U'.subalgebra :=
          GradedPair.subalgebra_mono (V := U) (W := U') le_rfl le_sup_left
        have hU_id_U' : U.ideal ≤ U'.ideal :=
          Ideal.span_mono (show U.space ≤ U'.space from sup_le_sup le_rfl le_sup_left)
        have hU_le_U₁ : U.subalgebra ≤ U₁.subalgebra := hU_le_U'.trans hU'alg
        have hQ_U₁ : Q ∈ U₁.subalgebra :=
          hU'alg (U'.V₂_le_subalgebra
            (Submodule.mem_sup_right (Submodule.mem_span_singleton_self Q)))
        have hH_sub : F2Univ U F ⊆ F2Univ U₁ F :=
          F2Univ_subset_of_le (isCleanSpace_iff.mp hUcl).2.2.2.1
            (isCleanSpace_iff.mp hU₁cl).2.2.2.1 hU_le_U₁ hU'V₁_le F
        have hg_new : (Finset.univ : Finset (Fin t)).image g ⊆ F2Univ U₁ F ∧
            Disjoint (F2Univ U F) ((Finset.univ : Finset (Fin t)).image g) := by
          refine ⟨?_, ?_⟩
          · intro z hz
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
            exact mem_F2Univ_of_mem_span_subalgebra (isCleanSpace_iff.mp hU₁cl).2.2.2.1 hQq hQ_U₁
              (hH_sub (hfg i).1) (Finset.mem_sdiff.mp (hfg i).2.1).1 (hfg i).2.2
          · rw [Finset.disjoint_right]
            intro z hz
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
            exact (Finset.mem_sdiff.mp (hfg i).2.1).2
        have hcard_gain : (F2Univ U F).card + t ≤ (F2Univ U₁ F).card := by
          have h1 : (F2Univ U F ∪ (Finset.univ : Finset (Fin t)).image g).card =
              (F2Univ U F).card + t := by
            rw [Finset.card_union_of_disjoint hg_new.2, Finset.card_image_of_injective _ hg_inj,
              Finset.card_univ, Fintype.card_fin]
          rw [← h1]
          exact Finset.card_le_card (Finset.union_subset hH_sub hg_new.1)
        have hU₁_dim2 : Module.finrank K U₁.V₂ ≤ Module.finrank K U.V₂ + 1 := by
          have : FiniteDimensional K U'.V₂ := hU'f2
          exact (Submodule.finrank_mono hU₁V₂_le).trans hU'_dim2
        have hU₁_dim2_r : (Module.finrank K U₁.V₂ : ℝ) ≤
            (Module.finrank K W.V₂ : ℝ) + ((k + 1 : ℕ) : ℝ) := by
          have h1 : (Module.finrank K U₁.V₂ : ℝ) ≤ (Module.finrank K U.V₂ : ℝ) + 1 := by
            exact_mod_cast hU₁_dim2
          push_cast; linarith
        have hU₁_dim1_r : (Module.finrank K U₁.V₁ : ℝ) ≤ (Module.finrank K W.V₁ : ℝ) +
            ((k + 1 : ℕ) : ℝ) * (128 / γ) +
            68 * ((k + 1 : ℕ) : ℝ) * (Module.finrank K W.V₂ : ℝ) +
            34 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) := by
          have hU'2_r : (Module.finrank K U'.V₂ : ℝ) ≤
              (Module.finrank K W.V₂ : ℝ) + (k : ℝ) + 1 := by
            have h1 : (Module.finrank K U'.V₂ : ℝ) ≤ (Module.finrank K U.V₂ : ℝ) + 1 := by
              exact_mod_cast hU'_dim2
            linarith
          have hU'1_eq : Module.finrank K U'.V₁ = Module.finrank K U.V₁ := rfl
          rw [hU'1_eq] at hU₁_dim1
          push_cast
          nlinarith
        have hcard_gain_r : ((k + 1 : ℕ) : ℝ) * (ε * (F.card : ℝ) / 3) ≤
            ((F2Univ U₁ F).card : ℝ) := by
          have h1 : ((F2Univ U F).card : ℝ) + (t : ℝ) ≤ ((F2Univ U₁ F).card : ℝ) := by
            exact_mod_cast hcard_gain
          push_cast; linarith
        exact ⟨U₁, hU₁cl, hU₁f1, hU₁f2, hWalg.trans hU_le_U₁, hWid.trans (hU_id_U'.trans hU'id),
          hWV₁.trans hU'V₁_le, hU₁_dim2_r, hU₁_dim1_r, Or.inl hcard_gain_r⟩
      · refine ⟨U, hUcl, hUf1, hUf2, hWalg, hWid, hWV₁, by push_cast; linarith, by
          push_cast; have : (0 : ℝ) ≤ 128 / γ + 68 * (Module.finrank K W.V₂ : ℝ) +
            68 * ((k : ℝ) + 1) := by positivity
          nlinarith, Or.inr hc1⟩
    · refine ⟨U, hUcl, hUf1, hUf2, hWalg, hWid, hWV₁, by push_cast; linarith, by
        push_cast; have : (0 : ℝ) ≤ 128 / γ + 68 * (Module.finrank K W.V₂ : ℝ) +
          68 * ((k : ℝ) + 1) := by positivity
        nlinarith, Or.inr hno1⟩

/-- Pure arithmetic helper for the `dim U.V₁` bound in `control_FSpan`. -/
private lemma control_FSpan_dim1_bound {δ w1 w2 k u1_ut u2' u1 : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hw2 : 0 ≤ w2) (hk0 : 0 ≤ k) (hk : k ≤ 40 / δ)
    (hu1_ut : u1_ut ≤ w1 + k * (128 / (δ / 1000) ^ 3) + 68 * k * w2 + 34 * k * (k + 1))
    (hu2' : u2' ≤ w2 + 430 / δ) (hu1 : u1 ≤ 128 / (δ / 1000) ^ 3 + u1_ut + 4 * u2' * 17) :
    u1 ≤ w1 + 3400 * w2 / δ + 6500000000000 / δ ^ 4 := by
  have hγ : 128 / (δ / 1000) ^ 3 = 128000000000 / δ ^ 3 := by field_simp; ring
  have hp1 : 1 / δ ≤ 1 / δ ^ 4 := by
    rw [div_le_div_iff₀ hδ0 (by positivity)]; have := pow_le_one₀ (n := 3) hδ0.le hδ1; nlinarith
  have hp2 : 1 / δ ^ 2 ≤ 1 / δ ^ 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := pow_le_one₀ (n := 2) hδ0.le hδ1; nlinarith [sq_nonneg δ]
  have hp3 : 1 / δ ^ 3 ≤ 1 / δ ^ 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : δ ^ 4 = δ ^ 3 * δ := by ring
    nlinarith [show (0 : ℝ) ≤ δ ^ 3 by positivity]
  have hw2_1 : 68 * k * w2 ≤ 2720 * w2 / δ := by
    rw [← show 68 * (40 / δ) * w2 = 2720 * w2 / δ by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) hw2
  have hw2_2 : 68 * w2 ≤ 680 * w2 / δ := by rw [le_div_iff₀ hδ0]; nlinarith
  have hkg : k * (128000000000 / δ ^ 3) ≤ 5120000000000 / δ ^ 4 := by
    have h1 := mul_le_mul_of_nonneg_right hk (by positivity : (0 : ℝ) ≤ 128000000000 / δ ^ 3)
    linarith [show (40 / δ) * (128000000000 / δ ^ 3) = 5120000000000 / δ ^ 4 by field_simp; ring]
  have hksq : 34 * k * (k + 1) ≤ 55760 / δ ^ 2 := by
    have h1 : k + 1 ≤ 41 / δ := by
      have : (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
      linarith [show 40 / δ + 1 / δ = 41 / δ by ring]
    have h2 := mul_le_mul hk h1 (by positivity) (by positivity)
    linarith [show 34 * (40 / δ) * (41 / δ) = 55760 / δ ^ 2 by field_simp; ring]
  have hS1 : 2720 * w2 / δ + 680 * w2 / δ = 3400 * w2 / δ := by ring
  have hpos4 : (0 : ℝ) ≤ (δ ^ 4)⁻¹ := by positivity
  rw [hγ] at hu1 hu1_ut
  simp only [div_eq_mul_inv, one_mul] at hp1 hp2 hp3 hw2_1 hw2_2 hS1 hkg hksq hu2' hu1 hu1_ut ⊢
  linarith

/-- **Lemma (, `fspan.tex:84-113`)**:
let `W` be a `(17, (δ / 1000) ^ 3)`-clean finite-dimensional graded pair over `F` (`ε = δ / 10`)
such that `FSquare F ε ⊆ W.subalgebra` and every form in `FLinear F ε ∪ FDeg F ε` belongs to
`F2Univ W F`. Then there exists a `(17, (δ / 1000) ^ 3)`-clean finite-dimensional graded pair `U`
such that `W.subalgebra ≤ U.subalgebra`, `W.ideal ≤ U.ideal`, `W.V₁ ≤ U.V₁`, every form in `F2 F`
(and in particular `FSpan F ε`) belongs to `F2Univ U F`, and:
* `dim U.V₂ ≤ dim W.V₂ + 430 / δ`,
* `dim U.V₁ ≤ dim W.V₁ + 3400 * dim W.V₂ / δ + 6500000000000 / δ ^ 4`. -/
theorem control_FSpan {σ K : Type*} [Field K] [CharZero K]
    {δ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    {W : GradedPair σ K} (hcl : IsCleanSpace 17 ((δ / 1000) ^ 3) F W)
    [Module.Finite K W.V₁] [Module.Finite K W.V₂]
    (hsq : ∀ Q ∈ FSquare F (δ / 10), Q ∈ W.subalgebra)
    (hlin_deg : ∀ Q, (Q ∈ FLinear F (δ / 10) ∨ Q ∈ FDeg F (δ / 10)) → Q ∈ F2Univ W F) :
    ∃ U : GradedPair σ K,
      IsCleanSpace 17 ((δ / 1000) ^ 3) F U ∧
      Module.Finite K U.V₁ ∧ Module.Finite K U.V₂ ∧
      W.subalgebra ≤ U.subalgebra ∧ W.ideal ≤ U.ideal ∧ W.V₁ ≤ U.V₁ ∧
      (∀ Q ∈ F2 F, Q ∈ F2Univ U F) ∧
      (Module.finrank K U.V₂ : ℝ) ≤ (Module.finrank K W.V₂ : ℝ) + 430 / δ ∧
      (Module.finrank K U.V₁ : ℝ) ≤ (Module.finrank K W.V₁ : ℝ) +
        3400 * (Module.finrank K W.V₂ : ℝ) / δ + 6500000000000 / δ ^ 4 := by
  classical
  set ε := δ / 10
  set γ := (δ / 1000) ^ 3
  have hδ0 : 0 < δ := (isDeltaRadSG2Config_iff.mp hcfg).1
  have hδ1 : δ ≤ 1 := (isDeltaRadSG2Config_iff.mp hcfg).2.1
  have hε0 : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 10 := by dsimp only [ε]; linarith
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := by
    have h1 : δ / 1000 ≤ 1 / 1000 := by linarith
    have h2 : (δ / 1000) ^ 3 ≤ (1 / 1000 : ℝ) ^ 3 := by nlinarith [sq_nonneg (δ / 1000)]
    dsimp only [γ]
    linarith [show ((1 / 1000 : ℝ) ^ 3) < 1 by norm_num]
  by_cases hF0 : F.card = 0
  · refine ⟨W, hcl, inferInstance, inferInstance, le_rfl, le_rfl, le_rfl, fun Q hQ ↦ ?_,
      by linarith [show (0 : ℝ) ≤ 430 / δ by positivity],
      by have : (0 : ℝ) ≤ 3400 * (Module.finrank K W.V₂ : ℝ) / δ + 6500000000000 / δ ^ 4 := by
           positivity
         linarith⟩
    have hQF : Q ∈ F := (Finset.mem_filter.mp hQ).1
    rw [Finset.card_eq_zero.mp hF0] at hQF
    exact (Finset.notMem_empty _ hQF).elim
  have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hF0)
  let HasCase1 (U : GradedPair σ K) : Prop :=
    ∃ Q ∈ F2NonUniv U F, ∃ (t : ℕ) (f g : Fin t → MvPolynomial σ K),
      ε * (F.card : ℝ) / 3 ≤ (t : ℝ) ∧ Function.Injective f ∧ Function.Injective g ∧
      ∀ i : Fin t, f i ∈ F2Univ U F ∧ g i ∈ F2NonUniv U F ∧
        g i ∈ Submodule.span K ({Q, f i} : Set (MvPolynomial σ K))
  let K_lim : ℕ := Nat.floor (3 / ε) + 1
  obtain ⟨Ut, hUt_cl, hUt_f1, hUt_f2, hW_Ut_alg, hW_Ut_id, hW_Ut_V₁, hUt_dim2, hUt_dim1,
    hUt_done⟩ :=
    control_FSpan_loop (ε := ε) hγ0 hγ1 hcl K_lim
  have hno_case1 : ¬ HasCase1 Ut := by
    rcases hUt_done with hcard_ge | hno1
    · exfalso
      have hK_gt : 3 / ε < (K_lim : ℝ) := by
        dsimp only [K_lim]; push_cast; exact Nat.lt_floor_add_one (3 / ε)
      have hcard_le : ((F2Univ Ut F).card : ℝ) ≤ (F.card : ℝ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)
      have h1 : (F.card : ℝ) < (K_lim : ℝ) * (ε * (F.card : ℝ) / 3) := by
        have h2 : 3 < (K_lim : ℝ) * ε := (div_lt_iff₀ hε0).mp hK_gt
        nlinarith
      linarith
    · exact hno1
  -- Show `G := F2NonUniv Ut F` is an `(ε / 3)`-linear SG configuration (`fspan.tex:105`)!
  let G := F2NonUniv Ut F
  have hG_sub_FSpan : G ⊆ FSpan F ε := by
    intro Q hQG
    have hQF2 : Q ∈ F2 F := (Finset.mem_sdiff.mp hQG).1
    have hQ_notH : Q ∉ F2Univ Ut F := (Finset.mem_sdiff.mp hQG).2
    have hH_mono : F2Univ W F ⊆ F2Univ Ut F :=
      F2Univ_subset_of_le (isCleanSpace_iff.mp hcl).2.2.2.1
        (isCleanSpace_iff.mp hUt_cl).2.2.2.1 hW_Ut_alg hW_Ut_V₁ F
    by_contra hnot_sp
    have hnot_lin : Q ∉ FLinear F ε := fun h ↦
      hQ_notH (hH_mono (hlin_deg Q (Or.inl h)))
    have hnot_deg : Q ∉ FDeg F ε := fun h ↦
      hQ_notH (hH_mono (hlin_deg Q (Or.inr h)))
    have hQ_sq : Q ∈ FSquare F ε :=
      Finset.mem_sdiff.mpr ⟨hQF2, by simp [hnot_sp, hnot_lin, hnot_deg]⟩
    exact hQ_notH (Finset.mem_filter.mpr ⟨hQF2, Or.inl (hW_Ut_alg (hsq Q hQ_sq))⟩)
  have hG_sg : IsDeltaLinearSGFormConfig K (ε / 3) G := by
    change PaperLib.Configuration.IsDeltaLinearSGConfig K (ε / 3) G
    rw [PaperLib.Configuration.isDeltaLinearSGConfig_iff]
    refine ⟨fun Q hQ ↦ ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 Q
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hQ).1).1).ne_zero,
      fun Q₁ hQ₁ Q₂ hQ₂ h12 c hc ↦ ?_,
      fun Q hQ ↦ ?_⟩
    · have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hQ₂).1).1
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hQ₁).1).1 h12.symm
      exact (linearIndependent_pair_iff_not_proportional
        ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 Q₂
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hQ₂).1).1).ne_zero).mp hind c hc
    · have hQF2 : Q ∈ F2 F := (Finset.mem_sdiff.mp hQ).1
      have hQq : Q ∈ quadForms σ K := (Finset.mem_filter.mp hQF2).2
      have hQsp : Q ∈ FSpan F ε := hG_sub_FSpan hQ
      let S := G.filter fun P ↦ P ≠ Q ∧ ∃ R ∈ G, R ≠ Q ∧ R ≠ P ∧
        R ∈ Submodule.span K ({Q, P} : Set (MvPolynomial σ K))
      have hS_ge_F : ε * (F.card : ℝ) / 3 ≤ (S.card : ℝ) := by
        by_cases hfar : IsQuadFar Ut 2 Q
        · rcases fspan_two_far_triples hcfg Ut hQsp hfar with ⟨t, f, g, ht, hf, hg, htri⟩ | hge
          · exfalso
            exact hno_case1 ⟨Q, hQ, t, f, g, ht, hf, hg, fun i ↦
              ⟨(htri i).1, (htri i).2.1, (htri i).2.2.2.2.2⟩⟩
          · exact hge
        · have hd2 : quadDist Ut Q ≤ 2 := by
            by_contra hgt
            apply hfar
            rw [isQuadFar_iff Ut 2 hQq]
            intro P hP hPq
            have := quadDist_le_of_mem Ut Q hP hPq; omega
          have hQ_notW : Q ∉ Ut.subalgebra := fun hQW ↦
            (Finset.mem_sdiff.mp hQ).2 (Finset.mem_filter.mpr ⟨hQF2, Or.inl hQW⟩)
          have hQ_notU : ¬ IsUnivariateOver Ut Q := fun hQu ↦
            (Finset.mem_sdiff.mp hQ).2 (Finset.mem_filter.mpr ⟨hQF2, Or.inr hQu⟩)
          have hd1 : 1 ≤ quadDist Ut Q := by
            by_contra h0; exact hQ_notW ((quadDist_eq_zero_iff Ut hQq).mp (by omega))
          have hdim2 : 2 ≤ Module.finrank K (relLinQuot Ut Q) := by
            have hge1 : 1 ≤ Module.finrank K (relLinQuot Ut Q) :=
              (one_le_finrank_relLinQuot_iff Ut (Or.inr hQq)).mpr
                ⟨quadDist Ut Q, hd1, by omega, isFormClose_iff.mpr (Or.inr
                  ((isQuadClose_iff_quadDist_eq Ut _ Q).mpr ⟨hQq, rfl⟩))⟩
            by_contra hlt
            exact hQ_notU (quadDist_eq_one_of_finrank_relLinQuot_eq_one
              (isCleanSpace_iff.mp hUt_cl).2.2.2.1 hQq (by omega) (by omega)).2
          have hge := fspan_one_two_close_triples hcfg hUt_cl hQsp hd1 hd2 hdim2
          have hγ_small : 2 * γ ≤ 2 * ε / 3 := by
            dsimp only [γ, ε]
            have hδ3 : δ ^ 3 ≤ δ := by
              calc
                δ ^ 3 = δ * δ ^ 2 := by ring
                _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (by nlinarith) hδ0.le
                _ = δ := mul_one δ
            nlinarith
          have hε_eq : ε = δ / 10 := rfl
          nlinarith
      refine ⟨S, Finset.filter_subset _ _, fun hQS ↦ (Finset.mem_filter.mp hQS).2.1 rfl, ?_,
        fun P hPS ↦ (Finset.mem_filter.mp hPS).2.2⟩
      have hG_le_F : (G.card : ℝ) ≤ (F.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_filter_le _ _)
      have hle : (ε / 3) * ((G.card : ℝ) - 1) ≤ ε * (F.card : ℝ) / 3 := by nlinarith
      linarith
  -- Apply `[DSW14]` (`exists_spanning_subset_of_linear_sg`) to `G` with parameter `ε / 3`!
  obtain ⟨B, hBG, hBcard, hBspan⟩ := exists_spanning_subset_of_linear_sg (by positivity)
    (by linarith) hG_sg
  let U' : GradedPair σ K :=
    ⟨Ut.V₁, Ut.V₂ ⊔ Submodule.span K (B : Set (MvPolynomial σ K)), Ut.hV₁,
      sup_le Ut.hV₂ (by
        rw [Submodule.span_le]
        intro P hPB; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hBG hPB)).1).2)⟩
  have : Module.Finite K Ut.V₁ := hUt_f1
  have : Module.Finite K Ut.V₂ := hUt_f2
  have : Module.Finite K (Submodule.span K (B : Set (MvPolynomial σ K))) :=
    FiniteDimensional.span_of_finite K (Finset.finite_toSet _)
  have hU'f1 : Module.Finite K U'.V₁ := hUt_f1
  have hU'f2 : Module.Finite K U'.V₂ := inferInstance
  obtain ⟨U, hUcl, hUf1, hUf2, hU'alg, hU'id, hUV₂_le, hU'V₁_le, hU_dim1⟩ :=
    ideal_cleanup F U' (r := 17) le_rfl hγ0 hγ1
  have hUt_le_U : Ut.subalgebra ≤ U.subalgebra :=
    (GradedPair.subalgebra_mono (V := Ut) (W := U') le_rfl le_sup_left).trans hU'alg
  have hUt_id_U : Ut.ideal ≤ U.ideal :=
    (Ideal.span_mono (show Ut.space ≤ U'.space from sup_le_sup le_rfl le_sup_left)).trans hU'id
  -- Every `Q ∈ F2 F` lies in `F2Univ U F`!
  have hall_F2 : ∀ Q ∈ F2 F, Q ∈ F2Univ U F := by
    intro Q hQF2
    by_cases hQUt : Q ∈ F2Univ Ut F
    · exact F2Univ_subset_of_le (isCleanSpace_iff.mp hUt_cl).2.2.2.1
        (isCleanSpace_iff.mp hUcl).2.2.2.1 hUt_le_U hU'V₁_le F hQUt
    · have hQG : Q ∈ G := Finset.mem_sdiff.mpr ⟨hQF2, hQUt⟩
      have hQ_sp : Q ∈ Submodule.span K (B : Set (MvPolynomial σ K)) :=
        hBspan.symm ▸ Submodule.subset_span (Finset.mem_coe.mpr hQG)
      have hQ_U : Q ∈ U.subalgebra :=
        hU'alg (U'.V₂_le_subalgebra (Submodule.mem_sup_right hQ_sp))
      exact Finset.mem_filter.mpr ⟨hQF2, Or.inl hQ_U⟩
  -- Check dimension bounds (`dim U.V₂ ≤ dim W.V₂ + 430 / δ`, `dim U.V₁ ≤ ...`).
  have hK_le : (K_lim : ℝ) ≤ 4 / ε := by
    have hfl : (Nat.floor (3 / ε) : ℝ) ≤ 3 / ε := Nat.floor_le (by positivity)
    have h1 : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
    have h31 : 3 / ε + 1 / ε = 4 / ε := by ring
    dsimp only [K_lim]; push_cast; linarith
  have hB_le : (B.card : ℝ) ≤ 39 / ε := by
    have : 13 / (ε / 3) = 39 / ε := by field_simp; ring
    linarith
  have hU'_dim2_r : (Module.finrank K U'.V₂ : ℝ) ≤ (Module.finrank K W.V₂ : ℝ) + 430 / δ := by
    have h1 := Submodule.finrank_add_le_finrank_add_finrank Ut.V₂
      (Submodule.span K (B : Set (MvPolynomial σ K)))
    have h2 : Module.finrank K (Submodule.span K (B : Set (MvPolynomial σ K))) ≤ B.card := by
      simpa using finrank_span_le_card (R := K) (B : Set (MvPolynomial σ K))
    have h12 : (Module.finrank K U'.V₂ : ℝ) ≤ (Module.finrank K Ut.V₂ : ℝ) + (B.card : ℝ) := by
      exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
    have h430 : 4 / ε + 39 / ε = 430 / δ := by dsimp only [ε]; field_simp; ring
    linarith
  have hU_dim2_r : (Module.finrank K U.V₂ : ℝ) ≤ (Module.finrank K W.V₂ : ℝ) + 430 / δ := by
    have : FiniteDimensional K U'.V₂ := hU'f2
    exact (Nat.cast_le.mpr (Submodule.finrank_mono hUV₂_le)).trans hU'_dim2_r
  have hU_dim1_r : (Module.finrank K U.V₁ : ℝ) ≤ (Module.finrank K W.V₁ : ℝ) +
      3400 * (Module.finrank K W.V₂ : ℝ) / δ + 6500000000000 / δ ^ 4 := by
    have hK_δ : (K_lim : ℝ) ≤ 40 / δ := by
      have : 4 / ε = 40 / δ := by dsimp only [ε]; field_simp; ring
      linarith
    exact control_FSpan_dim1_bound hδ0 hδ1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hK_δ hUt_dim1
      hU'_dim2_r (by simpa only [Nat.cast_ofNat] using hU_dim1)
  exact ⟨U, hUcl, hUf1, hUf2, hW_Ut_alg.trans hUt_le_U, hW_Ut_id.trans hUt_id_U,
    hW_Ut_V₁.trans hU'V₁_le, hall_F2, hU_dim2_r, hU_dim1_r⟩

end SpanControlSec

end Papers.arxiv_2203_05532

end
