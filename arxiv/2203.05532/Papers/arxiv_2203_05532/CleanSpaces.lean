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

public import Papers.arxiv_2203_05532.RobustSpaces

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Relative Linear Spaces and Clean Vector Spaces (`clean-ideals.tex`, §4.1–4.2)

Formalizes Sections 4.1 (cont.) and 4.2 of `arXiv:2203.05532`:
* **Definition 4.7**: relative linear spaces `relLinSpace`
  (`\mathbb{L}_V(P)`) and quotient subspaces `relLinQuot` (`\overline{\mathbb{L}}_V(P)` in
  `S_1 / V_1`), together with Remark 4.8 (`IsRobustSpace.addLinear`).
* **Definition 4.8** (, `IsCleanSpace`, `IsCleanIdeal`, `IsCleanAlgebra`)
  and **Lemma 4.9** (, counterexample
  `not_ideal_cleanup_dim_eq_literal` + sharp `ideal_cleanup` + Remark 4.10
  `ideal_cleanup_subset_ideal`).
-/

public section

noncomputable section

universe u v

namespace Papers.arxiv_2203_05532

open MvPolynomial PaperLib

section RelativeLinearSpace

/-- Ambient quotient vector space `S_1 / V_1` of linear forms modulo `V_1`
(`clean-ideals.tex:111, 289`, `sg-proof.tex:108`). -/
abbrev LinearQuot {σ K : Type*} [CommRing K] (V : GradedPair σ K) : Type _ :=
  linearForms σ K ⧸ V.V₁.comap (linearForms σ K).subtype

/-- Canonical `K`-linear quotient map `S_1 →ₗ[K] S_1 / V_1`. -/
@[expose]
def GradedPair.mkLinearQuot {σ K : Type*} [CommRing K] (V : GradedPair σ K) :
    linearForms σ K →ₗ[K] LinearQuot V :=
  Submodule.mkQ (V.V₁.comap (linearForms σ K).subtype)

/-- Image `\overline{ℓ} ∈ S_1 / V_1` of a linear form `ℓ ∈ S_1`. -/
@[expose]
def GradedPair.toLinearQuot {σ K : Type*} [CommRing K] (V : GradedPair σ K)
    {ℓ : MvPolynomial σ K} (hℓ : ℓ ∈ linearForms σ K) : LinearQuot V :=
  V.mkLinearQuot ⟨ℓ, hℓ⟩

/-- `V.toLinearQuot hℓ = 0` iff `ℓ ∈ V.V₁`. -/
theorem GradedPair.toLinearQuot_eq_zero_iff {σ K : Type*} [CommRing K]
    (V : GradedPair σ K) {ℓ : MvPolynomial σ K} (hℓ : ℓ ∈ linearForms σ K) :
    V.toLinearQuot hℓ = 0 ↔ ℓ ∈ V.V₁ := by
  simp [GradedPair.toLinearQuot, GradedPair.mkLinearQuot, Submodule.Quotient.mk_eq_zero]

/-- **Definition 4.7 (`\mathbb{L}_V(P)`)** (,
`clean-ideals.tex:101-109`):
Relative space of linear forms with respect to `V`:
* `linSpace P ⊔ V_1` when `P ∈ S_1`,
* `linSpace (P - Q) ⊔ V_1` when `P ∈ S_2` and `quadDist V P ≤ 4` (for a minimal-distance `Q ∈ K[V]`,
  unique whenever `V` is `9`-robust by `uniqueness_decomp_robust_space`),
* `span_K{P}` otherwise. -/
def relLinSpace {σ K : Type*} [CommRing K] (V : GradedPair σ K)
    (P : MvPolynomial σ K) : Submodule K (MvPolynomial σ K) := by
  classical
  exact if P ∈ linearForms σ K then
    linSpace P ⊔ V.V₁
  else if hP : P ∈ quadForms σ K then
    if quadDist V P ≤ 4 then
      linSpaceOld (P - Classical.choose (exists_quadDist_repr V hP)) ⊔ V.V₁
    else
      Submodule.span K {P}
  else
    Submodule.span K {P}

private lemma relLinSpace_of_notMem_linear_of_quadDist_le_four {σ K : Type*} [CommRing K]
    (V : GradedPair σ K) {P : MvPolynomial σ K} (hlin : P ∉ linearForms σ K)
    (hP : P ∈ quadForms σ K) (hd : quadDist V P ≤ 4) :
    relLinSpace V P =
      linSpaceOld (P - Classical.choose (exists_quadDist_repr V hP)) ⊔ V.V₁ := by
  classical
  change (if P ∈ linearForms σ K then _ else _) = _
  simp only [hlin, ↓reduceIte, hP, ↓reduceDIte, hd]

/-- On `S_1`, `relLinSpace V ℓ = (K ∙ ℓ) ⊔ V_1`. -/
theorem relLinSpace_of_mem_linearForms {σ K : Type*} [CommRing K] (V : GradedPair σ K)
    {ℓ : MvPolynomial σ K} (hℓ : ℓ ∈ linearForms σ K) :
    relLinSpace V ℓ = (K ∙ ℓ) ⊔ V.V₁ := by
  classical
  change (if ℓ ∈ linearForms σ K then _ else _) = _
  simp only [hℓ, ↓reduceIte, linSpace_of_mem_linearForms hℓ]

/-- On `S_2` with `quadDist V P ≤ 4` and `V` `r`-robust (`9 ≤ r`), `relLinSpace V P` equals
`linSpace (P - Q) ⊔ V_1 = linSpaceOld (P - Q) ⊔ V_1` for **every** quadratic `Q ∈ K[V]` achieving
`quadRank (P - Q) = quadDist V P` (`clean-ideals.tex:106`). -/
theorem relLinSpace_of_mem_quadForms_le_four {σ K : Type*} [Field K] {r : ℕ}
    (hr : 9 ≤ r) {V : GradedPair σ K} (hrob : IsRobustSpace r V)
    {P Q : MvPolynomial σ K} (hP : P ∈ quadForms σ K) (hd : quadDist V P ≤ 4)
    (hQ_alg : Q ∈ V.subalgebra) (hQ_quad : Q ∈ quadForms σ K)
    (hQ_rk : quadRank (P - Q) = quadDist V P) :
    relLinSpace V P = linSpaceOld (P - Q) ⊔ V.V₁ ∧
      relLinSpace V P = linSpace (P - Q) ⊔ V.V₁ := by
  have hlin_eq : linSpace (P - Q) = linSpaceOld (P - Q) := by
    rw [linSpace_of_mem_quadForms (Submodule.sub_mem _ hP hQ_quad)]
    have hnot5 : ¬ 5 ≤ quadRank (P - Q) := by omega
    simp only [hnot5, ↓reduceIte]
  suffices h1 : relLinSpace V P = linSpaceOld (P - Q) ⊔ V.V₁ by
    exact ⟨h1, h1.trans (by rw [hlin_eq])⟩
  by_cases hP_lin : P ∈ linearForms σ K
  · have hP0 : P = 0 := by
      have hm : P ∈ linearForms σ K ⊓ quadForms σ K := ⟨hP_lin, hP⟩
      rwa [linearForms_inf_quadForms, Submodule.mem_bot] at hm
    subst hP0
    rw [relLinSpace_of_mem_linearForms V (Submodule.zero_mem _)]
    have hd0 : quadDist V 0 = 0 := (quadDist_eq_zero_iff V (Submodule.zero_mem _)).mpr
      (Subalgebra.zero_mem _)
    rw [hd0, quadRank_eq_zero_iff (Submodule.sub_mem _ (Submodule.zero_mem _) hQ_quad),
      zero_sub, neg_eq_zero] at hQ_rk
    subst hQ_rk
    simp
  · rw [relLinSpace_of_notMem_linear_of_quadDist_le_four V hP_lin hP hd]
    rcases Classical.choose_spec (exists_quadDist_repr V hP) with ⟨hQ₀_alg, hQ₀_quad, hQ₀_rk⟩
    exact uniqueness_decomp_robust_space (s := quadDist V P) (by omega) hrob hP
      hQ₀_alg hQ₀_quad (le_of_eq hQ₀_rk) hQ_alg hQ_quad (le_of_eq hQ_rk)

/-- Even for `3`-robust `V`, when `quadDist V P ≤ 1`, `relLinSpace V P` equals
`linSpaceOld (P - Q) ⊔ V_1` for every `Q ∈ K[V] ∩ S_2` with `quadRank (P - Q) = quadDist V P`
(`clean-ideals.tex:287`). -/
theorem relLinSpace_of_mem_quadForms_le_one {σ K : Type*} [Field K] {r : ℕ}
    (hr : 3 ≤ r) {V : GradedPair σ K} (hrob : IsRobustSpace r V)
    {P Q : MvPolynomial σ K} (hP : P ∈ quadForms σ K) (hd : quadDist V P ≤ 1)
    (hQ_alg : Q ∈ V.subalgebra) (hQ_quad : Q ∈ quadForms σ K)
    (hQ_rk : quadRank (P - Q) = quadDist V P) :
    relLinSpace V P = linSpaceOld (P - Q) ⊔ V.V₁ := by
  by_cases hP_lin : P ∈ linearForms σ K
  · have hP0 : P = 0 := by
      have hm : P ∈ linearForms σ K ⊓ quadForms σ K := ⟨hP_lin, hP⟩
      rwa [linearForms_inf_quadForms, Submodule.mem_bot] at hm
    subst hP0
    rw [relLinSpace_of_mem_linearForms V (Submodule.zero_mem _)]
    have hd0 : quadDist V 0 = 0 := (quadDist_eq_zero_iff V (Submodule.zero_mem _)).mpr
      (Subalgebra.zero_mem _)
    rw [hd0, quadRank_eq_zero_iff (Submodule.sub_mem _ (Submodule.zero_mem _) hQ_quad),
      zero_sub, neg_eq_zero] at hQ_rk
    subst hQ_rk
    simp
  · rw [relLinSpace_of_notMem_linear_of_quadDist_le_four V hP_lin hP (by omega)]
    rcases Classical.choose_spec (exists_quadDist_repr V hP) with ⟨hQ₀_alg, hQ₀_quad, hQ₀_rk⟩
    exact uniqueness_decomp_robust_space (s := quadDist V P) (by omega) hrob hP
      hQ₀_alg hQ₀_quad (le_of_eq hQ₀_rk) hQ_alg hQ_quad (le_of_eq hQ_rk)

/-- **Definition 4.7 (`\overline{\mathbb{L}}_V(P)`)** (,
`clean-ideals.tex:110-115`):
Quotient subspace `\mathbb{L}_V(P) / V_1 ≤ S_1 / V_1` when `P ∈ S_1` or (`P ∈ S_2` and
`quadDist V P ≤ 4`), and `⊥` (`{0}`) otherwise. -/
def relLinQuot {σ K : Type*} [CommRing K] (V : GradedPair σ K)
    (P : MvPolynomial σ K) : Submodule K (LinearQuot V) := by
  classical
  exact if P ∈ linearForms σ K ∨ (P ∈ quadForms σ K ∧ quadDist V P ≤ 4) then
    ((relLinSpace V P).comap (linearForms σ K).subtype).map V.mkLinearQuot
  else
    ⊥

/-- On `S_1`, `relLinQuot V ℓ = K ∙ V.toLinearQuot hℓ`. -/
theorem relLinQuot_of_mem_linearForms {σ K : Type*} [CommRing K] (V : GradedPair σ K)
    {ℓ : MvPolynomial σ K} (hℓ : ℓ ∈ linearForms σ K) :
    relLinQuot V ℓ = K ∙ V.toLinearQuot hℓ := by
  classical
  have hcond : ℓ ∈ linearForms σ K ∨ (ℓ ∈ quadForms σ K ∧ quadDist V ℓ ≤ 4) := Or.inl hℓ
  change (if ℓ ∈ linearForms σ K ∨ _ then _ else _) = _
  simp only [hcond, ↓reduceIte, relLinSpace_of_mem_linearForms V hℓ]
  apply le_antisymm
  · rintro _ ⟨⟨x, hx_lin⟩, hx_mem, rfl⟩
    change x ∈ (K ∙ ℓ) ⊔ V.V₁ at hx_mem
    rcases Submodule.mem_sup.mp hx_mem with ⟨u, hu, v, hv, rfl⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    have heq : (⟨c • ℓ + v, hx_lin⟩ : linearForms σ K) =
        c • ⟨ℓ, hℓ⟩ + ⟨v, V.hV₁ hv⟩ := rfl
    rw [heq, map_add, map_smul]
    have hv0 : V.mkLinearQuot ⟨v, V.hV₁ hv⟩ = 0 :=
      (V.toLinearQuot_eq_zero_iff (V.hV₁ hv)).mpr hv
    rw [hv0, add_zero]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨⟨ℓ, hℓ⟩, Submodule.mem_sup_left (Submodule.mem_span_singleton_self ℓ), rfl⟩

/-- On `S_2` with `4 < quadDist V P`, `relLinQuot V P = ⊥` (`clean-ideals.tex:114`). -/
theorem relLinQuot_of_four_lt_quadDist {σ K : Type*} [CommRing K] (V : GradedPair σ K)
    {P : MvPolynomial σ K} (hP : P ∈ quadForms σ K) (h4 : 4 < quadDist V P) :
    relLinQuot V P = ⊥ := by
  classical
  have hnot_lin : P ∉ linearForms σ K := by
    intro hlin
    have h0 : P = 0 := by
      have hm : P ∈ linearForms σ K ⊓ quadForms σ K := ⟨hlin, hP⟩
      rwa [linearForms_inf_quadForms, Submodule.mem_bot] at hm
    subst h0
    have hd0 : quadDist V 0 = 0 :=
      (quadDist_eq_zero_iff V (Submodule.zero_mem _)).mpr (Subalgebra.zero_mem _)
    omega
  have hnot : ¬ (P ∈ linearForms σ K ∨ (P ∈ quadForms σ K ∧ quadDist V P ≤ 4)) := by
    rintro (hlin | ⟨-, hle⟩)
    · exact hnot_lin hlin
    · omega
  change (if P ∈ linearForms σ K ∨ _ then _ else _) = _
  simp only [hnot, ↓reduceIte]

/-- On `S_2` with `quadDist V P ≤ 4`, given `relLinSpace V P = linSpaceOld (P - Q) ⊔ V_1` for
`Q ∈ S_2`, `relLinQuot V P` is the image of `linSpaceOld (P - Q)` under `V.mkLinearQuot`. -/
theorem relLinQuot_eq_map_linSpaceOld {σ K : Type*} [CommRing K] (V : GradedPair σ K)
    {P Q : MvPolynomial σ K} (hP : P ∈ quadForms σ K) (hQ : Q ∈ quadForms σ K)
    (hd : quadDist V P ≤ 4) (hrel : relLinSpace V P = linSpaceOld (P - Q) ⊔ V.V₁) :
    relLinQuot V P =
      ((linSpaceOld (P - Q)).comap (linearForms σ K).subtype).map V.mkLinearQuot := by
  classical
  have hcond : P ∈ linearForms σ K ∨ (P ∈ quadForms σ K ∧ quadDist V P ≤ 4) := Or.inr ⟨hP, hd⟩
  change (if P ∈ linearForms σ K ∨ _ then _ else _) = _
  simp only [hcond, ↓reduceIte, hrel]
  apply le_antisymm
  · rintro _ ⟨⟨x, hx_lin⟩, hx_mem, rfl⟩
    change x ∈ linSpaceOld (P - Q) ⊔ V.V₁ at hx_mem
    rcases Submodule.mem_sup.mp hx_mem with ⟨u, hu, v, hv, rfl⟩
    have hu_lin : u ∈ linearForms σ K :=
      linSpaceOld_le_linearForms (Submodule.sub_mem _ hP hQ) hu
    have heq : (⟨u + v, hx_lin⟩ : linearForms σ K) = ⟨u, hu_lin⟩ + ⟨v, V.hV₁ hv⟩ := rfl
    rw [heq, map_add]
    have hv0 : V.mkLinearQuot ⟨v, V.hV₁ hv⟩ = 0 :=
      (V.toLinearQuot_eq_zero_iff (V.hV₁ hv)).mpr hv
    rw [hv0, add_zero]
    exact ⟨⟨u, hu_lin⟩, hu, rfl⟩
  · rintro _ ⟨⟨u, hu_lin⟩, hu, rfl⟩
    exact ⟨⟨u, hu_lin⟩, Submodule.mem_sup_left hu, rfl⟩

/-- `relLinQuot V P` is always finite-dimensional of `finrank ≤ 8` (`clean-ideals.tex:213`). -/
theorem finrank_relLinQuot_le_eight {σ K : Type*} [Field K] (V : GradedPair σ K)
    (P : MvPolynomial σ K) :
    Module.Finite K (relLinQuot V P) ∧ Module.finrank K (relLinQuot V P) ≤ 8 := by
  classical
  by_cases hlin : P ∈ linearForms σ K
  · rw [relLinQuot_of_mem_linearForms V hlin]
    refine ⟨Module.Finite.span_of_finite K (Set.finite_singleton _), ?_⟩
    exact le_trans (finrank_span_le_card ({V.toLinearQuot hlin} : Set _)) (by simp)
  · by_cases hquad : P ∈ quadForms σ K ∧ quadDist V P ≤ 4
    · rcases hquad with ⟨hP, hd⟩
      let Q₀ := Classical.choose (exists_quadDist_repr V hP)
      rcases Classical.choose_spec (exists_quadDist_repr V hP) with ⟨-, hQ₀_quad, hQ₀_rk⟩
      have hrel : relLinSpace V P = linSpaceOld (P - Q₀) ⊔ V.V₁ :=
        relLinSpace_of_notMem_linear_of_quadDist_le_four V hlin hP hd
      rw [relLinQuot_eq_map_linSpaceOld V hP hQ₀_quad hd hrel]
      have hsub_q : P - Q₀ ∈ quadForms σ K := Submodule.sub_mem _ hP hQ₀_quad
      have : FiniteDimensional K (linSpaceOld (P - Q₀)) :=
        finiteDimensional_linSpaceOld hsub_q
      let f : linSpaceOld (P - Q₀) →ₗ[K] LinearQuot V :=
        V.mkLinearQuot.comp (Submodule.inclusion (linSpaceOld_le_linearForms hsub_q))
      have hmap_eq : ((linSpaceOld (P - Q₀)).comap (linearForms σ K).subtype).map V.mkLinearQuot =
          LinearMap.range f := by
        ext z
        simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
          LinearMap.mem_range, f, LinearMap.comp_apply, Submodule.inclusion_apply]
        constructor
        · rintro ⟨⟨x, _⟩, hx_old, rfl⟩
          exact ⟨⟨x, hx_old⟩, rfl⟩
        · rintro ⟨⟨x, hx_old⟩, rfl⟩
          exact ⟨⟨x, linSpaceOld_le_linearForms hsub_q hx_old⟩, hx_old, rfl⟩
      rw [hmap_eq]
      refine ⟨inferInstance, ?_⟩
      have hle1 : Module.finrank K (LinearMap.range f) ≤
          Module.finrank K (linSpaceOld (P - Q₀)) := f.finrank_range_le
      have hle2 : Module.finrank K (linSpaceOld (P - Q₀)) ≤ 2 * quadRank (P - Q₀) :=
        finrank_linSpaceOld_le hsub_q
      change quadRank (P - Q₀) = quadDist V P at hQ₀_rk
      omega
    · have hnot : ¬ (P ∈ linearForms σ K ∨ (P ∈ quadForms σ K ∧ quadDist V P ≤ 4)) := by
        rintro (h1 | h2)
        · exact hlin h1
        · exact hquad h2
      have hbot : relLinQuot V P = ⊥ := by
        change (if P ∈ linearForms σ K ∨ _ then _ else _) = _
        simp only [hnot, ↓reduceIte]
      rw [hbot]
      exact ⟨inferInstance, by simp⟩

/-- For `P ∈ S_1 ∪ S_2`, `1 ≤ Module.finrank K (relLinQuot V P)` holds iff `P` is `s`-close to `V`
for some `1 ≤ s ≤ 4` (`clean-ideals.tex:129-130, 227-228`). -/
theorem one_le_finrank_relLinQuot_iff {σ K : Type*} [Field K] (V : GradedPair σ K)
    {P : MvPolynomial σ K} (hP : P ∈ linearForms σ K ∨ P ∈ quadForms σ K) :
    1 ≤ Module.finrank K (relLinQuot V P) ↔
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ 4 ∧ IsFormClose V s P := by
  classical
  have : Module.Finite K (relLinQuot V P) := (finrank_relLinQuot_le_eight V P).1
  rcases hP with hlin | hquad
  · rw [relLinQuot_of_mem_linearForms V hlin]
    by_cases hmem : P ∈ V.V₁
    · have hz : V.toLinearQuot hlin = 0 := (V.toLinearQuot_eq_zero_iff hlin).mpr hmem
      rw [hz, Submodule.span_zero_singleton, finrank_bot]
      simp only [Nat.reduceLeDiff, false_iff]
      rintro ⟨s, hs1, -, hcl⟩
      rcases isFormClose_iff.mp hcl with ⟨-, (⟨-, rfl⟩ | ⟨hnot, -⟩)⟩ | hq
      · omega
      · exact hnot hmem
      · have hP0 : P = 0 := by
          have hm : P ∈ linearForms σ K ⊓ quadForms σ K := ⟨hlin, (isQuadClose_iff.mp hq).1⟩
          rwa [linearForms_inf_quadForms, Submodule.mem_bot] at hm
        subst hP0
        have hd := ((isQuadClose_iff_quadDist_eq V s 0).mp hq).2
        rw [(quadDist_eq_zero_iff V (Submodule.zero_mem _)).mpr (Subalgebra.zero_mem _)] at hd
        omega
    · have hnz : V.toLinearQuot hlin ≠ 0 :=
        fun h0 ↦ hmem ((V.toLinearQuot_eq_zero_iff hlin).mp h0)
      rw [finrank_span_singleton hnz]
      exact ⟨fun _ ↦ ⟨1, le_rfl, by norm_num,
        isFormClose_iff.mpr (Or.inl ⟨hlin, Or.inr ⟨hmem, rfl⟩⟩)⟩, fun _ ↦ le_rfl⟩
  · by_cases hlin : P ∈ linearForms σ K
    · have hP0 : P = 0 := by
        have hm : P ∈ linearForms σ K ⊓ quadForms σ K := ⟨hlin, hquad⟩
        rwa [linearForms_inf_quadForms, Submodule.mem_bot] at hm
      subst hP0
      rw [relLinQuot_of_mem_linearForms V (Submodule.zero_mem _)]
      have hz : V.toLinearQuot (Submodule.zero_mem _) = 0 :=
        (V.toLinearQuot_eq_zero_iff _).mpr V.V₁.zero_mem
      rw [hz, Submodule.span_zero_singleton, finrank_bot]
      simp only [Nat.reduceLeDiff, false_iff]
      rintro ⟨s, hs1, -, hcl⟩
      rcases isFormClose_iff.mp hcl with ⟨-, (⟨-, rfl⟩ | ⟨hnot, -⟩)⟩ | hq
      · omega
      · exact hnot V.V₁.zero_mem
      · have hd := ((isQuadClose_iff_quadDist_eq V s 0).mp hq).2
        rw [(quadDist_eq_zero_iff V (Submodule.zero_mem _)).mpr (Subalgebra.zero_mem _)] at hd
        omega
    · by_cases hd4 : quadDist V P ≤ 4
      · by_cases hd0 : quadDist V P = 0
        · let Q₀ := Classical.choose (exists_quadDist_repr V hquad)
          rcases Classical.choose_spec (exists_quadDist_repr V hquad) with ⟨-, hQ₀_q, hQ₀_rk⟩
          have hrel : relLinSpace V P = linSpaceOld (P - Q₀) ⊔ V.V₁ :=
            relLinSpace_of_notMem_linear_of_quadDist_le_four V hlin hquad hd4
          rw [relLinQuot_eq_map_linSpaceOld V hquad hQ₀_q hd4 hrel]
          have hQ₀_rk0 : quadRank (P - Q₀) = 0 := hQ₀_rk.trans hd0
          rw [quadRank_eq_zero_iff (Submodule.sub_mem _ hquad hQ₀_q)] at hQ₀_rk0
          rw [hQ₀_rk0, linSpaceOld_zero]
          have hker_bot :
              (⊥ : Submodule K (MvPolynomial σ K)).comap (linearForms σ K).subtype = ⊥ := by
            ext x; simp
          rw [hker_bot, Submodule.map_bot, finrank_bot]
          simp only [Nat.reduceLeDiff, false_iff]
          rintro ⟨s, hs1, -, hcl⟩
          rcases isFormClose_iff.mp hcl with ⟨hl, -⟩ | hq
          · exact hlin hl
          · have hds := ((isQuadClose_iff_quadDist_eq V s P).mp hq).2
            omega
        · have hpos : 1 ≤ Module.finrank K (relLinQuot V P) := by
            by_contra! hlt
            have h0 : Module.finrank K (relLinQuot V P) = 0 := by omega
            have hbot : relLinQuot V P = ⊥ := Submodule.finrank_eq_zero.mp h0
            let Q₀ := Classical.choose (exists_quadDist_repr V hquad)
            rcases Classical.choose_spec (exists_quadDist_repr V hquad) with
              ⟨hQ₀_alg, hQ₀_q, -⟩
            have hrel : relLinSpace V P = linSpaceOld (P - Q₀) ⊔ V.V₁ :=
              relLinSpace_of_notMem_linear_of_quadDist_le_four V hlin hquad hd4
            rw [relLinQuot_eq_map_linSpaceOld V hquad hQ₀_q hd4 hrel] at hbot
            have hle_V₁ : linSpaceOld (P - Q₀) ≤ V.V₁ := by
              intro u hu
              have hu_lin : u ∈ linearForms σ K :=
                linSpaceOld_le_linearForms (Submodule.sub_mem _ hquad hQ₀_q) hu
              have hmk_mem : V.mkLinearQuot ⟨u, hu_lin⟩ ∈
                  ((linSpaceOld (P - Q₀)).comap (linearForms σ K).subtype).map V.mkLinearQuot :=
                ⟨⟨u, hu_lin⟩, hu, rfl⟩
              rw [hbot, Submodule.mem_bot] at hmk_mem
              exact (V.toLinearQuot_eq_zero_iff hu_lin).mp hmk_mem
            have hadj : P - Q₀ ∈ Algebra.adjoin K (V.V₁ : Set (MvPolynomial σ K)) :=
              (linSpaceOld_le_iff_mem_adjoin (Submodule.sub_mem _ hquad hQ₀_q) V.hV₁).mp hle_V₁
            have hP_alg : P ∈ V.subalgebra := by
              have heq : P = (P - Q₀) + Q₀ := by ring
              rw [heq]
              exact Subalgebra.add_mem _ (V.adjoin_V₁_le_subalgebra hadj) hQ₀_alg
            exact hd0 ((quadDist_eq_zero_iff V hquad).mpr hP_alg)
          exact ⟨fun _ ↦ ⟨quadDist V P, by omega, hd4,
            isFormClose_iff.mpr (Or.inr ((isQuadClose_iff_quadDist_eq V _ P).mpr ⟨hquad, rfl⟩))⟩,
            fun _ ↦ hpos⟩
      · rw [relLinQuot_of_four_lt_quadDist V hquad (by omega), finrank_bot]
        simp only [Nat.reduceLeDiff, false_iff]
        rintro ⟨s, -, hs4, hcl⟩
        rcases isFormClose_iff.mp hcl with ⟨hl, -⟩ | hq
        · exact hlin hl
        · have hds := ((isQuadClose_iff_quadDist_eq V s P).mp hq).2
          omega

/-- Monotonicity of `Module.finrank K (relLinQuot · P)` under enlarging `(V₁, K[V])` to a
`9`-robust space `W`, provided `P` is not `4`-far from `V` (`clean-ideals.tex:221-223, 239`). -/
theorem finrank_relLinQuot_le_of_subalgebra_le {σ K : Type*} [Field K] {r : ℕ}
    (hr : 9 ≤ r) {V W : GradedPair σ K} (hW : IsRobustSpace r W)
    (hV₁ : V.V₁ ≤ W.V₁) (hsub : V.subalgebra ≤ W.subalgebra)
    (P : MvPolynomial σ K) (hnot_far : ¬ IsQuadFar V 4 P) :
    Module.finrank K (relLinQuot W P) ≤ Module.finrank K (relLinQuot V P) := by
  classical
  have : Module.Finite K (relLinQuot V P) := (finrank_relLinQuot_le_eight V P).1
  have : Module.Finite K (relLinQuot W P) := (finrank_relLinQuot_le_eight W P).1
  have hker : V.V₁.comap (linearForms σ K).subtype ≤ W.V₁.comap (linearForms σ K).subtype :=
    fun _ hx ↦ hV₁ hx
  let πVW : LinearQuot V →ₗ[K] LinearQuot W := Submodule.factor hker
  by_cases hlin : P ∈ linearForms σ K
  · rw [relLinQuot_of_mem_linearForms V hlin, relLinQuot_of_mem_linearForms W hlin]
    by_cases hmV : P ∈ V.V₁
    · have hzW : W.toLinearQuot hlin = 0 :=
        (W.toLinearQuot_eq_zero_iff hlin).mpr (hV₁ hmV)
      rw [hzW, Submodule.span_zero_singleton, finrank_bot]
      exact Nat.zero_le _
    · have hnzV : V.toLinearQuot hlin ≠ 0 :=
        fun h0 ↦ hmV ((V.toLinearQuot_eq_zero_iff hlin).mp h0)
      rw [finrank_span_singleton hnzV]
      exact le_trans (finrank_span_le_card ({W.toLinearQuot hlin} : Set _)) (by simp)
  · by_cases hP_quad : P ∈ quadForms σ K
    · have hdV : quadDist V P ≤ 4 := by
        by_contra! hgt
        exact hnot_far ((isQuadFar_iff V 4 hP_quad).mpr fun Q hQ hQq ↦
          lt_of_lt_of_le hgt (quadDist_le_of_mem V P hQ hQq))
      have hdW : quadDist W P ≤ 4 := le_trans (quadDist_mono_of_subalgebra_le hsub hP_quad) hdV
      let Q_V := Classical.choose (exists_quadDist_repr V hP_quad)
      rcases Classical.choose_spec (exists_quadDist_repr V hP_quad) with
        ⟨hQV_alg, hQV_q, hQV_rk⟩
      rcases exists_quadDist_repr W hP_quad with ⟨Q_W, hQW_alg, hQW_q, hQW_rk⟩
      have hrelV : relLinSpace V P = linSpaceOld (P - Q_V) ⊔ V.V₁ :=
        relLinSpace_of_notMem_linear_of_quadDist_le_four V hlin hP_quad hdV
      have hrelW := (relLinSpace_of_mem_quadForms_le_four hr hW hP_quad hdW
        hQW_alg hQW_q hQW_rk).1
      have hfin_mapV : Module.Finite K
          (((linSpaceOld (P - Q_V)).comap (linearForms σ K).subtype).map V.mkLinearQuot) := by
        rwa [← relLinQuot_eq_map_linSpaceOld V hP_quad hQV_q hdV hrelV]
      rw [relLinQuot_eq_map_linSpaceOld V hP_quad hQV_q hdV hrelV,
        relLinQuot_eq_map_linSpaceOld W hP_quad hQW_q hdW hrelW]
      have hPQV_q : P - Q_V ∈ quadForms σ K := Submodule.sub_mem _ hP_quad hQV_q
      have hPQW_q : P - Q_W ∈ quadForms σ K := Submodule.sub_mem _ hP_quad hQW_q
      have hdiff_eq : (P - Q_V) - (P - Q_W) = Q_W - Q_V := by ring
      have hdiff_rk : quadRank (Q_W - Q_V) < r := by
        rw [← hdiff_eq]
        have hle := quadRank_sub_le hPQV_q hPQW_q
        change quadRank (P - Q_V) = quadDist V P at hQV_rk
        omega
      have hdiff_V₁ : Q_W - Q_V ∈ Algebra.adjoin K (W.V₁ : Set (MvPolynomial σ K)) :=
        lowRank_quad_in_robust_subalgebra hW (Submodule.sub_mem _ hQW_q hQV_q)
          (Subalgebra.sub_mem _ hQW_alg (hsub hQV_alg)) hdiff_rk
      let LW : Submodule K (MvPolynomial σ K) := linSpaceOld (P - Q_V) ⊔ W.V₁
      have hLW_lin : LW ≤ linearForms σ K := sup_le (linSpaceOld_le_linearForms hPQV_q) W.hV₁
      have hs1 : (linSpaceOld (P - Q_V) : Set (MvPolynomial σ K)) ⊆ (LW : Set _) :=
        fun _ hx ↦ Submodule.mem_sup_left hx
      have hs2 : (W.V₁ : Set (MvPolynomial σ K)) ⊆ (LW : Set _) :=
        fun _ hx ↦ Submodule.mem_sup_right hx
      have hlin_le : linSpaceOld (P - Q_W) ≤ LW := by
        apply linSpaceOld_le_of_mem_adjoin hLW_lin
        have hsum : P - Q_W = (P - Q_V) - (Q_W - Q_V) := by ring
        rw [hsum]
        exact Subalgebra.sub_mem _
          (Algebra.adjoin_mono hs1 (mem_adjoin_linSpaceOld hPQV_q))
          (Algebra.adjoin_mono hs2 hdiff_V₁)
      have hmap_le : ((linSpaceOld (P - Q_W)).comap (linearForms σ K).subtype).map W.mkLinearQuot ≤
          (((linSpaceOld (P - Q_V)).comap (linearForms σ K).subtype).map V.mkLinearQuot).map
            πVW := by
        rintro _ ⟨⟨u, hu_lin⟩, hu_old, rfl⟩
        rcases Submodule.mem_sup.mp (hlin_le hu_old) with ⟨x, hx, y, hy, rfl⟩
        have hx_lin : x ∈ linearForms σ K := linSpaceOld_le_linearForms hPQV_q hx
        have heq : (⟨x + y, hu_lin⟩ : linearForms σ K) = ⟨x, hx_lin⟩ + ⟨y, W.hV₁ hy⟩ := rfl
        rw [heq, map_add]
        have hy0 : W.mkLinearQuot ⟨y, W.hV₁ hy⟩ = 0 :=
          (W.toLinearQuot_eq_zero_iff (W.hV₁ hy)).mpr hy
        rw [hy0, add_zero]
        exact ⟨V.mkLinearQuot ⟨x, hx_lin⟩, ⟨⟨x, hx_lin⟩, hx, rfl⟩, rfl⟩
      have : Module.Finite K
          ((((linSpaceOld (P - Q_V)).comap (linearForms σ K).subtype).map V.mkLinearQuot).map
            πVW) :=
        Module.Finite.map _ πVW
      exact le_trans (Submodule.finrank_mono hmap_le) (Submodule.finrank_map_le _ _)
    · have hnot : ¬ (P ∈ linearForms σ K ∨ (P ∈ quadForms σ K ∧ quadDist W P ≤ 4)) := by
        rintro (h1 | ⟨h2, -⟩)
        · exact hlin h1
        · exact hP_quad h2
      have hbotW : relLinQuot W P = ⊥ := by
        classical
        change (if P ∈ linearForms σ K ∨ _ then _ else _) = _
        simp only [hnot, ↓reduceIte]
      rw [hbotW, finrank_bot]
      exact Nat.zero_le _

/-- **Remark** (`clean-ideals.tex:133-136`):
If `V` is `r`-robust and `U_1 ≤ S_1` is finite-dimensional, then `V + U_1` is
`(r - Module.finrank K U_1)`-robust; in particular, when `Module.finrank K U_1 ≤ 8`, `V + U_1` is
`(r - 8)`-robust. -/
theorem IsRobustSpace.addLinear {σ K : Type*} [Field K] {r : ℕ}
    {V : GradedPair σ K} (hrob : IsRobustSpace r V)
    {U₁ : Submodule K (MvPolynomial σ K)} (hU₁ : U₁ ≤ linearForms σ K)
    [Module.Finite K U₁] :
    IsRobustSpace (r - Module.finrank K U₁) (V.addLinear hU₁) := by
  let d := Module.finrank K U₁
  have : FiniteDimensional K U₁ := inferInstance
  let b := Module.finBasis K U₁
  refine isRobustSpace_of_mem_and_notMem_ideal (V.addLinear hU₁)
    (fun Q hQ hQ0 _ F hF_adj hFq ↦ ?_) (fun Q hQ hnot_id ↦ ?_)
  · have hF_split : ∃ F₀ ∈ Algebra.adjoin K (V.V₁ : Set (MvPolynomial σ K)),
        F₀ ∈ quadForms σ K ∧ ∃ g : Fin d → MvPolynomial σ K,
          (∀ i, g i ∈ linearForms σ K) ∧ F = F₀ + ∑ i : Fin d, (b i : MvPolynomial σ K) * g i := by
      let S_sp : Subalgebra K (MvPolynomial σ K) :=
        { carrier := {P |
            (∃ v ∈ V.V₁, ∃ c : Fin d → K,
              homogeneousComponent 1 P = v + ∑ i : Fin d, c i • (b i : MvPolynomial σ K)) ∧
            (∃ F₀ ∈ Algebra.adjoin K (V.V₁ : Set (MvPolynomial σ K)),
              F₀ ∈ quadForms σ K ∧ ∃ g : Fin d → MvPolynomial σ K,
                (∀ i, g i ∈ linearForms σ K) ∧
                homogeneousComponent 2 P = F₀ + ∑ i : Fin d, (b i : MvPolynomial σ K) * g i)}
          mul_mem' := fun {p₁ p₂} hp₁ hp₂ ↦ by
            rcases hp₁ with ⟨⟨v₁, hv₁, c₁, hp₁_1⟩, ⟨F₁, hF₁_adj, hF₁_q, g₁, hg₁, hp₁_2⟩⟩
            rcases hp₂ with ⟨⟨v₂, hv₂, c₂, hp₂_1⟩, ⟨F₂, hF₂_adj, hF₂_q, g₂, hg₂, hp₂_2⟩⟩
            refine ⟨⟨p₁.coeff 0 • v₂ + p₂.coeff 0 • v₁,
              V.V₁.add_mem (V.V₁.smul_mem _ hv₂) (V.V₁.smul_mem _ hv₁),
              fun i ↦ p₁.coeff 0 * c₂ i + p₂.coeff 0 * c₁ i, ?_⟩, ?_⟩
            · rw [homogeneousComponent_one_mul, hp₁_1, hp₂_1, smul_add, smul_add,
                Finset.smul_sum, Finset.smul_sum]
              have hsum : (∑ i : Fin d, (p₁.coeff 0 * c₂ i + p₂.coeff 0 * c₁ i) •
                  (b i : MvPolynomial σ K)) =
                  (∑ i : Fin d, p₁.coeff 0 • (c₂ i • (b i : MvPolynomial σ K))) +
                  (∑ i : Fin d, p₂.coeff 0 • (c₁ i • (b i : MvPolynomial σ K))) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [add_smul, smul_smul, smul_smul]
              rw [hsum]
              abel
            · let h₂ : MvPolynomial σ K :=
                v₂ + ∑ j : Fin d, c₂ j • (b j : MvPolynomial σ K)
              have hh₂_lin : h₂ ∈ linearForms σ K :=
                Submodule.add_mem _ (V.hV₁ hv₂)
                  (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hU₁ (b j).2))
              refine ⟨p₁.coeff 0 • F₂ + p₂.coeff 0 • F₁ + v₁ * v₂,
                Subalgebra.add_mem _
                  (Subalgebra.add_mem _ (Subalgebra.smul_mem _ hF₂_adj _)
                    (Subalgebra.smul_mem _ hF₁_adj _))
                  (Subalgebra.mul_mem _ (Algebra.subset_adjoin hv₁) (Algebra.subset_adjoin hv₂)),
                Submodule.add_mem _
                  (Submodule.add_mem _ (Submodule.smul_mem _ _ hF₂_q)
                    (Submodule.smul_mem _ _ hF₁_q))
                  (mul_mem_quadForms (V.hV₁ hv₁) (V.hV₁ hv₂)),
                fun i ↦ p₁.coeff 0 • g₂ i + p₂.coeff 0 • g₁ i +
                  c₂ i • v₁ + c₁ i • h₂,
                fun i ↦ Submodule.add_mem _
                  (Submodule.add_mem _
                    (Submodule.add_mem _ (Submodule.smul_mem _ _ (hg₂ i))
                      (Submodule.smul_mem _ _ (hg₁ i)))
                    (Submodule.smul_mem _ _ (V.hV₁ hv₁)))
                  (Submodule.smul_mem _ _ hh₂_lin), ?_⟩
              rw [homogeneousComponent_two_mul, hp₁_2, hp₂_2, hp₁_1, hp₂_1]
              change _ + (v₁ + ∑ i : Fin d, c₁ i • (b i : MvPolynomial σ K)) * h₂ + _ = _
              have hprod : (v₁ + ∑ i : Fin d, c₁ i • (b i : MvPolynomial σ K)) * h₂ =
                  v₁ * v₂ + ∑ i : Fin d, (b i : MvPolynomial σ K) * (c₂ i • v₁ + c₁ i • h₂) := by
                have hv₁_h₂ : v₁ * h₂ =
                    v₁ * v₂ + ∑ i : Fin d, (b i : MvPolynomial σ K) * (c₂ i • v₁) := by
                  dsimp only [h₂]
                  rw [mul_add, Finset.mul_sum]
                  congr 1
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [Algebra.smul_def, Algebra.smul_def]
                  ring
                rw [add_mul, hv₁_h₂, Finset.sum_mul, add_assoc]
                congr 1
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                dsimp only [h₂]
                simp only [Algebra.smul_def]
                ring
              rw [hprod, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]
              have hsum_g : (∑ i : Fin d, (b i : MvPolynomial σ K) *
                  (p₁.coeff 0 • g₂ i + p₂.coeff 0 • g₁ i + c₂ i • v₁ + c₁ i • h₂)) =
                  (∑ i : Fin d, p₁.coeff 0 • ((b i : MvPolynomial σ K) * g₂ i)) +
                  (∑ i : Fin d, p₂.coeff 0 • ((b i : MvPolynomial σ K) * g₁ i)) +
                  (∑ i : Fin d, (b i : MvPolynomial σ K) * (c₂ i • v₁ + c₁ i • h₂)) := by
                rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [add_assoc (p₁.coeff 0 • g₂ i + p₂.coeff 0 • g₁ i), mul_add, mul_add,
                  mul_smul_comm, mul_smul_comm]
              rw [hsum_g]
              abel
          one_mem' := by
            have h1 : (1 : MvPolynomial σ K) ∈ homogeneousSubmodule σ K 0 :=
              isHomogeneous_one σ K
            refine ⟨⟨0, V.V₁.zero_mem, 0, ?_⟩, 0, Subalgebra.zero_mem _, Submodule.zero_mem _,
              0, fun _ ↦ Submodule.zero_mem _, ?_⟩
            · rw [homogeneousComponent_of_mem h1]; simp
            · rw [homogeneousComponent_of_mem h1]; simp
          add_mem' := fun {p₁ p₂} hp₁ hp₂ ↦ by
            rcases hp₁ with ⟨⟨v₁, hv₁, c₁, hp₁_1⟩, ⟨F₁, hF₁_adj, hF₁_q, g₁, hg₁, hp₁_2⟩⟩
            rcases hp₂ with ⟨⟨v₂, hv₂, c₂, hp₂_1⟩, ⟨F₂, hF₂_adj, hF₂_q, g₂, hg₂, hp₂_2⟩⟩
            refine ⟨⟨v₁ + v₂, V.V₁.add_mem hv₁ hv₂, c₁ + c₂, ?_⟩,
              F₁ + F₂, Subalgebra.add_mem _ hF₁_adj hF₂_adj,
              Submodule.add_mem _ hF₁_q hF₂_q, g₁ + g₂,
              fun i ↦ Submodule.add_mem _ (hg₁ i) (hg₂ i), ?_⟩
            · rw [map_add, hp₁_1, hp₂_1]
              simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
              abel
            · rw [map_add, hp₁_2, hp₂_2]
              simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
              abel
          zero_mem' := ⟨⟨0, V.V₁.zero_mem, 0, by simp⟩,
            0, Subalgebra.zero_mem _, Submodule.zero_mem _, 0, fun _ ↦ Submodule.zero_mem _,
            by simp⟩
          algebraMap_mem' := fun α ↦ by
            have hα : algebraMap K (MvPolynomial σ K) α ∈ homogeneousSubmodule σ K 0 := by
              rw [algebraMap_eq]; exact isHomogeneous_C σ α
            refine ⟨⟨0, V.V₁.zero_mem, 0, ?_⟩, 0, Subalgebra.zero_mem _, Submodule.zero_mem _,
              0, fun _ ↦ Submodule.zero_mem _, ?_⟩
            · rw [homogeneousComponent_of_mem hα]; simp
            · rw [homogeneousComponent_of_mem hα]; simp }
      have hle : Algebra.adjoin K ((V.V₁ ⊔ U₁ : Submodule K _) : Set _) ≤ S_sp := by
        rw [Algebra.adjoin_le_iff]
        intro x hx
        rcases Submodule.mem_sup.mp hx with ⟨v, hv, u, hu, rfl⟩
        have hub_val : ∑ i : Fin d, b.repr ⟨u, hu⟩ i • (b i : MvPolynomial σ K) = u := by
          simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
            congr_arg Subtype.val (b.sum_repr ⟨u, hu⟩)
        refine ⟨⟨v, hv, fun i ↦ b.repr ⟨u, hu⟩ i, ?_⟩,
          0, Subalgebra.zero_mem _, Submodule.zero_mem _, 0, fun _ ↦ Submodule.zero_mem _, ?_⟩
        · rw [homogeneousComponent_eq_self (Submodule.add_mem _ (V.hV₁ hv) (hU₁ hu)), hub_val]
        · rw [homogeneousComponent_of_mem (Submodule.add_mem _ (V.hV₁ hv) (hU₁ hu))]
          simp
      rcases (hle hF_adj).2 with ⟨F₀, hF₀_adj, hF₀_q, g, hg, heq⟩
      rw [homogeneousComponent_eq_self hFq] at heq
      exact ⟨F₀, hF₀_adj, hF₀_q, g, hg, heq⟩
    rcases hF_split with ⟨F₀, hF₀_adj, hF₀_q, g, hg, rfl⟩
    have hge_F₀ : r ≤ quadRank (Q - F₀) := ((isRobustSpace_iff.mp hrob) Q hQ hQ0).1 F₀ hF₀_adj hF₀_q
    have hsum_rk : quadRank (∑ i : Fin d, (b i : MvPolynomial σ K) * g i) ≤ d :=
      quadRank_le_of_repr (a := fun i ↦ (b i : MvPolynomial σ K)) (b := g)
        ⟨fun i ↦ hU₁ (b i).2, hg, rfl⟩
    have hsum_q : (∑ i : Fin d, (b i : MvPolynomial σ K) * g i) ∈ quadForms σ K :=
      Submodule.sum_mem _ fun i _ ↦ mul_mem_quadForms (hU₁ (b i).2) (hg i)
    have heq_sub : Q - F₀ =
        (Q - (F₀ + ∑ i : Fin d, (b i : MvPolynomial σ K) * g i)) +
          ∑ i : Fin d, (b i : MvPolynomial σ K) * g i := by ring
    have htri := quadRank_add_le
      (Submodule.sub_mem _ (V.hV₂ hQ) (Submodule.add_mem _ hF₀_q hsum_q)) hsum_q
    rw [← heq_sub] at htri
    omega
  · have hQ0 : Q ≠ 0 := fun h0 ↦ hnot_id (h0 ▸ Ideal.zero_mem _)
    have hnot_V₁ : Q ∉ Ideal.span (V.V₁ : Set (MvPolynomial σ K)) :=
      fun hm ↦ hnot_id (Ideal.span_mono (fun _ hx ↦ Submodule.mem_sup_left hx) hm)
    have hge_mod : r ≤ quadModRank V.V₁ Q := ((isRobustSpace_iff.mp hrob) Q hQ hQ0).2 hnot_V₁
    rcases exists_quadModRank_repr (V.V₁ ⊔ U₁) (V.hV₂ hQ) with ⟨Q', hQ'q, hdiff, hr'⟩
    rw [GradedPair.addLinear_V₁, ← hr']
    have hdiff_q : Q - Q' ∈ quadForms σ K := Submodule.sub_mem _ (V.hV₂ hQ) hQ'q
    have hsplit_id : ∃ P₁ ∈ Ideal.span (V.V₁ : Set (MvPolynomial σ K)),
        P₁ ∈ quadForms σ K ∧ ∃ g : Fin d → MvPolynomial σ K,
          (∀ i, g i ∈ linearForms σ K) ∧
          Q - Q' = P₁ + ∑ i : Fin d, (b i : MvPolynomial σ K) * g i := by
      let I_sp : Ideal (MvPolynomial σ K) :=
        { carrier := {P | P.coeff 0 = 0 ∧
            (∃ v ∈ V.V₁, ∃ c : Fin d → K,
              homogeneousComponent 1 P = v + ∑ i : Fin d, c i • (b i : MvPolynomial σ K)) ∧
            (∃ P₁ ∈ Ideal.span (V.V₁ : Set (MvPolynomial σ K)),
              P₁ ∈ quadForms σ K ∧ ∃ g : Fin d → MvPolynomial σ K,
                (∀ i, g i ∈ linearForms σ K) ∧
                homogeneousComponent 2 P = P₁ + ∑ i : Fin d, (b i : MvPolynomial σ K) * g i)}
          add_mem' := fun {p₁ p₂} hp₁ hp₂ ↦ by
            rcases hp₁ with ⟨hp₁0, ⟨v₁, hv₁, c₁, hp₁_1⟩, ⟨P₁, hP₁_id, hP₁_q, g₁, hg₁, hp₁_2⟩⟩
            rcases hp₂ with ⟨hp₂0, ⟨v₂, hv₂, c₂, hp₂_1⟩, ⟨P₂, hP₂_id, hP₂_q, g₂, hg₂, hp₂_2⟩⟩
            refine ⟨by rw [coeff_zero_add_eq, hp₁0, hp₂0, add_zero],
              ⟨v₁ + v₂, V.V₁.add_mem hv₁ hv₂, c₁ + c₂, ?_⟩,
              P₁ + P₂, Ideal.add_mem _ hP₁_id hP₂_id,
              Submodule.add_mem _ hP₁_q hP₂_q, g₁ + g₂,
              fun i ↦ Submodule.add_mem _ (hg₁ i) (hg₂ i), ?_⟩
            · rw [map_add, hp₁_1, hp₂_1]
              simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
              abel
            · rw [map_add, hp₁_2, hp₂_2]
              simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
              abel
          zero_mem' := ⟨by simp, ⟨0, V.V₁.zero_mem, 0, by simp⟩,
            0, Ideal.zero_mem _, Submodule.zero_mem _, 0, fun _ ↦ Submodule.zero_mem _, by simp⟩
          smul_mem' := fun p₀ {p} hp ↦ by
            rcases hp with ⟨hp0, ⟨v, hv, c, hp_1⟩, ⟨P₁, hP₁_id, hP₁_q, g, hg, hp_2⟩⟩
            refine ⟨by change (p₀ * p).coeff 0 = 0; rw [coeff_zero_mul_eq, hp0, mul_zero],
              ⟨p₀.coeff 0 • v, V.V₁.smul_mem _ hv, fun i ↦ p₀.coeff 0 * c i, ?_⟩,
              p₀.coeff 0 • P₁ + homogeneousComponent 1 p₀ * v,
              Ideal.add_mem _
                (by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hP₁_id)
                (Ideal.mul_mem_left _ _ (Ideal.subset_span hv)),
              Submodule.add_mem _ (Submodule.smul_mem _ _ hP₁_q)
                (mul_mem_quadForms (homogeneousComponent_mem 1 p₀) (V.hV₁ hv)),
              fun i ↦ p₀.coeff 0 • g i + c i • homogeneousComponent 1 p₀,
              fun i ↦ Submodule.add_mem _ (Submodule.smul_mem _ _ (hg i))
                (Submodule.smul_mem _ _ (homogeneousComponent_mem 1 p₀)), ?_⟩
            · rw [smul_eq_mul, homogeneousComponent_one_mul, hp0, zero_smul, add_zero, hp_1,
                smul_add, Finset.smul_sum]
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [smul_smul]
            · rw [smul_eq_mul, homogeneousComponent_two_mul, hp0, zero_smul, add_zero, hp_2, hp_1,
                mul_add, Finset.mul_sum, smul_add, Finset.smul_sum]
              have hsum : (∑ i : Fin d, (b i : MvPolynomial σ K) *
                  (p₀.coeff 0 • g i + c i • homogeneousComponent 1 p₀)) =
                  (∑ i : Fin d, p₀.coeff 0 • ((b i : MvPolynomial σ K) * g i)) +
                  (∑ i : Fin d, homogeneousComponent 1 p₀ *
                    (c i • (b i : MvPolynomial σ K))) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp only [Algebra.smul_def]
                ring
              rw [hsum]
              abel }
      have hle : Ideal.span ((V.V₁ ⊔ U₁ : Submodule K _) : Set _) ≤ I_sp := by
        rw [Ideal.span_le]
        intro x hx
        rcases Submodule.mem_sup.mp hx with ⟨v, hv, u, hu, rfl⟩
        have hv0 : v.coeff 0 = 0 := (V.hV₁ hv : v.IsHomogeneous 1).coeff_eq_zero (by simp)
        have hu0 : u.coeff 0 = 0 := (hU₁ hu : u.IsHomogeneous 1).coeff_eq_zero (by simp)
        have hub_val : ∑ i : Fin d, b.repr ⟨u, hu⟩ i • (b i : MvPolynomial σ K) = u := by
          simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
            congr_arg Subtype.val (b.sum_repr ⟨u, hu⟩)
        refine ⟨by rw [coeff_zero_add_eq, hv0, hu0, add_zero],
          ⟨v, hv, fun i ↦ b.repr ⟨u, hu⟩ i, ?_⟩,
          0, Ideal.zero_mem _, Submodule.zero_mem _, 0, fun _ ↦ Submodule.zero_mem _, ?_⟩
        · rw [homogeneousComponent_eq_self (Submodule.add_mem _ (V.hV₁ hv) (hU₁ hu)), hub_val]
        · rw [homogeneousComponent_of_mem (Submodule.add_mem _ (V.hV₁ hv) (hU₁ hu))]
          simp
      rcases (hle hdiff).2.2 with ⟨P₁, hP₁_id, hP₁_q, g, hg, heq⟩
      rw [homogeneousComponent_eq_self hdiff_q] at heq
      exact ⟨P₁, hP₁_id, hP₁_q, g, hg, heq⟩
    rcases hsplit_id with ⟨P₁, hP₁_id, -, g, hg, hdiff_eq⟩
    let S_sum := ∑ i : Fin d, (b i : MvPolynomial σ K) * g i
    have hS_q : S_sum ∈ quadForms σ K :=
      Submodule.sum_mem _ fun i _ ↦ mul_mem_quadForms (hU₁ (b i).2) (hg i)
    have hS_rk : quadRank S_sum ≤ d :=
      quadRank_le_of_repr (a := fun i ↦ (b i : MvPolynomial σ K)) (b := g)
        ⟨fun i ↦ hU₁ (b i).2, hg, rfl⟩
    have hQ_mod : Q - (Q' + S_sum) ∈ Ideal.span (V.V₁ : Set (MvPolynomial σ K)) := by
      have heq : Q - (Q' + S_sum) = P₁ := by linear_combination hdiff_eq
      rwa [heq]
    have hmod_le : quadModRank V.V₁ Q ≤ quadRank (Q' + S_sum) :=
      quadModRank_le_of_mem V.V₁ (Submodule.add_mem _ hQ'q hS_q) hQ_mod
    have htri := quadRank_add_le hQ'q hS_q
    omega

end RelativeLinearSpace

section CleanSpacesAndCleanup

/-- Subset of `F` whose relative quotient dimension strictly drops upon augmenting `V` by `U₁`
while being `s`-close to `V` for `1 ≤ s ≤ 4` (`clean-ideals.tex:129-130`). -/
def cleanBadSet {σ K : Type*} [CommRing K] (V : GradedPair σ K)
    {U₁ : Submodule K (MvPolynomial σ K)} (hU₁ : U₁ ≤ linearForms σ K)
    (F : Finset (MvPolynomial σ K)) : Finset (MvPolynomial σ K) := by
  classical
  exact F.filter fun Q ↦
    (∃ s : ℕ, 1 ≤ s ∧ s ≤ 4 ∧ IsFormClose V s Q) ∧
      Module.finrank K (relLinQuot (V.addLinear hU₁) Q) <
        Module.finrank K (relLinQuot V Q)

/-- Membership in `cleanBadSet` for forms in `S_1 ∪ S_2` is equivalent simply to the strict
dimension drop `finrank (relLinQuot (V + U_1) Q) < finrank (relLinQuot V Q)`. -/
theorem mem_cleanBadSet_iff_finrank_lt {σ K : Type*} [Field K] (V : GradedPair σ K)
    {U₁ : Submodule K (MvPolynomial σ K)} (hU₁ : U₁ ≤ linearForms σ K)
    {F : Finset (MvPolynomial σ K)} {Q : MvPolynomial σ K} (hQF : Q ∈ F)
    (hQ : Q ∈ linearForms σ K ∨ Q ∈ quadForms σ K) :
    Q ∈ cleanBadSet V hU₁ F ↔
      Module.finrank K (relLinQuot (V.addLinear hU₁) Q) <
        Module.finrank K (relLinQuot V Q) := by
  classical
  simp only [cleanBadSet, Finset.mem_filter, hQF, true_and]
  refine ⟨fun h ↦ h.2, fun hlt ↦ ⟨?_, hlt⟩⟩
  exact (one_le_finrank_relLinQuot_iff V hQ).mp (by omega)

/-- **Definition 4.8 (`(r, ε)`-clean vector space)** (,
`clean-ideals.tex:123-139`):
A graded pair `V = V_1 + V_2` is `(r, ε)`-clean over `F` if `17 ≤ r`, `0 < ε < 1`, `V` is
`r`-robust, and for every finite-dimensional subspace `U_1 ≤ S_1` of dimension at most `8`, fewer
than `ε * |F|` forms in `F` belong to `cleanBadSet V hU₁ F` (vacuously satisfied when `F = ∅`). -/
def IsCleanSpace {σ K : Type*} [CommRing K] (r : ℕ) (ε : ℝ)
    (F : Finset (MvPolynomial σ K)) (V : GradedPair σ K) : Prop :=
  17 ≤ r ∧ 0 < ε ∧ ε < 1 ∧
  IsRobustSpace r V ∧
  ∀ (U₁ : Submodule K (MvPolynomial σ K)) (hU₁ : U₁ ≤ linearForms σ K),
    Module.Finite K U₁ → Module.finrank K U₁ ≤ 8 →
      ((cleanBadSet V hU₁ F).Nonempty →
        ((cleanBadSet V hU₁ F).card : ℝ) < ε * (F.card : ℝ))

/-- Explicit unfolding of `IsCleanSpace`. -/
theorem isCleanSpace_iff {σ K : Type*} [CommRing K] {r : ℕ} {ε : ℝ}
    {F : Finset (MvPolynomial σ K)} {V : GradedPair σ K} :
    IsCleanSpace r ε F V ↔
      17 ≤ r ∧ 0 < ε ∧ ε < 1 ∧
      IsRobustSpace r V ∧
      ∀ (U₁ : Submodule K (MvPolynomial σ K)) (hU₁ : U₁ ≤ linearForms σ K),
        Module.Finite K U₁ → Module.finrank K U₁ ≤ 8 →
          ((cleanBadSet V hU₁ F).Nonempty →
            ((cleanBadSet V hU₁ F).card : ℝ) < ε * (F.card : ℝ)) :=
  Iff.rfl

/-- For any nonempty `F`, `IsCleanSpace r ε F V` yields the strict inequality
`|(cleanBadSet V hU₁ F)| < ε * |F|` (`clean-ideals.tex:129-130`). -/
theorem IsCleanSpace.card_cleanBadSet_lt {σ K : Type*} [CommRing K] {r : ℕ} {ε : ℝ}
    {F : Finset (MvPolynomial σ K)} (hF : F.Nonempty)
    {V : GradedPair σ K} (hcl : IsCleanSpace r ε F V)
    {U₁ : Submodule K (MvPolynomial σ K)} (hU₁ : U₁ ≤ linearForms σ K)
    [Module.Finite K U₁] (hdim : Module.finrank K U₁ ≤ 8) :
    ((cleanBadSet V hU₁ F).card : ℝ) < ε * (F.card : ℝ) := by
  classical
  by_cases hne : (cleanBadSet V hU₁ F).Nonempty
  · exact hcl.2.2.2.2 U₁ hU₁ inferInstance hdim hne
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, Nat.cast_zero]
    have hcard_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
    exact mul_pos hcl.2.1 hcard_pos

/-- Unconditional non-strict bound `|(cleanBadSet V hU₁ F)| ≤ ε * |F|` (valid even for `F = ∅`). -/
theorem IsCleanSpace.card_cleanBadSet_le {σ K : Type*} [CommRing K] {r : ℕ} {ε : ℝ}
    {F : Finset (MvPolynomial σ K)} {V : GradedPair σ K} (hcl : IsCleanSpace r ε F V)
    {U₁ : Submodule K (MvPolynomial σ K)} (hU₁ : U₁ ≤ linearForms σ K)
    [Module.Finite K U₁] (hdim : Module.finrank K U₁ ≤ 8) :
    ((cleanBadSet V hU₁ F).card : ℝ) ≤ ε * (F.card : ℝ) := by
  classical
  by_cases hF : F.Nonempty
  · exact le_of_lt (hcl.card_cleanBadSet_lt hF hU₁ hdim)
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    subst hF
    have hemp : cleanBadSet V hU₁ ∅ = ∅ := by simp [cleanBadSet]
    simp [hemp]

/-- Monotonicity of `IsCleanSpace` in `ε ≤ ε' < 1`. -/
theorem IsCleanSpace.mono_eps {σ K : Type*} [CommRing K] {r : ℕ} {ε ε' : ℝ}
    (hle : ε ≤ ε') (hε'1 : ε' < 1)
    {F : Finset (MvPolynomial σ K)} {V : GradedPair σ K} (hcl : IsCleanSpace r ε F V) :
    IsCleanSpace r ε' F V := by
  rcases hcl with ⟨hr, hε0, -, hrob, hbad⟩
  refine ⟨hr, lt_of_lt_of_le hε0 hle, hε'1, hrob, fun U₁ hU₁ hfin hdim hne ↦ ?_⟩
  exact lt_of_lt_of_le (hbad U₁ hU₁ hfin hdim hne)
    (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))

/-- **Definition 4.8 (`(r, ε)`-clean ideal)** (`clean-ideals.tex:138`):
An ideal `I` is `(r, ε)`-clean over `F` if `I = V.ideal` for some `(r, ε)`-clean graded pair `V`. -/
def IsCleanIdeal {σ K : Type*} [CommRing K] (r : ℕ) (ε : ℝ)
    (F : Finset (MvPolynomial σ K)) (I : Ideal (MvPolynomial σ K)) : Prop :=
  ∃ V : GradedPair σ K, IsCleanSpace r ε F V ∧ I = V.ideal

/-- **Definition 4.8 (`(r, ε)`-clean algebra)** (`clean-ideals.tex:138-139`):
A subalgebra `A` is `(r, ε)`-clean over `F` if `A = V.subalgebra` for some `(r, ε)`-clean `V`. -/
def IsCleanAlgebra {σ K : Type*} [CommRing K] (r : ℕ) (ε : ℝ)
    (F : Finset (MvPolynomial σ K)) (A : Subalgebra K (MvPolynomial σ K)) : Prop :=
  ∃ V : GradedPair σ K, IsCleanSpace r ε F V ∧ A = V.subalgebra

/-- Public standard-Lean-axiom counterexample to the literal equality `=` in Condition 3 of
Lemma 4.9 (, `clean-ideals.tex:154`,
`\dim(I_1) = 128/\varepsilon + d_1 + 4 d_2 r`): in `K[X_0, X_1]`, `\dim(S_1) = 2`, so for
`J = (⊥, ⊥)`, `r = 17`, `ε = 1/2`, no subspace `I_1 ≤ S_1` can satisfy
`\dim(I_1) = 128 / (1/2) + 0 + 0 = 256` (`README.md ## Formalization Notes`). -/
theorem not_ideal_cleanup_dim_eq_literal (K : Type*) [Field K] :
    let J : GradedPair (Fin 2) K := ⟨⊥, ⊥, bot_le, bot_le⟩
    ¬ ∃ I : GradedPair (Fin 2) K,
      IsCleanSpace 17 (1 / 2 : ℝ) ∅ I ∧
      (Module.finrank K I.V₁ : ℝ) =
        128 / (1 / 2 : ℝ) + (Module.finrank K J.V₁ : ℝ) +
          4 * (Module.finrank K J.V₂ : ℝ) * (17 : ℝ) := by
  rintro J ⟨I, -, hdim_eq⟩
  classical
  let sX : Finset (MvPolynomial (Fin 2) K) := Finset.univ.image X
  have hsX : (sX : Set (MvPolynomial (Fin 2) K)) = Set.range X := by simp [sX]
  have : Module.Finite K (linearForms (Fin 2) K) := by
    rw [linearForms_eq_span_range_X, ← hsX]
    exact Module.Finite.span_of_finite K sX.finite_toSet
  have hle_S₁ : Module.finrank K (linearForms (Fin 2) K) ≤ 2 := by
    rw [linearForms_eq_span_range_X, ← hsX]
    calc
      Module.finrank K (Submodule.span K (sX : Set (MvPolynomial (Fin 2) K)))
          ≤ (sX : Set (MvPolynomial (Fin 2) K)).toFinset.card := finrank_span_le_card _
      _ = sX.card := by simp
      _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_image_le
      _ = 2 := by simp
  have hle : Module.finrank K I.V₁ ≤ 2 := le_trans (Submodule.finrank_mono I.hV₁) hle_S₁
  have hbot : Module.finrank K (⊥ : Submodule K (MvPolynomial (Fin 2) K)) = 0 := finrank_bot K _
  simp only [J, hbot] at hdim_eq
  have hle_r : (Module.finrank K I.V₁ : ℝ) ≤ 2 := by exact_mod_cast hle
  linarith

private def robPotential {σ K : Type*} [Field K] (V : GradedPair σ K) : ℕ :=
  Module.finrank K V.V₂ +
    Module.finrank K
      (V.V₂ ⧸ (((Ideal.span (V.V₁ : Set (MvPolynomial σ K))).restrictScalars K).comap
        V.V₂.subtype))

private lemma robPotential_le_two_mul {σ K : Type*} [Field K] (V : GradedPair σ K)
    [Module.Finite K V.V₂] :
    robPotential V ≤ 2 * Module.finrank K V.V₂ := by
  dsimp only [robPotential]
  have hle : Module.finrank K
      (V.V₂ ⧸ (((Ideal.span (V.V₁ : Set (MvPolynomial σ K))).restrictScalars K).comap
        V.V₂.subtype)) ≤ Module.finrank K V.V₂ :=
    Submodule.finrank_quotient_le _
  omega

private lemma robPotential_mono_V₁ {σ K : Type*} [Field K] {V W : GradedPair σ K}
    [Module.Finite K V.V₂] (hV₁ : V.V₁ ≤ W.V₁) (hV₂ : W.V₂ = V.V₂) :
    robPotential W ≤ robPotential V := by
  cases W with
  | mk WV₁ WV₂ hWV₁ hWV₂ =>
    dsimp only at hV₁ hV₂
    subst hV₂
    dsimp only [robPotential]
    apply Nat.add_le_add_left
    have hle : ((Ideal.span (V.V₁ : Set _)).restrictScalars K).comap V.V₂.subtype ≤
        ((Ideal.span (WV₁ : Set _)).restrictScalars K).comap V.V₂.subtype :=
      fun _ hx ↦ Ideal.span_mono (fun _ hy ↦ hV₁ hy) hx
    exact LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective hle)

private lemma robustness_process_aux {σ K : Type*} [Field K] (r : ℕ) :
    ∀ (k : ℕ) (V : GradedPair σ K),
      Module.Finite K V.V₁ → Module.Finite K V.V₂ → robPotential V ≤ k →
      ∃ U : GradedPair σ K,
        IsRobustSpace r U ∧
        Module.Finite K U.V₁ ∧ Module.Finite K U.V₂ ∧
        V.subalgebra ≤ U.subalgebra ∧
        V.ideal ≤ U.ideal ∧
        V.V₁ ≤ U.V₁ ∧ U.V₂ ≤ V.V₂ ∧
        Module.finrank K U.V₁ + 2 * r * robPotential U ≤
          Module.finrank K V.V₁ + 2 * r * robPotential V
  | 0, V, hfin1, hfin2, hk0 => by
    have hpot0 : robPotential V = 0 := Nat.eq_zero_of_le_zero hk0
    have hV₂_fin : Module.finrank K V.V₂ = 0 := by
      dsimp only [robPotential] at hpot0; omega
    have : FiniteDimensional K V.V₂ := hfin2
    have hV₂_bot : V.V₂ = ⊥ := Submodule.finrank_eq_zero.mp hV₂_fin
    refine ⟨V, isRobustSpace_iff.mpr ?_, hfin1, hfin2, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
    intro Q hQ hQ0
    rw [hV₂_bot, Submodule.mem_bot] at hQ
    exact (hQ0 hQ).elim
  | k + 1, V, hfin1, hfin2, hk => by
    classical
    by_cases hrob : IsRobustSpace r V
    · exact ⟨V, hrob, hfin1, hfin2, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
    · by_cases hR1 : ∃ Q ∈ V.V₂, Q ≠ 0 ∧
          ∃ F ∈ Algebra.adjoin K (V.V₁ : Set (MvPolynomial σ K)),
            F ∈ quadForms σ K ∧ quadRank (Q - F) < r
      · rcases hR1 with ⟨P, hPV₂, hP0, R, hR_adj, hR_q, hPR_rk⟩
        have : FiniteDimensional K V.V₁ := hfin1
        have : FiniteDimensional K V.V₂ := hfin2
        have hPR_q : P - R ∈ quadForms σ K := Submodule.sub_mem _ (V.hV₂ hPV₂) hR_q
        let L := linSpaceOld (P - R)
        have : FiniteDimensional K L := finiteDimensional_linSpaceOld hPR_q
        have hL_dim : Module.finrank K L ≤ 2 * r := by
          have hle : Module.finrank K L ≤ 2 * quadRank (P - R) := finrank_linSpaceOld_le hPR_q
          omega
        let pSub : Submodule K V.V₂ := K ∙ (⟨P, hPV₂⟩ : V.V₂)
        rcases Submodule.exists_isCompl pSub with ⟨W_sub, hcompl⟩
        let V₂' : Submodule K (MvPolynomial σ K) := W_sub.map V.V₂.subtype
        have hV₂'_le : V₂' ≤ V.V₂ := by
          rintro _ ⟨w, -, rfl⟩; exact w.2
        let V' : GradedPair σ K :=
          ⟨V.V₁ ⊔ L, V₂', sup_le V.hV₁ (linSpaceOld_le_linearForms hPR_q),
            le_trans hV₂'_le V.hV₂⟩
        have hfin1' : Module.Finite K V'.V₁ := inferInstance
        have hfin2' : Module.Finite K V'.V₂ := Module.Finite.map _ _
        have hp_ne : (⟨P, hPV₂⟩ : V.V₂) ≠ 0 := fun h0 ↦ hP0 (congr_arg Subtype.val h0)
        have hp_dim : Module.finrank K pSub = 1 := finrank_span_singleton hp_ne
        have hsum_dim := Submodule.finrank_add_eq_of_isCompl hcompl
        have hV₂'_dim : Module.finrank K V₂' = Module.finrank K W_sub :=
          (Submodule.equivMapOfInjective V.V₂.subtype Subtype.val_injective W_sub).finrank_eq.symm
        have hdim_drop : Module.finrank K V'.V₂ + 1 = Module.finrank K V.V₂ := by
          change Module.finrank K V₂' + 1 = Module.finrank K V.V₂
          omega
        let N_old : Submodule K V.V₂ :=
          ((Ideal.span (V.V₁ : Set _)).restrictScalars K).comap V.V₂.subtype
        let N_mid : Submodule K V.V₂ :=
          ((Ideal.span (V'.V₁ : Set _)).restrictScalars K).comap V.V₂.subtype
        let N_new : Submodule K V'.V₂ :=
          ((Ideal.span (V'.V₁ : Set _)).restrictScalars K).comap V'.V₂.subtype
        have hN_le : N_old ≤ N_mid :=
          fun _ hx ↦ Ideal.span_mono (fun _ hy ↦ Submodule.mem_sup_left hy) hx
        have hquot_mid_le : Module.finrank K (V.V₂ ⧸ N_mid) ≤ Module.finrank K (V.V₂ ⧸ N_old) :=
          LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective hN_le)
        let ι : V'.V₂ →ₗ[K] V.V₂ := Submodule.inclusion hV₂'_le
        have hN_comap : N_new = N_mid.comap ι := rfl
        let f_inj : (V'.V₂ ⧸ N_new) →ₗ[K] (V.V₂ ⧸ N_mid) :=
          Submodule.mapQ N_new N_mid ι (le_of_eq hN_comap)
        have hf_inj : Function.Injective f_inj := by
          rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, hN_comap, Submodule.mkQ_map_self]
        have hquot_new_le : Module.finrank K (V'.V₂ ⧸ N_new) ≤ Module.finrank K (V.V₂ ⧸ N_mid) :=
          (LinearEquiv.ofInjective f_inj hf_inj).finrank_eq.trans_le
            (Submodule.finrank_le (LinearMap.range f_inj))
        have hpot_lt : robPotential V' + 1 ≤ robPotential V := by
          dsimp only [robPotential]
          dsimp only [N_old, N_new] at hquot_mid_le hquot_new_le
          omega
        have hsL : (L : Set (MvPolynomial σ K)) ⊆ (V'.V₁ : Set _) :=
          fun _ hx ↦ Submodule.mem_sup_right hx
        have hsV₁ : (V.V₁ : Set (MvPolynomial σ K)) ⊆ (V'.V₁ : Set _) :=
          fun _ hx ↦ Submodule.mem_sup_left hx
        have hP_in_V₁' : P ∈ Algebra.adjoin K (V'.V₁ : Set (MvPolynomial σ K)) := by
          have heq : P = (P - R) + R := by ring
          rw [heq]
          exact Subalgebra.add_mem _
            (Algebra.adjoin_mono hsL (mem_adjoin_linSpaceOld hPR_q))
            (Algebra.adjoin_mono hsV₁ hR_adj)
        have hV₂_sub_alg : (V.V₂ : Set (MvPolynomial σ K)) ⊆ V'.subalgebra := by
          intro x hx
          have htop : (⟨x, hx⟩ : V.V₂) ∈ pSub ⊔ W_sub := by
            rw [hcompl.sup_eq_top]; trivial
          rcases Submodule.mem_sup.mp htop with ⟨u, hu, w, hw, huw⟩
          rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
          have hx_eq : x = c • P + w.1 := (congr_arg Subtype.val huw).symm
          rw [hx_eq]
          exact Subalgebra.add_mem _
            (Subalgebra.smul_mem _ (V'.adjoin_V₁_le_subalgebra hP_in_V₁') c)
            (V'.V₂_le_subalgebra ⟨w, hw, rfl⟩)
        have hsub_le : V.subalgebra ≤ V'.subalgebra := by
          change Algebra.adjoin K (V.space : Set (MvPolynomial σ K)) ≤ V'.subalgebra
          rw [Algebra.adjoin_le_iff]
          intro x hx
          rcases Submodule.mem_sup.mp hx with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
          exact Subalgebra.add_mem _
            (V'.V₁_le_subalgebra (Submodule.mem_sup_left hv₁))
            (hV₂_sub_alg hv₂)
        have hid_le : V.ideal ≤ V'.ideal := by
          change Ideal.span (V.space : Set (MvPolynomial σ K)) ≤ V'.ideal
          rw [Ideal.span_le]
          intro x hx
          rcases Submodule.mem_sup.mp hx with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
          have hv₁_id : v₁ ∈ V'.ideal :=
            Ideal.subset_span (Submodule.mem_sup_left (Submodule.mem_sup_left hv₁))
          have hv₂_id : v₂ ∈ V'.ideal :=
            mem_ideal_of_mem_subalgebra_quadForms V' (V.hV₂ hv₂) (hV₂_sub_alg hv₂)
          exact Ideal.add_mem _ hv₁_id hv₂_id
        have hV₁'_dim : Module.finrank K V'.V₁ ≤ Module.finrank K V.V₁ + 2 * r :=
          le_trans (V.V₁.finrank_add_le_finrank_add_finrank L) (by omega)
        have hmul_pot : 2 * r + 2 * r * robPotential V' ≤ 2 * r * robPotential V := by
          calc
            2 * r + 2 * r * robPotential V' = 2 * r * (robPotential V' + 1) := by ring
            _ ≤ 2 * r * robPotential V := Nat.mul_le_mul_left _ hpot_lt
        rcases robustness_process_aux r k V' hfin1' hfin2' (by omega) with
          ⟨U, hU_rob, hU1, hU2, hU_alg, hU_id, hU_V₁, hU_V₂, hU_dim⟩
        refine ⟨U, hU_rob, hU1, hU2, le_trans hsub_le hU_alg, le_trans hid_le hU_id,
          le_trans le_sup_left hU_V₁, le_trans hU_V₂ hV₂'_le, ?_⟩
        omega
      · have hR2 : ∃ P ∈ V.V₂, P ∉ Ideal.span (V.V₁ : Set (MvPolynomial σ K)) ∧
            quadModRank V.V₁ P < r := by
          by_contra! hall2
          apply hrob
          rw [isRobustSpace_iff]
          intro Q hQ hQ0
          refine ⟨fun F hF hFq ↦ ?_, fun hnot ↦ hall2 Q hQ hnot⟩
          by_contra! hlt
          exact hR1 ⟨Q, hQ, hQ0, F, hF, hFq, hlt⟩
        rcases hR2 with ⟨P, hPV₂, hP_not_id, hmod_lt⟩
        have : FiniteDimensional K V.V₁ := hfin1
        have : FiniteDimensional K V.V₂ := hfin2
        rcases exists_quadModRank_repr V.V₁ (V.hV₂ hPV₂) with ⟨Q', hQ'q, hPQ'_id, hQ'_rk_eq⟩
        have hQ'_rk : quadRank Q' < r := hQ'_rk_eq.trans_lt hmod_lt
        let L := linSpaceOld Q'
        have : FiniteDimensional K L := finiteDimensional_linSpaceOld hQ'q
        have hL_dim : Module.finrank K L ≤ 2 * r := by
          have hle : Module.finrank K L ≤ 2 * quadRank Q' := finrank_linSpaceOld_le hQ'q
          omega
        let V' : GradedPair σ K := V.addLinear (linSpaceOld_le_linearForms hQ'q)
        have hfin1' : Module.Finite K V'.V₁ := by
          dsimp only [V']
          rw [GradedPair.addLinear_V₁]
          infer_instance
        have hsL : (L : Set (MvPolynomial σ K)) ⊆ (V'.V₁ : Set _) :=
          fun _ hx ↦ Submodule.mem_sup_right hx
        have hQ'_id' : Q' ∈ Ideal.span (V'.V₁ : Set (MvPolynomial σ K)) := by
          have hadj : Q' ∈ (GradedPair.ofLinear V'.hV₁).subalgebra := by
            rw [GradedPair.ofLinear_subalgebra]
            exact Algebra.adjoin_mono hsL (mem_adjoin_linSpaceOld hQ'q)
          have hid := mem_ideal_of_mem_subalgebra_quadForms (GradedPair.ofLinear V'.hV₁) hQ'q hadj
          rwa [GradedPair.ofLinear_ideal] at hid
        have hP_id' : P ∈ Ideal.span (V'.V₁ : Set (MvPolynomial σ K)) := by
          have heq : P = (P - Q') + Q' := by ring
          rw [heq]
          exact Ideal.add_mem _
            (Ideal.span_mono (fun _ hy ↦ Submodule.mem_sup_left hy) hPQ'_id) hQ'_id'
        let N_old : Submodule K V.V₂ :=
          ((Ideal.span (V.V₁ : Set _)).restrictScalars K).comap V.V₂.subtype
        let N_new : Submodule K V.V₂ :=
          ((Ideal.span (V'.V₁ : Set _)).restrictScalars K).comap V.V₂.subtype
        have hN_fin_lt : Module.finrank K N_old < Module.finrank K N_new := by
          let sub : Submodule K N_new := N_old.comap N_new.subtype
          have hN_le_new : N_old ≤ N_new :=
            fun _ hx ↦ Ideal.span_mono (fun _ hy ↦ Submodule.mem_sup_left hy) hx
          have hsub_ne : sub ≠ ⊤ := by
            intro htop
            have hm : (⟨⟨P, hPV₂⟩, hP_id'⟩ : N_new) ∈ sub := by rw [htop]; trivial
            exact hP_not_id hm
          calc
            Module.finrank K N_old = Module.finrank K sub :=
              (N_old.comapSubtypeEquivOfLe hN_le_new).symm.finrank_eq
            _ < Module.finrank K N_new := Submodule.finrank_lt hsub_ne
        have hsum_old := Submodule.finrank_quotient_add_finrank N_old
        have hsum_new := Submodule.finrank_quotient_add_finrank N_new
        have hquot_lt : Module.finrank K (V.V₂ ⧸ N_new) + 1 ≤
            Module.finrank K (V.V₂ ⧸ N_old) := by omega
        have hpot_lt : robPotential V' + 1 ≤ robPotential V := by
          change (Module.finrank K V.V₂ + Module.finrank K (V.V₂ ⧸ N_new)) + 1 ≤
            Module.finrank K V.V₂ + Module.finrank K (V.V₂ ⧸ N_old)
          omega
        have hV₁'_dim : Module.finrank K V'.V₁ ≤ Module.finrank K V.V₁ + 2 * r :=
          le_trans (V.V₁.finrank_add_le_finrank_add_finrank L) (by omega)
        have hmul_pot : 2 * r + 2 * r * robPotential V' ≤ 2 * r * robPotential V := by
          calc
            2 * r + 2 * r * robPotential V' = 2 * r * (robPotential V' + 1) := by ring
            _ ≤ 2 * r * robPotential V := Nat.mul_le_mul_left _ hpot_lt
        have hid_le : V.ideal ≤ V'.ideal :=
          Ideal.span_mono fun _ hy ↦ (sup_le_sup (le_sup_left : V.V₁ ≤ V'.V₁) le_rfl) hy
        rcases robustness_process_aux r k V' hfin1' hfin2 (by omega) with
          ⟨U, hU_rob, hU1, hU2, hU_alg, hU_id, hU_V₁, hU_V₂, hU_dim⟩
        refine ⟨U, hU_rob, hU1, hU2,
          le_trans (V.subalgebra_le_addLinear _) hU_alg,
          le_trans hid_le hU_id,
          le_trans le_sup_left hU_V₁, hU_V₂, ?_⟩
        omega

/-- **Lemma 4.9 (Cleaning up vector spaces)** (,
`clean-ideals.tex:148-156, 267, 270-272`):
Given any finite set `F` of polynomials, any graded pair `J = J_1 + J_2` with finite-dimensional
`J_1, J_2`, any `r ≥ 17`, and any `0 < ε < 1`, there exists an `(r, ε)`-clean graded pair
`I = I_1 + I_2` over `F` such that:
1. `J.subalgebra ≤ I.subalgebra` (and `J.ideal ≤ I.ideal`),
2. `I.V₂ ≤ J.V₂` and `J.V₁ ≤ I.V₁` (with `I.V₁, I.V₂` finite-dimensional), and
3. `(Module.finrank K I.V₁ : ℝ) ≤ 128 / ε + (Module.finrank K J.V₁ : ℝ) +
     4 * (Module.finrank K J.V₂ : ℝ) * (r : ℝ)`. -/
theorem ideal_cleanup {σ K : Type*} [Field K]
    (F : Finset (MvPolynomial σ K)) (J : GradedPair σ K)
    [Module.Finite K J.V₁] [Module.Finite K J.V₂]
    {r : ℕ} (hr : 17 ≤ r) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ I : GradedPair σ K,
      IsCleanSpace r ε F I ∧
      Module.Finite K I.V₁ ∧ Module.Finite K I.V₂ ∧
      J.subalgebra ≤ I.subalgebra ∧
      J.ideal ≤ I.ideal ∧
      I.V₂ ≤ J.V₂ ∧ J.V₁ ≤ I.V₁ ∧
      (Module.finrank K I.V₁ : ℝ) ≤
        128 / ε + (Module.finrank K J.V₁ : ℝ) +
          4 * (Module.finrank K J.V₂ : ℝ) * (r : ℝ) := by
  classical
  rcases robustness_process_aux r (robPotential J) J inferInstance inferInstance le_rfl with
    ⟨U₀, hU₀_rob, hU₀_f1, hU₀_f2, hJ_alg0, hJ_id0, hJ_V₁0, hU₀_V₂, hU₀_dim⟩
  have hex_next : ∀ x : {U : GradedPair σ K // IsRobustSpace r U ∧
      Module.Finite K U.V₁ ∧ Module.Finite K U.V₂},
      ∃ y : {U' : GradedPair σ K // IsRobustSpace r U' ∧
        Module.Finite K U'.V₁ ∧ Module.Finite K U'.V₂},
      ¬ IsCleanSpace r ε F x.1 →
        x.1.subalgebra ≤ y.1.subalgebra ∧
        x.1.ideal ≤ y.1.ideal ∧
        x.1.V₁ ≤ y.1.V₁ ∧
        y.1.V₂ ≤ x.1.V₂ ∧
        Module.finrank K y.1.V₁ + 2 * r * robPotential y.1 ≤
          Module.finrank K x.1.V₁ + 8 + 2 * r * robPotential x.1 ∧
        ∃ (B_k : Finset (MvPolynomial σ K)),
          B_k ⊆ F ∧ B_k.Nonempty ∧ ε * (F.card : ℝ) ≤ (B_k.card : ℝ) ∧
          (∀ Q ∈ B_k, ¬ IsQuadFar x.1 4 Q ∧
            Module.finrank K (relLinQuot y.1 Q) + 1 ≤
              Module.finrank K (relLinQuot x.1 Q)) := by
    rintro ⟨U, hrob, hf1, hf2⟩
    by_cases hcl : IsCleanSpace r ε F U
    · exact ⟨⟨U, hrob, hf1, hf2⟩, fun hnot ↦ (hnot hcl).elim⟩
    · have hchoice : ∃ (L₁ : Submodule K (MvPolynomial σ K)) (hL₁ : L₁ ≤ linearForms σ K),
          Module.Finite K L₁ ∧ Module.finrank K L₁ ≤ 8 ∧
          (cleanBadSet U hL₁ F).Nonempty ∧
          ε * (F.card : ℝ) ≤ ((cleanBadSet U hL₁ F).card : ℝ) := by
        have hnot := hcl
        rw [isCleanSpace_iff] at hnot
        push Not at hnot
        exact hnot hr hε0 hε1 hrob
      rcases hchoice with ⟨L₁, hL₁, hL₁_fin, hL₁_dim, hB_ne, hB_card⟩
      have : Module.Finite K U.V₁ := hf1
      have : Module.Finite K U.V₂ := hf2
      have : Module.Finite K L₁ := hL₁_fin
      let W := U.addLinear hL₁
      have hWf1 : Module.Finite K W.V₁ := by
        dsimp only [W]
        rw [GradedPair.addLinear_V₁]
        infer_instance
      rcases robustness_process_aux r (robPotential W) W hWf1 hf2 le_rfl with
        ⟨U', hU'_rob, hU'f1, hU'f2, hW_alg, hW_id, hW_V₁, hU'_V₂, hU'_dim⟩
      refine ⟨⟨U', hU'_rob, hU'f1, hU'f2⟩, fun _ ↦ ?_⟩
      dsimp only
      have hpotW_le : robPotential W ≤ robPotential U :=
        robPotential_mono_V₁ (le_sup_left : U.V₁ ≤ U.V₁ ⊔ L₁) rfl
      have hmul_potW : 2 * r * robPotential W ≤ 2 * r * robPotential U :=
        Nat.mul_le_mul_left _ hpotW_le
      have hW_dim : Module.finrank K W.V₁ ≤ Module.finrank K U.V₁ + 8 := by
        have : FiniteDimensional K U.V₁ := hf1
        have : FiniteDimensional K L₁ := hL₁_fin
        exact le_trans (U.V₁.finrank_add_le_finrank_add_finrank L₁) (by omega)
      have hid_UW : U.ideal ≤ W.ideal :=
        Ideal.span_mono fun _ hy ↦ (sup_le_sup (le_sup_left : U.V₁ ≤ U.V₁ ⊔ L₁) le_rfl) hy
      refine ⟨le_trans (U.subalgebra_le_addLinear hL₁) hW_alg,
        le_trans hid_UW hW_id,
        le_trans le_sup_left hW_V₁,
        hU'_V₂,
        by omega,
        cleanBadSet U hL₁ F, Finset.filter_subset _ F, hB_ne, hB_card, ?_⟩
      intro Q hQB
      have hQB' := (Finset.mem_filter.mp hQB).2
      rcases hQB' with ⟨⟨s, _, hs4, hclQ⟩, hlt_W⟩
      have hnot_far_U : ¬ IsQuadFar U 4 Q := by
        intro hfarU
        have hQq := hfarU.mem_quadForms
        rcases isFormClose_iff.mp hclQ with ⟨hlin, -⟩ | hqcl
        · have hQ0 : Q = 0 := by
            have hm : Q ∈ linearForms σ K ⊓ quadForms σ K := ⟨hlin, hQq⟩
            rwa [linearForms_inf_quadForms, Submodule.mem_bot] at hm
          subst hQ0
          exact hfarU.not_isQuadClose (Nat.zero_le 4) ((isQuadClose_iff_quadDist_eq U 0 0).mpr
            ⟨Submodule.zero_mem _,
              (quadDist_eq_zero_iff U (Submodule.zero_mem _)).mpr (Subalgebra.zero_mem _)⟩)
        · exact hfarU.not_isQuadClose hs4 hqcl
      have hnot_far_W : ¬ IsQuadFar W 4 Q := by
        intro hfarW
        have hQq := hfarW.mem_quadForms
        apply hnot_far_U
        rw [isQuadFar_iff U 4 hQq]
        intro R hR_alg hRq
        have hfarW' := (isQuadFar_iff W 4 hQq).mp hfarW
        exact hfarW' R (U.subalgebra_le_addLinear hL₁ hR_alg) hRq
      have hle_U'_W : Module.finrank K (relLinQuot U' Q) ≤ Module.finrank K (relLinQuot W Q) :=
        finrank_relLinQuot_le_of_subalgebra_le (by omega) hU'_rob hW_V₁ hW_alg Q hnot_far_W
      dsimp only [W] at hle_U'_W
      exact ⟨hnot_far_U, by omega⟩
  let nextPack : ∀ (_ : {U : GradedPair σ K // IsRobustSpace r U ∧
      Module.Finite K U.V₁ ∧ Module.Finite K U.V₂}),
      {U' : GradedPair σ K // IsRobustSpace r U' ∧
        Module.Finite K U'.V₁ ∧ Module.Finite K U'.V₂} :=
    fun x ↦ Classical.choose (hex_next x)
  let seq : ℕ → {U : GradedPair σ K // IsRobustSpace r U ∧
      Module.Finite K U.V₁ ∧ Module.Finite K U.V₂} :=
    fun k ↦ nextPack^[k] ⟨U₀, hU₀_rob, hU₀_f1, hU₀_f2⟩
  have hseq_succ : ∀ k, seq (k + 1) = nextPack (seq k) :=
    fun k ↦ Function.iterate_succ_apply' nextPack k _
  let U_at := fun k ↦ (seq k).1
  let stepRel (X Y : GradedPair σ K) : Prop :=
    X.subalgebra ≤ Y.subalgebra ∧ X.ideal ≤ Y.ideal ∧ X.V₁ ≤ Y.V₁ ∧ Y.V₂ ≤ X.V₂ ∧
    Module.finrank K Y.V₁ + 2 * r * robPotential Y ≤
      Module.finrank K X.V₁ + 8 + 2 * r * robPotential X ∧
    ∃ (B_k : Finset (MvPolynomial σ K)),
      B_k ⊆ F ∧ B_k.Nonempty ∧ ε * (F.card : ℝ) ≤ (B_k.card : ℝ) ∧
      (∀ Q ∈ B_k, ¬ IsQuadFar X 4 Q ∧
        Module.finrank K (relLinQuot Y Q) + 1 ≤ Module.finrank K (relLinQuot X Q))
  have hstep_props : ∀ k, ¬ IsCleanSpace r ε F (U_at k) → stepRel (U_at k) (U_at (k + 1)) := by
    intro k hnot_cl
    have htr : ∀ Y, Y = U_at (k + 1) → stepRel (U_at k) Y → stepRel (U_at k) (U_at (k + 1)) := by
      rintro Y rfl h; exact h
    exact htr (nextPack (seq k)).1 (congr_arg Subtype.val (hseq_succ k)).symm
      (Classical.choose_spec (hex_next (seq k)) hnot_cl)
  -- Helper: any prefix 0..n-1 with ¬ IsCleanSpace for all k < n satisfies n ≤ 16 / ε!
  have hprefix_bound : ∀ n : ℕ, 0 < n → (∀ k < n, ¬ IsCleanSpace r ε F (U_at k)) →
      (n : ℝ) ≤ 16 / ε := by
    intro n hn_pos hnot
    have halg_mono : ∀ {a b : ℕ}, a ≤ b → b ≤ n →
        (U_at a).subalgebra ≤ (U_at b).subalgebra := by
      intro a b hab hbn
      induction b with
      | zero =>
        have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
        subst ha0; exact le_rfl
      | succ b ih =>
        rcases Nat.eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · exact le_trans (ih (Nat.le_of_lt_succ hlt) (by omega))
            (hstep_props b (hnot b (by omega))).1
    let N_set : ℕ → Finset (MvPolynomial σ K) := fun k ↦
      F.filter fun Q ↦ IsQuadFar (U_at k) 4 Q ∧ ¬ IsQuadFar (U_at (k + 1)) 4 Q
    have hN_disj : ∀ a b : ℕ, a < b → b < n → Disjoint (N_set a) (N_set b) := by
      intro a b hab hbn
      rw [Finset.disjoint_left]
      intro Q hQa hQb
      have hnot_a1 := (Finset.mem_filter.mp hQa).2.2
      have hfar_b := (Finset.mem_filter.mp hQb).2.1
      have hQ_quad := hfar_b.mem_quadForms
      exact hnot_a1 ((isQuadFar_iff (U_at (a + 1)) 4 hQ_quad).mpr fun R hR hRq ↦
        ((isQuadFar_iff (U_at b) 4 hQ_quad).mp hfar_b) R
          (halg_mono (by omega) (by omega) hR) hRq)
    let Φ : ℕ → ℕ := fun k ↦ ∑ Q ∈ F, Module.finrank K (relLinQuot (U_at k) Q)
    have hΦ0_le : Φ 0 ≤ 8 * F.card := by
      calc
        Φ 0 ≤ ∑ _Q ∈ F, 8 :=
          Finset.sum_le_sum fun Q _ ↦ (finrank_relLinQuot_le_eight (U_at 0) Q).2
        _ = 8 * F.card := by simp [mul_comm]
    have hB_choice : ∀ k, k < n →
        ∃ B_k : Finset (MvPolynomial σ K),
          B_k.Nonempty ∧ ε * (F.card : ℝ) ≤ (B_k.card : ℝ) ∧
          Φ (k + 1) + B_k.card ≤ Φ k + 8 * (N_set k).card := by
      intro k hk
      rcases (hstep_props k (hnot k hk)).2.2.2.2.2 with
        ⟨B_k, hB_sub, hB_ne, hB_card, hB_drop⟩
      refine ⟨B_k, hB_ne, hB_card, ?_⟩
      have hBN_disj : Disjoint B_k (N_set k) := by
        rw [Finset.disjoint_left]
        intro Q hQB hQN
        exact (hB_drop Q hQB).1 (Finset.mem_filter.mp hQN).2.1
      have hterm : ∀ Q ∈ F,
          Module.finrank K (relLinQuot (U_at (k + 1)) Q) + (if Q ∈ B_k then 1 else 0) ≤
          Module.finrank K (relLinQuot (U_at k) Q) + (if Q ∈ N_set k then 8 else 0) := by
        intro Q hQF
        by_cases hQN : Q ∈ N_set k
        · have hnotB : Q ∉ B_k := Finset.disjoint_right.mp hBN_disj hQN
          simp only [hnotB, ↓reduceIte, add_zero, hQN]
          have hle8 := (finrank_relLinQuot_le_eight (U_at (k + 1)) Q).2
          omega
        · simp only [hQN, ↓reduceIte, add_zero]
          by_cases hQB : Q ∈ B_k
          · simp only [hQB, ↓reduceIte]; exact (hB_drop Q hQB).2
          · simp only [hQB, ↓reduceIte, add_zero]
            by_cases hfar_k : IsQuadFar (U_at k) 4 Q
            · have hfar_k1 : IsQuadFar (U_at (k + 1)) 4 Q := by
                by_contra hnot_k1
                exact hQN (Finset.mem_filter.mpr ⟨hQF, hfar_k, hnot_k1⟩)
              have hQq_k1 := hfar_k1.mem_quadForms
              have hd_k1 : 4 < quadDist (U_at (k + 1)) Q := by
                rcases exists_quadDist_repr (U_at (k + 1)) hQq_k1 with ⟨R, hR, hRq, hrk⟩
                rw [← hrk]
                exact ((isQuadFar_iff _ 4 hQq_k1).mp hfar_k1) R hR hRq
              rw [relLinQuot_of_four_lt_quadDist _ hQq_k1 hd_k1, finrank_bot]
              exact Nat.zero_le _
            · exact finrank_relLinQuot_le_of_subalgebra_le (by omega)
                (seq (k + 1)).2.1
                (hstep_props k (hnot k hk)).2.2.1
                (hstep_props k (hnot k hk)).1 Q hfar_k
      have hsum_ineq := Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_ineq
      have hsum_B : (∑ Q ∈ F, if Q ∈ B_k then 1 else 0) = B_k.card := by
        rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr hB_sub]
      have hsum_N : (∑ Q ∈ F, if Q ∈ N_set k then 8 else 0) = 8 * (N_set k).card := by
        have hN_sub : N_set k ⊆ F := Finset.filter_subset _ F
        calc
          (∑ Q ∈ F, if Q ∈ N_set k then 8 else 0)
              = ∑ Q ∈ F, 8 * (if Q ∈ N_set k then 1 else 0) :=
            Finset.sum_congr rfl fun Q _ ↦ by split_ifs <;> simp
          _ = 8 * ∑ Q ∈ F, (if Q ∈ N_set k then 1 else 0) := (Finset.mul_sum _ _ _).symm
          _ = 8 * (N_set k).card := by
            rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr hN_sub]
      rw [hsum_B, hsum_N] at hsum_ineq
      exact hsum_ineq
    rcases (hstep_props 0 (hnot 0 hn_pos)).2.2.2.2.2 with ⟨B₀', hB₀'_sub, ⟨q₀, hq₀⟩, -, -⟩
    have hF_pos : (0 : ℝ) < (F.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨q₀, hB₀'_sub hq₀⟩)
    let bCard : ℕ → ℕ := fun k ↦
      if hk : k < n then (Classical.choose (hB_choice k hk)).card else 0
    have htele : ∀ m ≤ n,
        Φ m + ∑ k ∈ Finset.range m, bCard k ≤
          Φ 0 + 8 * ∑ k ∈ Finset.range m, (N_set k).card := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hlt_m : m < n := by omega
        have ih' := ih (le_of_lt hlt_m)
        have hstep_m := (Classical.choose_spec (hB_choice m hlt_m)).2.2
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hb : bCard m = (Classical.choose (hB_choice m hlt_m)).card := by
          simp only [bCard, hlt_m, ↓reduceDIte]
        omega
    have hn_ineq := htele n le_rfl
    have hpw : ((Finset.range n : Set ℕ)).PairwiseDisjoint N_set := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact hN_disj a b hlt hb
      · exact (hab rfl).elim
      · exact (hN_disj b a hgt ha).symm
    have hbiU_sub : (Finset.range n).biUnion N_set ⊆ F := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨k, -, hxk⟩
      exact (Finset.mem_filter.mp hxk).1
    have hsum_N_le : ∑ k ∈ Finset.range n, (N_set k).card ≤ F.card := by
      rw [← Finset.card_biUnion hpw]
      exact Finset.card_le_card hbiU_sub
    have hsum_B_le : ∑ k ∈ Finset.range n, bCard k ≤ 16 * F.card := by omega
    have hsum_B_real_le : (∑ k ∈ Finset.range n, (bCard k : ℝ)) ≤ 16 * (F.card : ℝ) := by
      exact_mod_cast hsum_B_le
    have hsum_B_real_ge : (n : ℝ) * (ε * (F.card : ℝ)) ≤
        ∑ k ∈ Finset.range n, (bCard k : ℝ) := by
      calc
        (n : ℝ) * (ε * (F.card : ℝ))
            = ∑ _k ∈ Finset.range n, (ε * (F.card : ℝ)) := by simp
        _ ≤ ∑ k ∈ Finset.range n, (bCard k : ℝ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkn : k < n := Finset.mem_range.mp hk
          simp only [bCard, hkn, ↓reduceDIte]
          exact (Classical.choose_spec (hB_choice k hkn)).2.1
    have hn_mul : (n : ℝ) * ε * (F.card : ℝ) ≤ 16 * (F.card : ℝ) := by linarith
    rw [le_div_iff₀ hε0]
    exact le_of_mul_le_mul_right hn_mul hF_pos
  obtain ⟨T₀, hT₀_gt⟩ := exists_nat_gt (16 / ε)
  let T : ℕ := T₀ + 1
  have hex_clean : ∃ t, IsCleanSpace r ε F (U_at t) := by
    by_contra! hall_not
    have hle := hprefix_bound T (Nat.succ_pos _) (fun k _ ↦ hall_not k)
    have hgt : 16 / ε < (T : ℝ) := by
      dsimp only [T]
      push_cast
      linarith
    linarith
  let t := Nat.find hex_clean
  have ht_clean : IsCleanSpace r ε F (U_at t) := Nat.find_spec hex_clean
  have ht_min : ∀ k < t, ¬ IsCleanSpace r ε F (U_at k) :=
    fun k hk ↦ Nat.find_min hex_clean hk
  have ht_bound : (t : ℝ) ≤ 16 / ε := by
    rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
    · rw [ht0, Nat.cast_zero]; positivity
    · exact hprefix_bound t ht_pos ht_min
  have hchain : ∀ k ≤ t,
      U₀.subalgebra ≤ (U_at k).subalgebra ∧
      U₀.ideal ≤ (U_at k).ideal ∧
      U₀.V₁ ≤ (U_at k).V₁ ∧
      (U_at k).V₂ ≤ U₀.V₂ ∧
      Module.finrank K (U_at k).V₁ + 2 * r * robPotential (U_at k) ≤
        Module.finrank K U₀.V₁ + 8 * k + 2 * r * robPotential U₀ := by
    intro k hk
    induction k with
    | zero =>
      have hU0 : U_at 0 = U₀ := rfl
      rw [hU0, mul_zero, add_zero]
      exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
    | succ k ih =>
      rcases ih (by omega) with ⟨halg, hid, hV₁, hV₂, hdim⟩
      rcases hstep_props k (ht_min k (by omega)) with
        ⟨s_alg, s_id, s_V₁, s_V₂, s_dim, -⟩
      exact ⟨le_trans halg s_alg, le_trans hid s_id, le_trans hV₁ s_V₁,
        le_trans s_V₂ hV₂, by omega⟩
  rcases hchain t le_rfl with ⟨halg_t, hid_t, hV₁_t, hV₂_t, hdim_t⟩
  refine ⟨U_at t, ht_clean, (seq t).2.2.1, (seq t).2.2.2,
    le_trans hJ_alg0 halg_t, le_trans hJ_id0 hid_t,
    le_trans hV₂_t hU₀_V₂, le_trans hJ_V₁0 hV₁_t, ?_⟩
  have hpotJ_le : robPotential J ≤ 2 * Module.finrank K J.V₂ := robPotential_le_two_mul J
  have hmulJ : 2 * r * robPotential J ≤ 4 * Module.finrank K J.V₂ * r := by
    calc
      2 * r * robPotential J ≤ 2 * r * (2 * Module.finrank K J.V₂) :=
        Nat.mul_le_mul_left _ hpotJ_le
      _ = 4 * Module.finrank K J.V₂ * r := by ring
  have hnat_dim : Module.finrank K (U_at t).V₁ ≤
      8 * t + Module.finrank K J.V₁ + 4 * Module.finrank K J.V₂ * r := by
    omega
  have hreal_dim : (Module.finrank K (U_at t).V₁ : ℝ) ≤
      8 * (t : ℝ) + (Module.finrank K J.V₁ : ℝ) +
        4 * (Module.finrank K J.V₂ : ℝ) * (r : ℝ) := by
    exact_mod_cast hnat_dim
  have h8t : 8 * (t : ℝ) ≤ 128 / ε := by
    have h1 := mul_le_mul_of_nonneg_left ht_bound (by norm_num : (0 : ℝ) ≤ 8)
    have h2 : (8 : ℝ) * (16 / ε) = 128 / ε := by ring
    linarith
  linarith

/-- **Remark 4.10** (`clean-ideals.tex:270-272`):
If `F ⊆ (J)` in `ideal_cleanup`, then `F ⊆ (I)`. -/
theorem ideal_cleanup_subset_ideal {σ K : Type*} [CommRing K]
    {F : Finset (MvPolynomial σ K)} {J I : GradedPair σ K}
    (hJI : J.ideal ≤ I.ideal) (hFJ : (F : Set (MvPolynomial σ K)) ⊆ J.ideal) :
    (F : Set (MvPolynomial σ K)) ⊆ I.ideal :=
  Set.Subset.trans hFJ hJI

end CleanSpacesAndCleanup

end Papers.arxiv_2203_05532

end
