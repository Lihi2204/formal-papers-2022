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

public import Papers.arxiv_2203_05532.CleanSpaces

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Univariate Forms Over Robust Vector Spaces (`clean-ideals.tex`, §4.3)

Formalizes Section 4.3 of `arXiv:2203.05532`:
* **Definition 4.11** (`clean-ideals.tex:286-290`): `IsUnivariateOver` (`P` is `1`-close to `V`
  and `Module.finrank K (relLinQuot V P) = 1`), along with linear-form and quadratic-form
  characterizations (`mem_subalgebra_or_isUnivariateOver_of_mem_linearForms`,
  `isUnivariateOver_quad_iff`).
* **Remark 4.12** (`clean-ideals.tex:294-298`, `univariate_quad_decomp`): canonical decomposition
  `P = Q + z' * (α • z' + v)` for univariate quadratics over `3`-robust spaces, together with
  ideal membership equivalence `P ∈ V.ideal ↔ α = 0`.
-/

public section

noncomputable section

universe u v

namespace Papers.arxiv_2203_05532

open MvPolynomial PaperLib

section UnivariateForms

/-- **Definition 4.11 (Univariate forms over robust vector spaces)**
(`clean-ideals.tex:286-290`):
A form `P ∈ S_1 ∪ S_2` is univariate over `V` if `P` is `1`-close to `V` and
`Module.finrank K (relLinQuot V P) = 1`. -/
def IsUnivariateOver {σ K : Type*} [CommRing K] (V : GradedPair σ K)
    (P : MvPolynomial σ K) : Prop :=
  IsFormClose V 1 P ∧ Module.finrank K (relLinQuot V P) = 1

/-- Explicit unfolding of `IsUnivariateOver`. -/
theorem isUnivariateOver_iff {σ K : Type*} [CommRing K] {V : GradedPair σ K}
    {P : MvPolynomial σ K} :
    IsUnivariateOver V P ↔ IsFormClose V 1 P ∧ Module.finrank K (relLinQuot V P) = 1 :=
  Iff.rfl

/-- Every linear form `ℓ ∈ S_1` is either in `V_1` (hence in `K[V]`) or univariate over `V`
(`sg-proof.tex:96`). -/
theorem mem_subalgebra_or_isUnivariateOver_of_mem_linearForms {σ K : Type*} [Field K]
    (V : GradedPair σ K) {ℓ : MvPolynomial σ K} (hℓ : ℓ ∈ linearForms σ K) :
    ℓ ∈ V.subalgebra ∨ IsUnivariateOver V ℓ := by
  by_cases hm : ℓ ∈ V.V₁
  · exact Or.inl (V.V₁_le_subalgebra hm)
  · right
    refine ⟨isFormClose_iff.mpr (Or.inl ⟨hℓ, Or.inr ⟨hm, rfl⟩⟩), ?_⟩
    rw [relLinQuot_of_mem_linearForms V hℓ]
    have hnz : V.toLinearQuot hℓ ≠ 0 :=
      fun h0 ↦ hm ((V.toLinearQuot_eq_zero_iff hℓ).mp h0)
    exact finrank_span_singleton hnz

/-- For any quadratic form `P ∈ S_2`, `IsUnivariateOver V P` iff `quadDist V P = 1` and
`Module.finrank K (relLinQuot V P) = 1`. -/
theorem isUnivariateOver_quad_iff {σ K : Type*} [CommRing K] (V : GradedPair σ K)
    {P : MvPolynomial σ K} (hP : P ∈ quadForms σ K) :
    IsUnivariateOver V P ↔ quadDist V P = 1 ∧ Module.finrank K (relLinQuot V P) = 1 := by
  rw [isUnivariateOver_iff]
  refine and_congr_left fun _ ↦ ?_
  rw [isFormClose_iff, isQuadClose_iff_quadDist_eq]
  constructor
  · rintro (⟨hlin, ⟨-, h10⟩ | ⟨hnot, -⟩⟩ | ⟨-, hd⟩)
    · exfalso; omega
    · have h0 : P = 0 := by
        have hm : P ∈ linearForms σ K ⊓ quadForms σ K := ⟨hlin, hP⟩
        rwa [linearForms_inf_quadForms, Submodule.mem_bot] at hm
      subst h0
      exact (hnot V.V₁.zero_mem).elim
    · exact hd
  · intro hd
    exact Or.inr ⟨hP, hd⟩

/-- **Remark 4.12** (`clean-ideals.tex:294-298`):
If `V` is `3`-robust and `P ∈ S_2` is univariate over `V`, then there exists a representative
`z ∈ S_1 \ V_1` whose image spans `relLinQuot V P`, and for **every** such representative `z' ∈ S_1`
there exist `Q ∈ K[V] ∩ S_2`, `α : K`, and `v ∈ V_1` such that `P = Q + z' * (α • z' + v)`,
`P ∈ K[V, z']`, and `P ∈ V.ideal ↔ α = 0`. -/
theorem univariate_quad_decomp {σ K : Type*} [Field K] {r : ℕ} (hr : 3 ≤ r)
    {V : GradedPair σ K} (hrob : IsRobustSpace r V)
    {P : MvPolynomial σ K} (hP : P ∈ quadForms σ K) (huniv : IsUnivariateOver V P) :
    (∃ z : MvPolynomial σ K, ∃ hz : z ∈ linearForms σ K,
      z ∉ V.V₁ ∧ relLinQuot V P = K ∙ V.toLinearQuot hz) ∧
    ∀ {z' : MvPolynomial σ K} (hz' : z' ∈ linearForms σ K),
      relLinQuot V P = K ∙ V.toLinearQuot hz' →
      ∃ Q ∈ V.subalgebra, Q ∈ quadForms σ K ∧ ∃ α : K, ∃ v ∈ V.V₁,
        P = Q + z' * (α • z' + v) ∧
        P ∈ (V.addLinear (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact hz' :
          K ∙ z' ≤ linearForms σ K)).subalgebra ∧
        (P ∈ V.ideal ↔ α = 0) := by
  rcases (isUnivariateOver_quad_iff V hP).mp huniv with ⟨hd1, hdim1⟩
  have : Module.Finite K (relLinQuot V P) := (finrank_relLinQuot_le_eight V P).1
  have : FiniteDimensional K (relLinQuot V P) := inferInstance
  let b1 := Module.finBasisOfFinrankEq K (relLinQuot V P) hdim1
  have hb0_ne : (b1 0 : LinearQuot V) ≠ 0 :=
    fun h0 ↦ b1.ne_zero 0 (Subtype.ext h0)
  obtain ⟨⟨z₀, hz₀_lin⟩, hz₀_mk⟩ := Submodule.Quotient.mk_surjective _ (b1 0 : LinearQuot V)
  have hz₀_not : z₀ ∉ V.V₁ :=
    fun hm ↦ hb0_ne (hz₀_mk ▸ (V.toLinearQuot_eq_zero_iff hz₀_lin).mpr hm)
  have hz₀_span : relLinQuot V P = K ∙ V.toLinearQuot hz₀_lin := by
    have hsp : (⊤ : Submodule K (relLinQuot V P)) = K ∙ b1 0 := by
      rw [← b1.span_eq]
      congr 1
      ext x
      simp [eq_comm]
    apply le_antisymm
    · intro x hx
      have htop : (⟨x, hx⟩ : relLinQuot V P) ∈ (⊤ : Submodule K (relLinQuot V P)) := trivial
      rw [hsp] at htop
      rcases Submodule.mem_span_singleton.mp htop with ⟨c, hc⟩
      have hval := congr_arg Subtype.val hc
      change c • (b1 0 : LinearQuot V) = x at hval
      rw [← hz₀_mk] at hval
      exact hval ▸ Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      change Submodule.Quotient.mk ⟨z₀, hz₀_lin⟩ ∈ relLinQuot V P
      rw [hz₀_mk]
      exact (b1 0).2
  refine ⟨⟨z₀, hz₀_lin, hz₀_not, hz₀_span⟩, fun {z'} hz' hspan' ↦ ?_⟩
  have hz'_not : z' ∉ V.V₁ := by
    intro hm
    have hz0 : V.toLinearQuot hz' = 0 := (V.toLinearQuot_eq_zero_iff hz').mpr hm
    rw [hz0, Submodule.span_zero_singleton] at hspan'
    rw [hspan', finrank_bot] at hdim1
    omega
  rcases exists_quadDist_repr V hP with ⟨Q₀, hQ₀_alg, hQ₀_q, hQ₀_rk⟩
  rw [hd1] at hQ₀_rk
  have hsub_q : P - Q₀ ∈ quadForms σ K := Submodule.sub_mem _ hP hQ₀_q
  rcases (quadRank_eq_one_iff hsub_q).mp hQ₀_rk with ⟨-, a, ha, b, hb, hPQ₀_ab⟩
  have hrel := relLinSpace_of_mem_quadForms_le_one hr hrob hP (le_of_eq hd1)
    hQ₀_alg hQ₀_q (hd1.symm ▸ hQ₀_rk)
  have hquot_eq := relLinQuot_eq_map_linSpaceOld V hP hQ₀_q (by omega) hrel
  have hdec1 : IsQuadDecomp (P - Q₀) 1 (fun _ ↦ a) (fun _ ↦ b) :=
    ⟨fun _ ↦ ha, fun _ ↦ hb, by simpa using hPQ₀_ab⟩
  have hspan_ab : Submodule.span K (Set.range (fun _ : Fin 1 ↦ a) ∪
      Set.range (fun _ : Fin 1 ↦ b)) = linSpaceOld (P - Q₀) :=
    minimal_repr_span_eq_linSpaceOld_of_eq hdec1 hQ₀_rk
  have ha_old : a ∈ linSpaceOld (P - Q₀) :=
    hspan_ab ▸ Submodule.subset_span (Or.inl ⟨0, rfl⟩)
  have hb_old : b ∈ linSpaceOld (P - Q₀) :=
    hspan_ab ▸ Submodule.subset_span (Or.inr ⟨0, rfl⟩)
  have ha_mk : V.toLinearQuot ha ∈ K ∙ V.toLinearQuot hz' := by
    rw [← hspan', hquot_eq]
    exact ⟨⟨a, ha⟩, ha_old, rfl⟩
  have hb_mk : V.toLinearQuot hb ∈ K ∙ V.toLinearQuot hz' := by
    rw [← hspan', hquot_eq]
    exact ⟨⟨b, hb⟩, hb_old, rfl⟩
  rcases Submodule.mem_span_singleton.mp ha_mk with ⟨ca, hca⟩
  rcases Submodule.mem_span_singleton.mp hb_mk with ⟨cb, hcb⟩
  have hva : a - ca • z' ∈ V.V₁ := by
    apply (V.toLinearQuot_eq_zero_iff (Submodule.sub_mem _ ha (Submodule.smul_mem _ ca hz'))).mp
    change V.mkLinearQuot (⟨a, ha⟩ - ca • ⟨z', hz'⟩) = 0
    rw [map_sub, map_smul]
    exact sub_eq_zero.mpr hca.symm
  have hvb : b - cb • z' ∈ V.V₁ := by
    apply (V.toLinearQuot_eq_zero_iff (Submodule.sub_mem _ hb (Submodule.smul_mem _ cb hz'))).mp
    change V.mkLinearQuot (⟨b, hb⟩ - cb • ⟨z', hz'⟩) = 0
    rw [map_sub, map_smul]
    exact sub_eq_zero.mpr hcb.symm
  let va := a - ca • z'
  let vb := b - cb • z'
  let Q := Q₀ + va * vb
  let α := ca * cb
  let v := ca • vb + cb • va
  have hQ_alg : Q ∈ V.subalgebra :=
    Subalgebra.add_mem _ hQ₀_alg
      (V.adjoin_V₁_le_subalgebra
        (Subalgebra.mul_mem _ (Algebra.subset_adjoin hva) (Algebra.subset_adjoin hvb)))
  have hQ_q : Q ∈ quadForms σ K :=
    Submodule.add_mem _ hQ₀_q (mul_mem_quadForms (V.hV₁ hva) (V.hV₁ hvb))
  have hv_mem : v ∈ V.V₁ :=
    V.V₁.add_mem (V.V₁.smul_mem ca hvb) (V.V₁.smul_mem cb hva)
  have hP_decomp : P = Q + z' * (α • z' + v) := by
    have ha_eq : a = ca • z' + va := by dsimp only [va]; abel
    have hb_eq : b = cb • z' + vb := by dsimp only [vb]; abel
    have hP_eq : P = Q₀ + a * b := by linear_combination hPQ₀_ab
    rw [hP_eq, ha_eq, hb_eq]
    dsimp only [Q, α, v]
    simp only [Algebra.smul_def, map_mul]
    ring
  have hz'_span_le : K ∙ z' ≤ linearForms σ K := by
    rw [Submodule.span_le, Set.singleton_subset_iff]; exact hz'
  have hP_aug : P ∈ (V.addLinear hz'_span_le).subalgebra := by
    rw [hP_decomp]
    exact Subalgebra.add_mem _ (V.subalgebra_le_addLinear hz'_span_le hQ_alg)
      (Subalgebra.mul_mem _
        ((V.addLinear hz'_span_le).V₁_le_subalgebra
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z')))
        (Subalgebra.add_mem _
          (Subalgebra.smul_mem _
            ((V.addLinear hz'_span_le).V₁_le_subalgebra
              (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z'))) α)
          ((V.addLinear hz'_span_le).V₁_le_subalgebra (Submodule.mem_sup_left hv_mem))))
  refine ⟨Q, hQ_alg, hQ_q, α, v, hv_mem, hP_decomp, hP_aug, ?_⟩
  have hQ_id : Q ∈ V.ideal := mem_ideal_of_mem_subalgebra_quadForms V hQ_q hQ_alg
  have hzv_id : z' * v ∈ V.ideal :=
    Ideal.mul_mem_left _ z' (Ideal.subset_span (Submodule.mem_sup_left hv_mem))
  constructor
  · intro hP_id
    by_contra hα_ne
    have hαz2_id : α • (z' ^ 2) ∈ V.ideal := by
      have heq : α • (z' ^ 2) = P - Q - z' * v := by
        rw [hP_decomp, Algebra.smul_def, Algebra.smul_def]; ring
      rw [heq]
      exact Ideal.sub_mem _ (Ideal.sub_mem _ hP_id hQ_id) hzv_id
    have hαz2_q : α • (z' ^ 2) ∈ quadForms σ K :=
      Submodule.smul_mem _ α (sq_mem_quadForms hz')
    have hαz2_rk : quadRank (α • (z' ^ 2)) < r := by
      have h1 : quadRank (α • (z' ^ 2)) ≤ 1 := by
        refine le_trans (quadRank_smul_le α (sq_mem_quadForms hz')) ?_
        rw [sq]
        exact quadRank_mul_le_one hz' hz'
      omega
    have hαz2_V₁ := lowRank_quad_in_robust_ideal hrob hαz2_q hαz2_id hαz2_rk
    have hz2_V₁ : z' ^ 2 ∈ Ideal.span (V.V₁ : Set (MvPolynomial σ K)) := by
      have hsc := Ideal.mul_mem_left _ (algebraMap K (MvPolynomial σ K) α⁻¹) hαz2_V₁
      rwa [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hα_ne,
        map_one, one_mul] at hsc
    have hz'_V₁_id : z' ∈ Ideal.span (V.V₁ : Set (MvPolynomial σ K)) :=
      (isPrime_span_subspace_linearForms V.hV₁).mem_of_pow_mem 2 hz2_V₁
    exact hz'_not ((mem_ideal_span_subspace_iff_mem V.hV₁ hz').mp hz'_V₁_id)
  · intro hα0
    rw [hP_decomp, hα0, zero_smul, zero_add]
    exact Ideal.add_mem _ hQ_id hzv_id

end UnivariateForms

end Papers.arxiv_2203_05532

end
