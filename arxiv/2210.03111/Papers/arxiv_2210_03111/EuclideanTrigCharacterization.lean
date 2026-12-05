module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maali Alkadhem, Misha Feigin,
   "Commutativity equations and their trigonometric solutions", arXiv:2210.03111,
   https://arxiv.org/abs/2210.03111, DOI: https://doi.org/10.1098/rspa.2024.0168. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03111.EuclideanTrigLemma24

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Theorem 2.5: Characterization of Trigonometric Solutions via Euclidean V-Systems

This module formalizes **Theorem 2.5** (`\label{FF and Euclidean trig}`) of Section 2 of Maali
Alkadhem and Misha Feigin, *Commutativity equations and their trigonometric solutions*
(`arXiv:2210.03111v2`), under standard Lean axioms:

For a finite configuration $(\mathcal{A}, c)$ of nonzero vectors belonging to a full-rank lattice
with non-vanishing collinear weights $C_\delta^{\alpha_0} \neq 0$ and a positive half-system
$(\mathcal{A}_+, c_+)$, the trigonometric prepotential
$F(x) = \sum_{\alpha \in \mathcal{A}} c_\alpha f((\alpha, x))$ satisfies the commutativity
equations $F_i F_j = F_j F_i$ on `TrigAnalyticDomain` if and only if:
1. $(\mathcal{A}, c)$ is a Euclidean trigonometric $\vee$-system, and
2. $\sum_{\alpha, \beta \in \mathcal{A}_+} c_\alpha c_\beta (\alpha, \beta)
   B_{\alpha,\beta}(a,b) (\alpha \wedge \beta) = 0$ for all $a, b \in \mathbb{C}^N$.

## Main declarations

- `Papers.«arxiv-2210.03111».positiveHalfBivectorSum`: positive half-system bivector sum in
  Theorem 2.5 `(2)`.
- `Papers.«arxiv-2210.03111».positiveHalfBivectorSum_eq_zero_of_cotangentBivectorSum`: forward
  part `(2)` of Theorem 2.5.
- `Papers.«arxiv-2210.03111».satisfiesCommutativityOn_of_isEuclideanTrigVSystem`: converse of
  Theorem 2.5 (`(1) ∧ (2) →` commutativity) via Riemann removable singularities, periodicity, and
  Liouville's theorem.
- `Papers.«arxiv-2210.03111».satisfiesCommutativityOn_coordTrigPrepotential_iff`: full equivalence
  of Theorem 2.5 (`\label{FF and Euclidean trig}`).

## Source correspondence

- Theorem 2.5 `\label{FF and Euclidean trig}`
  (`main.tex:431-445`)
-/

public section

namespace Papers.arxiv_2210_03111

open Filter Topology
open scoped BigOperators Matrix

noncomputable section

/-! ### Positive Half-System Bivector Sum and Asymptotic Ray Evaluation -/

section PositiveHalfRay

/-- The positive half-system quadratic bivector sum
$\sum_{\alpha, \beta \in \mathcal{A}_+} c_\alpha c_\beta B(\alpha, \beta) B_{\alpha,\beta}(a,b)
(\alpha \wedge \beta)$ in Theorem 2.5 `(2)` (`main.tex:440-441`). -/
def positiveHalfBivectorSum {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : LinearMap.BilinForm ℂ V) (Apos : Finset V) (cpos : V → ℂ) (a b : V) : ⋀[ℂ]^2 V :=
  ∑ α ∈ Apos, ∑ β ∈ Apos,
    (cpos α * cpos β * B α β * wedgeForm B α β a b) • wedge2 α β

@[simp]
theorem positiveHalfBivectorSum_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : LinearMap.BilinForm ℂ V) (Apos : Finset V) (cpos : V → ℂ) (a b : V) :
    positiveHalfBivectorSum B Apos cpos a b =
      ∑ α ∈ Apos, ∑ β ∈ Apos,
        (cpos α * cpos β * B α β * wedgeForm B α β a b) • wedge2 α β := by
  rfl

private lemma tendsto_cotangentBivectorSum_ray {N : ℕ} {A : Finset (Fin N → ℂ)}
    (c : (Fin N → ℂ) → ℂ) (x₀ : Fin N → ℂ) {u : Fin N → ℂ}
    (hu : ∀ α ∈ A, (stdComplexBilin N α u).re ≠ 0)
    {Apos : Finset (Fin N → ℂ)} {cpos : (Fin N → ℂ) → ℂ}
    (hApos : Apos = (by classical exact A.image (orientSign (stdComplexBilin N) u)))
    (hcpos : ∀ γ ∈ Apos,
      cpos γ = (by classical exact ∑ α ∈ A with orientSign (stdComplexBilin N) u α = γ, c α))
    (φ : ⋀[ℂ]^2 (Fin N → ℂ) →ₗ[ℂ] ℂ) (a b : Fin N → ℂ) :
    Tendsto
      (fun t : ℝ ↦ φ (cotangentBivectorSum A c (x₀ + (-Complex.I * (t : ℂ)) • u) a b))
      atTop (𝓝 (-φ (positiveHalfBivectorSum (stdComplexBilin N) Apos cpos a b))) := by
  classical
  let σ : (Fin N → ℂ) → ℂ := fun α ↦ if 0 < (stdComplexBilin N α u).re then 1 else -1
  have horient : ∀ α : Fin N → ℂ, orientSign (stdComplexBilin N) u α = σ α • α := fun α ↦ by
    dsimp only [σ]
    by_cases h : 0 < (stdComplexBilin N α u).re
    · simp only [orientSign_pos h, h, ↓reduceIte, one_smul]
    · simp only [orientSign_not_pos h, h, ↓reduceIte, neg_one_smul]
  have hray_arg : ∀ (α : Fin N → ℂ) (t : ℝ),
      stdComplexBilin N α (x₀ + (-Complex.I * (t : ℂ)) • u) =
        stdComplexBilin N α x₀ - Complex.I * (t : ℂ) * stdComplexBilin N α u := fun α t ↦ by
    rw [map_add, map_smul, smul_eq_mul]; ring
  have hcot_lim : ∀ α ∈ A,
      Tendsto (fun t : ℝ ↦ Complex.cot (stdComplexBilin N α (x₀ + (-Complex.I * (t : ℂ)) • u)))
        atTop (𝓝 (Complex.I * σ α)) := fun α hα ↦ by
    simp_rw [hray_arg α]
    have hlim := tendsto_cot_sub_I_mul_atTop (z₀ := stdComplexBilin N α x₀) (hu α hα)
    have hval : (if 0 < (stdComplexBilin N α u).re then Complex.I else -Complex.I) =
        Complex.I * σ α := by
      dsimp only [σ]; split_ifs <;> ring
    rwa [hval] at hlim
  have hsum_lim : Tendsto
      (fun t : ℝ ↦ ∑ α ∈ A, ∑ β ∈ A,
        (c α * c β * stdComplexBilin N α β * wedgeForm (stdComplexBilin N) α β a b *
          φ (wedge2 α β)) *
        (Complex.cot (stdComplexBilin N α (x₀ + (-Complex.I * (t : ℂ)) • u)) *
          Complex.cot (stdComplexBilin N β (x₀ + (-Complex.I * (t : ℂ)) • u))))
      atTop
      (𝓝 (∑ α ∈ A, ∑ β ∈ A,
        (c α * c β * stdComplexBilin N α β * wedgeForm (stdComplexBilin N) α β a b *
          φ (wedge2 α β)) * ((Complex.I * σ α) * (Complex.I * σ β)))) :=
    tendsto_sum_finset A fun α hα ↦ tendsto_sum_finset A fun β hβ ↦
      tendsto_const_nhds.mul ((hcot_lim α hα).mul (hcot_lim β hβ))
  have hfun_eq : (fun t : ℝ ↦
        φ (cotangentBivectorSum A c (x₀ + (-Complex.I * (t : ℂ)) • u) a b)) =
      fun t : ℝ ↦ ∑ α ∈ A, ∑ β ∈ A,
        (c α * c β * stdComplexBilin N α β * wedgeForm (stdComplexBilin N) α β a b *
          φ (wedge2 α β)) *
        (Complex.cot (stdComplexBilin N α (x₀ + (-Complex.I * (t : ℂ)) • u)) *
          Complex.cot (stdComplexBilin N β (x₀ + (-Complex.I * (t : ℂ)) • u))) := by
    ext t
    simp only [cotangentBivectorSum_apply, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have htarget_eq :
      (∑ α ∈ A, ∑ β ∈ A,
        (c α * c β * stdComplexBilin N α β * wedgeForm (stdComplexBilin N) α β a b *
          φ (wedge2 α β)) * ((Complex.I * σ α) * (Complex.I * σ β))) =
        -φ (positiveHalfBivectorSum (stdComplexBilin N) Apos cpos a b) := by
    let f_pos : (Fin N → ℂ) → (Fin N → ℂ) → ℂ := fun γ₁ γ₂ ↦
      stdComplexBilin N γ₁ γ₂ * wedgeForm (stdComplexBilin N) γ₁ γ₂ a b * φ (wedge2 γ₁ γ₂)
    have hterm : ∀ α β : Fin N → ℂ,
        (c α * c β * stdComplexBilin N α β * wedgeForm (stdComplexBilin N) α β a b *
          φ (wedge2 α β)) * ((Complex.I * σ α) * (Complex.I * σ β)) =
        -(c α * c β * f_pos (orientSign (stdComplexBilin N) u α)
            (orientSign (stdComplexBilin N) u β)) := fun α β ↦ by
      dsimp only [f_pos]
      rw [horient α, horient β]
      simp only [wedgeForm_apply, wedge2_smul_left, wedge2_smul_right,
        map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hI : (Complex.I * σ α) * (Complex.I * σ β) = -(σ α * σ β) := by
        linear_combination (σ α * σ β) * Complex.I_sq
      rw [hI]
      dsimp only [σ]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_neg_distrib]
    congr 1
    have hmaps : ∀ α ∈ A, orientSign (stdComplexBilin N) u α ∈ Apos := fun α hα ↦ by
      rw [hApos]
      exact Finset.mem_image_of_mem _ hα
    have hfib1 :
        (∑ α ∈ A, ∑ β ∈ A,
            c α * c β * f_pos (orientSign (stdComplexBilin N) u α)
              (orientSign (stdComplexBilin N) u β)) =
          ∑ γ₁ ∈ Apos, ∑ γ₂ ∈ Apos, cpos γ₁ * cpos γ₂ * f_pos γ₁ γ₂ := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun γ₁ hγ₁ ↦ ?_
      have hc1 : cpos γ₁ = ∑ α ∈ A with orientSign (stdComplexBilin N) u α = γ₁, c α := by
        convert hcpos γ₁ hγ₁
      have dinner : ∀ α ∈ A.filter (fun x ↦ orientSign (stdComplexBilin N) u x = γ₁),
          (∑ β ∈ A, c α * c β * f_pos (orientSign (stdComplexBilin N) u α)
              (orientSign (stdComplexBilin N) u β)) =
            c α * ∑ γ₂ ∈ Apos, cpos γ₂ * f_pos γ₁ γ₂ := fun α hαf ↦ by
        have hαγ₁ := (Finset.mem_filter.mp hαf).2
        rw [hαγ₁, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ₂ hγ₂ ↦ ?_
        have hc2 : cpos γ₂ = ∑ β ∈ A with orientSign (stdComplexBilin N) u β = γ₂, c β := by
          convert hcpos γ₂ hγ₂
        rw [hc2, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β hβf ↦ ?_
        rw [(Finset.mem_filter.mp hβf).2]; ring
      rw [Finset.sum_congr rfl dinner, ← Finset.sum_mul, ← hc1]
      simp only [Finset.mul_sum, mul_assoc]
    rw [hfib1, positiveHalfBivectorSum_apply, map_sum]
    refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun γ₂ _ ↦ ?_
    dsimp only [f_pos]
    rw [map_smul, smul_eq_mul]; ring
  rwa [← hfun_eq, htarget_eq] at hsum_lim

/-- Forward part `(2)` of Theorem 2.5 (`\label{FF and Euclidean trig}`, `main.tex:440-441`): if
`cotangentBivectorSum A c` vanishes on `TrigRegDomain`, then for every positive half-system
$(\mathcal{A}_+, c_+)$, `positiveHalfBivectorSum` vanishes identically. -/
theorem positiveHalfBivectorSum_eq_zero_of_cotangentBivectorSum {N : ℕ}
    {A Apos : Finset (Fin N → ℂ)} {c cpos : (Fin N → ℂ) → ℂ}
    (hpos : IsPositiveHalfSystem (stdComplexBilin N) A c Apos cpos)
    (hcot : ∀ x ∈ TrigRegDomain (stdComplexBilin N) A, ∀ a b : Fin N → ℂ,
      cotangentBivectorSum A c x a b = 0)
    (a b : Fin N → ℂ) :
    positiveHalfBivectorSum (stdComplexBilin N) Apos cpos a b = 0 := by
  rcases (isPositiveHalfSystem_iff _ A c Apos cpos).mp hpos with ⟨u, hu, hApos, hcpos⟩
  refine eq_zero_of_forall_wedgeEvalLinear_stdBasisVec fun p q ↦ ?_
  let φ := wedgeEvalLinear (stdComplexBilin N) (stdBasisVec p) (stdBasisVec q)
  have hlim := tendsto_cotangentBivectorSum_ray c 0 hu
    (by convert hApos) (fun γ hγ ↦ by convert hcpos γ hγ) φ a b
  have hev0 :
      (fun t : ℝ ↦ φ (cotangentBivectorSum A c (0 + (-Complex.I * (t : ℂ)) • u) a b)) =ᶠ[atTop]
        fun _ ↦ 0 := by
    filter_upwards [eventually_ray_mem_trigRegDomain 0 hu] with t ht
    rw [hcot _ ht a b, map_zero]
  exact neg_eq_zero.mp (tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev0.symm))

end PositiveHalfRay

/-! ### Converse of Theorem 2.5 via Removable Singularities and Liouville's Theorem -/

section ConverseAndTheorem25

private lemma exists_int_dot_ne_zero {d : ℕ} (S : Finset (Fin d → ℤ))
    (hS : ∀ m ∈ S, m ≠ 0) :
    ∃ k : Fin d → ℤ, ∀ m ∈ S, (∑ r : Fin d, m r * k r) ≠ 0 := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert m₀ S hm₀ ih =>
    obtain ⟨k₀, hk₀⟩ := ih (fun m hm ↦ hS m (Finset.mem_insert_of_mem hm))
    obtain ⟨r₀, hr₀⟩ : ∃ r : Fin d, m₀ r ≠ 0 :=
      Function.ne_iff.mp (hS m₀ (Finset.mem_insert_self m₀ S))
    let bad : Finset ℤ :=
      insert (-(∑ r : Fin d, m₀ r * k₀ r) / m₀ r₀)
        (S.image fun m ↦ -(∑ r : Fin d, m r * k₀ r) / m r₀)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    refine ⟨fun r ↦ k₀ r + if r = r₀ then t else 0, fun m hm hsum0 ↦ ?_⟩
    have hexp : (∑ r : Fin d, m r * (k₀ r + if r = r₀ then t else 0)) =
        (∑ r : Fin d, m r * k₀ r) + m r₀ * t := by
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hexp] at hsum0
    rcases Finset.mem_insert.mp hm with rfl | hmS
    · have ht_eq : t = -(∑ r : Fin d, m r * k₀ r) / m r₀ := by
        have hmul : -(∑ r : Fin d, m r * k₀ r) = t * m r₀ := by linarith
        rw [hmul, Int.mul_ediv_cancel _ hr₀]
      exact ht (Finset.mem_insert.mpr (Or.inl ht_eq))
    · by_cases hmr₀ : m r₀ = 0
      · rw [hmr₀, zero_mul, add_zero] at hsum0
        exact hk₀ m hmS hsum0
      · have ht_eq : -(∑ r : Fin d, m r * k₀ r) / m r₀ = t := by
          have hmul : -(∑ r : Fin d, m r * k₀ r) = t * m r₀ := by linarith
          rw [hmul, Int.mul_ediv_cancel _ hmr₀]
        exact ht (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨m, hmS, ht_eq⟩)))

private lemma exists_dual_lattice_vector {N : ℕ} {A : Finset (Fin N → ℂ)}
    (h0 : ∀ α ∈ A, α ≠ 0) (hlat : BelongsToFullRankLattice A) :
    ∃ (u : Fin N → ℂ) (d : (Fin N → ℂ) → ℤ),
      ∀ α ∈ A, d α ≠ 0 ∧ stdComplexBilin N α u = (d α : ℂ) := by
  classical
  rcases (belongsToFullRankLattice_iff A).mp hlat with ⟨b, hb⟩
  let m_vec : (Fin N → ℂ) → Fin (Module.finrank ℂ (Fin N → ℂ)) → ℤ := fun α i ↦
    if hα : α ∈ A then (hb α hα i).choose else 0
  have hm_spec : ∀ α ∈ A, ∀ i, b.repr α i = (m_vec α i : ℂ) := fun α hα i ↦ by
    dsimp only [m_vec]
    simp only [hα, ↓reduceDIte]
    exact (hb α hα i).choose_spec
  have hm_ne : ∀ v ∈ A.image m_vec, v ≠ 0 := by
    intro v hv hv0
    rcases Finset.mem_image.mp hv with ⟨α, hα, rfl⟩
    apply h0 α hα
    apply b.repr.injective
    ext i
    simp [hm_spec α hα i, hv0]
  obtain ⟨k, hk⟩ := exists_int_dot_ne_zero (A.image m_vec) hm_ne
  let f : (Fin N → ℂ) →ₗ[ℂ] ℂ := ∑ i, (k i : ℂ) • b.coord i
  let u : Fin N → ℂ := fun j ↦ f (stdBasisVec j)
  have hu_apply : ∀ w : Fin N → ℂ, stdComplexBilin N w u = f w := fun w ↦ by
    conv_rhs => rw [show w = ∑ j : Fin N, w j • stdBasisVec j by ext j; simp [stdBasisVec_apply],
      map_sum]
    simp [u, stdComplexBilin_apply]
  refine ⟨u, fun α ↦ ∑ i, m_vec α i * k i, fun α hα ↦ ⟨?_, ?_⟩⟩
  · exact hk (m_vec α) (Finset.mem_image_of_mem _ hα)
  · rw [hu_apply]
    simp only [f, LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
      hm_spec α hα, smul_eq_mul, Int.cast_sum, Int.cast_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma mirror_cotangent_sum_eq_zero_of_isEuclideanTrigVSystem {N : ℕ}
    {A : Finset (Fin N → ℂ)} {c : (Fin N → ℂ) → ℂ}
    (hV : IsEuclideanTrigVSystem (stdComplexBilin N) A c)
    {α y : Fin N → ℂ} (hα : α ∈ A) (hαy : Complex.sin (stdComplexBilin N α y) = 0)
    (a b : Fin N → ℂ) :
    (by classical exact
      (∑ β ∈ A \ collinearSet A α,
        (c β * stdComplexBilin N α β * Complex.cot (stdComplexBilin N β y) *
          wedgeForm (stdComplexBilin N) α β a b) • wedge2 α β : ⋀[ℂ]^2 (Fin N → ℂ)) = 0) := by
  classical
  rcases (isEuclideanTrigVSystem_iff (stdComplexBilin N) A c).mp hV with ⟨_, hstr_zero⟩
  rcases Complex.sin_eq_zero_iff.mp hαy with ⟨k₀, hk₀⟩
  let A' := A \ collinearSet A α
  let strings := A'.image (alphaString A α)
  have hdisj : (strings : Set (Finset (Fin N → ℂ))).PairwiseDisjoint id :=
    fun Γ₁ h₁ Γ₂ h₂ hne ↦ by
      rcases Finset.mem_image.mp h₁ with ⟨β₁, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨β₂, _, rfl⟩
      exact (alphaString_eq_or_disjoint A α β₁ β₂).resolve_left hne
  have hbiU : strings.biUnion id = A' := by
    ext γ
    simp only [strings, A', id, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff,
      mem_collinearSet, not_and]
    exact ⟨fun ⟨_, ⟨_, _, rfl⟩, hm⟩ ↦ ⟨(mem_alphaString.mp hm).1,
        fun _ ↦ (mem_alphaString.mp hm).2.1⟩,
      fun ⟨hγA, hγnc⟩ ↦ ⟨alphaString A α γ, ⟨γ, ⟨hγA, hγnc⟩, rfl⟩,
        mem_alphaString.mpr ⟨hγA, hγnc hγA, InSameAlphaString.refl α γ⟩⟩⟩
  change ∑ β ∈ A', _ = 0
  rw [← hbiU, Finset.sum_biUnion hdisj]
  refine Finset.sum_eq_zero fun Γ hΓ ↦ ?_
  rcases Finset.mem_image.mp hΓ with ⟨β, hβA', rfl⟩
  rw [Finset.mem_sdiff, mem_collinearSet, not_and] at hβA'
  have hconst_prod : ∀ γ ∈ alphaString A α β,
      Complex.cot (stdComplexBilin N γ y) * wedgeForm (stdComplexBilin N) α γ a b =
        Complex.cot (stdComplexBilin N β y) * wedgeForm (stdComplexBilin N) α β a b := by
    intro γ hγ
    rcases (inSameAlphaString_iff α γ β).mp (mem_alphaString.mp hγ).2.2 with ⟨m, hsum | hdiff⟩
    · have hγeq : γ = (m : ℂ) • α - β := by
        rw [Int.cast_smul_eq_zsmul]; exact eq_sub_of_add_eq hsum
      have hyγ : stdComplexBilin N γ y = -stdComplexBilin N β y + ((m * k₀ : ℤ) : ℂ) * Real.pi := by
        rw [hγeq, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hk₀]
        push_cast; ring
      have hwf :
          wedgeForm (stdComplexBilin N) α γ a b = -wedgeForm (stdComplexBilin N) α β a b := by
        rw [hγeq]
        simp only [wedgeForm_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          smul_eq_mul]
        ring
      rw [hyγ, cot_add_int_mul_pi, cot_neg, hwf]; ring
    · have hγeq : γ = (m : ℂ) • α + β := by
        rw [Int.cast_smul_eq_zsmul]; exact sub_eq_iff_eq_add.mp hdiff
      have hyγ : stdComplexBilin N γ y = stdComplexBilin N β y + ((m * k₀ : ℤ) : ℂ) * Real.pi := by
        rw [hγeq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hk₀]
        push_cast; ring
      have hwf : wedgeForm (stdComplexBilin N) α γ a b = wedgeForm (stdComplexBilin N) α β a b := by
        rw [hγeq]
        simp only [wedgeForm_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul]
        ring
      rw [hyγ, cot_add_int_mul_pi, hwf]
  have hfactor :
      (∑ γ ∈ alphaString A α β,
        (c γ * stdComplexBilin N α γ * Complex.cot (stdComplexBilin N γ y) *
          wedgeForm (stdComplexBilin N) α γ a b) • wedge2 α γ) =
      (Complex.cot (stdComplexBilin N β y) * wedgeForm (stdComplexBilin N) α β a b) •
        ∑ γ ∈ alphaString A α β, c γ • stdComplexBilin N α γ • wedge2 α γ := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rw [smul_smul, smul_smul]
    congr 1
    linear_combination c γ * stdComplexBilin N α γ * hconst_prod γ hγ
  dsimp only [id]
  rw [hfactor, hstr_zero α hα β hβA'.1 (hβA'.2 hβA'.1), smul_zero]

private lemma cotangentBivectorSum_eq_const_of_isEuclideanTrigVSystem {N : ℕ}
    {A : Finset (Fin N → ℂ)} {c : (Fin N → ℂ) → ℂ}
    (hV : IsEuclideanTrigVSystem (stdComplexBilin N) A c)
    (hlat : BelongsToFullRankLattice A) :
    ∃ C_biv : (Fin N → ℂ) → (Fin N → ℂ) → ⋀[ℂ]^2 (Fin N → ℂ),
      ∀ x ∈ TrigRegDomain (stdComplexBilin N) A, ∀ a b : Fin N → ℂ,
        cotangentBivectorSum A c x a b = C_biv a b := by
  classical
  have h0 : ∀ α ∈ A, α ≠ 0 := ((isEuclideanTrigVSystem_iff _ A c).mp hV).1
  obtain ⟨u, d, hd⟩ := exists_dual_lattice_vector h0 hlat
  have hu_re : ∀ α ∈ A, (stdComplexBilin N α u).re ≠ 0 := fun α hα ↦ by
    rw [(hd α hα).2, Complex.intCast_re]
    exact Int.cast_ne_zero.mpr (hd α hα).1
  let Apos_u := A.image (orientSign (stdComplexBilin N) u)
  let cpos_u : (Fin N → ℂ) → ℂ :=
    fun γ ↦ ∑ α ∈ A with orientSign (stdComplexBilin N) u α = γ, c α
  refine ⟨fun a b ↦ -positiveHalfBivectorSum (stdComplexBilin N) Apos_u cpos_u a b, ?_⟩
  let crossVecs : Finset (Fin N → ℂ) :=
    (A ×ˢ A).biUnion fun p ↦
      if IsCollinear p.2 p.1 then ∅ else {d p.2 • p.1 - d p.1 • p.2}
  let A_aug : Finset (Fin N → ℂ) := A ∪ crossVecs
  have hcross_ne_zero : ∀ w ∈ A_aug, w ≠ 0 := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwA | hwC
    · exact h0 w hwA
    · rcases Finset.mem_biUnion.mp hwC with ⟨⟨α, β⟩, hpA, hp_if⟩
      rw [Finset.mem_product] at hpA
      split_ifs at hp_if with hcol
      · exact False.elim (Finset.notMem_empty w hp_if)
      · rw [Finset.mem_singleton] at hp_if
        subst hp_if
        intro hsub0
        have heq : (d α : ℂ) • β = (d β : ℂ) • α := by
          have h1 : d β • α = d α • β := sub_eq_zero.mp hsub0
          simpa [Int.cast_smul_eq_zsmul] using h1.symm
        have hdα_ne : (d α : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (hd α hpA.1).1
        have hdβ_ne : (d β : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (hd β hpA.2).1
        have hβeq : β = ((d α : ℂ)⁻¹ * (d β : ℂ)) • α := by
          calc β = (d α : ℂ)⁻¹ • ((d α : ℂ) • β) := (inv_smul_smul₀ hdα_ne β).symm
            _ = (d α : ℂ)⁻¹ • ((d β : ℂ) • α) := by rw [heq]
            _ = ((d α : ℂ)⁻¹ * (d β : ℂ)) • α := smul_smul _ _ _
        exact hcol ((isCollinear_iff β α).mpr
          ⟨_, mul_ne_zero (inv_ne_zero hdα_ne) hdβ_ne, hβeq⟩)
  -- Step 1: Prove the identity at every generic basepoint `x₀ ∈ TrigRegDomain A_aug`:
  have hgen : ∀ x₀ ∈ TrigRegDomain (stdComplexBilin N) A_aug, ∀ a b : Fin N → ℂ,
      cotangentBivectorSum A c x₀ a b =
        -positiveHalfBivectorSum (stdComplexBilin N) Apos_u cpos_u a b := by
    intro x₀ hx₀_aug a b
    suffices hdiff0 :
        cotangentBivectorSum A c x₀ a b -
          (-positiveHalfBivectorSum (stdComplexBilin N) Apos_u cpos_u a b) = 0 from
      sub_eq_zero.mp hdiff0
    refine eq_zero_of_forall_wedgeEvalLinear_stdBasisVec fun p q ↦ ?_
    rw [map_sub]
    let φ := wedgeEvalLinear (stdComplexBilin N) (stdBasisVec p) (stdBasisVec q)
    change φ (cotangentBivectorSum A c x₀ a b) -
      φ (-positiveHalfBivectorSum (stdComplexBilin N) Apos_u cpos_u a b) = 0
    let f : ℂ → ℂ := fun z ↦ φ (cotangentBivectorSum A c (x₀ + z • u) a b)
    let P : Set ℂ := {z : ℂ | ∃ α ∈ A, Complex.sin (stdComplexBilin N α (x₀ + z • u)) = 0}
    have hline_arg : ∀ α ∈ A, ∀ z : ℂ,
        stdComplexBilin N α (x₀ + z • u) = stdComplexBilin N α x₀ + z * (d α : ℂ) :=
      fun α hα z ↦ by rw [map_add, map_smul, (hd α hα).2, smul_eq_mul]
    have h0_not_P : (0 : ℂ) ∉ P := by
      rintro ⟨α, hα, hs0⟩
      rw [zero_smul, add_zero] at hs0
      exact mem_trigRegDomain.mp hx₀_aug α (Finset.mem_union_left _ hα) hs0
    have hPc_open : IsOpen Pᶜ := by
      have heq : Pᶜ =
          ⋂ α ∈ A, {z : ℂ | Complex.sin (stdComplexBilin N α x₀ + z * (d α : ℂ)) ≠ 0} := by
        ext z
        simp only [P, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iInter, not_exists, not_and]
        exact forall₂_congr fun α hα ↦ by rw [hline_arg α hα]
      rw [heq]
      exact A.finite_toSet.isOpen_biInter fun α _ ↦
        isOpen_compl_singleton.preimage (by fun_prop)
    have hP_isol : ∀ z₀ : ℂ, ∀ᶠ z : ℂ in 𝓝[≠] z₀, z ∉ P := fun z₀ ↦ by
      have hall : ∀ α ∈ A, ∀ᶠ z : ℂ in 𝓝[≠] z₀,
          Complex.sin (stdComplexBilin N α (x₀ + z • u)) ≠ 0 := by
        intro α hα
        by_cases hs₀ : Complex.sin (stdComplexBilin N α (x₀ + z₀ • u)) = 0
        · rcases Complex.sin_eq_zero_iff.mp hs₀ with ⟨k₀, hk₀⟩
          have hdα_ne : (d α : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (hd α hα).1
          have hr_pos : 0 < Real.pi / ‖(d α : ℂ)‖ :=
            div_pos Real.pi_pos (norm_pos_iff.mpr hdα_ne)
          filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ hr_pos),
            self_mem_nhdsWithin] with z hball hz_ne hsz
          have harg_diff : stdComplexBilin N α (x₀ + z • u) =
              (k₀ : ℂ) * Real.pi + (z - z₀) * (d α : ℂ) := by
            linear_combination hline_arg α hα z - hline_arg α hα z₀ + hk₀
          rw [harg_diff] at hsz
          rcases Complex.sin_eq_zero_iff.mp hsz with ⟨n, hn⟩
          have hzeq : (z - z₀) * (d α : ℂ) = ((n - k₀ : ℤ) : ℂ) * Real.pi := by
            push_cast; linear_combination hn
          have hnk_ne : n - k₀ ≠ 0 := by
            intro h00
            rw [h00, Int.cast_zero, zero_mul] at hzeq
            exact mul_ne_zero (sub_ne_zero.mpr hz_ne) hdα_ne hzeq
          have hge1 : (1 : ℝ) ≤ ‖((n - k₀ : ℤ) : ℂ)‖ := by
            rw [Complex.norm_intCast]
            exact_mod_cast Int.one_le_abs hnk_ne
          have hnorm_eq := congrArg norm hzeq
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le] at hnorm_eq
          have hball_norm : ‖z - z₀‖ < Real.pi / ‖(d α : ℂ)‖ := by
            simpa only [Metric.mem_ball, dist_eq_norm] using hball
          have hlt_prod : ‖z - z₀‖ * ‖(d α : ℂ)‖ < Real.pi :=
            (lt_div_iff₀ (norm_pos_iff.mpr hdα_ne)).mp hball_norm
          have hge_prod : Real.pi ≤ ‖((n - k₀ : ℤ) : ℂ)‖ * Real.pi :=
            le_mul_of_one_le_left Real.pi_pos.le hge1
          linarith
        · have hc : Continuous (fun z : ℂ ↦ Complex.sin (stdComplexBilin N α (x₀ + z • u))) := by
            simp_rw [hline_arg α hα]; fun_prop
          exact nhdsWithin_le_nhds (hc.continuousAt.eventually_ne hs₀)
      filter_upwards [(Filter.eventually_all_finset A).mpr hall] with z hz ⟨α, hα, hs⟩
      exact hz α hα hs
    have hf_diffOn : DifferentiableOn ℂ f Pᶜ := by
      intro z hz
      have hcot_diff : ∀ α ∈ A,
          DifferentiableAt ℂ (fun w : ℂ ↦ Complex.cot (stdComplexBilin N α (x₀ + w • u))) z := by
        intro α hα
        have hlin_d : DifferentiableAt ℂ (fun w : ℂ ↦ stdComplexBilin N α (x₀ + w • u)) z := by
          simp_rw [hline_arg α hα]; fun_prop
        have hsin_ne : Complex.sin (stdComplexBilin N α (x₀ + z • u)) ≠ 0 :=
          fun hs0 ↦ hz ⟨α, hα, hs0⟩
        have hfn : (fun w : ℂ ↦ Complex.cot (stdComplexBilin N α (x₀ + w • u))) =
            fun w ↦ Complex.cos (stdComplexBilin N α (x₀ + w • u)) /
              Complex.sin (stdComplexBilin N α (x₀ + w • u)) :=
          funext fun _ ↦ Complex.cot_eq_cos_div_sin _
        rw [hfn]
        exact (Complex.differentiable_cos.differentiableAt.comp z hlin_d).div
          (Complex.differentiable_sin.differentiableAt.comp z hlin_d) hsin_ne
      have hf_sum : f = fun w : ℂ ↦ ∑ α ∈ A, ∑ β ∈ A,
          (c α * c β * stdComplexBilin N α β * wedgeForm (stdComplexBilin N) α β a b *
            φ (wedge2 α β)) *
          (Complex.cot (stdComplexBilin N α (x₀ + w • u)) *
            Complex.cot (stdComplexBilin N β (x₀ + w • u))) := by
        ext w
        simp only [f, cotangentBivectorSum_apply, map_sum, map_smul, smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hf_sum]
      exact (DifferentiableAt.fun_sum fun α hα ↦ DifferentiableAt.fun_sum fun β hβ ↦
        ((hcot_diff α hα).mul (hcot_diff β hβ)).const_mul _).differentiableWithinAt
    have hres_zero : ∀ z₀ : ℂ, Tendsto (fun z : ℂ ↦ (z - z₀) * f z) (𝓝[≠] z₀) (𝓝 0) := by
      intro z₀
      by_cases hz₀P : z₀ ∈ P
      · rcases hz₀P with ⟨α₀, hα₀, hsin_α₀⟩
        let y₀ := x₀ + z₀ • u
        have hsin_y₀ : Complex.sin (stdComplexBilin N α₀ y₀) = 0 := hsin_α₀
        have hβ_y₀_ne : ∀ β ∈ A, ¬IsCollinear β α₀ →
            Complex.sin (stdComplexBilin N β y₀) ≠ 0 := by
          intro β hβ hncol hsβ
          rcases Complex.sin_eq_zero_iff.mp hsin_y₀ with ⟨k₁, hk₁⟩
          rcases Complex.sin_eq_zero_iff.mp hsβ with ⟨k₂, hk₂⟩
          let w_cr := d β • α₀ - d α₀ • β
          have hw_mem : w_cr ∈ A_aug := Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨(α₀, β), Finset.mem_product.mpr ⟨hα₀, hβ⟩,
              by simp only [hncol, ↓reduceIte, Finset.mem_singleton]; rfl⟩)
          have hw_val : stdComplexBilin N w_cr x₀ =
              ((d β * k₁ - d α₀ * k₂ : ℤ) : ℂ) * Real.pi := by
            have hw_cr_c : w_cr = (d β : ℂ) • α₀ - (d α₀ : ℂ) • β := by
              simp only [w_cr, Int.cast_smul_eq_zsmul]
            have hy₀_w : stdComplexBilin N w_cr y₀ = stdComplexBilin N w_cr x₀ := by
              rw [hw_cr_c]
              simp only [y₀, map_add, map_sub, map_smul, LinearMap.sub_apply,
                LinearMap.smul_apply, (hd α₀ hα₀).2, (hd β hβ).2, smul_eq_mul]
              ring
            rw [← hy₀_w, hw_cr_c]
            simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
              hk₁, hk₂, smul_eq_mul]
            push_cast; ring
          exact mem_trigRegDomain.mp hx₀_aug w_cr hw_mem
            (by rw [hw_val]; exact Complex.sin_int_mul_pi _)
        suffices hε_lim : Tendsto (fun ε : ℂ ↦ ε * f (z₀ + ε)) (𝓝[≠] 0) (𝓝 0) by
          have hc_sub : Continuous (fun z : ℂ ↦ z - z₀) := by fun_prop
          have hshift : Tendsto (fun z : ℂ ↦ z - z₀) (𝓝[≠] z₀) (𝓝[≠] 0) :=
            tendsto_nhdsWithin_iff.mpr
              ⟨tendsto_nhdsWithin_of_tendsto_nhds
                (by simpa using hc_sub.continuousAt.tendsto (x := z₀)),
                eventually_nhdsWithin_of_forall fun z hz ↦ sub_ne_zero.mpr hz⟩
          refine (hε_lim.comp hshift).congr fun z ↦ ?_
          dsimp only [Function.comp_apply]
          rw [add_sub_cancel]
        let δAll := collinearSet A α₀
        let δ := δAll.filter fun γ ↦ Complex.sin (stdComplexBilin N γ y₀) = 0
        let R := A \ δ
        have hδ_sub_col : δ ⊆ δAll := Finset.filter_subset _ _
        have hδ_sub_A : δ ⊆ A := fun γ hγ ↦ (mem_collinearSet.mp (hδ_sub_col hγ)).1
        have hR_sin : ∀ β ∈ R, Complex.sin (stdComplexBilin N β y₀) ≠ 0 := fun β hβ ↦ by
          rw [Finset.mem_sdiff] at hβ
          by_cases hcol : IsCollinear β α₀
          · intro hs0
            exact hβ.2 (Finset.mem_filter.mpr ⟨mem_collinearSet.mpr ⟨hβ.1, hcol⟩, hs0⟩)
          · exact hβ_y₀_ne β hβ.1 hcol
        have hy_eps : ∀ ε : ℂ, x₀ + (z₀ + ε) • u = y₀ + ε • u := fun ε ↦ by
          dsimp only [y₀]; rw [add_smul, add_assoc]
        have hR_cot_cont : ∀ β ∈ R,
            Tendsto (fun ε : ℂ ↦ Complex.cot (stdComplexBilin N β (y₀ + ε • u)))
              (𝓝[≠] 0) (𝓝 (Complex.cot (stdComplexBilin N β y₀))) := fun β hβ ↦ by
          have hlin : ∀ ε : ℂ, stdComplexBilin N β (y₀ + ε • u) =
              stdComplexBilin N β y₀ + ε * stdComplexBilin N β u := fun ε ↦ by
            simp [map_add, map_smul]
          have hc : ContinuousAt (fun ε : ℂ ↦
              Complex.cos (stdComplexBilin N β (y₀ + ε • u)) /
                Complex.sin (stdComplexBilin N β (y₀ + ε • u))) 0 := by
            simp_rw [hlin]
            exact (Complex.continuous_cos.comp (by fun_prop)).continuousAt.div
              (Complex.continuous_sin.comp (by fun_prop)).continuousAt
              (by simpa using hR_sin β hβ)
          simpa [Complex.cot_eq_cos_div_sin] using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
        let term : (Fin N → ℂ) → (Fin N → ℂ) → ℂ → ℂ := fun γ β ε ↦
          ε * (c γ * c β * stdComplexBilin N γ β *
            Complex.cot (stdComplexBilin N γ (y₀ + ε • u)) *
            Complex.cot (stdComplexBilin N β (y₀ + ε • u)) *
            wedgeForm (stdComplexBilin N) γ β a b * φ (wedge2 γ β))
        have hδδ_lim : ∀ γ₁ ∈ δ, ∀ γ₂ ∈ δ, Tendsto (term γ₁ γ₂) (𝓝[≠] 0) (𝓝 0) :=
          fun γ₁ hγ₁ γ₂ hγ₂ ↦ by
            have hw0 : wedge2 γ₁ γ₂ = 0 := wedge2_eq_zero_of_isCollinear
              ((mem_collinearSet.mp (hδ_sub_col hγ₁)).2.trans
                (mem_collinearSet.mp (hδ_sub_col hγ₂)).2.symm)
            have hfn : term γ₁ γ₂ = fun _ ↦ 0 := by ext ε; simp [term, hw0]
            rw [hfn]
            exact tendsto_const_nhds
        have hRR_lim : ∀ β₁ ∈ R, ∀ β₂ ∈ R, Tendsto (term β₁ β₂) (𝓝[≠] 0) (𝓝 0) :=
          fun β₁ hβ₁ β₂ hβ₂ ↦ by
            have hε0 : Tendsto (fun ε : ℂ ↦ ε) (𝓝[≠] 0) (𝓝 0) :=
              tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt.tendsto
            have hp : Tendsto (fun ε : ℂ ↦ ε *
                (((c β₁ * c β₂ * stdComplexBilin N β₁ β₂) *
                    Complex.cot (stdComplexBilin N β₁ (y₀ + ε • u)) *
                    Complex.cot (stdComplexBilin N β₂ (y₀ + ε • u))) *
                  (wedgeForm (stdComplexBilin N) β₁ β₂ a b * φ (wedge2 β₁ β₂))))
                (𝓝[≠] 0)
                (𝓝 (0 * (((c β₁ * c β₂ * stdComplexBilin N β₁ β₂) *
                    Complex.cot (stdComplexBilin N β₁ y₀) *
                    Complex.cot (stdComplexBilin N β₂ y₀)) *
                  (wedgeForm (stdComplexBilin N) β₁ β₂ a b * φ (wedge2 β₁ β₂))))) :=
              hε0.mul
                (((tendsto_const_nhds.mul (hR_cot_cont β₁ hβ₁)).mul (hR_cot_cont β₂ hβ₂)).mul
                  tendsto_const_nhds)
            rw [zero_mul] at hp
            exact hp.congr fun ε ↦ by dsimp only [term]; ring
        have hδR_lim : ∀ γ ∈ δ, ∀ β ∈ R,
            Tendsto (term γ β) (𝓝[≠] 0)
              (𝓝 (((d α₀ : ℂ)⁻¹ * (c γ * (collinearRatio α₀ γ) ^ 2)) *
                (c β * stdComplexBilin N α₀ β * Complex.cot (stdComplexBilin N β y₀) *
                  wedgeForm (stdComplexBilin N) α₀ β a b * φ (wedge2 α₀ β)))) := by
          intro γ hγ β hβ
          rcases (isCollinear_iff γ α₀).mp (mem_collinearSet.mp (hδ_sub_col hγ)).2 with
            ⟨k, hk0, hγeq⟩
          rcases Complex.sin_eq_zero_iff.mp (Finset.mem_filter.mp hγ).2 with ⟨m, hm⟩
          have hdα_ne : (d α₀ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (hd α₀ hα₀).1
          have hkr := collinearRatio_spec (h0 α₀ hα₀) hγeq
          have hcot_γ : ∀ ε : ℂ, Complex.cot (stdComplexBilin N γ (y₀ + ε • u)) =
              Complex.cot ((k * (d α₀ : ℂ)) * ε) := fun ε ↦ by
            have hlin : stdComplexBilin N γ (y₀ + ε • u) =
                (k * (d α₀ : ℂ)) * ε + (m : ℂ) * Real.pi := by
              rw [map_add, map_smul, hm, hγeq, map_smul, LinearMap.smul_apply,
                (hd α₀ hα₀).2, smul_eq_mul, smul_eq_mul]
              ring
            rw [hlin]
            exact cot_add_int_mul_pi _ m
          have hmcot : Tendsto (fun ε : ℂ ↦ ε * Complex.cot (stdComplexBilin N γ (y₀ + ε • u)))
              (𝓝[≠] 0) (𝓝 (k * (d α₀ : ℂ))⁻¹) := by
            simp_rw [hcot_γ]
            exact tendsto_mul_cot_nhdsNE_zero (mul_ne_zero hk0 hdα_ne)
          have hp := (hmcot.mul (hR_cot_cont β hβ)).mul
            (tendsto_const_nhds (x := c γ * c β * stdComplexBilin N γ β *
              wedgeForm (stdComplexBilin N) γ β a b * φ (wedge2 γ β)))
          have hval : (k * (d α₀ : ℂ))⁻¹ * Complex.cot (stdComplexBilin N β y₀) *
              (c γ * c β * stdComplexBilin N γ β *
                wedgeForm (stdComplexBilin N) γ β a b * φ (wedge2 γ β)) =
              ((d α₀ : ℂ)⁻¹ * (c γ * (collinearRatio α₀ γ) ^ 2)) *
                (c β * stdComplexBilin N α₀ β * Complex.cot (stdComplexBilin N β y₀) *
                  wedgeForm (stdComplexBilin N) α₀ β a b * φ (wedge2 α₀ β)) := by
            rw [hkr, hγeq]
            simp only [wedgeForm_apply, wedge2_smul_left,
              map_smul, LinearMap.smul_apply, smul_eq_mul]
            field_simp [hk0, hdα_ne]
          rw [hval] at hp
          exact hp.congr fun ε ↦ by dsimp only [term]; ring
        have hRδ_lim : ∀ β ∈ R, ∀ γ ∈ δ,
            Tendsto (term β γ) (𝓝[≠] 0)
              (𝓝 (((d α₀ : ℂ)⁻¹ * (c γ * (collinearRatio α₀ γ) ^ 2)) *
                (c β * stdComplexBilin N α₀ β * Complex.cot (stdComplexBilin N β y₀) *
                  wedgeForm (stdComplexBilin N) α₀ β a b * φ (wedge2 α₀ β)))) := fun β hβ γ hγ ↦ by
          refine (hδR_lim γ hγ β hβ).congr fun ε ↦ ?_
          dsimp only [term]
          rw [(stdComplexBilin_isSymm N).eq β γ, wedgeForm_swap_left, wedge2_swap, map_neg]
          ring
        have hSR0 : (∑ β ∈ R, c β * stdComplexBilin N α₀ β *
            Complex.cot (stdComplexBilin N β y₀) *
            wedgeForm (stdComplexBilin N) α₀ β a b * φ (wedge2 α₀ β)) = 0 := by
          have hR_split : R = (δAll \ δ) ∪ (A \ δAll) := by
            ext β
            simp only [R, δAll, δ, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
              mem_collinearSet]
            tauto
          have hR_disj : Disjoint (δAll \ δ) (A \ δAll) :=
            Finset.disjoint_left.mpr fun β h1 h2 ↦
              (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
          rw [hR_split, Finset.sum_union hR_disj,
            Finset.sum_eq_zero (s := δAll \ δ) (fun β hβ ↦ by
              rw [wedge2_eq_zero_of_isCollinear
                (mem_collinearSet.mp (Finset.mem_sdiff.mp hβ).1).2.symm, map_zero, mul_zero]),
            zero_add]
          have hm := mirror_cotangent_sum_eq_zero_of_isEuclideanTrigVSystem hV hα₀ hsin_α₀ a b
          have hφm : φ (∑ β ∈ A \ δAll,
              (c β * stdComplexBilin N α₀ β * Complex.cot (stdComplexBilin N β y₀) *
                wedgeForm (stdComplexBilin N) α₀ β a b) • wedge2 α₀ β) = 0 := by
            rw [hm, map_zero]
          rw [map_sum] at hφm
          simpa only [map_smul, smul_eq_mul] using hφm
        have hunion : δ ∪ R = A := Finset.union_sdiff_of_subset hδ_sub_A
        have hdisj : Disjoint δ R := Finset.disjoint_sdiff
        have hsplit : ∀ ε : ℂ, ε * f (z₀ + ε) =
            (∑ γ₁ ∈ δ, ∑ γ₂ ∈ δ, term γ₁ γ₂ ε) +
            (∑ γ₁ ∈ δ, ∑ β ∈ R, term γ₁ β ε) +
            (∑ β ∈ R, ∑ γ₂ ∈ δ, term β γ₂ ε) +
            (∑ β₁ ∈ R, ∑ β₂ ∈ R, term β₁ β₂ ε) := fun ε ↦ by
          dsimp only [f]
          rw [hy_eps ε, cotangentBivectorSum_apply, map_sum, Finset.mul_sum,
            ← hunion, Finset.sum_union hdisj]
          have hexp_inner : ∀ γ₁ : Fin N → ℂ,
              ε * φ (∑ γ₂ ∈ δ ∪ R,
                (c γ₁ * c γ₂ * stdComplexBilin N γ₁ γ₂ *
                  Complex.cot (stdComplexBilin N γ₁ (y₀ + ε • u)) *
                  Complex.cot (stdComplexBilin N γ₂ (y₀ + ε • u)) *
                  wedgeForm (stdComplexBilin N) γ₁ γ₂ a b) • wedge2 γ₁ γ₂) =
              (∑ γ₂ ∈ δ, term γ₁ γ₂ ε) + (∑ γ₂ ∈ R, term γ₁ γ₂ ε) := fun γ₁ ↦ by
            rw [Finset.sum_union hdisj, map_add, mul_add, map_sum, map_sum,
              Finset.mul_sum, Finset.mul_sum]
            have hs1 : (∑ γ₂ ∈ δ, ε * φ ((c γ₁ * c γ₂ * stdComplexBilin N γ₁ γ₂ *
                Complex.cot (stdComplexBilin N γ₁ (y₀ + ε • u)) *
                Complex.cot (stdComplexBilin N γ₂ (y₀ + ε • u)) *
                wedgeForm (stdComplexBilin N) γ₁ γ₂ a b) • wedge2 γ₁ γ₂)) =
                ∑ γ₂ ∈ δ, term γ₁ γ₂ ε :=
              Finset.sum_congr rfl fun γ₂ _ ↦ by rw [map_smul, smul_eq_mul]
            have hs2 : (∑ γ₂ ∈ R, ε * φ ((c γ₁ * c γ₂ * stdComplexBilin N γ₁ γ₂ *
                Complex.cot (stdComplexBilin N γ₁ (y₀ + ε • u)) *
                Complex.cot (stdComplexBilin N γ₂ (y₀ + ε • u)) *
                wedgeForm (stdComplexBilin N) γ₁ γ₂ a b) • wedge2 γ₁ γ₂)) =
                ∑ γ₂ ∈ R, term γ₁ γ₂ ε :=
              Finset.sum_congr rfl fun γ₂ _ ↦ by rw [map_smul, smul_eq_mul]
            rw [hs1, hs2]
          simp_rw [hexp_inner, Finset.sum_add_distrib]
          ring
        simp_rw [hsplit]
        have hl1 : Tendsto (fun ε : ℂ ↦ ∑ γ₁ ∈ δ, ∑ γ₂ ∈ δ, term γ₁ γ₂ ε) (𝓝[≠] 0) (𝓝 0) := by
          simpa using tendsto_sum_finset δ fun γ₁ h₁ ↦ tendsto_sum_finset δ fun γ₂ h₂ ↦
            hδδ_lim γ₁ h₁ γ₂ h₂
        have hl4 : Tendsto (fun ε : ℂ ↦ ∑ β₁ ∈ R, ∑ β₂ ∈ R, term β₁ β₂ ε) (𝓝[≠] 0) (𝓝 0) := by
          simpa using tendsto_sum_finset R fun β₁ h₁ ↦ tendsto_sum_finset R fun β₂ h₂ ↦
            hRR_lim β₁ h₁ β₂ h₂
        have hl2 : Tendsto (fun ε : ℂ ↦ ∑ γ₁ ∈ δ, ∑ β ∈ R, term γ₁ β ε) (𝓝[≠] 0) (𝓝 0) := by
          have hp := tendsto_sum_finset δ fun γ hγ ↦ tendsto_sum_finset R fun β hβ ↦
            hδR_lim γ hγ β hβ
          have hv : (∑ γ ∈ δ, ∑ β ∈ R, ((d α₀ : ℂ)⁻¹ * (c γ * (collinearRatio α₀ γ) ^ 2)) *
              (c β * stdComplexBilin N α₀ β * Complex.cot (stdComplexBilin N β y₀) *
                wedgeForm (stdComplexBilin N) α₀ β a b * φ (wedge2 α₀ β))) = 0 := by
            refine Finset.sum_eq_zero fun γ _ ↦ ?_
            rw [← Finset.mul_sum, hSR0, mul_zero]
          rwa [hv] at hp
        have hl3 : Tendsto (fun ε : ℂ ↦ ∑ β ∈ R, ∑ γ₂ ∈ δ, term β γ₂ ε) (𝓝[≠] 0) (𝓝 0) := by
          have hp := tendsto_sum_finset R fun β hβ ↦ tendsto_sum_finset δ fun γ hγ ↦
            hRδ_lim β hβ γ hγ
          have hv : (∑ β ∈ R, ∑ γ ∈ δ, ((d α₀ : ℂ)⁻¹ * (c γ * (collinearRatio α₀ γ) ^ 2)) *
              (c β * stdComplexBilin N α₀ β * Complex.cot (stdComplexBilin N β y₀) *
                wedgeForm (stdComplexBilin N) α₀ β a b * φ (wedge2 α₀ β))) = 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun γ _ ↦ ?_
            rw [← Finset.mul_sum, hSR0, mul_zero]
          rwa [hv] at hp
        simpa using ((hl1.add hl2).add hl3).add hl4
      · have hc : ContinuousAt f z₀ :=
          (hf_diffOn.differentiableAt (hPc_open.mem_nhds hz₀P)).continuousAt
        have hc_sub : Continuous (fun z : ℂ ↦ z - z₀) := by fun_prop
        have h1 : Tendsto (fun z : ℂ ↦ (z - z₀) * f z) (𝓝 z₀) (𝓝 ((z₀ - z₀) * f z₀)) :=
          (hc_sub.continuousAt.tendsto (x := z₀)).mul hc.tendsto
        rw [sub_self, zero_mul] at h1
        exact tendsto_nhdsWithin_of_tendsto_nhds h1
    let f_ext : ℂ → ℂ := fun z ↦ limUnder (𝓝[≠] z) f
    have hf_eq_on_Pc : ∀ z ∈ Pᶜ, f_ext z = f z := fun z hz ↦ by
      have hc : ContinuousAt f z :=
        (hf_diffOn.differentiableAt (hPc_open.mem_nhds hz)).continuousAt
      exact (tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto).limUnder_eq
    have hf_ext_entire : Differentiable ℂ f_ext := by
      intro z₀
      have hisol := hP_isol z₀
      rw [eventually_nhdsWithin_iff] at hisol
      let U : Set ℂ := {z : ℂ | z ≠ z₀ → z ∈ Pᶜ}
      have hU_nhds : U ∈ 𝓝 z₀ := hisol
      have hdiff_punct : DifferentiableOn ℂ f (U \ {z₀}) :=
        hf_diffOn.mono fun z hz ↦ hz.1 hz.2
      have ho : (fun z : ℂ ↦ f z - f z₀) =o[𝓝[≠] z₀] fun z ↦ (z - z₀)⁻¹ := by
        rw [Asymptotics.isLittleO_iff_tendsto']
        · have hc_sub : Continuous (fun z : ℂ ↦ z - z₀) := by fun_prop
          have hsub0 : Tendsto (fun z : ℂ ↦ (z - z₀) * f z₀) (𝓝[≠] z₀) (𝓝 0) := by
            have h00 := (hc_sub.continuousAt.tendsto (x := z₀)).mul
              (tendsto_const_nhds (x := f z₀))
            rw [sub_self, zero_mul] at h00
            exact tendsto_nhdsWithin_of_tendsto_nhds h00
          have hsub : Tendsto (fun z : ℂ ↦ (z - z₀) * f z - (z - z₀) * f z₀)
              (𝓝[≠] z₀) (𝓝 (0 - 0)) :=
            (hres_zero z₀).sub hsub0
          rw [sub_zero] at hsub
          refine hsub.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z hz
          have hz' : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
          field_simp [hz']
        · filter_upwards [self_mem_nhdsWithin] with z hz hinv0
          exact (inv_ne_zero (sub_ne_zero.mpr hz) hinv0).elim
      have hrem := Complex.differentiableOn_update_limUnder_of_isLittleO hU_nhds hdiff_punct ho
      have hupd_eq : Set.EqOn (Function.update f z₀ (limUnder (𝓝[≠] z₀) f)) f_ext U := by
        intro z hzU
        by_cases hzz₀ : z = z₀
        · subst hzz₀; simp [f_ext]
        · rw [Function.update_of_ne hzz₀, hf_eq_on_Pc z (hzU hzz₀)]
      exact ((hrem.congr hupd_eq.symm).differentiableAt hU_nhds)
    have hf_per_int : ∀ (n : ℤ) (z : ℂ), f (z + (n : ℂ) * Real.pi) = f z := fun n z ↦ by
      dsimp only [f]
      congr 1
      rw [cotangentBivectorSum_apply, cotangentBivectorSum_apply]
      refine Finset.sum_congr rfl fun α hα ↦ Finset.sum_congr rfl fun β hβ ↦ ?_
      have h1 : Complex.cot (stdComplexBilin N α (x₀ + (z + (n : ℂ) * Real.pi) • u)) =
          Complex.cot (stdComplexBilin N α (x₀ + z • u)) := by
        rw [hline_arg α hα, hline_arg α hα,
          show stdComplexBilin N α x₀ + (z + (n : ℂ) * Real.pi) * (d α : ℂ) =
            (stdComplexBilin N α x₀ + z * (d α : ℂ)) + ((n * d α : ℤ) : ℂ) * Real.pi by
            push_cast; ring]
        exact cot_add_int_mul_pi _ (n * d α)
      have h2 : Complex.cot (stdComplexBilin N β (x₀ + (z + (n : ℂ) * Real.pi) • u)) =
          Complex.cot (stdComplexBilin N β (x₀ + z • u)) := by
        rw [hline_arg β hβ, hline_arg β hβ,
          show stdComplexBilin N β x₀ + (z + (n : ℂ) * Real.pi) * (d β : ℂ) =
            (stdComplexBilin N β x₀ + z * (d β : ℂ)) + ((n * d β : ℤ) : ℂ) * Real.pi by
            push_cast; ring]
        exact cot_add_int_mul_pi _ (n * d β)
      rw [h1, h2]
    have hf_ext_per : ∀ (n : ℤ) (z : ℂ), f_ext (z + (n : ℂ) * Real.pi) = f_ext z := by
      intro n z
      have hlim_z : Tendsto f (𝓝[≠] z) (𝓝 (f_ext z)) :=
        (hf_ext_entire z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          |>.congr' (by
            filter_upwards [hP_isol z] with w hw
            exact hf_eq_on_Pc w hw)
      have hc_sub : Continuous (fun w : ℂ ↦ w - (n : ℂ) * Real.pi) := by fun_prop
      have hshift : Tendsto (fun w : ℂ ↦ w - (n : ℂ) * Real.pi)
          (𝓝[≠] (z + (n : ℂ) * Real.pi)) (𝓝[≠] z) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨tendsto_nhdsWithin_of_tendsto_nhds
            (by simpa using hc_sub.continuousAt.tendsto (x := z + (n : ℂ) * Real.pi)),
            eventually_nhdsWithin_of_forall fun w (hw : w ≠ z + (n : ℂ) * Real.pi) hsub ↦
              hw (by linear_combination Set.mem_singleton_iff.mp hsub)⟩
      have hlim_shift : Tendsto f (𝓝[≠] (z + (n : ℂ) * Real.pi)) (𝓝 (f_ext z)) :=
        (hlim_z.comp hshift).congr fun w ↦ by
          dsimp only [Function.comp_apply]
          have hw_eq := hf_per_int n (w - (n : ℂ) * Real.pi)
          simpa using hw_eq.symm
      exact hlim_shift.limUnder_eq
    let M₀ : ℝ := 1 + ∑ α ∈ A, |(stdComplexBilin N α x₀).im|
    have hM₀_pos : 0 < M₀ := by
      dsimp only [M₀]
      have hnn : 0 ≤ ∑ α ∈ A, |(stdComplexBilin N α x₀).im| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    let C_tail : ℝ := ∑ α ∈ A, ∑ β ∈ A,
      ‖c α * c β * stdComplexBilin N α β * wedgeForm (stdComplexBilin N) α β a b *
        φ (wedge2 α β)‖ * 9
    have htail_bound : ∀ z : ℂ, M₀ ≤ |z.im| → z ∈ Pᶜ ∧ ‖f_ext z‖ ≤ C_tail := by
      intro z hz
      have him_ge_one : ∀ α ∈ A, 1 ≤ |(stdComplexBilin N α (x₀ + z • u)).im| := by
        intro α hα
        have him_eq : (stdComplexBilin N α (x₀ + z • u)).im =
            (stdComplexBilin N α x₀).im + z.im * (d α : ℝ) := by
          rw [hline_arg α hα]; simp
        have hd_ge1 : (1 : ℝ) ≤ |(d α : ℝ)| := by
          exact_mod_cast Int.one_le_abs (hd α hα).1
        have hprod_ge : |z.im| ≤ |z.im * (d α : ℝ)| := by
          rw [abs_mul]
          exact le_mul_of_one_le_right (abs_nonneg _) hd_ge1
        have hle_sum : |(stdComplexBilin N α x₀).im| ≤
            ∑ γ ∈ A, |(stdComplexBilin N γ x₀).im| :=
          Finset.single_le_sum (f := fun γ ↦ |(stdComplexBilin N γ x₀).im|)
            (fun _ _ ↦ abs_nonneg _) hα
        have htri := abs_sub_abs_le_abs_sub (z.im * (d α : ℝ)) (-(stdComplexBilin N α x₀).im)
        rw [sub_neg_eq_add, add_comm, abs_neg] at htri
        rw [him_eq]
        dsimp only [M₀] at hz
        linarith
      have hzPc : z ∈ Pᶜ := fun ⟨α, hα, hs0⟩ ↦
        sin_ne_zero_of_im_ne_zero
          (fun him0 ↦ by
            have h1 := him_ge_one α hα
            rw [him0, abs_zero] at h1
            norm_num at h1) hs0
      refine ⟨hzPc, ?_⟩
      rw [hf_eq_on_Pc z hzPc]
      have hf_eq : f z = ∑ α ∈ A, ∑ β ∈ A,
          (c α * c β * stdComplexBilin N α β * wedgeForm (stdComplexBilin N) α β a b *
            φ (wedge2 α β)) *
          (Complex.cot (stdComplexBilin N α (x₀ + z • u)) *
            Complex.cot (stdComplexBilin N β (x₀ + z • u))) := by
        simp only [f, cotangentBivectorSum_apply, map_sum, map_smul, smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hf_eq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α hα ↦ ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β hβ ↦ ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [norm_mul]
      have hc1 := norm_cot_le_three_of_one_le_abs_im (him_ge_one α hα)
      have hc2 := norm_cot_le_three_of_one_le_abs_im (him_ge_one β hβ)
      calc ‖Complex.cot (stdComplexBilin N α (x₀ + z • u))‖ *
            ‖Complex.cot (stdComplexBilin N β (x₀ + z • u))‖
          ≤ 3 * 3 := mul_le_mul hc1 hc2 (norm_nonneg _) (by norm_num)
        _ = 9 := by norm_num
    have hf_bdd : Bornology.IsBounded (Set.range f_ext) := by
      let K : Set ℂ := (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
        (Set.Icc 0 Real.pi ×ˢ Set.Icc (-M₀) M₀)
      have hK_compact : IsCompact K :=
        (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
      obtain ⟨C_mid, hC_mid⟩ :=
        hK_compact.exists_bound_of_continuousOn hf_ext_entire.continuous.continuousOn
      refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := max C_tail C_mid)).subset ?_
      rintro _ ⟨z, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hz : M₀ ≤ |z.im|
      · exact ((htail_bound z hz).2).trans (le_max_left _ _)
      · have him_Icc : z.im ∈ Set.Icc (-M₀) M₀ := abs_le.mp (le_of_not_ge hz)
        let n : ℤ := ⌊z.re / Real.pi⌋
        let w : ℂ := z + ((-n : ℤ) : ℂ) * Real.pi
        have hw_re_Icc : w.re ∈ Set.Icc 0 Real.pi := by
          have hre_eq : w.re = z.re - (n : ℝ) * Real.pi := by simp [w, sub_eq_add_neg]
          rw [hre_eq]
          have h1 := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le (z.re / Real.pi))
          have h2 := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (z.re / Real.pi))
          exact ⟨by linarith, by linarith⟩
        have hw_im_Icc : w.im ∈ Set.Icc (-M₀) M₀ := by simpa [w] using him_Icc
        have hw_mem_K : w ∈ K := ⟨(w.re, w.im), ⟨hw_re_Icc, hw_im_Icc⟩, Complex.re_add_im w⟩
        rw [← hf_ext_per (-n) z]
        exact (hC_mid w hw_mem_K).trans (le_max_right _ _)
    have hf_const : ∀ z : ℂ, f_ext z = f_ext 0 := fun z ↦
      hf_ext_entire.apply_eq_apply_of_bounded hf_bdd z 0
    have hray_lim := tendsto_cotangentBivectorSum_ray c x₀ hu_re
      (Apos := Apos_u) (cpos := cpos_u)
      (by convert rfl) (fun _ _ ↦ by convert rfl) φ a b
    have hev_ray :
        (fun t : ℝ ↦ φ (cotangentBivectorSum A c (x₀ + (-Complex.I * (t : ℂ)) • u) a b)) =ᶠ[atTop]
          fun _ ↦ f 0 := by
      filter_upwards [Filter.eventually_ge_atTop M₀] with t ht
      have htim : M₀ ≤ |(-Complex.I * (t : ℂ)).im| := by
        have him : (-Complex.I * (t : ℂ)).im = -t := by simp
        rw [him, abs_neg, abs_of_pos (lt_of_lt_of_le hM₀_pos ht)]
        exact ht
      have hPc := (htail_bound (-Complex.I * (t : ℂ)) htim).1
      change f (-Complex.I * (t : ℂ)) = f 0
      rw [← hf_eq_on_Pc _ hPc, hf_const, hf_eq_on_Pc 0 h0_not_P]
    have hf0_eq : f 0 = -φ (positiveHalfBivectorSum (stdComplexBilin N) Apos_u cpos_u a b) :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' hev_ray.symm) hray_lim
    have hf0_def : f 0 = φ (cotangentBivectorSum A c x₀ a b) := by simp [f]
    rw [← hf0_def, hf0_eq, map_neg, sub_self]
  -- Step 2: Extend from `TrigRegDomain A_aug` to all `x ∈ TrigRegDomain A` by small perturbation:
  intro x hx a b
  obtain ⟨v, hv⟩ := exists_forall_re_stdComplexBilin_ne_zero hcross_ne_zero
  have hv_ne : ∀ w ∈ A_aug, stdComplexBilin N w v ≠ 0 := fun w hw h00 ↦
    hv w hw (by rw [h00, Complex.zero_re])
  have hev_aug : ∀ᶠ ε : ℂ in 𝓝[≠] 0, x + ε • v ∈ TrigRegDomain (stdComplexBilin N) A_aug := by
    have hall : ∀ w ∈ A_aug, ∀ᶠ ε : ℂ in 𝓝[≠] 0,
        Complex.sin (stdComplexBilin N w (x + ε • v)) ≠ 0 := by
      intro w hw
      have hlin : ∀ ε : ℂ, stdComplexBilin N w (x + ε • v) =
          stdComplexBilin N w x + ε * stdComplexBilin N w v := fun ε ↦ by
        simp [map_add, map_smul]
      by_cases hsw : Complex.sin (stdComplexBilin N w x) = 0
      · rcases Complex.sin_eq_zero_iff.mp hsw with ⟨m, hm⟩
        have hr_pos : 0 < Real.pi / ‖stdComplexBilin N w v‖ :=
          div_pos Real.pi_pos (norm_pos_iff.mpr (hv_ne w hw))
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr_pos),
          self_mem_nhdsWithin] with ε hball hε0 hs0
        rw [hlin, hm] at hs0
        rcases Complex.sin_eq_zero_iff.mp hs0 with ⟨n, hn⟩
        have hεeq : ε * stdComplexBilin N w v = ((n - m : ℤ) : ℂ) * Real.pi := by
          push_cast; linear_combination hn
        have hnm_ne : n - m ≠ 0 := fun h00 ↦ by
          rw [h00, Int.cast_zero, zero_mul] at hεeq
          exact mul_ne_zero hε0 (hv_ne w hw) hεeq
        have hge1 : (1 : ℝ) ≤ ‖((n - m : ℤ) : ℂ)‖ := by
          rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hnm_ne
        have hnorm_eq := congrArg norm hεeq
        rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le] at hnorm_eq
        have hlt_prod : ‖ε‖ * ‖stdComplexBilin N w v‖ < Real.pi :=
          (lt_div_iff₀ (norm_pos_iff.mpr (hv_ne w hw))).mp (by simpa using hball)
        have hge_prod : Real.pi ≤ ‖((n - m : ℤ) : ℂ)‖ * Real.pi :=
          le_mul_of_one_le_left Real.pi_pos.le hge1
        linarith
      · have hc : Continuous (fun ε : ℂ ↦ Complex.sin (stdComplexBilin N w (x + ε • v))) := by
          simp_rw [hlin]; fun_prop
        exact nhdsWithin_le_nhds (hc.continuousAt.eventually_ne (by simpa using hsw))
    filter_upwards [(Filter.eventually_all_finset A_aug).mpr hall] with ε hε
    exact mem_trigRegDomain.mpr hε
  suffices hdiff0 :
      cotangentBivectorSum A c x a b -
        (-positiveHalfBivectorSum (stdComplexBilin N) Apos_u cpos_u a b) = 0 from
    sub_eq_zero.mp hdiff0
  refine eq_zero_of_forall_wedgeEvalLinear_stdBasisVec fun p q ↦ ?_
  rw [map_sub]
  let φ := wedgeEvalLinear (stdComplexBilin N) (stdBasisVec p) (stdBasisVec q)
  change φ (cotangentBivectorSum A c x a b) -
    φ (-positiveHalfBivectorSum (stdComplexBilin N) Apos_u cpos_u a b) = 0
  have hcont_x : Tendsto
      (fun ε : ℂ ↦ φ (cotangentBivectorSum A c (x + ε • v) a b))
      (𝓝[≠] 0) (𝓝 (φ (cotangentBivectorSum A c x a b))) := by
    have hcot_c : ∀ α ∈ A,
        ContinuousAt (fun ε : ℂ ↦ Complex.cot (stdComplexBilin N α (x + ε • v))) 0 := by
      intro α hα
      have hlin : ∀ ε : ℂ, stdComplexBilin N α (x + ε • v) =
          stdComplexBilin N α x + ε * stdComplexBilin N α v := fun ε ↦ by
        simp [map_add, map_smul]
      have hfn : (fun ε : ℂ ↦ Complex.cot (stdComplexBilin N α (x + ε • v))) =
          fun ε ↦ Complex.cos (stdComplexBilin N α (x + ε • v)) /
            Complex.sin (stdComplexBilin N α (x + ε • v)) :=
        funext fun _ ↦ Complex.cot_eq_cos_div_sin _
      rw [hfn]; simp_rw [hlin]
      exact (Complex.continuous_cos.comp (by fun_prop)).continuousAt.div
        (Complex.continuous_sin.comp (by fun_prop)).continuousAt
        (by simpa using mem_trigRegDomain.mp hx α hα)
    have hsum_c : ContinuousAt
        (fun ε : ℂ ↦ ∑ α ∈ A, ∑ β ∈ A,
          (c α * c β * stdComplexBilin N α β * wedgeForm (stdComplexBilin N) α β a b *
            φ (wedge2 α β)) *
          (Complex.cot (stdComplexBilin N α (x + ε • v)) *
            Complex.cot (stdComplexBilin N β (x + ε • v)))) 0 :=
      continuousAt_sum_finset A fun α hα ↦ continuousAt_sum_finset A fun β hβ ↦
        continuousAt_const.mul ((hcot_c α hα).mul (hcot_c β hβ))
    have hfn_eq : (fun ε : ℂ ↦ φ (cotangentBivectorSum A c (x + ε • v) a b)) =
        fun ε : ℂ ↦ ∑ α ∈ A, ∑ β ∈ A,
          (c α * c β * stdComplexBilin N α β * wedgeForm (stdComplexBilin N) α β a b *
            φ (wedge2 α β)) *
          (Complex.cot (stdComplexBilin N α (x + ε • v)) *
            Complex.cot (stdComplexBilin N β (x + ε • v))) := by
      ext ε
      simp only [cotangentBivectorSum_apply, map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have h0eq : (∑ α ∈ A, ∑ β ∈ A,
        (c α * c β * stdComplexBilin N α β * wedgeForm (stdComplexBilin N) α β a b *
          φ (wedge2 α β)) *
        (Complex.cot (stdComplexBilin N α (x + (0 : ℂ) • v)) *
          Complex.cot (stdComplexBilin N β (x + (0 : ℂ) • v)))) =
        φ (cotangentBivectorSum A c x a b) := by
      have h0 := (congrFun hfn_eq 0).symm
      simpa only [zero_smul, add_zero] using h0
    rw [hfn_eq, ← h0eq]
    exact tendsto_nhdsWithin_of_tendsto_nhds hsum_c.tendsto
  have hev_const :
      (fun ε : ℂ ↦ φ (cotangentBivectorSum A c (x + ε • v) a b)) =ᶠ[𝓝[≠] 0]
        fun _ ↦ φ (-positiveHalfBivectorSum (stdComplexBilin N) Apos_u cpos_u a b) := by
    filter_upwards [hev_aug] with ε hε
    rw [hgen (x + ε • v) hε a b]
  rw [tendsto_nhds_unique hcont_x (tendsto_const_nhds.congr' hev_const.symm), sub_self]

/-- Converse of Theorem 2.5 (`\label{FF and Euclidean trig}`, `main.tex:443`): if $(\mathcal{A}, c)$
is a Euclidean trigonometric $\vee$-system in a full-rank lattice and `positiveHalfBivectorSum`
vanishes for a positive half-system $(\mathcal{A}_+, c_+)$, then `coordTrigPrepotential A c`
satisfies the commutativity equations on `TrigAnalyticDomain`. -/
theorem satisfiesCommutativityOn_of_isEuclideanTrigVSystem {N : ℕ}
    {A Apos : Finset (Fin N → ℂ)} {c cpos : (Fin N → ℂ) → ℂ}
    (hV : IsEuclideanTrigVSystem (stdComplexBilin N) A c)
    (hlat : BelongsToFullRankLattice A)
    (hpos : IsPositiveHalfSystem (stdComplexBilin N) A c Apos cpos)
    (hpos_zero : ∀ a b : Fin N → ℂ,
      positiveHalfBivectorSum (stdComplexBilin N) Apos cpos a b = 0) :
    SatisfiesCommutativityOn (coordTrigPrepotential A c)
      (TrigAnalyticDomain (stdComplexBilin N) A) := by
  obtain ⟨C_biv, hC_biv⟩ := cotangentBivectorSum_eq_const_of_isEuclideanTrigVSystem hV hlat
  rcases (isPositiveHalfSystem_iff _ A c Apos cpos).mp hpos with ⟨u₀, hu₀, hApos, hcpos⟩
  have hC_zero : ∀ a b : Fin N → ℂ, C_biv a b = 0 := fun a b ↦ by
    refine eq_zero_of_forall_wedgeEvalLinear_stdBasisVec fun p q ↦ ?_
    let φ := wedgeEvalLinear (stdComplexBilin N) (stdBasisVec p) (stdBasisVec q)
    have hlim := tendsto_cotangentBivectorSum_ray c 0 hu₀
      (by convert hApos) (fun γ hγ ↦ by convert hcpos γ hγ) φ a b
    have hev :
        (fun t : ℝ ↦ φ (cotangentBivectorSum A c (0 + (-Complex.I * (t : ℂ)) • u₀) a b)) =ᶠ[atTop]
          fun _ ↦ φ (C_biv a b) := by
      filter_upwards [eventually_ray_mem_trigRegDomain 0 hu₀] with t ht
      rw [hC_biv _ ht a b]
    have heq := tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hlim
    rw [heq, hpos_zero a b, map_zero, neg_zero]
  refine (satisfiesCommutativityOn_iff _ _).mpr fun x hx ↦ ?_
  refine (satisfiesCommutativityAt_coordTrigPrepotential_iff A c hx).mpr fun a b ↦ ?_
  rw [hC_biv x (trigAnalyticDomain_subset_trigRegDomain _ A hx) a b, hC_zero a b]

/-- **Theorem 2.5** (`\label{FF and Euclidean trig}`, `main.tex:431-445`): for a finite
configuration $(\mathcal{A}, c)$ of nonzero vectors in a full-rank lattice satisfying
$C_\delta^{\alpha_0} \neq 0$ and a positive half-system $(\mathcal{A}_+, c_+)$, the commutativity
equations for `coordTrigPrepotential A c` on `TrigAnalyticDomain` hold if and only if
$(\mathcal{A}, c)$ is a Euclidean trigonometric $\vee$-system and `positiveHalfBivectorSum`
vanishes for all $a, b \in \mathbb{C}^N$. -/
theorem satisfiesCommutativityOn_coordTrigPrepotential_iff {N : ℕ}
    {A Apos : Finset (Fin N → ℂ)} {c cpos : (Fin N → ℂ) → ℂ}
    (h0 : ∀ α ∈ A, α ≠ 0) (hlat : BelongsToFullRankLattice A)
    (hw : HasNonzeroCollinearWeights A c)
    (hpos : IsPositiveHalfSystem (stdComplexBilin N) A c Apos cpos) :
    SatisfiesCommutativityOn (coordTrigPrepotential A c)
        (TrigAnalyticDomain (stdComplexBilin N) A) ↔
      IsEuclideanTrigVSystem (stdComplexBilin N) A c ∧
        ∀ a b : Fin N → ℂ,
          positiveHalfBivectorSum (stdComplexBilin N) Apos cpos a b = 0 := by
  constructor
  · intro hcomm
    have hcot := cotangentBivectorSum_eq_zero_on_trigRegDomain_of_satisfiesCommutativityOn h0 hcomm
    exact ⟨isEuclideanTrigVSystem_of_cotangentBivectorSum h0 hw hcot,
      positiveHalfBivectorSum_eq_zero_of_cotangentBivectorSum hpos hcot⟩
  · rintro ⟨hV, hpos_zero⟩
    exact satisfiesCommutativityOn_of_isEuclideanTrigVSystem hV hlat hpos hpos_zero

end ConverseAndTheorem25

end

end Papers.arxiv_2210_03111
