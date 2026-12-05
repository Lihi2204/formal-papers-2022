module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eustasio del Barrio, Alberto Gonzalez-Sanz,
Jean-Michel Loubes, Jonathan Niles-Weed, "An improved central limit theorem and fast convergence
rates for entropic transportation costs", arXiv:2204.09105 (v1), https://arxiv.org/abs/2204.09105
(SIAM Journal on Mathematics of Data Science, 2023, DOI: 10.1137/22m149260x). Original paper
copyright (c) 2022-2023 Eustasio del Barrio, Alberto Gonzalez-Sanz, Jean-Michel Loubes, Jonathan
Niles-Weed, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied. See
README.md.
-/

public import Papers.arxiv_2204_09105.PotentialRegularity

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Sequences

/-!
# Smooth Dual Norm, Quadratic Concavity, and Marginal $L^2$ Coercivity

First part of Section 4.2 (`\eqref{def:dualnorm}`, , ,
`\eqref{eq:boundfgh}`, `\eqref{boundempirical}`, `sinkhornFINAL.tex:610–763`, `891–893`) of
`arXiv:2204.09105v1`.

## Main declarations

- `Papers.arxiv_2204_09105.holderDualNorm`: dual seminorm $\|P - Q\|_{\mathcal{C}^s_1(\Omega)}$
  (`\eqref{def:dualnorm}`).
- `Papers.arxiv_2204_09105.holderDualNorm_properties`: nonnegativity, symmetry, triangle
  inequality, and $\mathcal{C}^s(\Omega)$ duality pairing.
- `Papers.arxiv_2204_09105.integral_holderDualNorm_empirical_convex_sq_le`: empirical
  $\mathcal{C}^s_1(K)$ mean-squared bound `\eqref{boundempirical}` for $d < 2 s$.
- `Papers.arxiv_2204_09105.potential_dual_quadratic_upper`: **Lemma 4.4**.
- `Papers.arxiv_2204_09105.potential_dual_diff_lipschitz`: **Lemma 4.5**.
- `Papers.arxiv_2204_09105.gibbs_L2_ge_marginal_L2_sum`: marginal $L^2$ lower bound
  `\eqref{eq:boundfgh}`.

## Source correspondence

-  (`sinkhornFINAL.tex:610–633`): `potential_dual_quadratic_upper`.
-  & `\eqref{def:dualnorm}` (`sinkhornFINAL.tex:639–670`):
  `holderDualNorm`, `holderDualNorm_properties`, `potential_dual_diff_lipschitz`.
- `\eqref{eq:boundfgh}` (`sinkhornFINAL.tex:752–763`): `gibbs_L2_ge_marginal_L2_sum`.
- `\eqref{boundempirical}` (`sinkhornFINAL.tex:891–893`):
  `integral_holderDualNorm_empirical_convex_sq_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09105

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

private lemma empiricalMeasure_eq_fintype {α : Type*} [MeasurableSpace α] (x : ℕ → α) (n : ℕ) :
    TauCeti.Probability.empiricalMeasure x n =
      TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ x i) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [TauCeti.Probability.empiricalMeasure_toMeasure,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
  exact (Fin.sum_univ_eq_sum_range _ (n + 1)).symm

/-! ### 1. Dual Norm $\|\cdot\|_{\mathcal{C}^s_1(\Omega)}$ and Empirical Moment Bound -/

/-- Dual $\mathcal{C}^s_1(\Omega)$ seminorm $\|P - Q\|_{\mathcal{C}^s_1(\Omega)} =
\sup_{f \in \mathcal{C}^s(\mathbb{R}^d), \|f\|_{\mathcal{C}^s(\Omega)} \le 1}
(\int f\,dQ - \int f\,dP)$ (`\eqref{def:dualnorm}`, `sinkhornFINAL.tex:645–647`). -/
@[expose] def holderDualNorm {d : ℕ} (s : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ⨆ f : {f : EuclideanSpace ℝ (Fin d) → ℝ // ContDiff ℝ s f ∧ holderSmoothNorm s Ω f ≤ 1},
    (∫ x, f.1 x ∂Q - ∫ x, f.1 x ∂P)

theorem holderDualNorm_def {d : ℕ} (s : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) :
    holderDualNorm s Ω P Q =
      ⨆ f : {f : EuclideanSpace ℝ (Fin d) → ℝ // ContDiff ℝ s f ∧ holderSmoothNorm s Ω f ≤ 1},
        (∫ x, f.1 x ∂Q - ∫ x, f.1 x ∂P) := rfl

private lemma holderSmoothNorm_zero_fn {d : ℕ} (s : ℕ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_ne : Ω.Nonempty) :
    holderSmoothNorm s Ω (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by
  rw [holderSmoothNorm_def, Analysis.smoothNormOn_def]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
  have himg : ((fun x ↦ |Analysis.euclideanPartialDeriv α
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) x|) '' Ω) = {0} := by
    ext t; simp only [mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨x, _, rfl⟩
      change |Analysis.euclideanPartialDeriv α (fun _ ↦ (0 : ℝ)) x| = 0
      simp [Analysis.euclideanPartialDeriv_const]
    · rintro rfl; rcases hΩ_ne with ⟨x₀, hx₀⟩
      refine ⟨x₀, hx₀, ?_⟩
      change |Analysis.euclideanPartialDeriv α (fun _ ↦ (0 : ℝ)) x₀| = 0
      simp [Analysis.euclideanPartialDeriv_const]
  rw [himg, csSup_singleton]

private lemma holderSmoothNorm_neg {d : ℕ} (s : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    holderSmoothNorm s Ω (-f) = holderSmoothNorm s Ω f := by
  rw [holderSmoothNorm_def, holderSmoothNorm_def, Analysis.smoothNormOn_def,
    Analysis.smoothNormOn_def]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  congr 1; ext t; simp only [mem_image]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [Analysis.euclideanPartialDeriv_def, Analysis.euclideanPartialDeriv_def,
    iteratedFDeriv_neg_apply, neg_apply, abs_neg]

private lemma holderSmoothNorm_smul {d : ℕ} (s : ℕ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω) (hΩ_ne : Ω.Nonempty) (c : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ s f) :
    holderSmoothNorm s Ω (c • f) = |c| * holderSmoothNorm s Ω f := by
  rw [holderSmoothNorm_def, holderSmoothNorm_def, Analysis.smoothNormOn_def,
    Analysis.smoothNormOn_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hks : ∑ i, α i ≤ s := by
    rw [(Finset.mem_filter.1 hα).2]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hder : ∀ x, Analysis.euclideanPartialDeriv α (c • f) x =
      c * Analysis.euclideanPartialDeriv α f x := fun x ↦ by
    rw [Analysis.euclideanPartialDeriv_def, Analysis.euclideanPartialDeriv_def,
      iteratedFDeriv_const_smul_apply (hf.contDiffAt.of_le (by exact_mod_cast hks))]
    rfl
  let S := (fun x ↦ |Analysis.euclideanPartialDeriv α f x|) '' Ω
  have hS_ne : S.Nonempty := hΩ_ne.image _
  have hS_bdd : BddAbove S := (hΩ.image
    (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
      (hf.of_le (by exact_mod_cast (by omega : 0 + ∑ i, α i ≤ s)))).continuous.abs).bddAbove
  have himg : ((fun x ↦ |Analysis.euclideanPartialDeriv α (c • f) x|) '' Ω) =
      (fun t ↦ |c| * t) '' S := by
    ext t; simp [S, hder, abs_mul, image_image]
  rw [himg]
  by_cases hc0 : c = 0
  · subst hc0
    have h0_img : (fun t : ℝ ↦ |(0 : ℝ)| * t) '' S = {0} := by
      ext t; simp only [abs_zero, zero_mul, mem_image, mem_singleton_iff]
      refine ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ?_⟩
      subst h; rcases hS_ne with ⟨v, hv⟩; exact ⟨v, hv, rfl⟩
    rw [h0_img, csSup_singleton, abs_zero, zero_mul]
  · have hc_pos : 0 < |c| := abs_pos.2 hc0
    have hbdd_c : BddAbove ((fun t ↦ |c| * t) '' S) :=
      ⟨|c| * sSup S, by
        rintro _ ⟨u, hu, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup hS_bdd hu) hc_pos.le⟩
    refine le_antisymm
      (csSup_le (hS_ne.image _) (by
        rintro _ ⟨t, ht, rfl⟩; exact mul_le_mul_of_nonneg_left (le_csSup hS_bdd ht) hc_pos.le))
      ((le_div_iff₀' hc_pos).1 (csSup_le hS_ne fun t ht ↦
        (le_div_iff₀' hc_pos).2 (le_csSup hbdd_c ⟨t, ht, rfl⟩)))

private lemma abs_apply_le_holderSmoothNorm {d : ℕ} (s : ℕ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ s f) :
    0 ≤ holderSmoothNorm s Ω f ∧
      ∀ α : Fin d → ℕ, ∑ i, α i ≤ s → ∀ x ∈ Ω,
        |Analysis.euclideanPartialDeriv α f x| ≤ holderSmoothNorm s Ω f := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · simp [holderSmoothNorm_def, Analysis.smoothNormOn_def]
  · have hterm_nn : ∀ (k : ℕ) (α : Fin d → ℕ),
        0 ≤ sSup ((fun x ↦ |Analysis.euclideanPartialDeriv α f x|) '' Ω) := fun k α ↦ by
      rcases hΩ_ne with ⟨x₀, hx₀⟩
      by_cases hb : BddAbove ((fun x ↦ |Analysis.euclideanPartialDeriv α f x|) '' Ω)
      · exact (abs_nonneg _).trans (le_csSup hb ⟨x₀, hx₀, rfl⟩)
      · rw [Real.sSup_of_not_bddAbove hb]
    have hnn : 0 ≤ holderSmoothNorm s Ω f := by
      rw [holderSmoothNorm_def, Analysis.smoothNormOn_def]
      exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun α _ ↦ hterm_nn k α
    refine ⟨hnn, fun α hαs x hx ↦ ?_⟩
    let k := ∑ i, α i
    have hk_mem : k ∈ Finset.range (s + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hαs)
    have hα_mem : α ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
        (fun β : Fin d → ℕ ↦ ∑ i, β i = k) := by
      refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 ?_, rfl⟩
      have := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hcont_α : Continuous (fun z ↦ |Analysis.euclideanPartialDeriv α f z|) :=
      (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
        (hf.of_le (by exact_mod_cast (by omega : 0 + ∑ i, α i ≤ s)))).continuous.abs
    have hbdd_α : BddAbove ((fun z ↦ |Analysis.euclideanPartialDeriv α f z|) '' Ω) :=
      (hΩ.image hcont_α).bddAbove
    rw [holderSmoothNorm_def, Analysis.smoothNormOn_def]
    let innerSum : ℕ → ℝ := fun m ↦
      ∑ β ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (m + 1)).filter
        (fun β : Fin d → ℕ ↦ ∑ i, β i = m),
        sSup ((fun z ↦ |Analysis.euclideanPartialDeriv β f z|) '' Ω)
    exact (le_csSup hbdd_α ⟨x, hx, rfl⟩).trans <|
      (Finset.single_le_sum
        (f := fun β ↦ sSup ((fun z ↦ |Analysis.euclideanPartialDeriv β f z|) '' Ω))
        (fun β _ ↦ hterm_nn k β) hα_mem).trans
        (Finset.single_le_sum (f := innerSum)
          (fun m _ ↦ Finset.sum_nonneg fun β _ ↦ hterm_nn m β) hk_mem)

private lemma bddAbove_holderDualNorm {d : ℕ} (s : ℕ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPΩ : P Ωᶜ = 0) (hQΩ : Q Ωᶜ = 0) :
    BddAbove (range fun f : {f : EuclideanSpace ℝ (Fin d) → ℝ //
        ContDiff ℝ s f ∧ holderSmoothNorm s Ω f ≤ 1} ↦
      ∫ x, f.1 x ∂Q - ∫ x, f.1 x ∂P) := by
  have hP_ae : ∀ᵐ x ∂P, x ∈ Ω := by rwa [ae_iff]
  have hQ_ae : ∀ᵐ x ∂Q, x ∈ Ω := by rwa [ae_iff]
  refine ⟨2, ?_⟩
  rintro _ ⟨f, rfl⟩
  have h0_le : ∀ x ∈ Ω, |f.1 x| ≤ 1 := fun x hx ↦ by
    have h := (abs_apply_le_holderSmoothNorm s hΩ f.2.1).2 0 (by simp) x hx
    rw [Analysis.euclideanPartialDeriv_zero] at h
    exact h.trans f.2.2
  have hQ1 : |∫ x, f.1 x ∂Q| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (hQ_ae.mono fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact h0_le x hx)).trans_eq (by simp)
  have hP1 : |∫ x, f.1 x ∂P| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (hP_ae.mono fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact h0_le x hx)).trans_eq (by simp)
  linarith [le_abs_self (∫ x, f.1 x ∂Q - ∫ x, f.1 x ∂P),
    abs_sub (∫ x, f.1 x ∂Q) (∫ x, f.1 x ∂P)]

/-- Basic properties of `holderDualNorm`: nonnegativity, symmetry, triangle inequality, and
duality pairing $|\int f\,dQ - \int f\,dP| \le \|P - Q\|_{\mathcal{C}^s_1(\Omega)}
\|f\|_{\mathcal{C}^s(\Omega)}$. -/
theorem holderDualNorm_properties {d : ℕ} (s : ℕ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    {P Q R : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (hPΩ : P Ωᶜ = 0) (hQΩ : Q Ωᶜ = 0) (hRΩ : R Ωᶜ = 0) :
    0 ≤ holderDualNorm s Ω P Q ∧
    holderDualNorm s Ω P Q = holderDualNorm s Ω Q P ∧
    holderDualNorm s Ω P R ≤ holderDualNorm s Ω P Q + holderDualNorm s Ω Q R ∧
    ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ s f →
      |∫ x, f x ∂Q - ∫ x, f x ∂P| ≤ holderDualNorm s Ω P Q * holderSmoothNorm s Ω f := by
  let U := {f : EuclideanSpace ℝ (Fin d) → ℝ // ContDiff ℝ s f ∧ holderSmoothNorm s Ω f ≤ 1}
  have h0_U : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈
      {f | ContDiff ℝ s f ∧ holderSmoothNorm s Ω f ≤ 1} :=
    ⟨contDiff_const, (holderSmoothNorm_zero_fn s hΩ_ne).le.trans zero_le_one⟩
  have : Nonempty U := ⟨⟨0, h0_U⟩⟩
  have hnn : 0 ≤ holderDualNorm s Ω P Q := by
    have := le_ciSup (bddAbove_holderDualNorm s hΩ hPΩ hQΩ) ⟨0, h0_U⟩
    simpa [holderDualNorm_def] using this
  have hsymm_le : ∀ {M₁ M₂ : Measure (EuclideanSpace ℝ (Fin d))}
      [IsProbabilityMeasure M₁] [IsProbabilityMeasure M₂], M₁ Ωᶜ = 0 → M₂ Ωᶜ = 0 →
      holderDualNorm s Ω M₁ M₂ ≤ holderDualNorm s Ω M₂ M₁ := by
    intro M₁ M₂ _ _ h1 h2
    rw [holderDualNorm_def]
    refine ciSup_le fun f ↦ ?_
    let fn : U := ⟨-f.1, f.2.1.neg, (holderSmoothNorm_neg s Ω f.1).le.trans f.2.2⟩
    have hle := le_ciSup (bddAbove_holderDualNorm s hΩ h2 h1) fn
    have heq : ∫ x, fn.1 x ∂M₁ - ∫ x, fn.1 x ∂M₂ = ∫ x, f.1 x ∂M₂ - ∫ x, f.1 x ∂M₁ := by
      dsimp only [fn, Pi.neg_apply]; rw [integral_neg, integral_neg]; ring
    rw [← holderDualNorm_def] at hle
    rwa [heq] at hle
  have hsymm : holderDualNorm s Ω P Q = holderDualNorm s Ω Q P :=
    le_antisymm (hsymm_le hPΩ hQΩ) (hsymm_le hQΩ hPΩ)
  have htri : holderDualNorm s Ω P R ≤ holderDualNorm s Ω P Q + holderDualNorm s Ω Q R := by
    rw [holderDualNorm_def]
    refine ciSup_le fun f ↦ ?_
    have h1 := le_ciSup (bddAbove_holderDualNorm s hΩ hPΩ hQΩ) f
    have h2 := le_ciSup (bddAbove_holderDualNorm s hΩ hQΩ hRΩ) f
    rw [← holderDualNorm_def] at h1 h2
    linarith
  refine ⟨hnn, hsymm, htri, fun {f} hf ↦ ?_⟩
  have hnorm_nn := (abs_apply_le_holderSmoothNorm s hΩ hf).1
  rcases eq_or_lt_of_le hnorm_nn with hzero | hpos
  · have hP_ae : ∀ᵐ x ∂P, x ∈ Ω := by rwa [ae_iff]
    have hQ_ae : ∀ᵐ x ∂Q, x ∈ Ω := by rwa [ae_iff]
    have hf0_Ω : ∀ x ∈ Ω, f x = 0 := fun x hx ↦ by
      have h := (abs_apply_le_holderSmoothNorm s hΩ hf).2 0 (by simp) x hx
      rw [Analysis.euclideanPartialDeriv_zero, ← hzero] at h
      exact abs_nonpos_iff.1 h
    have hiQ : ∫ x, f x ∂Q = 0 :=
      (integral_congr_ae (hQ_ae.mono hf0_Ω)).trans (by simp)
    have hiP : ∫ x, f x ∂P = 0 :=
      (integral_congr_ae (hP_ae.mono hf0_Ω)).trans (by simp)
    rw [hiQ, hiP, sub_self, abs_zero, ← hzero, mul_zero]
  · let r := holderSmoothNorm s Ω f
    have hr1 : holderSmoothNorm s Ω (r⁻¹ • f) ≤ 1 := by
      rw [holderSmoothNorm_smul s hΩ hΩ_ne r⁻¹ hf, abs_inv, abs_of_pos hpos,
        inv_mul_cancel₀ hpos.ne']
    let u_pos : U := ⟨r⁻¹ • f, hf.const_smul r⁻¹, hr1⟩
    let u_neg : U := ⟨-(r⁻¹ • f), (hf.const_smul r⁻¹).neg,
      (holderSmoothNorm_neg s Ω _).le.trans hr1⟩
    have hle_pos := le_ciSup (bddAbove_holderDualNorm s hΩ hPΩ hQΩ) u_pos
    have hle_neg := le_ciSup (bddAbove_holderDualNorm s hΩ hPΩ hQΩ) u_neg
    rw [← holderDualNorm_def] at hle_pos hle_neg
    have hpos_eq : ∫ x, u_pos.1 x ∂Q - ∫ x, u_pos.1 x ∂P =
        r⁻¹ * (∫ x, f x ∂Q - ∫ x, f x ∂P) := by
      dsimp only [u_pos, Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul, integral_const_mul]; ring
    have hneg_eq : ∫ x, u_neg.1 x ∂Q - ∫ x, u_neg.1 x ∂P =
        -(r⁻¹ * (∫ x, f x ∂Q - ∫ x, f x ∂P)) := by
      dsimp only [u_neg, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_neg, integral_neg, integral_const_mul, integral_const_mul]
      ring
    rw [hpos_eq] at hle_pos
    rw [hneg_eq] at hle_neg
    have habs_inv : |r⁻¹ * (∫ x, f x ∂Q - ∫ x, f x ∂P)| ≤ holderDualNorm s Ω P Q :=
      abs_le.2 ⟨by linarith, hle_pos⟩
    rw [abs_mul, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos, mul_comm] at habs_inv
    exact habs_inv

/-- Empirical $\mathcal{C}^s_1(K)$ mean-squared bound `\eqref{boundempirical}`
(`sinkhornFINAL.tex:891–893`) on compact convex sets $K \subset \mathbb{R}^d$ when $d < 2 s$. -/
theorem integral_holderDualNorm_empirical_convex_sq_le {d s : ℕ} [NeZero d] (hds : d < 2 * s) :
    ∃ C_sd : ℝ, 0 < C_sd ∧
      ∀ {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
        {K : Set (EuclideanSpace ℝ (Fin d))},
      IsCompact K → Convex ℝ K → K.Nonempty →
      ∀ {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P], P Kᶜ = 0 →
      ∀ {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)},
      (∀ i, Measurable (X i)) → iIndepFun X μ → (∀ i, HasLaw (X i) P μ) →
      ∀ n : ℕ,
        let Pn := fun ω ↦
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure _);
        Integrable (fun ω ↦ (holderDualNorm s K P (Pn ω)) ^ 2) μ ∧
        ∫ ω, (holderDualNorm s K P (Pn ω)) ^ 2 ∂μ ≤
          C_sd * (1 + Metric.diam K ^ d) / ((n + 1 : ℕ) : ℝ) := by
  obtain ⟨C_sd, hC_pos, hsup⟩ :=
    ProbabilityTheory.integral_empiricalSupDiscrepancy_smoothBall_sq_le (d := d) hds
  refine ⟨C_sd, hC_pos, fun {Ω₀} _ {μ} _ {K} hK_comp hK_conv hK_ne {P} _ hPKc
    {X} hX_m hX_ind hX_law n ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin d)
  let κ := Fin (n + 1)
  let w : Ω₀ → κ → E := fun ω i ↦ X i ω
  have hw_m : Measurable w := Measurable.of_eval fun i : κ ↦ hX_m i
  have hw_law : μ.map w = Measure.pi (fun _ : κ ↦ P) := by
    have hind : iIndepFun (fun i : κ ↦ X i) μ := hX_ind.precomp Fin.val_injective
    have hmap := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      (fun i : κ ↦ (hX_m i).aemeasurable)).1 hind
    rw [show w = fun ω (i : κ) ↦ X i ω from rfl, hmap]
    congr 1; funext i; exact (hX_law i).map_eq
  -- Bounding cube `x₀ + [0, diam K]^d`
  let x₀ : E := WithLp.toLp 2 fun j : Fin d ↦ sInf ((fun u : E ↦ u j) '' K)
  have hK_box : ∀ u ∈ K, ∀ j : Fin d, x₀ j ≤ u j ∧ u j ≤ x₀ j + Metric.diam K := fun u hu j ↦ by
    have hproj_c : Continuous (fun z : E ↦ z j) := PiLp.continuous_apply 2 _ j
    obtain ⟨u_min, hu_min, hmin⟩ := hK_comp.exists_isMinOn hK_ne hproj_c.continuousOn
    have hinf_eq : sInf ((fun v : E ↦ v j) '' K) = u_min j :=
      le_antisymm (csInf_le (hK_comp.image hproj_c).bddBelow ⟨u_min, hu_min, rfl⟩)
        (le_csInf (hK_ne.image _) (by rintro _ ⟨v, hv, rfl⟩; exact isMinOn_iff.1 hmin v hv))
    have hx₀_j : x₀ j = u_min j := hinf_eq
    rw [hx₀_j]
    refine ⟨isMinOn_iff.1 hmin u hu, ?_⟩
    have hdiff : u j - u_min j ≤ ‖u - u_min‖ :=
      (le_abs_self _).trans (PiLp.norm_apply_le (u - u_min) j)
    have hdiam : ‖u - u_min‖ ≤ Metric.diam K := by
      rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hK_comp.isBounded hu hu_min
    linarith
  -- Measurability of `holderDualNorm s K P (empiricalMeasureOfFintype x)` on `x ∈ K^κ`
  let _ : CompactSpace K := isCompact_iff_compactSpace.1 hK_comp
  let U_K : Set (E → ℝ) := {f | ContDiff ℝ s f ∧ holderSmoothNorm s K f ≤ 1}
  let S_K : Set C(K, ℝ) := {φ | ∃ f ∈ U_K, ∀ u : K, φ u = f u.1}
  have h0_UK : (0 : E → ℝ) ∈ U_K :=
    ⟨contDiff_const, (holderSmoothNorm_zero_fn s hK_ne).le.trans zero_le_one⟩
  obtain ⟨D_K, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense S_K
  obtain ⟨seqK, hseqK⟩ := hD_cnt.exists_eq_range
    (hD_dense.nonempty_iff.2 ⟨⟨0, ⟨0, h0_UK, fun _ ↦ rfl⟩⟩⟩)
  choose f_rep hf_rep_UK hf_rep_eq using fun m : ℕ ↦ (seqK m).2
  have haeK : ∀ᵐ u ∂P, u ∈ K := by rwa [ae_iff]
  have hae_pi_K : ∀ᵐ x ∂Measure.pi (fun _ : κ ↦ P), ∀ i : κ, x i ∈ K := by
    rw [eventually_all]; intro i
    exact (MeasureTheory.measurePreserving_eval (fun _ : κ ↦ P) i).quasiMeasurePreserving.ae haeK
  have hae_w_K : ∀ᵐ ω ∂μ, ∀ i : κ, w ω i ∈ K := by
    have hm_set : MeasurableSet {x : κ → E | ∀ i : κ, x i ∈ K} := by
      have heq : {x : κ → E | ∀ i : κ, x i ∈ K} = ⋂ i : κ, (fun x : κ → E ↦ x i) ⁻¹' K := by
        ext x; simp
      rw [heq]
      exact MeasurableSet.iInter fun i ↦ hK_comp.isClosed.measurableSet.preimage
        (measurable_pi_apply i)
    rw [eventually_iff_exists_mem]
    refine ⟨w ⁻¹' {x : κ → E | ∀ i : κ, x i ∈ K}, ?_, fun _ h ↦ h⟩
    rw [mem_ae_iff, ← Set.preimage_compl, ← Measure.map_apply hw_m hm_set.compl, hw_law]
    exact mem_ae_iff.1 hae_pi_K
  let g_cnt : (κ → E) → ℝ := fun x ↦
    ⨆ m : ℕ, (ProbabilityTheory.empiricalExpectation x (f_rep m) - ∫ u, f_rep m u ∂P)
  have hg_cnt_m : Measurable g_cnt := by
    refine Measurable.iSup fun m ↦ ?_
    simp only [ProbabilityTheory.empiricalExpectation_def]
    exact ((measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      (hf_rep_UK m).1.continuous.measurable.comp (measurable_pi_apply i))).sub measurable_const)
  let SBall : Set (E → ℝ) := {f | ContDiff ℝ s f ∧
    ∀ α : Fin d → ℕ, ∑ i, α i ≤ s → ∀ u ∈ K, |Analysis.euclideanPartialDeriv α f u| ≤ 1}
  have hUK_sub : U_K ⊆ SBall := fun f hf ↦
    ⟨hf.1, fun α hα u hu ↦
      ((abs_apply_le_holderSmoothNorm s hK_comp hf.1).2 α hα u hu).trans hf.2⟩
  have hdual_eq_on_K : ∀ x : κ → E, (∀ i, x i ∈ K) →
      holderDualNorm s K P (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) =
        g_cnt x ∧
      0 ≤ g_cnt x ∧ g_cnt x ≤ 2 ∧
      g_cnt x ≤ ProbabilityTheory.empiricalSupDiscrepancy P SBall x := by
    intro x hxK
    have hQx_Kc : (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) Kᶜ = 0 := by
      have hm_c : MeasurableSet Kᶜ := hK_comp.isClosed.measurableSet.compl
      rw [TauCeti.Probability.empiricalMeasureOfFintype_apply hm_c]
      have hs0 : (∑ i : κ, Kᶜ.indicator (1 : E → ℝ≥0∞) (x i)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (by simp [hxK i]) _
      rw [hs0, mul_zero]
    have hbdd_g : BddAbove (range fun m : ℕ ↦
        ProbabilityTheory.empiricalExpectation x (f_rep m) - ∫ u, f_rep m u ∂P) := by
      refine ⟨2, ?_⟩; rintro _ ⟨m, rfl⟩
      have h0_le : ∀ u ∈ K, |f_rep m u| ≤ 1 := fun u hu ↦ by
        simpa [Analysis.euclideanPartialDeriv_zero] using (hUK_sub (hf_rep_UK m)).2 0 (by simp) u hu
      have h1 : |ProbabilityTheory.empiricalExpectation x (f_rep m)| ≤ 1 := by
        rw [ProbabilityTheory.empiricalExpectation_def, abs_mul, abs_inv, Nat.abs_cast]
        have hc_p : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
        exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ h0_le (x i) (hxK i))) (by positivity)).trans_eq (by simp)
      have h2 : |∫ u, f_rep m u ∂P| ≤ 1 := by
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_of_norm_le_const (haeK.mono fun u hu ↦ by
          rw [Real.norm_eq_abs]; exact h0_le u hu)).trans_eq (by simp)
      linarith [le_abs_self
            (ProbabilityTheory.empiricalExpectation x (f_rep m) - ∫ u, f_rep m u ∂P),
        abs_sub (ProbabilityTheory.empiricalExpectation x (f_rep m)) (∫ u, f_rep m u ∂P)]
    have hbdd_SB : BddAbove ((fun f : E → ℝ ↦
        |ProbabilityTheory.empiricalExpectation x f - ∫ u, f u ∂P|) '' SBall) := by
      refine ⟨2, ?_⟩; rintro _ ⟨f, hf, rfl⟩
      have h0_le : ∀ u ∈ K, |f u| ≤ 1 := fun u hu ↦ by
        simpa [Analysis.euclideanPartialDeriv_zero] using hf.2 0 (by simp) u hu
      have h1 : |ProbabilityTheory.empiricalExpectation x f| ≤ 1 := by
        rw [ProbabilityTheory.empiricalExpectation_def, abs_mul, abs_inv, Nat.abs_cast]
        exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ h0_le (x i) (hxK i))) (by positivity)).trans_eq (by simp)
      have h2 : |∫ u, f u ∂P| ≤ 1 := by
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_of_norm_le_const (haeK.mono fun u hu ↦ by
          rw [Real.norm_eq_abs]; exact h0_le u hu)).trans_eq (by simp)
      linarith [abs_sub (ProbabilityTheory.empiricalExpectation x f) (∫ u, f u ∂P)]
    have hint_emp_eq : ∀ {f : E → ℝ}, Continuous f →
        ∫ u, f u ∂(TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) =
          ProbabilityTheory.empiricalExpectation x f := fun {f} hf_c ↦ by
      rw [TauCeti.Probability.integral_empiricalMeasureOfFintype hf_c.stronglyMeasurable,
        smul_eq_mul, ProbabilityTheory.empiricalExpectation_def]
    have heq_d : holderDualNorm s K P
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) = g_cnt x := by
      rw [holderDualNorm_def]
      have : Nonempty {f : E → ℝ // ContDiff ℝ s f ∧ holderSmoothNorm s K f ≤ 1} :=
        ⟨⟨0, h0_UK⟩⟩
      refine le_antisymm ?_ (ciSup_le fun m ↦ ?_)
      · refine ciSup_le fun f ↦ ?_
        rw [hint_emp_eq f.2.1.continuous]
        obtain ⟨u_seq, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.1 (hD_dense
          ⟨⟨fun u ↦ f.1 u.1, f.2.1.continuous.comp continuous_subtype_val⟩,
            ⟨f.1, f.2, fun _ ↦ rfl⟩⟩)
        choose idx_k hidx_k using fun k : ℕ ↦ (hseqK ▸ hu_mem k : u_seq k ∈ range seqK)
        have hpt_K : ∀ u : K, Tendsto (fun k ↦ f_rep (idx_k k) u.1) atTop (𝓝 (f.1 u.1)) :=
          fun u ↦ by
            have h1 : ∀ k, f_rep (idx_k k) u.1 = ((u_seq k).1 : C(K, ℝ)) u := fun k ↦ by
              rw [← hf_rep_eq (idx_k k) u]
              exact congr_arg (fun z : S_K ↦ (z.1 : C(K, ℝ)) u) (hidx_k k)
            simp_rw [h1]
            exact tendsto_nhds.2 fun U hU hy ↦
              (ContinuousMap.tendsto_nhds_compactOpen.1
                (continuous_subtype_val.continuousAt.tendsto.comp hu_tend))
                {u} isCompact_singleton U hU (by simp [MapsTo, hy]) |>.mono
                fun _ ha ↦ ha (mem_singleton u)
        have hemp_t : Tendsto (fun k ↦
            ProbabilityTheory.empiricalExpectation x (f_rep (idx_k k)))
            atTop (𝓝 (ProbabilityTheory.empiricalExpectation x f.1)) := by
          simp only [ProbabilityTheory.empiricalExpectation_def]
          exact (((continuous_finsetSum Finset.univ fun i _ ↦
            continuous_apply i).continuousAt.tendsto.comp
              (tendsto_pi_nhds.2 fun i ↦ hpt_K ⟨x i, hxK i⟩)).const_mul _)
        have hint_t := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun k ↦ (hf_rep_UK (idx_k k)).1.continuous.aestronglyMeasurable)
          (integrable_const 1)
          (fun k ↦ haeK.mono fun u hu ↦ by
            rw [Real.norm_eq_abs]
            simpa [Analysis.euclideanPartialDeriv_zero] using
              (hUK_sub (hf_rep_UK (idx_k k))).2 0 (by simp) u hu)
          (haeK.mono fun u hu ↦ hpt_K ⟨u, hu⟩)
        exact le_of_tendsto (hemp_t.sub hint_t)
          (Eventually.of_forall fun k ↦ le_ciSup hbdd_g (idx_k k))
      · have hle := le_ciSup (bddAbove_holderDualNorm s hK_comp hPKc hQx_Kc)
          ⟨f_rep m, hf_rep_UK m⟩
        rwa [hint_emp_eq (hf_rep_UK m).1.continuous] at hle
    have hnn_d := (holderDualNorm_properties s hK_comp hK_ne hPKc hQx_Kc hPKc).1
    rw [heq_d] at hnn_d
    refine ⟨heq_d, hnn_d, ?_, ?_⟩
    · exact ciSup_le fun m ↦ by
        rcases hbdd_g with ⟨_, _⟩
        have h0_le : ∀ u ∈ K, |f_rep m u| ≤ 1 := fun u hu ↦ by
          simpa [Analysis.euclideanPartialDeriv_zero] using
            (hUK_sub (hf_rep_UK m)).2 0 (by simp) u hu
        have h1 : |ProbabilityTheory.empiricalExpectation x (f_rep m)| ≤ 1 := by
          rw [ProbabilityTheory.empiricalExpectation_def, abs_mul, abs_inv, Nat.abs_cast]
          exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ h0_le (x i) (hxK i))) (by positivity)).trans_eq (by simp)
        have h2 : |∫ u, f_rep m u ∂P| ≤ 1 := by
          rw [← Real.norm_eq_abs]
          exact (norm_integral_le_of_norm_le_const (haeK.mono fun u hu ↦ by
            rw [Real.norm_eq_abs]; exact h0_le u hu)).trans_eq (by simp)
        linarith [le_abs_self
            (ProbabilityTheory.empiricalExpectation x (f_rep m) - ∫ u, f_rep m u ∂P),
          abs_sub (ProbabilityTheory.empiricalExpectation x (f_rep m)) (∫ u, f_rep m u ∂P)]
    · exact ciSup_le fun m ↦ (le_abs_self _).trans
        (ProbabilityTheory.abs_sub_le_empiricalSupDiscrepancy hbdd_SB (hUK_sub (hf_rep_UK m)))
  -- Integrability and expectation comparison
  have hint_g_μ : Integrable (fun ω ↦ (g_cnt (w ω)) ^ 2) μ :=
    (integrable_const 4).mono' ((hg_cnt_m.pow_const 2).comp hw_m).aestronglyMeasurable
      (hae_w_K.mono fun ω hω ↦ by
        obtain ⟨-, hnn, hle2, -⟩ := hdual_eq_on_K (w ω) hω
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith)
  have hae_eq_ω : (fun ω ↦ (holderDualNorm s K P
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)) ^ 2) =ᵐ[μ]
      fun ω ↦ (g_cnt (w ω)) ^ 2 :=
    hae_w_K.mono fun ω hω ↦ by
      dsimp only
      rw [empiricalMeasure_eq_fintype]
      exact congr_arg (· ^ 2) (hdual_eq_on_K (w ω) hω).1
  refine ⟨hint_g_μ.congr hae_eq_ω.symm, ?_⟩
  rw [integral_congr_ae hae_eq_ω]
  have hmap_int : ∫ ω, (g_cnt (w ω)) ^ 2 ∂μ =
      ∫ x, (g_cnt x) ^ 2 ∂Measure.pi (fun _ : κ ↦ P) := by
    rw [← hw_law, integral_map hw_m.aemeasurable (hg_cnt_m.pow_const 2).aestronglyMeasurable]
  rw [hmap_int]
  have hpi_bound := hsup (κ := κ) x₀ Metric.diam_nonneg hK_comp hK_conv hK_ne hK_box
    zero_lt_one P hPKc
  dsimp only [κ] at hpi_bound
  simp only [one_pow, mul_one, Fintype.card_fin] at hpi_bound
  -- Compare via `lintegral` on `Measure.pi`
  have hint_g_pi : Integrable (fun x ↦ (g_cnt x) ^ 2) (Measure.pi fun _ : κ ↦ P) :=
    (integrable_const 4).mono' (hg_cnt_m.pow_const 2).aestronglyMeasurable
      (hae_pi_K.mono fun x hx ↦ by
        obtain ⟨-, hnn, hle2, -⟩ := hdual_eq_on_K x hx
        rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith)
  -- Measurability & boundedness of `empiricalSupDiscrepancy P SBall` on `K^κ`
  have h0_SB : (0 : E → ℝ) ∈ SBall := hUK_sub h0_UK
  let S_SB : Set C(K, ℝ) := {φ | ∃ f ∈ SBall, ∀ u : K, φ u = f u.1}
  obtain ⟨D_SB, hDSB_cnt, hDSB_dense⟩ := TopologicalSpace.exists_countable_dense S_SB
  obtain ⟨seqSB, hseqSB⟩ := hDSB_cnt.exists_eq_range
    (hDSB_dense.nonempty_iff.2 ⟨⟨0, ⟨0, h0_SB, fun _ ↦ rfl⟩⟩⟩)
  choose f_sb hf_sb_mem hf_sb_eq using fun m : ℕ ↦ (seqSB m).2
  let h_sb (m : ℕ) : E → ℝ := K.indicator (f_sb m)
  have hm_hsb : Measurable (fun x : κ → E ↦
      ProbabilityTheory.empiricalSupDiscrepancy P (range h_sb) x) :=
    ProbabilityTheory.measurable_empiricalSupDiscrepancy P (countable_range h_sb)
      fun _ ⟨m, hEq⟩ ↦ hEq ▸ (hf_sb_mem m).1.continuous.measurable.indicator
        hK_comp.isClosed.measurableSet
  have hae_sb_eq : ∀ᵐ x ∂Measure.pi (fun _ : κ ↦ P),
      ProbabilityTheory.empiricalSupDiscrepancy P SBall x =
        ProbabilityTheory.empiricalSupDiscrepancy P (range h_sb) x ∧
      ProbabilityTheory.empiricalSupDiscrepancy P (range h_sb) x ≤ 2 := by
    filter_upwards [hae_pi_K] with x hxK
    have hbdd_h : BddAbove ((fun f : E → ℝ ↦
        |ProbabilityTheory.empiricalExpectation x f - ∫ u, f u ∂P|) '' range h_sb) := by
      refine ⟨2, ?_⟩; rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
      have hb : ∀ u, |h_sb m u| ≤ 1 := fun u ↦ by
        by_cases hu : u ∈ K
        · dsimp only [h_sb]; rw [Set.indicator_of_mem hu]
          simpa [Analysis.euclideanPartialDeriv_zero] using (hf_sb_mem m).2 0 (by simp) u hu
        · simp [h_sb, Set.indicator_of_notMem hu]
      have h1 : |ProbabilityTheory.empiricalExpectation x (h_sb m)| ≤ 1 := by
        rw [ProbabilityTheory.empiricalExpectation_def, abs_mul, abs_inv, Nat.abs_cast]
        exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ hb (x i))) (by positivity)).trans_eq (by simp)
      have h2 : |∫ u, h_sb m u ∂P| ≤ 1 := by
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_of_norm_le_const (ae_of_all P fun u ↦ by
          rw [Real.norm_eq_abs]; exact hb u)).trans_eq (by simp)
      linarith [abs_sub (ProbabilityTheory.empiricalExpectation x (h_sb m)) (∫ u, h_sb m u ∂P)]
    have hbdd_SB : BddAbove ((fun f : E → ℝ ↦
        |ProbabilityTheory.empiricalExpectation x f - ∫ u, f u ∂P|) '' SBall) := by
      refine ⟨2, ?_⟩; rintro _ ⟨f, hf, rfl⟩
      have h0_le : ∀ u ∈ K, |f u| ≤ 1 := fun u hu ↦ by
        simpa [Analysis.euclideanPartialDeriv_zero] using hf.2 0 (by simp) u hu
      have h1 : |ProbabilityTheory.empiricalExpectation x f| ≤ 1 := by
        rw [ProbabilityTheory.empiricalExpectation_def, abs_mul, abs_inv, Nat.abs_cast]
        exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ h0_le (x i) (hxK i))) (by positivity)).trans_eq (by simp)
      have h2 : |∫ u, f u ∂P| ≤ 1 := by
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_of_norm_le_const (haeK.mono fun u hu ↦ by
          rw [Real.norm_eq_abs]; exact h0_le u hu)).trans_eq (by simp)
      linarith [abs_sub (ProbabilityTheory.empiricalExpectation x f) (∫ u, f u ∂P)]
    have heq_s : ProbabilityTheory.empiricalSupDiscrepancy P SBall x =
        ProbabilityTheory.empiricalSupDiscrepancy P (range h_sb) x := by
      refine le_antisymm ?_ ?_
      · refine (ProbabilityTheory.empiricalSupDiscrepancy_le_iff
          (ProbabilityTheory.empiricalSupDiscrepancy_nonneg P (range h_sb) x) hbdd_SB).2
          fun f hf ↦ ?_
        obtain ⟨u_seq, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.1 (hDSB_dense
          ⟨⟨fun u ↦ f u.1, hf.1.continuous.comp continuous_subtype_val⟩, ⟨f, hf, fun _ ↦ rfl⟩⟩)
        choose idx_k hidx_k using fun k : ℕ ↦ (hseqSB ▸ hu_mem k : u_seq k ∈ range seqSB)
        have hpt_K : ∀ u : K, Tendsto (fun k ↦ h_sb (idx_k k) u.1) atTop (𝓝 (f u.1)) := fun u ↦ by
          have h1 : ∀ k, h_sb (idx_k k) u.1 = ((u_seq k).1 : C(K, ℝ)) u := fun k ↦ by
            change K.indicator (f_sb (idx_k k)) u.1 = _
            rw [Set.indicator_of_mem u.2, ← hf_sb_eq (idx_k k) u]
            exact congr_arg (fun z : S_SB ↦ (z.1 : C(K, ℝ)) u) (hidx_k k)
          simp_rw [h1]
          exact tendsto_nhds.2 fun U hU hy ↦
            (ContinuousMap.tendsto_nhds_compactOpen.1
              (continuous_subtype_val.continuousAt.tendsto.comp hu_tend))
              {u} isCompact_singleton U hU (by simp [MapsTo, hy]) |>.mono
              fun _ ha ↦ ha (mem_singleton u)
        have hemp_t : Tendsto (fun k ↦ ProbabilityTheory.empiricalExpectation x (h_sb (idx_k k)))
            atTop (𝓝 (ProbabilityTheory.empiricalExpectation x f)) := by
          simp only [ProbabilityTheory.empiricalExpectation_def]
          exact (((continuous_finsetSum Finset.univ fun i _ ↦
            continuous_apply i).continuousAt.tendsto.comp
              (tendsto_pi_nhds.2 fun i ↦ hpt_K ⟨x i, hxK i⟩)).const_mul _)
        have hint_t := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun k ↦ ((hf_sb_mem (idx_k k)).1.continuous.measurable.indicator
            hK_comp.isClosed.measurableSet).aestronglyMeasurable) (integrable_const 1)
          (fun k ↦ haeK.mono fun u hu ↦ by
            change ‖K.indicator (f_sb (idx_k k)) u‖ ≤ 1
            rw [Set.indicator_of_mem hu, Real.norm_eq_abs]
            simpa [Analysis.euclideanPartialDeriv_zero] using
              (hf_sb_mem (idx_k k)).2 0 (by simp) u hu)
          (haeK.mono fun u hu ↦ hpt_K ⟨u, hu⟩)
        exact le_of_tendsto (hemp_t.sub hint_t).abs (Eventually.of_forall fun k ↦
          ProbabilityTheory.abs_sub_le_empiricalSupDiscrepancy hbdd_h ⟨idx_k k, rfl⟩)
      · refine (ProbabilityTheory.empiricalSupDiscrepancy_le_iff
          (ProbabilityTheory.empiricalSupDiscrepancy_nonneg P SBall x) hbdd_h).2 ?_
        rintro _ ⟨m, rfl⟩
        have hemp : ProbabilityTheory.empiricalExpectation x (h_sb m) =
            ProbabilityTheory.empiricalExpectation x (f_sb m) := by
          simp only [ProbabilityTheory.empiricalExpectation_def]; congr 1
          exact Finset.sum_congr rfl fun i _ ↦ Set.indicator_of_mem (hxK i) _
        have hint : ∫ u, h_sb m u ∂P = ∫ u, f_sb m u ∂P :=
          integral_congr_ae (haeK.mono fun u hu ↦ Set.indicator_of_mem hu _)
        rw [hemp, hint]
        exact ProbabilityTheory.abs_sub_le_empiricalSupDiscrepancy hbdd_SB (hf_sb_mem m)
    refine ⟨heq_s, (ProbabilityTheory.empiricalSupDiscrepancy_le_iff (by norm_num) hbdd_h).2 ?_⟩
    rintro _ ⟨m, rfl⟩
    have hb : ∀ u, |h_sb m u| ≤ 1 := fun u ↦ by
      by_cases hu : u ∈ K
      · change |K.indicator (f_sb m) u| ≤ 1; rw [Set.indicator_of_mem hu]
        simpa [Analysis.euclideanPartialDeriv_zero] using (hf_sb_mem m).2 0 (by simp) u hu
      · simp [h_sb, Set.indicator_of_notMem hu]
    have h1 : |ProbabilityTheory.empiricalExpectation x (h_sb m)| ≤ 1 := by
      rw [ProbabilityTheory.empiricalExpectation_def, abs_mul, abs_inv, Nat.abs_cast]
      exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ hb (x i))) (by positivity)).trans_eq (by simp)
    have h2 : |∫ u, h_sb m u ∂P| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (ae_of_all P fun u ↦ by
        rw [Real.norm_eq_abs]; exact hb u)).trans_eq (by simp)
    linarith [abs_sub (ProbabilityTheory.empiricalExpectation x (h_sb m)) (∫ u, h_sb m u ∂P)]
  have hint_SB_pi : Integrable (fun x ↦
      (ProbabilityTheory.empiricalSupDiscrepancy P SBall x) ^ 2)
      (Measure.pi fun _ : κ ↦ P) := by
    have hint_hsb : Integrable (fun x ↦
        (ProbabilityTheory.empiricalSupDiscrepancy P (range h_sb) x) ^ 2)
        (Measure.pi fun _ : κ ↦ P) :=
      (integrable_const 4).mono' (hm_hsb.pow_const 2).aestronglyMeasurable
        (hae_sb_eq.mono fun x hx ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hnn := ProbabilityTheory.empiricalSupDiscrepancy_nonneg P (range h_sb) x
          nlinarith [hx.2])
    exact hint_hsb.congr (hae_sb_eq.mono fun x hx ↦ congr_arg (· ^ 2) hx.1.symm)
  exact (integral_mono_ae hint_g_pi hint_SB_pi
    (hae_pi_K.mono fun x hxK ↦ by
      obtain ⟨-, hnn, -, hle⟩ := hdual_eq_on_K x hxK
      exact pow_le_pow_left₀ hnn hle 2)).trans hpi_bound

/-! ### 2. Quadratic Concavity (`Lemma:cuadratic`), Lipschitz Difference, and `L^2` -/

private lemma exp_ge_quadratic_lower (t : ℝ) :
    1 + t + (1 / 2 : ℝ) * Real.exp (-|t|) * t ^ 2 ≤ Real.exp t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
      let ψ : ℝ → ℝ := fun u ↦ Real.exp u - (1 + u + u ^ 2 / 2)
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp
      · have hder : ∀ u, HasDerivAt ψ (Real.exp u - (1 + u)) u := fun u ↦ by
          have hd : HasDerivAt (fun v : ℝ ↦ 1 + v + v ^ 2 / 2) (0 + 1 + 2 * u / 2) u :=
            (((hasDerivAt_const u 1).add (hasDerivAt_id u)).add
              (((hasDerivAt_id u).pow 2).div_const 2 |> fun h ↦ by simpa using h))
          exact (Real.hasDerivAt_exp u).sub (by convert hd using 1; ring)
        obtain ⟨c, ⟨hc0, _⟩, hslope⟩ := exists_hasDerivAt_eq_slope ψ _ ht_pos
          (fun u _ ↦ (hder u).continuousAt.continuousWithinAt)
          (fun u _ ↦ hder u)
        have hpos_d : 0 ≤ Real.exp c - (1 + c) := by linarith [Real.add_one_le_exp c]
        rw [hslope, div_nonneg_iff] at hpos_d
        have hψ0 : ψ 0 = 0 := by simp [ψ]
        have hψt : 0 ≤ ψ t := by
          rcases hpos_d with ⟨h_num, _⟩ | ⟨_, h_den⟩
          · linarith
          · linarith
        dsimp only [ψ] at hψt; linarith
    have hmul : (1 / 2 : ℝ) * Real.exp (-t) * t ^ 2 ≤ t ^ 2 / 2 := by
      nlinarith [sq_nonneg t]
    linarith
  · let s := -t
    have hs : 0 ≤ s := by dsimp only [s]; linarith
    have habs : |t| = s := abs_of_nonpos ht
    rw [habs, show t = -s by dsimp only [s]; ring]
    rcases eq_or_lt_of_le hs with h0 | hs_pos
    · rw [← h0]; simp
    · let φ : ℝ → ℝ := fun u ↦ 1 - (1 - u) * Real.exp u - u ^ 2 / 2
      have hder : ∀ u, HasDerivAt φ (u * (Real.exp u - 1)) u := fun u ↦ by
        have hd1 := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).mul
          (Real.hasDerivAt_exp u)
        have hd2 := ((hasDerivAt_id u).pow 2).div_const 2
        exact (((hasDerivAt_const u (1 : ℝ)).sub hd1).sub hd2).congr_deriv
          (by dsimp only [Pi.sub_apply, id_eq]; ring)
      obtain ⟨c, ⟨hc0, _⟩, hslope⟩ := exists_hasDerivAt_eq_slope φ _ hs_pos
        (fun u _ ↦ (hder u).continuousAt.continuousWithinAt)
        (fun u _ ↦ hder u)
      have hc_nn : 0 ≤ c * (Real.exp c - 1) :=
        mul_nonneg hc0.le (by linarith [Real.one_le_exp hc0.le])
      rw [hslope] at hc_nn
      have hφ0 : φ 0 = 0 := by simp [φ]
      have hφs : 0 ≤ φ s := by
        have := mul_nonneg hc_nn hs_pos.le
        rw [sub_zero, div_mul_cancel₀ _ hs_pos.ne', hφ0, sub_zero] at this
        exact this
      dsimp only [φ] at hφs
      have hmul := mul_le_mul_of_nonneg_right hφs (Real.exp_nonneg (-s))
      rw [zero_mul] at hmul
      have hexp_can : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
      have hexpand : (1 - (1 - s) * Real.exp s - s ^ 2 / 2) * Real.exp (-s) =
          Real.exp (-s) - (1 - s + (1 / 2 : ℝ) * Real.exp (-s) * (-s) ^ 2) := by
        calc (1 - (1 - s) * Real.exp s - s ^ 2 / 2) * Real.exp (-s)
          _ = Real.exp (-s) - (1 - s) * (Real.exp s * Real.exp (-s)) -
                (1 / 2 : ℝ) * Real.exp (-s) * s ^ 2 := by ring
          _ = Real.exp (-s) - (1 - s + (1 / 2 : ℝ) * Real.exp (-s) * (-s) ^ 2) := by
                rw [hexp_can]; ring
      linarith

/-- **Lemma 4.4** (, `sinkhornFINAL.tex:610–616`): strong concavity of the
dual objective $L$ at the optimal potential $h^*(x, y) = f^*(x) + g^*(y)$ with respect to
$L^2(d\pi^*)$. -/
theorem potential_dual_quadratic_upper {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {P Q Pn : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure Pn]
    (hPΩ : P Ωᶜ = 0) (hQΩ : Q Ωᶜ = 0) (hPnΩ : Pn Ωᶜ = 0)
    {f g fn gn : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : IsOptimalPotentialPair 1 P Q f g)
    (hfgn : IsOptimalPotentialPair 1 Pn Q fn gn) :
    let h_star : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z ↦ f z.1 + g z.2;
    let h_emp : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z ↦ fn z.1 + gn z.2;
    let M := sSup ((fun z ↦ |h_emp z - h_star z|) '' (Ω ×ˢ Ω));
    entropicDualObjective 1 P Q fn gn - entropicDualObjective 1 P Q f g ≤
      -(1 / 2 : ℝ) * Real.exp (-M) *
        ∫ z, (h_emp z - h_star z) ^ 2 ∂optimalGibbsPlan 1 P Q f g := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨_, _, hreg⟩ := compact_potential_regularity (d := d) 0
  obtain ⟨hΩ_ne, hf_c, hg_c, -⟩ := hreg hΩ hPΩ hQΩ hfg
  obtain ⟨-, hfn_c, hgn_c, -⟩ := hreg hΩ hPnΩ hQΩ hfgn
  let h_star : E × E → ℝ := fun z ↦ f z.1 + g z.2
  let h_emp : E × E → ℝ := fun z ↦ fn z.1 + gn z.2
  let M := sSup ((fun z ↦ |h_emp z - h_star z|) '' (Ω ×ˢ Ω))
  have hdiff_c : Continuous (fun z : E × E ↦ |h_emp z - h_star z|) :=
    (((hfn_c.continuous.comp continuous_fst).add (hgn_c.continuous.comp continuous_snd)).sub
      ((hf_c.continuous.comp continuous_fst).add (hg_c.continuous.comp continuous_snd))).abs
  have hbdd_M : BddAbove ((fun z ↦ |h_emp z - h_star z|) '' (Ω ×ˢ Ω)) :=
    ((hΩ.prod hΩ).image hdiff_c).bddAbove
  have hP_ae : ∀ᵐ x ∂P, x ∈ Ω := by rwa [ae_iff]
  have hQ_ae : ∀ᵐ y ∂Q, y ∈ Ω := by rwa [ae_iff]
  have hPQ_ae : ∀ᵐ z ∂P.prod Q, z ∈ Ω ×ˢ Ω := by
    have hsub : (Ω ×ˢ Ω)ᶜ ⊆ (Ωᶜ ×ˢ univ) ∪ (univ ×ˢ Ωᶜ) := fun z hz ↦ by
      simp only [mem_compl_iff, mem_prod, not_and_or] at hz
      exact hz.imp (fun h ↦ ⟨h, trivial⟩) (fun h ↦ ⟨trivial, h⟩)
    rw [ae_iff]
    exact measure_mono_null hsub (measure_union_null
      (by rw [Measure.prod_prod, hPΩ, zero_mul])
      (by rw [Measure.prod_prod, hQΩ, mul_zero]))
  -- Integrability of Gibbs kernels on `P.prod Q`
  have hfg_opt := hfg
  rw [isOptimalPotentialPair_iff] at hfg hfgn
  have hrow_n : ∀ x, ∫ y, Real.exp (fn x + gn y - ‖x - y‖ ^ 2 / 2) ∂Q = 1 := fun x ↦ by
    simpa using (hfgn.2.2.2.2.1 x).2
  have hrow_s : ∀ x, ∫ y, Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) ∂Q = 1 := fun x ↦ by
    simpa using (hfg.2.2.2.2.1 x).2
  have hexp_n_c : Continuous (fun z : E × E ↦ Real.exp (fn z.1 + gn z.2 - ‖z.1 - z.2‖ ^ 2 / 2)) :=
    Real.continuous_exp.comp
      (((hfn_c.continuous.comp continuous_fst).add (hgn_c.continuous.comp continuous_snd)).sub
        (((continuous_fst.sub continuous_snd).norm.pow 2).div_const 2))
  have hexp_s_c : Continuous (fun z : E × E ↦ Real.exp (f z.1 + g z.2 - ‖z.1 - z.2‖ ^ 2 / 2)) :=
    Real.continuous_exp.comp
      (((hf_c.continuous.comp continuous_fst).add (hg_c.continuous.comp continuous_snd)).sub
        (((continuous_fst.sub continuous_snd).norm.pow 2).div_const 2))
  have hexp_n_int : Integrable (fun z : E × E ↦
      Real.exp (fn z.1 + gn z.2 - ‖z.1 - z.2‖ ^ 2 / 2)) (P.prod Q) := by
    refine ⟨hexp_n_c.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have heq : (∫⁻ z, ‖Real.exp (fn z.1 + gn z.2 - ‖z.1 - z.2‖ ^ 2 / 2)‖ₑ ∂P.prod Q) =
        ∫⁻ z, ENNReal.ofReal (Real.exp (fn z.1 + gn z.2 - ‖z.1 - z.2‖ ^ 2 / 2)) ∂P.prod Q :=
      lintegral_congr fun _ ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_nonneg _)]
    rw [heq, lintegral_prod _ hexp_n_c.measurable.ennreal_ofReal.aemeasurable]
    have hr1 : ∀ x, ∫⁻ y, ENNReal.ofReal (Real.exp (fn x + gn y - ‖x - y‖ ^ 2 / 2)) ∂Q = 1 :=
      fun x ↦ by
        have hi : Integrable (fun y ↦ Real.exp (fn x + gn y - ‖x - y‖ ^ 2 / 2)) Q := by
          simpa using (hfgn.2.2.2.2.1 x).1
        rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
          hrow_n x, ENNReal.ofReal_one]
    rw [lintegral_congr hr1, lintegral_const, measure_univ, mul_one]; exact ENNReal.one_lt_top
  have hexp_s_int : Integrable (fun z : E × E ↦
      Real.exp (f z.1 + g z.2 - ‖z.1 - z.2‖ ^ 2 / 2)) (P.prod Q) := by
    refine ⟨hexp_s_c.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have heq : (∫⁻ z, ‖Real.exp (f z.1 + g z.2 - ‖z.1 - z.2‖ ^ 2 / 2)‖ₑ ∂P.prod Q) =
        ∫⁻ z, ENNReal.ofReal (Real.exp (f z.1 + g z.2 - ‖z.1 - z.2‖ ^ 2 / 2)) ∂P.prod Q :=
      lintegral_congr fun _ ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_nonneg _)]
    rw [heq, lintegral_prod _ hexp_s_c.measurable.ennreal_ofReal.aemeasurable]
    have hr1 : ∀ x, ∫⁻ y, ENNReal.ofReal (Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2)) ∂Q = 1 :=
      fun x ↦ by
        have hi : Integrable (fun y ↦ Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2)) Q := by
          simpa using (hfg.2.2.2.2.1 x).1
        rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
          hrow_s x, ENNReal.ofReal_one]
    rw [lintegral_congr hr1, lintegral_const, measure_univ, mul_one]; exact ENNReal.one_lt_top
  rw [entropicDualObjective_one_eq hexp_n_int, entropicDualObjective_one_eq hexp_s_int]
  let π_s := optimalGibbsPlan 1 P Q f g
  have hπ_cpl := (optimalGibbsPlan_isCoupling_and_minimizes one_ne_zero hfg_opt).1
  have : IsProbabilityMeasure π_s :=
    ⟨by rw [← univ_prod_univ, hπ_cpl.measure_prod_univ MeasurableSet.univ, measure_univ]⟩
  have hgibbs_eq : TauCeti.entropicGibbsFactor quadraticTransportCost 1 f g =
      fun z ↦ Real.exp (f z.1 + g z.2 - ‖z.1 - z.2‖ ^ 2 / 2) := funext fun z ↦ by
    rw [TauCeti.entropicGibbsFactor_of_ne_top (quadraticTransportCost_ne_top z),
      quadraticTransportCost_def, ENNReal.toReal_ofReal (by positivity), NNReal.coe_one, div_one]
  -- Rewrite integral wrt `π_s` via `integral_withDensity_eq_integral_smul`
  have hint_π_eq : ∀ {φ : E × E → ℝ}, Continuous φ →
      Integrable (fun z ↦ Real.exp (f z.1 + g z.2 - ‖z.1 - z.2‖ ^ 2 / 2) * φ z) (P.prod Q) →
      Integrable φ π_s ∧
      ∫ z, φ z ∂π_s =
        ∫ z, Real.exp (f z.1 + g z.2 - ‖z.1 - z.2‖ ^ 2 / 2) * φ z ∂P.prod Q := by
    intro φ hφ_c hint_prod
    have hm_wd : Measurable (fun z ↦
        ENNReal.ofReal (TauCeti.entropicGibbsFactor quadraticTransportCost 1 f g z)) := by
      rw [hgibbs_eq]; exact hexp_s_c.measurable.ennreal_ofReal
    have hlt_top : ∀ᵐ z ∂P.prod Q,
        ENNReal.ofReal (TauCeti.entropicGibbsFactor quadraticTransportCost 1 f g z) < ⊤ :=
      ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    have hint_wd : Integrable φ π_s := by
      dsimp only [π_s]
      rw [optimalGibbsPlan_def, integrable_withDensity_iff hm_wd hlt_top]
      refine hint_prod.congr (ae_of_all _ fun z ↦ ?_)
      simp only [hgibbs_eq, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
      exact mul_comm _ _
    refine ⟨hint_wd, ?_⟩
    dsimp only [π_s]
    rw [optimalGibbsPlan_def, integral_withDensity_eq_integral_toReal_smul hm_wd hlt_top φ]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [hgibbs_eq, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]
  -- Boundedness on `Ω ×ˢ Ω` gives integrability of polynomial×gibbs products
  obtain ⟨B_all, hB_all⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ Ω ×ˢ Ω,
      |h_emp z| ≤ B ∧ |h_star z| ≤ B ∧ |h_emp z - h_star z| ≤ B := by
    let c1 : E × E → ℝ := fun z ↦ |h_emp z| + |h_star z| + |h_emp z - h_star z|
    have hc1 : Continuous c1 :=
      (((hfn_c.continuous.comp continuous_fst).add
        (hgn_c.continuous.comp continuous_snd)).abs.add
       ((hf_c.continuous.comp continuous_fst).add
        (hg_c.continuous.comp continuous_snd)).abs).add hdiff_c
    obtain ⟨z_m, hz_m, hm⟩ := (hΩ.prod hΩ).exists_isMaxOn (hΩ_ne.prod hΩ_ne) hc1.continuousOn
    refine ⟨c1 z_m, by dsimp only [c1]; positivity, fun z hz ↦ ?_⟩
    have hle := isMaxOn_iff.1 hm z hz
    dsimp only [c1] at hle ⊢
    exact ⟨by linarith [abs_nonneg (h_star z), abs_nonneg (h_emp z - h_star z)],
      by linarith [abs_nonneg (h_emp z), abs_nonneg (h_emp z - h_star z)],
      by linarith [abs_nonneg (h_emp z), abs_nonneg (h_star z)]⟩
  have hprod_int_bdd : ∀ {φ : E × E → ℝ}, Continuous φ →
      (∃ C : ℝ, ∀ z ∈ Ω ×ˢ Ω, |φ z| ≤ C) →
      Integrable (fun z ↦ Real.exp (f z.1 + g z.2 - ‖z.1 - z.2‖ ^ 2 / 2) * φ z) (P.prod Q) := by
    intro φ hφ_c ⟨C, hC⟩
    exact (hexp_s_int.mul_const (max 0 C)).mono'
      (hexp_s_c.mul hφ_c).aestronglyMeasurable
      (hPQ_ae.mono fun z hz ↦ by
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((hC z hz).trans (le_max_right 0 C)) (Real.exp_nonneg _))
  have hπ_ae_Ω : ∀ᵐ z ∂π_s, z ∈ Ω ×ˢ Ω := by
    dsimp only [π_s]
    rw [optimalGibbsPlan_def]
    exact withDensity_absolutelyContinuous (P.prod Q) _ hPQ_ae
  -- Marginal expectations of `h_emp` and `h_star` under `π_s`
  have hm_fst : π_s.map Prod.fst = P := hπ_cpl.measurePreserving_fst.map_eq
  have hm_snd : π_s.map Prod.snd = Q := hπ_cpl.measurePreserving_snd.map_eq
  have hint_hemp_π : Integrable h_emp π_s ∧
      ∫ z, h_emp z ∂π_s = ∫ x, fn x ∂P + ∫ y, gn y ∂Q := by
    have hf1 : Integrable (fun z : E × E ↦ fn z.1) π_s := by
      have hi : Integrable fn (π_s.map Prod.fst) := by
        rw [hm_fst]
        exact (integrable_const (sSup ((fun x ↦ |fn x|) '' Ω))).mono'
          hfn_c.continuous.aestronglyMeasurable
          (hP_ae.mono fun x hx ↦ by
            rw [Real.norm_eq_abs]
            exact le_csSup (hΩ.image hfn_c.continuous.abs).bddAbove ⟨x, hx, rfl⟩)
      exact (integrable_map_measure hfn_c.continuous.aestronglyMeasurable
        measurable_fst.aemeasurable).1 hi
    have hg1 : Integrable (fun z : E × E ↦ gn z.2) π_s := by
      have hi : Integrable gn (π_s.map Prod.snd) := by rw [hm_snd]; exact hfgn.2.2.2.1
      exact (integrable_map_measure hgn_c.continuous.aestronglyMeasurable
        measurable_snd.aemeasurable).1 hi
    refine ⟨hf1.add hg1, ?_⟩
    change ∫ z, (fn z.1 + gn z.2) ∂π_s = _
    rw [integral_add hf1 hg1,
      ← integral_map measurable_fst.aemeasurable hfn_c.continuous.aestronglyMeasurable,
      ← integral_map measurable_snd.aemeasurable hgn_c.continuous.aestronglyMeasurable,
      hm_fst, hm_snd]
  have hint_hstar_π : Integrable h_star π_s ∧
      ∫ z, h_star z ∂π_s = ∫ x, f x ∂P + ∫ y, g y ∂Q := by
    have hf1 : Integrable (fun z : E × E ↦ f z.1) π_s := by
      have hi : Integrable f (π_s.map Prod.fst) := by rw [hm_fst]; exact hfg.2.2.1
      exact (integrable_map_measure hf_c.continuous.aestronglyMeasurable
        measurable_fst.aemeasurable).1 hi
    have hg1 : Integrable (fun z : E × E ↦ g z.2) π_s := by
      have hi : Integrable g (π_s.map Prod.snd) := by rw [hm_snd]; exact hfg.2.2.2.1
      exact (integrable_map_measure hg_c.continuous.aestronglyMeasurable
        measurable_snd.aemeasurable).1 hi
    refine ⟨hf1.add hg1, ?_⟩
    change ∫ z, (f z.1 + g z.2) ∂π_s = _
    rw [integral_add hf1 hg1,
      ← integral_map measurable_fst.aemeasurable hf_c.continuous.aestronglyMeasurable,
      ← integral_map measurable_snd.aemeasurable hg_c.continuous.aestronglyMeasurable,
      hm_fst, hm_snd]
  -- Express `∫ exp(fn + gn - ...) d(P.prod Q)` as `∫ exp(h_emp - h_star) dπ_s`
  have hsub_c : Continuous (fun z : E × E ↦ h_emp z - h_star z) :=
    ((hfn_c.continuous.comp continuous_fst).add (hgn_c.continuous.comp continuous_snd)).sub
      ((hf_c.continuous.comp continuous_fst).add (hg_c.continuous.comp continuous_snd))
  have hexp_diff_π := hint_π_eq (Real.continuous_exp.comp hsub_c)
    (hprod_int_bdd (Real.continuous_exp.comp hsub_c)
      ⟨Real.exp B_all, fun z hz ↦ by
        change |Real.exp (h_emp z - h_star z)| ≤ Real.exp B_all
        rw [abs_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans (hB_all.2 z hz).2.2)⟩)
  have hexp_n_eq_π : ∫ z, Real.exp (fn z.1 + gn z.2 - ‖z.1 - z.2‖ ^ 2 / 2) ∂P.prod Q =
      ∫ z, Real.exp (h_emp z - h_star z) ∂π_s := by
    change _ = ∫ z, (Real.exp ∘ fun w ↦ h_emp w - h_star w) z ∂π_s
    rw [hexp_diff_π.2]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [Function.comp_apply, h_emp, h_star]
    rw [← Real.exp_add]; congr 1; ring
  have hexp_s_eq1 : ∫ z, Real.exp (f z.1 + g z.2 - ‖z.1 - z.2‖ ^ 2 / 2) ∂P.prod Q = 1 := by
    rw [integral_prod _ hexp_s_int, integral_congr_ae (ae_of_all _ hrow_s), integral_const]
    have h1 : P.real univ = 1 := by simp
    rw [smul_eq_mul, h1, one_mul]
  have hsq_π := hint_π_eq (hsub_c.pow 2)
    (hprod_int_bdd (hsub_c.pow 2)
      ⟨B_all ^ 2, fun z hz ↦ by
        change |(h_emp z - h_star z) ^ 2| ≤ B_all ^ 2
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB_all.2 z hz).2.2 2 |> fun h ↦ by
          rwa [sq_abs] at h⟩)
  have hsub_int : Integrable (fun z ↦ h_emp z - h_star z) π_s := hint_hemp_π.1.sub hint_hstar_π.1
  have hsq_int_π : Integrable (fun z ↦ (h_emp z - h_star z) ^ 2) π_s := hsq_π.1
  have hlow_ae : (fun z : E × E ↦ 1 + (h_emp z - h_star z) +
      (1 / 2 : ℝ) * Real.exp (-M) * (h_emp z - h_star z) ^ 2) ≤ᵐ[π_s]
      fun z ↦ Real.exp (h_emp z - h_star z) :=
    hπ_ae_Ω.mono fun z hz ↦ by
      have hM_le : |h_emp z - h_star z| ≤ M := le_csSup hbdd_M ⟨z, hz, rfl⟩
      have hexp_M : Real.exp (-M) ≤ Real.exp (-|h_emp z - h_star z|) :=
        Real.exp_le_exp.2 (neg_le_neg hM_le)
      have h1 := exp_ge_quadratic_lower (h_emp z - h_star z)
      have h2 : (1 / 2 : ℝ) * Real.exp (-M) * (h_emp z - h_star z) ^ 2 ≤
          (1 / 2 : ℝ) * Real.exp (-|h_emp z - h_star z|) * (h_emp z - h_star z) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_M (by norm_num)) (sq_nonneg _)
      linarith
  have hint_12 : Integrable (fun z ↦ 1 + (h_emp z - h_star z)) π_s :=
    (integrable_const 1).add hsub_int
  have hint_3 : Integrable (fun z ↦ (1 / 2 : ℝ) * Real.exp (-M) * (h_emp z - h_star z) ^ 2) π_s :=
    hsq_int_π.const_mul _
  have hint_ineq := integral_mono_ae (hint_12.add hint_3) hexp_diff_π.1 hlow_ae
  change ∫ z, ((1 + (h_emp z - h_star z)) +
      (1 / 2 : ℝ) * Real.exp (-M) * (h_emp z - h_star z) ^ 2) ∂π_s ≤
      ∫ z, Real.exp (h_emp z - h_star z) ∂π_s at hint_ineq
  rw [integral_add hint_12 hint_3, integral_add (integrable_const 1) hsub_int,
      integral_sub hint_hemp_π.1 hint_hstar_π.1, integral_const_mul, integral_const] at hint_ineq
  have h1_u : π_s.real univ = 1 := by simp
  rw [smul_eq_mul, h1_u, one_mul, hint_hemp_π.2, hint_hstar_π.2] at hint_ineq
  rw [hexp_n_eq_π, hexp_s_eq1]
  change _ ≤ -(1 / 2 : ℝ) * Real.exp (-M) * ∫ z, (h_emp z - h_star z) ^ 2 ∂π_s
  linarith

/-- **Lemma 4.5** (, `sinkhornFINAL.tex:639–670`): exact dual-difference
identity and $\mathcal{C}^s_1(\Omega)$ Lipschitz bound for $L_n(h_n) - L(h_n) - L_n(h^*) +
L(h^*)$. -/
theorem potential_dual_diff_lipschitz {d : ℕ} [NeZero d] (s : ℕ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {P Q Pn : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure Pn]
    (hPΩ : P Ωᶜ = 0) (hQΩ : Q Ωᶜ = 0) (hPnΩ : Pn Ωᶜ = 0)
    {f g fn gn : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : IsOptimalPotentialPair 1 P Q f g)
    (hfgn : IsOptimalPotentialPair 1 Pn Q fn gn) :
    entropicDualObjective 1 Pn Q fn gn - entropicDualObjective 1 P Q fn gn -
      entropicDualObjective 1 Pn Q f g + entropicDualObjective 1 P Q f g =
      (∫ x, (fn x - f x) ∂Pn - ∫ x, (fn x - f x) ∂P) ∧
    entropicDualObjective 1 Pn Q fn gn - entropicDualObjective 1 P Q fn gn -
      entropicDualObjective 1 Pn Q f g + entropicDualObjective 1 P Q f g ≤
      holderDualNorm s Ω P Pn * holderSmoothNorm s Ω (fn - f) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨_, _, hreg⟩ := compact_potential_regularity (d := d) 0
  obtain ⟨hΩ_ne, hf_c, hg_c, -⟩ := hreg hΩ hPΩ hQΩ hfg
  obtain ⟨-, hfn_c, hgn_c, -⟩ := hreg hΩ hPnΩ hQΩ hfgn
  rw [isOptimalPotentialPair_iff] at hfg hfgn
  -- Whenever `(u, v)` has row integral `∫ exp(u x + v y - ‖x - y‖² / 2) dQ(y) = 1` for all `x`,
  -- its product integral against `M.prod Q` is `1` for EVERY probability measure `M`!
  have hdual_eval : ∀ (M : Measure E) [IsProbabilityMeasure M], M Ωᶜ = 0 →
      ∀ {u v : E → ℝ}, ContDiff ℝ (⊤ : ℕ∞) u → ContDiff ℝ (⊤ : ℕ∞) v →
      (∀ x, Integrable (fun y ↦ Real.exp (u x + v y - ‖x - y‖ ^ 2 / 2)) Q ∧
        ∫ y, Real.exp (u x + v y - ‖x - y‖ ^ 2 / 2) ∂Q = 1) →
      Integrable u M ∧ Integrable v Q ∧
      entropicDualObjective 1 M Q u v = ∫ x, u x ∂M + ∫ y, v y ∂Q := by
    intro M _ hMΩ u v hu_c hv_c hrow
    have hM_ae : ∀ᵐ x ∂M, x ∈ Ω := by rwa [ae_iff]
    have hQ_ae : ∀ᵐ y ∂Q, y ∈ Ω := by rwa [ae_iff]
    have hu_int : Integrable u M :=
      (integrable_const (sSup ((fun x ↦ |u x|) '' Ω))).mono' hu_c.continuous.aestronglyMeasurable
        (hM_ae.mono fun x hx ↦ by
          rw [Real.norm_eq_abs]
          exact le_csSup (hΩ.image hu_c.continuous.abs).bddAbove ⟨x, hx, rfl⟩)
    have hv_int : Integrable v Q :=
      (integrable_const (sSup ((fun y ↦ |v y|) '' Ω))).mono' hv_c.continuous.aestronglyMeasurable
        (hQ_ae.mono fun y hy ↦ by
          rw [Real.norm_eq_abs]
          exact le_csSup (hΩ.image hv_c.continuous.abs).bddAbove ⟨y, hy, rfl⟩)
    have hexp_c : Continuous (fun z : E × E ↦ Real.exp (u z.1 + v z.2 - ‖z.1 - z.2‖ ^ 2 / 2)) :=
      Real.continuous_exp.comp
        (((hu_c.continuous.comp continuous_fst).add (hv_c.continuous.comp continuous_snd)).sub
          (((continuous_fst.sub continuous_snd).norm.pow 2).div_const 2))
    have hr_lint : ∀ x, ∫⁻ y, ENNReal.ofReal (Real.exp (u x + v y - ‖x - y‖ ^ 2 / 2)) ∂Q = 1 :=
      fun x ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (hrow x).1
          (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
          (hrow x).2, ENNReal.ofReal_one]
    have hexp_int : Integrable (fun z : E × E ↦
        Real.exp (u z.1 + v z.2 - ‖z.1 - z.2‖ ^ 2 / 2)) (M.prod Q) := by
      refine ⟨hexp_c.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_def]
      have heq : (∫⁻ z, ‖Real.exp (u z.1 + v z.2 - ‖z.1 - z.2‖ ^ 2 / 2)‖ₑ ∂M.prod Q) =
          ∫⁻ z, ENNReal.ofReal (Real.exp (u z.1 + v z.2 - ‖z.1 - z.2‖ ^ 2 / 2)) ∂M.prod Q :=
        lintegral_congr fun _ ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_nonneg _)]
      rw [heq, lintegral_prod _ hexp_c.measurable.ennreal_ofReal.aemeasurable,
        lintegral_congr hr_lint, lintegral_const, measure_univ, mul_one]
      exact ENNReal.one_lt_top
    have hexp_val : ∫ z, Real.exp (u z.1 + v z.2 - ‖z.1 - z.2‖ ^ 2 / 2) ∂M.prod Q = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
        hexp_c.aestronglyMeasurable,
        lintegral_prod _ hexp_c.measurable.ennreal_ofReal.aemeasurable,
        lintegral_congr hr_lint, lintegral_const, measure_univ, mul_one, ENNReal.toReal_one]
    refine ⟨hu_int, hv_int, ?_⟩
    rw [entropicDualObjective_one_eq hexp_int, hexp_val]; ring
  obtain ⟨hfn_Pn, hgn_Q, h1⟩ := hdual_eval Pn hPnΩ hfn_c hgn_c
    (fun x ↦ by simpa using hfgn.2.2.2.2.1 x)
  obtain ⟨hfn_P, -, h2⟩ := hdual_eval P hPΩ hfn_c hgn_c
    (fun x ↦ by simpa using hfgn.2.2.2.2.1 x)
  obtain ⟨hf_Pn, hg_Q, h3⟩ := hdual_eval Pn hPnΩ hf_c hg_c
    (fun x ↦ by simpa using hfg.2.2.2.2.1 x)
  obtain ⟨hf_P, -, h4⟩ := hdual_eval P hPΩ hf_c hg_c
    (fun x ↦ by simpa using hfg.2.2.2.2.1 x)
  have hid : entropicDualObjective 1 Pn Q fn gn - entropicDualObjective 1 P Q fn gn -
      entropicDualObjective 1 Pn Q f g + entropicDualObjective 1 P Q f g =
      ∫ x, (fn x - f x) ∂Pn - ∫ x, (fn x - f x) ∂P := by
    rw [h1, h2, h3, h4, integral_sub hfn_Pn hf_Pn, integral_sub hfn_P hf_P]; ring
  refine ⟨hid, hid.le.trans ?_⟩
  exact (le_abs_self _).trans ((holderDualNorm_properties s hΩ hΩ_ne hPΩ hPnΩ hQΩ).2.2.2
    ((hfn_c.sub hf_c).of_le (WithTop.coe_le_coe.2 le_top)))

/-- Marginal $L^2$ lower bound `\eqref{eq:boundfgh}` (`sinkhornFINAL.tex:752–763`): under
`\eqref{eq:expected0}`, $\|h_n - h^*\|_{L^2(d\pi^*)}^2 \ge e^{-\frac{3}{2} D_\Omega^2}
(\|f_n - f^*\|_{L^2(dP)}^2 + \|g_n - g^*\|_{L^2(dQ)}^2)$. -/
theorem gibbs_L2_ge_marginal_L2_sum {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {P Q Pn : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure Pn]
    (hPΩ : P Ωᶜ = 0) (hQΩ : Q Ωᶜ = 0) (hPnΩ : Pn Ωᶜ = 0)
    {f g fn gn : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : IsZeroMeanOptimalPotentialPair P Q f g)
    (hfgn : IsZeroMeanOptimalPotentialPair Pn Q fn gn) :
    Real.exp (-(3 / 2 : ℝ) * Metric.diam Ω ^ 2) *
      ((∫ x, (fn x - f x) ^ 2 ∂P) + ∫ y, (gn y - g y) ^ 2 ∂Q) ≤
      ∫ z, ((fn z.1 + gn z.2) - (f z.1 + g z.2)) ^ 2 ∂optimalGibbsPlan 1 P Q f g := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨_, _, hreg⟩ := compact_potential_regularity (d := d) 0
  obtain ⟨hΩ_ne, hf_c, hg_c, -⟩ := hreg hΩ hPΩ hQΩ hfg.1
  obtain ⟨-, hfn_c, hgn_c, -⟩ := hreg hΩ hPnΩ hQΩ hfgn.1
  have hP_ae : ∀ᵐ x ∂P, x ∈ Ω := by rwa [ae_iff]
  have hQ_ae : ∀ᵐ y ∂Q, y ∈ Ω := by rwa [ae_iff]
  have hPQ_ae : ∀ᵐ z ∂P.prod Q, z ∈ Ω ×ˢ Ω := by
    have hsub : (Ω ×ˢ Ω)ᶜ ⊆ (Ωᶜ ×ˢ univ) ∪ (univ ×ˢ Ωᶜ) := fun z hz ↦ by
      simp only [mem_compl_iff, mem_prod, not_and_or] at hz
      exact hz.imp (fun h ↦ ⟨h, trivial⟩) (fun h ↦ ⟨trivial, h⟩)
    rw [ae_iff]
    exact measure_mono_null hsub (measure_union_null
      (by rw [Measure.prod_prod, hPΩ, zero_mul])
      (by rw [Measure.prod_prod, hQΩ, mul_zero]))
  have hgibbs_eq : TauCeti.entropicGibbsFactor quadraticTransportCost 1 f g =
      fun z ↦ Real.exp (f z.1 + g z.2 - ‖z.1 - z.2‖ ^ 2 / 2) := funext fun z ↦ by
    rw [TauCeti.entropicGibbsFactor_of_ne_top (quadraticTransportCost_ne_top z),
      quadraticTransportCost_def, ENNReal.toReal_ofReal (by positivity), NNReal.coe_one, div_one]
  have hexp_c : Continuous (fun z : E × E ↦ Real.exp (f z.1 + g z.2 - ‖z.1 - z.2‖ ^ 2 / 2)) :=
    Real.continuous_exp.comp
      (((hf_c.continuous.comp continuous_fst).add (hg_c.continuous.comp continuous_snd)).sub
        (((continuous_fst.sub continuous_snd).norm.pow 2).div_const 2))
  have hm_wd : Measurable (fun z ↦
      ENNReal.ofReal (TauCeti.entropicGibbsFactor quadraticTransportCost 1 f g z)) := by
    rw [hgibbs_eq]; exact hexp_c.measurable.ennreal_ofReal
  have hlt_top : ∀ᵐ z ∂P.prod Q,
      ENNReal.ofReal (TauCeti.entropicGibbsFactor quadraticTransportCost 1 f g z) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  let sq_diff : E × E → ℝ := fun z ↦ ((fn z.1 + gn z.2) - (f z.1 + g z.2)) ^ 2
  have hsq_c : Continuous sq_diff :=
    (((hfn_c.continuous.comp continuous_fst).add (hgn_c.continuous.comp continuous_snd)).sub
      ((hf_c.continuous.comp continuous_fst).add (hg_c.continuous.comp continuous_snd))).pow 2
  -- Rewrite RHS as integral wrt `P.prod Q`
  rw [optimalGibbsPlan_def, integral_withDensity_eq_integral_toReal_smul hm_wd hlt_top sq_diff]
  have hrhs_eq : (∫ z, (ENNReal.ofReal
      (TauCeti.entropicGibbsFactor quadraticTransportCost 1 f g z)).toReal • sq_diff z ∂P.prod Q) =
      ∫ z, Real.exp (f z.1 + g z.2 - ‖z.1 - z.2‖ ^ 2 / 2) * sq_diff z ∂P.prod Q :=
    integral_congr_ae (ae_of_all _ fun z ↦ by
      simp only [hgibbs_eq, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul])
  rw [hrhs_eq]
  -- Integrability of `sq_diff` and `exp * sq_diff` on `P.prod Q`
  let M_sq := sSup (sq_diff '' (Ω ×ˢ Ω))
  have hsq_int : Integrable sq_diff (P.prod Q) :=
    (integrable_const M_sq).mono' hsq_c.aestronglyMeasurable
      (hPQ_ae.mono fun z hz ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact le_csSup ((hΩ.prod hΩ).image hsq_c).bddAbove ⟨z, hz, rfl⟩)
  have hrhs_int : Integrable
      (fun z ↦ Real.exp (f z.1 + g z.2 - ‖z.1 - z.2‖ ^ 2 / 2) * sq_diff z) (P.prod Q) := by
    let M_ex := sSup ((fun z : E × E ↦
      Real.exp (f z.1 + g z.2 - ‖z.1 - z.2‖ ^ 2 / 2) * sq_diff z) '' (Ω ×ˢ Ω))
    exact (integrable_const M_ex).mono' (hexp_c.mul hsq_c).aestronglyMeasurable
      (hPQ_ae.mono fun z hz ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
        exact le_csSup ((hΩ.prod hΩ).image (hexp_c.mul hsq_c)).bddAbove ⟨z, hz, rfl⟩)
  have hlow_ae : (fun z ↦ Real.exp (-(3 / 2 : ℝ) * Metric.diam Ω ^ 2) * sq_diff z) ≤ᵐ[P.prod Q]
      fun z ↦ Real.exp (f z.1 + g z.2 - ‖z.1 - z.2‖ ^ 2 / 2) * sq_diff z :=
    hPQ_ae.mono fun z ⟨hx, hy⟩ ↦ by
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
      have hsum := zeroMean_sum_sup_le hΩ hPΩ hQΩ hfg
        (subset_convexHull ℝ Ω hx) (subset_convexHull ℝ Ω hy)
      have hxy : ‖z.1 - z.2‖ ≤ Metric.diam Ω := by
        rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hΩ.isBounded hx hy
      have hxy2 : ‖z.1 - z.2‖ ^ 2 ≤ Metric.diam Ω ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hxy 2
      linarith [(abs_le.1 hsum).1]
  have hint_le := integral_mono_ae (hsq_int.const_mul _) hrhs_int hlow_ae
  rw [integral_const_mul] at hint_le
  -- Compute `∫ sq_diff d(P.prod Q)` using Tonelli/Fubini and `∫ (gn - g) dQ = 0`
  have hdf_int : Integrable (fun x ↦ fn x - f x) P :=
    (integrable_const (sSup ((fun x ↦ |fn x - f x|) '' Ω))).mono'
      (hfn_c.continuous.sub hf_c.continuous).aestronglyMeasurable
      (hP_ae.mono fun x hx ↦ by
        rw [Real.norm_eq_abs]
        exact le_csSup (hΩ.image (hfn_c.continuous.sub hf_c.continuous).abs).bddAbove
          ⟨x, hx, rfl⟩)
  have hdf2_int : Integrable (fun x ↦ (fn x - f x) ^ 2) P :=
    (integrable_const (sSup ((fun x ↦ (fn x - f x) ^ 2) '' Ω))).mono'
      ((hfn_c.continuous.sub hf_c.continuous).pow 2).aestronglyMeasurable
      (hP_ae.mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact le_csSup (hΩ.image ((hfn_c.continuous.sub hf_c.continuous).pow 2)).bddAbove
          ⟨x, hx, rfl⟩)
  have hdg_int : Integrable (fun y ↦ gn y - g y) Q :=
    ((isOptimalPotentialPair_iff 1 Pn Q fn gn).1 hfgn.1).2.2.2.1.sub
      ((isOptimalPotentialPair_iff 1 P Q f g).1 hfg.1).2.2.2.1
  have hdg2_int : Integrable (fun y ↦ (gn y - g y) ^ 2) Q :=
    (integrable_const (sSup ((fun y ↦ (gn y - g y) ^ 2) '' Ω))).mono'
      ((hgn_c.continuous.sub hg_c.continuous).pow 2).aestronglyMeasurable
      (hQ_ae.mono fun y hy ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact le_csSup (hΩ.image ((hgn_c.continuous.sub hg_c.continuous).pow 2)).bddAbove
          ⟨y, hy, rfl⟩)
  have hmean_dg : ∫ y, (gn y - g y) ∂Q = 0 := by
    rw [integral_sub ((isOptimalPotentialPair_iff 1 Pn Q fn gn).1 hfgn.1).2.2.2.1
      ((isOptimalPotentialPair_iff 1 P Q f g).1 hfg.1).2.2.2.1, hfgn.2, hfg.2, sub_self]
  have hprod_eval : ∫ z, sq_diff z ∂P.prod Q =
      (∫ x, (fn x - f x) ^ 2 ∂P) + ∫ y, (gn y - g y) ^ 2 ∂Q := by
    rw [integral_prod _ hsq_int]
    have hinner : ∀ x, ∫ y, sq_diff (x, y) ∂Q =
        (fn x - f x) ^ 2 + ∫ y, (gn y - g y) ^ 2 ∂Q := fun x ↦ by
      have heq_y : (fun y ↦ sq_diff (x, y)) =
          fun y ↦ ((fn x - f x) ^ 2 + (gn y - g y) ^ 2) + (2 * (fn x - f x)) * (gn y - g y) := by
        ext y; dsimp only [sq_diff]; ring
      have ht12 : Integrable (fun y ↦ (fn x - f x) ^ 2 + (gn y - g y) ^ 2) Q :=
        (integrable_const _).add hdg2_int
      have ht3 : Integrable (fun y ↦ (2 * (fn x - f x)) * (gn y - g y)) Q :=
        hdg_int.const_mul _
      rw [heq_y, integral_add ht12 ht3, integral_add (integrable_const _) hdg2_int,
        integral_const_mul, hmean_dg, mul_zero, add_zero, integral_const]
      have h1 : Q.real univ = 1 := by simp
      rw [smul_eq_mul, h1, one_mul]
    rw [integral_congr_ae (ae_of_all _ hinner),
      integral_add hdf2_int (integrable_const _), integral_const]
    have h1 : P.real univ = 1 := by simp
    rw [smul_eq_mul, h1, one_mul]
  rwa [hprod_eval] at hint_le


end Papers.arxiv_2204_09105
