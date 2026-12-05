module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Firas Laakom, Jenni Raitoharju, Nikolaos
   Passalis, Alexandros Iosifidis, Moncef Gabbouj, "Non-Linear Spectral Dimensionality Reduction
   Under Uncertainty", arXiv:2202.04678 (v1), https://arxiv.org/abs/2202.04678. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Symmetrization
public import Papers.arxiv_2202_04678.Objective

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Normed.Module.RademacherSum.Basic
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# Learning Guarantees and Rademacher Complexity Bounds for NGEU

Formalizes the Rademacher complexity learning guarantees from `arXiv:2202.04678v1` (Section III.B
"Learning Guarantees for NGEU" and Appendix A):
- Definition 1 (`\cite{bartlett2002rademacher}`) via
  `ProbabilityTheory.empiricalRademacherComplexity`.
- Theorem 4: upper bound by the expected GE Rademacher complexity over
  product draws $S \sim \bigotimes_{i=1}^N \mathbb{P}_i$, together with exact equality for Dirac
  distributions.
- Theorem 5: kernel-trace upper bound
  $\mathcal{R}_{\mathbb{S}}(\mathcal{F}) \le A \sqrt{\mathrm{Tr}(\mathbf{K})} / N$.
- Theorem 6: linear-kernel specialization with mean-Gram and trace-variance
  decomposition.

## Main declarations

- `ngeuHypothesisClass`, `geHypothesisClass`: RKHS linear hypothesis classes over distributions
  and base points.
- `integrable_empiricalRademacherComplexity_geHypothesisClass`: measurability and integrability of
  $S \mapsto \mathcal{R}_S(\mathcal{F}^{GE})$ via support-function Lipschitz continuity.
- `empiricalRademacherComplexity_ngeu_le_expect_ge`: Theorem 4.
- `empiricalRademacherComplexity_ngeu_dirac_eq`,
  `empiricalRademacherComplexity_ngeu_dirac_eq_expect_ge`: Dirac tightness equality (Theorem 4
  remark).
- `empiricalRademacherComplexity_ngeu_ball_le`: Theorem 5.
- `empiricalRademacherComplexity_linear_ngeu_ball_le`,
  `linearAug_rademacher_bound_le`: Theorem 6.

## Source correspondence

`my_bib.tex` (`arXiv:2202.04678v1`):
- Section III.B Definition 1 (`line 757`): `ProbabilityTheory.empiricalRademacherComplexity`.
- Theorem 4: `empiricalRademacherComplexity_ngeu_le_expect_ge`,
  `empiricalRademacherComplexity_ngeu_ball_le_expect_ge`,
  `empiricalRademacherComplexity_ngeu_dirac_eq`,
  `empiricalRademacherComplexity_ngeu_dirac_eq_expect_ge`.
- Theorem 5: `empiricalRademacherComplexity_ngeu_ball_le`.
- Theorem 6: `empiricalRademacherComplexity_linear_ngeu_ball_le`,
  `linearAug_rademacher_bound_le`.

## Formalization notes

None for the theorem statements (Theorem 6's bound holds for both the exact linear KME and the
variance-augmented linear kernel). See `Papers/arxiv_2202_04678/README.md` (`## Formalization
Notes`) for the proof-step diagonal note in Appendix A.
-/

public section

namespace Papers.arxiv_2202_04678

open MeasureTheory InnerProductSpace ProbabilityTheory Real
open scoped BigOperators InnerProductSpace

section HypothesisClasses

variable {χ : Type*} [MeasurableSpace χ]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [RKHS ℝ H χ ℝ]

/-- The NGEU hypothesis class
$\mathcal{F}^{NGEU}(W) = \{\mathbb{P} \mapsto \langle \mathbf{w}, \mu(\mathbb{P}) \rangle :
\mathbf{w} \in W\}$. -/
noncomputable def ngeuHypothesisClass (W : Set H) : Set (ProbabilityMeasure χ → ℝ) :=
  (fun (w : H) (Q : ProbabilityMeasure χ) ↦ ⟪w, rkhsMeanEmbedding H (Q : Measure χ)⟫_ℝ) '' W

/-- Unfolding lemma for `ngeuHypothesisClass`. -/
lemma mem_ngeuHypothesisClass_iff (W : Set H) (f : ProbabilityMeasure χ → ℝ) :
    f ∈ ngeuHypothesisClass H W ↔
      ∃ w ∈ W, f = fun Q : ProbabilityMeasure χ ↦ ⟪w, rkhsMeanEmbedding H (Q : Measure χ)⟫_ℝ := by
  simp only [ngeuHypothesisClass, Set.mem_image, eq_comm]

/-- The GE hypothesis class
$\mathcal{F}^{GE}(W) = \{\mathbf{x} \mapsto \langle \mathbf{w}, \phi(\mathbf{x}) \rangle :
\mathbf{w} \in W\}$. -/
noncomputable def geHypothesisClass (W : Set H) : Set (χ → ℝ) :=
  (fun (w : H) (x : χ) ↦ (w : H) x) '' W

omit [MeasurableSpace χ] [CompleteSpace H] in
/-- Unfolding lemma for `geHypothesisClass`. -/
lemma mem_geHypothesisClass_iff (W : Set H) (f : χ → ℝ) :
    f ∈ geHypothesisClass H W ↔ ∃ w ∈ W, f = fun x : χ ↦ (w : H) x := by
  simp only [geHypothesisClass, Set.mem_image, eq_comm]

end HypothesisClasses

section SupportFunction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma bddAbove_inner_image {W : Set H} {R : ℝ} (hR : ∀ w ∈ W, ‖w‖ ≤ R) (v : H) :
    BddAbove ((fun w : H ↦ ⟪v, w⟫_ℝ) '' W) := by
  refine ⟨‖v‖ * R, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (real_inner_le_norm v w).trans (mul_le_mul_of_nonneg_left (hR w hw) (norm_nonneg v))

private lemma sSup_const_mul_eq {c : ℝ} (hc : 0 ≤ c) {S : Set ℝ} (hS : S.Nonempty)
    (hBdd : BddAbove S) :
    sSup ((fun r : ℝ ↦ c * r) '' S) = c * sSup S := by
  by_cases hc0 : c = 0
  · subst hc0
    simp [hS.image_const]
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hBdd' : BddAbove ((fun r : ℝ ↦ c * r) '' S) := by
      refine ⟨c * sSup S, ?_⟩
      rintro _ ⟨r, hr, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hBdd hr) hc
    refine le_antisymm ?_ ?_
    · refine csSup_le (hS.image _) ?_
      rintro _ ⟨r, hr, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hBdd hr) hc
    · rw [← le_div_iff₀' hcpos]
      refine csSup_le hS fun r hr ↦ ?_
      rw [le_div_iff₀' hcpos]
      exact le_csSup hBdd' ⟨r, hr, rfl⟩

private lemma abs_supportFun_le {W : Set H} (hW : W.Nonempty) {R : ℝ} (hR : ∀ w ∈ W, ‖w‖ ≤ R)
    (v : H) : |RKHS.supportFun H W v| ≤ R * ‖v‖ := by
  have himg : ((fun w : H ↦ ⟪v, w⟫_ℝ) '' W).Nonempty := hW.image _
  rw [RKHS.supportFun_def, abs_le]
  refine ⟨?_, ?_⟩
  · obtain ⟨w₀, hw₀⟩ := hW
    have hlow : -(R * ‖v‖) ≤ ⟪v, w₀⟫_ℝ := by
      have h1 : -⟪v, w₀⟫_ℝ ≤ ‖v‖ * ‖w₀‖ := by
        rw [← inner_neg_right]
        simpa [norm_neg] using real_inner_le_norm v (-w₀)
      have h2 : ‖v‖ * ‖w₀‖ ≤ R * ‖v‖ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hR w₀ hw₀) (norm_nonneg v)
      linarith
    exact hlow.trans (le_csSup (bddAbove_inner_image hR v) ⟨w₀, hw₀, rfl⟩)
  · refine csSup_le himg fun _ ⟨w, hw, heq⟩ ↦ ?_
    subst heq
    rw [mul_comm]
    exact (real_inner_le_norm v w).trans (mul_le_mul_of_nonneg_left (hR w hw) (norm_nonneg v))

private lemma continuous_supportFun {W : Set H} (hW : W.Nonempty) {R : ℝ}
    (hR : ∀ w ∈ W, ‖w‖ ≤ R) : Continuous (RKHS.supportFun H W) := by
  have hR0 : 0 ≤ R := by
    obtain ⟨w₀, hw₀⟩ := hW
    exact (norm_nonneg w₀).trans (hR w₀ hw₀)
  refine Metric.continuous_iff.mpr fun v ε hε ↦ ?_
  have hdiff : ∀ u₁ u₂ : H, RKHS.supportFun H W u₁ - RKHS.supportFun H W u₂ ≤ R * ‖u₁ - u₂‖ := by
    intro u₁ u₂
    have hsub_add : u₁ = u₂ + (u₁ - u₂) := (add_sub_cancel u₂ u₁).symm
    have hsubadd := RKHS.supportFun_add_le hW u₂ (u₁ - u₂)
      (bddAbove_inner_image hR u₂) (bddAbove_inner_image hR (u₁ - u₂))
    rw [← hsub_add] at hsubadd
    have hbound : RKHS.supportFun H W (u₁ - u₂) ≤ R * ‖u₁ - u₂‖ :=
      (le_abs_self _).trans (abs_supportFun_le hW hR (u₁ - u₂))
    linarith
  refine ⟨ε / (R + 1), div_pos hε (by linarith), fun u hu ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 := hdiff u v
  have h2 := hdiff v u
  rw [norm_sub_rev] at h2
  have hduv : ‖u - v‖ < ε / (R + 1) := by simpa [dist_eq_norm] using hu
  have hRmul : R * ‖u - v‖ < ε := by
    calc R * ‖u - v‖ ≤ R * (ε / (R + 1)) := mul_le_mul_of_nonneg_left hduv.le hR0
      _ = (R / (R + 1)) * ε := by ring
      _ < 1 * ε := by
        refine mul_lt_mul_of_pos_right ?_ hε
        rw [div_lt_one (by linarith)]
        linarith
      _ = ε := one_mul ε
  constructor <;> linarith

end SupportFunction

section Theorem4

variable {χ : Type*} [MeasurableSpace χ]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [RKHS ℝ H χ ℝ]

private lemma univ_pi_units_congr {κ : Type*} [Fintype κ] (d₁ d₂ : DecidableEq κ) :
    @Finset.univ (κ → ℤˣ) (@Pi.instFintype κ (fun _ ↦ ℤˣ) d₁ _ _) =
      @Finset.univ (κ → ℤˣ) (@Pi.instFintype κ (fun _ ↦ ℤˣ) d₂ _ _) := by
  ext; simp

private lemma rademacherComplexity_ngeu_eq_expect_supportFun {N : ℕ} {W : Set H}
    (hW : W.Nonempty) {R : ℝ} (hR : ∀ w ∈ W, ‖w‖ ≤ R)
    (P : Fin N → ProbabilityMeasure χ) :
    empiricalRademacherComplexity (ngeuHypothesisClass H W) P =
      𝔼 ε : Fin N → ℤˣ, (N : ℝ)⁻¹ *
        RKHS.supportFun H W
          (∑ i : Fin N, ((ε i : ℤ) : ℝ) • rkhsMeanEmbedding H (P i : Measure χ)) := by
  rw [empiricalRademacherComplexity_def, Fintype.card_fin]
  have huniv := univ_pi_units_congr (Classical.decEq (Fin N)) (instDecidableEqFin N)
  change Finset.expect (@Finset.univ (Fin N → ℤˣ)
      (@Pi.instFintype (Fin N) (fun _ ↦ ℤˣ) (Classical.decEq (Fin N)) _ _)) _ = _
  rw [huniv]
  refine Finset.expect_congr rfl fun ε _ ↦ ?_
  rw [RKHS.supportFun_def]
  have himg : ((fun f : ProbabilityMeasure χ → ℝ ↦
        (N : ℝ)⁻¹ * ∑ i : Fin N, ((ε i : ℤ) : ℝ) * f (P i)) '' ngeuHypothesisClass H W) =
      (fun r : ℝ ↦ (N : ℝ)⁻¹ * r) ''
        ((fun w : H ↦
            ⟪∑ i : Fin N, ((ε i : ℤ) : ℝ) • rkhsMeanEmbedding H (P i : Measure χ), w⟫_ℝ)
          '' W) := by
    ext y
    constructor
    · rintro ⟨f, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨⟪w, ∑ i : Fin N, ((ε i : ℤ) : ℝ) • rkhsMeanEmbedding H (P i : Measure χ)⟫_ℝ,
        ⟨w, hw, real_inner_comm _ _⟩, ?_⟩
      simp [inner_sum, real_inner_smul_right]
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨fun Q ↦ ⟪w, rkhsMeanEmbedding H (Q : Measure χ)⟫_ℝ, ⟨w, hw, rfl⟩, ?_⟩
      dsimp only
      congr 1
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, real_inner_comm]
  rw [himg]
  exact sSup_const_mul_eq (inv_nonneg.mpr (Nat.cast_nonneg N)) (hW.image _)
    (bddAbove_inner_image hR _)

omit [MeasurableSpace χ] in
private lemma rademacherComplexity_ge_eq_expect_supportFun {N : ℕ} {W : Set H}
    (hW : W.Nonempty) {R : ℝ} (hR : ∀ w ∈ W, ‖w‖ ≤ R)
    (S : Fin N → χ) :
    empiricalRademacherComplexity (geHypothesisClass H W) S =
      𝔼 ε : Fin N → ℤˣ, (N : ℝ)⁻¹ *
        RKHS.supportFun H W (∑ i : Fin N, ((ε i : ℤ) : ℝ) • RKHS.kerFun H (S i) 1) := by
  rw [empiricalRademacherComplexity_def, Fintype.card_fin]
  have huniv := univ_pi_units_congr (Classical.decEq (Fin N)) (instDecidableEqFin N)
  change Finset.expect (@Finset.univ (Fin N → ℤˣ)
      (@Pi.instFintype (Fin N) (fun _ ↦ ℤˣ) (Classical.decEq (Fin N)) _ _)) _ = _
  rw [huniv]
  refine Finset.expect_congr rfl fun ε _ ↦ ?_
  rw [RKHS.supportFun_def]
  have himg : ((fun f : χ → ℝ ↦
        (N : ℝ)⁻¹ * ∑ i : Fin N, ((ε i : ℤ) : ℝ) * f (S i)) '' geHypothesisClass H W) =
      (fun r : ℝ ↦ (N : ℝ)⁻¹ * r) ''
        ((fun w : H ↦ ⟪∑ i : Fin N, ((ε i : ℤ) : ℝ) • RKHS.kerFun H (S i) 1, w⟫_ℝ) '' W) := by
    ext y
    constructor
    · rintro ⟨f, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨⟪w, ∑ i : Fin N, ((ε i : ℤ) : ℝ) • RKHS.kerFun H (S i) 1⟫_ℝ,
        ⟨w, hw, real_inner_comm _ _⟩, ?_⟩
      simp [inner_sum, real_inner_smul_right, RKHS.inner_kerFun]
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨fun x ↦ (w : H) x, ⟨w, hw, rfl⟩, ?_⟩
      dsimp only
      congr 1
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [real_inner_smul_left, RKHS.kerFun_inner]
  rw [himg]
  exact sSup_const_mul_eq (inv_nonneg.mpr (Nat.cast_nonneg N)) (hW.image _)
    (bddAbove_inner_image hR _)

private lemma integrable_sum_kerFun_pi {N : ℕ} {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    (ε : Fin N → ℤˣ) :
    Integrable (fun S : Fin N → χ ↦ ∑ i : Fin N, ((ε i : ℤ) : ℝ) • RKHS.kerFun H (S i) 1)
      (Measure.pi fun i ↦ (P i : Measure χ)) := by
  refine MeasureTheory.integrable_finsetSum _ fun i _ ↦ ?_
  have hcomp : Integrable (fun S : Fin N → χ ↦ RKHS.kerFun H (S i) 1)
      (Measure.pi fun j ↦ (P j : Measure χ)) :=
    (measurePreserving_eval (fun j ↦ (P j : Measure χ)) i).integrable_comp_of_integrable (hInt i)
  exact hcomp.smul ((ε i : ℤ) : ℝ)

private lemma integrable_supportFun_term_pi {N : ℕ} {W : Set H} (hW : W.Nonempty)
    {R : ℝ} (hR : ∀ w ∈ W, ‖w‖ ≤ R) {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    (ε : Fin N → ℤˣ) :
    Integrable (fun S : Fin N → χ ↦ (N : ℝ)⁻¹ *
        RKHS.supportFun H W (∑ i : Fin N, ((ε i : ℤ) : ℝ) • RKHS.kerFun H (S i) 1))
      (Measure.pi fun i ↦ (P i : Measure χ)) := by
  let F : (Fin N → χ) → H := fun S ↦ ∑ i : Fin N, ((ε i : ℤ) : ℝ) • RKHS.kerFun H (S i) 1
  have hF : Integrable F (Measure.pi fun i ↦ (P i : Measure χ)) :=
    integrable_sum_kerFun_pi hInt ε
  have haesm : AEStronglyMeasurable (fun S ↦ (N : ℝ)⁻¹ * RKHS.supportFun H W (F S))
      (Measure.pi fun i ↦ (P i : Measure χ)) :=
    ((continuous_const.mul (continuous_supportFun hW hR)).comp_aestronglyMeasurable
      hF.aestronglyMeasurable)
  refine (hF.norm.const_mul ((N : ℝ)⁻¹ * R)).mono' haesm (ae_of_all _ fun S ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_supportFun_le hW hR (F S))
    (inv_nonneg.mpr (Nat.cast_nonneg N))

/-- Measurability and Bochner integrability of $S \mapsto \mathcal{R}_S(\mathcal{F}^{GE}(W))$
with respect to the product measure $\bigotimes_{i=1}^N \mathbb{P}_i$ for any nonempty bounded
parameter set `W : Set H`. -/
theorem integrable_empiricalRademacherComplexity_geHypothesisClass {N : ℕ} {W : Set H}
    (hW : W.Nonempty) {R : ℝ} (hR : ∀ w ∈ W, ‖w‖ ≤ R)
    {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ)) :
    Integrable (fun S : Fin N → χ ↦ empiricalRademacherComplexity (geHypothesisClass H W) S)
      (Measure.pi fun i ↦ (P i : Measure χ)) := by
  have heq : (fun S : Fin N → χ ↦ empiricalRademacherComplexity (geHypothesisClass H W) S) =
      fun S ↦ 𝔼 ε : Fin N → ℤˣ, (N : ℝ)⁻¹ *
        RKHS.supportFun H W (∑ i : Fin N, ((ε i : ℤ) : ℝ) • RKHS.kerFun H (S i) 1) := by
    ext S
    exact rademacherComplexity_ge_eq_expect_supportFun hW hR S
  rw [heq]
  simp_rw [Fintype.expect_eq_sum_div_card]
  exact (MeasureTheory.integrable_finsetSum _ fun ε _ ↦
    integrable_supportFun_term_pi hW hR hInt ε).div_const _

private lemma integral_finset_sum_pi {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α}
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  suffices h : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ from h.2
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ i ∈ s, Integrable (f i) μ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨hsum_int, hsum_eq⟩ := ih hs_int
    refine ⟨?_, ?_⟩
    · refine (ha_int.add hsum_int).congr (ae_of_all _ fun x ↦ ?_)
      simp [Finset.sum_insert ha]
    · have hcongr : (∫ x, ∑ i ∈ insert a s, f i x ∂μ) = ∫ x, (f a x + ∑ i ∈ s, f i x) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp [Finset.sum_insert ha]
      rw [hcongr, integral_add ha_int hsum_int, hsum_eq, Finset.sum_insert ha]

/-- **Theorem 4**: for any nonempty bounded parameter set `W : Set H`, the
empirical Rademacher complexity of $\mathcal{F}^{NGEU}(W)$ on distributions
$\mathbb{P}_1, \dots, \mathbb{P}_N$ is upper-bounded by the expectation over
$S \sim \bigotimes_{i=1}^N \mathbb{P}_i$ of the empirical Rademacher complexity of
$\mathcal{F}^{GE}(W)$. -/
theorem empiricalRademacherComplexity_ngeu_le_expect_ge {N : ℕ} {W : Set H}
    (hW : W.Nonempty) {R : ℝ} (hR : ∀ w ∈ W, ‖w‖ ≤ R)
    {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ)) :
    empiricalRademacherComplexity (ngeuHypothesisClass H W) P ≤
      ∫ S : Fin N → χ, empiricalRademacherComplexity (geHypothesisClass H W) S
        ∂Measure.pi fun i ↦ (P i : Measure χ) := by
  let μPi : Measure (Fin N → χ) := Measure.pi fun i ↦ (P i : Measure χ)
  rw [rademacherComplexity_ngeu_eq_expect_supportFun hW hR P]
  have heq_ge : (fun S : Fin N → χ ↦ empiricalRademacherComplexity (geHypothesisClass H W) S) =
      fun S ↦ 𝔼 ε : Fin N → ℤˣ, (N : ℝ)⁻¹ *
        RKHS.supportFun H W (∑ i : Fin N, ((ε i : ℤ) : ℝ) • RKHS.kerFun H (S i) 1) := by
    ext S
    exact rademacherComplexity_ge_eq_expect_supportFun hW hR S
  rw [heq_ge]
  simp_rw [Fintype.expect_eq_sum_div_card, integral_div]
  rw [integral_finset_sum_pi _ _ fun ε _ ↦ integrable_supportFun_term_pi hW hR hInt ε]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ε _ ↦ ?_) (Nat.cast_nonneg _)
  have hint_supp := integrable_supportFun_term_pi hW hR hInt ε
  have hterm : ∀ w ∈ W,
      (N : ℝ)⁻¹ * ⟪w, ∑ i : Fin N, ((ε i : ℤ) : ℝ) • rkhsMeanEmbedding H (P i : Measure χ)⟫_ℝ ≤
        ∫ S : Fin N → χ, (N : ℝ)⁻¹ *
          RKHS.supportFun H W (∑ i : Fin N, ((ε i : ℤ) : ℝ) • RKHS.kerFun H (S i) 1) ∂μPi := by
    intro w hw
    have hint_w : ∀ i : Fin N,
        Integrable (fun S : Fin N → χ ↦ ((ε i : ℤ) : ℝ) * (w : H) (S i)) μPi := by
      intro i
      have hwi : Integrable (fun x ↦ (w : H) x) (P i : Measure χ) :=
        RKHS.integrable_coe_of_integrable_featureMap w (hInt i)
      have hmp := measurePreserving_eval (fun j ↦ (P j : Measure χ)) i
      exact (hmp.integrable_comp_of_integrable hwi).const_mul ((ε i : ℤ) : ℝ)
    have hsum_w : Integrable (fun S : Fin N → χ ↦
        (N : ℝ)⁻¹ * ∑ i : Fin N, ((ε i : ℤ) : ℝ) * (w : H) (S i)) μPi :=
      (MeasureTheory.integrable_finsetSum _ fun i _ ↦ hint_w i).const_mul _
    have hmean_eq : (N : ℝ)⁻¹ *
        ⟪w, ∑ i : Fin N, ((ε i : ℤ) : ℝ) • rkhsMeanEmbedding H (P i : Measure χ)⟫_ℝ =
        ∫ S : Fin N → χ, (N : ℝ)⁻¹ * ∑ i : Fin N, ((ε i : ℤ) : ℝ) * (w : H) (S i) ∂μPi := by
      rw [integral_const_mul, integral_finset_sum_pi _ _ fun i _ ↦ hint_w i]
      congr 1
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right, inner_right_rkhsMeanEmbedding_eq_integral (hInt i) w,
        integral_const_mul]
      congr 1
      have hmp := measurePreserving_eval (fun j ↦ (P j : Measure χ)) i
      have hwi : AEStronglyMeasurable (fun x ↦ (w : H) x) (P i : Measure χ) :=
        (RKHS.integrable_coe_of_integrable_featureMap w (hInt i)).aestronglyMeasurable
      have hmap : ∫ S : Fin N → χ, (w : H) (S i) ∂μPi =
          ∫ x, (w : H) x ∂(μPi.map (Function.eval i)) := by
        refine (integral_map (measurable_pi_apply i).aemeasurable ?_).symm
        rw [show Measure.map (fun f : Fin N → χ ↦ f i) μPi = (P i : Measure χ) from hmp.map_eq]
        exact hwi
      rw [hmap, hmp.map_eq]
    rw [hmean_eq]
    refine integral_mono hsum_w hint_supp fun S ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
    have hpt : (∑ i : Fin N, ((ε i : ℤ) : ℝ) * (w : H) (S i)) =
        ⟪∑ i : Fin N, ((ε i : ℤ) : ℝ) • RKHS.kerFun H (S i) 1, w⟫_ℝ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, real_inner_comm, RKHS.inner_kerFun]
      simp
    rw [hpt]
    exact RKHS.inner_le_supportFun (bddAbove_inner_image hR _) hw
  have hcs : ((N : ℝ)⁻¹) *
      RKHS.supportFun H W
        (∑ i : Fin N, ((ε i : ℤ) : ℝ) • rkhsMeanEmbedding H (P i : Measure χ)) =
      sSup ((fun r ↦ (N : ℝ)⁻¹ * r) ''
        ((fun w : H ↦
            ⟪∑ i : Fin N, ((ε i : ℤ) : ℝ) • rkhsMeanEmbedding H (P i : Measure χ), w⟫_ℝ)
          '' W)) := by
    rw [RKHS.supportFun_def]
    exact (sSup_const_mul_eq (inv_nonneg.mpr (Nat.cast_nonneg N)) (hW.image _)
      (bddAbove_inner_image hR _)).symm
  rw [hcs]
  refine csSup_le ((hW.image _).image _) ?_
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  simpa only [real_inner_comm] using hterm w hw

/-- **Theorem 4 (Norm-ball specialization)**: for `0 < A`, `W = Metric.ball 0 A` satisfies the
hypotheses of Theorem 4. -/
theorem empiricalRademacherComplexity_ngeu_ball_le_expect_ge {N : ℕ} {A : ℝ} (hA : 0 < A)
    {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ)) :
    empiricalRademacherComplexity (ngeuHypothesisClass H (Metric.ball (0 : H) A)) P ≤
      ∫ S : Fin N → χ, empiricalRademacherComplexity (geHypothesisClass H (Metric.ball (0 : H) A)) S
        ∂Measure.pi fun i ↦ (P i : Measure χ) :=
  empiricalRademacherComplexity_ngeu_le_expect_ge ⟨0, Metric.mem_ball_self hA⟩
    (fun _ hw ↦ by simpa [dist_zero_right] using (Metric.mem_ball.mp hw).le) hInt

/-- **Theorem 4 (Dirac tightness, line 776)**: when each sample distribution is a Dirac measure
$\mathbb{P}_i = \delta_{\mathbf{x}_i}$, the NGEU Rademacher complexity equals the GE Rademacher
complexity on $\mathbf{x}$. -/
theorem empiricalRademacherComplexity_ngeu_dirac_eq [MeasurableSingletonClass χ]
    {N : ℕ} {W : Set H} (hW : W.Nonempty) {R : ℝ} (hR : ∀ w ∈ W, ‖w‖ ≤ R)
    (x : Fin N → χ) :
    let P : Fin N → ProbabilityMeasure χ := fun i ↦ ⟨Measure.dirac (x i), inferInstance⟩
    empiricalRademacherComplexity (ngeuHypothesisClass H W) P =
      empiricalRademacherComplexity (geHypothesisClass H W) x := by
  intro P
  rw [rademacherComplexity_ngeu_eq_expect_supportFun hW hR P,
    rademacherComplexity_ge_eq_expect_supportFun hW hR x]
  refine Finset.expect_congr rfl fun ε _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  simp only [P, ProbabilityMeasure.coe_mk]
  exact rkhsMeanEmbedding_dirac H (x i)

/-- **Theorem 4 (Dirac equality of both sides, line 776)**: when each sample distribution is a
Dirac measure $\mathbb{P}_i = \delta_{\mathbf{x}_i}$, the NGEU Rademacher complexity equals the
expected GE Rademacher complexity over the product measure $\bigotimes_i \delta_{\mathbf{x}_i}$. -/
theorem empiricalRademacherComplexity_ngeu_dirac_eq_expect_ge [MeasurableSingletonClass χ]
    {N : ℕ} {W : Set H} (hW : W.Nonempty) {R : ℝ} (hR : ∀ w ∈ W, ‖w‖ ≤ R)
    (x : Fin N → χ) :
    let P : Fin N → ProbabilityMeasure χ := fun i ↦ ⟨Measure.dirac (x i), inferInstance⟩
    empiricalRademacherComplexity (ngeuHypothesisClass H W) P =
      ∫ S : Fin N → χ, empiricalRademacherComplexity (geHypothesisClass H W) S
        ∂Measure.pi fun i ↦ (P i : Measure χ) := by
  intro P
  have hpi : (Measure.pi fun i ↦ (P i : Measure χ)) = Measure.dirac x := by
    have hsing : (Measure.pi fun i ↦ (P i : Measure χ)) {x} = 1 := by
      rw [Measure.pi_singleton]
      simp [P]
    have huniv : (Measure.pi fun i ↦ (P i : Measure χ)) Set.univ = 1 := by
      rw [Measure.pi_univ]
      simp [P]
    ext s hs
    rw [Measure.dirac_apply' _ hs]
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs, Pi.one_apply]
      have hsub : ({x} : Set (Fin N → χ)) ⊆ s := Set.singleton_subset_iff.mpr hxs
      exact le_antisymm ((measure_mono (Set.subset_univ s)).trans huniv.le)
        (hsing.symm.le.trans (measure_mono hsub))
    · rw [Set.indicator_of_notMem hxs]
      have hsub : s ⊆ ({x} : Set (Fin N → χ))ᶜ := fun y hy hyx ↦ hxs (hyx ▸ hy)
      have hcompl : (Measure.pi fun i ↦ (P i : Measure χ)) ({x} : Set (Fin N → χ))ᶜ = 0 := by
        rw [measure_compl (measurableSet_singleton x) (by rw [hsing]; simp),
          huniv, hsing, tsub_self]
      exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans hcompl.le)
  rw [hpi, integral_dirac]
  exact empiricalRademacherComplexity_ngeu_dirac_eq hW hR x

end Theorem4

section Theorem5

variable {χ : Type*} [MeasurableSpace χ]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [RKHS ℝ H χ ℝ]

private lemma sq_expect_le_expect_sq {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    (𝔼 ε : ι, f ε) ^ 2 ≤ 𝔼 ε : ι, f ε ^ 2 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow]
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_div_iff₀ (sq_pos_of_pos hcard_pos) hcard_pos]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
  rw [Finset.card_univ] at hcs
  calc (∑ ε : ι, f ε) ^ 2 * (Fintype.card ι : ℝ)
      ≤ ((Fintype.card ι : ℝ) * ∑ ε : ι, f ε ^ 2) * (Fintype.card ι : ℝ) :=
        mul_le_mul_of_nonneg_right hcs (Nat.cast_nonneg _)
    _ = (∑ ε : ι, f ε ^ 2) * (Fintype.card ι : ℝ) ^ 2 := by ring

/-- **Theorem 5**: for any $A \ge 0$, $N \ge 1$ (`[NeZero N]`), and
distributions satisfying feature integrability `hInt`, the empirical Rademacher complexity of
$\mathcal{F} = \{\mathbb{P} \mapsto \langle \mathbf{w}, \mu(\mathbb{P}) \rangle :
\|\mathbf{w}\|_{\mathcal{H}} < A\}$
is bounded above by $A \sqrt{\mathrm{Tr}(\mathbf{K})} / N$, and $\mathrm{Tr}(\mathbf{K})$
equals $\sum_{i=1}^N \int\!\!\int k(\mathbf{x}, \mathbf{z})\,d\mathbb{P}_i(\mathbf{x})\,
d\mathbb{P}_i(\mathbf{z})$. -/
theorem empiricalRademacherComplexity_ngeu_ball_le {N : ℕ} [NeZero N] {A : ℝ} (hA : 0 ≤ A)
    {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ)) :
    empiricalRademacherComplexity (ngeuHypothesisClass H (Metric.ball (0 : H) A)) P ≤
      A * Real.sqrt (Matrix.trace (secondLevelKernelMatrix H P)) / (N : ℝ) ∧
    Matrix.trace (secondLevelKernelMatrix H P) =
      ∑ i : Fin N, ∫ z, ∫ x, RKHS.kernel H x z 1 ∂(P i : Measure χ) ∂(P i : Measure χ) := by
  have htrace_eq : Matrix.trace (secondLevelKernelMatrix H P) =
      ∑ i : Fin N, ∫ z, ∫ x, RKHS.kernel H x z 1 ∂(P i : Measure χ) ∂(P i : Measure χ) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, secondLevelKernelMatrix_apply]
    exact secondLevelKernel_eq_integral H (hInt i) (hInt i)
  refine ⟨?_, htrace_eq⟩
  rcases eq_or_lt_of_le hA with rfl | hApos
  · have hball : Metric.ball (0 : H) 0 = ∅ := Metric.ball_zero
    simp [ngeuHypothesisClass, hball]
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hW : (Metric.ball (0 : H) A).Nonempty := ⟨0, Metric.mem_ball_self hApos⟩
    have hR : ∀ w ∈ Metric.ball (0 : H) A, ‖w‖ ≤ A :=
      fun _ hw ↦ by simpa [dist_zero_right] using (Metric.mem_ball.mp hw).le
    rw [rademacherComplexity_ngeu_eq_expect_supportFun hW hR P]
    let μ : Fin N → H := fun i ↦ rkhsMeanEmbedding H (P i : Measure χ)
    have hpt : ∀ ε : Fin N → ℤˣ,
        (N : ℝ)⁻¹ * RKHS.supportFun H (Metric.ball (0 : H) A) (∑ i, ((ε i : ℤ) : ℝ) • μ i) ≤
          (N : ℝ)⁻¹ * A * ‖∑ i, ((ε i : ℤ) : ℝ) • μ i‖ := by
      intro ε
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
      exact (le_abs_self _).trans (abs_supportFun_le hW hR _)
    have hexp_le : (𝔼 ε : Fin N → ℤˣ, (N : ℝ)⁻¹ *
          RKHS.supportFun H (Metric.ball (0 : H) A) (∑ i, ((ε i : ℤ) : ℝ) • μ i)) ≤
        (N : ℝ)⁻¹ * A * 𝔼 ε : Fin N → ℤˣ, ‖∑ i, ((ε i : ℤ) : ℝ) • μ i‖ := by
      calc (𝔼 ε : Fin N → ℤˣ, (N : ℝ)⁻¹ *
              RKHS.supportFun H (Metric.ball (0 : H) A) (∑ i, ((ε i : ℤ) : ℝ) • μ i))
          ≤ 𝔼 ε : Fin N → ℤˣ, ((N : ℝ)⁻¹ * A) * ‖∑ i, ((ε i : ℤ) : ℝ) • μ i‖ :=
            Finset.expect_le_expect fun ε _ ↦ hpt ε
        _ = (N : ℝ)⁻¹ * A * 𝔼 ε : Fin N → ℤˣ, ‖∑ i, ((ε i : ℤ) : ℝ) • μ i‖ :=
            (Finset.mul_expect _ _ _).symm
    have hsq_le : (𝔼 ε : Fin N → ℤˣ, ‖∑ i, ((ε i : ℤ) : ℝ) • μ i‖) ^ 2 ≤
        Matrix.trace (secondLevelKernelMatrix H P) := by
      have h1 := sq_expect_le_expect_sq (fun ε : Fin N → ℤˣ ↦ ‖∑ i, ((ε i : ℤ) : ℝ) • μ i‖)
      have h2 : (𝔼 ε : Fin N → ℤˣ, ‖∑ i, ((ε i : ℤ) : ℝ) • μ i‖ ^ 2) =
          𝔼 ε : Fin N → ℤˣ, ‖∑ i, ε i • μ i‖ ^ 2 := by
        refine Finset.expect_congr rfl fun ε _ ↦ ?_
        congr 2
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ]
      rw [h2, TauCeti.expect_norm_sum_units_smul_sq ℝ μ] at h1
      have htr : ∑ i : Fin N, ‖μ i‖ ^ 2 = Matrix.trace (secondLevelKernelMatrix H P) := by
        rw [Matrix.trace]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [μ, Matrix.diag_apply, secondLevelKernelMatrix_apply, secondLevelKernel_def]
      rwa [htr] at h1
    have hsqrt_le : (𝔼 ε : Fin N → ℤˣ, ‖∑ i, ((ε i : ℤ) : ℝ) • μ i‖) ≤
        Real.sqrt (Matrix.trace (secondLevelKernelMatrix H P)) :=
      Real.le_sqrt_of_sq_le hsq_le
    have hN0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ * A :=
      mul_nonneg (inv_nonneg.mpr hNpos.le) hA
    calc (𝔼 ε : Fin N → ℤˣ, (N : ℝ)⁻¹ *
            RKHS.supportFun H (Metric.ball (0 : H) A) (∑ i, ((ε i : ℤ) : ℝ) • μ i))
        ≤ (N : ℝ)⁻¹ * A * 𝔼 ε : Fin N → ℤˣ, ‖∑ i, ((ε i : ℤ) : ℝ) • μ i‖ := hexp_le
      _ ≤ (N : ℝ)⁻¹ * A * Real.sqrt (Matrix.trace (secondLevelKernelMatrix H P)) :=
          mul_le_mul_of_nonneg_left hsqrt_le hN0
      _ = A * Real.sqrt (Matrix.trace (secondLevelKernelMatrix H P)) / (N : ℝ) := by ring

end Theorem5

section Theorem6

variable {D N : ℕ}

/-- **Theorem 6 (, Linear KME form)**: for `EuclideanSpace ℝ (Fin D)` equipped
with `linearRKHS` and finite-second-moment distributions `hMem`, the Rademacher complexity of NGEU
on a norm ball of radius `A ≥ 0` satisfies
$\mathcal{R}_S(\mathcal{F}) \le \frac{A}{N}\sqrt{\mathrm{Tr}(\mathbf{K}^{GE})} +
\frac{A}{N}\sqrt{\sum_i \mathrm{Tr}(\Sigma_i)}$. -/
theorem empiricalRademacherComplexity_linear_ngeu_ball_le [NeZero N] {A : ℝ} (hA : 0 ≤ A)
    {P : Fin N → ProbabilityMeasure (EuclideanSpace ℝ (Fin D))}
    (hMem : ∀ i, MemLp id 2 (P i : Measure (EuclideanSpace ℝ (Fin D)))) :
    let : RKHS ℝ (EuclideanSpace ℝ (Fin D)) (EuclideanSpace ℝ (Fin D)) ℝ :=
      linearRKHS (EuclideanSpace ℝ (Fin D))
    let K_GE := linearGEKernelMatrix fun i ↦ ∫ x, x ∂(P i : Measure (EuclideanSpace ℝ (Fin D)))
    empiricalRademacherComplexity
        (ngeuHypothesisClass (EuclideanSpace ℝ (Fin D)) (Metric.ball 0 A)) P ≤
      (A / (N : ℝ)) * Real.sqrt (Matrix.trace K_GE) +
        (A / (N : ℝ)) *
          Real.sqrt (∑ i : Fin N, traceVariance (P i : Measure (EuclideanSpace ℝ (Fin D)))) := by
  intro _ K_GE
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hint : ∀ i, Integrable (fun x ↦ RKHS.kerFun (EuclideanSpace ℝ (Fin D)) x 1)
      (P i : Measure (EuclideanSpace ℝ (Fin D))) := fun i ↦ by
    simp only [linearRKHS_kerFun_one]
    exact (hMem i).integrable (by simp)
  have h5 := (empiricalRademacherComplexity_ngeu_ball_le (H := EuclideanSpace ℝ (Fin D))
    hA hint).1
  rw [secondLevelKernelMatrix_linearRKHS_eq P] at h5
  have hvar_nonneg : 0 ≤ (A / (N : ℝ)) *
      Real.sqrt (∑ i : Fin N, traceVariance (P i : Measure (EuclideanSpace ℝ (Fin D)))) :=
    mul_nonneg (div_nonneg hA hNpos.le) (Real.sqrt_nonneg _)
  calc empiricalRademacherComplexity
        (ngeuHypothesisClass (EuclideanSpace ℝ (Fin D)) (Metric.ball 0 A)) P
      ≤ A * Real.sqrt (Matrix.trace K_GE) / (N : ℝ) := h5
    _ = (A / (N : ℝ)) * Real.sqrt (Matrix.trace K_GE) := by ring
    _ ≤ (A / (N : ℝ)) * Real.sqrt (Matrix.trace K_GE) +
          (A / (N : ℝ)) *
            Real.sqrt (∑ i : Fin N, traceVariance (P i : Measure (EuclideanSpace ℝ (Fin D)))) :=
        le_add_of_nonneg_right hvar_nonneg

/-- **Theorem 6 (, Variance-augmented linear kernel bound)**: for finite-variance
distributions `hMem` and the variance-augmented linear kernel
$\mathbf{K}^{\mathrm{aug}}_{ij} = \boldsymbol{\mu}_i^T \boldsymbol{\mu}_j +
\delta_{ij} \mathrm{Tr}(\Sigma_i)$, the trace bound
$\frac{A}{N}\sqrt{\mathrm{Tr}(\mathbf{K}^{\mathrm{aug}})}$ is bounded by
$\frac{A}{N}\sqrt{\mathrm{Tr}(\mathbf{K}^{GE})} +
\frac{A}{N}\sqrt{\sum_i \mathrm{Tr}(\Sigma_i)}$, and
$\mathrm{Tr}(\mathbf{K}^{\mathrm{aug}}) = \sum_{i=1}^N \int \|x\|^2\,d\mathbb{P}_i(x)$. -/
theorem linearAug_rademacher_bound_le [NeZero N] {A : ℝ} (hA : 0 ≤ A)
    {P : Fin N → ProbabilityMeasure (EuclideanSpace ℝ (Fin D))}
    (hMem : ∀ i, MemLp id 2 (P i : Measure (EuclideanSpace ℝ (Fin D)))) :
    let K_GE := linearGEKernelMatrix fun i ↦ ∫ x, x ∂(P i : Measure (EuclideanSpace ℝ (Fin D)))
    (A / (N : ℝ)) * Real.sqrt (Matrix.trace (linearAugKernelMatrix P)) ≤
      (A / (N : ℝ)) * Real.sqrt (Matrix.trace K_GE) +
        (A / (N : ℝ)) *
          Real.sqrt (∑ i : Fin N, traceVariance (P i : Measure (EuclideanSpace ℝ (Fin D)))) ∧
      Matrix.trace (linearAugKernelMatrix P) =
        ∑ i : Fin N, ∫ x, ‖x‖ ^ 2 ∂(P i : Measure (EuclideanSpace ℝ (Fin D))) := by
  intro K_GE
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have htr : Matrix.trace (linearAugKernelMatrix P) =
      Matrix.trace K_GE +
        ∑ i : Fin N, traceVariance (P i : Measure (EuclideanSpace ℝ (Fin D))) := by
    simp only [Matrix.trace, Matrix.diag_apply, linearAugKernelMatrix_apply, K_GE,
      linearGEKernelMatrix_apply, ↓reduceIte, Finset.sum_add_distrib]
  have htr_norm : Matrix.trace (linearAugKernelMatrix P) =
      ∑ i : Fin N, ∫ x, ‖x‖ ^ 2 ∂(P i : Measure (EuclideanSpace ℝ (Fin D))) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, linearAugKernelMatrix_apply, ↓reduceIte,
      real_inner_self_eq_norm_sq, traceVariance_eq_integral_norm_sq_sub (hMem i)]
    ring
  refine ⟨?_, htr_norm⟩
  rw [htr, ← mul_add]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_add_le_add_sqrt _ _)
    (div_nonneg hA hNpos.le)

end Theorem6

end Papers.arxiv_2202_04678
