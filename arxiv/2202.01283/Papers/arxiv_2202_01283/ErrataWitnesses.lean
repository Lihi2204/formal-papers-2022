module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asma BenSaber, Sophie Dabo-Niang,
   Abderrazek Karoui, "Multivariate nonparametric regression by least squares Jacobi polynomials
   approximations", arXiv:2202.01283, https://arxiv.org/abs/2202.01283. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2202_01283.Defs

import PaperLib.Probability.Concentration.MatrixChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2202_01283.ErrorAnalysis
import Papers.arxiv_2202_01283.SobolevBridge
import Papers.arxiv_2202_01283.Stability

/-!
# Source Erratum Counterexample for Theorem 2

Formalizes an explicit overdetermined counterexample refuting the unguarded literal statement of
Theorem 2 in BenSaber, Dabo-Niang, and Karoui (`arXiv:2202.01283v1`, Section 3).

## Main declarations

* `not_theorem2_literal_overdetermined`: overdetermined (`d = 32, α = -1 / 2, N = 5`,
  `n = 1200 * 12 ^ 32 ≫ (N + 1) ^ d`, Remark 2 threshold satisfied with
  `P((G ω).PosDef ∧ κ₂(G ω) ≤ 3) ≥ 999 / 1000`) counterexample to literal `\eqref{Eq3.18}`
  (which omits `γ_{α, d}` before `σ²`, `(G ω).PosDef`, the `8` and `L^∞` constants, and
  places `‖π_N f‖_α` instead of `‖π_N f‖_α²` in the denominator) using constant
  `f ≡ (√γ_{α, d})⁻¹` (`‖π_N f‖_α = 1`, `δ = 1 / 2`) and bounded 4-point noise
  `ε_i ∈ {±1, ±2}` (`M_ε = 1`, `p_ε = 1 / (100 * n)`). See `Papers/arxiv_2202_01283/RiskErrata.lean`
  for the Theorem 3 counterexample `not_theorem3_literal_missing_gamma`.

## Source correspondence
(`Multivariate_Regression_Final_02-02-2022.tex`)

* Theorem 2 (, `\eqref{Eq3.18}`): `not_theorem2_literal_overdetermined`.

## Formalization notes

See `Papers/arxiv_2202_01283/README.md` (`## Formalization Notes`, §3) for exact statement
discrepancies and repaired versions in `Papers/arxiv_2202_01283/ErrorAnalysis.lean`.
-/

public section
noncomputable section

open Finset MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2202_01283

private lemma iIndepFun_comp_measurePreserving {Ω Ω' ι β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace β] {μ : Measure Ω} {ν : Measure Ω'} {g : Ω → Ω'}
    (hmp : MeasurePreserving g μ ν) {f : ι → Ω' → β} (hf : ∀ i, Measurable (f i))
    (hind : iIndepFun f ν) : iIndepFun (fun i ω ↦ f i (g ω)) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢; intro S s hs
  have hmS : MeasurableSet (⋂ i ∈ S, f i ⁻¹' s i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ hf i (hs i hi)
  rw [show (⋂ i ∈ S, (fun ω ↦ f i (g ω)) ⁻¹' s i) = g ⁻¹' (⋂ i ∈ S, f i ⁻¹' s i) by ext; simp,
    hmp.measure_preimage hmS.nullMeasurableSet, hind S hs]
  exact Finset.prod_congr rfl fun i hi ↦
    (hmp.measure_preimage (hf i (hs i hi)).nullMeasurableSet).symm

private lemma inv_diag_ge_of_loewner {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hAs : A.IsSymm) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlo : (1 - δ) • (1 : Matrix κ κ ℝ) ≤ A) (hhi : A ≤ (1 + δ) • (1 : Matrix κ κ ℝ)) (m : κ) :
    1 / (1 + δ) ≤ A⁻¹ m m := by
  have hpd := (posDef_and_l2CondNumber_le_of_loewner hAs hδ0 hδ1 hlo hhi).1
  have hunit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hpd.isUnit
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  let e : κ → ℝ := Pi.single m 1
  let u : κ → ℝ := A⁻¹ *ᵥ e
  let v : κ → ℝ := e - (1 + δ) • u
  have hAu : A *ᵥ u = e := by
    dsimp only [u]; rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hpsd_nn : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by
    have h := hpd.posSemidef.re_dotProduct_nonneg v
    simpa only [RCLike.re_to_real, star_trivial] using h
  have hhi_e : e ⬝ᵥ (A *ᵥ e) ≤ 1 + δ := by
    have hpsd := (Matrix.le_iff.mp hhi).re_dotProduct_nonneg e
    simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      show e ⬝ᵥ e = 1 by simp [e]] at hpsd
    linarith
  have huAe : u ⬝ᵥ (A *ᵥ e) = 1 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAs.eq, hAu]
    simp [e]
  have hve : v ⬝ᵥ (A *ᵥ v) = e ⬝ᵥ (A *ᵥ e) - 2 * (1 + δ) + (1 + δ) ^ 2 * A⁻¹ m m := by
    have hue : u ⬝ᵥ e = A⁻¹ m m := by
      rw [dotProduct_comm, show e ⬝ᵥ (A⁻¹ *ᵥ e) = A⁻¹ m m by simp [e]]
    have hAv : A *ᵥ v = A *ᵥ e - (1 + δ) • e := by
      simp only [v, Matrix.mulVec_sub, Matrix.mulVec_smul, hAu]
    rw [hAv]
    simp only [v, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [show e ⬝ᵥ e = 1 by simp [e], huAe, hue]
    ring
  have h1d : 0 < 1 + δ := by linarith
  have hle : (1 + δ) ≤ (1 + δ) ^ 2 * A⁻¹ m m := by linarith
  rw [div_le_iff₀' h1d]
  exact le_of_mul_le_mul_left (by nlinarith) h1d

private lemma sum_inv_mul_trans_eq_inv {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : Matrix (Fin n) κ ℝ)
    (hG_sym : (ProbabilityTheory.gramMatrix F).IsSymm)
    (hG_u : IsUnit (ProbabilityTheory.gramMatrix F).det) (c : ℝ) (m₁ m₂ : κ) :
    ∑ i : Fin n,
        (c * ∑ k : κ, (ProbabilityTheory.gramMatrix F)⁻¹ m₁ k * F i k) *
        (c * ∑ k : κ, (ProbabilityTheory.gramMatrix F)⁻¹ m₂ k * F i k) =
      c ^ 2 * (ProbabilityTheory.gramMatrix F)⁻¹ m₁ m₂ := by
  set G := ProbabilityTheory.gramMatrix F
  have hGinv_sym : G⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hG_sym.eq]
  have hmul : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hG_u
  rw [show (∑ i : Fin n, (c * ∑ k : κ, G⁻¹ m₁ k * F i k) * (c * ∑ k : κ, G⁻¹ m₂ k * F i k)) =
      c ^ 2 * ∑ i : Fin n, (∑ k₁ : κ, G⁻¹ m₁ k₁ * F i k₁) * (∑ k₂ : κ, G⁻¹ m₂ k₂ * F i k₂) by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring]
  congr 1
  calc ∑ i : Fin n, (∑ k₁ : κ, G⁻¹ m₁ k₁ * F i k₁) * (∑ k₂ : κ, G⁻¹ m₂ k₂ * F i k₂)
      = ∑ i : Fin n, ∑ k₁ : κ, ∑ k₂ : κ, G⁻¹ m₁ k₁ * F i k₁ * (G⁻¹ m₂ k₂ * F i k₂) :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul_sum]
    _ = ∑ k₁ : κ, G⁻¹ m₁ k₁ * ∑ k₂ : κ, (∑ i : Fin n, F i k₁ * F i k₂) * G⁻¹ m₂ k₂ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ k₁ : κ, G⁻¹ m₁ k₁ * ∑ k₂ : κ, G k₁ k₂ * G⁻¹ k₂ m₂ := by
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          congr 1; refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
          rw [← ProbabilityTheory.gramMatrix_apply, show G⁻¹ m₂ k₂ = G⁻¹ k₂ m₂ from by
            have h := congrFun (congrFun hGinv_sym.eq k₂) m₂
            simpa [Matrix.transpose_apply] using h]
    _ = ∑ k₁ : κ, G⁻¹ m₁ k₁ * (1 : Matrix κ κ ℝ) k₁ m₂ := by
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          congr 1; simpa [Matrix.mul_apply] using congrFun (congrFun hmul k₁) m₂
    _ = G⁻¹ m₁ m₂ := by simp [Matrix.one_apply]

private lemma sum_row_sq_inv_le_of_loewner {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G : Matrix κ κ ℝ} (hGs : G.IsSymm) (hGu : IsUnit G.det) {δ : ℝ} (hδ1 : δ < 1)
    (hlo : (1 - δ) • (1 : Matrix κ κ ℝ) ≤ G) (m₁ : κ) :
    ∑ m₂ : κ, (G⁻¹ m₁ m₂) ^ 2 ≤ (1 - δ)⁻¹ ^ 2 := by
  have hGinv_sym : G⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hGs.eq]
  have hmul : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hGu
  let e : κ → ℝ := Pi.single m₁ 1
  let u : κ → ℝ := G⁻¹ *ᵥ e
  have hu_eq : ∀ m₂, u m₂ = G⁻¹ m₁ m₂ := fun m₂ ↦ by
    have h := congrFun (congrFun hGinv_sym.eq m₁) m₂
    simpa [u, e, Matrix.transpose_apply] using h
  have hsum_eq : ∑ m₂ : κ, (G⁻¹ m₁ m₂) ^ 2 = u ⬝ᵥ u := by
    rw [dotProduct]; exact Finset.sum_congr rfl fun m₂ _ ↦ by rw [hu_eq, sq]
  have hGu_eq : G *ᵥ u = e := by
    dsimp only [u]; rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hlo_u : (1 - δ) * (u ⬝ᵥ u) ≤ u ⬝ᵥ e := by
    have hpsd := (Matrix.le_iff.mp hlo).re_dotProduct_nonneg u
    simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hGu_eq] at hpsd
    linarith
  have hcs : (u ⬝ᵥ e) ^ 2 ≤ u ⬝ᵥ u := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u e
    have hee : ∑ k : κ, e k ^ 2 = 1 := by simp [e, Pi.single_apply]
    simpa only [dotProduct, ← sq, hee, mul_one] using h
  have h1d : 0 < 1 - δ := by linarith
  have hu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  rw [hsum_eq]
  rcases eq_or_lt_of_le hu_nn with h0 | hpos
  · rw [← h0]; positivity
  · have hsq_le : (1 - δ) ^ 2 * (u ⬝ᵥ u) ^ 2 ≤ u ⬝ᵥ u := by
      have h1 : 0 ≤ (1 - δ) * (u ⬝ᵥ u) := by positivity
      have h2 := pow_le_pow_left₀ h1 hlo_u 2
      rw [mul_pow] at h2
      exact h2.trans hcs
    have hlin : (1 - δ) ^ 2 * (u ⬝ᵥ u) ≤ 1 := by
      nlinarith
    rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos h1d 2)]
    linarith

private lemma integrableOn_tensorWeight {d : ℕ} {α : ℝ} (hα : -1 < α) :
    IntegrableOn (tensorWeight d α) (unitCube d) volume := by
  have ha : 0 < α + 1 := by linarith
  rw [IntegrableOn, unitCube_def, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
  have h1 : Integrable (fun t : ℝ ↦ t ^ ((α + 1) - 1) * (1 - t) ^ ((α + 1) - 1))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    simpa [IntegrableOn, add_sub_cancel_right] using
      (integrableOn_Icc_betaWeight_mul (f := fun _ ↦ (1 : ℝ)) ha ha continuousOn_const)
  have hp := Integrable.fintype_prod (f := fun (_ : Fin d) (t : ℝ) ↦
    t ^ ((α + 1) - 1) * (1 - t) ^ ((α + 1) - 1))
    (μ := fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) fun _ ↦ h1
  refine hp.congr (ae_of_all _ fun x ↦ ?_)
  simp [tensorWeight_def, omegaWeight_def, add_sub_cancel_right]

private lemma integrable_mul_four_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {η : Fin n → Ω → ℝ}
    (hη_ind : iIndepFun η μ) (hη_m : ∀ i, Measurable (η i))
    (hη_mean : ∀ i, ∫ ω, η i ω ∂μ = 0)
    {r a b c : Fin n} (hra : r ≠ a) (hrb : r ≠ b) (hrc : r ≠ c) :
    ∫ ω, η r ω * η a ω * η b ω * η c ω ∂μ = 0 := by
  let S : Finset (Fin n) := {r}
  let T : Finset (Fin n) := {a, b, c}
  have hST : Disjoint S T := by
    rw [Finset.disjoint_singleton_left]; simp [T, hra, hrb, hrc]
  have hind := hη_ind.indepFun_finset S T hST hη_m
  let g1 : (S → ℝ) → ℝ := fun g ↦ g ⟨r, Finset.mem_singleton_self r⟩
  let g2 : (T → ℝ) → ℝ := fun g ↦
    g ⟨a, by simp [T]⟩ * g ⟨b, by simp [T]⟩ * g ⟨c, by simp [T]⟩
  have hg1 : Measurable g1 := measurable_pi_apply _
  have hg2 : Measurable g2 := by dsimp only [g2]; fun_prop
  have hind' : (fun ω ↦ η r ω) ⟂ᵢ[μ] (fun ω ↦ η a ω * η b ω * η c ω) :=
    hind.comp hg1 hg2
  have h1_aem : AEStronglyMeasurable (fun ω ↦ η r ω) μ := (hη_m r).aestronglyMeasurable
  have h2_aem : AEStronglyMeasurable (fun ω ↦ η a ω * η b ω * η c ω) μ :=
    (((hη_m a).mul (hη_m b)).mul (hη_m c)).aestronglyMeasurable
  rw [show (fun ω ↦ η r ω * η a ω * η b ω * η c ω) =
      fun ω ↦ η r ω * (η a ω * η b ω * η c ω) by ext; ring,
    hind'.integral_fun_mul_eq_mul_integral h1_aem h2_aem, hη_mean r, zero_mul]

private lemma sum_sq_matrix_symm_split {n : ℕ} (Q : Fin n → Fin n → ℝ) (hQ : ∀ i j, Q i j = Q j i)
    (v : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, Q i j * (v i * v j)) =
      ∑ i : Fin n, Q i i * v i ^ 2 +
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (2 * Q p.1 p.2) * (v p.1 * v p.2) := by
  let S_lt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let S_gt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)
  have hprod :
      (∑ i : Fin n, ∑ j : Fin n, Q i j * (v i * v j)) =
        ∑ p : Fin n × Fin n, Q p.1 p.2 * (v p.1 * v p.2) :=
    (Fintype.sum_prod_type fun p : Fin n × Fin n ↦ Q p.1 p.2 * (v p.1 * v p.2)).symm
  have hsplit1 :
      (∑ p : Fin n × Fin n, Q p.1 p.2 * (v p.1 * v p.2)) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2),
          Q p.1 p.2 * (v p.1 * v p.2) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
          Q p.1 p.2 * (v p.1 * v p.2) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n ↦ p.1 = p.2)]
  have hdiag :
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2), Q p.1 p.2 * (v p.1 * v p.2) =
        ∑ i : Fin n, Q i i * v i ^ 2 := by
    refine Finset.sum_nbij' (fun p ↦ p.1) (fun i ↦ (i, i)) ?_ ?_ ?_ ?_ ?_ <;>
      simp [sq]
  have hoff :
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), Q p.1 p.2 * (v p.1 * v p.2) =
        ∑ p ∈ S_lt, Q p.1 p.2 * (v p.1 * v p.2) + ∑ p ∈ S_gt, Q p.1 p.2 * (v p.1 * v p.2) := by
    have hfilt : Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2) = S_lt ∪ S_gt := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S_lt, S_gt]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint S_lt S_gt := by
      rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1 h2
      simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    rw [hfilt, Finset.sum_union hdisj]
  have hswap :
      ∑ p ∈ S_gt, Q p.1 p.2 * (v p.1 * v p.2) = ∑ p ∈ S_lt, Q p.1 p.2 * (v p.1 * v p.2) := by
    refine Finset.sum_nbij' (fun p ↦ (p.2, p.1)) (fun p ↦ (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p hp
      simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro ⟨_, _⟩ _; rfl
    · intro ⟨_, _⟩ _; rfl
    · intro p _; dsimp only; rw [hQ p.1 p.2, mul_comm (v p.1) (v p.2)]
  rw [hprod, hsplit1, hdiag, hoff, hswap, ← two_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma two_mul_sum_lt_sq_le {n : ℕ} (Q : Fin n → Fin n → ℝ) (hQ : ∀ i j, Q i j = Q j i) :
    2 * ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), (Q p.1 p.2) ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, (Q i j) ^ 2 := by
  let S_lt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let S_gt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)
  have hswap : ∑ p ∈ S_gt, (Q p.1 p.2) ^ 2 = ∑ p ∈ S_lt, (Q p.1 p.2) ^ 2 := by
    refine Finset.sum_nbij' (fun p ↦ (p.2, p.1)) (fun p ↦ (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p hp
      simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro ⟨_, _⟩ _; rfl
    · intro ⟨_, _⟩ _; rfl
    · intro p _; dsimp only; rw [hQ p.1 p.2]
  have hdisj : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1 h2
    simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  rw [two_mul, show ∑ p ∈ S_lt, (Q p.1 p.2) ^ 2 + ∑ p ∈ S_lt, (Q p.1 p.2) ^ 2 =
      ∑ p ∈ S_lt, (Q p.1 p.2) ^ 2 + ∑ p ∈ S_gt, (Q p.1 p.2) ^ 2 by rw [hswap],
    ← Finset.sum_union hdisj,
    show (∑ i : Fin n, ∑ j : Fin n, (Q i j) ^ 2) = ∑ p : Fin n × Fin n, (Q p.1 p.2) ^ 2 from
      (Fintype.sum_prod_type fun p : Fin n × Fin n ↦ (Q p.1 p.2) ^ 2).symm]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

private lemma overdetermined_lit_prob_le_one_div_1000
    (d N n : ℕ) (hd : d = 32) (hN : N = 5) (hn : n = 1200 * 12 ^ d)
    (p_ε : ℝ) (hp_ε : p_ε = 1 / (100 * (n : ℝ)))
    (rad : Measure (Fin 4))
    (hrad_prob : IsProbabilityMeasure rad)
    (epsVal : Fin 4 → ℝ)
    (hepsVal : epsVal = fun k ↦ if k = 0 then 1 else if k = 1 then -1 else if k = 2 then 2 else -2)
    (hrad_mean : ∫ t : Fin 4, epsVal t ∂rad = 0)
    (hrad_var : ∫ t : Fin 4, (epsVal t) ^ 2 ∂rad = 1 + 3 * p_ε)
    (x : Fin n → Fin d → ℝ)
    (hx_lo : (1 / 2 : ℝ) • (1 : Matrix (Fin d → Fin (N + 1)) (Fin d → Fin (N + 1)) ℝ) ≤
      ProbabilityTheory.gramMatrix (designMatrix (-1 / 2) N x))
    (hx_hi : ProbabilityTheory.gramMatrix (designMatrix (-1 / 2) N x) ≤
      (3 / 2 : ℝ) • (1 : Matrix (Fin d → Fin (N + 1)) (Fin d → Fin (N + 1)) ℝ)) :
    let α : ℝ := -1 / 2
    let f : (Fin d → ℝ) → ℝ := fun _ ↦ (Real.sqrt (gammaConst d α))⁻¹
    let Y_b : (Fin n → Fin 4) → Fin n → ℝ := fun b i ↦ f (x i) + epsVal (b i)
    let νε : Measure (Fin n → Fin 4) := Measure.pi fun _ : Fin n ↦ rad
    νε.real {b |
      jacobiWeightedNormSq d α (fun z ↦ f z - jacobiOlsEstimator α N x (Y_b b) z) ≤ 15} ≤
      (1 / 1000 : ℝ) := by
  intro α f Y_b νε
  let σ : ℝ := Real.sqrt (1 + 3 * p_ε)
  let G := ProbabilityTheory.gramMatrix (designMatrix α N x)
  have hα : (-1 : ℝ) < α := by norm_num [α]
  have hn_pos : 0 < n := by rw [hn, hd]; positivity
  have hγ_pos : 0 < gammaConst d α := gammaConst_pos d hα
  have hγ_val : gammaConst d α = Real.pi ^ d := by
    rw [gammaConst_def, ProbabilityTheory.beta, show α + 1 = 1 / 2 by norm_num [α],
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one_half_eq, Real.Gamma_one, div_one,
      Real.mul_self_sqrt Real.pi_pos.le]
  have hf_eq_basis : f = tensorJacobiBasis d α 0 := by
    ext z; rw [tensorJacobiBasis_zero d hα z]
  have hf_coeff : ∀ m : Fin d → Fin (N + 1),
      jacobiCoeff d α f (fun j ↦ (m j).val) = if m = 0 then 1 else 0 := fun m ↦ by
    rw [jacobiCoeff_def, hf_eq_basis, jacobiWeightedInner_tensorJacobiBasis hα]
    by_cases hm : m = 0
    · subst hm; have h0 : (0 : Fin d → ℕ) = fun j ↦ ((0 : Fin d → Fin (N + 1)) j).val := rfl
      rw [ite_eq_left h0, ite_eq_left rfl]
    · have hne : (0 : Fin d → ℕ) ≠ fun j ↦ (m j).val :=
        fun h ↦ hm (funext fun j ↦ Fin.ext (congrFun h j).symm)
      rw [ite_eq_right hne, ite_eq_right hm]
  have hf_proj : ∀ z, jacobiProj d α N f z = f z := fun z ↦ by
    rw [jacobiProj_def]; simp_rw [hf_coeff]
    rw [Finset.sum_eq_single (0 : Fin d → Fin (N + 1)) (fun _ _ hm ↦ by simp [hm])
        (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl, one_mul,
      show (fun j : Fin d ↦ ((0 : Fin d → Fin (N + 1)) j).val) = 0 from rfl,
      ← hf_eq_basis]
  have hG_sym : G.IsSymm := ProbabilityTheory.gramMatrix_isSymm _
  have hpd := (posDef_and_l2CondNumber_le_of_loewner hG_sym (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
    (by simpa only [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] using hx_lo)
    (by simpa only [show (1 + (1 / 2 : ℝ)) = 3 / 2 by norm_num] using hx_hi)).1
  have hGu : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hpd.isUnit
  let κ := Fin d → Fin (N + 1)
  let F := designMatrix α N x
  have hp_pos : 0 < p_ε := by rw [hp_ε]; positivity
  have hp_lt : p_ε < 1 / 100 := by
    rw [hp_ε]
    have hn_ge : (1 : ℝ) < (n : ℝ) := by rw [hn, hd]; norm_num
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hσ_sq : σ ^ 2 = 1 + 3 * p_ε := Real.sq_sqrt (by linarith)
  have hσ_ge : 1 ≤ σ ^ 2 := by rw [hσ_sq]; linarith
  have hσ_le : σ ^ 2 ≤ 2 := by rw [hσ_sq]; linarith
  let c₀ : κ → ℝ := fun m ↦ jacobiCoeff d α f (fun j ↦ (m j).val)
  have hdiff_ols : ∀ b (m : κ), jacobiOlsCoeffs α N x (Y_b b) m - c₀ m =
      ProbabilityTheory.multipleOlsEstimate F
        (fun i ↦ Real.sqrt (gammaConst d α / (n : ℝ)) * epsVal (b i)) m := fun b m ↦ by
    have hy : (fun i : Fin n ↦ Real.sqrt (gammaConst d α / (n : ℝ)) * Y_b b i) =
        F *ᵥ c₀ + fun i ↦ Real.sqrt (gammaConst d α / (n : ℝ)) * epsVal (b i) := by
      ext i; dsimp only [Pi.add_apply, Matrix.mulVec, dotProduct, F, Y_b, c₀]
      rw [show (∑ m' : κ, designMatrix α N x i m' * jacobiCoeff d α f
          (fun j ↦ (m' j).val)) = Real.sqrt (gammaConst d α / (n : ℝ)) * jacobiProj d α N f (x i)
        by rw [jacobiProj_def, Finset.mul_sum]
           exact Finset.sum_congr rfl fun _ _ ↦ by rw [designMatrix_apply]; ring,
        hf_proj]; ring
    have hGuF : IsUnit (ProbabilityTheory.gramMatrix F).det := hGu
    rw [jacobiOlsCoeffs_def]
    change ProbabilityTheory.multipleOlsEstimate F
        (fun i ↦ Real.sqrt (gammaConst d α / (n : ℝ)) * Y_b b i) m - c₀ m = _
    rw [hy, ProbabilityTheory.multipleOlsEstimate_mulVec_add hGuF]
    simp
  have hf_meas : AEStronglyMeasurable f (volume.restrict (unitCube d)) :=
    continuous_const.aestronglyMeasurable
  have hf_L2 : IntegrableOn (fun z ↦ f z ^ 2 * tensorWeight d α z) (unitCube d) volume := by
    rw [show (fun z ↦ f z ^ 2 * tensorWeight d α z) = fun z ↦
        (gammaConst d α)⁻¹ * tensorWeight d α z by
      ext z; simp only [f, inv_pow, Real.sq_sqrt hγ_pos.le]]
    exact (integrableOn_tensorWeight hα).const_mul _
  let A : Fin n → κ → ℝ := fun i m ↦ Real.sqrt (gammaConst d α / (n : ℝ)) * ∑ k : κ, G⁻¹ m k * F i k
  let Q : Fin n → Fin n → ℝ := fun i j ↦ ∑ m : κ, A i m * A j m
  let L : (Fin n → Fin 4) → ℝ := fun b ↦
    jacobiWeightedNormSq d α (fun z ↦ f z - jacobiOlsEstimator α N x (Y_b b) z)
  have hL_eq : ∀ b, L b = ∑ i : Fin n, ∑ j : Fin n, Q i j * (epsVal (b i) * epsVal (b j)) := by
    intro b
    have hpyth := jacobiWeightedNormSq_sub_estimator hα N hf_meas hf_L2 x (Y_b b)
    have h0 : jacobiWeightedNormSq d α (fun z ↦ f z - jacobiProj d α N f z) = 0 := by
      simp [jacobiWeightedNormSq_def, hf_proj]
    rw [show L b = jacobiWeightedNormSq d α (fun z ↦ f z - jacobiOlsEstimator α N x (Y_b b) z)
        from rfl, hpyth, h0, zero_add]
    dsimp only [c₀] at hdiff_ols
    simp_rw [hdiff_ols]
    have hlin : ∀ m : κ,
        ProbabilityTheory.multipleOlsEstimate F
          (fun i ↦ Real.sqrt (gammaConst d α / (n : ℝ)) * epsVal (b i)) m =
        ∑ i : Fin n, A i m * epsVal (b i) := fun m ↦ by
      simp only [ProbabilityTheory.multipleOlsEstimate_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply]
      calc ∑ k : κ, G⁻¹ m k * ∑ i : Fin n, F i k *
            (Real.sqrt (gammaConst d α / (n : ℝ)) * epsVal (b i))
          = ∑ i : Fin n, ∑ k : κ, G⁻¹ m k * F i k *
              (Real.sqrt (gammaConst d α / (n : ℝ)) * epsVal (b i)) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ i : Fin n, A i m * epsVal (b i) := Finset.sum_congr rfl fun i _ ↦ by
              dsimp only [A]; rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hlin, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [Q]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hQ_sym : ∀ i j, Q i j = Q j i := fun i j ↦ by
    dsimp only [Q]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hQ_sum : ∑ i : Fin n, ∑ j : Fin n, (Q i j) ^ 2 ≤
      (gammaConst d α / (n : ℝ)) ^ 2 * (4 * (((N + 1) ^ d : ℕ) : ℝ)) := by
    have hQQ : ∑ i : Fin n, ∑ j : Fin n, (Q i j) ^ 2 =
        ∑ m₁ : κ, ∑ m₂ : κ, (∑ i : Fin n, A i m₁ * A i m₂) ^ 2 := by
      simp only [Q, sq]
      calc ∑ i : Fin n, ∑ j : Fin n, (∑ m₁ : κ, A i m₁ * A j m₁) * ∑ m₂ : κ, A i m₂ * A j m₂
          = ∑ i : Fin n, ∑ j : Fin n, ∑ m₁ : κ, ∑ m₂ : κ,
              (A i m₁ * A i m₂) * (A j m₁ * A j m₂) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul_sum]
              exact Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ by ring
        _ = ∑ i : Fin n, ∑ m₁ : κ, ∑ m₂ : κ, ∑ j : Fin n,
              (A i m₁ * A i m₂) * (A j m₁ * A j m₂) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_comm
        _ = ∑ m₁ : κ, ∑ m₂ : κ, (∑ i : Fin n, A i m₁ * A i m₂) *
              (∑ j : Fin n, A j m₁ * A j m₂) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
              rw [Finset.sum_mul_sum]
        _ = ∑ m₁ : κ, ∑ m₂ : κ, (∑ i : Fin n, A i m₁ * A i m₂) * ∑ i : Fin n, A i m₁ * A i m₂ :=
              rfl
    rw [hQQ]
    have hA_inv : ∀ m₁ m₂ : κ, ∑ i : Fin n, A i m₁ * A i m₂ =
        (gammaConst d α / (n : ℝ)) * G⁻¹ m₁ m₂ := fun m₁ m₂ ↦ by
      have hs := sum_inv_mul_trans_eq_inv F hG_sym hGu (Real.sqrt (gammaConst d α / (n : ℝ))) m₁ m₂
      rwa [Real.sq_sqrt (div_nonneg hγ_pos.le (Nat.cast_nonneg n))] at hs
    simp_rw [hA_inv, mul_pow, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hrow : ∀ m₁ : κ, ∑ m₂ : κ, (G⁻¹ m₁ m₂) ^ 2 ≤ 4 := fun m₁ ↦ by
      have hr := sum_row_sq_inv_le_of_loewner hG_sym hGu (by norm_num : (1 / 2 : ℝ) < 1)
        (by simpa only [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] using hx_lo) m₁
      exact hr.trans_eq (by norm_num)
    calc ∑ m₁ : κ, ∑ m₂ : κ, (G⁻¹ m₁ m₂) ^ 2
        ≤ ∑ _m₁ : κ, (4 : ℝ) := Finset.sum_le_sum fun m₁ _ ↦ hrow m₁
      _ = 4 * (((N + 1) ^ d : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]; ring
  let μ_L : ℝ := σ ^ 2 * ∑ i : Fin n, Q i i
  have hμ_L_ge : (2 / 3 : ℝ) * (gammaConst d α * σ ^ 2 * (((N + 1) ^ d : ℕ) : ℝ) / (n : ℝ)) ≤
      μ_L := by
    have hQii_sum : ∑ i : Fin n, Q i i = (gammaConst d α / (n : ℝ)) * ∑ m : κ, G⁻¹ m m := by
      dsimp only [Q]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hs := sum_inv_mul_trans_eq_inv F hG_sym hGu (Real.sqrt (gammaConst d α / (n : ℝ))) m m
      rwa [Real.sq_sqrt (div_nonneg hγ_pos.le (Nat.cast_nonneg n))] at hs
    have hdiag_ge : (((N + 1) ^ d : ℕ) : ℝ) * (2 / 3 : ℝ) ≤ ∑ m : κ, G⁻¹ m m := by
      have hterm : ∀ m : κ, (2 / 3 : ℝ) ≤ G⁻¹ m m := fun m ↦
        (inv_diag_ge_of_loewner hG_sym (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)
          (by simpa only [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] using hx_lo)
          (by simpa only [show (1 + (1 / 2 : ℝ)) = 3 / 2 by norm_num] using hx_hi) m).trans_eq'
          (by norm_num)
      calc (((N + 1) ^ d : ℕ) : ℝ) * (2 / 3 : ℝ)
          = ∑ _m : κ, (2 / 3 : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ m : κ, G⁻¹ m m := Finset.sum_le_sum fun m _ ↦ hterm m
    dsimp only [μ_L]; rw [hQii_sum]
    have hmul := mul_le_mul_of_nonneg_left hdiag_ge (mul_nonneg (sq_nonneg σ)
      (div_nonneg hγ_pos.le (Nat.cast_nonneg n)))
    exact le_of_eq_of_le (by ring) (hmul.trans_eq (by ring))
  have hμ_L_gt_100 : 100 < μ_L := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hratio : (390625 / 1200 : ℝ) < gammaConst d α * (((N + 1) ^ d : ℕ) : ℝ) / (n : ℝ) := by
      rw [hγ_val, hn, hN, hd]
      have h3 : ((3 / 2 : ℝ) ^ 32) < (Real.pi / 2) ^ 32 :=
        pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
      have hnum : (390625 / 1200 : ℝ) < (3 / 2 : ℝ) ^ 32 / 1200 := by norm_num
      have h12 : (((5 + 1) ^ 32 : ℕ) : ℝ) / ((1200 * 12 ^ 32 : ℕ) : ℝ) =
          (1 / 2 : ℝ) ^ 32 / 1200 := by push_cast; norm_num
      calc (390625 / 1200 : ℝ) < (3 / 2 : ℝ) ^ 32 / 1200 := hnum
        _ < (Real.pi / 2) ^ 32 / 1200 := div_lt_div_of_pos_right h3 (by norm_num)
        _ = Real.pi ^ 32 * ((1 / 2 : ℝ) ^ 32 / 1200) := by rw [div_pow]; ring
        _ = Real.pi ^ 32 * (((5 + 1) ^ 32 : ℕ) : ℝ) / ((1200 * 12 ^ 32 : ℕ) : ℝ) := by
              rw [← h12]; ring
    have hmul : (390625 / 1200 : ℝ) ≤
        gammaConst d α * σ ^ 2 * (((N + 1) ^ d : ℕ) : ℝ) / (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hσ_ge
        (div_nonneg (mul_nonneg hγ_pos.le (Nat.cast_nonneg ((N + 1) ^ d))) (Nat.cast_nonneg n))
      rw [mul_one, show gammaConst d α * (((N + 1) ^ d : ℕ) : ℝ) / (n : ℝ) * σ ^ 2 =
        gammaConst d α * σ ^ 2 * (((N + 1) ^ d : ℕ) : ℝ) / (n : ℝ) by ring] at h1
      linarith
    linarith
  let η : Fin n → (Fin n → Fin 4) → ℝ := fun i b ↦ epsVal (b i)
  have hη_m : ∀ i, Measurable (η i) := fun i ↦ (measurable_of_countable epsVal).comp
    (measurable_pi_apply i)
  have hη_ind : iIndepFun η νε := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n ↦ rad)
    (X := fun _ t ↦ epsVal t) fun _ ↦ (measurable_of_countable epsVal).aemeasurable
  have hη_bd : ∀ i b, |η i b| ≤ 2 := fun i b ↦ by
    change |epsVal (b i)| ≤ 2; rw [hepsVal]; generalize b i = k; fin_cases k <;> norm_num
  have hη_mean : ∀ i, ∫ b, η i b ∂νε = 0 := fun i ↦ by
    have hlaw : HasLaw (fun b : Fin n → Fin 4 ↦ b i) rad νε :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ rad) i).hasLaw
    simpa only [Function.comp_def, η] using
      (hlaw.integral_comp (measurable_of_countable epsVal).aestronglyMeasurable).trans hrad_mean
  have hη_var : ∀ i, ∫ b, (η i b) ^ 2 ∂νε = σ ^ 2 := fun i ↦ by
    have hlaw : HasLaw (fun b : Fin n → Fin 4 ↦ b i) rad νε :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ rad) i).hasLaw
    rw [hσ_sq]
    simpa only [Function.comp_def, η] using (hlaw.integral_comp
      ((measurable_of_countable epsVal).pow_const 2).aestronglyMeasurable).trans hrad_var
  let D : (Fin n → Fin 4) → ℝ := fun b ↦ ∑ i : Fin n, Q i i * ((η i b) ^ 2 - σ ^ 2)
  let S_lt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let O : (Fin n → Fin 4) → ℝ := fun b ↦ ∑ p ∈ S_lt, (2 * Q p.1 p.2) * (η p.1 b * η p.2 b)
  have hL_sub : ∀ b, L b - μ_L = D b + O b := fun b ↦ by
    rw [hL_eq b, sum_sq_matrix_symm_split Q hQ_sym (fun i ↦ η i b)]
    dsimp only [μ_L, D, O]
    rw [add_sub_right_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [show ∀ i : Fin n, Q i i * (η i b) ^ 2 - σ ^ 2 * Q i i =
        Q i i * ((η i b) ^ 2 - σ ^ 2) from fun i ↦ by ring]
    rfl
  have hD_int : ∫ b, (D b) ^ 2 ∂νε ≤ 9 * ∑ i : Fin n, (Q i i) ^ 2 := by
    let Di : Fin n → (Fin n → Fin 4) → ℝ := fun i b ↦ Q i i * ((η i b) ^ 2 - σ ^ 2)
    have hDi_ind : iIndepFun Di νε :=
      hη_ind.comp (fun i t ↦ Q i i * (t ^ 2 - σ ^ 2)) fun i ↦ by fun_prop
    have hDi_L2 : ∀ i, MemLp (Di i) 2 νε := fun i ↦
      MemLp.of_bound ((measurable_const.mul (((hη_m i).pow_const 2).sub
        measurable_const)).aestronglyMeasurable) (|Q i i| * 3) (ae_of_all _ fun b ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hsq_bd : 1 ≤ (η i b) ^ 2 ∧ (η i b) ^ 2 ≤ 4 := by
          change 1 ≤ (epsVal (b i)) ^ 2 ∧ (epsVal (b i)) ^ 2 ≤ 4
          rw [hepsVal]; generalize b i = k; fin_cases k <;> norm_num
        exact abs_le.mpr ⟨by linarith, by linarith⟩)
    have hDi_mean : ∀ i, ∫ b, Di i b ∂νε = 0 := fun i ↦ by
      have hint : Integrable (fun b ↦ (η i b) ^ 2) νε :=
        Integrable.of_bound ((hη_m i).pow_const 2).aestronglyMeasurable 4
          (ae_of_all _ fun b ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) (hη_bd i b) 2).trans_eq (by norm_num))
      dsimp only [Di]
      rw [integral_const_mul, integral_sub hint (integrable_const _), hη_var i,
        integral_const, probReal_univ, one_smul, sub_self, mul_zero]
    rw [show D = fun b ↦ ∑ i : Fin n, Di i b from rfl,
      integral_sum_sq_eq_sum_of_iIndepFun hDi_ind hDi_L2 hDi_mean, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hbd_sq : ∀ b, (Di i b) ^ 2 ≤ 9 * (Q i i) ^ 2 := fun b ↦ by
      have h1 : |((η i b) ^ 2 - σ ^ 2)| ≤ 3 := by
        have hsq_bd : 1 ≤ (η i b) ^ 2 ∧ (η i b) ^ 2 ≤ 4 := by
          change 1 ≤ (epsVal (b i)) ^ 2 ∧ (epsVal (b i)) ^ 2 ≤ 4
          rw [hepsVal]; generalize b i = k; fin_cases k <;> norm_num
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : ((η i b) ^ 2 - σ ^ 2) ^ 2 ≤ 9 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (by norm_num)
      dsimp only [Di]; rw [mul_pow]; nlinarith [sq_nonneg (Q i i)]
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      (integrable_const _) (ae_of_all _ hbd_sq)).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  have hO_int : ∫ b, (O b) ^ 2 ∂νε ≤ 2 * σ ^ 4 * ∑ i : Fin n, ∑ j : Fin n, (Q i j) ^ 2 := by
    let W : Fin n × Fin n → (Fin n → Fin 4) → ℝ :=
      fun p b ↦ (2 * Q p.1 p.2) * (η p.1 b * η p.2 b)
    have hW_int : ∀ p q, Integrable (fun b ↦ W p b * W q b) νε := fun p q ↦
      Integrable.of_bound ((measurable_const.mul ((hη_m p.1).mul (hη_m p.2))).mul
        (measurable_const.mul ((hη_m q.1).mul (hη_m q.2)))).aestronglyMeasurable
        (|2 * Q p.1 p.2| * 4 * (|2 * Q q.1 q.2| * 4)) (ae_of_all _ fun b ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
        · rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _); rw [abs_mul]
          exact (mul_le_mul (hη_bd p.1 b) (hη_bd p.2 b) (abs_nonneg _) (by norm_num)).trans_eq
            (by norm_num)
        · rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _); rw [abs_mul]
          exact (mul_le_mul (hη_bd q.1 b) (hη_bd q.2 b) (abs_nonneg _) (by norm_num)).trans_eq
            (by norm_num))
    rw [show (fun b ↦ (O b) ^ 2) = fun b ↦ ∑ p ∈ S_lt, ∑ q ∈ S_lt, W p b * W q b by
        ext b; dsimp only [O, W]; rw [sq, Finset.sum_mul_sum],
      integral_finsetSum S_lt fun p _ ↦ integrable_finsetSum S_lt fun q _ ↦ hW_int p q]
    have hdiag : ∀ p ∈ S_lt, ∑ q ∈ S_lt, ∫ b, W p b * W q b ∂νε =
        4 * σ ^ 4 * (Q p.1 p.2) ^ 2 := fun p hp ↦ by
      have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      rw [Finset.sum_eq_single p]
      · have hind_p := hη_ind.indepFun hp_lt.ne
        have ha1 : AEStronglyMeasurable (fun b ↦ (η p.1 b) ^ 2) νε :=
          ((hη_m p.1).pow_const 2).aestronglyMeasurable
        have ha2 : AEStronglyMeasurable (fun b ↦ (η p.2 b) ^ 2) νε :=
          ((hη_m p.2).pow_const 2).aestronglyMeasurable
        have hind_sq : (fun b ↦ (η p.1 b) ^ 2) ⟂ᵢ[νε] (fun b ↦ (η p.2 b) ^ 2) :=
          hind_p.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
        rw [show (fun b ↦ W p b * W p b) = fun b ↦
            (4 * (Q p.1 p.2) ^ 2) * ((η p.1 b) ^ 2 * (η p.2 b) ^ 2) by
            ext b; dsimp only [W]; ring,
          integral_const_mul, hind_sq.integral_fun_mul_eq_mul_integral ha1 ha2,
          hη_var p.1, hη_var p.2]
        ring
      · intro q hq hqp
        have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
        rw [show (fun b ↦ W p b * W q b) = fun b ↦
            ((2 * Q p.1 p.2) * (2 * Q q.1 q.2)) * (η p.1 b * η p.2 b * η q.1 b * η q.2 b) by
            ext b; dsimp only [W]; ring,
          integral_const_mul]
        by_cases h1 : p.1 ≠ q.1 ∧ p.1 ≠ q.2
        · rw [integrable_mul_four_zero hη_ind hη_m hη_mean hp_lt.ne h1.1 h1.2, mul_zero]
        · push Not at h1
          have h2 : p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
            rcases eq_or_ne p.1 q.1 with ha | ha
            · refine ⟨by omega, fun hb ↦ hqp (Prod.ext ha hb).symm⟩
            · have ha' := h1 ha; refine ⟨by omega, by omega⟩
          rw [show (fun b ↦ η p.1 b * η p.2 b * η q.1 b * η q.2 b) =
              fun b ↦ η p.2 b * η p.1 b * η q.1 b * η q.2 b by ext; ring,
            integrable_mul_four_zero hη_ind hη_m hη_mean hp_lt.ne.symm h2.1 h2.2, mul_zero]
      · intro hp'; exact absurd hp hp'
    simp_rw [integral_finsetSum S_lt fun q _ ↦ hW_int _ q]
    rw [Finset.sum_congr rfl hdiag, ← Finset.mul_sum,
      show 4 * σ ^ 4 * ∑ p ∈ S_lt, (Q p.1 p.2) ^ 2 =
        2 * σ ^ 4 * (2 * ∑ p ∈ S_lt, (Q p.1 p.2) ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (two_mul_sum_lt_sq_le Q hQ_sym) (by positivity)
  have hD_m : Measurable D := Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul (((hη_m i).pow_const 2).sub measurable_const)
  have hO_m : Measurable O := Finset.measurable_sum S_lt fun p _ ↦
    measurable_const.mul ((hη_m p.1).mul (hη_m p.2))
  have hD_int_sq : Integrable (fun b ↦ (D b) ^ 2) νε := by
    let C_D := ∑ i : Fin n, |Q i i| * 3
    refine Integrable.of_bound (hD_m.pow_const 2).aestronglyMeasurable (C_D ^ 2)
      (ae_of_all _ fun b ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hDb : |D b| ≤ C_D := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hsq_bd : 1 ≤ (η i b) ^ 2 ∧ (η i b) ^ 2 ≤ 4 := by
        change 1 ≤ (epsVal (b i)) ^ 2 ∧ (epsVal (b i)) ^ 2 ≤ 4
        rw [hepsVal]; generalize b i = k; fin_cases k <;> norm_num
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hDb 2
  have hO_int_sq : Integrable (fun b ↦ (O b) ^ 2) νε := by
    let C_O := ∑ p ∈ S_lt, |2 * Q p.1 p.2| * 4
    refine Integrable.of_bound (hO_m.pow_const 2).aestronglyMeasurable (C_O ^ 2)
      (ae_of_all _ fun b ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hOb : |O b| ≤ C_O := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _); rw [abs_mul]
      exact (mul_le_mul (hη_bd p.1 b) (hη_bd p.2 b) (abs_nonneg _) (by norm_num)).trans_eq
        (by norm_num))
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hOb 2
  have hpt : ∀ b, (L b - μ_L) ^ 2 ≤ 2 * (D b) ^ 2 + 2 * (O b) ^ 2 := fun b ↦ by
    rw [hL_sub b]; nlinarith [sq_nonneg (D b - O b)]
  have hL_diff_int : Integrable (fun b ↦ (L b - μ_L) ^ 2) νε :=
    ((hD_int_sq.const_mul 2).add (hO_int_sq.const_mul 2)).mono'
      ((show (fun b ↦ (L b - μ_L) ^ 2) = fun b ↦ (D b + O b) ^ 2 by ext b; rw [hL_sub b]) ▸
        ((hD_m.add hO_m).pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun b ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt b)
  have hvar_le : ∫ b, (L b - μ_L) ^ 2 ∂νε ≤
      136 * (gammaConst d α / (n : ℝ)) ^ 2 * (((N + 1) ^ d : ℕ) : ℝ) := by
    have hint_le : ∫ b, (L b - μ_L) ^ 2 ∂νε ≤
        2 * ∫ b, (D b) ^ 2 ∂νε + 2 * ∫ b, (O b) ^ 2 ∂νε := by
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
        ((hD_int_sq.const_mul 2).add (hO_int_sq.const_mul 2))
        (ae_of_all _ hpt)).trans_eq ?_
      change ∫ b, 2 * (D b) ^ 2 + 2 * (O b) ^ 2 ∂νε = _
      rw [integral_add (hD_int_sq.const_mul 2) (hO_int_sq.const_mul 2),
        integral_const_mul, integral_const_mul]
    have hdiag_le : ∑ i : Fin n, (Q i i) ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, (Q i j) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (f := fun j : Fin n ↦ (Q i j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hσ4 : σ ^ 4 ≤ 4 := by
      rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring]
      exact (pow_le_pow_left₀ (sq_nonneg _) hσ_le 2).trans_eq (by norm_num)
    have hsum_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (Q i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc ∫ b, (L b - μ_L) ^ 2 ∂νε
        ≤ 2 * (9 * ∑ i : Fin n, (Q i i) ^ 2) +
            2 * (2 * σ ^ 4 * ∑ i : Fin n, ∑ j : Fin n, (Q i j) ^ 2) := by linarith
      _ ≤ 18 * (∑ i : Fin n, ∑ j : Fin n, (Q i j) ^ 2) +
            16 * (∑ i : Fin n, ∑ j : Fin n, (Q i j) ^ 2) := by
          have h1 : 2 * (9 * ∑ i : Fin n, (Q i i) ^ 2) ≤
              18 * (∑ i : Fin n, ∑ j : Fin n, (Q i j) ^ 2) := by linarith
          have h2 : 2 * (2 * σ ^ 4 * ∑ i : Fin n, ∑ j : Fin n, (Q i j) ^ 2) ≤
              16 * (∑ i : Fin n, ∑ j : Fin n, (Q i j) ^ 2) := by nlinarith
          linarith
      _ = 34 * ∑ i : Fin n, ∑ j : Fin n, (Q i j) ^ 2 := by ring
      _ ≤ 34 * ((gammaConst d α / (n : ℝ)) ^ 2 * (4 * (((N + 1) ^ d : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hQ_sum (by norm_num)
      _ = 136 * (gammaConst d α / (n : ℝ)) ^ 2 * (((N + 1) ^ d : ℕ) : ℝ) := by ring
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := νε)
    (ae_of_all _ fun _ ↦ sq_nonneg _) hL_diff_int ((μ_L / 2) ^ 2)
  have hsub : {b : Fin n → Fin 4 |
      jacobiWeightedNormSq d α (fun z ↦ f z - jacobiOlsEstimator α N x (Y_b b) z) ≤ 15} ⊆
      {b : Fin n → Fin 4 | (μ_L / 2) ^ 2 ≤ (L b - μ_L) ^ 2} := fun b hb ↦ by
    have hLb_15 : L b ≤ 15 := hb
    have hdiff_ge : μ_L / 2 ≤ μ_L - L b := by linarith
    exact (pow_le_pow_left₀ (by linarith : 0 ≤ μ_L / 2) hdiff_ge 2).trans_eq (by ring)
  have hmu_sq_ge : (1 / 9 : ℝ) * (gammaConst d α / (n : ℝ)) ^ 2 *
      (((N + 1) ^ d : ℕ) : ℝ) ^ 2 ≤ (μ_L / 2) ^ 2 := by
    have hbase : (1 / 3 : ℝ) * (gammaConst d α / (n : ℝ)) * (((N + 1) ^ d : ℕ) : ℝ) ≤ μ_L / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hσ_ge
        (div_nonneg (mul_nonneg hγ_pos.le (Nat.cast_nonneg ((N + 1) ^ d))) (Nat.cast_nonneg n))
      rw [mul_one, show gammaConst d α * (((N + 1) ^ d : ℕ) : ℝ) / (n : ℝ) * σ ^ 2 =
        gammaConst d α * σ ^ 2 * (((N + 1) ^ d : ℕ) : ℝ) / (n : ℝ) by ring] at h1
      calc (1 / 3 : ℝ) * (gammaConst d α / (n : ℝ)) * (((N + 1) ^ d : ℕ) : ℝ)
          = (1 / 3 : ℝ) * (gammaConst d α * (((N + 1) ^ d : ℕ) : ℝ) / (n : ℝ)) := by ring
        _ ≤ (1 / 3 : ℝ) * (gammaConst d α * σ ^ 2 * (((N + 1) ^ d : ℕ) : ℝ) / (n : ℝ)) := by
            linarith
        _ ≤ μ_L / 2 := by linarith
    have hsq := pow_le_pow_left₀ (by positivity) hbase 2
    exact hsq.trans_eq' (by ring)
  have hmeas_mono := measureReal_mono (μ := νε) hsub
  have hprob_le : νε.real {b : Fin n → Fin 4 | (μ_L / 2) ^ 2 ≤ (L b - μ_L) ^ 2} ≤
      (136 * (gammaConst d α / (n : ℝ)) ^ 2 * (((N + 1) ^ d : ℕ) : ℝ)) /
        ((1 / 9 : ℝ) * (gammaConst d α / (n : ℝ)) ^ 2 * (((N + 1) ^ d : ℕ) : ℝ) ^ 2) := by
    rw [le_div_iff₀' (by positivity)]
    exact (mul_le_mul_of_nonneg_right hmu_sq_ge measureReal_nonneg).trans (hmarkov.trans hvar_le)
  have hcard_pos : (0 : ℝ) < (((N + 1) ^ d : ℕ) : ℝ) := by positivity
  have hgam_n_pos : 0 < gammaConst d α / (n : ℝ) := by positivity
  have hfrac :
      (136 * (gammaConst d α / (n : ℝ)) ^ 2 * (((N + 1) ^ d : ℕ) : ℝ)) /
        ((1 / 9 : ℝ) * (gammaConst d α / (n : ℝ)) ^ 2 * (((N + 1) ^ d : ℕ) : ℝ) ^ 2) =
      1224 / (((N + 1) ^ d : ℕ) : ℝ) := by
    field_simp [hgam_n_pos.ne', hcard_pos.ne']; ring
  have h1224 : (1224 : ℝ) / (((N + 1) ^ d : ℕ) : ℝ) ≤ 1 / 1000 := by
    rw [hN, hd]; norm_num
  exact hmeas_mono.trans ((hprob_le.trans_eq hfrac).trans h1224)

/-- **Source Erratum Disproof (Theorem 2, `\eqref{Eq3.18}` missing `γ_{α, d}` and `PosDef`)**:
in the genuinely overdetermined, well-conditioned high-probability stability regime
`d = 32, α = -1 / 2, N = 5, n = 1200 * 12 ^ 32 ≫ (N + 1) ^ d`
(`P((G ω).PosDef ∧ κ₂(G ω) ≤ 3) ≥ 999 / 1000`, Remark 2 threshold satisfied), with
`f ≡ (√γ_{α, d})⁻¹` (`‖π_N f‖_α = 1`, `δ = 1 / 2`) and bounded centered 4-point noise
`ε_i ∈ {±1, ±2}` (`M_ε = 1`, `p_ε = 1 / (100 * n)`), both `{ω | (G ω).PosDef ∧ E_lit ω}` and
`{ω | E_lit ω}` have probability strictly below the claimed literal lower bound of
`\eqref{Eq3.18}`. -/
private lemma not_theorem2_literal_overdetermined_aux
    (d N n : ℕ) (hd : d = 32) (hN : N = 5) (hn : n = 1200 * 12 ^ d) :
    let α : ℝ := -1 / 2
    let f : (Fin d → ℝ) → ℝ := fun _ ↦ (Real.sqrt (gammaConst d α))⁻¹
    let M_N : ℝ := (Real.sqrt (gammaConst d α))⁻¹
    let M_ε : ℝ := 1; let p_ε : ℝ := 1 / (100 * (n : ℝ))
    let σ : ℝ := Real.sqrt (1 + 3 * p_ε); let δ : ℝ := 1 / 2
    let νX : Measure (Fin n → Fin d → ℝ) := Measure.pi fun _ : Fin n ↦ betaProdMeasure d α
    let rad : Measure (Fin 4) :=
      (ENNReal.ofReal ((1 - p_ε) / 2)) • Measure.dirac 0 +
      (ENNReal.ofReal ((1 - p_ε) / 2)) • Measure.dirac 1 +
      (ENNReal.ofReal (p_ε / 2)) • Measure.dirac 2 +
      (ENNReal.ofReal (p_ε / 2)) • Measure.dirac 3
    let νε : Measure (Fin n → Fin 4) := Measure.pi fun _ : Fin n ↦ rad
    let μ : Measure ((Fin n → Fin d → ℝ) × (Fin n → Fin 4)) := νX.prod νε
    let X : Fin n → ((Fin n → Fin d → ℝ) × (Fin n → Fin 4)) → Fin d → ℝ := fun i ω ↦ ω.1 i
    let epsVal : Fin 4 → ℝ := fun k ↦
      if k = 0 then 1 else if k = 1 then -1 else if k = 2 then 2 else -2
    let ε : Fin n → ((Fin n → Fin d → ℝ) × (Fin n → Fin 4)) → ℝ := fun i ω ↦ epsVal (ω.2 i)
    let Y : Fin n → ((Fin n → Fin d → ℝ) × (Fin n → Fin 4)) → ℝ := fun i ω ↦ f (X i ω) + ε i ω
    let G : ((Fin n → Fin d → ℝ) × (Fin n → Fin 4)) →
        Matrix (Fin d → Fin (N + 1)) (Fin d → Fin (N + 1)) ℝ :=
      fun ω ↦ ProbabilityTheory.gramMatrix (designMatrix α N (X · ω))
    let E_lit : ((Fin n → Fin d → ℝ) × (Fin n → Fin 4)) → Prop := fun ω ↦
      jacobiWeightedNorm d α (fun x ↦ f x - jacobiOlsEstimator α N (X · ω) (Y · ω) x) ≤
        jacobiWeightedNorm d α (fun x ↦ f x - jacobiProj d α N f x) +
          Real.sqrt ((G ω).l2CondNumber) * Real.sqrt ((0 : ℝ) ^ 2 + σ ^ 2 + δ) /
            Real.sqrt (1 - δ / jacobiWeightedNorm d α (jacobiProj d α N f))
    let P_claim : ℝ :=
      (1 - p_ε) ^ n -
        Real.exp (-2 * (n : ℝ) * δ ^ 2 / (gammaConst d α ^ 2 * M_N ^ 4)) -
        Real.exp (- (n : ℝ) * δ ^ 2 / (gammaConst d α ^ 2 * max ((0 : ℝ) ^ 4) (M_ε ^ 4)))
    IsProbabilityMeasure μ ∧ 1 ≤ d ∧ 1 ≤ N ∧ (N + 1) ^ d ≤ n ∧
    3 / (1 / 2 : ℝ) ^ 2 * Real.log (2 * (((N + 1) ^ d : ℕ) : ℝ) / (1 / 1000 : ℝ)) *
      (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d ≤ (n : ℝ) ∧
    (999 / 1000 : ℝ) ≤ μ.real {ω | (G ω).PosDef ∧ (G ω).l2CondNumber ≤ 3} ∧
    0 < M_N ∧ 0 < M_ε ∧ 0 < p_ε ∧ p_ε < 1 ∧ 0 < σ ∧ 0 < δ ∧
    (∀ i, HasLaw (X i) (betaProdMeasure d α) μ) ∧ iIndepFun X μ ∧ iIndepFun ε μ ∧
    IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) μ ∧
    (∀ i, MemLp (ε i) 2 μ) ∧ (∀ i, ∫ ω, ε i ω ∂μ = 0) ∧
    (∀ i, ∫ ω, (ε i ω) ^ 2 ∂μ = σ ^ 2) ∧ (∀ i, μ.real {ω | M_ε < |ε i ω|} = p_ε) ∧
    jacobiWeightedNorm d α (jacobiProj d α N f) = 1 ∧
    δ < jacobiWeightedNorm d α (jacobiProj d α N f) ∧
    δ < jacobiWeightedNormSq d α (jacobiProj d α N f) ∧
    (∀ x ∈ unitCube d, |jacobiProj d α N f x| ≤ M_N) ∧
    (∀ x ∈ unitCube d, |f x| ≤ M_N) ∧
    (∀ x ∈ unitCube d, |f x - jacobiProj d α N f x| = 0) ∧
    μ.real {ω | (G ω).PosDef ∧ E_lit ω} < P_claim ∧
    μ.real {ω | E_lit ω} < P_claim := by
  intro α f M_N M_ε p_ε σ δ νX rad νε μ X epsVal ε Y G E_lit P_claim
  have hα : (-1 : ℝ) < α := by norm_num [α]
  have hα_ge : -1 / 2 ≤ α := by norm_num [α]
  have hn_pos : 0 < n := by rw [hn, hd]; positivity
  have hp_pos : 0 < p_ε := by dsimp only [p_ε]; rw [hn, hd]; positivity
  have hp_lt_one : p_ε < 1 := by dsimp only [p_ε]; rw [hn, hd]; norm_num
  have hp_lt_100 : p_ε < 1 / 100 := by dsimp only [p_ε]; rw [hn, hd]; norm_num
  have : IsProbabilityMeasure (betaProdMeasure d α) := isProbabilityMeasure_betaProdMeasure d hα
  have : IsProbabilityMeasure νX := by dsimp [νX]; infer_instance
  have : IsProbabilityMeasure rad := ⟨by
    simp only [rad, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith),
      ← ENNReal.ofReal_add (by linarith) (by linarith),
      ← ENNReal.ofReal_add (by linarith) (by linarith),
      show (1 - p_ε) / 2 + (1 - p_ε) / 2 + p_ε / 2 + p_ε / 2 = 1 by ring, ENNReal.ofReal_one]⟩
  have : IsProbabilityMeasure νε := by dsimp [νε]; infer_instance
  have hμ_prob : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hγ_pos : 0 < gammaConst d α := gammaConst_pos d hα
  have hγ_val : gammaConst d α = Real.pi ^ d := by
    rw [gammaConst_def, ProbabilityTheory.beta, show α + 1 = 1 / 2 by norm_num [α],
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one_half_eq, Real.Gamma_one, div_one,
      Real.mul_self_sqrt Real.pi_pos.le]
  have hf_eq_basis : f = tensorJacobiBasis d α 0 := by
    ext z; rw [tensorJacobiBasis_zero d hα z]
  have hf_coeff : ∀ m : Fin d → Fin (N + 1),
      jacobiCoeff d α f (fun j ↦ (m j).val) = if m = 0 then 1 else 0 := fun m ↦ by
    rw [jacobiCoeff_def, hf_eq_basis, jacobiWeightedInner_tensorJacobiBasis hα]
    by_cases hm : m = 0
    · subst hm; have h0 : (0 : Fin d → ℕ) = fun j ↦ ((0 : Fin d → Fin (N + 1)) j).val := rfl
      rw [ite_eq_left h0, ite_eq_left rfl]
    · have hne : (0 : Fin d → ℕ) ≠ fun j ↦ (m j).val :=
        fun h ↦ hm (funext fun j ↦ Fin.ext (congrFun h j).symm)
      rw [ite_eq_right hne, ite_eq_right hm]
  have hf_proj : ∀ z, jacobiProj d α N f z = f z := fun z ↦ by
    rw [jacobiProj_def]; simp_rw [hf_coeff]
    rw [Finset.sum_eq_single (0 : Fin d → Fin (N + 1)) (fun _ _ hm ↦ by simp [hm])
        (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl, one_mul,
      show (fun j : Fin d ↦ ((0 : Fin d → Fin (N + 1)) j).val) = 0 from rfl,
      ← hf_eq_basis]
  have hproj_normSq : jacobiWeightedNormSq d α (jacobiProj d α N f) = 1 := by
    rw [jacobiWeightedNormSq_jacobiProj hα N f]
    simp_rw [hf_coeff]; simp
  have hproj_norm : jacobiWeightedNorm d α (jacobiProj d α N f) = 1 := by
    rw [jacobiWeightedNorm_def, hproj_normSq, Real.sqrt_one]
  have hr0 : (rad {0}).toReal = (1 - p_ε) / 2 := by
    simp [rad, ENNReal.toReal_ofReal (by linarith : 0 ≤ (1 - p_ε) / 2)]
  have hr1 : (rad {1}).toReal = (1 - p_ε) / 2 := by
    simp [rad, ENNReal.toReal_ofReal (by linarith : 0 ≤ (1 - p_ε) / 2)]
  have hr2 : (rad {2}).toReal = p_ε / 2 := by
    simp [rad, ENNReal.toReal_ofReal (by linarith : 0 ≤ p_ε / 2)]
  have hr3 : (rad {3}).toReal = p_ε / 2 := by
    simp [rad, ENNReal.toReal_ofReal (by linarith : 0 ≤ p_ε / 2)]
  have hrad_mean : ∫ t : Fin 4, epsVal t ∂rad = 0 := by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_four]
    simp only [Measure.real, smul_eq_mul, hr0, hr1, hr2, hr3]
    norm_num [epsVal]
  have hrad_var : ∫ t : Fin 4, (epsVal t) ^ 2 ∂rad = 1 + 3 * p_ε := by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_four]
    simp only [Measure.real, smul_eq_mul, hr0, hr1, hr2, hr3]
    norm_num [epsVal]; ring
  have hX_ind : iIndepFun X μ := iIndepFun_comp_measurePreserving
    (MeasureTheory.measurePreserving_fst (μ := νX) (ν := νε)) (fun i ↦ measurable_pi_apply i)
    (ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id)
  have hX_meas : ∀ i : Fin n, Measurable (X i) :=
    fun i ↦ (measurable_pi_apply i).comp measurable_fst
  have hX_law : ∀ i : Fin n, HasLaw (X i) (betaProdMeasure d α) μ := fun i ↦
    ((MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ betaProdMeasure d α) i).comp
      MeasureTheory.measurePreserving_fst).hasLaw
  have hε_ind : iIndepFun ε μ := iIndepFun_comp_measurePreserving
    (MeasureTheory.measurePreserving_snd (μ := νX) (ν := νε))
    (fun i ↦ (measurable_of_countable epsVal).comp (measurable_pi_apply i))
    (ProbabilityTheory.iIndepFun_pi fun _ ↦ (measurable_of_countable epsVal).aemeasurable)
  have hε_m : ∀ i, Measurable (ε i) :=
    fun i ↦ (measurable_of_countable epsVal).comp ((measurable_pi_apply i).comp measurable_snd)
  have hε_bdd : ∀ i ω, |ε i ω| ≤ 2 := fun i ω ↦ by
    change |epsVal (ω.2 i)| ≤ 2
    generalize ω.2 i = k
    fin_cases k <;> norm_num [epsVal]
  have hε_L2 : ∀ i, MemLp (ε i) 2 μ := fun i ↦ MemLp.of_bound (hε_m i).aestronglyMeasurable 2
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hε_bdd i ω)
  have hε_mean : ∀ i, ∫ ω, ε i ω ∂μ = 0 := fun i ↦ by
    have hlaw : HasLaw (fun ω : (Fin n → Fin d → ℝ) × (Fin n → Fin 4) ↦ ω.2 i) rad μ :=
      ((MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ rad) i).comp
        MeasureTheory.measurePreserving_snd).hasLaw
    simpa only [Function.comp_def, ε] using
      (hlaw.integral_comp (measurable_of_countable epsVal).aestronglyMeasurable).trans hrad_mean
  have hε_var : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂μ = σ ^ 2 := fun i ↦ by
    have hlaw : HasLaw (fun ω : (Fin n → Fin d → ℝ) × (Fin n → Fin 4) ↦ ω.2 i) rad μ :=
      ((MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ rad) i).comp
        MeasureTheory.measurePreserving_snd).hasLaw
    rw [Real.sq_sqrt (by linarith)]
    simpa only [Function.comp_def, ε] using (hlaw.integral_comp
      ((measurable_of_countable epsVal).pow_const 2).aestronglyMeasurable).trans hrad_var
  have hε_tail : ∀ i, μ.real {ω | M_ε < |ε i ω|} = p_ε := fun i ↦ by
    have hset : {ω : (Fin n → Fin d → ℝ) × (Fin n → Fin 4) | M_ε < |ε i ω|} =
        (fun ω : (Fin n → Fin d → ℝ) × (Fin n → Fin 4) ↦ ω.2 i) ⁻¹' ({2, 3} : Set (Fin 4)) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_insert_iff,
        Set.mem_singleton_iff, ε]
      generalize ω.2 i = k
      fin_cases k <;> simp [epsVal] <;> norm_num [M_ε]
    have hlaw : HasLaw (fun ω : (Fin n → Fin d → ℝ) × (Fin n → Fin 4) ↦ ω.2 i) rad μ :=
      ((MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ rad) i).comp
        MeasureTheory.measurePreserving_snd).hasLaw
    rw [hset, Measure.real,
      (hlaw.measurePreserving ((measurable_pi_apply i).comp measurable_snd)).measure_preimage
        (MeasurableSet.of_discrete.nullMeasurableSet),
      show ({2, 3} : Set (Fin 4)) = {2} ∪ {3} from rfl,
      measure_union (by simp) (measurableSet_singleton 3),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hr2, hr3]
    ring
  have hthresh : 3 / (1 / 2 : ℝ) ^ 2 * Real.log (2 * (((N + 1) ^ d : ℕ) : ℝ) / (1 / 1000 : ℝ)) *
      (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d ≤ (n : ℝ) := by
    have hchr : christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2) = 12 := by
      rw [christoffelConstant_def, ite_eq_right (by norm_num [α])]
      rw [hN]; norm_num [α]
    rw [hchr]
    have hexp_ge : 2 * (((N + 1) ^ d : ℕ) : ℝ) / (1 / 1000 : ℝ) ≤ Real.exp 100 := by
      have h27 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow96 : (27 / 10 : ℝ) ^ 96 < Real.exp 96 := by
        rw [show (96 : ℝ) = ((96 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ h27 (by norm_num) (by norm_num)
      have hexp96 : Real.exp 96 ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
      have hstep : (12 : ℝ) ≤ (27 / 10 : ℝ) ^ 3 := by norm_num
      have h32 : (12 : ℝ) ^ 32 ≤ (27 / 10 : ℝ) ^ 96 := by
        rw [show (96 : ℕ) = 3 * 32 by rfl, pow_mul]
        exact pow_le_pow_left₀ (by norm_num) hstep 32
      have h2k : (2000 : ℝ) ≤ (2 : ℝ) ^ 32 := by norm_num
      have hnum : 2 * (((N + 1) ^ d : ℕ) : ℝ) / (1 / 1000 : ℝ) ≤ (27 / 10 : ℝ) ^ 96 := by
        rw [hN, hd]
        calc 2 * ((((5 + 1) ^ 32 : ℕ) : ℝ)) / (1 / 1000 : ℝ)
            = 2000 * (6 : ℝ) ^ 32 := by push_cast; norm_num
          _ ≤ (2 : ℝ) ^ 32 * (6 : ℝ) ^ 32 :=
              mul_le_mul_of_nonneg_right h2k (by positivity)
          _ = (12 : ℝ) ^ 32 := by rw [← mul_pow]; norm_num
          _ ≤ (27 / 10 : ℝ) ^ 96 := h32
      exact hnum.trans (hpow96.le.trans hexp96)
    have hlog_le : Real.log (2 * (((N + 1) ^ d : ℕ) : ℝ) / (1 / 1000 : ℝ)) ≤ 100 :=
      (Real.log_le_log (by positivity) hexp_ge).trans_eq (Real.log_exp 100)
    have h12 : (3 / (1 / 2 : ℝ) ^ 2 * 100 * (12 : ℝ) ^ d : ℝ) ≤ (n : ℝ) := by
      rw [show (n : ℝ) = (1200 : ℝ) * (12 : ℝ) ^ d by rw [hn]; push_cast; ring]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
  have hthm1_prob : (999 / 1000 : ℝ) ≤ μ.real {ω | (G ω).PosDef ∧ (G ω).l2CondNumber ≤ 3} := by
    have hp := gramMatrix_posDef_and_l2CondNumber_le_prob_of_sample_size hα_ge N
      (δ := 1 / 2) (ε := 1 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hthresh hX_ind hX_meas (fun i ↦ (hX_law i).map_eq)
    rwa [show (1 - (1 / 1000 : ℝ)) = 999 / 1000 by norm_num,
      show (1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) = 3 by norm_num] at hp
  let κ := Fin d → Fin (N + 1)
  let G_mat : (Fin n → Fin d → ℝ) → Matrix κ κ ℝ :=
    fun x ↦ ProbabilityTheory.gramMatrix (designMatrix α N x)
  let Ω_G : Set (Fin n → Fin d → ℝ) :=
    {x | (1 / 2 : ℝ) • (1 : Matrix κ κ ℝ) ≤ G_mat x ∧ G_mat x ≤ (3 / 2 : ℝ) • (1 : Matrix κ κ ℝ)}
  have hG_sym : ∀ x, (G_mat x).IsSymm := fun x ↦ ProbabilityTheory.gramMatrix_isSymm _
  have hΩ_G_eq : Ω_G = {x | ‖G_mat x - 1‖ ≤ 1 / 2} := by
    ext x
    rw [show (x ∈ Ω_G) ↔ (1 - (1 / 2 : ℝ)) • (1 : Matrix κ κ ℝ) ≤ G_mat x ∧
        G_mat x ≤ (1 + (1 / 2 : ℝ)) • (1 : Matrix κ κ ℝ) by
      simp only [Ω_G, Set.mem_ofPred_eq]; norm_num]
    exact ((hG_sym x).norm_sub_one_le_iff_loewner (1 / 2)).symm
  have hG_cont : Continuous G_mat := by
    refine continuous_pi fun m₁ ↦ continuous_pi fun m₂ ↦ ?_
    simp only [G_mat, ProbabilityTheory.gramMatrix_apply, designMatrix_apply]; fun_prop
  have hΩ_G_meas : MeasurableSet Ω_G := by
    rw [hΩ_G_eq]
    exact measurableSet_le (continuous_norm.comp (hG_cont.sub continuous_const)).measurable
      measurable_const
  have hΩ_G_prob : (999 / 1000 : ℝ) ≤ νX.real Ω_G := by
    let Z : Fin n → (Fin n → Fin d → ℝ) → Matrix κ κ ℝ := fun i x ↦ rankOneGram α N 1 (x i)
    have hR1_cont : Continuous (rankOneGram (d := d) α N 1) := by
      rw [show rankOneGram (d := d) α N 1 = fun z ↦ Matrix.of fun m₁ m₂ ↦
          (gammaConst d α / ((1 : ℕ) : ℝ)) * tensorJacobiBasis d α (fun j ↦ (m₁ j).val) z *
            tensorJacobiBasis d α (fun j ↦ (m₂ j).val) z from
        _root_.funext (rankOneGram_def (d := d) α N 1)]
      fun_prop
    have hZ_ind : iIndepFun Z νX := ProbabilityTheory.iIndepFun_pi
      (μ := fun _ : Fin n ↦ betaProdMeasure d α) (X := fun _ z ↦ rankOneGram α N 1 z)
      fun _ ↦ hR1_cont.measurable.aemeasurable
    have hZ_meas : ∀ i, AEMeasurable (Z i) νX := fun i ↦
      (hR1_cont.measurable.comp (measurable_pi_apply i)).aemeasurable
    have hZ_psd : ∀ i, ∀ᵐ x ∂νX, (Z i x).PosSemidef := fun i ↦
      Filter.Eventually.of_forall fun x ↦ rankOneGram_posSemidef hα N 1 (x i)
    set K : ℝ := (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d
    have hK_val : K = (12 : ℝ) ^ d := by
      have hc : christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2) = 12 := by
        rw [christoffelConstant_def, ite_eq_right (by norm_num [α])]
        rw [hN]; norm_num [α]
      rw [show K = (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d from rfl, hc]
    have hK_pos : 0 < K := by rw [hK_val]; positivity
    have hZ_bdd : ∀ i, ∀ᵐ x ∂νX, ‖Z i x‖ ≤ K := fun i ↦ by
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ betaProdMeasure d α) i
      filter_upwards [(ae_map_iff (measurable_pi_apply i).aemeasurable
          (measurableSet_unitCube d)).mp (hmp.map_eq ▸ ae_mem_unitCube_betaProdMeasure d hα)]
        with x hx
      simpa only [Z, Nat.cast_one, div_one] using rankOneGram_opNorm_le hα_ge N Nat.one_pos hx
    have hZ_mean : ∀ i, ∫ x, Z i x ∂νX = 1 := fun i ↦ by
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ betaProdMeasure d α) i
      change ∫ x, (rankOneGram (d := d) α N 1 ∘ Function.eval i) x ∂νX = 1
      rw [hmp.hasLaw.integral_comp hR1_cont.aestronglyMeasurable]
      have hZ1_bdd : ∀ᵐ z ∂betaProdMeasure d α, ‖rankOneGram (d := d) α N 1 z‖ ≤ K :=
        (ae_mem_unitCube_betaProdMeasure d hα).mono fun _ hz ↦ by
          simpa only [Nat.cast_one, div_one] using rankOneGram_opNorm_le hα_ge N Nat.one_pos hz
      have hint := Integrable.of_bound hR1_cont.aestronglyMeasurable K hZ1_bdd
      ext m₁ m₂
      let ev : Matrix κ κ ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M m₁ m₂, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      rw [show (∫ z, rankOneGram α N 1 z ∂betaProdMeasure d α) m₁ m₂ =
          ∫ z, rankOneGram α N 1 z m₁ m₂ ∂betaProdMeasure d α from
            (ev.integral_comp_comm hint).symm,
        show (fun z ↦ rankOneGram α N 1 z m₁ m₂) = fun z ↦ gammaConst d α *
          (tensorJacobiBasis d α (fun j ↦ (m₁ j).val) z *
            tensorJacobiBasis d α (fun j ↦ (m₂ j).val) z) by
          ext z; simp only [rankOneGram_apply, Nat.cast_one, div_one, mul_assoc],
        integral_const_mul, integral_betaProdMeasure_tensorJacobiBasis_mul hα]
      by_cases hm : m₁ = m₂
      · subst hm; simp [Matrix.one_apply_eq, mul_inv_cancel₀ hγ_pos.ne']
      · have hval : (fun j : Fin d ↦ (m₁ j).val) ≠ fun j ↦ (m₂ j).val :=
          fun h ↦ hm (funext fun j ↦ Fin.ext (congrFun h j))
        simp [hm, hval, Matrix.one_apply_ne]
    have havg_eq : ∀ x, (n : ℝ)⁻¹ • ∑ i : Fin n, Z i x = G_mat x := fun x ↦ by
      change (n : ℝ)⁻¹ • ∑ i : Fin n, rankOneGram α N 1 (x i) = G_mat x
      rw [show G_mat x = ProbabilityTheory.gramMatrix (designMatrix α N x) from rfl,
        gramMatrix_designMatrix_eq_sum hα N x]; ext m₁ m₂
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum,
        rankOneGram_apply, Nat.cast_one, div_one]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hchern := Matrix.matrix_chernoff_loewner_avg hn_pos hZ_ind hZ_meas hZ_psd hK_pos hZ_bdd
      hZ_mean (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    simp_rw [havg_eq] at hchern
    have hcard : Fintype.card κ = (N + 1) ^ d := by simp [κ]
    rw [hcard] at hchern
    have hexp_tail : 2 * (((N + 1) ^ d : ℕ) : ℝ) *
        Real.exp (- (n : ℝ) * Matrix.chernoffUpperRate (1 / 2) / K) ≤ 1 / 1000 := by
      have hrate := sq_div_three_le_chernoffUpperRate (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)
      have harg : - (n : ℝ) * Matrix.chernoffUpperRate (1 / 2) / K ≤ -100 := by
        rw [hK_val, show (n : ℝ) = (1200 : ℝ) * (12 : ℝ) ^ d by rw [hn]; push_cast; ring]
        have h1 : (1200 : ℝ) * (12 : ℝ) ^ d * ((1 / 2 : ℝ) ^ 2 / 3) / (12 : ℝ) ^ d ≤
            (1200 : ℝ) * (12 : ℝ) ^ d * Matrix.chernoffUpperRate (1 / 2) / (12 : ℝ) ^ d :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrate (by positivity))
            (by positivity)
        have h2 : (1200 : ℝ) * (12 : ℝ) ^ d * ((1 / 2 : ℝ) ^ 2 / 3) / (12 : ℝ) ^ d = 100 := by
          have h12_ne : (12 : ℝ) ^ d ≠ 0 := (pow_pos (by norm_num) d).ne'
          field_simp [h12_ne]; norm_num
        rw [show -((1200 : ℝ) * (12 : ℝ) ^ d) * Matrix.chernoffUpperRate (1 / 2) / (12 : ℝ) ^ d =
          -((1200 : ℝ) * (12 : ℝ) ^ d * Matrix.chernoffUpperRate (1 / 2) / (12 : ℝ) ^ d) by ring]
        linarith
      have h27 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h1027 : (Real.exp 1)⁻¹ < (10 / 27 : ℝ) := by
        rw [inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]; linarith
      have hexp_100 : Real.exp (-100 : ℝ) < (10 / 27 : ℝ) ^ 100 := by
        rw [show (-100 : ℝ) = (100 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_neg]
        exact pow_lt_pow_left₀ h1027 (by positivity) (by norm_num)
      have hnum : 2 * (((N + 1) ^ d : ℕ) : ℝ) * (10 / 27 : ℝ) ^ 100 ≤ 1 / 1000 := by
        rw [hN, hd]
        have hstep : (((5 + 1 : ℕ) : ℝ) * (10 / 27 : ℝ) ^ 3) ≤ 1 / 3 := by norm_num
        have h32 : ((5 + 1 : ℕ) : ℝ) ^ 32 * ((10 / 27 : ℝ) ^ 3) ^ 32 ≤ (1 / 3 : ℝ) ^ 32 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hstep 32
        have h8 : (1 / 3 : ℝ) ^ 32 ≤ (1 / 3 : ℝ) ^ 8 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
        have h4 : (10 / 27 : ℝ) ^ 4 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h2 : 2 * (1 / 3 : ℝ) ^ 8 * 1 ≤ 1 / 1000 := by norm_num
        calc 2 * ((((5 + 1) ^ 32 : ℕ) : ℝ)) * (10 / 27 : ℝ) ^ 100
            = 2 * (((5 + 1 : ℕ) : ℝ) ^ 32 * ((10 / 27 : ℝ) ^ 3) ^ 32) *
                (10 / 27 : ℝ) ^ 4 := by push_cast; ring
          _ ≤ 2 * (1 / 3 : ℝ) ^ 8 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (h32.trans h8) (by norm_num)) h4
                (by positivity) (by positivity)
          _ ≤ 1 / 1000 := h2
      exact ((mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr harg).trans hexp_100.le)
        (by positivity)).trans hnum)
    have hΩ_eq' : {x : Fin n → Fin d → ℝ |
        (1 - (1 / 2 : ℝ)) • (1 : Matrix κ κ ℝ) ≤ G_mat x ∧
          G_mat x ≤ (1 + (1 / 2 : ℝ)) • (1 : Matrix κ κ ℝ)} = Ω_G := by
      ext x; simp [Ω_G]; norm_num
    rw [hΩ_eq'] at hchern
    linarith
  have hP_claim_gt : (97 / 100 : ℝ) < P_claim := by
    have hber : (99 / 100 : ℝ) ≤ (1 - p_ε) ^ n := by
      have h1 := one_add_mul_le_pow (a := -p_ε) (by linarith) n
      have hnp : (n : ℝ) * p_ε = 1 / 100 := by
        dsimp only [p_ε]; field_simp [show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hn_pos.ne']
      rw [show 1 + (-p_ε) = 1 - p_ε by ring, mul_neg, hnp] at h1
      linarith
    have h27 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1027 : (Real.exp 1)⁻¹ < (10 / 27 : ℝ) := by
      rw [inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]; linarith
    have hexp_40 : Real.exp (-40 : ℝ) < 1 / 100 := by
      have hle : Real.exp (-40 : ℝ) ≤ Real.exp (-6 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      have h6 : Real.exp (-6 : ℝ) < (10 / 27 : ℝ) ^ 6 := by
        rw [show (-6 : ℝ) = (6 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_neg]
        exact pow_lt_pow_left₀ h1027 (by positivity) (by norm_num)
      exact (hle.trans_lt h6).trans (by norm_num)
    have htail1 : Real.exp (-2 * (n : ℝ) * δ ^ 2 / (gammaConst d α ^ 2 * M_N ^ 4)) < 1 / 100 := by
      have hgam_MN : gammaConst d α ^ 2 * M_N ^ 4 = 1 := by
        dsimp only [M_N]; rw [inv_pow, show (Real.sqrt (gammaConst d α)) ^ 4 = gammaConst d α ^ 2
          by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hγ_pos.le]]
        field_simp [hγ_pos.ne']
      rw [hgam_MN, div_one]
      have harg : -2 * (n : ℝ) * δ ^ 2 ≤ -40 := by rw [hn, hd]; norm_num [δ]
      exact (Real.exp_le_exp.mpr harg).trans_lt hexp_40
    have htail2 : Real.exp (- (n : ℝ) * δ ^ 2 /
        (gammaConst d α ^ 2 * max ((0 : ℝ) ^ 4) (M_ε ^ 4))) < 1 / 100 := by
      rw [max_eq_right (by norm_num [M_ε] : (0 : ℝ) ^ 4 ≤ M_ε ^ 4),
        show M_ε = 1 by rfl, one_pow, mul_one, hγ_val]
      have hpi2 : Real.pi ^ 2 < 10 := by
        have hlt := Real.pi_lt_d2
        nlinarith [Real.pi_pos]
      have hpi_pow : Real.pi ^ (2 * d) < 10 ^ d := by
        rw [pow_mul]
        exact pow_lt_pow_left₀ hpi2 (sq_nonneg _) (by rw [hd]; norm_num)
      have harg : - (n : ℝ) * δ ^ 2 / (Real.pi ^ d) ^ 2 ≤ -40 := by
        rw [← pow_mul, mul_comm d 2, neg_mul, neg_div]
        have hle1 : (n : ℝ) * δ ^ 2 / 10 ^ d ≤ (n : ℝ) * δ ^ 2 / Real.pi ^ (2 * d) :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos Real.pi_pos _) hpi_pow.le
        have hle2 : (40 : ℝ) ≤ (n : ℝ) * δ ^ 2 / 10 ^ d := by
          rw [hn, hd]; norm_num [δ]
        linarith
      exact (Real.exp_le_exp.mpr harg).trans_lt hexp_40
    dsimp only [P_claim]; linarith
  have hF_m : Measurable (fun ω : (Fin n → Fin d → ℝ) × (Fin n → Fin 4) ↦
      designMatrix α N (X · ω)) := Measurable.of_eval fun i ↦ Measurable.of_eval fun m ↦ by
    simp only [designMatrix_apply]
    exact measurable_const.mul ((continuous_tensorJacobiBasis d α _).measurable.comp
      ((measurable_pi_apply i).comp measurable_fst))
  have hG_m : Measurable (fun ω : (Fin n → Fin d → ℝ) × (Fin n → Fin 4) ↦
      ProbabilityTheory.gramMatrix (designMatrix α N (X · ω))) :=
    Measurable.of_eval fun m₁ ↦ Measurable.of_eval fun m₂ ↦ by
      simp only [ProbabilityTheory.gramMatrix_apply]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply m₁).comp ((measurable_pi_apply i).comp hF_m)).mul
          ((measurable_pi_apply m₂).comp ((measurable_pi_apply i).comp hF_m))
  have hGinv_m : Measurable (fun ω : (Fin n → Fin d → ℝ) × (Fin n → Fin 4) ↦
      (ProbabilityTheory.gramMatrix (designMatrix α N (X · ω)))⁻¹) := by
    classical
    refine Measurable.of_eval fun m₁ ↦ Measurable.of_eval fun m₂ ↦ ?_
    simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]
    exact ((Continuous.matrix_det continuous_id).measurable.inv.comp hG_m).mul
      (((continuous_apply m₂).comp ((continuous_apply m₁).comp
        (Continuous.matrix_adjugate continuous_id))).measurable.comp hG_m)
  have hc_m : Measurable (fun ω ↦ jacobiOlsCoeffs α N (X · ω) (Y · ω)) := by
    classical
    refine Measurable.of_eval fun m₁ ↦ ?_
    simp only [jacobiOlsCoeffs_def, ProbabilityTheory.multipleOlsEstimate_apply, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply]
    exact Finset.measurable_sum Finset.univ fun m₂ _ ↦ (((measurable_pi_apply m₂).comp
      ((measurable_pi_apply m₁).comp hGinv_m)).mul (Finset.measurable_sum Finset.univ fun i _ ↦
        (((measurable_pi_apply m₂).comp ((measurable_pi_apply i).comp hF_m)).mul
          ((measurable_const.add (hε_m i)).const_mul _))))
  let c₀ : κ → ℝ := fun m ↦ jacobiCoeff d α f (fun j ↦ (m j).val)
  let L_full : ((Fin n → Fin d → ℝ) × (Fin n → Fin 4)) → ℝ := fun ω ↦
    ∑ m : κ, (jacobiOlsCoeffs α N (X · ω) (Y · ω) m - c₀ m) ^ 2
  have hL_full_m : Measurable L_full := Finset.measurable_sum Finset.univ fun m _ ↦
    (((measurable_pi_apply m).comp hc_m).sub measurable_const).pow_const 2
  have hf_meas : AEStronglyMeasurable f (volume.restrict (unitCube d)) :=
    continuous_const.aestronglyMeasurable
  have hf_L2 : IntegrableOn (fun z ↦ f z ^ 2 * tensorWeight d α z) (unitCube d) volume := by
    rw [show (fun z ↦ f z ^ 2 * tensorWeight d α z) = fun z ↦
        (gammaConst d α)⁻¹ * tensorWeight d α z by
      ext z; simp only [f, inv_pow, Real.sq_sqrt hγ_pos.le]]
    exact (integrableOn_tensorWeight hα).const_mul _
  have hL_full_eq : ∀ ω, jacobiWeightedNormSq d α
      (fun z ↦ f z - jacobiOlsEstimator α N (X · ω) (Y · ω) z) = L_full ω := fun ω ↦ by
    have hpyth := jacobiWeightedNormSq_sub_estimator hα N hf_meas hf_L2 (X · ω) (Y · ω)
    have h0 : jacobiWeightedNormSq d α (fun z ↦ f z - jacobiProj d α N f z) = 0 := by
      simp [jacobiWeightedNormSq_def, hf_proj]
    rwa [h0, zero_add] at hpyth
  let B_set : Set ((Fin n → Fin d → ℝ) × (Fin n → Fin 4)) := {ω | ω.1 ∈ Ω_G ∧ L_full ω ≤ 15}
  have hB_meas : MeasurableSet B_set :=
    (hΩ_G_meas.preimage measurable_fst).inter (measurableSet_le hL_full_m measurable_const)
  have hB_prob : μ.real B_set ≤ 1 / 1000 := by
    have hinner : ∀ x : Fin n → Fin d → ℝ,
        νε (Prod.mk x ⁻¹' B_set) ≤ Ω_G.indicator (fun _ ↦ ENNReal.ofReal (1 / 1000)) x :=
      fun x ↦ by
        by_cases hx : x ∈ Ω_G
        · rw [Set.indicator_of_mem hx]
          have hpre : Prod.mk x ⁻¹' B_set = {b : Fin n → Fin 4 |
              jacobiWeightedNormSq d α
                (fun z ↦ f z - jacobiOlsEstimator α N x (fun i ↦ f (x i) + epsVal (b i)) z) ≤
                15} := by
            ext b; simp [B_set, hx, ← hL_full_eq (x, b), X, Y, ε]
          have hle := overdetermined_lit_prob_le_one_div_1000 d N n hd hN hn p_ε rfl rad
            inferInstance epsVal rfl hrad_mean hrad_var x hx.1 hx.2
          rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top νε _)]
          exact ENNReal.ofReal_le_ofReal hle
        · have hem : Prod.mk x ⁻¹' B_set = ∅ := by ext b; simp [B_set, hx]
          rw [hem, measure_empty]; exact zero_le
    have hle_lint : μ B_set ≤ ENNReal.ofReal (1 / 1000) := by
      rw [show μ = νX.prod νε from rfl, MeasureTheory.Measure.prod_apply hB_meas]
      calc ∫⁻ x, νε (Prod.mk x ⁻¹' B_set) ∂νX
          ≤ ∫⁻ x, Ω_G.indicator (fun _ ↦ ENNReal.ofReal (1 / 1000)) x ∂νX :=
            lintegral_mono hinner
        _ = ENNReal.ofReal (1 / 1000) * νX Ω_G := lintegral_indicator_const hΩ_G_meas _
        _ ≤ ENNReal.ofReal (1 / 1000) * 1 := mul_le_mul_of_nonneg_left prob_le_one zero_le
        _ = ENNReal.ofReal (1 / 1000) := mul_one _
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hle_lint
  have hE_sub : {ω | E_lit ω} ⊆ (Ω_G ×ˢ (Set.univ : Set (Fin n → Fin 4)))ᶜ ∪ B_set := by
    intro ω hE
    by_cases hx : ω.1 ∈ Ω_G
    · refine Or.inr ⟨hx, ?_⟩
      have hpd_cond := posDef_and_l2CondNumber_le_of_loewner (hG_sym ω.1)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        (by simpa only [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] using hx.1)
        (by simpa only [show (1 + (1 / 2 : ℝ)) = 3 / 2 by norm_num] using hx.2)
      have hcond_le : (G ω).l2CondNumber ≤ 3 := by
        change (G_mat ω.1).l2CondNumber ≤ 3
        simpa only [show (1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) = 3 by norm_num] using hpd_cond.2
      have hσ_sq : σ ^ 2 ≤ 2 := by rw [Real.sq_sqrt (by linarith)]; linarith
      have hE' : jacobiWeightedNorm d α
          (fun z ↦ f z - jacobiOlsEstimator α N (X · ω) (Y · ω) z) ≤ Real.sqrt 15 := by
        have hzero : jacobiWeightedNorm d α (fun z ↦ f z - jacobiProj d α N f z) = 0 := by
          simp [jacobiWeightedNorm_def, jacobiWeightedNormSq_def, hf_proj]
        simp only [E_lit, hzero, zero_add, hproj_norm, div_one] at hE
        rw [show (1 - δ : ℝ) = 1 / 2 by norm_num [δ]] at hE
        have h1 : Real.sqrt (G ω).l2CondNumber ≤ Real.sqrt 3 := Real.sqrt_le_sqrt hcond_le
        have h2 : Real.sqrt ((0 : ℝ) ^ 2 + σ ^ 2 + δ) ≤ Real.sqrt (5 / 2) :=
          Real.sqrt_le_sqrt (by norm_num [δ]; linarith)
        have hdiv : Real.sqrt (G ω).l2CondNumber * Real.sqrt ((0 : ℝ) ^ 2 + σ ^ 2 + δ) /
            Real.sqrt (1 / 2) ≤ Real.sqrt 3 * Real.sqrt (5 / 2) / Real.sqrt (1 / 2) :=
          div_le_div_of_nonneg_right (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            (Real.sqrt_nonneg _)
        have hsqrt_id : Real.sqrt 3 * Real.sqrt (5 / 2) / Real.sqrt (1 / 2) = Real.sqrt 15 := by
          rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_div (by norm_num)]; norm_num
        exact hE.trans (hdiv.trans_eq hsqrt_id)
      rw [jacobiWeightedNorm_def] at hE'
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hE' 2
      rw [Real.sq_sqrt (jacobiWeightedNormSq_nonneg _),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)] at hsq
      rwa [← hL_full_eq ω]
    · exact Or.inl (fun hmem ↦ hx hmem.1)
  have hcompl_prob : μ.real (Ω_G ×ˢ (Set.univ : Set (Fin n → Fin 4)))ᶜ ≤ 1 / 1000 := by
    rw [measureReal_compl (hΩ_G_meas.prod MeasurableSet.univ), probReal_univ]
    have hprod_meas : μ.real (Ω_G ×ˢ (Set.univ : Set (Fin n → Fin 4))) = νX.real Ω_G := by
      simp only [Measure.real, μ, Measure.prod_prod, measure_univ, mul_one]
    rw [hprod_meas]
    linarith
  have hE_prob_lt : μ.real {ω | E_lit ω} < P_claim := by
    have hle : μ.real {ω | E_lit ω} ≤ 2 / 1000 :=
      (measureReal_mono hE_sub).trans ((measureReal_union_le _ _).trans (by linarith))
    linarith
  have hE_pos_lt : μ.real {ω | (G ω).PosDef ∧ E_lit ω} < P_claim :=
    (measureReal_mono (s₁ := {ω | (G ω).PosDef ∧ E_lit ω}) (s₂ := {ω | E_lit ω})
      fun _ h ↦ h.2).trans_lt hE_prob_lt
  refine ⟨hμ_prob, by rw [hd]; norm_num, by rw [hN]; norm_num, by rw [hn, hN, hd]; norm_num,
    hthresh, hthm1_prob, by positivity, by norm_num [M_ε], hp_pos, hp_lt_one,
    Real.sqrt_pos.mpr (by linarith), by norm_num [δ], hX_law, hX_ind, hε_ind,
    ProbabilityTheory.indepFun_prod (μ := νX) (ν := νε) measurable_id (Measurable.of_eval fun i ↦
      (measurable_of_countable epsVal).comp (measurable_pi_apply i)),
    hε_L2, hε_mean, hε_var, hε_tail, hproj_norm, by rw [hproj_norm]; norm_num [δ],
    by rw [hproj_normSq]; norm_num [δ],
    fun z _ ↦ by rw [hf_proj]; exact (abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))).le,
    fun _ _ ↦ (abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))).le,
    fun z _ ↦ by simp [hf_proj],
    hE_pos_lt, hE_prob_lt⟩


theorem not_theorem2_literal_overdetermined :
    let d : ℕ := 32; let α : ℝ := -1 / 2; let N : ℕ := 5; let n : ℕ := 1200 * 12 ^ d
    let f : (Fin d → ℝ) → ℝ := fun _ ↦ (Real.sqrt (gammaConst d α))⁻¹
    let M_N : ℝ := (Real.sqrt (gammaConst d α))⁻¹
    let M_ε : ℝ := 1; let p_ε : ℝ := 1 / (100 * (n : ℝ))
    let σ : ℝ := Real.sqrt (1 + 3 * p_ε); let δ : ℝ := 1 / 2
    let νX : Measure (Fin n → Fin d → ℝ) := Measure.pi fun _ : Fin n ↦ betaProdMeasure d α
    let rad : Measure (Fin 4) :=
      (ENNReal.ofReal ((1 - p_ε) / 2)) • Measure.dirac 0 +
      (ENNReal.ofReal ((1 - p_ε) / 2)) • Measure.dirac 1 +
      (ENNReal.ofReal (p_ε / 2)) • Measure.dirac 2 +
      (ENNReal.ofReal (p_ε / 2)) • Measure.dirac 3
    let νε : Measure (Fin n → Fin 4) := Measure.pi fun _ : Fin n ↦ rad
    let μ : Measure ((Fin n → Fin d → ℝ) × (Fin n → Fin 4)) := νX.prod νε
    let X : Fin n → ((Fin n → Fin d → ℝ) × (Fin n → Fin 4)) → Fin d → ℝ := fun i ω ↦ ω.1 i
    let epsVal : Fin 4 → ℝ := fun k ↦
      if k = 0 then 1 else if k = 1 then -1 else if k = 2 then 2 else -2
    let ε : Fin n → ((Fin n → Fin d → ℝ) × (Fin n → Fin 4)) → ℝ := fun i ω ↦ epsVal (ω.2 i)
    let Y : Fin n → ((Fin n → Fin d → ℝ) × (Fin n → Fin 4)) → ℝ := fun i ω ↦ f (X i ω) + ε i ω
    let G : ((Fin n → Fin d → ℝ) × (Fin n → Fin 4)) →
        Matrix (Fin d → Fin (N + 1)) (Fin d → Fin (N + 1)) ℝ :=
      fun ω ↦ ProbabilityTheory.gramMatrix (designMatrix α N (X · ω))
    let E_lit : ((Fin n → Fin d → ℝ) × (Fin n → Fin 4)) → Prop := fun ω ↦
      jacobiWeightedNorm d α (fun x ↦ f x - jacobiOlsEstimator α N (X · ω) (Y · ω) x) ≤
        jacobiWeightedNorm d α (fun x ↦ f x - jacobiProj d α N f x) +
          Real.sqrt ((G ω).l2CondNumber) * Real.sqrt ((0 : ℝ) ^ 2 + σ ^ 2 + δ) /
            Real.sqrt (1 - δ / jacobiWeightedNorm d α (jacobiProj d α N f))
    let P_claim : ℝ :=
      (1 - p_ε) ^ n -
        Real.exp (-2 * (n : ℝ) * δ ^ 2 / (gammaConst d α ^ 2 * M_N ^ 4)) -
        Real.exp (- (n : ℝ) * δ ^ 2 / (gammaConst d α ^ 2 * max ((0 : ℝ) ^ 4) (M_ε ^ 4)))
    IsProbabilityMeasure μ ∧ 1 ≤ d ∧ 1 ≤ N ∧ (N + 1) ^ d ≤ n ∧
    3 / (1 / 2 : ℝ) ^ 2 * Real.log (2 * (((N + 1) ^ d : ℕ) : ℝ) / (1 / 1000 : ℝ)) *
      (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d ≤ (n : ℝ) ∧
    (999 / 1000 : ℝ) ≤ μ.real {ω | (G ω).PosDef ∧ (G ω).l2CondNumber ≤ 3} ∧
    0 < M_N ∧ 0 < M_ε ∧ 0 < p_ε ∧ p_ε < 1 ∧ 0 < σ ∧ 0 < δ ∧
    (∀ i, HasLaw (X i) (betaProdMeasure d α) μ) ∧ iIndepFun X μ ∧ iIndepFun ε μ ∧
    IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) μ ∧
    (∀ i, MemLp (ε i) 2 μ) ∧ (∀ i, ∫ ω, ε i ω ∂μ = 0) ∧
    (∀ i, ∫ ω, (ε i ω) ^ 2 ∂μ = σ ^ 2) ∧ (∀ i, μ.real {ω | M_ε < |ε i ω|} = p_ε) ∧
    jacobiWeightedNorm d α (jacobiProj d α N f) = 1 ∧
    δ < jacobiWeightedNorm d α (jacobiProj d α N f) ∧
    δ < jacobiWeightedNormSq d α (jacobiProj d α N f) ∧
    (∀ x ∈ unitCube d, |jacobiProj d α N f x| ≤ M_N) ∧
    (∀ x ∈ unitCube d, |f x| ≤ M_N) ∧
    (∀ x ∈ unitCube d, |f x - jacobiProj d α N f x| = 0) ∧
    μ.real {ω | (G ω).PosDef ∧ E_lit ω} < P_claim ∧
    μ.real {ω | E_lit ω} < P_claim :=
  not_theorem2_literal_overdetermined_aux 32 5 (1200 * 12 ^ 32) rfl rfl rfl

end Papers.arxiv_2202_01283

