module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Yarcev, "Limit case of
   Hardy-Littlewood-Sobolev inequality for martingales", arXiv:2212.12080,
   https://arxiv.org/abs/2212.12080. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12080.NumericalInequality
public import Papers.arxiv_2212_12080.SingleStepModel
public import Mathlib.Probability.Process.LimitProcess

import PaperLib.Probability.Martingale.ConvexComposition

/-!
# Continuity of the Formally Conjugate Martingale Riesz Potential from `H₁` to `L^p`

Formalizes the induction step (Section 8, equation (8.2)) and Theorem 3.1 (Section 3, equation
(3.2), and Section 4) of Dmitry Yarcev, *Limit case of Hardy--Littlewood--Sobolev inequality for
martingales* (`arXiv:2212.12080v1`): for `1 < p < ∞` and `α = (p - 1) / p`, the formally conjugate
Riesz potential `I'_α` maps the martingale Hardy space `H₁(X, {ℱ_n})` continuously into `L^p(X)`,
with partial sums converging both `P`-almost everywhere and in `L^p(P)`.

## Main declarations

* `Papers.arxiv_2212_12080.conjRieszPotentialPartial_rpow_integral_le`: inductive `L^p` bound
  `∫ |I'_{α,N}[F]|^p dP ≤ C * (∫ F_N^* dP)^p` for truncated conjugate Riesz potentials
  (equation (8.2)).
* `Papers.arxiv_2212_12080.conjRieszPotentialLimit`: the `L^p` and almost-sure martingale limit
  `ℱ.limitProcess (fun N ↦ conjRieszPotentialPartial ℱ P α N F) P` of the series in equation (3.1).
* `Papers.arxiv_2212_12080.conjRieszPotential_continuous_H1_to_Lp`: Theorem 3.1 (equation (3.2)),
  establishing `L^p` and almost-sure convergence of the partial sums together with the
  `H₁ → L^p` continuity estimate.
* `Papers.arxiv_2212_12080.conjRieszPotential_eLpNorm_le_of_memLp`: `L^p → L^p` boundedness
  corollary via Doob's `L^p` maximal inequality.

## Source correspondence

* Section 3 (Theorem 3.1, equation (3.2)):
  `conjRieszPotentialLimit`, `conjRieszPotential_continuous_H1_to_Lp`.
* Section 4: `conjRieszPotentialPartial_rpow_integral_le`,
  `conjRieszPotential_continuous_H1_to_Lp`.
* Section 8 (equation (8.2)): `conjRieszPotentialPartial_rpow_integral_le`.
-/

public section

open MeasureTheory Filter Function
open scoped ENNReal NNReal Topology MeasureTheory

namespace Papers.arxiv_2212_12080

section InductionBound

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma summable_rpow_of_summable_nat {y : ℕ → ℝ} (hy0 : ∀ j, 0 ≤ y j)
    (hys : Summable y) {p : ℝ} (hp : 1 ≤ p) :
    Summable fun j ↦ y j ^ p := by
  by_cases hsum : ∑' j, y j = 0
  · have hzero : ∀ j, y j = 0 := fun j ↦ by
      have hle := hys.le_tsum j (fun k _ ↦ hy0 k)
      linarith [hy0 j]
    refine (summable_zero (α := ℝ) (β := ℕ)).congr fun j ↦ ?_
    simp [hzero j, show p ≠ 0 by linarith]
  · have hpos : 0 < ∑' j, y j := lt_of_le_of_ne (tsum_nonneg hy0) (Ne.symm hsum)
    let S := ∑' j, y j
    have hle : ∀ j, y j ^ p ≤ S ^ (p - 1) * y j := fun j ↦ by
      have hpow : (y j / S) ^ p ≤ y j / S :=
        Real.rpow_le_self_of_le_one (div_nonneg (hy0 j) hpos.le)
          ((div_le_one hpos).mpr (hys.le_tsum j (fun k _ ↦ hy0 k))) hp
      rw [Real.div_rpow (hy0 j) hpos.le] at hpow
      have hSp : 0 < S ^ p := Real.rpow_pos_of_pos hpos p
      have hmul : y j ^ p ≤ S ^ p * (y j / S) := by
        calc y j ^ p = S ^ p * (y j ^ p / S ^ p) := by field_simp [hSp.ne']
          _ ≤ S ^ p * (y j / S) := by gcongr
      have hS1 : S ^ p = S ^ (p - 1) * S := by
        rw [← Real.rpow_add_one hpos.ne' (p - 1), sub_add_cancel]
      exact hmul.trans_eq (by rw [hS1, mul_assoc, mul_div_cancel₀ _ hpos.ne'])
    exact Summable.of_nonneg_of_le (fun j ↦ Real.rpow_nonneg (hy0 j) p) hle (hys.mul_left _)

private lemma martingaleMaxPartial_condExpOp_ae_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (N : ℕ) {F : Ω → ℝ} :
    martingaleMaxPartial P ℱ (condExpOp P ℱ N F) N =ᵐ[P] martingaleMaxPartial P ℱ F N := by
  have hce : ∀ m ∈ Finset.Iic N,
      condExpOp P ℱ m (condExpOp P ℱ N F) =ᵐ[P] condExpOp P ℱ m F := fun m hm ↦ by
    simpa [min_eq_left (Finset.mem_Iic.mp hm)] using condExpOp_comp (P := P) (ℱ := ℱ) m N F
  filter_upwards [(Filter.eventually_all_finset (Finset.Iic N)).mpr hce] with ω hω
  rw [martingaleMaxPartial_def, martingaleMaxPartial_def, partialSups_apply, partialSups_apply,
    Finset.sup'_apply, Finset.sup'_apply]
  refine le_antisymm (Finset.sup'_le _ _ fun m hm ↦ ?_) (Finset.sup'_le _ _ fun m hm ↦ ?_)
  · rw [hω m hm]; exact Finset.le_sup' (f := fun k ↦ |condExpOp P ℱ k F ω|) hm
  · rw [← hω m hm]; exact Finset.le_sup' (f := fun k ↦ |condExpOp P ℱ k (condExpOp P ℱ N F) ω|) hm

private lemma integrable_martingaleMaxPartial_aux {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (F : Ω → ℝ) (N : ℕ) :
    Integrable (martingaleMaxPartial P ℱ F N) P := by
  induction N with
  | zero =>
    have h0 : martingaleMaxPartial P ℱ F 0 = fun ω ↦ |condExpOp P ℱ 0 F ω| := by
      ext ω; simp [martingaleMaxPartial_def]
    rw [h0]; exact (integrable_condExpOp 0 F).norm
  | succ k ih =>
    have hsucc : martingaleMaxPartial P ℱ F (k + 1) =
        fun ω ↦ max (martingaleMaxPartial P ℱ F k ω) |condExpOp P ℱ (k + 1) F ω| := by
      ext ω; simp [martingaleMaxPartial_def]
    rw [hsucc]; exact ih.sup (integrable_condExpOp (k + 1) F).norm

private lemma integrable_abs_conjRieszPotentialPartial_rpow {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ)
    {p : ℝ} (hp : 1 < p) (N : ℕ) {F : Ω → ℝ} (hF : Integrable F P) :
    Integrable (fun ω ↦ |conjRieszPotentialPartial ℱ P ((p - 1) / p) N F ω| ^ p) P := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hmem := memLp_conjRieszPotentialPartial_of_integrable hℱ hp N hF
  exact (hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).congr
    (Eventually.of_forall fun ω ↦ by
      simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le])

/-- Inductive `L^p` bound (Section 4 and Section 8, equation (8.2)): for `p > 1`, there exists
a constant `C > 0` depending only on `p` such that on every probability space with an atomic
filtration `ℱ`, for every `N : ℕ` and every `F ∈ L^1(P)`,
`∫ |I'_{α,N}[F]|^p dP ≤ C * (∫ F_N^* dP)^p` where `α = (p - 1) / p`. -/
theorem conjRieszPotentialPartial_rpow_integral_le {p : ℝ} (hp : 1 < p) :
    ∃ C > 0, ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ℱ : Filtration ℕ mΩ} (_ : IsAtomicFiltration ℱ) (N : ℕ) {F : Ω → ℝ} (_ : Integrable F P),
      ∫ ω, |conjRieszPotentialPartial ℱ P ((p - 1) / p) N F ω| ^ p ∂P ≤
        C * (∫ ω, martingaleMaxPartial P ℱ F N ω ∂P) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set α : ℝ := (p - 1) / p
  have hα : 0 < α := div_pos hp1 hp0
  set μ : ℝ := p * max 1 ((2 : ℝ) ^ (p - 2))
  have hμ : 0 < μ := by positivity
  obtain ⟨C₀, hC₀_pos, hnum⟩ := numerical_inequality hp hμ
  refine ⟨C₀, hC₀_pos, ?_⟩
  intro Ω mΩ P _ ℱ hℱ N
  induction N generalizing Ω with
  | zero =>
    intro F _
    have hzero_fn : (fun ω : Ω ↦ |conjRieszPotentialPartial ℱ P α 0 F ω| ^ p) = fun _ ↦ 0 := by
      ext ω; simp [Real.zero_rpow hp0.ne']
    rw [hzero_fn, integral_zero]
    exact mul_nonneg hC₀_pos.le (Real.rpow_nonneg
      (integral_nonneg fun ω ↦ martingaleMaxPartial_nonneg P ℱ F 0 ω) p)
  | succ N ih =>
    intro F hF
    set F' : Ω → ℝ := condExpOp P ℱ (N + 1) F
    have hF'_int : Integrable F' P := integrable_condExpOp (N + 1) F
    have htrunc_eq :
        ∫ ω, |conjRieszPotentialPartial ℱ P α (N + 1) F ω| ^ p ∂P =
          ∫ ω, |conjRieszPotentialPartial ℱ P α (N + 1) F' ω| ^ p ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [conjRieszPotentialPartial_condExpOp hℱ hα.le (N + 1) hF] with ω hω
      rw [hω]
    have hmax_eq :
        ∫ ω, martingaleMaxPartial P ℱ F (N + 1) ω ∂P =
          ∫ ω, martingaleMaxPartial P ℱ F' (N + 1) ω ∂P :=
      (integral_congr_ae (martingaleMaxPartial_condExpOp_ae_eq (N + 1))).symm
    rw [htrunc_eq, hmax_eq]
    obtain ⟨a, ha_meas, hdisj, huniv, hgen⟩ := exists_partition_of_isAtomicSubalgebra (hℱ.atomic 1)
    have ha_mΩ : ∀ j, MeasurableSet[mΩ] (a j) := fun j ↦ (ℱ.le 1) _ (ha_meas j)
    have hb_ind : ∀ j : ℕ,
        ∫ ω in a j, tailSummandsAbs ℱ P α N F' ω ^ p ∂P ≤
          C₀ * (stepFragY P ℱ a F' N j) ^ p := by
      intro j
      refine setIntegral_tailSummandsAbs_rpow_le hℱ hdisj hgen hp hC₀_pos.le N hF'_int j ?_
      intro hpos
      have ha1 : MeasurableSet[mΩ] (a j) := ha_mΩ j
      have : IsProbabilityMeasure (condMeasure P (a j)) :=
        isProbabilityMeasure_condMeasure ha1 hpos (measure_ne_top P (a j))
      let G : ↥(a j) → ℝ := fun y ↦ condExpOp P ℱ (N + 1) F' y.1
      have hG_int : Integrable G (condMeasure P (a j)) := by
        have hemb := MeasurableEmbedding.subtype_coe ha1
        have hcomap : Integrable G (P.comap Subtype.val) := by
          change Integrable (condExpOp P ℱ (N + 1) F' ∘ (Subtype.val : ↥(a j) → Ω))
            (P.comap Subtype.val)
          rw [← hemb.integrable_map_iff, hemb.map_comap]
          exact (integrable_condExpOp (N + 1) F').integrableOn
        rw [condMeasure_def]
        exact hcomap.smul_measure (ENNReal.inv_ne_top.mpr hpos.ne')
      obtain ⟨ω₀, hω₀⟩ := MeasureTheory.nonempty_of_measure_ne_zero hpos.ne'
      have hatom : atomOf (ℱ 1) ω₀ = a j := atomOf_eq_of_mem hdisj hgen hω₀
      have hℱj : IsAtomicFiltration (condFiltration ℱ (a j)) := by
        rw [← hatom]; exact isAtomicFiltration_condFiltration hℱ ω₀
      exact ih hℱj hG_int
    have hsumY : Summable (stepFragY P ℱ a F' N) := by
      have hfun : stepFragY P ℱ a F' N =
          fun j ↦ ∫ ω in a j, martingaleMaxPartial P ℱ F' (N + 1) ω ∂P :=
        funext fun j ↦ stepFragY_def P ℱ a F' N j
      rw [hfun]
      exact (hasSum_integral_iUnion ha_mΩ hdisj
        (huniv ▸ (integrable_martingaleMaxPartial_aux (P := P) ℱ F' (N + 1)).integrableOn)).summable
    have htsumY : ∑' j, stepFragY P ℱ a F' N j = ∫ ω, martingaleMaxPartial P ℱ F' (N + 1) ω ∂P := by
      have hfun : stepFragY P ℱ a F' N =
          fun j ↦ ∫ ω in a j, martingaleMaxPartial P ℱ F' (N + 1) ω ∂P :=
        funext fun j ↦ stepFragY_def P ℱ a F' N j
      rw [hfun, ← integral_eq_tsum_atoms (ℱ.le 1) ha_meas hdisj huniv
        (integrable_martingaleMaxPartial_aux (P := P) ℱ F' (N + 1))]
    have hsumYp : Summable (fun j ↦ (stepFragY P ℱ a F' N j) ^ p) :=
      summable_rpow_of_summable_nat (stepFragY_nonneg P ℱ a F' N) hsumY hp.le
    obtain ⟨hAp_sum, hAy_sum, hnum_ineq⟩ := hnum
      (stepProb P a) (stepFragX P a F') (stepFragY P ℱ a F' N) (stepFragA P a p F')
      (stepProb_nonneg P a) (tsum_stepProb_eq_one P hdisj huniv hgen)
      (stepFragX_nonneg P a F') (summable_stepFragX P hdisj huniv hgen hF'_int)
      (stepFragY_nonneg P ℱ a F' N) hsumY
      (stepFragX_le_stepFragY hℱ hdisj hgen hF'_int N)
      (fun j ↦ by convert stepFragX_non_singularity hdisj huniv hgen hF'_int j)
      (stepFragA_nonneg P a p F')
      (fun j ↦ by
        rw [one_div_div]
        convert stepFragA_holder_bound hℱ hdisj huniv hgen hp hF'_int j)
      C₀ le_rfl
    have hterm_le : ∀ j : ℕ,
        ∫ ω in a j, |conjRieszPotentialPartial ℱ P α (N + 1) F' ω| ^ p ∂P ≤
          C₀ * (stepFragY P ℱ a F' N j) ^ p +
            μ * (stepFragA P a p F' j) ^ p +
            μ * C₀ ^ α * stepFragA P a p F' j * (stepFragY P ℱ a F' N j) ^ (p - 1) := by
      intro j
      have hAB_int : Integrable (fun ω ↦
          (firstSummandAbs ℱ P α F' ω + tailSummandsAbs ℱ P α N F' ω) ^ p) P := by
        have hmemA := (memLp_conjRieszPotentialTerm_of_integrable hℱ hp 1 hF'_int).norm
        have hmemB := ((memLp_conjRieszPotentialPartial_of_integrable hℱ hp (N + 1) hF'_int).sub
          (memLp_conjRieszPotentialTerm_of_integrable hℱ hp 1 hF'_int)).norm
        exact ((hmemA.add hmemB).integrable_norm_rpow
          (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).congr
          (Eventually.of_forall fun ω ↦ by
            dsimp only
            have hnn : 0 ≤ firstSummandAbs ℱ P α F' ω + tailSummandsAbs ℱ P α N F' ω :=
              add_nonneg (abs_nonneg _) (abs_nonneg _)
            simp only [Pi.add_apply, Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le]
            change |firstSummandAbs ℱ P α F' ω + tailSummandsAbs ℱ P α N F' ω| ^ p = _
            rw [abs_of_nonneg hnn])
      have hpt : ∀ ω ∈ a j,
          |conjRieszPotentialPartial ℱ P α (N + 1) F' ω| ^ p ≤
            (firstSummandAbs ℱ P α F' ω + tailSummandsAbs ℱ P α N F' ω) ^ p := fun ω _ ↦ by
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
        rw [firstSummandAbs_def, tailSummandsAbs_def]
        have hsplit : conjRieszPotentialPartial ℱ P α (N + 1) F' ω =
            conjRieszPotentialTerm ℱ P α 1 F' ω +
              (conjRieszPotentialPartial ℱ P α (N + 1) F' ω -
                conjRieszPotentialTerm ℱ P α 1 F' ω) := by ring
        calc |conjRieszPotentialPartial ℱ P α (N + 1) F' ω|
            = |conjRieszPotentialTerm ℱ P α 1 F' ω +
                (conjRieszPotentialPartial ℱ P α (N + 1) F' ω -
                  conjRieszPotentialTerm ℱ P α 1 F' ω)| := by rw [← hsplit]
          _ ≤ |conjRieszPotentialTerm ℱ P α 1 F' ω| +
                |conjRieszPotentialPartial ℱ P α (N + 1) F' ω -
                  conjRieszPotentialTerm ℱ P α 1 F' ω| := abs_add_le _ _
      have h1 := setIntegral_mono_on
        (integrable_abs_conjRieszPotentialPartial_rpow hℱ hp (N + 1) hF'_int).integrableOn
        hAB_int.integrableOn (ha_mΩ j) hpt
      have h2 := setIntegral_add_rpow_le_three_summands hℱ hdisj huniv hgen hp hC₀_pos.le N
        hF'_int j (hb_ind j)
      have hring :
          C₀ * (stepFragY P ℱ a F' N j) ^ p +
            p * max 1 ((2 : ℝ) ^ (p - 2)) * (stepFragA P a p F' j) ^ p +
            C₀ ^ ((p - 1) / p) * (p * max 1 ((2 : ℝ) ^ (p - 2))) *
              stepFragA P a p F' j * (stepFragY P ℱ a F' N j) ^ (p - 1) =
          C₀ * (stepFragY P ℱ a F' N j) ^ p +
            μ * (stepFragA P a p F' j) ^ p +
            μ * C₀ ^ α * stepFragA P a p F' j * (stepFragY P ℱ a F' N j) ^ (p - 1) := by
        dsimp only [μ, α]; ring
      exact h1.trans (h2.trans_eq hring)
    have hsum_lhs : Summable (fun j ↦
        ∫ ω in a j, |conjRieszPotentialPartial ℱ P α (N + 1) F' ω| ^ p ∂P) :=
      (hasSum_integral_iUnion ha_mΩ hdisj
        (huniv ▸ (integrable_abs_conjRieszPotentialPartial_rpow hℱ hp
          (N + 1) hF'_int).integrableOn)).summable
    have hsum_rhs : Summable (fun j ↦
        C₀ * (stepFragY P ℱ a F' N j) ^ p +
          μ * (stepFragA P a p F' j) ^ p +
          μ * C₀ ^ α * stepFragA P a p F' j * (stepFragY P ℱ a F' N j) ^ (p - 1)) := by
      have h3 : Summable (fun j ↦
          μ * C₀ ^ α * stepFragA P a p F' j * (stepFragY P ℱ a F' N j) ^ (p - 1)) :=
        (hAy_sum.mul_left (μ * C₀ ^ α)).congr fun j ↦ by ring
      exact ((hsumYp.mul_left C₀).add (hAp_sum.mul_left μ)).add h3
    have htsum_rhs :
        (∑' j, (C₀ * (stepFragY P ℱ a F' N j) ^ p +
          μ * (stepFragA P a p F' j) ^ p +
          μ * C₀ ^ α * stepFragA P a p F' j * (stepFragY P ℱ a F' N j) ^ (p - 1))) =
        C₀ * (∑' j, (stepFragY P ℱ a F' N j) ^ p) +
          (∑' j, μ * (stepFragA P a p F' j) ^ p) +
          (∑' j, μ * C₀ ^ ((p - 1) / p) * stepFragA P a p F' j *
            (stepFragY P ℱ a F' N j) ^ (p - 1)) := by
      have h3 : Summable (fun j ↦
          μ * C₀ ^ α * stepFragA P a p F' j * (stepFragY P ℱ a F' N j) ^ (p - 1)) :=
        (hAy_sum.mul_left (μ * C₀ ^ α)).congr fun j ↦ by ring
      rw [((hsumYp.mul_left C₀).add (hAp_sum.mul_left μ)).tsum_add h3,
        (hsumYp.mul_left C₀).tsum_add (hAp_sum.mul_left μ), tsum_mul_left]
    calc
      ∫ ω, |conjRieszPotentialPartial ℱ P α (N + 1) F' ω| ^ p ∂P
        = ∑' j, ∫ ω in a j, |conjRieszPotentialPartial ℱ P α (N + 1) F' ω| ^ p ∂P :=
          integral_eq_tsum_atoms (ℱ.le 1) ha_meas hdisj huniv
            (integrable_abs_conjRieszPotentialPartial_rpow hℱ hp (N + 1) hF'_int)
      _ ≤ ∑' j, (C₀ * (stepFragY P ℱ a F' N j) ^ p +
            μ * (stepFragA P a p F' j) ^ p +
            μ * C₀ ^ α * stepFragA P a p F' j * (stepFragY P ℱ a F' N j) ^ (p - 1)) :=
          hsum_lhs.tsum_le_tsum hterm_le hsum_rhs
      _ = C₀ * (∑' j, (stepFragY P ℱ a F' N j) ^ p) +
            ((∑' j, μ * (stepFragA P a p F' j) ^ p) +
              (∑' j, μ * C₀ ^ ((p - 1) / p) * stepFragA P a p F' j *
                (stepFragY P ℱ a F' N j) ^ (p - 1))) := by
          rw [htsum_rhs, add_assoc]
      _ ≤ C₀ * (∑' j, (stepFragY P ℱ a F' N j) ^ p) +
            C₀ * ((∑' j, stepFragY P ℱ a F' N j) ^ p - ∑' j, (stepFragY P ℱ a F' N j) ^ p) :=
          add_le_add le_rfl hnum_ineq
      _ = C₀ * (∫ ω, martingaleMaxPartial P ℱ F' (N + 1) ω ∂P) ^ p := by
          rw [htsumY]; ring

end InductionBound

/-! ### Section 3 & 4: `H₁ → L^p` continuity of the conjugate Riesz potential (Theorem 3.1) -/

section ConjugateContinuity

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The martingale limit `I'_α[F] = lim_{N → ∞} ∑_{n=1}^N (E_n - E_{n-1}) M_n F`
(Section 3, equation (3.1), and Section 4), defined as `ℱ.limitProcess` of the truncated
partial sums. -/
@[expose] noncomputable def conjRieszPotentialLimit (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (α : ℝ)
    (F : Ω → ℝ) : Ω → ℝ :=
  ℱ.limitProcess (fun N ω ↦ conjRieszPotentialPartial ℱ P α N F ω) P

theorem conjRieszPotentialLimit_def (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (α : ℝ) (F : Ω → ℝ) :
    conjRieszPotentialLimit ℱ P α F =
      ℱ.limitProcess (fun N ω ↦ conjRieszPotentialPartial ℱ P α N F ω) P := rfl

private lemma eLpNorm_conjRieszPotentialPartial_le_of_rpow_integral {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ)
    {p C : ℝ} (hp : 1 < p) (hC : 0 < C) (N : ℕ) {F : Ω → ℝ} (hF : MemH1 P ℱ F)
    (hint_le : ∫ ω, |conjRieszPotentialPartial ℱ P ((p - 1) / p) N F ω| ^ p ∂P ≤
      C * (∫ ω, martingaleMaxPartial P ℱ F N ω ∂P) ^ p) :
    eLpNorm (conjRieszPotentialPartial ℱ P ((p - 1) / p) N F) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (C ^ (1 / p)) * h1Norm P ℱ F := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hmem := memLp_conjRieszPotentialPartial_of_integrable hℱ hp N hF.1
  have hmax_int := integrable_martingaleMaxPartial_aux (P := P) ℱ F N
  have hmax_nn : 0 ≤ᵐ[P] martingaleMaxPartial P ℱ F N :=
    Eventually.of_forall fun ω ↦ martingaleMaxPartial_nonneg P ℱ F N ω
  have hmax_lint : ∫⁻ ω, ‖martingaleMaxPartial P ℱ F N ω‖ₑ ∂P ≤ h1Norm P ℱ F :=
    lintegral_martingaleMaxPartial_le_h1Norm P ℱ F N
  have hmax_real : ∫ ω, martingaleMaxPartial P ℱ F N ω ∂P ≤ (h1Norm P ℱ F).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae hmax_nn hmax_int.aestronglyMeasurable]
    have hcongr : ∫⁻ ω, ENNReal.ofReal (martingaleMaxPartial P ℱ F N ω) ∂P =
        ∫⁻ ω, ‖martingaleMaxPartial P ℱ F N ω‖ₑ ∂P :=
      lintegral_congr fun ω ↦ by
        rw [Real.eNorm_eq_ofReal (martingaleMaxPartial_nonneg P ℱ F N ω)]
    rw [hcongr]
    exact ENNReal.toReal_mono hF.2.ne hmax_lint
  have hnorm_rpow :
      (eLpNorm (conjRieszPotentialPartial ℱ P ((p - 1) / p) N F) (ENNReal.ofReal p) P).toReal ^ p =
        ∫ ω, |conjRieszPotentialPartial ℱ P ((p - 1) / p) N F ω| ^ p ∂P := by
    have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hmem.aestronglyMeasurable
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    have hlint : ∫⁻ ω, ‖conjRieszPotentialPartial ℱ P ((p - 1) / p) N F ω‖ₑ ^ p ∂P =
        eLpNorm (conjRieszPotentialPartial ℱ P ((p - 1) / p) N F) (ENNReal.ofReal p) P ^ p := by
      rw [h1, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      ((hmem.aestronglyMeasurable.norm).aemeasurable.pow_const p).aestronglyMeasurable]
    have hcongr :
        ∫⁻ ω, ENNReal.ofReal (|conjRieszPotentialPartial ℱ P ((p - 1) / p) N F ω| ^ p) ∂P =
          ∫⁻ ω, ‖conjRieszPotentialPartial ℱ P ((p - 1) / p) N F ω‖ₑ ^ p ∂P :=
      lintegral_congr fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    rw [hcongr, hlint, ENNReal.toReal_rpow]
  have hreal_bound :
      (eLpNorm (conjRieszPotentialPartial ℱ P ((p - 1) / p) N F) (ENNReal.ofReal p) P).toReal ≤
        C ^ (1 / p) * (h1Norm P ℱ F).toReal := by
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg ENNReal.toReal_nonneg p)
      (hnorm_rpow.trans_le (hint_le.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (integral_nonneg fun ω ↦ martingaleMaxPartial_nonneg P ℱ F N ω)
          hmax_real hp0.le) hC.le)))
      (one_div_nonneg.mpr hp0.le)
    rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one,
      Real.mul_rpow hC.le (Real.rpow_nonneg ENNReal.toReal_nonneg p),
      ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow
    exact hpow
  rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hF.2.ne,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hC.le _)]
  exact ENNReal.ofReal_le_ofReal hreal_bound

/-- Theorem 3.1 (Section 3, equation (3.2), and Section 4):
for every `1 < p < ∞`, there exists a constant `C > 0` depending only on `p` such that on every
probability space `(Ω, P)` with an atomic filtration `ℱ` and every `F ∈ H₁(P, ℱ)` (`MemH1 P ℱ F`),
with `α = (p - 1) / p`, the partial sums `I'_{α,N}[F]` converge in `L^p(P)` and `P`-almost
everywhere to `conjRieszPotentialLimit ℱ P α F`, and satisfy
`‖I'_{α,N}[F]‖_{L^p} ≤ C ‖F‖_{H₁}` and `‖I'_α[F]‖_{L^p} ≤ C ‖F‖_{H₁}`. -/
theorem conjRieszPotential_continuous_H1_to_Lp {p : ℝ} (hp : 1 < p) :
    ∃ C > 0, ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ℱ : Filtration ℕ mΩ} (_ : IsAtomicFiltration ℱ) {F : Ω → ℝ} (_ : MemH1 P ℱ F),
      MemLp (conjRieszPotentialLimit ℱ P ((p - 1) / p) F) (ENNReal.ofReal p) P ∧
      Tendsto (fun N ↦
        eLpNorm (conjRieszPotentialPartial ℱ P ((p - 1) / p) N F -
          conjRieszPotentialLimit ℱ P ((p - 1) / p) F) (ENNReal.ofReal p) P) atTop (𝓝 0) ∧
      (∀ᵐ ω ∂P, Tendsto (fun N ↦ conjRieszPotentialPartial ℱ P ((p - 1) / p) N F ω)
        atTop (𝓝 (conjRieszPotentialLimit ℱ P ((p - 1) / p) F ω))) ∧
      (∀ N : ℕ, eLpNorm (conjRieszPotentialPartial ℱ P ((p - 1) / p) N F) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal C * h1Norm P ℱ F) ∧
      eLpNorm (conjRieszPotentialLimit ℱ P ((p - 1) / p) F) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal C * h1Norm P ℱ F := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨C₀, hC₀_pos, hind⟩ := conjRieszPotentialPartial_rpow_integral_le hp
  refine ⟨C₀ ^ (1 / p), Real.rpow_pos_of_pos hC₀_pos _, ?_⟩
  intro Ω mΩ P _ ℱ hℱ F hF
  set α : ℝ := (p - 1) / p
  have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr hp.le) hp0.le
  set S : ℕ → Ω → ℝ := fun N ω ↦ conjRieszPotentialPartial ℱ P α N F ω
  have hS_mart : Martingale S ℱ P := martingale_conjRieszPotentialPartial hℱ hα hF.1
  have hS_bdd : ∀ N : ℕ, eLpNorm (S N) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (C₀ ^ (1 / p)) * h1Norm P ℱ F := fun N ↦
    eLpNorm_conjRieszPotentialPartial_le_of_rpow_integral hℱ hp hC₀_pos N hF (hind hℱ N hF.1)
  have hR_ne_top : ENNReal.ofReal (C₀ ^ (1 / p)) * h1Norm P ℱ F ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF.2.ne
  set R : ℝ≥0 := (ENNReal.ofReal (C₀ ^ (1 / p)) * h1Norm P ℱ F).toNNReal
  have hR_coe : (R : ℝ≥0∞) = ENNReal.ofReal (C₀ ^ (1 / p)) * h1Norm P ℱ F :=
    ENNReal.coe_toNNReal hR_ne_top
  have hS_bdd_nn : ∀ N : ℕ, eLpNorm (S N) (ENNReal.ofReal p) P ≤ R := fun N ↦
    hR_coe ▸ hS_bdd N
  have hp_enn : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr hp
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hlim_mem := hS_mart.memLp_limitProcess_of_eLpNorm_bdd hS_bdd_nn
  have hconv := hS_mart.tendsto_eLpNorm_limitProcess_of_eLpNorm_bdd hp_enn hp_top hS_bdd_nn
  have hae_lim := hS_mart.ae_tendsto_limitProcess_of_eLpNorm_bdd hp_enn.le hS_bdd_nn
  refine ⟨hlim_mem, hconv, hae_lim, hS_bdd, ?_⟩
  have hlim_le : eLpNorm (ℱ.limitProcess S P) (ENNReal.ofReal p) P ≤ ↑R := by
    have htend : Tendsto (fun N ↦ eLpNorm (S N - ℱ.limitProcess S P) (ENNReal.ofReal p) P + ↑R)
        atTop (𝓝 (0 + ↑R)) := hconv.add_const ↑R
    rw [zero_add] at htend
    refine ge_of_tendsto' htend fun N ↦ ?_
    have hSN_mem := memLp_conjRieszPotentialPartial_of_integrable hℱ hp N hF.1
    have htri := eLpNorm_add_le (μ := P) (f := ℱ.limitProcess S P - S N) (g := S N) hp_enn.le
    have hadd_eq : (ℱ.limitProcess S P - S N) + S N = ℱ.limitProcess S P := sub_add_cancel _ _
    rw [hadd_eq, eLpNorm_sub_comm] at htri
    exact htri.trans (add_le_add le_rfl (hS_bdd_nn N))
  exact hlim_le.trans_eq hR_coe

/-- Every `f ∈ L^p(P)` (`1 < p < ∞`) on a probability space belongs to `H₁(P, ℱ)` with
`‖f‖_{H₁} ≤ (p / (p - 1)) ‖f‖_{L^p}` by Doob's `L^p` maximal inequality. -/
theorem memH1_of_memLp {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {p : ℝ} (hp : 1 < p) {f : Ω → ℝ} (hf : MemLp f (ENNReal.ofReal p) P) :
    MemH1 P ℱ f ∧ h1Norm P ℱ f ≤ ENNReal.ofReal (p / (p - 1)) * eLpNorm f (ENNReal.ofReal p) P := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  have hf1 : Integrable f P := memLp_one_iff_integrable.mp (hf.mono_exponent hp_enn)
  set X : ℕ → Ω → ℝ := fun n ω ↦ condExpOp P ℱ n f ω
  have hX_mart : Martingale X ℱ P := martingale_condExp f ℱ P
  have hX_mem : ∀ N : ℕ, MemLp (X N) (ENNReal.ofReal p) P := fun N ↦ hf.condExp hp_enn
  have hpart_le : ∀ N : ℕ,
      ∫⁻ ω, ‖martingaleMaxPartial P ℱ f N ω‖ₑ ∂P ≤
        ENNReal.ofReal (p / (p - 1)) * eLpNorm f (ENNReal.ofReal p) P := by
    intro N
    have hmax_aem : AEStronglyMeasurable (martingaleMaxPartial P ℱ f N) P :=
      ((stronglyMeasurable_martingaleMaxPartial P ℱ f N).mono (ℱ.le N)).aestronglyMeasurable
    have hdoob := hX_mart.eLpNorm_ofReal_partialSups_norm_le hp (hX_mem N)
    have h1 : eLpNorm (martingaleMaxPartial P ℱ f N) 1 P ≤
        eLpNorm (martingaleMaxPartial P ℱ f N) (ENNReal.ofReal p) P := by
      simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := P) hp_enn hmax_aem
    have hmax_eq : martingaleMaxPartial P ℱ f N =
        partialSups (fun k ω ↦ |condExpOp P ℱ k f ω|) N :=
      funext fun ω ↦ martingaleMaxPartial_def P ℱ f N ω
    have hdoob' : eLpNorm (martingaleMaxPartial P ℱ f N) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (p / (p - 1)) * eLpNorm (X N) (ENNReal.ofReal p) P := by
      rw [hmax_eq]
      simpa [X, Real.norm_eq_abs] using hdoob
    have hce_le : eLpNorm (X N) (ENNReal.ofReal p) P ≤ eLpNorm f (ENNReal.ofReal p) P :=
      eLpNorm_condExp_le_eLpNorm (p := ENNReal.ofReal p) (m := ℱ N) f hp_enn
    rw [← eLpNorm_one_eq_lintegral_eNorm hmax_aem]
    exact h1.trans (hdoob'.trans (mul_le_mul_of_nonneg_left hce_le zero_le))
  have hh1_le : h1Norm P ℱ f ≤ ENNReal.ofReal (p / (p - 1)) * eLpNorm f (ENNReal.ofReal p) P := by
    rw [h1Norm_eq_iSup_lintegral_partial]
    exact iSup_le hpart_le
  have hh1_lt : h1Norm P ℱ f < ∞ :=
    hh1_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
  exact ⟨⟨hf1, hh1_lt⟩, hh1_le⟩

/-- `L^p → L^p` boundedness of `I'_{α,N}` and `I'_α` (`1 < p < ∞`, `α = (p - 1) / p`), obtained
by combining Theorem 3.1 with Doob's `L^p` maximal inequality (`memH1_of_memLp`). -/
theorem conjRieszPotential_eLpNorm_le_of_memLp {p : ℝ} (hp : 1 < p) :
    ∃ K > 0, ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ℱ : Filtration ℕ mΩ} (_ : IsAtomicFiltration ℱ) {g : Ω → ℝ}
      (_ : MemLp g (ENNReal.ofReal p) P),
      (∀ N : ℕ, eLpNorm (conjRieszPotentialPartial ℱ P ((p - 1) / p) N g) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal K * eLpNorm g (ENNReal.ofReal p) P) ∧
      eLpNorm (conjRieszPotentialLimit ℱ P ((p - 1) / p) g) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal K * eLpNorm g (ENNReal.ofReal p) P := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨C, hC_pos, hcont⟩ := conjRieszPotential_continuous_H1_to_Lp hp
  refine ⟨C * (p / (p - 1)), by positivity, ?_⟩
  intro Ω mΩ P _ ℱ hℱ g hg
  obtain ⟨hgH1, hh1_le⟩ := memH1_of_memLp ℱ hp hg
  obtain ⟨_, _, _, hpart, hlim⟩ := hcont hℱ hgH1
  have hK : ENNReal.ofReal (C * (p / (p - 1))) =
      ENNReal.ofReal C * ENNReal.ofReal (p / (p - 1)) :=
    ENNReal.ofReal_mul hC_pos.le
  refine ⟨fun N ↦ ?_, ?_⟩
  · calc
      eLpNorm (conjRieszPotentialPartial ℱ P ((p - 1) / p) N g) (ENNReal.ofReal p) P
        ≤ ENNReal.ofReal C * h1Norm P ℱ g := hpart N
      _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (p / (p - 1)) * eLpNorm g (ENNReal.ofReal p) P) :=
          mul_le_mul_of_nonneg_left hh1_le zero_le
      _ = ENNReal.ofReal (C * (p / (p - 1))) * eLpNorm g (ENNReal.ofReal p) P := by
          rw [hK, mul_assoc]
  · calc
      eLpNorm (conjRieszPotentialLimit ℱ P ((p - 1) / p) g) (ENNReal.ofReal p) P
        ≤ ENNReal.ofReal C * h1Norm P ℱ g := hlim
      _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (p / (p - 1)) * eLpNorm g (ENNReal.ofReal p) P) :=
          mul_le_mul_of_nonneg_left hh1_le zero_le
      _ = ENNReal.ofReal (C * (p / (p - 1))) * eLpNorm g (ENNReal.ofReal p) P := by
          rw [hK, mul_assoc]

end ConjugateContinuity

end Papers.arxiv_2212_12080
