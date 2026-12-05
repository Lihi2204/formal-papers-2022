module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Milzarek, Fabian Schaipp, Michael
   Ulbrich, "A Semismooth Newton Stochastic Proximal Point Algorithm with Variance Reduction",
   arXiv:2204.00406, https://arxiv.org/abs/2204.00406, DOI: https://doi.org/10.1137/22m1488181.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.RandomizedStopping
public import Papers.arxiv_2204_00406.Defs
public import Papers.arxiv_2204_00406.NaturalResidualAndConjugate
public import Papers.arxiv_2204_00406.StochasticProcess
public import Papers.arxiv_2204_00406.WeaklyConvexDescent

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Convergence Analysis of SNSPP in the Weakly Convex Case

Formalizes Section 5.1 and Appendix B (`thm:general_case`, `cor:general_case_rate`,
`spp_article.tex:552-586, 1262-1315`) of `arXiv:2204.00406` (`v1`) under standard Lean axioms,
building on `Papers.arxiv_2204_00406.WeaklyConvexDescent`:

* Natural residual comparison (`eqn:prox_to_fnat`, `norm_detProxUpdate_sub_ge_naturalResidual`),
  sequence convergence (`tendsto_zero_of_weighted_sq_summable`), main convergence theorem
  (`thm:general_case`, `weaklyConvex_snspp_convergence`,
  `weaklyConvex_snspp_convergence_of_le_hatAlpha`), and non-asymptotic complexity rate
  (`cor:general_case_rate`, `weaklyConvex_snspp_rate`).
* Note: `spp_article.tex:1251` rearranges `ν³_k ≤ 0` into
  `1 / α ≥ (M̄ + L̄) m / (m - (1 - η̄)) + L̄ m / √(2 b)` (verified in
  `appendixB_nu3_le_zero_of_step_bound`), while `(1 - η̄) / (m α) ≤ (1 - η̄) / α` (for
  `m ≥ 1` and `η̄ ∈ (0, 1)`) yields `ν³_k ≤ 0` directly from `α ≤ α̂`. When `lBar = 0`,
  `weaklyConvexNuBar` uses `2 m / (1 - η̄)` while matching `spp_article.tex:1259` verbatim
  whenever `0 < lBar`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator InnerProductSpace
  RealInnerProductSpace Gradient

namespace Papers.arxiv_2204_00406

/-! ### Comparison with Natural Residual and Main Convergence Theorem (`thm:general_case`) -/

section MainConvergence

private lemma norm_detProxUpdate_sub_ge_naturalResidual_alpha {N n : ℕ} {m : Fin N → ℕ}
    (P : CompositeProblem N n m) (MA : MainAssumptions P) {L : ℝ}
    (hL : TauCeti.HasLipschitzGrad L (fFull P) (gradFFull P))
    {α : ℝ≥0} (hα : 0 < α) {ηBar : ℝ}
    (hstep : (L + mBar P MA) * (α : ℝ) ≤ ηBar) (x : EuclideanSpace ℝ (Fin n)) :
    (1 - ηBar) * ‖naturalResidual (gradFFull P) P.phi α x‖ ≤
      ‖detProxUpdate P MA α x - x‖ := by
  have hM := fullM_posSemidef_and_norm_le MA
  have hpsi : psiObj P = fun z ↦ (fFull P z : EReal) + P.phi z := funext (psiObj_apply P)
  let L0 : ℝ≥0 := ⟨L, hL.1⟩
  let M0 : ℝ≥0 := ⟨mBar P MA, mBar_nonneg MA⟩
  have hbase := norm_proxMetric_composite_ge_naturalResidual (L := L0) (Mbar := M0)
    (hasFDerivAt_fFull P) hL.lipschitz hM.1 hM.2.2.1 hM.2.2.2
    P.phi_proper P.phi_convex P.phi_lsc hα x
  dsimp only at hbase
  have hdet_eq : detProxUpdate P MA α x =
      proxMetric (scaleEReal (α : ℝ) (fun z ↦ (fFull P z : EReal) + P.phi z))
        (1 + (α : ℝ) • fullM P MA.gamma) x := by rw [detProxUpdate_apply, hpsi]
  rw [← hdet_eq] at hbase
  have hL0 : (L0 : ℝ) = L := rfl
  have hM0 : (M0 : ℝ) = mBar P MA := rfl
  have hcoef : 1 - ηBar ≤ 1 - ((L0 : ℝ) + (M0 : ℝ)) * (α : ℝ) := by
    rw [hL0, hM0]; linarith
  exact (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)).trans hbase

/-- Comparison between the deterministic variable-metric proximal step `x̄ = detProxUpdate P MA α x`
and the natural residuals `F_nat^α(x)` and `F_nat(x)` (`eqn:prox_to_fnat`,
`spp_article.tex:1264-1267`). -/
theorem norm_detProxUpdate_sub_ge_naturalResidual {N n : ℕ} {m : Fin N → ℕ}
    (P : CompositeProblem N n m) (MA : MainAssumptions P) {L : ℝ}
    (hL : TauCeti.HasLipschitzGrad L (fFull P) (gradFFull P))
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {ηBar : ℝ} (hη1 : ηBar ≤ 1)
    (hstep : (L + mBar P MA) * (α : ℝ) ≤ ηBar) (x : EuclideanSpace ℝ (Fin n)) :
    (1 - ηBar) * ‖naturalResidual (gradFFull P) P.phi α x‖ ≤
        ‖detProxUpdate P MA α x - x‖ ∧
      (1 - ηBar) * (α : ℝ) * ‖fNat (gradFFull P) P.phi x‖ ≤
        ‖detProxUpdate P MA α x - x‖ := by
  have h1 := norm_detProxUpdate_sub_ge_naturalResidual_alpha P MA hL hα hstep x
  refine ⟨h1, ?_⟩
  have hanti := div_norm_naturalResidual_anti (gradFFull P)
    P.phi_proper P.phi_convex P.phi_lsc hα hα1 x
  rw [NNReal.coe_one, inv_one, one_mul] at hanti
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  have hfnat_le : (α : ℝ) * ‖fNat (gradFFull P) P.phi x‖ ≤
      ‖naturalResidual (gradFFull P) P.phi α x‖ := by
    rw [fNat_def]
    calc (α : ℝ) * ‖naturalResidual (gradFFull P) P.phi 1 x‖
        ≤ (α : ℝ) * ((α : ℝ)⁻¹ * ‖naturalResidual (gradFFull P) P.phi α x‖) := by gcongr
      _ = ‖naturalResidual (gradFFull P) P.phi α x‖ := by field_simp [hα'.ne']
  calc (1 - ηBar) * (α : ℝ) * ‖fNat (gradFFull P) P.phi x‖
      = (1 - ηBar) * ((α : ℝ) * ‖fNat (gradFFull P) P.phi x‖) := by ring
    _ ≤ (1 - ηBar) * ‖naturalResidual (gradFFull P) P.phi α x‖ :=
        mul_le_mul_of_nonneg_left hfnat_le (sub_nonneg.mpr hη1)
    _ ≤ ‖detProxUpdate P MA α x - x‖ := h1

/-- Deterministic sequence convergence lemma (`spp_article.tex:1289`, Yang et al. 2021):
if `0 < β t ≤ 1`, `∑ t, β t = ∞`, `∑ t, β t * g t ^ 2 < ∞`, `∑ t, (β t)⁻¹ * d t ^ 2 < ∞`,
and `|g (t + 1) - g t| ≤ C * d t`, then `g t → 0` as `t → ∞`. -/
theorem tendsto_zero_of_weighted_sq_summable {β g d : ℕ → ℝ} {C : ℝ}
    (hβ_pos : ∀ t, 0 < β t) (hβ_le : ∀ t, β t ≤ 1) (hβ_nsum : ¬ Summable β)
    (hg_nn : ∀ t, 0 ≤ g t) (hd_nn : ∀ t, 0 ≤ d t) (hC : 0 ≤ C)
    (hg_sum : Summable (fun t ↦ β t * g t ^ 2))
    (hd_sum : Summable (fun t ↦ (β t)⁻¹ * d t ^ 2))
    (hlip : ∀ t, |g (t + 1) - g t| ≤ C * d t) :
    Tendsto g atTop (𝓝 0) := by
  have hliminf : ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ t ≥ N, g t < δ := by
    intro δ hδ N
    by_contra hno; push Not at hno
    have hshift_sum : Summable (fun t ↦ β (t + N) * g (t + N) ^ 2) :=
      (summable_nat_add_iff N).mpr hg_sum
    have hβ_shift : Summable (fun t ↦ β (t + N)) := by
      refine Summable.of_nonneg_of_le (fun t ↦ (hβ_pos _).le) (fun t ↦ ?_)
        (hshift_sum.mul_left (δ ^ 2)⁻¹)
      have hge := hno (t + N) (Nat.le_add_left N t)
      have hsq : δ ^ 2 ≤ g (t + N) ^ 2 := by nlinarith
      have hmul : δ ^ 2 * β (t + N) ≤ β (t + N) * g (t + N) ^ 2 := by
        nlinarith [(hβ_pos (t + N)).le]
      have hinv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (sq_nonneg δ))
      rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hδ.ne'), one_mul] at hinv
    exact hβ_nsum ((summable_nat_add_iff N).mp hβ_shift)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · obtain ⟨t₀, _, ht₀⟩ := hliminf δ hδ 0
    refine ⟨t₀, fun t (ht : t₀ ≤ t) ↦ ?_⟩
    have hconst : ∀ u, t₀ ≤ u → g u = g t₀ := by
      intro u hu
      induction u, hu using Nat.le_induction with
      | base => rfl
      | succ k _ ih =>
        have h0 := hlip k; rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at h0; rw [h0, ih]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nn t), hconst t ht]
    dsimp only [δ] at ht₀; linarith
  · let S : ℕ → ℝ := fun t ↦ β t * g t ^ 2 + (β t)⁻¹ * d t ^ 2
    have hS_nn : ∀ t, 0 ≤ S t := fun t ↦
      add_nonneg (mul_nonneg (hβ_pos t).le (sq_nonneg _))
        (mul_nonneg (inv_nonneg.mpr (hβ_pos t).le) (sq_nonneg _))
    have hS_sum : Summable S := hg_sum.add hd_sum
    let η : ℝ := min (δ ^ 2 / (8 * C ^ 2)) (δ ^ 2 / (4 * C))
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (hS_sum.hasSum.tendsto_sum_nat.eventually (Metric.ball_mem_nhds _ hη))
    obtain ⟨t₀, ht₀_ge, ht₀_lt⟩ := hliminf δ hδ N₀
    refine ⟨t₀, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nn t)]
    by_contra hge_eps; push Not at hge_eps
    have hex : ∃ u ≥ t₀, ε ≤ g u := ⟨t, ht, hge_eps⟩
    classical
    let t₁ := Nat.find hex
    have ht₁_ge : t₀ ≤ t₁ := (Nat.find_spec hex).1
    have ht₁_eps : ε ≤ g t₁ := (Nat.find_spec hex).2
    have ht₁_min : ∀ u, t₀ ≤ u → u < t₁ → g u < ε := fun u hu1 hu2 ↦ by
      by_contra hnot; push Not at hnot; exact Nat.find_min hex hu2 ⟨hu1, hnot⟩
    have ht₀_lt_t₁ : t₀ < t₁ := lt_of_le_of_ne ht₁_ge fun h ↦ by
      dsimp only [δ] at ht₀_lt; linarith [h ▸ ht₀_lt]
    let lowSet := (Finset.Ico t₀ t₁).filter (fun u ↦ g u < δ)
    have hlow_ne : lowSet.Nonempty :=
      ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, ht₀_lt_t₁⟩, ht₀_lt⟩⟩
    let a := lowSet.max' hlow_ne
    have ha_mem := Finset.mem_filter.mp (Finset.max'_mem lowSet hlow_ne)
    have ha_ge : t₀ ≤ a := (Finset.mem_Ico.mp ha_mem.1).1
    have ha_lt : a < t₁ := (Finset.mem_Ico.mp ha_mem.1).2
    have ha_lt_δ : g a < δ := ha_mem.2
    have htail_lt : ∑ u ∈ Finset.Ico a (t₁ + 1), S u < 2 * η := by
      have h1 := hN₀ a (ht₀_ge.trans ha_ge)
      have h2 := hN₀ (t₁ + 1) (ht₀_ge.trans (ha_ge.trans (Nat.le_succ_of_le ha_lt.le)))
      rw [Real.dist_eq, abs_lt] at h1 h2
      have hsplit : ∑ u ∈ Finset.range (t₁ + 1), S u =
          ∑ u ∈ Finset.range a, S u + ∑ u ∈ Finset.Ico a (t₁ + 1), S u :=
        (Finset.sum_range_add_sum_Ico S (Nat.le_succ_of_le ha_lt.le)).symm
      linarith [h1.1, h2.2, hsplit]
    have hda_sq : d a ^ 2 ≤ S a := by
      have h1 : 1 ≤ (β a)⁻¹ := (one_le_inv₀ (hβ_pos a)).mpr (hβ_le a)
      dsimp only [S]
      nlinarith [sq_nonneg (d a), mul_nonneg (hβ_pos a).le (sq_nonneg (g a))]
    have hSa_le : S a ≤ ∑ u ∈ Finset.Ico a (t₁ + 1), S u :=
      Finset.single_le_sum (f := S) (fun _ _ ↦ hS_nn _)
        (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_lt ha_lt⟩)
    have hCda : C * d a < δ / 2 := by
      have hsq : (C * d a) ^ 2 < (δ / 2) ^ 2 := by
        calc (C * d a) ^ 2 = C ^ 2 * d a ^ 2 := by ring
          _ ≤ C ^ 2 * S a := mul_le_mul_of_nonneg_left hda_sq (sq_nonneg C)
          _ ≤ C ^ 2 * ∑ u ∈ Finset.Ico a (t₁ + 1), S u :=
            mul_le_mul_of_nonneg_left hSa_le (sq_nonneg C)
          _ < C ^ 2 * (2 * η) := mul_lt_mul_of_pos_left htail_lt (sq_pos_of_pos hC_pos)
          _ ≤ C ^ 2 * (2 * (δ ^ 2 / (8 * C ^ 2))) := by gcongr; exact min_le_left _ _
          _ = (δ / 2) ^ 2 := by field_simp [hC_pos.ne']; ring
      nlinarith [mul_nonneg hC_pos.le (hd_nn a)]
    have ha1_lt : g (a + 1) < (3 / 2 : ℝ) * δ := by linarith [(abs_le.mp (hlip a)).2]
    have ha1_lt_t₁ : a + 1 < t₁ := lt_of_le_of_ne (Nat.succ_le_of_lt ha_lt) fun h ↦ by
      dsimp only [δ] at ha1_lt; linarith [h ▸ ha1_lt]
    have habove_δ : ∀ u ∈ Finset.Ico (a + 1) t₁, δ ≤ g u := by
      intro u hu
      obtain ⟨hu_ge, hu_lt⟩ := Finset.mem_Ico.mp hu
      by_contra hnot; push Not at hnot
      have hle_max := Finset.le_max' lowSet u
        (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha_ge.trans (Nat.le_of_lt hu_ge), hu_lt⟩, hnot⟩)
      dsimp only [a] at hu_ge; omega
    have hamgm : ∀ u ∈ Finset.Ico (a + 1) t₁, 2 * δ * d u ≤ S u := by
      intro u hu
      have hgu := habove_δ u hu
      have hsq : 0 ≤ (Real.sqrt (β u) * g u - (Real.sqrt (β u))⁻¹ * d u) ^ 2 := sq_nonneg _
      have hsq1 : Real.sqrt (β u) ^ 2 = β u := Real.sq_sqrt (hβ_pos u).le
      have hsq2 : (Real.sqrt (β u))⁻¹ ^ 2 = (β u)⁻¹ := by rw [inv_pow, hsq1]
      have hcancel : Real.sqrt (β u) * (Real.sqrt (β u))⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (hβ_pos u)).ne'
      have h2gd : 2 * g u * d u ≤ S u := by
        dsimp only [S]
        have hexp : (Real.sqrt (β u) * g u - (Real.sqrt (β u))⁻¹ * d u) ^ 2 =
            β u * g u ^ 2 + (β u)⁻¹ * d u ^ 2 - 2 * g u * d u := by
          calc _ = Real.sqrt (β u) ^ 2 * g u ^ 2 + (Real.sqrt (β u))⁻¹ ^ 2 * d u ^ 2 -
                  2 * (Real.sqrt (β u) * (Real.sqrt (β u))⁻¹) * g u * d u := by ring
            _ = _ := by rw [hsq1, hsq2, hcancel]; ring
        linarith
      nlinarith [hd_nn u]
    have hsum_d : 2 * δ * ∑ u ∈ Finset.Ico (a + 1) t₁, d u < δ ^ 2 / (2 * C) := by
      rw [Finset.mul_sum]
      calc ∑ u ∈ Finset.Ico (a + 1) t₁, 2 * δ * d u
          ≤ ∑ u ∈ Finset.Ico (a + 1) t₁, S u := Finset.sum_le_sum hamgm
        _ ≤ ∑ u ∈ Finset.Ico a (t₁ + 1), S u :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Ico_subset_Ico (Nat.le_succ a) (Nat.le_succ t₁)) (fun _ _ _ ↦ hS_nn _)
        _ < 2 * η := htail_lt
        _ ≤ 2 * (δ ^ 2 / (4 * C)) := by gcongr; exact min_le_right _ _
        _ = δ ^ 2 / (2 * C) := by ring
    have htele_g : g t₁ - g (a + 1) ≤ C * ∑ u ∈ Finset.Ico (a + 1) t₁, d u := by
      rw [← Finset.sum_Ico_sub g ha1_lt_t₁.le, Finset.mul_sum]
      exact Finset.sum_le_sum fun u _ ↦ (abs_le.mp (hlip u)).2
    have hC_sum_d : C * ∑ u ∈ Finset.Ico (a + 1) t₁, d u < δ / 4 := by
      have h1 := mul_lt_mul_of_pos_left hsum_d (by positivity : 0 < C / (2 * δ))
      have heq1 : C / (2 * δ) * (2 * δ * ∑ u ∈ Finset.Ico (a + 1) t₁, d u) =
          C * ∑ u ∈ Finset.Ico (a + 1) t₁, d u := by field_simp [hδ.ne']
      have heq2 : C / (2 * δ) * (δ ^ 2 / (2 * C)) = δ / 4 := by
        field_simp [hδ.ne', hC_pos.ne']; ring
      linarith
    dsimp only [δ] at ha1_lt hC_sum_d; linarith

private lemma sq_integral_le_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf1 : Integrable f μ) (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  set c := ∫ ω, f ω ∂μ
  have hsub : (fun ω ↦ (f ω - c) ^ 2) = fun ω ↦ f ω ^ 2 - 2 * c * f ω + c ^ 2 := by
    ext ω; ring
  have hnn : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hadd := integral_add (hf2.sub (hf1.const_mul (2 * c))) (integrable_const (c ^ 2))
  have hsub_int := integral_sub hf2 (hf1.const_mul (2 * c))
  dsimp only [Pi.sub_apply, Pi.add_apply] at hadd hsub_int
  rw [hsub, hadd, hsub_int, integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
  dsimp only [c] at hnn ⊢
  linarith

private lemma mul_add_div_eq {m : ℕ} (hm : 0 < m) (s : ℕ) {k : ℕ} (hk : k < m) :
    (s * m + k) / m = s := by
  rw [Nat.mul_comm s m, Nat.mul_add_div hm, Nat.div_eq_of_lt hk, add_zero]

private lemma mul_add_mod_eq (m s : ℕ) {k : ℕ} (hk : k < m) :
    (s * m + k) % m = k := by
  rw [Nat.mul_comm s m, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

private lemma sum_range_block_eq {a : ℕ → ℝ} (m S : ℕ) :
    ∑ t ∈ Finset.range (S * m), a t =
      ∑ s ∈ Finset.range S, ∑ k ∈ Finset.range m, a (s * m + k) := by
  induction S with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

private lemma summable_of_sum_range_block_le {a : ℕ → ℝ} {m : ℕ} (hm : 0 < m)
    (ha : ∀ t, 0 ≤ a t) {B : ℝ}
    (hblock : ∀ S : ℕ, ∑ s ∈ Finset.range S, ∑ k ∈ Finset.range m, a (s * m + k) ≤ B) :
    Summable a := by
  refine summable_of_sum_range_le ha (c := B) fun N ↦ ?_
  calc ∑ t ∈ Finset.range N, a t
      ≤ ∑ t ∈ Finset.range ((N + 1) * m), a t :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by nlinarith)) (fun _ _ _ ↦ ha _)
    _ = ∑ s ∈ Finset.range (N + 1), ∑ k ∈ Finset.range m, a (s * m + k) :=
        sum_range_block_eq m (N + 1)
    _ ≤ B := hblock (N + 1)

private lemma sum_epoch_telescoped_le {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) {L : ℝ}
    (hL : TauCeti.HasLipschitzGrad L (fFull P) (gradFFull P))
    {innerLen : ℕ} (innerLen_pos : 0 < innerLen)
    {α : ℕ → ℕ → ℝ≥0} (α_pos : ∀ s k, 0 < α s k)
    (hb_pos : 0 < b) (hb_le : b ≤ N) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (run : SNSPPProcess P MA innerLen innerLen_pos α α_pos b hb_pos hb_le .optionI μ ℱ)
    (ε : ℕ → ℕ → ℝ) (htol : ∀ s k ω, run.tol s k ω = ε s k)
    {ηBar : ℝ} (hη : ηBar ∈ Set.Ioo (0 : ℝ) 1)
    (hstep_sz : ∀ s k, (α s k : ℝ) *
      max (2 * L + mBar P MA)
        ((1 + (innerLen : ℝ) / Real.sqrt (2 * (b : ℝ))) * lBar P MA + max L (mBar P MA)) ≤ ηBar)
    (S : ℕ) :
    let τ₁ : ℕ → ℝ := fun s ↦ ∑ k ∈ Finset.range innerLen, (α s k : ℝ)⁻¹ *
      ∫ ω, ‖detProxUpdate P MA (α s k) (run.xInner s k ω) - run.xInner s k ω‖ ^ 2 ∂μ
    let τ₂ : ℕ → ℝ := fun s ↦ ∑ k ∈ Finset.range innerLen, (α s k : ℝ)⁻¹ *
      ∫ ω, ‖run.xInner s (k + 1) ω - run.xInner s k ω‖ ^ 2 ∂μ
    ((1 - ηBar) / 2) * ∑ s ∈ Finset.range S, (τ₁ s + τ₂ s) ≤
      psiObjReal P run.x0 - MA.psiStar +
        weaklyConvexNuBar P MA innerLen b ηBar *
          ∑ s ∈ Finset.range S, ∑ k ∈ Finset.range innerLen, (α s k : ℝ) * (ε s k) ^ 2 := by
  intro τ₁ τ₂
  obtain ⟨_, _, _, hxTilde_int⟩ := run.memLp_of_detTol ε htol
  have h1 := Finset.sum_le_sum fun s (_ : s ∈ Finset.range S) ↦
    epoch_expected_descent MA hL innerLen_pos α_pos hb_pos hb_le run ε htol hη hstep_sz s
  rw [Finset.sum_range_sub (fun s ↦ ∫ ω, psiObjReal P (run.xTilde s ω) ∂μ) S,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  have hx0_int : ∫ ω, psiObjReal P (run.xTilde 0 ω) ∂μ = psiObjReal P run.x0 := by
    simp_rw [run.xTilde_zero]; rw [integral_const, probReal_univ, one_smul]
  have hxS_ge : MA.psiStar ≤ ∫ ω, psiObjReal P (run.xTilde S ω) ∂μ := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const MA.psiStar) (hxTilde_int S)
        fun ω ↦ MA.psi_lower _ (run.phi_xTilde_ne_top S ω)
  dsimp only [τ₁, τ₂]; rw [hx0_int] at h1; nlinarith

/-- Theorem 5.1 (`thm:general_case`, `spp_article.tex:553-569, 1282-1305`):
under `MainAssumptions` and `ConjugateAssumptions` with Option I, constant batch size `b`,
`α_k^s ≤ 1`, `α_k^s * max {2L + M̄, (1 + m/√(2b))L̄ + max{L, M̄}} ≤ η̄` (`η̄ ∈ (0, 1)`),
`∑_{s,k} α_k^s = ∞`, and `∑_{s,k} α_k^s (ε_k^s)^2 < ∞`, for every inner index `0 ≤ k < m`:
1. `E‖F_nat(x^{s,k})‖ → 0` as `s → ∞`, and
2. `F_nat(x^{s,k}) → 0` almost surely as `s → ∞`. -/
theorem weaklyConvex_snspp_convergence {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (_CA : ConjugateAssumptions P MA) {L : ℝ}
    (hL : TauCeti.HasLipschitzGrad L (fFull P) (gradFFull P))
    {innerLen : ℕ} (innerLen_pos : 0 < innerLen)
    {α : ℕ → ℕ → ℝ≥0} (α_pos : ∀ s k, 0 < α s k)
    (hb_pos : 0 < b) (hb_le : b ≤ N) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (run : SNSPPProcess P MA innerLen innerLen_pos α α_pos b hb_pos hb_le .optionI μ ℱ)
    (ε : ℕ → ℕ → ℝ) (htol : ∀ s k ω, run.tol s k ω = ε s k)
    {ηBar : ℝ} (hη : ηBar ∈ Set.Ioo (0 : ℝ) 1)
    (hstep_sz : ∀ s k, (α s k : ℝ) ≤ 1 ∧ (α s k : ℝ) *
      max (2 * L + mBar P MA)
        ((1 + (innerLen : ℝ) / Real.sqrt (2 * (b : ℝ))) * lBar P MA + max L (mBar P MA)) ≤ ηBar)
    (halpha_nsum : ¬ Summable (fun t : ℕ ↦ (α (t / innerLen) (t % innerLen) : ℝ)))
    (heps_sum : Summable (fun t : ℕ ↦
      (α (t / innerLen) (t % innerLen) : ℝ) * (ε (t / innerLen) (t % innerLen)) ^ 2)) :
    ∀ k < innerLen,
      Tendsto (fun s ↦ ∫ ω, ‖fNat (gradFFull P) P.phi (run.xInner s k ω)‖ ∂μ) atTop (𝓝 0) ∧
        ∀ᵐ ω ∂μ, Tendsto (fun s ↦ ‖fNat (gradFFull P) P.phi (run.xInner s k ω)‖) atTop (𝓝 0) := by
  have h1η : 0 < 1 - ηBar := sub_pos.mpr hη.2
  have hc_pos : 0 < (1 - ηBar) / 2 := half_pos h1η
  obtain ⟨hxInner_lp, _, _, _⟩ := run.memLp_of_detTol ε htol
  let τ₁ : ℕ → ℝ := fun s ↦ ∑ k ∈ Finset.range innerLen, (α s k : ℝ)⁻¹ *
    ∫ ω, ‖detProxUpdate P MA (α s k) (run.xInner s k ω) - run.xInner s k ω‖ ^ 2 ∂μ
  let τ₂ : ℕ → ℝ := fun s ↦ ∑ k ∈ Finset.range innerLen, (α s k : ℝ)⁻¹ *
    ∫ ω, ‖run.xInner s (k + 1) ω - run.xInner s k ω‖ ^ 2 ∂μ
  have hτ₁_nn : ∀ s, 0 ≤ τ₁ s := fun s ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (inv_nonneg.mpr (α s k).coe_nonneg)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hτ₂_nn : ∀ s, 0 ≤ τ₂ s := fun s ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (inv_nonneg.mpr (α s k).coe_nonneg)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  let nuBar := weaklyConvexNuBar P MA innerLen b ηBar
  have hnuBar_nn : 0 ≤ nuBar := weaklyConvexNuBar_nonneg P MA innerLen b hη.2
  let B : ℝ := ((1 - ηBar) / 2)⁻¹ *
    (psiObjReal P run.x0 - MA.psiStar + nuBar * ∑' t,
      (α (t / innerLen) (t % innerLen) : ℝ) * (ε (t / innerLen) (t % innerLen)) ^ 2)
  have hblock_sum : ∀ S : ℕ, ∑ s ∈ Finset.range S, (τ₁ s + τ₂ s) ≤ B := by
    intro S
    have htel := sum_epoch_telescoped_le MA hL innerLen_pos α_pos hb_pos hb_le run ε htol hη
      (fun s k ↦ (hstep_sz s k).2) S
    dsimp only at htel
    have heps_S : ∑ s ∈ Finset.range S, ∑ k ∈ Finset.range innerLen, (α s k : ℝ) * (ε s k) ^ 2 ≤
        ∑' t, (α (t / innerLen) (t % innerLen) : ℝ) * (ε (t / innerLen) (t % innerLen)) ^ 2 := by
      have hrew : ∑ s ∈ Finset.range S, ∑ k ∈ Finset.range innerLen, (α s k : ℝ) * (ε s k) ^ 2 =
          ∑ t ∈ Finset.range (S * innerLen),
            (α (t / innerLen) (t % innerLen) : ℝ) * (ε (t / innerLen) (t % innerLen)) ^ 2 := by
        rw [sum_range_block_eq innerLen S]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_lt := Finset.mem_range.mp hk
        rw [mul_add_div_eq innerLen_pos s hk_lt, mul_add_mod_eq innerLen s hk_lt]
      rw [hrew]
      exact heps_sum.sum_le_tsum _ fun t _ ↦ mul_nonneg (α _ _).coe_nonneg (sq_nonneg _)
    have hmul : ((1 - ηBar) / 2) * ∑ s ∈ Finset.range S, (τ₁ s + τ₂ s) ≤
        psiObjReal P run.x0 - MA.psiStar + nuBar * ∑' t,
          (α (t / innerLen) (t % innerLen) : ℝ) * (ε (t / innerLen) (t % innerLen)) ^ 2 := by
      dsimp only [τ₁, τ₂, nuBar]; nlinarith
    have hinv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at hinv
  let β : ℕ → ℝ := fun t ↦ (α (t / innerLen) (t % innerLen) : ℝ)
  have hβ_pos : ∀ t, 0 < β t := fun t ↦ NNReal.coe_pos.mpr (α_pos _ _)
  have hβ_le : ∀ t, β t ≤ 1 := fun t ↦ (hstep_sz _ _).1
  let dSqInt : ℕ → ℝ := fun t ↦
    (β t)⁻¹ * ∫ ω, ‖run.xInner (t / innerLen) (t % innerLen + 1) ω -
      run.xInner (t / innerLen) (t % innerLen) ω‖ ^ 2 ∂μ
  let proxSqInt : ℕ → ℝ := fun t ↦
    (β t)⁻¹ * ∫ ω, ‖detProxUpdate P MA (α (t / innerLen) (t % innerLen))
        (run.xInner (t / innerLen) (t % innerLen) ω) -
      run.xInner (t / innerLen) (t % innerLen) ω‖ ^ 2 ∂μ
  have hdSqInt_sum : Summable dSqInt := by
    refine summable_of_sum_range_block_le innerLen_pos
      (fun t ↦ mul_nonneg (inv_nonneg.mpr (hβ_pos t).le) (integral_nonneg fun _ ↦ sq_nonneg _))
      (B := B) fun S ↦ ?_
    have heq : ∑ s ∈ Finset.range S, ∑ k ∈ Finset.range innerLen, dSqInt (s * innerLen + k) =
        ∑ s ∈ Finset.range S, τ₂ s := by
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt := Finset.mem_range.mp hk
      dsimp only [dSqInt, β, τ₂]
      rw [mul_add_div_eq innerLen_pos s hk_lt, mul_add_mod_eq innerLen s hk_lt]
    rw [heq]
    exact (Finset.sum_le_sum fun s _ ↦ le_add_of_nonneg_left (hτ₁_nn s)).trans (hblock_sum S)
  have hproxSqInt_sum : Summable proxSqInt := by
    refine summable_of_sum_range_block_le innerLen_pos
      (fun t ↦ mul_nonneg (inv_nonneg.mpr (hβ_pos t).le) (integral_nonneg fun _ ↦ sq_nonneg _))
      (B := B) fun S ↦ ?_
    have heq : ∑ s ∈ Finset.range S, ∑ k ∈ Finset.range innerLen, proxSqInt (s * innerLen + k) =
        ∑ s ∈ Finset.range S, τ₁ s := by
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt := Finset.mem_range.mp hk
      dsimp only [proxSqInt, β, τ₁]
      rw [mul_add_div_eq innerLen_pos s hk_lt, mul_add_mod_eq innerLen s hk_lt]
    rw [heq]
    exact (Finset.sum_le_sum fun s _ ↦ le_add_of_nonneg_right (hτ₂_nn s)).trans (hblock_sum S)
  let xSeq : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun t ↦ run.xInner (t / innerLen) (t % innerLen)
  have hxSeq_succ : ∀ t ω, xSeq (t + 1) ω = run.xInner (t / innerLen) (t % innerLen + 1) ω := by
    intro t ω
    dsimp only [xSeq]
    have hmod_lt : t % innerLen < innerLen := Nat.mod_lt t innerLen_pos
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hmod_lt) with hlt | heq
    · have ht : t + 1 = (t / innerLen) * innerLen + (t % innerLen + 1) := by
        have := Nat.div_add_mod' t innerLen; omega
      rw [ht, mul_add_div_eq innerLen_pos _ hlt, mul_add_mod_eq innerLen _ hlt]
    · have ht1 : t + 1 = (t / innerLen + 1) * innerLen + 0 := by
        have := Nat.div_add_mod' t innerLen; rw [Nat.succ_mul]; omega
      rw [ht1, mul_add_div_eq innerLen_pos _ innerLen_pos, mul_add_mod_eq innerLen _ innerLen_pos,
        run.xInner_zero, run.xTilde_succ, snsppOuterOptionI_apply]
      dsimp only; rw [show t % innerLen + 1 = innerLen from heq]
  let L0 : ℝ≥0 := ⟨lBar P MA, lBar_nonneg MA⟩
  have hL0_coe : ((2 + L0 : ℝ≥0) : ℝ) = 2 + lBar P MA := by
    rw [NNReal.coe_add, NNReal.coe_ofNat]; rfl
  have hfnat_lip := lipschitzWith_fNat (gradF := gradFFull P) (L := L0)
    P.phi_proper P.phi_convex P.phi_lsc
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [dist_eq_norm]; exact (hasLipschitzGrad_fFull MA).2.lipschitz x y)
  have hxSeq_lp : ∀ t, MemLp (xSeq t) 2 μ := fun t ↦
    hxInner_lp (t / innerLen) (t % innerLen) (Nat.mod_lt t innerLen_pos).le
  have hfnat_lp : ∀ t, MemLp (fun ω ↦ fNat (gradFFull P) P.phi (xSeq t ω)) 2 μ := fun t ↦
    memLp_lipschitzWith_comp hfnat_lip (hxSeq_lp t)
  have hfnat_sq_sum : Summable (fun t ↦
      β t * ∫ ω, ‖fNat (gradFFull P) P.phi (xSeq t ω)‖ ^ 2 ∂μ) := by
    refine Summable.of_nonneg_of_le
      (fun t ↦ mul_nonneg (hβ_pos t).le (integral_nonneg fun _ ↦ sq_nonneg _))
      (fun t ↦ ?_) (hproxSqInt_sum.mul_left ((1 - ηBar) ^ 2)⁻¹)
    have hstep_Lm : (L + mBar P MA) * (α (t / innerLen) (t % innerLen) : ℝ) ≤ ηBar := by
      have h1 : L + mBar P MA ≤ 2 * L + mBar P MA := by linarith [hL.1]
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (h1.trans (le_max_left _ _))
        (α (t / innerLen) (t % innerLen)).coe_nonneg).trans (hstep_sz _ _).2
    have hcomp_pt (ω : Ω) :
        (1 - ηBar) ^ 2 * β t * ‖fNat (gradFFull P) P.phi (xSeq t ω)‖ ^ 2 ≤
          (β t)⁻¹ * ‖detProxUpdate P MA (α (t / innerLen) (t % innerLen)) (xSeq t ω) -
            xSeq t ω‖ ^ 2 := by
      have hcmp := (norm_detProxUpdate_sub_ge_naturalResidual P MA hL (α_pos _ _)
        (hstep_sz _ _).1 hη.2.le hstep_Lm (xSeq t ω)).2
      have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcmp 2)
        (inv_nonneg.mpr (hβ_pos t).le)
      refine le_trans ?_ hmul
      have heq : (1 - ηBar) ^ 2 * β t * ‖fNat (gradFFull P) P.phi (xSeq t ω)‖ ^ 2 =
          (β t)⁻¹ * ((1 - ηBar) * β t * ‖fNat (gradFFull P) P.phi (xSeq t ω)‖) ^ 2 := by
        field_simp [(hβ_pos t).ne']
      exact heq.le
    have hbar_lp := memLp_lipschitzWith_comp
      (lipschitzWith_detProxUpdate P MA (α_pos (t / innerLen) (t % innerLen))) (hxSeq_lp t)
    have hint_le := integral_mono
      (((hfnat_lp t).integrable_norm_pow (by norm_num)).const_mul ((1 - ηBar) ^ 2 * β t))
      ((integrable_norm_sub_sq_of_memLp hbar_lp (hxSeq_lp t)).const_mul (β t)⁻¹) hcomp_pt
    rw [integral_const_mul, integral_const_mul] at hint_le
    have hinv := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (sq_nonneg (1 - ηBar)))
    rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 h1η.ne'), one_mul] at hinv
  have hconv_exp : Tendsto (fun t ↦ ∫ ω, ‖fNat (gradFFull P) P.phi (xSeq t ω)‖ ∂μ) atTop (𝓝 0) := by
    let gE : ℕ → ℝ := fun t ↦ ∫ ω, ‖fNat (gradFFull P) P.phi (xSeq t ω)‖ ∂μ
    let dE : ℕ → ℝ := fun t ↦ Real.sqrt (∫ ω, ‖xSeq (t + 1) ω - xSeq t ω‖ ^ 2 ∂μ)
    have hgE_sum : Summable (fun t ↦ β t * gE t ^ 2) := by
      refine Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (hβ_pos t).le (sq_nonneg _))
        (fun t ↦ mul_le_mul_of_nonneg_left
          (sq_integral_le_integral_sq ((hfnat_lp t).integrable one_le_two).norm
            ((hfnat_lp t).integrable_norm_pow (by norm_num)))
          (hβ_pos t).le) hfnat_sq_sum
    have hdE_sum : Summable (fun t ↦ (β t)⁻¹ * dE t ^ 2) := by
      refine hdSqInt_sum.congr fun t ↦ ?_
      dsimp only [dSqInt, dE]
      rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      simp_rw [hxSeq_succ t]
      dsimp only [xSeq]
    have hlip_E : ∀ t, |gE (t + 1) - gE t| ≤ (2 + lBar P MA) * dE t := by
      intro t
      have hint1 := ((hfnat_lp (t + 1)).integrable one_le_two).norm
      have hint0 := ((hfnat_lp t).integrable one_le_two).norm
      rw [show gE (t + 1) - gE t = ∫ ω, (‖fNat (gradFFull P) P.phi (xSeq (t + 1) ω)‖ -
          ‖fNat (gradFFull P) P.phi (xSeq t ω)‖) ∂μ from (integral_sub hint1 hint0).symm]
      have hint_abs := integral_mono (hint1.sub hint0).abs
        (((hxSeq_lp (t + 1)).sub (hxSeq_lp t)).integrable one_le_two |>.norm.const_mul
          (2 + lBar P MA))
        fun ω ↦ (abs_norm_sub_norm_le _ _).trans <| by
          have hd := hfnat_lip.dist_le_mul (xSeq (t + 1) ω) (xSeq t ω)
          rw [dist_eq_norm, dist_eq_norm, hL0_coe] at hd; exact hd
      rw [integral_const_mul] at hint_abs
      have hjens : ∫ ω, ‖xSeq (t + 1) ω - xSeq t ω‖ ∂μ ≤ dE t := by
        have hsqrt := Real.sqrt_le_sqrt (sq_integral_le_integral_sq
          (((hxSeq_lp (t + 1)).sub (hxSeq_lp t)).integrable one_le_two).norm
          (integrable_norm_sub_sq_of_memLp (hxSeq_lp (t + 1)) (hxSeq_lp t)))
        rwa [Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _)] at hsqrt
      exact abs_integral_le_integral_abs.trans (hint_abs.trans
        (mul_le_mul_of_nonneg_left hjens (by positivity [lBar_nonneg MA])))
    exact tendsto_zero_of_weighted_sq_summable hβ_pos hβ_le halpha_nsum
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun _ ↦ Real.sqrt_nonneg _)
      (by positivity [lBar_nonneg MA]) hgE_sum hdE_sum hlip_E
  have hae_fnat_sum : ∀ᵐ ω ∂μ,
      Summable (fun t ↦ β t * ‖fNat (gradFFull P) P.phi (xSeq t ω)‖ ^ 2) :=
    ae_summable_of_nonneg_of_summable_integral
      (fun t ↦ ((hfnat_lp t).integrable_norm_pow (by norm_num)).const_mul (β t))
      (fun t ↦ .of_forall fun ω ↦ mul_nonneg (hβ_pos t).le (sq_nonneg _))
      (hfnat_sq_sum.congr fun t ↦ (integral_const_mul _ _).symm)
  have hae_d_sum : ∀ᵐ ω ∂μ,
      Summable (fun t ↦ (β t)⁻¹ * ‖xSeq (t + 1) ω - xSeq t ω‖ ^ 2) :=
    ae_summable_of_nonneg_of_summable_integral
      (fun t ↦ (integrable_norm_sub_sq_of_memLp (hxSeq_lp (t + 1)) (hxSeq_lp t)).const_mul (β t)⁻¹)
      (fun t ↦ .of_forall fun ω ↦ mul_nonneg (inv_nonneg.mpr (hβ_pos t).le) (sq_nonneg _))
      (hdSqInt_sum.congr fun t ↦ by
        dsimp only [dSqInt]; rw [integral_const_mul]; simp_rw [hxSeq_succ t]; dsimp only [xSeq])
  have hae_conv : ∀ᵐ ω ∂μ,
      Tendsto (fun t ↦ ‖fNat (gradFFull P) P.phi (xSeq t ω)‖) atTop (𝓝 0) := by
    filter_upwards [hae_fnat_sum, hae_d_sum] with ω hg_ω hd_ω
    refine tendsto_zero_of_weighted_sq_summable (C := 2 + lBar P MA) hβ_pos hβ_le halpha_nsum
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (by positivity [lBar_nonneg MA])
      hg_ω hd_ω fun t ↦ (abs_norm_sub_norm_le _ _).trans ?_
    have hd := hfnat_lip.dist_le_mul (xSeq (t + 1) ω) (xSeq t ω)
    rw [dist_eq_norm, dist_eq_norm, hL0_coe] at hd; exact hd
  intro k hk
  have hsubseq : Tendsto (fun s : ℕ ↦ s * innerLen + k) atTop atTop :=
    tendsto_atTop.mpr fun B₀ ↦ eventually_atTop.mpr ⟨B₀, fun s hs ↦ by
      have : B₀ ≤ s * innerLen := by nlinarith
      omega⟩
  have hidx (s : ℕ) : xSeq (s * innerLen + k) = run.xInner s k := by
    dsimp only [xSeq]; rw [mul_add_div_eq innerLen_pos s hk, mul_add_mod_eq innerLen s hk]
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_def, hidx] using hconv_exp.comp hsubseq
  · filter_upwards [hae_conv] with ω hω
    simpa only [Function.comp_def, hidx] using hω.comp hsubseq

/-- Theorem 5.1 (`thm:general_case`, `spp_article.tex:553-569`) stated directly with
`α_k^s ≤ min 1 (weaklyConvexHatAlpha ...)` when the step-size denominator is strictly positive. -/
theorem weaklyConvex_snspp_convergence_of_le_hatAlpha {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA)
    {L : ℝ} (hL : TauCeti.HasLipschitzGrad L (fFull P) (gradFFull P))
    {innerLen : ℕ} (innerLen_pos : 0 < innerLen)
    {α : ℕ → ℕ → ℝ≥0} (α_pos : ∀ s k, 0 < α s k)
    (hb_pos : 0 < b) (hb_le : b ≤ N) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (run : SNSPPProcess P MA innerLen innerLen_pos α α_pos b hb_pos hb_le .optionI μ ℱ)
    (ε : ℕ → ℕ → ℝ) (htol : ∀ s k ω, run.tol s k ω = ε s k)
    {ηBar : ℝ} (hη : ηBar ∈ Set.Ioo (0 : ℝ) 1)
    (hmax : 0 < max (2 * L + mBar P MA)
      ((1 + (innerLen : ℝ) / Real.sqrt (2 * (b : ℝ))) * lBar P MA + max L (mBar P MA)))
    (hstep_sz : ∀ s k, (α s k : ℝ) ≤
      min 1 (weaklyConvexHatAlpha L (lBar P MA) (mBar P MA) innerLen b ηBar))
    (halpha_nsum : ¬ Summable (fun t : ℕ ↦ (α (t / innerLen) (t % innerLen) : ℝ)))
    (heps_sum : Summable (fun t : ℕ ↦
      (α (t / innerLen) (t % innerLen) : ℝ) * (ε (t / innerLen) (t % innerLen)) ^ 2)) :
    ∀ k < innerLen,
      Tendsto (fun s ↦ ∫ ω, ‖fNat (gradFFull P) P.phi (run.xInner s k ω)‖ ∂μ) atTop (𝓝 0) ∧
        ∀ᵐ ω ∂μ, Tendsto (fun s ↦ ‖fNat (gradFFull P) P.phi (run.xInner s k ω)‖) atTop (𝓝 0) :=
  weaklyConvex_snspp_convergence MA CA hL innerLen_pos α_pos hb_pos hb_le run ε htol hη
    (fun s k ↦ ⟨(hstep_sz s k).trans (min_le_left _ _),
      (le_weaklyConvexHatAlpha_iff hη.1 hmax).mp ((hstep_sz s k).trans (min_le_right _ _))⟩)
    halpha_nsum heps_sum

end MainConvergence

/-! ### Non-Asymptotic Complexity Rate (`cor:general_case_rate`) -/

section ComplexityRate

/-- Corollary 5.2 (`cor:general_case_rate`, `spp_article.tex:572-585, 1307-1314`):
under constant step size `α₀ > 0` satisfying `(α₀ : ℝ) * max ... ≤ ηBar` (`α₀ ≤ α̂`),
both the uniform average over `0 ≤ s ≤ S`, `0 ≤ k < m` and the expectation at a uniformly drawn
iterate `(s, k) ~ uniformFinMeasure (S + 1) ⊗ uniformFinMeasure m` satisfy
`E‖F_nat^{α₀}(x_π)‖^2 ≤ 2 α₀ (ψ(x̃^0) - ψ* + α₀ ν̄ ∑_{s=0}^S ∑_{k=0}^{m-1} (ε_k^s)^2) /
((1 - η̄)^3 m (S + 1))`. -/
theorem weaklyConvex_snspp_rate {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (_CA : ConjugateAssumptions P MA) {L : ℝ}
    (hL : TauCeti.HasLipschitzGrad L (fFull P) (gradFFull P))
    {innerLen : ℕ} (innerLen_pos : 0 < innerLen)
    {α₀ : ℝ≥0} (hα₀ : 0 < α₀)
    (hb_pos : 0 < b) (hb_le : b ≤ N) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (run : SNSPPProcess P MA innerLen innerLen_pos (fun _ _ ↦ α₀) (fun _ _ ↦ hα₀)
      b hb_pos hb_le .optionI μ ℱ)
    (ε : ℕ → ℕ → ℝ) (htol : ∀ s k ω, run.tol s k ω = ε s k)
    {ηBar : ℝ} (hη : ηBar ∈ Set.Ioo (0 : ℝ) 1)
    (hstep_sz : (α₀ : ℝ) *
      max (2 * L + mBar P MA)
        ((1 + (innerLen : ℝ) / Real.sqrt (2 * (b : ℝ))) * lBar P MA + max L (mBar P MA)) ≤ ηBar)
    (S : ℕ) :
    let nuBar := weaklyConvexNuBar P MA innerLen b ηBar
    let rhs := 2 * (α₀ : ℝ) * (psiObjReal P run.x0 - MA.psiStar +
      (α₀ : ℝ) * nuBar * ∑ s ∈ Finset.range (S + 1), ∑ k ∈ Finset.range innerLen, (ε s k) ^ 2) /
      ((1 - ηBar) ^ 3 * (innerLen : ℝ) * ((S : ℝ) + 1))
    (1 / ((innerLen : ℝ) * ((S : ℝ) + 1))) *
        ∑ s ∈ Finset.range (S + 1), ∑ k ∈ Finset.range innerLen,
          ∫ ω, ‖naturalResidual (gradFFull P) P.phi α₀ (run.xInner s k ω)‖ ^ 2 ∂μ ≤ rhs ∧
      ∫ p : Ω × (Fin (S + 1) × Fin innerLen),
        ‖naturalResidual (gradFFull P) P.phi α₀ (run.xInner p.2.1 p.2.2 p.1)‖ ^ 2
        ∂(μ.prod ((ProbabilityTheory.uniformFinMeasure (S + 1) (Nat.succ_pos S)).prod
          (ProbabilityTheory.uniformFinMeasure innerLen innerLen_pos))) ≤ rhs := by
  intro nuBar rhs
  have hα' : (0 : ℝ) < α₀ := NNReal.coe_pos.mpr hα₀
  have h1η : 0 < 1 - ηBar := sub_pos.mpr hη.2
  have hm_pos : (0 : ℝ) < innerLen := Nat.cast_pos.mpr innerLen_pos
  have hS1_pos : (0 : ℝ) < (S : ℝ) + 1 := by positivity
  obtain ⟨hxInner_lp, _, _, _⟩ := run.memLp_of_detTol ε htol
  let fnatSq (s k : ℕ) : ℝ :=
    ∫ ω, ‖naturalResidual (gradFFull P) P.phi α₀ (run.xInner s k ω)‖ ^ 2 ∂μ
  let τ₁ : ℕ → ℝ := fun s ↦ ∑ k ∈ Finset.range innerLen, (α₀ : ℝ)⁻¹ *
    ∫ ω, ‖detProxUpdate P MA α₀ (run.xInner s k ω) - run.xInner s k ω‖ ^ 2 ∂μ
  let τ₂ : ℕ → ℝ := fun s ↦ ∑ k ∈ Finset.range innerLen, (α₀ : ℝ)⁻¹ *
    ∫ ω, ‖run.xInner s (k + 1) ω - run.xInner s k ω‖ ^ 2 ∂μ
  have htel := sum_epoch_telescoped_le MA hL innerLen_pos (fun _ _ ↦ hα₀) hb_pos hb_le
    run ε htol hη (fun _ _ ↦ hstep_sz) (S + 1)
  dsimp only at htel
  have htau1_sum : ((1 - ηBar) / 2) * ∑ s ∈ Finset.range (S + 1), τ₁ s ≤
      psiObjReal P run.x0 - MA.psiStar +
        (α₀ : ℝ) * nuBar * ∑ s ∈ Finset.range (S + 1),
          ∑ k ∈ Finset.range innerLen, (ε s k) ^ 2 := by
    have h2_nn : 0 ≤ ∑ s ∈ Finset.range (S + 1), τ₂ s := Finset.sum_nonneg fun s _ ↦
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (inv_nonneg.mpr α₀.coe_nonneg)
        (integral_nonneg fun _ ↦ sq_nonneg _)
    have heps : nuBar * ∑ s ∈ Finset.range (S + 1),
        ∑ k ∈ Finset.range innerLen, (α₀ : ℝ) * (ε s k) ^ 2 =
        (α₀ : ℝ) * nuBar * ∑ s ∈ Finset.range (S + 1),
          ∑ k ∈ Finset.range innerLen, (ε s k) ^ 2 := by
      simp_rw [← Finset.mul_sum]; ring
    rw [heps] at htel
    dsimp only [τ₁, τ₂, nuBar] at htel h2_nn ⊢
    simp_rw [Finset.sum_add_distrib] at htel
    nlinarith
  have hstep_Lm : (L + mBar P MA) * (α₀ : ℝ) ≤ ηBar := by
    have h1 : L + mBar P MA ≤ 2 * L + mBar P MA := by linarith [hL.1]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (h1.trans (le_max_left _ _)) α₀.coe_nonneg).trans hstep_sz
  let L0 : ℝ≥0 := ⟨lBar P MA, lBar_nonneg MA⟩
  have hnat_lip := lipschitzWith_naturalResidual (gradF := gradFFull P) (L := L0) (α := α₀)
    P.phi_proper P.phi_convex P.phi_lsc hα₀
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [dist_eq_norm]; exact (hasLipschitzGrad_fFull MA).2.lipschitz x y)
  have hnat_lp (s k : ℕ) (hk : k ≤ innerLen) :=
    memLp_lipschitzWith_comp hnat_lip (hxInner_lp s k hk)
  have htau1_ge : (α₀ : ℝ)⁻¹ * (1 - ηBar) ^ 2 *
      ∑ s ∈ Finset.range (S + 1), ∑ k ∈ Finset.range innerLen, fnatSq s k ≤
      ∑ s ∈ Finset.range (S + 1), τ₁ s := by
    dsimp only [τ₁, fnatSq]; simp_rw [← Finset.mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr α₀.coe_nonneg)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_le : k ≤ innerLen := (Finset.mem_range.mp hk).le
    have hbar_lp := memLp_lipschitzWith_comp
      (lipschitzWith_detProxUpdate P MA hα₀) (hxInner_lp s k hk_le)
    have hint_le := integral_mono
      (((hnat_lp s k hk_le).integrable_norm_pow (by norm_num)).const_mul ((1 - ηBar) ^ 2))
      (integrable_norm_sub_sq_of_memLp hbar_lp (hxInner_lp s k hk_le)) fun ω ↦ by
        have hcmp := norm_detProxUpdate_sub_ge_naturalResidual_alpha P MA hL hα₀
          hstep_Lm (run.xInner s k ω)
        simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hcmp 2
    rwa [integral_const_mul] at hint_le
  let avg := (1 / ((innerLen : ℝ) * ((S : ℝ) + 1))) *
    ∑ s ∈ Finset.range (S + 1), ∑ k ∈ Finset.range innerLen, fnatSq s k
  have hmain : avg ≤ rhs := by
    let den := (1 - ηBar) ^ 3 * (innerLen : ℝ) * ((S : ℝ) + 1)
    have hcomb : (den / (2 * (α₀ : ℝ))) * avg ≤
        psiObjReal P run.x0 - MA.psiStar +
          (α₀ : ℝ) * nuBar * ∑ s ∈ Finset.range (S + 1),
            ∑ k ∈ Finset.range innerLen, (ε s k) ^ 2 := by
      have heq : (den / (2 * (α₀ : ℝ))) * avg = ((1 - ηBar) / 2) *
          ((α₀ : ℝ)⁻¹ * (1 - ηBar) ^ 2 *
            ∑ s ∈ Finset.range (S + 1), ∑ k ∈ Finset.range innerLen, fnatSq s k) := by
        dsimp only [den, avg]; field_simp [hα'.ne', hm_pos.ne', hS1_pos.ne']
      rw [heq]; nlinarith
    have hmul := mul_le_mul_of_nonneg_left hcomb
      (by dsimp only [den]; positivity : 0 ≤ (2 * (α₀ : ℝ)) / den)
    have heq_l : (2 * (α₀ : ℝ)) / den * ((den / (2 * (α₀ : ℝ))) * avg) = avg := by
      dsimp only [den]; field_simp [hα'.ne', h1η.ne', hm_pos.ne', hS1_pos.ne']
    have heq_r : (2 * (α₀ : ℝ)) / den *
        (psiObjReal P run.x0 - MA.psiStar +
          (α₀ : ℝ) * nuBar * ∑ s ∈ Finset.range (S + 1),
            ∑ k ∈ Finset.range innerLen, (ε s k) ^ 2) = rhs := by
      dsimp only [den, rhs]; ring
    linarith
  refine ⟨hmain, ?_⟩
  let μS := ProbabilityTheory.uniformFinMeasure (S + 1) (Nat.succ_pos S)
  let μM := ProbabilityTheory.uniformFinMeasure innerLen innerLen_pos
  have hint_prod : Integrable (fun p : Ω × (Fin (S + 1) × Fin innerLen) ↦
      ‖naturalResidual (gradFFull P) P.phi α₀ (run.xInner p.2.1 p.2.2 p.1)‖ ^ 2)
      (μ.prod (μS.prod μM)) := by
    have hsum_eq : (fun p : Ω × (Fin (S + 1) × Fin innerLen) ↦
        ‖naturalResidual (gradFFull P) P.phi α₀ (run.xInner p.2.1 p.2.2 p.1)‖ ^ 2) =
        fun p ↦ ∑ sk : Fin (S + 1) × Fin innerLen,
          (Set.univ ×ˢ ({sk} : Set (Fin (S + 1) × Fin innerLen))).indicator
            (fun q ↦
              ‖naturalResidual (gradFFull P) P.phi α₀ (run.xInner sk.1 sk.2 q.1)‖ ^ 2) p := by
      ext ⟨ω, sk⟩; rw [Finset.sum_eq_single sk]
      · simp
      · intro sk' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ sk) h
    rw [hsum_eq]
    exact integrable_finsetSum Finset.univ fun sk _ ↦
      (((hnat_lp sk.1 sk.2 sk.2.isLt.le).integrable_norm_pow (by norm_num)).comp_fst
        (μS.prod μM)).indicator (MeasurableSet.univ.prod (measurableSet_singleton sk))
  have hprod_eq : ∫ p : Ω × (Fin (S + 1) × Fin innerLen),
      ‖naturalResidual (gradFFull P) P.phi α₀ (run.xInner p.2.1 p.2.2 p.1)‖ ^ 2
      ∂(μ.prod (μS.prod μM)) = avg := by
    rw [integral_prod_symm _ hint_prod, integral_prod _ (Integrable.of_finite)]
    have hinner (s : Fin (S + 1)) :
        ∫ k : Fin innerLen, ∫ ω,
          ‖naturalResidual (gradFFull P) P.phi α₀ (run.xInner s k ω)‖ ^ 2 ∂μ ∂μM =
          (innerLen : ℝ)⁻¹ * ∑ k ∈ Finset.range innerLen, fnatSq s k := by
      dsimp only [μM]
      rw [ProbabilityTheory.integral_uniformFinMeasure innerLen innerLen_pos]
      change (innerLen : ℝ)⁻¹ * ∑ k : Fin innerLen, fnatSq s k = _
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ fnatSq s k)]
    simp_rw [hinner]
    dsimp only [μS, avg]
    rw [ProbabilityTheory.integral_uniformFinMeasure (S + 1) (Nat.succ_pos S),
      Fin.sum_univ_eq_sum_range (fun s ↦
        (innerLen : ℝ)⁻¹ * ∑ k ∈ Finset.range innerLen, fnatSq s k),
      ← Finset.mul_sum]
    push_cast
    rw [one_div, mul_inv]
    ring
  rwa [hprod_eq]

end ComplexityRate

end Papers.arxiv_2204_00406
