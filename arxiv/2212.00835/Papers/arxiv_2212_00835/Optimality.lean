module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Canale, "Multipolar potentials and
   weighted Hardy inequalities", arXiv:2212.00835, https://arxiv.org/abs/2212.00835. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00835.Defs
public import Papers.arxiv_2212_00835.WeightedInequality

import PaperLib.Analysis.Sobolev.WeightedSpace.GroundState
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2212_00835.Remainder
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Optimality of the Weighted Multipolar Hardy Constant (`\label{Thm optimality}`)

Proves that `f(x) = multipolarProfile a β x` belongs locally to `H^1_{μ, loc}` under
`HypothesisH1 μ`, `H_4)(i)`, `2 - N < K_μ`, and `Function.Injective a` (without the tail
condition `H_4)(ii)`), and proves Theorem 3.1 (`\label{Thm optimality}`, `\label{lim fie}`): under
`HypothesisH4 μ a K_μ`, no constant `c > canaleConstant (Module.finrank ℝ E) n K_μ` can hold in the
weighted multipolar Hardy inequality (`\label{ineq 1}`).

## Main declarations

* `Papers.arxiv_2212_00835.memWeightedH1_multipolarProfile`:
  under `H_1)`, `H_4)(i)` (`2 ≤ n` and local integrability of
  `μ / ‖x - a_i‖^{2(N + K_μ - 2)/n + 2}`), `2 - N < K_μ`, and `Function.Injective a`,
  `multipolarProfile a (canaleBeta N n K_μ)` belongs to `MemWeightedH1 μ U` on every bounded open
  set `U : Opens E`.
* `Papers.arxiv_2212_00835.exists_optimality_test_sequence`:
  explicit cutoff sequence `φ : ℝ → WeightedH1 μ ⊤` attaining `\label{lim fie}` with uniform
  positive lower bound on `∫ V φ(ε)² dμ`.
* `Papers.arxiv_2212_00835.weightedMultipolarHardy_optimal`,
  `Papers.arxiv_2212_00835.not_forall_weightedMultipolarHardy_of_lt`:
  Theorem 3.1 (`\label{Thm optimality}`) ruling out any constant `c > c_{N,μ}`.

## Source correspondence

* `main.tex` (`arXiv:2212.00835v1`, Section 3):
  * Local Sobolev regularity `f ∈ H^1_{μ,loc}` (`L601–602`):
    `memWeightedH1_multipolarProfile`.
  * Eq. `\label{lim fie}` (`L616–683`): `exists_optimality_test_sequence`.
  * Theorem `\label{Thm optimality}` (`L604–685`):
    `weightedMultipolarHardy_optimal`, `not_forall_weightedMultipolarHardy_of_lt`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_00835

open Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace WeightedSobolev
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

/-! ### Local `H^1_{μ,loc}` regularity of the multipolar profile `f` -/

section LocalProfileRegularity

variable {E : Type*} [NormedAddCommGroup E]

private lemma exists_pole_separation {n : ℕ} (hn : 2 ≤ n) {a : Fin n → E}
    (hinj : Function.Injective a) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ i j : Fin n, i ≠ j → 2 * r₀ ≤ ‖a i - a j‖ := by
  let D : Finset ℝ := Finset.univ.offDiag.image (fun p ↦ ‖a p.1 - a p.2‖)
  have hp01 : ((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n)) ∈
      (Finset.univ : Finset (Fin n)).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, by simp [Fin.ext_iff]⟩
  have hD_ne : D.Nonempty := ⟨_, Finset.mem_image.mpr ⟨_, hp01, rfl⟩⟩
  refine ⟨D.min' hD_ne / 2, half_pos ?_, fun i j hij ↦ ?_⟩
  · obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.min'_mem D hD_ne)
    rw [← hpeq]
    exact norm_sub_pos_iff.mpr fun h ↦ (Finset.mem_offDiag.mp hp).2.2 (hinj h)
  · have hm : ‖a i - a j‖ ∈ D := Finset.mem_image.mpr
      ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩, rfl⟩
    have hle := Finset.min'_le D _ hm
    linarith

private lemma norm_sub_ge_of_mem_ball_pole {n : ℕ} {a : Fin n → E} {r₀ : ℝ}
    (hsep : ∀ i j : Fin n, i ≠ j → 2 * r₀ ≤ ‖a i - a j‖) {i j : Fin n} (hij : j ≠ i)
    {x : E} (hx : x ∈ ball (a i) r₀) : r₀ ≤ ‖x - a j‖ := by
  have hlt : ‖x - a i‖ < r₀ := by simpa [mem_ball, dist_eq_norm] using hx
  have h2 : 2 * r₀ ≤ ‖a i - a j‖ := hsep i j hij.symm
  have htri : ‖a i - a j‖ ≤ ‖x - a i‖ + ‖x - a j‖ := by
    calc ‖a i - a j‖ = ‖(a i - x) + (x - a j)‖ := by congr 1; abel
      _ ≤ ‖a i - x‖ + ‖x - a j‖ := norm_add_le _ _
      _ = ‖x - a i‖ + ‖x - a j‖ := by rw [norm_sub_rev]
  linarith

private lemma multipolarProfile_sq_eq_prod {n : ℕ} (a : Fin n → E) (β : ℝ) (x : E) :
    multipolarProfile a β x ^ 2 = ∏ j : Fin n, ‖x - a j‖ ^ (-2 * β) := by
  rw [multipolarProfile_def, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Real.rpow_natCast (‖x - a j‖ ^ (-β)) 2, ← Real.rpow_mul (norm_nonneg _)]
  congr 1; ring

private lemma rpow_neg_two_mul_div_sq {t β : ℝ} (ht : 0 < t) :
    t ^ (-2 * β) / t ^ 2 = (t ^ (2 * β + 2))⁻¹ := by
  rw [div_eq_mul_inv, ← Real.rpow_neg ht.le, ← Real.rpow_natCast t 2,
    ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
  congr 1; ring

private lemma rpow_neg_two_mul_eq_sq_mul_inv {t β : ℝ} (ht : 0 < t) :
    t ^ (-2 * β) = t ^ 2 * (t ^ (2 * β + 2))⁻¹ := by
  rw [← Real.rpow_natCast t 2, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
  congr 1; ring

private lemma multipolarProfile_sq_div_norm_sub_sq_bound {n : ℕ} (hn : 2 ≤ n) (a : Fin n → E)
    (hinj : Function.Injective a) {β : ℝ} (hβ : 0 < β) {K : Set E}
    (hK : Bornology.IsBounded K) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (k : Fin n) {x : E}, x ∈ K → x ∉ Set.range a →
      multipolarProfile a β x ^ 2 / ‖x - a k‖ ^ 2 ≤
        C₁ * (∑ i : Fin n, (‖x - a i‖ ^ (2 * β + 2))⁻¹) + C₂ := by
  obtain ⟨r₀, hr₀, hsep⟩ := exists_pole_separation hn hinj
  obtain ⟨R, hKR⟩ := hK.subset_ball (0 : E)
  set A_max : ℝ := (Finset.univ : Finset (Fin n)).sup'
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i ↦ ‖a i‖)
  set M : ℝ := max (max R 0 + A_max) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_ge : ∀ (i : Fin n) {x : E}, x ∈ K → ‖x - a i‖ ≤ M := fun i x hx ↦ by
    have hxR : ‖x‖ < max R 0 := (mem_ball_zero_iff.mp (hKR hx)).trans_le (le_max_left _ _)
    have haM : ‖a i‖ ≤ A_max := Finset.le_sup' (fun j ↦ ‖a j‖) (Finset.mem_univ i)
    calc ‖x - a i‖ ≤ ‖x‖ + ‖a i‖ := norm_sub_le _ _
      _ ≤ max R 0 + A_max := by linarith
      _ ≤ M := le_max_left _ _
  set C₁ : ℝ := (r₀ ^ (-2 * β)) ^ (n - 1) * max (M ^ 2 / r₀ ^ 2) 1
  set C₂ : ℝ := (r₀ ^ (-2 * β)) ^ n * (r₀ ^ 2)⁻¹
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨C₁, C₂, hC₁, hC₂, fun k x hxK hx_rng ↦ ?_⟩
  have hne : ∀ j : Fin n, 0 < ‖x - a j‖ := fun j ↦
    norm_sub_pos_iff.2 fun h ↦ hx_rng ⟨j, h.symm⟩
  by_cases hex : ∃ i : Fin n, x ∈ ball (a i) r₀
  · rcases hex with ⟨i, hxi⟩
    have hprod_other : (∏ j ∈ Finset.univ.erase i, ‖x - a j‖ ^ (-2 * β)) ≤
        (r₀ ^ (-2 * β)) ^ (n - 1) := by
      have hle : (∏ j ∈ Finset.univ.erase i, ‖x - a j‖ ^ (-2 * β)) ≤
          ∏ _j ∈ Finset.univ.erase i, r₀ ^ (-2 * β) := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun j hj ↦ ?_
        have hij : j ≠ i := (Finset.mem_erase.mp hj).1
        exact Real.rpow_le_rpow_of_nonpos hr₀ (norm_sub_ge_of_mem_ball_pole hsep hij hxi)
          (by linarith)
      refine hle.trans_eq ?_
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin]
    have hprof_le : multipolarProfile a β x ^ 2 ≤
        (r₀ ^ (-2 * β)) ^ (n - 1) * ‖x - a i‖ ^ (-2 * β) := by
      rw [multipolarProfile_sq_eq_prod,
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ ‖x - a j‖ ^ (-2 * β)) (Finset.mem_univ i),
        mul_comm (‖x - a i‖ ^ (-2 * β))]
      exact mul_le_mul_of_nonneg_right hprod_other (Real.rpow_nonneg (norm_nonneg _) _)
    have hterm_le : multipolarProfile a β x ^ 2 / ‖x - a k‖ ^ 2 ≤
        C₁ * (‖x - a i‖ ^ (2 * β + 2))⁻¹ := by
      by_cases hki : k = i
      · subst hki
        calc multipolarProfile a β x ^ 2 / ‖x - a k‖ ^ 2
            ≤ ((r₀ ^ (-2 * β)) ^ (n - 1) * ‖x - a k‖ ^ (-2 * β)) / ‖x - a k‖ ^ 2 :=
              div_le_div_of_nonneg_right hprof_le (sq_nonneg _)
          _ = (r₀ ^ (-2 * β)) ^ (n - 1) * (‖x - a k‖ ^ (-2 * β) / ‖x - a k‖ ^ 2) := by ring
          _ = (r₀ ^ (-2 * β)) ^ (n - 1) * (‖x - a k‖ ^ (2 * β + 2))⁻¹ := by
              rw [rpow_neg_two_mul_div_sq (hne k)]
          _ ≤ C₁ * (‖x - a k‖ ^ (2 * β + 2))⁻¹ := by
              refine mul_le_mul_of_nonneg_right ?_
                (inv_nonneg.2 (Real.rpow_nonneg (norm_nonneg _) _))
              exact le_mul_of_one_le_right (by positivity) (le_max_right _ _)
      · have hxk_ge : r₀ ≤ ‖x - a k‖ := norm_sub_ge_of_mem_ball_pole hsep hki hxi
        have hxk_inv : (‖x - a k‖ ^ 2)⁻¹ ≤ (r₀ ^ 2)⁻¹ :=
          inv_anti₀ (sq_pos_of_pos hr₀) (pow_le_pow_left₀ hr₀.le hxk_ge 2)
        have hxi_bd : ‖x - a i‖ ^ (-2 * β) ≤ M ^ 2 * (‖x - a i‖ ^ (2 * β + 2))⁻¹ := by
          rw [rpow_neg_two_mul_eq_sq_mul_inv (hne i)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hM_ge i hxK) 2)
            (inv_nonneg.2 (Real.rpow_nonneg (norm_nonneg _) _))
        calc multipolarProfile a β x ^ 2 / ‖x - a k‖ ^ 2
            = multipolarProfile a β x ^ 2 * (‖x - a k‖ ^ 2)⁻¹ := div_eq_mul_inv _ _
          _ ≤ ((r₀ ^ (-2 * β)) ^ (n - 1) * (M ^ 2 * (‖x - a i‖ ^ (2 * β + 2))⁻¹)) *
                (r₀ ^ 2)⁻¹ := by
              refine mul_le_mul (hprof_le.trans ?_) hxk_inv (inv_nonneg.2 (sq_nonneg _))
                (by positivity)
              exact mul_le_mul_of_nonneg_left hxi_bd (by positivity)
          _ = ((r₀ ^ (-2 * β)) ^ (n - 1) * (M ^ 2 / r₀ ^ 2)) *
                (‖x - a i‖ ^ (2 * β + 2))⁻¹ := by rw [div_eq_mul_inv]; ring
          _ ≤ C₁ * (‖x - a i‖ ^ (2 * β + 2))⁻¹ := by
              refine mul_le_mul_of_nonneg_right ?_
                (inv_nonneg.2 (Real.rpow_nonneg (norm_nonneg _) _))
              exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    have hsum_single : (‖x - a i‖ ^ (2 * β + 2))⁻¹ ≤
        ∑ j : Fin n, (‖x - a j‖ ^ (2 * β + 2))⁻¹ :=
      Finset.single_le_sum (f := fun j : Fin n ↦ (‖x - a j‖ ^ (2 * β + 2))⁻¹)
        (fun j _ ↦ inv_nonneg.2 (Real.rpow_nonneg (norm_nonneg _) _)) (Finset.mem_univ i)
    linarith [mul_le_mul_of_nonneg_left hsum_single hC₁]
  · push Not at hex
    have hge_all : ∀ j : Fin n, r₀ ≤ ‖x - a j‖ := fun j ↦ by
      have hnot := hex j
      rw [mem_ball, dist_eq_norm, not_lt] at hnot
      exact hnot
    have hprof_le : multipolarProfile a β x ^ 2 ≤ (r₀ ^ (-2 * β)) ^ n := by
      rw [multipolarProfile_sq_eq_prod]
      have hle : (∏ j : Fin n, ‖x - a j‖ ^ (-2 * β)) ≤ ∏ _j : Fin n, r₀ ^ (-2 * β) :=
        Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun j _ ↦
          Real.rpow_le_rpow_of_nonpos hr₀ (hge_all j) (by linarith)
      simpa using hle
    have hxk_inv : (‖x - a k‖ ^ 2)⁻¹ ≤ (r₀ ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hr₀) (pow_le_pow_left₀ hr₀.le (hge_all k) 2)
    have hle_C₂ : multipolarProfile a β x ^ 2 / ‖x - a k‖ ^ 2 ≤ C₂ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hprof_le hxk_inv (inv_nonneg.2 (sq_nonneg _)) (by positivity)
    have hsum_nn : 0 ≤ C₁ * ∑ i : Fin n, (‖x - a i‖ ^ (2 * β + 2))⁻¹ :=
      mul_nonneg hC₁ (Finset.sum_nonneg fun i _ ↦ inv_nonneg.2 (Real.rpow_nonneg (norm_nonneg _) _))
    linarith

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma integrableOn_finsetSum_opt {E' ι : Type*} [MeasurableSpace E'] {ν : Measure E'}
    {K : Set E'} (s : Finset ι) {f : ι → E' → ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) K ν) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) K ν := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integrableOn_zero
  | insert b s hb ih =>
      refine ((hf b (Finset.mem_insert_self b s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr_fun_ae
        (Eventually.of_forall fun x ↦ ?_)
      simp [Finset.sum_insert hb]

private lemma integrableOn_multipolarProfile_sq_div_norm_sub_sq_mul_mu {μ : E → ℝ}
    (h1 : HypothesisH1 μ) {n : ℕ} (a : Fin n → E) {K_μ : ℝ}
    (hK_gt : 2 - (Module.finrank ℝ E : ℝ) < K_μ) (hn : 2 ≤ n)
    (h4i : ∀ i : Fin n, LocallyIntegrable (fun x ↦ μ x /
      ‖x - a i‖ ^ (2 / (n : ℝ) * ((Module.finrank ℝ E : ℝ) + K_μ - 2) + 2)) volume)
    (hinj : Function.Injective a) {K : Set E} (hK : IsCompact K) (k : Fin n) :
    IntegrableOn (fun x ↦ multipolarProfile a (canaleBeta (Module.finrank ℝ E) n K_μ) x ^ 2 /
      ‖x - a k‖ ^ 2 * μ x) K volume := by
  have _ : Nontrivial E := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    exact absurd (hinj (Subsingleton.elim (a ⟨0, by omega⟩) (a ⟨1, by omega⟩)))
      (by simp [Fin.ext_iff])
  obtain ⟨hμ_meas, hμ_pos, hμ_sqrt, _⟩ := h1
  set β : ℝ := canaleBeta (Module.finrank ℝ E) n K_μ
  have hβ : 0 < β := by
    have hn_r : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnum : 0 < (Module.finrank ℝ E : ℝ) + K_μ - 2 := by linarith
    dsimp [β]; rw [canaleBeta_def]; positivity
  obtain ⟨C₁, C₂, hC₁, hC₂, hbd⟩ :=
    multipolarProfile_sq_div_norm_sub_sq_bound hn a hinj hβ hK.isBounded
  have hμ_loc : LocallyIntegrable μ volume :=
    locallyIntegrable_of_memW1pLoc_sqrt (hμ_pos.mono fun _ h ↦ h.le) hμ_sqrt
  have hdom_i : ∀ i : Fin n, IntegrableOn (fun x ↦ μ x / ‖x - a i‖ ^ (2 * β + 2)) K volume :=
    fun i ↦ by
      have hexp : 2 / (n : ℝ) * ((Module.finrank ℝ E : ℝ) + K_μ - 2) + 2 = 2 * β + 2 := by
        dsimp [β]; rw [canaleBeta_def]; ring
      simpa only [hexp] using (h4i i).integrableOn_isCompact hK
  have hdom : IntegrableOn
      (fun x ↦ C₁ * (∑ i : Fin n, μ x / ‖x - a i‖ ^ (2 * β + 2)) + C₂ * μ x) K volume := by
    refine ((integrableOn_finsetSum_opt Finset.univ fun i _ ↦ hdom_i i).const_mul C₁).add
      ((hμ_loc.integrableOn_isCompact hK).const_mul C₂)
  have hm : AEStronglyMeasurable
      (fun x ↦ multipolarProfile a β x ^ 2 / ‖x - a k‖ ^ 2 * μ x) (volume.restrict K) := by
    have mf : Measurable (multipolarProfile a β) := measurable_multipolarProfile a β
    have mn : Measurable (fun x : E ↦ (‖x - a k‖ ^ 2)⁻¹) :=
      ((continuous_id.sub continuous_const).norm.pow 2).measurable.inv
    exact (((mf.pow_const 2).aestronglyMeasurable.mul mn.aestronglyMeasurable).congr
      (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).mul
      hμ_meas.aestronglyMeasurable |>.restrict
  have hae_rng : ∀ᵐ x ∂(volume : Measure E), x ∉ Set.range a :=
    compl_mem_ae_iff.mpr ((Set.finite_range a).countable.measure_zero volume)
  refine hdom.mono' hm ?_
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet, ae_restrict_of_ae hae_rng,
    ae_restrict_of_ae hμ_pos] with x hxK hxr hxp
  rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) hxp.le)]
  have hbdx := mul_le_mul_of_nonneg_right (hbd k hxK hxr) hxp.le
  refine hbdx.trans_eq ?_
  rw [add_mul, mul_assoc, Finset.sum_mul]
  congr 1; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_eq_mul_inv, mul_comm (‖x - a i‖ ^ (2 * β + 2))⁻¹]

private lemma integrableOn_multipolarProfile_sq_mul_mu {μ : E → ℝ} (h1 : HypothesisH1 μ)
    {n : ℕ} (a : Fin n → E) {K_μ : ℝ} (hK_gt : 2 - (Module.finrank ℝ E : ℝ) < K_μ)
    (hn : 2 ≤ n)
    (h4i : ∀ i : Fin n, LocallyIntegrable (fun x ↦ μ x /
      ‖x - a i‖ ^ (2 / (n : ℝ) * ((Module.finrank ℝ E : ℝ) + K_μ - 2) + 2)) volume)
    (hinj : Function.Injective a) {K : Set E} (hK : IsCompact K) :
    IntegrableOn (fun x ↦ multipolarProfile a (canaleBeta (Module.finrank ℝ E) n K_μ) x ^ 2 * μ x)
      K volume := by
  let i0 : Fin n := ⟨0, by omega⟩
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball (0 : E)
  set M : ℝ := max R 0 + ‖a i0‖
  have hint := integrableOn_multipolarProfile_sq_div_norm_sub_sq_mul_mu h1 a hK_gt hn h4i hinj hK i0
  have hm : AEStronglyMeasurable (fun x ↦
      multipolarProfile a (canaleBeta (Module.finrank ℝ E) n K_μ) x ^ 2 * μ x)
      (volume.restrict K) :=
    ((measurable_multipolarProfile a _).pow_const 2).aestronglyMeasurable.mul
      h1.1.aestronglyMeasurable |>.restrict
  have _ : Nontrivial E := by
    by_contra hnt; rw [not_nontrivial_iff_subsingleton] at hnt
    exact absurd (hinj (Subsingleton.elim (a ⟨0, by omega⟩) (a ⟨1, by omega⟩)))
      (by simp [Fin.ext_iff])
  have hae0 : ∀ᵐ x ∂(volume : Measure E), x ≠ a i0 := by
    rw [ae_iff]; simp [measure_singleton]
  refine (hint.const_mul (M ^ 2)).mono' hm ?_
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet, ae_restrict_of_ae hae0,
    ae_restrict_of_ae h1.2.1] with x hxK hne hxp
  have hleM : ‖x - a i0‖ ≤ M := by
    have hxR : ‖x‖ < max R 0 := (mem_ball_zero_iff.mp (hKR hxK)).trans_le (le_max_left _ _)
    calc ‖x - a i0‖ ≤ ‖x‖ + ‖a i0‖ := norm_sub_le _ _
      _ ≤ M := by dsimp [M]; linarith
  have hpos0 : 0 < ‖x - a i0‖ := norm_sub_pos_iff.2 hne
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hxp.le)]
  have hsq : ‖x - a i0‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hleM 2
  calc multipolarProfile a (canaleBeta (Module.finrank ℝ E) n K_μ) x ^ 2 * μ x
      = ‖x - a i0‖ ^ 2 * (multipolarProfile a (canaleBeta (Module.finrank ℝ E) n K_μ) x ^ 2 /
          ‖x - a i0‖ ^ 2 * μ x) := by field_simp [hpos0.ne']
    _ ≤ M ^ 2 * (multipolarProfile a (canaleBeta (Module.finrank ℝ E) n K_μ) x ^ 2 /
          ‖x - a i0‖ ^ 2 * μ x) := mul_le_mul_of_nonneg_right hsq (by positivity)

private lemma integrableOn_norm_smul_multipolarLogGrad_sq_mul_mu {μ : E → ℝ} (h1 : HypothesisH1 μ)
    {n : ℕ} (a : Fin n → E) {K_μ : ℝ} (hK_gt : 2 - (Module.finrank ℝ E : ℝ) < K_μ)
    (hn : 2 ≤ n)
    (h4i : ∀ i : Fin n, LocallyIntegrable (fun x ↦ μ x /
      ‖x - a i‖ ^ (2 / (n : ℝ) * ((Module.finrank ℝ E : ℝ) + K_μ - 2) + 2)) volume)
    (hinj : Function.Injective a) {K : Set E} (hK : IsCompact K) :
    IntegrableOn (fun x ↦
      ‖multipolarProfile a (canaleBeta (Module.finrank ℝ E) n K_μ) x •
        multipolarLogGrad a (canaleBeta (Module.finrank ℝ E) n K_μ) x‖ ^ 2 * μ x)
      K volume := by
  set β : ℝ := canaleBeta (Module.finrank ℝ E) n K_μ
  have hterm : ∀ k : Fin n, IntegrableOn
      (fun x ↦ (n : ℝ) * β ^ 2 * (multipolarProfile a β x ^ 2 / ‖x - a k‖ ^ 2 * μ x))
      K volume :=
    fun k ↦ (integrableOn_multipolarProfile_sq_div_norm_sub_sq_mul_mu
      h1 a hK_gt hn h4i hinj hK k).const_mul _
  have hdom := integrableOn_finsetSum_opt Finset.univ fun k _ ↦ hterm k
  have hm : AEStronglyMeasurable
      (fun x ↦ ‖multipolarProfile a β x • multipolarLogGrad a β x‖ ^ 2 * μ x)
      (volume.restrict K) :=
    (((measurable_multipolarProfile a β).aestronglyMeasurable.smul
      (measurable_multipolarLogGrad a β).aestronglyMeasurable).norm.pow 2).mul
      h1.1.aestronglyMeasurable |>.restrict
  refine hdom.mono' hm ?_
  filter_upwards [ae_restrict_of_ae h1.2.1] with x hxp
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hxp.le)]
  have hg_le : ‖multipolarLogGrad a β x‖ ≤ ∑ k : Fin n, |β| / ‖x - a k‖ := by
    rw [multipolarLogGrad_def, norm_neg]
    refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, sq_abs]
    by_cases hxk : ‖x - a k‖ = 0
    · simp [hxk]
    · have hp : 0 < ‖x - a k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxk)
      calc |β| / ‖x - a k‖ ^ 2 * ‖x - a k‖ = |β| / ‖x - a k‖ := by field_simp [hp.ne']
        _ ≤ _ := le_rfl
  have hg2_le : ‖multipolarLogGrad a β x‖ ^ 2 ≤
      (n : ℝ) * β ^ 2 * ∑ k : Fin n, (‖x - a k‖ ^ 2)⁻¹ := by
    have h1' := pow_le_pow_left₀ (norm_nonneg _) hg_le 2
    have h2' : (∑ k : Fin n, |β| / ‖x - a k‖) ^ 2 ≤
        ((Finset.univ : Finset (Fin n)).card : ℝ) * ∑ k : Fin n, (|β| / ‖x - a k‖) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    refine h1'.trans (h2'.trans_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_pow, sq_abs, div_eq_mul_inv]; ring
  calc ‖multipolarProfile a β x • multipolarLogGrad a β x‖ ^ 2 * μ x
      = multipolarProfile a β x ^ 2 * ‖multipolarLogGrad a β x‖ ^ 2 * μ x := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    _ ≤ multipolarProfile a β x ^ 2 * ((n : ℝ) * β ^ 2 * ∑ k : Fin n, (‖x - a k‖ ^ 2)⁻¹) * μ x :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hg2_le (sq_nonneg _)) hxp.le
    _ = ∑ k : Fin n, (n : ℝ) * β ^ 2 * (multipolarProfile a β x ^ 2 / ‖x - a k‖ ^ 2 * μ x) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [div_eq_mul_inv]; ring

private lemma integrableOn_of_integrableOn_sq_mul_mu {μ h : E → ℝ} {K : Set E}
    (hμ_pos : ∀ᵐ x ∂volume, 0 < μ x) (hμ_inv : LocallyIntegrable (fun x ↦ (μ x)⁻¹) volume)
    (hK : IsCompact K) (hm : AEStronglyMeasurable h (volume.restrict K))
    (hsq : IntegrableOn (fun x ↦ h x ^ 2 * μ x) K volume) : IntegrableOn h K volume := by
  have hdom : IntegrableOn (fun x ↦ 2⁻¹ * (h x ^ 2 * μ x + (μ x)⁻¹)) K volume :=
    (hsq.add (hμ_inv.integrableOn_isCompact hK)).const_mul 2⁻¹
  refine hdom.mono' hm ?_
  filter_upwards [ae_restrict_of_ae hμ_pos] with x hxp
  rw [Real.norm_eq_abs]
  have hprod : |h x| = √(h x ^ 2 * μ x) * √((μ x)⁻¹) := by
    rw [← Real.sqrt_mul (mul_nonneg (sq_nonneg _) hxp.le), mul_assoc, mul_inv_cancel₀ hxp.ne',
      mul_one, Real.sqrt_sq_eq_abs]
  rw [hprod]
  have ha := Real.sqrt_nonneg (h x ^ 2 * μ x)
  have hb := Real.sqrt_nonneg ((μ x)⁻¹)
  have ha2 : √(h x ^ 2 * μ x) ^ 2 = h x ^ 2 * μ x := Real.sq_sqrt (mul_nonneg (sq_nonneg _) hxp.le)
  have hb2 : √((μ x)⁻¹) ^ 2 = (μ x)⁻¹ := Real.sq_sqrt (inv_nonneg.2 hxp.le)
  nlinarith [sq_nonneg (√(h x ^ 2 * μ x) - √((μ x)⁻¹))]

private lemma hasWeakFDerivOn_top_multipolarProfile {μ : E → ℝ} (h1 : HypothesisH1 μ)
    {n : ℕ} (a : Fin n → E) {K_μ : ℝ} (hK_gt : 2 - (Module.finrank ℝ E : ℝ) < K_μ)
    (hn : 2 ≤ n)
    (h4i : ∀ i : Fin n, LocallyIntegrable (fun x ↦ μ x /
      ‖x - a i‖ ^ (2 / (n : ℝ) * ((Module.finrank ℝ E : ℝ) + K_μ - 2) + 2)) volume)
    (hinj : Function.Injective a) :
    HasWeakFDerivOn volume ⊤ (multipolarProfile a (canaleBeta (Module.finrank ℝ E) n K_μ))
      (fun x ↦ innerSL ℝ (multipolarProfile a (canaleBeta (Module.finrank ℝ E) n K_μ) x •
        multipolarLogGrad a (canaleBeta (Module.finrank ℝ E) n K_μ) x)) := by
  classical
  set β : ℝ := canaleBeta (Module.finrank ℝ E) n K_μ
  set s : Finset E := Finset.univ.image a
  have hloc_pole : ∀ x₀ ∈ s,
      LocallyIntegrable (fun x ↦ |multipolarProfile a β x| / ‖x - x₀‖) volume := by
    intro x₀ hx₀
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx₀
    rw [← isLocallyMemLpOn_one_top_iff, isLocallyMemLpOn_top_iff]
    intro K hK
    rw [memLp_one_iff_integrable]
    have hm : AEStronglyMeasurable (fun x ↦ |multipolarProfile a β x| / ‖x - a k‖)
        (volume.restrict K) :=
      ((continuous_abs.measurable.comp (measurable_multipolarProfile a β)).aestronglyMeasurable.mul
        ((continuous_id.sub continuous_const).norm.measurable.inv.aestronglyMeasurable)).congr
        (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm) |>.restrict
    have hsq : IntegrableOn (fun x ↦ (|multipolarProfile a β x| / ‖x - a k‖) ^ 2 * μ x)
        K volume :=
      (integrableOn_multipolarProfile_sq_div_norm_sub_sq_mul_mu
        h1 a hK_gt hn h4i hinj hK k).congr_fun_ae
        (Eventually.of_forall fun x ↦ by dsimp only; rw [div_pow, sq_abs])
    exact integrableOn_of_integrableOn_sq_mul_mu h1.2.1 h1.2.2.2 hK hm hsq
  have hloc_f : LocallyIntegrable (multipolarProfile a β) volume := by
    rw [← isLocallyMemLpOn_one_top_iff, isLocallyMemLpOn_top_iff]
    intro K hK
    rw [memLp_one_iff_integrable]
    exact integrableOn_of_integrableOn_sq_mul_mu h1.2.1 h1.2.2.2 hK
      (measurable_multipolarProfile a β).aestronglyMeasurable.restrict
      (integrableOn_multipolarProfile_sq_mul_mu h1 a hK_gt hn h4i hinj hK)
  have hloc_g : LocallyIntegrable
      (fun x ↦ multipolarProfile a β x • multipolarLogGrad a β x) volume := by
    rw [← isLocallyMemLpOn_one_top_iff, isLocallyMemLpOn_top_iff]
    intro K hK
    rw [memLp_one_iff_integrable]
    have hm : AEStronglyMeasurable
        (fun x ↦ multipolarProfile a β x • multipolarLogGrad a β x) (volume.restrict K) :=
      ((measurable_multipolarProfile a β).aestronglyMeasurable.smul
        (measurable_multipolarLogGrad a β).aestronglyMeasurable).restrict
    have hdom_norm : IntegrableOn
        (fun x ↦ ‖multipolarProfile a β x • multipolarLogGrad a β x‖) K volume :=
      integrableOn_of_integrableOn_sq_mul_mu h1.2.1 h1.2.2.2 hK hm.norm
        (integrableOn_norm_smul_multipolarLogGrad_sq_mul_mu h1 a hK_gt hn h4i hinj hK)
    exact hdom_norm.mono' hm (Eventually.of_forall fun _ ↦ le_rfl)
  refine hasWeakFDerivOn_top_of_hasFDerivAt_off_finset s (multipolarProfile a β)
    (fun x ↦ multipolarProfile a β x • multipolarLogGrad a β x) hloc_f hloc_g ?_ hloc_pole
  intro x hx
  have hxr : x ∉ Set.range a := by
    rintro ⟨i, rfl⟩
    exact hx (Finset.mem_coe.mpr (Finset.mem_image_of_mem a (Finset.mem_univ i)))
  exact hasFDerivAt_multipolarProfile a β hxr

/-- **Local weighted Sobolev regularity (`main.tex` L601–602):** Under `HypothesisH1 μ`,
`H_4)(i)` (`2 ≤ n` and local integrability of `μ / ‖x - a_i‖^{2(N + K_μ - 2)/n + 2}`),
`2 - finrank ℝ E < K_μ`, and distinct poles `Function.Injective a` (without the tail-decay
condition `H_4)(ii)`), the product profile
`f = multipolarProfile a (canaleBeta (Module.finrank ℝ E) n K_μ)` belongs to `MemWeightedH1 μ U` on
every bounded open set `U : Opens E` (`f ∈ H^1_{μ,loc}`). -/
theorem memWeightedH1_multipolarProfile {μ : E → ℝ} (h1 : HypothesisH1 μ) {n : ℕ}
    (a : Fin n → E) {K_μ : ℝ} (hK_gt : 2 - (Module.finrank ℝ E : ℝ) < K_μ)
    (hn : 2 ≤ n)
    (h4i : ∀ i : Fin n, LocallyIntegrable (fun x ↦ μ x /
      ‖x - a i‖ ^ (2 / (n : ℝ) * ((Module.finrank ℝ E : ℝ) + K_μ - 2) + 2)) volume)
    (hinj : Function.Injective a) {U : Opens E}
    (hU : Bornology.IsBounded (U : Set E)) :
    MemWeightedH1 μ U (multipolarProfile a (canaleBeta (Module.finrank ℝ E) n K_μ)) := by
  set β : ℝ := canaleBeta (Module.finrank ℝ E) n K_μ
  set K : Set E := closure (U : Set E)
  have hKc : IsCompact K := hU.isCompact_closure
  have hμ_nn : ∀ᵐ x ∂volume, 0 ≤ μ x := h1.2.1.mono fun _ h ↦ h.le
  have hf_lp_K : MemLp (multipolarProfile a β) 2 ((weightedLebesgue μ).restrict K) := by
    have hf_am : AEStronglyMeasurable (multipolarProfile a β)
        ((weightedLebesgue μ).restrict K) := by
      rw [weightedLebesgue_def]
      exact ((measurable_multipolarProfile a β).aestronglyMeasurable.mono_ac
        (withDensity_absolutelyContinuous _ _)).restrict
    refine (memLp_two_iff_integrable_sq_norm hf_am).mpr ?_
    rw [weightedLebesgue_def, restrict_withDensity' K,
      integrable_withDensity_iff_integrable_smul₀' h1.1.ennreal_ofReal.restrict
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (integrableOn_multipolarProfile_sq_mul_mu h1 a hK_gt hn h4i hinj hKc).congr_fun_ae ?_
    filter_upwards [ae_restrict_of_ae hμ_nn] with x hnn
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_comm]
  have hg_lp_K : MemLp (fun x ↦ multipolarProfile a β x • multipolarLogGrad a β x) 2
      ((weightedLebesgue μ).restrict K) := by
    have hm : AEStronglyMeasurable
        (fun x ↦ multipolarProfile a β x • multipolarLogGrad a β x)
        ((weightedLebesgue μ).restrict K) := by
      rw [weightedLebesgue_def]
      exact (((measurable_multipolarProfile a β).aestronglyMeasurable.smul
        (measurable_multipolarLogGrad a β).aestronglyMeasurable).mono_ac
        (withDensity_absolutelyContinuous _ _)).restrict
    refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
    rw [weightedLebesgue_def, restrict_withDensity' K,
      integrable_withDensity_iff_integrable_smul₀' h1.1.ennreal_ofReal.restrict
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (integrableOn_norm_smul_multipolarLogGrad_sq_mul_mu h1 a hK_gt hn h4i hinj
      hKc).congr_fun_ae ?_
    filter_upwards [ae_restrict_of_ae hμ_nn] with x hnn
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, mul_comm]
  have hUK : (U : Set E) ⊆ K := subset_closure
  rw [memWeightedH1_def]
  refine ⟨hf_lp_K.mono_measure (Measure.restrict_mono hUK le_rfl),
    fun x ↦ multipolarProfile a β x • multipolarLogGrad a β x,
    hg_lp_K.mono_measure (Measure.restrict_mono hUK le_rfl),
    (hasWeakFDerivOn_top_multipolarProfile h1 a hK_gt hn h4i hinj).mono le_top⟩

end LocalProfileRegularity

/-! ### Optimality sequence (`\label{lim fie}`) and Theorem 3.1 (`\label{Thm optimality}`) -/

section OptimalityTheorem

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma weightedH1_cutoff_mul_profile {μ : E → ℝ} (h1 : HypothesisH1 μ) {n : ℕ}
    (a : Fin n → E) {K_μ : ℝ} (hK_gt : 2 - (Module.finrank ℝ E : ℝ) < K_μ)
    (h4 : HypothesisH4 μ a K_μ) (hinj : Function.Injective a) {θ : E → ℝ}
    (hθ_sm : ContDiff ℝ ∞ θ) (hθ_cpt : HasCompactSupport θ) :
    ∃ φ : WeightedH1 μ (⊤ : Opens E),
      (⇑(WeightedH1.value φ) =ᵐ[weightedLebesgue μ]
        fun x ↦ θ x * multipolarProfile a (canaleBeta (Module.finrank ℝ E) n K_μ) x) ∧
      (⇑(WeightedH1.gradient φ) =ᵐ[weightedLebesgue μ]
        fun x ↦ θ x • (multipolarProfile a (canaleBeta (Module.finrank ℝ E) n K_μ) x •
          multipolarLogGrad a (canaleBeta (Module.finrank ℝ E) n K_μ) x) +
          multipolarProfile a (canaleBeta (Module.finrank ℝ E) n K_μ) x • ∇ θ x) := by
  set β : ℝ := canaleBeta (Module.finrank ℝ E) n K_μ
  set K : Set E := tsupport θ
  have hKc : IsCompact K := hθ_cpt
  have hμ_nn : ∀ᵐ x ∂volume, 0 ≤ μ x := h1.2.1.mono fun _ h ↦ h.le
  obtain ⟨Mθ, hMθ⟩ := hθ_cpt.exists_bound_of_continuousOn hθ_sm.continuous.continuousOn
  have hθ_bd : ∀ x, |θ x| ≤ max Mθ 0 := fun x ↦ by
    by_cases hx : x ∈ K
    · exact (hMθ x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_right _ _
  have hgθ_c : Continuous (∇ θ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((hθ_sm.of_le (by simp)).continuous_fderiv one_ne_zero)
  obtain ⟨Mg, hMg⟩ := (hθ_cpt.fderiv ℝ).exists_bound_of_continuousOn hgθ_c.continuousOn
  have hgθ_bd : ∀ x, ‖∇ θ x‖ ≤ max Mg 0 := fun x ↦ by
    by_cases hx : x ∈ tsupport (fderiv ℝ θ)
    · exact (hMg x hx).trans (le_max_left _ _)
    · rw [_root_.gradient, image_eq_zero_of_notMem_tsupport hx, map_zero, norm_zero]
      exact le_max_right _ _
  have hgrad0 : ∀ x ∉ K, ∇ θ x = 0 := fun x hx ↦ by
    rw [_root_.gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]
  have hf_int : IntegrableOn (fun x ↦ multipolarProfile a β x ^ 2 * μ x) K volume :=
    integrableOn_multipolarProfile_sq_mul_mu h1 a hK_gt h4.1 h4.2.1 hinj hKc
  have hg_int : IntegrableOn
      (fun x ↦ ‖multipolarProfile a β x • multipolarLogGrad a β x‖ ^ 2 * μ x) K volume :=
    integrableOn_norm_smul_multipolarLogGrad_sq_mul_mu h1 a hK_gt h4.1 h4.2.1 hinj hKc
  have hmem_v : MemLp (fun x ↦ θ x * multipolarProfile a β x) 2
      ((weightedLebesgue μ).restrict (⊤ : Opens E)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    have hm : AEStronglyMeasurable (fun x ↦ θ x * multipolarProfile a β x)
        (weightedLebesgue μ) := by
      rw [weightedLebesgue_def]
      exact (hθ_sm.continuous.aestronglyMeasurable.mul
        (measurable_multipolarProfile a β).aestronglyMeasurable).mono_ac
        (withDensity_absolutelyContinuous _ _)
    refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
    rw [integrable_weightedLebesgue_iff h1.1.aestronglyMeasurable hμ_nn]
    have hm_vol : AEStronglyMeasurable
        (fun x ↦ μ x • ‖θ x * multipolarProfile a β x‖ ^ 2) volume :=
      h1.1.aestronglyMeasurable.smul
        ((hθ_sm.continuous.aestronglyMeasurable.mul
          (measurable_multipolarProfile a β).aestronglyMeasurable).norm.pow 2)
    have hdom : Integrable
        (K.indicator (fun x ↦ max Mθ 0 ^ 2 * (multipolarProfile a β x ^ 2 * μ x))) volume :=
      IntegrableOn.integrable_indicator (hf_int.const_mul (max Mθ 0 ^ 2))
        hKc.isClosed.measurableSet
    refine hdom.mono' hm_vol ?_
    filter_upwards [hμ_nn] with x hxp
    rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg hxp (sq_nonneg _)), Real.norm_eq_abs,
      sq_abs, mul_pow]
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK]
      have hsq : θ x ^ 2 ≤ max Mθ 0 ^ 2 := by
        rw [← sq_abs (θ x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hθ_bd x) 2
      calc μ x * (θ x ^ 2 * multipolarProfile a β x ^ 2)
          = θ x ^ 2 * (multipolarProfile a β x ^ 2 * μ x) := by ring
        _ ≤ max Mθ 0 ^ 2 * (multipolarProfile a β x ^ 2 * μ x) :=
            mul_le_mul_of_nonneg_right hsq (mul_nonneg (sq_nonneg _) hxp)
    · rw [indicator_of_notMem hxK, image_eq_zero_of_notMem_tsupport hxK,
        zero_pow two_ne_zero, zero_mul, mul_zero]
  have hmem_g1 : MemLp (fun x ↦ θ x • (multipolarProfile a β x • multipolarLogGrad a β x)) 2
      ((weightedLebesgue μ).restrict (⊤ : Opens E)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    have hm : AEStronglyMeasurable
        (fun x ↦ θ x • (multipolarProfile a β x • multipolarLogGrad a β x))
        (weightedLebesgue μ) := by
      rw [weightedLebesgue_def]
      exact (hθ_sm.continuous.aestronglyMeasurable.smul
        ((measurable_multipolarProfile a β).aestronglyMeasurable.smul
          (measurable_multipolarLogGrad a β).aestronglyMeasurable)).mono_ac
        (withDensity_absolutelyContinuous _ _)
    refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
    rw [integrable_weightedLebesgue_iff h1.1.aestronglyMeasurable hμ_nn]
    have hm_vol : AEStronglyMeasurable
        (fun x ↦ μ x • ‖θ x • (multipolarProfile a β x • multipolarLogGrad a β x)‖ ^ 2) volume :=
      h1.1.aestronglyMeasurable.smul
        ((hθ_sm.continuous.aestronglyMeasurable.smul
          ((measurable_multipolarProfile a β).aestronglyMeasurable.smul
            (measurable_multipolarLogGrad a β).aestronglyMeasurable)).norm.pow 2)
    have hdom : Integrable (K.indicator (fun x ↦ max Mθ 0 ^ 2 *
        (‖multipolarProfile a β x • multipolarLogGrad a β x‖ ^ 2 * μ x))) volume :=
      IntegrableOn.integrable_indicator (hg_int.const_mul (max Mθ 0 ^ 2))
        hKc.isClosed.measurableSet
    refine hdom.mono' hm_vol ?_
    filter_upwards [hμ_nn] with x hxp
    rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg hxp (sq_nonneg _)), norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK]
      have hsq : θ x ^ 2 ≤ max Mθ 0 ^ 2 := by
        rw [← sq_abs (θ x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hθ_bd x) 2
      calc μ x * (θ x ^ 2 * ‖multipolarProfile a β x • multipolarLogGrad a β x‖ ^ 2)
          = θ x ^ 2 * (‖multipolarProfile a β x • multipolarLogGrad a β x‖ ^ 2 * μ x) := by ring
        _ ≤ max Mθ 0 ^ 2 *
              (‖multipolarProfile a β x • multipolarLogGrad a β x‖ ^ 2 * μ x) :=
            mul_le_mul_of_nonneg_right hsq (mul_nonneg (sq_nonneg _) hxp)
    · rw [indicator_of_notMem hxK, image_eq_zero_of_notMem_tsupport hxK,
        zero_pow two_ne_zero, zero_mul, mul_zero]
  have hmem_g2 : MemLp (fun x ↦ multipolarProfile a β x • ∇ θ x) 2
      ((weightedLebesgue μ).restrict (⊤ : Opens E)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    have hm : AEStronglyMeasurable (fun x ↦ multipolarProfile a β x • ∇ θ x)
        (weightedLebesgue μ) := by
      rw [weightedLebesgue_def]
      exact ((measurable_multipolarProfile a β).aestronglyMeasurable.smul
        hgθ_c.aestronglyMeasurable).mono_ac (withDensity_absolutelyContinuous _ _)
    refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
    rw [integrable_weightedLebesgue_iff h1.1.aestronglyMeasurable hμ_nn]
    have hm_vol : AEStronglyMeasurable
        (fun x ↦ μ x • ‖multipolarProfile a β x • ∇ θ x‖ ^ 2) volume :=
      h1.1.aestronglyMeasurable.smul
        (((measurable_multipolarProfile a β).aestronglyMeasurable.smul
          hgθ_c.aestronglyMeasurable).norm.pow 2)
    have hdom : Integrable
        (K.indicator (fun x ↦ max Mg 0 ^ 2 * (multipolarProfile a β x ^ 2 * μ x))) volume :=
      IntegrableOn.integrable_indicator (hf_int.const_mul (max Mg 0 ^ 2))
        hKc.isClosed.measurableSet
    refine hdom.mono' hm_vol ?_
    filter_upwards [hμ_nn] with x hxp
    rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg hxp (sq_nonneg _)), norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK]
      have hsq : ‖∇ θ x‖ ^ 2 ≤ max Mg 0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hgθ_bd x) 2
      calc μ x * (multipolarProfile a β x ^ 2 * ‖∇ θ x‖ ^ 2)
          = ‖∇ θ x‖ ^ 2 * (multipolarProfile a β x ^ 2 * μ x) := by ring
        _ ≤ max Mg 0 ^ 2 * (multipolarProfile a β x ^ 2 * μ x) :=
            mul_le_mul_of_nonneg_right hsq (mul_nonneg (sq_nonneg _) hxp)
    · rw [indicator_of_notMem hxK, hgrad0 x hxK, norm_zero, zero_pow two_ne_zero, mul_zero,
        mul_zero]
  have hmem_g : MemLp (fun x ↦ θ x • (multipolarProfile a β x • multipolarLogGrad a β x) +
      multipolarProfile a β x • ∇ θ x) 2 ((weightedLebesgue μ).restrict (⊤ : Opens E)) :=
    hmem_g1.add hmem_g2
  have hweak := (hasWeakFDerivOn_top_multipolarProfile h1 a hK_gt h4.1 h4.2.1
    hinj).contDiff_smul_gradient hθ_sm
  refine ⟨WeightedH1.mkOfMemLp (fun x ↦ θ x * multipolarProfile a β x)
      (fun x ↦ θ x • (multipolarProfile a β x • multipolarLogGrad a β x) +
        multipolarProfile a β x • ∇ θ x)
      hmem_v hmem_g (by simpa only [smul_eq_mul] using hweak), ?_, ?_⟩
  · simpa only [Opens.coe_top, Measure.restrict_univ] using
      WeightedH1.value_mkOfMemLp_ae (w := μ) (Ω := (⊤ : Opens E)) _ _ hmem_v hmem_g _
  · simpa only [Opens.coe_top, Measure.restrict_univ] using
      WeightedH1.gradient_mkOfMemLp_ae (w := μ) (Ω := (⊤ : Opens E)) _ _ hmem_v hmem_g _

private lemma abs_max_min_le_abs_local {a b t : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    |max a (min b t)| ≤ |t| := abs_le.mpr
  ⟨le_max_of_le_right (le_min ((neg_nonpos.mpr (abs_nonneg t)).trans hb) (neg_abs_le t)),
    max_le (ha.trans (abs_nonneg t)) ((min_le_right b t).trans (le_abs_self t))⟩

private lemma aestronglyMeasurable_weightedMultipolarDrift_opt {μ : E → ℝ}
    (hμ_meas : AEMeasurable μ volume) (hμ_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x)))
    {n : ℕ} (a : Fin n → E) (β K_μ : ℝ) :
    AEStronglyMeasurable (weightedMultipolarDrift μ a β K_μ) volume := by
  have heq : weightedMultipolarDrift μ a β K_μ = fun x ↦ -∑ i : Fin n, (β / ‖x - a i‖ ^ 2) *
      (2 * ⟪x - a i, locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x⟫_ℝ / √(μ x) - K_μ) :=
    funext (weightedMultipolarDrift_def μ a β K_μ)
  rw [heq]
  have hg_meas : AEStronglyMeasurable (locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y))) volume :=
    (hμ_sqrt.locallyIntegrableOn_locWeakGrad one_le_two).aestronglyMeasurable.mono_measure (by simp)
  have hσ_inv : AEStronglyMeasurable (fun x ↦ (√(μ x))⁻¹) volume :=
    hμ_meas.sqrt.inv.aestronglyMeasurable
  refine AEStronglyMeasurable.neg ?_
  have hterm : ∀ i : Fin n, AEStronglyMeasurable (fun x ↦ (β / ‖x - a i‖ ^ 2) *
      (2 * ⟪x - a i, locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x⟫_ℝ / √(μ x) - K_μ)) volume :=
    fun i ↦ ((measurable_const.div
      ((continuous_id.sub continuous_const).norm.pow 2).measurable).aestronglyMeasurable).mul
      ((((aestronglyMeasurable_const.mul
        ((continuous_id.sub continuous_const).measurable.aestronglyMeasurable.inner
          hg_meas)).mul hσ_inv).congr
        (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).sub aestronglyMeasurable_const)
  classical
  have hsum : ∀ s : Finset (Fin n), AEStronglyMeasurable (fun x ↦ ∑ i ∈ s, (β / ‖x - a i‖ ^ 2) *
      (2 * ⟪x - a i, locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x⟫_ℝ / √(μ x) - K_μ)) volume := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [aestronglyMeasurable_const]
    | insert b s hb ih =>
        refine ((hterm b).add ih).congr (Eventually.of_forall fun x ↦ ?_)
        simp [Finset.sum_insert hb]
  exact hsum Finset.univ

private lemma optimal_remainder_cutoff_profile (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ}
    (h1 : HypothesisH1 μ) {n : ℕ} (a : Fin n → E) {K_μ C_μ : ℝ}
    (h2 : HypothesisH2 μ a (canaleBeta (Module.finrank ℝ E) n K_μ) K_μ C_μ)
    (h4 : HypothesisH4 μ a K_μ) (hinj : Function.Injective a)
    {θ : E → ℝ} (hθ_sm : ContDiff ℝ ∞ θ) (hθ_cpt : HasCompactSupport θ) :
    ∃ φ : WeightedH1 μ (⊤ : Opens E),
      (⇑(WeightedH1.value φ) =ᵐ[weightedLebesgue μ]
        fun x ↦ θ x * multipolarProfile a (canaleBeta (Module.finrank ℝ E) n K_μ) x) ∧
      Integrable (fun x ↦ multipolarPotential a x * WeightedH1.value φ x ^ 2)
        (weightedLebesgue μ) ∧
      Integrable (fun x ↦ weightedMultipolarDrift μ a
        (canaleBeta (Module.finrank ℝ E) n K_μ) K_μ x * WeightedH1.value φ x ^ 2)
        (weightedLebesgue μ) ∧
      Integrable (fun x ↦ ‖multipolarProfile a (canaleBeta (Module.finrank ℝ E) n K_μ) x •
        ∇ θ x‖ ^ 2) (weightedLebesgue μ) ∧
      (∫ x, ‖WeightedH1.gradient φ x‖ ^ 2 ∂weightedLebesgue μ) +
        (∫ x, weightedMultipolarDrift μ a (canaleBeta (Module.finrank ℝ E) n K_μ) K_μ x *
          WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ) -
        canaleConstant (Module.finrank ℝ E) n K_μ *
          (∫ x, multipolarPotential a x * WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ) =
        ∫ x, ‖multipolarProfile a (canaleBeta (Module.finrank ℝ E) n K_μ) x • ∇ θ x‖ ^ 2
          ∂weightedLebesgue μ := by
  have h1' : HypothesisH1 μ := h1
  obtain ⟨hμ_meas, hμ_pos, hμ_sqrt, _⟩ := h1'
  have hμ_nn : ∀ᵐ x ∂volume, 0 ≤ μ x := hμ_pos.mono fun _ h ↦ h.le
  set β : ℝ := canaleBeta (Module.finrank ℝ E) n K_μ
  set c : ℝ := canaleConstant (Module.finrank ℝ E) n K_μ
  set W : E → ℝ := weightedMultipolarDrift μ a β K_μ
  obtain ⟨φ, hφ_val, hφ_grad⟩ :=
    weightedH1_cutoff_mul_profile h1 a h2.1 h4 hinj hθ_sm hθ_cpt
  obtain ⟨hV_int, hW_int, _, _⟩ := weightedMultipolarHardy hdim h1 a h2 φ
  have hrem_int : Integrable (fun x ↦ ‖multipolarProfile a β x • ∇ θ x‖ ^ 2)
      (weightedLebesgue μ) := by
    have hgθ_c : Continuous (∇ θ) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp
        ((hθ_sm.of_le (by simp)).continuous_fderiv one_ne_zero)
    obtain ⟨Mg, hMg⟩ := (hθ_cpt.fderiv ℝ).exists_bound_of_continuousOn hgθ_c.continuousOn
    have hgθ_bd : ∀ x, ‖∇ θ x‖ ≤ max Mg 0 := fun x ↦ by
      by_cases hx : x ∈ tsupport (fderiv ℝ θ)
      · exact (hMg x hx).trans (le_max_left _ _)
      · rw [_root_.gradient, image_eq_zero_of_notMem_tsupport hx, map_zero, norm_zero]
        exact le_max_right _ _
    have hgrad0 : ∀ x ∉ tsupport θ, ∇ θ x = 0 := fun x hx ↦ by
      rw [_root_.gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]
    rw [integrable_weightedLebesgue_iff h1.1.aestronglyMeasurable hμ_nn]
    have hm_vol : AEStronglyMeasurable
        (fun x ↦ μ x • ‖multipolarProfile a β x • ∇ θ x‖ ^ 2) volume :=
      h1.1.aestronglyMeasurable.smul
        (((measurable_multipolarProfile a β).aestronglyMeasurable.smul
          hgθ_c.aestronglyMeasurable).norm.pow 2)
    have hf_int : IntegrableOn (fun x ↦ multipolarProfile a β x ^ 2 * μ x)
        (tsupport θ) volume :=
      integrableOn_multipolarProfile_sq_mul_mu h1 a h2.1 h4.1 h4.2.1 hinj hθ_cpt
    have hdom : Integrable ((tsupport θ).indicator
        (fun x ↦ max Mg 0 ^ 2 * (multipolarProfile a β x ^ 2 * μ x))) volume :=
      IntegrableOn.integrable_indicator (hf_int.const_mul (max Mg 0 ^ 2))
        hθ_cpt.isClosed.measurableSet
    refine hdom.mono' hm_vol ?_
    filter_upwards [hμ_nn] with x hxp
    rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg hxp (sq_nonneg _)), norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    by_cases hxK : x ∈ tsupport θ
    · rw [indicator_of_mem hxK]
      have hsq : ‖∇ θ x‖ ^ 2 ≤ max Mg 0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hgθ_bd x) 2
      calc μ x * (multipolarProfile a β x ^ 2 * ‖∇ θ x‖ ^ 2)
          = ‖∇ θ x‖ ^ 2 * (multipolarProfile a β x ^ 2 * μ x) := by ring
        _ ≤ max Mg 0 ^ 2 * (multipolarProfile a β x ^ 2 * μ x) :=
            mul_le_mul_of_nonneg_right hsq (mul_nonneg (sq_nonneg _) hxp)
    · rw [indicator_of_notMem hxK, hgrad0 x hxK, norm_zero, zero_pow two_ne_zero, mul_zero,
        mul_zero]
  have hdiff_ae : (fun x ↦ WeightedH1.gradient φ x -
        WeightedH1.value φ x • multipolarLogGrad a β x) =ᵐ[weightedLebesgue μ]
      fun x ↦ multipolarProfile a β x • ∇ θ x := by
    filter_upwards [hφ_val, hφ_grad] with x hv hg
    rw [hv, hg]
    simp only [smul_smul]; abel
  have hGφ_mem : MemLp (fun x ↦ WeightedH1.value φ x • multipolarLogGrad a β x) 2
      (weightedLebesgue μ) := by
    have hgrad_lp : MemLp (WeightedH1.gradient φ) 2 (weightedLebesgue μ) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (WeightedH1.gradient φ)
    have hrem_lp : MemLp (fun x ↦ multipolarProfile a β x • ∇ θ x) 2 (weightedLebesgue μ) := by
      refine (memLp_two_iff_integrable_sq_norm ?_).mpr hrem_int
      have hgθ_c : Continuous (∇ θ) :=
        (InnerProductSpace.toDual ℝ E).symm.continuous.comp
          ((hθ_sm.of_le (by simp)).continuous_fderiv one_ne_zero)
      rw [weightedLebesgue_def]
      exact ((measurable_multipolarProfile a β).aestronglyMeasurable.smul
        hgθ_c.aestronglyMeasurable).mono_ac (withDensity_absolutelyContinuous _ _)
    refine (hgrad_lp.sub hrem_lp).ae_eq ?_
    filter_upwards [hdiff_ae] with x hx
    rw [Pi.sub_apply, ← hx]
    abel
  let ψ : ℕ → WeightedH1 μ (⊤ : Opens E) := fun M ↦
    WeightedH1.clamp hμ_meas hμ_pos (neg_nonpos.mpr (Nat.cast_nonneg M)) (Nat.cast_nonneg M) φ
  have hψ_val_w : ∀ M, ⇑(WeightedH1.value (ψ M)) =ᵐ[weightedLebesgue μ]
      fun x ↦ max (-(M : ℝ)) (min (M : ℝ) (WeightedH1.value φ x)) := fun M ↦ by
    simpa only [ψ, Opens.coe_top, Measure.restrict_univ] using
      WeightedH1.value_clamp_ae hμ_meas hμ_pos (neg_nonpos.mpr (Nat.cast_nonneg M))
        (Nat.cast_nonneg M) φ
  have hψ_grad_w : ∀ M, ⇑(WeightedH1.gradient (ψ M)) =ᵐ[weightedLebesgue μ]
      {x | -(M : ℝ) < WeightedH1.value φ x ∧ WeightedH1.value φ x < (M : ℝ)}.indicator
        (WeightedH1.gradient φ) := fun M ↦ by
    simpa only [ψ, Opens.coe_top, Measure.restrict_univ] using
      WeightedH1.gradient_clamp_ae hμ_meas hμ_pos (neg_nonpos.mpr (Nat.cast_nonneg M))
        (Nat.cast_nonneg M) φ
  have hψ_bdd : ∀ M, ∀ᵐ x ∂volume, |WeightedH1.value (ψ M) x| ≤ (M : ℝ) := fun M ↦ by
    filter_upwards [WeightedH1.value_clamp_ae_volume hμ_meas hμ_pos
      (neg_nonpos.mpr (Nat.cast_nonneg M)) (Nat.cast_nonneg M) φ] with x hx
    rw [hx, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩
  have hψ_supp : ∀ M, ∀ᵐ x ∂volume, x ∉ tsupport θ → WeightedH1.value (ψ M) x = 0 := fun M ↦ by
    filter_upwards [WeightedH1.value_clamp_ae_volume hμ_meas hμ_pos
      (neg_nonpos.mpr (Nat.cast_nonneg M)) (Nat.cast_nonneg M) φ,
      (ae_weightedLebesgue_iff hμ_meas hμ_pos).mp hφ_val] with x hx hfv hxt
    rw [hx, hfv, image_eq_zero_of_notMem_tsupport hxt, zero_mul,
      min_eq_right (Nat.cast_nonneg M), max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg M))]
  have hrem_M : ∀ M : ℕ,
      (∫ x, ‖WeightedH1.gradient (ψ M) x‖ ^ 2 ∂weightedLebesgue μ) +
        (∫ x, W x * WeightedH1.value (ψ M) x ^ 2 ∂weightedLebesgue μ) -
        c * (∫ x, multipolarPotential a x * WeightedH1.value (ψ M) x ^ 2 ∂weightedLebesgue μ) =
      ∫ x, ‖WeightedH1.gradient (ψ M) x -
        WeightedH1.value (ψ M) x • multipolarLogGrad a β x‖ ^ 2 ∂weightedLebesgue μ := fun M ↦ by
    have h := integral_norm_gradient_sq_eq_optimal_multipolar_remainder hdim hμ_meas hμ_pos hμ_sqrt
      (ψ M) (hψ_bdd M) hθ_cpt (hψ_supp M) a K_μ
    dsimp [c, β, W] at h ⊢; linarith
  have htend_clamp : Tendsto ψ atTop (𝓝 φ) :=
    WeightedH1.tendsto_clamp_nat_atTop hμ_meas hμ_pos φ
  have hlim_grad : Tendsto
      (fun M ↦ ∫ x, ‖WeightedH1.gradient (ψ M) x‖ ^ 2 ∂weightedLebesgue μ) atTop
      (𝓝 (∫ x, ‖WeightedH1.gradient φ x‖ ^ 2 ∂weightedLebesgue μ)) := by
    have heq : ∀ u : WeightedH1 μ (⊤ : Opens E),
        (∫ x, ‖WeightedH1.gradient u x‖ ^ 2 ∂weightedLebesgue μ) = ‖WeightedH1.gradient u‖ ^ 2 :=
      fun u ↦ by
        have h0 : (∫ x, ‖WeightedH1.gradient u x‖ ^ 2 ∂weightedLebesgue μ) =
            ∫ x, ‖WeightedH1.gradient u x‖ ^ 2 ∂(weightedLebesgue μ).restrict (⊤ : Opens E) := by
          simp only [Opens.coe_top, Measure.restrict_univ]
        rw [h0, Lp.integral_norm_sq_eq_norm_sq]
    simp_rw [heq]
    exact (WeightedH1.tendsto_iff_value_gradient.mp htend_clamp).2.norm.pow 2
  have hval_lim_pt : ∀ t : ℝ,
      Tendsto (fun M : ℕ ↦ max (-(M : ℝ)) (min (M : ℝ) t)) atTop (𝓝 t) := fun t ↦
    tendsto_const_nhds.congr' <|
      (tendsto_natCast_atTop_atTop.eventually_gt_atTop |t|).mono fun M hM ↦ by
        have hlt := abs_lt.mp hM
        dsimp only
        rw [min_eq_right hlt.2.le, max_eq_right hlt.1.le]
  have hψ_ae_lim : ∀ᵐ x ∂weightedLebesgue μ,
      Tendsto (fun M : ℕ ↦ WeightedH1.value (ψ M) x) atTop (𝓝 (WeightedH1.value φ x)) := by
    filter_upwards [ae_all_iff.mpr hψ_val_w] with x hx
    exact (hval_lim_pt (WeightedH1.value φ x)).congr fun M ↦ (hx M).symm
  have hψ_ae_abs : ∀ M : ℕ, ∀ᵐ x ∂weightedLebesgue μ,
      |WeightedH1.value (ψ M) x| ≤ |WeightedH1.value φ x| := fun M ↦
    (hψ_val_w M).mono fun x hx ↦ by
      rw [hx]; exact abs_max_min_le_abs_local (neg_nonpos.mpr (Nat.cast_nonneg M))
        (Nat.cast_nonneg M)
  have hψ_meas : ∀ M : ℕ, AEStronglyMeasurable (WeightedH1.value (ψ M)) (weightedLebesgue μ) :=
    fun M ↦ by simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.aestronglyMeasurable (WeightedH1.value (ψ M))
  have hW_meas : AEStronglyMeasurable W (weightedLebesgue μ) := by
    rw [weightedLebesgue_def]
    exact (aestronglyMeasurable_weightedMultipolarDrift_opt hμ_meas hμ_sqrt a β K_μ).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hlim_W : Tendsto
      (fun M ↦ ∫ x, W x * WeightedH1.value (ψ M) x ^ 2 ∂weightedLebesgue μ) atTop
      (𝓝 (∫ x, W x * WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ)) :=
    tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖W x * WeightedH1.value φ x ^ 2‖)
      (fun M ↦ hW_meas.mul ((hψ_meas M).pow 2)) hW_int.norm
      (fun M ↦ (hψ_ae_abs M).mono fun x hx ↦ by
        have hsq : WeightedH1.value (ψ M) x ^ 2 ≤ WeightedH1.value φ x ^ 2 := by
          rw [← sq_abs (WeightedH1.value (ψ M) x), ← sq_abs (WeightedH1.value φ x)]
          exact pow_le_pow_left₀ (abs_nonneg _) hx 2
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
        exact hsq)
      (hψ_ae_lim.mono fun x hx ↦ (hx.pow 2).const_mul (W x))
  have hlim_V : Tendsto
      (fun M ↦ ∫ x, multipolarPotential a x * WeightedH1.value (ψ M) x ^ 2 ∂weightedLebesgue μ)
      atTop (𝓝 (∫ x, multipolarPotential a x * WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ)) :=
    tendsto_integral_of_dominated_convergence
      (fun x ↦ multipolarPotential a x * WeightedH1.value φ x ^ 2)
      (fun M ↦ (measurable_multipolarPotential a).aestronglyMeasurable.mul ((hψ_meas M).pow 2))
      hV_int
      (fun M ↦ (hψ_ae_abs M).mono fun x hx ↦ by
        have hsq : WeightedH1.value (ψ M) x ^ 2 ≤ WeightedH1.value φ x ^ 2 := by
          rw [← sq_abs (WeightedH1.value (ψ M) x), ← sq_abs (WeightedH1.value φ x)]
          exact pow_le_pow_left₀ (abs_nonneg _) hx 2
        rw [Real.norm_of_nonneg (mul_nonneg (multipolarPotential_nonneg a x) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left hsq (multipolarPotential_nonneg a x))
      (hψ_ae_lim.mono fun x hx ↦ (hx.pow 2).const_mul (multipolarPotential a x))
  have hlim_rem : Tendsto (fun M ↦ ∫ x, ‖WeightedH1.gradient (ψ M) x -
        WeightedH1.value (ψ M) x • multipolarLogGrad a β x‖ ^ 2 ∂weightedLebesgue μ) atTop
      (𝓝 (∫ x, ‖WeightedH1.gradient φ x -
        WeightedH1.value φ x • multipolarLogGrad a β x‖ ^ 2 ∂weightedLebesgue μ)) := by
    have hdom_int : Integrable (fun x ↦ 2 * ‖WeightedH1.gradient φ x‖ ^ 2 +
        2 * ‖WeightedH1.value φ x • multipolarLogGrad a β x‖ ^ 2) (weightedLebesgue μ) := by
      have hg_lp : MemLp (WeightedH1.gradient φ) 2 (weightedLebesgue μ) := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (WeightedH1.gradient φ)
      exact (hg_lp.norm.integrable_sq.const_mul 2).add (hGφ_mem.norm.integrable_sq.const_mul 2)
    have hgψ_meas : ∀ M : ℕ, AEStronglyMeasurable
        (fun x ↦ ‖WeightedH1.gradient (ψ M) x -
          WeightedH1.value (ψ M) x • multipolarLogGrad a β x‖ ^ 2) (weightedLebesgue μ) :=
      fun M ↦ by
        have hgm : AEStronglyMeasurable (WeightedH1.gradient (ψ M)) (weightedLebesgue μ) := by
          simpa only [Opens.coe_top, Measure.restrict_univ] using
            Lp.aestronglyMeasurable (WeightedH1.gradient (ψ M))
        have hGm : AEStronglyMeasurable (multipolarLogGrad a β) (weightedLebesgue μ) := by
          rw [weightedLebesgue_def]
          exact (measurable_multipolarLogGrad a β).aestronglyMeasurable.mono_ac
            (withDensity_absolutelyContinuous _ _)
        exact (hgm.sub ((hψ_meas M).smul hGm)).norm.pow 2
    have hgrad_ae_le : ∀ M : ℕ, ∀ᵐ x ∂weightedLebesgue μ,
        ‖WeightedH1.gradient (ψ M) x‖ ≤ ‖WeightedH1.gradient φ x‖ := fun M ↦
      (hψ_grad_w M).mono fun x hx ↦ by rw [hx]; exact norm_indicator_le_norm_self _ _
    have hsq_add : ∀ u v : E, ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := fun u v ↦ by
      have h1' := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2
      nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ 2 * ‖WeightedH1.gradient φ x‖ ^ 2 +
        2 * ‖WeightedH1.value φ x • multipolarLogGrad a β x‖ ^ 2)
      hgψ_meas hdom_int ?_ ?_
    · intro M
      filter_upwards [hgrad_ae_le M, hψ_ae_abs M] with x hgx hvx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hg2 : ‖WeightedH1.gradient (ψ M) x‖ ^ 2 ≤ ‖WeightedH1.gradient φ x‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hgx 2
      have hv2 : ‖WeightedH1.value (ψ M) x • multipolarLogGrad a β x‖ ^ 2 ≤
          ‖WeightedH1.value φ x • multipolarLogGrad a β x‖ ^ 2 := by
        simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hsq : WeightedH1.value (ψ M) x ^ 2 ≤ WeightedH1.value φ x ^ 2 := by
          rw [← sq_abs (WeightedH1.value (ψ M) x), ← sq_abs (WeightedH1.value φ x)]
          exact pow_le_pow_left₀ (abs_nonneg _) hvx 2
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      exact (hsq_add _ _).trans (by linarith)
    · filter_upwards [ae_all_iff.mpr hψ_val_w, ae_all_iff.mpr hψ_grad_w] with x hxv hxg
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |WeightedH1.value φ x|]
        with M hM
      have hlt := abs_lt.mp hM
      have hv_eq : WeightedH1.value (ψ M) x = WeightedH1.value φ x := by
        rw [hxv M, min_eq_right hlt.2.le, max_eq_right hlt.1.le]
      have hg_eq : WeightedH1.gradient (ψ M) x = WeightedH1.gradient φ x := by
        rw [hxg M, indicator_of_mem (show x ∈ {y | -(M : ℝ) < WeightedH1.value φ y ∧
          WeightedH1.value φ y < (M : ℝ)} from hlt)]
      rw [hv_eq, hg_eq]
  have hrem_eq := tendsto_nhds_unique ((hlim_grad.add hlim_W).sub (hlim_V.const_mul c))
    (hlim_rem.congr fun M ↦ (hrem_M M).symm)
  have hrhs_eq : (∫ x, ‖WeightedH1.gradient φ x -
        WeightedH1.value φ x • multipolarLogGrad a β x‖ ^ 2 ∂weightedLebesgue μ) =
      ∫ x, ‖multipolarProfile a β x • ∇ θ x‖ ^ 2 ∂weightedLebesgue μ :=
    integral_congr_ae (hdiff_ae.mono fun x hx ↦ congrArg (‖·‖ ^ 2) hx)
  exact ⟨φ, hφ_val, hV_int, hW_int, hrem_int, hrem_eq.trans hrhs_eq⟩

private lemma tendsto_rpow_nhdsGT_zero_of_pos {α : ℝ} (hα : 0 < α) :
    Tendsto (fun ε : ℝ ↦ ε ^ α) (𝓝[>] 0) (𝓝 0) := by
  have hc := (Real.continuousAt_rpow_const (0 : ℝ) α (Or.inr hα.le)).tendsto
  rw [Real.zero_rpow hα.ne'] at hc
  exact hc.mono_left nhdsWithin_le_nhds

/-- **Optimality sequence (`\label{lim fie}`, `main.tex` L616–683):** Under `3 ≤ finrank ℝ E`,
`HypothesisH1 μ`, `HypothesisH2 μ a (canaleBeta ...) K_μ C_μ`, `HypothesisH4 μ a K_μ`, and
distinct poles `Function.Injective a`, there exist `I₀ > 0` and a family `φ : ℝ → WeightedH1 μ ⊤`
such that for all `ε ∈ Ioc 0 1`, `V * φ(ε)² ∈ L¹(μ)`, `W * φ(ε)² ∈ L¹(μ)`,
`I₀ ≤ ∫ V φ(ε)² dμ`, and
`∫ ‖∇φ(ε)‖² dμ + ∫ W φ(ε)² dμ - c_{N,μ} ∫ V φ(ε)² dμ → 0` as `ε → 0⁺`. -/
theorem exists_optimality_test_sequence (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ}
    (h1 : HypothesisH1 μ) {n : ℕ} (a : Fin n → E) {K_μ C_μ : ℝ}
    (h2 : HypothesisH2 μ a (canaleBeta (Module.finrank ℝ E) n K_μ) K_μ C_μ)
    (h4 : HypothesisH4 μ a K_μ) (hinj : Function.Injective a) :
    ∃ (I₀ : ℝ) (φ : ℝ → WeightedH1 μ (⊤ : Opens E)), 0 < I₀ ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1,
        Integrable (fun x ↦ multipolarPotential a x * WeightedH1.value (φ ε) x ^ 2)
          (weightedLebesgue μ) ∧
        Integrable (fun x ↦ weightedMultipolarDrift μ a
          (canaleBeta (Module.finrank ℝ E) n K_μ) K_μ x * WeightedH1.value (φ ε) x ^ 2)
          (weightedLebesgue μ) ∧
        I₀ ≤ ∫ x, multipolarPotential a x * WeightedH1.value (φ ε) x ^ 2 ∂weightedLebesgue μ) ∧
      Tendsto (fun ε : ℝ ↦ (∫ x, ‖WeightedH1.gradient (φ ε) x‖ ^ 2 ∂weightedLebesgue μ) +
        (∫ x, weightedMultipolarDrift μ a (canaleBeta (Module.finrank ℝ E) n K_μ) K_μ x *
          WeightedH1.value (φ ε) x ^ 2 ∂weightedLebesgue μ) -
        canaleConstant (Module.finrank ℝ E) n K_μ *
          (∫ x, multipolarPotential a x * WeightedH1.value (φ ε) x ^ 2 ∂weightedLebesgue μ))
        (𝓝[>] 0) (𝓝 0) := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by decide) hdim)
  have h4' : HypothesisH4 μ a K_μ := h4
  obtain ⟨hn2, _, C_tail, γ, hγ_gt, hμ_tail⟩ := h4'
  set β : ℝ := canaleBeta (Module.finrank ℝ E) n K_μ
  have hβ : 0 < β := by
    have hn_r : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnum : 0 < (Module.finrank ℝ E : ℝ) + K_μ - 2 := by linarith [h2.1]
    dsimp [β]; rw [canaleBeta_def]; positivity
  set A_max : ℝ := (Finset.univ : Finset (Fin n)).sup'
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i ↦ ‖a i‖)
  set R : ℝ := 2 * A_max + 2
  have hA_nn : 0 ≤ A_max :=
    (norm_nonneg (a ⟨0, by omega⟩)).trans (Finset.le_sup' (fun i ↦ ‖a i‖) (Finset.mem_univ _))
  have hR_ge2 : 2 ≤ R := by dsimp [R]; linarith
  have hR_pos : 0 < R := by linarith
  have ha_lt_half : ∀ i : Fin n, ‖a i‖ < R / 2 := fun i ↦ by
    have hle : ‖a i‖ ≤ A_max := Finset.le_sup' (fun j ↦ ‖a j‖) (Finset.mem_univ i)
    dsimp [R]; linarith
  let b : ContDiffBump (0 : E) := ⟨R, 2 * R, hR_pos, by linarith⟩
  have hgc : Continuous (fderiv ℝ (b : E → ℝ)) :=
    (b.contDiff (n := 1)).continuous_fderiv one_ne_zero
  obtain ⟨Mb, hMb⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuousOn hgc.continuousOn
  set Cb : ℝ := max Mb 0
  have hCb : 0 ≤ Cb := le_max_right _ _
  have hb_fderiv_le : ∀ z : E, ‖fderiv ℝ (b : E → ℝ) z‖ ≤ Cb := fun z ↦ by
    by_cases hz : z ∈ tsupport (fderiv ℝ (b : E → ℝ))
    · exact (hMb z hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]; exact hCb
  let θ : ℝ → E → ℝ := fun ε x ↦ if ε ≤ 0 then 0 else (b : E → ℝ) (ε • x)
  have hθ_sm : ∀ {ε : ℝ}, 0 < ε → ContDiff ℝ ∞ (θ ε) := fun {ε} hε ↦ by
    have heq : θ ε = fun x ↦ (b : E → ℝ) (ε • x) := by ext x; simp [θ, not_le.mpr hε]
    rw [heq]
    exact b.contDiff.comp (contDiff_id.const_smul ε)
  have hθ_cpt : ∀ {ε : ℝ}, 0 < ε → HasCompactSupport (θ ε) := fun {ε} hε ↦ by
    refine .of_support_subset_isCompact (isCompact_closedBall (0 : E) (2 * R / ε)) fun x hx ↦ ?_
    by_contra hx_out
    rw [mem_closedBall, dist_zero_right, not_le] at hx_out
    have hdist : 2 * R ≤ dist (ε • x) 0 := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hε.le]
      exact (div_le_iff₀' hε).mp hx_out.le
    exact hx (by simp [θ, not_le.mpr hε, b.zero_of_le_dist hdist])
  have hθ_one : ∀ {ε : ℝ}, 0 < ε → ∀ {x : E}, ‖x‖ < R / ε → θ ε x = 1 :=
    fun {ε} hε {x} hx ↦ by
      have hmem : ε • x ∈ closedBall (0 : E) R := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hε.le]
        exact ((lt_div_iff₀' hε).mp hx).le
      simp [θ, not_le.mpr hε, b.one_of_mem_closedBall hmem]
  have hθ_grad_bd : ∀ {ε : ℝ}, 0 < ε → ∀ x : E, ‖∇ (θ ε) x‖ ≤ Cb * ε :=
    fun {ε} hε x ↦ by
      have hev : θ ε = fun y ↦ (b : E → ℝ) (ε • y) := by ext y; simp [θ, not_le.mpr hε]
      have hfd : HasFDerivAt (θ ε) ((fderiv ℝ (b : E → ℝ) (ε • x)).comp
          (ε • ContinuousLinearMap.id ℝ E)) x := by
        rw [hev]
        exact ((b.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt.comp x
          ((hasFDerivAt_id x).const_smul ε)
      rw [norm_gradient_eq_norm_fderiv, hfd.fderiv]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_mul (hb_fderiv_le _) ((ContinuousLinearMap.opNorm_smul_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le))
        (norm_nonneg _) hCb).trans_eq ?_
      rw [Real.norm_of_nonneg hε.le, mul_comm]
  have hθ_grad_zero : ∀ {ε : ℝ}, 0 < ε → ∀ x : E,
      (‖x‖ < R / ε ∨ 2 * R / ε < ‖x‖) → ∇ (θ ε) x = 0 := by
    intro ε hε x hx
    rcases hx with hlt | hgt
    · have hev : θ ε =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt))
          fun y hy ↦ hθ_one hε (mem_ball_zero_iff.mp hy)
      rw [_root_.gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
    · have hev : θ ε =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem
          ((isClosed_closedBall (x := (0 : E)) (ε := 2 * R / ε)).isOpen_compl.mem_nhds
            (by simpa [mem_closedBall, dist_zero_right] using hgt))
          fun y hy ↦ by
            rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hy
            have hdist : 2 * R ≤ dist (ε • y) 0 := by
              rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hε.le]
              exact (div_le_iff₀' hε).mp hy.le
            simp [θ, not_le.mpr hε, b.zero_of_le_dist hdist]
      rw [_root_.gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
  have hchoose : ∀ ε : ℝ, ∃ φ_ε : WeightedH1 μ (⊤ : Opens E),
      0 < ε →
        (⇑(WeightedH1.value φ_ε) =ᵐ[weightedLebesgue μ]
          fun x ↦ θ ε x * multipolarProfile a β x) ∧
        Integrable (fun x ↦ multipolarPotential a x * WeightedH1.value φ_ε x ^ 2)
          (weightedLebesgue μ) ∧
        Integrable (fun x ↦ weightedMultipolarDrift μ a β K_μ x * WeightedH1.value φ_ε x ^ 2)
          (weightedLebesgue μ) ∧
        Integrable (fun x ↦ ‖multipolarProfile a β x • ∇ (θ ε) x‖ ^ 2)
          (weightedLebesgue μ) ∧
        (∫ x, ‖WeightedH1.gradient φ_ε x‖ ^ 2 ∂weightedLebesgue μ) +
          (∫ x, weightedMultipolarDrift μ a β K_μ x * WeightedH1.value φ_ε x ^ 2
            ∂weightedLebesgue μ) -
          canaleConstant (Module.finrank ℝ E) n K_μ *
            (∫ x, multipolarPotential a x * WeightedH1.value φ_ε x ^ 2 ∂weightedLebesgue μ) =
          ∫ x, ‖multipolarProfile a β x • ∇ (θ ε) x‖ ^ 2 ∂weightedLebesgue μ := by
    intro ε
    by_cases hε : 0 < ε
    · obtain ⟨φ_ε, hv, hVi, hWi, hri, heq⟩ :=
        optimal_remainder_cutoff_profile hdim h1 a h2 h4 hinj (hθ_sm hε) (hθ_cpt hε)
      exact ⟨φ_ε, fun _ ↦ ⟨hv, hVi, hWi, hri, heq⟩⟩
    · exact ⟨0, fun hp ↦ absurd hp hε⟩
  choose φ hφ_spec using hchoose
  have h1_spec := hφ_spec 1 zero_lt_one
  set I₀ : ℝ := ∫ x in ball (0 : E) R,
    multipolarPotential a x * multipolarProfile a β x ^ 2 ∂weightedLebesgue μ
  have hI₀_int : IntegrableOn
      (fun x ↦ multipolarPotential a x * multipolarProfile a β x ^ 2)
      (ball (0 : E) R) (weightedLebesgue μ) := by
    refine h1_spec.2.1.integrableOn.congr_fun_ae ?_
    filter_upwards [ae_restrict_of_ae h1_spec.1, ae_restrict_mem measurableSet_ball] with x hv hx
    have hθ1 : θ 1 x = 1 := hθ_one zero_lt_one (by simpa using mem_ball_zero_iff.mp hx)
    rw [hv, hθ1, one_mul]
  have hI₀_pos : 0 < I₀ := by
    have hnn : 0 ≤ᵐ[(weightedLebesgue μ).restrict (ball (0 : E) R)]
        fun x ↦ multipolarPotential a x * multipolarProfile a β x ^ 2 :=
      Eventually.of_forall fun x ↦ mul_nonneg (multipolarPotential_nonneg a x) (sq_nonneg _)
    have hI₀_nn : 0 ≤ I₀ := setIntegral_nonneg_of_ae_restrict hnn
    refine lt_of_le_of_ne hI₀_nn fun hzero ↦ ?_
    have hae_zero : (fun x ↦ multipolarPotential a x * multipolarProfile a β x ^ 2)
        =ᵐ[(weightedLebesgue μ).restrict (ball (0 : E) R)] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae hnn hI₀_int).mp hzero.symm
    have hvol_zero : (fun x ↦ multipolarPotential a x * multipolarProfile a β x ^ 2)
        =ᵐ[volume.restrict (ball (0 : E) R)] 0 :=
      (ae_restrict_weightedLebesgue_iff h1.1 (ae_restrict_of_ae h1.2.1)).mp hae_zero
    have hae_rng : ∀ᵐ x ∂(volume : Measure E), x ∉ Set.range a :=
      compl_mem_ae_iff.mpr ((Set.finite_range a).countable.measure_zero volume)
    have hne_01 : a ⟨0, by omega⟩ ≠ a ⟨1, by omega⟩ :=
      fun h ↦ absurd (hinj h) (by simp [Fin.ext_iff])
    have h_all : ∀ᵐ x ∂volume.restrict (ball (0 : E) R),
        x ∈ ball (0 : E) R ∧ multipolarPotential a x * multipolarProfile a β x ^ 2 = 0 ∧
          x ∉ Set.range a :=
      (ae_restrict_mem measurableSet_ball).and (hvol_zero.and (ae_restrict_of_ae hae_rng))
    obtain ⟨x, _, hmul0, hxr⟩ := @Filter.Eventually.exists _ _ _
      (ae_neBot.mpr (mt Measure.restrict_eq_zero.mp
        (Metric.measure_ball_pos volume (0 : E) hR_pos).ne')) h_all
    exact absurd hmul0 (mul_pos (multipolarPotential_pos_of_ne hne_01 hxr)
      (sq_pos_of_pos (multipolarProfile_pos a β hxr))).ne'
  have hI₀_le : ∀ ε ∈ Ioc (0 : ℝ) 1,
      I₀ ≤ ∫ x, multipolarPotential a x * WeightedH1.value (φ ε) x ^ 2 ∂weightedLebesgue μ := by
    intro ε ⟨hε, hε1⟩
    have hs := hφ_spec ε hε
    have hV_nonneg : 0 ≤ᵐ[weightedLebesgue μ]
        fun x ↦ multipolarPotential a x * WeightedH1.value (φ ε) x ^ 2 :=
      Eventually.of_forall fun x ↦ mul_nonneg (multipolarPotential_nonneg a x) (sq_nonneg _)
    have hcon_ball : ∀ᵐ x ∂weightedLebesgue μ, x ∈ ball (0 : E) R →
        multipolarPotential a x * multipolarProfile a β x ^ 2 =
          multipolarPotential a x * WeightedH1.value (φ ε) x ^ 2 := by
      filter_upwards [hs.1] with x hv hx
      have hxR : ‖x‖ < R / ε := (mem_ball_zero_iff.mp hx).trans_le
        (le_div_self hR_pos.le hε hε1)
      rw [hv, hθ_one hε hxR, one_mul]
    calc I₀ = ∫ x in ball (0 : E) R,
            multipolarPotential a x * WeightedH1.value (φ ε) x ^ 2 ∂weightedLebesgue μ :=
          setIntegral_congr_ae measurableSet_ball hcon_ball
      _ ≤ ∫ x, multipolarPotential a x * WeightedH1.value (φ ε) x ^ 2 ∂weightedLebesgue μ :=
          setIntegral_le_integral hs.2.1 hV_nonneg
  have hbound : ∃ C_tot : ℝ, ∀ ε ∈ Ioc (0 : ℝ) 1,
      ∫ x, ‖multipolarProfile a β x • ∇ (θ ε) x‖ ^ 2 ∂weightedLebesgue μ ≤
        C_tot * ε ^ ((Module.finrank ℝ E : ℝ) + 2 * K_μ - 2 + γ) := by
    set C_p : ℝ := max C_tail 0
    have hC_p : 0 ≤ C_p := le_max_right _ _
    set C_γ : ℝ := C_p * max (R ^ (-γ)) ((2 * R) ^ (-γ))
    have hC_γ : 0 ≤ C_γ := mul_nonneg hC_p (le_trans (Real.rpow_nonneg (by positivity) _)
      (le_max_left _ _))
    set C_f : ℝ := ((R / 2) ^ (-2 * β)) ^ n
    have hC_f : 0 ≤ C_f := by positivity
    set C_rem : ℝ := C_γ * C_f * Cb ^ 2
    have hC_rem : 0 ≤ C_rem := by positivity
    set C_tot : ℝ := (3 * R) ^ Module.finrank ℝ E * (volume.real (ball (0 : E) 1)) * C_rem
    refine ⟨C_tot, fun ε ⟨hε, hε1⟩ ↦ ?_⟩
    have hμ_nn : ∀ᵐ x ∂volume, 0 ≤ μ x := h1.2.1.mono fun _ h ↦ h.le
    have hri_w : Integrable (fun x ↦ ‖multipolarProfile a β x • ∇ (θ ε) x‖ ^ 2)
        (weightedLebesgue μ) := (hφ_spec ε hε).2.2.2.1
    rw [integral_weightedLebesgue_real h1.1 hμ_nn]
    have hpt_le : ∀ᵐ x ∂volume,
        ‖multipolarProfile a β x • ∇ (θ ε) x‖ ^ 2 * μ x ≤
          (ball (0 : E) (3 * R / ε)).indicator
            (fun _ ↦ C_rem * ε ^ ((2 : ℝ) + 2 * ((Module.finrank ℝ E : ℝ) + K_μ - 2) + γ))
            x := by
      filter_upwards [h1.2.1] with x hμx_pos
      set α_0 : ℝ := (2 : ℝ) + 2 * ((Module.finrank ℝ E : ℝ) + K_μ - 2) + γ
      by_cases hx_ann : R / ε ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R / ε
      · have hx_ball : x ∈ ball (0 : E) (3 * R / ε) := by
          rw [mem_ball_zero_iff]
          exact hx_ann.2.trans_lt (div_lt_div_of_pos_right (by linarith) hε)
        rw [indicator_of_mem hx_ball]
        have hx_poles : ∀ i : Fin n, ‖a i‖ < ‖x‖ := fun i ↦
          (ha_lt_half i).trans_le (by linarith [le_div_self hR_pos.le hε hε1, hx_ann.1])
        have hμ_bd : μ x ≤ C_γ * ε ^ γ := by
          have htail := hμ_tail x hx_poles
          have hx_pos : 0 < ‖x‖ := (div_pos hR_pos hε).trans_le hx_ann.1
          have hdiv_rpow : C_tail / ‖x‖ ^ γ ≤ C_p * ‖x‖ ^ (-γ) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hx_pos.le]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx_pos.le _)
          have hrpow_bd : ‖x‖ ^ (-γ) ≤ max (R ^ (-γ)) ((2 * R) ^ (-γ)) * ε ^ γ := by
            by_cases hγ0 : 0 ≤ γ
            · have h1' : ‖x‖ ^ (-γ) ≤ (R / ε) ^ (-γ) :=
                Real.rpow_le_rpow_of_nonpos (div_pos hR_pos hε) hx_ann.1 (neg_nonpos.mpr hγ0)
              have heq : (R / ε) ^ (-γ) = R ^ (-γ) * ε ^ γ := by
                rw [Real.div_rpow hR_pos.le hε.le, Real.rpow_neg hε.le, div_inv_eq_mul]
              rw [heq] at h1'
              exact h1'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
                (Real.rpow_nonneg hε.le _))
            · push Not at hγ0
              have h1' : ‖x‖ ^ (-γ) ≤ (2 * R / ε) ^ (-γ) :=
                Real.rpow_le_rpow (norm_nonneg _) hx_ann.2 (neg_pos.mpr hγ0).le
              have heq : (2 * R / ε) ^ (-γ) = (2 * R) ^ (-γ) * ε ^ γ := by
                rw [Real.div_rpow (by positivity) hε.le, Real.rpow_neg hε.le, div_inv_eq_mul]
              rw [heq] at h1'
              exact h1'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
                (Real.rpow_nonneg hε.le _))
          exact htail.trans (hdiv_rpow.trans ((mul_le_mul_of_nonneg_left hrpow_bd hC_p).trans_eq
            (by dsimp [C_γ]; ring)))
        have hf_bd : multipolarProfile a β x ^ 2 ≤
            C_f * ε ^ (2 * ((Module.finrank ℝ E : ℝ) + K_μ - 2)) := by
          have hsub_ge : ∀ i : Fin n, (R / 2) / ε ≤ ‖x - a i‖ := fun i ↦ by
            have hhalf_le : R / 2 ≤ (R / 2) / ε := le_div_self (by positivity) hε hε1
            have hai_lt : ‖a i‖ < R / 2 := ha_lt_half i
            have htri : ‖x‖ ≤ ‖x - a i‖ + ‖a i‖ := by
              calc ‖x‖ = ‖(x - a i) + a i‖ := by congr 1; abel
                _ ≤ ‖x - a i‖ + ‖a i‖ := norm_add_le _ _
            have h1' : R / ε - R / 2 ≤ ‖x - a i‖ := by linarith [hx_ann.1]
            have h2' : (R / 2) / ε ≤ R / ε - R / 2 := by
              have hsub_eq : R / ε - (R / 2) / ε = (R / 2) / ε := by ring
              linarith
            exact h2'.trans h1'
          have hprod_term : ∀ i : Fin n,
              ‖x - a i‖ ^ (-2 * β) ≤ (R / 2) ^ (-2 * β) * ε ^ (2 * β) := fun i ↦ by
            have hpos_r2 : 0 < (R / 2) / ε := by positivity
            have h1' : ‖x - a i‖ ^ (-2 * β) ≤ ((R / 2) / ε) ^ (-2 * β) :=
              Real.rpow_le_rpow_of_nonpos hpos_r2 (hsub_ge i) (by linarith)
            refine h1'.trans_eq ?_
            rw [Real.div_rpow (by positivity) hε.le,
              show (-2 : ℝ) * β = -(2 * β) by ring, Real.rpow_neg hε.le, div_inv_eq_mul]
          rw [multipolarProfile_sq_eq_prod]
          have hprod_le : (∏ i : Fin n, ‖x - a i‖ ^ (-2 * β)) ≤
              ∏ _i : Fin n, (R / 2) ^ (-2 * β) * ε ^ (2 * β) :=
            Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun i _ ↦
              hprod_term i
          refine hprod_le.trans_eq ?_
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow,
            ← Real.rpow_natCast (ε ^ (2 * β)) n, ← Real.rpow_mul hε.le]
          have hexp : 2 * β * (n : ℝ) = 2 * ((Module.finrank ℝ E : ℝ) + K_μ - 2) := by
            have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
            dsimp [β]; rw [canaleBeta_def]; field_simp [hn0]
          rw [hexp]
        have hg_bd : ‖∇ (θ ε) x‖ ^ 2 ≤ Cb ^ 2 * ε ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact (pow_le_pow_left₀ (norm_nonneg _) (hθ_grad_bd hε x) 2).trans_eq (by ring)
        have hfg_bd : multipolarProfile a β x ^ 2 * ‖∇ (θ ε) x‖ ^ 2 ≤
            (C_f * Cb ^ 2) * (ε ^ (2 * ((Module.finrank ℝ E : ℝ) + K_μ - 2)) * ε ^ (2 : ℝ)) := by
          refine (mul_le_mul hf_bd hg_bd (sq_nonneg _) (by positivity)).trans_eq ?_
          ring
        have hprod_all : ‖multipolarProfile a β x • ∇ (θ ε) x‖ ^ 2 * μ x ≤
            C_rem * (ε ^ γ * (ε ^ (2 * ((Module.finrank ℝ E : ℝ) + K_μ - 2)) * ε ^ (2 : ℝ))) := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          refine (mul_le_mul hfg_bd hμ_bd hμx_pos.le (by positivity)).trans_eq ?_
          dsimp [C_rem]; ring
        refine hprod_all.trans_eq ?_
        rw [← Real.rpow_add hε, ← Real.rpow_add hε]
        congr 2; dsimp [α_0]; ring
      · have hx_zero : ∇ (θ ε) x = 0 := by
          apply hθ_grad_zero hε
          exact not_and_or.mp hx_ann |>.imp not_le.mp not_le.mp
        rw [hx_zero, smul_zero, norm_zero, zero_pow two_ne_zero, zero_mul]
        exact indicator_nonneg (fun _ _ ↦ mul_nonneg hC_rem (Real.rpow_nonneg hε.le _)) x
    have hint_lhs : Integrable (fun x ↦ ‖multipolarProfile a β x • ∇ (θ ε) x‖ ^ 2 * μ x)
        volume := by
      have h' := (integrable_weightedLebesgue_iff h1.1.aestronglyMeasurable hμ_nn).mp hri_w
      refine h'.congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [smul_eq_mul, mul_comm]
    have hint_ind : Integrable ((ball (0 : E) (3 * R / ε)).indicator
        (fun _ ↦ C_rem * ε ^ ((2 : ℝ) + 2 * ((Module.finrank ℝ E : ℝ) + K_μ - 2) + γ)))
        volume :=
      (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
    calc ∫ x, ‖multipolarProfile a β x • ∇ (θ ε) x‖ ^ 2 * μ x ∂volume
        ≤ ∫ x, (ball (0 : E) (3 * R / ε)).indicator
            (fun _ ↦ C_rem * ε ^ ((2 : ℝ) + 2 * ((Module.finrank ℝ E : ℝ) + K_μ - 2) + γ)) x
            ∂volume := integral_mono_ae hint_lhs hint_ind hpt_le
      _ = volume.real (ball (0 : E) (3 * R / ε)) *
            (C_rem * ε ^ ((2 : ℝ) + 2 * ((Module.finrank ℝ E : ℝ) + K_μ - 2) + γ)) := by
          rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul]
      _ = C_tot * ε ^ ((Module.finrank ℝ E : ℝ) + 2 * K_μ - 2 + γ) := by
          rw [Measure.addHaar_real_ball_of_pos volume (0 : E) (r := 3 * R / ε) (by positivity),
            div_pow, div_eq_mul_inv, ← Real.rpow_natCast ε (Module.finrank ℝ E),
            ← Real.rpow_neg hε.le]
          dsimp [C_tot]
          calc ((3 * R) ^ Module.finrank ℝ E * ε ^ (-(Module.finrank ℝ E : ℝ)) *
                  volume.real (ball (0 : E) 1)) *
                (C_rem * ε ^ ((2 : ℝ) + 2 * ((Module.finrank ℝ E : ℝ) + K_μ - 2) + γ))
              = ((3 * R) ^ Module.finrank ℝ E * volume.real (ball (0 : E) 1) * C_rem) *
                  (ε ^ (-(Module.finrank ℝ E : ℝ)) *
                    ε ^ ((2 : ℝ) + 2 * ((Module.finrank ℝ E : ℝ) + K_μ - 2) + γ)) := by ring
            _ = C_tot * ε ^ ((Module.finrank ℝ E : ℝ) + 2 * K_μ - 2 + γ) := by
                rw [← Real.rpow_add hε]
                congr 2; ring
  obtain ⟨C_tot, hC_tot⟩ := hbound
  have hlim_rem : Tendsto (fun ε : ℝ ↦
        ∫ x, ‖multipolarProfile a β x • ∇ (θ ε) x‖ ^ 2 ∂weightedLebesgue μ)
      (𝓝[>] 0) (𝓝 0) := by
    have hupper : Tendsto
        (fun ε : ℝ ↦ C_tot * ε ^ ((Module.finrank ℝ E : ℝ) + 2 * K_μ - 2 + γ))
        (𝓝[>] 0) (𝓝 0) := by
      have hα : 0 < (Module.finrank ℝ E : ℝ) + 2 * K_μ - 2 + γ := by linarith
      simpa using (tendsto_rpow_nhdsGT_zero_of_pos hα).const_mul C_tot
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · exact Eventually.of_forall fun ε ↦ integral_nonneg fun _ ↦ sq_nonneg _
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      exact hC_tot ε ⟨hε.1, hε.2.le⟩
  have hlim_lhs : Tendsto (fun ε : ℝ ↦
        (∫ x, ‖WeightedH1.gradient (φ ε) x‖ ^ 2 ∂weightedLebesgue μ) +
          (∫ x, weightedMultipolarDrift μ a β K_μ x * WeightedH1.value (φ ε) x ^ 2
            ∂weightedLebesgue μ) -
          canaleConstant (Module.finrank ℝ E) n K_μ *
            (∫ x, multipolarPotential a x * WeightedH1.value (φ ε) x ^ 2 ∂weightedLebesgue μ))
      (𝓝[>] 0) (𝓝 0) := by
    refine hlim_rem.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (hφ_spec ε hε).2.2.2.2.symm
  exact ⟨I₀, φ, hI₀_pos, fun ε hε ↦ ⟨(hφ_spec ε hε.1).2.1, (hφ_spec ε hε.1).2.2.1, hI₀_le ε hε⟩,
    hlim_lhs⟩

/-- **Theorem 3.1 (`\label{Thm optimality}`, `main.tex` L604–607):** Under `3 ≤ finrank ℝ E`,
`HypothesisH1 μ`, `HypothesisH2 μ a (canaleBeta ...) K_μ C_μ`, `HypothesisH4 μ a K_μ`, and
distinct poles `Function.Injective a`, for any `c > canaleConstant (Module.finrank ℝ E) n K_μ` there
exists `φ : WeightedH1 μ ⊤` with `V * φ² ∈ L¹(μ)` and `W * φ² ∈ L¹(μ)` that strictly violates
the weighted multipolar Hardy inequality (`\label{ineq 1}`) with constant `c`. -/
theorem weightedMultipolarHardy_optimal (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ}
    (h1 : HypothesisH1 μ) {n : ℕ} (a : Fin n → E) {K_μ C_μ : ℝ}
    (h2 : HypothesisH2 μ a (canaleBeta (Module.finrank ℝ E) n K_μ) K_μ C_μ)
    (h4 : HypothesisH4 μ a K_μ) (hinj : Function.Injective a) {c : ℝ}
    (hc : canaleConstant (Module.finrank ℝ E) n K_μ < c) :
    ∃ φ : WeightedH1 μ (⊤ : Opens E),
      Integrable (fun x ↦ multipolarPotential a x * WeightedH1.value φ x ^ 2)
        (weightedLebesgue μ) ∧
      Integrable (fun x ↦ weightedMultipolarDrift μ a
        (canaleBeta (Module.finrank ℝ E) n K_μ) K_μ x * WeightedH1.value φ x ^ 2)
        (weightedLebesgue μ) ∧
      (∫ x, ‖WeightedH1.gradient φ x‖ ^ 2 ∂weightedLebesgue μ) +
        (∫ x, weightedMultipolarDrift μ a (canaleBeta (Module.finrank ℝ E) n K_μ) K_μ x *
          WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ) <
        c * ∫ x, multipolarPotential a x * WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ := by
  obtain ⟨I₀, φ, hI₀_pos, hbd, hlim⟩ :=
    exists_optimality_test_sequence hdim h1 a h2 h4 hinj
  have hgap : 0 < (c - canaleConstant (Module.finrank ℝ E) n K_μ) * I₀ :=
    mul_pos (sub_pos.mpr hc) hI₀_pos
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc (0 : ℝ) 1 ∧
      (∫ x, ‖WeightedH1.gradient (φ ε) x‖ ^ 2 ∂weightedLebesgue μ) +
        (∫ x, weightedMultipolarDrift μ a (canaleBeta (Module.finrank ℝ E) n K_μ) K_μ x *
          WeightedH1.value (φ ε) x ^ 2 ∂weightedLebesgue μ) -
        canaleConstant (Module.finrank ℝ E) n K_μ *
          (∫ x, multipolarPotential a x * WeightedH1.value (φ ε) x ^ 2 ∂weightedLebesgue μ) <
        (c - canaleConstant (Module.finrank ℝ E) n K_μ) * I₀ :=
    (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun _ hx ↦ ⟨hx.1, hx.2.le⟩).and
      (hlim.eventually (gt_mem_nhds hgap))
  obtain ⟨ε, hε, hlt⟩ := hev.exists
  obtain ⟨hVi, hWi, hI₀_le⟩ := hbd ε hε
  refine ⟨φ ε, hVi, hWi, ?_⟩
  have hmul : (c - canaleConstant (Module.finrank ℝ E) n K_μ) * I₀ ≤
      (c - canaleConstant (Module.finrank ℝ E) n K_μ) *
        ∫ x, multipolarPotential a x * WeightedH1.value (φ ε) x ^ 2 ∂weightedLebesgue μ :=
    mul_le_mul_of_nonneg_left hI₀_le (sub_pos.mpr hc).le
  linarith

/-- Negated universal formulation of Theorem 3.1 (`\label{Thm optimality}`): for any
`c > canaleConstant (Module.finrank ℝ E) n K_μ`, the inequality (`\label{ineq 1}`) fails to hold
for all `φ : WeightedH1 μ ⊤`. -/
theorem not_forall_weightedMultipolarHardy_of_lt (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ}
    (h1 : HypothesisH1 μ) {n : ℕ} (a : Fin n → E) {K_μ C_μ : ℝ}
    (h2 : HypothesisH2 μ a (canaleBeta (Module.finrank ℝ E) n K_μ) K_μ C_μ)
    (h4 : HypothesisH4 μ a K_μ) (hinj : Function.Injective a) {c : ℝ}
    (hc : canaleConstant (Module.finrank ℝ E) n K_μ < c) :
    ¬ ∀ φ : WeightedH1 μ (⊤ : Opens E),
        c * (∫ x, multipolarPotential a x * WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ) ≤
          (∫ x, ‖WeightedH1.gradient φ x‖ ^ 2 ∂weightedLebesgue μ) +
            ∫ x, weightedMultipolarDrift μ a (canaleBeta (Module.finrank ℝ E) n K_μ) K_μ x *
              WeightedH1.value φ x ^ 2 ∂weightedLebesgue μ := by
  intro hall
  obtain ⟨φ, _, _, hlt⟩ := weightedMultipolarHardy_optimal hdim h1 a h2 h4 hinj hc
  linarith [hall φ]

end OptimalityTheorem

end Papers.arxiv_2212_00835

end

