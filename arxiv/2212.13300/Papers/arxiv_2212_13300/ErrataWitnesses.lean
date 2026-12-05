module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elves Alves de Barros e Silva, Sergio H.
   Monari Soares, "Semilinear elliptic problems in $\mathbb{R}^N$: the interplay between the
   potential and the nonlinear term", arXiv:2212.13300v2, https://arxiv.org/abs/2212.13300.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13300.Variational

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Section 5 Counterexample and Additive Bound Witnesses

This module provides compiling, domain-authentic witnesses in `WeightedD12 3 V` on `RN 3`
related to `main.tex` (`arXiv:2212.13300v2`) under all
standing hypotheses of the paper:

* `Papers.arxiv_2212_13300.prop_5_2_disjoint_additivity_exceeds_max`: for Proposition 5.2
  (`\label{oddmpg}`, `main.tex:1172-1187`) with `l = 2`, demonstrates why the additive bound
  `D_l = \sum d_i` (adopted in `v2` at `main.tex:1186`, and `(\sum d_i) + 1` for `< D_l` in
  `Variational.lean`) is needed in place of `v1`'s `max {d_i}`, while confirming the
  strict additive bound `∀ w ∈ span {e₀, e₁}, penOddEnergy V f 2 4 w < d₀ + d₁ + 1`.
* `Papers.arxiv_2212_13300.erratum_eq_5_4_missing_square_false`: gives a counterexample to
  the literal printed equation `(5.4)` (`\label{estimateui}`, `main.tex:1196-1197`,
  `arXiv:2212.13300v2`), which omits the exponent `2` on `\|u_i\|` (present in Corollary 2.4
  at `main.tex:609`), constructing for scaled pure-power nonlinearities `f_λ(x, s) = λ s^3`
  a nontrivial critical point `u₀` of `penOddEnergy` with
  `K⁻¹ * (D₁ + C_ar * |B_2(0)|) < ‖u₀‖`, while satisfying the squared estimate
  `‖u₀‖ ^ 2 ≤ K⁻¹ * (D₁ + C_ar * |B_2(0)|)`.

## Source correspondence

* `main.tex` (`arXiv:2212.13300v2`):
  Proposition 5.2 (`\label{oddmpg}`, `main.tex:1172-1187`, with `D_l = \sum_{i=1}^l d_i`
  at `main.tex:1186`) and equation `(5.4)` (`\label{estimateui}`, `main.tex:1196-1197`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_13300

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Interval NNReal Topology

section ErrataHelpers

private def invSqPot3 (x : RN 3) : ℝ := (2 / max ‖x‖ 2) ^ 2

private lemma continuous_invSqPot3 : Continuous invSqPot3 :=
  (continuous_const.div (continuous_norm.max continuous_const) fun x ↦
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right _ _)).ne').pow 2

private lemma invSqPot3_pos (x : RN 3) : 0 < invSqPot3 x := by
  have hm : 0 < max ‖x‖ (2 : ℝ) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  dsimp [invSqPot3]; positivity

private lemma invSqPot3_eq_one_of_le {x : RN 3} (hx : ‖x‖ ≤ 2) : invSqPot3 x = 1 := by
  dsimp [invSqPot3]; rw [max_eq_right hx]; norm_num

private lemma invSqPot3_satisfiesV1_V2 :
    SatisfiesV1 3 invSqPot3 ∧ SatisfiesV2 3 invSqPot3 4 2 4 ∧ HasLocalPotBound invSqPot3 0 1 1 := by
  have hloc : HasLocalPotBound invSqPot3 0 1 1 := ⟨zero_lt_one, zero_lt_one, fun x hx ↦ by
    rw [invSqPot3_eq_one_of_le ((mem_ball_zero_iff.mp hx).le.trans (by norm_num))]⟩
  have hV1 : SatisfiesV1 3 invSqPot3 :=
    ⟨continuous_invSqPot3, Or.inl ⟨fun x ↦ (invSqPot3_pos x).le, 0, 1, 1, hloc⟩⟩
  have hV2 : SatisfiesV2 3 invSqPot3 4 2 4 := ⟨by norm_num, by norm_num, fun x hx ↦ by
    dsimp [invSqPot3]; rw [max_eq_left hx, show ((3 : ℝ) - 2) * (4 - 2) = 2 by norm_num,
      Real.rpow_two]
    have hx_pos : 0 < ‖x‖ := by linarith
    exact le_of_eq (by field_simp [hx_pos.ne']; ring)⟩
  exact ⟨hV1, hV2, hloc⟩

private lemma scaledPower_hypotheses {a : ℝ} (ha : 0 < a) :
    let f : RN 3 → ℝ → ℝ := fun _ s ↦ a * s ^ 3
    SatisfiesF1 3 f 4 ∧ SatisfiesF2 3 f a 1 4 ∧ SatisfiesF3 3 f 4 0 ∧ SatisfiesF4 3 f ∧
      ∀ x s, primitive f x s = a * s ^ 4 / 4 := by
  intro f
  have hcont : Continuous (Function.uncurry f) := by
    have heq : Function.uncurry f = fun p : RN 3 × ℝ ↦ a * p.2 ^ 3 := rfl
    rw [heq]; fun_prop
  have hf1 : SatisfiesF1 3 f 4 := ⟨hcont, by norm_num, a, ha, 1, zero_lt_one, fun _ s _ ↦ by
    dsimp [f]
    have heq : s * (a * s ^ 3) = a * s ^ 4 := by ring
    rw [heq, abs_mul, abs_of_pos ha, abs_pow, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]⟩
  have hf2 : SatisfiesF2 3 f a 1 4 := by
    refine ⟨ha, zero_lt_one, by norm_num, by norm_num [TauCeti.sobolevConjugate_def], fun _ s ↦ ?_⟩
    dsimp [f]
    rw [abs_mul, abs_of_pos ha, abs_pow, show (4 : ℝ) - 1 = 3 by norm_num,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    linarith
  have hprim : ∀ x s, primitive f x s = a * s ^ 4 / 4 := fun x s ↦ by
    rw [primitive_def]
    have h : ∫ t in (0 : ℝ)..s, a * t ^ 3 = a * s ^ 4 / 4 := by
      rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
    simpa [f] using h
  have hf3 : SatisfiesF3 3 f 4 0 := ⟨by norm_num, le_rfl, fun x s _ hs0 ↦ by
    rw [hprim]; dsimp [f]
    have hs4 : 0 < s ^ 4 := by
      have hpos : 0 < |s| ^ 4 := pow_pos (abs_pos.mpr hs0) 4
      have heq : |s| ^ 4 = s ^ 4 := by rw [show |s| ^ 4 = (|s| ^ 2) ^ 2 by ring, sq_abs]; ring
      linarith
    exact ⟨div_pos (mul_pos ha hs4) (by norm_num), by linarith⟩⟩
  have hf4 : SatisfiesF4 3 f := fun _ s ↦ by dsimp [f]; ring
  exact ⟨hf1, hf2, hf3, hf4, hprim⟩

private lemma quadQuartic_id {A B E τ : ℝ} (hB : 0 < B) :
    (1 / 2) * τ ^ 2 * A - B * |τ| ^ 4 + E =
      (A ^ 2 / (16 * B) + E) - B * (τ ^ 2 - A / (4 * B)) ^ 2 := by
  have hτ : |τ| ^ 4 = τ ^ 4 := by rw [show |τ| ^ 4 = (|τ| ^ 2) ^ 2 by ring, sq_abs]; ring
  rw [hτ]; field_simp [hB.ne']; ring

private lemma quadQuartic_sup {A B E : ℝ} (hA : 0 ≤ A) (hB : 0 < B) :
    sSup (Set.range fun τ : ℝ ↦ (1 / 2) * τ ^ 2 * A - B * |τ| ^ 4 + E) =
      A ^ 2 / (16 * B) + E := by
  let ψ : ℝ → ℝ := fun τ ↦ (1 / 2) * τ ^ 2 * A - B * |τ| ^ 4 + E
  have hle : ∀ τ, ψ τ ≤ A ^ 2 / (16 * B) + E := fun τ ↦ by
    dsimp [ψ]; rw [quadQuartic_id hB]
    linarith [mul_nonneg hB.le (sq_nonneg (τ ^ 2 - A / (4 * B)))]
  have hbdd : BddAbove (Set.range ψ) := ⟨A ^ 2 / (16 * B) + E, by rintro _ ⟨τ, rfl⟩; exact hle τ⟩
  refine le_antisymm (csSup_le (Set.range_nonempty ψ) (by rintro _ ⟨τ, rfl⟩; exact hle τ)) ?_
  let τ₀ : ℝ := Real.sqrt (A / (4 * B))
  have hτ₀ : ψ τ₀ = A ^ 2 / (16 * B) + E := by
    dsimp [ψ]; rw [quadQuartic_id hB, Real.sq_sqrt (div_nonneg hA (by positivity)), sub_self]; ring
  exact hτ₀ ▸ le_csSup hbdd (mem_range_self τ₀)

private lemma bump_energy_eval {a : ℝ} (ha : 0 < a) (hV : IsAdmissiblePot 3 invSqPot3)
    (φ : 𝓓((⊤ : Opens (RN 3)), ℝ)) (hφ_supp : tsupport (φ : _ → ℝ) ⊆ ball (0 : RN 3) 1)
    (hφ_int : ∫ x, (φ : _ → ℝ) x = 1) :
    let B₀ : Set (RN 3) := ball 0 1
    let e := WeightedD12.ofTestFunctionₗ hV φ
    let A : ℝ := ∫ x in B₀, (‖∇ (φ : _ → ℝ) x‖ ^ 2 + 1 * ((φ : _ → ℝ) x) ^ 2)
    let B : ℝ := ∫ x in B₀, |(φ : _ → ℝ) x| ^ 4
    e ≠ 0 ∧ 0 < A ∧ A = ‖e‖ ^ 2 ∧ 0 < B ∧
      ∀ τ : ℝ, penOddEnergy invSqPot3 (fun _ s ↦ a * s ^ 3) 2 4 (τ • e) =
        (1 / 2) * τ ^ 2 * A - (a / 4) * |τ| ^ 4 * B := by
  let _ : Nontrivial (RN 3) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let B₀ : Set (RN 3) := ball (0 : RN 3) 1
  let e : WeightedD12 3 invSqPot3 hV := WeightedD12.ofTestFunctionₗ hV φ
  have he_ne : e ≠ 0 := fun h0 ↦ by
    have h0' : e.val =ᵐ[volume] 0 := h0 ▸ WeightedD12.val_zero_ae (hV := hV)
    linarith [integral_eq_zero_of_ae
      ((WeightedD12.val_ofTestFunctionₗ_ae hV φ).symm.trans h0')]
  have hnorm_eq : ‖e‖ ^ 2 = ∫ x in B₀, (‖∇ (φ : _ → ℝ) x‖ ^ 2 + 1 * ((φ : _ → ℝ) x) ^ 2) := by
    have h1 : ‖e‖ ^ 2 = ∫ x, (‖∇ (φ : _ → ℝ) x‖ ^ 2 + invSqPot3 x * ((φ : _ → ℝ) x) ^ 2) := by
      rw [WeightedD12.norm_sq_eq_integral]; refine integral_congr_ae ?_
      filter_upwards [WeightedD12.grad_ofTestFunctionₗ_ae hV φ,
        WeightedD12.val_ofTestFunctionₗ_ae hV φ] with x hg hv
      dsimp [e] at hg hv ⊢; rw [hg, hv]
    have h2 : (∫ x, (‖∇ (φ : _ → ℝ) x‖ ^ 2 + invSqPot3 x * ((φ : _ → ℝ) x) ^ 2)) =
        ∫ x in B₀, (‖∇ (φ : _ → ℝ) x‖ ^ 2 + invSqPot3 x * ((φ : _ → ℝ) x) ^ 2) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hnot : x ∉ tsupport (φ : _ → ℝ) := fun hm ↦ hx (hφ_supp hm)
        simp [gradient, image_eq_zero_of_notMem_tsupport hnot,
          image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (tsupport_fderiv_subset ℝ hm)]).symm
    rw [h1, h2]
    refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
    rw [invSqPot3_eq_one_of_le ((mem_ball_zero_iff.mp hx).le.trans (by norm_num))]
  have hB_pos : 0 < ∫ x in B₀, |(φ : _ → ℝ) x| ^ 4 := by
    have hrpow_int : IntegrableOn (fun x ↦ |(φ : _ → ℝ) x| ^ 4) B₀ volume :=
      (((φ.continuous.abs.pow 4).continuousOn).integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    obtain ⟨y₀, hy₀⟩ : ∃ y₀, (φ : _ → ℝ) y₀ ≠ 0 := by
      by_contra! hall
      have h0 : ∫ x, (φ : _ → ℝ) x = 0 := by simp [hall]
      linarith
    rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) 4)
      hrpow_int]
    exact ((isOpen_ne_fun (φ.continuous.abs.pow 4) continuous_const).inter isOpen_ball).measure_pos
      volume ⟨y₀, (pow_pos (abs_pos.mpr hy₀) 4).ne',
        hφ_supp (subset_tsupport _ (Function.mem_support.mpr hy₀))⟩
  have hprim_eq := (scaledPower_hypotheses ha).2.2.2.2
  refine ⟨he_ne, hnorm_eq ▸ sq_pos_of_pos (norm_pos_iff.mpr he_ne), hnorm_eq.symm, hB_pos,
    fun τ ↦ ?_⟩
  rw [penOddEnergy_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm_eq]
  have hae : (∫ x, penGOddPrim invSqPot3 (fun _ s ↦ a * s ^ 3) 2 (penK 4) x ((τ • e).val x)) =
      ∫ x, penGOddPrim invSqPot3 (fun _ s ↦ a * s ^ 3) 2 (penK 4) x (τ * (φ : _ → ℝ) x) := by
    refine integral_congr_ae ?_
    filter_upwards [WeightedD12.val_smul_ae τ e,
      WeightedD12.val_ofTestFunctionₗ_ae hV φ] with x hs hv
    dsimp [e] at hs ⊢; rw [hs, hv]
  have hset :
      (∫ x, penGOddPrim invSqPot3 (fun _ s ↦ a * s ^ 3) 2 (penK 4) x (τ * (φ : _ → ℝ) x)) =
      ∫ x in B₀, (a / 4) * |τ| ^ 4 * |(φ : _ → ℝ) x| ^ 4 := by
    have h1 :
        (∫ x, penGOddPrim invSqPot3 (fun _ s ↦ a * s ^ 3) 2 (penK 4) x (τ * (φ : _ → ℝ) x)) =
        ∫ x in B₀, penGOddPrim invSqPot3 (fun _ s ↦ a * s ^ 3) 2 (penK 4) x
          (τ * (φ : _ → ℝ) x) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hφ_supp hm)), mul_zero,
          penGOddPrim_zero]).symm
    rw [h1]
    refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
    rw [penGOddPrim_eq_primitive_of_le _ _ _ ((mem_ball_zero_iff.mp hx).le.trans (by norm_num)),
      hprim_eq x (τ * (φ : _ → ℝ) x)]
    have h4 : (τ * (φ : _ → ℝ) x) ^ 4 = |τ| ^ 4 * |(φ : _ → ℝ) x| ^ 4 := by
      have hsq : |τ| ^ 4 = τ ^ 4 := by rw [show |τ| ^ 4 = (|τ| ^ 2) ^ 2 by ring, sq_abs]; ring
      have hsq2 : |(φ : _ → ℝ) x| ^ 4 = ((φ : _ → ℝ) x) ^ 4 := by
        rw [show |(φ : _ → ℝ) x| ^ 4 = (|(φ : _ → ℝ) x| ^ 2) ^ 2 by ring, sq_abs]; ring
      rw [hsq, hsq2]; ring
    rw [h4]; ring
  rw [hae, hset, integral_const_mul]; ring

private lemma penOddEnergy_sum_disjoint2 {V : RN 3 → ℝ} (hV : IsAdmissiblePot 3 V)
    {f : RN 3 → ℝ → ℝ} {R θ a₁ a₂ p : ℝ} (hR : 0 < R) (hθ : 2 < θ)
    (hV_ext : ∀ x, R < ‖x‖ → 0 ≤ V x) (hf_cont : Continuous (Function.uncurry f))
    (hf2 : SatisfiesF2 3 f a₁ a₂ p) {l : ℕ} {φ : Fin l → 𝓓((⊤ : Opens (RN 3)), ℝ)}
    (h_disj : ∀ i j, i ≠ j → Disjoint (tsupport (φ i : _ → ℝ)) (tsupport (φ j : _ → ℝ)))
    (τ : Fin l → ℝ) :
    let e := fun i ↦ WeightedD12.ofTestFunctionₗ hV (φ i)
    penOddEnergy V f R θ (∑ i : Fin l, τ i • e i) =
      ∑ i : Fin l, penOddEnergy V f R θ (τ i • e i) := by
  intro e
  have horth : ∀ i j : Fin l, i ≠ j → ⟪e i, e j⟫_ℝ = 0 := fun i j hij ↦ by
    rw [WeightedD12.inner_eq_integral]; refine integral_eq_zero_of_ae ?_
    filter_upwards [WeightedD12.grad_ofTestFunctionₗ_ae hV (φ i),
      WeightedD12.grad_ofTestFunctionₗ_ae hV (φ j),
      WeightedD12.val_ofTestFunctionₗ_ae hV (φ i),
      WeightedD12.val_ofTestFunctionₗ_ae hV (φ j)] with x hgi hgj hvi hvj
    dsimp [e] at hgi hgj hvi hvj ⊢; rw [hgi, hgj, hvi, hvj]
    by_cases hxi : x ∈ tsupport (φ i : _ → ℝ)
    · have hnj := Disjoint.notMem_of_mem_left (h_disj i j hij) hxi
      simp [gradient, image_eq_zero_of_notMem_tsupport hnj,
        image_eq_zero_of_notMem_tsupport fun hm ↦ hnj (tsupport_fderiv_subset ℝ hm)]
    · simp [gradient, image_eq_zero_of_notMem_tsupport hxi,
        image_eq_zero_of_notMem_tsupport fun hm ↦ hxi (tsupport_fderiv_subset ℝ hm)]
  have hnorm_sum : ‖∑ i : Fin l, τ i • e i‖ ^ 2 = ∑ i : Fin l, ‖τ i • e i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [inner_smul_left, inner_smul_right, horth i j hji.symm, mul_zero, mul_zero])
      (fun h ↦ (h (Finset.mem_univ i)).elim), real_inner_self_eq_norm_sq]
  have hval_each : ∀ i : Fin l,
      (τ i • e i).val =ᵐ[volume] fun x ↦ τ i * (φ i : _ → ℝ) x := fun i ↦ by
    filter_upwards [WeightedD12.val_smul_ae (τ i) (e i),
      WeightedD12.val_ofTestFunctionₗ_ae hV (φ i)] with x hs hv
    dsimp [e] at hs ⊢; rw [hs, hv]
  have hval_sum : ∀ s : Finset (Fin l),
      (∑ i ∈ s, τ i • e i).val =ᵐ[volume] fun x ↦ ∑ i ∈ s, τ i * (φ i : _ → ℝ) x := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => filter_upwards [WeightedD12.val_zero_ae (hV := hV)] with x hx; simpa using hx
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [WeightedD12.val_add_ae (hV := hV) _ _, hval_each a, ih] with x hadd h1 h2
      rw [hadd, h1, h2, Finset.sum_insert ha]
  have hint_sum : (∫ x, penGOddPrim V f R (penK θ) x ((∑ i : Fin l, τ i • e i).val x)) =
      ∑ i : Fin l, ∫ x, penGOddPrim V f R (penK θ) x ((τ i • e i).val x) := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      integrable_penGOddPrim_comp hR hθ hV_ext hf_cont hf2 (τ i • e i)]
    refine integral_congr_ae ?_
    filter_upwards [hval_sum Finset.univ, ae_all_iff.mpr hval_each] with x hs ha; rw [hs]
    have hpt : penGOddPrim V f R (penK θ) x (∑ i : Fin l, τ i * (φ i : _ → ℝ) x) =
        ∑ i : Fin l, penGOddPrim V f R (penK θ) x (τ i * (φ i : _ → ℝ) x) := by
      by_cases hex : ∃ i₀ : Fin l, x ∈ tsupport (φ i₀ : _ → ℝ)
      · obtain ⟨i₀, hi₀⟩ := hex
        have hzero : ∀ i : Fin l, i ≠ i₀ → (φ i : _ → ℝ) x = 0 := fun i hi ↦
          image_eq_zero_of_notMem_tsupport (Disjoint.notMem_of_mem_left (h_disj i₀ i hi.symm) hi₀)
        rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [hzero i hi, mul_zero])
            (fun h ↦ (h (Finset.mem_univ _)).elim),
          Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [hzero i hi, mul_zero, penGOddPrim_zero])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
      · push Not at hex; simp [fun i ↦ image_eq_zero_of_notMem_tsupport (hex i)]
    rw [hpt]; exact Finset.sum_congr rfl fun i _ ↦ by rw [ha i]
  simp only [penOddEnergy_def, hnorm_sum, hint_sum, Finset.mul_sum, Finset.sum_sub_distrib]

end ErrataHelpers

/-- **Proposition 5.2 disjoint-support additivity witness (`\label{oddmpg}`,
`main.tex:1172-1187`, `arXiv:2212.13300v2`)**: demonstrates why the additive bound
`D_l = \sum_{i=1}^l d_i` (adopted in `v2` at `main.tex:1186`, and `(\sum d_i) + 1` for
`< D_l` in `Variational.lean`) is needed in place of `v1`'s `max {d_i}`: constructs
`(V, f)` on `ℝ^3` satisfying `(V_1)`--`(V_2)` and `(f_1)`--`(f_4)`, two disjointly
supported test functions `φ₀, φ₁` in `B₀ = ball 0 1 ⊆ ball 0 2`, and the exact supremum
levels `d₀, d₁` (`main.tex:1181-1184`), together with `u ∈ W₂ := span {e₀, e₁}`
satisfying `max (d 0) (d 1) < penOddEnergy V f 2 4 u`, while the strict additive bound
`∀ w ∈ W₂, penOddEnergy V f 2 4 w < d 0 + d 1 + 1` holds. -/
theorem prop_5_2_disjoint_additivity_exceeds_max :
    ∃ (V : RN 3 → ℝ) (hV : IsAdmissiblePot 3 V) (f : RN 3 → ℝ → ℝ)
      (φ : Fin 2 → 𝓓((⊤ : Opens (RN 3)), ℝ)) (C₁ C₂ : ℝ) (d : Fin 2 → ℝ),
      SatisfiesV1 3 V ∧ SatisfiesV2 3 V 4 2 4 ∧
      SatisfiesF1 3 f 4 ∧ SatisfiesF2 3 f 1 1 4 ∧ SatisfiesF3 3 f 4 0 ∧ SatisfiesF4 3 f ∧
      HasLocalPotBound V 0 1 1 ∧ ball (0 : RN 3) 1 ⊆ ball 0 2 ∧
      (∀ i, tsupport (φ i : _ → ℝ) ⊆ ball (0 : RN 3) 1) ∧
      (∀ i, WeightedD12.ofTestFunctionₗ hV (φ i) ≠ 0) ∧
      (∀ i j, i ≠ j → Disjoint (tsupport (φ i : _ → ℝ)) (tsupport (φ j : _ → ℝ))) ∧
      0 < C₁ ∧ 0 < C₂ ∧
      (∀ x ∈ ball (0 : RN 3) 1, ∀ s, C₁ * |s| ^ 4 - C₂ ≤ primitive f x s) ∧
      (∀ i, d i = sSup (Set.range fun τ : ℝ ↦
        (1 / 2) * τ ^ 2 *
          (∫ x in ball (0 : RN 3) 1, (‖∇ (φ i : _ → ℝ) x‖ ^ 2 + 1 * ((φ i : _ → ℝ) x) ^ 2)) -
        C₁ * |τ| ^ 4 * (∫ x in ball (0 : RN 3) 1, |(φ i : _ → ℝ) x| ^ 4) +
        C₂ * volume.real (ball (0 : RN 3) 1))) ∧
      (∀ i (t : ℝ), penOddEnergy V f 2 4 (t • WeightedD12.ofTestFunctionₗ hV (φ i)) ≤ d i) ∧
      (let W := Submodule.span ℝ (Set.range fun i ↦ WeightedD12.ofTestFunctionₗ hV (φ i))
       Module.finrank ℝ W = 2 ∧
       (∃ u ∈ W, max (d 0) (d 1) < penOddEnergy V f 2 4 u) ∧
       (∀ w ∈ W, penOddEnergy V f 2 4 w < (∑ i : Fin 2, d i) + 1)) := by
  let _ : Nontrivial (RN 3) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let hV : IsAdmissiblePot 3 invSqPot3 :=
    IsAdmissiblePot.of_nonneg (by decide : 3 ≤ 3) continuous_invSqPot3
      fun x ↦ (invSqPot3_pos x).le
  obtain ⟨hV1, hV2, hloc⟩ := invSqPot3_satisfiesV1_V2
  obtain ⟨hf1, hf2, hf3, hf4, hprim⟩ := scaledPower_hypotheses zero_lt_one
  let f : RN 3 → ℝ → ℝ := fun _ s ↦ 1 * s ^ 3
  obtain ⟨φ, hφ_supp, -, hφ_int, hφ_disj⟩ :=
    exists_disjoint_support_nonneg_testFunctions (by decide : 1 ≤ 3) (0 : RN 3) zero_lt_one 2
  let e : Fin 2 → WeightedD12 3 invSqPot3 hV := fun i ↦ WeightedD12.ofTestFunctionₗ hV (φ i)
  let A : Fin 2 → ℝ := fun i ↦
    ∫ x in ball (0 : RN 3) 1, (‖∇ (φ i : _ → ℝ) x‖ ^ 2 + 1 * ((φ i : _ → ℝ) x) ^ 2)
  let B : Fin 2 → ℝ := fun i ↦ ∫ x in ball (0 : RN 3) 1, |(φ i : _ → ℝ) x| ^ 4
  have hprof : ∀ i : Fin 2, e i ≠ 0 ∧ 0 < A i ∧ A i = ‖e i‖ ^ 2 ∧ 0 < B i ∧
      ∀ τ : ℝ, penOddEnergy invSqPot3 f 2 4 (τ • e i) =
        (1 / 2) * τ ^ 2 * A i - (1 / 4) * |τ| ^ 4 * B i := fun i ↦
    bump_energy_eval zero_lt_one hV (φ i) (hφ_supp i) (hφ_int i)
  let c : Fin 2 → ℝ := fun i ↦ A i ^ 2 / (4 * B i)
  have hc_pos : ∀ i : Fin 2, 0 < c i := fun i ↦
    div_pos (sq_pos_of_pos (hprof i).2.1) (mul_pos (by norm_num) (hprof i).2.2.2.1)
  have hvol_pos : 0 < volume.real (ball (0 : RN 3) 1) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos volume (nonempty_ball.mpr zero_lt_one)).ne'
      isBounded_ball.measure_lt_top.ne
  let C₁ : ℝ := 1 / 4
  let C₂ : ℝ := min (c 0) (c 1) / (3 * volume.real (ball (0 : RN 3) 1))
  have hC₁ : 0 < C₁ := by norm_num
  have hC₂ : 0 < C₂ := div_pos (lt_min (hc_pos 0) (hc_pos 1)) (by positivity)
  have hC₂_eq : C₂ * volume.real (ball (0 : RN 3) 1) = min (c 0) (c 1) / 3 := by
    dsimp [C₂]; field_simp [hvol_pos.ne']
  let d : Fin 2 → ℝ := fun i ↦ sSup (Set.range fun τ : ℝ ↦
    (1 / 2) * τ ^ 2 * A i - C₁ * |τ| ^ 4 * B i + C₂ * volume.real (ball (0 : RN 3) 1))
  have hd_eq : ∀ i : Fin 2, d i = c i + min (c 0) (c 1) / 3 := fun i ↦ by
    have h16 : (16 : ℝ) * (C₁ * B i) = 4 * B i := by dsimp [C₁]; ring
    have heq_fn : (fun τ : ℝ ↦ (1 / 2) * τ ^ 2 * A i - C₁ * |τ| ^ 4 * B i +
        C₂ * volume.real (ball (0 : RN 3) 1)) =
        fun τ : ℝ ↦ (1 / 2) * τ ^ 2 * A i - (C₁ * B i) * |τ| ^ 4 +
          C₂ * volume.real (ball (0 : RN 3) 1) := funext fun τ ↦ by ring
    dsimp [d]; rw [heq_fn, quadQuartic_sup (hprof i).2.1.le (mul_pos hC₁ (hprof i).2.2.2.1), h16,
      hC₂_eq]
  have hray_le : ∀ i (t : ℝ), penOddEnergy invSqPot3 f 2 4 (t • e i) ≤ d i := fun i t ↦ by
    rw [(hprof i).2.2.2.2 t, hd_eq i]
    have hq := quadQuartic_id (A := A i) (B := B i / 4) (E := 0) (τ := t)
      (by linarith [(hprof i).2.2.2.1])
    have hB16 : A i ^ 2 / (16 * (B i / 4)) = c i := by dsimp [c]; ring
    have h_nn : 0 ≤ (B i / 4) * (t ^ 2 - A i / (4 * (B i / 4))) ^ 2 :=
      mul_nonneg (by linarith [(hprof i).2.2.2.1]) (sq_nonneg _)
    have hmin_nn : 0 ≤ min (c 0) (c 1) / 3 :=
      div_nonneg (lt_min (hc_pos 0) (hc_pos 1)).le (by norm_num)
    linarith [show (1 / 2) * t ^ 2 * A i - (1 / 4) * |t| ^ 4 * B i =
      (1 / 2) * t ^ 2 * A i - (B i / 4) * |t| ^ 4 + 0 by ring]
  let τ₀ : Fin 2 → ℝ := fun i ↦ Real.sqrt (A i / B i)
  have hτ₀_val : ∀ i : Fin 2, penOddEnergy invSqPot3 f 2 4 (τ₀ i • e i) = c i := fun i ↦ by
    rw [(hprof i).2.2.2.2 (τ₀ i)]
    have hAB : 0 ≤ A i / B i := div_nonneg (hprof i).2.1.le (hprof i).2.2.2.1.le
    have hτ2 : (τ₀ i) ^ 2 = A i / B i := Real.sq_sqrt hAB
    have hτ4 : |τ₀ i| ^ 4 = (A i / B i) ^ 2 := by
      rw [show |τ₀ i| ^ 4 = (|τ₀ i| ^ 2) ^ 2 by ring, sq_abs, hτ2]
    rw [hτ2, hτ4]; dsimp [c]; field_simp [(hprof i).2.2.2.1.ne']; ring
  let W := Submodule.span ℝ (Set.range e)
  have hrank : Module.finrank ℝ W = 2 := by
    rw [finrank_span_eq_card (linearIndependent_ofTestFunction_disjoint_support hV hφ_int hφ_disj),
      Fintype.card_fin]
  let u : WeightedD12 3 invSqPot3 hV := τ₀ 0 • e 0 + τ₀ 1 • e 1
  have hu_mem : u ∈ W := Submodule.add_mem W
    (Submodule.smul_mem W (τ₀ 0) (Submodule.subset_span (mem_range_self 0)))
    (Submodule.smul_mem W (τ₀ 1) (Submodule.subset_span (mem_range_self 1)))
  have hu_eq : u = ∑ i : Fin 2, τ₀ i • e i := by rw [Fin.sum_univ_two]
  have hu_val : penOddEnergy invSqPot3 f 2 4 u = c 0 + c 1 := by
    rw [hu_eq, penOddEnergy_sum_disjoint2 hV (by norm_num) (by norm_num)
      (fun x _ ↦ (invSqPot3_pos x).le) hf1.continuous hf2 hφ_disj τ₀, Fin.sum_univ_two,
      hτ₀_val 0, hτ₀_val 1]
  have hu_gt : max (d 0) (d 1) < penOddEnergy invSqPot3 f 2 4 u := by
    rw [hd_eq 0, hd_eq 1, hu_val]
    have hmax_min : max (c 0) (c 1) + min (c 0) (c 1) = c 0 + c 1 := max_add_min (c 0) (c 1)
    have hmax_dist : max (c 0 + min (c 0) (c 1) / 3) (c 1 + min (c 0) (c 1) / 3) =
        max (c 0) (c 1) + min (c 0) (c 1) / 3 := by
      rcases le_total (c 0) (c 1) with hle | hle
      · rw [max_eq_right (by linarith), max_eq_right hle]
      · rw [max_eq_left (by linarith), max_eq_left hle]
    rw [hmax_dist]
    linarith [lt_min (hc_pos 0) (hc_pos 1)]
  have hrep : ∀ w ∈ W, penOddEnergy invSqPot3 f 2 4 w < (∑ i : Fin 2, d i) + 1 := fun w hw ↦ by
    obtain ⟨τ, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
    rw [penOddEnergy_sum_disjoint2 hV (by norm_num) (by norm_num)
      (fun x _ ↦ (invSqPot3_pos x).le) hf1.continuous hf2 hφ_disj τ]
    linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hray_le i (τ i)]
  refine ⟨invSqPot3, hV, f, φ, C₁, C₂, d, hV1, hV2, hf1, hf2, hf3, hf4, hloc,
    ball_subset_ball (by norm_num), hφ_supp, fun i ↦ (hprof i).1, hφ_disj, hC₁, hC₂,
    fun x _ s ↦ by
      rw [hprim]
      have hs4 : |s| ^ 4 = s ^ 4 := by rw [show |s| ^ 4 = (|s| ^ 2) ^ 2 by ring, sq_abs]; ring
      dsimp [C₁]; rw [hs4]; linarith,
    fun _ ↦ by dsimp only [d, A, B],
    hray_le, hrank, ⟨u, hu_mem, hu_gt⟩, hrep⟩

/-- **Counterexample to the literal printed equation `(5.4)` omitting exponent `2` on `\|u_i\|`
(`\label{estimateui}`, `main.tex:1196-1197`, `arXiv:2212.13300v2`) and sharp squared bound**:
unlike Corollary 2.4 (`\label{2kd}`, `main.tex:609`), the literal printed equation `(5.4)`
omits the exponent `2` on `\|u_i\|`. This witness constructs `V` on `ℝ^3`, a scaled power
nonlinearity `f(x, s) = λ s^3` satisfying `(f_1)`--`(f_4)` (`S₀ = 0`), a `1`-dimensional
subspace `W = span {e₀}` with Proposition 5.2 threshold `D₁ > 0`
(`∀ w ∈ W, penOddEnergy V f 2 4 w < D₁`), and a nontrivial critical point `u₀` at energy
`≤ D₁` satisfying `K⁻¹ * (D₁ + C_ar * |B_2(0)|) < ‖u₀‖` for every `C_ar ∈ [0, C₀]`
(including `C_ar = 0` from Remark 2.5 `\label{hypalso}` and `C_ar = C₀ > 0` from equation
`(2.15)` `\label{estamrab}`), while the sharp squared estimate
`‖u₀‖ ^ 2 ≤ K⁻¹ * (D₁ + C_ar * |B_2(0)|)` holds. -/
theorem erratum_eq_5_4_missing_square_false :
    ∃ (V : RN 3 → ℝ) (hV : IsAdmissiblePot 3 V) (f : RN 3 → ℝ → ℝ)
      (W : Submodule ℝ (WeightedD12 3 V hV)) (D₁ K C₀ : ℝ),
      SatisfiesV1 3 V ∧ SatisfiesV2 3 V 4 2 4 ∧
      SatisfiesF1 3 f 4 ∧ (∃ a₁ a₂ p, SatisfiesF2 3 f a₁ a₂ p) ∧
      SatisfiesF3 3 f 4 0 ∧ SatisfiesF4 3 f ∧
      K = arCoercivityK 3 4 0 0 ∧ 0 < K ∧ FiniteDimensional ℝ W ∧ Module.finrank ℝ W = 1 ∧
      0 < D₁ ∧ (∀ w ∈ W, penOddEnergy V f 2 4 w < D₁) ∧
      0 < C₀ ∧ (∀ C_ar ∈ Set.Icc (0 : ℝ) C₀,
        ∀ x s, -C_ar ≤ (1 / 4) * f x s * s - primitive f x s) ∧
      ∃ u : WeightedD12 3 V hV, u ≠ 0 ∧ IsWeakSol V (penGOdd V f 2 (penK 4)) u ∧
        fderiv ℝ (penOddEnergy V f 2 4) u = 0 ∧ penOddEnergy V f 2 4 u ≤ D₁ ∧
        ∀ C_ar ∈ Set.Icc (0 : ℝ) C₀,
          K⁻¹ * (D₁ + C_ar * volume.real (ball (0 : RN 3) 2)) < ‖u‖ ∧
          ¬ (‖u‖ ≤ K⁻¹ * (D₁ + C_ar * volume.real (ball (0 : RN 3) 2))) ∧
          ‖u‖ ^ 2 ≤ K⁻¹ * (D₁ + C_ar * volume.real (ball (0 : RN 3) 2)) := by
  let _ : Nontrivial (RN 3) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let hV : IsAdmissiblePot 3 invSqPot3 :=
    IsAdmissiblePot.of_nonneg (by decide : 3 ≤ 3) continuous_invSqPot3
      fun x ↦ (invSqPot3_pos x).le
  obtain ⟨hV1, hV2, -⟩ := invSqPot3_satisfiesV1_V2
  obtain ⟨φ_fam, hφ_supp, -, hφ_int, -⟩ :=
    exists_disjoint_support_nonneg_testFunctions (by decide : 1 ≤ 3) (0 : RN 3) zero_lt_one 1
  let φ₀ := φ_fam 0
  let e₀ : WeightedD12 3 invSqPot3 hV := WeightedD12.ofTestFunctionₗ hV φ₀
  obtain ⟨he₀_ne, hA_pos, hA_eq, hB_pos, _⟩ :=
    bump_energy_eval zero_lt_one hV φ₀ (hφ_supp 0) (hφ_int 0)
  let A₀ : ℝ := ∫ x in ball (0 : RN 3) 1, (‖∇ (φ₀ : _ → ℝ) x‖ ^ 2 + 1 * ((φ₀ : _ → ℝ) x) ^ 2)
  let B₀_int : ℝ := ∫ x in ball (0 : RN 3) 1, |(φ₀ : _ → ℝ) x| ^ 4
  let B₂ : Set (RN 3) := closedBall 0 2
  have hB₂_cpt : IsCompact B₂ := isCompact_closedBall 0 2
  have hB₂_meas : MeasurableSet B₂ := measurableSet_closedBall
  let _ : IsFiniteMeasure (volume.restrict B₂) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hB₂_cpt.measure_lt_top⟩
  let K_sob : ℝ := TauCeti.sharpSobolevConst 3 2 * (volume.real B₂) ^ ((1 : ℝ) / 12)
  have hS_pos : 0 < TauCeti.sharpSobolevConst 3 2 :=
    TauCeti.sharpSobolevConst_pos one_lt_two (two_lt_cast_of_three_le (by decide : 3 ≤ 3))
  have hK_sob_nn : 0 ≤ K_sob := mul_nonneg hS_pos.le (Real.rpow_nonneg measureReal_nonneg _)
  let C_B : ℝ := K_sob ^ 4 + 1
  have hC_B_pos : 0 < C_B := by positivity
  let M₀ : ℝ := A₀ ^ 2 / (4 * B₀_int) + 1
  have hM₀_pos : 0 < M₀ := by positivity
  let M_tot : ℝ := M₀ + volume.real (ball (0 : RN 3) 2)
  have hM_tot_pos : 0 < M_tot := add_pos_of_pos_of_nonneg hM₀_pos measureReal_nonneg
  let lam : ℝ := max 1 (2 * (16 * M_tot) ^ 2 * (4 * C_B) / 3)
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlam_big : (16 * M_tot) ^ 2 * (4 * C_B) / 3 < lam := by
    have hpos : 0 < (16 * M_tot) ^ 2 * (4 * C_B) / 3 := by positivity
    linarith [le_max_right (1 : ℝ) (2 * (16 * M_tot) ^ 2 * (4 * C_B) / 3)]
  let f : RN 3 → ℝ → ℝ := fun _ s ↦ lam * s ^ 3
  obtain ⟨hf1, hf2, hf3, hf4, hprim⟩ := scaledPower_hypotheses hlam_pos
  have heval_lam := bump_energy_eval hlam_pos hV φ₀ (hφ_supp 0) (hφ_int 0)
  let D₁ : ℝ := M₀ / lam
  have hD₁_pos : 0 < D₁ := div_pos hM₀_pos hlam_pos
  let W : Submodule ℝ (WeightedD12 3 invSqPot3 hV) := Submodule.span ℝ {e₀}
  have hW_fin : FiniteDimensional ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_singleton e₀)
  have hW_rank : Module.finrank ℝ W = 1 := finrank_span_singleton he₀_ne
  have hW_lt : ∀ w ∈ W, penOddEnergy invSqPot3 f 2 4 w < D₁ := fun w hw ↦ by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hpen : penOddEnergy invSqPot3 f 2 4 (t • e₀) =
        (1 / 2) * t ^ 2 * A₀ - (lam / 4) * |t| ^ 4 * B₀_int := heval_lam.2.2.2.2 t
    have hq := quadQuartic_id (A := A₀) (B := (lam / 4) * B₀_int) (E := 0) (τ := t)
      (by positivity)
    have h16 : A₀ ^ 2 / (16 * ((lam / 4) * B₀_int)) = (A₀ ^ 2 / (4 * B₀_int)) / lam := by
      field_simp [hlam_pos.ne', hB_pos.ne']; ring
    have h_nn : 0 ≤ (lam / 4) * B₀_int * (t ^ 2 - A₀ / (4 * ((lam / 4) * B₀_int))) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hlt_D : (A₀ ^ 2 / (4 * B₀_int)) / lam < M₀ / lam :=
      div_lt_div_of_pos_right (by dsimp [M₀]; linarith) hlam_pos
    have hring : (1 / 2) * t ^ 2 * A₀ - (lam / 4) * |t| ^ 4 * B₀_int =
        (1 / 2) * t ^ 2 * A₀ - ((lam / 4) * B₀_int) * |t| ^ 4 + 0 := by ring
    linarith [hpen, hq, h16, h_nn, hlt_D, hring]
  have hV_ext : ∀ x, (2 : ℝ) < ‖x‖ → 0 ≤ invSqPot3 x := fun x _ ↦ (invSqPot3_pos x).le
  obtain ⟨ρ, hρ, β, hβ, hbar⟩ :=
    penGOdd_sphere_barrier hV (R := 2) (θ := 4) (by norm_num) hV_ext (by norm_num) hf1 hf2
  have hps := isPalaisSmale_penOddEnergy_of_pot_pos hV (R := 2) (by norm_num) hV_ext hf1 hf2 hf3
  obtain ⟨u_raw, hu_ne, hu_crit, hu_lvl, -⟩ :=
    PaperLib.CalculusOfVariations.bartoloBenciFortunato_multiplicity_of_sphere_barrier
      (contDiff_penOddEnergy hV (R := 2) (by norm_num) (by norm_num) hV_ext hf1.continuous hf2)
      (penOddEnergy_even (R := 2) (by norm_num) hV_ext hf4)
      (penOddEnergy_zero invSqPot3 hV f 2 4) hβ hρ hbar hD₁_pos
      (fun w hw ↦ (hW_lt w hw).le) (fun c _ ↦ hps.isPalaisSmaleAt c)
  let u₀ : WeightedD12 3 invSqPot3 hV := u_raw (Fin.cast hW_rank.symm 0)
  have hu₀_ne : u₀ ≠ 0 := hu_ne _
  have hu₀_crit : fderiv ℝ (penOddEnergy invSqPot3 f 2 4) u₀ = 0 := hu_crit _
  have hu₀_lvl : penOddEnergy invSqPot3 f 2 4 u₀ ≤ D₁ := (hu_lvl _).2
  have hu₀_ws : IsWeakSol invSqPot3 (penGOdd invSqPot3 f 2 (penK 4)) u₀ :=
    criticalPoint_penOddEnergy_isWeakSol (by norm_num) (by norm_num) hV_ext hf1.continuous hf2
      hu₀_crit
  have hK_eq : arCoercivityK 3 4 0 0 = 1 / 16 := by
    rw [arCoercivityK_def]; ring_nf
  have hC_int : ∫ x in B₂, (u₀.val x) ^ 4 ≤ C_B * ‖u₀‖ ^ 4 := by
    let _ : Fact (1 ≤ d12Exp 3) := ⟨one_le_d12Exp (by decide : 3 ≤ 3)⟩
    have hVW : SatisfiesV1With 3 invSqPot3 0 1 1 0 0 := by
      have hemp : negPotSet invSqPot3 = ∅ :=
        negPotSet_eq_empty_iff.mpr fun x ↦ (invSqPot3_pos x).le
      refine ⟨continuous_invSqPot3, zero_lt_one, zero_le_one,
        invSqPot3_satisfiesV1_V2.2.2.2.2, le_rfl, le_rfl,
        by rw [hemp]; exact Bornology.isBounded_empty, by rw [hemp]; simp,
        fun x hx ↦ (not_lt_of_ge (invSqPot3_pos x).le hx).elim, ?_⟩
      simpa only [zero_mul] using bestSobolevConst_pos (by decide : 3 ≤ 3)
    have hsob_u : ‖WeightedD12.toL2StarL u₀‖ ≤ TauCeti.sharpSobolevConst 3 2 * ‖u₀‖ := by
      have hsq : bestSobolevConst 3 * ‖WeightedD12.toL2StarL u₀‖ ^ 2 ≤ ‖u₀‖ ^ 2 := by
        simpa only [zero_mul, sub_zero] using WeightedD12.norm_toL2Star_sq_le_of_satisfiesV1With
          hVW u₀
      have hle1 := (le_inv_mul_iff₀ (bestSobolevConst_pos (by decide : 3 ≤ 3))).mpr hsq
      rw [inv_bestSobolevConst_eq, ← mul_pow] at hle1
      exact le_of_sq_le_sq hle1 (mul_nonneg hS_pos.le (norm_nonneg _))
    have hconj : TauCeti.sobolevConjugate 3 2 = 6 := by
      norm_num [TauCeti.sobolevConjugate_def]
    have h6 : d12Exp 3 = (6 : ℝ≥0∞) := by
      rw [d12Exp_def, hconj]; norm_num
    have h4_lp : MemLp u₀.val 4 (volume.restrict B₂) := by
      have h6_mem : MemLp u₀.val 6 (volume.restrict B₂) := by
        simpa only [h6] using u₀.memLp_val.mono_measure Measure.restrict_le_self
      exact h6_mem.mono_exponent (by norm_num)
    have hnorm4_eq : (eLpNorm u₀.val 4 (volume.restrict B₂)).toReal ^ 4 =
        ∫ x in B₂, (u₀.val x) ^ 4 := by
      have h_lp := (Lp.integral_norm_rpow_eq_norm_rpow (p := (4 : ℝ≥0∞))
        (by norm_num) (by norm_num) (h4_lp.toLp u₀.val)).symm
      rw [ENNReal.toReal_ofNat, Lp.norm_toLp] at h_lp
      have heq_rpow : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
      have h_congr : ∫ x in B₂, ‖(h4_lp.toLp u₀.val : RN 3 → ℝ) x‖ ^ (4 : ℝ) =
          ∫ x in B₂, (u₀.val x) ^ 4 := by
        refine setIntegral_congr_ae hB₂_meas ?_
        filter_upwards [(ae_restrict_iff' hB₂_meas).mp h4_lp.coeFn_toLp] with x hx hmem
        rw [hx hmem, Real.norm_eq_abs, heq_rpow, Real.rpow_natCast,
          show |u₀.val x| ^ 4 = (|u₀.val x| ^ 2) ^ 2 by ring, sq_abs]; ring
      rw [← Real.rpow_natCast _ 4, Nat.cast_ofNat]
      exact h_lp.trans h_congr
    have hhold := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := (4 : ℝ≥0∞)) (q := 6)
      (by norm_num) h4_lp.aestronglyMeasurable
    rw [Measure.restrict_apply_univ, show (4 : ℝ≥0∞).toReal = 4 by norm_num,
      show (6 : ℝ≥0∞).toReal = 6 by norm_num,
      show (1 / (4 : ℝ) - 1 / 6 : ℝ) = 1 / 12 by norm_num] at hhold
    have h6_le : eLpNorm u₀.val 6 (volume.restrict B₂) ≤ ‖WeightedD12.toL2StarL u₀‖ₑ := by
      rw [← h6, WeightedD12.toL2StarL_apply, Lp.eNorm_def]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq
        (congrArg (fun ν ↦ eLpNorm _ _ ν) (restrict_top_eq 3).symm)
    have hreal : (eLpNorm u₀.val 4 (volume.restrict B₂)).toReal ≤ K_sob * ‖u₀‖ := by
      have hle := hhold.trans (mul_le_mul_of_nonneg_right h6_le bot_le)
      have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hB₂_cpt.measure_lt_top.ne)) hle
      rw [ENNReal.toReal_mul, toReal_eNorm, ← ENNReal.toReal_rpow, ← measureReal_def] at hr
      exact hr.trans (by
        rw [mul_comm (‖WeightedD12.toL2StarL u₀‖)]
        exact (mul_le_mul_of_nonneg_left hsob_u (Real.rpow_nonneg measureReal_nonneg _)).trans_eq
          (by dsimp [K_sob]; ring))
    rw [← hnorm4_eq]
    have hpow := (pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 4).trans_eq (mul_pow K_sob ‖u₀‖ 4)
    exact hpow.trans
      (mul_le_mul_of_nonneg_right (by dsimp [C_B]; linarith) (pow_nonneg (norm_nonneg u₀) 4))
  have hnorm_lb : (3 / 4 : ℝ) * ‖u₀‖ ^ 2 ≤ lam * C_B * ‖u₀‖ ^ 4 := by
    have hf0 := fderiv_penOddEnergy_apply (V := invSqPot3) (R := 2) (θ := 4)
      (by norm_num) (by norm_num) hV_ext hf1.continuous hf2 u₀ u₀
    rw [hu₀_crit, zero_apply, real_inner_self_eq_norm_sq] at hf0
    have hint := integrable_penGOdd_mul (V := invSqPot3) (f := f) (R := 2) (θ := 4)
      (by norm_num) (by norm_num) hV_ext hf1.continuous hf2 u₀ u₀
    have hsplit := integral_add_compl hB₂_meas hint
    have hin_eq : ∫ x in B₂, penGOdd invSqPot3 f 2 (penK 4) x (u₀.val x) * u₀.val x =
        lam * ∫ x in B₂, (u₀.val x) ^ 4 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hB₂_meas fun x hx ↦ ?_
      rw [penGOdd_eq_f_of_le _ _ _ (mem_closedBall_zero_iff.mp hx)]
      dsimp [f]; ring
    have hout_le : ∫ x in B₂ᶜ, penGOdd invSqPot3 f 2 (penK 4) x (u₀.val x) * u₀.val x ≤
        (1 / 4 : ℝ) * ‖u₀‖ ^ 2 := by
      have h1 := setIntegral_mono_on hint.integrableOn
        ((u₀.integrable_posPart_pot_sq.const_mul (1 / 4 : ℝ)).integrableOn) hB₂_meas.compl
        fun x hx ↦ by
          have hx_gt : 2 < ‖x‖ := not_le.mp (by simpa [B₂, mem_closedBall_zero_iff] using hx)
          have hbd := abs_penGOdd_le_pot (f := f) (penK_pos (by norm_num : (2 : ℝ) < 4))
            (invSqPot3_pos x).le hx_gt (u₀.val x)
          rw [show (1 / penK 4 : ℝ) = 1 / 4 by rw [penK_def]; norm_num] at hbd
          have hmul : |penGOdd invSqPot3 f 2 (penK 4) x (u₀.val x) * u₀.val x| ≤
              (1 / 4 : ℝ) * (max (invSqPot3 x) 0 * (u₀.val x) ^ 2) := by
            rw [abs_mul, max_eq_left (invSqPot3_pos x).le]
            exact (mul_le_mul_of_nonneg_right hbd (abs_nonneg _)).trans_eq
              (by rw [mul_assoc ((1 / 4) * invSqPot3 x), ← sq, sq_abs]; ring)
          exact (le_abs_self _).trans hmul
      rw [integral_const_mul] at h1
      have h2 := setIntegral_le_integral (s := B₂ᶜ) u₀.integrable_posPart_pot_sq
        (.of_forall fun _ ↦ mul_nonneg (le_max_right _ _) (sq_nonneg _))
      nlinarith [u₀.integral_posPart_pot_sq_le]
    have hstep : (3 / 4 : ℝ) * ‖u₀‖ ^ 2 ≤ lam * ∫ x in B₂, (u₀.val x) ^ 4 := by linarith
    exact hstep.trans ((mul_le_mul_of_nonneg_left hC_int hlam_pos.le).trans_eq (by ring))
  have hu₀_sq : 3 / (4 * lam * C_B) ≤ ‖u₀‖ ^ 2 := by
    have hnorm_pos : 0 < ‖u₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu₀_ne)
    rw [div_le_iff₀ (by positivity)]
    have hdiv := le_of_mul_le_mul_right
      (by nlinarith : (3 / 4 : ℝ) * ‖u₀‖ ^ 2 ≤ (lam * C_B * ‖u₀‖ ^ 2) * ‖u₀‖ ^ 2) hnorm_pos
    nlinarith
  let C₀ : ℝ := 1 / lam
  have hC₀ : 0 < C₀ := one_div_pos.mpr hlam_pos
  have har_gen : ∀ C_ar ∈ Set.Icc (0 : ℝ) C₀,
      ∀ x s, -C_ar ≤ (1 / 4) * f x s * s - primitive f x s := fun C_ar hC _ s ↦ by
    rw [hprim]; dsimp [f]
    have h0 : (1 / 4 : ℝ) * (lam * s ^ 3) * s - lam * s ^ 4 / 4 = 0 := by ring
    linarith [hC.1]
  refine ⟨invSqPot3, hV, f, W, D₁, arCoercivityK 3 4 0 0, C₀, hV1, hV2, hf1, ⟨lam, 1, 4, hf2⟩,
    hf3, hf4, rfl, by rw [hK_eq]; norm_num, hW_fin, hW_rank, hD₁_pos, hW_lt, hC₀, har_gen,
    u₀, hu₀_ne, hu₀_ws, hu₀_crit, hu₀_lvl, fun C_ar hC ↦ ?_⟩
  have hbound_le : (arCoercivityK 3 4 0 0)⁻¹ * (D₁ + C_ar * volume.real (ball (0 : RN 3) 2)) ≤
      16 * M_tot / lam := by
    calc (arCoercivityK 3 4 0 0)⁻¹ * (D₁ + C_ar * volume.real (ball (0 : RN 3) 2))
        ≤ 16 * (M₀ / lam + volume.real (ball (0 : RN 3) 2) / lam) := by
          rw [hK_eq, one_div, inv_inv]
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num)
          exact (mul_le_mul_of_nonneg_right hC.2 measureReal_nonneg).trans_eq
            (by dsimp [C₀]; ring)
      _ = 16 * M_tot / lam := by dsimp [M_tot]; ring
  have hsq_lt : (16 * M_tot / lam) ^ 2 < ‖u₀‖ ^ 2 := by
    have h1 : (16 * M_tot / lam) ^ 2 < 3 / (4 * lam * C_B) := by
      rw [div_pow, div_lt_div_iff₀ (sq_pos_of_pos hlam_pos) (by positivity)]
      have h2 := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)).mp hlam_big
      nlinarith
    exact h1.trans_le hu₀_sq
  have hlt_norm : (arCoercivityK 3 4 0 0)⁻¹ * (D₁ + C_ar * volume.real (ball (0 : RN 3) 2)) <
      ‖u₀‖ := by
    have h_lt := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg u₀) hsq_lt
    exact hbound_le.trans_lt h_lt
  refine ⟨hlt_norm, not_le.mpr hlt_norm, ?_⟩
  exact norm_sq_le_of_fderiv_penOddEnergy_eq_zero (V := invSqPot3) (R := 2) (α := 0) (volBd := 0)
    (C_ar := C_ar) (D_l := D₁) (by norm_num) hV_ext le_rfl le_rfl
    (by simpa only [zero_mul] using bestSobolevConst_pos (by decide : 3 ≤ 3))
    (by norm_num) hf1.continuous hf2 (har_gen C_ar hC) hu₀_crit hu₀_lvl

end Papers.arxiv_2212_13300

end
