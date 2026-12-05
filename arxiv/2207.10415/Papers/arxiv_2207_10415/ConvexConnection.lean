module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilnura Usmanova, Yarden As, Maryam
   Kamgarpour, Andreas Krause, "Log Barriers for Safe Black-box Optimization with Application to
   Safe Reinforcement Learning", arXiv:2207.10415, https://arxiv.org/abs/2207.10415. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10415.Problem

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Convexity, Extended MFCQ, Existence of Minimizers, and Suboptimality Connection

This module formalizes Fact 2 (convexity + Slater implies extended MFCQ), existence of primal
and log-barrier minimizers `x^*` and `x_η^*`, Lemma 7 (connecting log-barrier suboptimality to
original objective suboptimality in the convex case), and concrete `EuclideanSpace ℝ (Fin 2)`
intended-domain inhabitation witnesses for `arXiv:2207.10415`.

## Main declarations

- `Papers.«arxiv-2207.10415».BarrierProgram.hasExtendedMFCQ_of_convex`: Slater point plus convex
  differentiable constraints and bounded diameter imply `HasExtendedMFCQ`.
- `Papers.«arxiv-2207.10415».BarrierProgram.isCompact_feasibleSet`,
  `Papers.«arxiv-2207.10415».BarrierProgram.exists_isMinOn_feasibleSet`,
  `Papers.«arxiv-2207.10415».BarrierProgram.exists_isMinOn_logBarrier`: compactness of the
  feasible set and existence of minimizers `x^*` and `x_η^*`.
- `Papers.«arxiv-2207.10415».BarrierProgram.beta_le_maxLip_mul_diam`: automatic upper bound
  `β ≤ Lmax * R`.
- `Papers.«arxiv-2207.10415».BarrierProgram.obj_sub_min_le_of_logBarrier_sub_le`: suboptimality
  transfer `B_η(xHat) - B_η(xEta) ≤ η → f⁰(xHat) - f⁰(xStar) ≤ ε` in the convex setting.
- `Papers.«arxiv-2207.10415».BarrierProgram.exists_barrierProgram_fin2_witness`: concrete
  non-degenerate unit-disk `Fin 2` witness jointly inhabiting all standing assumptions.

## Source correspondence

- `ExtendedLogBarriers.tex` (`\label{fact:1}`, L669–681): `hasExtendedMFCQ_of_convex`.
- `ExtendedLogBarriers.tex` (`\label{lemma:connection}`, L683–692, L1744–1803):
  `exists_isMinOn_logBarrier`, `obj_sub_min_le_of_logBarrier_sub_le`.

## Formalization notes

Uses two-sided smoothness `HasLipSmoothOn` from `Problem.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2207_10415

open Filter Metric Optimization Set
open scoped BigOperators Gradient InnerProductSpace Topology

namespace BarrierProgram

section ConvexityAndMinima

variable {d m : ℕ} (P : BarrierProgram d m)

private lemma sub_le_inner_gradient_of_convexOn {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {x y : EuclideanSpace ℝ (Fin d)}
    (hdiff : DifferentiableAt ℝ f y) :
    f y - f x ≤ ⟪∇ f y, y - x⟫_ℝ := by
  have hdiff' : HasDerivAt (fun t : ℝ ↦ f (y + t • (x - y))) ⟪∇ f y, x - y⟫_ℝ 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ y + t • (x - y)) (x - y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - y)).const_add y
    have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (∇ f y))
        (y + (0 : ℝ) • (x - y)) := by
      simpa using hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt
    have hcomp := hfd.comp_hasDerivAt 0 hline
    change HasDerivAt (fun t : ℝ ↦ f (y + t • (x - y)))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (∇ f y)) (x - y)) 0 at hcomp
    rwa [InnerProductSpace.toDual_apply_apply] at hcomp
  have hslope : Tendsto (fun t : ℝ ↦ (f (y + t • (x - y)) - f y) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪∇ f y, x - y⟫_ℝ) := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp hdiff').mono_left
      (nhdsWithin_mono (0 : ℝ) (fun _ ht ↦ ne_of_gt ht : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))
    refine hs.congr' (Eventually.of_forall fun t ↦ ?_)
    simp [slope_def_field]
  have hsecant : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (f (y + t • (x - y)) - f y) / t ≤ f x - f y := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have hconv := hf.2 (mem_univ y) (mem_univ x) (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    have hpt : (1 - t) • y + t • x = y + t • (x - y) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hpt, smul_eq_mul, smul_eq_mul] at hconv
    rw [div_le_iff₀ ht.1]
    linarith
  have hle : ⟪∇ f y, x - y⟫_ℝ ≤ f x - f y := le_of_tendsto hslope hsecant
  rw [show ⟪∇ f y, y - x⟫_ℝ = -⟪∇ f y, x - y⟫_ℝ by rw [← inner_neg_right, neg_sub]]
  linarith

/-- **Convexity plus Slater implies extended MFCQ (`fact:1`)**: under bounded diameter `R`,
Slater point `x₀` with gap `β`, and convex differentiable constraints, extended MFCQ holds for
every `ρ ∈ (0, β/2]` with `l = (β - ρ) / (2 * R)` in any nonzero dimension `d`. -/
theorem hasExtendedMFCQ_of_convex [NeZero d] {R β ρ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hdiam : P.HasBoundedDiameter R)
    (hsafe : P.HasSafeStart x₀ β) (hconv : P.IsConvex)
    (hdiff : ∀ i, ∀ x ∈ P.feasibleSet, DifferentiableAt ℝ (P.con i) x)
    (hρ0 : 0 < ρ) (hρβ : ρ ≤ β / 2) :
    P.HasExtendedMFCQ β ρ ((β - ρ) / (2 * R)) := by
  have hl_pos : 0 < (β - ρ) / (2 * R) := div_pos (by linarith [hsafe.1]) (by linarith [hdiam.1])
  refine ⟨hρ0, hρβ, hl_pos, fun x hx ↦ ?_⟩
  by_cases hxx₀ : x = x₀
  · let e₀ : EuclideanSpace ℝ (Fin d) :=
      EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ 1
    refine ⟨e₀, by simp [e₀, PiLp.norm_single], fun i hi ↦ ?_⟩
    have h1 : -P.con i x ≤ ρ := hi
    have h2 : β ≤ -P.con i x₀ := by linarith [hsafe.2 i]
    rw [hxx₀] at h1
    linarith
  · have hnorm_pos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxx₀)
    have hnorm_le : ‖x - x₀‖ ≤ R := hdiam.2 x hx x₀ hsafe.mem_feasibleSet
    let s : EuclideanSpace ℝ (Fin d) := ‖x - x₀‖⁻¹ • (x - x₀)
    refine ⟨s, by simp [s, norm_smul, inv_mul_cancel₀ hnorm_pos.ne'], fun i hi ↦ ?_⟩
    have hsub : P.con i x - P.con i x₀ ≤ ⟪∇ (P.con i) x, x - x₀⟫_ℝ :=
      sub_le_inner_gradient_of_convexOn (hconv.2 i) (hdiff i x hx)
    have hgap : β - ρ ≤ P.con i x - P.con i x₀ := by
      have hi' : -P.con i x ≤ ρ := hi
      linarith [hsafe.2 i]
    have hinner_ge : (β - ρ) / R ≤ ⟪s, ∇ (P.con i) x⟫_ℝ := by
      rw [real_inner_comm, show ⟪∇ (P.con i) x, s⟫_ℝ = ‖x - x₀‖⁻¹ * ⟪∇ (P.con i) x, x - x₀⟫_ℝ by
        simp [s, inner_smul_right]]
      have h1 : (β - ρ) / ‖x - x₀‖ ≤ ‖x - x₀‖⁻¹ * ⟪∇ (P.con i) x, x - x₀⟫_ℝ := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hgap.trans hsub) (inv_nonneg.mpr hnorm_pos.le)
      have h2 : (β - ρ) / R ≤ (β - ρ) / ‖x - x₀‖ :=
        div_le_div_of_nonneg_left (by linarith [hsafe.1]) hnorm_pos hnorm_le
      exact h2.trans h1
    have hlt : (β - ρ) / (2 * R) < (β - ρ) / R := by
      rw [div_lt_div_iff_of_pos_left (by linarith [hsafe.1]) (by linarith [hdiam.1]) hdiam.1]
      linarith [hdiam.1]
    exact lt_of_lt_of_le hlt hinner_ge

/-- Compactness of `P.feasibleSet` under bounded diameter and continuous constraints. -/
theorem isCompact_feasibleSet {R : ℝ} (hdiam : P.HasBoundedDiameter R)
    (hcont : ∀ i, Continuous (P.con i)) :
    IsCompact P.feasibleSet := by
  by_cases hne : P.feasibleSet.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hsub : P.feasibleSet ⊆ closedBall x₀ R := fun x hx ↦ by
      rw [mem_closedBall, dist_eq_norm]
      exact hdiam.2 x hx x₀ hx₀
    exact (isCompact_closedBall x₀ R).of_isClosed_subset (P.isClosed_feasibleSet hcont) hsub
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isCompact_empty

/-- Existence of a global minimizer `x*` of `P.obj` on `P.feasibleSet`. -/
theorem exists_isMinOn_feasibleSet {R β : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hdiam : P.HasBoundedDiameter R) (hsafe : P.HasSafeStart x₀ β)
    (hobj : Continuous P.obj) (hcon : ∀ i, Continuous (P.con i)) :
    ∃ xStar ∈ P.feasibleSet, IsMinOn P.obj P.feasibleSet xStar :=
  (P.isCompact_feasibleSet hdiam hcon).exists_isMinOn ⟨x₀, hsafe.mem_feasibleSet⟩
    hobj.continuousOn

/-- Existence of a strictly feasible global minimizer `x_η^*` of the `η`-log barrier `B_η` on
`P.strictFeasibleSet` (`η > 0`). -/
theorem exists_isMinOn_logBarrier {R β η : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hdiam : P.HasBoundedDiameter R) (hsafe : P.HasSafeStart x₀ β) (hη : 0 < η)
    (hobj : Continuous P.obj) (hcon : ∀ i, Continuous (P.con i)) :
    ∃ xEta ∈ P.strictFeasibleSet, IsMinOn (P.logBarrier η) P.strictFeasibleSet xEta := by
  have hcompX : IsCompact P.feasibleSet := P.isCompact_feasibleSet hdiam hcon
  obtain ⟨Mobj, -, hMobj_min⟩ := hcompX.exists_isMinOn ⟨x₀, hsafe.mem_feasibleSet⟩ hobj.continuousOn
  have hcont_con_max : ∀ i, ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ P.feasibleSet, -P.con i x ≤ C := fun i ↦ by
    obtain ⟨xmax, -, hmax⟩ := hcompX.exists_isMaxOn ⟨x₀, hsafe.mem_feasibleSet⟩
      (hcon i).neg.continuousOn
    refine ⟨max 1 (-P.con i xmax), le_max_left _ _, fun x hx ↦ (hmax hx).trans (le_max_right _ _)⟩
  choose C hC_ge1 hC_le using hcont_con_max
  let B₀ : ℝ := P.logBarrier η x₀
  let δ : Fin m → ℝ := fun i ↦
    Real.exp (-((B₀ - P.obj Mobj) / η + ∑ j : Fin m, Real.log (C j)))
  have hδ_pos : ∀ i, 0 < δ i := fun i ↦ Real.exp_pos _
  let K : Set (EuclideanSpace ℝ (Fin d)) :=
    P.feasibleSet ∩ ⋂ i : Fin m, {x | δ i ≤ -P.con i x}
  have hK_closed : IsClosed K :=
    (P.isClosed_feasibleSet hcon).inter
      (isClosed_iInter fun i ↦ isClosed_le continuous_const (hcon i).neg)
  have hK_sub : K ⊆ P.feasibleSet := Set.inter_subset_left
  have hK_comp : IsCompact K := hcompX.of_isClosed_subset hK_closed hK_sub
  have hK_strict : K ⊆ P.strictFeasibleSet := fun x hx i ↦ by
    have hδi : δ i ≤ -P.con i x := (Set.mem_iInter.mp hx.2) i
    linarith [hδ_pos i]
  have hx₀_mem_or : ∀ x ∈ P.strictFeasibleSet, P.logBarrier η x ≤ B₀ → x ∈ K := by
    intro x hx hBx
    refine ⟨P.strictFeasibleSet_subset_feasibleSet hx, Set.mem_iInter.mpr fun i ↦ ?_⟩
    have hx_feas := P.strictFeasibleSet_subset_feasibleSet hx
    have hobj_ge : P.obj Mobj ≤ P.obj x := hMobj_min hx_feas
    have hsum_le : ∑ j : Fin m, -Real.log (-P.con j x) ≤ (B₀ - P.obj Mobj) / η := by
      rw [le_div_iff₀ hη, mul_comm]
      have hBx' : P.obj x + η * ∑ j : Fin m, -Real.log (-P.con j x) ≤ B₀ := hBx
      linarith
    have hother : ∀ j, j ≠ i → -Real.log (C j) ≤ -Real.log (-P.con j x) := fun j _ ↦ by
      rw [neg_le_neg_iff]
      exact Real.log_le_log (neg_pos.mpr (hx j)) (hC_le j x hx_feas)
    have hsingle : -Real.log (-P.con i x) + ∑ j ∈ Finset.univ.erase i, (-Real.log (C j)) ≤
        ∑ j : Fin m, -Real.log (-P.con j x) := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ -Real.log (-P.con j x))
        (Finset.mem_univ i)
      have hsum_er : ∑ j ∈ Finset.univ.erase i, -Real.log (C j) ≤
          ∑ j ∈ Finset.univ.erase i, -Real.log (-P.con j x) :=
        Finset.sum_le_sum fun j hj ↦ hother j (Finset.mem_erase.mp hj).1
      linarith
    have hlog_C : -Real.log (-P.con i x) ≤ (B₀ - P.obj Mobj) / η + ∑ j : Fin m, Real.log (C j) := by
      have hadd := hsingle.trans hsum_le
      have hsum_C : ∑ j : Fin m, -Real.log (C j) =
          -Real.log (C i) + ∑ j ∈ Finset.univ.erase i, -Real.log (C j) :=
        (Finset.add_sum_erase Finset.univ (fun j ↦ -Real.log (C j)) (Finset.mem_univ i)).symm
      have hlog_nn : 0 ≤ Real.log (C i) := Real.log_nonneg (hC_ge1 i)
      simp only [Finset.sum_neg_distrib] at hadd hsum_C
      linarith
    rw [neg_le] at hlog_C
    calc δ i = Real.exp (-((B₀ - P.obj Mobj) / η + ∑ j : Fin m, Real.log (C j))) := rfl
      _ ≤ Real.exp (Real.log (-P.con i x)) := Real.exp_le_exp.mpr hlog_C
      _ = -P.con i x := Real.exp_log (neg_pos.mpr (hx i))
  have hx₀_K : x₀ ∈ K := hx₀_mem_or x₀ hsafe.mem_strictFeasibleSet le_rfl
  obtain ⟨xEta, hxEta_K, hxEta_min⟩ :=
    hK_comp.exists_isMinOn ⟨x₀, hx₀_K⟩ ((P.continuousOn_logBarrier hobj hcon).mono hK_strict)
  refine ⟨xEta, hK_strict hxEta_K, fun y hy ↦ ?_⟩
  by_cases hyB : P.logBarrier η y ≤ B₀
  · exact hxEta_min (hx₀_mem_or y hy hyB)
  · have hxEta_le_B₀ : P.logBarrier η xEta ≤ B₀ := hxEta_min hx₀_K
    have hyB' : B₀ < P.logBarrier η y := lt_of_not_ge hyB
    exact (hxEta_le_B₀.trans hyB'.le)

/-- Under bounded diameter `R`, Lipschitz constraints on `P.feasibleSet`, and safe start `x₀` with
gap `β`, in nonzero dimension `d`, we necessarily have `β ≤ Lmax * R`. -/
theorem beta_le_maxLip_mul_diam [NeZero d] {R β L₀ M₀ : ℝ} {L M : Fin m → ℝ}
    {Lmax : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} (hdiam : P.HasBoundedDiameter R)
    (hsafe : P.HasSafeStart x₀ β) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M) (hLmax : ∀ i, L i ≤ Lmax) :
    β ≤ Lmax * R := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ x₀ + t • e₀ ∈ P.feasibleSet}
  have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa using hsafe.mem_feasibleSet⟩
  have hS_bdd_mem : ∀ t ∈ S, t ≤ R := fun t ht ↦ by
    have hnorm : ‖(x₀ + t • e₀) - x₀‖ ≤ R := hdiam.2 _ ht.2 x₀ hsafe.mem_feasibleSet
    rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1, he₀, mul_one] at hnorm
  have hS_bdd : BddAbove S := ⟨R, hS_bdd_mem⟩
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter ((P.isClosed_feasibleSet hcon_cont).preimage
      (continuous_const.add (continuous_id.smul continuous_const)))
  let tStar : ℝ := sSup S
  have htStar_mem : tStar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have htStar_le : tStar ≤ R := csSup_le hS_ne hS_bdd_mem
  have hboundary : ∃ i : Fin m, P.con i (x₀ + tStar • e₀) = 0 := by
    by_contra! hne
    have hstrict : x₀ + tStar • e₀ ∈ P.strictFeasibleSet := fun i ↦
      lt_of_le_of_ne (htStar_mem.2 i) (hne i)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
      Metric.isOpen_iff.mp (P.isOpen_strictFeasibleSet hcon_cont) _ hstrict
    have ht_cont : ContinuousAt (fun t : ℝ ↦ x₀ + t • e₀) tStar :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    obtain ⟨ε, hε_pos, hε_mem⟩ := Metric.tendsto_nhds_nhds.mp ht_cont.tendsto δ hδ_pos
    have hmem' : tStar + ε / 2 ∈ S := by
      refine ⟨by linarith [htStar_mem.1],
        P.strictFeasibleSet_subset_feasibleSet (hδ_ball (hε_mem ?_))⟩
      rw [Real.dist_eq, show tStar + ε / 2 - tStar = ε / 2 by ring, abs_of_pos (by linarith)]
      linarith
    linarith [le_csSup hS_bdd hmem']
  obtain ⟨i, hi⟩ := hboundary
  have hlip := hls.2.2.2.2.2.2.2.1 i (x₀ + tStar • e₀) htStar_mem.2 x₀ hsafe.mem_feasibleSet
  rw [hi, zero_sub, abs_neg, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htStar_mem.1,
    he₀, mul_one] at hlip
  have hβ_le : β ≤ |P.con i x₀| := by
    have hneg : P.con i x₀ ≤ -β := hsafe.2 i
    have hpos : β ≤ -P.con i x₀ := by linarith
    rw [abs_of_neg (by linarith [hsafe.1])]
    exact hpos
  calc β ≤ |P.con i x₀| := hβ_le
    _ ≤ L i * tStar := hlip
    _ ≤ Lmax * R := mul_le_mul (hLmax i) htStar_le htStar_mem.1
      ((hls.2.2.1 i).le.trans (hLmax i))

/-- Interior-slack lower bound for the log-barrier minimizer `xEta`: under convexity and
`0 < η ≤ β / 2`, every constraint satisfies `-P.con i xEta ≥ η * β / (2 * m * Lmax * R)`. -/
theorem logBarrier_min_slack_ge [NeZero d] [NeZero m]
    {R β η L₀ M₀ Lmax : ℝ} {L M : Fin m → ℝ}
    {x₀ xEta : EuclideanSpace ℝ (Fin d)}
    (hdiam : P.HasBoundedDiameter R)
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hsafe : P.HasSafeStart x₀ β)
    (hconv : P.IsConvex)
    (hcon_cont : ∀ i, Continuous (P.con i))
    (hLmax₀ : L₀ ≤ Lmax) (hLmax : ∀ i, L i ≤ Lmax)
    (hη_pos : 0 < η) (hη_le : η ≤ β / 2)
    (hxEta_mem : xEta ∈ P.strictFeasibleSet)
    (hxEta_min : IsMinOn (P.logBarrier η) P.strictFeasibleSet xEta) :
    ∀ i : Fin m, η * β / (2 * (m : ℝ) * Lmax * R) ≤ -P.con i xEta := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hR_pos : 0 < R := hdiam.1
  have hβ_pos : 0 < β := hsafe.1
  have hLmax_pos : 0 < Lmax := hls.1.trans_le hLmax₀
  have hgrad_zero : P.logBarrierGrad η xEta = 0 := by
    have hgrad_at : HasGradientAt (P.logBarrier η) (P.logBarrierGrad η xEta) xEta :=
      P.hasGradientAt_logBarrier hxEta_mem
        (hls.2.2.2.2.1 xEta (P.strictFeasibleSet_subset_feasibleSet hxEta_mem))
        (fun i ↦ hls.2.2.2.2.2.1 i xEta (P.strictFeasibleSet_subset_feasibleSet hxEta_mem))
    have hlocal : IsLocalMin (P.logBarrier η) xEta :=
      hxEta_min.isLocalMin ((P.isOpen_strictFeasibleSet hcon_cont).mem_nhds hxEta_mem)
    have hfderiv_zero := hlocal.fderiv_eq_zero
    have hgrad_zero' : ∇ (P.logBarrier η) xEta = 0 := by
      simp [gradient, hfderiv_zero]
    rwa [← hgrad_at.gradient]
  have hβ_le_LR : β ≤ Lmax * R :=
    P.beta_le_maxLip_mul_diam hdiam hsafe hcon_cont hls hLmax
  by_cases hI : ∃ i : Fin m, -P.con i xEta ≤ β / 2
  · have hxEta_ne : xEta ≠ x₀ := by
      rintro rfl
      obtain ⟨i, hi⟩ := hI
      linarith [hsafe.2 i, hsafe.1]
    have hnorm_pos : 0 < ‖xEta - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxEta_ne)
    have hnorm_le : ‖xEta - x₀‖ ≤ R :=
      hdiam.2 xEta (P.strictFeasibleSet_subset_feasibleSet hxEta_mem) x₀ hsafe.mem_feasibleSet
    let sx : EuclideanSpace ℝ (Fin d) := ‖xEta - x₀‖⁻¹ • (xEta - x₀)
    have hsx_norm : ‖sx‖ = 1 := by
      simp [sx, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    have hact_inner : ∀ i ∈ P.approxActiveSet (β / 2) xEta,
        β / (2 * R) ≤ ⟪∇ (P.con i) xEta, sx⟫_ℝ := by
      intro i hi
      have hsub : P.con i xEta - P.con i x₀ ≤ ⟪∇ (P.con i) xEta, xEta - x₀⟫_ℝ :=
        sub_le_inner_gradient_of_convexOn (hconv.2 i)
          (hls.2.2.2.2.2.1 i xEta (P.strictFeasibleSet_subset_feasibleSet hxEta_mem))
      have hgap : β / 2 ≤ P.con i xEta - P.con i x₀ := by
        have hi' : -P.con i xEta ≤ β / 2 := hi
        linarith [hsafe.2 i]
      rw [show ⟪∇ (P.con i) xEta, sx⟫_ℝ = ‖xEta - x₀‖⁻¹ * ⟪∇ (P.con i) xEta, xEta - x₀⟫_ℝ by
        simp [sx, inner_smul_right]]
      calc β / (2 * R) = (β / 2) / R := by ring
        _ ≤ (β / 2) / ‖xEta - x₀‖ :=
            div_le_div_of_nonneg_left (by linarith [hsafe.1]) hnorm_pos hnorm_le
        _ ≤ ‖xEta - x₀‖⁻¹ * ⟪∇ (P.con i) xEta, xEta - x₀⟫_ℝ := by
            rw [div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left (hgap.trans hsub) (inv_nonneg.mpr hnorm_pos.le)
    have hstat_inner : ⟪∑ i : Fin m, (-P.con i xEta)⁻¹ • ∇ (P.con i) xEta, sx⟫_ℝ =
        ⟪-∇ P.obj xEta, sx⟫_ℝ / η := by
      have h0 := congrArg (fun v ↦ ⟪v, sx⟫_ℝ) hgrad_zero
      simp only [logBarrierGrad_apply, inner_add_left, inner_smul_left, inner_zero_left,
        starRingEnd_apply, star_trivial] at h0
      have h1 : η * ⟪∑ i : Fin m, (-P.con i xEta)⁻¹ • ∇ (P.con i) xEta, sx⟫_ℝ =
          ⟪-∇ P.obj xEta, sx⟫_ℝ := by
        rw [inner_neg_left]; linarith
      rw [eq_div_iff hη_pos.ne', mul_comm]; exact h1
    let A : Finset (Fin m) := Finset.univ.filter fun i ↦ -P.con i xEta ≤ β / 2
    have hA_ne : A.Nonempty := by
      obtain ⟨i₀, hi₀⟩ := hI
      exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    have hsum_split :
        (∑ i ∈ A, (-P.con i xEta)⁻¹ * ⟪∇ (P.con i) xEta, sx⟫_ℝ) =
          ⟪-∇ P.obj xEta, sx⟫_ℝ / η -
            ∑ i ∈ Finset.univ \ A, (-P.con i xEta)⁻¹ * ⟪∇ (P.con i) xEta, sx⟫_ℝ := by
      have htot : (∑ i : Fin m, (-P.con i xEta)⁻¹ * ⟪∇ (P.con i) xEta, sx⟫_ℝ) =
          ⟪-∇ P.obj xEta, sx⟫_ℝ / η := by
        rw [← hstat_inner, sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_smul_left]
      rw [← htot, ← Finset.sum_sdiff (Finset.filter_subset (fun i ↦ -P.con i xEta ≤ β / 2)
        Finset.univ)]
      ring
    have hobj_bound : ⟪-∇ P.obj xEta, sx⟫_ℝ / η ≤ Lmax / η := by
      have hgn := (P.norm_gradient_obj_le_of_strictFeasible hcon_cont hls hxEta_mem).trans hLmax₀
      have hcs : ⟪-∇ P.obj xEta, sx⟫_ℝ ≤ ‖∇ P.obj xEta‖ := by
        calc ⟪-∇ P.obj xEta, sx⟫_ℝ ≤ ‖-∇ P.obj xEta‖ * ‖sx‖ := real_inner_le_norm _ _
          _ = ‖∇ P.obj xEta‖ := by rw [norm_neg, hsx_norm, mul_one]
      exact div_le_div_of_nonneg_right (hcs.trans hgn) hη_pos.le
    have hinact_bound :
        -(∑ i ∈ Finset.univ \ A, (-P.con i xEta)⁻¹ * ⟪∇ (P.con i) xEta, sx⟫_ℝ) ≤
          ((Finset.univ \ A).card : ℝ) * (Lmax / η) := by
      rw [← Finset.sum_neg_distrib]
      calc ∑ i ∈ Finset.univ \ A, -((-P.con i xEta)⁻¹ * ⟪∇ (P.con i) xEta, sx⟫_ℝ)
          ≤ ∑ _i ∈ Finset.univ \ A, Lmax / η := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hnotA : ¬(-P.con i xEta ≤ β / 2) := fun h ↦
              (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
            have hgt : β / 2 < -P.con i xEta := lt_of_not_ge hnotA
            have hgn := P.norm_gradient_con_le_of_strictFeasible hcon_cont hls hxEta_mem i
            have hcs : |⟪∇ (P.con i) xEta, sx⟫_ℝ| ≤ Lmax := by
              calc |⟪∇ (P.con i) xEta, sx⟫_ℝ| ≤ ‖∇ (P.con i) xEta‖ * ‖sx‖ :=
                    abs_real_inner_le_norm _ _
                _ = ‖∇ (P.con i) xEta‖ := by rw [hsx_norm, mul_one]
                _ ≤ Lmax := hgn.trans (hLmax i)
            have hinv_le : (-P.con i xEta)⁻¹ ≤ η⁻¹ :=
              inv_anti₀ hη_pos (hη_le.trans hgt.le)
            calc -((-P.con i xEta)⁻¹ * ⟪∇ (P.con i) xEta, sx⟫_ℝ)
                ≤ |(-P.con i xEta)⁻¹ * ⟪∇ (P.con i) xEta, sx⟫_ℝ| := neg_le_abs _
              _ = (-P.con i xEta)⁻¹ * |⟪∇ (P.con i) xEta, sx⟫_ℝ| := by
                  rw [abs_mul, abs_of_pos (inv_pos.mpr (neg_pos.mpr (hxEta_mem i)))]
              _ ≤ η⁻¹ * Lmax := mul_le_mul hinv_le hcs (abs_nonneg _) (inv_nonneg.mpr hη_pos.le)
              _ = Lmax / η := by rw [div_eq_inv_mul, mul_comm]
        _ = ((Finset.univ \ A).card : ℝ) * (Lmax / η) := by simp
    have hrhs_le : (∑ i ∈ A, (-P.con i xEta)⁻¹ * ⟪∇ (P.con i) xEta, sx⟫_ℝ) ≤
        (m : ℝ) * Lmax / η := by
      have hcard_r : ((Finset.univ \ A).card : ℝ) + 1 ≤ (m : ℝ) := by
        have : (Finset.univ \ A).card + 1 ≤ m := by
          have h1 : (Finset.univ \ A).card + A.card = m := by
            rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A), Finset.card_fin]
          linarith [hA_ne.card_pos]
        exact_mod_cast this
      calc (∑ i ∈ A, (-P.con i xEta)⁻¹ * ⟪∇ (P.con i) xEta, sx⟫_ℝ)
          ≤ Lmax / η + ((Finset.univ \ A).card : ℝ) * (Lmax / η) := by linarith
        _ = (((Finset.univ \ A).card : ℝ) + 1) * (Lmax / η) := by ring
        _ ≤ (m : ℝ) * (Lmax / η) := mul_le_mul_of_nonneg_right hcard_r (by positivity)
        _ = (m : ℝ) * Lmax / η := by ring
    intro i
    by_cases hiA : i ∈ A
    · have hterm_le : (-P.con i xEta)⁻¹ * (β / (2 * R)) ≤
          ∑ j ∈ A, (-P.con j xEta)⁻¹ * ⟪∇ (P.con j) xEta, sx⟫_ℝ := by
        have hpos_j : ∀ j ∈ A, 0 ≤ (-P.con j xEta)⁻¹ * ⟪∇ (P.con j) xEta, sx⟫_ℝ := fun j hj ↦
          mul_nonneg (inv_nonneg.mpr (neg_pos.mpr (hxEta_mem j)).le)
            ((div_nonneg hsafe.1.le (by positivity)).trans
              (hact_inner j (Finset.mem_filter.mp hj).2))
        have hsingle := Finset.single_le_sum hpos_j hiA
        have hi_ge : (-P.con i xEta)⁻¹ * (β / (2 * R)) ≤
            (-P.con i xEta)⁻¹ * ⟪∇ (P.con i) xEta, sx⟫_ℝ :=
          mul_le_mul_of_nonneg_left (hact_inner i (Finset.mem_filter.mp hiA).2)
            (inv_nonneg.mpr (neg_pos.mpr (hxEta_mem i)).le)
        exact hi_ge.trans hsingle
      have hcomb : (-P.con i xEta)⁻¹ * (β / (2 * R)) ≤ (m : ℝ) * Lmax / η :=
        hterm_le.trans hrhs_le
      have hcon_pos : 0 < -P.con i xEta := neg_pos.mpr (hxEta_mem i)
      rw [inv_mul_le_iff₀ hcon_pos] at hcomb
      rw [div_le_iff₀ (by positivity)]
      have hcomb' : β / (2 * R) ≤ -P.con i xEta * ((m : ℝ) * Lmax / η) := by linarith
      have hmul_comb : (β / (2 * R)) * (2 * R * η) ≤
          (-P.con i xEta * ((m : ℝ) * Lmax / η)) * (2 * R * η) :=
        mul_le_mul_of_nonneg_right hcomb' (by positivity)
      have hlhs_eq : (β / (2 * R)) * (2 * R * η) = η * β := by field_simp [hR_pos.ne']
      have hrhs_eq : (-P.con i xEta * ((m : ℝ) * Lmax / η)) * (2 * R * η) =
          -P.con i xEta * (2 * (m : ℝ) * Lmax * R) := by field_simp [hη_pos.ne']
      linarith
    · have hnot : ¬(-P.con i xEta ≤ β / 2) := fun h ↦
        hiA (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      have hgt : β / 2 < -P.con i xEta := lt_of_not_ge hnot
      have hm1 : (1 : ℝ) ≤ m := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne m))
      have hratio : η * β / (2 * (m : ℝ) * Lmax * R) ≤ β / 2 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]
        calc η * β * 2 = 2 * (η * β) := by ring
          _ ≤ 2 * (η * (Lmax * R)) := by gcongr
          _ ≤ 2 * ((β / 2) * (Lmax * R)) := by gcongr
          _ = β * (1 * (Lmax * R)) := by ring
          _ ≤ β * ((m : ℝ) * (Lmax * R)) := by gcongr
          _ = β * (2 * (m : ℝ) * Lmax * R) / 2 := by ring
          _ ≤ β * (2 * (m : ℝ) * Lmax * R) := half_le_self (by positivity)
      exact hratio.trans hgt.le
  · push Not at hI
    intro i
    have hgt := hI i
    have hm1 : (1 : ℝ) ≤ m := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne m))
    have hratio : η * β / (2 * (m : ℝ) * Lmax * R) ≤ β / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      calc η * β * 2 = 2 * (η * β) := by ring
        _ ≤ 2 * (η * (Lmax * R)) := by gcongr
        _ ≤ 2 * ((β / 2) * (Lmax * R)) := by gcongr
        _ = β * (1 * (Lmax * R)) := by ring
        _ ≤ β * ((m : ℝ) * (Lmax * R)) := by gcongr
        _ = β * (2 * (m : ℝ) * Lmax * R) / 2 := by ring
        _ ≤ β * (2 * (m : ℝ) * Lmax * R) := half_le_self (by positivity)
    exact hratio.trans hgt.le

/-- **Convex barrier-to-objective connection (`lemma:connection`)**: in the convex setting,
if `0 < η ≤ β / 2`, `xEta` minimizes `P.logBarrier η` on `P.strictFeasibleSet`, `xStar` is
feasible, and `P.logBarrier η xHat - P.logBarrier η xEta ≤ η` for `xHat ∈ P.strictFeasibleSet`,
then `P.obj xHat - P.obj xStar ≤ η * (m + 1) + η * m * log(2 * m * Lmax * R * βHat / (η * β))`
whenever `-P.con i x ≤ βHat` on `P.feasibleSet` and `L₀, L i ≤ Lmax`. -/
theorem obj_sub_min_le_of_logBarrier_sub_le [NeZero d] [NeZero m]
    {R β η L₀ M₀ Lmax βHat : ℝ} {L M : Fin m → ℝ}
    {x₀ xEta xStar xHat : EuclideanSpace ℝ (Fin d)}
    (hdiam : P.HasBoundedDiameter R)
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hsafe : P.HasSafeStart x₀ β)
    (hconv : P.IsConvex)
    (hcon_cont : ∀ i, Continuous (P.con i))
    (hLmax₀ : L₀ ≤ Lmax) (hLmax : ∀ i, L i ≤ Lmax)
    (hβHat_pos : 0 < βHat) (hβHat : ∀ i, ∀ x ∈ P.feasibleSet, -P.con i x ≤ βHat)
    (hη_pos : 0 < η) (hη_le : η ≤ β / 2)
    (hxEta_mem : xEta ∈ P.strictFeasibleSet)
    (hxEta_min : IsMinOn (P.logBarrier η) P.strictFeasibleSet xEta)
    (hxStar_mem : xStar ∈ P.feasibleSet)
    (hxHat_mem : xHat ∈ P.strictFeasibleSet)
    (hxHat_sub : P.logBarrier η xHat - P.logBarrier η xEta ≤ η) :
    P.obj xHat - P.obj xStar ≤
      η * ((m : ℝ) + 1) +
        η * (m : ℝ) * Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hR_pos : 0 < R := hdiam.1
  have hβ_pos : 0 < β := hsafe.1
  have hLmax_pos : 0 < Lmax := hls.1.trans_le hLmax₀
  have hgrad_zero : P.logBarrierGrad η xEta = 0 := by
    have hgrad_at : HasGradientAt (P.logBarrier η) (P.logBarrierGrad η xEta) xEta :=
      P.hasGradientAt_logBarrier hxEta_mem
        (hls.2.2.2.2.1 xEta (P.strictFeasibleSet_subset_feasibleSet hxEta_mem))
        (fun i ↦ hls.2.2.2.2.2.1 i xEta (P.strictFeasibleSet_subset_feasibleSet hxEta_mem))
    have hlocal : IsLocalMin (P.logBarrier η) xEta :=
      hxEta_min.isLocalMin ((P.isOpen_strictFeasibleSet hcon_cont).mem_nhds hxEta_mem)
    have hfderiv_zero := hlocal.fderiv_eq_zero
    have hgrad_zero' : ∇ (P.logBarrier η) xEta = 0 := by
      simp [gradient, hfderiv_zero]
    rwa [← hgrad_at.gradient]
  have hxEta_slack : ∀ i : Fin m, η * β / (2 * (m : ℝ) * Lmax * R) ≤ -P.con i xEta :=
    P.logBarrier_min_slack_ge hdiam hls hsafe hconv hcon_cont hLmax₀ hLmax hη_pos hη_le
      hxEta_mem hxEta_min
  have hobj_hat_eta : P.obj xHat - P.obj xEta ≤
      η + η * (m : ℝ) * Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β)) := by
    have hlog_bound : ∀ i : Fin m,
        Real.log (-P.con i xHat) - Real.log (-P.con i xEta) ≤
          Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β)) := fun i ↦ by
      have hxH_pos : 0 < -P.con i xHat := neg_pos.mpr (hxHat_mem i)
      have hxE_pos : 0 < -P.con i xEta := neg_pos.mpr (hxEta_mem i)
      rw [← Real.log_div hxH_pos.ne' hxE_pos.ne']
      apply Real.log_le_log (div_pos hxH_pos hxE_pos)
      rw [div_le_div_iff₀ hxE_pos (by positivity)]
      have h1 : -P.con i xHat ≤ βHat :=
        hβHat i xHat (P.strictFeasibleSet_subset_feasibleSet hxHat_mem)
      have h2 : η * β / (2 * (m : ℝ) * Lmax * R) ≤ -P.con i xEta := hxEta_slack i
      rw [div_le_iff₀ (by positivity)] at h2
      calc -P.con i xHat * (η * β) ≤ βHat * (η * β) := by gcongr
        _ = (η * β) * βHat := by ring
        _ ≤ (-P.con i xEta * (2 * (m : ℝ) * Lmax * R)) * βHat := by gcongr
        _ = 2 * (m : ℝ) * Lmax * R * βHat * -P.con i xEta := by ring
    have hsum_log :
        ∑ i : Fin m, (Real.log (-P.con i xHat) - Real.log (-P.con i xEta)) ≤
          (m : ℝ) * Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β)) := by
      calc ∑ i : Fin m, (Real.log (-P.con i xHat) - Real.log (-P.con i xEta))
          ≤ ∑ _i : Fin m, Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β)) :=
            Finset.sum_le_sum fun i _ ↦ hlog_bound i
        _ = (m : ℝ) * Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β)) := by simp
    have hxHat_sub' :
        P.obj xHat - P.obj xEta +
          η * ∑ i : Fin m, (-Real.log (-P.con i xHat) - -Real.log (-P.con i xEta)) ≤ η := by
      have heq : P.logBarrier η xHat - P.logBarrier η xEta =
          P.obj xHat - P.obj xEta +
            η * ∑ i : Fin m, (-Real.log (-P.con i xHat) - -Real.log (-P.con i xEta)) := by
        simp only [logBarrier_apply, Finset.sum_sub_distrib]; ring
      linarith
    have heq2 : ∑ i : Fin m, (-Real.log (-P.con i xHat) - -Real.log (-P.con i xEta)) =
        -(∑ i : Fin m, (Real.log (-P.con i xHat) - Real.log (-P.con i xEta))) := by
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq2, mul_neg] at hxHat_sub'
    nlinarith [hη_pos]
  have hobj_eta_star : P.obj xEta - P.obj xStar ≤ (m : ℝ) * η := by
    let lamStar : Fin m → ℝ := fun i ↦ η / (-P.con i xEta)
    have hlam_nonneg : ∀ i, 0 ≤ lamStar i := fun i ↦
      div_nonneg hη_pos.le (neg_pos.mpr (hxEta_mem i)).le
    have hL_conv : ConvexOn ℝ Set.univ (fun x ↦ P.lagrangian x lamStar) := by
      refine hconv.1.add ?_
      have hterm : ∀ i : Fin m, ConvexOn ℝ Set.univ (fun x ↦ lamStar i * P.con i x) := fun i ↦
        (hconv.2 i).smul (hlam_nonneg i)
      have hsum_s : ∀ s : Finset (Fin m),
          ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, lamStar i * P.con i x) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simpa using convexOn_const (0 : ℝ) convex_univ
        | insert a s ha ih =>
          have hadd := (hterm a).add ih
          refine ⟨convex_univ, fun x hx y hy a₁ b₁ ha₁ hb₁ hab ↦ ?_⟩
          have h2 := hadd.2 hx hy ha₁ hb₁ hab
          simpa only [Pi.add_apply, Finset.sum_insert ha, smul_eq_mul] using h2
      exact hsum_s Finset.univ
    have hxEta_feas : xEta ∈ P.feasibleSet := P.strictFeasibleSet_subset_feasibleSet hxEta_mem
    have hL_diff : DifferentiableAt ℝ (fun x ↦ P.lagrangian x lamStar) xEta :=
      (P.hasGradientAt_lagrangian lamStar (hls.2.2.2.2.1 xEta hxEta_feas)
        (fun i ↦ hls.2.2.2.2.2.1 i xEta hxEta_feas)).differentiableAt
    have hL_grad : ∇ (fun x ↦ P.lagrangian x lamStar) xEta = 0 := by
      rw [P.gradient_lagrangian_eq lamStar (hls.2.2.2.2.1 xEta hxEta_feas)
        (fun i ↦ hls.2.2.2.2.2.1 i xEta hxEta_feas)]
      simpa [lamStar, logBarrierGrad_apply, Finset.smul_sum, smul_smul, div_eq_mul_inv] using
        hgrad_zero
    have hL_le : P.lagrangian xEta lamStar ≤ P.lagrangian xStar lamStar := by
      have hsub := sub_le_inner_gradient_of_convexOn (x := xStar) (y := xEta) hL_conv hL_diff
      rw [hL_grad, inner_zero_left] at hsub
      linarith
    have hL_eta : P.lagrangian xEta lamStar = P.obj xEta - (m : ℝ) * η := by
      have hsum : ∑ i : Fin m, lamStar i * P.con i xEta = -(m : ℝ) * η := by
        calc ∑ i : Fin m, lamStar i * P.con i xEta
            = ∑ _i : Fin m, -η := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hne : -P.con i xEta ≠ 0 := (neg_pos.mpr (hxEta_mem i)).ne'
              dsimp only [lamStar]
              calc (η / -P.con i xEta) * P.con i xEta
                  = -(η / -P.con i xEta * -P.con i xEta) := by ring
                _ = -η := by rw [div_mul_cancel₀ _ hne]
          _ = -(m : ℝ) * η := by simp
      simp [lagrangian_apply, hsum, sub_eq_add_neg]
    have hL_star : P.lagrangian xStar lamStar ≤ P.obj xStar := by
      have hnonpos : ∑ i : Fin m, lamStar i * P.con i xStar ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam_nonneg i) (hxStar_mem i)
      simp only [lagrangian_apply]; linarith
    linarith
  linarith

end ConvexityAndMinima

/-! ### Concrete `[Nontrivial]` Sanity Check on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Positive intended-domain witness on `EuclideanSpace ℝ (Fin 2)`: minimizing `x ↦ x 0` over
the unit disk `‖x‖² - 1 ≤ 0` jointly satisfies `HasBoundedDiameter 2`, `HasSafeStart 0 1`,
`HasLipSmoothOn P.feasibleSet 1 1 (fun _ ↦ 2) (fun _ ↦ 2)`, `IsConvex`, and
`HasExtendedMFCQ 1 (1/2) (1/8)`, with `0 ∈ strictFeasibleSet` and `‖logBarrierGrad (1/2) 0‖ = 1`.
-/
theorem exists_barrierProgram_fin2_witness :
    ∃ (P : BarrierProgram 2 1) (x₀ : EuclideanSpace ℝ (Fin 2)),
      P.HasBoundedDiameter 2 ∧ P.HasSafeStart x₀ 1 ∧
      P.HasLipSmoothOn P.feasibleSet 1 1 (fun _ ↦ 2) (fun _ ↦ 2) ∧
      P.IsConvex ∧ P.HasExtendedMFCQ 1 (1 / 2) (1 / 8) ∧
      x₀ ∈ P.strictFeasibleSet ∧ ‖P.logBarrierGrad (1 / 2) x₀‖ ≤ 1 := by
  let P : BarrierProgram 2 1 := ⟨fun x ↦ x 0, fun _ x ↦ ‖x‖ ^ 2 - 1⟩
  have hfeas_norm : ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ P.feasibleSet ↔ ‖x‖ ≤ 1 := fun x ↦ by
    simp only [mem_feasibleSet_iff, P]
    constructor
    · intro h
      have h1 : ‖x‖ ^ 2 ≤ 1 := by linarith [h 0]
      nlinarith [norm_nonneg x]
    · intro h _
      nlinarith [norm_nonneg x]
  have hdiam : P.HasBoundedDiameter 2 := ⟨by norm_num, fun x hx y hy ↦ by
    have hx1 := (hfeas_norm x).mp hx
    have hy1 := (hfeas_norm y).mp hy
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 1 + 1 := add_le_add hx1 hy1
      _ = 2 := by norm_num⟩
  have hsafe : P.HasSafeStart (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨one_pos, fun _ ↦ by simp [P]⟩
  have hconv_obj : ConvexOn ℝ Set.univ P.obj :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ).convexOn
      convex_univ
  have hconv_con : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 - 1) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
            Real.norm_of_nonneg hb]
    have hsq : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
          a * b * (‖x‖ - ‖y‖) ^ 2 := by
        have hb' : b = 1 - a := by linarith
        subst hb'; ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (‖x‖ - ‖y‖)]
    have hnn : 0 ≤ a * ‖x‖ + b * ‖y‖ := by positivity
    have hle_sq : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hnorm 2]
    change ‖a • x + b • y‖ ^ 2 - 1 ≤ a * (‖x‖ ^ 2 - 1) + b * (‖y‖ ^ 2 - 1)
    nlinarith
  have hconv : P.IsConvex := ⟨hconv_obj, fun _ ↦ hconv_con⟩
  have hdiff_obj : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasGradientAt P.obj (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.congr_fderiv ?_
    ext v; simp [EuclideanSpace.inner_single_left]
  have hdiff_sq : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 - 1) ((2 : ℝ) • innerSL ℝ x) x :=
    fun x ↦ by
      have h1 := HasFDerivAt.norm_sq (hasFDerivAt_id x)
      refine (h1.sub_const 1).congr_fderiv ?_
      ext v; simp
  have hgrad_sq : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 - 1) ((2 : ℝ) • x) x :=
    fun x ↦ by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (hdiff_sq x).congr_fderiv ?_
      ext v; simp
  have hls : P.HasLipSmoothOn P.feasibleSet 1 1 (fun _ ↦ 2) (fun _ ↦ 2) := by
    refine ⟨one_pos, one_pos, fun _ ↦ two_pos, fun _ ↦ two_pos,
      fun x _ ↦ (hdiff_obj x).differentiableAt,
      fun _ x _ ↦ (hdiff_sq x).differentiableAt,
      fun x _ y _ ↦ ?_, fun _ x hx y hy ↦ ?_,
      fun x _ y _ ↦ ?_, fun _ x _ y _ ↦ ?_⟩
    · have hproj : |x 0 - y 0| ≤ ‖x - y‖ := by
        have h := PiLp.norm_apply_le (x - y) 0
        simpa [Real.norm_eq_abs] using h
      simpa [P] using hproj
    · have hx1 := (hfeas_norm x).mp hx
      have hy1 := (hfeas_norm y).mp hy
      have hdiff_norm : |‖x‖ ^ 2 - ‖y‖ ^ 2| = (‖x‖ + ‖y‖) * |‖x‖ - ‖y‖| := by
        rw [show ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖) by ring, abs_mul,
          abs_of_nonneg (by positivity)]
      calc |P.con 0 x - P.con 0 y| = |‖x‖ ^ 2 - ‖y‖ ^ 2| := by simp [P]
        _ = (‖x‖ + ‖y‖) * |‖x‖ - ‖y‖| := hdiff_norm
        _ ≤ (1 + 1) * ‖x - y‖ := mul_le_mul (add_le_add hx1 hy1)
            (abs_norm_sub_norm_le x y) (abs_nonneg _) (by positivity)
        _ = 2 * ‖x - y‖ := by norm_num
    · rw [(hdiff_obj x).gradient, (hdiff_obj y).gradient, sub_self, norm_zero]
      exact mul_nonneg zero_le_one (norm_nonneg _)
    · rw [(hgrad_sq x).gradient, (hgrad_sq y).gradient, ← smul_sub, norm_smul,
        Real.norm_of_nonneg zero_le_two]
  have hdiff : ∀ (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)),
      x ∈ P.feasibleSet → DifferentiableAt ℝ (P.con i) x :=
    fun _ x _ ↦ (hdiff_sq x).differentiableAt
  have hmfcq := P.hasExtendedMFCQ_of_convex hdiam hsafe hconv hdiff
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)
  have hmfcq' : P.HasExtendedMFCQ 1 (1 / 2) (1 / 8) := by
    convert hmfcq using 1; norm_num
  refine ⟨P, 0, hdiam, hsafe, hls, hconv, hmfcq', hsafe.mem_strictFeasibleSet, ?_⟩
  rw [logBarrierGrad_apply]
  have hgrad0 : ∇ (P.con 0) 0 = 0 := by simpa [P] using (hgrad_sq 0).gradient
  have hsum_zero : (∑ i : Fin 1, (-P.con i 0)⁻¹ • ∇ (P.con i) 0) = 0 := by
    have : ∀ i : Fin 1, ∇ (P.con i) 0 = 0 := fun i ↦ by fin_cases i; exact hgrad0
    simp [this]
  rw [hsum_zero, smul_zero, add_zero, (hdiff_obj 0).gradient, PiLp.norm_single, norm_one]

end Witness

end BarrierProgram

end Papers.arxiv_2207_10415
