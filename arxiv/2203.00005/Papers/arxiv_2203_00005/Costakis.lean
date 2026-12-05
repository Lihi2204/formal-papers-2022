module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Tsirivas, "Uniform convergence of
   translation operators", arXiv:2203.00005, https://arxiv.org/abs/2203.00005. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.DerivedSet
public import Mathlib.Topology.GDelta.Basic
public import Papers.arxiv_2203_00005.Defs

import PaperLib.Analysis.Complex.IsolatedSingularity
import PaperLib.Analysis.Complex.RationalApproximation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Sequences
import TauCeti.Topology.FilledHull

/-!
# Costakis's Theorem and Orbit Consequences for `arXiv:2203.00005v1`

This module formalizes Costakis's $G_\delta$ density theorem for `costakisUniversalSet`, the
existence of infinitely many solutions for constant entire targets, and the orbit/derived-set
identities and reductions from the introduction of Nikolaos Tsirivas, *Uniform convergence of
translation operators*, `arXiv:2203.00005v1`, under standard Lean axioms:

1. **Costakis's universal constant-approximation theorem**:
   `isGδ_costakisUniversalSet`, `dense_costakisUniversalSet`, and
   `isGδ_and_dense_costakisUniversalSet` (together with `Filter.cocompact ℂ` variants) show via
   Runge's polynomial approximation theorem and the Baire category theorem on
   `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)` that `costakisUniversalSet lam` is dense $G_\delta$.
2. **Infinitely many solutions for constant targets**:
   `infinite_costakisUniversalSet_sdiff_constantEntireSet`,
   `costakisUniversalSet_subset_entireUniformTransSet_const`,
   `infinite_entireUniformTransSet_of_mem_constantEntireSet`, and
   `infinite_solutions_compactOpenRho_of_mem_constantEntireSet`.
3. **Orbit identities and reduction to uniform arc-translate limits**:
   `iUnion_arcOrbit_inter_liftedEntireRange_eq`,
   `liftedConstantSet_subset_iUnion_derivedSet_arcOrbit_inter`, and
   `exists_sub_seq_mem_uniformTransSet_of_mem_arcOrbit_inter_derivedSet` (plus the bundled
   `entireUniformTransSet` counterpart).

## Main declarations

* `Papers.arxiv_2203_00005.isGδ_costakisUniversalSet`,
  `Papers.arxiv_2203_00005.dense_costakisUniversalSet`,
  `Papers.arxiv_2203_00005.dense_costakisUniversalSet_cocompact`,
  `Papers.arxiv_2203_00005.isGδ_and_dense_costakisUniversalSet`,
  `Papers.arxiv_2203_00005.isGδ_and_dense_costakisUniversalSet_cocompact`
* `Papers.arxiv_2203_00005.infinite_costakisUniversalSet_sdiff_constantEntireSet`,
  `Papers.arxiv_2203_00005.infinite_costakisUniversalSet`,
  `Papers.arxiv_2203_00005.costakisUniversalSet_subset_entireUniformTransSet_const`,
  `Papers.arxiv_2203_00005.infinite_entireUniformTransSet_of_mem_constantEntireSet`,
  `Papers.arxiv_2203_00005.infinite_solutions_compactOpenRho_of_mem_constantEntireSet`
* `Papers.arxiv_2203_00005.iUnion_arcOrbit_inter_liftedEntireRange_eq`,
  `Papers.arxiv_2203_00005.liftedConstantSet_subset_iUnion_derivedSet_arcOrbit_inter`,
  `Papers.arxiv_2203_00005.exists_sub_seq_mem_uniformTransSet_of_mem_arcOrbit_inter_derivedSet`,
  `Papers.arxiv_2203_00005.exists_mem_entireUniformTransSet_of_mem_arcOrbit_inter_derivedSet`

## Source correspondence

In `main.tex`:

* Abstract and  (lines 145–146 and 206–210): `isGδ_costakisUniversalSet`,
  `dense_costakisUniversalSet`, `isGδ_and_dense_costakisUniversalSet`,
  `infinite_entireUniformTransSet_of_mem_constantEntireSet`,
  `infinite_solutions_compactOpenRho_of_mem_constantEntireSet`.
*  orbit identities (equations on lines 234 and 238):
  `iUnion_arcOrbit_inter_liftedEntireRange_eq`,
  `liftedConstantSet_subset_iUnion_derivedSet_arcOrbit_inter`,
  `exists_sub_seq_mem_uniformTransSet_of_mem_arcOrbit_inter_derivedSet`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set TopologicalSpace Topology

namespace Papers.arxiv_2203_00005

/-! ### Section 1: Costakis's Universal Constant-Approximation Theorem -/

section CostakisTheorem

private structure CostakisIdx where
  q₁ : ℚ
  q₂ : ℚ
  qθ : ℚ
  c : ℚ × ℚ
  k : ℕ
  hq₁_pos : 0 < q₁
  hq₁_lt : q₁ < q₂
  hqθ_pos : 0 < qθ
  hqθ_lt : qθ < 1

private instance : Countable CostakisIdx := by
  refine Function.Injective.countable
    (f := fun i : CostakisIdx ↦ (i.q₁, i.q₂, i.qθ, i.c, i.k)) fun a b h ↦ ?_
  rcases a with ⟨_, _, _, _, _, _, _, _, _⟩
  rcases b with ⟨_, _, _, _, _, _, _, _, _⟩
  simp_all

private noncomputable def costakisTarget (idx : CostakisIdx) : ℂ :=
  (idx.c.1 : ℂ) + (idx.c.2 : ℂ) * Complex.I

private noncomputable def costakisBox (idx : CostakisIdx) : Set (ℝ × ℝ × ℂ) :=
  Set.Icc (idx.q₁ : ℝ) (idx.q₂ : ℝ) ×ˢ
    (Set.Icc (0 : ℝ) (idx.qθ : ℝ) ×ˢ Metric.closedBall (0 : ℂ) (idx.k : ℝ))

private noncomputable def costakisShift (w : ℂ) (p : ℝ × ℝ × ℂ) : ℂ :=
  p.2.2 + w * (p.1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p.2.1 : ℂ))

private def costakisOpenSlice (lam : ℕ → ℂ) (idx : CostakisIdx) (n : ℕ) :
    Set (TauCeti.holomorphicFunctions (⊤ : Opens ℂ)) :=
  {f | ∀ p ∈ costakisBox idx,
    ‖TauCeti.HolomorphicFunctions.extend f (costakisShift (lam n) p) - costakisTarget idx‖ <
      (1 : ℝ) / ((idx.k : ℝ) + 1)}

private def costakisOpenSet (lam : ℕ → ℂ) (idx : CostakisIdx) :
    Set (TauCeti.holomorphicFunctions (⊤ : Opens ℂ)) :=
  ⋃ n : ℕ, costakisOpenSlice lam idx n

private lemma isCompact_costakisBox (idx : CostakisIdx) : IsCompact (costakisBox idx) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) (idx.k : ℝ)))

private lemma nonempty_costakisBox (idx : CostakisIdx) : (costakisBox idx).Nonempty := by
  refine ⟨((idx.q₁ : ℝ), (0 : ℝ), (0 : ℂ)), ?_⟩
  refine ⟨⟨le_rfl, Rat.cast_le.mpr idx.hq₁_lt.le⟩, ⟨⟨le_rfl, ?_⟩, ?_⟩⟩
  · exact Rat.cast_nonneg.mpr idx.hqθ_pos.le
  · simp [Metric.mem_closedBall]

private lemma costakisUniversalSet_eq_iInter (lam : ℕ → ℂ) :
    costakisUniversalSet lam = ⋂ idx : CostakisIdx, costakisOpenSet lam idx := by
  ext f
  simp only [mem_costakisUniversalSet_iff, Set.mem_iInter, costakisOpenSet, Set.mem_iUnion,
    costakisOpenSlice, Set.mem_ofPred_eq]
  constructor
  · intro hf idx
    obtain ⟨m, hm_range, hm_lim⟩ := hf (idx.q₁ : ℝ) (idx.q₂ : ℝ)
      (Rat.cast_pos.mpr idx.hq₁_pos) (Rat.cast_lt.mpr idx.hq₁_lt) (idx.qθ : ℝ)
      ⟨Rat.cast_pos.mpr idx.hqθ_pos, by exact_mod_cast idx.hqθ_lt⟩ (costakisTarget idx)
    have hε : (0 : ℝ) < 1 / ((idx.k : ℝ) + 1) := by positivity
    have hL := hm_lim (Metric.closedBall (0 : ℂ) (idx.k : ℝ))
      (isCompact_closedBall (0 : ℂ) (idx.k : ℝ))
    obtain ⟨j, hj⟩ := (Metric.tendstoUniformlyOn_iff.mp hL _ hε).exists
    obtain ⟨n, hn⟩ := hm_range j
    refine ⟨n, fun p hp ↦ ?_⟩
    have hd := hj p hp
    rwa [dist_comm, dist_eq_norm, ← hn] at hd
  · intro hf x y hx_pos hxy θ hθ α
    obtain ⟨q₁, hq₁_pos, hq₁_lt⟩ := exists_rat_btwn hx_pos
    obtain ⟨q₂, hy_lt⟩ := exists_rat_gt y
    obtain ⟨qθ, hθ_lt, hqθ_lt⟩ := exists_rat_btwn hθ.2
    have hq₁_pos_q : (0 : ℚ) < q₁ := Rat.cast_pos.mp hq₁_pos
    have hq₁_lt_q : q₁ < q₂ := Rat.cast_lt.mp (hq₁_lt.trans (hxy.trans hy_lt))
    have hqθ_pos_q : (0 : ℚ) < qθ := Rat.cast_pos.mp (hθ.1.trans hθ_lt)
    have hqθ_lt_q : qθ < 1 := by exact_mod_cast hqθ_lt
    have hex_c : ∀ k : ℕ, ∃ c : ℚ × ℚ,
        ‖((c.1 : ℂ) + (c.2 : ℂ) * Complex.I) - α‖ < 1 / (2 * ((k : ℝ) + 1)) := by
      intro k
      let δ : ℝ := 1 / (4 * ((k : ℝ) + 1))
      have hδ : 0 < δ := by positivity
      obtain ⟨a, ha₁, ha₂⟩ := exists_rat_btwn (show α.re - δ < α.re + δ by linarith)
      obtain ⟨b, hb₁, hb₂⟩ := exists_rat_btwn (show α.im - δ < α.im + δ by linarith)
      refine ⟨(a, b), ?_⟩
      have hdiff : ((a : ℂ) + (b : ℂ) * Complex.I) - α =
          (((a : ℝ) - α.re : ℝ) : ℂ) + (((b : ℝ) - α.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [hdiff]
      calc ‖(((a : ℝ) - α.re : ℝ) : ℂ) + (((b : ℝ) - α.im : ℝ) : ℂ) * Complex.I‖
          ≤ ‖(((a : ℝ) - α.re : ℝ) : ℂ)‖ +
              ‖(((b : ℝ) - α.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |(a : ℝ) - α.re| + |(b : ℝ) - α.im| := by
            simp only [Complex.norm_mul, Complex.norm_I, mul_one]
            rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        _ < δ + δ := add_lt_add (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩)
            (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩)
        _ = 1 / (2 * ((k : ℝ) + 1)) := by dsimp [δ]; field_simp; ring
    choose c hc using hex_c
    let idx : ℕ → CostakisIdx := fun k ↦
      ⟨q₁, q₂, qθ, c k, 2 * k + 1, hq₁_pos_q, hq₁_lt_q, hqθ_pos_q, hqθ_lt_q⟩
    choose n hn using fun k ↦ hf (idx k)
    refine ⟨fun k ↦ lam (n k), fun k ↦ ⟨n k, rfl⟩, fun L hL ↦ ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨R, hLR⟩ := hL.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨K₀, hK₀⟩ := exists_nat_ge R
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
    refine eventually_atTop.mpr ⟨max K₀ N₀, fun k hk p hp ↦ ?_⟩
    have hK₀k : K₀ ≤ k := (le_max_left K₀ N₀).trans hk
    have hN₀k : N₀ ≤ k := (le_max_right K₀ N₀).trans hk
    have hp_box : p ∈ costakisBox (idx k) := by
      refine ⟨⟨hq₁_lt.le.trans hp.1.1, hp.1.2.trans hy_lt.le⟩,
        ⟨⟨hp.2.1.1, hp.2.1.2.trans hθ_lt.le⟩, ?_⟩⟩
      have hzR := hLR hp.2.2
      refine Metric.closedBall_subset_closedBall ?_ hzR
      have hk_le : (K₀ : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K₀ ≤ 2 * k + 1)
      exact hK₀.trans hk_le
    have h1 := hn k p hp_box
    have h2 := hc k
    have hcast : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + 1) := by push_cast; ring
    have hk_le' : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) := by gcongr
    rw [dist_comm, dist_eq_norm]
    calc ‖TauCeti.HolomorphicFunctions.extend f (costakisShift (lam (n k)) p) - α‖
        = ‖(TauCeti.HolomorphicFunctions.extend f (costakisShift (lam (n k)) p) -
              costakisTarget (idx k)) + (costakisTarget (idx k) - α)‖ := by ring_nf
      _ ≤ ‖TauCeti.HolomorphicFunctions.extend f (costakisShift (lam (n k)) p) -
              costakisTarget (idx k)‖ + ‖costakisTarget (idx k) - α‖ := norm_add_le _ _
      _ < 1 / (((2 * k + 1 : ℕ) : ℝ) + 1) + 1 / (2 * ((k : ℝ) + 1)) := add_lt_add h1 h2
      _ = 1 / ((k : ℝ) + 1) := by rw [hcast]; field_simp; ring
      _ ≤ 1 / ((N₀ : ℝ) + 1) := hk_le'
      _ < ε := hN₀

private lemma isOpen_costakisOpenSet (lam : ℕ → ℂ) (idx : CostakisIdx) :
    IsOpen (costakisOpenSet lam idx) := by
  refine isOpen_iUnion fun n ↦ isOpen_iff_mem_nhds.mpr fun f hf ↦ ?_
  have hf_cont := (TauCeti.HolomorphicFunctions.differentiable_extend f).continuous
  have hshift_cont : Continuous (costakisShift (lam n)) := by unfold costakisShift; fun_prop
  let ψ : ℝ × ℝ × ℂ → ℝ := fun p ↦
    ‖TauCeti.HolomorphicFunctions.extend f (costakisShift (lam n) p) - costakisTarget idx‖
  have hψ_cont : Continuous ψ := ((hf_cont.comp hshift_cont).sub continuous_const).norm
  have hbox_comp := isCompact_costakisBox idx
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ :=
    hbox_comp.exists_isMaxOn (nonempty_costakisBox idx) hψ_cont.continuousOn
  set tol : ℝ := 1 / ((idx.k : ℝ) + 1)
  have hM_lt : ψ p₀ < tol := hf p₀ hp₀_mem
  set δ : ℝ := tol - ψ p₀
  have hδ : 0 < δ := sub_pos.mpr hM_lt
  obtain ⟨S, hS_ball⟩ := (hbox_comp.image hshift_cont).isBounded.subset_closedBall (0 : ℂ)
  set S' : ℝ := max S 0
  have hS'_sub : costakisShift (lam n) '' costakisBox idx ⊆ Metric.closedBall (0 : ℂ) S' :=
    hS_ball.trans (Metric.closedBall_subset_closedBall (le_max_left S 0))
  have hid : Tendsto (fun g : TauCeti.holomorphicFunctions (⊤ : Opens ℂ) ↦ g) (𝓝 f) (𝓝 f) :=
    tendsto_id
  have hunif := (TauCeti.HolomorphicFunctions.tendsto_entire_iff_forall_closedBall.mp hid)
    S' (le_max_right S 0)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif δ hδ] with g hg p hp
  have hp_ball : costakisShift (lam n) p ∈ Metric.closedBall (0 : ℂ) S' :=
    hS'_sub ⟨p, hp, rfl⟩
  have hdist : ‖TauCeti.HolomorphicFunctions.extend g (costakisShift (lam n) p) -
      TauCeti.HolomorphicFunctions.extend f (costakisShift (lam n) p)‖ < δ := by
    simpa only [dist_eq_norm, norm_sub_rev] using hg (costakisShift (lam n) p) hp_ball
  have hle : ψ p ≤ ψ p₀ := hp₀_max hp
  calc ‖TauCeti.HolomorphicFunctions.extend g (costakisShift (lam n) p) - costakisTarget idx‖
      = ‖(TauCeti.HolomorphicFunctions.extend g (costakisShift (lam n) p) -
            TauCeti.HolomorphicFunctions.extend f (costakisShift (lam n) p)) +
          (TauCeti.HolomorphicFunctions.extend f (costakisShift (lam n) p) -
            costakisTarget idx)‖ := by ring_nf
    _ ≤ ‖TauCeti.HolomorphicFunctions.extend g (costakisShift (lam n) p) -
            TauCeti.HolomorphicFunctions.extend f (costakisShift (lam n) p)‖ + ψ p :=
        norm_add_le _ _
    _ < δ + ψ p₀ := add_lt_add_of_lt_of_le hdist hle
    _ = tol := sub_add_cancel tol (ψ p₀)

private noncomputable def annularBox (w : ℂ) (ρ₁ ρ₂ τ₁ τ₂ : ℝ) : Set ℂ :=
  (fun p : ℝ × ℝ ↦ w * (p.1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ))) ''
    (Set.Icc ρ₁ ρ₂ ×ˢ Set.Icc τ₁ τ₂)

private lemma isCompact_annularBox (w : ℂ) (ρ₁ ρ₂ τ₁ τ₂ : ℝ) :
    IsCompact (annularBox w ρ₁ ρ₂ τ₁ τ₂) :=
  (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

private lemma exp_two_pi_I_mul_eq_iff (a b : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ)) ↔ ∃ m : ℤ, a - b = m := by
  constructor
  · intro hexp
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * ((a - b : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub,
        div_eq_one_iff_eq (Complex.exp_ne_zero _)]
      exact hexp
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp1
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hc : ((a - b : ℝ) : ℂ) = (m : ℂ) := mul_left_cancel₀ h2piI (by linear_combination hm)
    exact ⟨m, by exact_mod_cast hc⟩
  · rintro ⟨m, hm⟩
    have hdiff : 2 * Real.pi * Complex.I * (a : ℂ) =
        2 * Real.pi * Complex.I * (b : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
      have hm' : (a : ℂ) - (b : ℂ) = (m : ℂ) := by exact_mod_cast hm
      linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hm'
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma norm_exp_two_pi_I (t : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I
    by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma filledHull_closedBall_union_annularBox {R₁ q₁ q₂ qθ : ℝ} (hR₁ : 0 ≤ R₁)
    (hq₁_pos : 0 < q₁) (hqθ_pos : 0 < qθ) (hqθ_lt : qθ < 1)
    {w : ℂ} (hw : w ≠ 0) :
    let δ : ℝ := min qθ (1 - qθ) / 4
    let K : Set ℂ := Metric.closedBall (0 : ℂ) R₁ ∪ annularBox w (q₁ / 2) (2 * q₂) (-δ) (qθ + δ)
    TauCeti.filledHull K = K := by
  intro δ K
  refine Subset.antisymm (fun x hx ↦ ?_) TauCeti.subset_filledHull
  by_contra hxK
  have hx_not_ball : x ∉ Metric.closedBall (0 : ℂ) R₁ := fun h ↦ hxK (Or.inl h)
  have hx_not_box : x ∉ annularBox w (q₁ / 2) (2 * q₂) (-δ) (qθ + δ) := fun h ↦ hxK (Or.inr h)
  have hRx : R₁ < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx_not_ball
  have hx_pos : 0 < ‖x‖ := hR₁.trans_lt hRx
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    linarith [lt_min hqθ_pos (sub_pos.mpr hqθ_lt)]
  have hδ_le_qθ : δ ≤ qθ / 4 := by dsimp [δ]; linarith [min_le_left qθ (1 - qθ)]
  have hδ_le_one : δ ≤ (1 - qθ) / 4 := by dsimp [δ]; linarith [min_le_right qθ (1 - qθ)]
  let τ₀ : ℝ := (qθ + 1) / 2
  let y : ℂ := x / w
  let rx : ℝ := ‖y‖
  have hrx_pos : 0 < rx := div_pos hx_pos (norm_pos_iff.mpr hw) |> fun h ↦ by
    simpa only [rx, y, norm_div] using h
  let w₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (τ₀ : ℂ))
  have hw₀_ne : w₀ ≠ 0 := Complex.exp_ne_zero _
  let u : ℂ := y / ((rx : ℂ) * w₀)
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrx_pos.le, w₀,
      norm_exp_two_pi_I, mul_one]
    exact div_self hrx_pos.ne'
  let φ : ℝ := Complex.arg u
  have hφ_gt : -Real.pi < φ := Complex.neg_pi_lt_arg u
  have hφ_le : φ ≤ Real.pi := Complex.arg_le_pi u
  have hu_eq : u = Complex.exp ((φ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I u
    rw [hu_norm, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hx_eq : x = w * (rx : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((τ₀ + φ / (2 * Real.pi) : ℝ) : ℂ)) := by
    have hy_eq : y = (rx : ℂ) * w₀ * u := by
      dsimp [u]
      rw [mul_div_cancel₀ _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hrx_pos.ne') hw₀_ne)]
    have hprod : w₀ * u =
        Complex.exp (2 * Real.pi * Complex.I * ((τ₀ + φ / (2 * Real.pi) : ℝ) : ℂ)) := by
      rw [hu_eq]
      dsimp [w₀]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp [Real.pi_ne_zero]
    calc x = w * y := (mul_div_cancel₀ x hw).symm
      _ = w * ((rx : ℂ) * w₀ * u) := by rw [hy_eq]
      _ = w * (rx : ℂ) * (w₀ * u) := by ring
      _ = w * (rx : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((τ₀ + φ / (2 * Real.pi) : ℝ) : ℂ)) := by
        rw [hprod]
  let γ₁ : ℝ → ℂ := fun s ↦ w * (rx : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * ((τ₀ + (1 - s) * φ / (2 * Real.pi) : ℝ) : ℂ))
  let γ₂ : ℝ → ℂ := fun s ↦ w * ((rx + (s - 1) : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (τ₀ : ℂ))
  let γ : ℝ → ℂ := fun s ↦ if s ≤ 1 then γ₁ s else γ₂ s
  have hγ_cont : Continuous γ :=
    (by fun_prop : Continuous γ₁).if_le (by fun_prop : Continuous γ₂)
      continuous_id continuous_const fun s hs ↦ by
        subst hs
        simp [γ₁, γ₂]
  have hγ₀ : γ 0 = x := by
    dsimp [γ, γ₁]
    rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
    simpa [sub_zero, one_mul] using hx_eq.symm
  have hγ_compl : ∀ s ∈ Set.Ici (0 : ℝ), γ s ∈ Kᶜ := by
    intro s hs hmem
    rcases le_or_gt s 1 with hs1 | hs1
    · have hγs : γ s = γ₁ s := ite_eq_left hs1
      have hnorm_s : ‖γ s‖ = ‖x‖ := by
        rw [hγs]
        dsimp [γ₁]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrx_pos.le,
          norm_exp_two_pi_I, mul_one]
        simp [rx, y, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hw)]
      rcases hmem with hball | hbox
      · rw [Metric.mem_closedBall, dist_zero_right, hnorm_s] at hball
        linarith
      · obtain ⟨⟨ρ, τ⟩, ⟨hρ, hτ⟩, hpt⟩ := hbox
        have hγ_eq : w * (ρ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) = γ₁ s :=
          hpt.trans hγs
        have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ.1
        have hnorm_eq : ‖w‖ * ρ = ‖w‖ * rx := by
          have h := congrArg norm hγ_eq
          simpa only [γ₁, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
            Real.norm_of_nonneg hrx_pos.le, norm_exp_two_pi_I, mul_one] using h
        have hρ_eq : ρ = rx := mul_left_cancel₀ (norm_ne_zero_iff.mpr hw) hnorm_eq
        have hrx_mem : rx ∈ Set.Icc (q₁ / 2) (2 * q₂) := hρ_eq ▸ hρ
        have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * ((τ₀ + (1 - s) * φ /
            (2 * Real.pi) : ℝ) : ℂ)) = Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) := by
          apply mul_left_cancel₀ (mul_ne_zero hw (Complex.ofReal_ne_zero.mpr hrx_pos.ne'))
          simpa only [γ₁, hρ_eq] using hγ_eq.symm
        obtain ⟨m, hm⟩ := (exp_two_pi_I_mul_eq_iff _ _).mp hexp_eq
        have h2pi_pos : 0 < 2 * Real.pi := by positivity
        have hφ_div_gt : -(1 / 2 : ℝ) < φ / (2 * Real.pi) := by
          rw [lt_div_iff₀ h2pi_pos]
          linarith
        have hφ_div_le : φ / (2 * Real.pi) ≤ 1 / 2 := by
          rw [div_le_iff₀ h2pi_pos]
          linarith
        have h1ms_nonneg : 0 ≤ 1 - s := sub_nonneg.mpr hs1
        have h1ms_le : 1 - s ≤ 1 := sub_le_self 1 hs
        have hterm_gt : -(1 / 2 : ℝ) < (1 - s) * φ / (2 * Real.pi) := by
          rcases le_or_gt 0 φ with hφ0 | hφ0
          · have : 0 ≤ (1 - s) * φ / (2 * Real.pi) := div_nonneg (mul_nonneg h1ms_nonneg hφ0)
              h2pi_pos.le
            linarith
          · have h1 : φ ≤ (1 - s) * φ := by nlinarith
            have h2 : φ / (2 * Real.pi) ≤ (1 - s) * φ / (2 * Real.pi) :=
              div_le_div_of_nonneg_right h1 h2pi_pos.le
            linarith
        have hterm_le : (1 - s) * φ / (2 * Real.pi) ≤ 1 / 2 := by
          rcases le_or_gt 0 φ with hφ0 | hφ0
          · have h1 : (1 - s) * φ ≤ φ := by nlinarith
            have h2 : (1 - s) * φ / (2 * Real.pi) ≤ φ / (2 * Real.pi) :=
              div_le_div_of_nonneg_right h1 h2pi_pos.le
            linarith
          · have : (1 - s) * φ / (2 * Real.pi) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1ms_nonneg hφ0.le)
                h2pi_pos.le
            linarith
        have hτ_diff_pos : 0 < τ₀ - τ := by
          dsimp [τ₀]
          linarith [hτ.2, hδ_le_one]
        have hτ_diff_lt : τ₀ - τ < 1 := by
          dsimp [τ₀]
          linarith [hτ.1, hδ_le_one]
        have hm_gt : -(1 / 2 : ℝ) < (m : ℝ) := by linarith
        have hm_lt : (m : ℝ) < 3 / 2 := by linarith
        have hm01 : m = 0 ∨ m = 1 := by
          have h1z : (-1 : ℤ) < m :=
            Int.cast_lt.mp (show ((-1 : ℤ) : ℝ) < (m : ℝ) by push_cast; linarith)
          have h2z : m < 2 :=
            Int.cast_lt.mp (show (m : ℝ) < ((2 : ℤ) : ℝ) by push_cast; linarith)
          omega
        rcases hm01 with rfl | rfl
        · have hneg : (1 - s) * φ < 0 := by
            have hdiv_neg : (1 - s) * φ / (2 * Real.pi) < 0 := by
              have : (1 - s) * φ / (2 * Real.pi) = -(τ₀ - τ) := by
                push_cast at hm; linarith
              linarith
            exact (div_neg_iff.mp hdiv_neg).elim (fun h ↦ absurd h.2 (not_lt.mpr h2pi_pos.le))
              (fun h ↦ h.1)
          have hφ_neg : φ < 0 := by
            by_contra hge
            have : 0 ≤ (1 - s) * φ := mul_nonneg h1ms_nonneg (not_lt.mp hge)
            linarith
          have hφ_le_prod : φ / (2 * Real.pi) ≤ (1 - s) * φ / (2 * Real.pi) :=
            div_le_div_of_nonneg_right (by nlinarith) h2pi_pos.le
          have hτ'_mem : τ₀ + φ / (2 * Real.pi) ∈ Set.Icc (-δ) (qθ + δ) := by
            refine ⟨?_, ?_⟩
            · dsimp [τ₀]; linarith
            · have : τ₀ + (1 - s) * φ / (2 * Real.pi) = τ := by push_cast at hm; linarith
              linarith [hτ.2]
          exact hx_not_box ⟨(rx, τ₀ + φ / (2 * Real.pi)), ⟨hrx_mem, hτ'_mem⟩, hx_eq.symm⟩
        · have hpos : 0 < (1 - s) * φ := by
            have hdiv_pos : 0 < (1 - s) * φ / (2 * Real.pi) := by
              have : (1 - s) * φ / (2 * Real.pi) = 1 - (τ₀ - τ) := by
                push_cast at hm; linarith
              linarith
            exact (div_pos_iff.mp hdiv_pos).elim (fun h ↦ h.1)
              (fun h ↦ absurd h.2 (not_lt.mpr h2pi_pos.le))
          have hφ_pos : 0 < φ := by
            by_contra hle
            have : (1 - s) * φ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1ms_nonneg (not_lt.mp hle)
            linarith
          have hprod_le_φ : (1 - s) * φ / (2 * Real.pi) ≤ φ / (2 * Real.pi) :=
            div_le_div_of_nonneg_right (by nlinarith) h2pi_pos.le
          have hτ'_mem : τ₀ + φ / (2 * Real.pi) - 1 ∈ Set.Icc (-δ) (qθ + δ) := by
            refine ⟨?_, ?_⟩
            · have : τ₀ + (1 - s) * φ / (2 * Real.pi) - 1 = τ := by push_cast at hm; linarith
              linarith [hτ.1]
            · dsimp [τ₀]; linarith
          have hx_eq' : w * (rx : ℂ) * Complex.exp
              (2 * Real.pi * Complex.I * ((τ₀ + φ / (2 * Real.pi) - 1 : ℝ) : ℂ)) = x := by
            rw [hx_eq]
            congr 1
            have hexp_per : Complex.exp (2 * Real.pi * Complex.I *
                ((τ₀ + φ / (2 * Real.pi) - 1 : ℝ) : ℂ)) =
                Complex.exp (2 * Real.pi * Complex.I * ((τ₀ + φ / (2 * Real.pi) : ℝ) : ℂ)) := by
              rw [Complex.ofReal_sub, Complex.ofReal_one, mul_sub, mul_one, Complex.exp_sub,
                Complex.exp_two_pi_mul_I, div_one]
            rw [hexp_per]
          exact hx_not_box ⟨(rx, τ₀ + φ / (2 * Real.pi) - 1), ⟨hrx_mem, hτ'_mem⟩, hx_eq'⟩
    · have hγs : γ s = γ₂ s := ite_eq_right hs1.not_ge
      have hr_ge : rx ≤ rx + (s - 1) := by linarith
      have hr_pos : 0 < rx + (s - 1) := lt_of_lt_of_le hrx_pos hr_ge
      have hnorm_s : ‖x‖ ≤ ‖γ s‖ := by
        rw [hγs]
        dsimp [γ₂]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          norm_exp_two_pi_I, mul_one]
        have hx_norm : ‖x‖ = ‖w‖ * rx := by
          simp [rx, y, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hw)]
        rw [hx_norm]
        exact mul_le_mul_of_nonneg_left hr_ge (norm_nonneg w)
      rcases hmem with hball | hbox
      · rw [Metric.mem_closedBall, dist_zero_right] at hball
        linarith
      · obtain ⟨⟨ρ, τ⟩, ⟨hρ, hτ⟩, hpt⟩ := hbox
        have hγ_eq : w * (ρ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) = γ₂ s :=
          hpt.trans hγs
        have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ.1
        have hnorm_eq : ‖w‖ * ρ = ‖w‖ * (rx + (s - 1)) := by
          have h := congrArg norm hγ_eq
          simpa only [γ₂, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
            Real.norm_of_nonneg hr_pos.le, norm_exp_two_pi_I, mul_one] using h
        have hρ_eq : ρ = rx + (s - 1) := mul_left_cancel₀ (norm_ne_zero_iff.mpr hw) hnorm_eq
        have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * (τ₀ : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) := by
          apply mul_left_cancel₀ (mul_ne_zero hw (Complex.ofReal_ne_zero.mpr hr_pos.ne'))
          simpa only [γ₂, hρ_eq] using hγ_eq.symm
        obtain ⟨m, hm⟩ := (exp_two_pi_I_mul_eq_iff _ _).mp hexp_eq
        have hτ_diff_pos : 0 < τ₀ - τ := by dsimp [τ₀]; linarith [hτ.2, hδ_le_one]
        have hτ_diff_lt : τ₀ - τ < 1 := by dsimp [τ₀]; linarith [hτ.1, hδ_le_one]
        have hm_pos : (0 : ℤ) < m :=
          Int.cast_lt.mp (show ((0 : ℤ) : ℝ) < (m : ℝ) by push_cast; linarith)
        have hm_lt : m < 1 :=
          Int.cast_lt.mp (show (m : ℝ) < ((1 : ℤ) : ℝ) by push_cast; linarith)
        omega
  have hsub_comp : γ '' Set.Ici (0 : ℝ) ⊆ connectedComponentIn Kᶜ x :=
    (isPreconnected_Ici.image γ hγ_cont.continuousOn).subset_connectedComponentIn
      ⟨0, le_rfl, hγ₀⟩ fun _ ⟨s, hs, hgs⟩ ↦ hgs ▸ hγ_compl s hs
  have hunbdd : ¬ Bornology.IsBounded (γ '' Set.Ici (0 : ℝ)) := by
    intro hbdd
    obtain ⟨M, hM⟩ := hbdd.subset_closedBall (0 : ℂ)
    set s : ℝ := max 1 (M / ‖w‖ + 2)
    have hs1 : 1 ≤ s := le_max_left _ _
    have hs0 : 0 ≤ s := zero_le_one.trans hs1
    have hgs_mem : γ s ∈ Metric.closedBall (0 : ℂ) M := hM ⟨s, hs0, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hgs_mem
    have hγs : γ s = γ₂ s := by
      by_cases hs_eq : s = 1
      · rw [hs_eq]
        simp [γ, γ₁, γ₂]
      · exact ite_eq_right (lt_of_le_of_ne hs1 (Ne.symm hs_eq)).not_ge
    rw [hγs] at hgs_mem
    have hr_pos : 0 < rx + (s - 1) := by linarith
    have hnorm_s : ‖γ₂ s‖ = ‖w‖ * (rx + (s - 1)) := by
      dsimp [γ₂]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        norm_exp_two_pi_I, mul_one]
    rw [hnorm_s] at hgs_mem
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hs_ge : M / ‖w‖ + 2 ≤ s := le_max_right _ _
    have hlt : M < ‖w‖ * (rx + (s - 1)) := calc
      M = ‖w‖ * (M / ‖w‖) := (mul_div_cancel₀ M hw_pos.ne').symm
      _ < ‖w‖ * (rx + (M / ‖w‖ + 1)) := mul_lt_mul_of_pos_left (by linarith) hw_pos
      _ ≤ ‖w‖ * (rx + (s - 1)) := mul_le_mul_of_nonneg_left (by linarith) hw_pos.le
    linarith
  exact hunbdd ((TauCeti.mem_filledHull_iff.mp hx).subset hsub_comp)

private lemma shift_mem_annularBox {q₁ q₂ qθ R η₀ : ℝ} (hq₁_pos : 0 < q₁) (hqθ_pos : 0 < qθ)
    (hqθ_lt : qθ < 1) (hR : 0 ≤ R) (hη₀ : 0 < η₀)
    (harg : ∀ w : ℂ, dist w 1 < η₀ → |Complex.arg w| < 2 * Real.pi * (min qθ (1 - qθ) / 4))
    {w_lam : ℂ} (hw_large : R / (q₁ * min (1 / 2) η₀) < ‖w_lam‖)
    {p : ℝ × ℝ × ℂ} (hp_r : p.1 ∈ Set.Icc q₁ q₂) (hp_t : p.2.1 ∈ Set.Icc 0 qθ)
    (hp_z : p.2.2 ∈ Metric.closedBall (0 : ℂ) R) :
    costakisShift w_lam p ∈
      annularBox w_lam (q₁ / 2) (2 * q₂) (-(min qθ (1 - qθ) / 4)) (qθ + min qθ (1 - qθ) / 4) := by
  let δ : ℝ := min qθ (1 - qθ) / 4
  let η : ℝ := min (1 / 2) η₀
  have hη_pos : 0 < η := lt_min (by norm_num) hη₀
  have hw_pos : 0 < ‖w_lam‖ := lt_of_le_of_lt (div_nonneg hR (by positivity)) hw_large
  let w₀ : ℂ := w_lam * (p.1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p.2.1 : ℂ))
  have hr_pos : 0 < p.1 := hq₁_pos.trans_le hp_r.1
  have hw₀_norm : ‖w₀‖ = ‖w_lam‖ * p.1 := by
    dsimp [w₀]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      norm_exp_two_pi_I, mul_one]
  have hw₀_pos : 0 < ‖w₀‖ := by rw [hw₀_norm]; positivity
  have hw₀_ne : w₀ ≠ 0 := norm_pos_iff.mp hw₀_pos
  let u : ℂ := p.2.2 / w₀
  have hu_lt : ‖u‖ < η := by
    have hz_le : ‖p.2.2‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hp_z
    rw [show ‖u‖ = ‖p.2.2‖ / ‖w₀‖ from norm_div _ _]
    have hq₁_η_pos : 0 < q₁ * η := by positivity
    have hmul : R < ‖w_lam‖ * q₁ * η := by
      have := (div_lt_iff₀ hq₁_η_pos).mp hw_large
      linarith [mul_assoc ‖w_lam‖ q₁ η]
    have hw₀_ge : ‖w_lam‖ * q₁ ≤ ‖w₀‖ := by
      rw [hw₀_norm]
      exact mul_le_mul_of_nonneg_left hp_r.1 hw_pos.le
    have hR_lt : R < η * ‖w₀‖ := calc
      R < ‖w_lam‖ * q₁ * η := hmul
      _ ≤ ‖w₀‖ * η := mul_le_mul_of_nonneg_right hw₀_ge hη_pos.le
      _ = η * ‖w₀‖ := mul_comm _ _
    calc ‖p.2.2‖ / ‖w₀‖ ≤ R / ‖w₀‖ := div_le_div_of_nonneg_right hz_le hw₀_pos.le
      _ < η := (div_lt_iff₀ hw₀_pos).mpr hR_lt
  have h1u_dist : dist (1 + u) 1 < η₀ := by
    simpa only [dist_eq_norm, add_sub_cancel_left] using hu_lt.trans_le (min_le_right _ _)
  have harg_lt : |Complex.arg (1 + u)| < 2 * Real.pi * δ := harg (1 + u) h1u_dist
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have harg_div_le : |Complex.arg (1 + u) / (2 * Real.pi)| ≤ δ := by
    rw [abs_div, abs_of_pos h2pi_pos, div_le_iff₀ h2pi_pos]
    nlinarith [harg_lt]
  have hnorm_ge : (1 / 2 : ℝ) ≤ ‖1 + u‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-u)
    have hu_le : ‖u‖ ≤ 1 / 2 := hu_lt.le.trans (min_le_left _ _)
    simp only [norm_one, norm_neg, sub_neg_eq_add] at htri
    linarith
  have hnorm_le : ‖1 + u‖ ≤ 2 := by
    have htri := norm_add_le (1 : ℂ) u
    have hu_le : ‖u‖ ≤ 1 / 2 := hu_lt.le.trans (min_le_left _ _)
    simp only [norm_one] at htri
    linarith
  let ρ : ℝ := p.1 * ‖1 + u‖
  let τ : ℝ := p.2.1 + Complex.arg (1 + u) / (2 * Real.pi)
  refine ⟨(ρ, τ), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · dsimp [ρ]; nlinarith [hp_r.1, hnorm_ge]
  · dsimp [ρ]; nlinarith [hp_r.2, hnorm_le]
  · have := (abs_le.mp harg_div_le).1
    dsimp [τ, δ] at *; linarith [hp_t.1]
  · have := (abs_le.mp harg_div_le).2
    dsimp [τ, δ] at *; linarith [hp_t.2]
  · have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (p.2.1 : ℂ)) *
          Complex.exp ((Complex.arg (1 + u) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [τ]
      push_cast
      field_simp [Real.pi_ne_zero]
    calc w_lam * (ρ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))
        = (w_lam * (p.1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p.2.1 : ℂ))) *
            ((‖1 + u‖ : ℂ) * Complex.exp ((Complex.arg (1 + u) : ℂ) * Complex.I)) := by
          rw [hexp_eq]; dsimp [ρ]; push_cast; ring
      _ = w₀ * (1 + u) := by rw [Complex.norm_mul_exp_arg_mul_I]
      _ = w₀ + w₀ * u := by ring
      _ = w₀ + p.2.2 := by dsimp [u]; rw [mul_div_cancel₀ _ hw₀_ne]
      _ = costakisShift w_lam p := by dsimp [costakisShift, w₀]; ring

private lemma dense_costakisOpenSet {lam : ℕ → ℂ} (hlam : Tendsto (fun n ↦ ‖lam n‖) atTop atTop)
    (idx : CostakisIdx) : Dense (costakisOpenSet lam idx) := by
  intro f₀
  have hq₁_pos : (0 : ℝ) < idx.q₁ := Rat.cast_pos.mpr idx.hq₁_pos
  have hq₁_lt : (idx.q₁ : ℝ) < idx.q₂ := Rat.cast_lt.mpr idx.hq₁_lt
  have hqθ_pos : (0 : ℝ) < idx.qθ := Rat.cast_pos.mpr idx.hqθ_pos
  have hqθ_lt : (idx.qθ : ℝ) < 1 := by exact_mod_cast idx.hqθ_lt
  let δ : ℝ := min (idx.qθ : ℝ) (1 - (idx.qθ : ℝ)) / 4
  have hδ_pos : 0 < δ := div_pos (lt_min hqθ_pos (sub_pos.mpr hqθ_lt)) (by norm_num)
  have harg_cont : Tendsto Complex.arg (𝓝 (1 : ℂ)) (𝓝 0) := by
    simpa only [Complex.arg_one] using
      (Complex.continuousAt_arg (by simp : (1 : ℂ) ∈ Complex.slitPlane)).tendsto
  obtain ⟨η₀, hη₀_pos, hη₀_spec⟩ := Metric.tendsto_nhds_nhds.mp harg_cont
    (2 * Real.pi * δ) (by positivity)
  have harg_spec : ∀ w : ℂ, dist w 1 < η₀ → |Complex.arg w| < 2 * Real.pi * δ := fun w hw ↦ by
    simpa only [Real.dist_eq, sub_zero] using hη₀_spec hw
  let η : ℝ := min (1 / 2) η₀
  have hη_pos : 0 < η := lt_min (by norm_num) hη₀_pos
  have happrox : ∀ m : ℕ, ∃ g ∈ costakisOpenSet lam idx,
      ∀ z ∈ Metric.closedBall (0 : ℂ) (m : ℝ),
        ‖TauCeti.HolomorphicFunctions.extend g z -
          TauCeti.HolomorphicFunctions.extend f₀ z‖ < 1 / ((m : ℝ) + 1) := by
    intro m
    let R₁ : ℝ := max (m : ℝ) (idx.k : ℝ) + 2
    have hR₁_nonneg : 0 ≤ R₁ := by positivity
    let b₁ : ℝ := (R₁ + 3) / ((idx.q₁ : ℝ) / 2)
    let b₂ : ℝ := (idx.k : ℝ) / ((idx.q₁ : ℝ) * η)
    let M_bound : ℝ := max b₁ b₂ + 1
    obtain ⟨n, hn⟩ := (hlam.eventually (eventually_ge_atTop M_bound)).exists
    have hM_le : max b₁ b₂ + 1 ≤ ‖lam n‖ := hn
    have hlam_norm_ge : b₁ ≤ ‖lam n‖ := by linarith [le_max_left b₁ b₂, hM_le]
    have hlam_norm_gt : b₂ < ‖lam n‖ := by linarith [le_max_right b₁ b₂, hM_le]
    have hlam_pos : 0 < ‖lam n‖ :=
      lt_of_lt_of_le (div_pos (by positivity) (by positivity)) hlam_norm_ge
    have hlam_ne : lam n ≠ 0 := norm_pos_iff.mp hlam_pos
    let B : Set ℂ :=
      annularBox (lam n) ((idx.q₁ : ℝ) / 2) (2 * (idx.q₂ : ℝ)) (-δ) ((idx.qθ : ℝ) + δ)
    let K₁ : Set ℂ := Metric.closedBall (0 : ℂ) R₁
    let K : Set ℂ := K₁ ∪ B
    have hK_comp : IsCompact K := (isCompact_closedBall 0 R₁).union (isCompact_annularBox _ _ _ _ _)
    have hK_fill : TauCeti.filledHull K = K :=
      filledHull_closedBall_union_annularBox hR₁_nonneg hq₁_pos hqθ_pos hqθ_lt hlam_ne
    let U₁ : Set ℂ := Metric.ball (0 : ℂ) (R₁ + 1)
    let U₂ : Set ℂ := ⋃ p ∈ B, Metric.ball p 1
    let U : Set ℂ := U₁ ∪ U₂
    have hU₁_open : IsOpen U₁ := isOpen_ball
    have hU₂_open : IsOpen U₂ := isOpen_biUnion fun _ _ ↦ isOpen_ball
    have hU_open : IsOpen U := hU₁_open.union hU₂_open
    have hKU : K ⊆ U := by
      rintro w (hw | hw)
      · exact Or.inl (Metric.closedBall_subset_ball (by linarith) hw)
      · exact Or.inr (Set.mem_biUnion hw (Metric.mem_ball_self one_pos))
    have hdisj : Disjoint U₁ U₂ := by
      rw [Set.disjoint_left]
      intro w hw₁ hw₂
      rcases Set.mem_iUnion₂.mp hw₂ with ⟨p, ⟨⟨ρ, τ⟩, ⟨hρ, _⟩, rfl⟩, hwp⟩
      have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ.1
      have hp_norm : R₁ + 3 ≤ ‖lam n * (ρ : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
          norm_exp_two_pi_I, mul_one]
        have hmul : R₁ + 3 ≤ ‖lam n‖ * ((idx.q₁ : ℝ) / 2) :=
          (div_le_iff₀ (by positivity : (0 : ℝ) < (idx.q₁ : ℝ) / 2)).mp hlam_norm_ge
        exact hmul.trans (mul_le_mul_of_nonneg_left hρ.1 hlam_pos.le)
      have hw₁_lt : ‖w‖ < R₁ + 1 := by simpa [U₁, Metric.mem_ball, dist_zero_right] using hw₁
      have hwp_lt : ‖w - lam n * (ρ : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))‖ < 1 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hwp
      have htri := norm_sub_norm_le
        (lam n * (ρ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))) w
      rw [norm_sub_rev] at htri
      linarith
    classical
    let h : ℂ → ℂ := fun w ↦ if w ∈ U₁ then TauCeti.HolomorphicFunctions.extend f₀ w else
      costakisTarget idx
    have hh_diff : DifferentiableOn ℂ h U := by
      intro w hw
      rcases hw with hw₁ | hw₂
      · have hcongr : EqOn h (TauCeti.HolomorphicFunctions.extend f₀) U₁ :=
          fun y hy ↦ ite_eq_left hy
        have hdw : DifferentiableWithinAt ℂ (TauCeti.HolomorphicFunctions.extend f₀) U₁ w :=
          (TauCeti.HolomorphicFunctions.differentiable_extend f₀ w).differentiableWithinAt
        exact (hdw.congr hcongr (hcongr hw₁)).mono_of_mem_nhdsWithin
          (nhdsWithin_le_nhds (hU₁_open.mem_nhds hw₁))
      · have hcongr : EqOn h (fun _ ↦ costakisTarget idx) U₂ := fun y hy ↦
          ite_eq_right (Set.disjoint_right.mp hdisj hy)
        exact ((differentiable_const (costakisTarget idx) w).differentiableWithinAt.congr
          hcongr (hcongr hw₂)).mono_of_mem_nhdsWithin
            (nhdsWithin_le_nhds (hU₂_open.mem_nhds hw₂))
    let ε' : ℝ := min (1 / ((m : ℝ) + 1)) (1 / ((idx.k : ℝ) + 1))
    have hε' : 0 < ε' := lt_min (by positivity) (by positivity)
    obtain ⟨Q, hQ⟩ := Complex.runge_polynomial_approx hK_comp hK_fill hU_open hKU hh_diff hε'
    refine ⟨TauCeti.HolomorphicFunctions.ofPoly Q, Set.mem_iUnion.mpr ⟨n, fun p hp ↦ ?_⟩,
        fun z hz ↦ ?_⟩
    · have hshift_mem : costakisShift (lam n) p ∈ B :=
        shift_mem_annularBox hq₁_pos hqθ_pos hqθ_lt (Nat.cast_nonneg idx.k) hη₀_pos harg_spec
          hlam_norm_gt hp.1 hp.2.1 hp.2.2
      have hshift_not_U₁ : costakisShift (lam n) p ∉ U₁ :=
        Set.disjoint_right.mp hdisj (Set.mem_biUnion hshift_mem (Metric.mem_ball_self one_pos))
      have hlt := hQ (costakisShift (lam n) p) (Or.inr hshift_mem)
      rw [TauCeti.HolomorphicFunctions.extend_ofPoly]
      simpa only [h, ite_eq_right hshift_not_U₁, norm_sub_rev] using
        hlt.trans_le (min_le_right _ _)
    · have hz_K₁ : z ∈ K₁ := Metric.closedBall_subset_closedBall
        (by linarith [le_max_left (m : ℝ) (idx.k : ℝ)]) hz
      have hz_U₁ : z ∈ U₁ := Metric.closedBall_subset_ball (by linarith) hz_K₁
      have hlt := hQ z (Or.inl hz_K₁)
      rw [TauCeti.HolomorphicFunctions.extend_ofPoly]
      simpa only [h, ite_eq_left hz_U₁, norm_sub_rev] using hlt.trans_le (min_le_left _ _)
  choose g hg_mem hg_bound using happrox
  have htend : Tendsto g atTop (𝓝 f₀) := by
    rw [TauCeti.HolomorphicFunctions.tendsto_atTop_entire_iff_forall_closedBall]
    intro R hR ε hε
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge R
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt hε
    refine ⟨max N₁ N₂, fun m hm z hz ↦ ?_⟩
    have hm_ball : z ∈ Metric.closedBall (0 : ℂ) (m : ℝ) :=
      Metric.closedBall_subset_closedBall
        (hN₁.trans (Nat.cast_le.mpr ((le_max_left N₁ N₂).trans hm))) hz
    have hm_tol : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N₂ : ℝ) + 1) := by
      gcongr
      exact_mod_cast (le_max_right N₁ N₂).trans hm
    exact (hg_bound m z hm_ball).trans_le (hm_tol.trans hN₂.le)
  exact mem_closure_of_tendsto htend (Eventually.of_forall hg_mem)

/-- **Costakis's universal set is $G_\delta$**: for any sequence `lam : ℕ → ℂ`,
`costakisUniversalSet lam` is a countable intersection of open subsets of
`TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
theorem isGδ_costakisUniversalSet (lam : ℕ → ℂ) :
    IsGδ (costakisUniversalSet lam) := by
  rw [costakisUniversalSet_eq_iInter]
  exact IsGδ.iInter_of_isOpen (isOpen_costakisOpenSet lam)

/-- **Costakis's universal constant-approximation theorem (density)**: if `lam : ℕ → ℂ` satisfies
`Tendsto (fun n ↦ ‖lam n‖) atTop atTop`, then `costakisUniversalSet lam` is dense in
`TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
theorem dense_costakisUniversalSet {lam : ℕ → ℂ}
    (hlam : Tendsto (fun n ↦ ‖lam n‖) atTop atTop) :
    Dense (costakisUniversalSet lam) := by
  have : BaireSpace (TauCeti.holomorphicFunctions (⊤ : Opens ℂ)) :=
    TauCeti.HolomorphicFunctions.baireSpace_entire
  rw [costakisUniversalSet_eq_iInter]
  exact dense_iInter_of_isOpen (isOpen_costakisOpenSet lam) (dense_costakisOpenSet hlam)

/-- **Costakis's universal constant-approximation theorem (`Filter.cocompact ℂ` form)**: if
`Tendsto lam atTop (Filter.cocompact ℂ)`, then `costakisUniversalSet lam` is dense in
`TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
theorem dense_costakisUniversalSet_cocompact {lam : ℕ → ℂ}
    (hlam : Tendsto lam atTop (Filter.cocompact ℂ)) :
    Dense (costakisUniversalSet lam) :=
  dense_costakisUniversalSet (tendsto_norm_cocompact_atTop.comp hlam)

/-- **Costakis's universal constant-approximation theorem (combined $G_\delta$ and density)**: if
`Tendsto (fun n ↦ ‖lam n‖) atTop atTop`, then `costakisUniversalSet lam` is both $G_\delta$ and
dense in `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
theorem isGδ_and_dense_costakisUniversalSet {lam : ℕ → ℂ}
    (hlam : Tendsto (fun n ↦ ‖lam n‖) atTop atTop) :
    IsGδ (costakisUniversalSet lam) ∧ Dense (costakisUniversalSet lam) :=
  ⟨isGδ_costakisUniversalSet lam, dense_costakisUniversalSet hlam⟩

/-- **Costakis's universal constant-approximation theorem (`Filter.cocompact ℂ` combined form)**:
if `Tendsto lam atTop (Filter.cocompact ℂ)`, then `costakisUniversalSet lam` is both $G_\delta$ and
dense in `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
theorem isGδ_and_dense_costakisUniversalSet_cocompact {lam : ℕ → ℂ}
    (hlam : Tendsto lam atTop (Filter.cocompact ℂ)) :
    IsGδ (costakisUniversalSet lam) ∧ Dense (costakisUniversalSet lam) :=
  ⟨isGδ_costakisUniversalSet lam, dense_costakisUniversalSet_cocompact hlam⟩

end CostakisTheorem

/-! ### Section 2: Non-Constant Elements and Constant-Target Solutions -/

section ConstantTargetSolutions

private lemma isOpen_evalDiffBall (a : ℂ) (r : ℝ) :
    IsOpen {f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ) |
      ‖TauCeti.HolomorphicFunctions.extend f 1 -
        TauCeti.HolomorphicFunctions.extend f 0 - a‖ < r} := by
  have hev : ∀ z : ℂ, Continuous (fun f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ) ↦
      TauCeti.HolomorphicFunctions.extend f z) := fun z ↦ by
    have h_eq : (fun f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ) ↦
        TauCeti.HolomorphicFunctions.extend f z) =
        fun f ↦ f.val ⟨z, Opens.mem_top z⟩ := by
      funext f
      exact TauCeti.HolomorphicFunctions.extend_apply f ⟨z, Opens.mem_top z⟩
    rw [h_eq]
    exact (continuous_eval_const _).comp continuous_subtype_val
  exact isOpen_lt (((hev 1).sub (hev 0)).sub continuous_const).norm continuous_const

/-- When `Tendsto (fun n ↦ ‖lam n‖) atTop atTop`, there are infinitely many non-constant entire
functions in `costakisUniversalSet lam`. -/
theorem infinite_costakisUniversalSet_sdiff_constantEntireSet {lam : ℕ → ℂ}
    (hlam : Tendsto (fun n ↦ ‖lam n‖) atTop atTop) :
    (costakisUniversalSet lam \ constantEntireSet).Infinite := by
  let U : ℕ → Set (TauCeti.holomorphicFunctions (⊤ : Opens ℂ)) := fun k ↦
    {f | ‖TauCeti.HolomorphicFunctions.extend f 1 -
      TauCeti.HolomorphicFunctions.extend f 0 - ((k : ℂ) + 1)‖ < 1 / 4}
  have hU_open : ∀ k : ℕ, IsOpen (U k) := fun k ↦ isOpen_evalDiffBall ((k : ℂ) + 1) (1 / 4)
  have hU_ne : ∀ k : ℕ, (U k).Nonempty := fun k ↦ by
    refine ⟨TauCeti.HolomorphicFunctions.ofPoly (Polynomial.C ((k : ℂ) + 1) * Polynomial.X), ?_⟩
    simp [U]
  have hx : ∀ k : ℕ, ∃ f, f ∈ costakisUniversalSet lam ∩ U k := fun k ↦
    ((dense_costakisUniversalSet hlam).inter_open_nonempty (U k) (hU_open k) (hU_ne k)).imp
      fun _ h ↦ ⟨h.2, h.1⟩
  choose x hx_mem using hx
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    by_contra hne
    have h1 := (hx_mem i).2
    have h2 : x i ∈ U j := hij ▸ (hx_mem j).2
    dsimp [U] at h1 h2
    have hdiff : ‖((i : ℂ) + 1) - ((j : ℂ) + 1)‖ < 1 / 2 := by
      have h1' : ‖((i : ℂ) + 1) - (TauCeti.HolomorphicFunctions.extend (x i) 1 -
          TauCeti.HolomorphicFunctions.extend (x i) 0)‖ < 1 / 4 := by
        rw [norm_sub_rev]
        exact h1
      calc ‖((i : ℂ) + 1) - ((j : ℂ) + 1)‖
          ≤ ‖((i : ℂ) + 1) - (TauCeti.HolomorphicFunctions.extend (x i) 1 -
              TauCeti.HolomorphicFunctions.extend (x i) 0)‖ +
            ‖(TauCeti.HolomorphicFunctions.extend (x i) 1 -
              TauCeti.HolomorphicFunctions.extend (x i) 0) - ((j : ℂ) + 1)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < 1 / 4 + 1 / 4 := add_lt_add h1' h2
        _ = 1 / 2 := by norm_num
    have hge : (1 : ℝ) ≤ ‖((i : ℂ) + 1) - ((j : ℂ) + 1)‖ := by
      rw [show ((i : ℂ) + 1) - ((j : ℂ) + 1) = (((i : ℝ) - (j : ℝ) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
      rcases lt_or_gt_of_ne (show i ≠ j from hne) with hlt | hlt
      · have hle : (1 : ℝ) ≤ (j : ℝ) - (i : ℝ) := by
          exact_mod_cast (by omega : (1 : ℤ) ≤ (j : ℤ) - (i : ℤ))
        rw [abs_of_neg (by linarith)]
        linarith
      · have hle : (1 : ℝ) ≤ (i : ℝ) - (j : ℝ) := by
          exact_mod_cast (by omega : (1 : ℤ) ≤ (i : ℤ) - (j : ℤ))
        rw [abs_of_pos (by linarith)]
        linarith
    linarith
  have hx_nonconst : ∀ k : ℕ, x k ∉ constantEntireSet := fun k hconst ↦ by
    obtain ⟨c, hc⟩ := mem_constantEntireSet_iff.mp hconst
    have hk := (hx_mem k).2
    dsimp [U] at hk
    simp only [← hc, TauCeti.HolomorphicFunctions.extend_algebraMap, sub_self, zero_sub,
      norm_neg] at hk
    have hnorm : ((k : ℝ) + 1) = ‖((k : ℂ) + 1)‖ := by
      rw [show (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  exact (Set.infinite_range_of_injective hx_inj).mono
    (Set.range_subset_iff.mpr fun k ↦ ⟨(hx_mem k).1, hx_nonconst k⟩)

/-- When `Tendsto (fun n ↦ ‖lam n‖) atTop atTop`, `costakisUniversalSet lam` is infinite. -/
theorem infinite_costakisUniversalSet {lam : ℕ → ℂ}
    (hlam : Tendsto (fun n ↦ ‖lam n‖) atTop atTop) :
    (costakisUniversalSet lam).Infinite :=
  (infinite_costakisUniversalSet_sdiff_constantEntireSet hlam).mono Set.sdiff_subset

/-- Every function in `costakisUniversalSet lam` lies in `entireUniformTransSet lam θ G` for any
`θ ∈ Set.Ioo (0 : ℝ) 1` and constant entire function `G ∈ constantEntireSet`. -/
theorem costakisUniversalSet_subset_entireUniformTransSet_const (lam : ℕ → ℂ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {G : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)} (hG : G ∈ constantEntireSet) :
    costakisUniversalSet lam ⊆ entireUniformTransSet lam θ G := by
  intro f hf
  obtain ⟨c, rfl⟩ := mem_constantEntireSet_iff.mp hG
  obtain ⟨m, hm_range, hm_lim⟩ :=
    (mem_costakisUniversalSet_iff.mp hf) (1 / 2) (3 / 2) (by norm_num) (by norm_num) θ hθ c
  refine mem_entireUniformTransSet_iff.mpr ⟨m, hm_range, fun L hL ↦ ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hm_lim L hL) ε hε] with n hn p hp
  have hp_mem : ((1 : ℝ), p.1, p.2) ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ×ˢ (Set.Icc 0 θ ×ˢ L) :=
    ⟨⟨by norm_num, by norm_num⟩, hp⟩
  simpa only [TauCeti.HolomorphicFunctions.extend_algebraMap, Complex.ofReal_one, mul_one] using
    hn ((1 : ℝ), p.1, p.2) hp_mem

/-- For any `θ ∈ Set.Ioo (0 : ℝ) 1`, constant `G ∈ constantEntireSet`, and `lam : ℕ → ℂ` with
`Tendsto (fun n ↦ ‖lam n‖) atTop atTop`, the target set `entireUniformTransSet lam θ G` is
infinite. -/
theorem infinite_entireUniformTransSet_of_mem_constantEntireSet {lam : ℕ → ℂ}
    (hlam : Tendsto (fun n ↦ ‖lam n‖) atTop atTop)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {G : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)} (hG : G ∈ constantEntireSet) :
    (entireUniformTransSet lam θ G).Infinite :=
  (infinite_costakisUniversalSet hlam).mono
    (costakisUniversalSet_subset_entireUniformTransSet_const lam hθ hG)

private lemma eqOn_const_of_arc_eqOn {f : ℂ → ℂ} (hf : Differentiable ℂ f) {w c : ℂ}
    (hw : w ≠ 0) {θ : ℝ} (hθ : 0 < θ)
    (heq : ∀ t ∈ Set.Icc (0 : ℝ) θ,
      f (w * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) = c) :
    ∀ z : ℂ, f z = c := by
  let a : ℝ := min (1 / 2) θ
  have ha_pos : 0 < a := lt_min (by norm_num) hθ
  let t : ℕ → ℝ := fun k ↦ a / ((k : ℝ) + 1)
  have ht_mem : ∀ k : ℕ, t k ∈ Set.Icc (0 : ℝ) θ := fun k ↦
    ⟨div_nonneg ha_pos.le (by positivity),
      (div_le_self ha_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans (min_le_right _ _)⟩
  have ht_lt : ∀ k : ℕ, 0 < t k ∧ t k < 1 := fun k ↦
    ⟨div_pos ha_pos (by positivity),
      (div_le_self ha_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans_lt
        ((min_le_left _ _).trans_lt (by norm_num))⟩
  let u : ℕ → ℂ := fun k ↦ w * Complex.exp (2 * Real.pi * Complex.I * (t k : ℂ))
  have hu_ne : ∀ k : ℕ, u k ≠ w := fun k h_eq ↦ by
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (t k : ℂ)) = 1 :=
      mul_left_cancel₀ hw (by simpa [u] using h_eq)
    obtain ⟨z_int, hz_int⟩ := Complex.exp_eq_one_iff.mp hexp
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h_eq_c : (t k : ℂ) = (z_int : ℂ) := mul_right_cancel₀ h2piI (by linear_combination hz_int)
    have h_eq_r : t k = (z_int : ℝ) := Complex.ofReal_inj.mp h_eq_c
    rcases ht_lt k with ⟨hpos, hlt⟩
    rw [h_eq_r] at hpos hlt
    have hz0 : (0 : ℤ) < z_int := Int.cast_pos.mp hpos
    have hz1 : z_int < 1 := by exact_mod_cast hlt
    omega
  have ht_lim : Tendsto t atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hu_lim : Tendsto u atTop (𝓝 w) := by
    have h_exp : Tendsto (fun k : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * (t k : ℂ)))
        atTop (𝓝 1) := by
      have hc : Continuous (fun r : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))) := by
        fun_prop
      simpa only [Function.comp_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero] using
        (hc.tendsto 0).comp ht_lim
    simpa only [mul_one] using tendsto_const_nhds.mul h_exp
  have hf_const : EqOn f (fun _ ↦ c) Set.univ :=
    Complex.eqOn_of_tendsto_eq isOpen_univ isPreconnected_univ hf.differentiableOn
      (differentiable_const c).differentiableOn (Set.mem_univ w) hu_ne hu_lim
      fun k ↦ heq (t k) (ht_mem k)
  exact fun z ↦ hf_const (Set.mem_univ z)

private lemma infinite_range_of_hasArcUniformLimit_nonconst
    {lam : ℕ → ℂ} (hlam : ∀ n, lam n ≠ 0) {θ : ℝ} (hθ : 0 < θ) {f G : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf_nonconst : ¬ IsConstantEntire f) (hG : Continuous G)
    {m : ℕ → ℂ} (hm_range : ∀ n, m n ∈ Set.range lam) (hm_lim : HasArcUniformLimit m θ f G) :
    (Set.range m).Infinite := by
  classical
  have hm_ne : ∀ n, m n ≠ 0 := fun n ↦ by obtain ⟨j, hj⟩ := hm_range n; exact hj ▸ hlam j
  intro hfin
  let L : Set ℂ := Metric.closedBall (0 : ℂ) 1
  let val : ℂ → ℝ := fun w ↦ sSup ((fun p : ℝ × ℂ ↦
    ‖f (p.2 + w * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ))) - G p.2‖) ''
    (Set.Icc 0 θ ×ˢ L))
  let a : ℕ → ℝ := fun n ↦ val (m n)
  have ha_fin : (Set.range a).Finite :=
    (hfin.image val).subset (by rintro _ ⟨n, rfl⟩; exact ⟨m n, ⟨n, rfl⟩, rfl⟩)
  have ha_tend : Tendsto a atTop (𝓝 0) :=
    hm_lim.tendsto_sSup hθ.le (isCompact_closedBall 0 1) ⟨0, by simp [L]⟩
  have hzero : ∃ n₀ : ℕ, a n₀ = 0 := by
    let S : Finset ℝ := ha_fin.toFinset.erase 0
    by_cases hS : S.Nonempty
    · have hS_pos : ∀ x ∈ S, 0 < x := fun x hx ↦ by
        rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hx
        rcases hx with ⟨hx0, n, rfl⟩
        exact lt_of_le_of_ne (Real.sSup_nonneg fun _ ⟨_, _, hp⟩ ↦ hp ▸ norm_nonneg _) (Ne.symm hx0)
      let δ : ℝ := S.min' hS
      obtain ⟨N, hN⟩ := (ha_tend.eventually (Iio_mem_nhds (hS_pos δ (Finset.min'_mem S hS)))).exists
      refine ⟨N, ?_⟩
      by_contra haN
      have hmem : a N ∈ S := by
        rw [Finset.mem_erase, Set.Finite.mem_toFinset]
        exact ⟨haN, N, rfl⟩
      have hle : δ ≤ a N := Finset.min'_le S (a N) hmem
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨0, ?_⟩
      by_contra ha0
      have hmem : a 0 ∈ S := by
        rw [Finset.mem_erase, Set.Finite.mem_toFinset]
        exact ⟨ha0, 0, rfl⟩
      simp [hS] at hmem
  obtain ⟨n₀, hn₀⟩ := hzero
  have hf_cont := hf.continuous
  have hbdd : BddAbove ((fun p : ℝ × ℂ ↦
      ‖f (p.2 + m n₀ * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ))) - G p.2‖) ''
      (Set.Icc 0 θ ×ˢ L)) :=
    ((isCompact_Icc.prod (isCompact_closedBall 0 1)).image (by fun_prop)).bddAbove
  have heq : ∀ t ∈ Set.Icc (0 : ℝ) θ,
      f (m n₀ * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) = G 0 := fun t ht ↦ by
    have hle : ‖f (0 + m n₀ * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) - G 0‖ ≤ 0 :=
      hn₀ ▸ le_csSup hbdd ⟨(t, 0), ⟨ht, by simp [L]⟩, rfl⟩
    rw [zero_add] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  exact hf_nonconst ⟨G 0, eqOn_const_of_arc_eqOn hf (hm_ne n₀) hθ heq⟩

private lemma exists_next_distinct_pair_of_infinite
    {lam m : ℕ → ℂ} (hm_inf : (Set.range m).Infinite) (hm_range : ∀ n, m n ∈ Set.range lam)
    (k φ : ℕ) :
    ∃ q : ℕ × ℕ, k < q.1 ∧ m q.1 = lam q.2 ∧
      lam q.2 ∉ (Finset.range (φ + 1)).image lam := by
  have hIoi_inf : (m '' Set.Ioi k).Infinite := by
    intro hIoi_fin
    apply hm_inf
    refine (((Set.finite_Iic k).image m).union hIoi_fin).subset ?_
    rintro _ ⟨n, rfl⟩
    rcases le_or_gt n k with hnk | hkn
    · exact Or.inl ⟨n, hnk, rfl⟩
    · exact Or.inr ⟨n, hkn, rfl⟩
  have hex : ∃ x ∈ m '' Set.Ioi k, x ∉ ((Finset.range (φ + 1)).image lam : Set ℂ) :=
    (hIoi_inf.sdiff ((Finset.range (φ + 1)).image lam).finite_toSet).nonempty
  obtain ⟨x, ⟨k', hk', rfl⟩, hx_not⟩ := hex
  obtain ⟨φ', hφ'⟩ := hm_range k'
  refine ⟨(k', φ'), hk', hφ'.symm, ?_⟩
  rw [hφ']
  simpa using hx_not

private lemma exists_strictMono_subseq_of_infinite_range
    {lam m : ℕ → ℂ} {θ : ℝ} {f G : ℂ → ℂ}
    (hm_inf : (Set.range m).Infinite) (hm_range : ∀ n, m n ∈ Set.range lam)
    (hm_lim : HasArcUniformLimit m θ f G) :
    ∃ y : ℕ → ℕ, StrictMono y ∧ HasArcUniformLimit (lam ∘ y) θ f G := by
  classical
  let step : ℕ × ℕ → ℕ × ℕ := fun p ↦
    Classical.choose (exists_next_distinct_pair_of_infinite hm_inf hm_range p.1 p.2)
  let pair : ℕ → ℕ × ℕ := Nat.rec (0, Classical.choose (hm_range 0)) (fun _ p ↦ step p)
  let κ : ℕ → ℕ := fun r ↦ (pair r).1
  let y : ℕ → ℕ := fun r ↦ (pair r).2
  have hstep : ∀ p : ℕ × ℕ,
      p.1 < (step p).1 ∧ m (step p).1 = lam (step p).2 ∧
        lam (step p).2 ∉ (Finset.range (p.2 + 1)).image lam :=
    fun p ↦ Classical.choose_spec (exists_next_distinct_pair_of_infinite hm_inf hm_range p.1 p.2)
  have hm_eq : ∀ r : ℕ, m (κ r) = lam (y r) := fun r ↦ by
    cases r with
    | zero => exact (Classical.choose_spec (hm_range 0)).symm
    | succ r => exact (hstep (pair r)).2.1
  have hκ_mono : StrictMono κ := strictMono_nat_of_lt_succ fun r ↦ (hstep (pair r)).1
  have hy_not_mem : ∀ r : ℕ, lam (y (r + 1)) ∉ (Finset.range (y r + 1)).image lam :=
    fun r ↦ (hstep (pair r)).2.2
  have hy_mono : StrictMono y := strictMono_nat_of_lt_succ fun r ↦ by
    by_contra hle
    exact hy_not_mem r (Finset.mem_image_of_mem lam
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle))))
  have hlim_sub : HasArcUniformLimit (lam ∘ y) θ f G := by
    rw [show lam ∘ y = m ∘ κ from funext fun r ↦ (hm_eq r).symm]
    exact hm_lim.comp_tendsto_atTop hκ_mono.tendsto_atTop
  exact ⟨y, hy_mono, hlim_sub⟩

/-- **Infinitely many solutions for constant targets**: if `lam : ℕ → ℂ` satisfies
`∀ n, lam n ≠ 0` and `Tendsto (fun n ↦ ‖lam n‖) atTop atTop`, `θ ∈ Set.Ioo (0 : ℝ) 1`, and
`G ∈ constantEntireSet`, then there are infinitely many entire functions `x` admitting a
strictly increasing index sequence `y : ℕ → ℕ` such that
`compactOpenRho θ (arcTransOp θ lam (y n) x) (constTimeLift θ G) → 0`. -/
theorem infinite_solutions_compactOpenRho_of_mem_constantEntireSet {lam : ℕ → ℂ}
    (hlam_ne : ∀ n, lam n ≠ 0) (hlam_lim : Tendsto (fun n ↦ ‖lam n‖) atTop atTop)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {G : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)} (hG : G ∈ constantEntireSet) :
    {x : TauCeti.holomorphicFunctions (⊤ : Opens ℂ) |
      ∃ y : ℕ → ℕ, StrictMono y ∧
        Tendsto (fun n ↦ compactOpenRho θ (arcTransOp θ lam (y n) x) (constTimeLift θ G))
          atTop (𝓝 0)}.Infinite := by
  refine (infinite_costakisUniversalSet_sdiff_constantEntireSet hlam_lim).mono fun x hx ↦ ?_
  have hx_mem : x ∈ entireUniformTransSet lam θ G :=
    costakisUniversalSet_subset_entireUniformTransSet_const lam hθ hG hx.1
  obtain ⟨m, hm_range, hm_lim⟩ := mem_entireUniformTransSet_iff.mp hx_mem
  have hx_nonconst : ¬ IsConstantEntire (TauCeti.HolomorphicFunctions.extend x) := fun hc ↦
    hx.2 (mem_constantEntireSet_iff_isConstantEntire_extend.mpr hc)
  have hm_inf : (Set.range m).Infinite :=
    infinite_range_of_hasArcUniformLimit_nonconst hlam_ne hθ.1
      (TauCeti.HolomorphicFunctions.differentiable_extend x) hx_nonconst
      (TauCeti.HolomorphicFunctions.differentiable_extend G).continuous hm_range hm_lim
  obtain ⟨y, hy_mono, hy_lim⟩ := exists_strictMono_subseq_of_infinite_range hm_inf hm_range hm_lim
  refine ⟨y, hy_mono, tendsto_compactOpenRho_zero_iff_tendsto.mpr ?_⟩
  exact tendsto_arcTransOp_constTimeLift_iff_hasArcUniformLimit.mpr hy_lim

end ConstantTargetSolutions

/-! ### Section 3: Orbit Identities and Derived-Set Reduction -/

section OrbitIdentities

/-- **Orbit intersection identity**: for `∀ n, lam n ≠ 0` and `0 < θ`, the union of all orbits
`arcOrbit θ lam f` meets `liftedEntireRange θ` precisely along `liftedConstantSet θ`. -/
theorem iUnion_arcOrbit_inter_liftedEntireRange_eq {lam : ℕ → ℂ} (hlam : ∀ n, lam n ≠ 0)
    {θ : ℝ} (hθ : 0 < θ) :
    (⋃ f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ), arcOrbit θ lam f) ∩
        liftedEntireRange θ =
      liftedConstantSet θ := by
  ext g
  simp only [Set.mem_inter_iff, Set.mem_iUnion, mem_arcOrbit_iff, mem_liftedEntireRange_iff,
    mem_liftedConstantSet_iff]
  constructor
  · rintro ⟨⟨f, n, hfn⟩, ⟨G, rfl⟩⟩
    have heq_t : ∀ t ∈ Set.Icc (0 : ℝ) θ,
        TauCeti.HolomorphicFunctions.extend f
          (lam n * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) =
          TauCeti.HolomorphicFunctions.extend G 0 := fun t ht ↦ by
      have hval := DFunLike.congr_fun hfn (⟨t, ht⟩, 0)
      simpa only [arcTransOp_apply, constTimeLift_apply, zero_add] using hval
    have hf_const : ∀ z : ℂ, TauCeti.HolomorphicFunctions.extend f z =
        TauCeti.HolomorphicFunctions.extend G 0 :=
      eqOn_const_of_arc_eqOn (TauCeti.HolomorphicFunctions.differentiable_extend f) (hlam n) hθ
        heq_t
    refine ⟨TauCeti.HolomorphicFunctions.extend G 0, ?_⟩
    congr 1
    ext z
    have hval := DFunLike.congr_fun hfn (⟨0, ⟨le_rfl, hθ.le⟩⟩, z)
    simp only [arcTransOp_apply, constTimeLift_apply] at hval
    rw [TauCeti.HolomorphicFunctions.extend_algebraMap, ← hval, hf_const]
  · rintro ⟨c, rfl⟩
    refine ⟨⟨algebraMap ℂ (TauCeti.holomorphicFunctions (⊤ : Opens ℂ)) c, 0, ?_⟩,
      ⟨algebraMap ℂ (TauCeti.holomorphicFunctions (⊤ : Opens ℂ)) c, rfl⟩⟩
    ext ⟨t, z⟩
    simp

/-- **Derived-set inclusion for constant lifts**: when `∀ n, lam n ≠ 0`,
`Tendsto (fun n ↦ ‖lam n‖) atTop atTop`, and `θ ∈ Set.Ioo (0 : ℝ) 1`, every element of
`liftedConstantSet θ` is a limit point of `arcOrbit θ lam f` for a non-constant `f` (and lies in
`liftedEntireRange θ`). -/
theorem liftedConstantSet_subset_iUnion_derivedSet_arcOrbit_inter {lam : ℕ → ℂ}
    (hlam_ne : ∀ n, lam n ≠ 0) (hlam_lim : Tendsto (fun n ↦ ‖lam n‖) atTop atTop)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    liftedConstantSet θ ⊆
      (⋃ f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ), derivedSet (arcOrbit θ lam f)) ∩
        liftedEntireRange θ := by
  obtain ⟨f, hf_univ, hf_nonconst⟩ :=
    (infinite_costakisUniversalSet_sdiff_constantEntireSet hlam_lim).nonempty
  have hf_nc : ¬ IsConstantEntire (TauCeti.HolomorphicFunctions.extend f) := fun hc ↦
    hf_nonconst (mem_constantEntireSet_iff_isConstantEntire_extend.mpr hc)
  rintro g hg
  obtain ⟨c, rfl⟩ := mem_liftedConstantSet_iff.mp hg
  set G : TauCeti.holomorphicFunctions (⊤ : Opens ℂ) :=
    algebraMap ℂ (TauCeti.holomorphicFunctions (⊤ : Opens ℂ)) c
  have hf_mem : f ∈ entireUniformTransSet lam θ G :=
    costakisUniversalSet_subset_entireUniformTransSet_const lam hθ ⟨c, rfl⟩ hf_univ
  obtain ⟨m, hm_range, hm_lim⟩ := mem_entireUniformTransSet_iff.mp hf_mem
  have hm_inf : (Set.range m).Infinite :=
    infinite_range_of_hasArcUniformLimit_nonconst hlam_ne hθ.1
      (TauCeti.HolomorphicFunctions.differentiable_extend f) hf_nc
      (TauCeti.HolomorphicFunctions.differentiable_extend G).continuous hm_range hm_lim
  obtain ⟨y, -, hy_lim⟩ := exists_strictMono_subseq_of_infinite_range hm_inf hm_range hm_lim
  have htend : Tendsto (fun k ↦ arcTransOp θ lam (y k) f) atTop (𝓝 (constTimeLift θ G)) :=
    tendsto_arcTransOp_constTimeLift_iff_hasArcUniformLimit.mpr hy_lim
  have hne : ∀ k : ℕ, arcTransOp θ lam (y k) f ≠ constTimeLift θ G := fun k heq ↦ by
    have heq_t : ∀ t ∈ Set.Icc (0 : ℝ) θ,
        TauCeti.HolomorphicFunctions.extend f
          (lam (y k) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) = c := fun t ht ↦ by
      have hval := DFunLike.congr_fun heq (⟨t, ht⟩, 0)
      simpa only [arcTransOp_apply, constTimeLift_apply, G,
        TauCeti.HolomorphicFunctions.extend_algebraMap, zero_add] using hval
    exact hf_nc ⟨c, eqOn_const_of_arc_eqOn (TauCeti.HolomorphicFunctions.differentiable_extend f)
      (hlam_ne (y k)) hθ.1 heq_t⟩
  have hmem_sdiff : ∀ k : ℕ, arcTransOp θ lam (y k) f ∈ arcOrbit θ lam f \ {constTimeLift θ G} :=
    fun k ↦ ⟨⟨y k, rfl⟩, hne k⟩
  have hcl : constTimeLift θ G ∈ closure (arcOrbit θ lam f \ {constTimeLift θ G}) :=
    mem_closure_of_tendsto htend (Eventually.of_forall hmem_sdiff)
  have hacc : constTimeLift θ G ∈ derivedSet (arcOrbit θ lam f) :=
    mem_derivedSet.mpr (accPt_principal_iff_clusterPt.mpr (mem_closure_iff_clusterPt.mp hcl))
  exact ⟨Set.mem_iUnion.mpr ⟨f, hacc⟩, ⟨G, rfl⟩⟩

/-- **Derived-set orbit reduction**: if `Tendsto (fun n ↦ ‖lam n‖) atTop atTop` and an element
`g` lies in `arcOrbit θ lam f ∩ derivedSet (arcOrbit θ lam f)`, then there is a shifted sequence
`μ : ℕ → ℂ` of nonzero terms with `Tendsto (fun k ↦ ‖μ k‖) atTop atTop` witnessing
`extend f ∈ uniformTransSet μ θ (extend f)`. -/
theorem exists_sub_seq_mem_uniformTransSet_of_mem_arcOrbit_inter_derivedSet
    {lam : ℕ → ℂ} (hlam_lim : Tendsto (fun n ↦ ‖lam n‖) atTop atTop)
    {θ : ℝ} {f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)}
    {g : C(Set.Icc (0 : ℝ) θ × ℂ, ℂ)}
    (hg : g ∈ arcOrbit θ lam f ∩ derivedSet (arcOrbit θ lam f)) :
    ∃ μ : ℕ → ℂ, (∀ k, μ k ≠ 0) ∧ Tendsto (fun k ↦ ‖μ k‖) atTop atTop ∧
      TauCeti.HolomorphicFunctions.extend f ∈
        uniformTransSet μ θ (TauCeti.HolomorphicFunctions.extend f) := by
  classical
  have : CompactSpace (Set.Icc (0 : ℝ) θ) := isCompact_iff_compactSpace.mp isCompact_Icc
  rcases hg with ⟨⟨n₀, rfl⟩, hg_acc⟩
  have hg_cl : arcTransOp θ lam n₀ f ∈
      closure (arcOrbit θ lam f \ {arcTransOp θ lam n₀ f}) :=
    mem_closure_iff_clusterPt.mpr (accPt_principal_iff_clusterPt.mp (mem_derivedSet.mp hg_acc))
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hg_cl
  choose k hk using fun j : ℕ ↦ (mem_arcOrbit_iff.mp (hu_mem j).1)
  have hk_ne : ∀ j : ℕ, arcTransOp θ lam (k j) f ≠ arcTransOp θ lam n₀ f := fun j ↦ by
    simpa only [hk j, Set.mem_singleton_iff] using (hu_mem j).2
  have hk_tend : Tendsto (fun j ↦ arcTransOp θ lam (k j) f) atTop (𝓝 (arcTransOp θ lam n₀ f)) := by
    simpa only [hk] using hu_tend
  have hk_atTop : Tendsto k atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    have hnot : ∀ m : ℕ, ∃ J : ℕ, ∀ j ≥ J, k j ≠ m := fun m ↦ by
      by_contra hcon
      push Not at hcon
      have hsub : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ r : ℕ, k (φ r) = m := by
        choose next hnext_ge hnext_eq using fun M ↦ hcon M
        let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ p ↦ next (p + 1))
        refine ⟨φ, strictMono_nat_of_lt_succ fun r ↦ ?_, fun r ↦ ?_⟩
        · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ r)) (hnext_ge (φ r + 1))
        · cases r with
          | zero => exact hnext_eq 0
          | succ r => exact hnext_eq (φ r + 1)
      obtain ⟨φ, hφ_mono, hφ_eq⟩ := hsub
      have hconst : Tendsto (fun r ↦ arcTransOp θ lam (k (φ r)) f) atTop
          (𝓝 (arcTransOp θ lam m f)) := by
        simp only [hφ_eq]
        exact tendsto_const_nhds
      have hlim : Tendsto (fun r ↦ arcTransOp θ lam (k (φ r)) f) atTop
          (𝓝 (arcTransOp θ lam n₀ f)) := hk_tend.comp hφ_mono.tendsto_atTop
      exact hk_ne (φ 0) ((hφ_eq 0).symm ▸ (tendsto_nhds_unique hconst hlim))
    choose J hJ using hnot
    refine ⟨(Finset.range N).sup J, fun j hj ↦ ?_⟩
    by_contra hlt
    exact hJ (k j) j ((Finset.le_sup (Finset.mem_range.mpr (not_le.mp hlt))).trans hj) rfl
  let μ₀ : ℕ → ℂ := fun j ↦ lam (k j) - lam n₀
  have hμ₀_lim : Tendsto (fun j ↦ ‖μ₀ j‖) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨J, hJ⟩ := (tendsto_atTop_atTop.mp (hlam_lim.comp hk_atTop)) (M + ‖lam n₀‖)
    refine ⟨J, fun j hj ↦ ?_⟩
    have htri := norm_sub_norm_le (lam (k j)) (lam n₀)
    have hj_ge := hJ j hj
    dsimp only [Function.comp_apply] at hj_ge
    dsimp only [μ₀]
    linarith
  obtain ⟨J₀, hJ₀⟩ := (tendsto_atTop_atTop.mp hμ₀_lim) 1
  let μ : ℕ → ℂ := fun j ↦ μ₀ (j + J₀)
  refine ⟨μ, fun j ↦ ?_, ?_, ?_⟩
  · exact norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hJ₀ (j + J₀) (Nat.le_add_left J₀ j)))
  · exact hμ₀_lim.comp (tendsto_add_atTop_nat J₀)
  · refine ⟨TauCeti.HolomorphicFunctions.differentiable_extend f, μ, fun j ↦ ⟨j, rfl⟩, ?_⟩
    intro L hL
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let φ : ℝ × ℂ → ℂ := fun q ↦ q.2 - lam n₀ * Complex.exp (2 * Real.pi * Complex.I * (q.1 : ℂ))
    have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
    let L' : Set ℂ := φ '' (Set.Icc 0 θ ×ˢ L)
    have hL' : IsCompact L' := (isCompact_Icc.prod hL).image hφ_cont
    have hK_prod : IsCompact ((Set.univ : Set (Set.Icc (0 : ℝ) θ)) ×ˢ L') :=
      isCompact_univ.prod hL'
    have hunif := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hk_tend _ hK_prod
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif ε hε)
    refine eventually_atTop.mpr ⟨N, fun j hj p hp ↦ ?_⟩
    have hjN : N ≤ j + J₀ := hj.trans (Nat.le_add_right j J₀)
    have hp' : (⟨p.1, hp.1⟩, φ p) ∈ (Set.univ : Set (Set.Icc (0 : ℝ) θ)) ×ˢ L' :=
      ⟨Set.mem_univ _, ⟨p, hp, rfl⟩⟩
    have hdist := hN (j + J₀) hjN (⟨p.1, hp.1⟩, φ p) hp'
    simp only [arcTransOp_apply, φ] at hdist
    have heq1 : (p.2 - lam n₀ * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ))) +
        lam n₀ * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ)) = p.2 := by ring
    have heq2 : (p.2 - lam n₀ * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ))) +
        lam (k (j + J₀)) * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ)) =
        p.2 + μ j * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ)) := by
      dsimp [μ, μ₀]
      ring
    rwa [heq1, heq2] at hdist

/-- Bundled `entireUniformTransSet` form of
`exists_sub_seq_mem_uniformTransSet_of_mem_arcOrbit_inter_derivedSet`. -/
theorem exists_mem_entireUniformTransSet_of_mem_arcOrbit_inter_derivedSet
    {lam : ℕ → ℂ} (hlam_lim : Tendsto (fun n ↦ ‖lam n‖) atTop atTop)
    {θ : ℝ} {f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)}
    {g : C(Set.Icc (0 : ℝ) θ × ℂ, ℂ)}
    (hg : g ∈ arcOrbit θ lam f ∩ derivedSet (arcOrbit θ lam f)) :
    ∃ μ : ℕ → ℂ, (∀ k, μ k ≠ 0) ∧ Tendsto (fun k ↦ ‖μ k‖) atTop atTop ∧
      f ∈ entireUniformTransSet μ θ f := by
  obtain ⟨μ, hμ_ne, hμ_lim, hf⟩ :=
    exists_sub_seq_mem_uniformTransSet_of_mem_arcOrbit_inter_derivedSet hlam_lim hg
  exact ⟨μ, hμ_ne, hμ_lim, (mem_entireUniformTransSet_iff.mpr hf.2)⟩

end OrbitIdentities

end Papers.arxiv_2203_00005
