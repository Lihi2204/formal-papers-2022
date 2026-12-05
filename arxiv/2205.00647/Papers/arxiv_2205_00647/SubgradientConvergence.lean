module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Verma, Marcos M. Vasconcelos,
   Urbashi Mitra, Behrouz Touri, "Maximal Dissent: a State-Dependent Way to Agree in Distributed
   Convex Optimization", arXiv:2205.00647, https://arxiv.org/abs/2205.00647. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00647.ProblemAndLyapunov

import PaperLib.Optimization.NonsmoothOptimization.StrongQuasiconvex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Almost Sure Convergence of State-Dependent Subgradient Methods

This module formalizes Section 5 and Appendices D–E of Verma–Vasconcelos–Mitra–Touri
(`arXiv:2205.00647`), proving almost sure convergence of state-dependent distributed subgradient
methods under contracting doubly stochastic averaging matrices and diminishing step sizes,
using only standard Lean axioms.

## Main declarations

* `integrable_sqrt_of_integrable`, `sq_condExp_le_condExp_sq`, `condExp_sqrt_le_sqrt_condExp`:
  integrability of `√Z` and conditional Jensen inequality for `√·` on finite measure spaces.
* `abs_sub_le_of_boundedSubgradients`, `abs_totalObj_sub_le_of_boundedSubgradients`,
  `lipschitz_of_boundedSubgradients`, `continuous_totalObj_of_boundedSubgradients`:
  global Lipschitz continuity of convex functions with uniformly bounded subgradients.
* `stronglyMeasurable_W`, `stronglyMeasurable_meanState_X`, `integrable_norm_sq_X`,
  `integrable_norm_sq_W`, `integrable_lyapunovV_X`, `integrable_lyapunovV_W`,
  `integrable_sqrt_lyapunovV_X`, `integrable_sqrt_lyapunovV_W`, `integrable_norm_meanState_sub_sq`,
  `integrable_norm_W_sub_meanState`, `integrable_totalObj_meanState`:
  measurability and `L²`/`L¹` integrability along `IsSubgradDynamics` trajectories.
* `robbins_siegmund_bounded_below`: Robbins–Siegmund theorem for processes
  uniformly bounded from below, deduced from `MeasureTheory.IsAlmostSupermartingale`.
* `condExp_sqrt_lyapunovV_W_one_le`, `condExp_sqrt_lyapunovV_W_succ_le`,
  `integral_sqrt_lyapunovV_W_one_le`, `integral_sqrt_lyapunovV_W_succ_le`,
  `dist_from_mean_tendsto_zero_and_summable`: consensus error recursion and tracking convergence.
* `iterate_decomp`: one-step conditional mean-iterate decomposition.
* `ae_tendsto_minimizer_of_quasiFejer`: almost sure convergence to the minimizer set via
  countable dense test sets.
* `ae_tendsto_optSet_of_contracting`, `ae_tendsto_optSet_of_contracting_W`: main almost sure
  convergence theorem.

## Source correspondence

*  (`arxiv-version.tex:908-914`): `robbins_siegmund_bounded_below`.
*  (`arxiv-version.tex:474-480, 917-1010`):
  `dist_from_mean_tendsto_zero_and_summable`.
*  (`arxiv-version.tex:484-493`): `iterate_decomp`.
*  (`arxiv-version.tex:497-506, 1013-1081`):
  `ae_tendsto_minimizer_of_quasiFejer`.
*  (`arxiv-version.tex:450-458, 509-528`):
  `ae_tendsto_optSet_of_contracting`, `ae_tendsto_optSet_of_contracting_W`.
-/

public section

open Filter Finset MeasureTheory Optimization PaperLib.Optimization Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2205_00647

/-! ### 1. Conditional Jensen for Square Root, Convex Lipschitz Bounds, and Integrability -/

section ConditionalJensenAndLipschitz

/-- If `Z` is integrable and `μ`-a.e. nonnegative on a finite measure space, then `√(Z ·)` is
also `μ`-integrable. -/
theorem integrable_sqrt_of_integrable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → ℝ}
    (hZ : Integrable Z μ) (hZ_nonneg : 0 ≤ᵐ[μ] Z) :
    Integrable (fun ω ↦ Real.sqrt (Z ω)) μ := by
  refine ((integrable_const (1 : ℝ)).add hZ).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable hZ.aestronglyMeasurable) ?_
  filter_upwards [hZ_nonneg] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  change Real.sqrt (Z ω) ≤ 1 + Z ω
  exact Real.sqrt_le_iff.mpr ⟨by linarith [show 0 ≤ Z ω from hω], by nlinarith⟩

/-- Conditional Cauchy–Schwarz / Jensen inequality for squaring: `(μ[Y | m])² ≤ᵐ[μ] μ[Y² | m]`
on a finite measure space whenever `Y` and `Y²` are integrable. -/
theorem sq_condExp_le_condExp_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {Y : Ω → ℝ} (hY : Integrable Y μ) (hY2 : Integrable (fun ω ↦ Y ω ^ 2) μ) :
    (fun ω ↦ (μ[Y | m] ω) ^ 2) ≤ᵐ[μ] μ[fun ω ↦ Y ω ^ 2 | m] := by
  have hrat : ∀ q : ℚ,
      ∀ᵐ ω ∂μ, 2 * (q : ℝ) * μ[Y | m] ω - (q : ℝ) ^ 2 ≤ μ[fun ω ↦ Y ω ^ 2 | m] ω := by
    intro q
    let f₁ : Ω → ℝ := (2 * (q : ℝ)) • Y
    let f₂ : Ω → ℝ := fun _ ↦ (q : ℝ) ^ 2
    have hf₁ : Integrable f₁ μ := hY.const_mul (2 * (q : ℝ))
    have hf₂ : Integrable f₂ μ := integrable_const ((q : ℝ) ^ 2)
    have hpt : f₁ - f₂ ≤ᵐ[μ] fun ω ↦ Y ω ^ 2 :=
      Eventually.of_forall fun ω ↦ by dsimp [f₁, f₂]; nlinarith [sq_nonneg (Y ω - (q : ℝ))]
    have hmono := condExp_mono (m := m) (hf₁.sub hf₂) hY2 hpt
    have hsub := condExp_sub hf₁ hf₂ m
    have hsmul : μ[f₁ | m] =ᵐ[μ] (2 * (q : ℝ)) • μ[Y | m] :=
      condExp_smul (2 * (q : ℝ)) Y m
    have hconst : μ[f₂ | m] = f₂ := condExp_const hm ((q : ℝ) ^ 2)
    filter_upwards [hmono, hsub, hsmul] with ω h1 h2 h3
    change μ[f₁ - f₂ | m] ω ≤ μ[fun ω ↦ Y ω ^ 2 | m] ω at h1
    rw [h2, Pi.sub_apply, hconst] at h1
    have h3' : μ[f₁ | m] ω = 2 * (q : ℝ) * μ[Y | m] ω := by
      simpa [smul_eq_mul] using h3
    rw [h3'] at h1
    exact h1
  filter_upwards [ae_all_iff.mpr hrat] with ω hω
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set a := μ[Y | m] ω
  set δ := Real.sqrt ε
  have hδ : 0 < δ := Real.sqrt_pos.mpr hε
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a - δ < a + δ by linarith)
  have hdiff : |a - (q : ℝ)| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hsq_lt : (a - (q : ℝ)) ^ 2 < ε := by
    have hlt : (a - (q : ℝ)) ^ 2 < δ ^ 2 := by
      nlinarith [abs_nonneg (a - (q : ℝ)), sq_abs (a - (q : ℝ))]
    simpa [δ, Real.sq_sqrt hε.le] using hlt
  have hq := hω q
  nlinarith

/-- Conditional Jensen inequality for `Real.sqrt`: `μ[√Z | m] ≤ᵐ[μ] √(μ[Z | m])` for
nonnegative integrable `Z` on a finite measure space. -/
theorem condExp_sqrt_le_sqrt_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {Z : Ω → ℝ} (hZ : Integrable Z μ) (hZ_nonneg : 0 ≤ᵐ[μ] Z) :
    μ[fun ω ↦ Real.sqrt (Z ω) | m] ≤ᵐ[μ] fun ω ↦ Real.sqrt (μ[Z | m] ω) := by
  let Y : Ω → ℝ := fun ω ↦ Real.sqrt (Z ω)
  have hY : Integrable Y μ := integrable_sqrt_of_integrable hZ hZ_nonneg
  have hY2_eq : (fun ω ↦ Y ω ^ 2) =ᵐ[μ] Z := by
    filter_upwards [hZ_nonneg] with ω hω
    exact Real.sq_sqrt hω
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) μ := hZ.congr hY2_eq.symm
  have hsq := sq_condExp_le_condExp_sq hm hY hY2
  have hcong : μ[fun ω ↦ Y ω ^ 2 | m] =ᵐ[μ] μ[Z | m] := condExp_congr_ae hY2_eq
  filter_upwards [hsq, hcong] with ω h1 h2
  rw [h2] at h1
  calc μ[Y | m] ω ≤ |μ[Y | m] ω| := le_abs_self _
    _ = Real.sqrt ((μ[Y | m] ω) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (μ[Z | m] ω) := Real.sqrt_le_sqrt h1

/-- Uniformly bounded subgradients imply global Lipschitz continuity of each local convex
objective `f i`: `|f i x - f i y| ≤ L i * ‖x - y‖`. -/
theorem abs_sub_le_of_boundedSubgradients {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : Fin n → E → ℝ} {L : Fin n → ℝ}
    (hf : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i)) (hL : BoundedSubgradients f L)
    (i : Fin n) (x y : E) :
    |f i x - f i y| ≤ L i * ‖x - y‖ := by
  have hL' := boundedSubgradients_iff.mp hL
  have hbound : ∀ u v : E, f i u - f i v ≤ L i * ‖u - v‖ := fun u v ↦ by
    obtain ⟨g, hg⟩ := ConvexOn.nonempty_hilbertSubdiff (hf i) u
    have hsub := mem_hilbertSubdiff_iff.mp hg v
    have hcs : ⟪g, u - v⟫_ℝ ≤ L i * ‖u - v‖ :=
      (real_inner_le_norm g (u - v)).trans
        (mul_le_mul_of_nonneg_right (hL' i u g hg) (norm_nonneg _))
    have hneg : -⟪g, v - u⟫_ℝ = ⟪g, u - v⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  exact abs_sub_le_iff.mpr ⟨hbound x y, by rw [norm_sub_rev]; exact hbound y x⟩

/-- Uniformly bounded subgradients imply global Lipschitz continuity of `totalObj f` with
constant `totalSubgradBound L`: `|totalObj f x - totalObj f y| ≤ totalSubgradBound L * ‖x - y‖`. -/
theorem abs_totalObj_sub_le_of_boundedSubgradients {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : Fin n → E → ℝ} {L : Fin n → ℝ}
    (hf : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i)) (hL : BoundedSubgradients f L) (x y : E) :
    |totalObj f x - totalObj f y| ≤ totalSubgradBound L * ‖x - y‖ := by
  simp only [totalObj_apply, totalSubgradBound_def, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ abs_sub_le_of_boundedSubgradients hf hL i x y)

/-- `totalObj f` is globally `LipschitzWith` constant `Real.toNNReal (totalSubgradBound L)`. -/
theorem lipschitz_of_boundedSubgradients {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : Fin n → E → ℝ} {L : Fin n → ℝ}
    (hf : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i)) (hL : BoundedSubgradients f L) :
    LipschitzWith (Real.toNNReal (totalSubgradBound L)) (totalObj f) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hnn : 0 ≤ totalSubgradBound L := by
    rw [totalSubgradBound_def]
    exact Finset.sum_nonneg fun i _ ↦ BoundedSubgradients.nonneg hf hL i
  rw [Real.coe_toNNReal _ hnn, Real.dist_eq, dist_eq_norm]
  exact abs_totalObj_sub_le_of_boundedSubgradients hf hL x y

/-- `totalObj f` is continuous under convex local objectives with bounded subgradients. -/
theorem continuous_totalObj_of_boundedSubgradients {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : Fin n → E → ℝ} {L : Fin n → ℝ}
    (hf : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i)) (hL : BoundedSubgradients f L) :
    Continuous (totalObj f) :=
  (lipschitz_of_boundedSubgradients hf hL).continuous

private lemma continuous_meanState {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    Continuous (meanState : PiLp 2 (fun _ : Fin n ↦ E) → E) := by
  have hfun : (meanState : PiLp 2 (fun _ : Fin n ↦ E) → E) =
      fun X ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, X i := funext meanState_def
  rw [hfun]
  refine Continuous.const_smul ?_ _
  exact continuous_multiset_sum Finset.univ.val fun i _ ↦
    PiLp.continuous_apply 2 (fun _ : Fin n ↦ E) i

private lemma continuous_lyapunovV {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    Continuous (lyapunovV : PiLp 2 (fun _ : Fin n ↦ E) → ℝ) := by
  have hfun : (lyapunovV : PiLp 2 (fun _ : Fin n ↦ E) → ℝ) =
      fun X ↦ ∑ i : Fin n, ‖X i - meanState X‖ ^ 2 := funext lyapunovV_def
  rw [hfun]
  refine continuous_multiset_sum Finset.univ.val fun i _ ↦ ?_
  exact (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ E) i).sub continuous_meanState).norm).pow 2

private lemma continuous_gossipAction {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × PiLp 2 (fun _ : Fin n ↦ E) ↦
      gossipAction p.1 p.2) := by
  have hfun : (fun p : Matrix (Fin n) (Fin n) ℝ × PiLp 2 (fun _ : Fin n ↦ E) ↦
      gossipAction p.1 p.2) =
      fun p ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin n, p.1 i j • p.2 j) :=
    funext fun p ↦ gossipAction_def p.1 p.2
  rw [hfun]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ E)).comp ?_
  refine continuous_pi fun i ↦ continuous_multiset_sum Finset.univ.val fun j _ ↦ ?_
  have hentry : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × PiLp 2 (fun _ : Fin n ↦ E) ↦
      p.1 i j) :=
    (continuous_apply j).comp
      ((continuous_apply i).comp
        (continuous_fst : Continuous fun p : Matrix (Fin n) (Fin n) ℝ ×
          PiLp 2 (fun _ : Fin n ↦ E) ↦ (p.1 : Fin n → Fin n → ℝ)))
  exact hentry.smul ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ E) j).comp continuous_snd)

private lemma subgradBound_nonneg_at {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ} {L : Fin n → ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hL : BoundedSubgradients f L) (ω : Ω) :
    (∀ i : Fin n, 0 ≤ L i) ∧ 0 ≤ totalSubgradBound L := by
  have hL_nn : ∀ i : Fin n, 0 ≤ L i := fun i ↦
    (norm_nonneg _).trans ((boundedSubgradients_iff.mp hL) i (W 1 ω i) (G 1 ω i)
      ((isSubgradDynamics_iff.mp hdyn).2.2.2.2.2.2 0 ω i))
  refine ⟨hL_nn, ?_⟩
  rw [totalSubgradBound_def]
  exact Finset.sum_nonneg fun i _ ↦ hL_nn i

private lemma norm_G_le_totalSubgradBound {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ} {L : Fin n → ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hL : BoundedSubgradients f L) (t : ℕ) (ω : Ω) :
    ‖G (t + 1) ω‖ ≤ totalSubgradBound L := by
  obtain ⟨hL_nn, htb_nn⟩ := subgradBound_nonneg_at hdyn hL ω
  have hG := (isSubgradDynamics_iff.mp hdyn).2.2.2.2.2.2
  have hL' := boundedSubgradients_iff.mp hL
  have hsq : ‖G (t + 1) ω‖ ^ 2 ≤ totalSubgradBound L ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i : Fin n, ‖G (t + 1) ω i‖ ^ 2
        ≤ ∑ i : Fin n, L i ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hgi := hL' i (W (t + 1) ω i) (G (t + 1) ω i) (hG t ω i)
            nlinarith [norm_nonneg (G (t + 1) ω i)]
      _ ≤ totalSubgradBound L ^ 2 := sum_sq_le_totalSubgradBound_sq hL_nn
  nlinarith [norm_nonneg (G (t + 1) ω)]

/-- Along `IsSubgradDynamics`, `W (t + 1)` is `ℱ (t + 1)`-strongly measurable. -/
theorem stronglyMeasurable_W {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (t : ℕ) :
    StronglyMeasurable[ℱ (t + 1)] (W (t + 1)) := by
  have hd := isSubgradDynamics_iff.mp hdyn
  have hfun : W (t + 1) = fun ω ↦ gossipAction (A t ω) (X t ω) := funext (hd.2.2.2.2.1 t)
  rw [hfun]
  have hX : StronglyMeasurable[ℱ (t + 1)] (X t) := (hd.1 t).mono (ℱ.mono (Nat.le_succ t))
  exact continuous_gossipAction.comp_stronglyMeasurable ((hd.2.1 t).prodMk hX)

/-- Along `IsSubgradDynamics`, `meanState (X t ·)` is `ℱ t`-strongly measurable. -/
theorem stronglyMeasurable_meanState_X {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (t : ℕ) :
    StronglyMeasurable[ℱ t] (fun ω ↦ meanState (X t ω)) :=
  continuous_meanState.comp_stronglyMeasurable ((isSubgradDynamics_iff.mp hdyn).1 t)

private lemma norm_X_le_norm_X0_add {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ} {L : Fin n → ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hL : BoundedSubgradients f L) (t : ℕ) (ω : Ω) :
    ‖X t ω‖ ≤ ‖X 0 ω‖ + (∑ k ∈ Finset.range t, |α (k + 1)|) * totalSubgradBound L := by
  have hd := isSubgradDynamics_iff.mp hdyn
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : ‖X (t + 1) ω‖ ≤ ‖X t ω‖ + |α (t + 1)| * totalSubgradBound L := by
      rw [hd.2.2.2.2.2.1 t ω, hd.2.2.2.2.1 t ω]
      have h1 : ‖gossipAction (A t ω) (X t ω) - α (t + 1) • G (t + 1) ω‖ ≤
          ‖gossipAction (A t ω) (X t ω)‖ + ‖α (t + 1) • G (t + 1) ω‖ := norm_sub_le _ _
      have h2 : ‖gossipAction (A t ω) (X t ω)‖ ≤ ‖X t ω‖ :=
        norm_gossipAction_le_of_doublyStochastic (hd.2.2.2.1 t ω) (X t ω)
      have h3 : ‖α (t + 1) • G (t + 1) ω‖ ≤ |α (t + 1)| * totalSubgradBound L := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_G_le_totalSubgradBound hdyn hL t ω) (abs_nonneg _)
      linarith
    rw [Finset.sum_range_succ, add_mul]
    linarith

/-- Square-norm integrability of `X t` along `IsSubgradDynamics` when `‖X 0‖²` is integrable. -/
theorem integrable_norm_sq_X {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ} {L : Fin n → ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hL : BoundedSubgradients f L)
    (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) (t : ℕ) :
    Integrable (fun ω ↦ ‖X t ω‖ ^ 2) μ := by
  let C : ℝ := (∑ k ∈ Finset.range t, |α (k + 1)|) * totalSubgradBound L
  have hdom : Integrable (fun ω ↦ 2 * ‖X 0 ω‖ ^ 2 + 2 * C ^ 2) μ :=
    (hX0.const_mul 2).add (integrable_const (2 * C ^ 2))
  have haesm : AEStronglyMeasurable (fun ω ↦ ‖X t ω‖ ^ 2) μ :=
    (((continuous_norm.pow 2).comp_stronglyMeasurable
      ((isSubgradDynamics_iff.mp hdyn).1 t)).mono (ℱ.le t)).aestronglyMeasurable
  refine hdom.mono' haesm (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hbd := norm_X_le_norm_X0_add hdyn hL t ω
  have hsq : ‖X t ω‖ ^ 2 ≤ (‖X 0 ω‖ + C) ^ 2 := by
    have hnn : 0 ≤ ‖X 0 ω‖ + C := (norm_nonneg _).trans hbd
    nlinarith [norm_nonneg (X t ω)]
  nlinarith [sq_nonneg (‖X 0 ω‖ - C)]

/-- Square-norm integrability of `W (t + 1)` along `IsSubgradDynamics`. -/
theorem integrable_norm_sq_W {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ} {L : Fin n → ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hL : BoundedSubgradients f L)
    (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) (t : ℕ) :
    Integrable (fun ω ↦ ‖W (t + 1) ω‖ ^ 2) μ := by
  have hd := isSubgradDynamics_iff.mp hdyn
  have haesm : AEStronglyMeasurable (fun ω ↦ ‖W (t + 1) ω‖ ^ 2) μ :=
    (((continuous_norm.pow 2).comp_stronglyMeasurable
      (stronglyMeasurable_W hdyn t)).mono (ℱ.le (t + 1))).aestronglyMeasurable
  refine (integrable_norm_sq_X hdyn hL hX0 t).mono' haesm (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hd.2.2.2.2.1 t ω]
  have hbd := norm_gossipAction_le_of_doublyStochastic (hd.2.2.2.1 t ω) (X t ω)
  nlinarith [norm_nonneg (gossipAction (A t ω) (X t ω))]

/-- Integrability of `lyapunovV (X t ·)` along `IsSubgradDynamics`. -/
theorem integrable_lyapunovV_X {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ} {L : Fin n → ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hL : BoundedSubgradients f L)
    (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) (t : ℕ) :
    Integrable (fun ω ↦ lyapunovV (X t ω)) μ := by
  have haesm : AEStronglyMeasurable (fun ω ↦ lyapunovV (X t ω)) μ :=
    ((continuous_lyapunovV.comp_stronglyMeasurable
      ((isSubgradDynamics_iff.mp hdyn).1 t)).mono (ℱ.le t)).aestronglyMeasurable
  refine (integrable_norm_sq_X hdyn hL hX0 t).mono' haesm (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (lyapunovV_nonneg _)]
  exact lyapunovV_le_norm_sq _

/-- Integrability of `lyapunovV (W (t + 1) ·)` along `IsSubgradDynamics`. -/
theorem integrable_lyapunovV_W {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ} {L : Fin n → ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hL : BoundedSubgradients f L)
    (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) (t : ℕ) :
    Integrable (fun ω ↦ lyapunovV (W (t + 1) ω)) μ := by
  have haesm : AEStronglyMeasurable (fun ω ↦ lyapunovV (W (t + 1) ω)) μ :=
    ((continuous_lyapunovV.comp_stronglyMeasurable
      (stronglyMeasurable_W hdyn t)).mono (ℱ.le (t + 1))).aestronglyMeasurable
  refine (integrable_norm_sq_W hdyn hL hX0 t).mono' haesm (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (lyapunovV_nonneg _)]
  exact lyapunovV_le_norm_sq _

/-- Integrability of `√(lyapunovV (X t ·))` along `IsSubgradDynamics`. -/
theorem integrable_sqrt_lyapunovV_X {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ} {L : Fin n → ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hL : BoundedSubgradients f L)
    (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) (t : ℕ) :
    Integrable (fun ω ↦ Real.sqrt (lyapunovV (X t ω))) μ :=
  integrable_sqrt_of_integrable (integrable_lyapunovV_X hdyn hL hX0 t)
    (Eventually.of_forall fun ω ↦ lyapunovV_nonneg (X t ω))

/-- Integrability of `√(lyapunovV (W (t + 1) ·))` along `IsSubgradDynamics`. -/
theorem integrable_sqrt_lyapunovV_W {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ} {L : Fin n → ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hL : BoundedSubgradients f L)
    (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) (t : ℕ) :
    Integrable (fun ω ↦ Real.sqrt (lyapunovV (W (t + 1) ω))) μ :=
  integrable_sqrt_of_integrable (integrable_lyapunovV_W hdyn hL hX0 t)
    (Eventually.of_forall fun ω ↦ lyapunovV_nonneg (W (t + 1) ω))

private lemma norm_meanState_sq_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    ‖meanState X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
  by_cases hn : n = 0
  · subst hn
    simp [meanState_def]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hmul : ‖meanState X‖ ^ 2 ≤ (n : ℝ) * ‖meanState X‖ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hn1
    have hid := lyapunovV_add_mul_norm_meanState_sq X
    linarith [lyapunovV_nonneg X]

/-- Square-norm integrability of `meanState (X t ·) - v` along `IsSubgradDynamics`. -/
theorem integrable_norm_meanState_sub_sq {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ} {L : Fin n → ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hL : BoundedSubgradients f L)
    (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) (v : E) (t : ℕ) :
    Integrable (fun ω ↦ ‖meanState (X t ω) - v‖ ^ 2) μ := by
  have hsm : StronglyMeasurable[ℱ t] (fun ω ↦ ‖meanState (X t ω) - v‖ ^ 2) :=
    ((continuous_norm.pow 2).comp (continuous_id.sub continuous_const)).comp_stronglyMeasurable
      (stronglyMeasurable_meanState_X hdyn t)
  have hdom : Integrable (fun ω ↦ 2 * ‖X t ω‖ ^ 2 + 2 * ‖v‖ ^ 2) μ :=
    ((integrable_norm_sq_X hdyn hL hX0 t).const_mul 2).add (integrable_const (2 * ‖v‖ ^ 2))
  refine hdom.mono' (hsm.mono (ℱ.le t)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have htri : ‖meanState (X t ω) - v‖ ^ 2 ≤ 2 * ‖meanState (X t ω)‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    have h1 : ‖meanState (X t ω) - v‖ ≤ ‖meanState (X t ω)‖ + ‖v‖ := norm_sub_le _ _
    nlinarith [norm_nonneg (meanState (X t ω) - v), sq_nonneg (‖meanState (X t ω)‖ - ‖v‖)]
  linarith [norm_meanState_sq_le (X t ω)]

/-- Integrability of individual deviation `‖W (t + 1) · i - meanState (X t ·)‖`. -/
theorem integrable_norm_W_sub_meanState {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ} {L : Fin n → ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hL : BoundedSubgradients f L)
    (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) (i : Fin n) (t : ℕ) :
    Integrable (fun ω ↦ ‖W (t + 1) ω i - meanState (X t ω)‖) μ := by
  have hd := isSubgradDynamics_iff.mp hdyn
  have hW_i : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ W (t + 1) ω i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ E) i).comp_stronglyMeasurable
      (stronglyMeasurable_W hdyn t)
  have hm_X : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ meanState (X t ω)) :=
    (stronglyMeasurable_meanState_X hdyn t).mono (ℱ.mono (Nat.le_succ t))
  have haesm : AEStronglyMeasurable (fun ω ↦ ‖W (t + 1) ω i - meanState (X t ω)‖) μ :=
    ((continuous_norm.comp_stronglyMeasurable (hW_i.sub hm_X)).mono
      (ℱ.le (t + 1))).aestronglyMeasurable
  refine (integrable_sqrt_lyapunovV_W hdyn hL hX0 t).mono' haesm (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hmean : meanState (X t ω) = meanState (W (t + 1) ω) := by
    rw [hd.2.2.2.2.1 t ω, meanState_gossipAction_of_doublyStochastic (hd.2.2.2.1 t ω)]
  rw [hmean]
  exact norm_sub_meanState_le_sqrt_lyapunovV (W (t + 1) ω) i

/-- Integrability of `totalObj f (meanState (X t ·))` along `IsSubgradDynamics`. -/
theorem integrable_totalObj_meanState {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ} {L : Fin n → ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ)
    (hf : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i)) (hL : BoundedSubgradients f L)
    (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) (t : ℕ) :
    Integrable (fun ω ↦ totalObj f (meanState (X t ω))) μ := by
  have hcont := continuous_totalObj_of_boundedSubgradients hf hL
  have haesm : AEStronglyMeasurable (fun ω ↦ totalObj f (meanState (X t ω))) μ :=
    ((hcont.comp_stronglyMeasurable (stronglyMeasurable_meanState_X hdyn t)).mono
      (ℱ.le t)).aestronglyMeasurable
  have hL_nn : 0 ≤ totalSubgradBound L := by
    rw [totalSubgradBound_def]
    exact Finset.sum_nonneg fun i _ ↦ BoundedSubgradients.nonneg hf hL i
  have hdom : Integrable
      (fun ω ↦ |totalObj f 0| + totalSubgradBound L * (1 + ‖X t ω‖ ^ 2)) μ :=
    (integrable_const _).add
      (((integrable_const (1 : ℝ)).add (integrable_norm_sq_X hdyn hL hX0 t)).const_mul _)
  refine hdom.mono' haesm (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hlip := abs_totalObj_sub_le_of_boundedSubgradients hf hL (meanState (X t ω)) 0
  rw [sub_zero] at hlip
  have htri : |totalObj f (meanState (X t ω))| ≤
      |totalObj f (meanState (X t ω)) - totalObj f 0| + |totalObj f 0| := by
    calc |totalObj f (meanState (X t ω))|
        = |(totalObj f (meanState (X t ω)) - totalObj f 0) + totalObj f 0| := by ring_nf
      _ ≤ |totalObj f (meanState (X t ω)) - totalObj f 0| + |totalObj f 0| := abs_add_le _ _
  have hnorm : ‖meanState (X t ω)‖ ≤ 1 + ‖X t ω‖ ^ 2 := by
    have h1 : ‖meanState (X t ω)‖ ≤ 1 + ‖meanState (X t ω)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖meanState (X t ω)‖ - 1)]
    linarith [norm_meanState_sq_le (X t ω)]
  nlinarith

end ConditionalJensenAndLipschitz

/-! ### 2. Robbins–Siegmund Theorem Wrapper (`thm:R-S`) -/

section RobbinsSiegmundWrapper

/-- Robbins–Siegmund convergence theorem for adapted processes `u` uniformly
bounded from below on a probability space. -/
theorem robbins_siegmund_bounded_below {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {u v q w : ℕ → Ω → ℝ}
    (hu_adp : StronglyAdapted ℱ u) (hv_adp : StronglyAdapted ℱ v)
    (hq_adp : StronglyAdapted ℱ q) (hw_adp : StronglyAdapted ℱ w)
    (hu_int : ∀ t, Integrable (u t) μ)
    (hu_lb : ∃ C : ℝ, ∀ t, (fun _ ↦ -C) ≤ᵐ[μ] u t)
    (hv_nn : ∀ t, 0 ≤ᵐ[μ] v t) (hq_nn : ∀ t, 0 ≤ᵐ[μ] q t) (hw_nn : ∀ t, 0 ≤ᵐ[μ] w t)
    (hq_sum : ∀ᵐ ω ∂μ, Summable (fun t ↦ q t ω))
    (hw_sum : ∀ᵐ ω ∂μ, Summable (fun t ↦ w t ω))
    (hineq : ∀ t, μ[u (t + 1) | ℱ t] ≤ᵐ[μ] fun ω ↦ (1 + q t ω) * u t ω - v t ω + w t ω) :
    (∀ᵐ ω ∂μ, Summable (fun t ↦ v t ω)) ∧
      ∀ᵐ ω ∂μ, ∃ u_lim : ℝ, Tendsto (fun t ↦ u t ω) atTop (𝓝 u_lim) := by
  obtain ⟨C, hC⟩ := hu_lb
  let M : ℝ := max C 0
  have hM_nn : 0 ≤ M := le_max_right C 0
  let V : ℕ → Ω → ℝ := fun t ω ↦ u t ω + M
  have hV_adp : StronglyAdapted ℱ V := fun t ↦ (hu_adp t).add stronglyMeasurable_const
  have hV_int : ∀ t, Integrable (V t) μ := fun t ↦ (hu_int t).add (integrable_const M)
  have hV_nn : ∀ t, 0 ≤ᵐ[μ] V t := fun t ↦ by
    filter_upwards [hC t] with ω hω
    have hMC : -M ≤ -C := neg_le_neg (le_max_left C 0)
    change 0 ≤ u t ω + M
    linarith
  have hV_ineq : ∀ t, μ[V (t + 1) | ℱ t] ≤ᵐ[μ]
      fun ω ↦ (1 + q t ω) * V t ω - v t ω + w t ω := fun t ↦ by
    have hadd : μ[V (t + 1) | ℱ t] =ᵐ[μ] μ[u (t + 1) | ℱ t] + μ[fun _ ↦ M | ℱ t] :=
      condExp_add (hu_int (t + 1)) (integrable_const M) (ℱ t)
    have hconst : μ[fun _ : Ω ↦ M | ℱ t] = fun _ ↦ M := condExp_const (ℱ.le t) M
    filter_upwards [hadd, hineq t, hq_nn t] with ω h1 h2 hqω
    have h1' : μ[V (t + 1) | ℱ t] ω = μ[u (t + 1) | ℱ t] ω + M := by
      simpa [hconst] using h1
    have hMq : 0 ≤ q t ω * M := mul_nonneg hqω hM_nn
    dsimp [V]
    linarith
  have hasm : IsAlmostSupermartingale V q v w ℱ μ :=
    isAlmostSupermartingale_iff.mpr
      ⟨hV_adp, hq_adp, hv_adp, hw_adp, hV_int, hV_nn, hq_nn, hv_nn, hw_nn, hV_ineq⟩
  obtain ⟨hv_res, hV_lim⟩ := hasm.ae_summable_and_exists_tendsto hq_sum hw_sum
  refine ⟨hv_res, ?_⟩
  filter_upwards [hV_lim] with ω ⟨z, _, hz⟩
  refine ⟨z - M, ?_⟩
  simpa [V] using hz.sub_const M

end RobbinsSiegmundWrapper

/-! ### 3. Tracking Error Bound (`lemma:dist_from_mean`) -/

section DistFromMean

/-- One-step conditional expectation recursion for `√(lyapunovV (W 1))` from `X 0`. -/
theorem condExp_sqrt_lyapunovV_W_one_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ}
    {L : Fin n → ℝ} {lam : ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hcon : IsContractingWith A X ℱ μ lam)
    (hL : BoundedSubgradients f L) (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) :
    μ[fun ω ↦ Real.sqrt (lyapunovV (W 1 ω)) | ℱ 0] ≤ᵐ[μ]
      fun ω ↦ Real.sqrt lam * Real.sqrt (lyapunovV (X 0 ω)) := by
  have hd := isSubgradDynamics_iff.mp hdyn
  have hc := isContractingWith_iff.mp hcon
  have hVW1 : Integrable (fun ω ↦ lyapunovV (W 1 ω)) μ :=
    integrable_lyapunovV_W hdyn hL hX0 0
  have hjensen := condExp_sqrt_le_sqrt_condExp (ℱ.le 0) hVW1
    (Eventually.of_forall fun ω ↦ lyapunovV_nonneg (W 1 ω))
  have hcon0 : μ[fun ω ↦ lyapunovV (W 1 ω) | ℱ 0] ≤ᵐ[μ] fun ω ↦ lam * lyapunovV (X 0 ω) := by
    have heq : (fun ω ↦ lyapunovV (W 1 ω)) = fun ω ↦ lyapunovV (gossipAction (A 0 ω) (X 0 ω)) :=
      funext fun ω ↦ congrArg lyapunovV (hd.2.2.2.2.1 0 ω)
    rw [heq]
    exact hc.2.2 0
  filter_upwards [hjensen, hcon0] with ω h1 h2
  calc μ[fun ω ↦ Real.sqrt (lyapunovV (W 1 ω)) | ℱ 0] ω
      ≤ Real.sqrt (μ[fun ω ↦ lyapunovV (W 1 ω) | ℱ 0] ω) := h1
    _ ≤ Real.sqrt (lam * lyapunovV (X 0 ω)) := Real.sqrt_le_sqrt h2
    _ = Real.sqrt lam * Real.sqrt (lyapunovV (X 0 ω)) := Real.sqrt_mul hc.1 _

private lemma lyapunovV_X_succ_le_sq {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ} {L : Fin n → ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hL : BoundedSubgradients f L)
    (hα : ∀ t, 0 ≤ α (t + 1)) (t : ℕ) (ω : Ω) :
    lyapunovV (X (t + 1) ω) ≤
      (Real.sqrt (lyapunovV (W (t + 1) ω)) + totalSubgradBound L * α (t + 1)) ^ 2 := by
  have hd := isSubgradDynamics_iff.mp hdyn
  obtain ⟨_, htb_nn⟩ := subgradBound_nonneg_at hdyn hL ω
  have hsplit : X (t + 1) ω = W (t + 1) ω + -(α (t + 1) • G (t + 1) ω) := by
    rw [hd.2.2.2.2.2.1 t ω, sub_eq_add_neg]
  have hsqrt_bd : Real.sqrt (lyapunovV (-(α (t + 1) • G (t + 1) ω))) ≤
      totalSubgradBound L * α (t + 1) := by
    have hV_le : lyapunovV (-(α (t + 1) • G (t + 1) ω)) ≤
        (totalSubgradBound L * α (t + 1)) ^ 2 := by
      refine (lyapunovV_le_norm_sq _).trans ?_
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα t), mul_pow]
      have hG := norm_G_le_totalSubgradBound hdyn hL t ω
      have hG2 : ‖G (t + 1) ω‖ ^ 2 ≤ totalSubgradBound L ^ 2 := by
        nlinarith [norm_nonneg (G (t + 1) ω)]
      nlinarith [sq_nonneg (α (t + 1))]
    exact (Real.sqrt_le_sqrt hV_le).trans_eq (Real.sqrt_sq (mul_nonneg htb_nn (hα t)))
  have htri : Real.sqrt (lyapunovV (X (t + 1) ω)) ≤
      Real.sqrt (lyapunovV (W (t + 1) ω)) + totalSubgradBound L * α (t + 1) := by
    rw [hsplit]
    linarith [sqrt_lyapunovV_add_le (W (t + 1) ω) (-(α (t + 1) • G (t + 1) ω)), hsqrt_bd]
  rw [← Real.sq_sqrt (lyapunovV_nonneg (X (t + 1) ω))]
  nlinarith [Real.sqrt_nonneg (lyapunovV (X (t + 1) ω))]

/-- One-step conditional expectation recursion for `√(lyapunovV (W (t + 2)))` from
`√(lyapunovV (W (t + 1)))`, assuming only `∀ t, 0 ≤ α (t + 1)`. -/
theorem condExp_sqrt_lyapunovV_W_succ_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ}
    {L : Fin n → ℝ} {lam : ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hcon : IsContractingWith A X ℱ μ lam)
    (hL : BoundedSubgradients f L) (hα : ∀ t, 0 ≤ α (t + 1))
    (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) (t : ℕ) :
    μ[fun ω ↦ Real.sqrt (lyapunovV (W (t + 2) ω)) | ℱ (t + 1)] ≤ᵐ[μ]
      fun ω ↦ Real.sqrt lam *
        (Real.sqrt (lyapunovV (W (t + 1) ω)) + totalSubgradBound L * α (t + 1)) := by
  have hd := isSubgradDynamics_iff.mp hdyn
  have hc := isContractingWith_iff.mp hcon
  have hVW2 : Integrable (fun ω ↦ lyapunovV (W (t + 2) ω)) μ :=
    integrable_lyapunovV_W hdyn hL hX0 (t + 1)
  have hjensen := condExp_sqrt_le_sqrt_condExp (ℱ.le (t + 1)) hVW2
    (Eventually.of_forall fun ω ↦ lyapunovV_nonneg (W (t + 2) ω))
  have hcon1 : μ[fun ω ↦ lyapunovV (W (t + 2) ω) | ℱ (t + 1)] ≤ᵐ[μ]
      fun ω ↦ lam * lyapunovV (X (t + 1) ω) := by
    have heq : (fun ω ↦ lyapunovV (W (t + 2) ω)) =
        fun ω ↦ lyapunovV (gossipAction (A (t + 1) ω) (X (t + 1) ω)) :=
      funext fun ω ↦ congrArg lyapunovV (hd.2.2.2.2.1 (t + 1) ω)
    rw [heq]
    exact hc.2.2 (t + 1)
  filter_upwards [hjensen, hcon1] with ω h1 h2
  obtain ⟨_, htb_nn⟩ := subgradBound_nonneg_at hdyn hL ω
  have h3 : lam * lyapunovV (X (t + 1) ω) ≤
      (Real.sqrt lam * (Real.sqrt (lyapunovV (W (t + 1) ω)) +
        totalSubgradBound L * α (t + 1))) ^ 2 := by
    have hV := lyapunovV_X_succ_le_sq hdyn hL hα t ω
    calc lam * lyapunovV (X (t + 1) ω)
        ≤ lam * (Real.sqrt (lyapunovV (W (t + 1) ω)) + totalSubgradBound L * α (t + 1)) ^ 2 :=
            mul_le_mul_of_nonneg_left hV hc.1
      _ = (Real.sqrt lam * (Real.sqrt (lyapunovV (W (t + 1) ω)) +
            totalSubgradBound L * α (t + 1))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hc.1]
  have hnonneg : 0 ≤ Real.sqrt lam *
      (Real.sqrt (lyapunovV (W (t + 1) ω)) + totalSubgradBound L * α (t + 1)) :=
    mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg htb_nn (hα t)))
  calc μ[fun ω ↦ Real.sqrt (lyapunovV (W (t + 2) ω)) | ℱ (t + 1)] ω
      ≤ Real.sqrt (μ[fun ω ↦ lyapunovV (W (t + 2) ω) | ℱ (t + 1)] ω) := h1
    _ ≤ Real.sqrt (lam * lyapunovV (X (t + 1) ω)) := Real.sqrt_le_sqrt h2
    _ ≤ Real.sqrt ((Real.sqrt lam * (Real.sqrt (lyapunovV (W (t + 1) ω)) +
          totalSubgradBound L * α (t + 1))) ^ 2) := Real.sqrt_le_sqrt h3
    _ = Real.sqrt lam * (Real.sqrt (lyapunovV (W (t + 1) ω)) +
          totalSubgradBound L * α (t + 1)) := Real.sqrt_sq hnonneg

/-- One-step expectation bound for `√(lyapunovV (W 1))` in terms of `√(lyapunovV (X 0))`. -/
theorem integral_sqrt_lyapunovV_W_one_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ}
    {L : Fin n → ℝ} {lam : ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hcon : IsContractingWith A X ℱ μ lam)
    (hL : BoundedSubgradients f L) (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) :
    ∫ ω, Real.sqrt (lyapunovV (W 1 ω)) ∂μ ≤
      Real.sqrt lam * ∫ ω, Real.sqrt (lyapunovV (X 0 ω)) ∂μ := by
  have hint_X : Integrable (fun ω ↦ Real.sqrt (lyapunovV (X 0 ω))) μ :=
    integrable_sqrt_lyapunovV_X hdyn hL hX0 0
  have hmono := integral_mono_ae integrable_condExp (hint_X.const_mul (Real.sqrt lam))
    (condExp_sqrt_lyapunovV_W_one_le hdyn hcon hL hX0)
  rw [integral_condExp (ℱ.le 0), integral_const_mul] at hmono
  exact hmono

/-- One-step expectation recursion for `√(lyapunovV (W (t + 2)))` in terms of
`√(lyapunovV (W (t + 1)))`, assuming only `∀ t, 0 ≤ α (t + 1)`. -/
theorem integral_sqrt_lyapunovV_W_succ_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ}
    {L : Fin n → ℝ} {lam : ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hcon : IsContractingWith A X ℱ μ lam)
    (hL : BoundedSubgradients f L) (hα : ∀ t, 0 ≤ α (t + 1))
    (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) (t : ℕ) :
    ∫ ω, Real.sqrt (lyapunovV (W (t + 2) ω)) ∂μ ≤
      Real.sqrt lam *
        (∫ ω, Real.sqrt (lyapunovV (W (t + 1) ω)) ∂μ + totalSubgradBound L * α (t + 1)) := by
  have hint_W1 : Integrable (fun ω ↦ Real.sqrt (lyapunovV (W (t + 1) ω))) μ :=
    integrable_sqrt_lyapunovV_W hdyn hL hX0 t
  have hint_rhs : Integrable (fun ω ↦ Real.sqrt lam *
      (Real.sqrt (lyapunovV (W (t + 1) ω)) + totalSubgradBound L * α (t + 1))) μ :=
    (hint_W1.add (integrable_const _)).const_mul _
  have hmono := integral_mono_ae integrable_condExp hint_rhs
    (condExp_sqrt_lyapunovV_W_succ_le hdyn hcon hL hα hX0 t)
  rw [integral_condExp (ℱ.le (t + 1)), integral_const_mul,
    integral_add hint_W1 (integrable_const _), integral_const] at hmono
  simpa using hmono

private lemma summable_alpha_mul_integral_sqrt_lyapunovV {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ}
    {L : Fin n → ℝ} {lam : ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hcon : IsContractingWith A X ℱ μ lam)
    (hL : BoundedSubgradients f L) (hα : DiminishingStepSize α)
    (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) :
    Summable (fun t ↦ α (t + 1) * ∫ ω, Real.sqrt (lyapunovV (W (t + 1) ω)) ∂μ) := by
  have hα' := diminishingStepSize_iff.mp hα
  have hc := isContractingWith_iff.mp hcon
  have hne : (Set.univ : Set Ω).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simpa [h] using (measure_univ (μ := μ))
  obtain ⟨ω₀, _⟩ := hne
  obtain ⟨_, htb_nn⟩ := subgradBound_nonneg_at hdyn hL ω₀
  let u : ℕ → ℝ := fun t ↦ α (t + 1) * ∫ ω, Real.sqrt (lyapunovV (W (t + 1) ω)) ∂μ
  let C : ℝ := Real.sqrt lam * totalSubgradBound L
  have hu_nn : ∀ t, 0 ≤ u t := fun t ↦
    mul_nonneg (hα'.1 (t + 1)).le (integral_nonneg fun ω ↦ Real.sqrt_nonneg _)
  have hstep : ∀ t, (1 - Real.sqrt lam) * u t ≤ u t - u (t + 1) + C * α (t + 1) ^ 2 := by
    intro t
    have hrec := integral_sqrt_lyapunovV_W_succ_le hdyn hcon hL (fun k ↦ (hα'.1 (k + 1)).le) hX0 t
    have hanti : α (t + 2) ≤ α (t + 1) := hα'.2.1 (Nat.le_succ (t + 1))
    have hpos_fac : 0 ≤ Real.sqrt lam *
        (∫ ω, Real.sqrt (lyapunovV (W (t + 1) ω)) ∂μ + totalSubgradBound L * α (t + 1)) :=
      mul_nonneg (Real.sqrt_nonneg _)
        (add_nonneg (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)
          (mul_nonneg htb_nn (hα'.1 (t + 1)).le))
    have hu_succ : u (t + 1) ≤ α (t + 1) * (Real.sqrt lam *
        (∫ ω, Real.sqrt (lyapunovV (W (t + 1) ω)) ∂μ + totalSubgradBound L * α (t + 1))) :=
      (mul_le_mul_of_nonneg_left hrec (hα'.1 (t + 2)).le).trans
        (mul_le_mul_of_nonneg_right hanti hpos_fac)
    have heq : α (t + 1) * (Real.sqrt lam * (∫ ω, Real.sqrt (lyapunovV (W (t + 1) ω)) ∂μ +
        totalSubgradBound L * α (t + 1))) =
        Real.sqrt lam * u t + C * α (t + 1) ^ 2 := by
      dsimp [u, C]; ring
    linarith
  have hsum_sq : Summable (fun t ↦ α (t + 1) ^ 2) := (diminishingStepSize_iff.mp (hα.shift 1)).2.2.2
  have hC_nn : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) htb_nn
  have hpos : 0 < 1 - Real.sqrt lam := by
    have hlt1 : Real.sqrt lam < 1 := Real.sqrt_lt' (by norm_num) |>.mpr (by linarith [hc.2.1])
    linarith
  have hpartial : ∀ N : ℕ, ∑ t ∈ Finset.range N, u t ≤
      (u 0 + C * ∑' t, α (t + 1) ^ 2) / (1 - Real.sqrt lam) := by
    intro N
    have hsum_step : (1 - Real.sqrt lam) * ∑ t ∈ Finset.range N, u t ≤
        (∑ t ∈ Finset.range N, (u t - u (t + 1))) + C * ∑ t ∈ Finset.range N, α (t + 1) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun t _ ↦ hstep t
    have htel : ∑ t ∈ Finset.range N, (u t - u (t + 1)) = u 0 - u N := by
      simpa using Finset.sum_range_sub' u N
    have hsq_le : ∑ t ∈ Finset.range N, α (t + 1) ^ 2 ≤ ∑' t, α (t + 1) ^ 2 :=
      hsum_sq.sum_le_tsum (Finset.range N) fun t _ ↦ sq_nonneg _
    have hle : (1 - Real.sqrt lam) * ∑ t ∈ Finset.range N, u t ≤
        u 0 + C * ∑' t, α (t + 1) ^ 2 := by
      nlinarith [hu_nn N]
    exact (le_div_iff₀ hpos).mpr (by linarith)
  exact summable_of_sum_range_le hu_nn hpartial

/-- Tracking error convergence and summability: under
contracting doubly stochastic matrices and diminishing step sizes, for a.e. `ω` and all `i`,
`‖W (t + 1) ω i - meanState (X t ω)‖ → 0` and
`∑ t, α (t + 1) * 𝔼[‖W (t + 1) · i - meanState (X t ·)‖ | ℱ t] < ∞`. -/
theorem dist_from_mean_tendsto_zero_and_summable {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ} {L : Fin n → ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hcon : IsContracting A X ℱ μ)
    (hf : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i)) (hL : BoundedSubgradients f L)
    (hα : DiminishingStepSize α) (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) :
    (∀ᵐ ω ∂μ, ∀ i : Fin n,
      Tendsto (fun t ↦ ‖W (t + 1) ω i - meanState (X t ω)‖) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, ∀ i : Fin n, Summable (fun t ↦
        α (t + 1) * μ[fun ω' ↦ ‖W (t + 1) ω' i - meanState (X t ω')‖ | ℱ t] ω)) := by
  have hd := isSubgradDynamics_iff.mp hdyn
  have hα' := diminishingStepSize_iff.mp hα
  have hα_shift := diminishingStepSize_iff.mp (hα.shift 1)
  obtain ⟨lam, ⟨hlam0, hlam1⟩, hcon_ineq⟩ := isContracting_iff.mp hcon
  have hconWith : IsContractingWith A X ℱ μ lam :=
    isContractingWith_iff.mpr ⟨hlam0.le, hlam1, hcon_ineq⟩
  have hsum_int : Summable (fun t ↦ α (t + 1) * ∫ ω, Real.sqrt (lyapunovV (W (t + 1) ω)) ∂μ) :=
    summable_alpha_mul_integral_sqrt_lyapunovV hdyn hconWith hL hα hX0
  have hae_sum_sqrt :
      ∀ᵐ ω ∂μ, Summable (fun t ↦ α (t + 1) * Real.sqrt (lyapunovV (W (t + 1) ω))) := by
    refine ae_summable_of_nonneg_of_summable_integral ?_ ?_ ?_
    · exact fun t ↦ (integrable_sqrt_lyapunovV_W hdyn hL hX0 t).const_mul (α (t + 1))
    · exact fun t ↦ Eventually.of_forall fun ω ↦
        mul_nonneg (hα'.1 (t + 1)).le (Real.sqrt_nonneg _)
    · simpa only [integral_const_mul] using hsum_int
  have hae_sum_cond : ∀ i : Fin n, ∀ᵐ ω ∂μ, Summable (fun t ↦
      α (t + 1) * μ[fun ω' ↦ ‖W (t + 1) ω' i - meanState (X t ω')‖ | ℱ t] ω) := by
    intro i
    refine ae_summable_of_nonneg_of_summable_integral ?_ ?_ ?_
    · exact fun _ ↦ integrable_condExp.const_mul _
    · intro t
      have hnn := condExp_nonneg (m := ℱ t) (μ := μ)
        (Eventually.of_forall fun ω' ↦ norm_nonneg (W (t + 1) ω' i - meanState (X t ω')))
      filter_upwards [hnn] with ω hω
      exact mul_nonneg (hα'.1 (t + 1)).le hω
    · refine hsum_int.of_nonneg_of_le (fun t ↦ ?_) (fun t ↦ ?_)
      · rw [integral_const_mul]
        refine mul_nonneg (hα'.1 (t + 1)).le (integral_nonneg_of_ae ?_)
        exact condExp_nonneg
          (Eventually.of_forall fun ω' ↦ norm_nonneg (W (t + 1) ω' i - meanState (X t ω')))
      · rw [integral_const_mul, integral_condExp (ℱ.le t)]
        refine mul_le_mul_of_nonneg_left ?_ (hα'.1 (t + 1)).le
        refine integral_mono (integrable_norm_W_sub_meanState hdyn hL hX0 i t)
          (integrable_sqrt_lyapunovV_W hdyn hL hX0 t) fun ω ↦ ?_
        have hmean : meanState (X t ω) = meanState (W (t + 1) ω) := by
          rw [hd.2.2.2.2.1 t ω, meanState_gossipAction_of_doublyStochastic (hd.2.2.2.1 t ω)]
        rw [hmean]
        exact norm_sub_meanState_le_sqrt_lyapunovV (W (t + 1) ω) i
  have hpart2 : ∀ᵐ ω ∂μ, ∀ i : Fin n, Summable (fun t ↦
      α (t + 1) * μ[fun ω' ↦ ‖W (t + 1) ω' i - meanState (X t ω')‖ | ℱ t] ω) :=
    ae_all_iff.mpr hae_sum_cond
  let ℱ' : Filtration ℕ mΩ :=
    { seq := fun t ↦ ℱ (t + 1)
      mono' := fun a b hab ↦ ℱ.mono (Nat.add_le_add_right hab 1)
      le' := fun t ↦ ℱ.le (t + 1) }
  let u : ℕ → Ω → ℝ := fun t ω ↦ lyapunovV (W (t + 1) ω)
  let w : ℕ → Ω → ℝ := fun t ω ↦
    2 * lam * totalSubgradBound L * (α (t + 1) * Real.sqrt (lyapunovV (W (t + 1) ω))) +
      lam * totalSubgradBound L ^ 2 * α (t + 1) ^ 2
  have htb_nn : 0 ≤ totalSubgradBound L := by
    rw [totalSubgradBound_def]
    exact Finset.sum_nonneg fun i _ ↦ BoundedSubgradients.nonneg hf hL i
  have hu_adp : StronglyAdapted ℱ' u := fun t ↦
    continuous_lyapunovV.comp_stronglyMeasurable (stronglyMeasurable_W hdyn t)
  have hw_adp : StronglyAdapted ℱ' w := fun t ↦
    ((((Real.continuous_sqrt.comp continuous_lyapunovV).comp_stronglyMeasurable
      (stronglyMeasurable_W hdyn t)).const_mul _).const_mul _).add stronglyMeasurable_const
  have hw_nn : ∀ t, 0 ≤ᵐ[μ] w t := fun t ↦ Eventually.of_forall fun ω ↦ by
    dsimp [w]
    positivity [hlam0.le, htb_nn, (hα'.1 (t + 1)).le, Real.sqrt_nonneg (lyapunovV (W (t + 1) ω))]
  have hw_sum : ∀ᵐ ω ∂μ, Summable (fun t ↦ w t ω) := by
    filter_upwards [hae_sum_sqrt] with ω hω
    exact (hω.mul_left _).add (hα_shift.2.2.2.mul_left _)
  have hineq : ∀ t, μ[u (t + 1) | ℱ' t] ≤ᵐ[μ] fun ω ↦ (1 + 0) * u t ω - 0 + w t ω := by
    intro t
    have hcon1 : μ[u (t + 1) | ℱ (t + 1)] ≤ᵐ[μ] fun ω ↦ lam * lyapunovV (X (t + 1) ω) := by
      have heq : u (t + 1) = fun ω ↦ lyapunovV (gossipAction (A (t + 1) ω) (X (t + 1) ω)) :=
        funext fun ω ↦ congrArg lyapunovV (hd.2.2.2.2.1 (t + 1) ω)
      rw [heq]
      exact hcon_ineq (t + 1)
    filter_upwards [hcon1] with ω hω
    have hV := lyapunovV_X_succ_le_sq hdyn hL (fun k ↦ (hα'.1 (k + 1)).le) t ω
    have hlam_V : lam * lyapunovV (W (t + 1) ω) ≤ lyapunovV (W (t + 1) ω) :=
      mul_le_of_le_one_left (lyapunovV_nonneg _) hlam1.le
    have hsq_eq : (Real.sqrt (lyapunovV (W (t + 1) ω)) + totalSubgradBound L * α (t + 1)) ^ 2 =
        lyapunovV (W (t + 1) ω) +
          2 * totalSubgradBound L * (α (t + 1) * Real.sqrt (lyapunovV (W (t + 1) ω))) +
          totalSubgradBound L ^ 2 * α (t + 1) ^ 2 := by
      rw [add_sq, Real.sq_sqrt (lyapunovV_nonneg _)]
      ring
    have hmul := mul_le_mul_of_nonneg_left (hV.trans_eq hsq_eq) hlam0.le
    change μ[u (t + 1) | ℱ (t + 1)] ω ≤ (1 + 0) * u t ω - 0 + w t ω
    dsimp [u, w]
    linarith
  obtain ⟨_, hu_lim⟩ := robbins_siegmund_bounded_below hu_adp (stronglyAdapted_zero ℝ ℱ')
    (stronglyAdapted_zero ℝ ℱ') hw_adp (fun t ↦ integrable_lyapunovV_W hdyn hL hX0 t)
    ⟨0, fun t ↦ Eventually.of_forall fun ω ↦ by simpa using lyapunovV_nonneg (W (t + 1) ω)⟩
    (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
    (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl) hw_nn
    (Eventually.of_forall fun _ ↦ summable_zero) hw_sum hineq
  have hpart1 : ∀ᵐ ω ∂μ, ∀ i : Fin n,
      Tendsto (fun t ↦ ‖W (t + 1) ω i - meanState (X t ω)‖) atTop (𝓝 0) := by
    filter_upwards [hu_lim, hae_sum_sqrt] with ω ⟨v_lim, hv_lim⟩ hsum_ω
    have hsqrt_lim : Tendsto (fun t ↦ Real.sqrt (lyapunovV (W (t + 1) ω))) atTop
        (𝓝 (Real.sqrt v_lim)) :=
      (Real.continuous_sqrt.continuousAt.tendsto).comp hv_lim
    have hzero : Real.sqrt v_lim = 0 := by
      by_contra hne
      have hpos : 0 < Real.sqrt v_lim :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne)
      have hev : ∀ᶠ t in atTop, Real.sqrt v_lim / 2 ≤ Real.sqrt (lyapunovV (W (t + 1) ω)) :=
        hsqrt_lim.eventually (Ici_mem_nhds (by linarith))
      rw [eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      have htail : Summable (fun t ↦ (Real.sqrt v_lim / 2) * α (t + N + 1)) := by
        refine ((hsum_ω.comp_injective (add_left_injective N))).of_nonneg_of_le
          (fun t ↦ mul_nonneg (by linarith) (hα'.1 _).le) (fun t ↦ ?_)
        dsimp [Function.comp]
        rw [add_assoc, mul_comm (Real.sqrt v_lim / 2)]
        exact mul_le_mul_of_nonneg_left (hN (t + N) (Nat.le_add_left N t)) (hα'.1 _).le
      have hsum_α_tail : Summable (fun t ↦ α (t + N + 1)) := by
        have heq : (fun t ↦ α (t + N + 1)) =
            fun t ↦ (Real.sqrt v_lim / 2)⁻¹ * ((Real.sqrt v_lim / 2) * α (t + N + 1)) :=
          funext fun t ↦ by field_simp
        rw [heq]
        exact htail.mul_left _
      have hsum_α : Summable (fun t ↦ α (t + 1)) := by
        refine (summable_nat_add_iff N).mp ?_
        simpa [add_assoc, add_comm 1 N] using hsum_α_tail
      exact hα_shift.2.2.1 hsum_α
    rw [hzero] at hsqrt_lim
    intro i
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt_lim
      (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
    have hmean : meanState (X t ω) = meanState (W (t + 1) ω) := by
      rw [hd.2.2.2.2.1 t ω, meanState_gossipAction_of_doublyStochastic (hd.2.2.2.1 t ω)]
    rw [hmean]
    exact norm_sub_meanState_le_sqrt_lyapunovV (W (t + 1) ω) i
  exact ⟨hpart1, hpart2⟩

end DistFromMean

/-! ### 4. Mean Iterate Decomposition (`lemma:iterate_decomp`) -/

section IterateDecomp

private lemma condExp_finset_sum' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {m : MeasurableSpace Ω} {ι : Type*} (s : Finset ι)
    {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    μ[fun ω ↦ ∑ i ∈ s, g i ω | m] =ᵐ[μ] fun ω ↦ ∑ i ∈ s, μ[g i | m] ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have hi : Integrable (g i) μ := hg i (Finset.mem_insert_self i s)
    have hs : Integrable (fun ω ↦ ∑ j ∈ s, g j ω) μ :=
      integrable_finsetSum s fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    have hadd := condExp_add hi hs m
    have ih' := ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    filter_upwards [hadd, ih'] with ω h1 h2
    simp only [Finset.sum_insert his]
    have h1' : μ[fun ω ↦ g i ω + ∑ j ∈ s, g j ω | m] ω =
        μ[g i | m] ω + μ[fun ω ↦ ∑ j ∈ s, g j ω | m] ω := h1
    simpa only [Finset.sum_insert his] using h1'.trans (congrArg (μ[g i | m] ω + ·) h2)

private lemma iterate_decomp_pointwise {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero n]
    {f : Fin n → E → ℝ} {L : Fin n → ℝ}
    (hf : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i)) (hL : BoundedSubgradients f L)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n))
    {X W G X' : PiLp 2 (fun _ : Fin n ↦ E)} {a : ℝ} (ha : 0 ≤ a)
    (hW : W = gossipAction A X) (hX' : X' = W - a • G)
    (hG : ∀ i : Fin n, G i ∈ hilbertSubdiff (f i) (W i)) (v : E) :
    ‖meanState X' - v‖ ^ 2 ≤
      ‖meanState X - v‖ ^ 2 - a * (2 / (n : ℝ)) * (totalObj f (meanState X) - totalObj f v) +
        a * (4 / (n : ℝ)) * ∑ i : Fin n, L i * ‖W i - meanState X‖ +
        a ^ 2 * (totalSubgradBound L ^ 2 / (n : ℝ) ^ 2) := by
  have hL' := boundedSubgradients_iff.mp hL
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hmean_W : meanState W = meanState X := by
    rw [hW, meanState_gossipAction_of_doublyStochastic hA]
  have hmean_X' : meanState X' - v = (meanState X - v) - a • meanState G := by
    rw [hX', meanState_sub, meanState_smul, hmean_W]
    abel
  rw [hmean_X', norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, mul_pow]
  have hquad : ‖meanState G‖ ^ 2 ≤ totalSubgradBound L ^ 2 / (n : ℝ) ^ 2 := by
    rw [meanState_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn_pos.le),
      mul_pow, inv_pow, ← div_eq_inv_mul]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have hnorm : ‖∑ i : Fin n, G i‖ ≤ totalSubgradBound L := by
      calc ‖∑ i : Fin n, G i‖ ≤ ∑ i : Fin n, ‖G i‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin n, L i := Finset.sum_le_sum fun i _ ↦ hL' i (W i) (G i) (hG i)
        _ = totalSubgradBound L := (totalSubgradBound_def L).symm
    nlinarith [norm_nonneg (∑ i : Fin n, G i)]
  have hinner : ⟪meanState X - v, a • meanState G⟫_ℝ =
      a * (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪G i, meanState X - v⟫_ℝ := by
    rw [inner_smul_right]
    nth_rw 2 [meanState_def]
    rw [inner_smul_right, real_inner_comm, sum_inner]
    ring
  have hterm : ∀ i : Fin n,
      (f i (meanState X) - f i v) - 2 * (L i * ‖W i - meanState X‖) ≤
        ⟪G i, meanState X - v⟫_ℝ := by
    intro i
    have hsplit : ⟪G i, meanState X - v⟫_ℝ =
        ⟪G i, meanState X - W i⟫_ℝ + ⟪G i, W i - v⟫_ℝ := by
      rw [← inner_add_right]
      congr 1
      abel
    have h1 : -(L i * ‖W i - meanState X‖) ≤ ⟪G i, meanState X - W i⟫_ℝ := by
      have hcs : ⟪G i, W i - meanState X⟫_ℝ ≤ L i * ‖W i - meanState X‖ :=
        (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hL' i (W i) (G i) (hG i)) (norm_nonneg _))
      have hneg : ⟪G i, meanState X - W i⟫_ℝ = -⟪G i, W i - meanState X⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      linarith
    have h2 : f i (meanState X) - f i v - L i * ‖W i - meanState X‖ ≤ ⟪G i, W i - v⟫_ℝ := by
      have hsub := mem_hilbertSubdiff_iff.mp (hG i) v
      have hlip := abs_sub_le_of_boundedSubgradients hf hL i (meanState X) (W i)
      have hneg : ⟪G i, W i - v⟫_ℝ = -⟪G i, v - W i⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      have hdiff : f i (meanState X) - f i (W i) ≤ L i * ‖W i - meanState X‖ := by
        rw [norm_sub_rev]
        exact (abs_le.mp hlip).2
      linarith
    linarith
  have hsum_inner : totalObj f (meanState X) - totalObj f v -
      2 * ∑ i : Fin n, L i * ‖W i - meanState X‖ ≤ ∑ i : Fin n, ⟪G i, meanState X - v⟫_ℝ := by
    simp only [totalObj_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    simpa only [Finset.sum_sub_distrib] using hsum
  have hcoeff_nn : 0 ≤ 2 * (a * (n : ℝ)⁻¹) := by positivity
  have hcross : 2 * ⟪meanState X - v, a • meanState G⟫_ℝ ≥
      a * (2 / (n : ℝ)) * (totalObj f (meanState X) - totalObj f v) -
        a * (4 / (n : ℝ)) * ∑ i : Fin n, L i * ‖W i - meanState X‖ := by
    rw [hinner, div_eq_mul_inv, div_eq_mul_inv]
    have hmul := mul_le_mul_of_nonneg_left hsum_inner hcoeff_nn
    linarith
  have hquad_mul : a ^ 2 * ‖meanState G‖ ^ 2 ≤ a ^ 2 * (totalSubgradBound L ^ 2 / (n : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left hquad (sq_nonneg a)
  linarith

/-- Mean iterate decomposition, assuming only
`∀ t, 0 ≤ α (t + 1)`. -/
theorem iterate_decomp {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero n]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ} {L : Fin n → ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ)
    (hf : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i)) (hL : BoundedSubgradients f L)
    (hα : ∀ t, 0 ≤ α (t + 1)) (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ)
    (v : E) (t : ℕ) :
    μ[fun ω ↦ ‖meanState (X (t + 1) ω) - v‖ ^ 2 | ℱ t] ≤ᵐ[μ]
      fun ω ↦ ‖meanState (X t ω) - v‖ ^ 2 -
        α (t + 1) * (2 / (n : ℝ)) * (totalObj f (meanState (X t ω)) - totalObj f v) +
        α (t + 1) * (4 / (n : ℝ)) *
          ∑ i : Fin n, L i * μ[fun ω' ↦ ‖W (t + 1) ω' i - meanState (X t ω')‖ | ℱ t] ω +
        α (t + 1) ^ 2 * (totalSubgradBound L ^ 2 / (n : ℝ) ^ 2) := by
  have hd := isSubgradDynamics_iff.mp hdyn
  let term1 : Ω → ℝ := fun ω ↦ ‖meanState (X t ω) - v‖ ^ 2
  let term2 : Ω → ℝ := fun ω ↦
    α (t + 1) * (2 / (n : ℝ)) * (totalObj f (meanState (X t ω)) - totalObj f v)
  let g : Fin n → Ω → ℝ := fun i ω ↦ L i * ‖W (t + 1) ω i - meanState (X t ω)‖
  let term3 : Ω → ℝ := fun ω ↦ α (t + 1) * (4 / (n : ℝ)) * ∑ i : Fin n, g i ω
  let C : ℝ := α (t + 1) ^ 2 * (totalSubgradBound L ^ 2 / (n : ℝ) ^ 2)
  have hint_lhs : Integrable (fun ω ↦ ‖meanState (X (t + 1) ω) - v‖ ^ 2) μ :=
    integrable_norm_meanState_sub_sq hdyn hL hX0 v (t + 1)
  have hint1 : Integrable term1 μ := integrable_norm_meanState_sub_sq hdyn hL hX0 v t
  have hint2 : Integrable term2 μ :=
    ((integrable_totalObj_meanState hdyn hf hL hX0 t).sub (integrable_const _)).const_mul _
  have hint_g : ∀ i : Fin n, Integrable (g i) μ := fun i ↦
    (integrable_norm_W_sub_meanState hdyn hL hX0 i t).const_mul (L i)
  have hint3 : Integrable term3 μ := (integrable_finsetSum _ fun i _ ↦ hint_g i).const_mul _
  have hint_rhs : Integrable (fun ω ↦ term1 ω - term2 ω + term3 ω + C) μ :=
    ((hint1.sub hint2).add hint3).add (integrable_const C)
  have hpt : (fun ω ↦ ‖meanState (X (t + 1) ω) - v‖ ^ 2) ≤ᵐ[μ]
      fun ω ↦ term1 ω - term2 ω + term3 ω + C :=
    Eventually.of_forall fun ω ↦
      iterate_decomp_pointwise hf hL (hd.2.2.2.1 t ω) (hα t) (hd.2.2.2.2.1 t ω)
        (hd.2.2.2.2.2.1 t ω) (hd.2.2.2.2.2.2 t ω) v
  have hmono := condExp_mono (m := ℱ t) hint_lhs hint_rhs hpt
  have hsm1 : StronglyMeasurable[ℱ t] term1 :=
    ((continuous_norm.pow 2).comp (continuous_id.sub continuous_const)).comp_stronglyMeasurable
      (stronglyMeasurable_meanState_X hdyn t)
  have hsm2 : StronglyMeasurable[ℱ t] term2 :=
    ((((continuous_totalObj_of_boundedSubgradients hf hL).sub continuous_const).const_mul
      _).comp_stronglyMeasurable (stronglyMeasurable_meanState_X hdyn t))
  have hce1 : μ[term1 | ℱ t] = term1 := condExp_of_stronglyMeasurable (ℱ.le t) hsm1 hint1
  have hce2 : μ[term2 | ℱ t] = term2 := condExp_of_stronglyMeasurable (ℱ.le t) hsm2 hint2
  have hce_sum : μ[fun ω ↦ ∑ i : Fin n, g i ω | ℱ t] =ᵐ[μ]
      fun ω ↦ ∑ i : Fin n, μ[g i | ℱ t] ω :=
    condExp_finset_sum' Finset.univ fun i _ ↦ hint_g i
  have hce_g : ∀ i : Fin n,
      μ[g i | ℱ t] =ᵐ[μ] fun ω ↦ L i * μ[fun ω' ↦ ‖W (t + 1) ω' i - meanState (X t ω')‖ | ℱ t] ω :=
    fun i ↦ condExp_smul (L i) (fun ω' ↦ ‖W (t + 1) ω' i - meanState (X t ω')‖) (ℱ t)
  have hce3_mul : μ[term3 | ℱ t] =ᵐ[μ]
      (α (t + 1) * (4 / (n : ℝ))) • μ[fun ω ↦ ∑ i : Fin n, g i ω | ℱ t] :=
    condExp_smul (α (t + 1) * (4 / (n : ℝ))) (fun ω ↦ ∑ i : Fin n, g i ω) (ℱ t)
  have hce_lin1 : μ[fun ω ↦ term1 ω - term2 ω + term3 ω + C | ℱ t] =ᵐ[μ]
      μ[fun ω ↦ term1 ω - term2 ω + term3 ω | ℱ t] + μ[fun _ ↦ C | ℱ t] :=
    condExp_add ((hint1.sub hint2).add hint3) (integrable_const C) (ℱ t)
  have hce_lin2 : μ[fun ω ↦ term1 ω - term2 ω + term3 ω | ℱ t] =ᵐ[μ]
      μ[fun ω ↦ term1 ω - term2 ω | ℱ t] + μ[term3 | ℱ t] :=
    condExp_add (hint1.sub hint2) hint3 (ℱ t)
  have hce_lin3 : μ[fun ω ↦ term1 ω - term2 ω | ℱ t] =ᵐ[μ] μ[term1 | ℱ t] - μ[term2 | ℱ t] :=
    condExp_sub hint1 hint2 (ℱ t)
  have hceC : μ[fun _ : Ω ↦ C | ℱ t] = fun _ ↦ C := condExp_const (ℱ.le t) C
  have hce_gall : ∀ᵐ ω ∂μ, ∀ i : Fin n,
      μ[g i | ℱ t] ω = L i * μ[fun ω' ↦ ‖W (t + 1) ω' i - meanState (X t ω')‖ | ℱ t] ω :=
    ae_all_iff.mpr hce_g
  filter_upwards [hmono, hce_lin1, hce_lin2, hce_lin3, hce3_mul, hce_sum, hce_gall] with
    ω hm hl1 hl2 hl3 h3m hsum hgall
  have hl1' : μ[fun ω ↦ term1 ω - term2 ω + term3 ω + C | ℱ t] ω =
      μ[fun ω ↦ term1 ω - term2 ω + term3 ω | ℱ t] ω + C := by
    simpa [hceC] using hl1
  have hl2' : μ[fun ω ↦ term1 ω - term2 ω + term3 ω | ℱ t] ω =
      μ[fun ω ↦ term1 ω - term2 ω | ℱ t] ω + μ[term3 | ℱ t] ω := hl2
  have hl3' : μ[fun ω ↦ term1 ω - term2 ω | ℱ t] ω = term1 ω - term2 ω := by
    simpa [hce1, hce2] using hl3
  have h3' : μ[term3 | ℱ t] ω = α (t + 1) * (4 / (n : ℝ)) *
      ∑ i : Fin n, L i * μ[fun ω' ↦ ‖W (t + 1) ω' i - meanState (X t ω')‖ | ℱ t] ω := by
    have ha : μ[term3 | ℱ t] ω = (α (t + 1) * (4 / (n : ℝ))) *
        μ[fun ω ↦ ∑ i : Fin n, g i ω | ℱ t] ω := by
      simpa [smul_eq_mul] using h3m
    have hb : μ[fun ω ↦ ∑ i : Fin n, g i ω | ℱ t] ω = ∑ i : Fin n, μ[g i | ℱ t] ω := hsum
    rw [ha, hb]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ hgall i
  rw [hl1', hl2', hl3', h3'] at hm
  exact hm

end IterateDecomp

/-! ### 5. Almost Sure Convergence to Minimizers (`lemma:convex`) -/

section QuasiFejerMinimizer

/-- Almost sure convergence of a quasi-Fejér monotone stochastic process to the minimizer set of a
continuous function. -/
theorem ae_tendsto_minimizer_of_quasiFejer {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : E → ℝ} (hf : Continuous f) (hopt : {x : E | IsMinOn f Set.univ x}.Nonempty)
    {ℱ : Filtration ℕ mΩ} {x : ℕ → Ω → E} (hx_adp : StronglyAdapted ℱ x)
    (hx_int : ∀ t, Integrable (fun ω ↦ ‖x t ω‖ ^ 2) μ)
    {a b c : ℕ → Ω → ℝ}
    (ha_adp : StronglyAdapted ℱ a) (hb_adp : StronglyAdapted ℱ b)
    (hc_adp : StronglyAdapted ℱ c)
    (ha_nn : ∀ t, 0 ≤ᵐ[μ] a t) (hb_nn : ∀ t, 0 ≤ᵐ[μ] b t) (hc_nn : ∀ t, 0 ≤ᵐ[μ] c t)
    (hb_sum : ∀ᵐ ω ∂μ, Summable (fun t ↦ b t ω))
    (ha_nsum : ∀ᵐ ω ∂μ, ¬ Summable (fun t ↦ a t ω))
    (hc_sum : ∀ᵐ ω ∂μ, Summable (fun t ↦ c t ω))
    (hineq : ∀ xStar : E, IsMinOn f Set.univ xStar → ∀ t,
      μ[fun ω ↦ ‖x (t + 1) ω - xStar‖ ^ 2 | ℱ t] ≤ᵐ[μ]
        fun ω ↦ (1 + b t ω) * ‖x t ω - xStar‖ ^ 2 - a t ω * (f (x t ω) - f xStar) + c t ω) :
    ∀ᵐ ω ∂μ, ∃ xStar : E, IsMinOn f Set.univ xStar ∧ Tendsto (fun t ↦ x t ω) atTop (𝓝 xStar) := by
  let Xstar : Set E := {y : E | IsMinOn f Set.univ y}
  obtain ⟨D₀, hD₀_count, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense Xstar
  let D : Set E := Subtype.val '' D₀
  have hD_count : D.Countable := hD₀_count.image _
  have hD_sub : D ⊆ Xstar := by
    rintro y ⟨⟨y', hy'⟩, _, rfl⟩
    exact hy'
  have hD_ne : D.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hopt
    have : Nonempty Xstar := ⟨⟨y₀, hy₀⟩⟩
    obtain ⟨⟨d₀, hd₀⟩, hd₀_mem⟩ := hD₀_dense.nonempty
    exact ⟨d₀, ⟨d₀, hd₀⟩, hd₀_mem, rfl⟩
  have hXstar_closure : Xstar ⊆ closure D := by
    intro y hy
    have hy_cl : (⟨y, hy⟩ : Xstar) ∈ closure D₀ := hD₀_dense ⟨y, hy⟩
    exact image_closure_subset_closure_image continuous_subtype_val ⟨⟨y, hy⟩, hy_cl, rfl⟩
  have hper_y : ∀ y ∈ D, ∀ᵐ ω ∂μ,
      (∃ L_y : ℝ, Tendsto (fun t ↦ ‖x t ω - y‖) atTop (𝓝 L_y)) ∧
        Summable (fun t ↦ a t ω * (f (x t ω) - f y)) := by
    intro y hy
    have hy_min : IsMinOn f Set.univ y := hD_sub hy
    let V : ℕ → Ω → ℝ := fun t ω ↦ ‖x t ω - y‖ ^ 2
    let Dp : ℕ → Ω → ℝ := fun t ω ↦ a t ω * (f (x t ω) - f y)
    have hV_adp : StronglyAdapted ℱ V := fun t ↦
      ((continuous_norm.pow 2).comp (continuous_id.sub continuous_const)).comp_stronglyMeasurable
        (hx_adp t)
    have hDp_adp : StronglyAdapted ℱ Dp := fun t ↦
      (ha_adp t).mul ((hf.sub continuous_const).comp_stronglyMeasurable (hx_adp t))
    have hV_int : ∀ t, Integrable (V t) μ := fun t ↦ by
      have haesm : AEStronglyMeasurable (V t) μ :=
        ((hV_adp t).mono (ℱ.le t)).aestronglyMeasurable
      have hdom : Integrable (fun ω ↦ 2 * ‖x t ω‖ ^ 2 + 2 * ‖y‖ ^ 2) μ :=
        ((hx_int t).const_mul 2).add (integrable_const (2 * ‖y‖ ^ 2))
      refine hdom.mono' haesm (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : ‖x t ω - y‖ ≤ ‖x t ω‖ + ‖y‖ := norm_sub_le _ _
      nlinarith [norm_nonneg (x t ω - y), sq_nonneg (‖x t ω‖ - ‖y‖)]
    have hDp_nn : ∀ t, 0 ≤ᵐ[μ] Dp t := fun t ↦ by
      filter_upwards [ha_nn t] with ω haω
      have hf_ge : 0 ≤ f (x t ω) - f y :=
        sub_nonneg.mpr (hy_min (Set.mem_univ (x t ω)))
      exact mul_nonneg haω hf_ge
    obtain ⟨hsum_D, hV_lim⟩ := robbins_siegmund_bounded_below hV_adp hDp_adp hb_adp hc_adp
      hV_int ⟨0, fun t ↦ Eventually.of_forall fun ω ↦ by
        change -0 ≤ ‖x t ω - y‖ ^ 2
        linarith [sq_nonneg ‖x t ω - y‖]⟩
      hDp_nn hb_nn hc_nn hb_sum hc_sum (hineq y hy_min)
    filter_upwards [hV_lim, hsum_D] with ω ⟨v, hv⟩ hsum_ω
    refine ⟨⟨Real.sqrt v, ?_⟩, hsum_ω⟩
    have hsqrt : Tendsto (fun t ↦ Real.sqrt (‖x t ω - y‖ ^ 2)) atTop (𝓝 (Real.sqrt v)) :=
      (Real.continuous_sqrt.continuousAt.tendsto).comp hv
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hae_D := (ae_ball_iff hD_count).mpr hper_y
  have hae_ann : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ a t ω := ae_all_iff.mpr ha_nn
  filter_upwards [hae_D, hae_ann, ha_nsum] with ω hD_ω ha_ω hnsum_ω
  obtain ⟨y₀, hy₀⟩ := hD_ne
  have hy₀_min : IsMinOn f Set.univ y₀ := hD_sub hy₀
  obtain ⟨⟨L₀, hL₀⟩, hsum₀⟩ := hD_ω y₀ hy₀
  have hsubseq_f : ∀ k : ℕ, ∀ N : ℕ, ∃ t ≥ N, f (x t ω) - f y₀ < 1 / ((k : ℝ) + 1) := by
    intro k N
    by_contra hno
    push Not at hno
    have htail : Summable (fun t ↦ a (t + N) ω) := by
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hsum_tail : Summable (fun t ↦ (1 / ((k : ℝ) + 1)) * a (t + N) ω) := by
        refine (hsum₀.comp_injective (add_left_injective N)).of_nonneg_of_le
          (fun t ↦ mul_nonneg hpos.le (ha_ω _)) (fun t ↦ ?_)
        have hle := hno (t + N) (Nat.le_add_left N t)
        dsimp [Function.comp]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hle (ha_ω _)
      have heq : (fun t ↦ a (t + N) ω) =
          fun t ↦ (1 / ((k : ℝ) + 1))⁻¹ * ((1 / ((k : ℝ) + 1)) * a (t + N) ω) :=
        funext fun t ↦ by field_simp
      rw [heq]
      exact hsum_tail.mul_left _
    exact hnsum_ω ((summable_nat_add_iff N).mp htail)
  let φ : ℕ → ℕ := Nat.rec
    (Classical.choose (hsubseq_f 0 0))
    (fun k prev ↦ Classical.choose (hsubseq_f (k + 1) (prev + 1)))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    (Classical.choose_spec (hsubseq_f (k + 1) (φ k + 1))).1
  have hφ_tendsto : Tendsto (fun k ↦ f (x (φ k) ω)) atTop (𝓝 (f y₀)) := by
    have hlt : ∀ k : ℕ, 0 ≤ f (x (φ k) ω) - f y₀ ∧ f (x (φ k) ω) - f y₀ < 1 / ((k : ℝ) + 1) := by
      intro k
      refine ⟨sub_nonneg.mpr (hy₀_min (Set.mem_univ _)), ?_⟩
      cases k with
      | zero => exact (Classical.choose_spec (hsubseq_f 0 0)).2
      | succ k => exact (Classical.choose_spec (hsubseq_f (k + 1) (φ k + 1))).2
    have hinv : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hdiff : Tendsto (fun k ↦ f (x (φ k) ω) - f y₀) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
        (fun k ↦ (hlt k).1) (fun k ↦ (hlt k).2.le)
    simpa using hdiff.add_const (f y₀)
  have hbd : ∃ R : ℝ, ∀ t : ℕ, ‖x t ω - y₀‖ ≤ R := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hL₀.eventually (Metric.ball_mem_nhds L₀ one_pos))
    refine ⟨∑ t ∈ Finset.range N, ‖x t ω - y₀‖ + (L₀ + 1), fun t ↦ ?_⟩
    by_cases ht : t < N
    · have h1 : ‖x t ω - y₀‖ ≤ ∑ s ∈ Finset.range N, ‖x s ω - y₀‖ :=
        Finset.single_le_sum (fun s _ ↦ norm_nonneg (x s ω - y₀)) (Finset.mem_range.mpr ht)
      have hL₀_nn : 0 ≤ L₀ := ge_of_tendsto' hL₀ fun s ↦ norm_nonneg _
      linarith
    · have htge : N ≤ t := Nat.le_of_not_lt ht
      have hlt : dist ‖x t ω - y₀‖ L₀ < 1 := hN t htge
      rw [Real.dist_eq, abs_lt] at hlt
      have hsum_nn : 0 ≤ ∑ s ∈ Finset.range N, ‖x s ω - y₀‖ :=
        Finset.sum_nonneg fun s _ ↦ norm_nonneg _
      linarith
  obtain ⟨R, hR⟩ := hbd
  obtain ⟨xStar, _, ψ, hψ_strict, hψ_lim⟩ :=
    (isCompact_closedBall y₀ R).tendsto_subseq
      (fun k ↦ Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hR (φ k)))
  have hxStar_min : IsMinOn f Set.univ xStar := by
    have hf1 : Tendsto (fun k ↦ f (x (φ (ψ k)) ω)) atTop (𝓝 (f xStar)) :=
      (hf.continuousAt.tendsto).comp hψ_lim
    have hf2 : Tendsto (fun k ↦ f (x (φ (ψ k)) ω)) atTop (𝓝 (f y₀)) :=
      hφ_tendsto.comp hψ_strict.tendsto_atTop
    have heq : f xStar = f y₀ := tendsto_nhds_unique hf1 hf2
    intro z _
    rw [heq]
    exact hy₀_min (Set.mem_univ z)
  refine ⟨xStar, hxStar_min, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hyD, hy_dist⟩ := Metric.mem_closure_iff.mp (hXstar_closure hxStar_min) (ε / 3)
    (by linarith)
  rw [dist_comm, dist_eq_norm] at hy_dist
  obtain ⟨⟨L_y, hL_y⟩, _⟩ := hD_ω y hyD
  have hL_y_eq : L_y = ‖xStar - y‖ := by
    have h1 : Tendsto (fun k ↦ ‖x (φ (ψ k)) ω - y‖) atTop (𝓝 ‖xStar - y‖) :=
      ((continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.tendsto).comp
        hψ_lim
    have h2 : Tendsto (fun k ↦ ‖x (φ (ψ k)) ω - y‖) atTop (𝓝 L_y) :=
      hL_y.comp (hφ_strict.comp hψ_strict).tendsto_atTop
    exact tendsto_nhds_unique h2 h1
  rw [hL_y_eq] at hL_y
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hL_y (ε / 3) (by linarith)
  refine ⟨T, fun t ht ↦ ?_⟩
  have h1 : dist ‖x t ω - y‖ ‖xStar - y‖ < ε / 3 := hT t ht
  rw [Real.dist_eq, abs_lt] at h1
  rw [dist_eq_norm]
  have htri : ‖x t ω - xStar‖ ≤ ‖x t ω - y‖ + ‖y - xStar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hrev : ‖xStar - y‖ = ‖y - xStar‖ := norm_sub_rev _ _
  linarith

end QuasiFejerMinimizer

/-! ### 6. Almost Sure Convergence of State-Dependent Subgradient Methods (`thm:main1`) -/

section MainConvergenceTheorem

/-- **Main convergence theorem**: under `IsSubgradDynamics`,
`IsContracting`, convex local objectives with bounded subgradients, nonempty `optSet f`,
diminishing step sizes, and square-integrable initial states, for a.e. `ω` there exists
`wStar ∈ optSet f` such that `W (t + 1) ω i → wStar` for every agent `i`. -/
theorem ae_tendsto_optSet_of_contracting {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero n]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ} {L : Fin n → ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hcon : IsContracting A X ℱ μ)
    (hf : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hopt : (optSet f).Nonempty) (hL : BoundedSubgradients f L)
    (hα : DiminishingStepSize α) (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) :
    ∀ᵐ ω ∂μ, ∃ wStar ∈ optSet f, ∀ i : Fin n, Tendsto (fun t ↦ W (t + 1) ω i) atTop (𝓝 wStar) := by
  have hα' := diminishingStepSize_iff.mp hα
  have hα_shift := diminishingStepSize_iff.mp (hα.shift 1)
  obtain ⟨hdist_lim, hdist_sum⟩ :=
    dist_from_mean_tendsto_zero_and_summable hdyn hcon hf hL hα hX0
  let a : ℕ → Ω → ℝ := fun t _ ↦ α (t + 1) * (2 / (n : ℝ))
  let c : ℕ → Ω → ℝ := fun t ω ↦
    α (t + 1) * (4 / (n : ℝ)) *
        ∑ i : Fin n, L i * μ[fun ω' ↦ ‖W (t + 1) ω' i - meanState (X t ω')‖ | ℱ t] ω +
      α (t + 1) ^ 2 * (totalSubgradBound L ^ 2 / (n : ℝ) ^ 2)
  have hL_nn : ∀ i : Fin n, 0 ≤ L i := fun i ↦ BoundedSubgradients.nonneg hf hL i
  have ha_adp : StronglyAdapted ℱ a := fun _ ↦ stronglyMeasurable_const
  have hc_adp : StronglyAdapted ℱ c := fun t ↦ by
    have hsum_sm : StronglyMeasurable[ℱ t]
        (fun ω ↦ ∑ i : Fin n, L i *
          μ[fun ω' ↦ ‖W (t + 1) ω' i - meanState (X t ω')‖ | ℱ t] ω) :=
      Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        stronglyMeasurable_condExp.const_mul (L i)
    exact (hsum_sm.const_mul _).add stronglyMeasurable_const
  have ha_nn : ∀ t, 0 ≤ᵐ[μ] a t := fun t ↦
    Eventually.of_forall fun _ ↦ mul_nonneg (hα'.1 (t + 1)).le (by positivity)
  have hc_nn : ∀ t, 0 ≤ᵐ[μ] c t := fun t ↦ by
    have hce_nn : ∀ i : Fin n,
        0 ≤ᵐ[μ] μ[fun ω' ↦ ‖W (t + 1) ω' i - meanState (X t ω')‖ | ℱ t] := fun i ↦
      condExp_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
    filter_upwards [ae_all_iff.mpr hce_nn] with ω hω
    have hsum_nn : 0 ≤ ∑ i : Fin n, L i *
        μ[fun ω' ↦ ‖W (t + 1) ω' i - meanState (X t ω')‖ | ℱ t] ω :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hL_nn i) (hω i)
    dsimp [c]
    positivity [(hα'.1 (t + 1)).le]
  have ha_nsum : ∀ᵐ ω ∂μ, ¬ Summable (fun t ↦ a t ω) := Eventually.of_forall fun ω hsum ↦ by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hsum' : Summable (fun t ↦ α (t + 1)) := by
      have heq : (fun t ↦ α (t + 1)) = fun t ↦ a t ω * (2 / (n : ℝ))⁻¹ :=
        funext fun t ↦ by dsimp [a]; field_simp [hn_ne]
      rw [heq]
      exact hsum.mul_right _
    exact hα_shift.2.2.1 hsum'
  have hc_sum : ∀ᵐ ω ∂μ, Summable (fun t ↦ c t ω) := by
    filter_upwards [hdist_sum] with ω hω
    have hterm_sum : Summable (fun t ↦ α (t + 1) * (4 / (n : ℝ)) *
        ∑ i : Fin n, L i * μ[fun ω' ↦ ‖W (t + 1) ω' i - meanState (X t ω')‖ | ℱ t] ω) := by
      have heq : (fun t ↦ α (t + 1) * (4 / (n : ℝ)) *
          ∑ i : Fin n, L i * μ[fun ω' ↦ ‖W (t + 1) ω' i - meanState (X t ω')‖ | ℱ t] ω) =
          fun t ↦ ∑ i : Fin n, (4 / (n : ℝ) * L i) *
            (α (t + 1) * μ[fun ω' ↦ ‖W (t + 1) ω' i - meanState (X t ω')‖ | ℱ t] ω) := by
        ext t
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [heq]
      exact summable_sum fun i _ ↦ (hω i).mul_left _
    exact hterm_sum.add (hα_shift.2.2.2.mul_right _)
  have hmean_lim := ae_tendsto_minimizer_of_quasiFejer
    (continuous_totalObj_of_boundedSubgradients hf hL)
    (by simpa [optSet_def] using hopt)
    (stronglyMeasurable_meanState_X hdyn)
    (fun t ↦ integrable_norm_meanState_sub_sq hdyn hL hX0 0 t |>.congr
      (Eventually.of_forall fun ω ↦ by simp))
    ha_adp (stronglyAdapted_zero ℝ ℱ) hc_adp ha_nn
    (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl) hc_nn
    (Eventually.of_forall fun _ ↦ summable_zero) ha_nsum hc_sum
    (fun xStar _ t ↦ by
      have hid := iterate_decomp hdyn hf hL (fun k ↦ (hα'.1 (k + 1)).le) hX0 xStar t
      simpa only [Pi.zero_apply, add_zero, zero_add, one_mul, add_assoc, a, c] using hid)
  filter_upwards [hmean_lim, hdist_lim] with ω ⟨wStar, hwStar, hmean_ω⟩ hdist_ω
  refine ⟨wStar, mem_optSet_iff.mpr (isMinOn_univ_iff.mp hwStar), fun i ↦ ?_⟩
  have hdiff : Tendsto (fun t ↦ W (t + 1) ω i - meanState (X t ω)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (hdist_ω i)
  have hadd := hdiff.add hmean_ω
  simpa using hadd

/-- Time-unshifted form of : `W t ω i → wStar ∈ optSet f` for all `i` a.s. -/
theorem ae_tendsto_optSet_of_contracting_W {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero n]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ} {L : Fin n → ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hcon : IsContracting A X ℱ μ)
    (hf : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hopt : (optSet f).Nonempty) (hL : BoundedSubgradients f L)
    (hα : DiminishingStepSize α) (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) :
    ∀ᵐ ω ∂μ, ∃ wStar ∈ optSet f, ∀ i : Fin n, Tendsto (fun t ↦ W t ω i) atTop (𝓝 wStar) := by
  filter_upwards [ae_tendsto_optSet_of_contracting hdyn hcon hf hopt hL hα hX0] with
    ω ⟨wStar, hwStar, hlim⟩
  exact ⟨wStar, hwStar, fun i ↦ (tendsto_add_atTop_iff_nat 1).mp (hlim i)⟩

end MainConvergenceTheorem

end Papers.arxiv_2205_00647
