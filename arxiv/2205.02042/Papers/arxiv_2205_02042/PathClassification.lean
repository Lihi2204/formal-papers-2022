module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, Bharat Kumar, Deepmala, A. K.
   Das, "Solution of Tensor Complementarity Problem Using Homotopy Function", arXiv:2205.02042,
   https://arxiv.org/abs/2205.02042. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02042.Regularity
public import Papers.arxiv_2205_02042.PredictorDirection
public import PaperLib.Topology.Manifold.OneManifold.NoncompactLine

import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Boundary Positivity, Counterexample, and One-Manifold Path Classification

Formalization of the topological and differential-geometric components of Section 3, Theorem
3.4, Theorem `\label{reg}`, and Lemma `\label{cl}` of Dutta, Kumar, Deepmala, and Das
(`arXiv:2205.02042`):

1. **Boundary positivity of bounded homotopy zero sequences**: for `v₀ ∈ interiorDomain ι` and
   `Bornology.IsBounded (homotopyZeroSet A q v₀)`, any limit point `(v̄, μ̄)` of a sequence in
   `homotopyZeroSet A q v₀` with `0 < μ̄` has strictly positive `x̄`, `w̄`, and `z̄₁` coordinates
   (`limitPoint_pos_x_w_z1_of_isBounded`), and when `μ̄ = 1` also strictly positive `z̄₂`
   coordinates (`limitPoint_mem_interiorDomain_of_one`), ruling out `frontierDomain ι × {1}`.
2. **Counterexample to unguarded Case (iii) of Theorem 3.4**: on `ι = Fin 1`,
   `m = 2`, `A = 1` (an `R₀`-tensor), and `q = 0`, an explicit interior initial point `v₀` admits
   a boundary zero `(v̄, 1 / 2) ∈ frontierDomain (Fin 1) × (0, 1)` with `z̄₂ = 0`
   (`exists_frontier_limitPoint_in_Ioo`).
3. **One-manifold classification of the regular homotopy component**: when `0` is a regular value
   of `H_{v₀}` on `interiorDomain ι × (0, 2)`, the connected component `C` of `(v₀, 1)` in the
   zero locus is a connected, Hausdorff, second-countable `1`-dimensional `C^∞` manifold; ruling
   out `Circle` via the non-vanishing of `μ - 1` on `C \ {(v₀, 1)}` and the nontrivial initial
   `μ`-tangent derivative yields `Nonempty (C ≃ₜ ℝ)` and `Nonempty (C ≃ₜ Set.Ioo (0 : ℝ) 1)`.
4. **Smooth parameterized homotopy curve**: an explicit `C^∞` injective curve
   `γ : ℝ → StateSpace ι × ℝ` starting at `(v₀, 1)` with `γ '' [0, ∞) ⊆ homotopyCurve A q v₀`
   and initial velocity matching `positivePredictorDirection A q v₀` (`(deriv γ 0).2 < 0` with
   unit `ℓ²` norm), holding for `TauCeti.IsNullSet`-almost all `v₀ ∈ interiorDomain ι`
   (`exists_smooth_curve_in_regularHomotopyComponent`,
   `ae_isRegularValue_and_smooth_homotopyCurve`).
-/

public section

open Filter Matrix Set Topology
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2205_02042

/-! ### Part 1: Boundary Positivity of Bounded Homotopy Zero Sequences -/

section BoundaryPositivity

/-- Limit equations satisfied by any convergent sequence in `homotopyZeroSet A q v₀`. -/
theorem tendsto_homotopyZeroSet_eq {m : ℕ} {ι : Type*} [Fintype ι] {A : (Fin m → ι) → ℝ}
    {q : ι → ℝ} {v₀ : StateSpace ι} {seq : ℕ → StateSpace ι × ℝ}
    (hseq : ∀ k, seq k ∈ homotopyZeroSet A q v₀) {vBar : StateSpace ι} {muBar : ℝ}
    (htend : Tendsto seq atTop (𝓝 (vBar, muBar))) :
    vBar ∈ closureDomain ι ∧
      (∀ i, vBar.2.2.1 i * vBar.1 i = muBar * (v₀.2.2.1 i * v₀.1 i)) ∧
      (∀ i, (vBar.2.2.2 i + (1 - muBar) * vBar.1 i) * vBar.2.1 i =
        muBar * (v₀.2.2.2 i * v₀.2.1 i)) := by
  have htend_v : Tendsto (fun k ↦ (seq k).1) atTop (𝓝 vBar) :=
    continuous_fst.continuousAt.tendsto.comp htend
  have htend_μ : Tendsto (fun k ↦ (seq k).2) atTop (𝓝 muBar) :=
    continuous_snd.continuousAt.tendsto.comp htend
  have hvBar_cl : vBar ∈ closureDomain ι :=
    isClosed_closureDomain.mem_of_tendsto htend_v
      (Eventually.of_forall fun k ↦
        interiorDomain_subset_closureDomain
          (Iff.mp (mem_homotopyZeroSet A q v₀ (seq k)) (hseq k)).1)
  refine ⟨hvBar_cl, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hx : Tendsto (fun k ↦ (seq k).1.1 i) atTop (𝓝 (vBar.1 i)) :=
      ((continuous_apply i).comp continuous_fst).continuousAt.tendsto.comp htend_v
    have hz₁ : Tendsto (fun k ↦ (seq k).1.2.2.1 i) atTop (𝓝 (vBar.2.2.1 i)) :=
      ((continuous_apply i).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).continuousAt.tendsto.comp
        htend_v
    have heq : (fun k ↦ (seq k).1.2.2.1 i * (seq k).1.1 i) =
        fun k ↦ (seq k).2 * (v₀.2.2.1 i * v₀.1 i) := funext fun k ↦ by
      have hk := (Iff.mp (mem_homotopyZeroSet A q v₀ (seq k)) (hseq k)).2.2
      have h2 := congrFun ((homotopyFun_eq_zero_iff m A q (seq k).1 v₀ (seq k).2).mp hk).2.1 i
      simp only [homotopyFun₂_apply, Pi.zero_apply] at h2
      linarith
    have hlim := hz₁.mul hx
    rw [heq] at hlim
    exact tendsto_nhds_unique hlim (htend_μ.mul tendsto_const_nhds)
  · have hx : Tendsto (fun k ↦ (seq k).1.1 i) atTop (𝓝 (vBar.1 i)) :=
      ((continuous_apply i).comp continuous_fst).continuousAt.tendsto.comp htend_v
    have hw : Tendsto (fun k ↦ (seq k).1.2.1 i) atTop (𝓝 (vBar.2.1 i)) :=
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).continuousAt.tendsto.comp
        htend_v
    have hz₂ : Tendsto (fun k ↦ (seq k).1.2.2.2 i) atTop (𝓝 (vBar.2.2.2 i)) :=
      ((continuous_apply i).comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousAt.tendsto.comp
        htend_v
    have heq :
        (fun k ↦ ((seq k).1.2.2.2 i + (1 - (seq k).2) * (seq k).1.1 i) * (seq k).1.2.1 i) =
        fun k ↦ (seq k).2 * (v₀.2.2.2 i * v₀.2.1 i) := funext fun k ↦ by
      have hk := (Iff.mp (mem_homotopyZeroSet A q v₀ (seq k)) (hseq k)).2.2
      have h3 := congrFun ((homotopyFun_eq_zero_iff m A q (seq k).1 v₀ (seq k).2).mp hk).2.2.1 i
      simp only [homotopyFun₃_apply, Pi.zero_apply] at h3
      linarith
    have h1sub : Tendsto (fun k ↦ 1 - (seq k).2) atTop (𝓝 (1 - muBar)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub htend_μ
    have hlim := (hz₂.add (h1sub.mul hx)).mul hw
    rw [heq] at hlim
    exact tendsto_nhds_unique hlim (htend_μ.mul tendsto_const_nhds)

/-- **Boundary positivity of bounded homotopy zero sequences**: for `v₀ ∈ interiorDomain ι`, if
`homotopyZeroSet A q v₀` is bounded and a sequence `(v^k, μ^k) ∈ homotopyZeroSet A q v₀`
converges to `(v̄, μ̄)` with `0 < μ̄`, then `0 < v̄.1 i`, `0 < v̄.2.1 i`, and `0 < v̄.2.2.1 i` for
every `i : ι`. -/
theorem limitPoint_pos_x_w_z1_of_isBounded {m : ℕ} {ι : Type*} [Fintype ι]
    {A : (Fin m → ι) → ℝ} {q : ι → ℝ} {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι)
    (hbdd : Bornology.IsBounded (homotopyZeroSet A q v₀)) {seq : ℕ → StateSpace ι × ℝ}
    (hseq : ∀ k, seq k ∈ homotopyZeroSet A q v₀) {vBar : StateSpace ι} {muBar : ℝ}
    (htend : Tendsto seq atTop (𝓝 (vBar, muBar))) (hmuBar : 0 < muBar) :
    (∀ i, 0 < vBar.1 i) ∧ (∀ i, 0 < vBar.2.1 i) ∧ (∀ i, 0 < vBar.2.2.1 i) := by
  rcases mem_interiorDomain.mp hv₀ with ⟨hx₀, hw₀, hz₁₀, hz₂₀⟩
  rcases tendsto_homotopyZeroSet_eq hseq htend with ⟨hvBar_cl, heq_z₁x, heq_z₂w⟩
  rcases mem_closureDomain.mp hvBar_cl with ⟨hxBar, hwBar, hzBar₁, hzBar₂⟩
  rcases hbdd.subset_closedBall (v₀, (1 : ℝ)) with ⟨R, hR⟩
  let B : ℝ := max R 0 + ‖(v₀, (1 : ℝ))‖
  let M : ℝ := B + 1
  have hM_pos : 0 < M := by
    have hR0 : 0 ≤ max R 0 := le_max_right R 0
    have hn0 : 0 ≤ max ‖v₀‖ |(1 : ℝ)| := le_max_of_le_right (abs_nonneg _)
    dsimp [M, B]; linarith
  have hvBar_norm : ‖(vBar, muBar)‖ ≤ B :=
    isClosed_le continuous_norm continuous_const |>.mem_of_tendsto htend
      (Eventually.of_forall fun k ↦ by
        have hd : dist (seq k) (v₀, (1 : ℝ)) ≤ R := Metric.mem_closedBall.mp (hR (hseq k))
        rw [dist_eq_norm] at hd
        calc
          ‖seq k‖ = ‖(seq k - (v₀, (1 : ℝ))) + (v₀, (1 : ℝ))‖ := by abel_nf
          _ ≤ ‖seq k - (v₀, (1 : ℝ))‖ + ‖(v₀, (1 : ℝ))‖ := norm_add_le _ _
          _ ≤ max R 0 + ‖(v₀, (1 : ℝ))‖ := by linarith [le_max_left R 0])
  have hxBar_lt : ∀ i, vBar.1 i < M := fun i ↦ by
    have h1 : |vBar.1 i| ≤ B := (norm_le_pi_norm vBar.1 i).trans
      ((norm_fst_le vBar).trans ((norm_fst_le (vBar, muBar)).trans hvBar_norm))
    linarith [le_abs_self (vBar.1 i)]
  have hzBar₁_lt : ∀ i, vBar.2.2.1 i < M := fun i ↦ by
    have h1 : |vBar.2.2.1 i| ≤ B := (norm_le_pi_norm vBar.2.2.1 i).trans
      ((norm_fst_le vBar.2.2).trans ((norm_snd_le vBar.2).trans
        ((norm_snd_le vBar).trans ((norm_fst_le (vBar, muBar)).trans hvBar_norm))))
    linarith [le_abs_self (vBar.2.2.1 i)]
  have hzBar₂_lt : ∀ i, vBar.2.2.2 i < M := fun i ↦ by
    have h1 : |vBar.2.2.2 i| ≤ B := (norm_le_pi_norm vBar.2.2.2 i).trans
      ((norm_snd_le vBar.2.2).trans ((norm_snd_le vBar.2).trans
        ((norm_snd_le vBar).trans ((norm_fst_le (vBar, muBar)).trans hvBar_norm))))
    linarith [le_abs_self (vBar.2.2.2 i)]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hpos : 0 < vBar.2.2.1 i * vBar.1 i := by
      rw [heq_z₁x i]; exact mul_pos hmuBar (mul_pos (hz₁₀ i) (hx₀ i))
    exact pos_of_mul_pos_right
      (lt_of_lt_of_le hpos (mul_le_mul_of_nonneg_right (le_of_lt (hzBar₁_lt i)) (hxBar i)))
      (le_of_lt hM_pos)
  · have hpos : 0 < (vBar.2.2.2 i + (1 - muBar) * vBar.1 i) * vBar.2.1 i := by
      rw [heq_z₂w i]; exact mul_pos hmuBar (mul_pos (hz₂₀ i) (hw₀ i))
    have hcoeff : vBar.2.2.2 i + (1 - muBar) * vBar.1 i < 2 * M := by
      have hterm : (1 - muBar) * vBar.1 i ≤ 1 * vBar.1 i :=
        mul_le_mul_of_nonneg_right (by linarith) (hxBar i)
      linarith [hzBar₂_lt i, hxBar_lt i]
    exact pos_of_mul_pos_right
      (lt_of_lt_of_le hpos (mul_le_mul_of_nonneg_right (le_of_lt hcoeff) (hwBar i)))
      (by linarith)
  · have hpos : 0 < vBar.2.2.1 i * vBar.1 i := by
      rw [heq_z₁x i]; exact mul_pos hmuBar (mul_pos (hz₁₀ i) (hx₀ i))
    exact pos_of_mul_pos_left
      (lt_of_lt_of_le hpos (mul_le_mul_of_nonneg_left (le_of_lt (hxBar_lt i)) (hzBar₁ i)))
      (le_of_lt hM_pos)

/-- When a convergent sequence in `homotopyZeroSet A q v₀` (assumed bounded) has limit
`(v̄, 1)`, all four blocks of `v̄` are strictly positive (`v̄ ∈ interiorDomain ι`), ruling out
boundary limits on `frontierDomain ι × {1}`. -/
theorem limitPoint_mem_interiorDomain_of_one {m : ℕ} {ι : Type*} [Fintype ι]
    {A : (Fin m → ι) → ℝ} {q : ι → ℝ} {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι)
    (hbdd : Bornology.IsBounded (homotopyZeroSet A q v₀)) {seq : ℕ → StateSpace ι × ℝ}
    (hseq : ∀ k, seq k ∈ homotopyZeroSet A q v₀) {vBar : StateSpace ι}
    (htend : Tendsto seq atTop (𝓝 (vBar, (1 : ℝ)))) :
    vBar ∈ interiorDomain ι := by
  rcases limitPoint_pos_x_w_z1_of_isBounded hv₀ hbdd hseq htend zero_lt_one with
    ⟨hxBar, hwBar, hzBar₁⟩
  rcases tendsto_homotopyZeroSet_eq hseq htend with ⟨_, _, heq_z₂w⟩
  rcases mem_interiorDomain.mp hv₀ with ⟨_, hw₀, _, hz₂₀⟩
  rw [mem_interiorDomain]
  refine ⟨hxBar, hwBar, hzBar₁, fun i ↦ ?_⟩
  have hprod : vBar.2.2.2 i * vBar.2.1 i = v₀.2.2.2 i * v₀.2.1 i := by
    have hi := heq_z₂w i; linarith
  exact pos_of_mul_pos_left (hprod ▸ mul_pos (hz₂₀ i) (hw₀ i)) (le_of_lt (hwBar i))

end BoundaryPositivity

/-! ### Part 2: Counterexample to Unguarded Case (iii) of Theorem 3.4 -/

section CaseThreeCounterexample

/-- Unit order-`2` tensor on `Fin 1` with entry `1`. -/
@[expose] def counterexampleTensor : (Fin 2 → Fin 1) → ℝ := fun _ ↦ 1

/-- Definitional expansion of `counterexampleTensor`. -/
theorem counterexampleTensor_def : counterexampleTensor = fun _ : Fin 2 → Fin 1 ↦ (1 : ℝ) := by
  rfl

/-- `counterexampleTensor` is an `R₀`-tensor. -/
theorem isR0Tensor_counterexampleTensor : Complementarity.IsR0Tensor counterexampleTensor := by
  rw [Complementarity.isR0Tensor_iff]
  intro x hx
  rcases Complementarity.isTCPSolution_iff.mp hx with ⟨_, _, hcomp⟩
  have hmul : Complementarity.tensorMulVec counterexampleTensor x 0 = x 0 := by
    rw [Complementarity.tensorMulVec_apply (by omega)]
    simp [counterexampleTensor]
  have h0 := hcomp 0
  simp only [Pi.add_apply, Pi.zero_apply, add_zero, hmul] at h0
  ext i
  fin_cases i
  exact mul_self_eq_zero.mp h0

/-- Interior starting point `v₀ ∈ interiorDomain (Fin 1)` for the `μ̄ = 1 / 2` boundary-limit
counterexample. -/
@[expose] noncomputable def counterexampleInit : StateSpace (Fin 1) :=
  (fun _ ↦ 2 * (Real.sqrt 5 - 1),
    fun _ ↦ 2,
    fun _ ↦ (1 + Real.sqrt 5) / 2,
    fun _ ↦ 1)

/-- Definitional expansion of `counterexampleInit`. -/
theorem counterexampleInit_def :
    counterexampleInit =
      (fun _ : Fin 1 ↦ 2 * (Real.sqrt 5 - 1),
        fun _ : Fin 1 ↦ (2 : ℝ),
        fun _ : Fin 1 ↦ (1 + Real.sqrt 5) / 2,
        fun _ : Fin 1 ↦ (1 : ℝ)) := by
  rfl

/-- `counterexampleInit` lies in `interiorDomain (Fin 1)`. -/
theorem counterexampleInit_mem_interiorDomain :
    counterexampleInit ∈ interiorDomain (Fin 1) := by
  rw [mem_interiorDomain]
  have h1lt5 : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
    dsimp [counterexampleInit] <;> linarith

/-- Boundary point `v̄ ∈ frontierDomain (Fin 1)` with `z̄₂ = 0` solving `H(v̄, v₀, 1 / 2) = 0`. -/
@[expose] noncomputable def counterexampleLimit : StateSpace (Fin 1) :=
  (fun _ ↦ Real.sqrt 5 - 1,
    fun _ ↦ (1 + Real.sqrt 5) / 2,
    fun _ ↦ (1 + Real.sqrt 5) / 2,
    fun _ ↦ 0)

/-- Definitional expansion of `counterexampleLimit`. -/
theorem counterexampleLimit_def :
    counterexampleLimit =
      (fun _ : Fin 1 ↦ Real.sqrt 5 - 1,
        fun _ : Fin 1 ↦ (1 + Real.sqrt 5) / 2,
        fun _ : Fin 1 ↦ (1 + Real.sqrt 5) / 2,
        fun _ : Fin 1 ↦ (0 : ℝ)) := by
  rfl

/-- `counterexampleLimit` lies in `frontierDomain (Fin 1)`. -/
theorem counterexampleLimit_mem_frontierDomain :
    counterexampleLimit ∈ frontierDomain (Fin 1) := by
  rw [frontierDomain_eq, Set.mem_sdiff, mem_closureDomain, mem_interiorDomain]
  have h1le5 : (1 : ℝ) ≤ Real.sqrt 5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  refine ⟨⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩, fun hint ↦ ?_⟩
  · dsimp [counterexampleLimit]; linarith
  · dsimp [counterexampleLimit]; linarith
  · dsimp [counterexampleLimit]; linarith
  · dsimp [counterexampleLimit]; exact le_rfl
  · have hz2 := hint.2.2.2 0; dsimp [counterexampleLimit] at hz2; linarith

/-- At `μ̄ = 1 / 2 ∈ (0, 1)`, `counterexampleLimit` is an exact zero of
`homotopyFun 2 counterexampleTensor 0 · counterexampleInit (1 / 2)`. -/
theorem homotopyFun_counterexampleLimit_eq_zero :
    homotopyFun 2 counterexampleTensor 0 counterexampleLimit counterexampleInit (1 / 2) = 0 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [homotopyFun_eq_zero_iff]
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;>
    fin_cases i
  · simp [homotopyFun₁_apply, counterexampleLimit, counterexampleInit, mulVec, dotProduct,
      counterexampleTensor]
    ring
  · simp only [homotopyFun₂_apply, counterexampleLimit, counterexampleInit, Pi.zero_apply]; ring
  · simp only [homotopyFun₃_apply, counterexampleLimit, counterexampleInit, Pi.zero_apply]
    nlinarith [hsq]
  · simp [homotopyFun₄_apply, counterexampleLimit, counterexampleInit,
      Complementarity.tensorMulVec_apply (by omega : 1 ≤ 2), counterexampleTensor]
    ring

/-- Boundary-limit counterexample at interior `μ̄ ∈ (0, 1)`: even for an `R₀`-tensor `A` and
`v₀ ∈ interiorDomain (Fin 1)`, there exists `(v̄, μ̄) ∈ frontierDomain (Fin 1) × (0, 1)` (with
`z̄₂ = 0`) satisfying `H(v̄, v₀, μ̄) = 0`. -/
theorem exists_frontier_limitPoint_in_Ioo :
    ∃ (A : (Fin 2 → Fin 1) → ℝ) (q : Fin 1 → ℝ) (v₀ vBar : StateSpace (Fin 1)) (muBar : ℝ),
      Complementarity.IsR0Tensor A ∧
        v₀ ∈ interiorDomain (Fin 1) ∧
        vBar ∈ frontierDomain (Fin 1) ∧
        muBar ∈ Set.Ioo (0 : ℝ) 1 ∧
        homotopyFun 2 A q vBar v₀ muBar = 0 :=
  ⟨counterexampleTensor, 0, counterexampleInit, counterexampleLimit, 1 / 2,
    isR0Tensor_counterexampleTensor, counterexampleInit_mem_interiorDomain,
    counterexampleLimit_mem_frontierDomain, by norm_num, homotopyFun_counterexampleLimit_eq_zero⟩

end CaseThreeCounterexample

/-! ### Part 3: One-Manifold Classification of the Regular Homotopy Component -/

section PathClassification

/-- Open ambient domain `𝓕₁ × (0, 2)` in `StateSpace ι × ℝ`. -/
@[expose] def homotopyOpenDomain (ι : Type*) [Finite ι] :
    TopologicalSpace.Opens (StateSpace ι × ℝ) :=
  ⟨interiorDomain ι ×ˢ Set.Ioo (0 : ℝ) 2, isOpen_interiorDomain.prod isOpen_Ioo⟩

/-- The zero level set `{p : homotopyOpenDomain ι // homotopyFun m A q p.1.1 v₀ p.1.2 = 0}`. -/
abbrev RegularHomotopyLevel (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ)
    (q : ι → ℝ) (v₀ : StateSpace ι) : Type _ :=
  {p : homotopyOpenDomain ι // homotopyFun m A q p.1.1 v₀ p.1.2 = 0}

/-- The starting point `(v₀, 1)` viewed in `RegularHomotopyLevel m A q v₀`. -/
@[expose] def regularHomotopyBasepoint (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ)
    (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι) :
    RegularHomotopyLevel m A q v₀ :=
  ⟨⟨(v₀, (1 : ℝ)), hv₀, by norm_num⟩, homotopyFun_self_one m A q v₀⟩

/-- The connected component of `(v₀, 1)` inside `RegularHomotopyLevel m A q v₀`. -/
@[expose] def regularHomotopyComponent (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ)
    (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι) :
    Set (RegularHomotopyLevel m A q v₀) :=
  connectedComponent (regularHomotopyBasepoint m A q hv₀)

/-- Definitional expansion of `regularHomotopyComponent`. -/
theorem regularHomotopyComponent_def (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ)
    (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι) :
    regularHomotopyComponent m A q hv₀ =
      connectedComponent (regularHomotopyBasepoint m A q hv₀) :=
  rfl

/-- Membership characterization for `regularHomotopyComponent`. -/
@[simp]
theorem mem_regularHomotopyComponent (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ)
    (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι)
    (z : RegularHomotopyLevel m A q v₀) :
    z ∈ regularHomotopyComponent m A q hv₀ ↔
      z ∈ connectedComponent (regularHomotopyBasepoint m A q hv₀) :=
  Iff.rfl

/-- The basepoint `(v₀, 1)` belongs to `regularHomotopyComponent`. -/
theorem basepoint_mem_regularHomotopyComponent (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι) :
    regularHomotopyBasepoint m A q hv₀ ∈ regularHomotopyComponent m A q hv₀ :=
  mem_connectedComponent

/-- When `0` is a regular value of `H_{v₀}` on `homotopyOpenDomain ι`,
`regularHomotopyComponent m A q hv₀` is an open subset of `RegularHomotopyLevel m A q v₀`. -/
theorem isOpen_regularHomotopyComponent (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ)
    (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι)
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
      (fun p : homotopyOpenDomain ι ↦ homotopyFun m A q p.1.1 v₀ p.1.2) 0) :
    IsOpen (regularHomotopyComponent m A q hv₀) := by
  let cs := TauCeti.regularLevelChartedSpace
    (fun p _ ↦ (contMDiff_homotopyFun_slice m A q v₀ p).of_le (by simp))
    hreg finrank_stateSpace_sub
  have : LocallyConnectedSpace (RegularHomotopyLevel m A q v₀) :=
    @ChartedSpace.locallyConnectedSpace (Fin 1 → ℝ) (RegularHomotopyLevel m A q v₀) _ _ cs _
  exact isOpen_connectedComponent

/-- When `0` is a regular value of `H_{v₀}` on `homotopyOpenDomain ι`, the connected component
`regularHomotopyComponent m A q hv₀` carries a `1`-dimensional `C^∞` manifold structure. -/
theorem isManifold_regularHomotopyComponent (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι)
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
      (fun p : homotopyOpenDomain ι ↦ homotopyFun m A q p.1.1 v₀ p.1.2) 0) :
    let _cs : ChartedSpace (Fin 1 → ℝ) (RegularHomotopyLevel m A q v₀) :=
      TauCeti.regularLevelChartedSpace
        (fun p _ ↦ (contMDiff_homotopyFun_slice m A q v₀ p).of_le (by simp))
        hreg finrank_stateSpace_sub
    let U_C : TopologicalSpace.Opens (RegularHomotopyLevel m A q v₀) :=
      ⟨regularHomotopyComponent m A q hv₀, isOpen_regularHomotopyComponent m A q hv₀ hreg⟩
    IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ U_C := by
  intro cs U_C
  let _ : ChartedSpace (Fin 1 → ℝ) (RegularHomotopyLevel m A q v₀) := cs
  have : IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ (RegularHomotopyLevel m A q v₀) :=
    TauCeti.isManifold_regularLevel (m := ∞) (by simp)
      (fun p _ ↦ contMDiff_homotopyFun_slice m A q v₀ p) hreg finrank_stateSpace_sub
  exact inferInstance

/-- Topological `1`-manifold dichotomy (`Circle` vs `ℝ`) for `regularHomotopyComponent`. -/
theorem connected_finrank_one_dichotomy_regularHomotopyComponent (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι)
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
      (fun p : homotopyOpenDomain ι ↦ homotopyFun m A q p.1.1 v₀ p.1.2) 0) :
    Nonempty (regularHomotopyComponent m A q hv₀ ≃ₜ Circle) ∨
      Nonempty (regularHomotopyComponent m A q hv₀ ≃ₜ ℝ) := by
  let _ : ChartedSpace (Fin 1 → ℝ) (RegularHomotopyLevel m A q v₀) :=
    TauCeti.regularLevelChartedSpace
      (fun p _ ↦ (contMDiff_homotopyFun_slice m A q v₀ p).of_le (by simp))
      hreg finrank_stateSpace_sub
  let U_C : TopologicalSpace.Opens (RegularHomotopyLevel m A q v₀) :=
    ⟨regularHomotopyComponent m A q hv₀, isOpen_regularHomotopyComponent m A q hv₀ hreg⟩
  have : ConnectedSpace U_C :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  exact PaperLib.TopologicalSpace.connected_finrank_one_dichotomy (E := Fin 1 → ℝ) (M := U_C)
    (Module.finrank_fin_fun ℝ)

private def sliceCoordX {ι : Type*} (i : ι) : StateSpace ι × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
    ((ContinuousLinearMap.fst ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ) × (ι → ℝ))).comp
      (ContinuousLinearMap.fst ℝ (StateSpace ι) ℝ))

private def sliceCoordW {ι : Type*} (i : ι) : StateSpace ι × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
    ((ContinuousLinearMap.fst ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ))).comp
      ((ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ) × (ι → ℝ))).comp
        (ContinuousLinearMap.fst ℝ (StateSpace ι) ℝ)))

private def sliceCoordZ₁ {ι : Type*} (i : ι) : StateSpace ι × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
    ((ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).comp
      ((ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ))).comp
        ((ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ) × (ι → ℝ))).comp
          (ContinuousLinearMap.fst ℝ (StateSpace ι) ℝ))))

private def sliceCoordZ₂ {ι : Type*} (i : ι) : StateSpace ι × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).comp
      ((ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ))).comp
        ((ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ) × (ι → ℝ))).comp
          (ContinuousLinearMap.fst ℝ (StateSpace ι) ℝ))))

private def sliceCoordMu {ι : Type*} : StateSpace ι × ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ (StateSpace ι) ℝ

/-- Total Fréchet derivative of `(v, μ) ↦ homotopyFun m A q v v₀ μ` at `(v₀, 1)`. -/
theorem fderiv_homotopyFun_slice_at_one (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) (dv : StateSpace ι) (dμ : ℝ) :
    fderiv ℝ (fun p : StateSpace ι × ℝ ↦ homotopyFun m A q p.1 v₀ p.2) (v₀, 1) (dv, dμ) =
      (dv.1 - dμ • (v₀.2.1 - v₀.2.2.1 +
        ((m : ℝ) - 1) •
          ((Complementarity.tensorMulMat (Complementarity.partialSymmetrize A) v₀.1)ᵀ *ᵥ
            (v₀.1 - v₀.2.2.2))),
       fun i ↦ v₀.2.2.1 i * dv.1 i + v₀.1 i * dv.2.2.1 i - dμ * (v₀.2.2.1 i * v₀.1 i),
       fun i ↦ v₀.2.2.2 i * dv.2.1 i + v₀.2.1 i * dv.2.2.2 i -
         dμ * (v₀.2.2.2 i * v₀.2.1 i + v₀.1 i * v₀.2.1 i),
       dv.2.1 + dμ • (Complementarity.tensorMulVec A v₀.1 + q - v₀.2.1)) := by
  have h1mu : HasFDerivAt (fun p : StateSpace ι × ℝ ↦ 1 - sliceCoordMu p)
      (-sliceCoordMu) (v₀, 1) := (sliceCoordMu.hasFDerivAt).const_sub 1
  have h1 : HasFDerivAt (fun p : StateSpace ι × ℝ ↦ homotopyFun₁ m A p.1 v₀ p.2)
      (ContinuousLinearMap.pi fun i ↦
        sliceCoordX i +
          (-(v₀.2.1 i - v₀.2.2.1 i +
            ((m : ℝ) - 1) *
              ((Complementarity.tensorMulMat (Complementarity.partialSymmetrize A) v₀.1)ᵀ *ᵥ
                (v₀.1 - v₀.2.2.2)) i)) • sliceCoordMu) (v₀, 1) := by
    change HasFDerivAt (fun p i ↦ homotopyFun₁ m A p.1 v₀ p.2 i) _ (v₀, 1)
    rw [hasFDerivAt_pi]; intro i
    let g : StateSpace ι × ℝ → ℝ := fun p ↦
      p.1.2.1 i - p.1.2.2.1 i + ((m : ℝ) - 1) *
        ((Complementarity.tensorMulMat (Complementarity.partialSymmetrize A) p.1.1)ᵀ *ᵥ
          (p.1.1 - p.1.2.2.2)) i
    have hg_cd : ContDiff ℝ ∞ g := by
      dsimp [g, mulVec, dotProduct, Matrix.transpose_apply]
      refine ((sliceCoordW i).contDiff.sub (sliceCoordZ₁ i).contDiff).add
        (contDiff_const.mul (ContDiff.sum fun j _ ↦ ?_))
      exact ((Complementarity.contDiff_tensorMulMat_apply
        (Complementarity.partialSymmetrize A) j i).comp contDiff_fst.fst).mul
        ((sliceCoordX j).contDiff.sub (sliceCoordZ₂ j).contDiff)
    have heq_f : (fun p : StateSpace ι × ℝ ↦ homotopyFun₁ m A p.1 v₀ p.2 i) =
        fun p ↦ (1 - sliceCoordMu p) * g p + sliceCoordMu p * (sliceCoordX i p - v₀.1 i) := by
      ext p; simp [homotopyFun₁_apply, g, sliceCoordMu, sliceCoordX]
    rw [heq_f]
    convert (h1mu.mul (hg_cd.differentiable (by simp)).differentiableAt.hasFDerivAt).add
      (sliceCoordMu.hasFDerivAt.mul ((sliceCoordX i).hasFDerivAt.sub_const (v₀.1 i))) using 1
    refine ContinuousLinearMap.ext fun ⟨u, t⟩ ↦ ?_; simp [sliceCoordMu, sliceCoordX, g]; ring
  have h2 : HasFDerivAt (fun p : StateSpace ι × ℝ ↦ homotopyFun₂ p.1 v₀ p.2)
      (ContinuousLinearMap.pi fun i ↦
        (v₀.2.2.1 i) • sliceCoordX i + (v₀.1 i) • sliceCoordZ₁ i +
          (-(v₀.2.2.1 i * v₀.1 i)) • sliceCoordMu) (v₀, 1) := by
    change HasFDerivAt (fun p i ↦ homotopyFun₂ p.1 v₀ p.2 i) _ (v₀, 1)
    rw [hasFDerivAt_pi]; intro i
    have heq_f : (fun p : StateSpace ι × ℝ ↦ homotopyFun₂ p.1 v₀ p.2 i) =
        fun p ↦ sliceCoordZ₁ i p * sliceCoordX i p - sliceCoordMu p * (v₀.2.2.1 i * v₀.1 i) := by
      ext p; simp [homotopyFun₂_apply, sliceCoordZ₁, sliceCoordX, sliceCoordMu]
    rw [heq_f]
    convert ((sliceCoordZ₁ i).hasFDerivAt.mul (sliceCoordX i).hasFDerivAt).sub
      (sliceCoordMu.hasFDerivAt.mul_const (v₀.2.2.1 i * v₀.1 i)) using 1
    refine ContinuousLinearMap.ext fun ⟨u, t⟩ ↦ ?_
    simp [sliceCoordZ₁, sliceCoordX, sliceCoordMu]; ring
  have h3 : HasFDerivAt (fun p : StateSpace ι × ℝ ↦ homotopyFun₃ p.1 v₀ p.2)
      (ContinuousLinearMap.pi fun i ↦
        (v₀.2.2.2 i) • sliceCoordW i + (v₀.2.1 i) • sliceCoordZ₂ i +
          (-(v₀.2.2.2 i * v₀.2.1 i + v₀.1 i * v₀.2.1 i)) • sliceCoordMu) (v₀, 1) := by
    change HasFDerivAt (fun p i ↦ homotopyFun₃ p.1 v₀ p.2 i) _ (v₀, 1)
    rw [hasFDerivAt_pi]; intro i
    have heq_f : (fun p : StateSpace ι × ℝ ↦ homotopyFun₃ p.1 v₀ p.2 i) =
        fun p ↦ sliceCoordZ₂ i p * sliceCoordW i p -
          sliceCoordMu p * (v₀.2.2.2 i * v₀.2.1 i) +
          (1 - sliceCoordMu p) * (sliceCoordX i p * sliceCoordW i p) := by
      ext p; simp [homotopyFun₃_apply, sliceCoordZ₂, sliceCoordW, sliceCoordX, sliceCoordMu]
    rw [heq_f]
    convert (((sliceCoordZ₂ i).hasFDerivAt.mul (sliceCoordW i).hasFDerivAt).sub
      (sliceCoordMu.hasFDerivAt.mul_const (v₀.2.2.2 i * v₀.2.1 i))).add
      (h1mu.mul ((sliceCoordX i).hasFDerivAt.mul (sliceCoordW i).hasFDerivAt)) using 1
    refine ContinuousLinearMap.ext fun ⟨u, t⟩ ↦ ?_
    simp [sliceCoordZ₂, sliceCoordW, sliceCoordX, sliceCoordMu]; ring
  have h4 : HasFDerivAt (fun p : StateSpace ι × ℝ ↦ homotopyFun₄ m A q p.1 v₀ p.2)
      (ContinuousLinearMap.pi fun i ↦
        sliceCoordW i +
          (Complementarity.tensorMulVec A v₀.1 i + q i - v₀.2.1 i) • sliceCoordMu) (v₀, 1) := by
    change HasFDerivAt (fun p i ↦ homotopyFun₄ m A q p.1 v₀ p.2 i) _ (v₀, 1)
    rw [hasFDerivAt_pi]; intro i
    let hvec : StateSpace ι × ℝ → ℝ := fun p ↦ Complementarity.tensorMulVec A p.1.1 i + q i
    have hhvec_cd : ContDiff ℝ ∞ hvec :=
      ((contDiff_pi.mp ((Complementarity.contDiff_tensorMulVec A).comp contDiff_fst.fst)) i).add
        contDiff_const
    have heq_f : (fun p : StateSpace ι × ℝ ↦ homotopyFun₄ m A q p.1 v₀ p.2 i) =
        fun p ↦ sliceCoordW i p - (1 - sliceCoordMu p) * hvec p -
          sliceCoordMu p * v₀.2.1 i := by
      ext p; simp [homotopyFun₄_apply, hvec, sliceCoordW, sliceCoordMu]
    rw [heq_f]
    convert ((sliceCoordW i).hasFDerivAt.sub
      (h1mu.mul (hhvec_cd.differentiable (by simp)).differentiableAt.hasFDerivAt)).sub
      (sliceCoordMu.hasFDerivAt.mul_const (v₀.2.1 i)) using 1
    refine ContinuousLinearMap.ext fun ⟨u, t⟩ ↦ ?_; simp [sliceCoordW, sliceCoordMu, hvec]; ring
  have heq_all : (fun p : StateSpace ι × ℝ ↦ homotopyFun m A q p.1 v₀ p.2) =
      fun p ↦ (homotopyFun₁ m A p.1 v₀ p.2, homotopyFun₂ p.1 v₀ p.2,
        homotopyFun₃ p.1 v₀ p.2, homotopyFun₄ m A q p.1 v₀ p.2) := by
    ext p <;> rw [homotopyFun_def]
  have hf_tot := h1.prodMk (h2.prodMk (h3.prodMk h4))
  rw [← heq_all] at hf_tot
  rw [hf_tot.fderiv]
  refine Prod.ext (funext fun i ↦ ?_)
    (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))) <;>
    simp [sliceCoordX, sliceCoordW, sliceCoordZ₁, sliceCoordZ₂, sliceCoordMu] <;> ring

/-- The initial tangent vector `(dv₀, -1)` lies in the kernel of `DH_{v₀}(v₀, 1)`. -/
theorem fderiv_homotopyFun_slice_initialTangent_eq_zero (m : ℕ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ) {v₀ : StateSpace ι}
    (hv₀ : v₀ ∈ interiorDomain ι) :
    fderiv ℝ (fun p : StateSpace ι × ℝ ↦ homotopyFun m A q p.1 v₀ p.2) (v₀, 1)
      ((fun i ↦ initialTangentVec A q v₀ (0, i), fun i ↦ initialTangentVec A q v₀ (1, i),
        fun i ↦ initialTangentVec A q v₀ (2, i), fun i ↦ initialTangentVec A q v₀ (3, i)),
       (-1 : ℝ)) = 0 := by
  have hmul : initialJacobianV v₀ *ᵥ initialTangentVec A q v₀ = initialDerivativeMu A q v₀ := by
    rw [initialTangentVec_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_det_initialJacobianV hv₀), Matrix.one_mulVec]
  have hcoord (k : Fin 4) (i : ι) :
      (initialJacobianV v₀ *ᵥ initialTangentVec A q v₀) (k, i) =
        initialDerivativeMu A q v₀ (k, i) := congrFun hmul (k, i)
  have hrow (k : Fin 4) (i : ι) :
      (initialJacobianV v₀ *ᵥ initialTangentVec A q v₀) (k, i) =
        match k with
        | 0 => initialTangentVec A q v₀ (0, i)
        | 1 => v₀.2.2.1 i * initialTangentVec A q v₀ (0, i) +
            v₀.1 i * initialTangentVec A q v₀ (2, i)
        | 2 => v₀.2.2.2 i * initialTangentVec A q v₀ (1, i) +
            v₀.2.1 i * initialTangentVec A q v₀ (3, i)
        | 3 => initialTangentVec A q v₀ (1, i) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hinner (c : Fin 4) :
        (∑ j : ι, initialJacobianV v₀ (k, i) (c, j) * initialTangentVec A q v₀ (c, j)) =
          initialJacobianV v₀ (k, i) (c, i) * initialTangentVec A q v₀ (c, i) := by
      refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
      fin_cases k <;> fin_cases c <;> simp [initialJacobianV_apply, Ne.symm hji]
    simp_rw [hinner]; rw [Fin.sum_univ_four]
    fin_cases k <;> simp [initialJacobianV_apply]
  rw [fderiv_homotopyFun_slice_at_one]
  refine Prod.ext (funext fun i ↦ ?_)
    (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)))
  · have hc := hcoord 0 i; rw [hrow 0 i] at hc
    simp [initialDerivativeMu_apply] at hc ⊢; linarith
  · have hc := hcoord 1 i; rw [hrow 1 i] at hc
    simp [initialDerivativeMu_apply] at hc ⊢; linarith
  · have hc := hcoord 2 i; rw [hrow 2 i] at hc
    simp [initialDerivativeMu_apply] at hc ⊢; linarith
  · have hc := hcoord 3 i; rw [hrow 3 i] at hc
    simp [initialDerivativeMu_apply] at hc ⊢; linarith

private lemma isConnected_circle_compl_singleton (c₀ : Circle) :
    IsConnected {z : Circle | z ≠ c₀} := by
  have himg1 : Circle.exp '' Set.Ioo (0 : ℝ) (2 * Real.pi) = {z : Circle | z ≠ 1} := by
    ext z; simp only [Set.mem_image, Set.mem_Ioo, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ⟨ht0, ht2π⟩, rfl⟩ h1
      have hexp : Complex.exp ((t : ℂ) * Complex.I) = 1 := by
        rw [← Circle.coe_exp, h1, Circle.coe_one]
      rcases Complex.exp_eq_one_iff.mp hexp with ⟨n, hn⟩
      have hmul : (t : ℂ) * Complex.I = ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; convert hn using 1; ring
      have ht_eq : t = 2 * Real.pi * (n : ℝ) := by
        exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hmul
      have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith [Real.pi_pos, ht_eq]
      have hn_lt : (n : ℝ) < ((1 : ℤ) : ℝ) := by norm_num; nlinarith [Real.pi_pos, ht_eq]
      have hn_int_pos : (0 : ℤ) < n := Int.cast_pos.mp hn_pos
      have hn_int_lt : n < 1 := Int.cast_lt.mp hn_lt
      omega
    · intro hz1
      have harg_mem := Complex.arg_mem_Ioc (z : ℂ)
      have harg_ne : Complex.arg (z : ℂ) ≠ 0 := fun h0 ↦ hz1 <| Circle.ext <| by
        rw [Circle.coe_one, ← Complex.norm_mul_exp_arg_mul_I (z : ℂ), Circle.norm_coe z, h0]; simp
      have hpolar : Complex.exp (Complex.arg (z : ℂ) * Complex.I) = (z : ℂ) := by
        have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ); rw [Circle.norm_coe z] at h; simpa using h
      by_cases hneg : Complex.arg (z : ℂ) < 0
      · refine ⟨Complex.arg (z : ℂ) + 2 * Real.pi, ⟨by linarith [harg_mem.1], by linarith⟩, ?_⟩
        apply Circle.ext; rw [Circle.coe_exp]; push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hpolar]
      · push Not at hneg
        refine ⟨Complex.arg (z : ℂ),
          ⟨lt_of_le_of_ne hneg (Ne.symm harg_ne), by linarith [harg_mem.2, Real.pi_pos]⟩, ?_⟩
        apply Circle.ext; rw [Circle.coe_exp, hpolar]
  have himg_c₀ : (Homeomorph.mulLeft c₀) '' {z : Circle | z ≠ 1} = {z : Circle | z ≠ c₀} := by
    ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Homeomorph.coe_mulLeft]
    exact ⟨fun ⟨w, hw1, h⟩ ↦ fun hzc₀ ↦ hw1 (by simpa [← h] using hzc₀),
      fun hzc₀ ↦ ⟨c₀⁻¹ * z, fun h1 ↦ hzc₀ (by rw [← mul_inv_cancel_left c₀ z, h1, mul_one]),
        mul_inv_cancel_left c₀ z⟩⟩
  rw [← himg_c₀, ← himg1]
  exact ((isConnected_Ioo (by positivity)).image _ Circle.exp.continuous.continuousOn).image _
    (Homeomorph.mulLeft c₀).continuous.continuousOn

/-- Along `regularHomotopyComponent m A q hv₀`, the `μ`-coordinate attains values both strictly
less than `1` and strictly greater than `1`. -/
theorem exists_mu_lt_one_and_gt_one_in_regularHomotopyComponent (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι)
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
      (fun p : homotopyOpenDomain ι ↦ homotopyFun m A q p.1.1 v₀ p.1.2) 0) :
    (∃ z ∈ regularHomotopyComponent m A q hv₀, z.1.1.2 < 1) ∧
      (∃ z ∈ regularHomotopyComponent m A q hv₀, 1 < z.1.1.2) := by
  classical
  let _ : ChartedSpace (Fin 1 → ℝ) (RegularHomotopyLevel m A q v₀) :=
    TauCeti.regularLevelChartedSpace
      (fun p _ ↦ (contMDiff_homotopyFun_slice m A q v₀ p).of_le (by simp))
      hreg finrank_stateSpace_sub
  have : IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ (RegularHomotopyLevel m A q v₀) :=
    TauCeti.isManifold_regularLevel (m := ∞) (by simp)
      (fun p _ ↦ contMDiff_homotopyFun_slice m A q v₀ p) hreg finrank_stateSpace_sub
  let p₀ := regularHomotopyBasepoint m A q hv₀
  have hrange :
      (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ)
        (Subtype.val : RegularHomotopyLevel m A q v₀ → homotopyOpenDomain ι) p₀).range =
      (mfderiv 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
        (fun p : homotopyOpenDomain ι ↦ homotopyFun m A q p.1.1 v₀ p.1.2) p₀.1).ker :=
    TauCeti.range_mfderiv_coe_regularLevel
      (fun p _ ↦ (contMDiff_homotopyFun_slice m A q v₀ p).of_le (by simp))
      hreg finrank_stateSpace_sub p₀
  let v_tan : TangentSpace 𝓘(ℝ, StateSpace ι × ℝ) p₀.1 :=
    ((fun i ↦ initialTangentVec A q v₀ (0, i), fun i ↦ initialTangentVec A q v₀ (1, i),
      fun i ↦ initialTangentVec A q v₀ (2, i), fun i ↦ initialTangentVec A q v₀ (3, i)),
     (-1 : ℝ))
  have hv_ker : v_tan ∈
      (mfderiv 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
        (fun p : homotopyOpenDomain ι ↦ homotopyFun m A q p.1.1 v₀ p.1.2) p₀.1).ker := by
    rw [LinearMap.mem_ker]
    change mfderiv 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
      ((fun p : StateSpace ι × ℝ ↦ homotopyFun m A q p.1 v₀ p.2) ∘ Subtype.val) p₀.1 v_tan = 0
    rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply, mfderiv_eq_fderiv]
    exact fderiv_homotopyFun_slice_initialTangent_eq_zero m A q hv₀
  have hv_range : v_tan ∈
      (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ)
        (Subtype.val : RegularHomotopyLevel m A q v₀ → homotopyOpenDomain ι) p₀).range := by
    rw [hrange]
    exact hv_ker
  rcases hv_range with ⟨w, hw⟩
  let e := chartAt (Fin 1 → ℝ) p₀
  have hp₀_src : p₀ ∈ e.source := mem_chart_source (Fin 1 → ℝ) p₀
  have he_md : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin 1 → ℝ) e p₀ :=
    ((contMDiffOn_chart (I := 𝓘(ℝ, Fin 1 → ℝ)) (x := p₀) (n := ∞)).mdifferentiableOn
      (by simp)).mdifferentiableAt (e.open_source.mem_nhds hp₀_src)
  have he_symm_md : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin 1 → ℝ) e.symm (e p₀) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Fin 1 → ℝ)) (x := p₀) (n := ∞)).mdifferentiableOn
      (by simp)).mdifferentiableAt (e.open_target.mem_nhds (e.map_source hp₀_src))
  have hleft_inv_w :
      (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin 1 → ℝ) e.symm (e p₀))
        ((mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin 1 → ℝ) e p₀) w) = w := by
    have hev_id : (e.symm ∘ e) =ᶠ[𝓝 p₀] id := by
      filter_upwards [e.open_source.mem_nhds hp₀_src] with x hx
      exact e.left_inv hx
    have hcomp := mfderiv_comp p₀ he_symm_md he_md
    rw [← ContinuousLinearMap.comp_apply, ← hcomp, hev_id.mfderiv_eq, mfderiv_id]
    rfl
  let v : Fin 1 → ℝ := (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin 1 → ℝ) e p₀) w
  rcases Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hp₀_src)) with
    ⟨r, hr_pos, hr_sub⟩
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hw0 : w = 0 := by
      rw [← hleft_inv_w]
      change (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin 1 → ℝ) e.symm (e p₀)) v = 0
      rw [hv0]
      exact map_zero _
    rw [hw0, map_zero] at hw
    have h2 : (0 : ℝ) = -1 := congrArg Prod.snd hw
    linarith
  have hwnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let δ : ℝ := r / (2 * ‖v‖)
  have hδ_pos : 0 < δ := by positivity
  have hmem_ball : ∀ t ∈ Set.Ioo (-δ) δ, e p₀ + t • v ∈ e.target := fun t ht ↦ hr_sub <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have habs : |t| < δ := abs_lt.mpr ht
    calc |t| * ‖v‖ < δ * ‖v‖ := mul_lt_mul_of_pos_right habs hwnorm_pos
      _ = r / 2 := by
          dsimp [δ]; ring_nf; rw [mul_assoc r ‖v‖, mul_inv_cancel₀ hwnorm_pos.ne', mul_one]
      _ < r := by linarith
  let γ : Set.Ioo (-δ) δ → RegularHomotopyLevel m A q v₀ := fun t ↦ e.symm (e p₀ + t.1 • v)
  have hγ_cont : Continuous γ := e.continuousOn_symm.comp_continuous
    (continuous_const.add (continuous_subtype_val.smul continuous_const)) fun t ↦ hmem_ball t t.2
  have hγ_zero : γ ⟨0, by linarith, by linarith⟩ = p₀ := by
    dsimp [γ]; simp [e.left_inv hp₀_src]
  have hγ_conn : IsConnected (Set.range γ) := by
    have : ConnectedSpace (Set.Ioo (-δ) δ) :=
      isConnected_iff_connectedSpace.mp
        ((convex_Ioo (-δ) δ).isConnected ⟨0, by linarith, by linarith⟩)
    exact isConnected_range hγ_cont
  have hγ_mem_C : ∀ t : Set.Ioo (-δ) δ, γ t ∈ regularHomotopyComponent m A q hv₀ := fun t ↦
    hγ_conn.isPreconnected.subset_connectedComponent
      ⟨⟨0, by linarith, by linarith⟩, hγ_zero⟩ ⟨t, rfl⟩
  let g : ℝ → ℝ := fun t ↦ ((e.symm (e p₀ + t • v) : RegularHomotopyLevel m A q v₀).1.1.2 : ℝ)
  let ι_open : homotopyOpenDomain ι → StateSpace ι × ℝ := Subtype.val
  let ι_lvl : RegularHomotopyLevel m A q v₀ → homotopyOpenDomain ι := Subtype.val
  have hsm : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ) ∞ ι_lvl :=
    TauCeti.isSmoothEmbedding_coe_regularLevel (m := ∞) (by simp)
      (fun p _ ↦ contMDiff_homotopyFun_slice m A q v₀ p) hreg finrank_stateSpace_sub
  have hι_open_md : MDifferentiableAt 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι × ℝ) ι_open p₀.1 :=
    (contMDiff_subtype_val (U := homotopyOpenDomain ι) (n := ∞)).mdifferentiable (by simp) p₀.1
  have hι_lvl_md : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ) ι_lvl p₀ :=
    hsm.contMDiff.mdifferentiable (by simp) p₀
  have hcomp_md : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ)
      ((ι_open ∘ ι_lvl) ∘ e.symm) (e p₀) := by
    have hι_full_md : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ)
        (ι_open ∘ ι_lvl) (e.symm (e p₀)) := by
      rw [e.left_inv hp₀_src]
      exact hι_open_md.comp p₀ hι_lvl_md
    exact hι_full_md.comp (e p₀) he_symm_md
  have hcomp_diff : DifferentiableAt ℝ ((ι_open ∘ ι_lvl) ∘ e.symm) (e p₀) :=
    hcomp_md.differentiableAt
  have hcomp_fd0 : HasFDerivAt ((ι_open ∘ ι_lvl) ∘ e.symm)
      (fderiv ℝ ((ι_open ∘ ι_lvl) ∘ e.symm) (e p₀)) (e p₀ + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hcomp_diff.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ e p₀ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (e p₀)
  have hg_deriv : HasDerivAt g (-1) 0 := by
    have hcomp_line : HasDerivAt (((ι_open ∘ ι_lvl) ∘ e.symm) ∘ fun t : ℝ ↦ e p₀ + t • v)
        (fderiv ℝ ((ι_open ∘ ι_lvl) ∘ e.symm) (e p₀) v) 0 :=
      hcomp_fd0.comp_hasDerivAt 0 hline
    let proj2 : StateSpace ι × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (StateSpace ι) ℝ
    have hchain : HasDerivAt g
        (proj2 (fderiv ℝ ((ι_open ∘ ι_lvl) ∘ e.symm) (e p₀) v)) 0 :=
      proj2.hasFDerivAt.comp_hasDerivAt 0 hcomp_line
    have hmf_lvl_e : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ)
        (ι_lvl ∘ e.symm) (e p₀) := by
      have h1 : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ)
          ι_lvl (e.symm (e p₀)) := by
        rw [e.left_inv hp₀_src]; exact hι_lvl_md
      exact h1.comp (e p₀) he_symm_md
    have hval : proj2 (fderiv ℝ ((ι_open ∘ ι_lvl) ∘ e.symm) (e p₀) v) = -1 := by
      have hfd_eq : fderiv ℝ ((ι_open ∘ ι_lvl) ∘ e.symm) (e p₀) v =
          mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ)
            ((ι_open ∘ ι_lvl) ∘ e.symm) (e p₀) v := by
        rw [mfderiv_eq_fderiv]; rfl
      rw [hfd_eq]
      change proj2 (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ)
        (ι_open ∘ (ι_lvl ∘ e.symm)) (e p₀) v) = -1
      rw [TauCeti.Manifold.mfderiv_subtype_val_comp_apply (U := homotopyOpenDomain ι)
        (f := ι_lvl ∘ e.symm) v]
      have h1 : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ)
          ι_lvl (e.symm (e p₀)) := by
        rw [e.left_inv hp₀_src]; exact hι_lvl_md
      rw [mfderiv_comp (e p₀) h1 he_symm_md, ContinuousLinearMap.comp_apply]
      have hsym_eq : (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin 1 → ℝ) e.symm (e p₀)) v = w :=
        hleft_inv_w
      change proj2 (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ) ι_lvl (e.symm (e p₀))
        ((mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin 1 → ℝ) e.symm (e p₀)) v)) = -1
      rw [hsym_eq, e.left_inv hp₀_src]
      have hw' : (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ) ι_lvl p₀ w :
          StateSpace ι × ℝ) = v_tan := hw
      rw [hw']
      rfl
    rw [hval] at hchain
    exact hchain
  have hg0 : g 0 = 1 := by dsimp [g]; rw [zero_smul, add_zero, e.left_inv hp₀_src]; rfl
  have hev_lt : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ • (g t - g 0) < 0 := by
    simpa only [zero_add] using
      hg_deriv.tendsto_slope_zero.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0))
  have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < δ ∧ t⁻¹ • (g t - g 0) < 0 :=
    Filter.inter_mem self_mem_nhdsWithin
      (Filter.inter_mem (nhdsWithin_le_nhds (gt_mem_nhds hδ_pos)) (nhdsGT_le_nhdsNE 0 hev_lt))
  have hev_neg : ∀ᶠ t in 𝓝[<] (0 : ℝ), t < 0 ∧ -δ < t ∧ t⁻¹ • (g t - g 0) < 0 :=
    Filter.inter_mem self_mem_nhdsWithin
      (Filter.inter_mem (nhdsWithin_le_nhds (lt_mem_nhds (neg_lt_zero.mpr hδ_pos)))
        (nhdsLT_le_nhdsNE 0 hev_lt))
  rcases hev_pos.exists with ⟨t₁, ht₁_pos, ht₁_lt, ht₁_sl⟩
  rcases hev_neg.exists with ⟨t₂, ht₂_neg, ht₂_gt, ht₂_sl⟩
  refine ⟨⟨γ ⟨t₁, by linarith, ht₁_lt⟩, hγ_mem_C _, ?_⟩,
    ⟨γ ⟨t₂, ht₂_gt, by linarith⟩, hγ_mem_C _, ?_⟩⟩
  · rw [smul_eq_mul] at ht₁_sl
    have hdiff := neg_of_mul_neg_right ht₁_sl (inv_nonneg.mpr (le_of_lt ht₁_pos))
    change g t₁ < 1; linarith [hg0]
  · rw [smul_eq_mul] at ht₂_sl
    have hdiff : 0 < g t₂ - g 0 := by nlinarith [inv_lt_zero.mpr ht₂_neg]
    change 1 < g t₂; linarith [hg0]

/-- Non-circle topology of the regular component: `regularHomotopyComponent m A q hv₀` cannot be
homeomorphic to `Circle`. -/
theorem isEmpty_homeomorph_circle_regularHomotopyComponent (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι)
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
      (fun p : homotopyOpenDomain ι ↦ homotopyFun m A q p.1.1 v₀ p.1.2) 0) :
    IsEmpty (regularHomotopyComponent m A q hv₀ ≃ₜ Circle) := by
  refine ⟨fun e ↦ ?_⟩
  let p₀ := regularHomotopyBasepoint m A q hv₀
  let c₀ : regularHomotopyComponent m A q hv₀ := ⟨p₀, mem_connectedComponent⟩
  have hconn_circ : IsConnected {z : Circle | z ≠ e c₀} :=
    isConnected_circle_compl_singleton (e c₀)
  have himg_compl : e.symm '' {z : Circle | z ≠ e c₀} =
      {x : regularHomotopyComponent m A q hv₀ | x ≠ c₀} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩ hx; exact hz (by simpa using congrArg e hx)
    · intro hx; exact ⟨e x, fun h ↦ hx (e.injective h), e.symm_apply_apply x⟩
  have hconn_punct : IsConnected {x : regularHomotopyComponent m A q hv₀ | x ≠ c₀} := by
    rw [← himg_compl]
    exact hconn_circ.image _ e.symm.continuous.continuousOn
  let μ_sub : {x : regularHomotopyComponent m A q hv₀ | x ≠ c₀} → ℝ :=
    fun x ↦ x.1.1.1.1.2 - 1
  have hμ_cont : Continuous μ_sub :=
    ((continuous_snd.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)))).sub
      continuous_const)
  have hμ_ne : ∀ x : {x : regularHomotopyComponent m A q hv₀ | x ≠ c₀}, μ_sub x ≠ 0 := by
    intro x h0
    have hμ1 : x.1.1.1.1.2 = 1 := sub_eq_zero.mp h0
    have hH : homotopyFun m A q x.1.1.1.1.1 v₀ 1 = 0 := by
      have hh := x.1.1.2; rwa [hμ1] at hh
    have hv_eq : x.1.1.1.1.1 = v₀ :=
      (homotopyFun_one_eq_zero_iff m A q hv₀ x.1.1.1.1.1).mp hH
    apply x.2
    exact Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext hv_eq hμ1)))
  rcases exists_mu_lt_one_and_gt_one_in_regularHomotopyComponent m A q hv₀ hreg with
    ⟨⟨z₁, hz₁C, hz₁_lt⟩, ⟨z₂, hz₂C, hz₂_gt⟩⟩
  have hz₁_ne : (⟨z₁, hz₁C⟩ : regularHomotopyComponent m A q hv₀) ≠ c₀ := by
    intro h
    have h1 := congrArg Subtype.val h
    change z₁ = p₀ at h1
    rw [h1] at hz₁_lt
    change (1 : ℝ) < 1 at hz₁_lt
    linarith
  have hz₂_ne : (⟨z₂, hz₂C⟩ : regularHomotopyComponent m A q hv₀) ≠ c₀ := by
    intro h
    have h2 := congrArg Subtype.val h
    change z₂ = p₀ at h2
    rw [h2] at hz₂_gt
    change (1 : ℝ) < 1 at hz₂_gt
    linarith
  have hord : (Set.range μ_sub).OrdConnected := by
    have : ConnectedSpace {x : regularHomotopyComponent m A q hv₀ | x ≠ c₀} :=
      isConnected_iff_connectedSpace.mp hconn_punct
    exact (isConnected_range hμ_cont).isPreconnected.ordConnected
  have h0_mem : (0 : ℝ) ∈ Set.range μ_sub :=
    hord.out (Set.mem_range_self ⟨⟨z₁, hz₁C⟩, hz₁_ne⟩)
      (Set.mem_range_self ⟨⟨z₂, hz₂C⟩, hz₂_ne⟩)
      ⟨by dsimp [μ_sub]; linarith, by dsimp [μ_sub]; linarith⟩
  rcases h0_mem with ⟨x, hx⟩
  exact hμ_ne x hx

/-- Classification as an `ℝ`-homeomorphic path: whenever `0` is a regular value of `H_{v₀}` on
`homotopyOpenDomain ι`, `regularHomotopyComponent m A q hv₀` is homeomorphic to `ℝ`. -/
theorem nonempty_homeomorph_real_regularHomotopyComponent (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι)
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
      (fun p : homotopyOpenDomain ι ↦ homotopyFun m A q p.1.1 v₀ p.1.2) 0) :
    Nonempty (regularHomotopyComponent m A q hv₀ ≃ₜ ℝ) := by
  rcases connected_finrank_one_dichotomy_regularHomotopyComponent m A q hv₀ hreg with hC | hR
  · exact False.elim
      ((isEmpty_homeomorph_circle_regularHomotopyComponent m A q hv₀ hreg).false hC.some)
  · exact hR

/-- Classification as a `(0, 1)`-homeomorphic path: whenever `0` is a regular value of `H_{v₀}`
on `homotopyOpenDomain ι`, `regularHomotopyComponent m A q hv₀` is homeomorphic to
`Set.Ioo (0 : ℝ) 1`. -/
theorem nonempty_homeomorph_Ioo_regularHomotopyComponent (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι)
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
      (fun p : homotopyOpenDomain ι ↦ homotopyFun m A q p.1.1 v₀ p.1.2) 0) :
    Nonempty (regularHomotopyComponent m A q hv₀ ≃ₜ Set.Ioo (0 : ℝ) 1) := by
  rcases nonempty_homeomorph_real_regularHomotopyComponent m A q hv₀ hreg with ⟨φ⟩
  exact ⟨φ.trans PaperLib.TopologicalSpace.homeomorphIooReal⟩

/-- **Smooth parameterized homotopy curve with exact initial predictor tangent**: whenever
`v₀ ∈ interiorDomain ι` and `0` is a regular value of `H_{v₀}` on `homotopyOpenDomain ι`,
there exists a `C^∞` injective curve `γ : ℝ → StateSpace ι × ℝ` starting at `(v₀, 1)`, staying
inside `homotopyOpenDomain ι ∩ H_{v₀}⁻¹(0)`, mapping `[0, ∞)` into `homotopyCurve A q v₀`, and
having `deriv γ 0` equal to the unpacked unit predictor direction
`positivePredictorDirection A q v₀`. -/
theorem exists_smooth_curve_in_regularHomotopyComponent_with_predictor (m : ℕ) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ) {v₀ : StateSpace ι}
    (hv₀ : v₀ ∈ interiorDomain ι)
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
      (fun p : homotopyOpenDomain ι ↦ homotopyFun m A q p.1.1 v₀ p.1.2) 0) :
    ∃ γ : ℝ → StateSpace ι × ℝ,
      ContDiff ℝ ∞ γ ∧
      γ 0 = (v₀, 1) ∧
      Function.Injective γ ∧
      (∀ t, (γ t).1 ∈ interiorDomain ι ∧ (γ t).2 ∈ Set.Ioo (0 : ℝ) 2 ∧
        homotopyFun m A q (γ t).1 v₀ (γ t).2 = 0) ∧
      γ '' Set.Ici 0 ⊆ homotopyCurve A q v₀ ∧
      deriv γ 0 = unpackStateMu (positivePredictorDirection A q v₀) := by
  let _ : ChartedSpace (Fin 1 → ℝ) (RegularHomotopyLevel m A q v₀) :=
    TauCeti.regularLevelChartedSpace
      (fun p _ ↦ (contMDiff_homotopyFun_slice m A q v₀ p).of_le (by simp))
      hreg finrank_stateSpace_sub
  have : IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ (RegularHomotopyLevel m A q v₀) :=
    TauCeti.isManifold_regularLevel (m := ∞) (by simp)
      (fun p _ ↦ contMDiff_homotopyFun_slice m A q v₀ p) hreg finrank_stateSpace_sub
  let p₀ := regularHomotopyBasepoint m A q hv₀
  have hrange :
      (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ)
        (Subtype.val : RegularHomotopyLevel m A q v₀ → homotopyOpenDomain ι) p₀).range =
      (mfderiv 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
        (fun p : homotopyOpenDomain ι ↦ homotopyFun m A q p.1.1 v₀ p.1.2) p₀.1).ker :=
    TauCeti.range_mfderiv_coe_regularLevel
      (fun p _ ↦ (contMDiff_homotopyFun_slice m A q v₀ p).of_le (by simp))
      hreg finrank_stateSpace_sub p₀
  let v_tan_vec : StateSpace ι × ℝ :=
    ((fun i ↦ initialTangentVec A q v₀ (0, i), fun i ↦ initialTangentVec A q v₀ (1, i),
      fun i ↦ initialTangentVec A q v₀ (2, i), fun i ↦ initialTangentVec A q v₀ (3, i)),
     (-1 : ℝ))
  let v_tan : TangentSpace 𝓘(ℝ, StateSpace ι × ℝ) p₀.1 := v_tan_vec
  have hv_ker : v_tan ∈
      (mfderiv 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
        (fun p : homotopyOpenDomain ι ↦ homotopyFun m A q p.1.1 v₀ p.1.2) p₀.1).ker := by
    rw [LinearMap.mem_ker]
    change mfderiv 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
      ((fun p : StateSpace ι × ℝ ↦ homotopyFun m A q p.1 v₀ p.2) ∘ Subtype.val) p₀.1 v_tan = 0
    rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply, mfderiv_eq_fderiv]
    exact fderiv_homotopyFun_slice_initialTangent_eq_zero m A q hv₀
  have hv_range : v_tan ∈
      (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ)
        (Subtype.val : RegularHomotopyLevel m A q v₀ → homotopyOpenDomain ι) p₀).range := by
    rw [hrange]
    exact hv_ker
  rcases hv_range with ⟨w, hw⟩
  let e := chartAt (Fin 1 → ℝ) p₀
  have hp₀_src : p₀ ∈ e.source := mem_chart_source (Fin 1 → ℝ) p₀
  have he_md : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin 1 → ℝ) e p₀ :=
    ((contMDiffOn_chart (I := 𝓘(ℝ, Fin 1 → ℝ)) (x := p₀) (n := ∞)).mdifferentiableOn
      (by simp)).mdifferentiableAt (e.open_source.mem_nhds hp₀_src)
  have he_symm_md : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin 1 → ℝ) e.symm (e p₀) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Fin 1 → ℝ)) (x := p₀) (n := ∞)).mdifferentiableOn
      (by simp)).mdifferentiableAt (e.open_target.mem_nhds (e.map_source hp₀_src))
  have hleft_inv_w :
      (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin 1 → ℝ) e.symm (e p₀))
        ((mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin 1 → ℝ) e p₀) w) = w := by
    have hev_id : (e.symm ∘ e) =ᶠ[𝓝 p₀] id := by
      filter_upwards [e.open_source.mem_nhds hp₀_src] with x hx
      exact e.left_inv hx
    have hcomp := mfderiv_comp p₀ he_symm_md he_md
    rw [← ContinuousLinearMap.comp_apply, ← hcomp, hev_id.mfderiv_eq, mfderiv_id]
    rfl
  let v : Fin 1 → ℝ := (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin 1 → ℝ) e p₀) w
  rcases Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hp₀_src)) with
    ⟨r, hr_pos, hr_sub⟩
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hw0 : w = 0 := by
      rw [← hleft_inv_w]
      change (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin 1 → ℝ) e.symm (e p₀)) v = 0
      rw [hv0]
      exact map_zero _
    rw [hw0, map_zero] at hw
    have h2 : (0 : ℝ) = -1 := congrArg Prod.snd hw
    linarith
  have hwnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let δ : ℝ := r / (2 * ‖v‖)
  have hδ_pos : 0 < δ := by positivity
  have hmem_ball : ∀ s ∈ Set.Ioo (-δ) δ, e p₀ + s • v ∈ e.target := fun s hs ↦ hr_sub <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have habs : |s| < δ := abs_lt.mpr hs
    calc |s| * ‖v‖ < δ * ‖v‖ := mul_lt_mul_of_pos_right habs hwnorm_pos
      _ = r / 2 := by
          dsimp [δ]; ring_nf; rw [mul_assoc r ‖v‖, mul_inv_cancel₀ hwnorm_pos.ne', mul_one]
      _ < r := by linarith
  let ι_open : homotopyOpenDomain ι → StateSpace ι × ℝ := Subtype.val
  let ι_lvl : RegularHomotopyLevel m A q v₀ → homotopyOpenDomain ι := Subtype.val
  let F : (Fin 1 → ℝ) → StateSpace ι × ℝ := (ι_open ∘ ι_lvl) ∘ e.symm
  have hsm : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ) ∞ ι_lvl :=
    TauCeti.isSmoothEmbedding_coe_regularLevel (m := ∞) (by simp)
      (fun p _ ↦ contMDiff_homotopyFun_slice m A q v₀ p) hreg finrank_stateSpace_sub
  have hι_open_md :
      MDifferentiableAt 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι × ℝ) ι_open p₀.1 :=
    (contMDiff_subtype_val (U := homotopyOpenDomain ι) (n := ∞)).mdifferentiable (by simp) p₀.1
  have hι_lvl_md : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ) ι_lvl p₀ :=
    hsm.contMDiff.mdifferentiable (by simp) p₀
  have hcomp_md : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ) F (e p₀) := by
    have hι_full_md : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ)
        (ι_open ∘ ι_lvl) (e.symm (e p₀)) := by
      rw [e.left_inv hp₀_src]
      exact hι_open_md.comp p₀ hι_lvl_md
    exact hι_full_md.comp (e p₀) he_symm_md
  have hcomp_diff : DifferentiableAt ℝ F (e p₀) := hcomp_md.differentiableAt
  have hfderiv_v : fderiv ℝ F (e p₀) v = v_tan_vec := by
    have hfd_eq : fderiv ℝ F (e p₀) v =
        mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ) F (e p₀) v := by
      rw [mfderiv_eq_fderiv]; rfl
    rw [hfd_eq]
    change mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ)
      (ι_open ∘ (ι_lvl ∘ e.symm)) (e p₀) v = v_tan
    rw [TauCeti.Manifold.mfderiv_subtype_val_comp_apply (U := homotopyOpenDomain ι)
      (f := ι_lvl ∘ e.symm) v]
    have h1 : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ)
        ι_lvl (e.symm (e p₀)) := by
      rw [e.left_inv hp₀_src]; exact hι_lvl_md
    rw [mfderiv_comp (e p₀) h1 he_symm_md, ContinuousLinearMap.comp_apply,
      hleft_inv_w, e.left_inv hp₀_src]
    exact hw
  let g : ℝ → ℝ := fun s ↦ (F (e p₀ + s • v)).2
  have hg0 : g 0 = 1 := by
    dsimp [g, F]
    rw [zero_smul, add_zero]
    change ((e.symm (e p₀) : RegularHomotopyLevel m A q v₀).1.1.2 : ℝ) = 1
    rw [e.left_inv hp₀_src]
    rfl
  have hg_deriv : HasDerivAt g (-1) 0 := by
    have hcomp_fd0 : HasFDerivAt F (fderiv ℝ F (e p₀)) (e p₀ + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hcomp_diff.hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ e p₀ + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (e p₀)
    have hcomp_line : HasDerivAt (F ∘ fun s : ℝ ↦ e p₀ + s • v) (fderiv ℝ F (e p₀) v) 0 :=
      hcomp_fd0.comp_hasDerivAt 0 hline
    let proj2 : StateSpace ι × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (StateSpace ι) ℝ
    have hchain : HasDerivAt g (proj2 (fderiv ℝ F (e p₀) v)) 0 :=
      proj2.hasFDerivAt.comp_hasDerivAt 0 hcomp_line
    rw [hfderiv_v] at hchain
    exact hchain
  have hev_lt : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s⁻¹ • (g s - g 0) < 0 := by
    simpa only [zero_add] using
      hg_deriv.tendsto_slope_zero.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0))
  rcases Metric.mem_nhdsWithin_iff.mp (nhdsGT_le_nhdsNE 0 hev_lt) with ⟨ε, hε_pos, hε_sub⟩
  let δ' : ℝ := min (δ / 2) (ε / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (half_pos hε_pos)
  have hδ'_lt_δ : δ' < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hδ'_lt_ε : δ' < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε_pos)
  let c : ℝ := (δ' * initialPredictorNorm A q v₀)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (mul_pos hδ'_pos (initialPredictorNorm_pos A q v₀))
  let φ : ℝ → Fin 1 → ℝ := fun t ↦ e p₀ + (δ' * Real.tanh (c * t)) • v
  let γ : ℝ → StateSpace ι × ℝ := F ∘ φ
  have hφ_target : ∀ t : ℝ, φ t ∈ e.target := fun t ↦ by
    refine hmem_ball (δ' * Real.tanh (c * t)) ?_
    have habs : |δ' * Real.tanh (c * t)| < δ := by
      rw [abs_mul, abs_of_pos hδ'_pos]
      calc δ' * |Real.tanh (c * t)|
          ≤ δ' * 1 := mul_le_mul_of_nonneg_left (Real.abs_tanh_lt_one (c * t)).le hδ'_pos.le
        _ = δ' := mul_one δ'
        _ < δ := hδ'_lt_δ
    exact abs_lt.mp habs
  have hφ_cd : ContDiff ℝ ∞ φ :=
    contDiff_const.add
      ((contDiff_const.mul (Real.contDiff_tanh.comp (contDiff_const.mul contDiff_id))).smul
        contDiff_const)
  have hF_cdOn : ContDiffOn ℝ ∞ F e.target := by
    have hι_full_cmd :
        ContMDiff 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ) ∞ (ι_open ∘ ι_lvl) :=
      (contMDiff_subtype_val (U := homotopyOpenDomain ι) (n := ∞)).comp hsm.contMDiff
    have hF_cmdOn : ContMDiffOn 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ) ∞ F e.target :=
      hι_full_cmd.comp_contMDiffOn
        (contMDiffOn_chart_symm (I := 𝓘(ℝ, Fin 1 → ℝ)) (x := p₀) (n := ∞))
    exact contMDiffOn_iff_contDiffOn.mp hF_cmdOn
  have hγ_cd : ContDiff ℝ ∞ γ := hF_cdOn.comp_contDiff hφ_cd hφ_target
  have hγ0 : γ 0 = (v₀, 1) := by
    dsimp [γ, F, φ]
    rw [mul_zero, Real.tanh_zero, mul_zero, zero_smul, add_zero]
    change ((e.symm (e p₀) : RegularHomotopyLevel m A q v₀).1.1) = (v₀, 1)
    rw [e.left_inv hp₀_src]
    rfl
  have hγ_inj : Function.Injective γ := by
    intro t₁ t₂ ht
    have h1 : e.symm (φ t₁) = e.symm (φ t₂) := Subtype.ext (Subtype.ext ht)
    have h2 : φ t₁ = φ t₂ := by
      have he1 := congrArg e h1
      rwa [e.right_inv (hφ_target t₁), e.right_inv (hφ_target t₂)] at he1
    have h3 : (δ' * Real.tanh (c * t₁)) • v = (δ' * Real.tanh (c * t₂)) • v :=
      add_left_cancel h2
    have h4 : δ' * Real.tanh (c * t₁) = δ' * Real.tanh (c * t₂) :=
      smul_left_injective ℝ hv_ne h3
    have h5 : Real.tanh (c * t₁) = Real.tanh (c * t₂) :=
      mul_left_cancel₀ hδ'_pos.ne' h4
    exact mul_left_cancel₀ hc_pos.ne' (Real.tanh_strictMono.injective h5)
  have hγ_mem : ∀ t : ℝ,
      (γ t).1 ∈ interiorDomain ι ∧ (γ t).2 ∈ Set.Ioo (0 : ℝ) 2 ∧
        homotopyFun m A q (γ t).1 v₀ (γ t).2 = 0 := fun t ↦
    ⟨(e.symm (φ t)).1.2.1, (e.symm (φ t)).1.2.2, (e.symm (φ t)).2⟩
  have hμ_le_one : ∀ t : ℝ, 0 ≤ t → (γ t).2 ≤ 1 := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [hγ0]
    · have hct_pos : 0 < c * t := mul_pos hc_pos ht_pos
      have htanh_pos : 0 < Real.tanh (c * t) := by
        rw [← Real.tanh_zero]
        exact Real.tanh_strictMono hct_pos
      have htanh_lt : Real.tanh (c * t) < 1 := Real.tanh_lt_one (c * t)
      let s := δ' * Real.tanh (c * t)
      have hs_pos : 0 < s := mul_pos hδ'_pos htanh_pos
      have hs_lt : s < δ' := by
        calc s = δ' * Real.tanh (c * t) := rfl
          _ < δ' * 1 := mul_lt_mul_of_pos_left htanh_lt hδ'_pos
          _ = δ' := mul_one δ'
      have hs_mem : s ∈ Metric.ball (0 : ℝ) ε ∩ Set.Ioi 0 := by
        refine ⟨?_, hs_pos⟩
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hs_pos.le]
        exact lt_trans hs_lt hδ'_lt_ε
      have hslope : s⁻¹ • (g s - g 0) < 0 := hε_sub hs_mem
      rw [smul_eq_mul] at hslope
      have hdiff : g s - g 0 < 0 := neg_of_mul_neg_right hslope (inv_nonneg.mpr hs_pos.le)
      change g s ≤ 1
      linarith [hg0]
  have hγ_curve : γ '' Set.Ici 0 ⊆ homotopyCurve A q v₀ := by
    have hsub_zero : γ '' Set.Ici 0 ⊆ homotopyZeroSet A q v₀ := by
      rintro _ ⟨t, ht, rfl⟩
      rw [mem_homotopyZeroSet]
      exact ⟨(hγ_mem t).1, ⟨(hγ_mem t).2.1.1, hμ_le_one t ht⟩, (hγ_mem t).2.2⟩
    have hconn : IsConnected (γ '' Set.Ici 0) :=
      isConnected_Ici.image γ hγ_cd.continuous.continuousOn
    exact hconn.isPreconnected.subset_connectedComponentIn
      ⟨0, Set.mem_Ici.mpr le_rfl, hγ0⟩ hsub_zero
  have hγ_deriv : deriv γ 0 = unpackStateMu (positivePredictorDirection A q v₀) := by
    have htanh0 : HasDerivAt (fun t : ℝ ↦ δ' * Real.tanh (c * t)) (δ' * c) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
      have htanh00 : HasDerivAt Real.tanh 1 0 := by
        have h := Real.hasDerivAt_tanh 0
        rw [Real.cosh_zero, one_pow, div_one] at h
        exact h
      have htanh_at : HasDerivAt Real.tanh 1 (c * 0) := by
        rw [mul_zero]; exact htanh00
      have hcomp : HasDerivAt (fun t : ℝ ↦ Real.tanh (c * t)) (1 * c) 0 :=
        htanh_at.comp (0 : ℝ) hlin
      rw [one_mul] at hcomp
      exact hcomp.const_mul δ'
    have hφ0 : HasDerivAt φ ((δ' * c) • v) 0 := by
      simpa [φ] using (htanh0.smul_const v).const_add (e p₀)
    have hφ0_eq : φ 0 = e p₀ := by dsimp [φ]; simp [Real.tanh_zero]
    have hF0 : HasFDerivAt F (fderiv ℝ F (e p₀)) (φ 0) := hφ0_eq ▸ hcomp_diff.hasFDerivAt
    have hγ0_deriv : HasDerivAt γ (fderiv ℝ F (e p₀) ((δ' * c) • v)) 0 :=
      hF0.comp_hasDerivAt 0 hφ0
    rw [hγ0_deriv.deriv, map_smul, hfderiv_v]
    have hscale : δ' * c = (initialPredictorNorm A q v₀)⁻¹ := by
      dsimp [c]
      field_simp [hδ'_pos.ne', initialPredictorNorm_ne_zero A q v₀]
    rw [hscale]
    have hpack :
        packStateMu ((initialPredictorNorm A q v₀)⁻¹ • v_tan_vec).1
          ((initialPredictorNorm A q v₀)⁻¹ • v_tan_vec).2 =
          positivePredictorDirection A q v₀ := by
      ext z
      rcases z with ⟨a, i⟩ | u
      · rw [packStateMu_inl, positivePredictorDirection_inl]
        fin_cases a <;> rfl
      · rw [packStateMu_inr, positivePredictorDirection_inr]
        change (initialPredictorNorm A q v₀)⁻¹ * (-1 : ℝ) = -(initialPredictorNorm A q v₀)⁻¹
        ring
    rw [← hpack]
    exact (unpackStateMu_packStateMu _ _).symm
  exact ⟨γ, hγ_cd, hγ0, hγ_inj, hγ_mem, hγ_curve, hγ_deriv⟩

/-- **Smooth parameterized homotopy curve**: whenever `v₀ ∈ interiorDomain ι` and
`0` is a regular value of `H_{v₀}` on `homotopyOpenDomain ι`, there exists a `C^∞` injective
curve `γ : ℝ → StateSpace ι × ℝ` starting at `(v₀, 1)` inside `homotopyOpenDomain ι ∩ H_{v₀}⁻¹(0)`
such that `γ '' [0, ∞) ⊆ homotopyCurve A q v₀`, `(deriv γ 0).2 < 0`, and `deriv γ 0` has unit
Euclidean `ℓ²` norm. -/
theorem exists_smooth_curve_in_regularHomotopyComponent (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι)
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
      (fun p : homotopyOpenDomain ι ↦ homotopyFun m A q p.1.1 v₀ p.1.2) 0) :
    ∃ γ : ℝ → StateSpace ι × ℝ,
      ContDiff ℝ ∞ γ ∧
      γ 0 = (v₀, 1) ∧
      Function.Injective γ ∧
      (∀ t, (γ t).1 ∈ interiorDomain ι ∧ (γ t).2 ∈ Set.Ioo (0 : ℝ) 2 ∧
        homotopyFun m A q (γ t).1 v₀ (γ t).2 = 0) ∧
      γ '' Set.Ici 0 ⊆ homotopyCurve A q v₀ ∧
      (deriv γ 0).2 < 0 ∧
      ∑ z : (Fin 4 × ι) ⊕ Unit, (packStateMu (deriv γ 0).1 (deriv γ 0).2 z) ^ 2 = 1 := by
  classical
  rcases exists_smooth_curve_in_regularHomotopyComponent_with_predictor m A q hv₀ hreg with
    ⟨γ, hcd, h0, hinj, hmem, hsub, hderiv⟩
  refine ⟨γ, hcd, h0, hinj, hmem, hsub, ?_, ?_⟩
  · have h2 : (deriv γ 0).2 = positivePredictorDirection A q v₀ (Sum.inr ()) := by
      calc (deriv γ 0).2
          = packStateMu (deriv γ 0).1 (deriv γ 0).2 (Sum.inr ()) :=
              (packStateMu_inr _ _ ()).symm
        _ = positivePredictorDirection A q v₀ (Sum.inr ()) := by
            rw [hderiv, packStateMu_unpackStateMu]
    rw [h2]
    exact positivePredictorDirection_inr_neg A q v₀
  · have hpack :
        packStateMu (deriv γ 0).1 (deriv γ 0).2 = positivePredictorDirection A q v₀ := by
      rw [hderiv, packStateMu_unpackStateMu]
    rw [hpack]
    exact norm_sq_positivePredictorDirection A q v₀

/-- **Theorem 3.1**: for `TauCeti.IsNullSet`-almost all initial points
`v₀ ∈ interiorDomain ι`, `0` is a regular value of `H_{v₀}` on `homotopyOpenDomain ι` and
`homotopyZeroSet A q v₀` contains a smooth injective curve `γ : ℝ → StateSpace ι × ℝ` starting
at `(v₀, 1)` with `γ '' [0, ∞) ⊆ homotopyCurve A q v₀`, `(deriv γ 0).2 < 0`, and unit `ℓ²`
initial velocity. -/
theorem ae_isRegularValue_and_smooth_homotopyCurve (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) :
    TauCeti.IsNullSet 𝓘(ℝ, StateSpace ι)
      {v₀ : StateSpace ι | v₀ ∈ interiorDomain ι ∧
        ¬ (TauCeti.IsRegularValue 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
            (fun p : homotopyOpenDomain ι ↦ homotopyFun m A q p.1.1 v₀ p.1.2) 0 ∧
          ∃ γ : ℝ → StateSpace ι × ℝ,
            ContDiff ℝ ∞ γ ∧
            γ 0 = (v₀, 1) ∧
            Function.Injective γ ∧
            (∀ t, (γ t).1 ∈ interiorDomain ι ∧ (γ t).2 ∈ Set.Ioo (0 : ℝ) 2 ∧
              homotopyFun m A q (γ t).1 v₀ (γ t).2 = 0) ∧
            γ '' Set.Ici 0 ⊆ homotopyCurve A q v₀ ∧
            (deriv γ 0).2 < 0 ∧
            ∑ z : (Fin 4 × ι) ⊕ Unit, (packStateMu (deriv γ 0).1 (deriv γ 0).2 z) ^ 2 = 1)} := by
  refine (isNullSet_not_isRegularValue_homotopyFun m A q).mono ?_
  rintro v₀ ⟨hv₀, hnot⟩
  refine ⟨hv₀, fun hreg ↦ hnot ⟨hreg, ?_⟩⟩
  exact exists_smooth_curve_in_regularHomotopyComponent m A q hv₀ hreg

end PathClassification

end Papers.arxiv_2205_02042
