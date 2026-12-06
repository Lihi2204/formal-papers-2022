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
import Papers.arxiv_2205_02042.ArcLength
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Boundary Positivity, Counterexample, and One-Manifold Path Classification

Formalization of the topological and differential-geometric components of Section 3, Theorem
3.4, Theorem 3.1, and Lemma 2.4 of Dutta, Kumar, Deepmala, and Das
(`arXiv:2205.02042`):

1. **Boundary positivity of convergent homotopy zero sequences**: for `v₀ ∈ interiorDomain ι`,
   any limit point `(v̄, μ̄)` of a sequence in `homotopyZeroSet A q v₀` with `0 < μ̄` has strictly
   positive `x̄`, `w̄`, and `z̄₁` coordinates (`limitPoint_pos_x_w_z1`), and when `μ̄ = 1` also
   strictly positive `z̄₂` coordinates (`limitPoint_mem_interiorDomain_of_one`), ruling out
   `frontierDomain ι × {1}`.
2. **Counterexample to unguarded Case (iii) of Theorem 3.4**: on `ι = Fin 1`,
   `m = 2`, `A = 1` (an `R₀`-tensor), and `q = 0`, an explicit interior initial point `v₀` admits
   a boundary zero `(v̄, 1 / 2) ∈ frontierDomain (Fin 1) × (0, 1)` with `z̄₂ = 0`
   (`exists_frontier_limitPoint_in_Ioo`).
3. **One-manifold classification of the regular homotopy component**: when `0` is a regular value
   of `H_{v₀}` on `interiorDomain ι × (0, 2)`, the connected component `C` of `(v₀, 1)` in the
   zero locus is a connected, Hausdorff, second-countable `1`-dimensional `C^∞` manifold; ruling
   out `Circle` via the non-vanishing of `μ - 1` on `C \ {(v₀, 1)}` and the nontrivial initial
   `μ`-tangent derivative yields `Nonempty (C ≃ₜ ℝ)` and `Nonempty (C ≃ₜ Set.Ioo (0 : ℝ) 1)`.
4. **Global unit-speed arc-length parameterization**: a `C^∞` injective curve `(I, γ)` starting
   at `(v₀, 1)` with `γ '' I` equal to `regularHomotopyComponent`,
   `γ '' (I ∩ Set.Ici 0) = homotopyCurve A q v₀`, unit Euclidean `ℓ²` speed at every `s ∈ I`,
   and initial velocity matching `positivePredictorDirection A q v₀`, holding for
   `TauCeti.IsNullSet`-almost all `v₀ ∈ interiorDomain ι`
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

/-- **Boundary positivity of convergent homotopy zero sequences**: for `v₀ ∈ interiorDomain ι`, if
a sequence `(v^k, μ^k) ∈ homotopyZeroSet A q v₀` converges to `(v̄, μ̄)` with `0 < μ̄`, then
`0 < v̄.1 i`, `0 < v̄.2.1 i`, and `0 < v̄.2.2.1 i` for every `i : ι`. -/
theorem limitPoint_pos_x_w_z1 {m : ℕ} {ι : Type*} [Fintype ι]
    {A : (Fin m → ι) → ℝ} {q : ι → ℝ} {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι)
    {seq : ℕ → StateSpace ι × ℝ}
    (hseq : ∀ k, seq k ∈ homotopyZeroSet A q v₀) {vBar : StateSpace ι} {muBar : ℝ}
    (htend : Tendsto seq atTop (𝓝 (vBar, muBar))) (hmuBar : 0 < muBar) :
    (∀ i, 0 < vBar.1 i) ∧ (∀ i, 0 < vBar.2.1 i) ∧ (∀ i, 0 < vBar.2.2.1 i) := by
  rcases mem_interiorDomain.mp hv₀ with ⟨hx₀, hw₀, hz₁₀, hz₂₀⟩
  rcases tendsto_homotopyZeroSet_eq hseq htend with ⟨hvBar_cl, heq_z₁x, heq_z₂w⟩
  rcases mem_closureDomain.mp hvBar_cl with ⟨hxBar, hwBar, hzBar₁, hzBar₂⟩
  have hmu_le : muBar ≤ 1 :=
    le_of_tendsto (continuous_snd.continuousAt.tendsto.comp htend)
      (Eventually.of_forall fun k ↦ ((mem_homotopyZeroSet A q v₀ (seq k)).mp (hseq k)).2.1.2)
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hpos : 0 < vBar.2.2.1 i * vBar.1 i := by
      rw [heq_z₁x i]; exact mul_pos hmuBar (mul_pos (hz₁₀ i) (hx₀ i))
    exact pos_of_mul_pos_right hpos (hzBar₁ i)
  · have hpos : 0 < (vBar.2.2.2 i + (1 - muBar) * vBar.1 i) * vBar.2.1 i := by
      rw [heq_z₂w i]; exact mul_pos hmuBar (mul_pos (hz₂₀ i) (hw₀ i))
    have hcoeff_nn : 0 ≤ vBar.2.2.2 i + (1 - muBar) * vBar.1 i :=
      add_nonneg (hzBar₂ i) (mul_nonneg (sub_nonneg.mpr hmu_le) (hxBar i))
    exact pos_of_mul_pos_right hpos hcoeff_nn
  · have hpos : 0 < vBar.2.2.1 i * vBar.1 i := by
      rw [heq_z₁x i]; exact mul_pos hmuBar (mul_pos (hz₁₀ i) (hx₀ i))
    exact pos_of_mul_pos_left hpos (hxBar i)

/-- **Boundary positivity of bounded homotopy zero sequences**: for `v₀ ∈ interiorDomain ι`, if
`homotopyZeroSet A q v₀` is bounded and a sequence `(v^k, μ^k) ∈ homotopyZeroSet A q v₀`
converges to `(v̄, μ̄)` with `0 < μ̄`, then `0 < v̄.1 i`, `0 < v̄.2.1 i`, and `0 < v̄.2.2.1 i` for
every `i : ι`. -/
theorem limitPoint_pos_x_w_z1_of_isBounded {m : ℕ} {ι : Type*} [Fintype ι]
    {A : (Fin m → ι) → ℝ} {q : ι → ℝ} {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι)
    (_hbdd : Bornology.IsBounded (homotopyZeroSet A q v₀)) {seq : ℕ → StateSpace ι × ℝ}
    (hseq : ∀ k, seq k ∈ homotopyZeroSet A q v₀) {vBar : StateSpace ι} {muBar : ℝ}
    (htend : Tendsto seq atTop (𝓝 (vBar, muBar))) (hmuBar : 0 < muBar) :
    (∀ i, 0 < vBar.1 i) ∧ (∀ i, 0 < vBar.2.1 i) ∧ (∀ i, 0 < vBar.2.2.1 i) :=
  limitPoint_pos_x_w_z1 hv₀ hseq htend hmuBar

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

/-- **Global arc-length homotopy parameterization with exact initial predictor tangent**:
whenever `v₀ ∈ interiorDomain ι` and `0` is a regular value of `H_{v₀}` on `homotopyOpenDomain ι`,
there exist an open interval `I ⊆ ℝ` containing `0` and a `C^∞` curve `γ : ℝ → StateSpace ι × ℝ`
injective on `I`, starting at `(v₀, 1)` with velocity `positivePredictorDirection A q v₀`,
globally parameterizing `regularHomotopyComponent m A q hv₀` on `I` and `homotopyCurve A q v₀` on
`I ∩ Set.Ici 0`, and having unit Euclidean `ℓ²` speed at every `s ∈ I`. -/
theorem exists_smooth_curve_in_regularHomotopyComponent_with_predictor (m : ℕ) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ) {v₀ : StateSpace ι}
    (hv₀ : v₀ ∈ interiorDomain ι)
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
      (fun p : homotopyOpenDomain ι ↦ homotopyFun m A q p.1.1 v₀ p.1.2) 0) :
    ∃ (I : Set ℝ) (γ : ℝ → StateSpace ι × ℝ),
      IsOpen I ∧
      I.OrdConnected ∧
      (0 : ℝ) ∈ I ∧
      ContDiffOn ℝ ∞ γ I ∧
      γ 0 = (v₀, 1) ∧
      Set.InjOn γ I ∧
      (∀ s ∈ I, (γ s).1 ∈ interiorDomain ι ∧ (γ s).2 ∈ Set.Ioo (0 : ℝ) 2 ∧
        homotopyFun m A q (γ s).1 v₀ (γ s).2 = 0) ∧
      γ '' I = (fun z : RegularHomotopyLevel m A q v₀ ↦ z.1.1) ''
        regularHomotopyComponent m A q hv₀ ∧
      γ '' (I ∩ Set.Ici 0) = homotopyCurve A q v₀ ∧
      deriv γ 0 = unpackStateMu (positivePredictorDirection A q v₀) ∧
      ∀ s ∈ I, ∑ z : (Fin 4 × ι) ⊕ Unit,
        (packStateMu (deriv γ s).1 (deriv γ s).2 z) ^ 2 = 1 := by
  let _ : ChartedSpace (Fin 1 → ℝ) (RegularHomotopyLevel m A q v₀) :=
    TauCeti.regularLevelChartedSpace
      (fun p _ ↦ (contMDiff_homotopyFun_slice m A q v₀ p).of_le (by simp))
      hreg finrank_stateSpace_sub
  have : IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ (RegularHomotopyLevel m A q v₀) :=
    TauCeti.isManifold_regularLevel (m := ∞) (by simp)
      (fun p _ ↦ contMDiff_homotopyFun_slice m A q v₀ p) hreg finrank_stateSpace_sub
  let U_C : TopologicalSpace.Opens (RegularHomotopyLevel m A q v₀) :=
    ⟨regularHomotopyComponent m A q hv₀, isOpen_regularHomotopyComponent m A q hv₀ hreg⟩
  let M := ↥U_C
  let I₁ := 𝓘(ℝ, Fin 1 → ℝ)
  let I_amb := 𝓘(ℝ, StateSpace ι × ℝ)
  let p₀_lvl : RegularHomotopyLevel m A q v₀ := regularHomotopyBasepoint m A q hv₀
  let p₀_M : M := ⟨p₀_lvl, basepoint_mem_regularHomotopyComponent m A q hv₀⟩
  rcases nonempty_homeomorph_real_regularHomotopyComponent m A q hv₀ hreg with ⟨φ₀⟩
  let ι_open : homotopyOpenDomain ι → StateSpace ι × ℝ := Subtype.val
  let ι_lvl : RegularHomotopyLevel m A q v₀ → homotopyOpenDomain ι := Subtype.val
  let ι_U : M → RegularHomotopyLevel m A q v₀ := Subtype.val
  let ι_emb : M → StateSpace ι × ℝ := (ι_open ∘ ι_lvl) ∘ ι_U
  have hsm : Manifold.IsSmoothEmbedding I₁ I_amb ∞ ι_lvl :=
    TauCeti.isSmoothEmbedding_coe_regularLevel (m := ∞) (by simp)
      (fun p _ ↦ contMDiff_homotopyFun_slice m A q v₀ p) hreg finrank_stateSpace_sub
  have hι_lvl_cmd : ContMDiff I₁ I_amb ∞ ι_lvl := hsm.contMDiff
  have hι_open_cmd : ContMDiff I_amb I_amb ∞ ι_open :=
    contMDiff_subtype_val (U := homotopyOpenDomain ι) (n := ∞)
  have hι_U_cmd : ContMDiff I₁ I₁ ∞ ι_U := contMDiff_subtype_val (U := U_C) (n := ∞)
  have hι_emb_cmd : ContMDiff I₁ I_amb ∞ ι_emb :=
    (hι_open_cmd.comp hι_lvl_cmd).comp hι_U_cmd
  have hι_emb_inj : Function.Injective ι_emb := fun _ _ hxy ↦
    Subtype.ext (Subtype.ext (Subtype.ext hxy))
  have hmfderiv_ι_inj : ∀ x : M, Function.Injective (mfderiv I₁ I_amb ι_emb x) := by
    intro x u₁ u₂ hu
    have hcomp_apply : ∀ u, mfderiv I₁ I_amb ι_emb x u =
        mfderiv I₁ I_amb ι_lvl x.1 (mfderiv I₁ I₁ ι_U x u) := fun u ↦ by
      change mfderiv I₁ I_amb (ι_open ∘ (ι_lvl ∘ ι_U)) x u = _
      rw [TauCeti.Manifold.mfderiv_subtype_val_comp_apply (U := homotopyOpenDomain ι)
        (f := ι_lvl ∘ ι_U) u]
      rw [mfderiv_comp x (hι_lvl_cmd.mdifferentiable (by simp) x.1)
        (hι_U_cmd.mdifferentiable (by simp) x)]
      rfl
    rw [hcomp_apply, hcomp_apply] at hu
    exact TauCeti.Manifold.mfderiv_subtype_val_injective x
      (hsm.isImmersion.mfderiv_injective (by simp) x.1 hu)
  let φ_M : M ≃ₜ ℝ := φ₀
  rcases exists_unitSpeed_curve_of_homeomorph_real (M := M) φ_M ι_emb hι_emb_cmd hmfderiv_ι_inj
      p₀_M with
    ⟨I₀, γ_M0, hI₀_open, hI₀_ord, h0_I₀, hγ_M0_cmd, hγ_M0_0, hγ_M0_surj, hγ_M0_inj,
      hγ_range0, hγ_speed0⟩
  let γ₀ : ℝ → StateSpace ι × ℝ := ι_emb ∘ γ_M0
  have hrange_ker : ∀ w ∈ (mfderiv I₁ I_amb ι_emb p₀_M).range,
      fderiv ℝ (fun p : StateSpace ι × ℝ ↦ homotopyFun m A q p.1 v₀ p.2) (v₀, 1) w = 0 := by
    rintro w ⟨ξ, rfl⟩
    have hrange :
        (mfderiv I₁ I_amb ι_lvl p₀_lvl).range =
        (mfderiv I_amb (𝓘(ℝ, StateSpace ι))
          (fun p : homotopyOpenDomain ι ↦ homotopyFun m A q p.1.1 v₀ p.1.2) p₀_lvl.1).ker :=
      TauCeti.range_mfderiv_coe_regularLevel
        (fun p _ ↦ (contMDiff_homotopyFun_slice m A q v₀ p).of_le (by simp))
        hreg finrank_stateSpace_sub p₀_lvl
    have hw_eq : mfderiv I₁ I_amb ι_emb p₀_M ξ =
        mfderiv I₁ I_amb ι_lvl p₀_lvl (mfderiv I₁ I₁ ι_U p₀_M ξ) := by
      change mfderiv I₁ I_amb (ι_open ∘ (ι_lvl ∘ ι_U)) p₀_M ξ = _
      rw [TauCeti.Manifold.mfderiv_subtype_val_comp_apply (U := homotopyOpenDomain ι)
        (f := ι_lvl ∘ ι_U) ξ]
      rw [mfderiv_comp p₀_M (hι_lvl_cmd.mdifferentiable (by simp) p₀_lvl)
        (hι_U_cmd.mdifferentiable (by simp) p₀_M)]
      rfl
    have hw_mem : mfderiv I₁ I_amb ι_emb p₀_M ξ ∈
        (mfderiv I_amb (𝓘(ℝ, StateSpace ι))
          (fun p : homotopyOpenDomain ι ↦ homotopyFun m A q p.1.1 v₀ p.1.2) p₀_lvl.1).ker := by
      rw [← hrange]
      exact ⟨mfderiv I₁ I₁ ι_U p₀_M ξ, hw_eq.symm⟩
    let v_w : TangentSpace I_amb p₀_lvl.1 := mfderiv I₁ I_amb ι_emb p₀_M ξ
    have hw_ker : mfderiv I_amb (𝓘(ℝ, StateSpace ι))
        ((fun p : StateSpace ι × ℝ ↦ homotopyFun m A q p.1 v₀ p.2) ∘ Subtype.val) p₀_lvl.1
        v_w = 0 := hw_mem
    rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply, mfderiv_eq_fderiv] at hw_ker
    exact hw_ker
  let v_tan_vec : StateSpace ι × ℝ :=
    ((fun i ↦ initialTangentVec A q v₀ (0, i), fun i ↦ initialTangentVec A q v₀ (1, i),
      fun i ↦ initialTangentVec A q v₀ (2, i), fun i ↦ initialTangentVec A q v₀ (3, i)),
     (-1 : ℝ))
  have hker_line : ∀ u : StateSpace ι × ℝ,
      fderiv ℝ (fun p : StateSpace ι × ℝ ↦ homotopyFun m A q p.1 v₀ p.2) (v₀, 1) u = 0 →
      u = (-u.2) • v_tan_vec := by
    intro u hu
    let d : StateSpace ι × ℝ := u + u.2 • v_tan_vec
    have hd_mu : d.2 = 0 := by dsimp [d, v_tan_vec]; ring
    have hd_ker : fderiv ℝ (fun p : StateSpace ι × ℝ ↦ homotopyFun m A q p.1 v₀ p.2) (v₀, 1) d =
        0 := by
      dsimp [d]
      rw [map_add, map_smul, hu, fderiv_homotopyFun_slice_initialTangent_eq_zero m A q hv₀,
        smul_zero, add_zero]
    rw [fderiv_homotopyFun_slice_at_one, hd_mu] at hd_ker
    simp only [zero_smul, zero_mul, sub_zero, add_zero] at hd_ker
    rcases mem_interiorDomain.mp hv₀ with ⟨hx₀, hw₀_int, _, _⟩
    have hd1 : (u + u.2 • v_tan_vec).1.1 = 0 := congrArg Prod.fst hd_ker
    have hd21 : (u + u.2 • v_tan_vec).1.2.1 = 0 := congrArg (fun p ↦ p.2.2.2) hd_ker
    have hd221 : (u + u.2 • v_tan_vec).1.2.2.1 = 0 := funext fun i ↦ by
      have hi : v₀.2.2.1 i * (u + u.2 • v_tan_vec).1.1 i +
          v₀.1 i * (u + u.2 • v_tan_vec).1.2.2.1 i = 0 :=
        congrFun (congrArg (fun p ↦ p.2.1) hd_ker) i
      rw [hd1, Pi.zero_apply, mul_zero, zero_add] at hi
      exact (mul_eq_zero.mp hi).resolve_left (hx₀ i).ne'
    have hd222 : (u + u.2 • v_tan_vec).1.2.2.2 = 0 := funext fun i ↦ by
      have hi : v₀.2.2.2 i * (u + u.2 • v_tan_vec).1.2.1 i +
          v₀.2.1 i * (u + u.2 • v_tan_vec).1.2.2.2 i = 0 :=
        congrFun (congrArg (fun p ↦ p.2.2.1) hd_ker) i
      rw [hd21, Pi.zero_apply, mul_zero, zero_add] at hi
      exact (mul_eq_zero.mp hi).resolve_left (hw₀_int i).ne'
    have hd0 : d = 0 := by
      ext i
      · exact congrFun hd1 i
      · exact congrFun hd21 i
      · exact congrFun hd221 i
      · exact congrFun hd222 i
      · exact hd_mu
    dsimp [d] at hd0
    exact eq_neg_of_add_eq_zero_left hd0 |>.trans (by rw [neg_smul])
  have hderiv0_ker :
      fderiv ℝ (fun p : StateSpace ι × ℝ ↦ homotopyFun m A q p.1 v₀ p.2) (v₀, 1)
        (deriv γ₀ 0) = 0 := by
    have hr := hγ_range0 0 h0_I₀
    rw [hγ_M0_0] at hr
    exact hrange_ker (deriv γ₀ 0) hr
  have hderiv0_ne : deriv γ₀ 0 ≠ 0 := by
    intro h0
    have hs := hγ_speed0 0 h0_I₀
    change ∑ z : (Fin 4 × ι) ⊕ Unit, (packStateMu (deriv γ₀ 0).1 (deriv γ₀ 0).2 z) ^ 2 = 1 at hs
    rw [h0] at hs
    have hpack0 : ∀ z, packStateMu (0 : StateSpace ι) (0 : ℝ) z = 0 := fun z ↦ by
      rcases z with ⟨a, i⟩ | ⟨⟩
      · simp only [packStateMu_inl]; fin_cases a <;> rfl
      · simp only [packStateMu_inr]
    simp [hpack0] at hs
  have hderiv0_mu_ne : (deriv γ₀ 0).2 ≠ 0 := fun h ↦ by
    have h0 := hker_line (deriv γ₀ 0) hderiv0_ker
    rw [h, neg_zero, zero_smul] at h0
    exact hderiv0_ne h0
  have hex_oriented : ∃ (I : Set ℝ) (γ_M : ℝ → M),
      IsOpen I ∧
      I.OrdConnected ∧
      (0 : ℝ) ∈ I ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I₁ ∞ γ_M I ∧
      γ_M 0 = p₀_M ∧
      γ_M '' I = Set.univ ∧
      Set.InjOn γ_M I ∧
      (deriv (ι_emb ∘ γ_M) 0).2 < 0 ∧
      fderiv ℝ (fun p : StateSpace ι × ℝ ↦ homotopyFun m A q p.1 v₀ p.2) (v₀, 1)
        (deriv (ι_emb ∘ γ_M) 0) = 0 ∧
      ∀ s ∈ I, ∑ z : (Fin 4 × ι) ⊕ Unit,
        (packStateMu (deriv (ι_emb ∘ γ_M) s).1 (deriv (ι_emb ∘ γ_M) s).2 z) ^ 2 = 1 := by
    by_cases hneg : (deriv γ₀ 0).2 < 0
    · exact ⟨I₀, γ_M0, hI₀_open, hI₀_ord, h0_I₀, hγ_M0_cmd, hγ_M0_0, hγ_M0_surj,
        hγ_M0_inj, hneg, hderiv0_ker, hγ_speed0⟩
    · have hpos : 0 < (deriv γ₀ 0).2 := lt_of_le_of_ne (not_lt.mp hneg) hderiv0_mu_ne.symm
      have hγ₀_cdOn : ContDiffOn ℝ ∞ γ₀ I₀ :=
        contMDiffOn_iff_contDiffOn.mp (hι_emb_cmd.comp_contMDiffOn hγ_M0_cmd)
      have hderiv_neg : ∀ s ∈ Neg.neg ⁻¹' I₀,
          deriv (fun t ↦ γ₀ (-t)) s = -deriv γ₀ (-s) := fun s hs ↦ by
        have hdiff : DifferentiableAt ℝ γ₀ (-s) :=
          (hγ₀_cdOn.differentiableOn (by simp) (-s) hs).differentiableAt
            (hI₀_open.mem_nhds hs)
        have hcomp_d : HasDerivAt (fun t ↦ γ₀ (-t))
            ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv γ₀ (-s))) (-1)) s :=
          hdiff.hasDerivAt.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_neg s)
        simpa using hcomp_d.deriv
      refine ⟨Neg.neg ⁻¹' I₀, fun s ↦ γ_M0 (-s), hI₀_open.preimage continuous_neg, ?_,
        by simpa using h0_I₀,
        hγ_M0_cmd.comp contDiff_neg.contMDiff.contMDiffOn (fun _ hs ↦ hs),
        by simpa using hγ_M0_0, ?_, fun a ha b hb h ↦ neg_inj.mp (hγ_M0_inj ha hb h), ?_, ?_, ?_⟩
      · exact ⟨fun a ha b hb x hx ↦ hI₀_ord.out hb ha ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩⟩
      · ext x
        simp only [Set.mem_image, Set.mem_preimage, Set.mem_univ, iff_true]
        have hx : x ∈ γ_M0 '' I₀ := hγ_M0_surj.symm ▸ Set.mem_univ x
        rcases hx with ⟨s, hs, rfl⟩
        exact ⟨-s, by simpa using hs, by simp⟩
      · change (deriv (fun s ↦ γ₀ (-s)) 0).2 < 0
        rw [hderiv_neg 0 (by simpa using h0_I₀), neg_zero]
        exact neg_neg_of_pos hpos
      · change fderiv ℝ _ (v₀, 1) (deriv (fun s ↦ γ₀ (-s)) 0) = 0
        rw [hderiv_neg 0 (by simpa using h0_I₀), neg_zero, map_neg, hderiv0_ker, neg_zero]
      · intro s hs
        change ∑ z : (Fin 4 × ι) ⊕ Unit,
          (packStateMu (deriv (fun t ↦ γ₀ (-t)) s).1 (deriv (fun t ↦ γ₀ (-t)) s).2 z) ^ 2 = 1
        rw [hderiv_neg s hs]
        have hsq : ∀ z, (packStateMu (-deriv γ₀ (-s)).1 (-deriv γ₀ (-s)).2 z) ^ 2 =
            (packStateMu (deriv γ₀ (-s)).1 (deriv γ₀ (-s)).2 z) ^ 2 := fun z ↦ by
          rcases z with ⟨a, i⟩ | ⟨⟩
          · simp only [packStateMu_inl]; fin_cases a <;> dsimp <;> ring
          · simp only [packStateMu_inr]; dsimp; ring
        simp_rw [hsq]
        exact hγ_speed0 (-s) hs
  rcases hex_oriented with
    ⟨I, γ_M, hI_open, hI_ord, h0_mem_I, hγ_M_cmdOn, hγ_M_0, hγ_M_surj, hγ_M_inj,
      hmu0_neg, hderiv_ker0, hγ_speed⟩
  let γ : ℝ → StateSpace ι × ℝ := ι_emb ∘ γ_M
  have hγ_cdOn : ContDiffOn ℝ ∞ γ I :=
    contMDiffOn_iff_contDiffOn.mp (hι_emb_cmd.comp_contMDiffOn hγ_M_cmdOn)
  have hγ0 : γ 0 = (v₀, 1) := by dsimp [γ]; rw [hγ_M_0]; rfl
  have hγ_inj : Set.InjOn γ I := fun a ha b hb h ↦ hγ_M_inj ha hb (hι_emb_inj h)
  have hγ_mem : ∀ s ∈ I, (γ s).1 ∈ interiorDomain ι ∧ (γ s).2 ∈ Set.Ioo (0 : ℝ) 2 ∧
      homotopyFun m A q (γ s).1 v₀ (γ s).2 = 0 := fun s _ ↦
    ⟨(γ_M s).1.1.2.1, (γ_M s).1.1.2.2, (γ_M s).1.2⟩
  have hγ_img_comp : γ '' I = (fun z : RegularHomotopyLevel m A q v₀ ↦ z.1.1) ''
      regularHomotopyComponent m A q hv₀ := by
    ext p
    simp only [Set.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨(γ_M s).1, (γ_M s).2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have hx_univ : (⟨z, hz⟩ : M) ∈ γ_M '' I := hγ_M_surj ▸ Set.mem_univ _
      rcases hx_univ with ⟨s, hs, hs_eq⟩
      exact ⟨s, hs, congrArg ι_emb hs_eq⟩
  have hγ_deriv0 : deriv γ 0 = unpackStateMu (positivePredictorDirection A q v₀) := by
    let w := deriv γ 0
    have hw_line : w = (-w.2) • v_tan_vec := hker_line w hderiv_ker0
    have hw_sq : ∑ z : (Fin 4 × ι) ⊕ Unit, (packStateMu w.1 w.2 z) ^ 2 = 1 :=
      hγ_speed 0 h0_mem_I
    have hvtan_sq :
        (∑ z : (Fin 4 × ι) ⊕ Unit, (packStateMu v_tan_vec.1 v_tan_vec.2 z) ^ 2) =
          (initialPredictorNorm A q v₀) ^ 2 := by
      rw [sq_initialPredictorNorm, Fintype.sum_sum_type, Finset.univ_unique (α := Unit),
        Finset.sum_singleton, add_comm]
      congr 1
      · rw [packStateMu_inr]; dsimp [v_tan_vec]; norm_num
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [packStateMu_inl]
        rcases k with ⟨a, i⟩
        fin_cases a <;> rfl
    have hw_mul_sq : (-w.2) ^ 2 * (initialPredictorNorm A q v₀) ^ 2 = 1 := by
      rw [← hvtan_sq, Finset.mul_sum, ← hw_sq]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hcoord : packStateMu w.1 w.2 z = (-w.2) * packStateMu v_tan_vec.1 v_tan_vec.2 z := by
        have := congrArg (fun u : StateSpace ι × ℝ ↦ packStateMu u.1 u.2 z) hw_line
        rcases z with ⟨a, i⟩ | ⟨⟩
        · simp only [packStateMu_inl] at this ⊢
          fin_cases a <;> exact this
        · simp only [packStateMu_inr] at this ⊢
          exact this
      rw [hcoord, mul_pow]
    have hw_neg_pos : 0 < -w.2 := neg_pos.mpr hmu0_neg
    have hnorm_pos : 0 < initialPredictorNorm A q v₀ := initialPredictorNorm_pos A q v₀
    have hprod_sq : ((-w.2) * initialPredictorNorm A q v₀) ^ 2 = 1 ^ 2 := by
      rw [mul_pow, one_pow]; exact hw_mul_sq
    have hprod_eq : (-w.2) * initialPredictorNorm A q v₀ = 1 :=
      (sq_eq_sq₀ (mul_pos hw_neg_pos hnorm_pos).le zero_le_one).mp hprod_sq
    have hcoeff : -w.2 = (initialPredictorNorm A q v₀)⁻¹ :=
      eq_inv_of_mul_eq_one_left hprod_eq
    have hpack_w : packStateMu w.1 w.2 = positivePredictorDirection A q v₀ := by
      ext z
      rw [hw_line, hcoeff]
      rcases z with ⟨a, i⟩ | ⟨⟩
      · rw [packStateMu_inl, positivePredictorDirection_inl]
        fin_cases a <;> rfl
      · rw [packStateMu_inr, positivePredictorDirection_inr]
        dsimp [v_tan_vec]; ring
    exact (unpackStateMu_packStateMu w.1 w.2).symm.trans (congrArg unpackStateMu hpack_w)
  have hμ_gt0_lt1 : ∀ s ∈ I, 0 < s → (γ s).2 < 1 := by
    have hderiv_mu0 : HasDerivAt (fun t ↦ (γ t).2) (deriv γ 0).2 0 := by
      have hdiff0 : DifferentiableAt ℝ γ 0 :=
        (hγ_cdOn.differentiableOn (by simp) 0 h0_mem_I).differentiableAt (hI_open.mem_nhds h0_mem_I)
      exact (ContinuousLinearMap.snd ℝ (StateSpace ι) ℝ).hasFDerivAt.comp_hasDerivAt 0
        hdiff0.hasDerivAt
    have hmu0_neg' : (deriv γ 0).2 < 0 := hmu0_neg
    have hev_lt : ∀ᶠ t in 𝓝[>] (0 : ℝ), (γ t).2 < 1 := by
      have hslope := hderiv_mu0.tendsto_slope_zero.eventually (gt_mem_nhds hmu0_neg')
      have hgt := nhdsGT_le_nhdsNE (0 : ℝ) hslope
      filter_upwards [hgt, self_mem_nhdsWithin] with t ht ht_pos
      have ht_pos' : 0 < t := ht_pos
      rw [zero_add, smul_eq_mul, hγ0] at ht
      have hdiff_neg : (γ t).2 - 1 < 0 := neg_of_mul_neg_right ht (inv_nonneg.mpr ht_pos'.le)
      linarith
    obtain ⟨s₁, ⟨hs₁_lt, hs₁_mem⟩, hs₁_pos⟩ : ∃ s₁, ((γ s₁).2 < 1 ∧ s₁ ∈ I) ∧ 0 < s₁ :=
      ((hev_lt.and (nhdsWithin_le_nhds (hI_open.mem_nhds h0_mem_I))).and
        self_mem_nhdsWithin).exists
    intro s hs hs_pos
    by_contra hge
    push Not at hge
    have hex1 : ∃ t ∈ I, 0 < t ∧ (γ t).2 = 1 := by
      rcases le_total s₁ s with hle | hle
      · obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc hle
          (continuous_snd.continuousOn.comp (hγ_cdOn.continuousOn.mono (hI_ord.out hs₁_mem hs))
            (fun _ _ ↦ mem_univ _)) ⟨hs₁_lt.le, hge⟩
        exact ⟨t, hI_ord.out hs₁_mem hs ht_mem, hs₁_pos.trans_le ht_mem.1, ht_eq⟩
      · obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc' hle
          (continuous_snd.continuousOn.comp (hγ_cdOn.continuousOn.mono (hI_ord.out hs hs₁_mem))
            (fun _ _ ↦ mem_univ _)) ⟨hs₁_lt.le, hge⟩
        exact ⟨t, hI_ord.out hs hs₁_mem ht_mem, hs_pos.trans_le ht_mem.1, ht_eq⟩
    rcases hex1 with ⟨t, htI, ht_pos, ht_eq⟩
    have hv_eq : (γ t).1 = v₀ :=
      (homotopyFun_one_eq_zero_iff m A q hv₀ (γ t).1).mp (ht_eq ▸ (hγ_mem t htI).2.2)
    have hpt_eq : γ t = γ 0 := by rw [hγ0]; exact Prod.ext hv_eq ht_eq
    exact ht_pos.ne' (hγ_inj htI h0_mem_I hpt_eq)
  have hμ_lt0_gt1 : ∀ s ∈ I, s < 0 → 1 < (γ s).2 := by
    obtain ⟨z_gt, hz_gtC, hz_gt⟩ :=
      (exists_mu_lt_one_and_gt_one_in_regularHomotopyComponent m A q hv₀ hreg).2
    have hz_img : z_gt.1.1 ∈ γ '' I := by
      rw [hγ_img_comp]
      exact ⟨z_gt, hz_gtC, rfl⟩
    rcases hz_img with ⟨s₂, hs₂_mem, hs₂_eq⟩
    have hs₂_mu : 1 < (γ s₂).2 := hs₂_eq ▸ hz_gt
    have hs₂_neg : s₂ < 0 := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hpos
      · rw [hγ0] at hs₂_mu; linarith
      · linarith [hμ_gt0_lt1 s₂ hs₂_mem hpos]
    intro s hs hs_neg
    by_contra hle
    push Not at hle
    have hex1 : ∃ t ∈ I, t < 0 ∧ (γ t).2 = 1 := by
      rcases le_total s s₂ with hle' | hle'
      · obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc hle'
          (continuous_snd.continuousOn.comp (hγ_cdOn.continuousOn.mono (hI_ord.out hs hs₂_mem))
            (fun _ _ ↦ mem_univ _)) ⟨hle, hs₂_mu.le⟩
        exact ⟨t, hI_ord.out hs hs₂_mem ht_mem, ht_mem.2.trans_lt hs₂_neg, ht_eq⟩
      · obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc' hle'
          (continuous_snd.continuousOn.comp (hγ_cdOn.continuousOn.mono (hI_ord.out hs₂_mem hs))
            (fun _ _ ↦ mem_univ _)) ⟨hle, hs₂_mu.le⟩
        exact ⟨t, hI_ord.out hs₂_mem hs ht_mem, ht_mem.2.trans_lt hs_neg, ht_eq⟩
    rcases hex1 with ⟨t, htI, ht_neg, ht_eq⟩
    have hv_eq : (γ t).1 = v₀ :=
      (homotopyFun_one_eq_zero_iff m A q hv₀ (γ t).1).mp (ht_eq ▸ (hγ_mem t htI).2.2)
    have hpt_eq : γ t = γ 0 := by rw [hγ0]; exact Prod.ext hv_eq ht_eq
    exact ht_neg.ne (hγ_inj htI h0_mem_I hpt_eq)
  have hγ_curve : γ '' (I ∩ Set.Ici 0) = homotopyCurve A q v₀ := by
    apply Set.Subset.antisymm
    · have hsub_zero : γ '' (I ∩ Set.Ici 0) ⊆ homotopyZeroSet A q v₀ := by
        rintro _ ⟨s, ⟨hsI, hs0⟩, rfl⟩
        rw [mem_homotopyZeroSet]
        have hmem := hγ_mem s hsI
        have hle1 : (γ s).2 ≤ 1 := by
          rcases eq_or_lt_of_le hs0 with rfl | hpos
          · rw [hγ0]
          · exact (hμ_gt0_lt1 s hsI hpos).le
        exact ⟨hmem.1, ⟨hmem.2.1.1, hle1⟩, hmem.2.2⟩
      have hconn_dom : IsConnected (I ∩ Set.Ici 0) :=
        ⟨⟨0, h0_mem_I, le_rfl⟩, (hI_ord.inter Set.ordConnected_Ici).isPreconnected⟩
      have hconn_img : IsConnected (γ '' (I ∩ Set.Ici 0)) :=
        hconn_dom.image γ (hγ_cdOn.continuousOn.mono Set.inter_subset_left)
      exact hconn_img.isPreconnected.subset_connectedComponentIn
        ⟨0, ⟨h0_mem_I, le_rfl⟩, hγ0⟩ hsub_zero
    · intro p hp
      have hp0 := (mem_homotopyZeroSet A q v₀ p).mp
        (homotopyCurve_subset_homotopyZeroSet A q v₀ hp)
      have hsub_lvl : (fun z : RegularHomotopyLevel m A q v₀ ↦ z.1.1) ''
          regularHomotopyComponent m A q hv₀ ⊇ homotopyCurve A q v₀ := by
        intro q_pt hq
        have hq0 := (mem_homotopyZeroSet A q v₀ q_pt).mp
          (homotopyCurve_subset_homotopyZeroSet A q v₀ hq)
        let q_lvl : RegularHomotopyLevel m A q v₀ :=
          ⟨⟨q_pt, hq0.1, hq0.2.1.1, by linarith [hq0.2.1.2]⟩, hq0.2.2⟩
        refine ⟨q_lvl, ?_, rfl⟩
        have hconn_curve : IsConnected (homotopyCurve A q v₀) :=
          isConnected_homotopyCurve A q hv₀
        let incl : RegularHomotopyLevel m A q v₀ → StateSpace ι × ℝ := fun z ↦ z.1.1
        let S_lvl : Set (RegularHomotopyLevel m A q v₀) :=
          incl ⁻¹' homotopyCurve A q v₀
        let lift_lvl : homotopyCurve A q v₀ → RegularHomotopyLevel m A q v₀ := fun ⟨x, hx⟩ ↦
          let hx0 := (mem_homotopyZeroSet A q v₀ x).mp
            (homotopyCurve_subset_homotopyZeroSet A q v₀ hx)
          ⟨⟨x, hx0.1, hx0.2.1.1, by linarith [hx0.2.1.2]⟩, hx0.2.2⟩
        have hS_cont : Continuous lift_lvl :=
          (continuous_subtype_val.subtype_mk _).subtype_mk _
        have hS_range : Set.range lift_lvl = S_lvl := by
          ext z
          simp only [Set.mem_range, S_lvl, Set.mem_preimage]
          constructor
          · rintro ⟨⟨x, hx⟩, rfl⟩; exact hx
          · intro hz; exact ⟨⟨incl z, hz⟩, Subtype.ext (Subtype.ext rfl)⟩
        have hS_conn : IsPreconnected S_lvl := by
          rw [← hS_range]
          have : ConnectedSpace (homotopyCurve A q v₀) :=
            isConnected_iff_connectedSpace.mp hconn_curve
          exact isPreconnected_range hS_cont
        exact hS_conn.subset_connectedComponent
          (show p₀_lvl ∈ S_lvl from self_one_mem_homotopyCurve A q hv₀) hq
      have hp_img : p ∈ γ '' I := hγ_img_comp ▸ hsub_lvl hp
      rcases hp_img with ⟨s, hsI, rfl⟩
      refine ⟨s, ⟨hsI, ?_⟩, rfl⟩
      by_contra hs_neg
      exact absurd (hμ_lt0_gt1 s hsI (not_le.mp hs_neg)) (not_lt_of_ge hp0.2.1.2)
  exact ⟨I, γ, hI_open, hI_ord, h0_mem_I, hγ_cdOn, hγ0, hγ_inj, hγ_mem,
    hγ_img_comp, hγ_curve, hγ_deriv0, hγ_speed⟩

/-- **Global arc-length homotopy curve**: whenever `v₀ ∈ interiorDomain ι` and `0` is a regular
value of `H_{v₀}` on `homotopyOpenDomain ι`, there exist an open interval `I ⊆ ℝ` containing `0`
and a `C^∞` curve `γ : ℝ → StateSpace ι × ℝ` injective on `I`, starting at `(v₀, 1)` inside
`homotopyOpenDomain ι ∩ H_{v₀}⁻¹(0)`, mapping `I ∩ Set.Ici 0` onto `homotopyCurve A q v₀`, with
`(deriv γ 0).2 < 0` and unit Euclidean `ℓ²` speed at every `s ∈ I`. -/
theorem exists_smooth_curve_in_regularHomotopyComponent (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι)
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
      (fun p : homotopyOpenDomain ι ↦ homotopyFun m A q p.1.1 v₀ p.1.2) 0) :
    ∃ (I : Set ℝ) (γ : ℝ → StateSpace ι × ℝ),
      IsOpen I ∧
      I.OrdConnected ∧
      (0 : ℝ) ∈ I ∧
      ContDiffOn ℝ ∞ γ I ∧
      γ 0 = (v₀, 1) ∧
      Set.InjOn γ I ∧
      (∀ s ∈ I, (γ s).1 ∈ interiorDomain ι ∧ (γ s).2 ∈ Set.Ioo (0 : ℝ) 2 ∧
        homotopyFun m A q (γ s).1 v₀ (γ s).2 = 0) ∧
      γ '' (I ∩ Set.Ici 0) = homotopyCurve A q v₀ ∧
      (deriv γ 0).2 < 0 ∧
      ∀ s ∈ I, ∑ z : (Fin 4 × ι) ⊕ Unit,
        (packStateMu (deriv γ s).1 (deriv γ s).2 z) ^ 2 = 1 := by
  classical
  rcases exists_smooth_curve_in_regularHomotopyComponent_with_predictor m A q hv₀ hreg with
    ⟨I, γ, hIo, hIord, h0I, hcd, h0, hinj, hmem, _, hcurve, hderiv, hspeed⟩
  refine ⟨I, γ, hIo, hIord, h0I, hcd, h0, hinj, hmem, hcurve, ?_, hspeed⟩
  have h2 : (deriv γ 0).2 = positivePredictorDirection A q v₀ (Sum.inr ()) := by
    calc (deriv γ 0).2
        = packStateMu (deriv γ 0).1 (deriv γ 0).2 (Sum.inr ()) :=
            (packStateMu_inr _ _ ()).symm
      _ = positivePredictorDirection A q v₀ (Sum.inr ()) := by
          rw [hderiv, packStateMu_unpackStateMu]
  rw [h2]
  exact positivePredictorDirection_inr_neg A q v₀

/-- **Theorem 3.1**: for `TauCeti.IsNullSet`-almost all initial points
`v₀ ∈ interiorDomain ι`, `0` is a regular value of `H_{v₀}` on `homotopyOpenDomain ι` and
`homotopyCurve A q v₀` admits a global `C^∞` arc-length parameterization starting at `(v₀, 1)`
with `(deriv γ 0).2 < 0` and unit `ℓ²` speed everywhere on `I`. -/
theorem ae_isRegularValue_and_smooth_homotopyCurve (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) :
    TauCeti.IsNullSet 𝓘(ℝ, StateSpace ι)
      {v₀ : StateSpace ι | v₀ ∈ interiorDomain ι ∧
        ¬ (TauCeti.IsRegularValue 𝓘(ℝ, StateSpace ι × ℝ) 𝓘(ℝ, StateSpace ι)
            (fun p : homotopyOpenDomain ι ↦ homotopyFun m A q p.1.1 v₀ p.1.2) 0 ∧
          ∃ (I : Set ℝ) (γ : ℝ → StateSpace ι × ℝ),
            IsOpen I ∧
            I.OrdConnected ∧
            (0 : ℝ) ∈ I ∧
            ContDiffOn ℝ ∞ γ I ∧
            γ 0 = (v₀, 1) ∧
            Set.InjOn γ I ∧
            (∀ s ∈ I, (γ s).1 ∈ interiorDomain ι ∧ (γ s).2 ∈ Set.Ioo (0 : ℝ) 2 ∧
              homotopyFun m A q (γ s).1 v₀ (γ s).2 = 0) ∧
            γ '' (I ∩ Set.Ici 0) = homotopyCurve A q v₀ ∧
            (deriv γ 0).2 < 0 ∧
            ∀ s ∈ I, ∑ z : (Fin 4 × ι) ⊕ Unit,
              (packStateMu (deriv γ s).1 (deriv γ s).2 z) ^ 2 = 1)} := by
  refine (isNullSet_not_isRegularValue_homotopyFun m A q).mono ?_
  rintro v₀ ⟨hv₀, hnot⟩
  refine ⟨hv₀, fun hreg ↦ hnot ⟨hreg, ?_⟩⟩
  exact exists_smooth_curve_in_regularHomotopyComponent m A q hv₀ hreg

end PathClassification

end Papers.arxiv_2205_02042
