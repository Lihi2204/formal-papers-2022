module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Sankar, "Homotopy and the Homomorphism
   Threshold of Odd Cycles", arXiv:2206.07525v1, https://arxiv.org/abs/2206.07525.
   Copyright © 2022 Maya Sankar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Geometry.Sphere.Cap
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2206_07525.BorsukGraph
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Geometry.Sphere.Slerp
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Spherical Cap Measure and Quantitative Noninjectivity on Borsuk Approximations

Formalization under standard Lean axioms of Maya Sankar, *Homotopy and the Homomorphism
Threshold of Odd Cycles* (`arXiv:2206.07525v1`), §5 (lines 771–804): monotonicity of
`δ`-approximations (`IsBorsukApproxSet.mono_delta`), spherical geodesic balls and normalized
spherical cap measure (`sphericalAngleBall`, `capMeasure`), rotational invariance and positivity
of cap measure (`measureReal_sphericalAngleBall_eq_capMeasure`, `capMeasure_pos`,
`tendsto_capMeasure_zero`, `exists_capMeasure_lt`), and quantitative noninjectivity on some odd
cycle `C_{2r+3}` (`exists_delta_isBorsukApprox_not_injOn_cycle`, `\label{prop:approx-noninj}`).

## Source correspondence

* `main.tex`, Section 5 (lines 729–730, 771–813):
  * Spherical geodesic balls and cap measure $\mu(n, \varepsilon)$: `sphericalAngleBall`,
    `capMeasure`, `measureReal_sphericalAngleBall_eq_capMeasure`, `capMeasure_pos`,
    `tendsto_capMeasure_zero`, `exists_capMeasure_lt`.
  * Proposition 5.5 (`\label{prop:approx-noninj}`, lines 771–813):
    `exists_delta_isBorsukApprox_not_injOn_cycle`,
    `exists_delta_isBorsukApprox_not_injOn_cycle_of_fintype`.
-/

public section

namespace Papers.arxiv_2206_07525

open SimpleGraph
open scoped RealInnerProductSpace Topology

noncomputable section
/-! ### 1. Monotonicity and Spherical Cap Measure API -/
/-- A `δ'`-approximation to `BG(n, ε)` is also a `δ`-approximation whenever `δ' ≤ δ < ε`. -/
lemma IsBorsukApproxSet.mono_delta {n : ℕ} {δ' δ ε : ℝ} {V : Set (Sphere n)}
    (h : IsBorsukApproxSet n δ' ε V) (hδ : δ' ≤ δ) (hδε : δ < ε) : IsBorsukApproxSet n δ ε V :=
  (isBorsukApproxSet_def n δ ε V).2 ⟨h.one_le, h.delta_pos.trans_le hδ, hδε, h.finite,
    fun _ hv ↦ h.neg_mem hv, fun x ↦ let ⟨v, hv, hlt⟩ := h.exists_close x; ⟨v, hv, hlt.trans_le hδ⟩⟩

/-- The open geodesic ball of angular radius `θ` centered at `x` on `Sphere n`. -/
def sphericalAngleBall (n : ℕ) (x : Sphere n) (θ : ℝ) : Set (Sphere n) := {y | sphereAngle y x < θ}
lemma sphericalAngleBall_def (n : ℕ) (x : Sphere n) (θ : ℝ) :
    sphericalAngleBall n x θ = {y | sphereAngle y x < θ} := by rfl
@[simp] lemma mem_sphericalAngleBall {n : ℕ} {x y : Sphere n} {θ : ℝ} :
    y ∈ sphericalAngleBall n x θ ↔ sphereAngle y x < θ := Iff.rfl
lemma self_mem_sphericalAngleBall {n : ℕ} (x : Sphere n) {θ : ℝ} (hθ : 0 < θ) :
    x ∈ sphericalAngleBall n x θ := by simpa [mem_sphericalAngleBall] using hθ
lemma sphericalAngleBall_mono {n : ℕ} (x : Sphere n) {θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂) :
    sphericalAngleBall n x θ₁ ⊆ sphericalAngleBall n x θ₂ := fun _ hy ↦ lt_of_lt_of_le hy h
/-- Every open spherical angle ball `sphericalAngleBall n x θ` is open in `Sphere n`. -/
theorem isOpen_sphericalAngleBall (n : ℕ) (x : Sphere n) (θ : ℝ) :
  IsOpen (sphericalAngleBall n x θ) :=
  isOpen_lt (continuous_sphereAngle.comp (continuous_id.prodMk continuous_const)) continuous_const
/-- For `0 ≤ θ ≤ π`, `sphericalAngleBall n x θ` equals `Metric.openSphericalCap x (cos θ)`. -/
theorem sphericalAngleBall_eq_openSphericalCap {n : ℕ} (x : Sphere n) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    sphericalAngleBall n x θ =
      Metric.openSphericalCap (x : EuclideanSpace ℝ (Fin (n + 1))) (Real.cos θ) := by
  ext y; rw [mem_sphericalAngleBall, Metric.mem_openSphericalCap, ← cos_sphereAngle y x]
  have hyIcc : sphereAngle y x ∈ Set.Icc 0 Real.pi :=
    ⟨sphereAngle_nonneg y x, sphereAngle_le_pi y x⟩
  have hθIcc : θ ∈ Set.Icc 0 Real.pi := ⟨hθ0, hθpi⟩
  refine ⟨fun hlt ↦ Real.strictAntiOn_cos hyIcc hθIcc hlt, fun hlt ↦ ?_⟩
  by_contra! hle; exact not_lt_of_ge (Real.strictAntiOn_cos.antitoneOn hθIcc hyIcc hle) hlt

/-- Normalized surface measure of a spherical cap of angular radius `θ` on `Sphere n`. -/
def capMeasure (n : ℕ) (θ : ℝ) : ℝ :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))).real
    (sphericalAngleBall n (sphereBasePoint n) θ)
lemma capMeasure_def (n : ℕ) (θ : ℝ) :
    capMeasure n θ = (TauCeti.Probability.uniformSphereMeasure
      (EuclideanSpace ℝ (Fin (n + 1)))).real (sphericalAngleBall n (sphereBasePoint n) θ) := by rfl
lemma capMeasure_nonneg (n : ℕ) (θ : ℝ) : 0 ≤ capMeasure n θ := MeasureTheory.measureReal_nonneg
lemma capMeasure_mono (n : ℕ) {θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂) : capMeasure n θ₁ ≤ capMeasure n θ₂ :=
  MeasureTheory.measureReal_mono (sphericalAngleBall_mono (sphereBasePoint n) h)
    (MeasureTheory.measure_ne_top _ _)

/-- Rotational invariance of spherical cap measure on `Sphere n` for `1 ≤ n`. -/
theorem measureReal_sphericalAngleBall_eq_capMeasure {n : ℕ} (hn : 1 ≤ n) (x : Sphere n) (θ : ℝ) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))).real
      (sphericalAngleBall n x θ) = capMeasure n θ := by
  rw [capMeasure_def]; rcases le_or_gt θ 0 with hθ0 | hθ0
  · have hE (z : Sphere n) : sphericalAngleBall n z θ = ∅ := by
      ext y; simp [mem_sphericalAngleBall, hθ0.trans (sphereAngle_nonneg y z)]
    rw [hE x, hE (sphereBasePoint n)]
  · rcases le_or_gt θ Real.pi with hθpi | hθpi
    · let E := EuclideanSpace ℝ (Fin (n + 1)); let μ := TauCeti.Probability.uniformSphereMeasure E
      have hdim : 2 ≤ Module.finrank ℝ E := by simp [E]; omega
      have hball (z : Sphere n) : sphericalAngleBall n z θ =
          (fun u : Sphere n ↦ ⟪(z : E), (u : E)⟫) ⁻¹' Set.Ioi (Real.cos θ) := by
        rw [sphericalAngleBall_eq_openSphericalCap z hθ0.le hθpi]
        ext u; simp [Metric.mem_openSphericalCap, real_inner_comm]
      have hmap (z : Sphere n) : μ (sphericalAngleBall n z θ) =
          (ProbabilityTheory.betaMeasure (((Module.finrank ℝ E : ℝ) - 1) / 2)
            (((Module.finrank ℝ E : ℝ) - 1) / 2)).map (fun y ↦ -1 + 2 * y)
            (Set.Ioi (Real.cos θ)) := by
        rw [hball z, ← MeasureTheory.Measure.map_apply (by fun_prop) measurableSet_Ioi,
          TauCeti.Probability.map_inner_uniformSphereMeasure hdim (z : E), norm_eq_of_mem_sphere z]
        simp only [one_mul]
      simp only [MeasureTheory.Measure.real]; rw [hmap x, hmap (sphereBasePoint n)]
    · have hU (z : Sphere n) : sphericalAngleBall n z θ = Set.univ := by
        ext y; simp [mem_sphericalAngleBall, (sphereAngle_le_pi y z).trans_lt hθpi]
      rw [hU x, hU (sphereBasePoint n)]
/-- For `0 < θ`, `capMeasure n θ > 0`. -/
theorem capMeasure_pos (n : ℕ) {θ : ℝ} (hθ : 0 < θ) : 0 < capMeasure n θ := by
  let E := EuclideanSpace ℝ (Fin (n + 1)); let μ := TauCeti.Probability.uniformSphereMeasure E
  have _ : Nontrivial E := ⟨⟨(sphereBasePoint n : E), 0, ne_zero_of_mem_sphere one_ne_zero _⟩⟩
  let U := sphericalAngleBall n (sphereBasePoint n) θ
  have hne : μ U ≠ 0 := fun hzero ↦ by
    have hnot : sphereBasePoint n ∉ μ.support :=
      MeasureTheory.Measure.notMem_support_iff.mpr (Filter.eventually_smallSets.mpr ⟨U,
        (isOpen_sphericalAngleBall n _ _).mem_nhds (self_mem_sphericalAngleBall _ hθ),
        fun _ hs ↦ MeasureTheory.measure_mono_null hs hzero⟩)
    rw [TauCeti.Probability.support_uniformSphereMeasure] at hnot; exact hnot trivial
  exact ENNReal.toReal_pos hne (MeasureTheory.measure_ne_top μ U)
/-- For `1 ≤ n`, `capMeasure n (1 / (k + 1))` tends to `0` as `k → ∞`. -/
theorem tendsto_capMeasure_zero {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto (fun k : ℕ ↦ capMeasure n (1 / ((k : ℝ) + 1))) Filter.atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin (n + 1)); let μ := TauCeti.Probability.uniformSphereMeasure E
  let x₀ := sphereBasePoint n
  let A : ℕ → Set (Sphere n) := fun k ↦ sphericalAngleBall n x₀ (1 / ((k : ℝ) + 1))
  have hAnti : Antitone A := fun _ _ _ ↦
    sphericalAngleBall_mono x₀ (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hInter : (⋂ k : ℕ, A k) = {x₀} := by
    ext y; simp only [Set.mem_iInter, Set.mem_singleton_iff, A, mem_sphericalAngleBall]
    refine ⟨fun h ↦ (sphereAngle_eq_zero_iff y x₀).mp (le_antisymm ?_ (sphereAngle_nonneg y x₀)),
      fun hy k ↦ by rw [hy, sphereAngle_self]; positivity⟩
    by_contra! hpos; obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
    rcases eq_or_ne k 0 with rfl | hk0
    · have h0 := h 0; simp at h0 hk; linarith
    · have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < k) (by linarith : (k : ℝ) ≤ k + 1)
      linarith [h k]
  have hTendsto := MeasureTheory.tendsto_measure_iInter_atTop
    (fun k ↦ (isOpen_sphericalAngleBall n x₀ _).measurableSet.nullMeasurableSet)
    hAnti ⟨0, MeasureTheory.measure_ne_top μ (A 0)⟩
  have hdim : 2 ≤ Module.finrank ℝ E := by simp [E]; omega
  have hsing : μ {x₀} = 0 := by
    have hsub : ({x₀} : Set (Sphere n)) ⊆ (fun u : Sphere n ↦ ⟪(x₀ : E), (u : E)⟫) ⁻¹' {1} := by
      intro u hu; rw [Set.mem_singleton_iff] at hu; subst hu
      simp [Set.mem_preimage, norm_eq_of_mem_sphere]
    have hle : μ {x₀} ≤ (μ.map (fun u : Sphere n ↦ ⟪(x₀ : E), (u : E)⟫)) {1} := by
      rw [MeasureTheory.Measure.map_apply (by fun_prop) (measurableSet_singleton 1)]
      exact MeasureTheory.measure_mono hsub
    rw [TauCeti.Probability.map_inner_uniformSphereMeasure hdim (x₀ : E),
      norm_eq_of_mem_sphere x₀] at hle
    simp only [one_mul] at hle
    rw [TauCeti.Probability.betaMeasure_map_centered_eq_withDensity,
      MeasureTheory.withDensity_apply _ (measurableSet_singleton 1),
      MeasureTheory.setLIntegral_measure_zero _ _ (MeasureTheory.measure_singleton 1)] at hle
    exact nonpos_iff_eq_zero.mp hle
  rw [hInter, hsing] at hTendsto
  exact ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hTendsto).trans_eq (by simp)
/-- For `1 ≤ n` and any `η > 0`, there exists `δ₀ > 0` such that `capMeasure n δ₀ < η`. -/
theorem exists_capMeasure_lt {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > 0, capMeasure n δ₀ < η := by
  obtain ⟨k, hk⟩ := ((tendsto_capMeasure_zero hn).eventually (gt_mem_nhds hη)).exists
  exact ⟨1 / ((k : ℝ) + 1), by positivity, hk⟩
/-- Finite-subadditivity cover helper. -/
lemma measureReal_le_card_mul_of_subset_biUnion {α β : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) [MeasureTheory.IsFiniteMeasure μ] (B : Set α) (W : Finset β)
    (A : β → Set α) (a : ℝ) (hcov : B ⊆ ⋃ x ∈ W, A x) (hle : ∀ x ∈ W, μ.real (A x) ≤ a) :
    μ.real B ≤ (W.card : ℝ) * a := by
  calc μ.real B ≤ μ.real (⋃ x ∈ W, A x) :=
        MeasureTheory.measureReal_mono hcov (MeasureTheory.measure_ne_top μ _)
    _ ≤ ∑ x ∈ W, μ.real (A x) := MeasureTheory.measureReal_biUnion_finset_le W A
    _ ≤ ∑ _x ∈ W, a := Finset.sum_le_sum hle
    _ = (W.card : ℝ) * a := by simp [Finset.sum_const, nsmul_eq_mul]
/-! ### 2. Noninjectivity on Some $C_{2r+3}$ (`prop:approx-noninj`) -/
/-- Two walks with equal length and equal `getVert` at all indices are equal. -/
lemma walk_eq_of_length_eq_of_getVert_eq {α : Type*} {G : SimpleGraph α} {a b : α} :
    ∀ {w₁ w₂ : G.Walk a b}, w₁.length = w₂.length →
      (∀ i ≤ w₁.length, w₁.getVert i = w₂.getVert i) → w₁ = w₂
  | .nil, .nil, _, _ => rfl
  | .nil, .cons _ _, hlen, _ | .cons _ _, .nil, hlen, _ => by simp at hlen
  | .cons h₁ q₁, .cons h₂ q₂, hlen, hget => by
    have hv : (Walk.cons h₁ q₁).getVert 1 = (Walk.cons h₂ q₂).getVert 1 := hget 1 (by simp)
    simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at hv; subst hv
    have hq : q₁ = q₂ := walk_eq_of_length_eq_of_getVert_eq (by simpa using hlen)
      fun i hi ↦ by simpa using hget (i + 1) (Nat.succ_le_succ hi)
    subst hq; rfl
private lemma isCycle_of_odd_length_of_nodup_tail {α : Type*} {G : SimpleGraph α} {u : α}
    {w : G.Walk u u} (hodd : Odd w.length) (hnodup : w.support.tail.Nodup) : w.IsCycle := by
  rcases w with _ | @⟨_, x, _, h₁, q⟩; · simp at hodd
  have hqpath : q.IsPath := Walk.IsPath.mk' (by simpa using hnodup)
  rw [Walk.cons_isCycle_iff]; refine ⟨hqpath, fun hmem ↦ ?_⟩
  rcases q with _ | @⟨_, y, _, h₂, _ | @⟨_, z, _, h₃, q''⟩⟩
  · exact G.irrefl h₁
  · simp only [Walk.length_cons, Walk.length_nil] at hodd; exact Nat.not_odd_iff.mpr rfl hodd
  · rcases List.mem_cons.mp (Walk.edges_cons _ _ ▸ hmem) with heq | hmem'
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact G.irrefl h₁
      · have hnd := hqpath.support_nodup
        rw [Walk.support_cons, Walk.support_cons, List.nodup_cons, List.nodup_cons] at hnd
        exact hnd.2.1 (Walk.end_mem_support q'')
    · have h := hqpath.support_nodup; rw [Walk.support_cons, List.nodup_cons] at h
      exact h.1 (Walk.snd_mem_support_of_mem_edges (Walk.cons h₃ q'') hmem')
private lemma exists_closed_subwalk_of_not_nodup_support {α : Type*} {G : SimpleGraph α}
    {a b : α} (q : G.Walk a b) (hnodup : ¬ q.support.Nodup) :
    ∃ (z : α) (q₁ : G.Walk a z) (q₂ : G.Walk z z) (q₃ : G.Walk z b),
      0 < q₂.length ∧ q = q₁.append (q₂.append q₃) := by
  classical
  induction q with
  | nil => simp at hnodup
  | @cons x y c h r ih =>
    rw [Walk.support_cons, List.nodup_cons] at hnodup
    by_cases hxr : x ∈ r.support
    · exact ⟨x, .nil, .cons h (r.takeUntil x hxr), r.dropUntil x hxr, by simp, by simp⟩
    · obtain ⟨z, r₁, r₂, r₃, hr₂, rfl⟩ := ih fun hr ↦ hnodup ⟨hxr, hr⟩
      exact ⟨z, .cons h r₁, r₂, r₃, hr₂, by simp⟩
private lemma isCycle_of_odd_length_of_no_shorter_odd_walk {α : Type*} {G : SimpleGraph α}
    {u : α} (w : G.Walk u u) (hodd : Odd w.length)
    (hmin : ∀ (z : α) (c : G.Walk z z), Odd c.length → w.length ≤ c.length) : w.IsCycle := by
  refine isCycle_of_odd_length_of_nodup_tail hodd ?_; by_contra hnot
  rcases w with _ | @⟨_, x, _, h₁, q⟩; · simp at hodd
  obtain ⟨z, q₁, q₂, q₃, hq₂_pos, rfl⟩ :=
    exists_closed_subwalk_of_not_nodup_support q (by simpa using hnot)
  let w' : G.Walk u u := Walk.cons h₁ (q₁.append q₃)
  have hsum : w'.length + q₂.length = (Walk.cons h₁ (q₁.append (q₂.append q₃))).length := by
    simp only [w', Walk.length_cons, Walk.length_append]; omega
  rcases Nat.even_or_odd w'.length with hw'even | hw'odd
  · have hq₂odd : Odd q₂.length := by
      rw [Nat.odd_iff] at hodd ⊢; rw [Nat.even_iff] at hw'even; omega
    have hle := hmin z q₂ hq₂odd
    have hw'_pos : 0 < w'.length := by simp [w']
    omega
  · have := hmin u w' hw'odd; simp only [w', Walk.length_cons, Walk.length_append] at this; omega

/-- Quantitative noninjectivity on an odd cycle of length `2r + 3`: for `r, n ≥ 1` and `N : ℕ`,
there exists `δ₀ > 0` such that every homomorphism from a `δ`-approximation (`0 < δ ≤ δ₀`) of
`borsukGraph n (π / (2r + 1))` into a graph of order at most `N` fails to be injective on some
simple cycle of length `2r + 3`. -/
theorem exists_delta_isBorsukApprox_not_injOn_cycle {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) (N : ℕ) :
    ∃ δ₀ > 0, δ₀ < (Real.pi / (2 * r + 1)) / 6 ∧
      ∀ {δ : ℝ} {V : Set (Sphere n)} {W : Type*} {H : SimpleGraph W},
        0 < δ → δ ≤ δ₀ → IsBorsukApproxSet n δ (Real.pi / (2 * r + 1)) V → ENat.card W ≤ N →
        ∀ φ : (borsukGraph n (Real.pi / (2 * r + 1))).induce V →g H,
          ∃ (v₀ : V) (C : ((borsukGraph n (Real.pi / (2 * r + 1))).induce V).Walk v₀ v₀),
            C.IsCycle ∧ C.length = 2 * r + 3 ∧ ¬ Set.InjOn φ {x | x ∈ C.support} := by
  classical
  set ε : ℝ := Real.pi / (2 * r + 1); have hε_pos : 0 < ε := div_pos Real.pi_pos (by positivity)
  have hε_pi : ε ≤ Real.pi := div_le_self Real.pi_pos.le (by norm_cast; omega)
  obtain ⟨α, hα_pos, hα_lt⟩ := exists_capMeasure_lt hn (div_pos
    (capMeasure_pos n (by positivity : 0 < ε / 2)) (by positivity : (0 : ℝ) < (N : ℝ) + 1))
  refine ⟨min (α / (4 * r + 3)) (ε / 7), lt_min (div_pos hα_pos (by positivity))
    (div_pos hε_pos (by norm_num)), (min_le_right _ _).trans_lt (by linarith), ?_⟩
  intro δ V W H hδ_pos hδ_le hV hWN φ
  have hδ_lt6 : δ < ε / 6 := hδ_le.trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hδ_mul : (4 * r + 3 : ℝ) * δ ≤ α :=
    (mul_le_mul_of_nonneg_left (hδ_le.trans (min_le_left _ _)) (by positivity)).trans_eq
      (mul_div_cancel₀ α (by positivity))
  set δ₁ : ℝ := (4 * r + 2) * δ; set δ₂ : ℝ := ε - 2 * δ
  have hδ₁_pos : 0 < δ₁ := mul_pos (by norm_cast; omega) hδ_pos; let x₀ := sphereBasePoint n
  let S : Finset (Sphere n) := hV.finite.toFinset.filter (fun x ↦ x ∈ sphericalAngleBall n x₀ δ₂)
  let cands : Finset (Finset (Sphere n)) :=
    S.powerset.filter (fun T ↦ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → δ₁ ≤ sphereAngle x y)
  have h_emp : ∅ ∈ cands := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun _ hx ↦ absurd hx (Finset.notMem_empty _)⟩
  obtain ⟨U, hU_mem, hU_max⟩ := cands.exists_max_image Finset.card ⟨∅, h_emp⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hU_mem; obtain ⟨hUS, hU_sep⟩ := hU_mem
  have hcov : sphericalAngleBall n x₀ (δ₂ - δ) ⊆ ⋃ x ∈ U, sphericalAngleBall n x (δ₁ + δ) := by
    intro y hy; by_contra hnot
    simp only [Set.mem_iUnion, mem_sphericalAngleBall, not_exists, not_lt] at hnot
    let v : Sphere n := (nearestApproxVertex hV y).1
    have hvy : sphereAngle v y < δ := nearestApproxVertex_lt hV y
    have hvx₀ : sphereAngle v x₀ < δ₂ := by
      rw [mem_sphericalAngleBall] at hy; linarith [sphereAngle_triangle v y x₀]
    have hvS : v ∈ S := Finset.mem_filter.mpr
      ⟨hV.finite.mem_toFinset.mpr (nearestApproxVertex hV y).2, mem_sphericalAngleBall.mpr hvx₀⟩
    have hv_sep : ∀ x ∈ U, δ₁ < sphereAngle v x := fun x hx ↦ by
      have := hnot x hx; have htri := sphereAngle_triangle y v x
      rw [sphereAngle_comm y v] at htri; linarith
    have hvU : v ∉ U := fun hv ↦ by have h0 := hv_sep v hv; rw [sphereAngle_self] at h0; linarith
    have hins : insert v U ∈ cands := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset_iff.mpr ⟨hvS, hUS⟩, fun a ha b hb hab ↦ ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | haU <;>
        rcases Finset.mem_insert.mp hb with rfl | hbU
      · exact absurd rfl hab
      · exact (hv_sep b hbU).le
      · rw [sphereAngle_comm]; exact (hv_sep a haU).le
      · exact hU_sep a haU b hbU hab
    have hcard := hU_max (insert v U) hins; rw [Finset.card_insert_of_notMem hvU] at hcard; omega
  have hcap_le : capMeasure n (ε / 2) ≤ (U.card : ℝ) * capMeasure n (δ₁ + δ) := by
    let E := EuclideanSpace ℝ (Fin (n + 1))
    have _ : Nontrivial E := ⟨⟨(sphereBasePoint n : E), 0, ne_zero_of_mem_sphere one_ne_zero _⟩⟩
    simpa only [capMeasure_def] using measureReal_le_card_mul_of_subset_biUnion
      (TauCeti.Probability.uniformSphereMeasure E) (sphericalAngleBall n x₀ (ε / 2)) U
      (fun x ↦ sphericalAngleBall n x (δ₁ + δ)) (capMeasure n (δ₁ + δ))
      ((sphericalAngleBall_mono x₀ (by simp only [δ₂]; linarith)).trans hcov)
      fun x _ ↦ (measureReal_sphericalAngleBall_eq_capMeasure hn x _).le
  have hcap_small : capMeasure n (δ₁ + δ) < capMeasure n (ε / 2) / ((N : ℝ) + 1) := by
    rw [show δ₁ + δ = (4 * r + 3 : ℝ) * δ by simp only [δ₁]; ring]
    exact (capMeasure_mono n hδ_mul).trans_lt hα_lt
  have hU_gt : (N : ℝ) + 1 < (U.card : ℝ) := by
    have h1 := ((lt_div_iff₀ (by positivity)).mp hcap_small).trans_le hcap_le
    nlinarith [capMeasure_pos n (by positivity : 0 < δ₁ + δ)]
  have hNU : N < U.card := by exact_mod_cast (by linarith : (N : ℝ) < (U.card : ℝ))
  let toV : U → V := fun x ↦ ⟨x.1, hV.finite.mem_toFinset.mp (Finset.mem_filter.mp (hUS x.2)).1⟩
  have hnotInj : ¬ Function.Injective (fun x : U ↦ φ (toV x)) := fun hinj ↦ by
    have h1 := ENat.card_le_card_of_injective hinj
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_coe] at h1
    exact absurd (Nat.cast_le.mp (h1.trans hWN)) (by omega)
  rw [Function.Injective] at hnotInj; push Not at hnotInj
  obtain ⟨⟨v, hvU⟩, ⟨v', hv'U⟩, hφeq, hne_sub⟩ := hnotInj
  have hvv'_ne : v ≠ v' := fun h ↦ hne_sub (Subtype.ext h)
  have hv_mem : v ∈ V := (toV ⟨v, hvU⟩).2; have hv'_mem : v' ∈ V := (toV ⟨v', hv'U⟩).2
  set θ : ℝ := sphereAngle v v'; have hθ_ge : δ₁ ≤ θ := hU_sep v hvU v' hv'U hvv'_ne
  have hθ_lt : θ < 2 * δ₂ := by
    have h1 := mem_sphericalAngleBall.mp (Finset.mem_filter.mp (hUS hvU)).2
    have h2 : sphereAngle x₀ v' < δ₂ := by
      rw [sphereAngle_comm]; exact mem_sphericalAngleBall.mp (Finset.mem_filter.mp (hUS hv'U)).2
    linarith [sphereAngle_triangle v x₀ v']
  have h2ε_pi : 2 * ε < Real.pi := by
    have hr3 : (3 : ℝ) ≤ 2 * r + 1 := by exact_mod_cast (show 3 ≤ 2 * r + 1 by omega)
    have hε3 : ε ≤ Real.pi / 3 := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hr3
    linarith [Real.pi_pos]
  have hθ_pos : 0 < θ := lt_of_lt_of_le hδ₁_pos hθ_ge
  have hθ_lt_pi : θ < Real.pi := hθ_lt.trans (by simp only [δ₂]; linarith)
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  let E := EuclideanSpace ℝ (Fin (n + 1)); let wVec : E := (v' : E) - ⟪(v : E), (v' : E)⟫ • (v : E)
  have hw_norm : ‖wVec‖ = Real.sin θ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hsin_pos.le, ← real_inner_self_eq_norm_sq]
    have hnorm1 (z : Sphere n) : ⟪(z : E), (z : E)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z, one_pow]
    have hvv' : ⟪(v : E), (v' : E)⟫ = Real.cos θ := (cos_sphereAngle v v').symm
    have hv'v : ⟪(v' : E), (v : E)⟫ = Real.cos θ := by rw [real_inner_comm, hvv']
    simp only [wVec, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hnorm1, hvv', hv'v]; linarith [Real.sin_sq_add_cos_sq θ]
  let qVec : E := (-(‖wVec‖⁻¹)) • wVec
  have hq_norm : ‖qVec‖ = 1 := by
    rw [norm_smul, norm_neg, norm_inv, norm_norm, inv_mul_cancel₀ (hw_norm ▸ hsin_pos.ne')]
  let q : Sphere n := ⟨qVec, mem_sphere_zero_iff_norm.mpr hq_norm⟩
  have hvq : ⟪(v : E), (q : E)⟫ = 0 := by
    simp only [q, qVec, wVec, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere v, one_pow, mul_one, sub_self, mul_zero]
  let γ := TauCeti.greatCircle v q hvq; have hγ0 : γ 0 = v := TauCeti.greatCircle_zero v q hvq
  have hγnegθ : γ (-θ) = v' := Subtype.ext <| by
    rw [TauCeti.coe_greatCircle_apply, Real.cos_neg, Real.sin_neg]; dsimp [q, qVec]
    rw [hw_norm, smul_smul, neg_mul_neg, mul_inv_cancel₀ hsin_pos.ne', one_smul]
    have hcosθ : ⟪(v : E), (v' : E)⟫ = Real.cos θ := (cos_sphereAngle v v').symm
    simp only [wVec, hcosθ]; ext j; simp
  have hγpi : γ Real.pi = -v := by
    rw [show Real.pi = 0 + Real.pi by ring]
    exact (TauCeti.greatCircle_add_pi v q hvq 0).trans (congrArg Neg.neg hγ0)
  have hγpi_sub : γ (Real.pi - θ) = -v' := by
    rw [show Real.pi - θ = -θ + Real.pi by ring]
    exact (TauCeti.greatCircle_add_pi v q hvq (-θ)).trans (congrArg Neg.neg hγnegθ)
  have hγ_ang : ∀ {α₁ α₂ : ℝ}, 0 ≤ α₂ - α₁ → α₂ - α₁ ≤ Real.pi →
      sphereAngle (γ α₁) (γ α₂) = α₂ - α₁ := fun h0 hpi ↦ by
    rw [sphereAngle_eq_arccos_inner, TauCeti.inner_greatCircle, ← Real.cos_neg, neg_sub,
      Real.arccos_cos h0 hpi]
  let x : Fin (2 * r + 4) → Sphere n := fun i ↦
    if i.1 ≤ 2 * r + 1 then γ ((i.1 : ℝ) * (Real.pi - θ) / (2 * r + 1))
    else if i.1 = 2 * r + 2 then γ (Real.pi - θ / 2) else γ Real.pi
  let w : Fin (2 * r + 4) → V := fun i ↦ nearestApproxVertex hV (x i)
  have hx_step : ∀ i : Fin (2 * r + 3), sphereAngle (x i.castSucc) (x i.succ) ≤ ε - 2 * δ := by
    intro i; have h2r1 : (0 : ℝ) < 2 * r + 1 := by positivity
    dsimp only [x, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> try omega
    · have hdiff : ((i.1 + 1 : ℕ) : ℝ) * (Real.pi - θ) / (2 * r + 1) -
          (i.1 : ℝ) * (Real.pi - θ) / (2 * r + 1) = (Real.pi - θ) / (2 * r + 1) := by
        push_cast; ring
      have hle_pi : (Real.pi - θ) / (2 * r + 1) ≤ Real.pi :=
        (div_le_iff₀ h2r1).mpr (by nlinarith [Real.pi_pos, hθ_pos])
      rw [hγ_ang (hdiff ▸ div_nonneg (sub_nonneg.mpr hθ_lt_pi.le) h2r1.le) (hdiff ▸ hle_pi),
        hdiff, div_le_iff₀ h2r1]
      have hpi_eq : Real.pi = (2 * r + 1 : ℝ) * ε := (mul_div_cancel₀ Real.pi h2r1.ne').symm
      simp only [δ₁] at hθ_ge; linarith
    · have hi_eq : (i.1 : ℝ) = 2 * r + 1 := by exact_mod_cast (show i.1 = 2 * r + 1 by omega)
      have h1 : (i.1 : ℝ) * (Real.pi - θ) / (2 * r + 1) = Real.pi - θ := by
        rw [hi_eq]; field_simp
      rw [h1, hγ_ang (by linarith) (by linarith)]; linarith
    · rw [hγ_ang (by linarith) (by linarith)]; linarith
  have hw_step : ∀ i : Fin (2 * r + 3), sphereAngle (w i.castSucc).1 (w i.succ).1 < ε := fun i ↦ by
    have h1 := nearestApproxVertex_lt hV (x i.castSucc)
    have h2 : sphereAngle (x i.succ) (w i.succ).1 < δ := by
      rw [sphereAngle_comm]; exact nearestApproxVertex_lt hV (x i.succ)
    have := sphereAngle_triangle (w i.castSucc).1 (x i.castSucc) (w i.succ).1
    have := sphereAngle_triangle (x i.castSucc) (x i.succ) (w i.succ).1; linarith [hx_step i]
  have hw0 : w 0 = ⟨v, hv_mem⟩ := by
    dsimp [w]; rw [show x 0 = v by simp [x, hγ0], nearestApproxVertex_eq_of_mem]
  let idx2r1 : Fin (2 * r + 4) := ⟨2 * r + 1, by omega⟩
  have hw2r1 : w idx2r1 = ⟨-v', hV.neg_mem hv'_mem⟩ := by
    have hx2r1 : x idx2r1 = -v' := by
      simp only [x, idx2r1, le_refl, ↓reduceIte]
      have : ((2 * r + 1 : ℕ) : ℝ) * (Real.pi - θ) / (2 * r + 1) = Real.pi - θ := by
        push_cast; field_simp
      rw [this, hγpi_sub]
    dsimp [w]; rw [hx2r1, nearestApproxVertex_eq_of_mem]
  have hwlast : w (Fin.last (2 * r + 3)) = ⟨-v, hV.neg_mem hv_mem⟩ := by
    have hxlast : x (Fin.last (2 * r + 3)) = -v := by simp [x, hγpi]
    dsimp [w]; rw [hxlast, nearestApproxVertex_eq_of_mem]
  have hend : borsukAltSub (fun _ hv ↦ hV.neg_mem hv) (2 * r + 3) (w (Fin.last (2 * r + 3))) =
      ⟨v, hv_mem⟩ :=
    Subtype.ext (by rw [coe_borsukAltSub, hwlast, borsukAlt_odd ⟨r + 1, by omega⟩, neg_neg])
  let C := (borsukApproxWalkOfAngle (fun _ hv ↦ hV.neg_mem hv) hε_pi w hw_step).copy hw0 hend
  refine ⟨⟨v, hv_mem⟩, C, ?_, by simp [C], fun hinj ↦ ?_⟩
  · refine isCycle_of_odd_length_of_no_shorter_odd_walk C
      (by simp only [C, Walk.length_copy, borsukApproxWalkOfAngle_length]; exact ⟨r + 1, by omega⟩)
      ?_
    intro z c hcodd; simp only [C, Walk.length_copy, borsukApproxWalkOfAngle_length]; by_contra! hlt
    have hle : c.length ≤ 2 * r + 1 := by obtain ⟨m, hm⟩ := hcodd; omega
    have hm : ((2 * r + 1 : ℕ) : ℝ) * ε ≤ Real.pi := by
      push_cast; simp only [ε]; rw [mul_div_cancel₀ Real.pi (by positivity)]
    exact borsukGraph_not_exists_odd_walk_le hm
      ⟨z.1, c.map ⟨Subtype.val, fun h ↦ h⟩, by simpa using hcodd, by simpa using hle⟩
  · have hv'_vert : C.getVert (2 * r + 1) = ⟨v', hv'_mem⟩ := by
      rw [Walk.getVert_copy,
        borsukApproxWalkOfAngle_getVert (fun _ hv ↦ hV.neg_mem hv) hε_pi (by omega)]
      apply Subtype.ext; rw [coe_borsukAltSub]
      change borsukAlt (2 * r + 1) (w idx2r1).1 = v'; rw [hw2r1, borsukAlt_odd ⟨r, rfl⟩, neg_neg]
    have hv'_supp : (⟨v', hv'_mem⟩ : V) ∈ {x | x ∈ C.support} :=
      hv'_vert ▸ C.getVert_mem_support (2 * r + 1)
    exact hvv'_ne (congrArg Subtype.val (hinj C.start_mem_support hv'_supp hφeq))

/-- Finite-type wrapper for `exists_delta_isBorsukApprox_not_injOn_cycle`. -/
theorem exists_delta_isBorsukApprox_not_injOn_cycle_of_fintype {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    (N : ℕ) :
    ∃ δ₀ > 0, δ₀ < (Real.pi / (2 * r + 1)) / 6 ∧
      ∀ {δ : ℝ} {V : Set (Sphere n)} {W : Type*} [Fintype W] {H : SimpleGraph W},
        0 < δ → δ ≤ δ₀ → IsBorsukApproxSet n δ (Real.pi / (2 * r + 1)) V → Fintype.card W ≤ N →
        ∀ φ : (borsukGraph n (Real.pi / (2 * r + 1))).induce V →g H,
          ∃ (v₀ : V) (C : ((borsukGraph n (Real.pi / (2 * r + 1))).induce V).Walk v₀ v₀),
            C.IsCycle ∧ C.length = 2 * r + 3 ∧ ¬ Set.InjOn φ {x | x ∈ C.support} := by
  obtain ⟨δ₀, hpos, hlt, hmain⟩ := exists_delta_isBorsukApprox_not_injOn_cycle hr hn N
  exact ⟨δ₀, hpos, hlt, fun hδ hδ₀ hV hcard φ ↦
    hmain hδ hδ₀ hV (by simpa using ENat.natCast_le_natCast.mpr hcard) φ⟩

end
end Papers.arxiv_2206_07525
