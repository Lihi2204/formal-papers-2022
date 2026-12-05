module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Viktoria
   Fodor, "Scalable Hierarchical Over-the-Air Federated Learning", arXiv:2211.16162 (v3),
   https://arxiv.org/abs/2211.16162. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2211_16162.StepDescent
public import Papers.arxiv_2211_16162.OverTheAirEstimation

/-!
# Multi-Round Convergence Theorem and Single- and Large-Cluster Corollaries

Telescopes the repaired one-round descent inequality `one_round_descent` across `T` global rounds to
prove Theorem 1 (`multiAirFed_convergence`), its Algorithm 1 error-free specializations
(`idealMultiAirFed_convergence`, `idealMultiAirFed_deterministic_convergence`), Corollary 1 for
`C = 1` (`multiAirFed_convergence_single_cluster`), and Corollary 2 for `C → ∞`
(`tendsto_clusterBinomial_errorBracket`, `multiAirFed_convergence_large_clusters`) under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.16162».telescoping_linear_recurrence`: geometric telescoping inequality for
  nonnegative-factor linear recurrences.
* `Papers.«arxiv-2211.16162».multiAirFed_convergence`: Theorem 1 multi-round optimality-gap bound.
* `Papers.«arxiv-2211.16162».idealMultiAirFed_convergence`,
  `Papers.«arxiv-2211.16162».idealMultiAirFed_deterministic_convergence`: Algorithm 1 zero-channel-
  error and noiseless-gradient convergence specializations.
* `Papers.«arxiv-2211.16162».singleClusterErrorBracket`,
  `Papers.«arxiv-2211.16162».multiAirFed_convergence_single_cluster`: Corollary 1 (`C = 1`).
* `Papers.«arxiv-2211.16162».largeClusterLimitBracket`,
  `Papers.«arxiv-2211.16162».tendsto_multiAirFedErrorBracket_atTop`,
  `Papers.«arxiv-2211.16162».tendsto_clusterBinomial_errorBracket`,
  `Papers.«arxiv-2211.16162».multiAirFed_convergence_large_clusters`: Corollary 2 (`C → ∞`).

## Source correspondence

* `MultiAirFed_FINAL.tex` (`arXiv:2211.16162v3`), Section V (`\label{learningrate_th1}`,
  `\label{convergence}`, `\label{convergence1}`, `\label{convergence2}`, Corollaries 1–2,
  Remarks 11–12) and Appendix A. See `README.md#formalization-notes` for the repaired step-size
  constraints, `multiAirFedErrorBracket`, and active-cluster-conditioned Binomial inverse moments.
-/

public section

namespace Papers.arxiv_2211_16162

open MeasureTheory ProbabilityTheory BigOperators Filter
open scoped Topology

universe u₁ u₂ u₃

/-! ### Telescoping Linear Recurrence -/

private theorem geom_sum_one_sub {c : ℝ} (hc : c ≠ 0) (T : ℕ) :
    ∑ i ∈ Finset.range T, (1 - c) ^ i = (1 - (1 - c) ^ T) / c := by
  have h := geom_sum_mul (1 - c) T
  have hdiff : (1 - c) - 1 = -c := by ring
  rw [hdiff] at h
  have hmul : (∑ i ∈ Finset.range T, (1 - c) ^ i) * c = 1 - (1 - c) ^ T := by linarith
  exact eq_div_of_mul_eq hc hmul

private theorem telescoping_linear_sum {a : ℕ → ℝ} {c E : ℝ} (hc0 : 0 ≤ 1 - c) (T : ℕ)
    (hStep : ∀ r < T, a (r + 1) ≤ (1 - c) * a r + E) :
    a T ≤ (1 - c) ^ T * a 0 + (∑ i ∈ Finset.range T, (1 - c) ^ i) * E := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hT := ih fun r hr ↦ hStep r (Nat.lt_succ_of_lt hr)
    have hLast := hStep T (Nat.lt_succ_self T)
    calc a (T + 1) ≤ (1 - c) * a T + E := hLast
      _ ≤ (1 - c) * ((1 - c) ^ T * a 0 + (∑ i ∈ Finset.range T, (1 - c) ^ i) * E) + E :=
          add_le_add (mul_le_mul_of_nonneg_left hT hc0) le_rfl
      _ = (1 - c) ^ (T + 1) * a 0 +
            ((1 - c) * (∑ i ∈ Finset.range T, (1 - c) ^ i) + 1) * E := by
          rw [pow_succ']; ring
      _ = (1 - c) ^ (T + 1) * a 0 + (∑ i ∈ Finset.range (T + 1), (1 - c) ^ i) * E := by
          rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
          simp_rw [← pow_succ']

/-- Geometric telescoping inequality for linear recurrences `a (r + 1) ≤ (1 - c) * a r + E` with
`0 ≤ 1 - c` and `0 < c`. -/
theorem telescoping_linear_recurrence {a : ℕ → ℝ} {c E : ℝ} (hc0 : 0 ≤ 1 - c) (hcPos : 0 < c)
    (T : ℕ) (hStep : ∀ r < T, a (r + 1) ≤ (1 - c) * a r + E) :
    a T ≤ (1 - c) ^ T * a 0 + (1 - (1 - c) ^ T) / c * E := by
  simpa only [geom_sum_one_sub hcPos.ne' T] using telescoping_linear_sum hc0 T hStep

/-! ### Theorem 1: Multi-Round Convergence of Noisy `MultiAirFed` -/

/-- Theorem 1 (`\label{convergence}`): Multi-round optimality-gap bound for `stochasticMultiAirFed`
at reference device `(o, y₀)` under `L`-smoothness, the Polyak-Łojasiewicz condition, chronological
slot independence, and the repaired step-size constraints. -/
theorem multiAirFed_convergence {d : ℕ} {Cluster : Type u₁} {Device : Type u₂} {Ξ : Type u₃}
    {Ω : Type*} [Finite Cluster] [Finite Device] [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Finset Cluster} (hC : C.Nonempty) (μ : ℝ) (τ γ : ℕ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gLoc : Cluster → Device → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (AIntra : ℕ → ℕ → Cluster → Ω → Finset Device) (AInter : ℕ → Cluster → Ω → Finset Device)
    (ξIntra ξLocal : ℕ → ℕ → Cluster → Device → Ω → Ξ)
    (εuIntra : ℕ → ℕ → Cluster → Ω → EuclideanSpace ℝ (Fin d))
    (εdIntra : ℕ → ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
    (εuInter : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (εdInter : ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
    (wInit : EuclideanSpace ℝ (Fin d))
    {L δ FStar σ B vuo vdo vu vd eInvAo eInvSqAo eInvA eInvSqA eSqRatio : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {μΞ : Cluster → Device → Measure Ξ}
    (hLip : TauCeti.HasLipschitzGrad L F gradF)
    (hPL : TauCeti.IsPolyakLojasiewicz δ FStar F gradF)
    (hgMeas : ∀ x y, Measurable (Function.uncurry (gLoc x y)))
    (hind : iIndepFun (multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter) P)
    (hMeas : ∀ s, Measurable (multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter s))
    (hB : 0 < B) (hVuo : 0 ≤ vuo) (hVdo : 0 ≤ vdo) (hVu : 0 ≤ vu) (hVd : 0 ≤ vd)
    (hξIntra : ∀ r' i x y, P.map (ξIntra r' i x y) = μΞ x y)
    (hξLocal : ∀ r' k x y, P.map (ξLocal r' k x y) = μΞ x y)
    (hgLp : ∀ x y w, MemLp (gLoc x y w) 2 (μΞ x y))
    (hgMean : ∀ x y w, ∫ z, gLoc x y w z ∂(μΞ x y) = gradF w)
    (hgVar : ∀ x y w, ∫ z, ‖gLoc x y w z - gradF w‖ ^ 2 ∂(μΞ x y) ≤ σ ^ 2 / B)
    (hErrUIntra : ∀ r' i x, MemLp (εuIntra r' i x) 2 P ∧ ∫ ω, εuIntra r' i x ω ∂P = 0 ∧
      ∫ ω, ‖εuIntra r' i x ω‖ ^ 2 ∂P ≤ vuo)
    (hErrDIntra : ∀ r' i x y, MemLp (εdIntra r' i x y) 2 P ∧ ∫ ω, εdIntra r' i x y ω ∂P = 0 ∧
      ∫ ω, ‖εdIntra r' i x y ω‖ ^ 2 ∂P ≤ vdo)
    (hErrUInter : ∀ r', MemLp (εuInter r') 2 P ∧ ∫ ω, εuInter r' ω ∂P = 0 ∧
      ∫ ω, ‖εuInter r' ω‖ ^ 2 ∂P ≤ vu)
    (hErrDInter : ∀ r' x y, MemLp (εdInter r' x y) 2 P ∧ ∫ ω, εdInter r' x y ω ∂P = 0 ∧
      ∫ ω, ‖εdInter r' x y ω‖ ^ 2 ∂P ≤ vd)
    (T : ℕ) (o : Cluster) (ho : o ∈ C) (y₀ : Device)
    (hAIntraNE : ∀ r < T, ∀ i < τ, ∀ x ∈ C, ∀ ω, (AIntra r i x ω).Nonempty)
    (hAInterNE : ∀ r < T, ∀ x ∈ C, ∀ ω, (AInter r x ω).Nonempty)
    (heInvAo : ∀ r < T, ∀ i < τ, ∀ x ∈ C, ∫ ω, ((AIntra r i x ω).card : ℝ)⁻¹ ∂P ≤ eInvAo)
    (heInvSqAo : ∀ r < T, ∀ i < τ, ∀ x ∈ C,
      ∫ ω, (((AIntra r i x ω).card : ℝ) ^ 2)⁻¹ ∂P ≤ eInvSqAo)
    (heInvA : ∀ r < T, ∫ ω, (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ ∂P ≤ eInvA)
    (heInvSqA : ∀ r < T,
      ∫ ω, ((totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ) ^ 2)⁻¹ ∂P ≤ eInvSqA)
    (heSqRatio : ∀ r < T, ∫ ω, (∑ x ∈ C, ((AInter r x ω).card : ℝ) ^ 2 /
      (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ) ^ 2) ∂P ≤ eSqRatio)
    (hμ0 : 0 ≤ μ)
    (hContrPos : 0 < μ * ((τ : ℝ) + (γ : ℝ)) * δ)
    (hContrLe : μ * ((τ : ℝ) + (γ : ℝ)) * δ ≤ 1)
    (hStepIntra : 0 ≤ 1 - (3 / 2) * L ^ 2 * μ ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) -
      6 * L * μ * (τ : ℝ) - 6 * L ^ 2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ))
    (hStepLocal : 0 ≤ 1 - 3 * L ^ 2 * μ ^ 2 * (γ : ℝ) * ((γ : ℝ) - 1) -
      6 * L * μ * (γ : ℝ)) :
    let w := stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit
    ∫ ω, (F (w T o y₀ ω) - FStar) ∂P ≤
      (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ) ^ T * (F wInit - FStar) +
      (1 - (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ) ^ T) / (μ * ((τ : ℝ) + (γ : ℝ)) * δ) *
        multiAirFedErrorBracket L μ τ γ σ B eInvAo eInvSqAo eInvA eInvSqA eSqRatio vuo vdo vu
          vd := by
  intro w
  let a : ℕ → ℝ := fun t ↦ ∫ ω, (F (w t o y₀ ω) - FStar) ∂P
  have ha0 : a 0 = F wInit - FStar := by
    dsimp only [a, w]
    simp [stochasticMultiAirFed_apply, noisyMultiAirFed_zero]
  have hrec := telescoping_linear_recurrence (a := a)
    (c := μ * ((τ : ℝ) + (γ : ℝ)) * δ)
    (E := multiAirFedErrorBracket L μ τ γ σ B eInvAo eInvSqAo eInvA eInvSqA eSqRatio vuo vdo vu
      vd)
    (sub_nonneg.mpr hContrLe) hContrPos T fun r hr ↦
      one_round_descent hC μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
        εdInter wInit hLip hPL hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal hgLp hgMean
        hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r o ho y₀ (hAIntraNE r hr)
        (fun s hs ↦ hAInterNE s (hs.trans_lt hr)) (heInvAo r hr) (heInvSqAo r hr) (heInvA r hr)
        (fun s hs ↦ heInvSqA s (hs.trans_lt hr)) (heSqRatio r hr) hμ0 hStepIntra hStepLocal
  simpa only [a, ha0] using hrec

/-! ### Algorithm 1 Specializations (Error-Free Channels and Deterministic Gradients) -/

/-- Convergence bound for the idealized (error-free communication) `idealMultiAirFed` (Algorithm 1)
trajectory with stochastic mini-batch gradients. -/
theorem idealMultiAirFed_convergence {d : ℕ} {Cluster : Type u₁} {Device : Type u₂} {Ξ : Type u₃}
    {Ω : Type*} [Finite Cluster] [Finite Device] [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Finset Cluster} (hC : C.Nonempty) (μ : ℝ) (τ γ : ℕ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gLoc : Cluster → Device → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (AIntra : ℕ → ℕ → Cluster → Ω → Finset Device) (AInter : ℕ → Cluster → Ω → Finset Device)
    (ξIntra ξLocal : ℕ → ℕ → Cluster → Device → Ω → Ξ)
    (wInit : EuclideanSpace ℝ (Fin d))
    {L δ FStar σ B eInvAo eInvA eSqRatio : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {μΞ : Cluster → Device → Measure Ξ}
    (hLip : TauCeti.HasLipschitzGrad L F gradF)
    (hPL : TauCeti.IsPolyakLojasiewicz δ FStar F gradF)
    (hgMeas : ∀ x y, Measurable (Function.uncurry (gLoc x y)))
    (hind : iIndepFun (multiAirFedPrimitiveDraw (d := d) AIntra AInter ξIntra ξLocal
      (fun _ _ _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ _ _ ↦ 0)) P)
    (hMeas : ∀ s, Measurable (multiAirFedPrimitiveDraw (d := d) AIntra AInter ξIntra ξLocal
      (fun _ _ _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ _ _ ↦ 0) s))
    (hB : 0 < B)
    (hξIntra : ∀ r' i x y, P.map (ξIntra r' i x y) = μΞ x y)
    (hξLocal : ∀ r' k x y, P.map (ξLocal r' k x y) = μΞ x y)
    (hgLp : ∀ x y w, MemLp (gLoc x y w) 2 (μΞ x y))
    (hgMean : ∀ x y w, ∫ z, gLoc x y w z ∂(μΞ x y) = gradF w)
    (hgVar : ∀ x y w, ∫ z, ‖gLoc x y w z - gradF w‖ ^ 2 ∂(μΞ x y) ≤ σ ^ 2 / B)
    (T : ℕ) (o : Cluster) (ho : o ∈ C) (y₀ : Device)
    (hAIntraNE : ∀ r < T, ∀ i < τ, ∀ x ∈ C, ∀ ω, (AIntra r i x ω).Nonempty)
    (hAInterNE : ∀ r < T, ∀ x ∈ C, ∀ ω, (AInter r x ω).Nonempty)
    (heInvAo : ∀ r < T, ∀ i < τ, ∀ x ∈ C, ∫ ω, ((AIntra r i x ω).card : ℝ)⁻¹ ∂P ≤ eInvAo)
    (heInvA : ∀ r < T, ∫ ω, (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ ∂P ≤ eInvA)
    (heSqRatio : ∀ r < T, ∫ ω, (∑ x ∈ C, ((AInter r x ω).card : ℝ) ^ 2 /
      (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ) ^ 2) ∂P ≤ eSqRatio)
    (hμ0 : 0 ≤ μ)
    (hContrPos : 0 < μ * ((τ : ℝ) + (γ : ℝ)) * δ)
    (hContrLe : μ * ((τ : ℝ) + (γ : ℝ)) * δ ≤ 1)
    (hStepIntra : 0 ≤ 1 - (3 / 2) * L ^ 2 * μ ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) -
      6 * L * μ * (τ : ℝ) - 6 * L ^ 2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ))
    (hStepLocal : 0 ≤ 1 - 3 * L ^ 2 * μ ^ 2 * (γ : ℝ) * ((γ : ℝ) - 1) -
      6 * L * μ * (γ : ℝ)) :
    ∫ ω, (F (idealMultiAirFed C μ τ γ (fun r i x ↦ AIntra r i x ω) (fun r x ↦ AInter r x ω)
      (fun r i x y v ↦ gLoc x y v (ξIntra r i x y ω))
      (fun r k x y v ↦ gLoc x y v (ξLocal r k x y ω)) wInit T o y₀) - FStar) ∂P ≤
      (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ) ^ T * (F wInit - FStar) +
      (1 - (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ) ^ T) / (μ * ((τ : ℝ) + (γ : ℝ)) * δ) *
        multiAirFedErrorBracket L μ τ γ σ B eInvAo 1 eInvA 1 eSqRatio 0 0 0 0 := by
  have heInvSqA : ∀ r < T,
      ∫ ω, ((totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ) ^ 2)⁻¹ ∂P ≤ 1 := fun r hr ↦ by
    have hPos : ∀ ω, 0 < totalActiveDevices C (fun x ↦ AInter r x ω) := fun ω ↦
      totalActiveDevices_pos_of_nonempty hC (hAInterNE r hr · · ω)
    have hLe : ∀ ω, ((totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ) ^ 2)⁻¹ ≤ 1 := fun ω ↦ by
      have h1 : (1 : ℝ) ≤ (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ) := by
        exact_mod_cast hPos ω
      exact inv_le_one_of_one_le₀ (by nlinarith)
    exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (integrable_const 1) (Filter.Eventually.of_forall hLe)).trans_eq (by simp)
  have heInvSqAo : ∀ r < T, ∀ i < τ, ∀ x ∈ C,
      ∫ ω, (((AIntra r i x ω).card : ℝ) ^ 2)⁻¹ ∂P ≤ 1 := fun r hr i hi x hx ↦ by
    have hLe : ∀ ω, (((AIntra r i x ω).card : ℝ) ^ 2)⁻¹ ≤ 1 := fun ω ↦ by
      have h1 : (1 : ℝ) ≤ ((AIntra r i x ω).card : ℝ) := by
        exact_mod_cast (hAIntraNE r hr i hi x hx ω).card_pos
      exact inv_le_one_of_one_le₀ (by nlinarith)
    exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (integrable_const 1) (Filter.Eventually.of_forall hLe)).trans_eq (by simp)
  have hConv := multiAirFed_convergence hC μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
    (fun _ _ _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ _ _ ↦ 0) wInit hLip hPL
    hgMeas hind hMeas hB le_rfl le_rfl le_rfl le_rfl hξIntra hξLocal hgLp hgMean hgVar
    (fun _ _ _ ↦ ⟨MemLp.zero, by simp, by simp⟩)
    (fun _ _ _ _ ↦ ⟨MemLp.zero, by simp, by simp⟩)
    (fun _ ↦ ⟨MemLp.zero, by simp, by simp⟩)
    (fun _ _ _ ↦ ⟨MemLp.zero, by simp, by simp⟩)
    T o ho y₀ hAIntraNE hAInterNE heInvAo heInvSqAo heInvA heInvSqA heSqRatio hμ0 hContrPos
    hContrLe hStepIntra hStepLocal
  simpa only [stochasticMultiAirFed_apply, noisyMultiAirFed_zero_errors_eq_ideal] using hConv

/-- Pure exponential convergence of `idealMultiAirFed` (Algorithm 1) under full-batch deterministic
gradients (`σ = 0`) and error-free communication. -/
theorem idealMultiAirFed_deterministic_convergence {d : ℕ} {Cluster : Type u₁} {Device : Type u₂}
    {Ω : Type*} [Finite Cluster] [Finite Device] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Finset Cluster} (hC : C.Nonempty) (μ : ℝ) (τ γ : ℕ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (AIntra : ℕ → ℕ → Cluster → Ω → Finset Device) (AInter : ℕ → Cluster → Ω → Finset Device)
    (wInit : EuclideanSpace ℝ (Fin d))
    {L δ FStar : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLip : TauCeti.HasLipschitzGrad L F gradF)
    (hPL : TauCeti.IsPolyakLojasiewicz δ FStar F gradF)
    (hind : iIndepFun (multiAirFedPrimitiveDraw (d := d) AIntra AInter
      (fun _ _ _ _ _ ↦ ()) (fun _ _ _ _ _ ↦ ()) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0)
      (fun _ _ ↦ 0) (fun _ _ _ _ ↦ 0)) P)
    (hMeas : ∀ s, Measurable (multiAirFedPrimitiveDraw (d := d) AIntra AInter
      (fun _ _ _ _ _ ↦ ()) (fun _ _ _ _ _ ↦ ()) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0)
      (fun _ _ ↦ 0) (fun _ _ _ _ ↦ 0) s))
    (T : ℕ) (o : Cluster) (ho : o ∈ C) (y₀ : Device)
    (hAIntraNE : ∀ r < T, ∀ i < τ, ∀ x ∈ C, ∀ ω, (AIntra r i x ω).Nonempty)
    (hAInterNE : ∀ r < T, ∀ x ∈ C, ∀ ω, (AInter r x ω).Nonempty)
    (hμ0 : 0 ≤ μ)
    (hContrPos : 0 < μ * ((τ : ℝ) + (γ : ℝ)) * δ)
    (hContrLe : μ * ((τ : ℝ) + (γ : ℝ)) * δ ≤ 1)
    (hStepIntra : 0 ≤ 1 - (3 / 2) * L ^ 2 * μ ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) -
      6 * L * μ * (τ : ℝ) - 6 * L ^ 2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ))
    (hStepLocal : 0 ≤ 1 - 3 * L ^ 2 * μ ^ 2 * (γ : ℝ) * ((γ : ℝ) - 1) -
      6 * L * μ * (γ : ℝ)) :
    ∫ ω, (F (idealMultiAirFed C μ τ γ (fun r i x ↦ AIntra r i x ω) (fun r x ↦ AInter r x ω)
      (fun _ _ _ _ v ↦ gradF v) (fun _ _ _ _ v ↦ gradF v) wInit T o y₀) - FStar) ∂P ≤
      (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ) ^ T * (F wInit - FStar) := by
  have he1 : ∀ r < T, ∀ i < τ, ∀ x ∈ C, ∫ ω, ((AIntra r i x ω).card : ℝ)⁻¹ ∂P ≤ 1 :=
    fun r hr i hi x hx ↦
      (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
        (integrable_const 1)
        (Filter.Eventually.of_forall fun ω ↦ inv_nat_le_one _)).trans_eq (by simp)
  have he2 : ∀ r < T, ∫ ω, (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ ∂P ≤ 1 :=
    fun r _ ↦ (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (integrable_const 1)
      (Filter.Eventually.of_forall fun ω ↦ inv_nat_le_one _)).trans_eq (by simp)
  have he3 : ∀ r < T, ∫ ω, (∑ x ∈ C, ((AInter r x ω).card : ℝ) ^ 2 /
      (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ) ^ 2) ∂P ≤ 1 := fun r _ ↦ by
    have hLe : ∀ ω, (∑ x ∈ C, ((AInter r x ω).card : ℝ) ^ 2 /
        (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ) ^ 2) ≤ 1 := fun ω ↦ by
      rw [← Finset.sum_div]
      refine div_le_one_of_le₀ ?_ (sq_nonneg _)
      have hSq : ∑ x ∈ C, ((AInter r x ω).card : ℝ) ^ 2 ≤
          (∑ x ∈ C, ((AInter r x ω).card : ℝ)) ^ 2 := by
        simpa using Finset.sum_sq_le_sq_sum_of_nonneg
          (fun x _ ↦ Nat.cast_nonneg (AInter r x ω).card)
      simpa [totalActiveDevices_apply] using hSq
    exact (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      (integrable_const 1) (Filter.Eventually.of_forall hLe)).trans_eq (by simp)
  have hDet := idealMultiAirFed_convergence (P := P) (C := C) (σ := 0) hC μ τ γ gradF
    (fun _ _ v _ ↦ gradF v) AIntra AInter (fun _ _ _ _ _ ↦ ()) (fun _ _ _ _ _ ↦ ()) wInit
    hLip hPL (fun _ _ ↦ hLip.continuous_grad.measurable.comp measurable_fst) hind hMeas
    one_pos (μΞ := fun _ _ ↦ Measure.dirac ()) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ ↦ memLp_const _) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp) T o ho y₀ hAIntraNE hAInterNE he1 he2 he3 hμ0 hContrPos hContrLe
    hStepIntra hStepLocal
  simpa only [multiAirFedErrorBracket_zero_noise, mul_zero, add_zero] using hDet

/-! ### Corollary 1: Single-Server Specialization (`C = {o}`) -/

/-- Simplified repaired additive error bracket for a single cluster `C = {o}` (`C = 1`). -/
noncomputable def singleClusterErrorBracket (L μ : ℝ) (τ γ : ℕ)
    (σ B eInvAo eInvSqAo vuo vdo : ℝ) : ℝ :=
  L ^ 2 * μ ^ 3 * (σ ^ 2 / B) * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) * eInvAo +
  L * μ ^ 2 * (σ ^ 2 / B) * (τ : ℝ) * eInvAo +
  L ^ 2 * μ ^ 3 * (σ ^ 2 / B) * ((γ : ℝ) * ((γ : ℝ) - 1) / 2) +
  L * μ ^ 2 * (σ ^ 2 / B) * (γ : ℝ) * eInvAo +
  eInvSqAo * (L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) +
    L * μ ^ 2 * (τ : ℝ) + L / 2) * vuo +
  eInvSqAo * (L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) +
    L * μ ^ 2 * (τ : ℝ) * eInvAo + 2 * L ^ 2 * μ * ((τ : ℝ) + (γ : ℝ)) +
    3 / 2 * L * eInvAo + 5 / 2 * L) * vdo

/-- Algebraic identity equating `multiAirFedErrorBracket` at `eInvA = eInvAo`, `eInvSqA = eInvSqAo`,
`eSqRatio = 1`, `vu = vuo`, `vd = vdo` with `singleClusterErrorBracket`. -/
theorem singleClusterErrorBracket_eq (L μ : ℝ) (τ γ : ℕ)
    (σ B eInvAo eInvSqAo vuo vdo : ℝ) :
    multiAirFedErrorBracket L μ τ γ σ B eInvAo eInvSqAo eInvAo eInvSqAo 1 vuo vdo vuo vdo =
      singleClusterErrorBracket L μ τ γ σ B eInvAo eInvSqAo vuo vdo := by
  simp only [multiAirFedErrorBracket_apply, singleClusterErrorBracket]
  ring

/-- At `C = 1`, the repaired inter-cluster MSE upper-bound factors agree identically with the
intra-cluster MSE upper-bound factors (`θb = θbo`). -/
theorem repairedSingleClusterMSE_eq (M : ℕ) (p θbo ρ Ψ β chInvMean : ℝ) :
    repairedInterUplinkMSEBound 1 M p θbo ρ Ψ = repairedIntraUplinkMSEBound M p θbo ρ Ψ ∧
    repairedInterDownlinkMSEBound 1 M p θbo ρ Ψ β chInvMean =
      repairedIntraDownlinkMSEBound M p θbo ρ Ψ β chInvMean := by
  simp [repairedInterUplinkMSEBound_apply, repairedIntraUplinkMSEBound_apply,
    repairedInterDownlinkMSEBound_apply, repairedIntraDownlinkMSEBound_apply]

/-- Corollary 1 (`\label{convergence1}`): Single-server specialization `C = {o}` (`C = 1`) of
Theorem 1. -/
theorem multiAirFed_convergence_single_cluster {d : ℕ} {Cluster : Type u₁} {Device : Type u₂}
    {Ξ : Type u₃} {Ω : Type*} [Finite Cluster] [Finite Device] [MeasurableSpace Ξ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (o : Cluster) (μ : ℝ) (τ γ : ℕ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gLoc : Cluster → Device → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (AIntra : ℕ → ℕ → Cluster → Ω → Finset Device) (AInter : ℕ → Cluster → Ω → Finset Device)
    (ξIntra ξLocal : ℕ → ℕ → Cluster → Device → Ω → Ξ)
    (εuIntra : ℕ → ℕ → Cluster → Ω → EuclideanSpace ℝ (Fin d))
    (εdIntra : ℕ → ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
    (εuInter : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (εdInter : ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
    (wInit : EuclideanSpace ℝ (Fin d))
    {L δ FStar σ B vuo vdo eInvAo eInvSqAo : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {μΞ : Cluster → Device → Measure Ξ}
    (hLip : TauCeti.HasLipschitzGrad L F gradF)
    (hPL : TauCeti.IsPolyakLojasiewicz δ FStar F gradF)
    (hgMeas : ∀ x y, Measurable (Function.uncurry (gLoc x y)))
    (hind : iIndepFun (multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter) P)
    (hMeas : ∀ s, Measurable (multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter s))
    (hB : 0 < B) (hVuo : 0 ≤ vuo) (hVdo : 0 ≤ vdo)
    (hξIntra : ∀ r' i x y, P.map (ξIntra r' i x y) = μΞ x y)
    (hξLocal : ∀ r' k x y, P.map (ξLocal r' k x y) = μΞ x y)
    (hgLp : ∀ x y w, MemLp (gLoc x y w) 2 (μΞ x y))
    (hgMean : ∀ x y w, ∫ z, gLoc x y w z ∂(μΞ x y) = gradF w)
    (hgVar : ∀ x y w, ∫ z, ‖gLoc x y w z - gradF w‖ ^ 2 ∂(μΞ x y) ≤ σ ^ 2 / B)
    (hErrUIntra : ∀ r' i x, MemLp (εuIntra r' i x) 2 P ∧ ∫ ω, εuIntra r' i x ω ∂P = 0 ∧
      ∫ ω, ‖εuIntra r' i x ω‖ ^ 2 ∂P ≤ vuo)
    (hErrDIntra : ∀ r' i x y, MemLp (εdIntra r' i x y) 2 P ∧ ∫ ω, εdIntra r' i x y ω ∂P = 0 ∧
      ∫ ω, ‖εdIntra r' i x y ω‖ ^ 2 ∂P ≤ vdo)
    (hErrUInter : ∀ r', MemLp (εuInter r') 2 P ∧ ∫ ω, εuInter r' ω ∂P = 0 ∧
      ∫ ω, ‖εuInter r' ω‖ ^ 2 ∂P ≤ vuo)
    (hErrDInter : ∀ r' x y, MemLp (εdInter r' x y) 2 P ∧ ∫ ω, εdInter r' x y ω ∂P = 0 ∧
      ∫ ω, ‖εdInter r' x y ω‖ ^ 2 ∂P ≤ vdo)
    (T : ℕ) (y₀ : Device)
    (hAIntraNE : ∀ r < T, ∀ i < τ, ∀ ω, (AIntra r i o ω).Nonempty)
    (hAInterNE : ∀ r < T, ∀ ω, (AInter r o ω).Nonempty)
    (heInvAo : ∀ r < T, ∀ i < τ, ∫ ω, ((AIntra r i o ω).card : ℝ)⁻¹ ∂P ≤ eInvAo)
    (heInvSqAo : ∀ r < T, ∀ i < τ, ∫ ω, (((AIntra r i o ω).card : ℝ) ^ 2)⁻¹ ∂P ≤ eInvSqAo)
    (heInvA : ∀ r < T, ∫ ω, ((AInter r o ω).card : ℝ)⁻¹ ∂P ≤ eInvAo)
    (heInvSqA : ∀ r < T, ∫ ω, (((AInter r o ω).card : ℝ) ^ 2)⁻¹ ∂P ≤ eInvSqAo)
    (hμ0 : 0 ≤ μ)
    (hContrPos : 0 < μ * ((τ : ℝ) + (γ : ℝ)) * δ)
    (hContrLe : μ * ((τ : ℝ) + (γ : ℝ)) * δ ≤ 1)
    (hStepIntra : 0 ≤ 1 - (3 / 2) * L ^ 2 * μ ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) -
      6 * L * μ * (τ : ℝ) - 6 * L ^ 2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ))
    (hStepLocal : 0 ≤ 1 - 3 * L ^ 2 * μ ^ 2 * (γ : ℝ) * ((γ : ℝ) - 1) -
      6 * L * μ * (γ : ℝ)) :
    let w := stochasticMultiAirFed ({o} : Finset Cluster) μ τ γ gLoc AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter wInit
    ∫ ω, (F (w T o y₀ ω) - FStar) ∂P ≤
      (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ) ^ T * (F wInit - FStar) +
      (1 - (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ) ^ T) / (μ * ((τ : ℝ) + (γ : ℝ)) * δ) *
        singleClusterErrorBracket L μ τ γ σ B eInvAo eInvSqAo vuo vdo := by
  have heTotInv : ∀ r < T,
      ∫ ω, (totalActiveDevices ({o} : Finset Cluster) (fun x ↦ AInter r x ω) : ℝ)⁻¹ ∂P ≤
        eInvAo := fun r hr ↦ by
    simpa [totalActiveDevices_apply] using heInvA r hr
  have heTotInvSq : ∀ r < T,
      ∫ ω, ((totalActiveDevices ({o} : Finset Cluster) (fun x ↦ AInter r x ω) : ℝ) ^ 2)⁻¹ ∂P ≤
        eInvSqAo := fun r hr ↦ by
    simpa [totalActiveDevices_apply] using heInvSqA r hr
  have heSq : ∀ r < T,
      ∫ ω, (∑ x ∈ ({o} : Finset Cluster), ((AInter r x ω).card : ℝ) ^ 2 /
        (totalActiveDevices ({o} : Finset Cluster) (fun x' ↦ AInter r x' ω) : ℝ) ^ 2) ∂P ≤ 1 :=
    fun r hr ↦ by
      have hOne : ∀ ω, (∑ x ∈ ({o} : Finset Cluster), ((AInter r x ω).card : ℝ) ^ 2 /
          (totalActiveDevices ({o} : Finset Cluster) (fun x' ↦ AInter r x' ω) : ℝ) ^ 2) = 1 :=
        fun ω ↦ by
          have hpos : ((AInter r o ω).card : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (hAInterNE r hr ω).card_pos.ne'
          rw [Finset.sum_singleton, totalActiveDevices_apply, Finset.sum_singleton,
            div_self (pow_ne_zero 2 hpos)]
      simp_rw [hOne]
      simp
  have hConv := multiAirFed_convergence (Finset.singleton_nonempty o) μ τ γ gradF gLoc AIntra AInter
    ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit hLip hPL hgMeas hind hMeas hB hVuo hVdo
    hVuo hVdo hξIntra hξLocal hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter T o
    (Finset.mem_singleton_self o) y₀
    (fun r hr i hi x hx ω ↦ by rw [Finset.mem_singleton.mp hx]; exact hAIntraNE r hr i hi ω)
    (fun r hr x hx ω ↦ by rw [Finset.mem_singleton.mp hx]; exact hAInterNE r hr ω)
    (fun r hr i hi x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact heInvAo r hr i hi)
    (fun r hr i hi x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact heInvSqAo r hr i hi)
    heTotInv heTotInvSq heSq hμ0 hContrPos hContrLe hStepIntra hStepLocal
  simpa only [singleClusterErrorBracket_eq] using hConv

/-! ### Corollary 2: Large-Cluster Asymptotic Limit (`C → ∞`) -/

/-- Limiting error bracket as the number of collaborating clusters `C → ∞` (`\label{convergence2}`),
retaining only the four intra-cluster/local gradient and intra-cluster communication error terms. -/
noncomputable def largeClusterLimitBracket (L μ : ℝ) (τ γ : ℕ)
    (σ B eInvAo eInvSqAo vuo vdo : ℝ) : ℝ :=
  L ^ 2 * μ ^ 3 * (σ ^ 2 / B) * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) * eInvAo +
  L ^ 2 * μ ^ 3 * (σ ^ 2 / B) * ((γ : ℝ) * ((γ : ℝ) - 1) / 2) +
  eInvSqAo * (L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ))) * vuo +
  eInvSqAo * (L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ))) * vdo

/-- Remark 11: In `largeClusterLimitBracket`, the scaling factors on the intra-cluster uplink error
`vuo` and downlink error `vdo` are identical, so swapping `vuo` and `vdo` preserves the bracket. -/
theorem largeClusterLimitBracket_symm_errors (L μ : ℝ) (τ γ : ℕ)
    (σ B eInvAo eInvSqAo vuo vdo : ℝ) :
    largeClusterLimitBracket L μ τ γ σ B eInvAo eInvSqAo vuo vdo =
      largeClusterLimitBracket L μ τ γ σ B eInvAo eInvSqAo vdo vuo := by
  simp only [largeClusterLimitBracket]; ring

/-- General asymptotic vanishing of the four inter-cluster/cardinality-weighted terms in
`multiAirFedErrorBracket`, converging to `largeClusterLimitBracket` as `C → ∞`. -/
theorem tendsto_multiAirFedErrorBracket_atTop (L μ : ℝ) (τ γ : ℕ) (σ B eInvAo eInvSqAo vuo vdo : ℝ)
    {eInvA eInvSqA eSqRatio vu vd : ℕ → ℝ}
    (hA : Tendsto eInvA atTop (nhds 0))
    (hR : Tendsto eSqRatio atTop (nhds 0))
    (hVu : Tendsto (fun C ↦ eInvSqA C * vu C) atTop (nhds 0))
    (hVd : Tendsto (fun C ↦ eInvSqA C * vd C) atTop (nhds 0))
    (hAVd : Tendsto (fun C ↦ eInvSqA C * eInvA C * vd C) atTop (nhds 0)) :
    Tendsto (fun C ↦ multiAirFedErrorBracket L μ τ γ σ B eInvAo eInvSqAo (eInvA C) (eInvSqA C)
        (eSqRatio C) vuo vdo (vu C) (vd C)) atTop
      (nhds (largeClusterLimitBracket L μ τ γ σ B eInvAo eInvSqAo vuo vdo)) := by
  have hDiff : (fun C ↦ multiAirFedErrorBracket L μ τ γ σ B eInvAo eInvSqAo (eInvA C) (eInvSqA C)
      (eSqRatio C) vuo vdo (vu C) (vd C)) =
      fun C ↦ largeClusterLimitBracket L μ τ γ σ B eInvAo eInvSqAo vuo vdo +
        (L * μ ^ 2 * (σ ^ 2 / B) * (τ : ℝ) * eInvAo * eSqRatio C +
        L * μ ^ 2 * (σ ^ 2 / B) * (γ : ℝ) * eInvA C +
        eInvSqAo * L * μ ^ 2 * (τ : ℝ) * vuo * eSqRatio C +
        eInvSqAo * L * μ ^ 2 * (τ : ℝ) * vdo * eInvA C +
        (L / 2) * (eInvSqA C * vu C) +
        (2 * L ^ 2 * μ * ((τ : ℝ) + (γ : ℝ)) + 5 / 2 * L) * (eInvSqA C * vd C) +
        (3 / 2 * L) * (eInvSqA C * eInvA C * vd C)) := by
    funext C
    simp only [multiAirFedErrorBracket_apply, largeClusterLimitBracket]
    ring
  rw [hDiff]
  have hLim : Tendsto (fun C ↦ largeClusterLimitBracket L μ τ γ σ B eInvAo eInvSqAo vuo vdo +
      (L * μ ^ 2 * (σ ^ 2 / B) * (τ : ℝ) * eInvAo * eSqRatio C +
      L * μ ^ 2 * (σ ^ 2 / B) * (γ : ℝ) * eInvA C +
      eInvSqAo * L * μ ^ 2 * (τ : ℝ) * vuo * eSqRatio C +
      eInvSqAo * L * μ ^ 2 * (τ : ℝ) * vdo * eInvA C +
      (L / 2) * (eInvSqA C * vu C) +
      (2 * L ^ 2 * μ * ((τ : ℝ) + (γ : ℝ)) + 5 / 2 * L) * (eInvSqA C * vd C) +
      (3 / 2 * L) * (eInvSqA C * eInvA C * vd C))) atTop
      (nhds (largeClusterLimitBracket L μ τ γ σ B eInvAo eInvSqAo vuo vdo +
        (L * μ ^ 2 * (σ ^ 2 / B) * (τ : ℝ) * eInvAo * 0 +
        L * μ ^ 2 * (σ ^ 2 / B) * (γ : ℝ) * 0 +
        eInvSqAo * L * μ ^ 2 * (τ : ℝ) * vuo * 0 +
        eInvSqAo * L * μ ^ 2 * (τ : ℝ) * vdo * 0 +
        (L / 2) * 0 +
        (2 * L ^ 2 * μ * ((τ : ℝ) + (γ : ℝ)) + 5 / 2 * L) * 0 +
        (3 / 2 * L) * 0))) :=
    tendsto_const_nhds.add
      (((((((tendsto_const_nhds.mul hR).add (tendsto_const_nhds.mul hA)).add
        (tendsto_const_nhds.mul hR)).add (tendsto_const_nhds.mul hA)).add
        (tendsto_const_nhds.mul hVu)).add (tendsto_const_nhds.mul hVd)).add
        (tendsto_const_nhds.mul hAVd))
  simpa only [mul_zero, add_zero] using hLim

/-- Under the conditioned cluster-Binomial active-device law and linear-in-`C` repaired MSE bounds,
the Theorem 1 error bracket converges to `largeClusterLimitBracket` as `C → ∞` even when `vu` and
`vd` grow linearly with `C`. -/
theorem tendsto_clusterBinomial_errorBracket (L μ : ℝ) (τ γ : ℕ) (σ B eInvAo eInvSqAo vuo vdo : ℝ)
    {M : ℕ} (hM : 1 ≤ M) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (dDim : ℕ) (θb ρ Ψ β chInvMean : ℝ) :
    let eInvA : ℕ → ℝ := fun C ↦ ∫ m, (∑ c : Fin (C + 1), (m c : ℝ))⁻¹ ∂(cond
      (clusterBinomialMeasure (C + 1) M p) (allClustersActiveSet (C + 1)))
    let eInvSqA : ℕ → ℝ := fun C ↦ ∫ m, ((∑ c : Fin (C + 1), (m c : ℝ)) ^ 2)⁻¹ ∂(cond
      (clusterBinomialMeasure (C + 1) M p) (allClustersActiveSet (C + 1)))
    let eSqRatio : ℕ → ℝ := fun C ↦ ∫ m, (∑ c : Fin (C + 1), (m c : ℝ) ^ 2 /
      (∑ c' : Fin (C + 1), (m c' : ℝ)) ^ 2) ∂(cond (clusterBinomialMeasure (C + 1) M p)
        (allClustersActiveSet (C + 1)))
    let vu : ℕ → ℝ := fun C ↦ (dDim : ℝ) * repairedInterUplinkMSEBound (C + 1) M (p : ℝ) θb ρ Ψ
    let vd : ℕ → ℝ := fun C ↦
      (dDim : ℝ) * repairedInterDownlinkMSEBound (C + 1) M (p : ℝ) θb ρ Ψ β chInvMean
    Tendsto (fun C ↦ multiAirFedErrorBracket L μ τ γ σ B eInvAo eInvSqAo (eInvA C) (eInvSqA C)
        (eSqRatio C) vuo vdo (vu C) (vd C)) atTop
      (nhds (largeClusterLimitBracket L μ τ γ σ B eInvAo eInvSqAo vuo vdo)) := by
  intro eInvA eInvSqA eSqRatio vu vd
  have hA := tendsto_cond_clusterBinomial_total_inv hM hp0 hp1
  have hR := tendsto_cond_clusterBinomial_sq_ratio hM hp0 hp1
  have hCE2 := tendsto_mul_cond_clusterBinomial_total_inv_sq hM hp0 hp1
  have hVuEq : (fun C ↦ eInvSqA C * vu C) =
      fun C ↦ ((dDim : ℝ) * θb ^ 2 * (condActiveMean M (p : ℝ) + Ψ / ρ)) *
        (((C + 1 : ℕ) : ℝ) * eInvSqA C) := by
    funext C; simp only [vu, repairedInterUplinkMSEBound_apply]; ring
  have hVdEq : (fun C ↦ eInvSqA C * vd C) =
      fun C ↦ ((dDim : ℝ) * θb ^ 2 * β * chInvMean * (condActiveMean M (p : ℝ) + Ψ / ρ)) *
        (((C + 1 : ℕ) : ℝ) * eInvSqA C) := by
    funext C; simp only [vd, repairedInterDownlinkMSEBound_apply]; ring
  have hVuLim : Tendsto (fun C ↦ eInvSqA C * vu C) atTop (nhds 0) := by
    rw [hVuEq]; simpa only [mul_zero] using tendsto_const_nhds.mul hCE2
  have hVdLim : Tendsto (fun C ↦ eInvSqA C * vd C) atTop (nhds 0) := by
    rw [hVdEq]; simpa only [mul_zero] using tendsto_const_nhds.mul hCE2
  have hAVdLim : Tendsto (fun C ↦ eInvSqA C * eInvA C * vd C) atTop (nhds 0) := by
    rw [show (fun C ↦ eInvSqA C * eInvA C * vd C) = fun C ↦ eInvA C * (eInvSqA C * vd C) from
      funext fun _ ↦ by ring]
    simpa only [mul_zero] using hA.mul hVdLim
  exact tendsto_multiAirFedErrorBracket_atTop L μ τ γ σ B eInvAo eInvSqAo vuo vdo hA hR hVuLim
    hVdLim hAVdLim

/-- Corollary 2 (`\label{convergence2}`): Asymptotic limit of the Theorem 1 multi-round optimality-
gap bound as `C → ∞` under `clusterBinomialMeasure` active-device scaling. -/
theorem multiAirFed_convergence_large_clusters {d : ℕ} (L μ : ℝ) (τ γ T : ℕ)
    (σ B eInvAo eInvSqAo vuo vdo δ initGap : ℝ)
    {M : ℕ} (hM : 1 ≤ M) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (θb ρ Ψ β chInvMean : ℝ) :
    let eInvA : ℕ → ℝ := fun C ↦ ∫ m, (∑ c : Fin (C + 1), (m c : ℝ))⁻¹ ∂(cond
      (clusterBinomialMeasure (C + 1) M p) (allClustersActiveSet (C + 1)))
    let eInvSqA : ℕ → ℝ := fun C ↦ ∫ m, ((∑ c : Fin (C + 1), (m c : ℝ)) ^ 2)⁻¹ ∂(cond
      (clusterBinomialMeasure (C + 1) M p) (allClustersActiveSet (C + 1)))
    let eSqRatio : ℕ → ℝ := fun C ↦ ∫ m, (∑ c : Fin (C + 1), (m c : ℝ) ^ 2 /
      (∑ c' : Fin (C + 1), (m c' : ℝ)) ^ 2) ∂(cond (clusterBinomialMeasure (C + 1) M p)
        (allClustersActiveSet (C + 1)))
    let vu : ℕ → ℝ := fun C ↦ (d : ℝ) * repairedInterUplinkMSEBound (C + 1) M (p : ℝ) θb ρ Ψ
    let vd : ℕ → ℝ := fun C ↦
      (d : ℝ) * repairedInterDownlinkMSEBound (C + 1) M (p : ℝ) θb ρ Ψ β chInvMean
    let c := μ * ((τ : ℝ) + (γ : ℝ)) * δ
    Tendsto (fun C ↦ (1 - c) ^ T * initGap + (1 - (1 - c) ^ T) / c *
        multiAirFedErrorBracket L μ τ γ σ B eInvAo eInvSqAo (eInvA C) (eInvSqA C) (eSqRatio C)
          vuo vdo (vu C) (vd C)) atTop
      (nhds ((1 - c) ^ T * initGap + (1 - (1 - c) ^ T) / c *
        largeClusterLimitBracket L μ τ γ σ B eInvAo eInvSqAo vuo vdo)) := by
  intro eInvA eInvSqA eSqRatio vu vd c
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul
    (tendsto_clusterBinomial_errorBracket L μ τ γ σ B eInvAo eInvSqAo vuo vdo hM hp0 hp1 d θb ρ Ψ
      β chInvMean))

end Papers.arxiv_2211_16162
