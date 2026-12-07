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

public import Papers.arxiv_2211_16162.LocalDriftBounds
public import Papers.arxiv_2211_16162.RoundNoise
import TauCeti.MeasureTheory.Function.L2Space

/-!
# One-Round Descent Inequality for Noisy `MultiAirFed`

Decomposes a single global round of `stochasticMultiAirFed` at a reference device `(o, y₀)` into
previous-round reference discrepancy, weighted intra-cluster and local drifts, and orthogonal
intra- and inter-cluster noise (`one_round_diff_eq`), and proves the repaired one-round expected
descent recurrence (`one_round_descent`) under $L$-smoothness and the Polyak-Łojasiewicz condition
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.16162».one_round_diff_eq`: pointwise 5-part decomposition of
  `w (r + 1) o y₀ ω - w r o y₀ ω`.
* `Papers.«arxiv-2211.16162».one_round_descent`: repaired one-round descent bound on
  `E[F (w (r + 1) o y₀) - FStar]` in terms of `(1 - μ (τ + γ) δ) E[F (w r o y₀) - FStar]` and
  `multiAirFedErrorBracket`.

## Source correspondence

* `MultiServerFL_Revised_arXiv.tex` (`arXiv:2211.16162v3`), Appendix A (`\label{update}`,
  `\label{lip}`, `\label{lipexp}`, `\label{finalstep}`).

## Formalization notes

* Appendix A omits cross-terms and factor-of-2/3 Young inequalities in `\label{lipexp}` and
  `\label{diffnorm}`, leading to weaker step-size conditions and smaller `vd` error coefficients;
  `one_round_descent` enforces the repaired step-size constraints and `multiAirFedErrorBracket`
  (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2211_16162

open MeasureTheory ProbabilityTheory BigOperators
open scoped RealInnerProductSpace

universe u₁ u₂ u₃

/-! ### Pointwise One-Round Decomposition -/

/-- Exact sample-wise decomposition of one global round of `stochasticMultiAirFed` at reference
device `(o, y₀)` into previous-round discrepancy, cumulative intra-cluster/local gradient drifts,
and zero-mean intra/inter-cluster round noise. -/
theorem one_round_diff_eq {d : ℕ} {Cluster Device Ξ Ω : Type*}
    {C : Finset Cluster} (hC : C.Nonempty) (μ : ℝ) (τ γ : ℕ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gLoc : Cluster → Device → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (AIntra : ℕ → ℕ → Cluster → Ω → Finset Device) (AInter : ℕ → Cluster → Ω → Finset Device)
    (ξIntra ξLocal : ℕ → ℕ → Cluster → Device → Ω → Ξ)
    (εuIntra : ℕ → ℕ → Cluster → Ω → EuclideanSpace ℝ (Fin d))
    (εdIntra : ℕ → ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
    (εuInter : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (εdInter : ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
    (wInit : EuclideanSpace ℝ (Fin d)) (r : ℕ) (o : Cluster) (y₀ : Device) (ω : Ω)
    (hAInterNE : ∀ x ∈ C, (AInter r x ω).Nonempty) :
    let w := stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit
    w (r + 1) o y₀ ω - w r o y₀ ω =
      roundPrevDisc C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
        wInit r o y₀ ω +
      (-μ • (roundIntraDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
          εuInter εdInter wInit r ω +
        roundLocalDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
          εdInter wInit r ω)) +
      roundIntraNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
        εdInter wInit r ω +
      roundInterNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
        εdInter wInit r o y₀ ω := by
  intro w
  let nv := slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
    εdInter wInit
  let wIntra := trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
    εdInter wInit r
  let wLoc := trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
    εdInter wInit r
  let Ntot : ℝ := totalActiveDevices C (fun x ↦ AInter r x ω)
  have hDiff : w (r + 1) o y₀ ω - w r o y₀ ω =
      -((μ * Ntot⁻¹) • ∑ x ∈ C, ((AInter r x ω).card : ℝ) • ∑ i ∈ Finset.range τ,
          intraClusterGradAvg (AIntra r i x ω)
            (fun y' ↦ gLoc x y' (wIntra i x y' ω) (ξIntra r i x y' ω)))
      - (μ * Ntot⁻¹) • ∑ x ∈ C, ∑ y ∈ AInter r x ω, ∑ k ∈ Finset.range γ,
          gLoc x y (wLoc k x y ω) (ξLocal r k x y ω)
      - (μ * Ntot⁻¹) • ∑ x ∈ C, ((AInter r x ω).card : ℝ) • ∑ i ∈ Finset.range τ,
          ((AIntra r i x ω).card : ℝ)⁻¹ • εuIntra r i x ω
      - (μ * Ntot⁻¹) • ∑ x ∈ C, ∑ y ∈ AInter r x ω, ∑ i ∈ Finset.range τ,
          ((AIntra r i x ω).card : ℝ)⁻¹ • εdIntra r i x y ω
      + Ntot⁻¹ • ∑ x ∈ C, ∑ y ∈ AInter r x ω, (w r x y ω - w r o y₀ ω)
      + Ntot⁻¹ • εuInter r ω + Ntot⁻¹ • εdInter r o y₀ ω := by
    let nma := noisyMultiAirFed C μ τ γ (fun r' i x ↦ AIntra r' i x ω)
      (fun r' x ↦ AInter r' x ω) (fun r' i x y v ↦ gLoc x y v (ξIntra r' i x y ω))
      (fun r' k x y v ↦ gLoc x y v (ξLocal r' k x y ω)) (fun r' i x ↦ εuIntra r' i x ω)
      (fun r' i x y ↦ εdIntra r' i x y ω) (fun r' ↦ εuInter r' ω)
      (fun r' x y ↦ εdInter r' x y ω) wInit
    have hwFn : ∀ t, (fun x' y' ↦ w t x' y' ω) = nma t := fun t ↦ funext fun x' ↦
      funext fun y' ↦ stochasticMultiAirFed_apply ..
    have hwPt : ∀ t x' y', w t x' y' ω = nma t x' y' := fun t x' y' ↦
      stochasticMultiAirFed_apply ..
    have hti : ∀ i x y', wIntra i x y' ω = noisyIntraIter μ (fun j x' ↦ AIntra r j x' ω)
        (fun j x' y'' v ↦ gLoc x' y'' v (ξIntra r j x' y'' ω)) (fun j x' ↦ εuIntra r j x' ω)
        (fun j x' y'' ↦ εdIntra r j x' y'' ω) (nma r) i x y' := fun i x y' ↦ by
      change noisyIntraIter μ (fun j x' ↦ AIntra r j x' ω)
          (fun j x' y'' v ↦ gLoc x' y'' v (ξIntra r j x' y'' ω)) (fun j x' ↦ εuIntra r j x' ω)
          (fun j x' y'' ↦ εdIntra r j x' y'' ω) (fun x' y'' ↦ w r x' y'' ω) i x y' = _
      rw [hwFn r]
    have htl : ∀ k x y, wLoc k x y ω = localDescentIter μ (fun m v ↦ gLoc x y v (ξLocal r m x y ω))
        (noisyIntraIter μ (fun j x' ↦ AIntra r j x' ω)
          (fun j x' y'' v ↦ gLoc x' y'' v (ξIntra r j x' y'' ω)) (fun j x' ↦ εuIntra r j x' ω)
          (fun j x' y'' ↦ εdIntra r j x' y'' ω) (nma r) τ x y) k := fun k x y ↦ by
      change localDescentIter μ (fun m v ↦ gLoc x y v (ξLocal r m x y ω))
          (wIntra τ x y ω) k = _
      rw [hti τ x y]
    simp_rw [hwPt, hti, htl]
    exact noisyMultiAirFed_succ_sub_ref hC μ τ γ (fun r' i x ↦ AIntra r' i x ω)
      (fun r' x ↦ AInter r' x ω) (fun r' i x y v ↦ gLoc x y v (ξIntra r' i x y ω))
      (fun r' k x y v ↦ gLoc x y v (ξLocal r' k x y ω)) (fun r' i x ↦ εuIntra r' i x ω)
      (fun r' i x y ↦ εdIntra r' i x y ω) (fun r' ↦ εuInter r' ω)
      (fun r' x y ↦ εdInter r' x y ω) wInit r hAInterNE o y₀
  have hIntraSplit :
      (∑ x ∈ C, ((AInter r x ω).card : ℝ) • ∑ i ∈ Finset.range τ,
        intraClusterGradAvg (AIntra r i x ω)
          (fun y' ↦ gLoc x y' (wIntra i x y' ω) (ξIntra r i x y' ω))) =
      (∑ x ∈ C, ((AInter r x ω).card : ℝ) • ∑ i ∈ Finset.range τ,
        intraClusterGradAvg (AIntra r i x ω) (fun y' ↦ gradF (wIntra i x y' ω))) +
      ∑ x ∈ C, ((AInter r x ω).card : ℝ) • ∑ i ∈ Finset.range τ,
        ((AIntra r i x ω).card : ℝ)⁻¹ • ∑ y' ∈ AIntra r i x ω, nv (.xiIntra r i x y') ω := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intraClusterGradAvg_apply, intraClusterGradAvg_apply, ← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    dsimp only [nv]
    rw [slotNoiseVal_xiIntra]
    exact (add_sub_cancel (gradF (wIntra i x y' ω)) _).symm
  have hLocalSplit :
      (∑ x ∈ C, ∑ y ∈ AInter r x ω, ∑ k ∈ Finset.range γ,
        gLoc x y (wLoc k x y ω) (ξLocal r k x y ω)) =
      (∑ x ∈ C, ∑ y ∈ AInter r x ω, ∑ k ∈ Finset.range γ, gradF (wLoc k x y ω)) +
      ∑ x ∈ C, ∑ y ∈ AInter r x ω, ∑ k ∈ Finset.range γ, nv (.xiLocal r k x y) ω := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [nv]
    rw [slotNoiseVal_xiLocal]
    exact (add_sub_cancel (gradF (wLoc k x y ω)) _).symm
  rw [hDiff, hIntraSplit, hLocalSplit]
  simp only [roundPrevDisc_apply, roundIntraDrift_apply, roundLocalDrift_apply,
    roundIntraNoise_apply, roundInterNoise_apply, intraStepGradDrift_apply, nv, w, wIntra, wLoc,
    Ntot, slotNoiseVal_errUIntra, slotNoiseVal_errDIntra, slotNoiseVal_errUInter,
    slotNoiseVal_errDInter]
  simp only [smul_add, smul_smul, neg_mul, neg_smul]
  simp only [mul_comm μ]
  abel

/-! ### One-Round Descent Recurrence -/

/-- Repaired one-round expected descent bound for `stochasticMultiAirFed` at reference device
`(o, y₀)` under `L`-smoothness, the Polyak-Łojasiewicz condition, chronological slot independence,
and the repaired step-size constraints. -/
theorem one_round_descent {d : ℕ} {Cluster : Type u₁} {Device : Type u₂} {Ξ : Type u₃} {Ω : Type*}
    [Finite Cluster] [Finite Device] [MeasurableSpace Ξ] [MeasurableSpace Ω]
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
    (r : ℕ) (o : Cluster) (ho : o ∈ C) (y₀ : Device)
    (hAIntraNE : ∀ i < τ, ∀ x ∈ C, ∀ ω, (AIntra r i x ω).Nonempty)
    (hAInterNE : ∀ s ≤ r, ∀ x ∈ C, ∀ ω, (AInter s x ω).Nonempty)
    (heInvAo : ∀ i < τ, ∀ x ∈ C, ∫ ω, ((AIntra r i x ω).card : ℝ)⁻¹ ∂P ≤ eInvAo)
    (heInvSqAo : ∀ i < τ, ∀ x ∈ C, ∫ ω, (((AIntra r i x ω).card : ℝ) ^ 2)⁻¹ ∂P ≤ eInvSqAo)
    (heInvA : ∫ ω, (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ ∂P ≤ eInvA)
    (heInvSqA : ∀ s ≤ r, ∫ ω, ((totalActiveDevices C (fun x ↦ AInter s x ω) : ℝ) ^ 2)⁻¹
      ∂P ≤ eInvSqA)
    (heSqRatio : ∫ ω, (∑ x ∈ C, ((AInter r x ω).card : ℝ) ^ 2 /
      (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ) ^ 2) ∂P ≤ eSqRatio)
    (hμ0 : 0 ≤ μ)
    (hStepIntra : 0 ≤ 1 - (3 / 2) * L ^ 2 * μ ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) -
      6 * L * μ * (τ : ℝ) - 6 * L ^ 2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ))
    (hStepLocal : 0 ≤ 1 - 3 * L ^ 2 * μ ^ 2 * (γ : ℝ) * ((γ : ℝ) - 1) -
      6 * L * μ * (γ : ℝ)) :
    let w := stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit
    ∫ ω, (F (w (r + 1) o y₀ ω) - FStar) ∂P ≤
      (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ) * ∫ ω, (F (w r o y₀ ω) - FStar) ∂P +
        multiAirFedErrorBracket L μ τ γ σ B eInvAo eInvSqAo eInvA eInvSqA eSqRatio vuo vdo vu
          vd := by
  intro w
  let Z := multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra εdIntra
    εuInter εdInter
  let disc := roundPrevDisc C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
    εdInter wInit r o y₀
  let dIntra := roundIntraDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
    εuInter εdInter wInit r
  let dLocal := roundLocalDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
    εuInter εdInter wInit r
  let nIntra := roundIntraNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
    εuInter εdInter wInit r
  let nInter := roundInterNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
    εuInter εdInter wInit r o y₀
  let gIntra := roundIntraGradNormSq C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
    εdIntra εuInter εdInter wInit r
  let gLocal := roundLocalGradNormSq C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
    εdIntra εuInter εdInter wInit r
  let gw : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ gradF (w r o y₀ ω)
  let driftTerm : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ -μ • (dIntra ω + dLocal ω)
  let preInter : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ disc ω + driftTerm ω + nIntra ω
  let stepDiff : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ preInter ω + nInter ω
  have hStepEq : ∀ ω, w (r + 1) o y₀ ω - w r o y₀ ω = stepDiff ω := fun ω ↦
    one_round_diff_eq hC μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit r o y₀ ω (fun x hx ↦ hAInterNE r le_rfl x hx ω)
  have heInvSqA0 : 0 ≤ eInvSqA :=
    (integral_nonneg fun _ ↦ inv_nonneg.mpr (sq_nonneg _)).trans (heInvSqA r le_rfl)
  have hRegR := trajectory_regularity C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
    εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal
    hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r
  have hRegR1 := trajectory_regularity C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
    εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal
    hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter (r + 1)
  have hIReg := regularity_roundIntraDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
    εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal
    hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r
  have hLReg := regularity_roundLocalDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
    εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal
    hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r
  have hNoise := roundNoiseVec_orth_and_bounds C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
    εuIntra εdIntra εuInter εdInter wInit hC hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra
    hξLocal hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r o y₀ hAIntraNE
    (hAInterNE r le_rfl) heInvAo heInvSqAo heInvA (heInvSqA r le_rfl) heSqRatio
  have hDisc := disc_orth_and_sq_bound C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
    εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal
    hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter hC r ho y₀ hAInterNE heInvA
    heInvSqA
  have hIntraInner := intra_drift_inner_bound C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
    εuIntra εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra
    hξLocal hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter hC r o y₀ hAIntraNE
    (hAInterNE r le_rfl) heInvAo heInvSqAo heInvSqA0 (fun s hs ↦ heInvSqA s hs.le) hμ0
  have hLocalInner := local_drift_inner_bound C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
    εuIntra εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra
    hξLocal hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter hC r o y₀ hAIntraNE
    (hAInterNE r le_rfl) heInvAo heInvSqAo heInvSqA0 (fun s hs ↦ heInvSqA s hs.le) hμ0
  have hDiscLp : MemLp disc 2 P := memLp_roundPrevDisc C μ τ γ gradF gLoc AIntra AInter ξIntra
    ξLocal εuIntra εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd
    hξIntra hξLocal hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r o y₀
  have hDiscAd : AdaptedBefore Z τ γ (r * (2 * τ + γ + 3)) true disc :=
    adaptedBefore_roundPrevDisc C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal hgLp
      hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r o y₀
  have hgwLp : MemLp gw 2 P := memLp_grad_comp hLip (hRegR.1 o y₀).memLp
  have hgwAd : AdaptedBefore Z τ γ (r * (2 * τ + γ + 3)) true gw :=
    adaptedBefore_comp hLip.continuous_grad.measurable (hRegR.1 o y₀).adaptedBefore.allowTrue
  have hDriftLp : MemLp driftTerm 2 P := (hIReg.1.add hLReg.1).const_smul (-μ)
  have hPreLp : MemLp preInter 2 P := (hDiscLp.add hDriftLp).add hNoise.1
  have hStepLp : MemLp stepDiff 2 P := hPreLp.add hNoise.2.1
  have hDriftAd : AdaptedBefore Z τ γ (r * (2 * τ + γ + 3) + 2 * τ + γ + 1) true driftTerm :=
    adaptedBefore_comp (continuous_const_smul (-μ)).measurable
      (adaptedBefore_comp₂ continuous_add.measurable
        (hIReg.2.1.mono (by omega) id) hLReg.2.1)
  have hPreAd : AdaptedBefore Z τ γ (r * (2 * τ + γ + 3) + 2 * τ + γ + 1) true preInter :=
    adaptedBefore_comp₂ continuous_add.measurable
      (adaptedBefore_comp₂ continuous_add.measurable
        (hDiscAd.mono (by omega) id) hDriftAd)
      (hNoise.2.2.2.1.mono (by omega) id)
  have hOrthGNIntra : ∫ ω, ⟪gw ω, nIntra ω⟫ ∂P = 0 := hNoise.2.2.2.2.1 hgwLp hgwAd
  have hOrthGNInter : ∫ ω, ⟪gw ω, nInter ω⟫ ∂P = 0 :=
    hNoise.2.2.2.2.2.1 hgwLp (hgwAd.mono (by omega) id)
  have hOrthDNIntra : ∫ ω, ⟪disc ω, nIntra ω⟫ ∂P = 0 := hNoise.2.2.2.2.1 hDiscLp hDiscAd
  have hOrthPreNInter : ∫ ω, ⟪preInter ω, nInter ω⟫ ∂P = 0 :=
    hNoise.2.2.2.2.2.1 hPreLp hPreAd
  have hObjRInt : Integrable (fun ω ↦ F (w r o y₀ ω) - FStar) P :=
    (integrable_obj_comp hLip (hRegR.1 o y₀).memLp).sub (integrable_const FStar)
  have hObjR1Int : Integrable (fun ω ↦ F (w (r + 1) o y₀ ω) - FStar) P :=
    (integrable_obj_comp hLip (hRegR1.1 o y₀).memLp).sub (integrable_const FStar)
  have hInnInt : Integrable (fun ω ↦ ⟪gw ω, stepDiff ω⟫) P :=
    hgwLp.integrable_inner (𝕜 := ℝ) hStepLp
  have hSqInt : Integrable (fun ω ↦ (L / 2) * ‖stepDiff ω‖ ^ 2) P :=
    (hStepLp.integrable_norm_pow (by norm_num)).const_mul (L / 2)
  have hSmoothPt : ∀ ω, F (w (r + 1) o y₀ ω) - FStar ≤
      (F (w r o y₀ ω) - FStar) + ⟪gw ω, stepDiff ω⟫ + (L / 2) * ‖stepDiff ω‖ ^ 2 := fun ω ↦ by
    have hL := hLip.apply_le_add_inner_add_div_norm_sq (w r o y₀ ω) (w (r + 1) o y₀ ω)
    rw [hStepEq ω] at hL
    linarith
  have hInt1 : ∫ ω, (F (w (r + 1) o y₀ ω) - FStar) ∂P ≤
      ∫ ω, (F (w r o y₀ ω) - FStar) ∂P + ∫ ω, ⟪gw ω, stepDiff ω⟫ ∂P +
        (L / 2) * ∫ ω, ‖stepDiff ω‖ ^ 2 ∂P := by
    have h12 : Integrable (fun ω ↦ (F (w r o y₀ ω) - FStar) + ⟪gw ω, stepDiff ω⟫) P :=
      hObjRInt.add hInnInt
    have h123 : Integrable (fun ω ↦ (F (w r o y₀ ω) - FStar + ⟪gw ω, stepDiff ω⟫) +
        (L / 2) * ‖stepDiff ω‖ ^ 2) P := h12.add hSqInt
    refine (integral_mono hObjR1Int h123 hSmoothPt).trans_eq ?_
    rw [integral_add h12 hSqInt, integral_add hObjRInt hInnInt, integral_const_mul]
  have hInnEq : ∫ ω, ⟪gw ω, stepDiff ω⟫ ∂P =
      ∫ ω, ⟪gw ω, disc ω⟫ ∂P + (-μ * ∫ ω, ⟪gw ω, dIntra ω⟫ ∂P) +
        (-μ * ∫ ω, ⟪gw ω, dLocal ω⟫ ∂P) := by
    have hiD : Integrable (fun ω ↦ ⟪gw ω, disc ω⟫) P := hgwLp.integrable_inner (𝕜 := ℝ) hDiscLp
    have hiI : Integrable (fun ω ↦ (-μ) * ⟪gw ω, dIntra ω⟫) P :=
      (hgwLp.integrable_inner (𝕜 := ℝ) hIReg.1).const_mul (-μ)
    have hiL : Integrable (fun ω ↦ (-μ) * ⟪gw ω, dLocal ω⟫) P :=
      (hgwLp.integrable_inner (𝕜 := ℝ) hLReg.1).const_mul (-μ)
    have hiIL : Integrable (fun ω ↦ (-μ) * ⟪gw ω, dIntra ω⟫ + (-μ) * ⟪gw ω, dLocal ω⟫) P :=
      hiI.add hiL
    have hiDIL : Integrable
        (fun ω ↦ ⟪gw ω, disc ω⟫ + ((-μ) * ⟪gw ω, dIntra ω⟫ + (-μ) * ⟪gw ω, dLocal ω⟫)) P :=
      hiD.add hiIL
    have hiNI : Integrable (fun ω ↦ ⟪gw ω, nIntra ω⟫) P :=
      hgwLp.integrable_inner (𝕜 := ℝ) hNoise.1
    have hiNE : Integrable (fun ω ↦ ⟪gw ω, nInter ω⟫) P :=
      hgwLp.integrable_inner (𝕜 := ℝ) hNoise.2.1
    have hiN : Integrable (fun ω ↦ ⟪gw ω, nIntra ω⟫ + ⟪gw ω, nInter ω⟫) P := hiNI.add hiNE
    have hPt : (fun ω ↦ ⟪gw ω, stepDiff ω⟫) = fun ω ↦
        (⟪gw ω, disc ω⟫ + ((-μ) * ⟪gw ω, dIntra ω⟫ + (-μ) * ⟪gw ω, dLocal ω⟫)) +
          (⟪gw ω, nIntra ω⟫ + ⟪gw ω, nInter ω⟫) := funext fun ω ↦ by
      dsimp only [stepDiff, preInter, driftTerm]
      simp only [inner_add_right, inner_smul_right]
      ring
    rw [hPt, integral_add hiDIL hiN, integral_add hiD hiIL, integral_add hiI hiL,
      integral_add hiNI hiNE, integral_const_mul, integral_const_mul, hOrthGNIntra, hOrthGNInter,
      add_zero, add_zero, add_assoc]
  have hSqStep : ∫ ω, ‖stepDiff ω‖ ^ 2 ∂P =
      ∫ ω, ‖preInter ω‖ ^ 2 ∂P + ∫ ω, ‖nInter ω‖ ^ 2 ∂P := by
    have hiP : Integrable (fun ω ↦ ‖preInter ω‖ ^ 2) P := hPreLp.integrable_norm_pow (by norm_num)
    have hiN : Integrable (fun ω ↦ ‖nInter ω‖ ^ 2) P :=
      hNoise.2.1.integrable_norm_pow (by norm_num)
    have hiPN : Integrable (fun ω ↦ ‖preInter ω‖ ^ 2 + ‖nInter ω‖ ^ 2) P := hiP.add hiN
    have hPt : (fun ω ↦ ‖stepDiff ω‖ ^ 2) =
        fun ω ↦ (‖preInter ω‖ ^ 2 + ‖nInter ω‖ ^ 2) + 2 * ⟪preInter ω, nInter ω⟫ :=
      funext fun ω ↦ by dsimp only [stepDiff]; rw [norm_add_sq_real]; ring
    rw [hPt, integral_add hiPN ((hPreLp.integrable_inner (𝕜 := ℝ) hNoise.2.1).const_mul 2),
      integral_add hiP hiN, integral_const_mul, hOrthPreNInter, mul_zero, add_zero]
  have hPreBound := integral_norm_add_three_sq_le_of_orth hDiscLp hDriftLp hNoise.1 hOrthDNIntra
  have hDriftSqBound : ∫ ω, ‖driftTerm ω‖ ^ 2 ∂P ≤
      2 * μ ^ 2 * (τ : ℝ) * ∫ ω, gIntra ω ∂P + 2 * μ ^ 2 * (γ : ℝ) * ∫ ω, gLocal ω ∂P := by
    have hiI : Integrable (fun ω ↦ 2 * μ ^ 2 * (τ : ℝ) * gIntra ω) P :=
      hIReg.2.2.const_mul _
    have hiL : Integrable (fun ω ↦ 2 * μ ^ 2 * (γ : ℝ) * gLocal ω) P :=
      hLReg.2.2.const_mul _
    have hiIL : Integrable (fun ω ↦ 2 * μ ^ 2 * (τ : ℝ) * gIntra ω +
        2 * μ ^ 2 * (γ : ℝ) * gLocal ω) P := hiI.add hiL
    have hPt : ∀ ω, ‖driftTerm ω‖ ^ 2 ≤
        2 * μ ^ 2 * (τ : ℝ) * gIntra ω + 2 * μ ^ 2 * (γ : ℝ) * gLocal ω := fun ω ↦ by
      dsimp only [driftTerm]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, abs_neg, sq_abs]
      have hTwo : ‖dIntra ω + dLocal ω‖ ^ 2 ≤ 2 * ‖dIntra ω‖ ^ 2 + 2 * ‖dLocal ω‖ ^ 2 := by
        linarith [norm_add_sq_real (dIntra ω) (dLocal ω),
          norm_sub_sq_real (dIntra ω) (dLocal ω), sq_nonneg ‖dIntra ω - dLocal ω‖]
      have hI1 := norm_roundIntraDrift_sq_le C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
        εuIntra εdIntra εuInter εdInter wInit hC r ω
        (fun i hi x hx ↦ hAIntraNE i hi x hx ω) (fun x hx ↦ hAInterNE r le_rfl x hx ω)
      have hL1 := norm_roundLocalDrift_sq_le C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
        εuIntra εdIntra εuInter εdInter wInit hC r ω (fun x hx ↦ hAInterNE r le_rfl x hx ω)
      have hI2 : ‖dIntra ω‖ ^ 2 ≤ (τ : ℝ) * gIntra ω := hI1
      have hL2 : ‖dLocal ω‖ ^ 2 ≤ (γ : ℝ) * gLocal ω := hL1
      nlinarith [sq_nonneg μ]
    refine (integral_mono (hDriftLp.integrable_norm_pow (by norm_num)) hiIL hPt).trans_eq ?_
    rw [integral_add hiI hiL, integral_const_mul, integral_const_mul]
  have hL0 : 0 ≤ L := hLip.nonneg
  have hSqFinal : (L / 2) * ∫ ω, ‖stepDiff ω‖ ^ 2 ∂P ≤
      L * ((eInvA + 1) * eInvSqA * vd) +
      3 * L * μ ^ 2 * (τ : ℝ) * ∫ ω, gIntra ω ∂P +
      3 * L * μ ^ 2 * (γ : ℝ) * ∫ ω, gLocal ω ∂P +
      L * (μ ^ 2 * (σ ^ 2 / B) * (τ : ℝ) * eInvAo * eSqRatio +
        μ ^ 2 * (σ ^ 2 / B) * (γ : ℝ) * eInvA + μ ^ 2 * (τ : ℝ) * eSqRatio * eInvSqAo * vuo +
        μ ^ 2 * (τ : ℝ) * eInvA * eInvSqAo * vdo) +
      (L / 2) * (eInvSqA * vu + eInvSqA * vd) := by
    rw [hSqStep]
    have hPreComb : ∫ ω, ‖preInter ω‖ ^ 2 ∂P ≤
        2 * ((eInvA + 1) * eInvSqA * vd) +
        3 * (2 * μ ^ 2 * (τ : ℝ) * ∫ ω, gIntra ω ∂P +
          2 * μ ^ 2 * (γ : ℝ) * ∫ ω, gLocal ω ∂P) +
        2 * (μ ^ 2 * (σ ^ 2 / B) * (τ : ℝ) * eInvAo * eSqRatio +
          μ ^ 2 * (σ ^ 2 / B) * (γ : ℝ) * eInvA + μ ^ 2 * (τ : ℝ) * eSqRatio * eInvSqAo * vuo +
          μ ^ 2 * (τ : ℝ) * eInvA * eInvSqAo * vdo) := by
      have hP1 : ∫ ω, ‖preInter ω‖ ^ 2 ∂P ≤ 2 * ∫ ω, ‖disc ω‖ ^ 2 ∂P +
          3 * ∫ ω, ‖driftTerm ω‖ ^ 2 ∂P + 2 * ∫ ω, ‖nIntra ω‖ ^ 2 ∂P := hPreBound
      have hA : 2 * ∫ ω, ‖disc ω‖ ^ 2 ∂P ≤ 2 * ((eInvA + 1) * eInvSqA * vd) :=
        mul_le_mul_of_nonneg_left hDisc.1 (by norm_num)
      have hB' : 3 * ∫ ω, ‖driftTerm ω‖ ^ 2 ∂P ≤
          3 * (2 * μ ^ 2 * (τ : ℝ) * ∫ ω, gIntra ω ∂P + 2 * μ ^ 2 * (γ : ℝ) * ∫ ω, gLocal ω ∂P) :=
        mul_le_mul_of_nonneg_left hDriftSqBound (by norm_num)
      have hC' : 2 * ∫ ω, ‖nIntra ω‖ ^ 2 ∂P ≤
          2 * (μ ^ 2 * (σ ^ 2 / B) * (τ : ℝ) * eInvAo * eSqRatio +
            μ ^ 2 * (σ ^ 2 / B) * (γ : ℝ) * eInvA +
            μ ^ 2 * (τ : ℝ) * eSqRatio * eInvSqAo * vuo +
            μ ^ 2 * (τ : ℝ) * eInvA * eInvSqAo * vdo) :=
        mul_le_mul_of_nonneg_left hNoise.2.2.2.2.2.2.1 (by norm_num)
      exact hP1.trans (add_le_add (add_le_add hA hB') hC')
    have hTot : ∫ ω, ‖preInter ω‖ ^ 2 ∂P + ∫ ω, ‖nInter ω‖ ^ 2 ∂P ≤
        (2 * ((eInvA + 1) * eInvSqA * vd) +
          3 * (2 * μ ^ 2 * (τ : ℝ) * ∫ ω, gIntra ω ∂P +
            2 * μ ^ 2 * (γ : ℝ) * ∫ ω, gLocal ω ∂P) +
          2 * (μ ^ 2 * (σ ^ 2 / B) * (τ : ℝ) * eInvAo * eSqRatio +
            μ ^ 2 * (σ ^ 2 / B) * (γ : ℝ) * eInvA +
            μ ^ 2 * (τ : ℝ) * eSqRatio * eInvSqAo * vuo +
            μ ^ 2 * (τ : ℝ) * eInvA * eInvSqAo * vdo)) +
        (eInvSqA * vu + eInvSqA * vd) := add_le_add hPreComb hNoise.2.2.2.2.2.2.2
    exact (mul_le_mul_of_nonneg_left hTot (by positivity)).trans_eq (by ring)
  have hPLInt : 2 * δ * ∫ ω, (F (w r o y₀ ω) - FStar) ∂P ≤ ∫ ω, ‖gw ω‖ ^ 2 ∂P := by
    have h1 := integral_mono (hObjRInt.const_mul (2 * δ))
      (hgwLp.integrable_norm_pow (by norm_num)) (fun ω ↦ hPL.two_mul_sub_le_norm_sq (w r o y₀ ω))
    simpa only [integral_const_mul] using h1
  have hPLScaled : -(μ * ((τ : ℝ) + (γ : ℝ)) / 2) * ∫ ω, ‖gw ω‖ ^ 2 ∂P ≤
      -(μ * ((τ : ℝ) + (γ : ℝ)) * δ) * ∫ ω, (F (w r o y₀ ω) - FStar) ∂P := by
    have hNeg : -(μ * ((τ : ℝ) + (γ : ℝ)) / 2) ≤ 0 := neg_nonpos.mpr (by positivity)
    calc -(μ * ((τ : ℝ) + (γ : ℝ)) / 2) * ∫ ω, ‖gw ω‖ ^ 2 ∂P
      _ ≤ -(μ * ((τ : ℝ) + (γ : ℝ)) / 2) * (2 * δ * ∫ ω, (F (w r o y₀ ω) - FStar) ∂P) :=
          mul_le_mul_of_nonpos_left hPLInt hNeg
      _ = -(μ * ((τ : ℝ) + (γ : ℝ)) * δ) * ∫ ω, (F (w r o y₀ ω) - FStar) ∂P := by ring
  have hGI0 : 0 ≤ ∫ ω, gIntra ω ∂P :=
    integral_nonneg fun ω ↦ roundIntraGradNormSq_nonneg ..
  have hGL0 : 0 ≤ ∫ ω, gLocal ω ∂P :=
    integral_nonneg fun ω ↦ roundLocalGradNormSq_nonneg ..
  have hDropIntra :
      (-(μ / 2) + (3 / 4) * L ^ 2 * μ ^ 3 * (τ : ℝ) * ((τ : ℝ) - 1) +
        3 * L ^ 2 * μ ^ 3 * (τ : ℝ) * (γ : ℝ) + 3 * L * μ ^ 2 * (τ : ℝ)) *
        ∫ ω, gIntra ω ∂P ≤ 0 := by
    have hEq : -(μ / 2) + (3 / 4) * L ^ 2 * μ ^ 3 * (τ : ℝ) * ((τ : ℝ) - 1) +
        3 * L ^ 2 * μ ^ 3 * (τ : ℝ) * (γ : ℝ) + 3 * L * μ ^ 2 * (τ : ℝ) =
        -(μ / 2) * (1 - (3 / 2) * L ^ 2 * μ ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) -
          6 * L * μ * (τ : ℝ) - 6 * L ^ 2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ)) := by ring
    rw [hEq]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hStepIntra)
      hGI0
  have hDropLocal :
      (-(μ / 2) + (3 / 2) * L ^ 2 * μ ^ 3 * (γ : ℝ) * ((γ : ℝ) - 1) +
        3 * L * μ ^ 2 * (γ : ℝ)) * ∫ ω, gLocal ω ∂P ≤ 0 := by
    have hEq : -(μ / 2) + (3 / 2) * L ^ 2 * μ ^ 3 * (γ : ℝ) * ((γ : ℝ) - 1) +
        3 * L * μ ^ 2 * (γ : ℝ) =
        -(μ / 2) * (1 - 3 * L ^ 2 * μ ^ 2 * (γ : ℝ) * ((γ : ℝ) - 1) -
          6 * L * μ * (γ : ℝ)) := by ring
    rw [hEq]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hStepLocal)
      hGL0
  have hInnTot : ∫ ω, ⟪gw ω, stepDiff ω⟫ ∂P ≤
      (L / 2 * eInvSqA * vd + L / 2 * (eInvA + 1) * eInvSqA * vd) +
      (-(μ * (τ : ℝ) / 2) * ∫ ω, ‖gw ω‖ ^ 2 ∂P - μ / 2 * ∫ ω, gIntra ω ∂P +
        (3 / 4) * L ^ 2 * μ ^ 3 * (τ : ℝ) * ((τ : ℝ) - 1) * ∫ ω, gIntra ω ∂P +
        L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2) * (σ ^ 2 / B * eInvAo +
          eInvSqAo * (vuo + vdo)) +
        2 * L ^ 2 * μ * (τ : ℝ) * eInvSqA * vd) +
      (-(μ * (γ : ℝ) / 2) * ∫ ω, ‖gw ω‖ ^ 2 ∂P - μ / 2 * ∫ ω, gLocal ω ∂P +
        3 * L ^ 2 * μ ^ 3 * (τ : ℝ) * (γ : ℝ) * ∫ ω, gIntra ω ∂P +
        (3 / 2) * L ^ 2 * μ ^ 3 * (γ : ℝ) * ((γ : ℝ) - 1) * ∫ ω, gLocal ω ∂P +
        L ^ 2 * μ ^ 3 * ((τ : ℝ) * (γ : ℝ)) * (σ ^ 2 / B * eInvAo + eInvSqAo * (vuo + vdo)) +
        L ^ 2 * μ ^ 3 * ((γ : ℝ) * ((γ : ℝ) - 1) / 2) * (σ ^ 2 / B) +
        2 * L ^ 2 * μ * (γ : ℝ) * eInvSqA * vd) :=
    hInnEq.symm ▸ add_le_add (add_le_add hDisc.2 hIntraInner) hLocalInner
  calc ∫ ω, (F (w (r + 1) o y₀ ω) - FStar) ∂P
    _ ≤ ∫ ω, (F (w r o y₀ ω) - FStar) ∂P + ∫ ω, ⟪gw ω, stepDiff ω⟫ ∂P +
          (L / 2) * ∫ ω, ‖stepDiff ω‖ ^ 2 ∂P := hInt1
    _ ≤ ∫ ω, (F (w r o y₀ ω) - FStar) ∂P + _ + _ :=
          add_le_add (add_le_add le_rfl hInnTot) hSqFinal
    _ = ∫ ω, (F (w r o y₀ ω) - FStar) ∂P +
          (-(μ * ((τ : ℝ) + (γ : ℝ)) / 2) * ∫ ω, ‖gw ω‖ ^ 2 ∂P) +
          ((-(μ / 2) + (3 / 4) * L ^ 2 * μ ^ 3 * (τ : ℝ) * ((τ : ℝ) - 1) +
            3 * L ^ 2 * μ ^ 3 * (τ : ℝ) * (γ : ℝ) + 3 * L * μ ^ 2 * (τ : ℝ)) *
            ∫ ω, gIntra ω ∂P) +
          ((-(μ / 2) + (3 / 2) * L ^ 2 * μ ^ 3 * (γ : ℝ) * ((γ : ℝ) - 1) +
            3 * L * μ ^ 2 * (γ : ℝ)) * ∫ ω, gLocal ω ∂P) +
          multiAirFedErrorBracket L μ τ γ σ B eInvAo eInvSqAo eInvA eInvSqA eSqRatio vuo vdo vu
            vd := by rw [multiAirFedErrorBracket_apply]; ring
    _ ≤ ∫ ω, (F (w r o y₀ ω) - FStar) ∂P +
          (-(μ * ((τ : ℝ) + (γ : ℝ)) * δ) * ∫ ω, (F (w r o y₀ ω) - FStar) ∂P) + 0 + 0 +
          multiAirFedErrorBracket L μ τ γ σ B eInvAo eInvSqAo eInvA eInvSqA eSqRatio vuo vdo vu
            vd :=
          add_le_add (add_le_add (add_le_add (add_le_add le_rfl hPLScaled) hDropIntra) hDropLocal)
            le_rfl
    _ = (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ) * ∫ ω, (F (w r o y₀ ω) - FStar) ∂P +
          multiAirFedErrorBracket L μ τ γ σ B eInvAo eInvSqAo eInvA eInvSqA eSqRatio vuo vdo vu
            vd := by ring


end Papers.arxiv_2211_16162
