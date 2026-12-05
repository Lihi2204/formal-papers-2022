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

public import Papers.arxiv_2211_16162.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Idealized and Noisy `MultiAirFed` Dynamics and Random-Draw Slot Family

Two-level `MultiAirFed` gradient/model recursions (both the idealized Algorithm 1 recursion and
the noisy wireless over-the-air recursion), exact reference-device global-round update identity,
and the dependent primitive random-draw family `multiAirFedPrimitiveDraw`.

## Main declarations

* `Papers.«arxiv-2211.16162».idealIntraIter`, `idealGlobalRound`, `idealMultiAirFed`:
  error-free `MultiAirFed` (Algorithm 1) trajectory.
* `Papers.«arxiv-2211.16162».noisyIntraIter`, `noisyGlobalRound`, `noisyMultiAirFed`,
  `stochasticMultiAirFed`, `noisyMultiAirFed_zero_errors_eq_ideal`,
  `noisyMultiAirFed_succ_diff`, `noisyMultiAirFed_succ_sub_ref`: noisy recursions, zero-noise
  reduction to Algorithm 1, and exact 7-term global-round decomposition at `(o, y₀)`.
* `Papers.«arxiv-2211.16162».MultiAirFedSlot`, `MultiAirFedSlotCodomain`,
  `multiAirFedPrimitiveDraw`: dependent primitive random-draw family for joint independence.

## Source correspondence

* `MultiAirFed_FINAL.tex` (`arXiv:2211.16162v3`), Section III (eqs.
  `\label{localgrad}`-`\label{globalgrad}`, Algorithm 1) and Appendix A (`\label{update}`). See
  `README.md#formalization-notes` for downstream formalization notes.
-/

public section

namespace Papers.arxiv_2211_16162

open BigOperators

universe u₁ u₂ u₃

/-! ### Idealized Algorithm 1 (`MultiAirFed`) and Noisy Dynamics -/

section Dynamics

section Intra
variable {d : ℕ} {Cluster Device : Type*} (μ : ℝ) (AIntra1 : ℕ → Cluster → Finset Device)
  (gIntra1 : ℕ → Cluster → Device → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (εuIntra1 : ℕ → Cluster → EuclideanSpace ℝ (Fin d))
  (εdIntra1 : ℕ → Cluster → Device → EuclideanSpace ℝ (Fin d))
  (wStart : Cluster → Device → EuclideanSpace ℝ (Fin d))

/-- Idealized (error-free) intra-cluster gradient descent recursion in Algorithm 1. -/
noncomputable def idealIntraIter : ℕ → Cluster → Device → EuclideanSpace ℝ (Fin d)
  | 0 => wStart
  | i + 1 => fun x y ↦
      intraClusterStep μ (idealIntraIter i x y)
        (intraClusterGradAvg (AIntra1 i x) (fun y' ↦ gIntra1 i x y' (idealIntraIter i x y')))

@[simp]
theorem idealIntraIter_zero : idealIntraIter μ AIntra1 gIntra1 wStart 0 = wStart := by rfl

@[simp]
theorem idealIntraIter_succ (i : ℕ) (x : Cluster) (y : Device) :
    idealIntraIter μ AIntra1 gIntra1 wStart (i + 1) x y =
      intraClusterStep μ (idealIntraIter μ AIntra1 gIntra1 wStart i x y)
        (intraClusterGradAvg (AIntra1 i x)
          (fun y' ↦ gIntra1 i x y' (idealIntraIter μ AIntra1 gIntra1 wStart i x y'))) := by
  rfl

/-- Intra-cluster noisy gradient descent recursion over `i` over-the-air rounds. -/
noncomputable def noisyIntraIter : ℕ → Cluster → Device → EuclideanSpace ℝ (Fin d)
  | 0 => wStart
  | i + 1 => fun x y ↦ let w := noisyIntraIter i
      w x y - μ • (intraClusterGradAvg (AIntra1 i x) (fun y' ↦ gIntra1 i x y' (w x y')) +
        ((AIntra1 i x).card : ℝ)⁻¹ • εuIntra1 i x + ((AIntra1 i x).card : ℝ)⁻¹ • εdIntra1 i x y)

@[simp]
theorem noisyIntraIter_zero :
    noisyIntraIter μ AIntra1 gIntra1 εuIntra1 εdIntra1 wStart 0 = wStart := by rfl

@[simp]
theorem noisyIntraIter_succ (i : ℕ) (x : Cluster) (y : Device) :
    noisyIntraIter μ AIntra1 gIntra1 εuIntra1 εdIntra1 wStart (i + 1) x y =
      let w := noisyIntraIter μ AIntra1 gIntra1 εuIntra1 εdIntra1 wStart i
      w x y - μ • (intraClusterGradAvg (AIntra1 i x) (fun y' ↦ gIntra1 i x y' (w x y')) +
        ((AIntra1 i x).card : ℝ)⁻¹ • εuIntra1 i x +
        ((AIntra1 i x).card : ℝ)⁻¹ • εdIntra1 i x y) := by rfl

/-- Telescoping expansion of `noisyIntraIter` over `i` intra-cluster steps. -/
theorem noisyIntraIter_eq_sub_sum (i : ℕ) (x : Cluster) (y : Device) :
    noisyIntraIter μ AIntra1 gIntra1 εuIntra1 εdIntra1 wStart i x y = wStart x y - μ • ∑ j ∈
      Finset.range i, (intraClusterGradAvg (AIntra1 j x) (fun y' ↦ gIntra1 j x y' (noisyIntraIter
        μ AIntra1 gIntra1 εuIntra1 εdIntra1 wStart j x y')) + ((AIntra1 j x).card : ℝ)⁻¹ •
        εuIntra1 j x + ((AIntra1 j x).card : ℝ)⁻¹ • εdIntra1 j x y) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [noisyIntraIter_succ]; dsimp only; nth_rw 1 [ih]
    rw [Finset.sum_range_succ, smul_add μ (∑ j ∈ Finset.range i, _) _, sub_sub]

/-- With vanishing intra-cluster uplink/downlink errors, `noisyIntraIter` equals
`idealIntraIter`. -/
theorem noisyIntraIter_zero_errors_eq_ideal (i : ℕ) :
    noisyIntraIter μ AIntra1 gIntra1 (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) wStart i =
      idealIntraIter μ AIntra1 gIntra1 wStart i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    ext x y k
    simp [noisyIntraIter_succ, idealIntraIter_succ, ih]

end Intra

section Round
variable {d : ℕ} {Cluster Device : Type*} (C : Finset Cluster) (μ : ℝ) (τ γ : ℕ)
  (AIntra1 : ℕ → Cluster → Finset Device) (AInter1 : Cluster → Finset Device)
  (gIntra1 gLocal1 :
    ℕ → Cluster → Device → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (εuIntra1 : ℕ → Cluster → EuclideanSpace ℝ (Fin d))
  (εdIntra1 : ℕ → Cluster → Device → EuclideanSpace ℝ (Fin d))
  (εuInter1 : EuclideanSpace ℝ (Fin d)) (εdInter1 : Cluster → Device → EuclideanSpace ℝ (Fin d))
  (wStart : Cluster → Device → EuclideanSpace ℝ (Fin d))

/-- Idealized (error-free) global round of `MultiAirFed` (Algorithm 1). -/
noncomputable def idealGlobalRound : Cluster → Device → EuclideanSpace ℝ (Fin d) :=
  let wTau := idealIntraIter μ AIntra1 gIntra1 wStart τ
  let wEnd := fun x y ↦ localDescentIter μ (fun k ↦ gLocal1 k x y) (wTau x y) γ
  fun _ _ ↦ coreModelAvg C AInter1 (fun x' ↦ edgeModelAvg (AInter1 x') (wEnd x'))

@[simp]
theorem idealGlobalRound_apply (x : Cluster) (y : Device) :
    idealGlobalRound C μ τ γ AIntra1 AInter1 gIntra1 gLocal1 wStart x y =
      let wTau := idealIntraIter μ AIntra1 gIntra1 wStart τ
      let wEnd := fun x' y' ↦ localDescentIter μ (fun k ↦ gLocal1 k x' y') (wTau x' y') γ
      coreModelAvg C AInter1 (fun x' ↦ edgeModelAvg (AInter1 x') (wEnd x')) := by rfl

/-- One complete global round of noisy `MultiAirFed`: `τ` noisy intra-cluster iterations followed
by `γ` local stochastic gradient steps and noisy inter-cluster over-the-air model aggregation. -/
noncomputable def noisyGlobalRound : Cluster → Device → EuclideanSpace ℝ (Fin d) :=
  let wTau := noisyIntraIter μ AIntra1 gIntra1 εuIntra1 εdIntra1 wStart τ
  let wEnd := fun x y ↦ localDescentIter μ (fun k ↦ gLocal1 k x y) (wTau x y) γ
  fun x y ↦ coreModelAvg C AInter1 (fun x' ↦ edgeModelAvg (AInter1 x') (wEnd x')) +
    (totalActiveDevices C AInter1 : ℝ)⁻¹ • εuInter1 +
    (totalActiveDevices C AInter1 : ℝ)⁻¹ • εdInter1 x y

theorem noisyGlobalRound_def :
    noisyGlobalRound C μ τ γ AIntra1 AInter1 gIntra1 gLocal1 εuIntra1 εdIntra1 εuInter1
      εdInter1 wStart =
      let wTau := noisyIntraIter μ AIntra1 gIntra1 εuIntra1 εdIntra1 wStart τ
      let wEnd := fun x y ↦ localDescentIter μ (fun k ↦ gLocal1 k x y) (wTau x y) γ
      fun x y ↦ coreModelAvg C AInter1 (fun x' ↦ edgeModelAvg (AInter1 x') (wEnd x')) +
        (totalActiveDevices C AInter1 : ℝ)⁻¹ • εuInter1 +
        (totalActiveDevices C AInter1 : ℝ)⁻¹ • εdInter1 x y := by rfl

@[simp]
theorem noisyGlobalRound_apply (x : Cluster) (y : Device) :
    noisyGlobalRound C μ τ γ AIntra1 AInter1 gIntra1 gLocal1 εuIntra1 εdIntra1 εuInter1
      εdInter1 wStart x y =
      let wTau := noisyIntraIter μ AIntra1 gIntra1 εuIntra1 εdIntra1 wStart τ
      let wEnd := fun x' y' ↦ localDescentIter μ (fun k ↦ gLocal1 k x' y') (wTau x' y') γ
      coreModelAvg C AInter1 (fun x' ↦ edgeModelAvg (AInter1 x') (wEnd x')) +
        (totalActiveDevices C AInter1 : ℝ)⁻¹ • εuInter1 +
        (totalActiveDevices C AInter1 : ℝ)⁻¹ • εdInter1 x y := by rfl

end Round

section Multi
variable {d : ℕ} {Cluster Device : Type*} (C : Finset Cluster) (μ : ℝ) (τ γ : ℕ)
  (AIntra : ℕ → ℕ → Cluster → Finset Device) (AInter : ℕ → Cluster → Finset Device)
  (gIntra gLocal :
    ℕ → ℕ → Cluster → Device → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (εuIntra : ℕ → ℕ → Cluster → EuclideanSpace ℝ (Fin d))
  (εdIntra : ℕ → ℕ → Cluster → Device → EuclideanSpace ℝ (Fin d))
  (εuInter : ℕ → EuclideanSpace ℝ (Fin d))
  (εdInter : ℕ → Cluster → Device → EuclideanSpace ℝ (Fin d)) (wInit : EuclideanSpace ℝ (Fin d))

/-- Idealized multi-round `MultiAirFed` (Algorithm 1) trajectory initialized at `wInit`. -/
noncomputable def idealMultiAirFed : ℕ → Cluster → Device → EuclideanSpace ℝ (Fin d)
  | 0 => fun _ _ ↦ wInit
  | t + 1 => idealGlobalRound C μ τ γ (AIntra t) (AInter t) (gIntra t) (gLocal t)
      (idealMultiAirFed t)

@[simp]
theorem idealMultiAirFed_zero (x : Cluster) (y : Device) :
    idealMultiAirFed C μ τ γ AIntra AInter gIntra gLocal wInit 0 x y = wInit := by rfl

@[simp]
theorem idealMultiAirFed_succ (t : ℕ) :
    idealMultiAirFed C μ τ γ AIntra AInter gIntra gLocal wInit (t + 1) =
      idealGlobalRound C μ τ γ (AIntra t) (AInter t) (gIntra t) (gLocal t)
        (idealMultiAirFed C μ τ γ AIntra AInter gIntra gLocal wInit t) := by rfl

/-- Multi-round noisy `MultiAirFed` trajectory initialized identically at `wInit`. -/
noncomputable def noisyMultiAirFed : ℕ → Cluster → Device → EuclideanSpace ℝ (Fin d)
  | 0 => fun _ _ ↦ wInit
  | t + 1 => noisyGlobalRound C μ τ γ (AIntra t) (AInter t) (gIntra t) (gLocal t)
      (εuIntra t) (εdIntra t) (εuInter t) (εdInter t) (noisyMultiAirFed t)

@[simp]
theorem noisyMultiAirFed_zero (x : Cluster) (y : Device) :
    noisyMultiAirFed C μ τ γ AIntra AInter gIntra gLocal εuIntra εdIntra εuInter εdInter
      wInit 0 x y = wInit := by rfl

@[simp]
theorem noisyMultiAirFed_succ (t : ℕ) :
    noisyMultiAirFed C μ τ γ AIntra AInter gIntra gLocal εuIntra εdIntra εuInter εdInter
      wInit (t + 1) = noisyGlobalRound C μ τ γ (AIntra t) (AInter t) (gIntra t) (gLocal t)
        (εuIntra t) (εdIntra t) (εuInter t) (εdInter t)
        (noisyMultiAirFed C μ τ γ AIntra AInter gIntra gLocal εuIntra εdIntra εuInter εdInter
          wInit t) := by rfl

/-- When all wireless over-the-air errors vanish, `noisyMultiAirFed` reduces identically to
`idealMultiAirFed` (Algorithm 1). -/
theorem noisyMultiAirFed_zero_errors_eq_ideal (t : ℕ) :
    noisyMultiAirFed C μ τ γ AIntra AInter gIntra gLocal
        (fun _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) (fun _ ↦ 0) (fun _ _ _ ↦ 0) wInit t =
      idealMultiAirFed C μ τ γ AIntra AInter gIntra gLocal wInit t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    ext x y k
    simp [noisyMultiAirFed_succ, idealMultiAirFed_succ, noisyGlobalRound_apply,
      idealGlobalRound_apply, ih, noisyIntraIter_zero_errors_eq_ideal]

/-- After global round `s + 1`, the model discrepancy between `(x, y)` and `(o, y₀)` equals the
scaled inter-cluster downlink error difference from round `s`. -/
theorem noisyMultiAirFed_succ_diff (s : ℕ) (x o : Cluster) (y y₀ : Device) :
    noisyMultiAirFed C μ τ γ AIntra AInter gIntra gLocal εuIntra εdIntra εuInter εdInter
      wInit (s + 1) x y -
    noisyMultiAirFed C μ τ γ AIntra AInter gIntra gLocal εuIntra εdIntra εuInter εdInter
      wInit (s + 1) o y₀ =
      (totalActiveDevices C (AInter s) : ℝ)⁻¹ • (εdInter s x y - εdInter s o y₀) := by
  simp only [noisyMultiAirFed_succ, noisyGlobalRound_apply, smul_sub]; abel

end Multi

section Stoch
variable {d : ℕ} {Cluster Device Ξ Ω : Type*} (C : Finset Cluster) (μ : ℝ) (τ γ : ℕ)
  (gLoc : Cluster → Device → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
  (AIntraS : ℕ → ℕ → Cluster → Ω → Finset Device) (AInterS : ℕ → Cluster → Ω → Finset Device)
  (ξIntra ξLocal : ℕ → ℕ → Cluster → Device → Ω → Ξ)
  (εuIntraS : ℕ → ℕ → Cluster → Ω → EuclideanSpace ℝ (Fin d))
  (εdIntraS : ℕ → ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
  (εuInterS : ℕ → Ω → EuclideanSpace ℝ (Fin d))
  (εdInterS : ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
  (wInit : EuclideanSpace ℝ (Fin d))

/-- Sample-wise multi-round trajectory of noisy `MultiAirFed` driven by mini-batch draws `ξIntra`,
`ξLocal`, active device sets `AIntra`, `AInter`, and communication errors. -/
noncomputable def stochasticMultiAirFed (t : ℕ) (x : Cluster) (y : Device) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  noisyMultiAirFed C μ τ γ (fun r i x' ↦ AIntraS r i x' ω) (fun r x' ↦ AInterS r x' ω)
    (fun r i x' y' v ↦ gLoc x' y' v (ξIntra r i x' y' ω))
    (fun r k x' y' v ↦ gLoc x' y' v (ξLocal r k x' y' ω))
    (fun r i x' ↦ εuIntraS r i x' ω) (fun r i x' y' ↦ εdIntraS r i x' y' ω)
    (fun r ↦ εuInterS r ω) (fun r x' y' ↦ εdInterS r x' y' ω) wInit t x y

theorem stochasticMultiAirFed_def :
    stochasticMultiAirFed C μ τ γ gLoc AIntraS AInterS ξIntra ξLocal εuIntraS
      εdIntraS εuInterS εdInterS wInit = fun t x y ω ↦
      noisyMultiAirFed C μ τ γ (fun r i x' ↦ AIntraS r i x' ω) (fun r x' ↦ AInterS r x' ω)
        (fun r i x' y' v ↦ gLoc x' y' v (ξIntra r i x' y' ω))
        (fun r k x' y' v ↦ gLoc x' y' v (ξLocal r k x' y' ω))
        (fun r i x' ↦ εuIntraS r i x' ω) (fun r i x' y' ↦ εdIntraS r i x' y' ω)
        (fun r ↦ εuInterS r ω) (fun r x' y' ↦ εdInterS r x' y' ω) wInit t x y := by rfl

@[simp]
theorem stochasticMultiAirFed_apply (t : ℕ) (x : Cluster) (y : Device) (ω : Ω) :
    stochasticMultiAirFed C μ τ γ gLoc AIntraS AInterS ξIntra ξLocal εuIntraS
      εdIntraS εuInterS εdInterS wInit t x y ω =
      noisyMultiAirFed C μ τ γ (fun r i x' ↦ AIntraS r i x' ω) (fun r x' ↦ AInterS r x' ω)
        (fun r i x' y' v ↦ gLoc x' y' v (ξIntra r i x' y' ω))
        (fun r k x' y' v ↦ gLoc x' y' v (ξLocal r k x' y' ω))
        (fun r i x' ↦ εuIntraS r i x' ω) (fun r i x' y' ↦ εdIntraS r i x' y' ω)
        (fun r ↦ εuInterS r ω) (fun r x' y' ↦ εdInterS r x' y' ω) wInit t x y := by rfl

end Stoch

end Dynamics

private theorem totalActiveDevices_pos {Cluster Device : Type*} {C : Finset Cluster}
    {A : Cluster → Finset Device} (hC : C.Nonempty) (hA : ∀ x ∈ C, (A x).Nonempty) :
    0 < totalActiveDevices C A := by
  rcases hC with ⟨x₀, hx₀⟩; rw [totalActiveDevices_apply]
  exact lt_of_lt_of_le (Finset.card_pos.mpr (hA x₀ hx₀))
    (Finset.single_le_sum (f := fun x ↦ (A x).card) (fun _ _ ↦ Nat.zero_le _) hx₀)

/-- Exact 7-term global-round update decomposition at reference device `(o, y₀)` when `C` and all
collaborating active device sets `AInter t x` (`x ∈ C`) are nonempty. -/
theorem noisyMultiAirFed_succ_sub_ref {d : ℕ} {Cluster Device : Type*} {C : Finset Cluster}
    (hC : C.Nonempty) (μ : ℝ) (τ γ : ℕ) (AIntra : ℕ → ℕ → Cluster → Finset Device)
    (AInter : ℕ → Cluster → Finset Device)
    (gIntra gLocal :
      ℕ → ℕ → Cluster → Device → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (εuIntra : ℕ → ℕ → Cluster → EuclideanSpace ℝ (Fin d))
    (εdIntra : ℕ → ℕ → Cluster → Device → EuclideanSpace ℝ (Fin d))
    (εuInter : ℕ → EuclideanSpace ℝ (Fin d))
    (εdInter : ℕ → Cluster → Device → EuclideanSpace ℝ (Fin d))
    (wInit : EuclideanSpace ℝ (Fin d)) (t : ℕ) (hA : ∀ x ∈ C, (AInter t x).Nonempty)
    (o : Cluster) (y₀ : Device) :
    let w := noisyMultiAirFed C μ τ γ AIntra AInter gIntra gLocal εuIntra εdIntra εuInter εdInter
      wInit
    let wIntra := noisyIntraIter μ (AIntra t) (gIntra t) (εuIntra t) (εdIntra t) (w t)
    let Ntot : ℝ := totalActiveDevices C (AInter t)
    w (t + 1) o y₀ - w t o y₀ =
      -((μ * Ntot⁻¹) • ∑ x ∈ C, ((AInter t x).card : ℝ) • ∑ i ∈ Finset.range τ,
          intraClusterGradAvg (AIntra t i x) (fun y' ↦ gIntra t i x y' (wIntra i x y')))
      - (μ * Ntot⁻¹) • ∑ x ∈ C, ∑ y ∈ AInter t x, ∑ k ∈ Finset.range γ,
          gLocal t k x y (localDescentIter μ (fun k' ↦ gLocal t k' x y) (wIntra τ x y) k)
      - (μ * Ntot⁻¹) • ∑ x ∈ C, ((AInter t x).card : ℝ) • ∑ i ∈ Finset.range τ,
          ((AIntra t i x).card : ℝ)⁻¹ • εuIntra t i x
      - (μ * Ntot⁻¹) • ∑ x ∈ C, ∑ y ∈ AInter t x, ∑ i ∈ Finset.range τ,
          ((AIntra t i x).card : ℝ)⁻¹ • εdIntra t i x y
      + Ntot⁻¹ • ∑ x ∈ C, ∑ y ∈ AInter t x, (w t x y - w t o y₀)
      + Ntot⁻¹ • εuInter t + Ntot⁻¹ • εdInter t o y₀ := by
  intro w wIntra Ntot
  have hNne : Ntot ≠ 0 := (Nat.cast_pos.mpr (totalActiveDevices_pos hC hA)).ne'
  have hconst : Ntot⁻¹ • ∑ x ∈ C, ∑ _y ∈ AInter t x, w t o y₀ = w t o y₀ := by
    have hs : (∑ x ∈ C, ∑ _y ∈ AInter t x, w t o y₀) = Ntot • w t o y₀ := by
      simp [Ntot, totalActiveDevices_apply, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
        Finset.sum_smul]
    rw [hs, smul_smul, inv_mul_cancel₀ hNne, one_smul]
  have hterm : ∀ x y, localDescentIter μ (fun k ↦ gLocal t k x y) (wIntra τ x y) γ - w t o y₀ =
      (w t x y - w t o y₀) - μ • ∑ i ∈ Finset.range τ,
        intraClusterGradAvg (AIntra t i x) (fun y' ↦ gIntra t i x y' (wIntra i x y')) -
      μ • ∑ k ∈ Finset.range γ,
        gLocal t k x y (localDescentIter μ (fun k' ↦ gLocal t k' x y) (wIntra τ x y) k) -
      μ • ∑ i ∈ Finset.range τ, ((AIntra t i x).card : ℝ)⁻¹ • εuIntra t i x -
      μ • ∑ i ∈ Finset.range τ, ((AIntra t i x).card : ℝ)⁻¹ • εdIntra t i x y := fun x y ↦ by
    rw [localDescentIter_eq_sub_sum]
    have hw := noisyIntraIter_eq_sub_sum μ (AIntra t) (gIntra t) (εuIntra t) (εdIntra t) (w t)
      τ x y
    change wIntra τ x y = _ at hw; nth_rw 1 [hw]; simp only [Finset.sum_add_distrib, smul_add]; abel
  have hstep : w (t + 1) o y₀ = Ntot⁻¹ • ∑ x ∈ C, ∑ y ∈ AInter t x,
      localDescentIter μ (fun k ↦ gLocal t k x y) (wIntra τ x y) γ +
      Ntot⁻¹ • εuInter t + Ntot⁻¹ • εdInter t o y₀ := by
    change noisyGlobalRound C μ τ γ (AIntra t) (AInter t) (gIntra t) (gLocal t) (εuIntra t)
      (εdIntra t) (εuInter t) (εdInter t) (w t) o y₀ = _
    rw [noisyGlobalRound_apply]; dsimp only; rw [coreModelAvg_eq_all_active_avg]
  rw [hstep]; nth_rw 1 [← hconst]
  rw [show ∀ a b c d : EuclideanSpace ℝ (Fin d), a + b + c - d = (a - d) + b + c from
    fun _ _ _ _ ↦ by abel, ← smul_sub, ← Finset.sum_sub_distrib,
    show ∑ x ∈ C, (∑ y ∈ AInter t x, localDescentIter μ (fun k ↦ gLocal t k x y)
        (wIntra τ x y) γ - ∑ _y ∈ AInter t x, w t o y₀) =
      ∑ x ∈ C, ∑ y ∈ AInter t x,
        (localDescentIter μ (fun k ↦ gLocal t k x y) (wIntra τ x y) γ - w t o y₀) from
      Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_sub_distrib _ _).symm]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, mul_comm Ntot⁻¹ μ]; abel

/-! ### Primitive Random-Draw Slot Family -/

/-- Primitive random-draw slot index across global rounds `r : ℕ` of noisy `MultiAirFed`. -/
inductive MultiAirFedSlot (Cluster : Type u₁) (Device : Type u₂) : Type (max u₁ u₂)
  | aIntra (r i : ℕ) (x : Cluster) | aInter (r : ℕ)
  | xiIntra (r i : ℕ) (x : Cluster) (y : Device) | xiLocal (r k : ℕ) (x : Cluster) (y : Device)
  | errUIntra (r i : ℕ) (x : Cluster) | errDIntra (r i : ℕ) (x : Cluster) (y : Device)
  | errUInter (r : ℕ) | errDInter (r : ℕ) (x : Cluster) (y : Device)

/-- Universe-lifted codomain type of each primitive random-draw slot in `MultiAirFedSlot`. -/
abbrev MultiAirFedSlotCodomain (d : ℕ) (Cluster : Type u₁) (Device : Type u₂) (Ξ : Type u₃) :
    MultiAirFedSlot Cluster Device → Type (max u₁ u₂ u₃)
  | .aIntra _ _ _ => ULift.{max u₁ u₃} (Finset Device)
  | .aInter _ => ULift.{u₃} (Cluster → Finset Device)
  | .xiIntra _ _ _ _ | .xiLocal _ _ _ _ => ULift.{max u₁ u₂} Ξ
  | .errUIntra _ _ _ | .errDIntra _ _ _ _ | .errUInter _ | .errDInter _ _ _ =>
      ULift.{max u₁ u₂ u₃} (EuclideanSpace ℝ (Fin d))

/-- Canonical measurable space on each slot codomain `MultiAirFedSlotCodomain`. -/
instance instMeasurableSpaceMultiAirFedSlotCodomain {d : ℕ} {Cluster : Type u₁}
    {Device : Type u₂} {Ξ : Type u₃} [MeasurableSpace Ξ] :
    (s : MultiAirFedSlot Cluster Device) →
      MeasurableSpace (MultiAirFedSlotCodomain d Cluster Device Ξ s)
  | .aIntra _ _ _ | .aInter _ | .xiIntra _ _ _ _ | .xiLocal _ _ _ _
  | .errUIntra _ _ _ | .errDIntra _ _ _ _ | .errUInter _ | .errDInter _ _ _ => inferInstance

/-- Dependent family bundling all primitive random draws of noisy `MultiAirFed` for joint
independence (`ProbabilityTheory.iIndepFun`). -/
@[expose]
def multiAirFedPrimitiveDraw {d : ℕ} {Cluster : Type u₁} {Device : Type u₂} {Ξ : Type u₃}
    {Ω : Type*} (AIntra : ℕ → ℕ → Cluster → Ω → Finset Device)
    (AInter : ℕ → Cluster → Ω → Finset Device)
    (ξIntra ξLocal : ℕ → ℕ → Cluster → Device → Ω → Ξ)
    (εuIntra : ℕ → ℕ → Cluster → Ω → EuclideanSpace ℝ (Fin d))
    (εdIntra : ℕ → ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
    (εuInter : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (εdInter : ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d)) :
    (s : MultiAirFedSlot Cluster Device) → Ω → MultiAirFedSlotCodomain d Cluster Device Ξ s
  | .aIntra r i x => fun ω ↦ ULift.up (AIntra r i x ω)
  | .aInter r => fun ω ↦ ULift.up (fun x ↦ AInter r x ω)
  | .xiIntra r i x y => fun ω ↦ ULift.up (ξIntra r i x y ω)
  | .xiLocal r k x y => fun ω ↦ ULift.up (ξLocal r k x y ω)
  | .errUIntra r i x => fun ω ↦ ULift.up (εuIntra r i x ω)
  | .errDIntra r i x y => fun ω ↦ ULift.up (εdIntra r i x y ω)
  | .errUInter r => fun ω ↦ ULift.up (εuInter r ω)
  | .errDInter r x y => fun ω ↦ ULift.up (εdInter r x y ω)

section PrimitiveDrawAPI
variable {d : ℕ} {Cluster : Type u₁} {Device : Type u₂} {Ξ : Type u₃} {Ω : Type*}
  (AIntra : ℕ → ℕ → Cluster → Ω → Finset Device) (AInter : ℕ → Cluster → Ω → Finset Device)
  (ξIntra ξLocal : ℕ → ℕ → Cluster → Device → Ω → Ξ)
  (εuIntra : ℕ → ℕ → Cluster → Ω → EuclideanSpace ℝ (Fin d))
  (εdIntra : ℕ → ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
  (εuInter : ℕ → Ω → EuclideanSpace ℝ (Fin d))
  (εdInter : ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))

@[simp]
theorem multiAirFedPrimitiveDraw_aIntra (r i : ℕ) (x : Cluster) (ω : Ω) :
    multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter (.aIntra r i x) ω = ULift.up (AIntra r i x ω) := by rfl

@[simp]
theorem multiAirFedPrimitiveDraw_aInter (r : ℕ) (ω : Ω) :
    multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter (.aInter r) ω = ULift.up (fun x ↦ AInter r x ω) := by rfl

@[simp]
theorem multiAirFedPrimitiveDraw_xiIntra (r i : ℕ) (x : Cluster) (y : Device) (ω : Ω) :
    multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter (.xiIntra r i x y) ω = ULift.up (ξIntra r i x y ω) := by rfl

@[simp]
theorem multiAirFedPrimitiveDraw_xiLocal (r k : ℕ) (x : Cluster) (y : Device) (ω : Ω) :
    multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter (.xiLocal r k x y) ω = ULift.up (ξLocal r k x y ω) := by rfl

@[simp]
theorem multiAirFedPrimitiveDraw_errUIntra (r i : ℕ) (x : Cluster) (ω : Ω) :
    multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter (.errUIntra r i x) ω = ULift.up (εuIntra r i x ω) := by rfl

@[simp]
theorem multiAirFedPrimitiveDraw_errDIntra (r i : ℕ) (x : Cluster) (y : Device) (ω : Ω) :
    multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter (.errDIntra r i x y) ω = ULift.up (εdIntra r i x y ω) := by rfl

@[simp]
theorem multiAirFedPrimitiveDraw_errUInter (r : ℕ) (ω : Ω) :
    multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter (.errUInter r) ω = ULift.up (εuInter r ω) := by rfl

@[simp]
theorem multiAirFedPrimitiveDraw_errDInter (r : ℕ) (x : Cluster) (y : Device) (ω : Ω) :
    multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter (.errDInter r x y) ω = ULift.up (εdInter r x y ω) := by rfl

end PrimitiveDrawAPI

end Papers.arxiv_2211_16162
