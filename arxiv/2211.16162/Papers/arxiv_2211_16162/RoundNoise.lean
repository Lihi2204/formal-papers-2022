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

public import Papers.arxiv_2211_16162.IntraNoiseBounds

/-!
# Inter-Cluster Round Noise and Combined Noise Bounds

Defines `roundInterNoise` and `roundNoiseVec` and proves `L²` integrability, chronological
orthogonality, and second-moment bounds combining `roundIntraNoise` and `roundInterNoise` under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.16162».roundInterNoise`, `roundInterNoise_def`, `roundInterNoise_apply`:
  round-`r` inter-cluster over-the-air uplink and reference-device downlink error vector.
* `Papers.«arxiv-2211.16162».roundNoiseVec`, `roundNoiseVec_def`, `roundNoiseVec_apply`:
  combined zero-mean round-`r` stochastic gradient and over-the-air noise vector.
* `Papers.«arxiv-2211.16162».roundInterNoise_orth_and_bound`,
  `Papers.«arxiv-2211.16162».roundNoiseVec_orth_and_bounds`: joint `L²`, adaptivity,
  orthogonality, and variance bounds.

## Source correspondence

* `MultiServerFL_Revised_arXiv.tex` (`arXiv:2211.16162v3`), Appendix A (`\label{update}`,
  `\label{lipexp}`).
-/

public section

namespace Papers.arxiv_2211_16162

open MeasureTheory ProbabilityTheory BigOperators
open scoped RealInnerProductSpace

universe u₁ u₂ u₃

section RoundNoiseDef
variable {d : ℕ} {Cluster : Type u₁} {Device : Type u₂} {Ξ : Type u₃} {Ω : Type*}
  (C : Finset Cluster) (μ : ℝ) (τ γ : ℕ)
  (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (gLoc : Cluster → Device → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
  (AIntra : ℕ → ℕ → Cluster → Ω → Finset Device) (AInter : ℕ → Cluster → Ω → Finset Device)
  (ξIntra ξLocal : ℕ → ℕ → Cluster → Device → Ω → Ξ)
  (εuIntra : ℕ → ℕ → Cluster → Ω → EuclideanSpace ℝ (Fin d))
  (εdIntra : ℕ → ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
  (εuInter : ℕ → Ω → EuclideanSpace ℝ (Fin d))
  (εdInter : ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
  (wInit : EuclideanSpace ℝ (Fin d))

/-- Round-`r` inter-cluster over-the-air uplink and reference-device downlink error vector. -/
noncomputable def roundInterNoise (r : ℕ) (o : Cluster) (y₀ : Device) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  let nv := slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
    εdInter wInit
  let Ntot : ℝ := totalActiveDevices C (fun x ↦ AInter r x ω)
  Ntot⁻¹ • nv (.errUInter r) ω + Ntot⁻¹ • nv (.errDInter r o y₀) ω

theorem roundInterNoise_def :
    roundInterNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit = fun r o y₀ ω ↦
      let nv := slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
        εuInter εdInter wInit
      let Ntot : ℝ := totalActiveDevices C (fun x ↦ AInter r x ω)
      Ntot⁻¹ • nv (.errUInter r) ω + Ntot⁻¹ • nv (.errDInter r o y₀) ω := by rfl

@[simp]
theorem roundInterNoise_apply (r : ℕ) (o : Cluster) (y₀ : Device) (ω : Ω) :
    roundInterNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit r o y₀ ω =
      let nv := slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
        εuInter εdInter wInit
      let Ntot : ℝ := totalActiveDevices C (fun x ↦ AInter r x ω)
      Ntot⁻¹ • nv (.errUInter r) ω + Ntot⁻¹ • nv (.errDInter r o y₀) ω := by rfl

/-- Total round-`r` zero-mean stochastic and over-the-air noise vector at `(o, y₀)`. -/
noncomputable def roundNoiseVec (r : ℕ) (o : Cluster) (y₀ : Device) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  roundIntraNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
    εdInter wInit r ω +
  roundInterNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
    εdInter wInit r o y₀ ω

theorem roundNoiseVec_def :
    roundNoiseVec C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit = fun r o y₀ ω ↦
      roundIntraNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
        εdInter wInit r ω +
      roundInterNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
        εdInter wInit r o y₀ ω := by rfl

@[simp]
theorem roundNoiseVec_apply (r : ℕ) (o : Cluster) (y₀ : Device) (ω : Ω) :
    roundNoiseVec C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit r o y₀ ω =
      roundIntraNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
        εdInter wInit r ω +
      roundInterNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
        εdInter wInit r o y₀ ω := by rfl

end RoundNoiseDef

section RoundNoiseBounds
variable {d : ℕ} {Cluster : Type u₁} {Device : Type u₂} {Ξ : Type u₃} {Ω : Type*}
  [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (C : Finset Cluster) (μ : ℝ) (τ γ : ℕ)
  (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (gLoc : Cluster → Device → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
  (AIntra : ℕ → ℕ → Cluster → Ω → Finset Device) (AInter : ℕ → Cluster → Ω → Finset Device)
  (ξIntra ξLocal : ℕ → ℕ → Cluster → Device → Ω → Ξ)
  (εuIntra : ℕ → ℕ → Cluster → Ω → EuclideanSpace ℝ (Fin d))
  (εdIntra : ℕ → ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
  (εuInter : ℕ → Ω → EuclideanSpace ℝ (Fin d))
  (εdInter : ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
  (wInit : EuclideanSpace ℝ (Fin d))

/-- `L²` regularity, inter-cluster orthogonality, and variance bound for `roundInterNoise`. -/
theorem roundInterNoise_orth_and_bound [Finite Device]
    {L σ B vuo vdo vu vd eInvSqA : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {μΞ : Cluster → Device → Measure Ξ}
    (hLip : TauCeti.HasLipschitzGrad L F gradF)
    (hgMeas : ∀ x y, Measurable (Function.uncurry (gLoc x y)))
    (hind : iIndepFun (multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter) P)
    (hMeas : ∀ s, Measurable (multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter s))
    (hB : 0 < B) (hVuo : 0 ≤ vuo) (hVdo : 0 ≤ vdo) (hVu : 0 ≤ vu) (hVd : 0 ≤ vd)
    (hξIntra : ∀ r i x y, P.map (ξIntra r i x y) = μΞ x y)
    (hξLocal : ∀ r k x y, P.map (ξLocal r k x y) = μΞ x y)
    (hgLp : ∀ x y w, MemLp (gLoc x y w) 2 (μΞ x y))
    (hgMean : ∀ x y w, ∫ z, gLoc x y w z ∂(μΞ x y) = gradF w)
    (hgVar : ∀ x y w, ∫ z, ‖gLoc x y w z - gradF w‖ ^ 2 ∂(μΞ x y) ≤ σ ^ 2 / B)
    (hErrUIntra : ∀ r i x, MemLp (εuIntra r i x) 2 P ∧ ∫ ω, εuIntra r i x ω ∂P = 0 ∧
      ∫ ω, ‖εuIntra r i x ω‖ ^ 2 ∂P ≤ vuo)
    (hErrDIntra : ∀ r i x y, MemLp (εdIntra r i x y) 2 P ∧ ∫ ω, εdIntra r i x y ω ∂P = 0 ∧
      ∫ ω, ‖εdIntra r i x y ω‖ ^ 2 ∂P ≤ vdo)
    (hErrUInter : ∀ r, MemLp (εuInter r) 2 P ∧ ∫ ω, εuInter r ω ∂P = 0 ∧
      ∫ ω, ‖εuInter r ω‖ ^ 2 ∂P ≤ vu)
    (hErrDInter : ∀ r x y, MemLp (εdInter r x y) 2 P ∧ ∫ ω, εdInter r x y ω ∂P = 0 ∧
      ∫ ω, ‖εdInter r x y ω‖ ^ 2 ∂P ≤ vd)
    (r : ℕ) (o : Cluster) (y₀ : Device)
    (heInvSqA : ∫ ω, ((totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ) ^ 2)⁻¹ ∂P ≤ eInvSqA) :
    let Z := multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra
      εdIntra εuInter εdInter
    let nInter := roundInterNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
      εdIntra εuInter εdInter wInit r o y₀
    MemLp nInter 2 P ∧
      (∀ {φ : Ω → EuclideanSpace ℝ (Fin d)}, MemLp φ 2 P →
        AdaptedBefore Z τ γ (r * (2 * τ + γ + 3) + 2 * τ + γ + 1) true φ →
          ∫ ω, ⟪φ ω, nInter ω⟫ ∂P = 0) ∧
      ∫ ω, ‖nInter ω‖ ^ 2 ∂P ≤ eInvSqA * vu + eInvSqA * vd := by
  let _instDec : DecidableEq (MultiAirFedSlot Cluster Device) := Classical.decEq _
  intro Z nInter
  let nv := slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
    εdInter wInit
  let Ntot : Ω → ℝ := fun ω ↦ (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)
  let Iinter : Finset (MultiAirFedSlot Cluster Device) := {.errUInter r, .errDInter r o y₀}
  let cInter : MultiAirFedSlot Cluster Device → Ω → ℝ := fun _ ω ↦ (Ntot ω)⁻¹
  have hInterNe : (MultiAirFedSlot.errUInter r : MultiAirFedSlot Cluster Device) ≠
      .errDInter r o y₀ := by simp
  have hInterEq : ∀ ω, nInter ω = ∑ sl ∈ Iinter, cInter sl ω • nv sl ω := fun ω ↦ by
    simp [nInter, roundInterNoise_apply, Iinter, Finset.sum_pair hInterNe, cInter, Ntot, nv]
  have hInterSlot := weighted_slot_noise_sum_bound C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
    εuIntra εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra
    hξLocal hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter Iinter
    (fun sl hsl ↦ by
      simp only [Iinter, Finset.mem_insert, Finset.mem_singleton] at hsl
      rcases hsl with rfl | rfl <;> rfl)
    (fun sl hsl ↦ by
      simp only [Iinter, Finset.mem_insert, Finset.mem_singleton] at hsl
      rcases hsl with rfl | rfl <;> exact adaptedBefore_const Z τ γ _ false 0)
    cInter
    (fun sl hsl ↦ by
      simp only [Iinter, Finset.mem_insert, Finset.mem_singleton] at hsl
      rcases hsl with rfl | rfl
      · exact (adaptedBefore_inv_card_aInter C τ γ AIntra AInter ξIntra ξLocal εuIntra εdIntra
          εuInter εdInter (r := r) (T := slotTime (Cluster := Cluster) (Device := Device) τ γ
            (.errUInter r)) (by simp only [slotTime_errUInter]; omega)).allowTrue
      · exact (adaptedBefore_inv_card_aInter C τ γ AIntra AInter ξIntra ξLocal εuIntra εdIntra
          εuInter εdInter (r := r) (T := slotTime (Cluster := Cluster) (Device := Device) τ γ
            (.errDInter r o y₀)) (by simp only [slotTime_errDInter]; omega)).allowTrue)
    (M := 1) (fun _ _ ω ↦ by
      rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]; exact inv_nat_le_one _)
  refine ⟨(funext hInterEq) ▸ hInterSlot.1, fun {φ} hφLp hφAd ↦ ?_, ?_⟩
  · rw [show (fun ω ↦ ⟪φ ω, nInter ω⟫) = fun ω ↦ ⟪φ ω, ∑ sl ∈ Iinter, cInter sl ω • nv sl ω⟫
      from funext fun ω ↦ by rw [hInterEq ω]]
    refine hInterSlot.2.2 hφLp fun sl hsl ↦ ?_
    simp only [Iinter, Finset.mem_insert, Finset.mem_singleton] at hsl
    rcases hsl with rfl | rfl
    · exact notMem_of_adaptedBefore rfl (by simp only [slotTime_errUInter]; omega) hφAd
    · exact notMem_of_adaptedBefore rfl (by simp only [slotTime_errDInter]; omega) hφAd
  · rw [show (fun ω ↦ ‖nInter ω‖ ^ 2) = fun ω ↦ ‖∑ sl ∈ Iinter, cInter sl ω • nv sl ω‖ ^ 2 from
      funext fun ω ↦ by rw [hInterEq ω]]
    refine hInterSlot.2.1.trans ?_
    simp only [Iinter, Finset.sum_pair hInterNe, cInter, slotVarBound_errUInter,
      slotVarBound_errDInter, Ntot]
    have hInvSq : ∫ ω, ((totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹) ^ 2 ∂P ≤ eInvSqA :=
      by simpa only [inv_pow] using heInvSqA
    nlinarith

/-- Combined `L²` regularity, adaptivity, orthogonality, and variance bounds for
`roundIntraNoise`, `roundInterNoise`, and `roundNoiseVec`. -/
theorem roundNoiseVec_orth_and_bounds [Finite Cluster] [Finite Device]
    {L σ B vuo vdo vu vd eInvAo eInvSqAo eInvA eInvSqA eSqRatio : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {μΞ : Cluster → Device → Measure Ξ}
    (hC : C.Nonempty) (hLip : TauCeti.HasLipschitzGrad L F gradF)
    (hgMeas : ∀ x y, Measurable (Function.uncurry (gLoc x y)))
    (hind : iIndepFun (multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter) P)
    (hMeas : ∀ s, Measurable (multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter s))
    (hB : 0 < B) (hVuo : 0 ≤ vuo) (hVdo : 0 ≤ vdo) (hVu : 0 ≤ vu) (hVd : 0 ≤ vd)
    (hξIntra : ∀ r i x y, P.map (ξIntra r i x y) = μΞ x y)
    (hξLocal : ∀ r k x y, P.map (ξLocal r k x y) = μΞ x y)
    (hgLp : ∀ x y w, MemLp (gLoc x y w) 2 (μΞ x y))
    (hgMean : ∀ x y w, ∫ z, gLoc x y w z ∂(μΞ x y) = gradF w)
    (hgVar : ∀ x y w, ∫ z, ‖gLoc x y w z - gradF w‖ ^ 2 ∂(μΞ x y) ≤ σ ^ 2 / B)
    (hErrUIntra : ∀ r i x, MemLp (εuIntra r i x) 2 P ∧ ∫ ω, εuIntra r i x ω ∂P = 0 ∧
      ∫ ω, ‖εuIntra r i x ω‖ ^ 2 ∂P ≤ vuo)
    (hErrDIntra : ∀ r i x y, MemLp (εdIntra r i x y) 2 P ∧ ∫ ω, εdIntra r i x y ω ∂P = 0 ∧
      ∫ ω, ‖εdIntra r i x y ω‖ ^ 2 ∂P ≤ vdo)
    (hErrUInter : ∀ r, MemLp (εuInter r) 2 P ∧ ∫ ω, εuInter r ω ∂P = 0 ∧
      ∫ ω, ‖εuInter r ω‖ ^ 2 ∂P ≤ vu)
    (hErrDInter : ∀ r x y, MemLp (εdInter r x y) 2 P ∧ ∫ ω, εdInter r x y ω ∂P = 0 ∧
      ∫ ω, ‖εdInter r x y ω‖ ^ 2 ∂P ≤ vd)
    (r : ℕ) (o : Cluster) (y₀ : Device)
    (hAIntraNE : ∀ i < τ, ∀ x ∈ C, ∀ ω, (AIntra r i x ω).Nonempty)
    (hAInterNE : ∀ x ∈ C, ∀ ω, (AInter r x ω).Nonempty)
    (heInvAo : ∀ i < τ, ∀ x ∈ C, ∫ ω, ((AIntra r i x ω).card : ℝ)⁻¹ ∂P ≤ eInvAo)
    (heInvSqAo : ∀ i < τ, ∀ x ∈ C, ∫ ω, (((AIntra r i x ω).card : ℝ) ^ 2)⁻¹ ∂P ≤ eInvSqAo)
    (heInvA : ∫ ω, (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ ∂P ≤ eInvA)
    (heInvSqA : ∫ ω, ((totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ) ^ 2)⁻¹ ∂P ≤ eInvSqA)
    (heSqRatio : ∫ ω, (∑ x ∈ C, ((AInter r x ω).card : ℝ) ^ 2 /
      (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ) ^ 2) ∂P ≤ eSqRatio) :
    let Z := multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra
      εdIntra εuInter εdInter
    let nIntra := roundIntraNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
      εdIntra εuInter εdInter wInit r
    let nInter := roundInterNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
      εdIntra εuInter εdInter wInit r o y₀
    let nTot := roundNoiseVec C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit r o y₀
    MemLp nIntra 2 P ∧ MemLp nInter 2 P ∧ MemLp nTot 2 P ∧
      AdaptedBefore Z τ γ (r * (2 * τ + γ + 3) + 2 * τ + γ) true nIntra ∧
      (∀ {φ : Ω → EuclideanSpace ℝ (Fin d)}, MemLp φ 2 P →
        AdaptedBefore Z τ γ (r * (2 * τ + γ + 3)) true φ → ∫ ω, ⟪φ ω, nIntra ω⟫ ∂P = 0) ∧
      (∀ {φ : Ω → EuclideanSpace ℝ (Fin d)}, MemLp φ 2 P →
        AdaptedBefore Z τ γ (r * (2 * τ + γ + 3) + 2 * τ + γ + 1) true φ →
          ∫ ω, ⟪φ ω, nInter ω⟫ ∂P = 0) ∧
      ∫ ω, ‖nIntra ω‖ ^ 2 ∂P ≤ μ ^ 2 * (σ ^ 2 / B) * (τ : ℝ) * eInvAo * eSqRatio +
        μ ^ 2 * (σ ^ 2 / B) * (γ : ℝ) * eInvA + μ ^ 2 * (τ : ℝ) * eSqRatio * eInvSqAo * vuo +
        μ ^ 2 * (τ : ℝ) * eInvA * eInvSqAo * vdo ∧
      ∫ ω, ‖nInter ω‖ ^ 2 ∂P ≤ eInvSqA * vu + eInvSqA * vd := by
  have h1 := roundIntraNoise_orth_and_bound C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
    εdIntra εuInter εdInter wInit hC hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal
    hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r hAIntraNE hAInterNE heInvAo
    heInvSqAo heInvA heSqRatio
  have h2 := roundInterNoise_orth_and_bound C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
    εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal
    hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r o y₀ heInvSqA
  exact ⟨h1.1, h2.1, h1.1.add h2.1, h1.2.1, h1.2.2.1, h2.2.1, h1.2.2.2, h2.2.2⟩

end RoundNoiseBounds

end Papers.arxiv_2211_16162
