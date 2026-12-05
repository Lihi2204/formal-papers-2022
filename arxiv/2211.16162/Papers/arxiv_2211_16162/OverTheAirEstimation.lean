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
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Binomial
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # Over-the-Air Estimation, MMSE Normalizing Factors, and Active-Device Moments
Over-the-air decompositions, MMSE normalizing factors, Binomial moments, and MSE bounds.
## Source correspondence
* `MultiAirFed_FINAL.tex` (`arXiv:2211.16162v3`), Secs. IV.A–C, V (`\label{uplink}`–
  `\label{inter_error_dowlink}`, `\label{intraactive}`–`\label{udb}`, Remarks 6–7, Cor. 1–2). -/

public section
namespace Papers.arxiv_2211_16162
open MeasureTheory ProbabilityTheory BigOperators Set Filter

/-! ### Real-to-Complex Parameter Embedding -/
/-- Entrywise real-to-complex isometric embedding on `EuclideanSpace`. -/
noncomputable def realToComplexVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 fun i ↦ (v i : ℂ)
theorem realToComplexVec_def {d : ℕ} :
    realToComplexVec (d := d) = fun v ↦ WithLp.toLp 2 fun i ↦ (v i : ℂ) := by rfl
@[simp] theorem realToComplexVec_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    realToComplexVec v i = (v i : ℂ) := by rfl
@[simp] theorem realToComplexVec_zero (d : ℕ) :
    realToComplexVec (0 : EuclideanSpace ℝ (Fin d)) = 0 := by ext i; simp
theorem realToComplexVec_add {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    realToComplexVec (u + v) = realToComplexVec u + realToComplexVec v := by ext i; simp
theorem realToComplexVec_sub {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    realToComplexVec (u - v) = realToComplexVec u - realToComplexVec v := by ext i; simp
theorem realToComplexVec_smul {d : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    realToComplexVec (c • v) = (c : ℂ) • realToComplexVec v := by ext i; simp
theorem realToComplexVec_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ
    (Fin d)) : realToComplexVec (∑ x ∈ s, f x) = ∑ x ∈ s, realToComplexVec (f x) := by
  ext i; simp [WithLp.ofLp_sum]
@[simp] theorem norm_realToComplexVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖realToComplexVec v‖ = ‖v‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [EuclideanSpace.norm_sq_eq])

/-! ### Over-the-Air Uplink, Downlink, and Estimator Error Decompositions -/
/-- Received baseband signal at server `o` during an over-the-air uplink slot. -/
noncomputable def uplinkReceivedSignal {d : ℕ} {Cluster Device : Type*} (ρ : ℝ) (o : Cluster)
    (Ao : Finset Device) (otherServers : Finset Cluster) (A : Cluster → Finset Device) (plInter
    plIntra : Cluster → Device → ℝ) (fInter fIntra : Cluster → Device → ℂ) (sLoc : Cluster →
    Device → EuclideanSpace ℝ (Fin d)) (nu : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d)
    := (∑ y ∈ Ao, (Real.sqrt ρ : ℂ) • realToComplexVec (normalizeVec (sLoc o y))) + (∑ x ∈
    otherServers, ∑ y ∈ A x, ((Real.sqrt ρ : ℂ) * ((plInter x y / plIntra x y : ℝ) : ℂ) *
    (fInter x y / fIntra x y)) • realToComplexVec (normalizeVec (sLoc x y))) + nu
@[simp] theorem uplinkReceivedSignal_apply {d : ℕ} {Cluster Device : Type*} (ρ : ℝ) (o : Cluster)
    (Ao : Finset Device) (otherServers : Finset Cluster) (A : Cluster → Finset Device) (plInter
    plIntra : Cluster → Device → ℝ) (fInter fIntra : Cluster → Device → ℂ) (sLoc : Cluster →
    Device → EuclideanSpace ℝ (Fin d)) (nu : EuclideanSpace ℂ (Fin d)) : uplinkReceivedSignal ρ o
    Ao otherServers A plInter plIntra fInter fIntra sLoc nu = (∑ y ∈ Ao, (Real.sqrt ρ : ℂ) •
    realToComplexVec (normalizeVec (sLoc o y))) + (∑ x ∈ otherServers, ∑ y ∈ A x, ((Real.sqrt ρ :
    ℂ) * ((plInter x y / plIntra x y : ℝ) : ℂ) * (fInter x y / fIntra x y)) • realToComplexVec
    (normalizeVec (sLoc x y))) + nu := by rfl
/-- Received baseband signal at the reference device during an intra-cluster downlink slot. -/
noncomputable def intraDownlinkSignal {d : ℕ} {Cluster : Type*} (Pd vuPowerO pathLossY0 : ℝ)
    (fo : ℂ) (vuO : EuclideanSpace ℂ (Fin d)) (otherServers : Finset Cluster) (vuPower plDown :
    Cluster → ℝ) (fDown : Cluster → ℂ) (vu : Cluster → EuclideanSpace ℂ (Fin d)) (nd :
    EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) := (((Real.sqrt (Pd / vuPowerO) *
    pathLossY0 : ℝ) : ℂ) * fo) • vuO + (∑ x ∈ otherServers, (((Real.sqrt (Pd / vuPower x) *
    plDown x : ℝ) : ℂ) * fDown x) • vu x) + nd
@[simp] theorem intraDownlinkSignal_apply {d : ℕ} {Cluster : Type*} (Pd vuPowerO pathLossY0 : ℝ)
    (fo : ℂ) (vuO : EuclideanSpace ℂ (Fin d)) (otherServers : Finset Cluster) (vuPower plDown :
    Cluster → ℝ) (fDown : Cluster → ℂ) (vu : Cluster → EuclideanSpace ℂ (Fin d)) (nd :
    EuclideanSpace ℂ (Fin d)) : intraDownlinkSignal Pd vuPowerO pathLossY0 fo vuO otherServers
    vuPower plDown fDown vu nd = (((Real.sqrt (Pd / vuPowerO) * pathLossY0 : ℝ) : ℂ) * fo) • vuO +
    (∑ x ∈ otherServers, (((Real.sqrt (Pd / vuPower x) * plDown x : ℝ) : ℂ) * fDown x) • vu x) +
    nd := by rfl
/-- Denormalized intra-cluster gradient estimator formed at the reference device. -/
noncomputable def intraGradEstimate {d : ℕ} {Device : Type*} (Ao : Finset Device) (ρ Pd vuPowerO
    pathLossY0 θ : ℝ) (fo : ℂ) (vdO : EuclideanSpace ℂ (Fin d)) (gLocO : Device →
    EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℂ (Fin d) := ((θ : ℂ) / (((Real.sqrt ρ *
    Real.sqrt (Pd / vuPowerO) * (Ao.card : ℝ) * pathLossY0 : ℝ) : ℂ) * fo)) • vdO +
    realToComplexVec ((Ao.card : ℝ)⁻¹ • ∑ y ∈ Ao, vecEntryMean (gLocO y) • onesVec d)
@[simp] theorem intraGradEstimate_apply {d : ℕ} {Device : Type*} (Ao : Finset Device) (ρ Pd
    vuPowerO pathLossY0 θ : ℝ) (fo : ℂ) (vdO : EuclideanSpace ℂ (Fin d)) (gLocO : Device →
    EuclideanSpace ℝ (Fin d)) : intraGradEstimate Ao ρ Pd vuPowerO pathLossY0 θ fo vdO gLocO =
    ((θ : ℂ) / (((Real.sqrt ρ * Real.sqrt (Pd / vuPowerO) * (Ao.card : ℝ) * pathLossY0 : ℝ) : ℂ) *
    fo)) • vdO + realToComplexVec ((Ao.card : ℝ)⁻¹ • ∑ y ∈ Ao, vecEntryMean (gLocO y) • onesVec d)
    := by rfl
/-- Intra-cluster uplink estimation error vector at reference server `o`. -/
noncomputable def intraUplinkError {d : ℕ} {Cluster Device : Type*} (ρ θ : ℝ) (o : Cluster)
    (Ao : Finset Device) (otherServers : Finset Cluster) (A : Cluster → Finset Device) (plInter
    plIntra : Cluster → Device → ℝ) (fInter fIntra : Cluster → Device → ℂ) (gLoc : Cluster →
    Device → EuclideanSpace ℝ (Fin d)) (nu : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ
    (Fin d) := (∑ y ∈ Ao, ((θ - vecEntryStd (gLoc o y) : ℝ) : ℂ) • realToComplexVec (normalizeVec
    (gLoc o y))) + (θ : ℂ) • (∑ x ∈ otherServers, ∑ y ∈ A x, (((plInter x y / plIntra x y : ℝ) :
    ℂ) * (fInter x y / fIntra x y)) • realToComplexVec (normalizeVec (gLoc x y))) + ((θ /
    Real.sqrt ρ : ℝ) : ℂ) • nu
@[simp] theorem intraUplinkError_apply {d : ℕ} {Cluster Device : Type*} (ρ θ : ℝ) (o : Cluster)
    (Ao : Finset Device) (otherServers : Finset Cluster) (A : Cluster → Finset Device) (plInter
    plIntra : Cluster → Device → ℝ) (fInter fIntra : Cluster → Device → ℂ) (gLoc : Cluster →
    Device → EuclideanSpace ℝ (Fin d)) (nu : EuclideanSpace ℂ (Fin d)) : intraUplinkError ρ θ o Ao
    otherServers A plInter plIntra fInter fIntra gLoc nu = (∑ y ∈ Ao, ((θ - vecEntryStd
    (gLoc o y) : ℝ) : ℂ) • realToComplexVec (normalizeVec (gLoc o y))) + (θ : ℂ) • (∑ x ∈
    otherServers, ∑ y ∈ A x, (((plInter x y / plIntra x y : ℝ) : ℂ) * (fInter x y / fIntra x y)) •
    realToComplexVec (normalizeVec (gLoc x y))) + ((θ / Real.sqrt ρ : ℝ) : ℂ) • nu := by rfl
/-- Intra-cluster downlink estimation error vector at the reference device. -/
noncomputable def intraDownlinkError {d : ℕ} {Cluster : Type*} (ρ Pd vuPowerO pathLossY0 θ : ℝ)
    (fo : ℂ) (otherServers : Finset Cluster) (vuPower plDown : Cluster → ℝ) (fDown : Cluster → ℂ)
    (vu : Cluster → EuclideanSpace ℂ (Fin d)) (nd : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ
    (Fin d) := ((θ : ℂ) / (((Real.sqrt ρ * Real.sqrt (Pd / vuPowerO) * pathLossY0 : ℝ) : ℂ) *
    fo)) • (∑ x ∈ otherServers, (((Real.sqrt (Pd / vuPower x) * plDown x : ℝ) : ℂ) * fDown x) •
    vu x) + ((θ : ℂ) / (((Real.sqrt ρ * Real.sqrt (Pd / vuPowerO) * pathLossY0 : ℝ) : ℂ) * fo)) •
    nd
@[simp] theorem intraDownlinkError_apply {d : ℕ} {Cluster : Type*} (ρ Pd vuPowerO pathLossY0 θ :
    ℝ) (fo : ℂ) (otherServers : Finset Cluster) (vuPower plDown : Cluster → ℝ) (fDown : Cluster →
    ℂ) (vu : Cluster → EuclideanSpace ℂ (Fin d)) (nd : EuclideanSpace ℂ (Fin d)) :
    intraDownlinkError ρ Pd vuPowerO pathLossY0 θ fo otherServers vuPower plDown fDown vu nd =
    ((θ : ℂ) / (((Real.sqrt ρ * Real.sqrt (Pd / vuPowerO) * pathLossY0 : ℝ) : ℂ) * fo)) • (∑ x ∈
    otherServers, (((Real.sqrt (Pd / vuPower x) * plDown x : ℝ) : ℂ) * fDown x) • vu x) + ((θ :
    ℂ) / (((Real.sqrt ρ * Real.sqrt (Pd / vuPowerO) * pathLossY0 : ℝ) : ℂ) * fo)) • nd := by rfl
private theorem ofReal_sqrt_ne_zero {x : ℝ} (hx : 0 < x) : (Real.sqrt x : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx).ne'
private theorem mean_vec_eq_sub_std {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    realToComplexVec (vecEntryMean v • onesVec d) = realToComplexVec v -
      (vecEntryStd v : ℂ) • realToComplexVec (normalizeVec v) := by
  rw [show vecEntryMean v • onesVec d = v - vecEntryStd v • normalizeVec v from by
    rw [← sub_vecEntryMean_smul_onesVec v, sub_sub_cancel], realToComplexVec_sub,
    realToComplexVec_smul]
/-- Exact decomposition of `intraGradEstimate` into the active gradient average plus errors. -/
theorem intraGradEstimate_eq_avg_add_errors {d : ℕ} {Cluster Device : Type*} {Ao : Finset Device}
    (hAo : Ao.Nonempty) {ρ Pd vuPowerO pathLossY0 : ℝ} (hρ : 0 < ρ) (hPd : 0 < Pd)
    (hvu : 0 < vuPowerO) {fo : ℂ} (hfo : fo ≠ 0) (hy0 : 0 < pathLossY0) (θ : ℝ) (o : Cluster)
    (otherUplink otherDown : Finset Cluster) (A : Cluster → Finset Device) (plInter plIntra :
    Cluster → Device → ℝ) (fInter fIntra : Cluster → Device → ℂ) (gLoc : Cluster → Device →
    EuclideanSpace ℝ (Fin d)) (nu : EuclideanSpace ℂ (Fin d)) (vuPower plDown : Cluster → ℝ)
    (fDown : Cluster → ℂ) (vu : Cluster → EuclideanSpace ℂ (Fin d)) (nd : EuclideanSpace ℂ
    (Fin d)) :
    let vuO := uplinkReceivedSignal ρ o Ao otherUplink A plInter plIntra fInter fIntra gLoc nu
    let vdO := intraDownlinkSignal Pd vuPowerO pathLossY0 fo vuO otherDown vuPower plDown fDown vu
      nd
    intraGradEstimate Ao ρ Pd vuPowerO pathLossY0 θ fo vdO (gLoc o) = realToComplexVec
    (intraClusterGradAvg Ao (gLoc o)) + ((Ao.card : ℝ) : ℂ)⁻¹ • intraUplinkError ρ θ o Ao
    otherUplink A plInter plIntra fInter fIntra gLoc nu + ((Ao.card : ℝ) : ℂ)⁻¹ •
    intraDownlinkError ρ Pd vuPowerO pathLossY0 θ fo otherDown vuPower plDown fDown vu nd := by
  intro vuO vdO; rw [intraGradEstimate_apply, intraClusterGradAvg_apply, realToComplexVec_smul,
    realToComplexVec_smul, realToComplexVec_sum, realToComplexVec_sum]
  simp_rw [mean_vec_eq_sub_std, Finset.sum_sub_distrib]; ext i
  simp only [vdO, vuO, intraDownlinkSignal_apply, uplinkReceivedSignal_apply,
    intraUplinkError_apply, intraDownlinkError_apply, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_inv]
  simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  have h1 : (Ao.card : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by exact_mod_cast hAo.card_pos.ne')
  have h2 := ofReal_sqrt_ne_zero hρ; have h3 := ofReal_sqrt_ne_zero (div_pos hPd hvu)
  have h4 : (pathLossY0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'; field_simp; ring
/-- Received baseband signal at the reference device during an inter-cluster downlink slot. -/
noncomputable def interDownlinkSignal {d : ℕ} {Cluster : Type*} (C : Finset Cluster) (Pd
    sumVuPowerC pathLossY0 : ℝ) (fo : ℂ) (otherServers : Finset Cluster) (collabSet : Cluster →
    Finset Cluster) (sumVuOther plDown : Cluster → ℝ) (fDown : Cluster → ℂ) (vu : Cluster →
    EuclideanSpace ℂ (Fin d)) (nd : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
    (((Real.sqrt (Pd / sumVuPowerC) * pathLossY0 : ℝ) : ℂ) * fo) • (∑ z ∈ C, vu z) + (∑ x ∈
    otherServers, (((Real.sqrt (Pd / sumVuOther x) * plDown x : ℝ) : ℂ) * fDown x) • ∑ z ∈
    collabSet x, vu z) + nd
@[simp] theorem interDownlinkSignal_apply {d : ℕ} {Cluster : Type*} (C : Finset Cluster) (Pd
    sumVuPowerC pathLossY0 : ℝ) (fo : ℂ) (otherServers : Finset Cluster) (collabSet : Cluster →
    Finset Cluster) (sumVuOther plDown : Cluster → ℝ) (fDown : Cluster → ℂ) (vu : Cluster →
    EuclideanSpace ℂ (Fin d)) (nd : EuclideanSpace ℂ (Fin d)) : interDownlinkSignal C Pd
    sumVuPowerC pathLossY0 fo otherServers collabSet sumVuOther plDown fDown vu nd = (((Real.sqrt
    (Pd / sumVuPowerC) * pathLossY0 : ℝ) : ℂ) * fo) • (∑ z ∈ C, vu z) + (∑ x ∈ otherServers,
    (((Real.sqrt (Pd / sumVuOther x) * plDown x : ℝ) : ℂ) * fDown x) • ∑ z ∈ collabSet x, vu z) +
    nd := by rfl
/-- Denormalized inter-cluster model parameter estimator at the reference device. -/
noncomputable def interModelEstimate {d : ℕ} {Cluster Device : Type*} (C : Finset Cluster)
    (A : Cluster → Finset Device) (ρ Pd sumVuPowerC pathLossY0 θ : ℝ) (fo : ℂ) (vd :
    EuclideanSpace ℂ (Fin d)) (wLoc : Cluster → Device → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℂ (Fin d) := ((θ : ℂ) / (((Real.sqrt ρ * Real.sqrt (Pd / sumVuPowerC) *
    pathLossY0 * (totalActiveDevices C A : ℝ) : ℝ) : ℂ) * fo)) • vd + realToComplexVec
    ((totalActiveDevices C A : ℝ)⁻¹ • ∑ x ∈ C, ∑ y ∈ A x, vecEntryMean (wLoc x y) • onesVec d)
@[simp] theorem interModelEstimate_apply {d : ℕ} {Cluster Device : Type*} (C : Finset Cluster)
    (A : Cluster → Finset Device) (ρ Pd sumVuPowerC pathLossY0 θ : ℝ) (fo : ℂ) (vd :
    EuclideanSpace ℂ (Fin d)) (wLoc : Cluster → Device → EuclideanSpace ℝ (Fin d)) :
    interModelEstimate C A ρ Pd sumVuPowerC pathLossY0 θ fo vd wLoc = ((θ : ℂ) / (((Real.sqrt ρ *
    Real.sqrt (Pd / sumVuPowerC) * pathLossY0 * (totalActiveDevices C A : ℝ) : ℝ) : ℂ) * fo)) • vd
    + realToComplexVec ((totalActiveDevices C A : ℝ)⁻¹ • ∑ x ∈ C, ∑ y ∈ A x, vecEntryMean (wLoc x
    y) • onesVec d) := by rfl
/-- Inter-cluster uplink estimation error vector summed across collaborating clusters `C`. -/
noncomputable def interUplinkError {d : ℕ} {Cluster Device : Type*} (C : Finset Cluster) (A :
    Cluster → Finset Device) (ρ θ : ℝ) (otherUplink : Cluster → Finset Cluster) (plInter :
    Cluster → Cluster → Device → ℝ) (plIntra : Cluster → Device → ℝ) (fInter : Cluster → Cluster →
    Device → ℂ) (fIntra : Cluster → Device → ℂ) (wLoc : Cluster → Device → EuclideanSpace ℝ
    (Fin d)) (nu : Cluster → EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) := (∑ x ∈ C, ∑ y
    ∈ A x, ((θ - vecEntryStd (wLoc x y) : ℝ) : ℂ) • realToComplexVec (normalizeVec (wLoc x y))) +
    (θ : ℂ) • (∑ z ∈ C, ∑ x ∈ otherUplink z, ∑ y ∈ A x, (((plInter z x y / plIntra x y : ℝ) : ℂ) *
    (fInter z x y / fIntra x y)) • realToComplexVec (normalizeVec (wLoc x y))) + ((θ / Real.sqrt ρ
    : ℝ) : ℂ) • ∑ z ∈ C, nu z
@[simp] theorem interUplinkError_apply {d : ℕ} {Cluster Device : Type*} (C : Finset Cluster) (A :
    Cluster → Finset Device) (ρ θ : ℝ) (otherUplink : Cluster → Finset Cluster) (plInter :
    Cluster → Cluster → Device → ℝ) (plIntra : Cluster → Device → ℝ) (fInter : Cluster → Cluster →
    Device → ℂ) (fIntra : Cluster → Device → ℂ) (wLoc : Cluster → Device → EuclideanSpace ℝ
    (Fin d)) (nu : Cluster → EuclideanSpace ℂ (Fin d)) : interUplinkError C A ρ θ otherUplink
    plInter plIntra fInter fIntra wLoc nu = (∑ x ∈ C, ∑ y ∈ A x, ((θ - vecEntryStd (wLoc x y) : ℝ)
    : ℂ) • realToComplexVec (normalizeVec (wLoc x y))) + (θ : ℂ) • (∑ z ∈ C, ∑ x ∈ otherUplink z,
    ∑ y ∈ A x, (((plInter z x y / plIntra x y : ℝ) : ℂ) * (fInter z x y / fIntra x y)) •
    realToComplexVec (normalizeVec (wLoc x y))) + ((θ / Real.sqrt ρ : ℝ) : ℂ) • ∑ z ∈ C, nu z :=
  by rfl
/-- Inter-cluster downlink estimation error vector at the reference device. -/
noncomputable def interDownlinkError {d : ℕ} {Cluster : Type*} (ρ Pd sumVuPowerC pathLossY0 θ : ℝ)
    (fo : ℂ) (otherServers : Finset Cluster) (collabSet : Cluster → Finset Cluster) (sumVuOther
    plDown : Cluster → ℝ) (fDown : Cluster → ℂ) (vu : Cluster → EuclideanSpace ℂ (Fin d)) (nd :
    EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) := ((θ : ℂ) / (((Real.sqrt ρ * Real.sqrt
    (Pd / sumVuPowerC) * pathLossY0 : ℝ) : ℂ) * fo)) • (∑ x ∈ otherServers, (((Real.sqrt (Pd /
    sumVuOther x) * plDown x : ℝ) : ℂ) * fDown x) • ∑ z ∈ collabSet x, vu z) + ((θ : ℂ) /
    (((Real.sqrt ρ * Real.sqrt (Pd / sumVuPowerC) * pathLossY0 : ℝ) : ℂ) * fo)) • nd
@[simp] theorem interDownlinkError_apply {d : ℕ} {Cluster : Type*} (ρ Pd sumVuPowerC pathLossY0 θ
    : ℝ) (fo : ℂ) (otherServers : Finset Cluster) (collabSet : Cluster → Finset Cluster)
    (sumVuOther plDown : Cluster → ℝ) (fDown : Cluster → ℂ) (vu : Cluster → EuclideanSpace ℂ
    (Fin d)) (nd : EuclideanSpace ℂ (Fin d)) : interDownlinkError ρ Pd sumVuPowerC pathLossY0 θ fo
    otherServers collabSet sumVuOther plDown fDown vu nd = ((θ : ℂ) / (((Real.sqrt ρ * Real.sqrt
    (Pd / sumVuPowerC) * pathLossY0 : ℝ) : ℂ) * fo)) • (∑ x ∈ otherServers, (((Real.sqrt (Pd /
    sumVuOther x) * plDown x : ℝ) : ℂ) * fDown x) • ∑ z ∈ collabSet x, vu z) + ((θ : ℂ) /
    (((Real.sqrt ρ * Real.sqrt (Pd / sumVuPowerC) * pathLossY0 : ℝ) : ℂ) * fo)) • nd := by rfl
/-- Exact decomposition of `interModelEstimate` into `coreModelAvg` plus scaled error vectors. -/
theorem interModelEstimate_eq_avg_add_errors {d : ℕ} {Cluster Device : Type*} (C : Finset Cluster)
    (A : Cluster → Finset Device) (hA : 0 < totalActiveDevices C A) {ρ Pd sumVuPowerC pathLossY0 :
    ℝ} (hρ : 0 < ρ) (hPd : 0 < Pd) (hvu : 0 < sumVuPowerC) {fo : ℂ} (hfo : fo ≠ 0) (hy0 : 0 <
    pathLossY0) (θ : ℝ) (otherUplink : Cluster → Finset Cluster) (plInter : Cluster → Cluster →
    Device → ℝ) (plIntra : Cluster → Device → ℝ) (fInter : Cluster → Cluster → Device → ℂ)
    (fIntra : Cluster → Device → ℂ) (wLoc : Cluster → Device → EuclideanSpace ℝ (Fin d)) (nu :
    Cluster → EuclideanSpace ℂ (Fin d)) (otherDown : Finset Cluster) (collabSet : Cluster → Finset
    Cluster) (sumVuOther plDown : Cluster → ℝ) (fDown : Cluster → ℂ) (nd : EuclideanSpace ℂ
    (Fin d)) :
    let vu := fun z ↦ uplinkReceivedSignal ρ z (A z) (otherUplink z) A (plInter z) plIntra
      (fInter z) fIntra wLoc (nu z)
    let vd := interDownlinkSignal C Pd sumVuPowerC pathLossY0 fo otherDown collabSet sumVuOther
      plDown fDown vu nd
    interModelEstimate C A ρ Pd sumVuPowerC pathLossY0 θ fo vd wLoc = realToComplexVec
    (coreModelAvg C A (fun x ↦ edgeModelAvg (A x) (wLoc x))) + ((totalActiveDevices C A : ℝ) :
    ℂ)⁻¹ • interUplinkError C A ρ θ otherUplink plInter plIntra fInter fIntra wLoc nu +
    ((totalActiveDevices C A : ℝ) : ℂ)⁻¹ • interDownlinkError ρ Pd sumVuPowerC pathLossY0 θ fo
    otherDown collabSet sumVuOther plDown fDown vu nd := by
  intro vu vd; rw [interModelEstimate_apply, coreModelAvg_eq_all_active_avg,
    realToComplexVec_smul, realToComplexVec_smul, realToComplexVec_sum, realToComplexVec_sum]
  simp_rw [realToComplexVec_sum, mean_vec_eq_sub_std, Finset.sum_sub_distrib]; ext i
  simp only [vd, vu, interDownlinkSignal_apply, uplinkReceivedSignal_apply,
    interUplinkError_apply, interDownlinkError_apply, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_inv, Finset.sum_add_distrib]
  simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  have h1 : (totalActiveDevices C A : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by exact_mod_cast hA.ne')
  have h2 := ofReal_sqrt_ne_zero hρ; have h3 := ofReal_sqrt_ne_zero (div_pos hPd hvu)
  have h4 : (pathLossY0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'; field_simp; ring

/-! ### MMSE Receive Normalizing Factors and Global Optimality -/
/-- Unnormalized intra-cluster MSE distortion objective as a quadratic function of `θ`. -/
noncomputable def intraMSEObjective {Device : Type*} (A : Finset Device) (σg : Device → ℝ)
    (β fGainSq pathGain ρ Ψ θ : ℝ) : ℝ := (∑ y ∈ A, (θ - σg y) ^ 2) + θ ^ 2 / ρ * Ψ +
  θ ^ 2 * β / (ρ * fGainSq * pathGain) * (ρ * (A.card : ℝ) + Ψ)
@[simp] theorem intraMSEObjective_apply {Device : Type*} (A : Finset Device) (σg : Device → ℝ)
    (β fGainSq pathGain ρ Ψ θ : ℝ) : intraMSEObjective A σg β fGainSq pathGain ρ Ψ θ =
    (∑ y ∈ A, (θ - σg y) ^ 2) + θ ^ 2 / ρ * Ψ + θ ^ 2 * β / (ρ * fGainSq * pathGain) * (ρ *
    (A.card : ℝ) + Ψ) := by rfl
private theorem intraDenom_pos {Device : Type*} {A : Finset Device} (hA : A.Nonempty)
    {β fGainSq pathGain ρ Ψ : ℝ} (hρ : 0 < ρ) (hΨ : 0 ≤ Ψ) (hβ : 0 ≤ β) (hf : 0 < fGainSq)
    (hp : 0 < pathGain) : 0 < (1 + β / (fGainSq * pathGain)) * ((A.card : ℝ) + Ψ / ρ) :=
  mul_pos (by positivity)
    (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hA.card_pos) (by positivity))
/-- Exact completion-of-the-square identity for `intraMSEObjective` around `intraOptimalTheta`. -/
theorem intraMSEObjective_sub_opt {Device : Type*} {A : Finset Device} (hA : A.Nonempty)
    (σg : Device → ℝ) {β fGainSq pathGain ρ Ψ : ℝ} (hρ : 0 < ρ) (hΨ : 0 ≤ Ψ) (hβ : 0 ≤ β)
    (hf : 0 < fGainSq) (hp : 0 < pathGain) (θ : ℝ) : intraMSEObjective A σg β fGainSq pathGain ρ Ψ
    θ - intraMSEObjective A σg β fGainSq pathGain ρ Ψ (intraOptimalTheta A σg β fGainSq pathGain ρ
    Ψ) = (1 + β / (fGainSq * pathGain)) * ((A.card : ℝ) + Ψ / ρ) * (θ - intraOptimalTheta A σg β
    fGainSq pathGain ρ Ψ) ^ 2 := by
  set θ₀ := intraOptimalTheta A σg β fGainSq pathGain ρ Ψ
  have hθ₀ : ∑ y ∈ A, σg y = ((1 + β / (fGainSq * pathGain)) * ((A.card : ℝ) + Ψ / ρ)) * θ₀ := by
    dsimp only [θ₀]; rw [intraOptimalTheta_def,
      mul_div_cancel₀ _ (intraDenom_pos hA hρ hΨ hβ hf hp).ne']
  have hsum (t : ℝ) : ∑ y ∈ A, (t - σg y) ^ 2 = (A.card : ℝ) * t ^ 2 - 2 * t * (∑ y ∈ A, σg y) +
    ∑ y ∈ A, σg y ^ 2 := by simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  rw [intraMSEObjective_apply, intraMSEObjective_apply, hsum θ, hsum θ₀, hθ₀]
  field_simp [hρ.ne', (mul_pos hf hp).ne']; ring
/-- Global optimality and strict uniqueness of `intraOptimalTheta` for `intraMSEObjective`. -/
theorem intraOptimalTheta_isGlobalMin {Device : Type*} {A : Finset Device} (hA : A.Nonempty)
    (σg : Device → ℝ) {β fGainSq pathGain ρ Ψ : ℝ} (hρ : 0 < ρ) (hΨ : 0 ≤ Ψ) (hβ : 0 ≤ β)
    (hf : 0 < fGainSq) (hp : 0 < pathGain) (θ : ℝ) :
    intraMSEObjective A σg β fGainSq pathGain ρ Ψ (intraOptimalTheta A σg β fGainSq pathGain ρ Ψ)
    ≤ intraMSEObjective A σg β fGainSq pathGain ρ Ψ θ ∧ (intraMSEObjective A σg β fGainSq pathGain
    ρ Ψ θ = intraMSEObjective A σg β fGainSq pathGain ρ Ψ (intraOptimalTheta A σg β fGainSq
    pathGain ρ Ψ) ↔ θ = intraOptimalTheta A σg β fGainSq pathGain ρ Ψ) := by
  have hd := intraMSEObjective_sub_opt hA σg hρ hΨ hβ hf hp θ
  have hK := intraDenom_pos hA hρ hΨ hβ hf hp
  refine ⟨by linarith [hd, mul_nonneg hK.le (sq_nonneg (θ - intraOptimalTheta A σg β fGainSq
    pathGain ρ Ψ))], ?_⟩
  rw [← sub_eq_zero, hd, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hK.ne', Or.inr⟩
/-- Unnormalized inter-cluster MSE distortion objective as a quadratic function of `θ`. -/
noncomputable def interMSEObjective {Cluster Device : Type*} (C : Finset Cluster)
    (A : Cluster → Finset Device) (σw : Cluster → Device → ℝ) (β fGainSq pathGain ρ Ψ θ : ℝ) :
    ℝ := (∑ x ∈ C, ∑ y ∈ A x, (θ - σw x y) ^ 2) + (C.card : ℝ) * (θ ^ 2 / ρ * Ψ) +
  θ ^ 2 * β / (ρ * fGainSq * pathGain) * (ρ * (totalActiveDevices C A : ℝ) + (C.card : ℝ) * Ψ)
@[simp] theorem interMSEObjective_apply {Cluster Device : Type*} (C : Finset Cluster)
    (A : Cluster → Finset Device) (σw : Cluster → Device → ℝ) (β fGainSq pathGain ρ Ψ θ : ℝ) :
    interMSEObjective C A σw β fGainSq pathGain ρ Ψ θ = (∑ x ∈ C, ∑ y ∈ A x, (θ - σw x y) ^ 2) +
    (C.card : ℝ) * (θ ^ 2 / ρ * Ψ) + θ ^ 2 * β / (ρ * fGainSq * pathGain) * (ρ *
    (totalActiveDevices C A : ℝ) + (C.card : ℝ) * Ψ) := by rfl
private theorem interMSE_eq_sigma_intraMSE {Cluster Device : Type*} (C : Finset Cluster)
    (A : Cluster → Finset Device) (σw : Cluster → Device → ℝ) (β fGainSq pathGain ρ Ψ θ : ℝ) :
    interMSEObjective C A σw β fGainSq pathGain ρ Ψ θ = intraMSEObjective (C.sigma A)
      (fun p ↦ σw p.1 p.2) β fGainSq pathGain ρ ((C.card : ℝ) * Ψ) θ ∧
    interOptimalTheta C A σw β fGainSq pathGain ρ Ψ = intraOptimalTheta (C.sigma A)
      (fun p ↦ σw p.1 p.2) β fGainSq pathGain ρ ((C.card : ℝ) * Ψ) :=
  ⟨by simp [Finset.sum_sigma', Finset.card_sigma]; ring,
   by simp [interOptimalTheta_def, intraOptimalTheta_def, Finset.sum_sigma', Finset.card_sigma]⟩
/-- Global optimality and strict uniqueness of `interOptimalTheta` for `interMSEObjective`. -/
theorem interOptimalTheta_isGlobalMin {Cluster Device : Type*} (C : Finset Cluster)
    (A : Cluster → Finset Device) (hA : 0 < totalActiveDevices C A) (σw : Cluster → Device → ℝ)
    {β fGainSq pathGain ρ Ψ : ℝ} (hρ : 0 < ρ) (hΨ : 0 ≤ Ψ) (hβ : 0 ≤ β) (hf : 0 < fGainSq)
    (hp : 0 < pathGain) (θ : ℝ) : interMSEObjective C A σw β fGainSq pathGain ρ Ψ
    (interOptimalTheta C A σw β fGainSq pathGain ρ Ψ) ≤ interMSEObjective C A σw β fGainSq
    pathGain ρ Ψ θ ∧ (interMSEObjective C A σw β fGainSq pathGain ρ Ψ θ = interMSEObjective C A σw
    β fGainSq pathGain ρ Ψ (interOptimalTheta C A σw β fGainSq pathGain ρ Ψ) ↔ θ =
    interOptimalTheta C A σw β fGainSq pathGain ρ Ψ) := by
  have h := intraOptimalTheta_isGlobalMin (A := C.sigma A) (Finset.card_pos.mp (by simpa
    [totalActiveDevices_apply, Finset.card_sigma] using hA)) (fun p ↦ σw p.1 p.2) hρ
    (mul_nonneg (Nat.cast_nonneg C.card) hΨ) hβ hf hp θ
  rwa [← (interMSE_eq_sigma_intraMSE C A σw β fGainSq pathGain ρ Ψ θ).1,
    ← (interMSE_eq_sigma_intraMSE C A σw β fGainSq pathGain ρ Ψ _).1,
    ← (interMSE_eq_sigma_intraMSE C A σw β fGainSq pathGain ρ Ψ θ).2] at h
/-- If `0 ≤ σg y ≤ θbo` on `A`, `intraOptimalTheta ∈ [0, θbo]` and `∑ (θ - σg)^2 ≤ |A| θbo^2`. -/
theorem intraOptimalTheta_mem_Icc_and_sum_sq_le {Device : Type*} {A : Finset Device}
    (hA : A.Nonempty) {σg : Device → ℝ} {θbo β fGainSq pathGain ρ Ψ : ℝ}
    (hσ : ∀ y ∈ A, 0 ≤ σg y ∧ σg y ≤ θbo) (hρ : 0 < ρ) (hΨ : 0 ≤ Ψ) (hβ : 0 ≤ β)
    (hf : 0 < fGainSq) (hp : 0 < pathGain) : (0 ≤ intraOptimalTheta A σg β fGainSq pathGain ρ Ψ ∧
    intraOptimalTheta A σg β fGainSq pathGain ρ Ψ ≤ θbo) ∧ ∑ y ∈ A, (intraOptimalTheta A σg β
    fGainSq pathGain ρ Ψ - σg y) ^ 2 ≤ (A.card : ℝ) * θbo ^ 2 := by
  set θ₀ := intraOptimalTheta A σg β fGainSq pathGain ρ Ψ
  obtain ⟨y₀, hy₀⟩ := hA; have hθbo := (hσ y₀ hy₀).1.trans (hσ y₀ hy₀).2
  have hden := intraDenom_pos ⟨y₀, hy₀⟩ hρ hΨ hβ hf hp
  have hge : (A.card : ℝ) ≤ (1 + β / (fGainSq * pathGain)) * ((A.card : ℝ) + Ψ / ρ) := by
    have := div_nonneg hβ (mul_pos hf hp).le; have := div_nonneg hΨ hρ.le; nlinarith
  have hnn : 0 ≤ θ₀ := by
    dsimp only [θ₀]; rw [intraOptimalTheta_def]
    exact div_nonneg (Finset.sum_nonneg fun y hy ↦ (hσ y hy).1) hden.le
  have hle : θ₀ ≤ θbo := by
    dsimp only [θ₀]; rw [intraOptimalTheta_def, div_le_iff₀ hden]
    exact (Finset.sum_le_sum fun y hy ↦ (hσ y hy).2).trans (by simp; nlinarith)
  exact ⟨⟨hnn, hle⟩, (Finset.sum_le_sum fun y hy ↦ sq_le_sq' (a := θ₀ - σg y) (b := θbo)
    (by linarith [(hσ y hy).2]) (by linarith [(hσ y hy).1])).trans_eq (by simp)⟩
/-- Inter-cluster counterpart of `intraOptimalTheta_mem_Icc_and_sum_sq_le`. -/
theorem interOptimalTheta_mem_Icc_and_sum_sq_le {Cluster Device : Type*} (C : Finset Cluster)
    (A : Cluster → Finset Device) (hA : 0 < totalActiveDevices C A)
    {σw : Cluster → Device → ℝ} {θb β fGainSq pathGain ρ Ψ : ℝ} (hσ : ∀ x ∈ C, ∀ y ∈ A x,
    0 ≤ σw x y ∧ σw x y ≤ θb) (hρ : 0 < ρ) (hΨ : 0 ≤ Ψ) (hβ : 0 ≤ β) (hf : 0 < fGainSq)
    (hp : 0 < pathGain) : (0 ≤ interOptimalTheta C A σw β fGainSq pathGain ρ Ψ ∧ interOptimalTheta
    C A σw β fGainSq pathGain ρ Ψ ≤ θb) ∧ ∑ x ∈ C, ∑ y ∈ A x, (interOptimalTheta C A σw β fGainSq
    pathGain ρ Ψ - σw x y) ^ 2 ≤ (totalActiveDevices C A : ℝ) * θb ^ 2 := by
  have hr := intraOptimalTheta_mem_Icc_and_sum_sq_le (A := C.sigma A) (Finset.card_pos.mp (by
    simpa [totalActiveDevices_apply, Finset.card_sigma] using hA)) (fun p hp ↦ hσ p.1
    (Finset.mem_sigma.mp hp).1 p.2 (Finset.mem_sigma.mp hp).2) hρ (mul_nonneg (Nat.cast_nonneg
    C.card) hΨ) hβ hf hp
  rwa [Finset.sum_sigma', (interMSE_eq_sigma_intraMSE C A σw β fGainSq pathGain ρ Ψ 0).2,
    totalActiveDevices_apply, ← Finset.card_sigma]
/-- Counterexample: `intraOptimalTheta ≤ θbo` alone does not imply `∑ (θ - σg)^2 ≤ |A| θbo^2`. -/
theorem exists_theta_le_bound_not_sum_sq_le :
    ∃ (g : Unit → EuclideanSpace ℝ (Fin 2)) (β fGainSq pathGain ρ Ψ θbo : ℝ), 0 < ρ ∧ 0 ≤ Ψ ∧
      0 ≤ β ∧ 0 < fGainSq ∧ 0 < pathGain ∧ 0 < θbo ∧ intraOptimalTheta ({()} : Finset Unit)
      (fun y ↦ vecEntryStd (g y)) β fGainSq pathGain ρ Ψ ≤ θbo ∧ (({()} : Finset Unit).card : ℝ) *
      θbo ^ 2 < ∑ y ∈ ({()} : Finset Unit), (intraOptimalTheta ({()} : Finset Unit) (fun y' ↦
      vecEntryStd (g y')) β fGainSq pathGain ρ Ψ - vecEntryStd (g y)) ^ 2 := by
  let g₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i.1 = 0 then 100 else -100
  have hs : vecEntryStd g₀ = 100 := by
    have hm : vecEntryMean g₀ = 0 := by
      rw [vecEntryMean_apply, Fin.sum_univ_two]; dsimp [g₀]; norm_num
    rw [vecEntryStd_apply, show vecEntryVar g₀ = 100 ^ 2 from by
      rw [vecEntryVar_apply, hm, Fin.sum_univ_two]; dsimp [g₀]; norm_num,
      Real.sqrt_sq (by norm_num)]
  refine ⟨fun _ ↦ g₀, 99, 1, 1, 1, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_⟩ <;> (rw [intraOptimalTheta_def]; simp [hs]; norm_num)

/-! ### Conditioned Binomial Inverse Moments and Multi-Cluster Asymptotics -/
private theorem one_sub_one_sub_pow_pos {M : ℕ} (hM : 1 ≤ M) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) : 0 < 1 - (1 - (p : ℝ)) ^ M :=
  sub_pos.mpr <| (pow_le_pow_of_le_one (by linarith) (by linarith) hM).trans_lt (by linarith)
private theorem binomial_real_pos_set (M : ℕ) (p : unitInterval) :
    (binomial M p).real {m : ℕ | 0 < m} = 1 - (1 - (p : ℝ)) ^ M := by
  rw [show ({m : ℕ | 0 < m} : Set ℕ) = ({0} : Set ℕ)ᶜ from by ext m; simp [Nat.pos_iff_ne_zero],
    probReal_compl_eq_one_sub .of_discrete, binomial_real_zero]
private theorem isProb_cond_binomial_pos {M : ℕ} (hM : 1 ≤ M) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    IsProbabilityMeasure (cond (binomial M p) {m : ℕ | 0 < m}) :=
  cond_isProbabilityMeasure fun h0 ↦ by
    have hs := one_sub_one_sub_pow_pos hM hp0 hp1
    rw [← binomial_real_pos_set, measureReal_def, h0] at hs; simp at hs
/-- Joint product distribution of independent `Binomial(M, p)` counts across `C` clusters. -/
noncomputable def clusterBinomialMeasure (C M : ℕ) (p : unitInterval) : Measure (Fin C → ℕ) :=
  Measure.pi fun _ : Fin C ↦ binomial M p
theorem clusterBinomialMeasure_def (C M : ℕ) (p : unitInterval) :
    clusterBinomialMeasure C M p = Measure.pi fun _ : Fin C ↦ binomial M p := by rfl
/-- Event `{m : Fin C → ℕ | ∀ c, 0 < m c}` that every collaborating cluster is active. -/
def allClustersActiveSet (C : ℕ) : Set (Fin C → ℕ) := {m : Fin C → ℕ | ∀ c, 0 < m c}
theorem allClustersActiveSet_def (C : ℕ) :
    allClustersActiveSet C = {m : Fin C → ℕ | ∀ c, 0 < m c} := by rfl
@[simp] theorem mem_allClustersActiveSet_iff {C : ℕ} {m : Fin C → ℕ} :
    m ∈ allClustersActiveSet C ↔ ∀ c, 0 < m c := by rfl
private theorem cond_clusterBinomialMeasure_eq_pi (C : ℕ) {M : ℕ} (hM : 1 ≤ M) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    cond (clusterBinomialMeasure C M p) (allClustersActiveSet C) =
      Measure.pi fun _ : Fin C ↦ cond (binomial M p) {k : ℕ | 0 < k} := by
  have := isProb_cond_binomial_pos hM hp0 hp1; refine Measure.ext_of_singleton fun m ↦ ?_
  rw [cond_apply .of_discrete, clusterBinomialMeasure_def, show allClustersActiveSet C =
      Set.univ.pi fun _ : Fin C ↦ {k : ℕ | 0 < k} from by ext x; simp [allClustersActiveSet],
    show ({m} : Set (Fin C → ℕ)) = Set.univ.pi fun c ↦ {m c} from by ext x; simp [funext_iff],
    ← Set.pi_inter_distrib, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, cond_apply
    (.of_discrete : MeasurableSet {k : ℕ | 0 < k}), Finset.prod_mul_distrib, ENNReal.inv_pow]
private theorem ae_mem_Icc_cond_binomial (M : ℕ) (p : unitInterval) :
    ∀ᵐ m ∂(cond (binomial M p) {m : ℕ | 0 < m}), 1 ≤ m ∧ m ≤ M := by
  rw [ae_iff_of_countable]; intro m hm; rw [cond_apply .of_discrete] at hm
  have hne := right_ne_zero_of_mul hm
  exact ⟨Nat.pos_of_ne_zero fun h0 ↦ hne (by subst h0; simp), le_of_not_gt fun hgt ↦
    hne (measure_mono_null Set.inter_subset_right
      (by rw [binomial_singleton, Nat.choose_eq_zero_of_lt hgt]; simp))⟩
private theorem ae_mem_grid_cond_clusterBinomial (C M : ℕ) (p : unitInterval) :
    ∀ᵐ m ∂(cond (clusterBinomialMeasure C M p) (allClustersActiveSet C)),
      ∀ c : Fin C, 1 ≤ m c ∧ m c ≤ M := by
  rw [ae_iff_of_countable]; intro m hm c; rw [cond_apply .of_discrete] at hm
  have hne := right_ne_zero_of_mul hm
  refine ⟨by_contra fun hle ↦ hne (by rw [show allClustersActiveSet C ∩ {m} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx, hxm⟩ ↦ hle (hxm ▸ hx c), measure_empty]),
    le_of_not_gt fun hgt ↦ hne (measure_mono_null Set.inter_subset_right ?_)⟩
  rw [clusterBinomialMeasure_def, Measure.pi_singleton]; exact Finset.prod_eq_zero
    (Finset.mem_univ c) (by rw [binomial_singleton, Nat.choose_eq_zero_of_lt hgt]; simp)
private theorem integrable_cond_clusterBinomial (C M : ℕ) (p : unitInterval)
    (G : (Fin C → ℕ) → ℝ) :
    Integrable G (cond (clusterBinomialMeasure C M p) (allClustersActiveSet C)) :=
  (Measure.ae_mem_finset_iff.mp ((ae_mem_grid_cond_clusterBinomial C M p).mono fun _ hm ↦
    Fintype.mem_piFinset.mpr fun c ↦ Finset.mem_Icc.mpr (hm c))) ▸
    integrable_finsetSum_measure.mpr fun _ _ ↦ (integrable_dirac (by simp)).smul_measure
      (measure_ne_top _ _)
private theorem cond_binomial_singleton_real {M : ℕ} (hM : 1 ≤ M) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {m : ℕ} (hm : m ∈ Finset.Icc 1 M) :
    ((cond (binomial M p) {k : ℕ | 0 < k}) {m}).toReal = ((1 - (p : ℝ)) ^ M /
      (1 - (1 - (p : ℝ)) ^ M)) * (M.choose m : ℝ) * ((p : ℝ) / (1 - (p : ℝ))) ^ m := by
  have hs := one_sub_one_sub_pow_pos hM hp0 hp1
  rw [cond_apply .of_discrete, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr
      (Nat.lt_of_succ_le (Finset.mem_Icc.mp hm).1)), ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, binomial_real_pos_set, ← measureReal_def, binomial_real_singleton,
    show (1 - (p : ℝ)) ^ M = (1 - (p : ℝ)) ^ (M - m) * (1 - (p : ℝ)) ^ m from by
      rw [← pow_add, Nat.sub_add_cancel (Finset.mem_Icc.mp hm).2], div_pow]
  field_simp [(by linarith : 1 - (p : ℝ) ≠ 0), hs.ne']
private theorem cond_clusterBinomial_integral (C : ℕ) {M : ℕ} (hM : 1 ≤ M) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (F : (Fin C → ℕ) → ℝ) :
    ∫ m, F m ∂(cond (clusterBinomialMeasure C M p) (allClustersActiveSet C)) =
      ((1 - (p : ℝ)) ^ M / (1 - (1 - (p : ℝ)) ^ M)) ^ C * ∑ m ∈ Fintype.piFinset (fun _ : Fin C ↦
        Finset.Icc 1 M), (∏ c : Fin C, (M.choose (m c) : ℝ)) * F m * ((p : ℝ) / (1 - (p : ℝ))) ^
          (∑ c : Fin C, m c) := by
  have := isProb_cond_binomial_pos hM hp0 hp1
  rw [integral_eq_setIntegral ((ae_mem_grid_cond_clusterBinomial C M p).mono fun _ hm ↦
    Fintype.mem_piFinset.mpr fun c ↦ Finset.mem_Icc.mpr (hm c)),
    setIntegral_finset _ (IntegrableOn.of_finite (Finset.finite_toSet _)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [smul_eq_mul, measureReal_def, cond_clusterBinomialMeasure_eq_pi C hM hp0 hp1,
    Measure.pi_singleton, ENNReal.toReal_prod, Finset.prod_congr rfl fun c _ ↦
      cond_binomial_singleton_real hM hp0 hp1 (Fintype.mem_piFinset.mp hm c)]
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum]; ring
private theorem cond_binomial_integral_pos {M : ℕ} (hM : 1 ≤ M) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (f : ℕ → ℝ) :
    ∫ m, f m ∂(cond (binomial M p) {m : ℕ | 0 < m}) = (1 - (p : ℝ)) ^ M / (1 - (1 - (p : ℝ)) ^ M)
      * ∑ m ∈ Finset.Icc 1 M, (M.choose m : ℝ) * f m * ((p : ℝ) / (1 - (p : ℝ))) ^ m := by
  have := isProb_cond_binomial_pos hM hp0 hp1
  rw [integral_eq_setIntegral ((ae_mem_Icc_cond_binomial M p).mono fun _ ↦ Finset.mem_Icc.mpr),
    setIntegral_finset _ (IntegrableOn.of_finite (Finset.finite_toSet _)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun m hm ↦ by
    rw [smul_eq_mul, measureReal_def, cond_binomial_singleton_real hM hp0 hp1 hm]; ring
/-- Closed-form conditional inverse moment of an active single-cluster Binomial device count. -/
theorem cond_binomial_inv_moment {M : ℕ} (hM : 1 ≤ M) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) : ∫ m, (m : ℝ)⁻¹ ∂(cond (binomial M p) {m : ℕ | 0 < m}) = (1 - (p : ℝ))
    ^ M / (1 - (1 - (p : ℝ)) ^ M) * ∑ m ∈ Finset.Icc 1 M, (M.choose m : ℝ) * (m : ℝ)⁻¹ * ((p : ℝ)
    / (1 - (p : ℝ))) ^ m := cond_binomial_integral_pos hM hp0 hp1 _
/-- Closed-form conditional inverse-square moment of an active single-cluster Binomial count. -/
theorem cond_binomial_inv_sq_moment {M : ℕ} (hM : 1 ≤ M) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) : ∫ m, ((m : ℝ) ^ 2)⁻¹ ∂(cond (binomial M p) {m : ℕ | 0 < m}) = (1 -
    (p : ℝ)) ^ M / (1 - (1 - (p : ℝ)) ^ M) * ∑ m ∈ Finset.Icc 1 M, (M.choose m : ℝ) *
    ((m : ℝ) ^ 2)⁻¹ * ((p : ℝ) / (1 - (p : ℝ))) ^ m := cond_binomial_integral_pos hM hp0 hp1 _
/-- Repaired multi-cluster conditional inverse moment of total active devices `∑ c, m c`. -/
theorem cond_clusterBinomial_total_inv_moment {C M : ℕ} (hM : 1 ≤ M)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∫ m, (∑ c : Fin C, (m c : ℝ))⁻¹ ∂(cond (clusterBinomialMeasure C M p)
      (allClustersActiveSet C)) = ((1 - (p : ℝ)) ^ M / (1 - (1 - (p : ℝ)) ^ M)) ^ C *
      ∑ m ∈ Fintype.piFinset (fun _ : Fin C ↦ Finset.Icc 1 M), (∏ c : Fin C, (M.choose (m c) :
        ℝ)) * (∑ c : Fin C, (m c : ℝ))⁻¹ * ((p : ℝ) / (1 - (p : ℝ))) ^ (∑ c : Fin C, m c) :=
  cond_clusterBinomial_integral C hM hp0 hp1 _
/-- Repaired multi-cluster conditional inverse-square moment of `∑ c, m c`. -/
theorem cond_clusterBinomial_total_inv_sq_moment {C M : ℕ} (hM : 1 ≤ M)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∫ m, ((∑ c : Fin C, (m c : ℝ)) ^ 2)⁻¹ ∂(cond (clusterBinomialMeasure C M p)
        (allClustersActiveSet C)) = ((1 - (p : ℝ)) ^ M / (1 - (1 - (p : ℝ)) ^ M)) ^ C *
      ∑ m ∈ Fintype.piFinset (fun _ : Fin C ↦ Finset.Icc 1 M), (∏ c : Fin C, (M.choose (m c) :
        ℝ)) * ((∑ c : Fin C, (m c : ℝ)) ^ 2)⁻¹ * ((p : ℝ) / (1 - (p : ℝ))) ^ (∑ c : Fin C, m c) :=
  cond_clusterBinomial_integral C hM hp0 hp1 _
/-- Repaired multi-cluster conditional expectation of `∑ c, (m c)² / (∑ c', m c')²`. -/
theorem cond_clusterBinomial_sq_ratio_moment {C M : ℕ} (hM : 1 ≤ M)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∫ m, (∑ c : Fin C, (m c : ℝ) ^ 2 / (∑ c' : Fin C, (m c' : ℝ)) ^ 2) ∂(cond
        (clusterBinomialMeasure C M p) (allClustersActiveSet C)) = ((1 - (p : ℝ)) ^ M / (1 - (1 -
      (p : ℝ)) ^ M)) ^ C * ∑ m ∈ Fintype.piFinset (fun _ : Fin C ↦ Finset.Icc 1 M), (∏ c : Fin C,
      (M.choose (m c) : ℝ)) * (∑ c : Fin C, (m c : ℝ) ^ 2 / (∑ c' : Fin C, (m c' : ℝ)) ^ 2) *
      ((p : ℝ) / (1 - (p : ℝ))) ^ (∑ c : Fin C, m c) :=
  cond_clusterBinomial_integral C hM hp0 hp1 _
/-- At `C = 1`, the multi-cluster conditional inverse moment equals the single-cluster sum. -/
theorem cond_clusterBinomial_one_eq_paper_formula {M : ℕ} (hM : 1 ≤ M) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) : ∫ m, (∑ c : Fin 1, (m c : ℝ))⁻¹ ∂(cond
    (clusterBinomialMeasure 1 M p) (allClustersActiveSet 1)) = ((1 - (p : ℝ)) ^ M / (1 - (1 - (p :
    ℝ)) ^ M)) ^ 1 * ∑ m ∈ Finset.Icc 1 M, ((1 * M).choose m : ℝ) * (m : ℝ)⁻¹ * ((p : ℝ) / (1 -
    (p : ℝ))) ^ m := by
  rw [cond_clusterBinomial_total_inv_moment hM hp0 hp1]; congr 1
  exact Finset.sum_bij (fun m _ ↦ m 0) (fun m hm ↦ Fintype.mem_piFinset.mp hm 0)
    (fun m₁ _ m₂ _ h ↦ by ext i; rw [Subsingleton.elim i 0]; exact h)
    (fun k hk ↦ ⟨fun _ ↦ k, Fintype.mem_piFinset.mpr fun _ ↦ hk, rfl⟩) (fun _ _ ↦ by simp)
/-- Counterexample at `C = 2, M = 2, p = 1/2` separating exact moments from truncated sums. -/
theorem cond_clusterBinomial_two_two_ne_paper_formula :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let ν := cond (clusterBinomialMeasure 2 2 p) (allClustersActiveSet 2)
    (∫ m, (∑ c : Fin 2, (m c : ℝ))⁻¹ ∂ν = 43 / 108 ∧ ∫ m, (∑ c : Fin 2, (m c : ℝ))⁻¹ ∂ν ≠
      ((1 - (p : ℝ)) ^ 2 / (1 - (1 - (p : ℝ)) ^ 2)) ^ 2 * ∑ m ∈ Finset.Icc 2 4, (Nat.choose 4 m :
      ℝ) * (m : ℝ)⁻¹ * ((p : ℝ) / (1 - (p : ℝ))) ^ m) ∧ (∫ m, ((∑ c : Fin 2, (m c : ℝ)) ^ 2)⁻¹
      ∂ν = 217 / 1296 ∧ ∫ m, ((∑ c : Fin 2, (m c : ℝ)) ^ 2)⁻¹ ∂ν ≠ ((1 - (p : ℝ)) ^ 2 / (1 - (1 -
      (p : ℝ)) ^ 2)) ^ 2 * ∑ m ∈ Finset.Icc 2 4, (Nat.choose 4 m : ℝ) * ((m : ℝ) ^ 2)⁻¹ * ((p : ℝ)
      / (1 - (p : ℝ))) ^ m) ∧ ∫ m, (∑ c : Fin 2, (m c : ℝ) ^ 2 / (∑ c' : Fin 2, (m c' : ℝ)) ^ 2)
      ∂ν = 85 / 162 := by
  intro p ν
  have hp : 0 < (p : ℝ) ∧ (p : ℝ) < 1 := ⟨by dsimp [p]; norm_num, by dsimp [p]; norm_num⟩
  have hpi : Fintype.piFinset (fun _ : Fin 2 ↦ Finset.Icc 1 2) =
      {![1, 1], ![1, 2], ![2, 1], ![2, 2]} := by
    ext m; simp [Fin.forall_fin_two, funext_iff]; omega
  have eval22 {F : (Fin 2 → ℕ) → ℝ} : ∫ m, F m ∂ν =
      1 / 9 * (4 * F ![1, 1] + 2 * F ![1, 2] + 2 * F ![2, 1] + F ![2, 2]) := by
    rw [cond_clusterBinomial_integral 2 (by decide) hp.1 hp.2, hpi]
    simp [p, Fin.sum_univ_two, Fin.prod_univ_two]; ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> (rw [eval22]; try rw [show Finset.Icc (2 : ℕ) 4 =
    {2, 3, 4} by decide]) <;> simp [p, Fin.sum_univ_two, show Nat.choose 4 2 = 6 by decide] <;>
    norm_num
/-- Deterministic bounds on active-device inverse sums and squared ratios when `1 ≤ m c ≤ M`. -/
theorem active_cluster_deterministic_bounds {C M : ℕ} (hC : 1 ≤ C) {m : Fin C → ℕ}
    (hm : ∀ c, 1 ≤ m c ∧ m c ≤ M) :
    (∑ c : Fin C, (m c : ℝ))⁻¹ ≤ (C : ℝ)⁻¹ ∧ ((∑ c : Fin C, (m c : ℝ)) ^ 2)⁻¹ ≤ ((C : ℝ) ^ 2)⁻¹
      ∧ ∑ c : Fin C, (m c : ℝ) ^ 2 / (∑ c' : Fin C, (m c' : ℝ)) ^ 2 ≤ (M : ℝ) ^ 2 / (C : ℝ) ∧
      (∑ c : Fin C, (m c : ℝ))⁻¹ ≤ ∑ c : Fin C, (m c : ℝ) ^ 2 / (∑ c' : Fin C, (m c' : ℝ)) ^ 2 :=
    by
  set S := ∑ c : Fin C, (m c : ℝ); have hCpos : (0 : ℝ) < C := Nat.cast_pos.mpr hC
  have hS_ge : (C : ℝ) ≤ S := by simpa using Finset.sum_le_sum (s := Finset.univ) fun c _ ↦
    (by exact_mod_cast (hm c).1 : (1 : ℝ) ≤ m c)
  have hS_sq_ge : (C : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hCpos.le hS_ge 2
  have hsum_sq_le : ∑ c : Fin C, (m c : ℝ) ^ 2 ≤ (C : ℝ) * (M : ℝ) ^ 2 := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun c _ ↦
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (hm c).2 : (m c : ℝ) ≤ M) 2
  have hS_le_sq : S ≤ ∑ c : Fin C, (m c : ℝ) ^ 2 :=
    Finset.sum_le_sum fun c _ ↦ by nlinarith [(by exact_mod_cast (hm c).1 : (1 : ℝ) ≤ m c)]
  refine ⟨inv_anti₀ hCpos hS_ge, inv_anti₀ (sq_pos_of_pos hCpos) hS_sq_ge, ?_, ?_⟩
  · rw [← Finset.sum_div]; exact (div_le_div₀ (by positivity) hsum_sq_le (sq_pos_of_pos hCpos)
      hS_sq_ge).trans_eq (by field_simp [hCpos.ne'])
  · rw [← Finset.sum_div, show S⁻¹ = S / S ^ 2 from by field_simp [(hCpos.trans_le hS_ge).ne']]
    exact div_le_div_of_nonneg_right hS_le_sq (sq_nonneg S)
private theorem tendsto_cond_clusterBinomial_squeeze {M : ℕ} (hM : 1 ≤ M) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (F : (C : ℕ) → (Fin (C + 1) → ℕ) → ℝ)
    (w B : ℕ → ℝ) (hw : ∀ C, 0 ≤ w C) (hlim : Tendsto B atTop (nhds 0))
    (hF : ∀ C m, (∀ c : Fin (C + 1), 1 ≤ m c ∧ m c ≤ M) → 0 ≤ F C m ∧ w C * F C m ≤ B C) :
    Tendsto (fun C : ℕ ↦ w C * ∫ m, F C m ∂(cond (clusterBinomialMeasure (C + 1) M p)
      (allClustersActiveSet (C + 1)))) atTop (nhds 0) := by
  refine squeeze_zero (fun C ↦ mul_nonneg (hw C) (integral_nonneg_of_ae
    ((ae_mem_grid_cond_clusterBinomial (C + 1) M p).mono fun _ hm ↦ (hF C _ hm).1)))
    (fun C ↦ ?_) hlim
  have := isProb_cond_binomial_pos hM hp0 hp1
  have : IsProbabilityMeasure (cond (clusterBinomialMeasure (C + 1) M p)
      (allClustersActiveSet (C + 1))) := by
    rw [cond_clusterBinomialMeasure_eq_pi (C + 1) hM hp0 hp1]; infer_instance
  rw [← integral_const_mul]; exact (integral_mono_ae ((integrable_cond_clusterBinomial
    (C + 1) M p _).const_mul _) (integrable_const _) ((ae_mem_grid_cond_clusterBinomial (C + 1)
    M p).mono fun _ hm ↦ (hF C _ hm).2)).trans_eq (by simp)
private theorem tendsto_inv_succ_atTop :
    Tendsto (fun C : ℕ ↦ ((C + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat
    1))
/-- Conditional expectation comparison `E{1 / |A|} ≤ E{∑_c |A^c|² / |A|²}` under active rows. -/
theorem cond_clusterBinomial_inv_le_sq_ratio {C M : ℕ} (hC : 1 ≤ C)
    (p : unitInterval) : ∫ m, (∑ c : Fin C, (m c : ℝ))⁻¹ ∂(cond (clusterBinomialMeasure C M p)
    (allClustersActiveSet C)) ≤ ∫ m, (∑ c : Fin C, (m c : ℝ) ^ 2 / (∑ c' : Fin C, (m c' : ℝ)) ^
    2) ∂(cond (clusterBinomialMeasure C M p) (allClustersActiveSet C)) :=
  integral_mono_ae (integrable_cond_clusterBinomial C M p _) (integrable_cond_clusterBinomial C M
    p _) ((ae_mem_grid_cond_clusterBinomial C M p).mono fun _ hm ↦
      (active_cluster_deterministic_bounds hC hm).2.2.2)
/-- Large-cluster asymptotic vanishing `E{1 / |A|} → 0` as the number of clusters grows. -/
theorem tendsto_cond_clusterBinomial_total_inv {M : ℕ} (hM : 1 ≤ M) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    Tendsto (fun C : ℕ ↦ ∫ m, (∑ c : Fin (C + 1), (m c : ℝ))⁻¹ ∂(cond
      (clusterBinomialMeasure (C + 1) M p) (allClustersActiveSet (C + 1)))) atTop (nhds 0) := by
  simpa only [one_mul] using tendsto_cond_clusterBinomial_squeeze hM hp0 hp1
    (fun C m ↦ (∑ c : Fin (C + 1), (m c : ℝ))⁻¹) (fun _ ↦ 1) (fun C ↦ ((C + 1 : ℕ) : ℝ)⁻¹)
    (fun _ ↦ zero_le_one) tendsto_inv_succ_atTop fun C m hm ↦ ⟨by positivity, by
      simpa only [one_mul] using (active_cluster_deterministic_bounds (Nat.succ_pos C) hm).1⟩
/-- Large-cluster asymptotic vanishing `E{1 / |A|²} → 0` as the number of clusters grows. -/
theorem tendsto_cond_clusterBinomial_total_inv_sq {M : ℕ} (hM : 1 ≤ M) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) : Tendsto (fun C : ℕ ↦ ∫ m, ((∑ c : Fin (C + 1),
    (m c : ℝ)) ^ 2)⁻¹ ∂(cond (clusterBinomialMeasure (C + 1) M p) (allClustersActiveSet (C + 1))))
    atTop (nhds 0) := by
  simpa only [one_mul] using tendsto_cond_clusterBinomial_squeeze hM hp0 hp1
    (fun C m ↦ ((∑ c : Fin (C + 1), (m c : ℝ)) ^ 2)⁻¹) (fun _ ↦ 1)
    (fun C ↦ (((C + 1 : ℕ) : ℝ) ^ 2)⁻¹) (fun _ ↦ zero_le_one)
    (by simpa only [inv_pow, zero_pow two_ne_zero] using tendsto_inv_succ_atTop.pow 2)
    fun C m hm ↦ ⟨by positivity, by
      simpa only [one_mul] using (active_cluster_deterministic_bounds (Nat.succ_pos C) hm).2.1⟩
/-- Large-cluster asymptotic vanishing `(C + 1) * E{1 / |A|²} → 0` under cluster scaling. -/
theorem tendsto_mul_cond_clusterBinomial_total_inv_sq {M : ℕ} (hM : 1 ≤ M) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) : Tendsto (fun C : ℕ ↦ ((C + 1 : ℕ) : ℝ) * ∫ m,
    ((∑ c : Fin (C + 1), (m c : ℝ)) ^ 2)⁻¹ ∂(cond (clusterBinomialMeasure (C + 1) M p)
    (allClustersActiveSet (C + 1)))) atTop (nhds 0) := by
  refine tendsto_cond_clusterBinomial_squeeze hM hp0 hp1
    (fun C m ↦ ((∑ c : Fin (C + 1), (m c : ℝ)) ^ 2)⁻¹) (fun C ↦ ((C + 1 : ℕ) : ℝ))
    (fun C ↦ ((C + 1 : ℕ) : ℝ)⁻¹) (fun C ↦ Nat.cast_nonneg _) tendsto_inv_succ_atTop
    fun C m hm ↦ ⟨by positivity, ?_⟩
  have hC : ((C + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero C)
  exact (mul_le_mul_of_nonneg_left (active_cluster_deterministic_bounds (Nat.succ_pos C) hm).2.1
    (Nat.cast_nonneg _)).trans_eq (by field_simp [hC])
/-- Large-cluster asymptotic vanishing `E{∑_c |A^c|² / |A|²} → 0` as cluster count grows. -/
theorem tendsto_cond_clusterBinomial_sq_ratio {M : ℕ} (hM : 1 ≤ M) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) : Tendsto (fun C : ℕ ↦ ∫ m, (∑ c : Fin (C + 1),
    (m c : ℝ) ^ 2 / (∑ c' : Fin (C + 1), (m c' : ℝ)) ^ 2) ∂(cond (clusterBinomialMeasure (C + 1)
    M p) (allClustersActiveSet (C + 1)))) atTop (nhds 0) := by
  simpa only [one_mul] using tendsto_cond_clusterBinomial_squeeze hM hp0 hp1
    (fun C m ↦ ∑ c : Fin (C + 1), (m c : ℝ) ^ 2 / (∑ c' : Fin (C + 1), (m c' : ℝ)) ^ 2)
    (fun _ ↦ 1) (fun C ↦ (M : ℝ) ^ 2 / ((C + 1 : ℕ) : ℝ)) (fun _ ↦ zero_le_one)
    (by simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := (M : ℝ) ^ 2)).mul tendsto_inv_succ_atTop)
    fun C m hm ↦ ⟨Finset.sum_nonneg fun _ _ ↦ by positivity, by
      simpa only [one_mul] using (active_cluster_deterministic_bounds (Nat.succ_pos C) hm).2.2.1⟩

/-! ### Positive Random Variable Inverse-Moment Inequality and Repaired MSE Bounds -/
private theorem integrable_inv_sq_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {a b : ℝ} (hX : AEStronglyMeasurable X P)
    (ha : 0 < a) (hbound : ∀ᵐ ω ∂P, a ≤ X ω ∧ X ω ≤ b) :
    Integrable (fun ω ↦ (X ω)⁻¹) P ∧ Integrable (fun ω ↦ ((X ω) ^ 2)⁻¹) P :=
  ⟨Integrable.of_mem_Icc b⁻¹ a⁻¹ hX.aemeasurable.inv (hbound.mono fun _ h ↦
    ⟨inv_anti₀ (ha.trans_le h.1) h.2, inv_anti₀ ha h.1⟩),
   Integrable.of_mem_Icc (b ^ 2)⁻¹ (a ^ 2)⁻¹ (hX.aemeasurable.pow_const 2).inv (hbound.mono
    fun _ h ↦ ⟨inv_anti₀ (sq_pos_of_pos (ha.trans_le h.1)) (pow_le_pow_left₀
      (ha.trans_le h.1).le h.2 2), inv_anti₀ (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le h.1 2)⟩)⟩
/-- For `a ≤ X ≤ b` a.e. (`0 < a`) on a probability space, `E{X⁻¹} ≤ E{X} * E{(X²)⁻¹}`. -/
theorem integral_inv_le_integral_mul_integral_inv_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {a b : ℝ} (hX : AEStronglyMeasurable X P)
    (ha : 0 < a) (hbound : ∀ᵐ ω ∂P, a ≤ X ω ∧ X ω ≤ b) :
    ∫ ω, (X ω)⁻¹ ∂P ≤ (∫ ω, X ω ∂P) * ∫ ω, ((X ω) ^ 2)⁻¹ ∂P := by
  have hintX := Integrable.of_mem_Icc a b hX.aemeasurable hbound
  obtain ⟨hi1, hi2⟩ := integrable_inv_sq_mem_Icc hX ha hbound; set μ₁ := ∫ ω, X ω ∂P
  have hμ₁ : 0 < μ₁ := ha.trans_le <| (integral_const a ▸ by simp : a = ∫ _ω, a ∂P) ▸
    integral_mono_ae (integrable_const a) hintX (hbound.mono fun _ h ↦ h.1)
  have h1 : Integrable (fun ω ↦ X ω / μ₁ ^ 2 - μ₁⁻¹) P :=
    (hintX.div_const (μ₁ ^ 2)).sub (integrable_const μ₁⁻¹)
  have hle : ∫ ω, (X ω)⁻¹ ∂P ≤ ∫ ω, ((X ω / μ₁ ^ 2 - μ₁⁻¹) + μ₁ * ((X ω) ^ 2)⁻¹) ∂P :=
    integral_mono_ae hi1 (h1.add (hi2.const_mul μ₁)) (hbound.mono fun ω hω ↦ by
      have hid : ((X ω / μ₁ ^ 2 - μ₁⁻¹) + μ₁ * ((X ω) ^ 2)⁻¹) - (X ω)⁻¹ = (X ω - μ₁) ^ 2 *
          (X ω + μ₁) / (μ₁ ^ 2 * (X ω) ^ 2) := by
        field_simp [hμ₁.ne', (ha.trans_le hω.1).ne']; ring
      linarith [div_nonneg (mul_nonneg (sq_nonneg (X ω - μ₁)) (by linarith : 0 ≤ X ω + μ₁))
        (mul_nonneg (sq_nonneg μ₁) (sq_nonneg (X ω)))])
  rw [integral_add h1 (hi2.const_mul μ₁), integral_sub (hintX.div_const _) (integrable_const _),
    integral_div, integral_const, probReal_univ, one_smul, integral_const_mul,
    show μ₁ / μ₁ ^ 2 - μ₁⁻¹ = 0 from by field_simp [hμ₁.ne']; ring] at hle; linarith
/-- Conditional expectation `M * p / (1 - (1 - p)^M)` of an active `Binomial(M, p)` count. -/
noncomputable def condActiveMean (M : ℕ) (p : ℝ) : ℝ := (M : ℝ) * p / (1 - (1 - p) ^ M)
theorem condActiveMean_def (M : ℕ) (p : ℝ) :
    condActiveMean M p = (M : ℝ) * p / (1 - (1 - p) ^ M) := by rfl
@[simp] theorem condActiveMean_apply (M : ℕ) (p : ℝ) :
    condActiveMean M p = (M : ℝ) * p / (1 - (1 - p) ^ M) := by rfl
/-- Exact evaluation of `E{m | m > 0}` on `ProbabilityTheory.binomial M p` as `condActiveMean`. -/
theorem cond_binomial_mean_eq_condActiveMean {M : ℕ} (p : unitInterval) :
    ∫ m, (m : ℝ) ∂(cond (binomial M p) {m : ℕ | 0 < m}) = condActiveMean M (p : ℝ) := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    ← measureReal_def, binomial_real_pos_set, ← integral_indicator .of_discrete,
    condActiveMean_apply, show ({m : ℕ | 0 < m} : Set ℕ).indicator (fun m : ℕ ↦ (m : ℝ)) =
      fun m : ℕ ↦ (m : ℝ) from by ext m; by_cases hm : m = 0 <;> simp [hm, Nat.pos_iff_ne_zero],
    integral_of_hasLaw_binomial (⟨Measurable.of_discrete.aemeasurable, rfl⟩ : HasLaw
      (fun m : ℕ ↦ (m : ℝ)) ((binomial M p).map (Nat.cast : ℕ → ℝ)) (binomial M p))]; ring
/-- Exact evaluation of `E{∑ c, m c | ∀ c, m c > 0}` as `C * condActiveMean M p`. -/
theorem cond_clusterBinomial_total_mean {C M : ℕ} (hM : 1 ≤ M) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) : ∫ m, (∑ c : Fin C, (m c : ℝ)) ∂(cond
    (clusterBinomialMeasure C M p) (allClustersActiveSet C)) = (C : ℝ) * condActiveMean M (p : ℝ)
    := by
  have := isProb_cond_binomial_pos hM hp0 hp1
  rw [integral_finsetSum _ fun c _ ↦ integrable_cond_clusterBinomial C M p _]
  suffices h : ∀ c : Fin C, (∫ m, (m c : ℝ) ∂cond (clusterBinomialMeasure C M p)
      (allClustersActiveSet C)) = condActiveMean M (p : ℝ) by simp [h]
  intro c; rw [cond_clusterBinomialMeasure_eq_pi C hM hp0 hp1]
  have hmp := measurePreserving_eval (μ := fun _ : Fin C ↦ cond (binomial M p) {k | 0 < k}) c
  have hmap := integral_map (μ := Measure.pi fun _ : Fin C ↦ cond (binomial M p) {k | 0 < k})
    hmp.measurable.aemeasurable
    (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).aestronglyMeasurable
  rw [hmp.map_eq] at hmap; exact hmap.symm.trans (cond_binomial_mean_eq_condActiveMean p)
/-- Repaired intra-cluster uplink error-moment upper-bound factor using `condActiveMean M p`. -/
noncomputable def repairedIntraUplinkMSEBound (M : ℕ) (p θbo ρ Ψ : ℝ) : ℝ :=
  θbo ^ 2 * (condActiveMean M p + Ψ / ρ)
@[simp] theorem repairedIntraUplinkMSEBound_apply (M : ℕ) (p θbo ρ Ψ : ℝ) :
    repairedIntraUplinkMSEBound M p θbo ρ Ψ = θbo ^ 2 * (condActiveMean M p + Ψ / ρ) := by rfl
/-- Repaired intra-cluster downlink error-moment upper-bound factor using `condActiveMean M p`. -/
noncomputable def repairedIntraDownlinkMSEBound (M : ℕ) (p θbo ρ Ψ β chInvMean : ℝ) : ℝ :=
  θbo ^ 2 * β * chInvMean * (condActiveMean M p + Ψ / ρ)
@[simp] theorem repairedIntraDownlinkMSEBound_apply (M : ℕ) (p θbo ρ Ψ β chInvMean : ℝ) :
    repairedIntraDownlinkMSEBound M p θbo ρ Ψ β chInvMean =
      θbo ^ 2 * β * chInvMean * (condActiveMean M p + Ψ / ρ) := by rfl
/-- Repaired inter-cluster uplink error-moment upper-bound factor scaling linearly with `C`. -/
noncomputable def repairedInterUplinkMSEBound (C M : ℕ) (p θb ρ Ψ : ℝ) : ℝ :=
  (C : ℝ) * θb ^ 2 * (condActiveMean M p + Ψ / ρ)
@[simp] theorem repairedInterUplinkMSEBound_apply (C M : ℕ) (p θb ρ Ψ : ℝ) :
    repairedInterUplinkMSEBound C M p θb ρ Ψ =
      (C : ℝ) * θb ^ 2 * (condActiveMean M p + Ψ / ρ) := by rfl
/-- Repaired inter-cluster downlink error-moment upper-bound factor scaling linearly with `C`. -/
noncomputable def repairedInterDownlinkMSEBound (C M : ℕ) (p θb ρ Ψ β chInvMean : ℝ) : ℝ :=
  (C : ℝ) * θb ^ 2 * β * chInvMean * (condActiveMean M p + Ψ / ρ)
@[simp] theorem repairedInterDownlinkMSEBound_apply (C M : ℕ) (p θb ρ Ψ β chInvMean : ℝ) :
    repairedInterDownlinkMSEBound C M p θb ρ Ψ β chInvMean =
      (C : ℝ) * θb ^ 2 * β * chInvMean * (condActiveMean M p + Ψ / ρ) := by rfl
/-- Linear cluster-scaling relation between `repairedInter*MSEBound` and
`repairedIntra*MSEBound`. -/
theorem repairedInterMSEBound_eq_scale_intra (C M : ℕ) (p θb θbo ρ Ψ β chInvMean : ℝ)
    (hθbo : θbo ≠ 0) : repairedInterUplinkMSEBound C M p θb ρ Ψ = (C : ℝ) * (θb ^ 2 / θbo ^ 2) *
    repairedIntraUplinkMSEBound M p θbo ρ Ψ ∧ repairedInterDownlinkMSEBound C M p θb ρ Ψ β
    chInvMean = (C : ℝ) * (θb ^ 2 / θbo ^ 2) * repairedIntraDownlinkMSEBound M p θbo ρ Ψ β
    chInvMean := by
  simp only [repairedInterUplinkMSEBound_apply, repairedIntraUplinkMSEBound_apply,
    repairedInterDownlinkMSEBound_apply, repairedIntraDownlinkMSEBound_apply]
  constructor <;> field_simp [hθbo]
private theorem mse_bounds_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {a b k θ ρ Ψ β chInvMean : ℝ}
    (hX : AEStronglyMeasurable X P) (ha : 0 < a)
    (hbound : ∀ᵐ ω ∂P, a ≤ X ω ∧ X ω ≤ b) (hρ : 0 < ρ) (hβ : 0 ≤ β) (hch : 0 ≤ chInvMean) :
    ∫ ω, (X ω * θ ^ 2 + k * (θ ^ 2 / ρ * Ψ)) / (X ω) ^ 2 ∂P ≤
      (∫ ω, ((X ω) ^ 2)⁻¹ ∂P) * (θ ^ 2 * (∫ ω, X ω ∂P + k * (Ψ / ρ))) ∧
    ∫ ω, (θ ^ 2 * β / ρ * chInvMean * (ρ * X ω + k * Ψ)) / (X ω) ^ 2 ∂P ≤
      (∫ ω, ((X ω) ^ 2)⁻¹ ∂P) * (θ ^ 2 * β * chInvMean * (∫ ω, X ω ∂P + k * (Ψ / ρ))) := by
  obtain ⟨hi1, hi2⟩ := integrable_inv_sq_mem_Icc hX ha hbound
  have hinv := integral_inv_le_integral_mul_integral_inv_sq hX ha hbound
  have hcomb (c₁ c₂ : ℝ) : ∫ ω, (c₁ * X ω + c₂) / (X ω) ^ 2 ∂P =
      c₁ * (∫ ω, (X ω)⁻¹ ∂P) + c₂ * ∫ ω, ((X ω) ^ 2)⁻¹ ∂P := by
    rw [integral_congr_ae (hbound.mono fun ω hω ↦ show (c₁ * X ω + c₂) / (X ω) ^ 2 = c₁ *
        (X ω)⁻¹ + c₂ * ((X ω) ^ 2)⁻¹ from by have hx := (ha.trans_le hω.1).ne'; field_simp),
      integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul]
  rw [integral_congr_ae (hbound.mono fun ω _ ↦ show (X ω * θ ^ 2 + k * (θ ^ 2 / ρ * Ψ)) /
      (X ω) ^ 2 = (θ ^ 2 * X ω + θ ^ 2 * k * (Ψ / ρ)) / (X ω) ^ 2 by field_simp [hρ.ne']), hcomb,
    integral_congr_ae (hbound.mono fun ω _ ↦ show (θ ^ 2 * β / ρ * chInvMean * (ρ * X ω + k * Ψ))
      / (X ω) ^ 2 = (θ ^ 2 * β * chInvMean * X ω + θ ^ 2 * β * chInvMean * k * (Ψ / ρ)) /
      (X ω) ^ 2 by field_simp [hρ.ne']), hcomb]
  exact ⟨by nlinarith [sq_nonneg θ], by nlinarith [mul_nonneg (mul_nonneg (sq_nonneg θ) hβ) hch]⟩
/-- Repaired conditional expectation bounds for normalized intra-cluster uplink/downlink MSE. -/
theorem cond_binomial_repaired_mse_bounds {M : ℕ} (hM : 1 ≤ M) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {θbo ρ Ψ β chInvMean : ℝ}
    (hρ : 0 < ρ) (hβ : 0 ≤ β) (hch : 0 ≤ chInvMean) :
    let μpos := cond (binomial M p) {m : ℕ | 0 < m}
    ∫ m, ((m : ℝ) * θbo ^ 2 + θbo ^ 2 / ρ * Ψ) / (m : ℝ) ^ 2 ∂μpos ≤
      (∫ m, ((m : ℝ) ^ 2)⁻¹ ∂μpos) * repairedIntraUplinkMSEBound M (p : ℝ) θbo ρ Ψ ∧
    ∫ m, (θbo ^ 2 * β / ρ * chInvMean * (ρ * (m : ℝ) + Ψ)) / (m : ℝ) ^ 2 ∂μpos ≤
      (∫ m, ((m : ℝ) ^ 2)⁻¹ ∂μpos) *
        repairedIntraDownlinkMSEBound M (p : ℝ) θbo ρ Ψ β chInvMean := by
  intro μpos; have := isProb_cond_binomial_pos hM hp0 hp1
  have hb := mse_bounds_of_mem_Icc (P := μpos) (X := fun m : ℕ ↦ (m : ℝ)) (a := 1)
    (b := (M : ℝ)) (k := 1) (θ := θbo) (ρ := ρ) (Ψ := Ψ) (β := β) (chInvMean := chInvMean)
    Measurable.of_discrete.aestronglyMeasurable one_pos
    ((ae_mem_Icc_cond_binomial M p).mono fun _ h ↦
      ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩) hρ hβ hch
  rw [cond_binomial_mean_eq_condActiveMean p, one_mul, one_mul] at hb
  simpa [repairedIntraUplinkMSEBound_apply, repairedIntraDownlinkMSEBound_apply] using hb
/-- Repaired conditional expectation bounds for normalized inter-cluster uplink/downlink MSE. -/
theorem cond_clusterBinomial_repaired_mse_bounds {C M : ℕ} (hC : 1 ≤ C) (hM : 1 ≤ M)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {θb ρ Ψ β chInvMean : ℝ}
    (hρ : 0 < ρ) (hβ : 0 ≤ β) (hch : 0 ≤ chInvMean) :
    let ν := cond (clusterBinomialMeasure C M p) (allClustersActiveSet C)
    let Atot : (Fin C → ℕ) → ℝ := fun m ↦ ∑ c : Fin C, (m c : ℝ)
    ∫ m, (Atot m * θb ^ 2 + (C : ℝ) * (θb ^ 2 / ρ * Ψ)) / (Atot m) ^ 2 ∂ν ≤
      (∫ m, ((Atot m) ^ 2)⁻¹ ∂ν) * repairedInterUplinkMSEBound C M (p : ℝ) θb ρ Ψ ∧
    ∫ m, (θb ^ 2 * β / ρ * chInvMean * (ρ * Atot m + (C : ℝ) * Ψ)) / (Atot m) ^ 2 ∂ν ≤
      (∫ m, ((Atot m) ^ 2)⁻¹ ∂ν) *
        repairedInterDownlinkMSEBound C M (p : ℝ) θb ρ Ψ β chInvMean := by
  intro ν Atot; have := isProb_cond_binomial_pos hM hp0 hp1
  have : IsProbabilityMeasure ν := by
    dsimp [ν]; rw [cond_clusterBinomialMeasure_eq_pi C hM hp0 hp1]; infer_instance
  have hCpos : (0 : ℝ) < C := Nat.cast_pos.mpr hC
  have hae : ∀ᵐ m ∂ν, (C : ℝ) ≤ Atot m ∧ Atot m ≤ (C : ℝ) * (M : ℝ) :=
    (ae_mem_grid_cond_clusterBinomial C M p).mono fun m hm ↦
      ⟨(Finset.sum_le_sum fun c _ ↦
        (by exact_mod_cast (hm c).1 : (1 : ℝ) ≤ m c)).trans_eq' (by simp),
       (Finset.sum_le_sum fun c _ ↦
        (by exact_mod_cast (hm c).2 : (m c : ℝ) ≤ M)).trans_eq (by simp)⟩
  have hb := mse_bounds_of_mem_Icc (P := ν) (X := Atot) (k := C) (θ := θb) (ρ := ρ) (Ψ := Ψ)
    (β := β) (chInvMean := chInvMean) (integrable_cond_clusterBinomial C M p Atot).1 hCpos
    hae hρ hβ hch
  rw [cond_clusterBinomial_total_mean hM hp0 hp1] at hb
  simp only [repairedInterUplinkMSEBound_apply, repairedInterDownlinkMSEBound_apply]
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
/-- Counterexample at `M = 2, p = 1/10, Ψ = 0, θbo = 1, ρ = 1` where `M * p` underestimates. -/
theorem unconditioned_intraUplinkMSE_bound_false :
    let p : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩
    let μpos := cond (binomial 2 p) {m : ℕ | 0 < m}
    (∫ m, ((m : ℝ) ^ 2)⁻¹ ∂μpos) * (1 ^ 2 * ((2 : ℝ) * (p : ℝ) + 0 / 1)) <
      ∫ m, ((m : ℝ) * 1 ^ 2 + 1 ^ 2 / 1 * 0) / (m : ℝ) ^ 2 ∂μpos := by
  intro p μpos; have hp : 0 < (p : ℝ) ∧ (p : ℝ) < 1 := ⟨by dsimp [p]; norm_num, by
    dsimp [p]; norm_num⟩
  rw [cond_binomial_inv_sq_moment (by decide) hp.1 hp.2, cond_binomial_integral_pos (by decide)
    hp.1 hp.2, show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide]; simp [p]; norm_num

end Papers.arxiv_2211_16162
