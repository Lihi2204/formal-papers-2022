module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohammadali Mohammadi, Hien Quoc Ngo, and
Michail Matthaiou, "When Cell-Free Massive MIMO Meets OTFS Modulation: The Downlink Case",
arXiv:2203.07588 (v1), https://arxiv.org/abs/2203.07588. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07588.DownlinkRate
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product Probability Space, Counterexamples, and Non-Vacuity Witness

This module constructs a canonical product probability space on `Measure.pi` realizing the full
cell-free massive MIMO OTFS downlink random-variable family under standard Lean axioms, proves
concrete counterexamples establishing the exact normalization and variance repairs in Section III
of Mohammadali Mohammadi, Hien Quoc Ngo, and Michail Matthaiou, *When Cell-Free Massive MIMO Meets
OTFS Modulation: The Downlink Case* (`arXiv:2203.07588v1`), and establishes a joint intended-domain
non-vacuity witness on a genuine multi-AP, multi-user, multipath, fractional-Doppler system.

## Main declarations

* Canonical product probability space (`Measure.pi`):
  `DlSampleFiber`, `DlSampleSpace`, `dlCoordMeasure`, `dlProductMeasure`, `dlCoordHHat`,
  `dlCoordErr`, `dlCoordSymReal`, `dlCoordNoise`, `isProbabilityMeasure_dlProductMeasure`,
  `hasLaw_dlCoordHHat`, `hasLaw_dlCoordErr`, `hasLaw_dlCoordSymReal`, `hasLaw_dlCoordNoise`,
  `iIndepFun_dlRvFamily_dlProductMeasure`.
* Lemma 4 normalization counterexample:
  `lemma4_literal_power_constraint_false`.
* Theorem 1 / eq. (33) overlapping-delay counterexample:
  `otfsChi_three_two_counterexample`, `otfsKappa_three_two_counterexample`,
  `otfsKappaRowL2_three_two_counterexample`, `theorem1_eq33_literal_false`.
* Intended-domain non-vacuity witness:
  `exists_nondegenerate_cellFreeOtfs_probabilitySpace_witness`.

## Source correspondence

* `ICC-2022_CameraReady.tex` (`arXiv:2203.07588v1`):
  - Section III, Lemma 4 (, eqs. (20)–(21), lines 566–612):
    `lemma4_literal_power_constraint_false`.
  - Section III, Theorem 1 (, eq. (23) , eq. (33)
    , lines 657–686 and 965–1045):
    `otfsChi_three_two_counterexample`, `otfsKappa_three_two_counterexample`,
    `otfsKappaRowL2_three_two_counterexample`, `theorem1_eq33_literal_false`.
  - Sections II–IV (joint intended-domain model with MMSE estimation and equal power control):
    `exists_nondegenerate_cellFreeOtfs_probabilitySpace_witness`.

## Formalization notes

* **Lemma 4**: For $N = 2, M = 1, M_a = K_u = 1, L = 1, \rho_d = 1,
  \beta = 2, \gamma = 1, \eta = 1$, `SatisfiesApPowerConstraint` holds ($\eta\gamma = 1 \le 1$) yet
  $\mathbb{E}[\|\mathbf{x}_{d,0}\|^2] = 2 > 1 = \rho_d$, while the per-symbol average
  $\frac{1}{NM}\mathbb{E}[\|\mathbf{x}_{d,0}\|^2] = 1 \le \rho_d$ holds.
* **Theorem 1 / eq. (33)**: For $N = 3, M = 2$, two
  same-delay paths $\ell_1 = \ell_2 = 0$ with fractional Dopplers $\kappa_1 = -1/4, \kappa_2 = 1/4$
  ($\nu_1 = 7/4, \nu_2 = 1/4$) give $\chi = 1/9$, $\kappa = 4/9$, and $\tilde{\kappa} = 8/9$ on
  every subchannel $r \in \mathrm{Fin}\,6$. Thus the true Bochner-integral ISI variance $16/9$
  strictly exceeds literal eq. (33)'s $8/9$, and literal eq. (23) strictly overestimates the true
  probabilistic UatF achievable rate. See `Papers/arxiv_2203_07588/README.md`
  (`## Formalization Notes`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2203_07588

/-! ### 1. Canonical Product Probability Space Construction (`Measure.pi`) -/

/-- Coordinate fiber type indexed by `DlRvIndex`: complex fibers `ℂ` for channel estimates
$\hat{h}_{pq,i}$, estimation errors $\varepsilon_{pq,i}$, and receiver AWGN $w_{d,qr}$, and real
fibers `ℝ` for downlink data symbols $s_{qr}$. -/
abbrev DlSampleFiber (N M M_a K_u : ℕ) (L : Fin M_a → Fin K_u → ℕ) :
    DlRvIndex N M M_a K_u L → Type :=
  Sum.rec (Sum.rec (fun _ ↦ ℂ) (fun _ ↦ ℂ)) (Sum.rec (fun _ ↦ ℝ) (fun _ ↦ ℂ))

/-- Measurable space structure on each fiber of `DlSampleFiber`. -/
@[reducible] noncomputable instance instMeasurableSpaceDlSampleFiber (N M M_a K_u : ℕ)
    (L : Fin M_a → Fin K_u → ℕ) :
    ∀ idx : DlRvIndex N M M_a K_u L, MeasurableSpace (DlSampleFiber N M M_a K_u L idx) :=
  Sum.rec
    (Sum.rec (fun _ ↦ (inferInstance : MeasurableSpace ℂ))
      (fun _ ↦ (inferInstance : MeasurableSpace ℂ)))
    (Sum.rec (fun _ ↦ (inferInstance : MeasurableSpace ℝ))
      (fun _ ↦ (inferInstance : MeasurableSpace ℂ)))

/-- Canonical product sample space `∀ idx, DlSampleFiber N M M_a K_u L idx` carrying all
independent downlink channel, error, data-symbol, and AWGN coordinates. -/
abbrev DlSampleSpace (N M M_a K_u : ℕ) (L : Fin M_a → Fin K_u → ℕ) : Type :=
  ∀ idx : DlRvIndex N M M_a K_u L, DlSampleFiber N M M_a K_u L idx

/-- Coordinate probability measures on `DlSampleFiber`: $\mathcal{CN}(0, \gamma_{pq,i})$ for
channel estimates, $\mathcal{CN}(0, \beta_{pq,i} - \gamma_{pq,i})$ for estimation errors,
$\mathcal{N}(0, 1)$ for real data symbols, and $\mathcal{CN}(0, 1)$ for receiver AWGN. -/
noncomputable def dlCoordMeasure {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (β γ : ∀ p q, Fin (L p q) → ℝ) :
    ∀ idx : DlRvIndex N M M_a K_u L, Measure (DlSampleFiber N M M_a K_u L idx) :=
  Sum.rec
    (Sum.rec
      (fun ⟨p, q, i⟩ ↦ complexNormalMeasure (γ p q i))
      (fun ⟨p, q, i⟩ ↦ complexNormalMeasure (β p q i - γ p q i)))
    (Sum.rec
      (fun _ ↦ gaussianReal 0 1)
      (fun _ ↦ complexNormalMeasure 1))

/-- Evaluation of `dlCoordMeasure` at a channel-estimate index. -/
@[simp]
theorem dlCoordMeasure_hHat {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (β γ : ∀ p q, Fin (L p q) → ℝ) (p : Fin M_a) (q : Fin K_u) (i : Fin (L p q)) :
    dlCoordMeasure (N := N) (M := M) β γ (Sum.inl (Sum.inl ⟨p, q, i⟩)) =
      complexNormalMeasure (γ p q i) := by rfl

/-- Evaluation of `dlCoordMeasure` at a channel-estimation-error index. -/
@[simp]
theorem dlCoordMeasure_err {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (β γ : ∀ p q, Fin (L p q) → ℝ) (p : Fin M_a) (q : Fin K_u) (i : Fin (L p q)) :
    dlCoordMeasure (N := N) (M := M) β γ (Sum.inl (Sum.inr ⟨p, q, i⟩)) =
      complexNormalMeasure (β p q i - γ p q i) := by rfl

/-- Evaluation of `dlCoordMeasure` at a real data-symbol index. -/
@[simp]
theorem dlCoordMeasure_symReal {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (β γ : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (r : Fin (N * M)) :
    dlCoordMeasure (N := N) (M := M) β γ (Sum.inr (Sum.inl (q, r))) = gaussianReal 0 1 := by rfl

/-- Evaluation of `dlCoordMeasure` at a receiver AWGN index. -/
@[simp]
theorem dlCoordMeasure_noise {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (β γ : ∀ p q, Fin (L p q) → ℝ) (r : Fin (N * M)) :
    dlCoordMeasure (N := N) (M := M) β γ (Sum.inr (Sum.inr r)) = complexNormalMeasure 1 := by rfl

/-- Every coordinate measure in `dlCoordMeasure` is a probability measure. -/
instance isProbabilityMeasure_dlCoordMeasure {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (β γ : ∀ p q, Fin (L p q) → ℝ) (idx : DlRvIndex N M M_a K_u L) :
    IsProbabilityMeasure (dlCoordMeasure (N := N) (M := M) β γ idx) := by
  rcases idx with (⟨p, q, i⟩ | ⟨p, q, i⟩) | (⟨q, r⟩ | r)
  · rw [dlCoordMeasure_hHat]; infer_instance
  · rw [dlCoordMeasure_err]; infer_instance
  · rw [dlCoordMeasure_symReal]; infer_instance
  · rw [dlCoordMeasure_noise]; infer_instance

/-- Canonical product probability measure `Measure.pi (dlCoordMeasure β γ)` on `DlSampleSpace`. -/
noncomputable def dlProductMeasure {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (β γ : ∀ p q, Fin (L p q) → ℝ) : Measure (DlSampleSpace N M M_a K_u L) :=
  Measure.pi (dlCoordMeasure (N := N) (M := M) β γ)

/-- Definitional formula for `dlProductMeasure`. -/
theorem dlProductMeasure_def {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (β γ : ∀ p q, Fin (L p q) → ℝ) :
    dlProductMeasure (N := N) (M := M) β γ =
      Measure.pi (dlCoordMeasure (N := N) (M := M) β γ) := by rfl

/-- `dlProductMeasure` is a probability measure on `DlSampleSpace`. -/
instance isProbabilityMeasure_dlProductMeasure {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (β γ : ∀ p q, Fin (L p q) → ℝ) :
    IsProbabilityMeasure (dlProductMeasure (N := N) (M := M) β γ) := by
  rw [dlProductMeasure_def]; infer_instance

/-- Coordinate projection extracting the channel estimate $\hat{h}_{pq,i}$ from `DlSampleSpace`. -/
def dlCoordHHat {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (p : Fin M_a) (q : Fin K_u) (i : Fin (L p q)) : DlSampleSpace N M M_a K_u L → ℂ :=
  fun ω ↦ ω (Sum.inl (Sum.inl ⟨p, q, i⟩))

/-- Evaluation of `dlCoordHHat`. -/
@[simp]
theorem dlCoordHHat_apply {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (p : Fin M_a) (q : Fin K_u) (i : Fin (L p q)) (ω : DlSampleSpace N M M_a K_u L) :
    dlCoordHHat p q i ω = ω (Sum.inl (Sum.inl ⟨p, q, i⟩)) := by rfl

/-- Coordinate projection extracting the estimation error $\varepsilon_{pq,i}$ from
`DlSampleSpace`. -/
def dlCoordErr {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (p : Fin M_a) (q : Fin K_u) (i : Fin (L p q)) : DlSampleSpace N M M_a K_u L → ℂ :=
  fun ω ↦ ω (Sum.inl (Sum.inr ⟨p, q, i⟩))

/-- Evaluation of `dlCoordErr`. -/
@[simp]
theorem dlCoordErr_apply {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (p : Fin M_a) (q : Fin K_u) (i : Fin (L p q)) (ω : DlSampleSpace N M M_a K_u L) :
    dlCoordErr p q i ω = ω (Sum.inl (Sum.inr ⟨p, q, i⟩)) := by rfl

/-- Coordinate projection extracting the real data symbol $s_{qr}$ from `DlSampleSpace`. -/
def dlCoordSymReal {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (q : Fin K_u) (r : Fin (N * M)) : DlSampleSpace N M M_a K_u L → ℝ :=
  fun ω ↦ ω (Sum.inr (Sum.inl (q, r)))

/-- Evaluation of `dlCoordSymReal`. -/
@[simp]
theorem dlCoordSymReal_apply {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (q : Fin K_u) (r : Fin (N * M)) (ω : DlSampleSpace N M M_a K_u L) :
    dlCoordSymReal (L := L) q r ω = ω (Sum.inr (Sum.inl (q, r))) := by rfl

/-- Coordinate projection extracting the receiver AWGN sample $w_{d,r}$ from `DlSampleSpace`. -/
def dlCoordNoise {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (r : Fin (N * M)) : DlSampleSpace N M M_a K_u L → ℂ :=
  fun ω ↦ ω (Sum.inr (Sum.inr r))

/-- Evaluation of `dlCoordNoise`. -/
@[simp]
theorem dlCoordNoise_apply {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (r : Fin (N * M)) (ω : DlSampleSpace N M M_a K_u L) :
    dlCoordNoise (L := L) r ω = ω (Sum.inr (Sum.inr r)) := by rfl

/-- Under `dlProductMeasure`, each channel estimate projection `dlCoordHHat p q i` has law
$\mathcal{CN}(0, \gamma_{pq,i})$. -/
theorem hasLaw_dlCoordHHat {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (β γ : ∀ p q, Fin (L p q) → ℝ) (p : Fin M_a) (q : Fin K_u) (i : Fin (L p q)) :
    HasLaw (dlCoordHHat (N := N) (M := M) (L := L) p q i)
      (complexNormalMeasure (γ p q i)) (dlProductMeasure (N := N) (M := M) β γ) := by
  have hmp := MeasureTheory.measurePreserving_eval (dlCoordMeasure (N := N) (M := M) β γ)
    (Sum.inl (Sum.inl ⟨p, q, i⟩))
  rw [dlProductMeasure_def]
  exact ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩

/-- Under `dlProductMeasure`, each estimation error projection `dlCoordErr p q i` has law
$\mathcal{CN}(0, \beta_{pq,i} - \gamma_{pq,i})$. -/
theorem hasLaw_dlCoordErr {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (β γ : ∀ p q, Fin (L p q) → ℝ) (p : Fin M_a) (q : Fin K_u) (i : Fin (L p q)) :
    HasLaw (dlCoordErr (N := N) (M := M) (L := L) p q i)
      (complexNormalMeasure (β p q i - γ p q i)) (dlProductMeasure (N := N) (M := M) β γ) := by
  have hmp := MeasureTheory.measurePreserving_eval (dlCoordMeasure (N := N) (M := M) β γ)
    (Sum.inl (Sum.inr ⟨p, q, i⟩))
  rw [dlProductMeasure_def]
  exact ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩

/-- Under `dlProductMeasure`, each real data symbol projection `dlCoordSymReal q r` has law
$\mathcal{N}(0, 1)$. -/
theorem hasLaw_dlCoordSymReal {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (β γ : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (r : Fin (N * M)) :
    HasLaw (dlCoordSymReal (N := N) (M := M) (L := L) q r)
      (gaussianReal 0 1) (dlProductMeasure (N := N) (M := M) β γ) := by
  have hmp := MeasureTheory.measurePreserving_eval (dlCoordMeasure (N := N) (M := M) β γ)
    (Sum.inr (Sum.inl (q, r)))
  rw [dlProductMeasure_def]
  exact ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩

/-- Under `dlProductMeasure`, each receiver AWGN projection `dlCoordNoise r` has law
$\mathcal{CN}(0, 1)$. -/
theorem hasLaw_dlCoordNoise {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (β γ : ∀ p q, Fin (L p q) → ℝ) (r : Fin (N * M)) :
    HasLaw (dlCoordNoise (N := N) (M := M) (L := L) r)
      (complexNormalMeasure 1) (dlProductMeasure (N := N) (M := M) β γ) := by
  have hmp := MeasureTheory.measurePreserving_eval (dlCoordMeasure (N := N) (M := M) β γ)
    (Sum.inr (Sum.inr r))
  rw [dlProductMeasure_def]
  exact ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩

/-- Under `dlProductMeasure`, the entire downlink random-variable family
`dlRvFamily dlCoordHHat dlCoordErr dlCoordSymReal dlCoordNoise` is mutually independent. -/
theorem iIndepFun_dlRvFamily_dlProductMeasure {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (β γ : ∀ p q, Fin (L p q) → ℝ) :
    iIndepFun
      (dlRvFamily
        (dlCoordHHat (N := N) (M := M) (L := L))
        (dlCoordErr (N := N) (M := M) (L := L))
        (dlCoordSymReal (N := N) (M := M) (L := L))
        (dlCoordNoise (N := N) (M := M) (L := L)))
      (dlProductMeasure (N := N) (M := M) β γ) := by
  let X : ∀ idx : DlRvIndex N M M_a K_u L, DlSampleFiber N M M_a K_u L idx → ℂ :=
    Sum.rec
      (Sum.rec (fun _ ↦ id) (fun _ ↦ id))
      (Sum.rec (fun _ (x : ℝ) ↦ (x : ℂ)) (fun _ ↦ id))
  have hmeas : ∀ idx : DlRvIndex N M M_a K_u L,
      AEMeasurable (X idx) (dlCoordMeasure (N := N) (M := M) β γ idx) := by
    intro idx
    rcases idx with (⟨p, q, i⟩ | ⟨p, q, i⟩) | (⟨q, r⟩ | r)
    · exact measurable_id.aemeasurable
    · exact measurable_id.aemeasurable
    · exact Complex.continuous_ofReal.measurable.aemeasurable
    · exact measurable_id.aemeasurable
  have hind := ProbabilityTheory.iIndepFun_pi (μ := dlCoordMeasure (N := N) (M := M) β γ)
    (X := X) hmeas
  have hfam :
      (fun idx (ω : DlSampleSpace N M M_a K_u L) ↦ X idx (ω idx)) =
        dlRvFamily
          (dlCoordHHat (N := N) (M := M) (L := L))
          (dlCoordErr (N := N) (M := M) (L := L))
          (dlCoordSymReal (N := N) (M := M) (L := L))
          (dlCoordNoise (N := N) (M := M) (L := L)) := by
    funext idx ω
    rcases idx with (⟨p, q, i⟩ | ⟨p, q, i⟩) | (⟨q, r⟩ | r) <;>
      simp [X, dlCoordHHat, dlCoordErr, dlCoordSymReal, dlCoordNoise]
  rw [dlProductMeasure_def, ← hfam]
  exact hind

/-- Full standing probabilistic model for the downlink OTFS system: `P` is a probability measure
under which the channel estimates $\hat{h}_{pq,i} \sim \mathcal{CN}(0, \gamma_{pq,i})$, estimation
errors $\varepsilon_{pq,i} \sim \mathcal{CN}(0, \beta_{pq,i} - \gamma_{pq,i})$, real data symbols
$s_{qr} \sim \mathcal{N}(0, 1)$, and receiver AWGN $w_{d,r} \sim \mathcal{CN}(0, 1)$ form a
mutually independent family. -/
def DlGaussianProbModel {Ω : Type*} [MeasurableSpace Ω] {N M M_a K_u : ℕ}
    {L : Fin M_a → Fin K_u → ℕ} (P : Measure Ω) (β γ : ∀ p q, Fin (L p q) → ℝ)
    (h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ) (s_real : Fin K_u → Fin (N * M) → Ω → ℝ)
    (w : Fin (N * M) → Ω → ℂ) : Prop :=
  IsProbabilityMeasure P ∧
  (∀ p q i, HasLaw (h_hat p q i) (complexNormalMeasure (γ p q i)) P) ∧
  (∀ p q i, HasLaw (ε p q i) (complexNormalMeasure (β p q i - γ p q i)) P) ∧
  (∀ q r, HasLaw (s_real q r) (gaussianReal 0 1) P) ∧
  (∀ r, HasLaw (w r) (complexNormalMeasure 1) P) ∧
  iIndepFun (dlRvFamily h_hat ε s_real w) P

/-- Expansion of `DlGaussianProbModel` into its six probabilistic conditions. -/
@[simp]
theorem dlGaussianProbModel_iff {Ω : Type*} [MeasurableSpace Ω] {N M M_a K_u : ℕ}
    {L : Fin M_a → Fin K_u → ℕ} (P : Measure Ω) (β γ : ∀ p q, Fin (L p q) → ℝ)
    (h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ) (s_real : Fin K_u → Fin (N * M) → Ω → ℝ)
    (w : Fin (N * M) → Ω → ℂ) :
    DlGaussianProbModel P β γ h_hat ε s_real w ↔
      IsProbabilityMeasure P ∧
      (∀ p q i, HasLaw (h_hat p q i) (complexNormalMeasure (γ p q i)) P) ∧
      (∀ p q i, HasLaw (ε p q i) (complexNormalMeasure (β p q i - γ p q i)) P) ∧
      (∀ q r, HasLaw (s_real q r) (gaussianReal 0 1) P) ∧
      (∀ r, HasLaw (w r) (complexNormalMeasure 1) P) ∧
      iIndepFun (dlRvFamily h_hat ε s_real w) P :=
  Iff.rfl

/-- The canonical product space `dlProductMeasure β γ` with coordinate projections satisfies
`DlGaussianProbModel`. -/
theorem dlGaussianProbModel_dlProductMeasure {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (β γ : ∀ p q, Fin (L p q) → ℝ) :
    DlGaussianProbModel (dlProductMeasure (N := N) (M := M) β γ) β γ
      (dlCoordHHat (N := N) (M := M) (L := L))
      (dlCoordErr (N := N) (M := M) (L := L))
      (dlCoordSymReal (N := N) (M := M) (L := L))
      (dlCoordNoise (N := N) (M := M) (L := L)) :=
  ⟨isProbabilityMeasure_dlProductMeasure β γ,
    fun p q i ↦ hasLaw_dlCoordHHat β γ p q i,
    fun p q i ↦ hasLaw_dlCoordErr β γ p q i,
    fun q r ↦ hasLaw_dlCoordSymReal β γ q r,
    fun r ↦ hasLaw_dlCoordNoise β γ r,
    iIndepFun_dlRvFamily_dlProductMeasure β γ⟩

/-! ### 2. Lemma 4 Normalization Counterexample -/

/-- **Lemma 4 normalization counterexample (eqs. (20)–(21))**: on the genuine product probability
space with $(N, M, M_a, K_u) = (2, 1, 1, 1)$, $L = 1$, $\rho_d = 1$, $\beta = 2$, $\gamma = 1$,
and $\eta = 1$, all standing hypotheses of Lemma 4 and the normalized constraint
$\sum_{q,i} \eta_{pq}\gamma_{pq,i} = 1 \le 1$ hold, yet the total expected squared transmit-vector
norm equals $2 > 1 = \rho_d$, whereas the per-symbol average power equals $1 \le 1$. -/
theorem lemma4_literal_power_constraint_false :
    let L : Fin 1 → Fin 1 → ℕ := fun _ _ ↦ 1
    let ρ_d : ℝ := 1
    let β : ∀ p q, Fin (L p q) → ℝ := fun _ _ _ ↦ 2
    let γ : ∀ p q, Fin (L p q) → ℝ := fun _ _ _ ↦ 1
    let η : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let ℓ : ∀ p q, Fin (L p q) → ℕ := fun _ _ _ ↦ 0
    let ν : ∀ p q, Fin (L p q) → ℝ := fun _ _ _ ↦ 0
    let P : Measure (DlSampleSpace 2 1 1 1 L) := dlProductMeasure (N := 2) (M := 1) β γ
    let h_hat := dlCoordHHat (N := 2) (M := 1) (L := L)
    let ε := dlCoordErr (N := 2) (M := 1) (L := L)
    let s_real := dlCoordSymReal (N := 2) (M := 1) (L := L)
    let w := dlCoordNoise (N := 2) (M := 1) (L := L)
    0 < ρ_d ∧
    (∀ p q, 0 ≤ η p q) ∧
    (∀ p q i, 0 ≤ γ p q i ∧ γ p q i ≤ β p q i) ∧
    DlGaussianProbModel P β γ h_hat ε s_real w ∧
    SatisfiesApPowerConstraint (L 0) (η 0) (γ 0) ∧
    (∫ ω, (∑ r : Fin (2 * 1),
      ‖downlinkTransmitVec ρ_d (η 0)
        (fun q ↦ otfsChannelMatrix 2 1 (L 0 q) (fun i ↦ h_hat 0 q i ω) (ℓ 0 q) (ν 0 q))
        (fun q r' ↦ (s_real q r' ω : ℂ)) r‖ ^ 2) ∂P = 2) ∧
    ¬ (∫ ω, (∑ r : Fin (2 * 1),
      ‖downlinkTransmitVec ρ_d (η 0)
        (fun q ↦ otfsChannelMatrix 2 1 (L 0 q) (fun i ↦ h_hat 0 q i ω) (ℓ 0 q) (ν 0 q))
        (fun q r' ↦ (s_real q r' ω : ℂ)) r‖ ^ 2) ∂P ≤ ρ_d) ∧
    ((1 / ((2 * 1 : ℕ) : ℝ)) *
      (∫ ω, (∑ r : Fin (2 * 1),
        ‖downlinkTransmitVec ρ_d (η 0)
          (fun q ↦ otfsChannelMatrix 2 1 (L 0 q) (fun i ↦ h_hat 0 q i ω) (ℓ 0 q) (ν 0 q))
          (fun q r' ↦ (s_real q r' ω : ℂ)) r‖ ^ 2) ∂P) = 1) := by
  intro L ρ_d β γ η ℓ ν P h_hat ε s_real w
  have hint :
      ∫ ω, (∑ r : Fin (2 * 1),
        ‖downlinkTransmitVec ρ_d (η 0)
          (fun q ↦ otfsChannelMatrix 2 1 (L 0 q) (fun i ↦ h_hat 0 q i ω) (ℓ 0 q) (ν 0 q))
          (fun q r' ↦ (s_real q r' ω : ℂ)) r‖ ^ 2) ∂P = 2 := by
    rw [integral_sum_norm_sq_downlinkTransmitVec ρ_d (by norm_num) η 0 (fun _ ↦ by norm_num) γ
      (fun _ _ ↦ by norm_num) ℓ ν h_hat ε s_real w
      (fun q i ↦ hasLaw_dlCoordHHat β γ 0 q i)
      (fun q r ↦ hasLaw_dlCoordSymReal β γ q r)
      (iIndepFun_dlRvFamily_dlProductMeasure β γ)]
    norm_num [L, ρ_d, η, γ]
  refine ⟨by norm_num, fun _ _ ↦ by norm_num, fun _ _ _ ↦ ⟨by norm_num, by norm_num⟩,
    dlGaussianProbModel_dlProductMeasure β γ, ?_, hint, ?_, ?_⟩
  · rw [satisfiesApPowerConstraint_iff]
    norm_num [L, η, γ]
  · rw [hint]; norm_num [ρ_d]
  · rw [hint]; norm_num

/-! ### 3. Theorem 1 / Eq. (33) Overlapping-Delay Counterexample -/

private lemma otfsPathMatrix_mul_conjTranspose_zero_delay (N M : ℕ) [NeZero N] (ν₁ ν₂ : ℝ) :
    otfsPathMatrix N M 0 ν₁ * (otfsPathMatrix N M 0 ν₂)ᴴ =
      otfsKronDft N M * otfsDopplerMatrix N M (ν₁ - ν₂) * (otfsKronDft N M)ᴴ := by
  rw [otfsPathMatrix_mul_conjTranspose_eq, pow_zero, permToMatrix_one, Matrix.one_mul,
    Matrix.conjTranspose_one, Matrix.mul_one]

private lemma dftMatrix_mul_conjTranspose_apply_self (N : ℕ) (k n : Fin N) :
    Matrix.dftMatrix N k n * (Matrix.dftMatrix N)ᴴ n k = ((N : ℝ) : ℂ)⁻¹ := by
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_dftMatrix_apply, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N), Complex.ofReal_inv]

private lemma otfs_three_two_phase_vals {ν₁ ν₂ : ℝ} {c : ℂ}
    (hc_sq : c ^ 2 = -1) (hc_norm : ‖c‖ = 1)
    (hexp : ∀ u : Fin (3 * 2),
      Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) * ((ν₁ - ν₂ : ℝ) : ℂ) /
        ((3 * 2 : ℕ) : ℂ)) = c ^ u.val)
    (r : Fin (3 * 2)) :
    otfsChi 3 2 0 0 ν₁ ν₂ r = 1 / 9 ∧
    otfsKappa 3 2 0 0 ν₁ ν₂ r = 4 / 9 ∧
    otfsKappaRowL2 3 2 0 0 ν₁ ν₂ r = 8 / 9 := by
  obtain ⟨⟨k, m⟩, rfl⟩ := finProdFinEquiv.surjective r
  let A : Matrix (Fin (3 * 2)) (Fin (3 * 2)) ℂ :=
    otfsPathMatrix 3 2 0 ν₁ * (otfsPathMatrix 3 2 0 ν₂)ᴴ
  have hA : A = otfsKronDft 3 2 * otfsDopplerMatrix 3 2 (ν₁ - ν₂) * (otfsKronDft 3 2)ᴴ :=
    otfsPathMatrix_mul_conjTranspose_zero_delay 3 2 ν₁ ν₂
  have hdiag_val : ∀ n : Fin 3,
      Complex.exp (2 * Real.pi * Complex.I * ((finProdFinEquiv (n, m)).val : ℂ) *
        ((ν₁ - ν₂ : ℝ) : ℂ) / ((3 * 2 : ℕ) : ℂ)) = (-1 : ℂ) ^ n.val * c ^ m.val := by
    intro n
    rw [hexp (finProdFinEquiv (n, m)), finProdFinEquiv_apply_val]
    have hpow : c ^ (m.val + 2 * n.val) = (-1 : ℂ) ^ n.val * c ^ m.val := by
      rw [pow_add, pow_mul, hc_sq, mul_comm]
    simpa [Nat.mul_comm] using hpow
  have hdiag : A (finProdFinEquiv (k, m)) (finProdFinEquiv (k, m)) =
      (1 / 3 : ℂ) * c ^ m.val := by
    rw [hA, otfsKronDft_mul_mul_conjTranspose_apply, otfsDopplerMatrix_def]
    have hinner : ∀ n₁ : Fin 3,
        (∑ n₂ : Fin 3, Matrix.dftMatrix 3 k n₁ *
          Matrix.diagonal (fun u : Fin (3 * 2) ↦
            Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) * ((ν₁ - ν₂ : ℝ) : ℂ) /
              ((3 * 2 : ℕ) : ℂ)))
            (finProdFinEquiv (n₁, m)) (finProdFinEquiv (n₂, m)) *
          (Matrix.dftMatrix 3)ᴴ n₂ k) =
        ((3 : ℝ) : ℂ)⁻¹ * ((-1 : ℂ) ^ n₁.val * c ^ m.val) := by
      intro n₁
      have hterm : ∀ n₂ : Fin 3,
          Matrix.dftMatrix 3 k n₁ *
            Matrix.diagonal (fun u : Fin (3 * 2) ↦
              Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) * ((ν₁ - ν₂ : ℝ) : ℂ) /
                ((3 * 2 : ℕ) : ℂ)))
              (finProdFinEquiv (n₁, m)) (finProdFinEquiv (n₂, m)) *
            (Matrix.dftMatrix 3)ᴴ n₂ k =
          if n₁ = n₂ then
            Matrix.dftMatrix 3 k n₁ * (Matrix.dftMatrix 3)ᴴ n₁ k *
              ((-1 : ℂ) ^ n₁.val * c ^ m.val)
          else 0 := by
        intro n₂
        rw [Matrix.diagonal_apply]
        have hiff : finProdFinEquiv (n₁, m) = finProdFinEquiv (n₂, m) ↔ n₁ = n₂ := by
          rw [finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, and_iff_left rfl]
        by_cases h12 : n₁ = n₂
        · subst h12
          rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
            ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hdiag_val n₁]
          ring
        · have hne : finProdFinEquiv (n₁, m) ≠ finProdFinEquiv (n₂, m) :=
            fun h ↦ h12 (hiff.mp h)
          rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
            ite_eq_right_iff.mpr fun h ↦ (h12 h).elim, mul_zero, zero_mul]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [dftMatrix_mul_conjTranspose_apply_self 3 k n₁]
      norm_num
    simp_rw [hinner]
    rw [Fin.sum_univ_three]
    norm_num
  have hrow : ∑ r' : Fin (3 * 2), A (finProdFinEquiv (k, m)) r' = c ^ m.val := by
    rw [hA, sum_row_otfsKronDft_mul_mul_conjTranspose, otfsDopplerMatrix_def]
    have hinner : ∀ n₁ : Fin 3,
        (∑ m₂ : Fin 2, Matrix.diagonal (fun u : Fin (3 * 2) ↦
          Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) * ((ν₁ - ν₂ : ℝ) : ℂ) /
            ((3 * 2 : ℕ) : ℂ)))
          (finProdFinEquiv (n₁, m)) (finProdFinEquiv (0, m₂))) =
        if n₁ = 0 then c ^ m.val else 0 := by
      intro n₁
      have hterm : ∀ m₂ : Fin 2,
          Matrix.diagonal (fun u : Fin (3 * 2) ↦
            Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) * ((ν₁ - ν₂ : ℝ) : ℂ) /
              ((3 * 2 : ℕ) : ℂ)))
            (finProdFinEquiv (n₁, m)) (finProdFinEquiv (0, m₂)) =
          if m = m₂ then (if n₁ = 0 then c ^ m.val else 0) else 0 := by
        intro m₂
        rw [Matrix.diagonal_apply]
        have hiff : finProdFinEquiv (n₁, m) = finProdFinEquiv (0, m₂) ↔ n₁ = 0 ∧ m = m₂ := by
          rw [finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
        by_cases hm : m = m₂
        · subst hm
          by_cases hn : n₁ = 0
          · subst hn
            have h0 := hdiag_val 0
            simpa using h0
          · have hne : finProdFinEquiv (n₁, m) ≠ finProdFinEquiv (0, m) :=
              fun h ↦ hn (hiff.mp h).1
            simp [hne, hn]
        · have hne : finProdFinEquiv (n₁, m) ≠ finProdFinEquiv (0, m₂) :=
            fun h ↦ hm (hiff.mp h).2
          simp [hne, hm]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner]
    have hsum : (∑ n₁ : Fin 3, Matrix.dftMatrix 3 k n₁ * (if n₁ = 0 then c ^ m.val else 0)) =
        Matrix.dftMatrix 3 k 0 * c ^ m.val := by
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum, Matrix.dftMatrix_apply]
    have hsqrt_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by
      norm_cast
      exact Real.sqrt_ne_zero'.mpr (by norm_num)
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one,
      Nat.cast_ofNat]
    rw [← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
  have hoff :
      ∑ r' ∈ Finset.univ.erase (finProdFinEquiv (k, m)), A (finProdFinEquiv (k, m)) r' =
        (2 / 3 : ℂ) * c ^ m.val := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun r' ↦ A (finProdFinEquiv (k, m)) r')
      (Finset.mem_univ (finProdFinEquiv (k, m)))
    rw [hrow, hdiag] at hsplit
    linear_combination hsplit
  have hchi : otfsChi 3 2 0 0 ν₁ ν₂ (finProdFinEquiv (k, m)) = 1 / 9 := by
    rw [otfsChi_def]
    change ‖A (finProdFinEquiv (k, m)) (finProdFinEquiv (k, m))‖ ^ 2 = 1 / 9
    rw [hdiag, norm_mul, norm_pow, hc_norm, one_pow, mul_one]
    norm_num
  have hkap : otfsKappa 3 2 0 0 ν₁ ν₂ (finProdFinEquiv (k, m)) = 4 / 9 := by
    rw [otfsKappa_def]
    change ‖∑ r' ∈ Finset.univ.erase (finProdFinEquiv (k, m)),
      A (finProdFinEquiv (k, m)) r'‖ ^ 2 = 4 / 9
    rw [hoff, norm_mul, norm_pow, hc_norm, one_pow, mul_one]
    norm_num
  have hrowl2 : otfsKappaRowL2 3 2 0 0 ν₁ ν₂ (finProdFinEquiv (k, m)) = 8 / 9 := by
    have hpart := otfsChi_add_otfsKappaRowL2_eq_one 3 2 0 0 ν₁ ν₂ (finProdFinEquiv (k, m))
    linarith
  exact ⟨hchi, hkap, hrowl2⟩

private lemma exp_three_two_pos (u : Fin (3 * 2)) :
    Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) * (((7 / 4 : ℝ) - (1 / 4 : ℝ) : ℝ) : ℂ) /
      ((3 * 2 : ℕ) : ℂ)) = Complex.I ^ u.val := by
  have harg :
      2 * Real.pi * Complex.I * (u.val : ℂ) * (((7 / 4 : ℝ) - (1 / 4 : ℝ) : ℝ) : ℂ) /
        ((3 * 2 : ℕ) : ℂ) = (u.val : ℂ) * ((Real.pi : ℂ) / 2 * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]

private lemma exp_three_two_neg (u : Fin (3 * 2)) :
    Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) * (((1 / 4 : ℝ) - (7 / 4 : ℝ) : ℝ) : ℂ) /
      ((3 * 2 : ℕ) : ℂ)) = (-Complex.I) ^ u.val := by
  have harg :
      2 * Real.pi * Complex.I * (u.val : ℂ) * (((1 / 4 : ℝ) - (7 / 4 : ℝ) : ℝ) : ℂ) /
        ((3 * 2 : ℕ) : ℂ) = (u.val : ℂ) * (-((Real.pi : ℂ) / 2 * Complex.I)) := by
    push_cast
    ring
  rw [harg, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_eq_one_div,
    one_div, Complex.inv_I]

/-- Exact diagonal path-overlap coefficient $\chi = 1/9$ for $(N, M) = (3, 2)$,
$\ell_1 = \ell_2 = 0$, $\nu_1 = 7/4$, $\nu_2 = 1/4$ on every subchannel $r$. -/
theorem otfsChi_three_two_counterexample (r : Fin (3 * 2)) :
    otfsChi 3 2 0 0 (7 / 4) (1 / 4) r = 1 / 9 :=
  (otfs_three_two_phase_vals Complex.I_sq Complex.norm_I exp_three_two_pos r).1

/-- Exact literal off-diagonal row-sum overlap coefficient $\kappa = 4/9$ for $(N, M) = (3, 2)$,
$\ell_1 = \ell_2 = 0$, $\nu_1 = 7/4$, $\nu_2 = 1/4$ on every subchannel $r$. -/
theorem otfsKappa_three_two_counterexample (r : Fin (3 * 2)) :
    otfsKappa 3 2 0 0 (7 / 4) (1 / 4) r = 4 / 9 :=
  (otfs_three_two_phase_vals Complex.I_sq Complex.norm_I exp_three_two_pos r).2.1

/-- Exact unitary off-diagonal row-$\ell^2$ overlap energy $\tilde{\kappa} = 8/9$ for
$(N, M) = (3, 2)$, $\ell_1 = \ell_2 = 0$, $\nu_1 = 7/4$, $\nu_2 = 1/4$ on every subchannel $r$. -/
theorem otfsKappaRowL2_three_two_counterexample (r : Fin (3 * 2)) :
    otfsKappaRowL2 3 2 0 0 (7 / 4) (1 / 4) r = 8 / 9 :=
  (otfs_three_two_phase_vals Complex.I_sq Complex.norm_I exp_three_two_pos r).2.2

private lemma otfs_three_two_counterexample_swap (r : Fin (3 * 2)) :
    otfsChi 3 2 0 0 (1 / 4) (7 / 4) r = 1 / 9 ∧
    otfsKappa 3 2 0 0 (1 / 4) (7 / 4) r = 4 / 9 ∧
    otfsKappaRowL2 3 2 0 0 (1 / 4) (7 / 4) r = 8 / 9 := by
  have hsq : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
  have hnorm : ‖-Complex.I‖ = 1 := by rw [norm_neg, Complex.norm_I]
  exact otfs_three_two_phase_vals hsq hnorm exp_three_two_neg r

/-- **Theorem 1 / eq. (33) overlapping-delay counterexample**: on the genuine product
probability space with $(N, M, M_a, K_u) = (3, 2, 1, 1)$, $L = 2$ same-delay paths
$\ell = 0$ realized by valid `OtfsPath 3 2` parameters with fractional Dopplers
$\kappa_1 = -1/4, \kappa_2 = 1/4 \in (-0.5, 0.5)$ ($\nu_1 = 7/4, \nu_2 = 1/4$), $\beta = 2$,
$\gamma = 1$, $\eta = 1/2$, and $\rho_d = 1$:
1. All standing hypotheses and `SatisfiesApPowerConstraint` hold;
2. On every subchannel $r$, the true Bochner-integral ISI variance equals $16/9$, strictly
   exceeding literal eq. (33)'s $8/9$;
3. The true probabilistic UatF achievable rate is strictly less than literal eq. (23)'s
   `downlinkAchievableRateLiteral`. -/
theorem theorem1_eq33_literal_false :
    let L : Fin 1 → Fin 1 → ℕ := fun _ _ ↦ 2
    let paths : ∀ p q, Fin (L p q) → OtfsPath 3 2 := fun _ _ i ↦
      if i.val = 0 then ⟨0, 2, -(1 / 4 : ℝ), 2⟩ else ⟨0, 0, (1 / 4 : ℝ), 2⟩
    let ℓ : ∀ p q, Fin (L p q) → ℕ := fun p q i ↦ (paths p q i).delayIdx
    let ν : ∀ p q, Fin (L p q) → ℝ := fun p q i ↦ (paths p q i).totalDoppler
    let β : ∀ p q, Fin (L p q) → ℝ := fun p q i ↦ (paths p q i).beta
    let γ : ∀ p q, Fin (L p q) → ℝ := fun _ _ _ ↦ 1
    let η : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1 / 2
    let ρ_d : ℝ := 1
    let P : Measure (DlSampleSpace 3 2 1 1 L) := dlProductMeasure (N := 3) (M := 2) β γ
    let h_hat := dlCoordHHat (N := 3) (M := 2) (L := L)
    let ε := dlCoordErr (N := 3) (M := 2) (L := L)
    let s_real := dlCoordSymReal (N := 3) (M := 2) (L := L)
    let w := dlCoordNoise (N := 3) (M := 2) (L := L)
    let H : DlSampleSpace 3 2 1 1 L → Fin 1 → Fin 1 → Matrix (Fin (3 * 2)) (Fin (3 * 2)) ℂ :=
      fun ω p q' ↦ otfsChannelMatrix 3 2 (L p q')
        (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q')
    let H_hat : DlSampleSpace 3 2 1 1 L → Fin 1 → Fin 1 → Matrix (Fin (3 * 2)) (Fin (3 * 2)) ℂ :=
      fun ω p q' ↦ otfsChannelMatrix 3 2 (L p q') (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q')
    let s : DlSampleSpace 3 2 1 1 L → Fin 1 → Fin (3 * 2) → ℂ :=
      fun ω q' r' ↦ (s_real q' r' ω : ℂ)
    (∀ p q i, (paths p q i).fracDoppler ∈ Set.Ioo (-0.5 : ℝ) 0.5) ∧
    (∀ p q i, 0 < γ p q i ∧ γ p q i < β p q i) ∧
    SatisfiesApPowerConstraint (L 0) (η 0) (γ 0) ∧
    DlGaussianProbModel P β γ h_hat ε s_real w ∧
    (∀ r : Fin (3 * 2),
      interSymbolInterferenceVarLiteral 3 2 L η β γ ℓ ν 0 r = 8 / 9 ∧
      (∫ ω, ‖isiNormalized η (H ω) (H_hat ω) (s ω) 0 r‖ ^ 2 ∂P) = 16 / 9 ∧
      interSymbolInterferenceVarLiteral 3 2 L η β γ ℓ ν 0 r <
        ∫ ω, ‖isiNormalized η (H ω) (H_hat ω) (s ω) 0 r‖ ^ 2 ∂P) ∧
    probDownlinkAchievableRate P ρ_d η H H_hat s (fun ω r' ↦ w r' ω) 0 <
      downlinkAchievableRateLiteral 3 2 ρ_d L η β γ ℓ ν 0 := by
  intro L paths ℓ ν β γ η ρ_d P h_hat ε s_real w H H_hat s
  have hℓ_eq : ∀ p q i, ℓ p q i = 0 := fun p q i ↦ by
    fin_cases i <;> rfl
  have hβ_eq : ∀ p q i, β p q i = 2 := fun p q i ↦ by
    fin_cases i <;> rfl
  have hν0 : ν 0 0 0 = 7 / 4 := by
    simp only [ν, paths, OtfsPath.totalDoppler_def, Fin.val_zero, ↓reduceIte]
    norm_num
  have hν1 : ν 0 0 1 = 1 / 4 := by
    simp only [ν, paths, OtfsPath.totalDoppler_def, Fin.val_one, one_ne_zero, ↓reduceIte]
    norm_num
  have hfrac : ∀ p q i, (paths p q i).fracDoppler ∈ Set.Ioo (-0.5 : ℝ) 0.5 := by
    intro p q i; fin_cases i <;> constructor <;> norm_num [paths]
  have hγβ : ∀ p q i, 0 < γ p q i ∧ γ p q i < β p q i := by
    intro p q i; rw [hβ_eq p q i]; exact ⟨by norm_num [γ], by norm_num [γ]⟩
  have hpow : SatisfiesApPowerConstraint (L 0) (η 0) (γ 0) := by
    rw [satisfiesApPowerConstraint_iff, Fin.sum_univ_one, Fin.sum_univ_two]
    norm_num [L, η, γ]
  have hisi : ∀ r : Fin (3 * 2),
      interSymbolInterferenceVarLiteral 3 2 L η β γ ℓ ν 0 r = 8 / 9 ∧
      (∫ ω, ‖isiNormalized η (H ω) (H_hat ω) (s ω) 0 r‖ ^ 2 ∂P) = 16 / 9 ∧
      interSymbolInterferenceVarLiteral 3 2 L η β γ ℓ ν 0 r <
        ∫ ω, ‖isiNormalized η (H ω) (H_hat ω) (s ω) 0 r‖ ^ 2 ∂P := by
    intro r
    have hlit : interSymbolInterferenceVarLiteral 3 2 L η β γ ℓ ν 0 r = 8 / 9 := by
      rw [interSymbolInterferenceVarLiteral_eq_sum_otfsKappa, Fin.sum_univ_one]
      dsimp only [L]
      simp only [Fin.sum_univ_two, hℓ_eq, hβ_eq, hν0, hν1, otfsKappa_self_eq_zero,
        otfsKappa_three_two_counterexample r, (otfs_three_two_counterexample_swap r).2.1]
      norm_num [η, γ]
    have htrue :
        (∫ ω, ‖isiNormalized η (H ω) (H_hat ω) (s ω) 0 r‖ ^ 2 ∂P) = 16 / 9 := by
      rw [integral_norm_sq_isiNormalized_eq_rowL2 (ℓ := ℓ) (ν := ν) (r := r)
        (fun _ ↦ by norm_num [η]) (fun p i ↦ (hγβ p 0 i).1.le) (fun p i ↦ (hγβ p 0 i).2.le)
        (fun p i ↦ hasLaw_dlCoordHHat β γ p 0 i) (fun p i ↦ hasLaw_dlCoordErr β γ p 0 i)
        (fun r' ↦ hasLaw_dlCoordSymReal β γ 0 r') (iIndepFun_dlRvFamily_dlProductMeasure β γ),
        interSymbolInterferenceVarRowL2_eq_sum_otfsKappaRowL2, Fin.sum_univ_one]
      dsimp only [L]
      simp only [Fin.sum_univ_two, hℓ_eq, hβ_eq, hν0, hν1, otfsKappaRowL2_self_eq_zero,
        otfsKappaRowL2_three_two_counterexample r, (otfs_three_two_counterexample_swap r).2.2]
      norm_num [η, γ]
    exact ⟨hlit, htrue, by linarith⟩
  have hrate :
      probDownlinkAchievableRate P ρ_d η H H_hat s (fun ω r' ↦ w r' ω) 0 <
        downlinkAchievableRateLiteral 3 2 ρ_d L η β γ ℓ ν 0 := by
    rw [probDownlinkAchievableRate_eq_downlinkAchievableRateRowL2
        (by norm_num [ρ_d]) (fun _ _ ↦ by norm_num [η]) (fun p q i ↦ (hγβ p q i).1.le)
        (fun p q i ↦ (hγβ p q i).2.le)
        (fun p q i ↦ hasLaw_dlCoordHHat β γ p q i)
        (fun p q i ↦ hasLaw_dlCoordErr β γ p q i)
        (fun q r ↦ hasLaw_dlCoordSymReal β γ q r)
        (fun r ↦ hasLaw_dlCoordNoise β γ r)
        (iIndepFun_dlRvFamily_dlProductMeasure β γ),
      downlinkAchievableRateRowL2_def, downlinkAchievableRateLiteral_def]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ ↦ ?_
    have hnum : (∑ p : Fin 1, ∑ i : Fin (L p 0), Real.sqrt (η p 0) * γ p 0 i) ^ 2 = 2 := by
      rw [Fin.sum_univ_one, Fin.sum_univ_two]
      have hsq : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
      simp only [η, γ, mul_one]
      nlinarith
    have hsinr_row : downlinkSubchannelSinrRowL2 3 2 ρ_d L η β γ ℓ ν 0 r = 2 / 5 := by
      rw [downlinkSubchannelSinrRowL2_eq_distinctDelays, downlinkSinrDistinctDelays_def, hnum]
      rw [Fin.sum_univ_one]
      have herase : (Finset.univ.erase (0 : Fin 1)) = ∅ := by ext x; fin_cases x; simp
      rw [herase, Finset.sum_empty, add_zero]
      dsimp only [L]
      simp only [Fin.sum_univ_two, hβ_eq]
      norm_num [ρ_d, η, γ]
    have hsinr_lit : downlinkSubchannelSinrLiteral 3 2 ρ_d L η β γ ℓ ν 0 r = 18 / 37 := by
      rw [downlinkSubchannelSinrLiteral_def, hnum, Fin.sum_univ_one]
      have herase : (Finset.univ.erase (0 : Fin 1)) = ∅ := by ext x; fin_cases x; simp
      rw [herase, Finset.sum_empty, add_zero]
      dsimp only [L]
      simp only [Fin.sum_univ_two, hℓ_eq, hβ_eq, hν0, hν1,
        otfsChi_self_eq_one, otfsKappa_self_eq_zero,
        otfsChi_three_two_counterexample r, otfsKappa_three_two_counterexample r,
        (otfs_three_two_counterexample_swap r).1, (otfs_three_two_counterexample_swap r).2.1]
      norm_num [ρ_d, η, γ]
    rw [hsinr_row, hsinr_lit]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hfrac, hγβ, hpow, dlGaussianProbModel_dlProductMeasure β γ, hisi, hrate⟩

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

private lemma integrable_effectiveBeamformingGain_of_hasLaw {N M M_a K_u : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Fin M_a → Fin K_u → ℕ} {η : Fin M_a → Fin K_u → ℝ}
    {β γ : ∀ p q, Fin (L p q) → ℝ} {ℓ : ∀ p q, Fin (L p q) → ℕ}
    {ν : ∀ p q, Fin (L p q) → ℝ}
    {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ} {q : Fin K_u} {r : Fin (N * M)}
    (hh_hat : ∀ p i, HasLaw (h_hat p q i) (complexNormalMeasure (γ p q i)) P)
    (hε : ∀ p i, HasLaw (ε p q i) (complexNormalMeasure (β p q i - γ p q i)) P) :
    Integrable (fun ω ↦ effectiveBeamformingGain η
      (fun p q' ↦ otfsChannelMatrix N M (L p q')
        (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q'))
      (fun p q' ↦ otfsChannelMatrix N M (L p q')
        (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q')) q r) P := by
  have hmem : MemLp (fun ω ↦ effectiveBeamformingGain η
      (fun p q' ↦ otfsChannelMatrix N M (L p q')
        (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q'))
      (fun p q' ↦ otfsChannelMatrix N M (L p q')
        (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q')) q r) 2 P := by
    have hpt : (fun ω ↦ effectiveBeamformingGain η
        (fun p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q'))
        (fun p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q')) q r) =
      fun ω ↦ ∑ p : Fin M_a, (Real.sqrt (η p q) : ℂ) *
        ∑ i : Fin (L p q), ∑ j : Fin (L p q),
          (otfsPathMatrix N M (ℓ p q i) (ν p q i) *
            (otfsPathMatrix N M (ℓ p q j) (ν p q j))ᴴ) r r *
            ((h_hat p q i ω + ε p q i ω) * star (h_hat p q j ω)) := by
      funext ω
      rw [effectiveBeamformingGain_def]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [otfsChannelMatrix_mul_conjTranspose_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt]
    refine memLp_finset_sum_p Finset.univ _ fun p _ ↦
      MemLp.const_mul (memLp_finset_sum_p Finset.univ _ fun i _ ↦
        memLp_finset_sum_p Finset.univ _ fun j _ ↦ MemLp.const_mul ?_ _) _
    exact memLp_mul_four
      ((memLp_of_hasLaw_complexNormal (hh_hat p i) 4 ENNReal.ofNat_ne_top).add
        (memLp_of_hasLaw_complexNormal (hε p i) 4 ENNReal.ofNat_ne_top))
      (Complex.conjCLE.toContinuousLinearMap.comp_memLp'
        (memLp_of_hasLaw_complexNormal (hh_hat p j) 4 ENNReal.ofNat_ne_top))
  exact memLp_one_iff_integrable.mp (hmem.mono_exponent one_le_two)

private lemma mmseEstimateVar_pos_and_lt_beta {ρ_p ρ_u β_pqi Ξ : ℝ}
    (hρp : 0 < ρ_p) (hρu : 0 ≤ ρ_u) (hβ : 0 < β_pqi) (hΞ : 0 ≤ Ξ) :
    0 < mmseEstimateVar ρ_p ρ_u β_pqi Ξ ∧ mmseEstimateVar ρ_p ρ_u β_pqi Ξ < β_pqi := by
  rw [mmseEstimateVar_eq_div hρp.le]
  have hden : 0 < ρ_p * β_pqi + ρ_u * Ξ + 1 := by positivity
  refine ⟨div_pos (by positivity) hden, (div_lt_iff₀ hden).mpr ?_⟩
  have hprod : 0 ≤ ρ_u * Ξ := mul_nonneg hρu hΞ
  nlinarith

/-- **Intended-domain non-vacuity witness**: there exists a concrete multi-AP ($M_a = 2$),
multi-user ($K_u = 2$), multipath ($L = 2$), nonzero fractional-Doppler
($\kappa \in (-0.5, 0.5) \setminus \{0\}$), distinct-delay ($\ell = (0, 1) < M = 2$, $N = 2$)
cell-free massive MIMO OTFS downlink system on `dlProductMeasure` with MMSE estimate variances
$0 < \gamma_{pq,i} < \beta_{pq,i}$ and equal power control
$\eta_{pq} = (\sum_{q',i}\gamma_{pq',i})^{-1}$ jointly satisfying:
1. Genuine product probability measure, all marginal Gaussian laws, and mutual independence;
2. Exact per-symbol Lemma 4 power equality $\frac{1}{NM}\mathbb{E}[\|\mathbf{x}_{d,p}\|^2] = \rho_d$
   at every AP $p$;
3. Uncorrelatedness of the desired signal and effective noise for every $(q, r)$;
4. Agreement of the true probabilistic UatF rate with both eq. (35) and literal eq. (23), together
   with strict positivity $0 < R_{d,q}$ for every user $q$. -/
theorem exists_nondegenerate_cellFreeOtfs_probabilitySpace_witness :
    let N : ℕ := 2
    let M : ℕ := 2
    let M_a : ℕ := 2
    let K_u : ℕ := 2
    let L : Fin M_a → Fin K_u → ℕ := fun _ _ ↦ 2
    let ρ_p : ℝ := 10
    let ρ_u : ℝ := 1
    let ρ_d : ℝ := 2
    let β : ∀ p q, Fin (L p q) → ℝ := fun p _ i ↦
      if p.val = 0 then (if i.val = 0 then 2 else 1) else (if i.val = 0 then 3 else 1)
    let paths : ∀ p q, Fin (L p q) → OtfsPath N M := fun p q i ↦
      if i.val = 0 then ⟨0, 0, (1 / 4 : ℝ), β p q i⟩ else ⟨1, 0, -(1 / 4 : ℝ), β p q i⟩
    let ℓ : ∀ p q, Fin (L p q) → ℕ := fun p q i ↦ (paths p q i).delayIdx
    let ν : ∀ p q, Fin (L p q) → ℝ := fun p q i ↦ (paths p q i).totalDoppler
    let Ξ : Fin M_a → Fin K_u → ℝ := fun p q ↦ mmseInterferenceXi N 0 0 (L p) (β p) q
    let γ : ∀ p q, Fin (L p q) → ℝ := fun p q i ↦ mmseEstimateVar ρ_p ρ_u (β p q i) (Ξ p q)
    let η : Fin M_a → Fin K_u → ℝ := fun p _ ↦ equalPowerControl (L p) (γ p)
    let P : Measure (DlSampleSpace N M M_a K_u L) := dlProductMeasure (N := N) (M := M) β γ
    let h_hat := dlCoordHHat (N := N) (M := M) (L := L)
    let ε := dlCoordErr (N := N) (M := M) (L := L)
    let s_real := dlCoordSymReal (N := N) (M := M) (L := L)
    let w := dlCoordNoise (N := N) (M := M) (L := L)
    let H : DlSampleSpace N M M_a K_u L → Fin M_a → Fin K_u →
        Matrix (Fin (N * M)) (Fin (N * M)) ℂ :=
      fun ω p q' ↦ otfsChannelMatrix N M (L p q')
        (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q')
    let H_hat : DlSampleSpace N M M_a K_u L → Fin M_a → Fin K_u →
        Matrix (Fin (N * M)) (Fin (N * M)) ℂ :=
      fun ω p q' ↦ otfsChannelMatrix N M (L p q') (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q')
    let s : DlSampleSpace N M M_a K_u L → Fin K_u → Fin (N * M) → ℂ :=
      fun ω q' r' ↦ (s_real q' r' ω : ℂ)
    (∀ p q i, (paths p q i).fracDoppler ∈ Set.Ioo (-0.5 : ℝ) 0.5 ∧
      (paths p q i).fracDoppler ≠ 0) ∧
    (∀ p q i, ℓ p q i < M) ∧
    (∀ p q, ∀ i j : Fin (L p q), i ≠ j → (ℓ p q i : ZMod M) ≠ (ℓ p q j : ZMod M)) ∧
    (∀ p q i, 0 < γ p q i ∧ γ p q i < β p q i) ∧
    IsProbabilityMeasure P ∧
    (∀ p q i, HasLaw (h_hat p q i) (complexNormalMeasure (γ p q i)) P) ∧
    (∀ p q i, HasLaw (ε p q i) (complexNormalMeasure (β p q i - γ p q i)) P) ∧
    (∀ q r, HasLaw (s_real q r) (gaussianReal 0 1) P) ∧
    (∀ r, HasLaw (w r) (complexNormalMeasure 1) P) ∧
    iIndepFun (dlRvFamily h_hat ε s_real w) P ∧
    (∀ p : Fin M_a, (1 / ((N * M : ℕ) : ℝ)) *
      (∫ ω, (∑ r : Fin (N * M),
        ‖downlinkTransmitVec ρ_d (η p) (H_hat ω p) (s ω) r‖ ^ 2) ∂P) = ρ_d) ∧
    (∀ q : Fin K_u, ∀ r : Fin (N * M),
      let ds_q : ℂ := ∫ ω, effectiveBeamformingGain η (H ω) (H_hat ω) q r ∂P
      ∫ ω, desiredSignalTerm ρ_d ds_q (s ω) q r *
        star (effectiveNoiseTerm ρ_d η (H ω) (H_hat ω) ds_q (s ω) (fun r' ↦ w r' ω) q r) ∂P =
          0) ∧
    (∀ q : Fin K_u,
      probDownlinkAchievableRate P ρ_d η H H_hat s (fun ω r' ↦ w r' ω) q =
        downlinkAchievableRateDistinctDelays ρ_d L η β γ q ∧
      probDownlinkAchievableRate P ρ_d η H H_hat s (fun ω r' ↦ w r' ω) q =
        downlinkAchievableRateLiteral N M ρ_d L η β γ ℓ ν q ∧
      0 < probDownlinkAchievableRate P ρ_d η H H_hat s (fun ω r' ↦ w r' ω) q) := by
  intro N M M_a K_u L ρ_p ρ_u ρ_d β paths ℓ ν Ξ γ η P h_hat ε s_real w H H_hat s
  have hβ_pos : ∀ p q i, 0 < β p q i := by
    intro p q i; fin_cases p <;> fin_cases i <;> norm_num [β]
  have hΞ_nonneg : ∀ p q, 0 ≤ Ξ p q := by
    intro p q
    rw [show Ξ p q = mmseInterferenceXi N 0 0 (L p) (β p) q from rfl, mmseInterferenceXi_def]
    fin_cases p <;> fin_cases q <;>
      simp only [Fin.sum_univ_two, N, L, β] <;> norm_num
  have hγ_bounds : ∀ p q i, 0 < γ p q i ∧ γ p q i < β p q i := fun p q i ↦
    mmseEstimateVar_pos_and_lt_beta (by norm_num [ρ_p]) (by norm_num [ρ_u]) (hβ_pos p q i)
      (hΞ_nonneg p q)
  have hγ_sum_pos : ∀ p : Fin M_a, 0 < ∑ q' : Fin K_u, ∑ i : Fin (L p q'), γ p q' i := fun p ↦
    Finset.sum_pos (fun q' _ ↦ Finset.sum_pos (fun i _ ↦ (hγ_bounds p q' i).1)
      Finset.univ_nonempty) Finset.univ_nonempty
  have hη_pos : ∀ p q, 0 < η p q := fun p _ ↦ by
    dsimp only [η]; rw [equalPowerControl_def]; exact inv_pos.mpr (hγ_sum_pos p)
  have hfrac : ∀ p q i, (paths p q i).fracDoppler ∈ Set.Ioo (-0.5 : ℝ) 0.5 ∧
      (paths p q i).fracDoppler ≠ 0 := by
    intro p q i; fin_cases i <;> refine ⟨⟨by norm_num [paths], by norm_num [paths]⟩, ?_⟩ <;>
      norm_num [paths]
  have hℓ_lt : ∀ p q i, ℓ p q i < M := by
    intro p q i; fin_cases i <;> simp [ℓ, paths, M]
  have hℓ_ne : ∀ p q, ∀ i j : Fin (L p q), i ≠ j → (ℓ p q i : ZMod M) ≠ (ℓ p q j : ZMod M) := by
    intro p q i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simp [ℓ, paths, M]
    · simp [ℓ, paths, M]
    · exact (hij rfl).elim
  have hpow : ∀ p : Fin M_a, (1 / ((N * M : ℕ) : ℝ)) *
      (∫ ω, (∑ r : Fin (N * M),
        ‖downlinkTransmitVec ρ_d (η p) (H_hat ω p) (s ω) r‖ ^ 2) ∂P) = ρ_d := fun p ↦
    perSymbolApPowerConstraint_equalPowerControl (N := N) (M := M) (L := L) ρ_d
      (by norm_num [ρ_d]) p γ (fun q i ↦ (hγ_bounds p q i).1.le) (hγ_sum_pos p) ℓ ν h_hat ε
      s_real w (fun q i ↦ hasLaw_dlCoordHHat β γ p q i)
      (fun q r ↦ hasLaw_dlCoordSymReal β γ q r) (iIndepFun_dlRvFamily_dlProductMeasure β γ)
  have horth : ∀ q : Fin K_u, ∀ r : Fin (N * M),
      let ds_q : ℂ := ∫ ω, effectiveBeamformingGain η (H ω) (H_hat ω) q r ∂P
      ∫ ω, desiredSignalTerm ρ_d ds_q (s ω) q r *
        star (effectiveNoiseTerm ρ_d η (H ω) (H_hat ω) ds_q (s ω) (fun r' ↦ w r' ω) q r) ∂P =
          0 := by
    intro q r ds_q
    have hbu_mean : ∫ ω, buGain η (H ω) (H_hat ω) ds_q q r ∂P = 0 := by
      simp_rw [buGain_def]
      rw [integral_sub
        (integrable_effectiveBeamformingGain_of_hasLaw (ℓ := ℓ) (ν := ν) (η := η) (q := q)
          (r := r) (fun p i ↦ hasLaw_dlCoordHHat β γ p q i)
          (fun p i ↦ hasLaw_dlCoordErr β γ p q i))
        (integrable_const ds_q),
        integral_const, probReal_univ, one_smul, sub_self]
    exact integral_desiredSignalTerm_mul_conj_effectiveNoiseTerm_eq_zero (ρ_d := ρ_d) (η := η)
      (ℓ := ℓ) (ν := ν) (q := q) (r := r) (ds_q := ds_q)
      (fun p q' i ↦ hasLaw_dlCoordHHat β γ p q' i)
      (fun p q' i ↦ hasLaw_dlCoordErr β γ p q' i)
      (fun q' r' ↦ hasLaw_dlCoordSymReal β γ q' r')
      (hasLaw_dlCoordNoise β γ r)
      (iIndepFun_dlRvFamily_dlProductMeasure β γ)
      hbu_mean
  have hrate : ∀ q : Fin K_u,
      probDownlinkAchievableRate P ρ_d η H H_hat s (fun ω r' ↦ w r' ω) q =
        downlinkAchievableRateDistinctDelays ρ_d L η β γ q ∧
      probDownlinkAchievableRate P ρ_d η H H_hat s (fun ω r' ↦ w r' ω) q =
        downlinkAchievableRateLiteral N M ρ_d L η β γ ℓ ν q ∧
      0 < probDownlinkAchievableRate P ρ_d η H H_hat s (fun ω r' ↦ w r' ω) q := by
    intro q
    have hEq1 : probDownlinkAchievableRate P ρ_d η H H_hat s (fun ω r' ↦ w r' ω) q =
        downlinkAchievableRateDistinctDelays ρ_d L η β γ q :=
      probDownlinkAchievableRate_eq_downlinkAchievableRateDistinctDelays (N := N) (M := M)
        (by norm_num [ρ_d]) (fun p q' ↦ (hη_pos p q').le) (fun p q' i ↦ (hγ_bounds p q' i).1.le)
        (fun p q' i ↦ (hγ_bounds p q' i).2.le)
        (fun p q' i ↦ hasLaw_dlCoordHHat β γ p q' i)
        (fun p q' i ↦ hasLaw_dlCoordErr β γ p q' i)
        (fun q' r' ↦ hasLaw_dlCoordSymReal β γ q' r')
        (fun r' ↦ hasLaw_dlCoordNoise β γ r')
        (iIndepFun_dlRvFamily_dlProductMeasure β γ)
    have hEq2 : probDownlinkAchievableRate P ρ_d η H H_hat s (fun ω r' ↦ w r' ω) q =
        downlinkAchievableRateLiteral N M ρ_d L η β γ ℓ ν q :=
      probDownlinkAchievableRate_eq_downlinkAchievableRateLiteral_of_distinctDelays
        (N := N) (M := M) (by norm_num [ρ_d]) (fun p q' ↦ (hη_pos p q').le)
        (fun p q' i ↦ (hγ_bounds p q' i).1.le) (fun p q' i ↦ (hγ_bounds p q' i).2.le)
        (fun p q' i ↦ hasLaw_dlCoordHHat β γ p q' i)
        (fun p q' i ↦ hasLaw_dlCoordErr β γ p q' i)
        (fun q' r' ↦ hasLaw_dlCoordSymReal β γ q' r')
        (fun r' ↦ hasLaw_dlCoordNoise β γ r')
        (iIndepFun_dlRvFamily_dlProductMeasure β γ)
        (fun p ↦ hℓ_ne p q)
    have hpos : 0 < downlinkAchievableRateDistinctDelays ρ_d L η β γ q := by
      rw [downlinkAchievableRateDistinctDelays_def]
      have hsinr_pos : 0 < downlinkSinrDistinctDelays ρ_d L η β γ q := by
        rw [downlinkSinrDistinctDelays_def]
        have hnum_pos :
            0 < ∑ p : Fin M_a, ∑ i : Fin (L p q), Real.sqrt (η p q) * γ p q i :=
          Finset.sum_pos (fun p _ ↦ Finset.sum_pos (fun i _ ↦
            mul_pos (Real.sqrt_pos.mpr (hη_pos p q)) (hγ_bounds p q i).1)
            Finset.univ_nonempty) Finset.univ_nonempty
        have hden_nonneg : 0 ≤ ∑ p : Fin M_a,
            (η p q * ∑ i : Fin (L p q), β p q i * (∑ j : Fin (L p q), γ p q j) +
              ∑ q' ∈ Finset.univ.erase q, ∑ i : Fin (L p q), ∑ j : Fin (L p q'),
                η p q' * β p q i * γ p q' j) := by
          refine Finset.sum_nonneg fun p _ ↦ add_nonneg ?_ ?_
          · exact mul_nonneg (hη_pos p q).le (Finset.sum_nonneg fun i _ ↦
              mul_nonneg (hβ_pos p q i).le (Finset.sum_nonneg fun j _ ↦ (hγ_bounds p q j).1.le))
          · exact Finset.sum_nonneg fun q' _ ↦ Finset.sum_nonneg fun i _ ↦
              Finset.sum_nonneg fun j _ ↦
                mul_nonneg (mul_nonneg (hη_pos p q').le (hβ_pos p q i).le) (hγ_bounds p q' j).1.le
        have hden_pos : 0 < ρ_d * (∑ p : Fin M_a,
            (η p q * ∑ i : Fin (L p q), β p q i * (∑ j : Fin (L p q), γ p q j) +
              ∑ q' ∈ Finset.univ.erase q, ∑ i : Fin (L p q), ∑ j : Fin (L p q'),
                η p q' * β p q i * γ p q' j)) + 1 := by
          linarith [mul_nonneg (by norm_num [ρ_d] : (0 : ℝ) ≤ ρ_d) hden_nonneg]
        exact div_pos (mul_pos (by norm_num [ρ_d]) (sq_pos_of_pos hnum_pos)) hden_pos
      exact Real.logb_pos (by norm_num) (by linarith)
    exact ⟨hEq1, hEq2, hEq1.symm ▸ hpos⟩
  exact ⟨hfrac, hℓ_lt, hℓ_ne, hγ_bounds, isProbabilityMeasure_dlProductMeasure β γ,
    fun p q i ↦ hasLaw_dlCoordHHat β γ p q i,
    fun p q i ↦ hasLaw_dlCoordErr β γ p q i,
    fun q r ↦ hasLaw_dlCoordSymReal β γ q r,
    fun r ↦ hasLaw_dlCoordNoise β γ r,
    iIndepFun_dlRvFamily_dlProductMeasure β γ, hpow, horth, hrate⟩

end Papers.arxiv_2203_07588
