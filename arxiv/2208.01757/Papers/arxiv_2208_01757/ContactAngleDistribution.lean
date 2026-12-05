module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruibo Wang, Anna Talgat, Mustafa A. Kishk,
   Mohamed-Slim Alouini, "Conditional Contact Angle Distribution in LEO Satellite-Relayed
   Transmission", arXiv:2208.01757 (v1), https://arxiv.org/abs/2208.01757. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.WithBot
public import Papers.arxiv_2208_01757.CutCapGeometry
public import Papers.arxiv_2208_01757.SystemModel

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerKernel
import PaperLib.Geometry.Sphere.CapMeasure
import PaperLib.Geometry.Sphere.Girard
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Conditional Contact Angle Distribution (Section III & Appendix B)

This module formalizes Section III and Appendix B of Ruibo Wang, Anna Talgat, Mustafa A. Kishk,
and Mohamed-Slim Alouini, *"Conditional Contact Angle Distribution in LEO Satellite-Relayed
Transmission"* (`arXiv:2208.01757v1`) under standard Lean axioms:

1. **Homogeneous Binomial Point Process (`satelliteBPP`, `satelliteCount`)**: product probability
   measure `Measure.pi` of `N_Sat` independent copies of
   `TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))` on
   `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, together with void and hitting probabilities
   (`satelliteBPP_void_prob`, `satelliteBPP_exists_prob`).
2. **Conditional Contact Angle (`condContactAngle`, Definition 2)**: infimum in `WithTop ℝ` of the
   dome angle to the ground transmitter `uTx` over all satellites lying inside the receiver's
   reliable spherical cap `closedRelCap R_Sat hR uRx θm₂` (returning `⊤` on outage), with event
   equivalences (`condContactAngle_le_iff`, `condContactAngle_le_iff_unit`,
   `condContactAngle_le_iff_both_relCaps`) and domain bounds Eq. (6)
   (`condContactAngle_gt_of_lt_lower`, `condContactAngle_le_iff_saturated_of_ge_upper`).
3. **Exact Spherical Cap Intersection & Full-Domain Exact CDF (`exactLensBetaOne`,
   `exactCapInterArea`, `exactCondContactAngleCDF`)**: exact decomposition of
   `closedSphericalCap u₁ (cos α₁) ∩ closedSphericalCap u₂ (cos α₂)` along the cutting plane
   `cos α₁ • u₂ - cos α₂ • u₁`, proving Eqs. (16) and (17) (`exactLens_beta_add`,
   `exactLens_cos_ratio`), the all-cases cap-intersection measure
   `uniformSphereMeasure_real_capInter_eq_exact`, and the full-domain exact conditional contact
   angle CDF (`satelliteBPP_condContactAngle_le_eq`).
4. **Theorem 1 Approximate Taylor Solution (`paperThetaOOne`, `paperThetaOTwo`,
   `paperCondContactAngleCDF`, Eqs. (3)–(5))**: algebraic verification of the second-order Taylor
   system (`paperThetaO_add_eq`, `paperThetaO_taylor_system`) together with formal proofs of the
   missing `1 / 2` factor in Appendix B Eqs. (18)–(19) (`paper_taylor_missing_half_discrepancy`)
   and the contradictory line-of-sight bound Eq. (24) (`paper_los_bound_contradicts_overlap`).
-/

public section

namespace Papers.arxiv_2208_01757

noncomputable section

open MeasureTheory Metric Set Real InnerProductGeometry
open scoped ENNReal RealInnerProductSpace

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma eq_of_sq_eq_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) :
    x = y := by nlinarith

/-! ### Section 1: Homogeneous Binomial Point Process (BPP) on the Satellite Sphere -/

/-- The homogeneous Binomial Point Process of `N_Sat` independent uniformly distributed satellite
directions on the unit 2-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
def satelliteBPP (N_Sat : ℕ) : Measure (Fin N_Sat → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  MeasureTheory.Measure.pi fun _ ↦
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))

/-- Definitional unfolding of `satelliteBPP`. -/
theorem satelliteBPP_def (N_Sat : ℕ) :
    satelliteBPP N_Sat =
      MeasureTheory.Measure.pi fun _ ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
  rfl

/-- `satelliteBPP N_Sat` is a probability measure for every `N_Sat : ℕ`. -/
instance isProbabilityMeasure_satelliteBPP (N_Sat : ℕ) :
    IsProbabilityMeasure (satelliteBPP N_Sat) :=
  Measure.pi.instIsProbabilityMeasure _

/-- Number of satellites `𝒩(A)` falling in a region `A` on the unit 2-sphere. -/
def satelliteCount {N_Sat : ℕ} (A : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (ω : Fin N_Sat → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℕ := by
  classical
  exact (Finset.univ.filter fun i ↦ ω i ∈ A).card

/-- `satelliteCount A ω = 0` if and only if no satellite lies in `A`. -/
theorem satelliteCount_eq_zero_iff {N_Sat : ℕ}
    (A : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (ω : Fin N_Sat → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    satelliteCount A ω = 0 ↔ ∀ i, ω i ∉ A := by
  classical
  simp only [satelliteCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, forall_true_left]

private lemma prob_real_compl {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {A : Set α} (hA : MeasurableSet A) :
    μ.real Aᶜ = 1 - μ.real A := by
  have huniv : μ Set.univ = 1 := measure_univ
  rw [Measure.real_def, measure_compl hA (measure_ne_top μ A), huniv,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
    Measure.real_def]

/-- Exact void probability `ℙ[𝒩(A) = 0] = (1 - μ(A)) ^ N_Sat` under the homogeneous BPP. -/
theorem satelliteBPP_void_prob (N_Sat : ℕ)
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hA : MeasurableSet A) :
    (satelliteBPP N_Sat).real {ω | satelliteCount A ω = 0} =
      (1 - (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real A) ^
        N_Sat := by
  have hset : {ω : Fin N_Sat → sphere (0 : E3) 1 | satelliteCount A ω = 0} =
      Set.pi Set.univ fun _ ↦ Aᶜ := by
    ext ω
    simp only [mem_ofPred_eq, satelliteCount_eq_zero_iff, mem_pi, mem_univ, mem_compl_iff,
      forall_true_left]
  rw [hset, Measure.real_def, satelliteBPP_def, Measure.pi_pi, Finset.prod_const,
    Finset.card_fin, ENNReal.toReal_pow, ← Measure.real_def, prob_real_compl _ hA]

/-- Exact hitting probability `ℙ[∃ i, ω i ∈ A] = 1 - (1 - μ(A)) ^ N_Sat` under the BPP. -/
theorem satelliteBPP_exists_prob (N_Sat : ℕ)
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hA : MeasurableSet A) :
    (satelliteBPP N_Sat).real {ω | ∃ i, ω i ∈ A} =
      1 - (1 - (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real A) ^
        N_Sat := by
  have hmeas : MeasurableSet {ω : Fin N_Sat → sphere (0 : E3) 1 | satelliteCount A ω = 0} := by
    have hset : {ω : Fin N_Sat → sphere (0 : E3) 1 | satelliteCount A ω = 0} =
        Set.pi Set.univ fun _ ↦ Aᶜ := by
      ext ω
      simp only [mem_ofPred_eq, satelliteCount_eq_zero_iff, mem_pi, mem_univ, mem_compl_iff,
        forall_true_left]
    rw [hset]
    exact MeasurableSet.univ_pi fun _ ↦ hA.compl
  have hcompl : {ω : Fin N_Sat → sphere (0 : E3) 1 | ∃ i, ω i ∈ A} =
      {ω : Fin N_Sat → sphere (0 : E3) 1 | satelliteCount A ω = 0}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, satelliteCount_eq_zero_iff, not_forall,
      Classical.not_not]
  rw [hcompl, prob_real_compl _ hmeas, satelliteBPP_void_prob N_Sat hA]

/-! ### Section 2: Definition 2 (`condContactAngle`) and Domain Bounds (Eq. (6)) -/

/-- **Definition 2 (Conditional Contact Angle)**: among the satellites lying inside the receiver's
reliable spherical cap `closedRelCap R_Sat hR uRx θm₂`, the minimum dome angle to the ground
transmitter `uTx` (returning `⊤ : WithTop ℝ` when no satellite serves the receiver). -/
def condContactAngle (R_Sat : ℝ) (hR : 0 < R_Sat)
    (uTx uRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (θm₂ : ℝ) {N_Sat : ℕ}
    (s : Fin N_Sat → sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Sat) : WithTop ℝ := by
  classical
  exact Finset.univ.inf fun i ↦
    if s i ∈ closedRelCap R_Sat hR uRx θm₂ then
      (domeAngle (s i : EuclideanSpace ℝ (Fin 3)) (uTx : EuclideanSpace ℝ (Fin 3)) : WithTop ℝ)
    else ⊤

/-- Definitional unfolding of `condContactAngle`. -/
theorem condContactAngle_def (R_Sat : ℝ) (hR : 0 < R_Sat)
    (uTx uRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (θm₂ : ℝ) {N_Sat : ℕ}
    (s : Fin N_Sat → sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Sat) :
    condContactAngle R_Sat hR uTx uRx θm₂ s =
      Finset.univ.inf fun i ↦
        @ite _ (s i ∈ closedRelCap R_Sat hR uRx θm₂) (Classical.propDecidable _)
          (domeAngle (s i : EuclideanSpace ℝ (Fin 3)) (uTx : EuclideanSpace ℝ (Fin 3)) : WithTop ℝ)
          ⊤ := by
  rfl

/-- `condContactAngle` equals `⊤` if and only if no satellite lies in the receiver's reliable
spherical cap. -/
theorem condContactAngle_eq_top_iff (R_Sat : ℝ) (hR : 0 < R_Sat)
    (uTx uRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (θm₂ : ℝ) {N_Sat : ℕ}
    (s : Fin N_Sat → sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Sat) :
    condContactAngle R_Sat hR uTx uRx θm₂ s = ⊤ ↔
      ∀ i, s i ∉ closedRelCap R_Sat hR uRx θm₂ := by
  rw [condContactAngle_def, Finset.inf_eq_top_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ite_eq_right (h i)⟩
  have hi := h i (Finset.mem_univ i)
  split_ifs at hi with hmem
  · exact absurd hi WithTop.coe_ne_top
  · exact hmem

/-- Lower-bound characterization of `condContactAngle`. -/
theorem le_condContactAngle_iff (R_Sat : ℝ) (hR : 0 < R_Sat)
    (uTx uRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (θm₂ : ℝ) {N_Sat : ℕ}
    (s : Fin N_Sat → sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Sat) (θ : ℝ) :
    (θ : WithTop ℝ) ≤ condContactAngle R_Sat hR uTx uRx θm₂ s ↔
      ∀ i, s i ∈ closedRelCap R_Sat hR uRx θm₂ →
        θ ≤ domeAngle (s i : EuclideanSpace ℝ (Fin 3)) (uTx : EuclideanSpace ℝ (Fin 3)) := by
  rw [condContactAngle_def, Finset.le_inf_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi' := h i (Finset.mem_univ i)
    rw [ite_eq_left hi, WithTop.coe_le_coe] at hi'
    exact hi'
  · split_ifs with hi
    · exact WithTop.coe_le_coe.2 (h i hi)
    · exact le_top

private lemma finset_inf_le_coe_iff {ι : Type*} (S : Finset ι) (f : ι → WithTop ℝ) (θ : ℝ) :
    S.inf f ≤ (θ : WithTop ℝ) ↔ ∃ i ∈ S, f i ≤ (θ : WithTop ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.inf_insert, min_le_iff, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

/-- Sublevel event `{θ_c ≤ θ}` characterization: there exists a satellite in the receiver's
reliable cap at dome angle at most `θ` from the transmitter. -/
theorem condContactAngle_le_iff (R_Sat : ℝ) (hR : 0 < R_Sat)
    (uTx uRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (θm₂ : ℝ) {N_Sat : ℕ}
    (s : Fin N_Sat → sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Sat) (θ : ℝ) :
    condContactAngle R_Sat hR uTx uRx θm₂ s ≤ (θ : WithTop ℝ) ↔
      ∃ i, s i ∈ closedRelCap R_Sat hR uRx θm₂ ∧
        domeAngle (s i : EuclideanSpace ℝ (Fin 3)) (uTx : EuclideanSpace ℝ (Fin 3)) ≤ θ := by
  rw [condContactAngle_def, finset_inf_le_coe_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, _, hi⟩
    split_ifs at hi with hmem
    · exact ⟨i, hmem, WithTop.coe_le_coe.1 hi⟩
    · exact absurd hi (not_le_of_gt (WithTop.coe_lt_top θ))
  · rintro ⟨i, hmem, hle⟩
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rw [ite_eq_left hmem, WithTop.coe_le_coe]
    exact hle

/-- Unit-sphere pullback of `{θ_c ≤ θ}` as a cap-intersection hitting event. -/
theorem condContactAngle_le_iff_unit (R_Sat : ℝ) (hR : 0 < R_Sat)
    (uTx uRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (θm₂ : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) {N_Sat : ℕ}
    (ω : Fin N_Sat → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    condContactAngle R_Sat hR uTx uRx θm₂
        (fun i ↦ Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hR (ω i)) ≤
        (θ : WithTop ℝ) ↔
      ∃ i, ω i ∈ closedSphericalCap (uTx : EuclideanSpace ℝ (Fin 3)) (Real.cos θ) ∩
        closedSphericalCap (uRx : EuclideanSpace ℝ (Fin 3)) (Real.cos (θm₂ / 2)) := by
  rw [condContactAngle_le_iff]
  refine exists_congr fun i ↦ ?_
  have h1 : Homeomorph.unitSphereRadial E3 hR (ω i) ∈ closedRelCap R_Sat hR uRx θm₂ ↔
      ω i ∈ closedSphericalCap (uRx : E3) (Real.cos (θm₂ / 2)) := by
    rw [closedRelCap_def, mem_preimage, Homeomorph.symm_apply_apply]
  have h2 : domeAngle ((Homeomorph.unitSphereRadial E3 hR (ω i) : sphere (0 : E3) R_Sat) : E3)
      (uTx : E3) ≤ θ ↔ ω i ∈ closedSphericalCap (uTx : E3) (Real.cos θ) := by
    have hd : domeAngle ((Homeomorph.unitSphereRadial E3 hR (ω i) : sphere (0 : E3) R_Sat) : E3)
        (uTx : E3) = domeAngle (ω i : E3) (uTx : E3) := by
      have := domeAngle_unitSphereRadial_symm_left hR
        (Homeomorph.unitSphereRadial E3 hR (ω i)) (uTx : E3)
      rw [Homeomorph.symm_apply_apply] at this
      exact this.symm
    rw [hd, mem_closedSphericalCap, ← cos_domeAngle_unit (ω i) uTx,
      Real.strictAntiOn_cos.le_iff_ge hθ ⟨domeAngle_nonneg _ _, domeAngle_le_pi _ _⟩]
  rw [h1, h2, mem_inter_iff, and_comm]

/-- For `θ ≤ θm₁ / 2`, `{θ_c ≤ θ}` coincides with minimizing `domeAngle` over satellites
lying in BOTH `closedRelCap R_Sat hR uTx θm₁` and `closedRelCap R_Sat hR uRx θm₂` (Section II). -/
theorem condContactAngle_le_iff_both_relCaps (R_Sat : ℝ) (hR : 0 < R_Sat)
    (uTx uRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {θm₁ : ℝ} (θm₂ : ℝ) {θ : ℝ}
    (hθm₁ : θm₁ ∈ Set.Icc 0 (2 * Real.pi)) (hθ1 : θ ≤ θm₁ / 2) {N_Sat : ℕ}
    (s : Fin N_Sat → sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Sat) :
    condContactAngle R_Sat hR uTx uRx θm₂ s ≤ (θ : WithTop ℝ) ↔
      ∃ i, s i ∈ closedRelCap R_Sat hR uTx θm₁ ∩ closedRelCap R_Sat hR uRx θm₂ ∧
        domeAngle (s i : EuclideanSpace ℝ (Fin 3)) (uTx : EuclideanSpace ℝ (Fin 3)) ≤ θ := by
  rw [condContactAngle_le_iff]
  refine exists_congr fun i ↦ ⟨fun ⟨hRx, hle⟩ ↦ ?_, fun ⟨⟨_, hRx⟩, hle⟩ ↦ ⟨hRx, hle⟩⟩
  have hTx : s i ∈ closedRelCap R_Sat hR uTx θm₁ :=
    (mem_closedRelCap_iff hR hθm₁).2 (hle.trans hθ1)
  exact ⟨⟨hTx, hRx⟩, hle⟩

/-- **Domain Lower Bound (Eq. (6))**: `condContactAngle` is strictly greater than any
`θ < max 0 (domeAngle uTx uRx - θm₂ / 2)`. -/
theorem condContactAngle_gt_of_lt_lower (R_Sat : ℝ) (hR : 0 < R_Sat)
    (uTx uRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {θm₂ θ : ℝ}
    (hθm₂ : θm₂ ∈ Set.Icc 0 (2 * Real.pi))
    (hlt : θ < max 0 (domeAngle (uTx : EuclideanSpace ℝ (Fin 3)) (uRx : EuclideanSpace ℝ (Fin 3)) -
      θm₂ / 2))
    {N_Sat : ℕ} (s : Fin N_Sat → sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Sat) :
    (θ : WithTop ℝ) < condContactAngle R_Sat hR uTx uRx θm₂ s := by
  rw [lt_iff_not_ge, condContactAngle_le_iff]
  rintro ⟨i, hRx, hle₁⟩
  have hle₂ := (mem_closedRelCap_iff hR hθm₂).1 hRx
  rw [domeAngle_comm] at hle₁
  have htri : domeAngle (uTx : E3) (uRx : E3) ≤ θ + θm₂ / 2 :=
    (domeAngle_triangle (uTx : E3) (s i : E3) (uRx : E3)).trans (add_le_add hle₁ hle₂)
  rcases lt_max_iff.1 hlt with h0 | hc
  · linarith [domeAngle_nonneg (uTx : E3) (s i : E3)]
  · linarith

/-- **Domain Upper Saturation (Eq. (6))**: once `domeAngle uTx uRx + θm₂ / 2 ≤ θ ≤ π`, every
satellite in `closedRelCap R_Sat hR uRx θm₂` automatically satisfies `domeAngle s uTx ≤ θ`. -/
theorem condContactAngle_le_iff_saturated_of_ge_upper (R_Sat : ℝ) (hR : 0 < R_Sat)
    (uTx uRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {θm₂ θ : ℝ}
    (hθm₂ : θm₂ ∈ Set.Icc 0 (2 * Real.pi)) (hθπ : θ ≤ Real.pi)
    (hge : domeAngle (uTx : EuclideanSpace ℝ (Fin 3)) (uRx : EuclideanSpace ℝ (Fin 3)) +
      θm₂ / 2 ≤ θ)
    {N_Sat : ℕ} (ω : Fin N_Sat → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    condContactAngle R_Sat hR uTx uRx θm₂
        (fun i ↦ Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hR (ω i)) ≤
        (θ : WithTop ℝ) ↔
      ∃ i, ω i ∈ closedSphericalCap (uRx : EuclideanSpace ℝ (Fin 3)) (Real.cos (θm₂ / 2)) := by
  have hθ0 : 0 ≤ θ := by
    linarith [domeAngle_nonneg (uTx : E3) (uRx : E3), hθm₂.1]
  rw [condContactAngle_le_iff_unit R_Sat hR uTx uRx θm₂ ⟨hθ0, hθπ⟩]
  refine exists_congr fun i ↦ ⟨fun h ↦ h.2, fun hRx ↦ ⟨?_, hRx⟩⟩
  have hRx_rel : Homeomorph.unitSphereRadial E3 hR (ω i) ∈ closedRelCap R_Sat hR uRx θm₂ := by
    rwa [closedRelCap_def, mem_preimage, Homeomorph.symm_apply_apply]
  have hdRx := (mem_closedRelCap_iff hR hθm₂).1 hRx_rel
  rw [← domeAngle_unitSphereRadial_symm_left hR, Homeomorph.symm_apply_apply,
    domeAngle_comm] at hdRx
  have hdTx : domeAngle (ω i : E3) (uTx : E3) ≤ θ :=
    (domeAngle_triangle (ω i : E3) (uRx : E3) (uTx : E3)).trans
      (by linarith [domeAngle_comm (ω i : E3) (uRx : E3), domeAngle_comm (uRx : E3) (uTx : E3)])
  rw [mem_closedSphericalCap, ← cos_domeAngle_unit (ω i) uTx]
  exact Real.strictAntiOn_cos.antitoneOn ⟨domeAngle_nonneg _ _, domeAngle_le_pi _ _⟩
    ⟨hθ0, hθπ⟩ hdTx

/-! ### Section 3: Exact Spherical Cap Intersection Area and Exact BPP CDF -/

/-- Exact cut-plane offset angle `β₁` (so `θ_o^{(1)} = α₁ - β₁`) for the lens intersection of two
caps of angular radii `α₁, α₂` separated by central angle `c`. -/
def exactLensBetaOne (α₁ α₂ c : ℝ) : ℝ :=
  Real.arcsin ((Real.cos α₂ - Real.cos α₁ * Real.cos c) /
    √((Real.cos α₁ * Real.sin c) ^ 2 + (Real.cos α₂ - Real.cos α₁ * Real.cos c) ^ 2))

/-- Definitional unfolding of `exactLensBetaOne`. -/
theorem exactLensBetaOne_def (α₁ α₂ c : ℝ) :
    exactLensBetaOne α₁ α₂ c =
      Real.arcsin ((Real.cos α₂ - Real.cos α₁ * Real.cos c) /
        √((Real.cos α₁ * Real.sin c) ^ 2 + (Real.cos α₂ - Real.cos α₁ * Real.cos c) ^ 2)) := by
  rfl

private lemma exactLens_denom_eq (α₁ α₂ c : ℝ) :
    (Real.cos α₁ * Real.sin c) ^ 2 + (Real.cos α₂ - Real.cos α₁ * Real.cos c) ^ 2 =
      Real.cos α₁ ^ 2 + Real.cos α₂ ^ 2 - 2 * Real.cos α₁ * Real.cos α₂ * Real.cos c := by
  linear_combination Real.cos α₁ ^ 2 * Real.sin_sq_add_cos_sq c

private lemma exactLens_sin_cos {α₁ α₂ c : ℝ} (hα₁0 : 0 < α₁) (hα₁π : α₁ < Real.pi / 2)
    (hc0 : 0 < c) (hcπ : c < Real.pi) :
    let r := √((Real.cos α₁ * Real.sin c) ^ 2 + (Real.cos α₂ - Real.cos α₁ * Real.cos c) ^ 2)
    Real.sin (exactLensBetaOne α₁ α₂ c) = (Real.cos α₂ - Real.cos α₁ * Real.cos c) / r ∧
      Real.cos (exactLensBetaOne α₁ α₂ c) = Real.cos α₁ * Real.sin c / r := by
  intro r
  have ha : 0 < Real.cos α₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα₁π⟩
  have hsc : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc0 hcπ
  have hasc : 0 < Real.cos α₁ * Real.sin c := mul_pos ha hsc
  have hr_sq : r ^ 2 = (Real.cos α₁ * Real.sin c) ^ 2 +
      (Real.cos α₂ - Real.cos α₁ * Real.cos c) ^ 2 := Real.sq_sqrt (by positivity)
  have hr_pos : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hle1 : |(Real.cos α₂ - Real.cos α₁ * Real.cos c) / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos, ← sq_le_sq₀ (abs_nonneg _) hr_pos.le,
      sq_abs, hr_sq]
    nlinarith [sq_pos_of_pos hasc]
  obtain ⟨hlo, hhi⟩ := abs_le.1 hle1
  refine ⟨?_, ?_⟩
  · rw [exactLensBetaOne_def, Real.sin_arcsin hlo hhi]
  · rw [exactLensBetaOne_def, Real.cos_arcsin]
    refine eq_of_sq_eq_nonneg (Real.sqrt_nonneg _) (by positivity) ?_
    rw [Real.sq_sqrt (by nlinarith [hle1]), div_pow, div_pow, hr_sq]
    field_simp [hr_pos.ne']; ring

/-- **Eq. (17) Exact Ratio**: the exact cut-plane angles `β₁ = exactLensBetaOne α₁ α₂ c` and
`β₂ = exactLensBetaOne α₂ α₁ c` equalize the cutting chord height
`cos α₁ / cos β₁ = cos α₂ / cos β₂`. -/
theorem exactLens_cos_ratio {α₁ α₂ c : ℝ} (hα₁0 : 0 < α₁) (hα₁π : α₁ < Real.pi / 2)
    (hα₂0 : 0 < α₂) (hα₂π : α₂ < Real.pi / 2) (hc0 : 0 < c) (hcπ : c < Real.pi) :
    Real.cos α₁ / Real.cos (exactLensBetaOne α₁ α₂ c) =
      Real.cos α₂ / Real.cos (exactLensBetaOne α₂ α₁ c) := by
  have ha : 0 < Real.cos α₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα₁π⟩
  have hb : 0 < Real.cos α₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα₂π⟩
  have hsc : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc0 hcπ
  have h1 := (exactLens_sin_cos (α₂ := α₂) hα₁0 hα₁π hc0 hcπ).2
  have h2 := (exactLens_sin_cos (α₂ := α₁) hα₂0 hα₂π hc0 hcπ).2
  have hr_eq : √((Real.cos α₁ * Real.sin c) ^ 2 + (Real.cos α₂ - Real.cos α₁ * Real.cos c) ^ 2) =
      √((Real.cos α₂ * Real.sin c) ^ 2 + (Real.cos α₁ - Real.cos α₂ * Real.cos c) ^ 2) := by
    rw [exactLens_denom_eq, exactLens_denom_eq]
    congr 1; ring
  rw [h1, h2, hr_eq]
  field_simp [ha.ne', hb.ne', hsc.ne']

/-- **Eq. (16) Exact Angle Sum**: the exact cut-plane offset angles sum to the central
separation angle `exactLensBetaOne α₁ α₂ c + exactLensBetaOne α₂ α₁ c = c`. -/
theorem exactLens_beta_add {α₁ α₂ c : ℝ} (hα₁0 : 0 < α₁) (hα₁π : α₁ < Real.pi / 2)
    (hα₂0 : 0 < α₂) (hα₂π : α₂ < Real.pi / 2) (hc0 : 0 < c) (hcπ : c < Real.pi) :
    exactLensBetaOne α₁ α₂ c + exactLensBetaOne α₂ α₁ c = c := by
  have ha : 0 < Real.cos α₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα₁π⟩
  have hb : 0 < Real.cos α₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα₂π⟩
  have hsc : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc0 hcπ
  set r₁ := √((Real.cos α₁ * Real.sin c) ^ 2 + (Real.cos α₂ - Real.cos α₁ * Real.cos c) ^ 2)
  set r₂ := √((Real.cos α₂ * Real.sin c) ^ 2 + (Real.cos α₁ - Real.cos α₂ * Real.cos c) ^ 2)
  have hr12 : r₁ = r₂ := by
    dsimp only [r₁, r₂]
    rw [exactLens_denom_eq, exactLens_denom_eq]
    congr 1; ring
  have hr_sq : r₁ ^ 2 =
      Real.cos α₁ ^ 2 + Real.cos α₂ ^ 2 - 2 * Real.cos α₁ * Real.cos α₂ * Real.cos c := by
    dsimp only [r₁]
    rw [Real.sq_sqrt (by positivity), exactLens_denom_eq]
  have hr_pos : 0 < r₁ := Real.sqrt_pos.2 (by positivity)
  have hD_pos : 0 < Real.cos α₁ ^ 2 + Real.cos α₂ ^ 2 -
      2 * Real.cos α₁ * Real.cos α₂ * Real.cos c := by
    rw [← hr_sq]; positivity
  obtain ⟨hs1, hc1⟩ := exactLens_sin_cos (α₂ := α₂) hα₁0 hα₁π hc0 hcπ
  obtain ⟨hs2, hc2⟩ := exactLens_sin_cos (α₂ := α₁) hα₂0 hα₂π hc0 hcπ
  change Real.sin (exactLensBetaOne α₁ α₂ c) = (Real.cos α₂ - Real.cos α₁ * Real.cos c) / r₁ at hs1
  change Real.cos (exactLensBetaOne α₁ α₂ c) = Real.cos α₁ * Real.sin c / r₁ at hc1
  change Real.sin (exactLensBetaOne α₂ α₁ c) = (Real.cos α₁ - Real.cos α₂ * Real.cos c) / r₂ at hs2
  change Real.cos (exactLensBetaOne α₂ α₁ c) = Real.cos α₂ * Real.sin c / r₂ at hc2
  rw [← hr12] at hs2 hc2
  have hsin_sum : Real.sin (exactLensBetaOne α₁ α₂ c + exactLensBetaOne α₂ α₁ c) =
      Real.sin c := by
    rw [Real.sin_add, hs1, hc1, hs2, hc2]
    have hnum : (Real.cos α₂ - Real.cos α₁ * Real.cos c) * (Real.cos α₂ * Real.sin c) +
        (Real.cos α₁ * Real.sin c) * (Real.cos α₁ - Real.cos α₂ * Real.cos c) =
        Real.sin c * (Real.cos α₁ ^ 2 + Real.cos α₂ ^ 2 -
          2 * Real.cos α₁ * Real.cos α₂ * Real.cos c) := by ring
    calc ((Real.cos α₂ - Real.cos α₁ * Real.cos c) / r₁) * (Real.cos α₂ * Real.sin c / r₁) +
          (Real.cos α₁ * Real.sin c / r₁) * ((Real.cos α₁ - Real.cos α₂ * Real.cos c) / r₁)
        = ((Real.cos α₂ - Real.cos α₁ * Real.cos c) * (Real.cos α₂ * Real.sin c) +
            (Real.cos α₁ * Real.sin c) * (Real.cos α₁ - Real.cos α₂ * Real.cos c)) / r₁ ^ 2 := by
          ring
      _ = Real.sin c * (Real.cos α₁ ^ 2 + Real.cos α₂ ^ 2 -
            2 * Real.cos α₁ * Real.cos α₂ * Real.cos c) /
          (Real.cos α₁ ^ 2 + Real.cos α₂ ^ 2 -
            2 * Real.cos α₁ * Real.cos α₂ * Real.cos c) := by rw [hnum, hr_sq]
      _ = Real.sin c := mul_div_cancel_right₀ _ hD_pos.ne'
  have hcos_sum : Real.cos (exactLensBetaOne α₁ α₂ c + exactLensBetaOne α₂ α₁ c) =
      Real.cos c := by
    rw [Real.cos_add, hs1, hc1, hs2, hc2]
    have hnum : (Real.cos α₁ * Real.sin c) * (Real.cos α₂ * Real.sin c) -
        (Real.cos α₂ - Real.cos α₁ * Real.cos c) * (Real.cos α₁ - Real.cos α₂ * Real.cos c) =
        Real.cos c * (Real.cos α₁ ^ 2 + Real.cos α₂ ^ 2 -
          2 * Real.cos α₁ * Real.cos α₂ * Real.cos c) -
        Real.cos α₁ * Real.cos α₂ * (1 - Real.sin c ^ 2 - Real.cos c ^ 2) := by ring
    have hpyth : 1 - Real.sin c ^ 2 - Real.cos c ^ 2 = 0 := by
      linarith [Real.sin_sq_add_cos_sq c]
    rw [hpyth, mul_zero, sub_zero] at hnum
    calc (Real.cos α₁ * Real.sin c / r₁) * (Real.cos α₂ * Real.sin c / r₁) -
          ((Real.cos α₂ - Real.cos α₁ * Real.cos c) / r₁) *
            ((Real.cos α₁ - Real.cos α₂ * Real.cos c) / r₁)
        = ((Real.cos α₁ * Real.sin c) * (Real.cos α₂ * Real.sin c) -
            (Real.cos α₂ - Real.cos α₁ * Real.cos c) *
              (Real.cos α₁ - Real.cos α₂ * Real.cos c)) / r₁ ^ 2 := by ring
      _ = Real.cos c * (Real.cos α₁ ^ 2 + Real.cos α₂ ^ 2 -
            2 * Real.cos α₁ * Real.cos α₂ * Real.cos c) /
          (Real.cos α₁ ^ 2 + Real.cos α₂ ^ 2 -
            2 * Real.cos α₁ * Real.cos α₂ * Real.cos c) := by rw [hnum, hr_sq]
      _ = Real.cos c := mul_div_cancel_right₀ _ hD_pos.ne'
  set βsum := exactLensBetaOne α₁ α₂ c + exactLensBetaOne α₂ α₁ c
  have hb1 : βsum ∈ Set.Ioo (-Real.pi) Real.pi := by
    have h1 := Real.arcsin_mem_Icc ((Real.cos α₂ - Real.cos α₁ * Real.cos c) / r₁)
    have h2 := Real.arcsin_mem_Icc ((Real.cos α₁ - Real.cos α₂ * Real.cos c) / r₂)
    have hne1 : exactLensBetaOne α₁ α₂ c ≠ -(Real.pi / 2) := fun h ↦ by
      have := congrArg Real.cos h
      rw [hc1, Real.cos_neg, Real.cos_pi_div_two] at this
      exact (div_pos (mul_pos ha hsc) hr_pos).ne' this
    have hne2 : exactLensBetaOne α₁ α₂ c ≠ Real.pi / 2 := fun h ↦ by
      have := congrArg Real.cos h
      rw [hc1, Real.cos_pi_div_two] at this
      exact (div_pos (mul_pos ha hsc) hr_pos).ne' this
    have hne3 : exactLensBetaOne α₂ α₁ c ≠ -(Real.pi / 2) := fun h ↦ by
      have := congrArg Real.cos h
      rw [hc2, Real.cos_neg, Real.cos_pi_div_two] at this
      exact (div_pos (mul_pos hb hsc) hr_pos).ne' this
    have hne4 : exactLensBetaOne α₂ α₁ c ≠ Real.pi / 2 := fun h ↦ by
      have := congrArg Real.cos h
      rw [hc2, Real.cos_pi_div_two] at this
      exact (div_pos (mul_pos hb hsc) hr_pos).ne' this
    change exactLensBetaOne α₁ α₂ c ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) at h1
    change exactLensBetaOne α₂ α₁ c ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) at h2
    refine ⟨?_, ?_⟩
    · have : -(Real.pi / 2) < exactLensBetaOne α₁ α₂ c := lt_of_le_of_ne h1.1 hne1.symm
      have : -(Real.pi / 2) < exactLensBetaOne α₂ α₁ c := lt_of_le_of_ne h2.1 hne3.symm
      dsimp only [βsum]; linarith
    · have : exactLensBetaOne α₁ α₂ c < Real.pi / 2 := lt_of_le_of_ne h1.2 hne2
      have : exactLensBetaOne α₂ α₁ c < Real.pi / 2 := lt_of_le_of_ne h2.2 hne4
      dsimp only [βsum]; linarith
  have hβ_nn : 0 ≤ βsum := by
    by_contra hlt
    push Not at hlt
    have hneg : Real.sin βsum < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt hlt hb1.1
    linarith [hsin_sum, hsc]
  exact Real.injOn_cos ⟨hβ_nn, hb1.2.le⟩ ⟨hc0.le, hcπ.le⟩ hcos_sum

/-- Cut-plane offset angle `β₁` lies strictly in `(-α₁, α₁)` throughout the lens-overlap regime
`|α₁ - α₂| < c < α₁ + α₂`. -/
theorem exactLens_beta_bounds {α₁ α₂ c : ℝ} (hα₁0 : 0 < α₁) (hα₁π : α₁ < Real.pi / 2)
    (hα₂0 : 0 < α₂) (hα₂π : α₂ < Real.pi / 2)
    (hlo : |α₁ - α₂| < c) (hhi : c < α₁ + α₂) :
    -α₁ < exactLensBetaOne α₁ α₂ c ∧ exactLensBetaOne α₁ α₂ c < α₁ := by
  have hc0 : 0 < c := lt_of_le_of_lt (abs_nonneg _) hlo
  have hcπ : c < Real.pi := by linarith
  have ha : 0 < Real.cos α₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα₁π⟩
  have hsc : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc0 hcπ
  set r := √((Real.cos α₁ * Real.sin c) ^ 2 + (Real.cos α₂ - Real.cos α₁ * Real.cos c) ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr_sq : r ^ 2 =
      Real.cos α₁ ^ 2 + Real.cos α₂ ^ 2 - 2 * Real.cos α₁ * Real.cos α₂ * Real.cos c := by
    dsimp only [r]; rw [Real.sq_sqrt (by positivity), exactLens_denom_eq]
  have hcos_gt : Real.cos (α₁ + α₂) < Real.cos c :=
    Real.strictAntiOn_cos ⟨by positivity, hcπ.le⟩ ⟨by positivity, by linarith⟩ hhi
  have hcos_lt : Real.cos c < Real.cos (α₁ - α₂) := by
    rw [← Real.cos_abs (α₁ - α₂)]
    exact Real.strictAntiOn_cos ⟨abs_nonneg _, by
      rw [abs_le]; constructor <;> linarith⟩ ⟨hc0.le, hcπ.le⟩ hlo
  have hprod : (Real.cos c - Real.cos (α₁ - α₂)) * (Real.cos c - Real.cos (α₁ + α₂)) < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.2 hcos_lt) (sub_pos.2 hcos_gt)
  have hquad : Real.cos c ^ 2 - 2 * Real.cos α₁ * Real.cos α₂ * Real.cos c +
      (Real.cos α₁ ^ 2 + Real.cos α₂ ^ 2 - 1) =
      (Real.cos c - Real.cos (α₁ - α₂)) * (Real.cos c - Real.cos (α₁ + α₂)) := by
    rw [Real.cos_sub, Real.cos_add]
    have h1 : Real.sin α₁ ^ 2 = 1 - Real.cos α₁ ^ 2 := by linarith [Real.sin_sq_add_cos_sq α₁]
    have h2 : Real.sin α₂ ^ 2 = 1 - Real.cos α₂ ^ 2 := by linarith [Real.sin_sq_add_cos_sq α₂]
    ring_nf; rw [h1, h2]; ring
  have hr_lt_sin : r ^ 2 < Real.sin c ^ 2 := by
    have : Real.sin c ^ 2 = 1 - Real.cos c ^ 2 := by linarith [Real.sin_sq_add_cos_sq c]
    linarith [hr_sq, hquad, hprod]
  have ha_lt_cos : Real.cos α₁ < Real.cos (exactLensBetaOne α₁ α₂ c) := by
    rw [(exactLens_sin_cos (α₂ := α₂) hα₁0 hα₁π hc0 hcπ).2, lt_div_iff₀ hr_pos]
    have hr_lt : r < Real.sin c :=
      (sq_lt_sq₀ hr_pos.le hsc.le).1 hr_lt_sin
    nlinarith [ha]
  set β₁ := exactLensBetaOne α₁ α₂ c
  have hβ_mem : β₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    Real.arcsin_mem_Icc _
  have habs_lt : |β₁| < α₁ := by
    rw [← Real.cos_abs β₁] at ha_lt_cos
    have hβ_pi : |β₁| ≤ Real.pi := by
      rw [abs_le]
      exact ⟨by linarith [hβ_mem.1, Real.pi_pos], by linarith [hβ_mem.2, Real.pi_pos]⟩
    by_contra hle
    push Not at hle
    have := Real.strictAntiOn_cos.antitoneOn
      ⟨hα₁0.le, by linarith [hα₁π, Real.pi_pos]⟩ ⟨abs_nonneg _, hβ_pi⟩ hle
    linarith [ha_lt_cos]
  exact abs_lt.1 habs_lt

private lemma toSphere_split_by_plane (s : Set (sphere (0 : E3) 1)) (hs : MeasurableSet s)
    {n : E3} (hn : n ≠ 0) :
    ((volume : Measure E3).toSphere s).toReal =
      ((volume : Measure E3).toSphere (s ∩ openHemisphere n)).toReal +
        ((volume : Measure E3).toSphere (s ∩ openHemisphere (-n))).toReal := by
  have hdisj : Disjoint (s ∩ openHemisphere n) (s ∩ openHemisphere (-n)) :=
    ((disjoint_openHemisphere_closedHemisphere_neg n).mono_right
      (openHemisphere_def (-n) ▸ closedHemisphere_def (-n) ▸
        openSphericalCap_subset_closedSphericalCap (-n) 0)).mono
      inter_subset_right inter_subset_right
  have hdiff : s \ (s ∩ openHemisphere n ∪ s ∩ openHemisphere (-n)) ⊆
      {x : sphere (0 : E3) 1 | ⟪(x : E3), n⟫ = 0} := fun x ⟨hxs, hnot⟩ ↦ by
    simp only [mem_union, mem_inter_iff, mem_openHemisphere, inner_neg_right,
      not_or, not_and, neg_pos] at hnot
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hnot.2 hxs hlt
    · exact hnot.1 hxs hgt
  have hsub : s ∩ openHemisphere n ∪ s ∩ openHemisphere (-n) ⊆ s :=
    union_subset inter_subset_left inter_subset_left
  have hnull : (volume : Measure E3).toSphere
      (s \ (s ∩ openHemisphere n ∪ s ∩ openHemisphere (-n))) = 0 :=
    measure_mono_null hdiff (toSphere_volume_greatCircle_eq_zero hn)
  have hmeas_eq : (volume : Measure E3).toSphere s =
      (volume : Measure E3).toSphere (s ∩ openHemisphere n ∪ s ∩ openHemisphere (-n)) := by
    refine le_antisymm ?_ (measure_mono hsub)
    calc (volume : Measure E3).toSphere s
        = (volume : Measure E3).toSphere
            ((s ∩ openHemisphere n ∪ s ∩ openHemisphere (-n)) ∪
              (s \ (s ∩ openHemisphere n ∪ s ∩ openHemisphere (-n)))) := by
          rw [union_sdiff_cancel hsub]
      _ ≤ _ := measure_union_le _ _
      _ = _ := by rw [hnull, add_zero]
  rw [hmeas_eq, measure_union hdisj (hs.inter (isOpen_openHemisphere (-n)).measurableSet),
    ENNReal.toReal_add
      ((measure_mono (subset_univ _)).trans_lt
        (toSphere_volume_univ_fin3 ▸ ENNReal.ofReal_lt_top)).ne
      ((measure_mono (subset_univ _)).trans_lt
        (toSphere_volume_univ_fin3 ▸ ENNReal.ofReal_lt_top)).ne]

private lemma toSphere_cap_inter_half_lens {u₁ u₂ : sphere (0 : E3) 1} {α₁ α₂ : ℝ}
    (hα₁0 : 0 < α₁) (hα₁π : α₁ < Real.pi / 2)
    (hα₂0 : 0 < α₂) (hα₂π : α₂ < Real.pi / 2)
    (hlo : |α₁ - α₂| < domeAngle (u₁ : E3) (u₂ : E3))
    (hhi : domeAngle (u₁ : E3) (u₂ : E3) < α₁ + α₂) :
    let a := Real.cos α₁
    let b := Real.cos α₂
    let n : E3 := a • (u₂ : E3) - b • (u₁ : E3)
    let c := domeAngle (u₁ : E3) (u₂ : E3)
    (volume : Measure E3).toSphere
        ((closedSphericalCap (u₁ : E3) a ∩ closedSphericalCap (u₂ : E3) b) ∩ openHemisphere n) =
      ENNReal.ofReal (exactCutCapArea 1 (2 * α₁) (α₁ - exactLensBetaOne α₁ α₂ c)) := by
  intro a b n c
  have hc0 : 0 < c := lt_of_le_of_lt (abs_nonneg _) hlo
  have hcπ : c < Real.pi := by linarith
  have ha : 0 < a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα₁π⟩
  have hb : 0 < b := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα₂π⟩
  have hsc : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc0 hcπ
  have hcos_c : ⟪(u₁ : E3), (u₂ : E3)⟫ = Real.cos c := (cos_domeAngle_unit u₁ u₂).symm
  let w : E3 := (u₂ : E3) - Real.cos c • (u₁ : E3)
  have hw_orth : ⟪(u₁ : E3), w⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere u₁, one_pow, mul_one, hcos_c, sub_self]
  have hw_norm : ‖w‖ = Real.sin c := by
    refine eq_of_sq_eq_nonneg (norm_nonneg _) hsc.le ?_
    rw [← real_inner_self_eq_norm_sq]
    have h1 : ⟪(u₁ : E3), (u₁ : E3)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u₁, one_pow]
    have h2 : ⟪(u₂ : E3), (u₂ : E3)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u₂, one_pow]
    have h21 : ⟪(u₂ : E3), (u₁ : E3)⟫ = Real.cos c := by rw [real_inner_comm, hcos_c]
    simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      h1, h2, hcos_c, h21]
    linear_combination -Real.sin_sq_add_cos_sq c
  let v₁ : E3 := (Real.sin c)⁻¹ • w
  have hv₁_norm : ‖v₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hsc.le), hw_norm, inv_mul_cancel₀ hsc.ne']
  have huv₁ : ⟪(u₁ : E3), v₁⟫ = 0 := by
    rw [real_inner_smul_right, hw_orth, mul_zero]
  have hu₂_decomp : (u₂ : E3) = Real.cos c • (u₁ : E3) + Real.sin c • v₁ := by
    dsimp only [v₁]
    rw [smul_inv_smul₀ hsc.ne']
    dsimp only [w]
    exact (add_sub_cancel _ _).symm
  let r : ℝ := √((a * Real.sin c) ^ 2 + (b - a * Real.cos c) ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.2 (by positivity)
  set β₁ := exactLensBetaOne α₁ α₂ c
  obtain ⟨hsβ₁, hcβ₁⟩ := exactLens_sin_cos (α₂ := α₂) hα₁0 hα₁π hc0 hcπ
  change Real.sin β₁ = (b - a * Real.cos c) / r at hsβ₁
  change Real.cos β₁ = a * Real.sin c / r at hcβ₁
  let m : E3 := Real.cos (2 * α₁ / 2 - (α₁ - β₁)) • v₁ -
    Real.sin (2 * α₁ / 2 - (α₁ - β₁)) • (u₁ : E3)
  have hm_eq : m = Real.cos β₁ • v₁ - Real.sin β₁ • (u₁ : E3) := by
    have : 2 * α₁ / 2 - (α₁ - β₁) = β₁ := by ring
    dsimp only [m]; rw [this]
  have hn_eq : n = r • m := by
    rw [hm_eq, hsβ₁, hcβ₁]
    dsimp only [n]
    rw [hu₂_decomp]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hr_pos.ne']; ring
  have hinter_eq :
      (closedSphericalCap (u₁ : E3) a ∩ closedSphericalCap (u₂ : E3) b) ∩ openHemisphere n =
        closedSphericalCap (u₁ : E3) a ∩ openHemisphere m := by
    ext x
    simp only [mem_inter_iff, mem_closedSphericalCap, mem_openHemisphere, hn_eq,
      real_inner_smul_right, mul_pos_iff_of_pos_left hr_pos]
    refine ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, ?_⟩, h3⟩⟩
    have hn_pos : 0 < ⟪(x : E3), n⟫ := by
      rw [hn_eq, real_inner_smul_right]
      exact mul_pos hr_pos h3
    dsimp only [n] at hn_pos
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, sub_pos] at hn_pos
    have hab : b * a ≤ b * ⟪(x : E3), (u₁ : E3)⟫ := mul_le_mul_of_nonneg_left h1 hb.le
    nlinarith [ha]
  have hcut_diff :
      cutSphericalCap (u₁ : E3) v₁ (2 * α₁) (α₁ - β₁) \
          (closedSphericalCap (u₁ : E3) a ∩ openHemisphere m) ⊆
        {x : sphere (0 : E3) 1 | ⟪(x : E3), m⟫ = 0} := by
    intro x ⟨hcut, hnot⟩
    rw [cutSphericalCap_def, show 2 * α₁ / 2 - (α₁ - β₁) = β₁ by ring, ← hm_eq,
      show 2 * α₁ / 2 = α₁ by ring, mem_inter_iff, mem_closedSphericalCap,
      mem_closedHemisphere] at hcut
    rw [mem_inter_iff, mem_closedSphericalCap, mem_openHemisphere, not_and, not_lt] at hnot
    exact le_antisymm (hnot hcut.1) hcut.2
  have hsub_cut :
      closedSphericalCap (u₁ : E3) a ∩ openHemisphere m ⊆
        cutSphericalCap (u₁ : E3) v₁ (2 * α₁) (α₁ - β₁) := by
    intro x ⟨h1, h2⟩
    rw [cutSphericalCap_def, show 2 * α₁ / 2 - (α₁ - β₁) = β₁ by ring, ← hm_eq,
      show 2 * α₁ / 2 = α₁ by ring, mem_inter_iff, mem_closedSphericalCap, mem_closedHemisphere]
    exact ⟨mem_closedSphericalCap.1 h1, (mem_openHemisphere.1 h2).le⟩
  have hm_ne : m ≠ 0 := by
    intro hm0
    have := congrArg (fun z : E3 ↦ r • z) hm0
    rw [smul_zero, ← hn_eq] at this
    have hn_dot : ⟪n, v₁⟫ = 0 := by rw [this, inner_zero_left]
    simp only [n, hu₂_decomp, smul_add, inner_sub_left, inner_add_left, real_inner_smul_left,
      huv₁, real_inner_self_eq_norm_sq, hv₁_norm] at hn_dot
    nlinarith [ha, hsc]
  have hvol_eq : (volume : Measure E3).toSphere
      (cutSphericalCap (u₁ : E3) v₁ (2 * α₁) (α₁ - β₁)) =
      (volume : Measure E3).toSphere (closedSphericalCap (u₁ : E3) a ∩ openHemisphere m) := by
    refine le_antisymm ?_ (measure_mono hsub_cut)
    calc (volume : Measure E3).toSphere (cutSphericalCap (u₁ : E3) v₁ (2 * α₁) (α₁ - β₁))
        = (volume : Measure E3).toSphere
            ((closedSphericalCap (u₁ : E3) a ∩ openHemisphere m) ∪
              (cutSphericalCap (u₁ : E3) v₁ (2 * α₁) (α₁ - β₁) \
                (closedSphericalCap (u₁ : E3) a ∩ openHemisphere m))) := by
          rw [union_sdiff_cancel hsub_cut]
      _ ≤ _ := measure_union_le _ _
      _ = _ := by
          rw [measure_mono_null hcut_diff (toSphere_volume_greatCircle_eq_zero hm_ne), add_zero]
  obtain ⟨hβ_lo, hβ_hi⟩ := exactLens_beta_bounds hα₁0 hα₁π hα₂0 hα₂π hlo hhi
  rw [hinter_eq, ← hvol_eq]
  exact toSphere_volume_cutSphericalCap (norm_eq_of_mem_sphere u₁) hv₁_norm huv₁
    (by linarith) (by linarith) (by linarith) (by linarith)

/-- **Exact Spherical Cap Intersection Area** in the lens-overlap regime
`|α₁ - α₂| < domeAngle u₁ u₂ < α₁ + α₂`: the overlap splits along `cos α₁ • u₂ - cos α₂ • u₁`
into two cut spherical caps whose areas are given by `exactCutCapArea`. -/
theorem toSphere_inter_closedSphericalCap_lens
    {u₁ u₂ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {α₁ α₂ : ℝ}
    (hα₁0 : 0 < α₁) (hα₁π : α₁ < Real.pi / 2)
    (hα₂0 : 0 < α₂) (hα₂π : α₂ < Real.pi / 2)
    (hlo : |α₁ - α₂| < domeAngle (u₁ : EuclideanSpace ℝ (Fin 3)) (u₂ : EuclideanSpace ℝ (Fin 3)))
    (hhi : domeAngle (u₁ : EuclideanSpace ℝ (Fin 3)) (u₂ : EuclideanSpace ℝ (Fin 3)) < α₁ + α₂) :
    let c := domeAngle (u₁ : EuclideanSpace ℝ (Fin 3)) (u₂ : EuclideanSpace ℝ (Fin 3))
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        (closedSphericalCap (u₁ : EuclideanSpace ℝ (Fin 3)) (Real.cos α₁) ∩
          closedSphericalCap (u₂ : EuclideanSpace ℝ (Fin 3)) (Real.cos α₂)) =
      ENNReal.ofReal
        (exactCutCapArea 1 (2 * α₁) (α₁ - exactLensBetaOne α₁ α₂ c) +
          exactCutCapArea 1 (2 * α₂) (α₂ - exactLensBetaOne α₂ α₁ c)) := by
  intro c
  set S := closedSphericalCap (u₁ : E3) (Real.cos α₁) ∩
    closedSphericalCap (u₂ : E3) (Real.cos α₂)
  let n : E3 := Real.cos α₁ • (u₂ : E3) - Real.cos α₂ • (u₁ : E3)
  have hc0 : 0 < c := lt_of_le_of_lt (abs_nonneg _) hlo
  have hcπ : c < Real.pi := by linarith
  have ha : 0 < Real.cos α₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα₁π⟩
  have hsc : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc0 hcπ
  have hn_ne : n ≠ 0 := by
    intro hn0
    have hinner : ⟪n, (u₂ : E3) - Real.cos c • (u₁ : E3)⟫ = 0 := by rw [hn0, inner_zero_left]
    have h1 : ⟪(u₁ : E3), (u₁ : E3)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u₁, one_pow]
    have h2 : ⟪(u₂ : E3), (u₂ : E3)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u₂, one_pow]
    have h12 : ⟪(u₁ : E3), (u₂ : E3)⟫ = Real.cos c := (cos_domeAngle_unit u₁ u₂).symm
    have h21 : ⟪(u₂ : E3), (u₁ : E3)⟫ = Real.cos c := by rw [real_inner_comm, h12]
    dsimp only [n] at hinner
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      h1, h2, h12, h21] at hinner
    have : Real.cos α₁ * Real.sin c ^ 2 = 0 := by
      linear_combination hinner + Real.cos α₁ * Real.sin_sq_add_cos_sq c
    nlinarith [sq_pos_of_pos hsc]
  have hsplit := toSphere_split_by_plane S
    ((isClosed_closedSphericalCap _ _).inter (isClosed_closedSphericalCap _ _)).measurableSet hn_ne
  have hleft := toSphere_cap_inter_half_lens hα₁0 hα₁π hα₂0 hα₂π hlo hhi
  have hlo' : |α₂ - α₁| < domeAngle (u₂ : E3) (u₁ : E3) := by
    rwa [abs_sub_comm, domeAngle_comm]
  have hhi' : domeAngle (u₂ : E3) (u₁ : E3) < α₂ + α₁ := by
    rw [domeAngle_comm, add_comm]; exact hhi
  have hright_raw := toSphere_cap_inter_half_lens hα₂0 hα₂π hα₁0 hα₁π hlo' hhi'
  dsimp only at hleft hright_raw
  have hneg_n : Real.cos α₂ • (u₁ : E3) - Real.cos α₁ • (u₂ : E3) = -n := by
    dsimp only [n]; abel
  have hcomm_set :
      (closedSphericalCap (u₂ : E3) (Real.cos α₂) ∩
          closedSphericalCap (u₁ : E3) (Real.cos α₁)) ∩ openHemisphere (-n) =
        S ∩ openHemisphere (-n) := by
    rw [inter_comm (closedSphericalCap (u₂ : E3) _)]
  rw [hneg_n, hcomm_set, show domeAngle (u₂ : E3) (u₁ : E3) = c from domeAngle_comm _ _]
    at hright_raw
  obtain ⟨hβ₁_lo, hβ₁_hi⟩ := exactLens_beta_bounds hα₁0 hα₁π hα₂0 hα₂π hlo hhi
  obtain ⟨hβ₂_lo, hβ₂_hi⟩ := exactLens_beta_bounds hα₂0 hα₂π hα₁0 hα₁π hlo' hhi'
  rw [domeAngle_comm] at hβ₂_lo hβ₂_hi
  have hnn1 : 0 ≤ exactCutCapArea 1 (2 * α₁) (α₁ - exactLensBetaOne α₁ α₂ c) :=
    exactCutCapArea_nonneg 1 (by linarith) (by linarith) (by linarith) (by linarith)
  have hnn2 : 0 ≤ exactCutCapArea 1 (2 * α₂) (α₂ - exactLensBetaOne α₂ α₁ c) :=
    exactCutCapArea_nonneg 1 (by linarith) (by linarith) (by linarith) (by linarith)
  rw [hleft, hright_raw, ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2] at hsplit
  rw [← ENNReal.ofReal_toReal
    ((measure_mono (subset_univ S)).trans_lt
      (toSphere_volume_univ_fin3 ▸ ENNReal.ofReal_lt_top)).ne, hsplit]

/-- Exact piecewise surface area `|𝒜_o|` on the satellite sphere of radius `R_Sat` for two caps
of angular radii `α₁, α₂` separated by central angle `c`. -/
def exactCapInterArea (R_Sat α₁ α₂ c : ℝ) : ℝ :=
  if α₁ + α₂ ≤ c then 0
  else if c + α₂ ≤ α₁ then 2 * Real.pi * R_Sat ^ 2 * (1 - Real.cos α₂)
  else if c + α₁ ≤ α₂ then 2 * Real.pi * R_Sat ^ 2 * (1 - Real.cos α₁)
  else
    exactCutCapArea R_Sat (2 * α₁) (α₁ - exactLensBetaOne α₁ α₂ c) +
      exactCutCapArea R_Sat (2 * α₂) (α₂ - exactLensBetaOne α₂ α₁ c)

/-- Definitional unfolding of `exactCapInterArea`. -/
theorem exactCapInterArea_def (R_Sat α₁ α₂ c : ℝ) :
    exactCapInterArea R_Sat α₁ α₂ c =
      if α₁ + α₂ ≤ c then 0
      else if c + α₂ ≤ α₁ then 2 * Real.pi * R_Sat ^ 2 * (1 - Real.cos α₂)
      else if c + α₁ ≤ α₂ then 2 * Real.pi * R_Sat ^ 2 * (1 - Real.cos α₁)
      else
        exactCutCapArea R_Sat (2 * α₁) (α₁ - exactLensBetaOne α₁ α₂ c) +
          exactCutCapArea R_Sat (2 * α₂) (α₂ - exactLensBetaOne α₂ α₁ c) := by
  rfl

/-- **Exact Conditional Contact Angle CDF** under the homogeneous BPP of `N_Sat` satellites on
the sphere of radius `R_Sat`. -/
def exactCondContactAngleCDF (N_Sat : ℕ) (R_Sat d R_Earth θm₂ θ : ℝ) : ℝ :=
  1 - (1 - exactCapInterArea R_Sat θ (θm₂ / 2) (2 * Real.arcsin (d / (2 * R_Earth))) /
    (4 * Real.pi * R_Sat ^ 2)) ^ N_Sat

/-- Definitional unfolding of `exactCondContactAngleCDF`. -/
theorem exactCondContactAngleCDF_def (N_Sat : ℕ) (R_Sat d R_Earth θm₂ θ : ℝ) :
    exactCondContactAngleCDF N_Sat R_Sat d R_Earth θm₂ θ =
      1 - (1 - exactCapInterArea R_Sat θ (θm₂ / 2) (2 * Real.arcsin (d / (2 * R_Earth))) /
        (4 * Real.pi * R_Sat ^ 2)) ^ N_Sat := by
  rfl

private lemma uniformSphereMeasure_real_eq_toSphere_div (A : Set (sphere (0 : E3) 1)) :
    (TauCeti.Probability.uniformSphereMeasure E3).real A =
      ((volume : Measure E3).toSphere A).toReal / (4 * Real.pi) := by
  rw [Measure.real_def, TauCeti.Probability.uniformSphereMeasure_def, _root_.smul_apply,
    smul_eq_mul, toSphere_volume_univ_fin3, ENNReal.toReal_mul,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp

private lemma uniformSphereMeasure_real_closedCap (u : sphere (0 : E3) 1) {α : ℝ}
    (hα : α ∈ Set.Icc 0 Real.pi) :
    (TauCeti.Probability.uniformSphereMeasure E3).real
        (closedSphericalCap (u : E3) (Real.cos α)) =
      (1 - Real.cos α) / 2 := by
  rw [uniformSphereMeasure_real_closedSphericalCap (by omega) u hα,
    sphereZonalNormConst_three, show (3 - 2 : ℕ) = 1 by rfl]
  simp only [pow_one, integral_sin, cos_zero]
  ring

/-- **All-Cases Exact Spherical Cap Intersection Measure**: for any `u₁, u₂ ∈ S²`, angular radii
`α₁ ∈ [0, π / 2)` and `α₂ ∈ (0, π / 2)`, and `R_Sat > 0`, the uniform sphere probability of
`closedSphericalCap u₁ (cos α₁) ∩ closedSphericalCap u₂ (cos α₂)` equals
`exactCapInterArea R_Sat α₁ α₂ (domeAngle u₁ u₂) / (4 * π * R_Sat ^ 2)` across all disjoint,
nested-cap, boundary, and proper-lens regimes. -/
theorem uniformSphereMeasure_real_capInter_eq_exact
    (u₁ u₂ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {α₁ α₂ : ℝ} (hα₁0 : 0 ≤ α₁) (hα₁π : α₁ < Real.pi / 2)
    (hα₂0 : 0 < α₂) (hα₂π : α₂ < Real.pi / 2)
    (R_Sat : ℝ) (hRS : 0 < R_Sat) :
    let c := domeAngle (u₁ : EuclideanSpace ℝ (Fin 3)) (u₂ : EuclideanSpace ℝ (Fin 3))
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real
        (closedSphericalCap (u₁ : EuclideanSpace ℝ (Fin 3)) (Real.cos α₁) ∩
          closedSphericalCap (u₂ : EuclideanSpace ℝ (Fin 3)) (Real.cos α₂)) =
      exactCapInterArea R_Sat α₁ α₂ c / (4 * Real.pi * R_Sat ^ 2) := by
  intro c
  rcases hα₁0.eq_or_lt with rfl | hα₁_pos
  · have hle : (TauCeti.Probability.uniformSphereMeasure E3).real
        (closedSphericalCap (u₁ : E3) (Real.cos 0) ∩
          closedSphericalCap (u₂ : E3) (Real.cos α₂)) ≤
        (TauCeti.Probability.uniformSphereMeasure E3).real
          (closedSphericalCap (u₁ : E3) (Real.cos 0)) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono inter_subset_left)
    have hcap0 : (TauCeti.Probability.uniformSphereMeasure E3).real
        (closedSphericalCap (u₁ : E3) (Real.cos 0)) = 0 := by
      rw [uniformSphereMeasure_real_closedCap u₁ ⟨le_rfl, Real.pi_pos.le⟩, Real.cos_zero]
      ring
    rw [hcap0] at hle
    have hlhs : (TauCeti.Probability.uniformSphereMeasure E3).real
        (closedSphericalCap (u₁ : E3) (Real.cos 0) ∩
          closedSphericalCap (u₂ : E3) (Real.cos α₂)) = 0 :=
      le_antisymm hle (by rw [Measure.real_def]; exact ENNReal.toReal_nonneg)
    have hrhs : exactCapInterArea R_Sat 0 α₂ c = 0 := by
      rw [exactCapInterArea_def]
      by_cases h1 : 0 + α₂ ≤ c
      · rw [ite_eq_left h1]
      · rw [ite_eq_right h1, ite_eq_right (by linarith [domeAngle_nonneg (u₁ : E3) (u₂ : E3)]),
          ite_eq_left (by linarith), Real.cos_zero]
        ring
    rw [hlhs, hrhs, zero_div]
  have hα₁_Icc : α₁ ∈ Set.Icc 0 Real.pi := ⟨hα₁_pos.le, by linarith [Real.pi_pos]⟩
  have hα₂_Icc : α₂ ∈ Set.Icc 0 Real.pi := ⟨hα₂0.le, by linarith [Real.pi_pos]⟩
  by_cases hdisj : α₁ + α₂ ≤ c
  · have hsub : closedSphericalCap (u₁ : E3) (Real.cos α₁) ∩
        closedSphericalCap (u₂ : E3) (Real.cos α₂) ⊆
        {x : sphere (0 : E3) 1 | ⟪(x : E3), (u₁ : E3)⟫ = Real.cos α₁} := by
      intro x ⟨hx₁, hx₂⟩
      have hd₁ : domeAngle (x : E3) (u₁ : E3) ≤ α₁ := by
        rw [← Real.strictAntiOn_cos.le_iff_ge hα₁_Icc ⟨domeAngle_nonneg _ _, domeAngle_le_pi _ _⟩,
          cos_domeAngle_unit x u₁]
        exact mem_closedSphericalCap.1 hx₁
      have hd₂ : domeAngle (x : E3) (u₂ : E3) ≤ α₂ := by
        rw [← Real.strictAntiOn_cos.le_iff_ge hα₂_Icc ⟨domeAngle_nonneg _ _, domeAngle_le_pi _ _⟩,
          cos_domeAngle_unit x u₂]
        exact mem_closedSphericalCap.1 hx₂
      rw [domeAngle_comm] at hd₁
      have htri0 := domeAngle_triangle (u₁ : E3) (x : E3) (u₂ : E3)
      have hd₁_eq : domeAngle (u₁ : E3) (x : E3) = α₁ := by
        dsimp only [c] at hdisj
        linarith
      rw [domeAngle_comm] at hd₁_eq
      rw [mem_ofPred_eq, ← cos_domeAngle_unit x u₁, hd₁_eq]
    have hzero : TauCeti.Probability.uniformSphereMeasure E3
        (closedSphericalCap (u₁ : E3) (Real.cos α₁) ∩
          closedSphericalCap (u₂ : E3) (Real.cos α₂)) = 0 := by
      refine measure_mono_null hsub (le_antisymm ?_ bot_le)
      have hbnd : {x : sphere (0 : E3) 1 | ⟪(x : E3), (u₁ : E3)⟫ = Real.cos α₁} ⊆
          closedSphericalCap (u₁ : E3) (Real.cos α₁) \
            openSphericalCap (u₁ : E3) (Real.cos α₁) := fun x hx ↦
        ⟨mem_closedSphericalCap.2 (le_of_eq hx.symm),
          mem_openSphericalCap.not.2 (not_lt_of_ge (le_of_eq hx))⟩
      by_contra hpos
      push Not at hpos
      have hreal_pos : 0 < (TauCeti.Probability.uniformSphereMeasure E3).real
          {x : sphere (0 : E3) 1 | ⟪(x : E3), (u₁ : E3)⟫ = Real.cos α₁} :=
        ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
      have hcl := uniformSphereMeasure_real_closedCap u₁ hα₁_Icc
      have hop : (TauCeti.Probability.uniformSphereMeasure E3).real
          (openSphericalCap (u₁ : E3) (Real.cos α₁)) = (1 - Real.cos α₁) / 2 := by
        have hsub_cap : openSphericalCap (u₁ : E3) (Real.cos α₁) ⊆
            closedSphericalCap (u₁ : E3) (Real.cos α₁) :=
          openSphericalCap_subset_closedSphericalCap _ _
        refine le_antisymm ?_ ?_
        · rw [← hcl]
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_cap)
        · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          obtain ⟨δ, hδ0, hδ_lt⟩ : ∃ δ > 0, δ < α₁ ∧
              (1 - Real.cos α₁) / 2 - (1 - Real.cos (α₁ - δ)) / 2 ≤ ε := by
            obtain ⟨n, hn⟩ := exists_nat_gt (max (2 / α₁) (1 / ε))
            have hn_pos : (0 : ℝ) < n := lt_of_le_of_lt (le_max_of_le_left (by positivity)) hn
            refine ⟨1 / (n : ℝ), one_div_pos.2 hn_pos, ?_, ?_⟩
            · have := (div_lt_iff₀ hα₁_pos).1 (lt_of_le_of_lt (le_max_left _ _) hn)
              rw [div_lt_iff₀ hn_pos]; linarith
            · have hlip := abs_cos_sub_cos_le α₁ (α₁ - 1 / (n : ℝ))
              rw [sub_sub_cancel, abs_of_pos (one_div_pos.2 hn_pos), abs_sub_comm] at hlip
              have h1 : Real.cos (α₁ - 1 / (n : ℝ)) - Real.cos α₁ ≤ 1 / (n : ℝ) :=
                (le_abs_self _).trans hlip
              have h2 : 1 / (n : ℝ) < ε := by
                have := (div_lt_iff₀ hε).1 (lt_of_le_of_lt (le_max_right _ _) hn)
                rw [div_lt_iff₀ hn_pos]; linarith
              linarith
          have hsub2 : closedSphericalCap (u₁ : E3) (Real.cos (α₁ - δ)) ⊆
              openSphericalCap (u₁ : E3) (Real.cos α₁) :=
            closedSphericalCap_subset_openSphericalCap_of_lt _
              (Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ hα₁_Icc (by linarith))
          have hm2 := ENNReal.toReal_mono
            (measure_ne_top (TauCeti.Probability.uniformSphereMeasure E3) _) (measure_mono hsub2)
          rw [← Measure.real_def, ← Measure.real_def,
            uniformSphereMeasure_real_closedCap u₁ ⟨by linarith, by linarith⟩] at hm2
          linarith
      have hdiff_real :
          (TauCeti.Probability.uniformSphereMeasure E3).real
            (closedSphericalCap (u₁ : E3) (Real.cos α₁) \
              openSphericalCap (u₁ : E3) (Real.cos α₁)) =
            (TauCeti.Probability.uniformSphereMeasure E3).real
              (closedSphericalCap (u₁ : E3) (Real.cos α₁)) -
            (TauCeti.Probability.uniformSphereMeasure E3).real
              (openSphericalCap (u₁ : E3) (Real.cos α₁)) := by
        rw [Measure.real_def, Measure.real_def, Measure.real_def,
          measure_sdiff (openSphericalCap_subset_closedSphericalCap _ _)
            (isOpen_openSphericalCap _ _).nullMeasurableSet (measure_ne_top _ _),
          ENNReal.toReal_sub_of_le
            (measure_mono (openSphericalCap_subset_closedSphericalCap _ _))
            (measure_ne_top _ _)]
      have hm_mono := ENNReal.toReal_mono
        (measure_ne_top (TauCeti.Probability.uniformSphereMeasure E3) _) (measure_mono hbnd)
      rw [← Measure.real_def, ← Measure.real_def] at hm_mono
      linarith
    rw [Measure.real_def, hzero, ENNReal.toReal_zero, exactCapInterArea_def, ite_eq_left hdisj,
      zero_div]
  push Not at hdisj
  by_cases hsub1 : c + α₂ ≤ α₁
  · have hinter : closedSphericalCap (u₁ : E3) (Real.cos α₁) ∩
        closedSphericalCap (u₂ : E3) (Real.cos α₂) =
        closedSphericalCap (u₂ : E3) (Real.cos α₂) := by
      refine inter_eq_right.2 fun x hx₂ ↦ ?_
      have hd₂ : domeAngle (x : E3) (u₂ : E3) ≤ α₂ := by
        rw [← Real.strictAntiOn_cos.le_iff_ge hα₂_Icc ⟨domeAngle_nonneg _ _, domeAngle_le_pi _ _⟩,
          cos_domeAngle_unit x u₂]
        exact mem_closedSphericalCap.1 hx₂
      have hc_comm : domeAngle (u₂ : E3) (u₁ : E3) = c := domeAngle_comm _ _
      have hd₁ : domeAngle (x : E3) (u₁ : E3) ≤ α₁ :=
        (domeAngle_triangle (x : E3) (u₂ : E3) (u₁ : E3)).trans (by linarith)
      rw [mem_closedSphericalCap, ← cos_domeAngle_unit x u₁]
      exact Real.strictAntiOn_cos.antitoneOn ⟨domeAngle_nonneg _ _, domeAngle_le_pi _ _⟩
        hα₁_Icc hd₁
    rw [hinter, uniformSphereMeasure_real_closedCap u₂ hα₂_Icc, exactCapInterArea_def,
      ite_eq_right (not_le_of_gt hdisj), ite_eq_left hsub1]
    have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hRS.ne']; ring
  push Not at hsub1
  by_cases hsub2 : c + α₁ ≤ α₂
  · have hinter : closedSphericalCap (u₁ : E3) (Real.cos α₁) ∩
        closedSphericalCap (u₂ : E3) (Real.cos α₂) =
        closedSphericalCap (u₁ : E3) (Real.cos α₁) := by
      refine inter_eq_left.2 fun x hx₁ ↦ ?_
      have hd₁ : domeAngle (x : E3) (u₁ : E3) ≤ α₁ := by
        rw [← Real.strictAntiOn_cos.le_iff_ge hα₁_Icc ⟨domeAngle_nonneg _ _, domeAngle_le_pi _ _⟩,
          cos_domeAngle_unit x u₁]
        exact mem_closedSphericalCap.1 hx₁
      have hd₂ : domeAngle (x : E3) (u₂ : E3) ≤ α₂ :=
        (domeAngle_triangle (x : E3) (u₁ : E3) (u₂ : E3)).trans (by linarith)
      rw [mem_closedSphericalCap, ← cos_domeAngle_unit x u₂]
      exact Real.strictAntiOn_cos.antitoneOn ⟨domeAngle_nonneg _ _, domeAngle_le_pi _ _⟩
        hα₂_Icc hd₂
    rw [hinter, uniformSphereMeasure_real_closedCap u₁ hα₁_Icc, exactCapInterArea_def,
      ite_eq_right (not_le_of_gt hdisj), ite_eq_right (not_le_of_gt hsub1), ite_eq_left hsub2]
    have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hRS.ne']; ring
  push Not at hsub2
  have hlo_abs : |α₁ - α₂| < c := abs_lt.2 ⟨by linarith, by linarith⟩
  have hvol := toSphere_inter_closedSphericalCap_lens (u₁ := u₁) (u₂ := u₂)
    hα₁_pos hα₁π hα₂0 hα₂π hlo_abs hdisj
  obtain ⟨hβ₁_lo, hβ₁_hi⟩ := exactLens_beta_bounds hα₁_pos hα₁π hα₂0 hα₂π hlo_abs hdisj
  obtain ⟨hβ₂_lo, hβ₂_hi⟩ := exactLens_beta_bounds hα₂0 hα₂π hα₁_pos hα₁π
    (by rwa [abs_sub_comm]) (by linarith)
  have hnn1 : 0 ≤ exactCutCapArea 1 (2 * α₁) (α₁ - exactLensBetaOne α₁ α₂ c) :=
    exactCutCapArea_nonneg 1 (by linarith) (by linarith) (by linarith) (by linarith)
  have hnn2 : 0 ≤ exactCutCapArea 1 (2 * α₂) (α₂ - exactLensBetaOne α₂ α₁ c) :=
    exactCutCapArea_nonneg 1 (by linarith) (by linarith) (by linarith) (by linarith)
  rw [uniformSphereMeasure_real_eq_toSphere_div, hvol,
    ENNReal.toReal_ofReal (add_nonneg hnn1 hnn2), exactCapInterArea_def,
    ite_eq_right (not_le_of_gt hdisj), ite_eq_right (not_le_of_gt hsub1),
    ite_eq_right (not_le_of_gt hsub2),
    exactCutCapArea_scale R_Sat (2 * α₁), exactCutCapArea_scale R_Sat (2 * α₂)]
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hRS.ne']

/-- **Theorem 1 (Full-Domain Exact Conditional Contact Angle CDF)**: for any ground transmitter and
receiver on the Earth sphere of radius `R_Earth > 0`, satellite sphere radius `R_Sat > 0`, receiver
cap angle `θm₂ ∈ (0, π)`, and every angle `θ ∈ [0, π / 2)` (covering `θ = 0`, the entire Eq. (6)
domain including the nested-cap regime `0 ≤ θ ≤ θm₂ / 2 - c`, both boundary endpoints
`c ± θm₂ / 2`, the proper-lens interior, and saturation), the exact BPP CDF `ℙ[θ_c ≤ θ]` equals
`exactCondContactAngleCDF N_Sat R_Sat d R_Earth θm₂ θ`. -/
theorem satelliteBPP_condContactAngle_le_eq {R_Earth R_Sat : ℝ}
    (hRE : 0 < R_Earth) (hRS : 0 < R_Sat)
    (pTx pRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Earth)
    {θm₂ θ : ℝ} (hθm₂ : θm₂ ∈ Set.Ioo 0 Real.pi)
    (hθ : θ ∈ Set.Ico 0 (Real.pi / 2))
    (N_Sat : ℕ) :
    let uTx := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pTx
    let uRx := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pRx
    let d := dist (pTx : EuclideanSpace ℝ (Fin 3)) (pRx : EuclideanSpace ℝ (Fin 3))
    (satelliteBPP N_Sat).real {ω |
      condContactAngle R_Sat hRS uTx uRx θm₂
        (fun i ↦ Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRS (ω i)) ≤
        (θ : WithTop ℝ)} =
      exactCondContactAngleCDF N_Sat R_Sat d R_Earth θm₂ θ := by
  intro uTx uRx d
  have hc_eq : domeAngle (uTx : E3) (uRx : E3) = 2 * Real.arcsin (d / (2 * R_Earth)) := by
    rw [domeAngle_unitSphereRadial_symm_eq hRE hRE, domeAngle_ground_eq hRE pTx pRx]
  have hθ_Icc : θ ∈ Set.Icc 0 Real.pi := ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
  let A := closedSphericalCap (uTx : E3) (Real.cos θ) ∩
    closedSphericalCap (uRx : E3) (Real.cos (θm₂ / 2))
  have hA_meas : MeasurableSet A :=
    ((isClosed_closedSphericalCap _ _).inter (isClosed_closedSphericalCap _ _)).measurableSet
  have hevent : {ω : Fin N_Sat → sphere (0 : E3) 1 |
      condContactAngle R_Sat hRS uTx uRx θm₂
        (fun i ↦ Homeomorph.unitSphereRadial E3 hRS (ω i)) ≤ (θ : WithTop ℝ)} =
      {ω | ∃ i, ω i ∈ A} := by
    ext ω
    exact condContactAngle_le_iff_unit R_Sat hRS uTx uRx θm₂ hθ_Icc ω
  rw [hevent, satelliteBPP_exists_prob N_Sat hA_meas, exactCondContactAngleCDF_def, ← hc_eq]
  have hμ := uniformSphereMeasure_real_capInter_eq_exact uTx uRx (α₁ := θ) (α₂ := θm₂ / 2)
    hθ.1 hθ.2 (by linarith [hθm₂.1]) (by linarith [hθm₂.2]) R_Sat hRS
  dsimp only at hμ
  rw [hμ]

/-! ### Section 4: Theorem 1 Approximate Taylor Solution (Eqs. (3)–(5) & Appendix B) -/

/-- Approximate cut dome angle `θ_o^{(1)}(θ)` defined in Eq. (4) of `arXiv:2208.01757v1`. -/
def paperThetaOOne (θ θm₂ d R_Earth : ℝ) : ℝ :=
  let a := Real.cos θ
  let b := Real.cos (θm₂ / 2)
  let c := 2 * Real.arcsin (d / (2 * R_Earth))
  θ - (a * c - √(2 * a ^ 2 - 4 * a * b + 2 * b ^ 2 + a * b * c ^ 2)) / (a - b)

/-- Approximate cut dome angle `θ_o^{(2)}(θ)` defined in Eq. (4) of `arXiv:2208.01757v1`. -/
def paperThetaOTwo (θ θm₂ d R_Earth : ℝ) : ℝ :=
  let a := Real.cos θ
  let b := Real.cos (θm₂ / 2)
  let c := 2 * Real.arcsin (d / (2 * R_Earth))
  θm₂ / 2 - (-b * c + √(2 * a ^ 2 - 4 * a * b + 2 * b ^ 2 + a * b * c ^ 2)) / (a - b)

/-- Literal Theorem 1 (Eq. (3)) approximate conditional contact angle CDF using the paper's Lemma 1
integral `paperCutCapArea` and the quadratic Taylor cut angles `paperThetaOOne`,
`paperThetaOTwo`. -/
def paperCondContactAngleCDF (N_Sat : ℕ) (R_Sat θm₂ d R_Earth θ : ℝ) : ℝ :=
  1 - (1 - (paperCutCapArea R_Sat (2 * θ) (paperThetaOOne θ θm₂ d R_Earth) +
    paperCutCapArea R_Sat θm₂ (paperThetaOTwo θ θm₂ d R_Earth)) /
    (4 * Real.pi * R_Sat ^ 2)) ^ N_Sat

/-- Definitional unfolding of `paperCondContactAngleCDF`. -/
theorem paperCondContactAngleCDF_def (N_Sat : ℕ) (R_Sat θm₂ d R_Earth θ : ℝ) :
    paperCondContactAngleCDF N_Sat R_Sat θm₂ d R_Earth θ =
      1 - (1 - (paperCutCapArea R_Sat (2 * θ) (paperThetaOOne θ θm₂ d R_Earth) +
        paperCutCapArea R_Sat θm₂ (paperThetaOTwo θ θm₂ d R_Earth)) /
        (4 * Real.pi * R_Sat ^ 2)) ^ N_Sat := by
  rfl

/-- **Appendix B Eq. (16) Verification**: for `cos θ ≠ cos (θm₂ / 2)`, the paper's approximate
cut angles `paperThetaOOne` and `paperThetaOTwo` satisfy the exact dome-angle sum identity
`(θ - θ_o^{(1)}(θ)) + (θm₂ / 2 - θ_o^{(2)}(θ)) = 2 * arcsin (d / (2 * R_Earth))`. -/
theorem paperThetaO_add_eq {θ θm₂ d R_Earth : ℝ}
    (hne : Real.cos θ ≠ Real.cos (θm₂ / 2)) :
    (θ - paperThetaOOne θ θm₂ d R_Earth) + (θm₂ / 2 - paperThetaOTwo θ θm₂ d R_Earth) =
      2 * Real.arcsin (d / (2 * R_Earth)) := by
  dsimp only [paperThetaOOne, paperThetaOTwo]
  have hab : Real.cos θ - Real.cos (θm₂ / 2) ≠ 0 := sub_ne_zero.2 hne
  field_simp [hab]; ring

/-- **Appendix B Second-Order Taylor System Verification**: when `a = cos θ ≠ b = cos (θm₂ / 2)`,
`0 ≤ 2a^2 - 4ab + 2b^2 + abc^2`, and the denominators are nonzero, `x = θ - paperThetaOOne` and
`y = θm₂ / 2 - paperThetaOTwo` solve the true second-order Taylor system
`a / (1 - x ^ 2 / 2) = b / (1 - y ^ 2 / 2)` (with `cos t ≈ 1 - t ^ 2 / 2`). -/
theorem paperThetaO_taylor_system {θ θm₂ d R_Earth : ℝ}
    (hne : Real.cos θ ≠ Real.cos (θm₂ / 2))
    (hdisc : 0 ≤ 2 * Real.cos θ ^ 2 - 4 * Real.cos θ * Real.cos (θm₂ / 2) +
      2 * Real.cos (θm₂ / 2) ^ 2 +
      Real.cos θ * Real.cos (θm₂ / 2) * (2 * Real.arcsin (d / (2 * R_Earth))) ^ 2)
    (hx_ne : 1 - (θ - paperThetaOOne θ θm₂ d R_Earth) ^ 2 / 2 ≠ 0)
    (hy_ne : 1 - (θm₂ / 2 - paperThetaOTwo θ θm₂ d R_Earth) ^ 2 / 2 ≠ 0) :
    Real.cos θ / (1 - (θ - paperThetaOOne θ θm₂ d R_Earth) ^ 2 / 2) =
      Real.cos (θm₂ / 2) / (1 - (θm₂ / 2 - paperThetaOTwo θ θm₂ d R_Earth) ^ 2 / 2) := by
  set a := Real.cos θ
  set b := Real.cos (θm₂ / 2)
  set c := 2 * Real.arcsin (d / (2 * R_Earth))
  set Δ := √(2 * a ^ 2 - 4 * a * b + 2 * b ^ 2 + a * b * c ^ 2)
  have hΔ_sq : Δ ^ 2 = 2 * a ^ 2 - 4 * a * b + 2 * b ^ 2 + a * b * c ^ 2 := Real.sq_sqrt hdisc
  have hab : a - b ≠ 0 := sub_ne_zero.2 hne
  have hx : θ - paperThetaOOne θ θm₂ d R_Earth = (a * c - Δ) / (a - b) := by
    dsimp only [paperThetaOOne]; ring
  have hy : θm₂ / 2 - paperThetaOTwo θ θm₂ d R_Earth = (-b * c + Δ) / (a - b) := by
    dsimp only [paperThetaOTwo]; ring
  rw [hx] at hx_ne ⊢
  rw [hy] at hy_ne ⊢
  rw [div_eq_div_iff hx_ne hy_ne]
  have hquad : a * (1 - ((-b * c + Δ) / (a - b)) ^ 2 / 2) -
      b * (1 - ((a * c - Δ) / (a - b)) ^ 2 / 2) =
      -(Δ ^ 2 - (2 * a ^ 2 - 4 * a * b + 2 * b ^ 2 + a * b * c ^ 2)) / (2 * (a - b)) := by
    field_simp [hab]; ring
  rw [hΔ_sq, sub_self, neg_zero, zero_div] at hquad
  linarith

private lemma one_sub_sq_div_two_lt_cos {t : ℝ} (ht : 0 < t) :
    1 - t ^ 2 / 2 < Real.cos t := by
  let f : ℝ → ℝ := fun u ↦ Real.cos u - (1 - u ^ 2 / 2)
  have hf_deriv : ∀ u ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv f u := by
    intro u hu
    rw [interior_Ici] at hu
    have hd : HasDerivAt f (-Real.sin u + u) u := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2 / 2) (-u) u := by
        convert ((hasDerivAt_pow 2 u).div_const 2).const_sub 1 using 1; ring
      convert (Real.hasDerivAt_cos u).sub h1 using 1; ring
    rw [hd.deriv]
    linarith [Real.sin_lt hu]
  have hmono : StrictMonoOn f (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop : Continuous f).continuousOn hf_deriv
  have hlt := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht.le) ht
  dsimp only [f] at hlt
  rw [Real.cos_zero] at hlt
  linarith

/-- **Appendix B Eqs. (18)–(19) Missing `1 / 2` Factor Discrepancy**: at the strict interior
lens-regime point `a = 49 / 50`, `b = 41 / 50`, `c = 4 / 5` (so `0 < b < a < 1`,
`|arccos a - arccos b| < c < arccos a + arccos b`), the roots `(x, y) = (1 / 5, 3 / 5)` of Eq. (20)
have strictly nonzero denominators in both systems, solve the true second-order Taylor system
`a / (1 - x ^ 2 / 2) = b / (1 - y ^ 2 / 2) = 1`, and violate Eq. (19) without the `1 / 2` factor
(`a / (1 - x ^ 2) = 49 / 48 ≠ 41 / 32 = b / (1 - y ^ 2)`). -/
theorem paper_taylor_missing_half_discrepancy :
    let a : ℝ := 49 / 50
    let b : ℝ := 41 / 50
    let c : ℝ := 4 / 5
    let x := (a * c - √(2 * a ^ 2 - 4 * a * b + 2 * b ^ 2 + a * b * c ^ 2)) / (a - b)
    let y := (-b * c + √(2 * a ^ 2 - 4 * a * b + 2 * b ^ 2 + a * b * c ^ 2)) / (a - b)
    |Real.arccos a - Real.arccos b| < c ∧
      c < Real.arccos a + Real.arccos b ∧
      1 - x ^ 2 / 2 ≠ 0 ∧ 1 - y ^ 2 / 2 ≠ 0 ∧
      1 - x ^ 2 ≠ 0 ∧ 1 - y ^ 2 ≠ 0 ∧
      a / (1 - x ^ 2 / 2) = b / (1 - y ^ 2 / 2) ∧
      a / (1 - x ^ 2) ≠ b / (1 - y ^ 2) := by
  intro a b c x y
  have hdisc : 2 * a ^ 2 - 4 * a * b + 2 * b ^ 2 + a * b * c ^ 2 = (94 / 125 : ℝ) ^ 2 := by
    norm_num [a, b, c]
  have hsqrt : √(2 * a ^ 2 - 4 * a * b + 2 * b ^ 2 + a * b * c ^ 2) = 94 / 125 := by
    rw [hdisc, Real.sqrt_sq (by norm_num)]
  have hx : x = 1 / 5 := by dsimp only [x]; rw [hsqrt]; norm_num [a, b, c]
  have hy : y = 3 / 5 := by dsimp only [y]; rw [hsqrt]; norm_num [a, b, c]
  have ha_gt : (1 / 5 : ℝ) < Real.arccos a := by
    have hcos_gt : a < Real.cos (1 / 5) := by
      have h := one_sub_sq_div_two_lt_cos (by norm_num : (0 : ℝ) < 1 / 5)
      dsimp only [a]; linarith
    have h1 := Real.strictAntiOn_arccos ⟨by norm_num [a], by norm_num [a]⟩
      ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ hcos_gt
    rwa [Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_three])] at h1
  have hb_gt : (3 / 5 : ℝ) < Real.arccos b := by
    have hcos_gt : b < Real.cos (3 / 5) := by
      have h := one_sub_sq_div_two_lt_cos (by norm_num : (0 : ℝ) < 3 / 5)
      dsimp only [b]; linarith
    have h1 := Real.strictAntiOn_arccos ⟨by norm_num [b], by norm_num [b]⟩
      ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ hcos_gt
    rwa [Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_three])] at h1
  have hb_lt : Real.arccos b < 4 / 5 := by
    have hcos_lt : Real.cos (4 / 5) < b := by
      have h1 := Real.cos_lt_one_div_sqrt_sq_add_one (x := 4 / 5)
        (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]) (by norm_num)
      have h2 : 1 / √((4 / 5 : ℝ) ^ 2 + 1) < b := by
        rw [div_lt_iff₀ (Real.sqrt_pos.2 (by positivity))]
        have hsq : (1 : ℝ) ^ 2 < (b * √((4 / 5 : ℝ) ^ 2 + 1)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          norm_num [b]
        nlinarith [Real.sqrt_nonneg ((4 / 5 : ℝ) ^ 2 + 1)]
      exact h1.trans h2
    have h1 := Real.strictAntiOn_arccos ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
      ⟨by norm_num [b], by norm_num [b]⟩ hcos_lt
    rwa [Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_three])] at h1
  have hab_arc : Real.arccos a < Real.arccos b :=
    Real.strictAntiOn_arccos ⟨by norm_num [b], by norm_num [b]⟩
      ⟨by norm_num [a], by norm_num [a]⟩ (by norm_num [a, b])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_lt]; dsimp only [c]; constructor <;> linarith
  · dsimp only [c]; linarith
  · rw [hx]; norm_num
  · rw [hy]; norm_num
  · rw [hx]; norm_num
  · rw [hy]; norm_num
  · rw [hx, hy]; norm_num [a, b]
  · rw [hx, hy]; norm_num [a, b]

/-- **Appendix B Eq. (24) Contradiction**: if `θm₁ < 2 * arcsin (d / (2 * R_Earth))` and
`θm₂ < 2 * arcsin (d / (2 * R_Earth))` as claimed in Eq. (24), then
`θm₁ + θm₂ < 4 * arcsin (d / (2 * R_Earth))`, directly contradicting Eq. (1). -/
theorem paper_los_bound_contradicts_overlap {θm₁ θm₂ d R_Earth : ℝ}
    (h1 : θm₁ < 2 * Real.arcsin (d / (2 * R_Earth)))
    (h2 : θm₂ < 2 * Real.arcsin (d / (2 * R_Earth))) :
    ¬ (4 * Real.arcsin (d / (2 * R_Earth)) < θm₁ + θm₂) := by
  linarith

end

end Papers.arxiv_2208_01757
