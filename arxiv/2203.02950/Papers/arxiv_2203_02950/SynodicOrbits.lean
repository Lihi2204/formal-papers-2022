module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tere M-Seara, Mercè Ollé, Óscar Rodríguez,
   Jaume Soler, "Generalised analytical results on $n$-ejection-collision orbits in the RTBP.
   Analysis of bifurcations", arXiv:2203.02950, https://arxiv.org/abs/2203.02950, DOI:
   https://doi.org/10.1007/s00332-022-09873-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NBody.LeviCivitaCorrespondence
public import Papers.arxiv_2203_02950.InteriorCollisionExclusion

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Synodic $n$-Ejection-Collision Orbits and Bidirectional Levi-Civita Classification

Formalizes the genuine synodic $n$-EC orbit predicates (`IsRTBP_nEC_Orbit`, `IsHill_nEC_Orbit`),
synodic reflection symmetry predicates (`IsSymmetricXOrbit`, `AreSymmetricXOrbits`,
`IsSymmetricYOrbit`, `AreSymmetricYOrbits`), forward synodic constructors via `fullEjectionRTBP` and
`fullEjectionHill`, bidirectional **Lemma 1** / $n$-EC characterizations for
arbitrary ejection angle `θ₀`, and reverse synodic-to-regularized global uniqueness showing that for
`10¹² ≤ L` every synodic $n$-EC orbit coincides with one of the four canonical root orbits under
standard Lean axioms.

## Main declarations

- `IsRTBP_nEC_Orbit`, `IsHill_nEC_Orbit`, `IsSymmetricXOrbit`, `AreSymmetricXOrbits`,
  `IsSymmetricYOrbit`, `AreSymmetricYOrbits`.
- `uniformLHat`, `rtbpOrbitLC`, `rtbpOrbitVelLC`, `rtbpOrbitSMax`, `rtbpOrbitTime`,
  `rtbpOrbitFromAngle`, `rtbpRootAngle`, and Hill counterparts.
- `rtbpOrbitLC_spec_of_angMomFn_eq_zero`, `hillOrbitLC_spec_of_angMomFn_eq_zero`.
- `eqOn_rtbpOrbitFromAngle_of_isRTBP_nEC_Orbit`,
  `eqOn_hillOrbitFromAngle_of_isHill_nEC_Orbit`.
- `fullEjectionRTBP_tStar_collision_iff_angMomFn_eq_zero`,
  `fullEjectionHill_tStar_collision_iff_angMomFn_eq_zero`.
- `isRTBP_nEC_Orbit_rtbpOrbitFromAngle_iff_angMomFn_eq_zero`,
  `isHill_nEC_Orbit_hillOrbitFromAngle_iff_angMomFn_eq_zero`.

## Source correspondence

From `main.tex` (`arXiv:2203.02950v1`):
- Definition  (`main.tex:439–441`) and symmetries `\eqref{simetria}`,
  `\eqref{eq:simetriesHill}` (`main.tex:200–204, 331–337`): synodic $n$-EC and symmetry predicates.
- **Lemma 1** (, `main.tex:645–681`): bidirectional collision and synodic
  $n$-EC characterizations `fullEjectionRTBP_tStar_collision_iff_angMomFn_eq_zero`,
  `fullEjectionHill_tStar_collision_iff_angMomFn_eq_zero`,
  `isRTBP_nEC_Orbit_rtbpOrbitFromAngle_iff_angMomFn_eq_zero`, and
  `isHill_nEC_Orbit_hillOrbitFromAngle_iff_angMomFn_eq_zero` for arbitrary ejection angle `θ₀`.
- Sections 7 & 8 (`main.tex:1693–1695, 1715–1823`): bidirectional correspondence between synodic
  $n$-EC orbits and the four zeros of `angMomFnRTBP` / `angMomFnHill` in `[0, π)`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_02950

open Filter Set Topology

noncomputable section

/-! ### 1. Genuine synodic $n$-EC orbit and reflection-symmetry predicates -/

/-- Genuine synodic $n$-ejection-collision ($n$-EC) orbit of the first primary `rtbpPrimary1 μ`
in the planar circular restricted three-body problem (`defECO`, `main.tex:439–441`). -/
def IsRTBP_nEC_Orbit (μ : ℝ) (n : ℕ) (C T : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < T ∧
    ContinuousOn q (Icc 0 T) ∧
    q 0 = Dynamics.rtbpPrimary1 μ ∧
    q T = Dynamics.rtbpPrimary1 μ ∧
    (∀ t ∈ Ioo 0 T, q t ≠ Dynamics.rtbpPrimary1 μ ∧ q t ≠ Dynamics.rtbpPrimary2 μ) ∧
    Dynamics.IsRTBPSolutionOn μ (Ioo 0 T) q ∧
    (∀ t ∈ Ioo 0 T, Dynamics.rtbpJacobi μ (q t) (deriv q t) = C) ∧
    Nat.card {t : ℝ | t ∈ Ioo 0 T ∧
      IsLocalMax (fun τ ↦ ‖q τ - Dynamics.rtbpPrimary1 μ‖) t} = n

theorem isRTBP_nEC_Orbit_def (μ : ℝ) (n : ℕ) (C T : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsRTBP_nEC_Orbit μ n C T q =
      (0 < T ∧
        ContinuousOn q (Icc 0 T) ∧
        q 0 = Dynamics.rtbpPrimary1 μ ∧
        q T = Dynamics.rtbpPrimary1 μ ∧
        (∀ t ∈ Ioo 0 T, q t ≠ Dynamics.rtbpPrimary1 μ ∧ q t ≠ Dynamics.rtbpPrimary2 μ) ∧
        Dynamics.IsRTBPSolutionOn μ (Ioo 0 T) q ∧
        (∀ t ∈ Ioo 0 T, Dynamics.rtbpJacobi μ (q t) (deriv q t) = C) ∧
        Nat.card {t : ℝ | t ∈ Ioo 0 T ∧
          IsLocalMax (fun τ ↦ ‖q τ - Dynamics.rtbpPrimary1 μ‖) t} = n) := by rfl

/-- Genuine synodic $n$-ejection-collision ($n$-EC) orbit of the origin primary in Hill's lunar
problem (`defECO`, `main.tex:439–441, 1732–1741`). -/
def IsHill_nEC_Orbit (n : ℕ) (K T : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < T ∧
    ContinuousOn q (Icc 0 T) ∧
    q 0 = 0 ∧
    q T = 0 ∧
    (∀ t ∈ Ioo 0 T, q t ≠ 0) ∧
    Dynamics.IsHillSolutionOn (Ioo 0 T) q ∧
    (∀ t ∈ Ioo 0 T, Dynamics.hillJacobi (q t) (deriv q t) = K) ∧
    Nat.card {t : ℝ | t ∈ Ioo 0 T ∧ IsLocalMax (fun τ ↦ ‖q τ‖) t} = n

theorem isHill_nEC_Orbit_def (n : ℕ) (K T : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsHill_nEC_Orbit n K T q =
      (0 < T ∧
        ContinuousOn q (Icc 0 T) ∧
        q 0 = 0 ∧
        q T = 0 ∧
        (∀ t ∈ Ioo 0 T, q t ≠ 0) ∧
        Dynamics.IsHillSolutionOn (Ioo 0 T) q ∧
        (∀ t ∈ Ioo 0 T, Dynamics.hillJacobi (q t) (deriv q t) = K) ∧
        Nat.card {t : ℝ | t ∈ Ioo 0 T ∧ IsLocalMax (fun τ ↦ ‖q τ‖) t} = n) := by rfl

/-- Self-symmetry across the synodic $x$-axis under time reversal `t ↦ T - t`. -/
def IsSymmetricXOrbit (T : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t ∈ Icc 0 T, q (T - t) = Dynamics.planarReflX (q t)

theorem isSymmetricXOrbit_def (T : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsSymmetricXOrbit T q = (∀ t ∈ Icc 0 T, q (T - t) = Dynamics.planarReflX (q t)) := by rfl

/-- Pairwise $x$-axis reflection symmetry between two synodic trajectories under time reversal. -/
def AreSymmetricXOrbits (T₁ T₂ : ℝ) (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  T₁ = T₂ ∧ ∀ t ∈ Icc 0 T₁, q₂ (T₁ - t) = Dynamics.planarReflX (q₁ t)

theorem areSymmetricXOrbits_def (T₁ T₂ : ℝ) (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    AreSymmetricXOrbits T₁ T₂ q₁ q₂ =
      (T₁ = T₂ ∧ ∀ t ∈ Icc 0 T₁, q₂ (T₁ - t) = Dynamics.planarReflX (q₁ t)) := by rfl

/-- Self-symmetry across the synodic $y$-axis under time reversal `t ↦ T - t` (Hill problem). -/
def IsSymmetricYOrbit (T : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t ∈ Icc 0 T, q (T - t) = Dynamics.planarReflY (q t)

theorem isSymmetricYOrbit_def (T : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsSymmetricYOrbit T q = (∀ t ∈ Icc 0 T, q (T - t) = Dynamics.planarReflY (q t)) := by rfl

/-- Pairwise $y$-axis reflection symmetry between two Hill trajectories under time reversal. -/
def AreSymmetricYOrbits (T₁ T₂ : ℝ) (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  T₁ = T₂ ∧ ∀ t ∈ Icc 0 T₁, q₂ (T₁ - t) = Dynamics.planarReflY (q₁ t)

theorem areSymmetricYOrbits_def (T₁ T₂ : ℝ) (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    AreSymmetricYOrbits T₁ T₂ q₁ q₂ =
      (T₁ = T₂ ∧ ∀ t ∈ Icc 0 T₁, q₂ (T₁ - t) = Dynamics.planarReflY (q₁ t)) := by rfl

theorem AreSymmetricXOrbits.symm {T₁ T₂ : ℝ} {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : AreSymmetricXOrbits T₁ T₂ q₁ q₂) : AreSymmetricXOrbits T₂ T₁ q₂ q₁ := by
  rcases h with ⟨rfl, hq⟩
  refine ⟨rfl, fun t ht ↦ ?_⟩
  have ht' : T₁ - t ∈ Icc 0 T₁ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h1 := congrArg Dynamics.planarReflX (hq (T₁ - t) ht')
  rw [sub_sub_cancel, Dynamics.planarReflX_planarReflX] at h1
  exact h1.symm

theorem AreSymmetricYOrbits.symm {T₁ T₂ : ℝ} {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : AreSymmetricYOrbits T₁ T₂ q₁ q₂) : AreSymmetricYOrbits T₂ T₁ q₂ q₁ := by
  rcases h with ⟨rfl, hq⟩
  refine ⟨rfl, fun t ht ↦ ?_⟩
  have ht' : T₁ - t ∈ Icc 0 T₁ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h1 := congrArg Dynamics.planarReflY (hq (T₁ - t) ht')
  rw [sub_sub_cancel, Dynamics.planarReflY_planarReflY] at h1
  exact h1.symm

theorem IsSymmetricXOrbit.image_reflX_eq {T : ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : IsSymmetricXOrbit T q) :
    Dynamics.planarReflX '' (q '' Icc 0 T) = q '' Icc 0 T := by
  ext p
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨T - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, h t ht⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨q (T - t), ⟨T - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩, ?_⟩
    rw [h t ht, Dynamics.planarReflX_planarReflX]

theorem AreSymmetricXOrbits.image_eq_reflX {T₁ T₂ : ℝ}
    {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin 2)} (h : AreSymmetricXOrbits T₁ T₂ q₁ q₂) :
    q₂ '' Icc 0 T₂ = Dynamics.planarReflX '' (q₁ '' Icc 0 T₁) := by
  rcases h with ⟨rfl, hq⟩
  ext p
  simp only [mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' : T₁ - t ∈ Icc 0 T₁ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨q₁ (T₁ - t), ⟨T₁ - t, ht', rfl⟩, ?_⟩
    have := hq (T₁ - t) ht'
    rw [sub_sub_cancel] at this
    exact this.symm
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨T₁ - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, hq t ht⟩

theorem IsSymmetricYOrbit.image_reflY_eq {T : ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : IsSymmetricYOrbit T q) :
    Dynamics.planarReflY '' (q '' Icc 0 T) = q '' Icc 0 T := by
  ext p
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨T - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, h t ht⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨q (T - t), ⟨T - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩, ?_⟩
    rw [h t ht, Dynamics.planarReflY_planarReflY]

theorem AreSymmetricYOrbits.image_eq_reflY {T₁ T₂ : ℝ}
    {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin 2)} (h : AreSymmetricYOrbits T₁ T₂ q₁ q₂) :
    q₂ '' Icc 0 T₂ = Dynamics.planarReflY '' (q₁ '' Icc 0 T₁) := by
  rcases h with ⟨rfl, hq⟩
  ext p
  simp only [mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' : T₁ - t ∈ Icc 0 T₁ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨q₁ (T₁ - t), ⟨T₁ - t, ht', rfl⟩, ?_⟩
    have := hq (T₁ - t) ht'
    rw [sub_sub_cancel] at this
    exact this.symm
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨T₁ - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, hq t ht⟩

/-! ### 2. Uniform parameter threshold `uniformLHat` and canonical orbit constructors -/

/-- Explicit uniform parameter threshold `L̂ = 10¹²` ensuring `ξ = 1 / √L ≤ 10⁻⁶ = xiMainMax`. -/
def uniformLHat : ℝ := 1000000000000

theorem uniformLHat_def : uniformLHat = 1000000000000 := by rfl
theorem uniformLHat_pos : 0 < uniformLHat := by norm_num [uniformLHat_def]

/-- Basic positivity and `xiMainMax` bounds for `ξ = 1 / √L` whenever `uniformLHat ≤ L`. -/
theorem xi_inv_sqrt_spec {L : ℝ} (hL : uniformLHat ≤ L) :
    0 < L ∧ 0 < 1 / √L ∧ (1 / √L : ℝ) ≠ 0 ∧ |1 / √L| ≤ xiMainMax ∧
      |1 / √L| ≤ xiTimeMax ∧ |1 / √L| ≤ pertXiMax ∧ |1 / √L| ≤ 1 / 5 := by
  rw [uniformLHat_def] at hL
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hsL_pos : 0 < √L := Real.sqrt_pos.mpr hL_pos
  have hsL_ge : (1000000 : ℝ) ≤ √L := by
    calc (1000000 : ℝ) = √(1000000000000 : ℝ) := by
          rw [show (1000000000000 : ℝ) = 1000000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ √L := Real.sqrt_le_sqrt hL
  have hξ_pos : 0 < 1 / √L := one_div_pos.mpr hsL_pos
  have hξ_le : |1 / √L| ≤ xiMainMax := by
    rw [abs_of_pos hξ_pos, xiMainMax_def]
    exact one_div_le_one_div_of_le (by norm_num) hsL_ge
  exact ⟨hL_pos, hξ_pos, hξ_pos.ne', hξ_le, hξ_le.trans xiMainMax_le_xiTimeMax,
    hξ_le.trans xiMainMax_le_pertXiMax,
    hξ_le.trans (xiMainMax_le_pertXiMax.trans pertXiMax_le_inv_five)⟩

/-- Canonical regularized Levi-Civita trajectory `w` for the RTBP from initial angle `θ₀`. -/
def rtbpOrbitLC (μ : ℝ) (n : ℕ) (L θ₀ : ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  scaleToLeviCivitaRTBP μ n L (fullEjectionRTBP μ n (1 / √L) θ₀)

theorem rtbpOrbitLC_def (μ : ℝ) (n : ℕ) (L θ₀ : ℝ) :
    rtbpOrbitLC μ n L θ₀ =
      scaleToLeviCivitaRTBP μ n L (fullEjectionRTBP μ n (1 / √L) θ₀) := by rfl

/-- Canonical regularized Levi-Civita velocity `w'` for the RTBP from initial angle `θ₀`. -/
def rtbpOrbitVelLC (μ : ℝ) (n : ℕ) (L θ₀ : ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  scaleVelToLeviCivitaRTBP μ n L (fullEjectionRTBP μ n (1 / √L) θ₀)

theorem rtbpOrbitVelLC_def (μ : ℝ) (n : ℕ) (L θ₀ : ℝ) :
    rtbpOrbitVelLC μ n L θ₀ =
      scaleVelToLeviCivitaRTBP μ n L (fullEjectionRTBP μ n (1 / √L) θ₀) := by rfl

/-- Canonical Levi-Civita collision time `S_max` for the RTBP from initial angle `θ₀`. -/
def rtbpOrbitSMax (μ : ℝ) (n : ℕ) (L θ₀ : ℝ) : ℝ :=
  (n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L * (1 - μ) ^ (1 / 3 : ℝ)) * tStarRTBP μ n (1 / √L) θ₀

theorem rtbpOrbitSMax_def (μ : ℝ) (n : ℕ) (L θ₀ : ℝ) :
    rtbpOrbitSMax μ n L θ₀ =
      (n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L * (1 - μ) ^ (1 / 3 : ℝ)) *
        tStarRTBP μ n (1 / √L) θ₀ := by rfl

/-- Canonical physical collision time `T` for the RTBP from initial angle `θ₀`. -/
def rtbpOrbitTime (μ : ℝ) (n : ℕ) (L θ₀ : ℝ) : ℝ :=
  Dynamics.leviCivitaPushTime (rtbpOrbitLC μ n L θ₀) (rtbpOrbitSMax μ n L θ₀)

theorem rtbpOrbitTime_def (μ : ℝ) (n : ℕ) (L θ₀ : ℝ) :
    rtbpOrbitTime μ n L θ₀ =
      Dynamics.leviCivitaPushTime (rtbpOrbitLC μ n L θ₀) (rtbpOrbitSMax μ n L θ₀) := by rfl

/-- Canonical synodic RTBP trajectory `q(t)` from initial angle `θ₀`. -/
def rtbpOrbitFromAngle (μ : ℝ) (n : ℕ) (L θ₀ : ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  Dynamics.rtbpLeviCivitaPushOrbit μ (rtbpOrbitSMax μ n L θ₀) (rtbpOrbitLC μ n L θ₀)

theorem rtbpOrbitFromAngle_def (μ : ℝ) (n : ℕ) (L θ₀ : ℝ) :
    rtbpOrbitFromAngle μ n L θ₀ =
      Dynamics.rtbpLeviCivitaPushOrbit μ (rtbpOrbitSMax μ n L θ₀) (rtbpOrbitLC μ n L θ₀) := by
  rfl

/-- Canonical `m`-th root angle in `[0, π)` of `angMomFnRTBP μ n (1 / √L)`. -/
def rtbpRootAngle (μ : ℝ) (n : ℕ) (L : ℝ) (m : Fin 4) : ℝ :=
  perturbedSinFourRootIco (angMomFnRTBP μ n (1 / √L)) m

theorem rtbpRootAngle_def (μ : ℝ) (n : ℕ) (L : ℝ) (m : Fin 4) :
    rtbpRootAngle μ n L m = perturbedSinFourRootIco (angMomFnRTBP μ n (1 / √L)) m := by rfl

/-- Canonical regularized Levi-Civita trajectory `w` for Hill's problem from angle `θ₀`. -/
def hillOrbitLC (n : ℕ) (L θ₀ : ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  scaleToLeviCivitaHill n L (fullEjectionHill n (1 / √L) θ₀)

theorem hillOrbitLC_def (n : ℕ) (L θ₀ : ℝ) :
    hillOrbitLC n L θ₀ = scaleToLeviCivitaHill n L (fullEjectionHill n (1 / √L) θ₀) := by rfl

/-- Canonical regularized Levi-Civita velocity `w'` for Hill's problem from angle `θ₀`. -/
def hillOrbitVelLC (n : ℕ) (L θ₀ : ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  scaleVelToLeviCivitaHill n L (fullEjectionHill n (1 / √L) θ₀)

theorem hillOrbitVelLC_def (n : ℕ) (L θ₀ : ℝ) :
    hillOrbitVelLC n L θ₀ = scaleVelToLeviCivitaHill n L (fullEjectionHill n (1 / √L) θ₀) := by
  rfl

/-- Canonical Levi-Civita collision time `S_max` for Hill's problem from initial angle `θ₀`. -/
def hillOrbitSMax (n : ℕ) (L θ₀ : ℝ) : ℝ :=
  (n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L) * tStarHill n (1 / √L) θ₀

theorem hillOrbitSMax_def (n : ℕ) (L θ₀ : ℝ) :
    hillOrbitSMax n L θ₀ = (n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L) * tStarHill n (1 / √L) θ₀ := by rfl

/-- Canonical physical collision time `T` for Hill's problem from initial angle `θ₀`. -/
def hillOrbitTime (n : ℕ) (L θ₀ : ℝ) : ℝ :=
  Dynamics.leviCivitaPushTime (hillOrbitLC n L θ₀) (hillOrbitSMax n L θ₀)

theorem hillOrbitTime_def (n : ℕ) (L θ₀ : ℝ) :
    hillOrbitTime n L θ₀ =
      Dynamics.leviCivitaPushTime (hillOrbitLC n L θ₀) (hillOrbitSMax n L θ₀) := by rfl

/-- Canonical synodic Hill trajectory `q(t)` from initial angle `θ₀`. -/
def hillOrbitFromAngle (n : ℕ) (L θ₀ : ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  Dynamics.hillLeviCivitaPushOrbit (hillOrbitSMax n L θ₀) (hillOrbitLC n L θ₀)

theorem hillOrbitFromAngle_def (n : ℕ) (L θ₀ : ℝ) :
    hillOrbitFromAngle n L θ₀ =
      Dynamics.hillLeviCivitaPushOrbit (hillOrbitSMax n L θ₀) (hillOrbitLC n L θ₀) := by rfl

/-- Canonical `m`-th root angle in `[0, π)` of `angMomFnHill n (1 / √L)`. -/
def hillRootAngle (n : ℕ) (L : ℝ) (m : Fin 4) : ℝ :=
  perturbedSinFourRootIco (angMomFnHill n (1 / √L)) m

theorem hillRootAngle_def (n : ℕ) (L : ℝ) (m : Fin 4) :
    hillRootAngle n L m = perturbedSinFourRootIco (angMomFnHill n (1 / √L)) m := by rfl

/-! ### 3. Congruence and forward regularized/synodic $n$-EC orbit theorems -/

private lemma rtbpPushOrbit_congr {μ S_max : ℝ} {w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hS : 0 ≤ S_max) (heq : ∀ s ∈ Icc 0 S_max, w₂ s = w₁ s) :
    Dynamics.leviCivitaPushTime w₂ S_max = Dynamics.leviCivitaPushTime w₁ S_max ∧
      EqOn (Dynamics.rtbpLeviCivitaPushOrbit μ S_max w₂)
        (Dynamics.rtbpLeviCivitaPushOrbit μ S_max w₁)
        (Icc 0 (Dynamics.leviCivitaPushTime w₁ S_max)) := by
  let w₃ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ -w₁ s
  have h1 := Dynamics.rtbpLeviCivitaPushOrbit_deck_eqOn μ hS (w₁ := w₁) (w₂ := w₃)
    fun s _ ↦ rfl
  have h2 := Dynamics.rtbpLeviCivitaPushOrbit_deck_eqOn μ hS (w₁ := w₃) (w₂ := w₂)
    fun s hs ↦ by simp [w₃, heq s hs]
  refine ⟨h2.1.trans h1.1, fun t ht ↦ ?_⟩
  rw [h2.2 (by rwa [h1.1]), h1.2 ht]

private lemma hillPushOrbit_congr {S_max : ℝ} {w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hS : 0 ≤ S_max) (heq : ∀ s ∈ Icc 0 S_max, w₂ s = w₁ s) :
    Dynamics.leviCivitaPushTime w₂ S_max = Dynamics.leviCivitaPushTime w₁ S_max ∧
      EqOn (Dynamics.hillLeviCivitaPushOrbit S_max w₂)
        (Dynamics.hillLeviCivitaPushOrbit S_max w₁)
        (Icc 0 (Dynamics.leviCivitaPushTime w₁ S_max)) := by
  let w₃ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ -w₁ s
  have h1 := Dynamics.hillLeviCivitaPushOrbit_deck_eqOn hS (w₁ := w₁) (w₂ := w₃)
    fun s _ ↦ rfl
  have h2 := Dynamics.hillLeviCivitaPushOrbit_deck_eqOn hS (w₁ := w₃) (w₂ := w₂)
    fun s hs ↦ by simp [w₃, heq s hs]
  refine ⟨h2.1.trans h1.1, fun t ht ↦ ?_⟩
  rw [h2.2 (by rwa [h1.1]), h1.2 ht]

/-- Deck `π`-invariance of `rtbpOrbitSMax`, `rtbpOrbitTime`, and `rtbpOrbitFromAngle`. -/
theorem rtbpOrbitFromAngle_add_pi {μ L : ℝ} {n : ℕ} (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n)
    (hL : uniformLHat ≤ L) (θ₀ : ℝ) :
    rtbpOrbitSMax μ n L (θ₀ + Real.pi) = rtbpOrbitSMax μ n L θ₀ ∧
      rtbpOrbitTime μ n L (θ₀ + Real.pi) = rtbpOrbitTime μ n L θ₀ ∧
      EqOn (rtbpOrbitFromAngle μ n L (θ₀ + Real.pi)) (rtbpOrbitFromAngle μ n L θ₀)
        (Icc 0 (rtbpOrbitTime μ n L θ₀)) := by
  obtain ⟨hL_pos, _, _, _, hξt, _, _⟩ := xi_inv_sqrt_spec hL
  have hS_eq : rtbpOrbitSMax μ n L (θ₀ + Real.pi) = rtbpOrbitSMax μ n L θ₀ := by
    rw [rtbpOrbitSMax_def, rtbpOrbitSMax_def, tStarRTBP_add_pi]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1m : 0 < 1 - μ := sub_pos.mpr hμ.2
  have ht_oo := (tStarRTBP_spec hμ hn hξt θ₀).1
  have ht_pos : 0 < tStarRTBP μ n (1 / √L) θ₀ := by
    have hpi12 : Real.pi / (12 * (n : ℝ)) ≤ Real.pi / 12 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
        (by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
    linarith [ht_oo.1, Real.pi_pos]
  have ht_le : tStarRTBP μ n (1 / √L) θ₀ ≤ 2 * Real.pi := by
    have hpi12 : Real.pi / (12 * (n : ℝ)) ≤ Real.pi / 12 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
        (by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
    linarith [ht_oo.2, Real.pi_pos]
  have hS_pos : 0 < rtbpOrbitSMax μ n L θ₀ := by
    rw [rtbpOrbitSMax_def]; positivity
  let β := 2 * √L * (1 - μ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hβS : β * rtbpOrbitSMax μ n L θ₀ = tStarRTBP μ n (1 / √L) θ₀ := by
    dsimp [β]; rw [rtbpOrbitSMax_def]
    field_simp [(Real.sqrt_pos.mpr hL_pos).ne', (Real.rpow_pos_of_pos h1m _).ne',
      (Real.rpow_pos_of_pos hn_pos _).ne']
  have hdeck : ∀ s ∈ Icc 0 (rtbpOrbitSMax μ n L θ₀),
      rtbpOrbitLC μ n L (θ₀ + Real.pi) s = -rtbpOrbitLC μ n L θ₀ s := fun s hs ↦ by
    have hmaps : β * s ∈ Icc 0 (2 * Real.pi) :=
      ⟨mul_nonneg hβ_pos.le hs.1,
        (mul_le_mul_of_nonneg_left hs.2 hβ_pos.le).trans (hβS.symm ▸ ht_le)⟩
    rw [rtbpOrbitLC_def, rtbpOrbitLC_def, scaleToLeviCivitaRTBP_def, scaleToLeviCivitaRTBP_def,
      Dynamics.planarVec_neg]
    congr 1
    · rw [fullEjectionRTBP_add_pi μ n (1 / √L) θ₀ _ hmaps, Pi.neg_apply]; ring
    · rw [fullEjectionRTBP_add_pi μ n (1 / √L) θ₀ _ hmaps, Pi.neg_apply]; ring
  obtain ⟨hT, hq⟩ := Dynamics.rtbpLeviCivitaPushOrbit_deck_eqOn μ hS_pos.le hdeck
  refine ⟨hS_eq, ?_, ?_⟩
  · rw [rtbpOrbitTime_def, rtbpOrbitTime_def, hS_eq]; exact hT
  · simpa only [rtbpOrbitFromAngle_def, rtbpOrbitTime_def, hS_eq] using hq

/-- Deck `π`-invariance of `hillOrbitSMax`, `hillOrbitTime`, and `hillOrbitFromAngle`. -/
theorem hillOrbitFromAngle_add_pi {L : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hL : uniformLHat ≤ L) (θ₀ : ℝ) :
    hillOrbitSMax n L (θ₀ + Real.pi) = hillOrbitSMax n L θ₀ ∧
      hillOrbitTime n L (θ₀ + Real.pi) = hillOrbitTime n L θ₀ ∧
      EqOn (hillOrbitFromAngle n L (θ₀ + Real.pi)) (hillOrbitFromAngle n L θ₀)
        (Icc 0 (hillOrbitTime n L θ₀)) := by
  obtain ⟨hL_pos, _, _, _, hξt, _, _⟩ := xi_inv_sqrt_spec hL
  have hS_eq : hillOrbitSMax n L (θ₀ + Real.pi) = hillOrbitSMax n L θ₀ := by
    rw [hillOrbitSMax_def, hillOrbitSMax_def, tStarHill_add_pi]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have ht_oo := (tStarHill_spec hn hξt θ₀).1
  have ht_le : tStarHill n (1 / √L) θ₀ ≤ 2 * Real.pi := by
    have hpi12 : Real.pi / (12 * (n : ℝ)) ≤ Real.pi / 12 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
        (by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
    linarith [ht_oo.2, Real.pi_pos]
  have hS_pos : 0 < hillOrbitSMax n L θ₀ := by
    have ht_pos : 0 < tStarHill n (1 / √L) θ₀ := by
      have hpi12 : Real.pi / (12 * (n : ℝ)) ≤ Real.pi / 12 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
          (by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
      linarith [ht_oo.1, Real.pi_pos]
    rw [hillOrbitSMax_def]; positivity
  let β := 2 * √L / (n : ℝ) ^ (2 / 3 : ℝ)
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hβS : β * hillOrbitSMax n L θ₀ = tStarHill n (1 / √L) θ₀ := by
    dsimp [β]; rw [hillOrbitSMax_def]
    field_simp [(Real.sqrt_pos.mpr hL_pos).ne', (Real.rpow_pos_of_pos hn_pos _).ne']
  have hdeck : ∀ s ∈ Icc 0 (hillOrbitSMax n L θ₀),
      hillOrbitLC n L (θ₀ + Real.pi) s = -hillOrbitLC n L θ₀ s := fun s hs ↦ by
    have hmaps : β * s ∈ Icc 0 (2 * Real.pi) :=
      ⟨mul_nonneg hβ_pos.le hs.1,
        (mul_le_mul_of_nonneg_left hs.2 hβ_pos.le).trans (hβS.symm ▸ ht_le)⟩
    rw [hillOrbitLC_def, hillOrbitLC_def, scaleToLeviCivitaHill_def, scaleToLeviCivitaHill_def,
      Dynamics.planarVec_neg]
    congr 1
    · rw [fullEjectionHill_add_pi n (1 / √L) θ₀ _ hmaps, Pi.neg_apply]; ring
    · rw [fullEjectionHill_add_pi n (1 / √L) θ₀ _ hmaps, Pi.neg_apply]; ring
  obtain ⟨hT, hq⟩ := Dynamics.hillLeviCivitaPushOrbit_deck_eqOn hS_pos.le hdeck
  refine ⟨hS_eq, ?_, ?_⟩
  · rw [hillOrbitTime_def, hillOrbitTime_def, hS_eq]; exact hT
  · simpa only [hillOrbitFromAngle_def, hillOrbitTime_def, hS_eq] using hq

/-- Forward RTBP specification: at any zero `θ₀` of `angMomFnRTBP μ n (1 / √L)` (`μ ∈ (0, 1)`,
`1 ≤ n`, `uniformLHat ≤ L`), `rtbpOrbitLC` pushes forward to a genuine `IsRTBP_nEC_Orbit`
`rtbpOrbitFromAngle μ n L θ₀` with Jacobi constant `C = 3μ + L n^(2/3) (1 - μ)^(2/3)`. -/
theorem rtbpOrbitLC_spec_of_angMomFn_eq_zero {μ L : ℝ} {n : ℕ}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) (hL : uniformLHat ≤ L) {θ₀ : ℝ}
    (hang : angMomFnRTBP μ n (1 / √L) θ₀ = 0) :
    let S_max := rtbpOrbitSMax μ n L θ₀
    let T := rtbpOrbitTime μ n L θ₀
    let C := 3 * μ + L * (n : ℝ) ^ (2 / 3 : ℝ) * (1 - μ) ^ (2 / 3 : ℝ)
    let w := rtbpOrbitLC μ n L θ₀
    let w' := rtbpOrbitVelLC μ n L θ₀
    let q := rtbpOrbitFromAngle μ n L θ₀
    0 < S_max ∧
      Dynamics.IsRTBPLeviCivitaSolutionOn μ C (Icc 0 S_max) w ∧
      (∀ s ∈ Icc 0 S_max, HasDerivWithinAt w (w' s) (Icc 0 S_max) s) ∧
      w 0 = 0 ∧ w S_max = 0 ∧ (∀ s ∈ Ioo 0 S_max, w s ≠ 0) ∧
      w' 0 = Dynamics.planarVec (2 * √(2 * (1 - μ)) * Real.cos θ₀)
        (2 * √(2 * (1 - μ)) * Real.sin θ₀) ∧
      0 < T ∧
      IsRTBP_nEC_Orbit μ n C T q ∧
      (∀ s ∈ Icc 0 S_max,
        q (Dynamics.leviCivitaPushTime w s) =
          Dynamics.rtbpPrimary1 μ + Dynamics.leviCivitaSq (w s) ∧
        ‖q (Dynamics.leviCivitaPushTime w s) - Dynamics.rtbpPrimary1 μ‖ = ‖w s‖ ^ 2) := by
  obtain ⟨hL_pos, _, hξ0, hξm, _, _, _⟩ := xi_inv_sqrt_spec hL
  obtain ⟨hT_oo, _, hsolU, _, hinit, hcol0, hcol1, _, hno_int, hcard⟩ :=
    fullEjectionRTBP_n_ec_of_angMomFn_eq_zero hμ hn hξ0 hξm hang
  have hfwd := isRTBPLeviCivitaSolutionOn_scaleToLeviCivitaRTBP hμ hn hL_pos hT_oo.1.le hsolU hinit
  have h1m : 0 < 1 - μ := sub_pos.mpr hμ.2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hS_pos : 0 < rtbpOrbitSMax μ n L θ₀ := by
    rw [rtbpOrbitSMax_def]; exact mul_pos (by positivity) hT_oo.1
  have hwS : rtbpOrbitLC μ n L θ₀ (rtbpOrbitSMax μ n L θ₀) = 0 :=
    (hfwd.2.2.2.2.2.1).mpr ⟨hcol0, hcol1⟩
  have hne : ∀ s ∈ Ioo 0 (rtbpOrbitSMax μ n L θ₀), rtbpOrbitLC μ n L θ₀ s ≠ 0 :=
    (hfwd.2.2.2.2.2.2.1).mpr fun T hT ↦ (hno_int T hT).2
  have hpush := hfwd.1.pushOrbit_collision hS_pos hfwd.2.2.2.1 hwS hne
  have hcard_q : Nat.card {t : ℝ | t ∈ Ioo 0 (rtbpOrbitTime μ n L θ₀) ∧
      IsLocalMax (fun τ ↦ ‖rtbpOrbitFromAngle μ n L θ₀ τ - Dynamics.rtbpPrimary1 μ‖) t} = n := by
    rw [rtbpOrbitFromAngle_def, rtbpOrbitTime_def, rtbpOrbitLC_def, rtbpOrbitSMax_def,
      hpush.2.2.2.2.2.2.2.2, hfwd.2.2.2.2.2.2.2]
    exact hcard
  exact ⟨hS_pos, hfwd.1, hfwd.2.1, hfwd.2.2.2.1, hwS, hne, hfwd.2.2.2.2.1, hpush.1,
    ⟨hpush.1, hpush.2.1, hpush.2.2.1, hpush.2.2.2.1, hpush.2.2.2.2.1, hpush.2.2.2.2.2.1,
      hpush.2.2.2.2.2.2.1, hcard_q⟩, hpush.2.2.2.2.2.2.2.1⟩

/-- Forward Hill specification: at any zero `θ₀` of `angMomFnHill n (1 / √L)` (`1 ≤ n`,
`uniformLHat ≤ L`), `hillOrbitLC` pushes forward to a genuine `IsHill_nEC_Orbit`
`hillOrbitFromAngle n L θ₀` with Jacobi constant `K = L n^(2/3)`. -/
theorem hillOrbitLC_spec_of_angMomFn_eq_zero {L : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hL : uniformLHat ≤ L) {θ₀ : ℝ}
    (hang : angMomFnHill n (1 / √L) θ₀ = 0) :
    let S_max := hillOrbitSMax n L θ₀
    let T := hillOrbitTime n L θ₀
    let K := L * (n : ℝ) ^ (2 / 3 : ℝ)
    let w := hillOrbitLC n L θ₀
    let w' := hillOrbitVelLC n L θ₀
    let q := hillOrbitFromAngle n L θ₀
    0 < S_max ∧
      Dynamics.IsHillLeviCivitaSolutionOn K (Icc 0 S_max) w ∧
      (∀ s ∈ Icc 0 S_max, HasDerivWithinAt w (w' s) (Icc 0 S_max) s) ∧
      w 0 = 0 ∧ w S_max = 0 ∧ (∀ s ∈ Ioo 0 S_max, w s ≠ 0) ∧
      w' 0 = Dynamics.planarVec (2 * √2 * Real.cos θ₀) (2 * √2 * Real.sin θ₀) ∧
      0 < T ∧
      IsHill_nEC_Orbit n K T q ∧
      (∀ s ∈ Icc 0 S_max,
        q (Dynamics.leviCivitaPushTime w s) = Dynamics.leviCivitaSq (w s) ∧
        ‖q (Dynamics.leviCivitaPushTime w s)‖ = ‖w s‖ ^ 2) := by
  obtain ⟨hL_pos, _, hξ0, hξm, _, _, _⟩ := xi_inv_sqrt_spec hL
  obtain ⟨hT_oo, _, hsolU, _, hinit, hcol0, hcol1, _, hno_int, hcard⟩ :=
    fullEjectionHill_n_ec_of_angMomFn_eq_zero hn hξ0 hξm hang
  have hfwd := isHillLeviCivitaSolutionOn_scaleToLeviCivitaHill hn hL_pos hT_oo.1.le hsolU hinit
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hS_pos : 0 < hillOrbitSMax n L θ₀ := by
    rw [hillOrbitSMax_def]; exact mul_pos (by positivity) hT_oo.1
  have hwS : hillOrbitLC n L θ₀ (hillOrbitSMax n L θ₀) = 0 :=
    (hfwd.2.2.2.2.2.1).mpr ⟨hcol0, hcol1⟩
  have hne : ∀ s ∈ Ioo 0 (hillOrbitSMax n L θ₀), hillOrbitLC n L θ₀ s ≠ 0 :=
    (hfwd.2.2.2.2.2.2.1).mpr fun T hT ↦ (hno_int T hT).2
  have hpush := hfwd.1.pushOrbit_collision hS_pos hfwd.2.2.2.1 hwS hne
  have hcard_q : Nat.card {t : ℝ | t ∈ Ioo 0 (hillOrbitTime n L θ₀) ∧
      IsLocalMax (fun τ ↦ ‖hillOrbitFromAngle n L θ₀ τ‖) t} = n := by
    rw [hillOrbitFromAngle_def, hillOrbitTime_def, hillOrbitLC_def, hillOrbitSMax_def,
      hpush.2.2.2.2.2.2.2.2, hfwd.2.2.2.2.2.2.2]
    exact hcard
  exact ⟨hS_pos, hfwd.1, hfwd.2.1, hfwd.2.2.2.1, hwS, hne, hfwd.2.2.2.2.1, hpush.1,
    ⟨hpush.1, hpush.2.1, hpush.2.2.1, hpush.2.2.2.1, hpush.2.2.2.2.1, hpush.2.2.2.2.2.1,
      hpush.2.2.2.2.2.2.1, hcard_q⟩, hpush.2.2.2.2.2.2.2.1⟩

/-! ### 4. Reverse classification: every synodic $n$-EC orbit coincides with one of the 4 roots -/

/-- **Unconditional RTBP exactness**: for `μ ∈ (0, 1)`, `1 ≤ n`, `uniformLHat ≤ L`, and
`C = 3μ + L n^(2/3) (1 - μ)^(2/3)`, every genuine synodic $n$-EC orbit `(T, q)` coincides on
`[0, T]` with one of the four canonical root trajectories `rtbpOrbitFromAngle μ n L (rtbpRootAngle
μ n L m)`. -/
theorem eqOn_rtbpOrbitFromAngle_of_isRTBP_nEC_Orbit {μ L T : ℝ} {n : ℕ}
    {q : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) (hL : uniformLHat ≤ L)
    (horb : IsRTBP_nEC_Orbit μ n (3 * μ + L * (n : ℝ) ^ (2 / 3 : ℝ) * (1 - μ) ^ (2 / 3 : ℝ)) T q) :
    ∃ m : Fin 4,
      T = rtbpOrbitTime μ n L (rtbpRootAngle μ n L m) ∧
        EqOn q (rtbpOrbitFromAngle μ n L (rtbpRootAngle μ n L m)) (Icc 0 T) := by
  obtain ⟨hL_pos, _, hξ0, hξm, hξt, hξp, hξ5⟩ := xi_inv_sqrt_spec hL
  obtain ⟨hT, hqc, hq0, hqT, _, hsolq, hjac, hcard_q⟩ := horb
  obtain ⟨S_max, hS_pos, θ₀, hθ₀, w, w', hr2, hdw, hdw', _, _, hw0, hwS, _, hw'0, hT_eq, hq_push,
      hcard_w⟩ :=
    Dynamics.exists_isRTBPLeviCivitaSolutionOn_of_collision hμ.2 hT hqc hq0 hqT hsolq hjac
  have h1m : 0 < 1 - μ := sub_pos.mpr hμ.2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let σ : ℝ := (n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L * (1 - μ) ^ (1 / 3 : ℝ))
  let β : ℝ := 2 * √L * (1 - μ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hσβ : σ * β = 1 := by
    dsimp [σ, β]
    field_simp [(Real.sqrt_pos.mpr hL_pos).ne', (Real.rpow_pos_of_pos h1m _).ne',
      (Real.rpow_pos_of_pos hn_pos _).ne']
  have hβσ : β * σ = 1 := by rw [mul_comm, hσβ]
  let T_col : ℝ := β * S_max
  have hT_col_pos : 0 < T_col := mul_pos hβ_pos hS_pos
  have hS_eq : σ * T_col = S_max := by dsimp [T_col]; rw [← mul_assoc, hσβ, one_mul]
  have hS_eq' : (n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L * (1 - μ) ^ (1 / 3 : ℝ)) * T_col = S_max := hS_eq
  have hrev := isScaledRTBPSolutionOn_scaleFromLeviCivitaRTBP hμ hn hL_pos (T_max := T_col)
    (fun s hs ↦ hr2 s (hS_eq' ▸ hs))
    (fun s hs ↦ by rw [hS_eq'] at hs ⊢; exact hdw s hs)
    (fun s hs ↦ by rw [hS_eq'] at hs ⊢; exact hdw' s hs) hw0 hw'0
  set U_any := scaleFromLeviCivitaRTBP μ n L w w'
  set U_ref := fullEjectionRTBP μ n (1 / √L) θ₀
  have heqU := eqOn_of_isScaledRTBPSolutionOn hμ hn hξ5 (by positivity : 0 < 2 * Real.pi)
    hT_col_pos (isScaledRTBPSolutionOn_fullEjectionRTBP hμ hn hξp θ₀)
    (fullEjectionRTBP_box_bounds hμ hn hξp θ₀) hrev.1
    (by rw [hrev.2.1, fullEjectionRTBP_zero_time, scaledEjectionInit_def])
  have hU_col0 : U_any T_col 0 = 0 ∧ U_any T_col 1 = 0 := hrev.2.2.1.mp (hS_eq ▸ hwS)
  have hcard_U : Nat.card {T : ℝ | T ∈ Ioo 0 T_col ∧
      IsLocalMax (fun τ ↦ U_any τ 0 ^ 2 + U_any τ 1 ^ 2) T} = n := by
    have hcard_rev := hrev.2.2.2.2
    change Nat.card {s : ℝ | s ∈ Ioo 0 (σ * T_col) ∧ IsLocalMax (fun τ ↦ ‖w τ‖ ^ 2) s} =
      Nat.card {T : ℝ | T ∈ Ioo 0 T_col ∧
        IsLocalMax (fun τ ↦ U_any τ 0 ^ 2 + U_any τ 1 ^ 2) T} at hcard_rev
    rw [hS_eq] at hcard_rev
    exact hcard_rev.symm.trans (hcard_w.trans hcard_q)
  have hnth := eq_nth_min_of_first_collision_rtbp hμ hn hξt θ₀ T_col
    (fun hle ↦ by
      have hmin : T_col ∈ Icc 0 (min T_col (2 * Real.pi)) :=
        ⟨hT_col_pos.le, le_min le_rfl hle⟩
      rw [scaledSqDist_def, ← heqU T_col hmin, hU_col0.1, hU_col0.2]; ring)
    (fun τ hτ ↦ by rw [heqU τ (Ioo_subset_Icc_self hτ), scaledSqDist_def]) hcard_U
  have hT_col_eq : T_col = tStarRTBP μ n (1 / √L) θ₀ := hnth.2.2.2.1
  have hT_col_lt : T_col < 2 * Real.pi := hnth.2.2.1
  have hU_ref_col : U_ref T_col = U_any T_col :=
    (heqU T_col ⟨hT_col_pos.le, le_min le_rfl hT_col_lt.le⟩).symm
  have hang : angMomFnRTBP μ n (1 / √L) θ₀ = 0 := by
    rw [angMomFnRTBP_def, angMom_def, ← hT_col_eq, show fullEjectionRTBP μ n (1 / √L) θ₀ T_col =
      U_ref T_col from rfl, hU_ref_col, hU_col0.1, hU_col0.2]
    ring
  have hspec := angMomFnRTBP_roots_Ico_zero_pi_spec hμ hn hξ0 hξm
  have hmem : θ₀ ∈ range (perturbedSinFourRootIco (angMomFnRTBP μ n (1 / √L))) := by
    rw [← hspec.2.2]; exact ⟨hθ₀, hang⟩
  rcases hmem with ⟨m, rfl⟩
  have hS_max_eq : S_max = rtbpOrbitSMax μ n L (rtbpRootAngle μ n L m) := by
    rw [rtbpOrbitSMax_def, rtbpRootAngle_def, ← hT_col_eq]; exact hS_eq.symm
  have hw_eq : ∀ s ∈ Icc 0 S_max,
      w s = rtbpOrbitLC μ n L (rtbpRootAngle μ n L m) s := fun s hs ↦ by
    have hβs : β * s ∈ Icc 0 (min T_col (2 * Real.pi)) :=
      ⟨mul_nonneg hβ_pos.le hs.1,
        le_min ((mul_le_mul_of_nonneg_left hs.2 hβ_pos.le).trans_eq rfl)
          ((mul_le_mul_of_nonneg_left hs.2 hβ_pos.le).trans hT_col_lt.le)⟩
    have hl := scaleToLeviCivitaRTBP_scaleFromLeviCivitaRTBP hμ hn hL_pos w w' s
    change scaleToLeviCivitaRTBP μ n L U_any s = w s at hl
    rw [← hl, rtbpOrbitLC_def, rtbpRootAngle_def, scaleToLeviCivitaRTBP_def,
      scaleToLeviCivitaRTBP_def]
    congr 1 <;> congr 1
    · exact congrFun (heqU _ hβs) 0
    · exact congrFun (heqU _ hβs) 1
  obtain ⟨hT_c, hq_c⟩ := rtbpPushOrbit_congr (μ := μ) hS_pos.le hw_eq
  refine ⟨m, ?_, ?_⟩
  · rw [← hT_eq, hT_c, rtbpOrbitTime_def, hS_max_eq]
  · intro t ht
    have ht' : t ∈ Icc 0 (Dynamics.leviCivitaPushTime
        (rtbpOrbitLC μ n L (rtbpRootAngle μ n L m)) S_max) := by
      rwa [← hT_c, hT_eq]
    rw [← hq_push t ht, rtbpOrbitFromAngle_def, ← hS_max_eq]
    exact hq_c ht'

/-- **Unconditional Hill exactness**: for `1 ≤ n`, `uniformLHat ≤ L`, and `K = L n^(2/3)`, every
genuine synodic Hill $n$-EC orbit `(T, q)` coincides on `[0, T]` with one of the four canonical root
trajectories `hillOrbitFromAngle n L (hillRootAngle n L m)`. -/
theorem eqOn_hillOrbitFromAngle_of_isHill_nEC_Orbit {L T : ℝ} {n : ℕ}
    {q : ℝ → EuclideanSpace ℝ (Fin 2)} (hn : 1 ≤ n) (hL : uniformLHat ≤ L)
    (horb : IsHill_nEC_Orbit n (L * (n : ℝ) ^ (2 / 3 : ℝ)) T q) :
    ∃ m : Fin 4,
      T = hillOrbitTime n L (hillRootAngle n L m) ∧
        EqOn q (hillOrbitFromAngle n L (hillRootAngle n L m)) (Icc 0 T) := by
  obtain ⟨hL_pos, _, hξ0, hξm, hξt, hξp, hξ5⟩ := xi_inv_sqrt_spec hL
  obtain ⟨hT, hqc, hq0, hqT, _, hsolq, hjac, hcard_q⟩ := horb
  obtain ⟨S_max, hS_pos, θ₀, hθ₀, w, w', hdw, hdw', _, _, hw0, hwS, _, hw'0, hT_eq, hq_push,
      hcard_w⟩ :=
    Dynamics.exists_isHillLeviCivitaSolutionOn_of_collision hT hqc hq0 hqT hsolq hjac
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let σ : ℝ := (n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L)
  let β : ℝ := 2 * √L / (n : ℝ) ^ (2 / 3 : ℝ)
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hσβ : σ * β = 1 := by
    dsimp [σ, β]
    field_simp [(Real.sqrt_pos.mpr hL_pos).ne', (Real.rpow_pos_of_pos hn_pos _).ne']
  have hβσ : β * σ = 1 := by rw [mul_comm, hσβ]
  let T_col : ℝ := β * S_max
  have hT_col_pos : 0 < T_col := mul_pos hβ_pos hS_pos
  have hS_eq : σ * T_col = S_max := by dsimp [T_col]; rw [← mul_assoc, hσβ, one_mul]
  have hS_eq' : (n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L) * T_col = S_max := hS_eq
  have hrev := isScaledHillSolutionOn_scaleFromLeviCivitaHill hn hL_pos (T_max := T_col)
    (fun s hs ↦ by rw [hS_eq'] at hs ⊢; exact hdw s hs)
    (fun s hs ↦ by rw [hS_eq'] at hs ⊢; exact hdw' s hs) hw0 hw'0
  set U_any := scaleFromLeviCivitaHill n L w w'
  set U_ref := fullEjectionHill n (1 / √L) θ₀
  have heqU := eqOn_of_isScaledHillSolutionOn hn hξ5 (by positivity : 0 < 2 * Real.pi)
    hT_col_pos (isScaledHillSolutionOn_fullEjectionHill hn hξp θ₀)
    (fullEjectionHill_box_bounds hn hξp θ₀) hrev.1
    (by rw [hrev.2.1, fullEjectionHill_zero_time, scaledEjectionInit_def])
  have hU_col0 : U_any T_col 0 = 0 ∧ U_any T_col 1 = 0 := hrev.2.2.1.mp (hS_eq ▸ hwS)
  have hcard_U : Nat.card {T : ℝ | T ∈ Ioo 0 T_col ∧
      IsLocalMax (fun τ ↦ U_any τ 0 ^ 2 + U_any τ 1 ^ 2) T} = n := by
    have hcard_rev := hrev.2.2.2.2
    change Nat.card {s : ℝ | s ∈ Ioo 0 (σ * T_col) ∧ IsLocalMax (fun τ ↦ ‖w τ‖ ^ 2) s} =
      Nat.card {T : ℝ | T ∈ Ioo 0 T_col ∧
        IsLocalMax (fun τ ↦ U_any τ 0 ^ 2 + U_any τ 1 ^ 2) T} at hcard_rev
    rw [hS_eq] at hcard_rev
    exact hcard_rev.symm.trans (hcard_w.trans hcard_q)
  have hnth := eq_nth_min_of_first_collision_hill hn hξt θ₀ T_col
    (fun hle ↦ by
      have hmin : T_col ∈ Icc 0 (min T_col (2 * Real.pi)) :=
        ⟨hT_col_pos.le, le_min le_rfl hle⟩
      rw [scaledSqDist_def, ← heqU T_col hmin, hU_col0.1, hU_col0.2]; ring)
    (fun τ hτ ↦ by rw [heqU τ (Ioo_subset_Icc_self hτ), scaledSqDist_def]) hcard_U
  have hT_col_eq : T_col = tStarHill n (1 / √L) θ₀ := hnth.2.2.2.1
  have hT_col_lt : T_col < 2 * Real.pi := hnth.2.2.1
  have hU_ref_col : U_ref T_col = U_any T_col :=
    (heqU T_col ⟨hT_col_pos.le, le_min le_rfl hT_col_lt.le⟩).symm
  have hang : angMomFnHill n (1 / √L) θ₀ = 0 := by
    rw [angMomFnHill_def, angMom_def, ← hT_col_eq, show fullEjectionHill n (1 / √L) θ₀ T_col =
      U_ref T_col from rfl, hU_ref_col, hU_col0.1, hU_col0.2]
    ring
  have hspec := angMomFnHill_roots_Ico_zero_pi_spec hn hξ0 hξm
  have hmem : θ₀ ∈ range (perturbedSinFourRootIco (angMomFnHill n (1 / √L))) := by
    rw [← hspec.2.2]; exact ⟨hθ₀, hang⟩
  rcases hmem with ⟨m, rfl⟩
  have hS_max_eq : S_max = hillOrbitSMax n L (hillRootAngle n L m) := by
    rw [hillOrbitSMax_def, hillRootAngle_def, ← hT_col_eq]; exact hS_eq.symm
  have hw_eq : ∀ s ∈ Icc 0 S_max,
      w s = hillOrbitLC n L (hillRootAngle n L m) s := fun s hs ↦ by
    have hβs : β * s ∈ Icc 0 (min T_col (2 * Real.pi)) :=
      ⟨mul_nonneg hβ_pos.le hs.1,
        le_min ((mul_le_mul_of_nonneg_left hs.2 hβ_pos.le).trans_eq rfl)
          ((mul_le_mul_of_nonneg_left hs.2 hβ_pos.le).trans hT_col_lt.le)⟩
    have hl := scaleToLeviCivitaHill_scaleFromLeviCivitaHill hn hL_pos w w' s
    change scaleToLeviCivitaHill n L U_any s = w s at hl
    rw [← hl, hillOrbitLC_def, hillRootAngle_def, scaleToLeviCivitaHill_def,
      scaleToLeviCivitaHill_def]
    congr 1 <;> congr 1
    · exact congrFun (heqU _ hβs) 0
    · exact congrFun (heqU _ hβs) 1
  obtain ⟨hT_c, hq_c⟩ := hillPushOrbit_congr hS_pos.le hw_eq
  refine ⟨m, ?_, ?_⟩
  · rw [← hT_eq, hT_c, hillOrbitTime_def, hS_max_eq]
  · intro t ht
    have ht' : t ∈ Icc 0 (Dynamics.leviCivitaPushTime
        (hillOrbitLC n L (hillRootAngle n L m)) S_max) := by
      rwa [← hT_c, hT_eq]
    rw [← hq_push t ht, hillOrbitFromAngle_def, ← hS_max_eq]
    exact hq_c ht'

/-! ### 5. Bidirectional Lemma 1 and $n$-EC characterizations -/

private lemma tStar_window_subset_Ioo_two_pi {n : ℕ} (hn : 1 ≤ n) :
    Icc (Real.pi - Real.pi / (12 * (n : ℝ))) (Real.pi + Real.pi / (12 * (n : ℝ))) ⊆
      Ioo 0 (2 * Real.pi) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hw : Real.pi / (12 * (n : ℝ)) ≤ Real.pi / 12 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  exact fun _ ht ↦ ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩

private lemma tStar_mem_Ioo_two_pi {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : t ∈ Ioo (Real.pi - Real.pi / (12 * (n : ℝ)))
      (Real.pi + Real.pi / (12 * (n : ℝ)))) :
    t ∈ Ioo 0 (2 * Real.pi) :=
  tStar_window_subset_Ioo_two_pi hn (Ioo_subset_Icc_self ht)

private lemma secondDeriv_nonneg_near_pi {n : ℕ} {α ξ t R'' : ℝ}
    (hn : 1 ≤ n) (_hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hξ : |ξ| ≤ xiTimeMax)
    (ht : t ∈ Ioo (Real.pi - Real.pi / (12 * (n : ℝ)))
      (Real.pi + Real.pi / (12 * (n : ℝ))))
    (hR'' : |R'' - 2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * t)| ≤
      (n : ℝ) ^ 2 * (radApproxConst2 * α * |ξ| ^ 6)) :
    0 ≤ R'' := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have harg : 2 * (n : ℝ) * t =
      2 * (n : ℝ) * (t - Real.pi) + ((2 * n : ℕ) : ℝ) * Real.pi := by push_cast; ring
  have ht_abs : |2 * (n : ℝ) * (t - Real.pi)| ≤ Real.pi / 3 := by
    have h1 : -(Real.pi / (12 * (n : ℝ))) ≤ t - Real.pi := by linarith [ht.1]
    have h2 : t - Real.pi ≤ Real.pi / (12 * (n : ℝ)) := by linarith [ht.2]
    have h3 : 2 * (n : ℝ) * (Real.pi / (12 * (n : ℝ))) = Real.pi / 6 := by
      field_simp [hn_pos.ne']; ring
    rw [abs_le]
    have hm1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (n : ℝ))
    have hm2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * (n : ℝ))
    constructor <;> linarith [Real.pi_pos]
  have hcos : 1 / 2 ≤ Real.cos (2 * (n : ℝ) * t) := by
    rw [harg, Real.cos_add_nat_mul_pi, pow_mul, neg_one_sq, one_pow, one_mul,
      ← Real.cos_abs (2 * (n : ℝ) * (t - Real.pi))]
    have hmono := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith [Real.pi_pos]) ht_abs
    rwa [Real.cos_pi_div_three] at hmono
  have hξ6 : |ξ| ^ 6 ≤ (1 / 200 : ℝ) ^ 6 :=
    pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq xiTimeMax_def) 6
  have hrc2 : radApproxConst2 * α * |ξ| ^ 6 ≤ 1 / 2 := by
    rw [radApproxConst2_def]
    have h1 : 100000000000 * α ≤ 100000000000 := by nlinarith
    have hm := mul_le_mul h1 hξ6 (by positivity) (by positivity)
    linarith
  have hlow := (abs_le.mp hR'').1
  have h1 : (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * t) := by
    nlinarith [sq_nonneg (n : ℝ)]
  have h2 : (n : ℝ) ^ 2 * (radApproxConst2 * α * |ξ| ^ 6) ≤ (n : ℝ) ^ 2 / 2 := by
    nlinarith [sq_nonneg (n : ℝ)]
  linarith [sq_nonneg (n : ℝ)]

private lemma isLocalMin_of_zero_deriv_nonneg_secondDeriv {g g' g'' : ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Ioo a b) (hsub : Icc a b ⊆ Ioo 0 (2 * Real.pi))
    (hg : ∀ T ∈ Ioo 0 (2 * Real.pi), HasDerivAt g (g' T) T)
    (hg' : ∀ T ∈ Ioo 0 (2 * Real.pi), HasDerivAt g' (g'' T) T)
    (hg't : g' t = 0)
    (hg'' : ∀ T ∈ Ioo a b, 0 ≤ g'' T) :
    IsLocalMin g t := by
  have hg_cont : ContinuousOn g (Ioo a b) := fun T hT ↦
    (hg T (hsub (Ioo_subset_Icc_self hT))).continuousAt.continuousWithinAt
  have hg'_cont : ContinuousOn g' (Ioo a b) := fun T hT ↦
    (hg' T (hsub (Ioo_subset_Icc_self hT))).continuousAt.continuousWithinAt
  have hmono' : MonotoneOn g' (Ioo a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo a b) hg'_cont
      (by rw [isOpen_Ioo.interior_eq]
          exact fun T hT ↦ (hg' T (hsub (Ioo_subset_Icc_self hT))).hasDerivWithinAt)
      (by rw [isOpen_Ioo.interior_eq]; exact hg'')
  refine Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun T hT ↦ ?_
  change g t ≤ g T
  rcases le_total T t with hTt | htT
  · have hsubTt : Icc T t ⊆ Ioo a b := fun u hu ↦ ⟨hT.1.trans_le hu.1, hu.2.trans_lt ht.2⟩
    have hanti : AntitoneOn g (Icc T t) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc T t) (hg_cont.mono hsubTt)
        (by rw [interior_Icc]
            exact fun u hu ↦ (hg u (hsub (Ioo_subset_Icc_self
              (hsubTt (Ioo_subset_Icc_self hu))))).hasDerivWithinAt)
        (by rw [interior_Icc]
            intro u hu
            rw [← hg't]
            exact hmono' (hsubTt (Ioo_subset_Icc_self hu)) ht hu.2.le)
    exact hanti (left_mem_Icc.mpr hTt) (right_mem_Icc.mpr hTt) hTt
  · have hsubtT : Icc t T ⊆ Ioo a b := fun u hu ↦ ⟨ht.1.trans_le hu.1, hu.2.trans_lt hT.2⟩
    have hmono : MonotoneOn g (Icc t T) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t T) (hg_cont.mono hsubtT)
        (by rw [interior_Icc]
            exact fun u hu ↦ (hg u (hsub (Ioo_subset_Icc_self
              (hsubtT (Ioo_subset_Icc_self hu))))).hasDerivWithinAt)
        (by rw [interior_Icc]
            intro u hu
            rw [← hg't]
            exact hmono' ht (hsubtT (Ioo_subset_Icc_self hu)) hu.1.le)
    exact hmono (left_mem_Icc.mpr htT) (right_mem_Icc.mpr htT) htT

private lemma sundmanInv_leviCivitaPushTime_eq_self {S_max : ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} (hS : 0 < S_max)
    (hw_cont : ContinuousOn w (Icc 0 S_max)) (hwS : w S_max ≠ 0) :
    Dynamics.sundmanInv (fun u ↦ 4 * ‖w u‖ ^ 2) S_max
      (Dynamics.leviCivitaPushTime w S_max) = S_max := by
  let g : ℝ → ℝ := fun u ↦ 4 * ‖w u‖ ^ 2
  have hg_cont : ContinuousOn g (Icc 0 S_max) := continuousOn_const.mul (hw_cont.norm.pow 2)
  have hg_nn : ∀ u, 0 ≤ g u := fun u ↦ by dsimp [g]; positivity
  have hgS : 0 < g S_max := by dsimp [g]; positivity [norm_pos_iff.mpr hwS]
  have hs_lt : ∀ s ∈ Ico 0 S_max,
      Dynamics.sundmanTime g s < Dynamics.sundmanTime g S_max := fun s hs ↦ by
    rw [Dynamics.sundmanTime_def, Dynamics.sundmanTime_def]
    have hi1 : IntervalIntegrable g MeasureTheory.volume 0 s :=
      (hg_cont.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2.le))
        |>.intervalIntegrable
    have hi2 : IntervalIntegrable g MeasureTheory.volume s S_max :=
      (hg_cont.mono (by rw [uIcc_of_le hs.2.le]; exact Icc_subset_Icc_left hs.1))
        |>.intervalIntegrable
    have hpos : 0 < ∫ u in s..S_max, g u :=
      intervalIntegral.integral_pos hs.2 (hg_cont.mono (Icc_subset_Icc_left hs.1))
        (fun x _ ↦ hg_nn x) ⟨S_max, right_mem_Icc.mpr hs.2.le, hgS⟩
    linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  rw [Dynamics.leviCivitaPushTime_def, Dynamics.sundmanInv_def]
  have hset : {s ∈ Icc 0 S_max | Dynamics.sundmanTime g S_max ≤ Dynamics.sundmanTime g s} =
      {S_max} := by
    ext s
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hs_cc, hle⟩
      by_contra hne
      have hlt : s < S_max := lt_of_le_of_ne hs_cc.2 hne
      exact not_lt_of_ge hle (hs_lt s ⟨hs_cc.1, hlt⟩)
    · rintro rfl
      exact ⟨⟨hS.le, le_rfl⟩, le_rfl⟩
  rw [hset, csInf_singleton]

/-- **Lemma 1** (, `main.tex:645–681`), scaled RTBP return-map equivalence: for
`μ ∈ (0, 1)`, `1 ≤ n`, `|ξ| ≤ xiTimeMax`, and arbitrary `θ₀ : ℝ`, terminal primary collision at
`tStarRTBP μ n ξ θ₀` holds if and only if `angMomFnRTBP μ n ξ θ₀ = 0`. -/
theorem fullEjectionRTBP_tStar_collision_iff_angMomFn_eq_zero {μ : ℝ} {n : ℕ}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ xiTimeMax) (θ₀ : ℝ) :
    (fullEjectionRTBP μ n ξ θ₀ (tStarRTBP μ n ξ θ₀) 0 = 0 ∧
        fullEjectionRTBP μ n ξ θ₀ (tStarRTBP μ n ξ θ₀) 1 = 0) ↔
      angMomFnRTBP μ n ξ θ₀ = 0 := by
  have hξp := hξ.trans xiTimeMax_le_pertXiMax
  have hξ12 : |ξ| ≤ 1 / 12 := hξ.trans (by rw [xiTimeMax_def]; norm_num)
  have hsol := isScaledRTBPSolutionOn_fullEjectionRTBP hμ hn hξp θ₀
  have hspec := tStarRTBP_spec hμ hn hξ θ₀
  have ht_oo := tStar_mem_Ioo_two_pi hn hspec.1
  have hmin : IsLocalMin
      (fun T ↦ fullEjectionRTBP μ n ξ θ₀ T 0 ^ 2 + fullEjectionRTBP μ n ξ θ₀ T 1 ^ 2)
      (tStarRTBP μ n ξ θ₀) := by
    refine isLocalMin_of_zero_deriv_nonneg_secondDeriv hspec.1 (tStar_window_subset_Ioo_two_pi hn)
      (fun T hT ↦ by simpa only [scaledSqDist_def] using hsol.hasDerivAt_scaledSqDist_Ioo hT)
      (fun T hT ↦ hsol.hasDerivAt_scaledSqDistDeriv_Ioo hT) hspec.2.1 fun T hT ↦ ?_
    exact secondDeriv_nonneg_near_pi hn hμ.1.le hμ.2.le hξ hT
      (abs_scaledSqDistSecondDerivRTBP_fullEjectionRTBP_sub_le hμ hn hξp θ₀
        (Ioo_subset_Icc_self (tStar_mem_Ioo_two_pi hn hT)))
  have hbox : fullEjectionRTBP μ n ξ θ₀ (tStarRTBP μ n ξ θ₀) 0 ^ 2 +
      fullEjectionRTBP μ n ξ θ₀ (tStarRTBP μ n ξ θ₀) 1 ^ 2 ≤ 4 :=
    (fullEjectionRTBP_box_bounds hμ hn hξp θ₀ (tStarRTBP μ n ξ θ₀)
      (Ioo_subset_Icc_self ht_oo)).1.trans (by norm_num)
  have hiff := hsol.isLocalMin_and_angMom_eq_zero_iff_collision hμ hn hξ12 ht_oo hbox
  rw [angMomFnRTBP_def, angMom_def]
  exact ⟨fun hc ↦ (hiff.mpr hc).2, fun hang ↦ hiff.mp ⟨hmin, hang⟩⟩

/-- **Lemma 1** (, `main.tex:645–681`), scaled Hill return-map equivalence: for
`1 ≤ n`, `|ξ| ≤ xiTimeMax`, and arbitrary `θ₀ : ℝ`, terminal primary collision at
`tStarHill n ξ θ₀` holds if and only if `angMomFnHill n ξ θ₀ = 0`. -/
theorem fullEjectionHill_tStar_collision_iff_angMomFn_eq_zero {n : ℕ}
    (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ xiTimeMax) (θ₀ : ℝ) :
    (fullEjectionHill n ξ θ₀ (tStarHill n ξ θ₀) 0 = 0 ∧
        fullEjectionHill n ξ θ₀ (tStarHill n ξ θ₀) 1 = 0) ↔
      angMomFnHill n ξ θ₀ = 0 := by
  have hξp := hξ.trans xiTimeMax_le_pertXiMax
  have hξ12 : |ξ| ≤ 1 / 12 := hξ.trans (by rw [xiTimeMax_def]; norm_num)
  have hsol := isScaledHillSolutionOn_fullEjectionHill hn hξp θ₀
  have hspec := tStarHill_spec hn hξ θ₀
  have ht_oo := tStar_mem_Ioo_two_pi hn hspec.1
  have hmin : IsLocalMin
      (fun T ↦ fullEjectionHill n ξ θ₀ T 0 ^ 2 + fullEjectionHill n ξ θ₀ T 1 ^ 2)
      (tStarHill n ξ θ₀) := by
    refine isLocalMin_of_zero_deriv_nonneg_secondDeriv hspec.1 (tStar_window_subset_Ioo_two_pi hn)
      (fun T hT ↦ by simpa only [scaledSqDist_def] using hsol.hasDerivAt_scaledSqDist_Ioo hT)
      (fun T hT ↦ hsol.hasDerivAt_scaledSqDistDeriv_Ioo hT) hspec.2.1 fun T hT ↦ ?_
    refine secondDeriv_nonneg_near_pi hn (α := 1) zero_le_one le_rfl hξ hT ?_
    simpa only [mul_one] using abs_scaledSqDistSecondDerivHill_fullEjectionHill_sub_le hn hξp θ₀
      (Ioo_subset_Icc_self (tStar_mem_Ioo_two_pi hn hT))
  have hbox : fullEjectionHill n ξ θ₀ (tStarHill n ξ θ₀) 0 ^ 2 +
      fullEjectionHill n ξ θ₀ (tStarHill n ξ θ₀) 1 ^ 2 ≤ 4 :=
    (fullEjectionHill_box_bounds hn hξp θ₀ (tStarHill n ξ θ₀)
      (Ioo_subset_Icc_self ht_oo)).1.trans (by norm_num)
  have hiff := hsol.isLocalMin_and_angMom_eq_zero_iff_collision hn hξ12 ht_oo hbox
  rw [angMomFnHill_def, angMom_def]
  exact ⟨fun hc ↦ (hiff.mpr hc).2, fun hang ↦ hiff.mp ⟨hmin, hang⟩⟩

/-- **Lemma 1** (, `main.tex:645–681`), bidirectional synodic RTBP $n$-EC
characterization: for `μ ∈ (0, 1)`, `1 ≤ n`, `uniformLHat ≤ L`, and arbitrary `θ₀ : ℝ`, the
canonical trajectory `rtbpOrbitFromAngle μ n L θ₀` is a genuine synodic $n$-EC orbit at Jacobi
constant `C = 3μ + L n^(2/3) (1 - μ)^(2/3)` on `[0, rtbpOrbitTime μ n L θ₀]` if and only if
`angMomFnRTBP μ n (1 / √L) θ₀ = 0`. -/
theorem isRTBP_nEC_Orbit_rtbpOrbitFromAngle_iff_angMomFn_eq_zero {μ L : ℝ} {n : ℕ}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) (hL : uniformLHat ≤ L) (θ₀ : ℝ) :
    IsRTBP_nEC_Orbit μ n (3 * μ + L * (n : ℝ) ^ (2 / 3 : ℝ) * (1 - μ) ^ (2 / 3 : ℝ))
        (rtbpOrbitTime μ n L θ₀) (rtbpOrbitFromAngle μ n L θ₀) ↔
      angMomFnRTBP μ n (1 / √L) θ₀ = 0 := by
  refine ⟨fun horb ↦ ?_,
    fun hang ↦ (rtbpOrbitLC_spec_of_angMomFn_eq_zero hμ hn hL hang).2.2.2.2.2.2.2.2.1⟩
  by_contra hang
  obtain ⟨hL_pos, _, _, _, hξt, hξp, _⟩ := xi_inv_sqrt_spec hL
  have h1m : 0 < 1 - μ := sub_pos.mpr hμ.2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let T_col := tStarRTBP μ n (1 / √L) θ₀
  have hT_oo : T_col ∈ Ioo 0 (2 * Real.pi) :=
    tStar_mem_Ioo_two_pi hn (tStarRTBP_spec hμ hn hξt θ₀).1
  have hS_pos : 0 < rtbpOrbitSMax μ n L θ₀ := by
    rw [rtbpOrbitSMax_def]; exact mul_pos (by positivity) hT_oo.1
  have hsub : Icc 0 T_col ⊆ Icc 0 (2 * Real.pi) := fun T hT ↦ ⟨hT.1, hT.2.trans hT_oo.2.le⟩
  have hsolU := (isScaledRTBPSolutionOn_fullEjectionRTBP hμ hn hξp θ₀).mono hsub
  have hinit : fullEjectionRTBP μ n (1 / √L) θ₀ 0 = scaledEjectionInit n θ₀ := by
    rw [fullEjectionRTBP_zero_time, scaledEjectionInit_def]
  have hfwd := isRTBPLeviCivitaSolutionOn_scaleToLeviCivitaRTBP hμ hn hL_pos hT_oo.1.le hsolU hinit
  have hne_col : ¬(fullEjectionRTBP μ n (1 / √L) θ₀ T_col 0 = 0 ∧
      fullEjectionRTBP μ n (1 / √L) θ₀ T_col 1 = 0) :=
    (fullEjectionRTBP_tStar_collision_iff_angMomFn_eq_zero hμ hn hξt θ₀).not.mpr hang
  have hwS_ne : rtbpOrbitLC μ n L θ₀ (rtbpOrbitSMax μ n L θ₀) ≠ 0 := by
    rw [rtbpOrbitLC_def, rtbpOrbitSMax_def]
    exact (hfwd.2.2.2.2.2.1).not.mpr hne_col
  have hw_cont : ContinuousOn (rtbpOrbitLC μ n L θ₀) (Icc 0 (rtbpOrbitSMax μ n L θ₀)) := by
    rw [rtbpOrbitLC_def, rtbpOrbitSMax_def]
    exact hfwd.1.continuousOn
  have hinv := sundmanInv_leviCivitaPushTime_eq_self hS_pos hw_cont hwS_ne
  have hqT : rtbpOrbitFromAngle μ n L θ₀ (rtbpOrbitTime μ n L θ₀) = Dynamics.rtbpPrimary1 μ :=
    horb.2.2.2.1
  rw [rtbpOrbitFromAngle_def, rtbpOrbitTime_def, Dynamics.rtbpLeviCivitaPushOrbit_def, hinv]
    at hqT
  exact hwS_ne ((Dynamics.leviCivitaSq_eq_zero_iff _).mp (add_eq_left.mp hqT))

/-- **Lemma 1** (, `main.tex:645–681`), bidirectional synodic Hill $n$-EC
characterization: for `1 ≤ n`, `uniformLHat ≤ L`, and arbitrary `θ₀ : ℝ`, the canonical
trajectory `hillOrbitFromAngle n L θ₀` is a genuine synodic Hill $n$-EC orbit at Jacobi constant
`K = L n^(2/3)` on `[0, hillOrbitTime n L θ₀]` if and only if
`angMomFnHill n (1 / √L) θ₀ = 0`. -/
theorem isHill_nEC_Orbit_hillOrbitFromAngle_iff_angMomFn_eq_zero {L : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hL : uniformLHat ≤ L) (θ₀ : ℝ) :
    IsHill_nEC_Orbit n (L * (n : ℝ) ^ (2 / 3 : ℝ))
        (hillOrbitTime n L θ₀) (hillOrbitFromAngle n L θ₀) ↔
      angMomFnHill n (1 / √L) θ₀ = 0 := by
  refine ⟨fun horb ↦ ?_,
    fun hang ↦ (hillOrbitLC_spec_of_angMomFn_eq_zero hn hL hang).2.2.2.2.2.2.2.2.1⟩
  by_contra hang
  obtain ⟨hL_pos, _, _, _, hξt, hξp, _⟩ := xi_inv_sqrt_spec hL
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let T_col := tStarHill n (1 / √L) θ₀
  have hT_oo : T_col ∈ Ioo 0 (2 * Real.pi) :=
    tStar_mem_Ioo_two_pi hn (tStarHill_spec hn hξt θ₀).1
  have hS_pos : 0 < hillOrbitSMax n L θ₀ := by
    rw [hillOrbitSMax_def]; exact mul_pos (by positivity) hT_oo.1
  have hsub : Icc 0 T_col ⊆ Icc 0 (2 * Real.pi) := fun T hT ↦ ⟨hT.1, hT.2.trans hT_oo.2.le⟩
  have hsolU := (isScaledHillSolutionOn_fullEjectionHill hn hξp θ₀).mono hsub
  have hinit : fullEjectionHill n (1 / √L) θ₀ 0 = scaledEjectionInit n θ₀ := by
    rw [fullEjectionHill_zero_time, scaledEjectionInit_def]
  have hfwd := isHillLeviCivitaSolutionOn_scaleToLeviCivitaHill hn hL_pos hT_oo.1.le hsolU hinit
  have hne_col : ¬(fullEjectionHill n (1 / √L) θ₀ T_col 0 = 0 ∧
      fullEjectionHill n (1 / √L) θ₀ T_col 1 = 0) :=
    (fullEjectionHill_tStar_collision_iff_angMomFn_eq_zero hn hξt θ₀).not.mpr hang
  have hwS_ne : hillOrbitLC n L θ₀ (hillOrbitSMax n L θ₀) ≠ 0 := by
    rw [hillOrbitLC_def, hillOrbitSMax_def]
    exact (hfwd.2.2.2.2.2.1).not.mpr hne_col
  have hw_cont : ContinuousOn (hillOrbitLC n L θ₀) (Icc 0 (hillOrbitSMax n L θ₀)) := by
    rw [hillOrbitLC_def, hillOrbitSMax_def]
    exact hfwd.1.continuousOn
  have hinv := sundmanInv_leviCivitaPushTime_eq_self hS_pos hw_cont hwS_ne
  have hqT : hillOrbitFromAngle n L θ₀ (hillOrbitTime n L θ₀) = 0 := horb.2.2.2.1
  rw [hillOrbitFromAngle_def, hillOrbitTime_def, Dynamics.hillLeviCivitaPushOrbit_def, hinv]
    at hqT
  exact hwS_ne ((Dynamics.leviCivitaSq_eq_zero_iff _).mp hqT)

end

end Papers.arxiv_2203_02950
