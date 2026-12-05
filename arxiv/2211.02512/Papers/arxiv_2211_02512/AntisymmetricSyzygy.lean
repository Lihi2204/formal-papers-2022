module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Tsygvintsev, "On some collinear
   configurations in the planar three-body problem", arXiv:2211.02512 (v1),
   https://arxiv.org/abs/2211.02512v1, DOI: https://doi.org/10.1088/1361-6544/ad073d. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Sturm
public import Papers.arxiv_2211_02512.PotentialBound
public import Papers.arxiv_2211_02512.WintnerSystem

import Papers.arxiv_2211_02512.PeriodicOrbits

/-!
# Antisymmetric Configurations, Hill's Equation, and Generalised Syzygies

Antisymmetric planar three-body configurations, pairwise independence and Wintner–Conley invariance,
Hill's second-order differential equation for $\Delta_1(t)$, and Tsygvintsev's sufficient
condition guaranteeing the occurrence of a generalised syzygy within the critical time
$T(\alpha) = \pi \Sigma / \alpha^{3/2}$ for negative-energy solutions regardless of angular
momentum.

## Main declarations

- `IsAntisymmetricPair`, `isAntisymmetricPair_def`, `isAntisymmetricPair_iff`,
  `isAntisymmetricPair_iff_opposite_signs`, `isAntisymmetricPair_symm`,
  `IsAntisymmetricPair.ne`, `IsAntisymmetricPair.area_pos_ne_zero`,
  `IsAntisymmetricPair.area_vel_ne_zero`: pair-level antisymmetry condition on `(q, v)`.
- `IsAntisymmetricConfig`, `isAntisymmetricConfig_def`, `isAntisymmetricConfig_iff`,
  `not_isAntisymmetricConfig_of_isCollinearOrigin_left`,
  `not_isAntisymmetricConfig_of_isCollinearOrigin_right`: configuration-level antisymmetry and
  incompatibility with collinearity through the origin.
- `IsAntisymmetricAt`, `isAntisymmetricAt_def`, `isAntisymmetricAt_iff`,
  `IsAntisymmetricAt.not_isGeneralisedSyzygy`: trajectory-level antisymmetry at time $t_0$ and
  unconditional exclusion of generalised syzygies.
- `mul_sq_complexAreaCLM_mul_eq_posAreaDet_mul`,
  `posAreaDet_mul_lt_zero_iff_isAntisymmetricConfig`,
  `posAreaDet_mul_deriv_lt_zero_iff_isAntisymmetricAt`, `isAntisymmetricPair_iff_of_ne`,
  `isAntisymmetricConfig_iff_forall_ne`: pairwise independence under vanishing linear momenta.
- `complexAreaCLM_wintnerCoord_mul`, `isAntisymmetricPair_wintnerCoord_iff`,
  `isAntisymmetricConfig_wintnerCoord_iff`, `IsAntisymmetricAt.wintnerCoord_iff`,
  `isGeneralisedSyzygy_and_isAntisymmetricAt_wintnerCoord_iff`: invariance of generalised syzygies
  and antisymmetric configurations under passage to Wintner–Conley coordinates.
- `criticalTimeAntisymmetric`, `criticalTimeAntisymmetric_def`,
  `criticalTimeAntisymmetric_zero_mass`, `criticalTimeAntisymmetric_pos`,
  `criticalTimeAntisymmetric_ne_zero`, `rpow_div_sigmaMass_mul_criticalTimeAntisymmetric`,
  `rpow_div_sigmaMass_sq`: critical time $T(\alpha) = \pi \Sigma / \alpha^{3/2}$ and frequency
  identities.
- `hasDerivWithinAt_deriv_posAreaDet_eq_hill`, `isSturmLiouvilleSolOn_posAreaDet`: Hill's
  second-order linear ODE $\ddot \Delta_1 = (\mathrm{Tr}(A) + 2 d)\Delta_1$ and its
  `ODE.IsSturmLiouvilleSolOn` reformulation.
- `exists_mem_Ioc_isGeneralisedSyzygy_of_isAntisymmetricAt`,
  `exists_mem_Icc_isGeneralisedSyzygy_of_isAntisymmetricAt`: existence of a generalised syzygy in
  $(0, T(\alpha)]$ and $[0, T(\alpha)]$ for negative-energy solutions starting from an antisymmetric
  configuration.
- `antisymmetric_linear_witness`, `antisymmetric_negativeEnergy_initial_witness`,
  `lagrange_antisymmetric_sharpness_witness`: positive active witnesses of antisymmetric
  configurations/trajectories (including collision-free zero-linear-momentum negative-energy
  initial data) and negative hypothesis-sharpness witness via the equal-mass $\sqrt{3}$ Lagrange
  equilateral rotating orbit.

## Source correspondence

From `arxiv29sep.tex` (Section 4):
- `Def \ref{D1}`, `\eqref{cond}`: `IsAntisymmetricPair`, `IsAntisymmetricConfig`,
  `IsAntisymmetricAt`, `isAntisymmetricPair_iff_opposite_signs`,
  `IsAntisymmetricAt.not_isGeneralisedSyzygy`.
- `Prop \ref{R}`, `\eqref{formulas}`–`\eqref{r}`: `mul_sq_complexAreaCLM_mul_eq_posAreaDet_mul`,
  `posAreaDet_mul_lt_zero_iff_isAntisymmetricConfig`,
  `posAreaDet_mul_deriv_lt_zero_iff_isAntisymmetricAt`, `isAntisymmetricPair_iff_of_ne`,
  `isAntisymmetricConfig_iff_forall_ne`.
- Unlabelled Proposition (lines 637–669): `complexAreaCLM_wintnerCoord_mul`,
  `isAntisymmetricPair_wintnerCoord_iff`, `isAntisymmetricConfig_wintnerCoord_iff`,
  `IsAntisymmetricAt.wintnerCoord_iff`,
  `isGeneralisedSyzygy_and_isAntisymmetricAt_wintnerCoord_iff`.
- `\eqref{FO1}`: `criticalTimeAntisymmetric`.
- `\eqref{yu}`–`\eqref{equation}`: `hasDerivWithinAt_deriv_posAreaDet_eq_hill`,
  `isSturmLiouvilleSolOn_posAreaDet`.
- `Thm \ref{T}`: `exists_mem_Ioc_isGeneralisedSyzygy_of_isAntisymmetricAt`,
  `exists_mem_Icc_isGeneralisedSyzygy_of_isAntisymmetricAt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_02512

open Dynamics PaperLib.Dynamics

/-! ### Antisymmetric pairs, configurations, and trajectories -/

section AntisymmetricConfigs

/-- A planar three-body position-velocity pair `(q, v)` is **antisymmetric** on `(j, k)` if the
oriented parallelogram areas `complexAreaCLM (q j) (q k)` and `complexAreaCLM (v j) (v k)` have
strictly negative product. -/
noncomputable def IsAntisymmetricPair (q v : Fin 3 → ℂ) (j k : Fin 3) : Prop :=
  complexAreaCLM (q j) (q k) * complexAreaCLM (v j) (v k) < 0

lemma isAntisymmetricPair_def (q v : Fin 3 → ℂ) (j k : Fin 3) :
    IsAntisymmetricPair q v j k =
      (complexAreaCLM (q j) (q k) * complexAreaCLM (v j) (v k) < 0) := by rfl

@[simp, grind =]
lemma isAntisymmetricPair_iff {q v : Fin 3 → ℂ} {j k : Fin 3} :
    IsAntisymmetricPair q v j k ↔
      complexAreaCLM (q j) (q k) * complexAreaCLM (v j) (v k) < 0 := by rfl

/-- Equivalent characterization of `IsAntisymmetricPair` stating that `j ≠ k` and the position
and velocity oriented areas are nonzero with opposite signs. -/
theorem isAntisymmetricPair_iff_opposite_signs {q v : Fin 3 → ℂ} {j k : Fin 3} :
    IsAntisymmetricPair q v j k ↔
      j ≠ k ∧
        ((0 < complexAreaCLM (q j) (q k) ∧ complexAreaCLM (v j) (v k) < 0) ∨
          (complexAreaCLM (q j) (q k) < 0 ∧ 0 < complexAreaCLM (v j) (v k))) := by
  rw [isAntisymmetricPair_iff, mul_neg_iff]
  refine ⟨fun h ↦ ⟨fun hjk ↦ ?_, h⟩, fun ⟨_, h⟩ ↦ h⟩
  subst hjk
  simp only [complexAreaCLM_self, lt_self_iff_false, and_false, or_self] at h

/-- Symmetry of `IsAntisymmetricPair` under swapping the body indices `j` and `k`. -/
theorem isAntisymmetricPair_symm {q v : Fin 3 → ℂ} {j k : Fin 3} :
    IsAntisymmetricPair q v j k ↔ IsAntisymmetricPair q v k j := by
  rw [isAntisymmetricPair_iff, isAntisymmetricPair_iff, complexAreaCLM_swap (q k),
    complexAreaCLM_swap (v k), neg_mul_neg]

lemma IsAntisymmetricPair.ne {q v : Fin 3 → ℂ} {j k : Fin 3}
    (h : IsAntisymmetricPair q v j k) : j ≠ k :=
  (isAntisymmetricPair_iff_opposite_signs.mp h).1

lemma IsAntisymmetricPair.area_pos_ne_zero {q v : Fin 3 → ℂ} {j k : Fin 3}
    (h : IsAntisymmetricPair q v j k) : complexAreaCLM (q j) (q k) ≠ 0 := by
  rw [isAntisymmetricPair_iff] at h
  exact left_ne_zero_of_mul (ne_of_lt h)

lemma IsAntisymmetricPair.area_vel_ne_zero {q v : Fin 3 → ℂ} {j k : Fin 3}
    (h : IsAntisymmetricPair q v j k) : complexAreaCLM (v j) (v k) ≠ 0 := by
  rw [isAntisymmetricPair_iff] at h
  exact right_ne_zero_of_mul (ne_of_lt h)

/-- A planar three-body position-velocity configuration `(q, v)` is **antisymmetric** if there
exists a pair of body indices `(j, k)` on which `(q, v)` is antisymmetric. -/
noncomputable def IsAntisymmetricConfig (q v : Fin 3 → ℂ) : Prop :=
  ∃ j k : Fin 3, IsAntisymmetricPair q v j k

lemma isAntisymmetricConfig_def (q v : Fin 3 → ℂ) :
    IsAntisymmetricConfig q v = ∃ j k : Fin 3, IsAntisymmetricPair q v j k := by rfl

@[simp, grind =]
lemma isAntisymmetricConfig_iff {q v : Fin 3 → ℂ} :
    IsAntisymmetricConfig q v ↔ ∃ j k : Fin 3, IsAntisymmetricPair q v j k := by rfl

/-- A configuration whose positions are collinear with the origin cannot be antisymmetric. -/
theorem not_isAntisymmetricConfig_of_isCollinearOrigin_left {q v : Fin 3 → ℂ}
    (hq : IsCollinearOrigin q) : ¬ IsAntisymmetricConfig q v := by
  rintro ⟨j, k, hjk⟩
  exact hjk.area_pos_ne_zero (isCollinearOrigin_iff_complexAreaCLM.mp hq j k)

/-- A configuration whose velocities are collinear with the origin cannot be antisymmetric. -/
theorem not_isAntisymmetricConfig_of_isCollinearOrigin_right {q v : Fin 3 → ℂ}
    (hv : IsCollinearOrigin v) : ¬ IsAntisymmetricConfig q v := by
  rintro ⟨j, k, hjk⟩
  exact hjk.area_vel_ne_zero (isCollinearOrigin_iff_complexAreaCLM.mp hv j k)

/-- A planar three-body trajectory `z` is **antisymmetric** at time `t₀` if
`(z t₀, fun k ↦ deriv (fun u ↦ z u k) t₀)` is an antisymmetric configuration. -/
noncomputable def IsAntisymmetricAt (z : ℝ → Fin 3 → ℂ) (t₀ : ℝ) : Prop :=
  IsAntisymmetricConfig (z t₀) (fun k ↦ deriv (fun u ↦ z u k) t₀)

lemma isAntisymmetricAt_def (z : ℝ → Fin 3 → ℂ) (t₀ : ℝ) :
    IsAntisymmetricAt z t₀ =
      IsAntisymmetricConfig (z t₀) (fun k ↦ deriv (fun u ↦ z u k) t₀) := by rfl

@[simp, grind =]
lemma isAntisymmetricAt_iff {z : ℝ → Fin 3 → ℂ} {t₀ : ℝ} :
    IsAntisymmetricAt z t₀ ↔
      IsAntisymmetricConfig (z t₀) (fun k ↦ deriv (fun u ↦ z u k) t₀) := by rfl

/-- An antisymmetric trajectory instant cannot simultaneously be a generalised syzygy
(unconditionally, with no mass or momentum assumptions). -/
theorem IsAntisymmetricAt.not_isGeneralisedSyzygy {z : ℝ → Fin 3 → ℂ} {t₀ : ℝ}
    (h : IsAntisymmetricAt z t₀) : ¬ IsGeneralisedSyzygy z t₀ := by
  rw [isAntisymmetricAt_iff] at h
  rw [isGeneralisedSyzygy_iff]
  rintro (hpos | hvel)
  · exact not_isAntisymmetricConfig_of_isCollinearOrigin_left hpos h
  · exact not_isAntisymmetricConfig_of_isCollinearOrigin_right hvel h

end AntisymmetricConfigs

/-! ### Pairwise independence and Wintner–Conley coordinate invariance -/

section PairwiseIndependenceAndWintner

private lemma mul_complexAreaCLM_eq_posAreaDet (m : Fin 3 → ℝ) {q : Fin 3 → ℂ}
    (hP : linearMomentum m q = 0) :
    m 1 * m 2 * complexAreaCLM (q 1) (q 2) = posAreaDet m q ∧
      m 2 * m 0 * complexAreaCLM (q 2) (q 0) = posAreaDet m q := by
  have hw2 : wintnerCoord m q 2 = -(wintnerCoord m q 0 + wintnerCoord m q 1) :=
    wintnerCoord_two_eq_neg hP
  have h12 : m 1 * m 2 * complexAreaCLM (q 1) (q 2) =
      complexAreaCLM (wintnerCoord m q 1) (wintnerCoord m q 2) := by
    simp only [wintnerCoord_apply, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have h20 : m 2 * m 0 * complexAreaCLM (q 2) (q 0) =
      complexAreaCLM (wintnerCoord m q 2) (wintnerCoord m q 0) := by
    simp only [wintnerCoord_apply, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have h01 : complexAreaCLM (wintnerCoord m q 0) (wintnerCoord m q 1) = posAreaDet m q := by
    rw [posAreaDet_eq_complexAreaCLM]
    simp only [wintnerCoord_apply, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨?_, ?_⟩
  · rw [h12, hw2, map_neg, map_add, complexAreaCLM_self, add_zero, complexAreaCLM_swap, neg_neg,
      h01]
  · rw [h20, hw2, map_neg, map_add, neg_apply, add_apply, complexAreaCLM_self, zero_add,
      complexAreaCLM_swap, neg_neg, h01]

/-- Mass-weighted product identity relating any distinct body pair `(j, k)` to
`posAreaDet m q * posAreaDet m v` when both position and velocity linear momenta vanish. -/
theorem mul_sq_complexAreaCLM_mul_eq_posAreaDet_mul (m : Fin 3 → ℝ) {q v : Fin 3 → ℂ}
    (hPq : linearMomentum m q = 0) (hPv : linearMomentum m v = 0) {j k : Fin 3} (hjk : j ≠ k) :
    m j ^ 2 * m k ^ 2 * (complexAreaCLM (q j) (q k) * complexAreaCLM (v j) (v k)) =
      posAreaDet m q * posAreaDet m v := by
  obtain ⟨hq12, hq20⟩ := mul_complexAreaCLM_eq_posAreaDet m hPq
  obtain ⟨hv12, hv20⟩ := mul_complexAreaCLM_eq_posAreaDet m hPv
  have hq01 : m 0 * m 1 * complexAreaCLM (q 0) (q 1) = posAreaDet m q :=
    (posAreaDet_eq_complexAreaCLM m q).symm
  have hv01 : m 0 * m 1 * complexAreaCLM (v 0) (v 1) = posAreaDet m v :=
    (posAreaDet_eq_complexAreaCLM m v).symm
  fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · calc m 0 ^ 2 * m 1 ^ 2 * (complexAreaCLM (q 0) (q 1) * complexAreaCLM (v 0) (v 1))
        = (m 0 * m 1 * complexAreaCLM (q 0) (q 1)) *
            (m 0 * m 1 * complexAreaCLM (v 0) (v 1)) := by ring
      _ = posAreaDet m q * posAreaDet m v := by rw [hq01, hv01]
  · calc m 0 ^ 2 * m 2 ^ 2 * (complexAreaCLM (q 0) (q 2) * complexAreaCLM (v 0) (v 2))
        = (-(m 2 * m 0 * complexAreaCLM (q 2) (q 0))) *
            (-(m 2 * m 0 * complexAreaCLM (v 2) (v 0))) := by
            rw [complexAreaCLM_swap (q 0) (q 2), complexAreaCLM_swap (v 0) (v 2)]; ring
      _ = posAreaDet m q * posAreaDet m v := by rw [hq20, hv20, neg_mul_neg]
  · calc m 1 ^ 2 * m 0 ^ 2 * (complexAreaCLM (q 1) (q 0) * complexAreaCLM (v 1) (v 0))
        = (-(m 0 * m 1 * complexAreaCLM (q 0) (q 1))) *
            (-(m 0 * m 1 * complexAreaCLM (v 0) (v 1))) := by
            rw [complexAreaCLM_swap (q 1) (q 0), complexAreaCLM_swap (v 1) (v 0)]; ring
      _ = posAreaDet m q * posAreaDet m v := by rw [hq01, hv01, neg_mul_neg]
  · exact absurd rfl hjk
  · calc m 1 ^ 2 * m 2 ^ 2 * (complexAreaCLM (q 1) (q 2) * complexAreaCLM (v 1) (v 2))
        = (m 1 * m 2 * complexAreaCLM (q 1) (q 2)) *
            (m 1 * m 2 * complexAreaCLM (v 1) (v 2)) := by ring
      _ = posAreaDet m q * posAreaDet m v := by rw [hq12, hv12]
  · calc m 2 ^ 2 * m 0 ^ 2 * (complexAreaCLM (q 2) (q 0) * complexAreaCLM (v 2) (v 0))
        = (m 2 * m 0 * complexAreaCLM (q 2) (q 0)) *
            (m 2 * m 0 * complexAreaCLM (v 2) (v 0)) := by ring
      _ = posAreaDet m q * posAreaDet m v := by rw [hq20, hv20]
  · calc m 2 ^ 2 * m 1 ^ 2 * (complexAreaCLM (q 2) (q 1) * complexAreaCLM (v 2) (v 1))
        = (-(m 1 * m 2 * complexAreaCLM (q 1) (q 2))) *
            (-(m 1 * m 2 * complexAreaCLM (v 1) (v 2))) := by
            rw [complexAreaCLM_swap (q 2) (q 1), complexAreaCLM_swap (v 2) (v 1)]; ring
      _ = posAreaDet m q * posAreaDet m v := by rw [hq12, hv12, neg_mul_neg]
  · exact absurd rfl hjk

private lemma isAntisymmetricPair_iff_posAreaDet_mul_lt_zero {m : Fin 3 → ℝ} (hm : ∀ k, m k ≠ 0)
    {q v : Fin 3 → ℂ} (hPq : linearMomentum m q = 0) (hPv : linearMomentum m v = 0)
    {j k : Fin 3} (hjk : j ≠ k) :
    IsAntisymmetricPair q v j k ↔ posAreaDet m q * posAreaDet m v < 0 := by
  have hm_pos : 0 < m j ^ 2 * m k ^ 2 :=
    mul_pos (sq_pos_of_ne_zero (hm j)) (sq_pos_of_ne_zero (hm k))
  rw [isAntisymmetricPair_iff, ← mul_lt_mul_iff_right₀ hm_pos, mul_zero,
    mul_sq_complexAreaCLM_mul_eq_posAreaDet_mul m hPq hPv hjk]

/-- Determinant characterization of `IsAntisymmetricConfig` when all masses are nonzero and both
position and velocity linear momenta vanish. -/
theorem posAreaDet_mul_lt_zero_iff_isAntisymmetricConfig {m : Fin 3 → ℝ} (hm : ∀ k, m k ≠ 0)
    {q v : Fin 3 → ℂ} (hPq : linearMomentum m q = 0) (hPv : linearMomentum m v = 0) :
    posAreaDet m q * posAreaDet m v < 0 ↔ IsAntisymmetricConfig q v := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [isAntisymmetricConfig_iff]
    exact ⟨0, 1, (isAntisymmetricPair_iff_posAreaDet_mul_lt_zero hm hPq hPv (by decide)).mpr h⟩
  · rw [isAntisymmetricConfig_iff] at h
    obtain ⟨j, k, hjk⟩ := h
    exact (isAntisymmetricPair_iff_posAreaDet_mul_lt_zero hm hPq hPv hjk.ne).mp hjk

/-- Trajectory determinant characterization of `IsAntisymmetricAt` when all masses are nonzero
and both position and velocity linear momenta vanish at `t₀`. -/
theorem posAreaDet_mul_deriv_lt_zero_iff_isAntisymmetricAt {m : Fin 3 → ℝ} (hm : ∀ k, m k ≠ 0)
    {z : ℝ → Fin 3 → ℂ} {t₀ : ℝ} (hPz : linearMomentum m (z t₀) = 0)
    (hPv : linearMomentum m (fun k ↦ deriv (fun u ↦ z u k) t₀) = 0) :
    posAreaDet m (z t₀) * posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) t₀) < 0 ↔
      IsAntisymmetricAt z t₀ := by
  rw [isAntisymmetricAt_iff]
  exact posAreaDet_mul_lt_zero_iff_isAntisymmetricConfig hm hPz hPv

/-- Pairwise independence of the antisymmetry condition across any two distinct body pairs when
all masses are nonzero and both position and velocity linear momenta vanish. -/
theorem isAntisymmetricPair_iff_of_ne {m : Fin 3 → ℝ} (hm : ∀ k, m k ≠ 0) {q v : Fin 3 → ℂ}
    (hPq : linearMomentum m q = 0) (hPv : linearMomentum m v = 0) {j k n p : Fin 3}
    (hjk : j ≠ k) (hnp : n ≠ p) :
    IsAntisymmetricPair q v j k ↔ IsAntisymmetricPair q v n p :=
  (isAntisymmetricPair_iff_posAreaDet_mul_lt_zero hm hPq hPv hjk).trans
    (isAntisymmetricPair_iff_posAreaDet_mul_lt_zero hm hPq hPv hnp).symm

/-- When all masses are nonzero and both position and velocity linear momenta vanish, `(q, v)` is
antisymmetric if and only if every distinct pair `(j, k)` is antisymmetric. -/
theorem isAntisymmetricConfig_iff_forall_ne {m : Fin 3 → ℝ} (hm : ∀ k, m k ≠ 0)
    {q v : Fin 3 → ℂ} (hPq : linearMomentum m q = 0) (hPv : linearMomentum m v = 0) :
    IsAntisymmetricConfig q v ↔ ∀ j k : Fin 3, j ≠ k → IsAntisymmetricPair q v j k := by
  refine ⟨fun h j k hjk ↦ ?_, fun h ↦ ?_⟩
  · rw [isAntisymmetricConfig_iff] at h
    obtain ⟨j₀, k₀, h0⟩ := h
    exact (isAntisymmetricPair_iff_of_ne hm hPq hPv h0.ne hjk).mp h0
  · rw [isAntisymmetricConfig_iff]
    exact ⟨0, 1, h 0 1 (by decide)⟩

/-- Exact area-product scaling identity between `wintnerCoord m q`, `wintnerCoord m v` and
`q, v`. -/
theorem complexAreaCLM_wintnerCoord_mul (m : Fin 3 → ℝ) (q v : Fin 3 → ℂ) (j k : Fin 3) :
    complexAreaCLM (wintnerCoord m q j) (wintnerCoord m q k) *
        complexAreaCLM (wintnerCoord m v j) (wintnerCoord m v k) =
      m j ^ 2 * m k ^ 2 * (complexAreaCLM (q j) (q k) * complexAreaCLM (v j) (v k)) := by
  simp only [wintnerCoord_apply, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Invariance of `IsAntisymmetricPair` under passage to Wintner–Conley coordinates when all
masses are nonzero. -/
@[grind =]
theorem isAntisymmetricPair_wintnerCoord_iff {m : Fin 3 → ℝ} (hm : ∀ i, m i ≠ 0)
    {q v : Fin 3 → ℂ} {j k : Fin 3} :
    IsAntisymmetricPair (wintnerCoord m q) (wintnerCoord m v) j k ↔
      IsAntisymmetricPair q v j k := by
  have hm_pos : 0 < m j ^ 2 * m k ^ 2 :=
    mul_pos (sq_pos_of_ne_zero (hm j)) (sq_pos_of_ne_zero (hm k))
  rw [isAntisymmetricPair_iff, isAntisymmetricPair_iff, complexAreaCLM_wintnerCoord_mul]
  conv_lhs => rw [← mul_zero (m j ^ 2 * m k ^ 2), mul_lt_mul_iff_right₀ hm_pos]

/-- Invariance of `IsAntisymmetricConfig` under passage to Wintner–Conley coordinates when all
masses are nonzero. -/
@[grind =]
theorem isAntisymmetricConfig_wintnerCoord_iff {m : Fin 3 → ℝ} (hm : ∀ k, m k ≠ 0)
    {q v : Fin 3 → ℂ} :
    IsAntisymmetricConfig (wintnerCoord m q) (wintnerCoord m v) ↔ IsAntisymmetricConfig q v := by
  simp only [isAntisymmetricConfig_iff, isAntisymmetricPair_wintnerCoord_iff hm]

/-- Invariance of `IsAntisymmetricAt` under passage to Wintner–Conley coordinates when all masses
are nonzero. -/
theorem IsAntisymmetricAt.wintnerCoord_iff {m : Fin 3 → ℝ} (hm : ∀ k, m k ≠ 0)
    (z : ℝ → Fin 3 → ℂ) (t₀ : ℝ) :
    IsAntisymmetricAt (fun t ↦ wintnerCoord m (z t)) t₀ ↔ IsAntisymmetricAt z t₀ := by
  have hvel : (fun k ↦ deriv (fun u ↦ wintnerCoord m (z u) k) t₀) =
      wintnerCoord m (fun k ↦ deriv (fun u ↦ z u k) t₀) := funext (deriv_wintnerCoord m z t₀)
  rw [isAntisymmetricAt_iff, isAntisymmetricAt_iff, hvel]
  exact isAntisymmetricConfig_wintnerCoord_iff hm

/-- Simultaneous invariance of `IsGeneralisedSyzygy` and `IsAntisymmetricAt` under passage to
Wintner–Conley coordinates when all masses are nonzero. -/
theorem isGeneralisedSyzygy_and_isAntisymmetricAt_wintnerCoord_iff {m : Fin 3 → ℝ}
    (hm : ∀ k, m k ≠ 0) (z : ℝ → Fin 3 → ℂ) (t₀ : ℝ) :
    (IsGeneralisedSyzygy (fun t ↦ wintnerCoord m (z t)) t₀ ↔ IsGeneralisedSyzygy z t₀) ∧
      (IsAntisymmetricAt (fun t ↦ wintnerCoord m (z t)) t₀ ↔ IsAntisymmetricAt z t₀) :=
  ⟨IsGeneralisedSyzygy.wintnerCoord_iff hm z t₀, IsAntisymmetricAt.wintnerCoord_iff hm z t₀⟩

end PairwiseIndependenceAndWintner

/-! ### Critical time bound for antisymmetric solutions -/

section CriticalTime

/-- Critical time $T(\alpha) = \pi \Sigma / \alpha^{3/2}$ for the occurrence of a generalised
syzygy from an antisymmetric configuration of negative energy $-\alpha$. -/
noncomputable def criticalTimeAntisymmetric (m : Fin 3 → ℝ) (α : ℝ) : ℝ :=
  Real.pi * sigmaMass m / α ^ (3 / 2 : ℝ)

lemma criticalTimeAntisymmetric_def (m : Fin 3 → ℝ) (α : ℝ) :
    criticalTimeAntisymmetric m α = Real.pi * sigmaMass m / α ^ (3 / 2 : ℝ) := by rfl

@[simp, grind =]
lemma criticalTimeAntisymmetric_zero_mass (α : ℝ) :
    criticalTimeAntisymmetric 0 α = 0 := by
  simp [criticalTimeAntisymmetric_def]

/-- Strict positivity of `criticalTimeAntisymmetric m α` for strictly positive masses and `α > 0`.
-/
theorem criticalTimeAntisymmetric_pos {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k) {α : ℝ} (hα : 0 < α) :
    0 < criticalTimeAntisymmetric m α := by
  rw [criticalTimeAntisymmetric_def]
  exact div_pos (mul_pos Real.pi_pos (sigmaMass_pos hm)) (Real.rpow_pos_of_pos hα _)

lemma criticalTimeAntisymmetric_ne_zero {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k) {α : ℝ} (hα : 0 < α) :
    criticalTimeAntisymmetric m α ≠ 0 :=
  (criticalTimeAntisymmetric_pos hm hα).ne'

/-- Product identity $(\alpha^{3/2} / \Sigma)\, T(\alpha) = \pi$ for positive masses and
$\alpha > 0$. -/
theorem rpow_div_sigmaMass_mul_criticalTimeAntisymmetric {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k)
    {α : ℝ} (hα : 0 < α) :
    (α ^ (3 / 2 : ℝ) / sigmaMass m) * criticalTimeAntisymmetric m α = Real.pi := by
  rw [criticalTimeAntisymmetric_def]
  have hsig : sigmaMass m ≠ 0 := sigmaMass_ne_zero hm
  have hpow : α ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
  field_simp [hsig, hpow]

/-- Squared frequency identity $(\alpha^{3/2} / \Sigma)^2 = \alpha^3 / \Sigma^2$ for
$\alpha \ge 0$. -/
theorem rpow_div_sigmaMass_sq (m : Fin 3 → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (α ^ (3 / 2 : ℝ) / sigmaMass m) ^ 2 = α ^ 3 / sigmaMass m ^ 2 := by
  rw [div_pow, ← Real.rpow_natCast (α ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hα]
  norm_num [Real.rpow_ofNat]

end CriticalTime

/-! ### Hill's second-order linear differential equation for $\Delta_1$ -/

section HillODE

/-- Pointwise Hill differential equation
$\ddot \Delta_1(t) = (\mathrm{Tr}(A(t)) + 2 \Delta_2(t) / \Delta_1(t))\,\Delta_1(t)$ within `I`
wherever `linearMomentum m (z t) = 0` and `posAreaDet m (z t) ≠ 0`. -/
theorem hasDerivWithinAt_deriv_posAreaDet_eq_hill {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ}
    {I : Set ℝ} (hsol : IsNewtonianSolutionOn m z I) {t : ℝ} (ht : t ∈ I)
    (hP : linearMomentum m (z t) = 0) (hdet : posAreaDet m (z t) ≠ 0) :
    HasDerivWithinAt (fun s ↦ deriv (fun u ↦ posAreaDet m (z u)) s)
      (((wintnerForceMat m (z t)).trace +
          2 * (posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) t) / posAreaDet m (z t))) *
        posAreaDet m (z t)) I t := by
  refine (hasDerivWithinAt_deriv_posAreaDet hsol ht hP).congr_deriv ?_
  field_simp [hdet]

/-- Sturm–Liouville quasi-derivative formulation of Hill's equation for
`(Δ₁, Δ₁')` on `I` whenever `linearMomentum m (z t) = 0` and `posAreaDet m (z t) ≠ 0` on `I`. -/
theorem isSturmLiouvilleSolOn_posAreaDet {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m z I) (hP : ∀ t ∈ I, linearMomentum m (z t) = 0)
    (hdet : ∀ t ∈ I, posAreaDet m (z t) ≠ 0) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1)
      (fun t ↦ -((wintnerForceMat m (z t)).trace +
        2 * (posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) t) / posAreaDet m (z t))))
      (fun s ↦ posAreaDet m (z s)) (fun s ↦ deriv (fun u ↦ posAreaDet m (z u)) s) I := by
  rw [ODE.isSturmLiouvilleSolOn_iff]
  intro t ht
  have hΔ₁ := hasDerivAt_posAreaDet m (v := fun k ↦ deriv (fun u ↦ z u k) t)
    (hsol.differentiableAt ht 0).hasDerivAt (hsol.differentiableAt ht 1).hasDerivAt
  refine ⟨zero_lt_one, ?_, ?_⟩
  · rw [div_one]
    exact hΔ₁.hasDerivWithinAt.congr_deriv hΔ₁.deriv.symm
  · rw [neg_mul, neg_neg]
    exact hasDerivWithinAt_deriv_posAreaDet_eq_hill hsol ht (hP t ht) (hdet t ht)

end HillODE

/-! ### Existence of generalised syzygies from antisymmetric initial data -/

section GeneralisedSyzygyExistence

private lemma isSturmLiouvilleSolOn_sin_freq (θ : ℝ) (S : Set ℝ) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ θ ^ 2)
      (fun t ↦ Real.sin (θ * t)) (fun t ↦ θ * Real.cos (θ * t)) S := by
  rw [ODE.isSturmLiouvilleSolOn_iff]
  intro t _
  have hlin : HasDerivAt (fun s : ℝ ↦ θ * s) θ t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul θ
  refine ⟨zero_lt_one, ?_, ?_⟩
  · rw [div_one]
    exact (((Real.hasDerivAt_sin (θ * t)).comp t hlin).hasDerivWithinAt).congr_deriv (by ring)
  · exact ((((Real.hasDerivAt_cos (θ * t)).comp t hlin).const_mul
      θ).hasDerivWithinAt).congr_deriv (by ring)

private lemma continuousOn_posAreaDet_deriv_of_isNewtonianSolutionOn {m : Fin 3 → ℝ}
    {z : ℝ → Fin 3 → ℂ} {I : Set ℝ} (hsol : IsNewtonianSolutionOn m z I) :
    ContinuousOn (fun s ↦ posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) s)) I := fun _ ht ↦
  (hasDerivAt_posAreaDet m (z := fun s k ↦ deriv (fun u ↦ z u k) s)
    (v := newtonianGrad m (z _))
    (hsol.hasDerivAt_deriv ht 0) (hsol.hasDerivAt_deriv ht 1)).continuousAt.continuousWithinAt

/-- Every negative-energy planar three-body solution on `[0, T(α)]` with vanishing linear momenta
starting from an antisymmetric configuration at `t = 0` attains a generalised syzygy at some time
`t₀ ∈ (0, T(α)]`. -/
theorem exists_mem_Ioc_isGeneralisedSyzygy_of_isAntisymmetricAt {m : Fin 3 → ℝ}
    (hm : ∀ k, 0 < m k) {z : ℝ → Fin 3 → ℂ} {α : ℝ} (hα : 0 < α)
    (hsol : IsNewtonianSolutionOn m z (Set.Icc 0 (criticalTimeAntisymmetric m α)))
    (hPz0 : linearMomentum m (z 0) = 0)
    (hPv0 : linearMomentum m (fun k ↦ deriv (fun u ↦ z u k) 0) = 0)
    (hH : newtonianEnergy m (z 0) (fun k ↦ deriv (fun u ↦ z u k) 0) ≤ -α)
    (hanti : IsAntisymmetricAt z 0) :
    ∃ t₀ ∈ Set.Ioc 0 (criticalTimeAntisymmetric m α), IsGeneralisedSyzygy z t₀ := by
  set T : ℝ := criticalTimeAntisymmetric m α
  have hT_pos : 0 < T := criticalTimeAntisymmetric_pos hm hα
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hT_pos.le
  have hm_ne : ∀ k, m k ≠ 0 := fun k ↦ (hm k).ne'
  have hP : ∀ t ∈ Set.Icc 0 T, linearMomentum m (z t) = 0 := fun t ht ↦
    linearMomentum_pos_eq_zero_of_isNewtonianSolutionOn Set.ordConnected_Icc hsol ht h0_mem hPz0
      hPv0
  have hPv : ∀ t ∈ Set.Icc 0 T, linearMomentum m (fun k ↦ deriv (fun u ↦ z u k) t) = 0 :=
    fun t ht ↦ by
      rw [linearMomentum_eq_of_isNewtonianSolutionOn Set.ordConnected_Icc hsol ht h0_mem, hPv0]
  by_contra hnone
  push Not at hnone
  have hnot_syz : ∀ t ∈ Set.Icc 0 T, ¬ IsGeneralisedSyzygy z t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact hanti.not_isGeneralisedSyzygy
    · exact hnone t ⟨ht_pos, ht.2⟩
  let Δ₁ : ℝ → ℝ := fun s ↦ posAreaDet m (z s)
  let Δ₂ : ℝ → ℝ := fun s ↦ posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) s)
  have hΔ_ne : ∀ t ∈ Set.Icc 0 T, Δ₁ t ≠ 0 ∧ Δ₂ t ≠ 0 := fun t ht ↦ by
    have hns := hnot_syz t ht
    rw [isGeneralisedSyzygy_iff_posAreaDet_eq_zero hm_ne (hP t ht) (hPv t ht), not_or] at hns
    exact hns
  have hΔ₁_ne : ∀ t ∈ Set.Icc 0 T, Δ₁ t ≠ 0 := fun t ht ↦ (hΔ_ne t ht).1
  have hΔ₁_cont : ContinuousOn Δ₁ (Set.Icc 0 T) :=
    continuousOn_posAreaDet_of_isNewtonianSolutionOn hsol
  have hΔ₂_cont : ContinuousOn Δ₂ (Set.Icc 0 T) :=
    continuousOn_posAreaDet_deriv_of_isNewtonianSolutionOn hsol
  have hprod_cont : ContinuousOn (fun s ↦ Δ₁ s * Δ₂ s) (Set.Icc 0 T) := hΔ₁_cont.mul hΔ₂_cont
  have hprod_0 : Δ₁ 0 * Δ₂ 0 < 0 :=
    (posAreaDet_mul_deriv_lt_zero_iff_isAntisymmetricAt hm_ne hPz0 hPv0).mpr hanti
  have hprod_neg : ∀ t ∈ Set.Icc 0 T, Δ₁ t * Δ₂ t < 0 := fun t ht ↦ by
    by_contra ht_nonneg
    push Not at ht_nonneg
    have hmem : (0 : ℝ) ∈ Set.Icc (Δ₁ 0 * Δ₂ 0) (Δ₁ t * Δ₂ t) := ⟨hprod_0.le, ht_nonneg⟩
    obtain ⟨s, hs, hs0⟩ :=
      intermediate_value_Icc ht.1 (hprod_cont.mono (Set.Icc_subset_Icc_right ht.2)) hmem
    have hs_icc : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    exact mul_ne_zero (hΔ_ne s hs_icc).1 (hΔ_ne s hs_icc).2 hs0
  have hd_neg : ∀ t ∈ Set.Icc 0 T, Δ₂ t / Δ₁ t < 0 := fun t ht ↦ by
    have hsq : 0 < Δ₁ t ^ 2 := sq_pos_of_ne_zero (hΔ₁_ne t ht)
    have hdiv : Δ₂ t / Δ₁ t = (Δ₁ t * Δ₂ t) / Δ₁ t ^ 2 := by
      field_simp [hΔ₁_ne t ht]
    rw [hdiv]
    exact div_neg_of_neg_of_pos (hprod_neg t ht) hsq
  let θ : ℝ → ℝ := fun _ ↦ α ^ (3 / 2 : ℝ) / sigmaMass m
  let q₁ : ℝ → ℝ := fun _ ↦ (α ^ (3 / 2 : ℝ) / sigmaMass m) ^ 2
  let q₂ : ℝ → ℝ := fun t ↦ -((wintnerForceMat m (z t)).trace + 2 * (Δ₂ t / Δ₁ t))
  have hq₂_cont : ContinuousOn q₂ (Set.Icc 0 T) :=
    ((continuousOn_wintnerForceMat_trace_of_isNewtonianSolutionOn hsol).add
      (continuousOn_const.mul (hΔ₂_cont.div hΔ₁_cont hΔ₁_ne))).neg
  have hq_le : ∀ t ∈ Set.Icc 0 T, q₁ t ≤ q₂ t := fun t ht ↦ by
    have htr := trace_wintnerForceMat_le_of_isNewtonianSolutionOn Set.ordConnected_Icc hm hsol
      h0_mem hα.le hH ht
    have hsq : (α ^ (3 / 2 : ℝ) / sigmaMass m) ^ 2 = α ^ 3 / sigmaMass m ^ 2 :=
      rpow_div_sigmaMass_sq m hα.le
    dsimp only [q₁, q₂]
    linarith [hd_neg t ht]
  have hu : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) q₁
      (fun t ↦ Real.sin (θ 0 * t)) (fun t ↦ θ 0 * Real.cos (θ 0 * t)) (Set.Icc 0 T) :=
    isSturmLiouvilleSolOn_sin_freq (θ 0) (Set.Icc 0 T)
  have hv : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) q₂ Δ₁
      (fun s ↦ deriv Δ₁ s) (Set.Icc 0 T) :=
    isSturmLiouvilleSolOn_posAreaDet hsol hP hΔ₁_ne
  have hua : Real.sin (θ 0 * 0) = 0 := by rw [mul_zero, Real.sin_zero]
  have hθT : θ 0 * T = Real.pi := rpow_div_sigmaMass_mul_criticalTimeAntisymmetric hm hα
  have hub : Real.sin (θ 0 * T) = 0 := by rw [hθT, Real.sin_pi]
  have hune : ∃ t ∈ Set.Icc 0 T, Real.sin (θ 0 * t) ≠ 0 := by
    refine ⟨T / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [show θ 0 * (T / 2) = Real.pi / 2 by linarith, Real.sin_pi_div_two]
    exact one_ne_zero
  obtain ⟨t₁, ht₁, hΔ₁_zero⟩ := ODE.exists_mem_Ioo_eq_zero_of_ne_zero_endpoint hT_pos
    continuousOn_const continuousOn_const continuousOn_const hq₂_cont
    (fun _ _ ↦ le_rfl) hq_le hu hv hua hub hune (Or.inl (hΔ₁_ne 0 h0_mem))
  exact hΔ₁_ne t₁ (Set.Ioo_subset_Icc_self ht₁) hΔ₁_zero

/-- Every negative-energy planar three-body solution on `[0, T(α)]` with vanishing linear momenta
starting from an antisymmetric configuration at `t = 0` attains a generalised syzygy at some time
`t₀ ∈ [0, T(α)]`. -/
theorem exists_mem_Icc_isGeneralisedSyzygy_of_isAntisymmetricAt {m : Fin 3 → ℝ}
    (hm : ∀ k, 0 < m k) {z : ℝ → Fin 3 → ℂ} {α : ℝ} (hα : 0 < α)
    (hsol : IsNewtonianSolutionOn m z (Set.Icc 0 (criticalTimeAntisymmetric m α)))
    (hPz0 : linearMomentum m (z 0) = 0)
    (hPv0 : linearMomentum m (fun k ↦ deriv (fun u ↦ z u k) 0) = 0)
    (hH : newtonianEnergy m (z 0) (fun k ↦ deriv (fun u ↦ z u k) 0) ≤ -α)
    (hanti : IsAntisymmetricAt z 0) :
    ∃ t₀ ∈ Set.Icc 0 (criticalTimeAntisymmetric m α), IsGeneralisedSyzygy z t₀ := by
  obtain ⟨t₀, ht₀, hsyz⟩ :=
    exists_mem_Ioc_isGeneralisedSyzygy_of_isAntisymmetricAt hm hα hsol hPz0 hPv0 hH hanti
  exact ⟨t₀, Set.Ioc_subset_Icc_self ht₀, hsyz⟩

end GeneralisedSyzygyExistence

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

private lemma deriv_ofReal_mul_const (q₀ v₀ : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ q₀ + (s : ℂ) * v₀) v₀ t := by
  have hofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
  simpa only [one_mul] using (hofReal.mul_const v₀).const_add q₀

/-- Positive active witness: explicit linear equal-mass trajectory with vanishing linear momenta
satisfying `IsAntisymmetricConfig`, `IsAntisymmetricAt z 0`, and `IsAntisymmetricPair` on every
distinct pair `(j, k)`. -/
theorem antisymmetric_linear_witness :
    let m : Fin 3 → ℝ := fun _ ↦ 1
    let q₀ : Fin 3 → ℂ := ![1, Complex.I, -1 - Complex.I]
    let v₀ : Fin 3 → ℂ := ![1, -Complex.I, -1 + Complex.I]
    let z : ℝ → Fin 3 → ℂ := fun t k ↦ q₀ k + (t : ℂ) * v₀ k
    linearMomentum m (z 0) = 0 ∧
      linearMomentum m (fun k ↦ deriv (fun u ↦ z u k) 0) = 0 ∧
      IsAntisymmetricConfig q₀ v₀ ∧
      IsAntisymmetricAt z 0 ∧
      (∀ j k : Fin 3, j ≠ k → IsAntisymmetricPair q₀ v₀ j k) ∧
      ¬ IsGeneralisedSyzygy z 0 := by
  intro m q₀ v₀ z
  have hz0 : z 0 = q₀ := by
    ext k
    simp [z]
  have hvel : (fun k ↦ deriv (fun u ↦ z u k) 0) = v₀ := funext fun k ↦
    (deriv_ofReal_mul_const (q₀ k) (v₀ k) 0).deriv
  have hPz : linearMomentum m (z 0) = 0 := by
    rw [hz0, linearMomentum_def, Fin.sum_univ_three]
    change (1 : ℝ) • (1 : ℂ) + (1 : ℝ) • Complex.I + (1 : ℝ) • (-1 - Complex.I) = 0
    simp only [one_smul]
    ring
  have hPv : linearMomentum m (fun k ↦ deriv (fun u ↦ z u k) 0) = 0 := by
    rw [hvel, linearMomentum_def, Fin.sum_univ_three]
    change (1 : ℝ) • (1 : ℂ) + (1 : ℝ) • (-Complex.I) + (1 : ℝ) • (-1 + Complex.I) = 0
    simp only [one_smul]
    ring
  have hpair01 : IsAntisymmetricPair q₀ v₀ 0 1 := by
    rw [isAntisymmetricPair_iff]
    simp [q₀, v₀, complexAreaCLM_apply]
  have hcfg : IsAntisymmetricConfig q₀ v₀ := ⟨0, 1, hpair01⟩
  have hat : IsAntisymmetricAt z 0 := by
    rw [isAntisymmetricAt_iff, hz0, hvel]
    exact hcfg
  have hall : ∀ j k : Fin 3, j ≠ k → IsAntisymmetricPair q₀ v₀ j k := by
    rw [← isAntisymmetricConfig_iff_forall_ne (fun _ ↦ one_ne_zero) (hz0 ▸ hPz) (hvel ▸ hPv)]
    exact hcfg
  exact ⟨hPz, hPv, hcfg, hat, hall, hat.not_isGeneralisedSyzygy⟩

/-- Positive active witness: explicit collision-free equal-mass antisymmetric initial data with
vanishing linear momenta and strictly negative Newtonian energy. -/
theorem antisymmetric_negativeEnergy_initial_witness :
    let m : Fin 3 → ℝ := fun _ ↦ (1 : ℝ)
    let q₀ : Fin 3 → ℂ := ![(1 : ℂ), Complex.I, -1 - Complex.I]
    let v₀ : Fin 3 → ℂ :=
      ![(1 / 2 : ℂ), -(1 / 2 : ℂ) * Complex.I, -(1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I]
    IsCollisionFree q₀ ∧
      linearMomentum m q₀ = 0 ∧
      linearMomentum m v₀ = 0 ∧
      newtonianEnergy m q₀ v₀ < 0 ∧
      IsAntisymmetricConfig q₀ v₀ := by
  intro m q₀ v₀
  have hcf : IsCollisionFree q₀ := by
    rw [isCollisionFree_iff]
    intro a b hab heq
    rw [Complex.ext_iff] at heq
    fin_cases a <;> fin_cases b <;> simp_all [q₀]
  have hPq : linearMomentum m q₀ = 0 := by
    rw [linearMomentum_def, Fin.sum_univ_three]
    simp [m, q₀]
  have hPv : linearMomentum m v₀ = 0 := by
    rw [linearMomentum_def, Fin.sum_univ_three]
    simp [m, v₀]
    ring
  have hkin : massNormSq m v₀ = 1 := by
    rw [massNormSq_eq_sum, Fin.sum_univ_three]
    simp only [m, one_mul, Complex.sq_norm, Complex.normSq_apply, v₀]
    norm_num
  have h10_sq : ‖q₀ 1 - q₀ 0‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [q₀]
    norm_num
  have h10_pos : 0 < ‖q₀ 1 - q₀ 0‖ := hcf.norm_sub_pos (by decide)
  have h10_lt : ‖q₀ 1 - q₀ 0‖ < 2 := by
    nlinarith [norm_nonneg (q₀ 1 - q₀ 0)]
  have hpot : (1 / 2 : ℝ) < newtonianPotential m q₀ := by
    rw [newtonianPotential_fin_three_eq]
    have hterm1 : (1 / 2 : ℝ) < m 1 * m 0 / ‖q₀ 1 - q₀ 0‖ := by
      simpa [m] using one_div_lt_one_div_of_lt h10_pos h10_lt
    have hterm2 : 0 ≤ m 2 * m 1 / ‖q₀ 2 - q₀ 1‖ := by positivity
    have hterm3 : 0 ≤ m 0 * m 2 / ‖q₀ 0 - q₀ 2‖ := by positivity
    linarith
  have hE : newtonianEnergy m q₀ v₀ < 0 := by
    rw [newtonianEnergy_def, hkin]
    linarith
  have hanti : IsAntisymmetricConfig q₀ v₀ := by
    refine ⟨0, 1, ?_⟩
    rw [isAntisymmetricPair_iff]
    simp only [q₀, v₀, complexAreaCLM_apply]
    norm_num
  exact ⟨hcf, hPq, hPv, hE, hanti⟩

/-- Negative hypothesis-sharpness witness: the global equal-mass $\sqrt{3}$ Lagrange equilateral
rotating orbit satisfies all hypotheses of the antisymmetric syzygy theorem (global Newtonian
solution, vanishing linear momenta, strictly negative energy) except `IsAntisymmetricAt z 0`, and
never encounters either an antisymmetric instant or a generalised syzygy. -/
theorem lagrange_antisymmetric_sharpness_witness :
    let m : Fin 3 → ℝ := fun _ ↦ Real.sqrt 3
    let z : ℝ → Fin 3 → ℂ := fun t ↦
      Complex.exp (Complex.I * (t : ℂ)) •
        ![(1 : ℂ), (-1 / 2 : ℝ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I,
          (-1 / 2 : ℝ) - (Real.sqrt 3 / 2 : ℝ) * Complex.I]
    IsNewtonianSolutionOn m z Set.univ ∧
      (∀ t, linearMomentum m (z t) = 0) ∧
      (∀ t, linearMomentum m (fun k ↦ deriv (fun u ↦ z u k) t) = 0) ∧
      (∀ t, newtonianEnergy m (z t) (fun k ↦ deriv (fun u ↦ z u k) t) =
        -(3 * Real.sqrt 3 / 2)) ∧
      (∀ t, newtonianEnergy m (z t) (fun k ↦ deriv (fun u ↦ z u k) t) < 0) ∧
      (∀ t, ¬ IsAntisymmetricAt z t) ∧
      (∀ t, ¬ IsGeneralisedSyzygy z t) := by
  intro m z
  have hz : z = lagrangeEquilateralOrbit := by
    ext t k
    fin_cases k <;> simp [z, lagrangeEquilateralOrbit_apply]
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hm_ne : ∀ k, m k ≠ 0 := fun _ ↦ hs3_pos.ne'
  rw [hz]
  have hE : ∀ t, newtonianEnergy m (lagrangeEquilateralOrbit t)
      (fun k ↦ deriv (fun u ↦ lagrangeEquilateralOrbit u k) t) = -(3 * Real.sqrt 3 / 2) :=
    newtonianEnergy_lagrangeEquilateralOrbit
  have hE_neg : ∀ t, newtonianEnergy m (lagrangeEquilateralOrbit t)
      (fun k ↦ deriv (fun u ↦ lagrangeEquilateralOrbit u k) t) < 0 := fun t ↦ by
    rw [hE t]
    linarith
  have hnot_anti : ∀ t, ¬ IsAntisymmetricAt lagrangeEquilateralOrbit t := fun t h ↦ by
    rw [← posAreaDet_mul_deriv_lt_zero_iff_isAntisymmetricAt hm_ne
        (linearMomentum_lagrangeEquilateralOrbit t)
        (linearMomentum_deriv_lagrangeEquilateralOrbit t),
      posAreaDet_lagrangeEquilateralOrbit, posAreaDet_deriv_lagrangeEquilateralOrbit] at h
    nlinarith
  have hnot_syz : ∀ t, ¬ IsGeneralisedSyzygy lagrangeEquilateralOrbit t := fun t h ↦ by
    rw [isGeneralisedSyzygy_iff_posAreaDet_eq_zero hm_ne
        (linearMomentum_lagrangeEquilateralOrbit t)
        (linearMomentum_deriv_lagrangeEquilateralOrbit t),
      posAreaDet_lagrangeEquilateralOrbit, posAreaDet_deriv_lagrangeEquilateralOrbit] at h
    rcases h with h0 | h0 <;> linarith
  exact ⟨isNewtonianSolutionOn_lagrangeEquilateralOrbit,
    linearMomentum_lagrangeEquilateralOrbit,
    linearMomentum_deriv_lagrangeEquilateralOrbit, hE, hE_neg, hnot_anti, hnot_syz⟩

end Witnesses

end Papers.arxiv_2211_02512
