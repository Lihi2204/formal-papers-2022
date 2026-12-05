module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iasson Karafyllis, Dionysis Theodosis,
   Markos Papageorgiou, "Constructing Artificial Traffic Fluids by Designing Cruise
   Controllers", arXiv:2203.02788 (v1), https://arxiv.org/abs/2203.02788. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02788.Model

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Shared Couplings, Dissipation Identities, and CLF Time Derivatives (`arXiv:2203.02788`)

Formalizes the shared pairwise potential forces, viscous coupling and dissipation terms,
Newtonian steering denominator, action–reaction and skew-pairing identities, kinematic bicycle
trajectory predicates, and exact CLF time-derivative formulas along trajectories used by both the
Pseudo-Relativistic (PRCC) and Newtonian (NCC) cruise controllers under standard Lean axioms.

## Main declarations

In `namespace Papers.arxiv_2203_02788`:
* `longForce`, `latForce`, `viscCoupling`, `viscDissipation`, `steerBaseDenom`: shared force,
  viscosity, and steering denominator functionals with `contDiffOn_deriv_V`, `contDiffOn_deriv_U`,
  `contDiffOn_longForce`, `contDiffOn_latForce`, `contDiffOn_viscCoupling`,
  `contDiffOn_steerBaseDenom`, and `steerBaseDenom_pos_and_bound`.
* `sum_longForce_eq_zero`, `sum_sub_mul_viscCoupling`, `viscDissipation_nonneg`: pairwise
  action–reaction cancellation and viscous dissipation identities.
* `IsBicycleTrajectoryOn`, `IsBicycleTrajectoryWithinOn`, `hasDerivWithinAt_ellipticalDist`,
  `hasDerivAt_ellipticalDist`, `hasDerivWithinAt_newtonianCLF`, `hasDerivAt_newtonianCLF`,
  `hasDerivWithinAt_relativisticCLF`, `hasDerivAt_relativisticCLF`: kinematic bicycle trajectory
  predicates and exact CLF time-derivative formulas.

## Source correspondence

From `2-D_ACC_SCL.tex` (`arXiv:2203.02788v1`, 2022):
* `\eqref{GrindEQ__2_2_}`, `\eqref{GrindEQ__3_11_}`–`\eqref{GrindEQ__3_14_}`,
  `\eqref{GrindEQ__3_21_}`–`\eqref{GrindEQ__3_27_}`: `IsBicycleTrajectoryOn`,
  `IsBicycleTrajectoryWithinOn`, `longForce`, `latForce`, `viscCoupling`, `steerBaseDenom`,
  `steerBaseDenom_pos_and_bound`.
* `\eqref{GrindEQ__5_8_}`–`\eqref{GrindEQ__5_10_}`,
  `\eqref{GrindEQ__5_46b_}`–`\eqref{GrindEQ__5_47_}`: `sum_longForce_eq_zero`,
  `sum_sub_mul_viscCoupling`, `viscDissipation`, `viscDissipation_nonneg`,
  `hasDerivWithinAt_newtonianCLF`, `hasDerivAt_newtonianCLF`,
  `hasDerivWithinAt_relativisticCLF`, `hasDerivAt_relativisticCLF`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_02788

open Filter Set Topology
open scoped BigOperators

/-! ### 1. Shared Coupling Terms and Regularity -/

section CouplingTerms

/-- Pairwise longitudinal repulsive interaction force acting on vehicle `i`. -/
def longForce {n : ℕ} (G : RoadGeometry n) (P : CruisePotentials n) (w : TrafficState n)
    (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i,
    deriv (P.V i j) (ellipticalDist G w i j) * ((posX w i - posX w j) / ellipticalDist G w i j)

/-- Pairwise lateral repulsive interaction force acting on vehicle `i`. -/
def latForce {n : ℕ} (G : RoadGeometry n) (P : CruisePotentials n) (w : TrafficState n)
    (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i,
    G.p i j * deriv (P.V i j) (ellipticalDist G w i j) *
      ((posY w i - posY w j) / ellipticalDist G w i j)

/-- Pairwise viscous coupling term acting on vehicle `i` for observable `z` and response `h`. -/
def viscCoupling {n : ℕ} (G : RoadGeometry n) (P : CruisePotentials n) (h : ℝ → ℝ)
    (z : TrafficState n → Fin n → ℝ) (w : TrafficState n) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, P.kappa i j (ellipticalDist G w i j) * (h (z w j) - h (z w i))

/-- Nonnegative pairwise viscous dissipation functional associated with `viscCoupling`. -/
def viscDissipation {n : ℕ} (G : RoadGeometry n) (P : CruisePotentials n) (h : ℝ → ℝ)
    (z : TrafficState n → Fin n → ℝ) (w : TrafficState n) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i,
    P.kappa i j (ellipticalDist G w i j) * (z w j - z w i) * (h (z w j) - h (z w i))

/-- Denominator in the Newtonian cruise controller steering feedback law. -/
def steerBaseDenom {n : ℕ} (G : RoadGeometry n) (A b : ℝ) (w : TrafficState n)
    (i : Fin n) : ℝ :=
  G.vStar + A / (speed w i * (Real.cos (heading w i) - Real.cos G.phi) ^ 2) +
    speed w i * Real.cos (heading w i) * (b - 1)

lemma longForce_def {n : ℕ} (G : RoadGeometry n) (P : CruisePotentials n) (w : TrafficState n)
    (i : Fin n) : longForce G P w i = ∑ j ∈ Finset.univ.erase i,
      deriv (P.V i j) (ellipticalDist G w i j) *
        ((posX w i - posX w j) / ellipticalDist G w i j) := by rfl

lemma latForce_def {n : ℕ} (G : RoadGeometry n) (P : CruisePotentials n) (w : TrafficState n)
    (i : Fin n) : latForce G P w i = ∑ j ∈ Finset.univ.erase i,
      G.p i j * deriv (P.V i j) (ellipticalDist G w i j) *
        ((posY w i - posY w j) / ellipticalDist G w i j) := by rfl

lemma viscCoupling_def {n : ℕ} (G : RoadGeometry n) (P : CruisePotentials n) (h : ℝ → ℝ)
    (z : TrafficState n → Fin n → ℝ) (w : TrafficState n) (i : Fin n) :
    viscCoupling G P h z w i = ∑ j ∈ Finset.univ.erase i,
      P.kappa i j (ellipticalDist G w i j) * (h (z w j) - h (z w i)) := by rfl

lemma viscDissipation_def {n : ℕ} (G : RoadGeometry n) (P : CruisePotentials n) (h : ℝ → ℝ)
    (z : TrafficState n → Fin n → ℝ) (w : TrafficState n) :
    viscDissipation G P h z w = (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i,
      P.kappa i j (ellipticalDist G w i j) * (z w j - z w i) * (h (z w j) - h (z w i)) := by rfl

lemma steerBaseDenom_def {n : ℕ} (G : RoadGeometry n) (A b : ℝ) (w : TrafficState n)
    (i : Fin n) : steerBaseDenom G A b w i =
      G.vStar + A / (speed w i * (Real.cos (heading w i) - Real.cos G.phi) ^ 2) +
        speed w i * Real.cos (heading w i) * (b - 1) := by rfl

/-- First derivative `deriv (P.V i j)` is `C¹` on `(G.L i j, ∞)` for `i ≠ j`. -/
theorem contDiffOn_deriv_V {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hP : IsAdmissiblePotentials G P) {i j : Fin n} (hij : i ≠ j) :
    ContDiffOn ℝ 1 (deriv (P.V i j)) (Ioi (G.L i j)) :=
  (hP.V_contDiffOn hij).deriv_of_isOpen isOpen_Ioi (by norm_num)

/-- First derivative `deriv (P.U i)` is `C¹` on `(-G.roadHalfWidth, G.roadHalfWidth)`. -/
theorem contDiffOn_deriv_U {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hP : IsAdmissiblePotentials G P) (i : Fin n) :
    ContDiffOn ℝ 1 (deriv (P.U i)) (Ioo (-G.roadHalfWidth) G.roadHalfWidth) :=
  (hP.U_contDiffOn i).deriv_of_isOpen isOpen_Ioo (by norm_num)

/-- `longForce G P · i` is `C¹` on the open state space `roadDomain G`. -/
theorem contDiffOn_longForce {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P) (i : Fin n) :
    ContDiffOn ℝ 1 (fun w ↦ longForce G P w i) (roadDomain G) := by
  simp_rw [longForce_def]
  refine ContDiffOn.sum fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  have hd_cd : ContDiffOn ℝ 1 (fun w ↦ ellipticalDist G w i j) (roadDomain G) :=
    (contDiffOn_ellipticalDist hG hij).of_le le_top
  exact ((contDiffOn_deriv_V hP hij).comp hd_cd fun w hw ↦
    ((mem_roadDomain_iff G w).mp hw).2 i j hij).mul
    ((((contDiff_posX i).sub (contDiff_posX j)).of_le le_top).contDiffOn.div hd_cd
      fun w hw ↦ (ellipticalDist_pos_of_mem_roadDomain hG hw hij).ne')

/-- `latForce G P · i` is `C¹` on the open state space `roadDomain G`. -/
theorem contDiffOn_latForce {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P) (i : Fin n) :
    ContDiffOn ℝ 1 (fun w ↦ latForce G P w i) (roadDomain G) := by
  simp_rw [latForce_def]
  refine ContDiffOn.sum fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  have hd_cd : ContDiffOn ℝ 1 (fun w ↦ ellipticalDist G w i j) (roadDomain G) :=
    (contDiffOn_ellipticalDist hG hij).of_le le_top
  exact (contDiffOn_const.mul ((contDiffOn_deriv_V hP hij).comp hd_cd fun w hw ↦
    ((mem_roadDomain_iff G w).mp hw).2 i j hij)).mul
    ((((contDiff_posY i).sub (contDiff_posY j)).of_le le_top).contDiffOn.div hd_cd
      fun w hw ↦ (ellipticalDist_pos_of_mem_roadDomain hG hw hij).ne')

/-- `viscCoupling G P h z · i` is `C¹` on `roadDomain G` whenever `h` is `C¹` and each
component `z · j` is `C¹` on `roadDomain G`. -/
theorem contDiffOn_viscCoupling {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 1 h) {z : TrafficState n → Fin n → ℝ}
    (hz : ∀ j, ContDiffOn ℝ 1 (fun w ↦ z w j) (roadDomain G)) (i : Fin n) :
    ContDiffOn ℝ 1 (fun w ↦ viscCoupling G P h z w i) (roadDomain G) := by
  simp_rw [viscCoupling_def]
  refine ContDiffOn.sum fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  exact ((hP.kappa_contDiffOn hij).comp ((contDiffOn_ellipticalDist hG hij).of_le le_top)
    fun w hw ↦ ((mem_roadDomain_iff G w).mp hw).2 i j hij).mul
    ((hh.comp_contDiffOn (hz j)).sub (hh.comp_contDiffOn (hz i)))

/-- Positive uniform lower bound on the Newtonian steering denominator `steerBaseDenom` on
`roadDomain G`. -/
theorem steerBaseDenom_pos_and_bound {n : ℕ} {G : RoadGeometry n} {A b : ℝ}
    (hG : IsAdmissibleRoad G) (hA : 0 < A) (hb : 1 - G.vStar / G.vMax < b)
    {w : TrafficState n} (hw : w ∈ roadDomain G) (i : Fin n) :
    0 < steerBaseDenom G A b w i ∧
      A / (G.vMax * (1 - Real.cos G.phi) ^ 2) ≤ steerBaseDenom G A b w i := by
  have hbox := (mem_stateBox_iff G w).mp ((mem_roadDomain_iff G w).mp hw).1 i
  have hcos_gt := hG.cos_phi_lt_cos_of_abs_lt (abs_lt.mpr ⟨hbox.2.2.1, hbox.2.2.2.1⟩)
  have hcos_pos := ((div_pos hG.vStar_pos hG.vMax_pos).trans hG.vStar_div_vMax_lt_cos_phi).trans
    hcos_gt
  have hv_pos := hbox.2.2.2.2.1; have hv_lt := hbox.2.2.2.2.2
  have hvc_lt : speed w i * Real.cos (heading w i) < G.vMax := by
    nlinarith [Real.cos_le_one (heading w i)]
  have hlin_pos : 0 < G.vStar + speed w i * Real.cos (heading w i) * (b - 1) := by
    have h2 : -(G.vStar / G.vMax) * (speed w i * Real.cos (heading w i)) <
        speed w i * Real.cos (heading w i) * (b - 1) := by nlinarith [mul_pos hv_pos hcos_pos]
    have h3 : 0 < G.vStar * (1 - speed w i * Real.cos (heading w i) / G.vMax) :=
      mul_pos hG.vStar_pos (sub_pos.mpr ((div_lt_one hG.vMax_pos).mpr hvc_lt))
    have h4 : G.vStar + -(G.vStar / G.vMax) * (speed w i * Real.cos (heading w i)) =
        G.vStar * (1 - speed w i * Real.cos (heading w i) / G.vMax) := by
      field_simp [hG.vMax_pos.ne']; ring
    linarith
  have hdiff_pos : 0 < Real.cos (heading w i) - Real.cos G.phi := sub_pos.mpr hcos_gt
  have hden_pos := mul_pos hv_pos (sq_pos_of_pos hdiff_pos)
  have hden_le : speed w i * (Real.cos (heading w i) - Real.cos G.phi) ^ 2 ≤
      G.vMax * (1 - Real.cos G.phi) ^ 2 :=
    mul_le_mul hv_lt.le (pow_le_pow_left₀ hdiff_pos.le (sub_le_sub_right (Real.cos_le_one _) _) 2)
      (sq_nonneg _) hG.vMax_pos.le
  have hfrac_le := div_le_div_of_nonneg_left hA.le hden_pos hden_le
  have hfrac_pos := div_pos hA (mul_pos hG.vMax_pos (sq_pos_of_pos hG.one_sub_cos_phi_pos))
  rw [steerBaseDenom_def]
  exact ⟨by linarith, by linarith⟩

/-- `steerBaseDenom G A b · i` is smooth (`ContDiffOn ℝ ⊤`) on `roadDomain G`. -/
theorem contDiffOn_steerBaseDenom {n : ℕ} {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    (A b : ℝ) (i : Fin n) :
    ContDiffOn ℝ ⊤ (fun w ↦ steerBaseDenom G A b w i) (roadDomain G) := by
  simp_rw [steerBaseDenom_def]
  have hden : ContDiffOn ℝ ⊤
      (fun w : TrafficState n ↦ speed w i * (Real.cos (heading w i) - Real.cos G.phi) ^ 2)
      (roadDomain G) :=
    ((contDiff_speed i).mul
      (((Real.contDiff_cos.comp (contDiff_heading i)).sub contDiff_const).pow 2)).contDiffOn
  have hquot := (contDiffOn_const (c := A)).div hden fun w hw ↦ by
    have hbox := (mem_stateBox_iff G w).mp ((mem_roadDomain_iff G w).mp hw).1 i
    have hcos := hG.cos_phi_lt_cos_of_abs_lt (abs_lt.mpr ⟨hbox.2.2.1, hbox.2.2.2.1⟩)
    exact (mul_pos hbox.2.2.2.2.1 (sq_pos_of_pos (sub_pos.mpr hcos))).ne'
  exact (contDiffOn_const.add hquot).add
    ((((contDiff_speed i).mul (Real.contDiff_cos.comp (contDiff_heading i))).mul
      contDiff_const).contDiffOn)

end CouplingTerms

/-! ### 2. Symmetry and Viscous Dissipation Identities -/

section SymmetryAndDissipation

private lemma sum_erase_eq_sum_ite {n : ℕ} (f : Fin n → Fin n → ℝ) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, f i j = ∑ j : Fin n, (if i = j then 0 else f i j) := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if i = j then 0 else f i j)
    (Finset.mem_univ i)]
  simp only [↓reduceIte, zero_add]
  exact (Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1.symm]).symm

private lemma sum_double_erase_skew_eq_zero {n : ℕ} {f : Fin n → Fin n → ℝ}
    (hf : ∀ i j, i ≠ j → f j i = -f i j) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, f i j = 0 := by
  let g : Fin n → Fin n → ℝ := fun i j ↦ if i = j then 0 else f i j
  have hS : ∑ i, ∑ j ∈ Finset.univ.erase i, f i j = ∑ i, ∑ j, g i j :=
    Finset.sum_congr rfl fun i _ ↦ sum_erase_eq_sum_ite f i
  have hneg : ∑ i, ∑ j, g i j = -(∑ i, ∑ j, g i j) := by
    calc ∑ i, ∑ j, g i j = ∑ j, ∑ i, g i j := Finset.sum_comm
      _ = ∑ j, ∑ i, (-g j i) := Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
            by_cases h : i = j
            · simp [g, h]
            · simp [g, h, show j ≠ i from Ne.symm h, hf i j h]
      _ = -(∑ i, ∑ j, g i j) := by simp only [Finset.sum_neg_distrib]
  linarith

private lemma sum_mul_erase_symm_sub {n : ℕ} {K : Fin n → Fin n → ℝ}
    (hK : ∀ i j, i ≠ j → K i j = K j i) (a b : Fin n → ℝ) (c : ℝ) :
    ∑ i, (a i - c) * ∑ j ∈ Finset.univ.erase i, K i j * (b j - b i) =
      -(1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, K i j * (a j - a i) * (b j - b i) := by
  let F : Fin n → Fin n → ℝ := fun i j ↦ if i = j then 0 else K i j * (a i - c) * (b j - b i)
  have hL : ∑ i, (a i - c) * ∑ j ∈ Finset.univ.erase i, K i j * (b j - b i) = ∑ i, ∑ j, F i j :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum, sum_erase_eq_sum_ite (fun x y ↦ (a x - c) * (K x y * (b y - b x))) i]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [F]; split_ifs <;> ring
  have hswap : ∑ i, ∑ j, F i j =
      ∑ i, ∑ j, (if i = j then 0 else K i j * (a j - c) * (b i - b j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : i = j
    · simp [F, h]
    · simp [F, h, show j ≠ i from Ne.symm h, hK j i (Ne.symm h)]
  have h2 : (2 : ℝ) * ∑ i, ∑ j, F i j =
      -(∑ i, ∑ j ∈ Finset.univ.erase i, K i j * (a j - a i) * (b j - b i)) := by
    rw [two_mul]; nth_rw 2 [hswap]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib,
      sum_erase_eq_sum_ite (fun i j ↦ K i j * (a j - a i) * (b j - b i)) i,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : i = j
    · simp [F, h]
    · simp [F, h]; ring
  linarith

/-- Action–reaction cancellation of pairwise longitudinal forces: `∑ i, longForce G P w i = 0`. -/
theorem sum_longForce_eq_zero {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P) {w : TrafficState n}
    (hw : w ∈ roadDomain G) :
    ∑ i, longForce G P w i = 0 := by
  simp_rw [longForce_def]
  refine sum_double_erase_skew_eq_zero fun i j hij ↦ ?_
  have hd := ((mem_roadDomain_iff G w).mp hw).2 i j hij
  rw [ellipticalDist_symm hG w j i, ← hP.deriv_V_symm hij hd]
  ring

/-- Skew-pairing identity for viscous coupling:
`∑ i, (z w i - c) * viscCoupling G P h z w i = -viscDissipation G P h z w`. -/
theorem sum_sub_mul_viscCoupling {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P) (h : ℝ → ℝ)
    (z : TrafficState n → Fin n → ℝ) (c : ℝ) {w : TrafficState n} (hw : w ∈ roadDomain G) :
    ∑ i, (z w i - c) * viscCoupling G P h z w i = -viscDissipation G P h z w := by
  simp_rw [viscCoupling_def, viscDissipation_def]
  have hK : ∀ i j, i ≠ j →
      P.kappa i j (ellipticalDist G w i j) = P.kappa j i (ellipticalDist G w j i) := by
    intro i j hij
    have hd := ((mem_roadDomain_iff G w).mp hw).2 i j hij
    rw [hP.kappa_symm hij hd, ellipticalDist_symm hG w i j]
  simpa [neg_mul] using sum_mul_erase_symm_sub hK (fun i ↦ z w i) (fun i ↦ h (z w i)) c

/-- Nonnegativity of `viscDissipation G P h z w` on `roadDomain G` for monotone `h`. -/
theorem viscDissipation_nonneg {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hP : IsAdmissiblePotentials G P) {h : ℝ → ℝ} (hh : Monotone h)
    (z : TrafficState n → Fin n → ℝ) {w : TrafficState n} (hw : w ∈ roadDomain G) :
    0 ≤ viscDissipation G P h z w := by
  rw [viscDissipation_def]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ ?_)
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  have hκ := hP.kappa_nonneg hij (((mem_roadDomain_iff G w).mp hw).2 i j hij)
  have hprod : 0 ≤ (z w j - z w i) * (h (z w j) - h (z w i)) := by
    rcases le_total (z w i) (z w j) with hle | hle
    · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (hh hle))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr (hh hle))
  rw [mul_assoc]
  exact mul_nonneg hκ hprod

private lemma sum_weightedForce_pairing {n : ℕ} (K : Fin n → Fin n → ℝ)
    (hK : ∀ i j, i ≠ j → K i j = K j i) (coord vel : Fin n → ℝ) :
    (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i,
        K i j * ((coord i - coord j) * (vel i - vel j)) =
      ∑ i, vel i * ∑ j ∈ Finset.univ.erase i, K i j * (coord i - coord j) := by
  have hsym := sum_mul_erase_symm_sub hK vel coord 0
  have hL : ∑ i, (vel i - 0) * ∑ j ∈ Finset.univ.erase i, K i j * (coord j - coord i) =
      -(∑ i, vel i * ∑ j ∈ Finset.univ.erase i, K i j * (coord i - coord j)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sub_zero, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hR : -(1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i,
        K i j * (vel j - vel i) * (coord j - coord i) =
      -((1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i,
        K i j * ((coord i - coord j) * (vel i - vel j))) := by
    rw [neg_mul]; congr 2
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

end SymmetryAndDissipation

/-! ### 3. Bicycle Kinematics and CLF Time-Derivative Identities -/

section TrajectoryDerivatives

/-- Predicate asserting that `w : ℝ → TrafficState n` remains in `roadDomain G` on `s : Set ℝ`
and solves the kinematic bicycle equations with two-sided derivatives and controls
`u, F : ℝ → Fin n → ℝ`. -/
def IsBicycleTrajectoryOn {n : ℕ} (G : RoadGeometry n) (w : ℝ → TrafficState n)
    (u F : ℝ → Fin n → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, w t ∈ roadDomain G ∧ ∀ i,
    HasDerivAt (fun τ ↦ posX (w τ) i) (speed (w t) i * Real.cos (heading (w t) i)) t ∧
    HasDerivAt (fun τ ↦ posY (w τ) i) (speed (w t) i * Real.sin (heading (w t) i)) t ∧
    HasDerivAt (fun τ ↦ heading (w τ) i) (u t i) t ∧
    HasDerivAt (fun τ ↦ speed (w τ) i) (F t i) t

lemma isBicycleTrajectoryOn_def {n : ℕ} (G : RoadGeometry n) (w : ℝ → TrafficState n)
    (u F : ℝ → Fin n → ℝ) (s : Set ℝ) :
    IsBicycleTrajectoryOn G w u F s ↔
      ∀ t ∈ s, w t ∈ roadDomain G ∧ ∀ i,
        HasDerivAt (fun τ ↦ posX (w τ) i) (speed (w t) i * Real.cos (heading (w t) i)) t ∧
        HasDerivAt (fun τ ↦ posY (w τ) i) (speed (w t) i * Real.sin (heading (w t) i)) t ∧
        HasDerivAt (fun τ ↦ heading (w τ) i) (u t i) t ∧
        HasDerivAt (fun τ ↦ speed (w τ) i) (F t i) t := by rfl

@[simp, grind =] theorem isBicycleTrajectoryOn_iff {n : ℕ} (G : RoadGeometry n)
    (w : ℝ → TrafficState n) (u F : ℝ → Fin n → ℝ) (s : Set ℝ) :
    IsBicycleTrajectoryOn G w u F s ↔
      ∀ t ∈ s, w t ∈ roadDomain G ∧ ∀ i,
        HasDerivAt (fun τ ↦ posX (w τ) i) (speed (w t) i * Real.cos (heading (w t) i)) t ∧
        HasDerivAt (fun τ ↦ posY (w τ) i) (speed (w t) i * Real.sin (heading (w t) i)) t ∧
        HasDerivAt (fun τ ↦ heading (w τ) i) (u t i) t ∧
        HasDerivAt (fun τ ↦ speed (w τ) i) (F t i) t := by rfl

/-- Pointwise unpacking of `IsBicycleTrajectoryOn G w u F s` at `t ∈ s`. -/
theorem IsBicycleTrajectoryOn.at_mem {n : ℕ} {G : RoadGeometry n} {w : ℝ → TrafficState n}
    {u F : ℝ → Fin n → ℝ} {s : Set ℝ} (h : IsBicycleTrajectoryOn G w u F s)
    {t : ℝ} (ht : t ∈ s) :
    w t ∈ roadDomain G ∧ ∀ i,
      HasDerivAt (fun τ ↦ posX (w τ) i) (speed (w t) i * Real.cos (heading (w t) i)) t ∧
      HasDerivAt (fun τ ↦ posY (w τ) i) (speed (w t) i * Real.sin (heading (w t) i)) t ∧
      HasDerivAt (fun τ ↦ heading (w τ) i) (u t i) t ∧
      HasDerivAt (fun τ ↦ speed (w τ) i) (F t i) t := h t ht

/-- Predicate asserting that `w : ℝ → TrafficState n` remains in `roadDomain G` on `s : Set ℝ`
and solves the kinematic bicycle equations within `s` with controls `u, F : ℝ → Fin n → ℝ`. -/
def IsBicycleTrajectoryWithinOn {n : ℕ} (G : RoadGeometry n) (w : ℝ → TrafficState n)
    (u F : ℝ → Fin n → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, w t ∈ roadDomain G ∧ ∀ i,
    HasDerivWithinAt (fun τ ↦ posX (w τ) i) (speed (w t) i * Real.cos (heading (w t) i)) s t ∧
    HasDerivWithinAt (fun τ ↦ posY (w τ) i) (speed (w t) i * Real.sin (heading (w t) i)) s t ∧
    HasDerivWithinAt (fun τ ↦ heading (w τ) i) (u t i) s t ∧
    HasDerivWithinAt (fun τ ↦ speed (w τ) i) (F t i) s t

lemma isBicycleTrajectoryWithinOn_def {n : ℕ} (G : RoadGeometry n) (w : ℝ → TrafficState n)
    (u F : ℝ → Fin n → ℝ) (s : Set ℝ) :
    IsBicycleTrajectoryWithinOn G w u F s ↔
      ∀ t ∈ s, w t ∈ roadDomain G ∧ ∀ i,
        HasDerivWithinAt (fun τ ↦ posX (w τ) i) (speed (w t) i * Real.cos (heading (w t) i)) s t ∧
        HasDerivWithinAt (fun τ ↦ posY (w τ) i) (speed (w t) i * Real.sin (heading (w t) i)) s t ∧
        HasDerivWithinAt (fun τ ↦ heading (w τ) i) (u t i) s t ∧
        HasDerivWithinAt (fun τ ↦ speed (w τ) i) (F t i) s t := by rfl

@[simp, grind =] theorem isBicycleTrajectoryWithinOn_iff {n : ℕ} (G : RoadGeometry n)
    (w : ℝ → TrafficState n) (u F : ℝ → Fin n → ℝ) (s : Set ℝ) :
    IsBicycleTrajectoryWithinOn G w u F s ↔
      ∀ t ∈ s, w t ∈ roadDomain G ∧ ∀ i,
        HasDerivWithinAt (fun τ ↦ posX (w τ) i) (speed (w t) i * Real.cos (heading (w t) i)) s t ∧
        HasDerivWithinAt (fun τ ↦ posY (w τ) i) (speed (w t) i * Real.sin (heading (w t) i)) s t ∧
        HasDerivWithinAt (fun τ ↦ heading (w τ) i) (u t i) s t ∧
        HasDerivWithinAt (fun τ ↦ speed (w τ) i) (F t i) s t := by rfl

/-- Any two-sided `IsBicycleTrajectoryOn` is also an `IsBicycleTrajectoryWithinOn` on `s`. -/
theorem IsBicycleTrajectoryOn.isBicycleTrajectoryWithinOn {n : ℕ} {G : RoadGeometry n}
    {w : ℝ → TrafficState n} {u F : ℝ → Fin n → ℝ} {s : Set ℝ}
    (h : IsBicycleTrajectoryOn G w u F s) : IsBicycleTrajectoryWithinOn G w u F s :=
  fun t ht ↦ ⟨(h t ht).1, fun i ↦ ⟨((h t ht).2 i).1.hasDerivWithinAt,
    ((h t ht).2 i).2.1.hasDerivWithinAt, ((h t ht).2 i).2.2.1.hasDerivWithinAt,
    ((h t ht).2 i).2.2.2.hasDerivWithinAt⟩⟩

/-- `HasDerivWithinAt` formula for the elliptical distance `τ ↦ ellipticalDist G (w τ) i j`
at a point `t` where `w t ∈ roadDomain G` and `i ≠ j`. -/
theorem hasDerivWithinAt_ellipticalDist {n : ℕ} {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    {w : ℝ → TrafficState n} {s : Set ℝ} {t : ℝ} (hw : w t ∈ roadDomain G) {i j : Fin n}
    (hij : i ≠ j) {dxᵢ dxⱼ dyᵢ dyⱼ : ℝ}
    (hxi : HasDerivWithinAt (fun τ ↦ posX (w τ) i) dxᵢ s t)
    (hxj : HasDerivWithinAt (fun τ ↦ posX (w τ) j) dxⱼ s t)
    (hyi : HasDerivWithinAt (fun τ ↦ posY (w τ) i) dyᵢ s t)
    (hyj : HasDerivWithinAt (fun τ ↦ posY (w τ) j) dyⱼ s t) :
    HasDerivWithinAt (fun τ ↦ ellipticalDist G (w τ) i j)
      (((posX (w t) i - posX (w t) j) * (dxᵢ - dxⱼ) +
        G.p i j * (posY (w t) i - posY (w t) j) * (dyᵢ - dyⱼ)) /
        ellipticalDist G (w t) i j) s t := by
  have hd_pos : 0 < ellipticalDist G (w t) i j := ellipticalDist_pos_of_mem_roadDomain hG hw hij
  have hsq : HasDerivWithinAt (fun τ ↦ ellipticalDistSq G (w τ) i j)
      (2 * (posX (w t) i - posX (w t) j) * (dxᵢ - dxⱼ) +
        G.p i j * (2 * (posY (w t) i - posY (w t) j) * (dyᵢ - dyⱼ))) s t := by
    simp_rw [ellipticalDistSq_def]
    exact (((hxi.sub hxj).pow 2).add (((hyi.sub hyj).pow 2).const_mul (G.p i j))).congr_deriv
      (by simp only [Pi.sub_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
  have hsq_ne : ellipticalDistSq G (w t) i j ≠ 0 := by
    rw [← ellipticalDist_sq hG (w t) i j]
    exact (sq_pos_of_pos hd_pos).ne'
  have hsqrt := hsq.sqrt hsq_ne
  simp_rw [← ellipticalDist_def] at hsqrt
  refine hsqrt.congr_deriv ?_
  field_simp [hd_pos.ne']

/-- `HasDerivAt` formula for the elliptical distance `τ ↦ ellipticalDist G (w τ) i j` at a point
`t` where `w t ∈ roadDomain G` and `i ≠ j`. -/
theorem hasDerivAt_ellipticalDist {n : ℕ} {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    {w : ℝ → TrafficState n} {t : ℝ} (hw : w t ∈ roadDomain G) {i j : Fin n} (hij : i ≠ j)
    {dxᵢ dxⱼ dyᵢ dyⱼ : ℝ}
    (hxi : HasDerivAt (fun τ ↦ posX (w τ) i) dxᵢ t)
    (hxj : HasDerivAt (fun τ ↦ posX (w τ) j) dxⱼ t)
    (hyi : HasDerivAt (fun τ ↦ posY (w τ) i) dyᵢ t)
    (hyj : HasDerivAt (fun τ ↦ posY (w τ) j) dyⱼ t) :
    HasDerivAt (fun τ ↦ ellipticalDist G (w τ) i j)
      (((posX (w t) i - posX (w t) j) * (dxᵢ - dxⱼ) +
        G.p i j * (posY (w t) i - posY (w t) j) * (dyᵢ - dyⱼ)) /
        ellipticalDist G (w t) i j) t := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_ellipticalDist hG hw hij hxi.hasDerivWithinAt hxj.hasDerivWithinAt
    hyi.hasDerivWithinAt hyj.hasDerivWithinAt

private lemma hasDerivWithinAt_potentialBarrier {n : ℕ} {G : RoadGeometry n}
    {P : CruisePotentials n} (A : ℝ) (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    {w : ℝ → TrafficState n} {u : Fin n → ℝ} {s : Set ℝ} {t : ℝ} (hw : w t ∈ roadDomain G)
    (hx : ∀ i, HasDerivWithinAt (fun τ ↦ posX (w τ) i)
      (speed (w t) i * Real.cos (heading (w t) i)) s t)
    (hy : ∀ i, HasDerivWithinAt (fun τ ↦ posY (w τ) i)
      (speed (w t) i * Real.sin (heading (w t) i)) s t)
    (hθ : ∀ i, HasDerivWithinAt (fun τ ↦ heading (w τ) i) (u i) s t) :
    HasDerivWithinAt
      (fun τ ↦ ∑ i, P.U i (posY (w τ) i) +
        (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, P.V i j (ellipticalDist G (w τ) i j) +
        A * ∑ i, (1 / (Real.cos (heading (w τ) i) - Real.cos G.phi) - 1 / (1 - Real.cos G.phi)))
      (∑ i, speed (w t) i * Real.sin (heading (w t) i) *
          (deriv (P.U i) (posY (w t) i) + latForce G P (w t) i +
            (A / (speed (w t) i * (Real.cos (heading (w t) i) - Real.cos G.phi) ^ 2)) * u i) +
        ∑ i, (speed (w t) i * Real.cos (heading (w t) i) - G.vStar) *
          longForce G P (w t) i) s t := by
  have hw' := (mem_roadDomain_iff G (w t)).mp hw
  have hbox := (mem_stateBox_iff G (w t)).mp hw'.1
  have hU : HasDerivWithinAt (fun τ ↦ ∑ i, P.U i (posY (w τ) i))
      (∑ i, deriv (P.U i) (posY (w t) i) * (speed (w t) i * Real.sin (heading (w t) i))) s t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ (((hP.U_contDiffOn i).differentiableOn
      (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds ⟨(hbox i).1, (hbox i).2.1⟩)).hasDerivAt
      |>.comp_hasDerivWithinAt t (hy i)
  have hV_sum : HasDerivWithinAt
      (fun τ ↦ ∑ i, ∑ j ∈ Finset.univ.erase i, P.V i j (ellipticalDist G (w τ) i j))
      (∑ i, ∑ j ∈ Finset.univ.erase i,
        deriv (P.V i j) (ellipticalDist G (w t) i j) *
          (((posX (w t) i - posX (w t) j) *
              (speed (w t) i * Real.cos (heading (w t) i) -
                speed (w t) j * Real.cos (heading (w t) j)) +
            G.p i j * (posY (w t) i - posY (w t) j) *
              (speed (w t) i * Real.sin (heading (w t) i) -
                speed (w t) j * Real.sin (heading (w t) j))) /
            ellipticalDist G (w t) i j)) s t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j hj ↦ by
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      exact (((hP.V_contDiffOn hij).differentiableOn (by norm_num)).differentiableAt
        (isOpen_Ioi.mem_nhds (hw'.2 i j hij))).hasDerivAt.comp_hasDerivWithinAt t
        (hasDerivWithinAt_ellipticalDist hG hw hij (hx i) (hx j) (hy i) (hy j))
  have hV : HasDerivWithinAt
      (fun τ ↦ (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, P.V i j (ellipticalDist G (w τ) i j))
      (∑ i, (speed (w t) i * Real.cos (heading (w t) i) - G.vStar) * longForce G P (w t) i +
        ∑ i, speed (w t) i * Real.sin (heading (w t) i) * latForce G P (w t) i) s t := by
    refine (hV_sum.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    let Kx : Fin n → Fin n → ℝ := fun i j ↦
      deriv (P.V i j) (ellipticalDist G (w t) i j) / ellipticalDist G (w t) i j
    let Ky : Fin n → Fin n → ℝ := fun i j ↦
      G.p i j * deriv (P.V i j) (ellipticalDist G (w t) i j) / ellipticalDist G (w t) i j
    have hKx : ∀ i j, i ≠ j → Kx i j = Kx j i := fun i j hij ↦ by
      dsimp only [Kx]
      rw [hP.deriv_V_symm hij (hw'.2 i j hij), ellipticalDist_symm hG (w t) i j]
    have hKy : ∀ i j, i ≠ j → Ky i j = Ky j i := fun i j hij ↦ by
      dsimp only [Ky]
      rw [hG.p_symm i j, hP.deriv_V_symm hij (hw'.2 i j hij), ellipticalDist_symm hG (w t) i j]
    have hpx := sum_weightedForce_pairing Kx hKx (posX (w t))
      (fun i ↦ speed (w t) i * Real.cos (heading (w t) i))
    have hpy := sum_weightedForce_pairing Ky hKy (posY (w t))
      (fun i ↦ speed (w t) i * Real.sin (heading (w t) i))
    have hlx : ∑ i, speed (w t) i * Real.cos (heading (w t) i) *
        ∑ j ∈ Finset.univ.erase i, Kx i j * (posX (w t) i - posX (w t) j) =
        ∑ i, (speed (w t) i * Real.cos (heading (w t) i) - G.vStar) * longForce G P (w t) i := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_longForce_eq_zero hG hP hw, mul_zero, sub_zero, longForce_def]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
        simp only [Kx]; ring)
    have hly : ∑ i, speed (w t) i * Real.sin (heading (w t) i) *
        ∑ j ∈ Finset.univ.erase i, Ky i j * (posY (w t) i - posY (w t) j) =
        ∑ i, speed (w t) i * Real.sin (heading (w t) i) * latForce G P (w t) i := by
      simp_rw [latForce_def]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
        simp only [Ky]; ring)
    rw [← hlx, ← hly, ← hpx, ← hpy, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Kx, Ky]; ring
  have hAng_sum : HasDerivWithinAt
      (fun τ ↦ ∑ i, (1 / (Real.cos (heading (w τ) i) - Real.cos G.phi) - 1 / (1 - Real.cos G.phi)))
      (∑ i, Real.sin (heading (w t) i) * u i /
        (Real.cos (heading (w t) i) - Real.cos G.phi) ^ 2) s t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ by
      have hden_ne := (sub_pos.mpr (hG.cos_phi_lt_cos_of_abs_lt
        (abs_lt.mpr ⟨(hbox i).2.2.1, (hbox i).2.2.2.1⟩))).ne'
      have hinv := (((((hθ i).cos).sub_const _).inv hden_ne).sub_const (1 / (1 - Real.cos G.phi)))
      simp_rw [← one_div] at hinv
      refine hinv.congr_deriv ?_
      field_simp [hden_ne]
  refine ((hU.add hV).add (hAng_sum.const_mul A)).congr_deriv ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [add_assoc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hv_ne := (hbox i).2.2.2.2.1.ne'
  have hcos_ne := (sub_pos.mpr (hG.cos_phi_lt_cos_of_abs_lt
    (abs_lt.mpr ⟨(hbox i).2.2.1, (hbox i).2.2.2.1⟩))).ne'
  field_simp [hv_ne, hcos_ne]; ring

/-- `HasDerivWithinAt` formula for `newtonianCLF G P A b` along bicycle kinematics. -/
theorem hasDerivWithinAt_newtonianCLF {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    {A b : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    {w : ℝ → TrafficState n} {u F : Fin n → ℝ} {s : Set ℝ} {t : ℝ} (hw : w t ∈ roadDomain G)
    (hx : ∀ i, HasDerivWithinAt (fun τ ↦ posX (w τ) i)
      (speed (w t) i * Real.cos (heading (w t) i)) s t)
    (hy : ∀ i, HasDerivWithinAt (fun τ ↦ posY (w τ) i)
      (speed (w t) i * Real.sin (heading (w t) i)) s t)
    (hθ : ∀ i, HasDerivWithinAt (fun τ ↦ heading (w τ) i) (u i) s t)
    (hv : ∀ i, HasDerivWithinAt (fun τ ↦ speed (w τ) i) (F i) s t) :
    HasDerivWithinAt (fun τ ↦ newtonianCLF G P A b (w τ))
      (∑ i, (speed (w t) i * Real.cos (heading (w t) i) - G.vStar) *
          (F i * Real.cos (heading (w t) i) + longForce G P (w t) i) +
        ∑ i, speed (w t) i * Real.sin (heading (w t) i) *
          (b * Real.sin (heading (w t) i) * F i + steerBaseDenom G A b (w t) i * u i +
            deriv (P.U i) (posY (w t) i) + latForce G P (w t) i)) s t := by
  have heq : (fun τ ↦ newtonianCLF G P A b (w τ)) = fun τ ↦
      ((1 / 2 : ℝ) * ∑ i, (speed (w τ) i * Real.cos (heading (w τ) i) - G.vStar) ^ 2 +
        (b / 2) * ∑ i, speed (w τ) i ^ 2 * Real.sin (heading (w τ) i) ^ 2) +
      (∑ i, P.U i (posY (w τ) i) +
        (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, P.V i j (ellipticalDist G (w τ) i j) +
        A * ∑ i, (1 / (Real.cos (heading (w τ) i) - Real.cos G.phi) -
          1 / (1 - Real.cos G.phi))) := funext fun τ ↦ by rw [newtonianCLF_def]; ring
  rw [heq]
  have hbox := (mem_stateBox_iff G (w t)).mp ((mem_roadDomain_iff G (w t)).mp hw).1
  have hs1 : HasDerivWithinAt
      (fun τ ↦ ∑ i, (speed (w τ) i * Real.cos (heading (w τ) i) - G.vStar) ^ 2)
      (∑ i, 2 * (speed (w t) i * Real.cos (heading (w t) i) - G.vStar) *
        (F i * Real.cos (heading (w t) i) - speed (w t) i * Real.sin (heading (w t) i) * u i))
      s t :=
    (HasDerivWithinAt.fun_sum fun i _ ↦
      (((hv i).mul (hθ i).cos).sub_const G.vStar).pow 2).congr_deriv
      (Finset.sum_congr rfl fun i _ ↦ by
        simp only [Pi.mul_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
  have hs2 : HasDerivWithinAt (fun τ ↦ ∑ i, speed (w τ) i ^ 2 * Real.sin (heading (w τ) i) ^ 2)
      (∑ i, 2 * speed (w t) i * Real.sin (heading (w t) i) *
        (Real.sin (heading (w t) i) * F i + speed (w t) i * Real.cos (heading (w t) i) * u i))
      s t :=
    (HasDerivWithinAt.fun_sum fun i _ ↦
      ((hv i).pow 2).mul (((hθ i).sin).pow 2)).congr_deriv
      (Finset.sum_congr rfl fun i _ ↦ by
        simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
  refine (((hs1.const_mul (1 / 2 : ℝ)).add (hs2.const_mul (b / 2))).add
    (hasDerivWithinAt_potentialBarrier A hG hP hw hx hy hθ)).congr_deriv ?_
  simp_rw [steerBaseDenom_def, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hv_ne := (hbox i).2.2.2.2.1.ne'
  have hcos_ne := (sub_pos.mpr (hG.cos_phi_lt_cos_of_abs_lt
    (abs_lt.mpr ⟨(hbox i).2.2.1, (hbox i).2.2.2.1⟩))).ne'
  field_simp [hv_ne, hcos_ne]; ring

/-- `HasDerivAt` formula for `newtonianCLF G P A b` along bicycle kinematics. -/
theorem hasDerivAt_newtonianCLF {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    {A b : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    {w : ℝ → TrafficState n} {u F : Fin n → ℝ} {t : ℝ} (hw : w t ∈ roadDomain G)
    (hx : ∀ i, HasDerivAt (fun τ ↦ posX (w τ) i)
      (speed (w t) i * Real.cos (heading (w t) i)) t)
    (hy : ∀ i, HasDerivAt (fun τ ↦ posY (w τ) i)
      (speed (w t) i * Real.sin (heading (w t) i)) t)
    (hθ : ∀ i, HasDerivAt (fun τ ↦ heading (w τ) i) (u i) t)
    (hv : ∀ i, HasDerivAt (fun τ ↦ speed (w τ) i) (F i) t) :
    HasDerivAt (fun τ ↦ newtonianCLF G P A b (w τ))
      (∑ i, (speed (w t) i * Real.cos (heading (w t) i) - G.vStar) *
          (F i * Real.cos (heading (w t) i) + longForce G P (w t) i) +
        ∑ i, speed (w t) i * Real.sin (heading (w t) i) *
          (b * Real.sin (heading (w t) i) * F i + steerBaseDenom G A b (w t) i * u i +
            deriv (P.U i) (posY (w t) i) + latForce G P (w t) i)) t := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_newtonianCLF hG hP hw (fun i ↦ (hx i).hasDerivWithinAt)
    (fun i ↦ (hy i).hasDerivWithinAt) (fun i ↦ (hθ i).hasDerivWithinAt)
    (fun i ↦ (hv i).hasDerivWithinAt)

/-- `HasDerivWithinAt` formula for `relativisticCLF G P A b` along bicycle kinematics. -/
theorem hasDerivWithinAt_relativisticCLF {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    {A b : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    {w : ℝ → TrafficState n} {u F : Fin n → ℝ} {s : Set ℝ} {t : ℝ} (hw : w t ∈ roadDomain G)
    (hx : ∀ i, HasDerivWithinAt (fun τ ↦ posX (w τ) i)
      (speed (w t) i * Real.cos (heading (w t) i)) s t)
    (hy : ∀ i, HasDerivWithinAt (fun τ ↦ posY (w τ) i)
      (speed (w t) i * Real.sin (heading (w t) i)) s t)
    (hθ : ∀ i, HasDerivWithinAt (fun τ ↦ heading (w τ) i) (u i) s t)
    (hv : ∀ i, HasDerivWithinAt (fun τ ↦ speed (w τ) i) (F i) s t) :
    HasDerivWithinAt (fun τ ↦ relativisticCLF G P A b (w τ))
      (∑ i, speed (w t) i * Real.sin (heading (w t) i) *
          (deriv (P.U i) (posY (w t) i) +
            (A / (Real.cos (heading (w t) i) - Real.cos G.phi) ^ 2 +
              ((b - 1) * speed (w t) i * Real.cos (heading (w t) i) + G.vStar) /
                (G.vMax - speed (w t) i)) * (u i / speed (w t) i) +
            (b * G.vMax * Real.sin (heading (w t) i) /
              (2 * (G.vMax - speed (w t) i) ^ 2 * speed (w t) i)) * F i +
            latForce G P (w t) i) +
        ∑ i, (speed (w t) i * Real.cos (heading (w t) i) - G.vStar) *
          (F i * ((G.vMax * speed (w t) i * Real.cos (heading (w t) i) +
            G.vStar * G.vMax - 2 * G.vStar * speed (w t) i) /
              (2 * (G.vMax - speed (w t) i) ^ 2 * speed (w t) i ^ 2)) +
            longForce G P (w t) i)) s t := by
  have heq : (fun τ ↦ relativisticCLF G P A b (w τ)) = fun τ ↦
      (1 / 2 : ℝ) * ∑ i, ((speed (w τ) i * Real.cos (heading (w τ) i) - G.vStar) ^ 2 +
          b * speed (w τ) i ^ 2 * Real.sin (heading (w τ) i) ^ 2) /
        ((G.vMax - speed (w τ) i) * speed (w τ) i) +
      (∑ i, P.U i (posY (w τ) i) +
        (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, P.V i j (ellipticalDist G (w τ) i j) +
        A * ∑ i, (1 / (Real.cos (heading (w τ) i) - Real.cos G.phi) -
          1 / (1 - Real.cos G.phi))) := funext fun τ ↦ by rw [relativisticCLF_def]; ring
  rw [heq]
  have hbox := (mem_stateBox_iff G (w t)).mp ((mem_roadDomain_iff G (w t)).mp hw).1
  have hi : ∀ i, HasDerivWithinAt
      (fun τ ↦ ((speed (w τ) i * Real.cos (heading (w τ) i) - G.vStar) ^ 2 +
          b * speed (w τ) i ^ 2 * Real.sin (heading (w τ) i) ^ 2) /
        ((G.vMax - speed (w τ) i) * speed (w τ) i))
      (((2 * (speed (w t) i * Real.cos (heading (w t) i) - G.vStar) *
            (F i * Real.cos (heading (w t) i) - speed (w t) i * Real.sin (heading (w t) i) * u i) +
            (b * (2 * speed (w t) i * F i) * Real.sin (heading (w t) i) ^ 2 +
              b * speed (w t) i ^ 2 *
                (2 * Real.sin (heading (w t) i) * (Real.cos (heading (w t) i) * u i)))) *
            ((G.vMax - speed (w t) i) * speed (w t) i) -
          ((speed (w t) i * Real.cos (heading (w t) i) - G.vStar) ^ 2 +
            b * speed (w t) i ^ 2 * Real.sin (heading (w t) i) ^ 2) *
            (-F i * speed (w t) i + (G.vMax - speed (w t) i) * F i)) /
          ((G.vMax - speed (w t) i) * speed (w t) i) ^ 2) s t := fun i ↦ by
    have h1 := (((hv i).mul (hθ i).cos).sub_const G.vStar).pow 2
    have h2 := (((hv i).pow 2).const_mul b).mul (((hθ i).sin).pow 2)
    have hden := ((hasDerivWithinAt_const t s G.vMax).sub (hv i)).mul (hv i)
    have hden_ne := mul_ne_zero (sub_pos.mpr (hbox i).2.2.2.2.2).ne' (hbox i).2.2.2.2.1.ne'
    refine ((h1.add h2).fun_div hden hden_ne).congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply,
      Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hsum := HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hi i
  refine ((hsum.const_mul (1 / 2 : ℝ)).add
    (hasDerivWithinAt_potentialBarrier A hG hP hw hx hy hθ)).congr_deriv ?_
  rw [Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hv_ne := (hbox i).2.2.2.2.1.ne'
  have hvm_ne := (sub_pos.mpr (hbox i).2.2.2.2.2).ne'
  have hcos_ne := (sub_pos.mpr (hG.cos_phi_lt_cos_of_abs_lt
    (abs_lt.mpr ⟨(hbox i).2.2.1, (hbox i).2.2.2.1⟩))).ne'
  field_simp [hv_ne, hvm_ne, hcos_ne]; ring

/-- `HasDerivAt` formula for `relativisticCLF G P A b` along bicycle kinematics. -/
theorem hasDerivAt_relativisticCLF {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    {A b : ℝ} (hG : IsAdmissibleRoad G) (hP : IsAdmissiblePotentials G P)
    {w : ℝ → TrafficState n} {u F : Fin n → ℝ} {t : ℝ} (hw : w t ∈ roadDomain G)
    (hx : ∀ i, HasDerivAt (fun τ ↦ posX (w τ) i)
      (speed (w t) i * Real.cos (heading (w t) i)) t)
    (hy : ∀ i, HasDerivAt (fun τ ↦ posY (w τ) i)
      (speed (w t) i * Real.sin (heading (w t) i)) t)
    (hθ : ∀ i, HasDerivAt (fun τ ↦ heading (w τ) i) (u i) t)
    (hv : ∀ i, HasDerivAt (fun τ ↦ speed (w τ) i) (F i) t) :
    HasDerivAt (fun τ ↦ relativisticCLF G P A b (w τ))
      (∑ i, speed (w t) i * Real.sin (heading (w t) i) *
          (deriv (P.U i) (posY (w t) i) +
            (A / (Real.cos (heading (w t) i) - Real.cos G.phi) ^ 2 +
              ((b - 1) * speed (w t) i * Real.cos (heading (w t) i) + G.vStar) /
                (G.vMax - speed (w t) i)) * (u i / speed (w t) i) +
            (b * G.vMax * Real.sin (heading (w t) i) /
              (2 * (G.vMax - speed (w t) i) ^ 2 * speed (w t) i)) * F i +
            latForce G P (w t) i) +
        ∑ i, (speed (w t) i * Real.cos (heading (w t) i) - G.vStar) *
          (F i * ((G.vMax * speed (w t) i * Real.cos (heading (w t) i) +
            G.vStar * G.vMax - 2 * G.vStar * speed (w t) i) /
              (2 * (G.vMax - speed (w t) i) ^ 2 * speed (w t) i ^ 2)) +
            longForce G P (w t) i)) t := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_relativisticCLF hG hP hw (fun i ↦ (hx i).hasDerivWithinAt)
    (fun i ↦ (hy i).hasDerivWithinAt) (fun i ↦ (hθ i).hasDerivWithinAt)
    (fun i ↦ (hv i).hasDerivWithinAt)

end TrajectoryDerivatives

end Papers.arxiv_2203_02788
