module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Calamai, Gennaro Infante, "On
   fourth order retarded equations with functional boundary conditions: a unified approach",
   arXiv:2209.04619, https://arxiv.org/abs/2209.04619, DOI:
   https://doi.org/10.3934/dcdss.2023006. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04619.GreenKernels

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# $C^2([-r, 1], \mathbb{R})$ Heaviside Lifts, Prolongations, and Green Integral Operator

This module formalizes the $C^2([-r, 1], \mathbb{R})$ Heaviside lifts $t \mapsto k_j(t, s) H(t)$
and $t \mapsto \gamma_{j, 3}(t) H(t)$, the $C^2$-prolongation $\widehat\psi_j$ of
$\psi \in C^2([-r, 0], \mathbb{R})$, the $L^1([0, 1])$ Green integral operator solving
$-u^{(4)} = y$ on $[0, 1]$ with $u(0) = u'(0) = u''(0) = u^{(j)}(1) = 0$, and disproofs of the
source formula typos for $j = 1$ and $j = 2$ from A. Calamai and G. Infante (`arXiv:2209.04619`).

## Source correspondence

Corresponds to `main.tex`:
* **Section 3** (lines 205–285, ): realized by `j = 3`.
* **Section 3.1** (lines 362–553): unified approach for `j = 0, 1, 2`.

## Formalization Notes

* **Erratum 1** (`main.tex` line 490): for $j = 1$, the source prints
  $\gamma_3(t) = \frac{1}{2}t^3$, failing $u'(1) = 1$ (disproved in
  `not_solves_bc1_gamma3_source_typo`). Repaired to $\frac{1}{3}t^3$ in `boundaryPoly 1 3`.
* **Erratum 2** (`main.tex` line 513): for $j = 2$, the source prints upper branch
  $\frac{1}{6}t^3(1 - s)^2$, which is discontinuous and fails the BVP (disproved in
  `not_continuousOn_bc2GreenKernelSourceTypo`, `not_solves_homogBVP_bc2GreenKernelSourceTypo`).
  Repaired to $\frac{1}{6}t^3(1 - s)$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2209_04619

/-! ### $C^2([-r, 1], \mathbb{R})$ Heaviside lifts and prolongation $\widehat\psi_j$ -/

section ContDiffLiftsAndProlongation

private lemma hasDerivAt_posPow {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ max x 0 ^ (k + 1)) ((k + 1 : ℕ) * max t 0 ^ k) t := by
  have hk0 : k ≠ 0 := by omega
  have h0 : (0 : ℝ) ^ (k + 1) = 0 := zero_pow (Nat.succ_ne_zero k)
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds ht] with y hy; simp [max_eq_right hy.le, h0])).congr_deriv
      (by simp [ht.le, zero_pow hk0])
  · have hr : HasDerivWithinAt (fun x : ℝ ↦ max x 0 ^ (k + 1)) 0 (Set.Ici 0) 0 :=
      ((hasDerivAt_pow (k + 1) (0 : ℝ)).hasDerivWithinAt.congr
        (fun y hy ↦ by simp [max_eq_left (Set.mem_Ici.mp hy)]) (by simp [h0])).congr_deriv
        (by simp [zero_pow hk0])
    have hl : HasDerivWithinAt (fun x : ℝ ↦ max x 0 ^ (k + 1)) 0 (Set.Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr
        (fun y hy ↦ by simp [max_eq_right (Set.mem_Iic.mp hy), h0]) (by simp [h0])
    have h0'' : ((k : ℝ) + 1) * (0 : ℝ) ^ k = 0 := by rw [zero_pow hk0, mul_zero]
    simpa [hasDerivWithinAt_univ, Set.Ici_union_Iic, h0''] using hr.union hl
  · exact ((hasDerivAt_pow (k + 1) t).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ht] with y hy; simp [max_eq_left hy.le])).congr_deriv
      (by simp [ht.le])

private noncomputable def greenKernelRightJet (j : Fin 4) (s : ℝ) : ℕ → ℝ → ℝ
  | 0, t => (boundaryCoeff j s * t ^ 3 - max (t - s) 0 ^ 3) / 6
  | 1, t => (boundaryCoeff j s * (3 * t ^ 2) - 3 * max (t - s) 0 ^ 2) / 6
  | 2, t => (boundaryCoeff j s * (6 * t) - 6 * max (t - s) 0) / 6
  | _ + 3, _ => 0
private lemma continuousOn_greenKernelRightJet (j : Fin 4) (s : ℝ) {m : ℕ} (hm : m ≤ 2) :
    ContinuousOn (greenKernelRightJet j s m) (Set.Icc 0 1) := by
  have hmax : Continuous (fun t : ℝ ↦ max (t - s) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  rcases m with _ | _ | _ | m
  · exact (((continuous_const.mul (continuous_pow 3)).sub (hmax.pow 3)).div_const 6).continuousOn
  · exact (((continuous_const.mul (continuous_const.mul (continuous_pow 2))).sub
      (continuous_const.mul (hmax.pow 2))).div_const 6).continuousOn
  · exact (((continuous_const.mul (continuous_const.mul continuous_id)).sub
      (continuous_const.mul hmax)).div_const 6).continuousOn
  · omega
private lemma hasDerivAt_greenKernelRightJet (j : Fin 4) (s : ℝ) {m : ℕ} (hm : m < 2) (t : ℝ) :
    HasDerivAt (greenKernelRightJet j s m) (greenKernelRightJet j s (m + 1) t) t := by
  rcases m with _ | _ | m
  · exact (((hasDerivAt_pow 3 t).const_mul (boundaryCoeff j s)).sub (by
      simpa [Function.comp_def] using (hasDerivAt_posPow (k := 2) (by decide) (t - s)).comp t
        ((hasDerivAt_id t).sub_const s) : HasDerivAt (fun x : ℝ ↦ max (x - s) 0 ^ 3)
          (3 * max (t - s) 0 ^ 2) t)).div_const 6 |>.congr_deriv (by simp [greenKernelRightJet])
  · have h1 : HasDerivAt (fun x : ℝ ↦ boundaryCoeff j s * (3 * x ^ 2))
        (boundaryCoeff j s * (6 * t)) t :=
      (((hasDerivAt_pow 2 t).const_mul 3).const_mul (boundaryCoeff j s)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ 3 * max (x - s) 0 ^ 2) (6 * max (t - s) 0) t := by
      simpa [Function.comp_def] using (((hasDerivAt_posPow (k := 1) (by decide) (t - s)).comp t
        ((hasDerivAt_id t).sub_const s)).const_mul 3).congr_deriv (by norm_num; ring)
    exact ((h1.sub h2).div_const 6).congr_deriv (by simp [greenKernelRightJet])
  · omega

private noncomputable def greenKernelRightPiece (j : Fin 4) (s : Set.Icc (0 : ℝ) 1) :
    ContDiffIcc 2 0 1 ℝ :=
  ContDiffIcc.ofJet (J := greenKernelRightJet j s.1) zero_lt_one
    (fun _ hm ↦ continuousOn_greenKernelRightJet j s.1 hm)
    (fun _ hm t _ ↦ hasDerivAt_greenKernelRightJet j s.1 hm t)

private lemma greenKernelRightPiece_match (j : Fin 4) {r : ℝ} (hr : 0 < r)
    (s : Set.Icc (0 : ℝ) 1) (m : Fin 3) :
    (0 : ContDiffIcc 2 (-r) 0 ℝ).derivMap m ⟨0, ⟨by linarith, le_rfl⟩⟩ =
      (greenKernelRightPiece j s).derivMap m ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by
  rw [ContDiffIcc.derivMap_zero, ContinuousMap.zero_apply, greenKernelRightPiece,
    ContDiffIcc.ofJet_derivMap_apply]
  fin_cases m <;> simp [greenKernelRightJet, max_eq_right (neg_nonpos.mpr s.2.1)]

/-- The $C^2([-r, 1], \mathbb{R})$ Heaviside lift $t \mapsto k_j(t, s) H(t)$ of the Green's
kernel for $s \in [0, 1]$ and $r > 0$. -/
noncomputable def greenKernelContDiff (j : Fin 4) {r : ℝ} (hr : 0 < r)
    (s : Set.Icc (0 : ℝ) 1) : ContDiffIcc 2 (-r) 1 ℝ :=
  ContDiffIcc.glue (by linarith [hr] : -r < 0) zero_lt_one 0 (greenKernelRightPiece j s)
    (greenKernelRightPiece_match j hr s)

@[simp, grind =]
theorem greenKernelContDiff_apply (j : Fin 4) {r : ℝ} (hr : 0 < r)
    (s : Set.Icc (0 : ℝ) 1) (x : Set.Icc (-r) 1) :
    greenKernelContDiff j hr s x = greenKernel j x.1 s.1 * heaviside x.1 := by
  by_cases hx : x.1 ≤ 0
  · rw [greenKernelContDiff, ContDiffIcc.glue_apply_left _ _ _ _ _ x hx, ContDiffIcc.zero_apply]
    rcases eq_or_lt_of_le hx with hx0 | hx0 <;> simp [hx0, s.2.1]
  · have hx0 : 0 ≤ x.1 := (not_le.mp hx).le
    rw [greenKernelContDiff, ContDiffIcc.glue_apply_right _ _ _ _ _ x hx0,
      greenKernelRightPiece, ContDiffIcc.ofJet_apply, greenKernelRightJet]
    dsimp only; rw [heaviside_of_nonneg hx0, mul_one, greenKernel_eq_sub_max_pow]; ring

/-- For every $j \in \{0, 1, 2, 3\}$, $r > 0$, and $s \in [0, 1]$, `greenKernelContDiff j hr s`
belongs to `delayZeroCone r`. -/
theorem greenKernelContDiff_mem_delayZeroCone (j : Fin 4) {r : ℝ} (hr : 0 < r)
    (s : Set.Icc (0 : ℝ) 1) : greenKernelContDiff j hr s ∈ delayZeroCone r := by
  rw [mem_delayZeroCone_iff_restrict_eq_zero hr]
  refine ⟨fun x ↦ ?_, ContDiffIcc.restrictCLM_glue_left _ _ _ _ _⟩
  rw [greenKernelContDiff_apply]
  by_cases hx : 0 ≤ x.1
  · rw [heaviside_of_nonneg hx, mul_one]; exact greenKernel_nonneg j ⟨hx, x.2.2⟩ s.2
  · rw [heaviside_of_neg (not_le.mp hx), mul_zero]

private noncomputable def boundaryPoly3Coeff (j : Fin 4) : ℝ :=
  match j with | 0 => 1 | 1 => 1 / 3 | 2 => 1 / 6 | 3 => 1 / 6
private lemma boundaryPoly3Coeff_nonneg (j : Fin 4) : 0 ≤ boundaryPoly3Coeff j := by
  fin_cases j <;> dsimp [boundaryPoly3Coeff] <;> norm_num
private lemma boundaryPoly_three_eq (j : Fin 4) (t : ℝ) :
    boundaryPoly j 3 t = boundaryPoly3Coeff j * t ^ 3 := by
  fin_cases j <;> simp [boundaryPoly3Coeff] <;> ring

/-- The $C^2([-r, 1], \mathbb{R})$ Heaviside lift $t \mapsto \gamma_{j, 3}(t) H(t)$ of the right
boundary basis polynomial. -/
noncomputable def boundaryKernelContDiff (j : Fin 4) {r : ℝ} (hr : 0 < r) :
    ContDiffIcc 2 (-r) 1 ℝ := boundaryPoly3Coeff j • cubicConeWitness hr

@[simp, grind =]
theorem boundaryKernelContDiff_apply (j : Fin 4) {r : ℝ} (hr : 0 < r) (x : Set.Icc (-r) 1) :
    boundaryKernelContDiff j hr x = boundaryPoly j 3 x.1 * heaviside x.1 := by
  rw [boundaryKernelContDiff, ContDiffIcc.smul_apply, smul_eq_mul, boundaryPoly_three_eq]
  by_cases hx : x.1 ≤ 0
  · rw [cubicConeWitness_apply_of_nonpos hr x hx, mul_zero]
    rcases eq_or_lt_of_le hx with hx0 | hx0 <;> simp [hx0]
  · have hx0 : 0 ≤ x.1 := (not_le.mp hx).le
    rw [cubicConeWitness_apply_of_nonneg hr x hx0, heaviside_of_nonneg hx0, mul_one]

/-- On $[-r, 0]$, all derivatives of `boundaryKernelContDiff j hr` of orders $m \in \{0, 1, 2\}$
vanish identically. -/
theorem boundaryKernelContDiff_derivMap_apply_of_nonpos (j : Fin 4) {r : ℝ} (hr : 0 < r)
    (m : Fin 3) {x : Set.Icc (-r) 1} (hx : x.1 ≤ 0) :
    (boundaryKernelContDiff j hr).derivMap m x = 0 := by
  rw [boundaryKernelContDiff, ContDiffIcc.derivMap_smul, ContinuousMap.smul_apply, smul_eq_mul]
  have hcw := (mem_delayZeroCone_iff.mp (cubicConeWitness_mem_delayZeroCone hr)).2 x hx
  have hm : (cubicConeWitness hr).derivMap m x = 0 := by
    fin_cases m <;> [simpa using hcw.1; exact hcw.2.1; exact hcw.2.2]
  rw [hm, mul_zero]

/-- On $[0, 1]$, `boundaryKernelContDiff j hr` agrees with `boundaryPoly j 3`. -/
theorem eqOn_extend_boundaryKernelContDiff_Icc_zero_one (j : Fin 4) {r : ℝ} (hr : 0 < r) :
    Set.EqOn (boundaryKernelContDiff j hr).extend (boundaryPoly j 3) (Set.Icc 0 1) := fun t ht ↦ by
  rw [(boundaryKernelContDiff j hr).extend_of_mem ⟨by linarith [hr, ht.1], ht.2⟩,
    boundaryKernelContDiff_apply, heaviside_of_nonneg ht.1, mul_one]

/-- On $[0, 1]$, all derivatives of `boundaryKernelContDiff j hr` of orders $m \in \{0, 1, 2\}$
coincide with `iteratedDeriv m (boundaryPoly j 3)`. -/
theorem boundaryKernelContDiff_derivMap_apply_of_nonneg (j : Fin 4) {r : ℝ} (hr : 0 < r)
    (m : Fin 3) {x : Set.Icc (-r) 1} (hx : 0 ≤ x.1) :
    (boundaryKernelContDiff j hr).derivMap m x = iteratedDeriv m (boundaryPoly j 3) x.1 := by
  let y : Set.Icc (0 : ℝ) 1 := ⟨x.1, ⟨hx, x.2.2⟩⟩
  rw [← ContDiffIcc.restrictCLM_derivMap_apply_of_lt (k := 2) (F := ℝ)
      (by linarith [hr] : -r ≤ 0) le_rfl zero_lt_one (boundaryKernelContDiff j hr) m y,
    ContDiffIcc.derivMap_apply_eq_iteratedDerivWithin]
  have heq : Set.EqOn (ContDiffIcc.restrictCLM (by linarith [hr] : -r ≤ 0) le_rfl
      (boundaryKernelContDiff j hr)).extend (boundaryPoly j 3) (Set.Icc 0 1) := fun t ht ↦ by
    rw [ContDiffIcc.extend_of_mem _ ht, ContDiffIcc.restrictCLM_apply,
      ← (boundaryKernelContDiff j hr).extend_of_mem ⟨by linarith [hr, ht.1], ht.2⟩]
    exact eqOn_extend_boundaryKernelContDiff_Icc_zero_one j hr ht
  rw [iteratedDerivWithin_congr heq y.2, iteratedDerivWithin_boundaryPoly_eq j 3 m y.2]

/-- For every $j \in \{0, 1, 2, 3\}$ and $r > 0$, `boundaryKernelContDiff j hr` belongs to
`delayZeroCone r`. -/
theorem boundaryKernelContDiff_mem_delayZeroCone (j : Fin 4) {r : ℝ} (hr : 0 < r) :
    boundaryKernelContDiff j hr ∈ delayZeroCone r :=
  (isProperConvexCone_delayZeroCone r).smul_mem (boundaryPoly3Coeff_nonneg j)
    (cubicConeWitness_mem_delayZeroCone hr)

private noncomputable def prolongRightFun (j : Fin 4) {r : ℝ} (hr : 0 < r)
    (ψ : ContDiffIcc 2 (-r) 0 ℝ) (t : ℝ) : ℝ :=
  boundaryPoly j 0 t * ψ ⟨0, ⟨by linarith, le_rfl⟩⟩ +
  boundaryPoly j 1 t * ψ.derivMap 1 ⟨0, ⟨by linarith, le_rfl⟩⟩ +
  boundaryPoly j 2 t * ψ.derivMap 2 ⟨0, ⟨by linarith, le_rfl⟩⟩
private lemma contDiff_prolongRightFun (j : Fin 4) {r : ℝ} (hr : 0 < r)
    (ψ : ContDiffIcc 2 (-r) 0 ℝ) : ContDiff ℝ ∞ (prolongRightFun j hr ψ) :=
  (((contDiff_boundaryPoly j 0).mul contDiff_const).add
    ((contDiff_boundaryPoly j 1).mul contDiff_const)).add
    ((contDiff_boundaryPoly j 2).mul contDiff_const)
private lemma iteratedDeriv_prolongRightFun (j : Fin 4) {r : ℝ} (hr : 0 < r)
    (ψ : ContDiffIcc 2 (-r) 0 ℝ) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (prolongRightFun j hr ψ) t =
      iteratedDeriv m (boundaryPoly j 0) t * ψ ⟨0, ⟨by linarith, le_rfl⟩⟩ +
      iteratedDeriv m (boundaryPoly j 1) t * ψ.derivMap 1 ⟨0, ⟨by linarith, le_rfl⟩⟩ +
      iteratedDeriv m (boundaryPoly j 2) t * ψ.derivMap 2 ⟨0, ⟨by linarith, le_rfl⟩⟩ := by
  have hca (i : Fin 4) (c : ℝ) : ContDiffAt ℝ m (fun τ ↦ boundaryPoly j i τ * c) t :=
    ((contDiff_boundaryPoly j i).contDiffAt.mul contDiffAt_const).of_le (by simp)
  unfold prolongRightFun
  rw [iteratedDeriv_fun_add ((hca 0 _).add (hca 1 _)) (hca 2 _),
    iteratedDeriv_fun_add (hca 0 _) (hca 1 _),
    iteratedDeriv_mul_const_field, iteratedDeriv_mul_const_field, iteratedDeriv_mul_const_field]
private noncomputable def prolongRightPiece (j : Fin 4) {r : ℝ} (hr : 0 < r)
    (ψ : ContDiffIcc 2 (-r) 0 ℝ) : ContDiffIcc 2 0 1 ℝ :=
  ContDiffIcc.ofContDiffOn _ ((contDiff_prolongRightFun j hr ψ).contDiffOn.of_le (by simp))
private lemma prolongRightPiece_match (j : Fin 4) {r : ℝ} (hr : 0 < r)
    (ψ : ContDiffIcc 2 (-r) 0 ℝ) (m : Fin 3) :
    ψ.derivMap m ⟨0, ⟨by linarith, le_rfl⟩⟩ =
      (prolongRightPiece j hr ψ).derivMap m ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by
  rw [prolongRightPiece, ContDiffIcc.ofContDiffOn_derivMap_apply,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((contDiff_prolongRightFun j hr ψ).contDiffAt.of_le (by simp))
      (Set.left_mem_Icc.mpr zero_le_one), iteratedDeriv_prolongRightFun]
  have h0 := iteratedDeriv_boundaryPoly_castSucc_zero j 0 m
  have h1 := iteratedDeriv_boundaryPoly_castSucc_zero j 1 m
  have h2 := iteratedDeriv_boundaryPoly_castSucc_zero j 2 m
  fin_cases m <;> simp at h0 h1 h2 ⊢ <;> simp [h0, h1, h2]

/-- The $C^2([-r, 1], \mathbb{R})$ prolongation $\widehat\psi_j$ of $\psi \in C^2([-r, 0],
\mathbb{R})$ ($r > 0$). -/
noncomputable def prolongInitialDatum (j : Fin 4) {r : ℝ} (hr : 0 < r)
    (ψ : ContDiffIcc 2 (-r) 0 ℝ) : ContDiffIcc 2 (-r) 1 ℝ :=
  ContDiffIcc.glue (by linarith [hr] : -r < 0) zero_lt_one ψ (prolongRightPiece j hr ψ)
    (prolongRightPiece_match j hr ψ)

/-- On $[-r, 0]$, `prolongInitialDatum j hr ψ` agrees with $\psi$. -/
theorem prolongInitialDatum_apply_of_nonpos (j : Fin 4) {r : ℝ} (hr : 0 < r)
    (ψ : ContDiffIcc 2 (-r) 0 ℝ) {x : Set.Icc (-r) 1} (hx : x.1 ≤ 0) :
    prolongInitialDatum j hr ψ x = ψ ⟨x.1, ⟨x.2.1, hx⟩⟩ :=
  ContDiffIcc.glue_apply_left _ _ _ _ _ x hx

/-- On $[0, 1]$, `prolongInitialDatum j hr ψ` evaluates to
$\gamma_{j, 0}(t) \psi(0) + \gamma_{j, 1}(t) \psi'(0) + \gamma_{j, 2}(t) \psi''(0)$. -/
theorem prolongInitialDatum_apply_of_nonneg (j : Fin 4) {r : ℝ} (hr : 0 < r)
    (ψ : ContDiffIcc 2 (-r) 0 ℝ) {x : Set.Icc (-r) 1} (hx : 0 ≤ x.1) :
    prolongInitialDatum j hr ψ x =
      boundaryPoly j 0 x.1 * ψ ⟨0, ⟨by linarith, le_rfl⟩⟩ +
      boundaryPoly j 1 x.1 * ψ.derivMap 1 ⟨0, ⟨by linarith, le_rfl⟩⟩ +
      boundaryPoly j 2 x.1 * ψ.derivMap 2 ⟨0, ⟨by linarith, le_rfl⟩⟩ := by
  rw [prolongInitialDatum, ContDiffIcc.glue_apply_right _ _ _ _ _ x hx, prolongRightPiece,
    ContDiffIcc.ofContDiffOn_apply]; rfl

/-- On $[-r, 0]$, all derivatives of `prolongInitialDatum j hr ψ` of orders $m \in \{0, 1, 2\}$
agree with those of $\psi$. -/
theorem prolongInitialDatum_derivMap_apply_of_nonpos (j : Fin 4) {r : ℝ} (hr : 0 < r)
    (ψ : ContDiffIcc 2 (-r) 0 ℝ) (m : Fin 3) {x : Set.Icc (-r) 1} (hx : x.1 ≤ 0) :
    (prolongInitialDatum j hr ψ).derivMap m x = ψ.derivMap m ⟨x.1, ⟨x.2.1, hx⟩⟩ :=
  ContDiffIcc.glue_derivMap_apply_left _ _ _ _ _ m x hx

/-- On $[0, 1]$, all derivatives of `prolongInitialDatum j hr ψ` of orders $m \in \{0, 1, 2\}$
agree with those of its cubic right-hand polynomial. -/
theorem prolongInitialDatum_derivMap_apply_of_nonneg (j : Fin 4) {r : ℝ} (hr : 0 < r)
    (ψ : ContDiffIcc 2 (-r) 0 ℝ) (m : Fin 3) {x : Set.Icc (-r) 1} (hx : 0 ≤ x.1) :
    (prolongInitialDatum j hr ψ).derivMap m x =
      iteratedDeriv m (boundaryPoly j 0) x.1 * ψ ⟨0, ⟨by linarith, le_rfl⟩⟩ +
      iteratedDeriv m (boundaryPoly j 1) x.1 * ψ.derivMap 1 ⟨0, ⟨by linarith, le_rfl⟩⟩ +
      iteratedDeriv m (boundaryPoly j 2) x.1 * ψ.derivMap 2 ⟨0, ⟨by linarith, le_rfl⟩⟩ := by
  rw [prolongInitialDatum, ContDiffIcc.glue_derivMap_apply_right _ _ _ _ _ m x hx,
    prolongRightPiece, ContDiffIcc.ofContDiffOn_derivMap_apply,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((contDiff_prolongRightFun j hr ψ).contDiffAt.of_le (by simp)) ⟨hx, x.2.2⟩,
    iteratedDeriv_prolongRightFun]

@[simp]
theorem restrictCLM_prolongInitialDatum_left (j : Fin 4) {r : ℝ} (hr : 0 < r)
    (ψ : ContDiffIcc 2 (-r) 0 ℝ) :
    ContDiffIcc.restrictCLM le_rfl zero_le_one (prolongInitialDatum j hr ψ) = ψ :=
  ContDiffIcc.restrictCLM_glue_left _ _ _ _ _

/-- On $[0, 1]$, `(prolongInitialDatum j hr ψ).extend` coincides with
$\gamma_{j, 0}(t) \psi(0) + \gamma_{j, 1}(t) \psi'(0) + \gamma_{j, 2}(t) \psi''(0)$. -/
theorem eqOn_extend_prolongInitialDatum_Icc_zero_one (j : Fin 4) {r : ℝ} (hr : 0 < r)
    (ψ : ContDiffIcc 2 (-r) 0 ℝ) :
    Set.EqOn (prolongInitialDatum j hr ψ).extend (fun t ↦
      boundaryPoly j 0 t * ψ ⟨0, ⟨by linarith, le_rfl⟩⟩ +
      boundaryPoly j 1 t * ψ.derivMap 1 ⟨0, ⟨by linarith, le_rfl⟩⟩ +
      boundaryPoly j 2 t * ψ.derivMap 2 ⟨0, ⟨by linarith, le_rfl⟩⟩) (Set.Icc 0 1) :=
  fun t ht ↦ by
    rw [(prolongInitialDatum j hr ψ).extend_of_mem ⟨by linarith [hr, ht.1], ht.2⟩]
    exact prolongInitialDatum_apply_of_nonneg j hr ψ ht.1

/-- On $[0, 1]$, `(prolongInitialDatum j hr ψ).extend` is $C^4$. -/
theorem contDiffOn_four_extend_prolongInitialDatum (j : Fin 4) {r : ℝ} (hr : 0 < r)
    (ψ : ContDiffIcc 2 (-r) 0 ℝ) :
    ContDiffOn ℝ 4 (prolongInitialDatum j hr ψ).extend (Set.Icc 0 1) :=
  ((contDiff_prolongRightFun j hr ψ).contDiffOn.of_le (by simp)).congr
    (eqOn_extend_prolongInitialDatum_Icc_zero_one j hr ψ)

/-- On $[0, 1]$, the fourth within-interval derivative of `(prolongInitialDatum j hr ψ).extend`
vanishes everywhere. -/
theorem iteratedDerivWithin_four_extend_prolongInitialDatum (j : Fin 4) {r : ℝ} (hr : 0 < r)
    (ψ : ContDiffIcc 2 (-r) 0 ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin 4 (prolongInitialDatum j hr ψ).extend (Set.Icc 0 1) t = 0 := by
  have heq : Set.EqOn (prolongInitialDatum j hr ψ).extend (prolongRightFun j hr ψ) (Set.Icc 0 1) :=
    eqOn_extend_prolongInitialDatum_Icc_zero_one j hr ψ
  rw [iteratedDerivWithin_congr heq ht,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((contDiff_prolongRightFun j hr ψ).contDiffAt.of_le (by simp)) ht,
    iteratedDeriv_prolongRightFun, iteratedDeriv_four_boundaryPoly,
    iteratedDeriv_four_boundaryPoly, iteratedDeriv_four_boundaryPoly]; ring

/-- The $j$-th within-interval derivative of `(prolongInitialDatum j hr ψ).extend` on $[0, 1]$
vanishes at $t = 1$. -/
theorem iteratedDerivWithin_extend_prolongInitialDatum_one (j : Fin 4) {r : ℝ} (hr : 0 < r)
    (ψ : ContDiffIcc 2 (-r) 0 ℝ) :
    iteratedDerivWithin j (prolongInitialDatum j hr ψ).extend (Set.Icc 0 1) 1 = 0 := by
  have h1m : (1 : ℝ) ∈ Set.Icc 0 1 := Set.right_mem_Icc.mpr zero_le_one
  have heq : Set.EqOn (prolongInitialDatum j hr ψ).extend (prolongRightFun j hr ψ) (Set.Icc 0 1) :=
    eqOn_extend_prolongInitialDatum_Icc_zero_one j hr ψ
  rw [iteratedDerivWithin_congr heq h1m,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((contDiff_prolongRightFun j hr ψ).contDiffAt.of_le (by simp)) h1m,
    iteratedDeriv_prolongRightFun,
    show iteratedDeriv j (boundaryPoly j 0) 1 = 0 from iteratedDeriv_boundaryPoly_castSucc_one j 0,
    show iteratedDeriv j (boundaryPoly j 1) 1 = 0 from iteratedDeriv_boundaryPoly_castSucc_one j 1,
    show iteratedDeriv j (boundaryPoly j 2) 1 = 0 from iteratedDeriv_boundaryPoly_castSucc_one j 2]
  ring

/-- When $\psi$ is admissible (`IsAdmissibleInitialDatum hr ψ`), its prolongation
`prolongInitialDatum j hr ψ` is everywhere nonnegative on $[-r, 1]$. -/
theorem prolongInitialDatum_nonneg (j : Fin 4) {r : ℝ} {hr : 0 < r}
    {ψ : ContDiffIcc 2 (-r) 0 ℝ} (hψ : IsAdmissibleInitialDatum hr ψ)
    (x : Set.Icc (-r) 1) : 0 ≤ prolongInitialDatum j hr ψ x := by
  by_cases hx : x.1 ≤ 0
  · rw [prolongInitialDatum_apply_of_nonpos j hr ψ hx]; exact hψ.nonneg _
  · have hx0 : 0 ≤ x.1 := (not_le.mp hx).le
    rw [prolongInitialDatum_apply_of_nonneg j hr ψ hx0]
    exact add_nonneg (add_nonneg
      (mul_nonneg (boundaryPoly_nonneg j 0 ⟨hx0, x.2.2⟩) (hψ.nonneg _))
      (mul_nonneg (boundaryPoly_nonneg j 1 ⟨hx0, x.2.2⟩) hψ.deriv_one_zero_nonneg))
      (mul_nonneg (boundaryPoly_nonneg j 2 ⟨hx0, x.2.2⟩) hψ.deriv_two_zero_nonneg)

end ContDiffLiftsAndProlongation

/-! ### Green integral operator on $L^1([0, 1])$ and fourth-order BVP solution theory -/

section GreenIntegral

/-- The Green integral operator $g \mapsto \int_0^1 k_j(t, s) g(s) \, ds$. -/
noncomputable def greenIntegral (j : Fin 4) (g : Set.Icc (0 : ℝ) 1 → ℝ) (t : ℝ) : ℝ :=
  ∫ s : Set.Icc (0 : ℝ) 1, greenKernel j t s.1 * g s

/-- Definitional unfolding of `greenIntegral`. -/
theorem greenIntegral_def (j : Fin 4) (g : Set.Icc (0 : ℝ) 1 → ℝ) (t : ℝ) :
    greenIntegral j g t = ∫ s : Set.Icc (0 : ℝ) 1, greenKernel j t s.1 * g s := by rfl

private noncomputable def unitIntervalExt (g : Set.Icc (0 : ℝ) 1 → ℝ) (s : ℝ) : ℝ :=
  if hs : s ∈ Set.Icc (0 : ℝ) 1 then g ⟨s, hs⟩ else 0
private lemma unitIntervalExt_coe (g : Set.Icc (0 : ℝ) 1 → ℝ) (s : Set.Icc (0 : ℝ) 1) :
    unitIntervalExt g s.1 = g s := by simp [unitIntervalExt, s.2]
private lemma integrable_mul_of_continuous {g : Set.Icc (0 : ℝ) 1 → ℝ}
    (hg : MeasureTheory.Integrable g MeasureTheory.volume) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    MeasureTheory.Integrable (fun s : Set.Icc (0 : ℝ) 1 ↦ φ s.1 * g s) MeasureTheory.volume := by
  have hφ_sub : Continuous (fun s : Set.Icc (0 : ℝ) 1 ↦ φ s.1) := hφ.comp continuous_subtype_val
  obtain ⟨s₀, hs₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hφ_sub.norm.continuousOn
  exact hg.bdd_mul hφ_sub.aestronglyMeasurable (Eventually.of_forall fun s ↦ hs₀.2 (Set.mem_univ s))
private lemma intervalIntegrable_unitIntervalExt {g : Set.Icc (0 : ℝ) 1 → ℝ}
    (hg : MeasureTheory.Integrable g MeasureTheory.volume) :
    IntervalIntegrable (unitIntervalExt g) MeasureTheory.volume 0 1 := by
  have hon : IntegrableOn (unitIntervalExt g) (Set.Icc (0 : ℝ) 1) MeasureTheory.volume := by
    rw [integrableOn_iff_comap_subtypeVal measurableSet_Icc]
    simpa [unitInterval.volume_def, Function.comp_def, unitIntervalExt_coe] using hg
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (hon.mono_set Set.Ioc_subset_Icc_self)
private lemma integral_Icc_eq_intervalIntegral_unitIntervalExt
    (f : ℝ → ℝ) (g : Set.Icc (0 : ℝ) 1 → ℝ) :
    ∫ s : Set.Icc (0 : ℝ) 1, f s.1 * g s = ∫ s in (0 : ℝ)..1, f s * unitIntervalExt g s := by
  have heq : (fun s : Set.Icc (0 : ℝ) 1 ↦ f s.1 * g s) =
      fun s : Set.Icc (0 : ℝ) 1 ↦ f s.1 * unitIntervalExt g s.1 := by
    ext s; rw [unitIntervalExt_coe]
  rw [heq, integral_subtype measurableSet_Icc (fun s ↦ f s * unitIntervalExt g s),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
private lemma intervalIntegral_sub_pow_div_ibp {G G' : ℝ → ℝ}
    (hG : AbsolutelyContinuousOnInterval G 0 1) (hG0 : G 0 = 0)
    (hG' : ∀ᵐ τ : ℝ, τ ∈ Set.Ioo 0 1 → HasDerivAt G (G' τ) τ)
    (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ τ in (0 : ℝ)..t, (t - τ) ^ (k + 1) / ((k + 1).factorial : ℝ) * G' τ =
      ∫ τ in (0 : ℝ)..t, (t - τ) ^ k / (k.factorial : ℝ) * G τ := by
  let f : ℝ → ℝ := fun τ ↦ -((t - τ) ^ (k + 1) / ((k + 1).factorial : ℝ))
  let f' : ℝ → ℝ := fun τ ↦ (t - τ) ^ k / (k.factorial : ℝ)
  have hf_deriv (τ : ℝ) : HasDerivAt f (f' τ) τ := by
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    refine (((((hasDerivAt_id' τ).const_sub t).pow (k + 1)).div_const _).neg).congr_deriv ?_
    simp only [f']; rw [hfac]; field_simp [hfac_ne, hk1_ne]; simp
  have hf_ac : AbsolutelyContinuousOnInterval f 0 t := by
    refine ((convex_uIcc 0 t).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (C := (1 / (k.factorial : ℝ)).toNNReal)
      (fun τ _ ↦ (hf_deriv τ).hasDerivWithinAt) fun τ hτ ↦ ?_).absolutelyContinuousOnInterval
    rw [uIcc_of_le ht.1] at hτ
    have hbd : |t - τ| ≤ 1 := abs_le.mpr ⟨by linarith [hτ.1, hτ.2, ht.2], by linarith [hτ.1, ht.2]⟩
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
    simpa [f', Real.norm_eq_abs, abs_div, abs_pow] using
      div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hbd) (Nat.cast_nonneg _)
  have hG'_sub : ∀ᵐ τ : ℝ, τ ∈ uIoc 0 t → HasDerivAt G (G' τ) τ := by
    have hne1 : ∀ᵐ τ : ℝ, τ ≠ (1 : ℝ) := by simp [ae_iff, measure_singleton]
    filter_upwards [hG', hne1] with τ hτ h1 hmem
    rw [uIoc_of_le ht.1] at hmem; exact hτ ⟨hmem.1, lt_of_le_of_ne (hmem.2.trans ht.2) h1⟩
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    hf_ac (hG.mono (by
      rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right ht.2))
    (Eventually.of_forall fun τ _ ↦ hf_deriv τ) hG'_sub
  rw [show f t = 0 by simp [f], hG0, zero_mul, mul_zero, sub_self, zero_sub,
    show (fun τ ↦ f τ * G' τ) = fun τ ↦ -((t - τ) ^ (k + 1) / ((k + 1).factorial : ℝ) * G' τ) from
      by ext τ; simp [f, neg_mul], intervalIntegral.integral_neg] at hibp
  exact neg_inj.mp hibp
private lemma intervalIntegral_max_pow_eq {g : Set.Icc (0 : ℝ) 1 → ℝ}
    (hg : MeasureTheory.Integrable g MeasureTheory.volume)
    (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s : Set.Icc (0 : ℝ) 1, max (t - s.1) 0 ^ (k + 1) / ((k + 1).factorial : ℝ) * g s =
      ∫ s in (0 : ℝ)..t, (t - s) ^ (k + 1) / ((k + 1).factorial : ℝ) * unitIntervalExt g s := by
  let φ : ℝ → ℝ := fun s ↦ max (t - s) 0 ^ (k + 1) / ((k + 1).factorial : ℝ)
  have hcont : Continuous φ :=
    ((continuous_const.sub continuous_id).max continuous_const |>.pow (k + 1)).div_const _
  have hii_full : IntervalIntegrable (fun s ↦ φ s * unitIntervalExt g s)
      MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine IntegrableOn.mono_set ?_ Set.Ioc_subset_Icc_self
    rw [integrableOn_iff_comap_subtypeVal measurableSet_Icc]
    simpa [unitInterval.volume_def, Function.comp_def, unitIntervalExt_coe] using
      integrable_mul_of_continuous hg hcont
  have h0t := hii_full.mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right ht.2)
  have ht1 := hii_full.mono_set (by
    rw [uIcc_of_le ht.2, uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_left ht.1)
  have hrhs0 : ∫ s in t..1, φ s * unitIntervalExt g s = 0 := by
    have heq : Set.EqOn (fun s ↦ φ s * unitIntervalExt g s) (fun _ ↦ 0) (Set.Ioc t 1) :=
      fun s hs ↦ by simp [φ, max_eq_right (sub_nonpos.mpr hs.1.le)]
    rw [intervalIntegral.integral_of_le ht.2, setIntegral_congr_fun measurableSet_Ioc heq,
      integral_zero]
  rw [integral_Icc_eq_intervalIntegral_unitIntervalExt φ g,
    ← intervalIntegral.integral_add_adjacent_intervals h0t ht1, hrhs0, add_zero]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with s hs; rw [uIoc_of_le ht.1] at hs; simp [φ, max_eq_left (sub_nonneg.mpr hs.2)]
private noncomputable def iterInt₀ (g : Set.Icc (0 : ℝ) 1 → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, unitIntervalExt g s
private noncomputable def iterInt₁ (g : Set.Icc (0 : ℝ) 1 → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, iterInt₀ g τ
private noncomputable def iterInt₂ (g : Set.Icc (0 : ℝ) 1 → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, iterInt₁ g τ
private noncomputable def iterInt₃ (g : Set.Icc (0 : ℝ) 1 → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, iterInt₂ g τ
private lemma prim_properties_of_continuousOn {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc 0 1)) :
    let P : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, F τ
    P 0 = 0 ∧ ContinuousOn P (Set.Icc 0 1) ∧ AbsolutelyContinuousOnInterval P 0 1 ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt P (F t) t := by
  intro P
  have hii : IntervalIntegrable F MeasureTheory.volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hF.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hac := hii.absolutelyContinuousOnInterval_intervalIntegral' Set.left_mem_uIcc
  refine ⟨intervalIntegral.integral_same, by simpa [uIcc_of_le zero_le_one] using hac.continuousOn,
    hac, fun t ht ↦ ?_⟩
  have hnhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  exact intervalIntegral.integral_hasDerivAt_right (hii.mono_set (by
      rw [uIcc_of_le ht.1.le, uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right ht.2.le))
    ⟨Set.Icc 0 1, hnhds, hF.aestronglyMeasurable measurableSet_Icc⟩
    ((hF t (Set.Ioo_subset_Icc_self ht)).continuousAt hnhds)
private lemma iterInt_regularity {g : Set.Icc (0 : ℝ) 1 → ℝ}
    (hg : MeasureTheory.Integrable g MeasureTheory.volume) :
    (iterInt₀ g 0 = 0 ∧ ContinuousOn (iterInt₀ g) (Set.Icc 0 1) ∧
      AbsolutelyContinuousOnInterval (iterInt₀ g) 0 1 ∧
      ∀ᵐ t : ℝ, t ∈ Set.Ioo 0 1 → HasDerivAt (iterInt₀ g) (unitIntervalExt g t) t) ∧
    (iterInt₁ g 0 = 0 ∧ ContinuousOn (iterInt₁ g) (Set.Icc 0 1) ∧
      AbsolutelyContinuousOnInterval (iterInt₁ g) 0 1 ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (iterInt₁ g) (iterInt₀ g t) t) ∧
    (iterInt₂ g 0 = 0 ∧ ContinuousOn (iterInt₂ g) (Set.Icc 0 1) ∧
      AbsolutelyContinuousOnInterval (iterInt₂ g) 0 1 ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (iterInt₂ g) (iterInt₁ g t) t) ∧
    (iterInt₃ g 0 = 0 ∧ ContinuousOn (iterInt₃ g) (Set.Icc 0 1) ∧
      AbsolutelyContinuousOnInterval (iterInt₃ g) 0 1 ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (iterInt₃ g) (iterInt₂ g t) t) := by
  have hii := intervalIntegrable_unitIntervalExt hg
  have h0_ac := hii.absolutelyContinuousOnInterval_intervalIntegral' Set.left_mem_uIcc
  have h0_cont : ContinuousOn (iterInt₀ g) (Set.Icc 0 1) := by
    change ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, unitIntervalExt g s) (Set.Icc 0 1)
    simpa [uIcc_of_le zero_le_one] using h0_ac.continuousOn
  have h0_deriv : ∀ᵐ t : ℝ, t ∈ Set.Ioo 0 1 → HasDerivAt (iterInt₀ g) (unitIntervalExt g t) t := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hii] with t ht hmem
    exact ht (by simpa [uIcc_of_le zero_le_one] using Set.Ioo_subset_Icc_self hmem)
      0 Set.left_mem_uIcc
  have h1 := prim_properties_of_continuousOn h0_cont
  have h2 := prim_properties_of_continuousOn h1.2.1
  exact ⟨⟨intervalIntegral.integral_same, h0_cont, h0_ac, h0_deriv⟩, h1, h2,
    prim_properties_of_continuousOn h2.2.1⟩

private lemma iterInt_ibp_formulas {g : Set.Icc (0 : ℝ) 1 → ℝ}
    (hg : MeasureTheory.Integrable g MeasureTheory.volume) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (iterInt₁ g t = ∫ s in (0 : ℝ)..t, (t - s) * unitIntervalExt g s) ∧
    (iterInt₂ g t = ∫ s in (0 : ℝ)..t, (t - s) ^ 2 / 2 * unitIntervalExt g s) ∧
    (iterInt₃ g t = ∫ s in (0 : ℝ)..t, (t - s) ^ 3 / 6 * unitIntervalExt g s) := by
  obtain ⟨⟨h0_0, _, h0_ac, h0_d⟩, ⟨h1_0, _, h1_ac, h1_d⟩, ⟨h2_0, _, h2_ac, h2_d⟩, _⟩ :=
    iterInt_regularity hg
  exact ⟨by simpa [iterInt₁] using (intervalIntegral_sub_pow_div_ibp h0_ac h0_0 h0_d 0 ht).symm,
    by simpa [iterInt₂, Nat.factorial] using
      (intervalIntegral_sub_pow_div_ibp h1_ac h1_0 (Eventually.of_forall h1_d) 0 ht).symm.trans
        (intervalIntegral_sub_pow_div_ibp h0_ac h0_0 h0_d 1 ht).symm,
    by simpa [iterInt₃, Nat.factorial] using
      (intervalIntegral_sub_pow_div_ibp h2_ac h2_0 (Eventually.of_forall h2_d) 0 ht).symm.trans
        ((intervalIntegral_sub_pow_div_ibp h1_ac h1_0 (Eventually.of_forall h1_d) 1 ht).symm.trans
          (intervalIntegral_sub_pow_div_ibp h0_ac h0_0 h0_d 2 ht).symm)⟩

private lemma greenIntegral_eqOn_poly_sub_iterInt₃ (j : Fin 4) {g : Set.Icc (0 : ℝ) 1 → ℝ}
    (hg : MeasureTheory.Integrable g MeasureTheory.volume) :
    Set.EqOn (greenIntegral j g) (fun t ↦
      (∫ s : Set.Icc (0 : ℝ) 1, boundaryCoeff j s.1 * g s) * (t ^ 3 / 6) - iterInt₃ g t)
      (Set.Icc 0 1) := by
  intro t ht
  have hi1 := (integrable_mul_of_continuous hg (continuous_boundaryCoeff j)).const_mul (t ^ 3 / 6)
  have hi2 := integrable_mul_of_continuous hg (φ := fun s : ℝ ↦ max (t - s) 0 ^ 3 / 6)
    ((((continuous_const.sub continuous_id).max continuous_const).pow 3).div_const 6)
  have hmp := intervalIntegral_max_pow_eq hg 2 ht; norm_num [Nat.factorial] at hmp
  rw [greenIntegral_def, show (fun s : Set.Icc (0 : ℝ) 1 ↦ greenKernel j t s.1 * g s) =
      fun s ↦ t ^ 3 / 6 * (boundaryCoeff j s.1 * g s) - max (t - s.1) 0 ^ 3 / 6 * g s from
      funext fun s ↦ by rw [greenKernel_eq_sub_max_pow]; ring,
    integral_sub hi1 hi2, integral_const_mul]
  dsimp only; rw [hmp, ← (iterInt_ibp_formulas hg ht).2.2, mul_comm]

private lemma iterInt₃_contDiffOn_and_derivs {g : Set.Icc (0 : ℝ) 1 → ℝ}
    (hg : MeasureTheory.Integrable g MeasureTheory.volume) :
    ContDiffOn ℝ 3 (iterInt₃ g) (Set.Icc 0 1) ∧
    Set.EqOn (iteratedDerivWithin 1 (iterInt₃ g) (Set.Icc 0 1)) (iterInt₂ g) (Set.Icc 0 1) ∧
    Set.EqOn (iteratedDerivWithin 2 (iterInt₃ g) (Set.Icc 0 1)) (iterInt₁ g) (Set.Icc 0 1) ∧
    Set.EqOn (iteratedDerivWithin 3 (iterInt₃ g) (Set.Icc 0 1)) (iterInt₀ g) (Set.Icc 0 1) := by
  obtain ⟨⟨_, h0_c, _, _⟩, ⟨_, h1_c, _, h1_d⟩, ⟨_, h2_c, _, h2_d⟩, ⟨_, h3_c, _, h3_d⟩⟩ :=
    iterInt_regularity hg
  let J : ℕ → ℝ → ℝ := fun m ↦
    match m with | 0 => iterInt₃ g | 1 => iterInt₂ g | 2 => iterInt₁ g | _ => iterInt₀ g
  have hc : ∀ m ≤ 3, ContinuousOn (J m) (Set.Icc 0 1) := by
    rintro (_ | _ | _ | _ | m) hm <;> [exact h3_c; exact h2_c; exact h1_c; exact h0_c; omega]
  have hd : ∀ m < 3, ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (J m) (J (m + 1) t) t := by
    rintro (_ | _ | _ | m) hm t ht <;> [exact h3_d t ht; exact h2_d t ht; exact h1_d t ht; omega]
  refine ⟨TauCeti.contDiffOn_Icc_of_continuous_jet (Set.eqOn_refl _ _) hc hd, ?_, ?_, ?_⟩ <;>
    exact TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet zero_lt_one
      (Set.eqOn_refl _ _) hc hd (by norm_num)

private lemma iterInt₃_contDiffOn_four_of_continuous {g : Set.Icc (0 : ℝ) 1 → ℝ}
    (hg : Continuous g) :
    ContDiffOn ℝ 4 (iterInt₃ g) (Set.Icc 0 1) ∧
    Set.EqOn (iteratedDerivWithin 4 (iterInt₃ g) (Set.Icc 0 1))
      (fun t ↦ g (Set.projIcc 0 1 zero_le_one t)) (Set.Icc 0 1) := by
  have hg_int : MeasureTheory.Integrable g MeasureTheory.volume :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  let gProj : ℝ → ℝ := fun t ↦ g (Set.projIcc 0 1 zero_le_one t)
  have hgProj_cont : Continuous gProj := hg.comp continuous_projIcc
  have h0_d : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (iterInt₀ g) (gProj t) t := fun t ht ↦ by
    have heq : Set.EqOn (iterInt₀ g) (fun τ ↦ ∫ s in (0 : ℝ)..τ, gProj s) (Set.Icc 0 1) :=
      fun τ hτ ↦ intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hτ.1] at hs
        simp [unitIntervalExt, gProj, hs.1, hs.2.trans hτ.2, Set.projIcc_of_mem]
    exact (intervalIntegral.integral_hasDerivAt_right (hgProj_cont.intervalIntegrable 0 t)
      hgProj_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hgProj_cont.continuousAt).congr_of_eventuallyEq <| by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with τ hτ; exact heq hτ
  obtain ⟨⟨_, h0_c, _, _⟩, ⟨_, h1_c, _, h1_d⟩, ⟨_, h2_c, _, h2_d⟩, ⟨_, h3_c, _, h3_d⟩⟩ :=
    iterInt_regularity hg_int
  let J : ℕ → ℝ → ℝ := fun m ↦ match m with
    | 0 => iterInt₃ g | 1 => iterInt₂ g | 2 => iterInt₁ g | 3 => iterInt₀ g | _ => gProj
  have hc : ∀ m ≤ 4, ContinuousOn (J m) (Set.Icc 0 1) := by
    rintro (_ | _ | _ | _ | _ | m) hm <;>
      [exact h3_c; exact h2_c; exact h1_c; exact h0_c; exact hgProj_cont.continuousOn; omega]
  have hd : ∀ m < 4, ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (J m) (J (m + 1) t) t := by
    rintro (_ | _ | _ | _ | m) hm t ht <;>
      [exact h3_d t ht; exact h2_d t ht; exact h1_d t ht; exact h0_d t ht; omega]
  exact ⟨TauCeti.contDiffOn_Icc_of_continuous_jet (Set.eqOn_refl _ _) hc hd,
    TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet zero_lt_one (Set.eqOn_refl _ _) hc hd
      (le_refl 4)⟩

private def cubicEval (a₀ a₁ a₂ a₃ t : ℝ) : ℝ := a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3
private lemma contDiff_cubicEval (a₀ a₁ a₂ a₃ : ℝ) : ContDiff ℝ ∞ (cubicEval a₀ a₁ a₂ a₃) := by
  unfold cubicEval; fun_prop

private lemma iteratedDeriv_cubicEval (a₀ a₁ a₂ a₃ : ℝ) :
    (∀ t, iteratedDeriv 1 (cubicEval a₀ a₁ a₂ a₃) t = a₁ + 2 * a₂ * t + 3 * a₃ * t ^ 2) ∧
    (∀ t, iteratedDeriv 2 (cubicEval a₀ a₁ a₂ a₃) t = 2 * a₂ + 6 * a₃ * t) ∧
    (∀ t, iteratedDeriv 3 (cubicEval a₀ a₁ a₂ a₃) t = 6 * a₃) ∧
    (∀ t, iteratedDeriv 4 (cubicEval a₀ a₁ a₂ a₃) t = 0) := by
  have hd (n : ℕ) (t : ℝ) : iteratedDeriv n (cubicEval a₀ a₁ a₂ a₃) t =
      iteratedDeriv n (fun _ : ℝ ↦ a₀) t + (a₁ * iteratedDeriv n id t +
        (a₂ * iteratedDeriv n (· ^ 2) t + a₃ * iteratedDeriv n (· ^ 3) t)) := by
    have heq : cubicEval a₀ a₁ a₂ a₃ = fun x ↦ a₀ + (a₁ * id x + (a₂ * x ^ 2 + a₃ * x ^ 3)) := by
      ext x; simp [cubicEval]; ring
    rw [heq, iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
      iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
      iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  exact ⟨fun t ↦ by
      rw [hd 1 t, iteratedDeriv_const, iteratedDeriv_id, iteratedDeriv_pow, iteratedDeriv_pow]
      norm_num; ring,
    fun t ↦ by
      rw [hd 2 t, iteratedDeriv_const, iteratedDeriv_id, iteratedDeriv_pow, iteratedDeriv_pow]
      norm_num; ring,
    fun t ↦ by
      rw [hd 3 t, iteratedDeriv_const, iteratedDeriv_id, iteratedDeriv_pow, iteratedDeriv_pow]
      norm_num; ring,
    fun t ↦ by
      rw [hd 4 t, iteratedDeriv_const, iteratedDeriv_id, iteratedDeriv_pow, iteratedDeriv_pow]
      norm_num⟩

private lemma poly_derivs_Icc (C : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let p : ℝ → ℝ := fun τ ↦ C * (τ ^ 3 / 6)
    ContDiff ℝ ∞ p ∧ iteratedDerivWithin 1 p (Set.Icc 0 1) t = C * (t ^ 2 / 2) ∧
    iteratedDerivWithin 2 p (Set.Icc 0 1) t = C * t ∧
    iteratedDerivWithin 3 p (Set.Icc 0 1) t = C ∧
    iteratedDerivWithin 4 p (Set.Icc 0 1) t = 0 := by
  intro p
  have hp_cd : ContDiff ℝ ∞ p := by unfold p; fun_prop
  have hp_ce : p = cubicEval 0 0 0 (C / 6) := by ext τ; simp [p, cubicEval]; ring
  have hce := iteratedDeriv_cubicEval 0 0 0 (C / 6)
  have heq (m : ℕ) : iteratedDerivWithin m p (Set.Icc 0 1) t = iteratedDeriv m p t :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hp_cd.contDiffAt.of_le (by simp)) ht
  exact ⟨hp_cd, by rw [heq 1, hp_ce, hce.1 t]; ring, by rw [heq 2, hp_ce, hce.2.1 t]; ring,
    by rw [heq 3, hp_ce, hce.2.2.1 t]; ring, by rw [heq 4, hp_ce, hce.2.2.2 t]⟩

/-- For any integrable $g \in L^1([0, 1])$, `greenIntegral j g` is $C^3$ on $[0, 1]$. -/
theorem contDiffOn_three_greenIntegral (j : Fin 4) {g : Set.Icc (0 : ℝ) 1 → ℝ}
    (hg : MeasureTheory.Integrable g MeasureTheory.volume) :
    ContDiffOn ℝ 3 (greenIntegral j g) (Set.Icc 0 1) := by
  let C : ℝ := ∫ s : Set.Icc (0 : ℝ) 1, boundaryCoeff j s.1 * g s
  exact (((by fun_prop : ContDiff ℝ ∞ (fun τ : ℝ ↦ C * (τ ^ 3 / 6))).contDiffOn.of_le
    (by simp)).sub (iterInt₃_contDiffOn_and_derivs hg).1).congr
    (greenIntegral_eqOn_poly_sub_iterInt₃ j hg)

/-- Explicit formula for the first derivative within $[0, 1]$ of `greenIntegral j g` for
$g \in L^1([0, 1])$. -/
theorem iteratedDerivWithin_one_greenIntegral (j : Fin 4) {g : Set.Icc (0 : ℝ) 1 → ℝ}
    (hg : MeasureTheory.Integrable g MeasureTheory.volume) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin 1 (greenIntegral j g) (Set.Icc 0 1) t =
      ∫ s : Set.Icc (0 : ℝ) 1, (t ^ 2 * boundaryCoeff j s.1 - max (t - s.1) 0 ^ 2) / 2 * g s := by
  let C : ℝ := ∫ s : Set.Icc (0 : ℝ) 1, boundaryCoeff j s.1 * g s
  have hp := poly_derivs_Icc C ht; have hi3 := iterInt₃_contDiffOn_and_derivs hg
  have hmp := intervalIntegral_max_pow_eq hg 1 ht
  norm_num [Nat.factorial] at hmp
  rw [iteratedDerivWithin_congr (greenIntegral_eqOn_poly_sub_iterInt₃ j hg) ht,
    iteratedDerivWithin_fun_sub_Icc (by norm_num) (hp.1.contDiffOn.of_le (by simp)) hi3.1 ht,
    hp.2.1, hi3.2.1 ht, (iterInt_ibp_formulas hg ht).2.1, ← hmp]
  have hi_bc := (integrable_mul_of_continuous hg (continuous_boundaryCoeff j)).const_mul (t ^ 2 / 2)
  have hi_mx := integrable_mul_of_continuous hg (φ := fun s : ℝ ↦ max (t - s) 0 ^ 2 / 2)
    (((continuous_const.sub continuous_id).max continuous_const |>.pow 2).div_const 2)
  dsimp only [C]; rw [mul_comm _ (t ^ 2 / 2), ← integral_const_mul, ← integral_sub hi_bc hi_mx]
  exact integral_congr_ae (Eventually.of_forall fun s ↦ by ring)

/-- Explicit formula for the second derivative within $[0, 1]$ of `greenIntegral j g` for
$g \in L^1([0, 1])$. -/
theorem iteratedDerivWithin_two_greenIntegral (j : Fin 4) {g : Set.Icc (0 : ℝ) 1 → ℝ}
    (hg : MeasureTheory.Integrable g MeasureTheory.volume) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin 2 (greenIntegral j g) (Set.Icc 0 1) t =
      ∫ s : Set.Icc (0 : ℝ) 1, (t * boundaryCoeff j s.1 - max (t - s.1) 0) * g s := by
  let C : ℝ := ∫ s : Set.Icc (0 : ℝ) 1, boundaryCoeff j s.1 * g s
  have hp := poly_derivs_Icc C ht; have hi3 := iterInt₃_contDiffOn_and_derivs hg
  have hmp := intervalIntegral_max_pow_eq hg 0 ht
  norm_num [Nat.factorial] at hmp
  rw [iteratedDerivWithin_congr (greenIntegral_eqOn_poly_sub_iterInt₃ j hg) ht,
    iteratedDerivWithin_fun_sub_Icc (by norm_num) (hp.1.contDiffOn.of_le (by simp)) hi3.1 ht,
    hp.2.2.1, hi3.2.2.1 ht, (iterInt_ibp_formulas hg ht).1, ← hmp]
  have hi_bc := (integrable_mul_of_continuous hg (continuous_boundaryCoeff j)).const_mul t
  have hi_mx := integrable_mul_of_continuous hg (φ := fun s : ℝ ↦ max (t - s) 0)
    ((continuous_const.sub continuous_id).max continuous_const)
  dsimp only [C]; rw [mul_comm _ t, ← integral_const_mul, ← integral_sub hi_bc hi_mx]
  exact integral_congr_ae (Eventually.of_forall fun s ↦ by ring)

/-- Explicit formula for the third derivative within $[0, 1]$ of `greenIntegral j g` for
$g \in L^1([0, 1])$. -/
theorem iteratedDerivWithin_three_greenIntegral (j : Fin 4) {g : Set.Icc (0 : ℝ) 1 → ℝ}
    (hg : MeasureTheory.Integrable g MeasureTheory.volume) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin 3 (greenIntegral j g) (Set.Icc 0 1) t =
      (∫ s : Set.Icc (0 : ℝ) 1, boundaryCoeff j s.1 * g s) -
        ∫ s in (0 : ℝ)..t, (if hs : s ∈ Set.Icc (0 : ℝ) 1 then g ⟨s, hs⟩ else 0) := by
  let C : ℝ := ∫ s : Set.Icc (0 : ℝ) 1, boundaryCoeff j s.1 * g s
  have hp := poly_derivs_Icc C ht; have hi3 := iterInt₃_contDiffOn_and_derivs hg
  rw [iteratedDerivWithin_congr (greenIntegral_eqOn_poly_sub_iterInt₃ j hg) ht,
    iteratedDerivWithin_fun_sub_Icc le_rfl (hp.1.contDiffOn.of_le (by simp)) hi3.1 ht,
    hp.2.2.2.1, hi3.2.2.2 ht]; rfl

@[simp]
theorem greenIntegral_zero (j : Fin 4) (g : Set.Icc (0 : ℝ) 1 → ℝ) : greenIntegral j g 0 = 0 := by
  rw [greenIntegral_def]
  exact integral_eq_zero_of_ae (Eventually.of_forall fun s ↦ by simp [s.2.1])

/-- Vanishing of the first derivative at $t = 0$ for `greenIntegral j g`. -/
theorem iteratedDerivWithin_one_greenIntegral_zero (j : Fin 4) {g : Set.Icc (0 : ℝ) 1 → ℝ}
    (hg : MeasureTheory.Integrable g MeasureTheory.volume) :
    iteratedDerivWithin 1 (greenIntegral j g) (Set.Icc 0 1) 0 = 0 := by
  rw [iteratedDerivWithin_one_greenIntegral j hg (Set.left_mem_Icc.mpr zero_le_one)]
  exact integral_eq_zero_of_ae (Eventually.of_forall fun s ↦ by
    simp [max_eq_right (neg_nonpos.mpr s.2.1)])

/-- Vanishing of the second derivative at $t = 0$ for `greenIntegral j g`. -/
theorem iteratedDerivWithin_two_greenIntegral_zero (j : Fin 4) {g : Set.Icc (0 : ℝ) 1 → ℝ}
    (hg : MeasureTheory.Integrable g MeasureTheory.volume) :
    iteratedDerivWithin 2 (greenIntegral j g) (Set.Icc 0 1) 0 = 0 := by
  rw [iteratedDerivWithin_two_greenIntegral j hg (Set.left_mem_Icc.mpr zero_le_one)]
  exact integral_eq_zero_of_ae (Eventually.of_forall fun s ↦ by
    simp [max_eq_right (neg_nonpos.mpr s.2.1)])

/-- Vanishing of the $j$-th boundary derivative at $t = 1$ for `greenIntegral j g`. -/
theorem iteratedDerivWithin_greenIntegral_one (j : Fin 4) {g : Set.Icc (0 : ℝ) 1 → ℝ}
    (hg : MeasureTheory.Integrable g MeasureTheory.volume) :
    iteratedDerivWithin j (greenIntegral j g) (Set.Icc 0 1) 1 = 0 := by
  have h1m : (1 : ℝ) ∈ Set.Icc 0 1 := Set.right_mem_Icc.mpr zero_le_one
  rcases j with ⟨j, hj⟩; interval_cases j
  · change greenIntegral 0 g 1 = 0
    rw [greenIntegral_eqOn_poly_sub_iterInt₃ 0 hg h1m]; dsimp only
    rw [(iterInt_ibp_formulas hg h1m).2.2, ← integral_Icc_eq_intervalIntegral_unitIntervalExt _ g,
      show (fun s : Set.Icc (0 : ℝ) 1 ↦ (1 - s.1) ^ 3 / 6 * g s) =
        fun s ↦ (1 / 6 : ℝ) * (boundaryCoeff 0 s.1 * g s) from by ext s; simp; ring,
      integral_const_mul]; ring
  · change iteratedDerivWithin 1 (greenIntegral 1 g) (Set.Icc 0 1) 1 = 0
    rw [iteratedDerivWithin_one_greenIntegral 1 hg h1m]
    exact integral_eq_zero_of_ae (Eventually.of_forall fun s ↦ by
      simp [max_eq_left (sub_nonneg.mpr s.2.2)])
  · change iteratedDerivWithin 2 (greenIntegral 2 g) (Set.Icc 0 1) 1 = 0
    rw [iteratedDerivWithin_two_greenIntegral 2 hg h1m]
    exact integral_eq_zero_of_ae (Eventually.of_forall fun s ↦ by
      simp [max_eq_left (sub_nonneg.mpr s.2.2)])
  · change iteratedDerivWithin 3 (greenIntegral 3 g) (Set.Icc 0 1) 1 = 0
    rw [iteratedDerivWithin_three_greenIntegral 3 hg h1m,
      show (fun s : Set.Icc (0 : ℝ) 1 ↦ boundaryCoeff 3 s.1 * g s) =
        fun s ↦ (1 : ℝ) * g s from by ext s; simp,
      integral_Icc_eq_intervalIntegral_unitIntervalExt (fun _ ↦ 1) g]
    simp [unitIntervalExt, sub_self]

/-- For $g \in L^1([0, 1])$, `iteratedDerivWithin 3 (ODE.greenIntegral j g) (Set.Icc 0 1)` is
absolutely continuous on $[0, 1]$. -/
theorem absolutelyContinuousOnInterval_iteratedDerivWithin_three_greenIntegral (j : Fin 4)
    {g : Set.Icc (0 : ℝ) 1 → ℝ} (hg : MeasureTheory.Integrable g MeasureTheory.volume) :
    AbsolutelyContinuousOnInterval
      (iteratedDerivWithin 3 (greenIntegral j g) (Set.Icc 0 1)) 0 1 := by
  let C : ℝ := ∫ s : Set.Icc (0 : ℝ) 1, boundaryCoeff j s.1 * g s
  refine ((LipschitzWith.const C).lipschitzOnWith.absolutelyContinuousOnInterval.sub
    (iterInt_regularity hg).1.2.2.1).congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht; exact (iteratedDerivWithin_three_greenIntegral j hg ht).symm

/-- For $g \in L^1([0, 1])$, the third within-interval derivative of `greenIntegral j g`
satisfies $(u''')'(t) = -g(t)$ for almost every $t \in (0, 1)$. -/
theorem ae_hasDerivAt_iteratedDerivWithin_three_greenIntegral (j : Fin 4)
    {g : Set.Icc (0 : ℝ) 1 → ℝ} (hg : MeasureTheory.Integrable g MeasureTheory.volume) :
    ∀ᵐ t : ℝ, ∀ ht : t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (iteratedDerivWithin 3 (greenIntegral j g) (Set.Icc 0 1))
        (-g ⟨t, Set.Ioo_subset_Icc_self ht⟩) t := by
  let C : ℝ := ∫ s : Set.Icc (0 : ℝ) 1, boundaryCoeff j s.1 * g s
  filter_upwards [(iterInt_regularity hg).1.2.2.2] with t h0_d ht
  have hsub : HasDerivAt (fun τ ↦ C - iterInt₀ g τ) (-unitIntervalExt g t) t :=
    ((hasDerivAt_const t C).sub (h0_d ht)).congr_deriv (by ring)
  simp only [unitIntervalExt, Set.Ioo_subset_Icc_self ht, ↓reduceDIte] at hsub
  exact hsub.congr_of_eventuallyEq <| by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with τ hτ
    exact iteratedDerivWithin_three_greenIntegral j hg hτ

/-- For continuous $g : [0, 1] \to \mathbb{R}$, `greenIntegral j g` is $C^4$ on $[0, 1]$. -/
theorem contDiffOn_four_greenIntegral (j : Fin 4) {g : Set.Icc (0 : ℝ) 1 → ℝ}
    (hg : Continuous g) : ContDiffOn ℝ 4 (greenIntegral j g) (Set.Icc 0 1) := by
  have hg_int : MeasureTheory.Integrable g MeasureTheory.volume :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  let C : ℝ := ∫ s : Set.Icc (0 : ℝ) 1, boundaryCoeff j s.1 * g s
  exact (((by fun_prop : ContDiff ℝ ∞ (fun τ : ℝ ↦ C * (τ ^ 3 / 6))).contDiffOn.of_le
    (by simp)).sub (iterInt₃_contDiffOn_four_of_continuous hg).1).congr
    (greenIntegral_eqOn_poly_sub_iterInt₃ j hg_int)

/-- For continuous $g : [0, 1] \to \mathbb{R}$, `greenIntegral j g` satisfies
$-u^{(4)}(t) = g(t)$ for every $t \in [0, 1]$. -/
theorem neg_iteratedDerivWithin_four_greenIntegral (j : Fin 4) {g : Set.Icc (0 : ℝ) 1 → ℝ}
    (hg : Continuous g) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    -iteratedDerivWithin 4 (greenIntegral j g) (Set.Icc 0 1) t = g ⟨t, ht⟩ := by
  have hg_int : MeasureTheory.Integrable g MeasureTheory.volume :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hi3 := iterInt₃_contDiffOn_four_of_continuous hg
  let C : ℝ := ∫ s : Set.Icc (0 : ℝ) 1, boundaryCoeff j s.1 * g s
  have hp := poly_derivs_Icc C ht
  rw [iteratedDerivWithin_congr (greenIntegral_eqOn_poly_sub_iterInt₃ j hg_int) ht,
    iteratedDerivWithin_fun_sub_Icc le_rfl (hp.1.contDiffOn.of_le (by simp)) hi3.1 ht,
    hp.2.2.2.2, hi3.2 ht, zero_sub, neg_neg]; dsimp only
  rw [Set.projIcc_of_mem zero_le_one ht]

/-- Uniqueness for the homogeneous fourth-order BVP at Carathéodory regularity. -/
theorem eqOn_greenIntegral_of_solves_ae_homogBVP (j : Fin 4) {g : Set.Icc (0 : ℝ) 1 → ℝ}
    (hg : MeasureTheory.Integrable g MeasureTheory.volume) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 u (Set.Icc 0 1))
    (hac : AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 u (Set.Icc 0 1)) 0 1)
    (hderiv3 : ∀ᵐ t : ℝ, ∀ ht : t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (iteratedDerivWithin 3 u (Set.Icc 0 1)) (-g ⟨t, Set.Ioo_subset_Icc_self ht⟩) t)
    (hu0 : u 0 = 0) (hu1 : iteratedDerivWithin 1 u (Set.Icc 0 1) 0 = 0)
    (hu2 : iteratedDerivWithin 2 u (Set.Icc 0 1) 0 = 0)
    (huj : iteratedDerivWithin j u (Set.Icc 0 1) 1 = 0) :
    Set.EqOn u (greenIntegral j g) (Set.Icc 0 1) := by
  have h0m : (0 : ℝ) ∈ Set.Icc 0 1 := Set.left_mem_Icc.mpr zero_le_one
  have h1m : (1 : ℝ) ∈ Set.Icc 0 1 := Set.right_mem_Icc.mpr zero_le_one
  have hG3 := contDiffOn_three_greenIntegral j hg
  have hsub_ac : AbsolutelyContinuousOnInterval
      (iteratedDerivWithin 3 (u - greenIntegral j g) (Set.Icc 0 1)) 0 1 := by
    refine (hac.sub (absolutelyContinuousOnInterval_iteratedDerivWithin_three_greenIntegral j
      hg)).congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht; exact (iteratedDerivWithin_sub_Icc le_rfl hu hG3 ht).symm
  have hsub_d3 : ∀ᵐ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 →
      HasDerivAt (iteratedDerivWithin 3 (u - greenIntegral j g) (Set.Icc 0 1)) 0 t := by
    filter_upwards [hderiv3, ae_hasDerivAt_iteratedDerivWithin_three_greenIntegral j hg] with
      t hdu hdG ht
    have hd_sub := (hdu ht).sub (hdG ht); rw [sub_self] at hd_sub
    exact hd_sub.congr_of_eventuallyEq <| by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with τ hτ
      exact iteratedDerivWithin_sub_Icc le_rfl hu hG3 hτ
  have hzero : Set.EqOn (u - greenIntegral j g) 0 (Set.Icc 0 1) :=
    eqOn_zero_of_ae_hasDerivAt_iteratedDerivWithin_three_zero j (hu.sub hG3) hsub_ac hsub_d3
      (by simp [hu0])
      (by rw [iteratedDerivWithin_sub_Icc (by norm_num) hu hG3 h0m, hu1,
          iteratedDerivWithin_one_greenIntegral_zero j hg, sub_self])
      (by rw [iteratedDerivWithin_sub_Icc (by norm_num) hu hG3 h0m, hu2,
          iteratedDerivWithin_two_greenIntegral_zero j hg, sub_self])
      (by rw [iteratedDerivWithin_sub_Icc (by exact_mod_cast Fin.is_le j) hu hG3 h1m, huj,
          iteratedDerivWithin_greenIntegral_one j hg, sub_self])
  exact fun t ht ↦ sub_eq_zero.mp (hzero ht)

/-- Uniqueness for the homogeneous fourth-order BVP $-u^{(4)} = y$ on $[0, 1]$ with
$u(0) = u'(0) = u''(0) = u^{(j)}(1) = 0$ for continuous $y \in C([0, 1], \mathbb{R})$. -/
theorem eqOn_greenIntegral_of_solves_homogBVP (j : Fin 4) (y : C(Set.Icc (0 : ℝ) 1, ℝ))
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 4 u (Set.Icc 0 1))
    (hu4 : ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 1), -iteratedDerivWithin 4 u (Set.Icc 0 1) t = y ⟨t, ht⟩)
    (hu0 : u 0 = 0) (hu1 : iteratedDerivWithin 1 u (Set.Icc 0 1) 0 = 0)
    (hu2 : iteratedDerivWithin 2 u (Set.Icc 0 1) 0 = 0)
    (huj : iteratedDerivWithin j u (Set.Icc 0 1) 1 = 0) :
    Set.EqOn u (greenIntegral j y) (Set.Icc 0 1) := by
  have hy_int : MeasureTheory.Integrable y MeasureTheory.volume :=
    y.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace y)
  have hd3 : ∀ t (ht : t ∈ Set.Ioo (0 : ℝ) 1), HasDerivAt (iteratedDerivWithin 3 u (Set.Icc 0 1))
      (-y ⟨t, Set.Ioo_subset_Icc_self ht⟩) t := fun t ht ↦ by
    have h := hu.hasDerivAt_iteratedDerivWithin (by norm_num : (3 : ℕ∞ω) < 4)
      (Icc_mem_nhds ht.1 ht.2)
    rwa [show (3 + 1 : ℕ) = 4 from rfl,
      neg_eq_iff_eq_neg.mp (hu4 t (Set.Ioo_subset_Icc_self ht))] at h
  have hac : AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 u (Set.Icc 0 1)) 0 1 := by
    refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅)
      (f' := fun t ↦ -y (Set.projIcc 0 1 zero_le_one t)) ?_ countable_empty
      (fun t ht ↦ by
        rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
        simpa [Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self ht.1)] using hd3 t ht.1)
      ((y.continuous.comp continuous_projIcc).neg.intervalIntegrable 0 1)
    rw [uIcc_of_le zero_le_one]
    exact hu.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc zero_lt_one)
  exact eqOn_greenIntegral_of_solves_ae_homogBVP j hy_int (hu.of_le (by norm_num)) hac
    (Eventually.of_forall fun t ht ↦ hd3 t ht) hu0 hu1 hu2 huj

end GreenIntegral

/-! ### Compiling disproofs of Source Discrepancies 1 and 2 -/

section SourceErrata

/-- The erroneous $\gamma_3$ formula $\frac{1}{2} t^3$ printed in the source for $j = 1$
(`main.tex` line 490). -/
noncomputable def bc1Gamma3SourceTypo (t : ℝ) : ℝ := t ^ 3 / 2
/-- Definitional unfolding of `bc1Gamma3SourceTypo`. -/
theorem bc1Gamma3SourceTypo_def (t : ℝ) : bc1Gamma3SourceTypo t = t ^ 3 / 2 := by rfl

/-- **Erratum 1 disproof**: `bc1Gamma3SourceTypo` satisfies $u \in C^4([0, 1])$,
$u^{(4)} = 0$, and $u(0) = u'(0) = u''(0) = 0$, yet fails $u'(1) = 1$ since
$u'(1) = \frac{3}{2} \neq 1$. -/
theorem not_solves_bc1_gamma3_source_typo :
    ContDiffOn ℝ 4 bc1Gamma3SourceTypo (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, iteratedDerivWithin 4 bc1Gamma3SourceTypo (Set.Icc 0 1) t = 0) ∧
    bc1Gamma3SourceTypo 0 = 0 ∧ iteratedDerivWithin 1 bc1Gamma3SourceTypo (Set.Icc 0 1) 0 = 0 ∧
    iteratedDerivWithin 2 bc1Gamma3SourceTypo (Set.Icc 0 1) 0 = 0 ∧
    iteratedDerivWithin 1 bc1Gamma3SourceTypo (Set.Icc 0 1) 1 ≠ 1 := by
  have hce : bc1Gamma3SourceTypo = cubicEval 0 0 0 (1 / 2) := by
    ext t; simp [bc1Gamma3SourceTypo, cubicEval]; ring
  have hcd : ContDiff ℝ ∞ bc1Gamma3SourceTypo := by rw [hce]; exact contDiff_cubicEval 0 0 0 (1 / 2)
  have hderiv := iteratedDeriv_cubicEval 0 0 0 (1 / 2)
  have heq (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      iteratedDerivWithin m bc1Gamma3SourceTypo (Set.Icc 0 1) t =
        iteratedDeriv m bc1Gamma3SourceTypo t :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hcd.contDiffAt.of_le (by simp)) ht
  exact ⟨hcd.contDiffOn.of_le (by simp), fun t ht ↦ by rw [heq 4 ht, hce]; exact hderiv.2.2.2 t,
    by simp [bc1Gamma3SourceTypo],
    by rw [heq 1 (Set.left_mem_Icc.mpr zero_le_one), hce, hderiv.1 0]; norm_num,
    by rw [heq 2 (Set.left_mem_Icc.mpr zero_le_one), hce, hderiv.2.1 0]; norm_num,
    by rw [heq 1 (Set.right_mem_Icc.mpr zero_le_one), hce, hderiv.1 1]; norm_num⟩

/-- The erroneous Green's kernel printed in the source for $j = 2$ (`main.tex` line 513). -/
noncomputable def bc2GreenKernelSourceTypo (t s : ℝ) : ℝ :=
  if t ≤ s then t ^ 3 * (1 - s) ^ 2 / 6
  else s * (-t ^ 3 + 3 * t ^ 2 - 3 * s * t + s ^ 2) / 6
/-- Definitional unfolding of `bc2GreenKernelSourceTypo`. -/
theorem bc2GreenKernelSourceTypo_def (t s : ℝ) :
    bc2GreenKernelSourceTypo t s = if t ≤ s then t ^ 3 * (1 - s) ^ 2 / 6
      else s * (-t ^ 3 + 3 * t ^ 2 - 3 * s * t + s ^ 2) / 6 := by rfl

/-- **Erratum 2 disproof (continuity)**: `bc2GreenKernelSourceTypo` is not continuous on
$[0, 1] \times [0, 1]$. -/
theorem not_continuousOn_bc2GreenKernelSourceTypo :
    ¬ ContinuousOn (Function.uncurry bc2GreenKernelSourceTypo)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  intro hcont
  let seq : ℕ → ℝ × ℝ := fun n ↦ (1 / 2, 1 / 2 - 1 / (4 * ((n : ℝ) + 1)))
  have hseq_mem (n : ℕ) : seq n ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    have : (0 : ℝ) < 1 / (4 * ((n : ℝ) + 1)) := by positivity
    have : 1 / (4 * ((n : ℝ) + 1)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩⟩
  have hseq_tend : Tendsto seq atTop (𝓝 (1 / 2, 1 / 2)) := by
    have hdiv : Tendsto (fun n : ℕ ↦ 1 / (4 * ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 4 : ℝ)
      rw [mul_zero] at h; exact h.congr fun n ↦ by simp [one_div, mul_comm]
    exact tendsto_const_nhds.prodMk_nhds (by simpa using tendsto_const_nhds.sub hdiv)
  have hval_tend := (hcont (1 / 2, 1 / 2) ⟨⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩⟩).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hseq_tend (Eventually.of_forall hseq_mem))
  have hval_eq (n : ℕ) : Function.uncurry bc2GreenKernelSourceTypo (seq n) =
      (seq n).2 * (-(seq n).1 ^ 3 + 3 * (seq n).1 ^ 2 - 3 * (seq n).2 * (seq n).1 +
        (seq n).2 ^ 2) / 6 := by
    have hlt : (seq n).2 < (seq n).1 := by
      have : (0 : ℝ) < 1 / (4 * ((n : ℝ) + 1)) := by positivity
      dsimp only [seq]; linarith
    simp [Function.uncurry, bc2GreenKernelSourceTypo, not_le.mpr hlt]
  have hpoly : Continuous (fun p : ℝ × ℝ ↦
      p.2 * (-p.1 ^ 3 + 3 * p.1 ^ 2 - 3 * p.2 * p.1 + p.2 ^ 2) / 6) := by fun_prop
  have hlim_else : Tendsto (fun n ↦ Function.uncurry bc2GreenKernelSourceTypo (seq n))
      atTop (𝓝 (1 / 96 : ℝ)) := by
    simp_rw [hval_eq]
    have ht := hpoly.continuousAt.tendsto.comp hseq_tend; norm_num at ht; exact ht
  have heq := tendsto_nhds_unique hval_tend hlim_else
  dsimp [Function.uncurry] at heq
  have hdiag : bc2GreenKernelSourceTypo (1 / 2) (1 / 2) = 1 / 192 := by
    simp [bc2GreenKernelSourceTypo]; norm_num
  linarith

/-- **Erratum 2 disproof (BVP failure)**: for $y \equiv 1 \in C([0, 1], \mathbb{R})$, the integral
from `bc2GreenKernelSourceTypo` fails the homogeneous $j = 2$ BVP $-u^{(4)} = 1$,
$u(0) = u'(0) = u''(0) = u''(1) = 0$. -/
theorem not_solves_homogBVP_bc2GreenKernelSourceTypo :
    ¬ (let u : ℝ → ℝ := fun t ↦ ∫ s : Set.Icc (0 : ℝ) 1,
          bc2GreenKernelSourceTypo t s.1 * (1 : C(Set.Icc (0 : ℝ) 1, ℝ)) s;
        ContDiffOn ℝ 4 u (Set.Icc 0 1) ∧
        (∀ (t : ℝ) (ht : t ∈ Set.Icc 0 1),
          -iteratedDerivWithin 4 u (Set.Icc 0 1) t = (1 : C(Set.Icc (0 : ℝ) 1, ℝ)) ⟨t, ht⟩) ∧
        u 0 = 0 ∧ iteratedDerivWithin 1 u (Set.Icc 0 1) 0 = 0 ∧
        iteratedDerivWithin 2 u (Set.Icc 0 1) 0 = 0 ∧
        iteratedDerivWithin 2 u (Set.Icc 0 1) 1 = 0) := by
  rintro ⟨hcd, hode, h0, h1, h2, h21⟩
  let y : C(Set.Icc (0 : ℝ) 1, ℝ) := 1
  have heval := eqOn_greenIntegral_of_solves_homogBVP 2 y hcd hode h0 h1 h2 h21
    (x := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
  let fE : ℝ → ℝ := fun s ↦ s * (-(1 / 2 : ℝ) ^ 3 + 3 * (1 / 2) ^ 2 - 3 * s * (1 / 2) + s ^ 2) / 6
  let fT : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) ^ 3 * (1 - s) ^ 2 / 6
  let fG : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) ^ 3 * (1 - s) / 6
  have hiiT : IntervalIntegrable fT MeasureTheory.volume (1 / 2) 1 :=
    (by fun_prop : Continuous fT).intervalIntegrable (1 / 2) 1
  have hiiG : IntervalIntegrable fG MeasureTheory.volume (1 / 2) 1 :=
    (by fun_prop : Continuous fG).intervalIntegrable (1 / 2) 1
  have hsplit (K fR : ℝ → ℝ) (hiiR : IntervalIntegrable fR MeasureTheory.volume (1 / 2) 1)
      (hL : ∀ s < (1 / 2 : ℝ), K s = fE s) (hR : ∀ s ≥ (1 / 2 : ℝ), K s = fR s) :
      (∫ s : Set.Icc (0 : ℝ) 1, K s.1 * y s) =
        (∫ s in (0 : ℝ)..(1 / 2), fE s) + (∫ s in (1 / 2)..1, fR s) := by
    have hne : ∀ᵐ s : ℝ, s ≠ (1 / 2 : ℝ) := by simp [ae_iff, measure_singleton]
    have haeL : ∀ᵐ s : ℝ, s ∈ uIoc 0 (1 / 2) → K s = fE s := by
      filter_upwards [hne] with s hs hmem
      rw [uIoc_of_le (by norm_num)] at hmem; exact hL s (lt_of_le_of_ne hmem.2 hs)
    have haeR : ∀ᵐ s : ℝ, s ∈ uIoc (1 / 2) 1 → K s = fR s := by
      filter_upwards with s hmem; rw [uIoc_of_le (by norm_num)] at hmem; exact hR s hmem.1.le
    rw [show (fun s : Set.Icc (0 : ℝ) 1 ↦ K s.1 * y s) = fun s ↦ K s.1 from funext fun s ↦ by
        simp [y],
      integral_subtype measurableSet_Icc K, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals
        (((by fun_prop : Continuous fE).intervalIntegrable 0 (1 / 2)).congr_ae
          ((ae_restrict_iff' measurableSet_uIoc).mpr (haeL.mono fun s hs hm ↦ (hs hm).symm)))
        (hiiR.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
          (haeR.mono fun s hs hm ↦ (hs hm).symm))),
      intervalIntegral.integral_congr_ae haeL, intervalIntegral.integral_congr_ae haeR]
  have hu_split := hsplit (bc2GreenKernelSourceTypo (1 / 2)) fT hiiT
    (fun s _ ↦ by simp only [bc2GreenKernelSourceTypo]; split_ifs <;> [linarith; exact rfl])
    (fun s _ ↦ by simp only [bc2GreenKernelSourceTypo]; split_ifs <;> [exact rfl; linarith])
  have hG_split := hsplit (greenKernel 2 (1 / 2)) fG hiiG
    (fun s _ ↦ by simp only [greenKernel_two]; split_ifs <;> [linarith; exact rfl])
    (fun s _ ↦ by simp only [greenKernel_two]; split_ifs <;> [exact rfl; linarith])
  rw [greenIntegral_def] at heval; dsimp only at heval; rw [hu_split, hG_split] at heval
  have hdiff0 : (∫ s in (1 / 2 : ℝ)..1, fG s - fT s) = 0 := by
    rw [intervalIntegral.integral_sub hiiG hiiT]; linarith
  let F : ℝ → ℝ := fun s ↦ (s ^ 2 / 2 - s ^ 3 / 3) / 48
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun s ↦ fG s - fT s) (fun s _ ↦ by
      refine ((((hasDerivAt_pow 2 s).div_const 2).sub
        ((hasDerivAt_pow 3 s).div_const 3)).div_const 48).congr_deriv ?_
      simp [fG, fT]; ring) (hiiG.sub hiiT)] at hdiff0
  norm_num [F] at hdiff0

end SourceErrata

end Papers.arxiv_2209_04619
