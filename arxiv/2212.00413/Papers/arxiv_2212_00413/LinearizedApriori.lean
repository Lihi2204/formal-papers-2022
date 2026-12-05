/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toru Kan, Rolando Magnanini, Michiaki
   Onodera, "The interior Backus problem: Local resolution in Hölder spaces", arXiv:2212.00413,
   https://arxiv.org/abs/2212.00413, DOI: https://doi.org/10.1016/j.jde.2023.10.050. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00413.EquatorialDirichletEstimates
public import Papers.arxiv_2212_00413.VerticalPrimitiveEstimates
public import Papers.arxiv_2212_00413.HolderBanachSpace

/-!
# A Priori Estimates for the Linearized Oblique-Derivative Problem (Theorem 3.1)

This module proves Theorem 3.1 of Kan–Magnanini–Onodera: for $N \ge 3$ and
$\alpha \in (0, 1)$, there exists $C > 0$ depending only on $N$ and $\alpha$ such that every
solution $v \in C^1_N(\overline{B}) \cap C^2(B)$ of the linearized oblique-derivative equator
problem (1.5)–(1.6) with data $\varphi \in C^{1+\alpha}(\overline{B})$ and
$\psi \in C^{3/2+\alpha}(\overline{D})$ satisfies $v \in C^{1+\alpha}(\overline{B})$,
$\partial_{x_N} v \in C^{1+\alpha}(\overline{B})$, $x_N D^2_{x'} v \in C^\alpha(\overline{B})$,
and
$$
|v|_{1+\alpha,\overline{B}} + |\partial_{x_N} v|_{1+\alpha,\overline{B}}
  + |x_N D^2_{x'} v|_{\alpha,\overline{B}}
  \le C \bigl(|\varphi|_{1+\alpha,\overline{B}} + |\psi|_{3/2+\alpha,\overline{D}}\bigr).
$$

We combine the canonical decomposition $v = W + \mathrm{lift}(Z_1) + \mathrm{lift}(Z_2)$ on
$\overline{B}$ (from `AlimovRepresentation`) with the three piece estimates:
* `exists_verticalPrimitive_apriori_estimate` for $W$ (eq. (3.2)),
* `exists_equatorialDirichlet_Z1_le` for $Z_1$ (eq. (3.3)), and
* `exists_equatorialPoisson_Z2_le` for $Z_2$ (eq. (3.4)).

We also expose basic algebraic congruence and linearity helpers for `weightedEqHessExt`,
`weightedEqHessHolderNorm`, `partialLastClosedBall`, and `obliqueEquatorSol`.

## Main declarations

* `Papers.arxiv_2212_00413.weightedEqHessExt_congr`,
  `Papers.arxiv_2212_00413.weightedEqHessHolderNorm_congr`,
  `Papers.arxiv_2212_00413.weightedEqHessExt_add_eqOn`,
  `Papers.arxiv_2212_00413.weightedEqHessHolderNorm_add_le`.
* `Papers.arxiv_2212_00413.partialLastClosedBall_congr`,
  `Papers.arxiv_2212_00413.partialLastClosedBall_obliqueEquatorSol_eqOn`.
* `Papers.arxiv_2212_00413.obliqueEquatorSol_congr_closedBall`,
  `Papers.arxiv_2212_00413.obliqueEquatorSol_add_eqOn`,
  `Papers.arxiv_2212_00413.obliqueEquatorSol_sub_eqOn`.
* `Papers.arxiv_2212_00413.exists_obliqueEquator_apriori_estimate` (Theorem 3.1 for arbitrary
  solution $v$ of `IsObliqueEquatorSolution` with boundary data $\varphi, \psi$).
* `Papers.arxiv_2212_00413.exists_obliqueEquatorSol_apriori_estimate` (Theorem 3.1 directly for
  `obliqueEquatorSol hN φ (liftEquatorialFn ψ)`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.00413`) Section 3
 and  (lines 934–949,
1121–1361).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_00413

open Filter Metric Set Topology
open scoped ContDiff Laplacian NNReal

variable {N : ℕ}

private abbrev Euc (M : ℕ) := EuclideanSpace ℝ (Fin M)

private theorem closedBallExt_eq_of_eqOn_ball {E : Type*} [NormedAddCommGroup E]
    {f g : E → ℝ} (h : Set.EqOn f g (Metric.ball 0 1)) :
    closedBallExt f = closedBallExt g := by
  funext x
  by_cases hx : x ∈ Metric.ball 0 1
  · rw [closedBallExt_of_mem_ball f hx, closedBallExt_of_mem_ball g hx, h hx]
  · rw [closedBallExt_of_notMem_ball f hx, closedBallExt_of_notMem_ball g hx]
    have hmap : Filter.map f (𝓝[Metric.ball 0 1] x) = Filter.map g (𝓝[Metric.ball 0 1] x) :=
      Filter.map_congr (eventually_nhdsWithin_of_forall fun y hy ↦ h hy)
    simp only [limUnder, hmap]

/-! ### Congruence and Additivity for `weightedEqHessExt` and `partialLastClosedBall` -/

/-- If $u$ and $v$ agree on $\overline{B}$, then `weightedEqHessExt hN u i j` and
`weightedEqHessExt hN v i j` agree on $\overline{B}$ (and everywhere). -/
theorem weightedEqHessExt_congr (hN : 1 ≤ N) {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : Set.EqOn u v (Metric.closedBall 0 1)) (i j : Fin (N - 1)) :
    weightedEqHessExt hN u i j = weightedEqHessExt hN v i j := by
  rw [weightedEqHessExt_def, weightedEqHessExt_def]
  refine closedBallExt_eq_of_eqOn_ball fun x hx ↦ ?_
  congr 1
  rw [← multiDerivWithin_closedBall_eq_multiDeriv _ u hx,
    ← multiDerivWithin_closedBall_eq_multiDeriv _ v hx]
  exact multiDerivWithin_congr _ h (ball_subset_closedBall hx)

/-- Congruence of `weightedEqHessHolderNorm` under equality on $\overline{B}$. -/
theorem weightedEqHessHolderNorm_congr (hN : 1 ≤ N) (α : ℝ)
    {u v : EuclideanSpace ℝ (Fin N) → ℝ} (h : Set.EqOn u v (Metric.closedBall 0 1)) :
    weightedEqHessHolderNorm hN α u = weightedEqHessHolderNorm hN α v := by
  rw [weightedEqHessHolderNorm_def, weightedEqHessHolderNorm_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [weightedEqHessExt_congr hN h i j]

/-- Additivity of `weightedEqHessExt` on $\overline{B}$ for $C^2(B)$ functions whose weighted
equatorial Hessians extend continuously to $\overline{B}$. -/
theorem weightedEqHessExt_add_eqOn (hN : 1 ≤ N) {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u (Metric.ball 0 1)) (hv_cd : ContDiffOn ℝ 2 v (Metric.ball 0 1))
    {i j : Fin (N - 1)}
    (hu_cont : ContinuousOn (weightedEqHessExt hN u i j) (Metric.closedBall 0 1))
    (hv_cont : ContinuousOn (weightedEqHessExt hN v i j) (Metric.closedBall 0 1)) :
    Set.EqOn (weightedEqHessExt hN (fun x ↦ u x + v x) i j)
      (fun x ↦ weightedEqHessExt hN u i j x + weightedEqHessExt hN v i j x)
      (Metric.closedBall 0 1) := by
  let γ : Fin N → ℕ := Pi.single ⟨i.1, by omega⟩ 1 + Pi.single ⟨j.1, by omega⟩ 1
  have hγ_ord : multiOrder γ = 2 := by simp [γ, multiOrder_add, multiOrder_single]
  rw [weightedEqHessExt_def]
  refine eqOn_closedBallExt_of_continuousOn (hu_cont.add hv_cont) fun y hy ↦ ?_
  have hsum : multiDeriv γ (fun x ↦ u x + v x) y = multiDeriv γ u y + multiDeriv γ v y := by
    have h1 := multiDeriv_add γ (u := u) (v := v)
      (by rw [hγ_ord]; exact hu_cd.contDiffAt (isOpen_ball.mem_nhds hy))
      (by rw [hγ_ord]; exact hv_cd.contDiffAt (isOpen_ball.mem_nhds hy))
    exact h1
  change weightedEqHessExt hN u i j y + weightedEqHessExt hN v i j y = _
  rw [weightedEqHessExt_def, weightedEqHessExt_def, closedBallExt_of_mem_ball _ hy,
    closedBallExt_of_mem_ball _ hy, hsum]
  ring

/-- Triangle inequality for `weightedEqHessExt` and `weightedEqHessHolderNorm` in $C^\alpha$. -/
theorem weightedEqHessHolderNorm_add_le (hN : 1 ≤ N) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u (Metric.ball 0 1)) (hv_cd : ContDiffOn ℝ 2 v (Metric.ball 0 1))
    (hu_mem : ∀ i j : Fin (N - 1), MemCkHolderClosedBall 1 0 α (weightedEqHessExt hN u i j))
    (hv_mem : ∀ i j : Fin (N - 1), MemCkHolderClosedBall 1 0 α (weightedEqHessExt hN v i j)) :
    (∀ i j : Fin (N - 1),
        MemCkHolderClosedBall 1 0 α (weightedEqHessExt hN (fun x ↦ u x + v x) i j)) ∧
      weightedEqHessHolderNorm hN α (fun x ↦ u x + v x) ≤
        weightedEqHessHolderNorm hN α u + weightedEqHessHolderNorm hN α v := by
  have hpt : ∀ i j : Fin (N - 1),
      MemCkHolderClosedBall 1 0 α (weightedEqHessExt hN (fun x ↦ u x + v x) i j) ∧
        holderNormOn α (Metric.closedBall 0 1) (weightedEqHessExt hN (fun x ↦ u x + v x) i j) ≤
          holderNormOn α (Metric.closedBall 0 1) (weightedEqHessExt hN u i j) +
            holderNormOn α (Metric.closedBall 0 1) (weightedEqHessExt hN v i j) := by
    intro i j
    have huc := ((memCkHolderClosedBall_def 1 0 α _).mp (hu_mem i j)).2.2.1.continuousOn
    have hvc := ((memCkHolderClosedBall_def 1 0 α _).mp (hv_mem i j)).2.2.1.continuousOn
    have heq := weightedEqHessExt_add_eqOn hN hu_cd hv_cd huc hvc
    obtain ⟨hm, hb⟩ := memCkHolderClosedBall_zero_add hα0 hα1 (hu_mem i j) (hv_mem i j)
    exact ⟨(memCkHolderClosedBall_congr heq.symm).mp hm, (holderNormOn_congr heq).trans_le hb⟩
  refine ⟨fun i j ↦ (hpt i j).1, ?_⟩
  rw [weightedEqHessHolderNorm_def, weightedEqHessHolderNorm_def, weightedEqHessHolderNorm_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ (hpt i j).2

/-- Congruence of `partialLastClosedBall` under equality on $\overline{B}$. -/
theorem partialLastClosedBall_congr (hN : 1 ≤ N) {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : Set.EqOn u v (Metric.closedBall 0 1)) :
    partialLastClosedBall hN u = partialLastClosedBall hN v := by
  rw [partialLastClosedBall_def, partialLastClosedBall_def]
  refine closedBallExt_eq_of_eqOn_ball fun x hx ↦ ?_
  have hev : (fun t : ℝ ↦ u (x + t • eLast hN)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ v (x + t • eLast hN)) := by
    have hcont : Continuous (fun t : ℝ ↦ x + t • eLast hN) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem0 : (0 : ℝ) ∈ (fun t : ℝ ↦ x + t • eLast hN) ⁻¹' Metric.ball 0 1 := by
      simpa using hx
    filter_upwards [(isOpen_ball.preimage hcont).mem_nhds hmem0] with t ht
    exact h (ball_subset_closedBall ht)
  exact hev.deriv_eq

/-- For any $v$ solving `IsObliqueEquatorSolution _ φ ψ v` ($N \ge 3$), its vertical derivative
$\partial_{x_N} v$ coincides on $\overline{B}$ with the Poisson harmonic extension
`ballPoissonExt φ`. -/
theorem partialLastClosedBall_eqOn_ballPoissonExt (hN : 3 ≤ N)
    {φ ψ v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : IsObliqueEquatorSolution (by omega) φ ψ v) :
    Set.EqOn (partialLastClosedBall (by omega) v) (ballPoissonExt φ) (Metric.closedBall 0 1) := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨hv_c1, _, _, hv_sph, hv_eq⟩ := (isObliqueEquatorSolution_def hN1 φ ψ v).mp hv
  have hφ : ContinuousOn φ (Metric.sphere 0 1) :=
    ((continuousOn_partialLastClosedBall hN1 hv_c1).mono sphere_subset_closedBall).congr
      fun x hx ↦ (hv_sph x hx).symm
  have hψ : ContinuousOn ψ (unitEquator hN1) :=
    (((memC1LastClosedBall_def hN1 v).mp hv_c1).1.mono
      fun x hx ↦ sphere_subset_closedBall ((mem_unitEquator_iff hN1).mp hx).1).congr
      fun x hx ↦ (hv_eq x hx).symm
  have hv_sol : Set.EqOn v (obliqueEquatorSol hN φ ψ) (Metric.closedBall 0 1) :=
    eqOn_obliqueEquatorSol_of_isObliqueEquatorSolution hN hv
  have hw := isBallDirichletSolution_ballPoissonExt hφ
  have hw_cont : ContinuousOn (ballPoissonExt φ) (Metric.closedBall 0 1) :=
    ((isBallDirichletSolution_def φ _).mp hw).1
  let f : Euc (N - 1) → ℝ :=
    fun x' ↦ multiDeriv (Pi.single (lastIdx hN1) 1) (ballPoissonExt φ) (equatorialJoin x' 0)
  have hf_cd : ContDiffOn ℝ 2 f (Metric.ball 0 1) :=
    (contDiffOn_equatorialNormalDeriv_of_isBallDirichletSolution hN1 hw).of_le
      (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))
  obtain ⟨C, hC_pos, hbd⟩ :=
    exists_abs_equatorialNormalDeriv_le_of_isBallDirichletSolution (N := N) (by omega)
  have hG := isEquatorialPoissonSolution_equatorialGreenPotential hN hf_cd
    (mul_nonneg hC_pos.le (supNormOn_nonneg _ _)) (hbd hw)
  have hP := isBallDirichletSolution_ballPoissonExt (continuousOn_restrictEquatorialFn hN1 hψ)
  have hZ_cont : ContinuousOn
      (equatorialGreenPotential hN f + ballPoissonExt (restrictEquatorialFn ψ))
      (Metric.closedBall 0 1) :=
    ((isEquatorialPoissonSolution_def _ _ _).mp hG).1.add
      ((isBallDirichletSolution_def _ _).mp hP).1
  have hW_c1 := memC1LastClosedBall_verticalPrimitive hN1 hw_cont
  have hZ_c1 := memC1LastClosedBall_liftEquatorialFn hN1 hZ_cont
  have hderiv_ball : ∀ x ∈ Metric.ball 0 1,
      partialLastClosedBall hN1 v x = ballPoissonExt φ x := fun x hx ↦ by
    rw [partialLastClosedBall_congr hN1 hv_sol, partialLastClosedBall_of_mem_ball hN1 _ hx]
    have hfun : (fun t : ℝ ↦ obliqueEquatorSol hN φ ψ (x + t • eLast hN1)) =
        (fun t ↦ verticalPrimitive hN1 (ballPoissonExt φ) (x + t • eLast hN1)) +
          (fun t ↦ liftEquatorialFn (equatorialGreenPotential hN f +
            ballPoissonExt (restrictEquatorialFn ψ)) (x + t • eLast hN1)) :=
      funext fun t ↦ obliqueEquatorSol_apply hN φ ψ _
    rw [hfun, deriv_add (((memC1LastClosedBall_def hN1 _).mp hW_c1.1).2.1 x hx)
      (((memC1LastClosedBall_def hN1 _).mp hZ_c1.1).2.1 x hx),
      ← partialLastClosedBall_of_mem_ball hN1 _ hx,
      ← partialLastClosedBall_of_mem_ball hN1 _ hx,
      hW_c1.2 (ball_subset_closedBall hx), hZ_c1.2 (ball_subset_closedBall hx), add_zero]
  exact eqOn_closedBall_of_ball one_pos (continuousOn_partialLastClosedBall hN1 hv_c1)
    hw_cont hderiv_ball

/-- Specialization of `partialLastClosedBall_eqOn_ballPoissonExt` to `obliqueEquatorSol hN φ ψ`. -/
theorem partialLastClosedBall_obliqueEquatorSol_eqOn (hN : 3 ≤ N)
    {φ ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContinuousOn φ (Metric.sphere 0 1))
    (hψ : ContinuousOn ψ (unitEquator (by omega))) :
    Set.EqOn (partialLastClosedBall (by omega) (obliqueEquatorSol hN φ ψ))
      (ballPoissonExt φ) (Metric.closedBall 0 1) :=
  partialLastClosedBall_eqOn_ballPoissonExt hN
    (isObliqueEquatorSolution_obliqueEquatorSol hN hφ hψ)

/-! ### Linearity and Congruence of `obliqueEquatorSol` on $\overline{B}$ -/

/-- Congruence of `obliqueEquatorSol` under boundary data agreeing on $\overline{B}$. -/
theorem obliqueEquatorSol_congr_closedBall (hN : 3 ≤ N)
    {φ₁ φ₂ ψ₁ ψ₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ₁ : ContinuousOn φ₁ (Metric.sphere 0 1)) (hψ₁ : ContinuousOn ψ₁ (unitEquator (by omega)))
    (hφ : Set.EqOn φ₁ φ₂ (Metric.closedBall 0 1))
    (hψ : Set.EqOn ψ₁ ψ₂ (Metric.closedBall 0 1)) :
    Set.EqOn (obliqueEquatorSol hN φ₁ ψ₁) (obliqueEquatorSol hN φ₂ ψ₂)
      (Metric.closedBall 0 1) := by
  have hN1 : 1 ≤ N := by omega
  have hsol1 := isObliqueEquatorSolution_obliqueEquatorSol hN hφ₁ hψ₁
  obtain ⟨hc1, hcd2, hlap, hsph, heq⟩ := (isObliqueEquatorSolution_def hN1 φ₁ ψ₁ _).mp hsol1
  have hsol2 : IsObliqueEquatorSolution hN1 φ₂ ψ₂ (obliqueEquatorSol hN φ₁ ψ₁) :=
    (isObliqueEquatorSolution_def hN1 φ₂ ψ₂ _).mpr ⟨hc1, hcd2, hlap,
      fun x hx ↦ (hsph x hx).trans (hφ (sphere_subset_closedBall hx)),
      fun x hx ↦ (heq x hx).trans
        (hψ (sphere_subset_closedBall ((mem_unitEquator_iff hN1).mp hx).1))⟩
  exact eqOn_obliqueEquatorSol_of_isObliqueEquatorSolution hN hsol2

/-- Additivity of `obliqueEquatorSol` on $\overline{B}$. -/
theorem obliqueEquatorSol_add_eqOn (hN : 3 ≤ N)
    {φ₁ φ₂ ψ₁ ψ₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ₁ : ContinuousOn φ₁ (Metric.sphere 0 1)) (hφ₂ : ContinuousOn φ₂ (Metric.sphere 0 1))
    (hψ₁ : ContinuousOn ψ₁ (unitEquator (by omega)))
    (hψ₂ : ContinuousOn ψ₂ (unitEquator (by omega))) :
    Set.EqOn (fun x ↦ obliqueEquatorSol hN φ₁ ψ₁ x + obliqueEquatorSol hN φ₂ ψ₂ x)
      (obliqueEquatorSol hN (fun x ↦ φ₁ x + φ₂ x) (fun x ↦ ψ₁ x + ψ₂ x))
      (Metric.closedBall 0 1) := by
  have hN1 : 1 ≤ N := by omega
  have hsol1 := isObliqueEquatorSolution_obliqueEquatorSol hN hφ₁ hψ₁
  have hsol2 := isObliqueEquatorSolution_obliqueEquatorSol hN hφ₂ hψ₂
  obtain ⟨hc1, hcd1, hlap1, hsph1, heq1⟩ := (isObliqueEquatorSolution_def hN1 φ₁ ψ₁ _).mp hsol1
  obtain ⟨hc2, hcd2, hlap2, hsph2, heq2⟩ := (isObliqueEquatorSolution_def hN1 φ₂ ψ₂ _).mp hsol2
  obtain ⟨hcont1, hdiff1, g1, hg1_c, hg1_eq⟩ := (memC1LastClosedBall_def hN1 _).mp hc1
  obtain ⟨hcont2, hdiff2, g2, hg2_c, hg2_eq⟩ := (memC1LastClosedBall_def hN1 _).mp hc2
  have hc_add : MemC1LastClosedBall hN1
      (fun x ↦ obliqueEquatorSol hN φ₁ ψ₁ x + obliqueEquatorSol hN φ₂ ψ₂ x) :=
    (memC1LastClosedBall_def hN1 _).mpr
      ⟨hcont1.add hcont2, fun x hx ↦ (hdiff1 x hx).add (hdiff2 x hx),
        fun x ↦ g1 x + g2 x, hg1_c.add hg2_c, fun x hx ↦ by
          rw [show (fun t : ℝ ↦ obliqueEquatorSol hN φ₁ ψ₁ (x + t • eLast hN1) +
              obliqueEquatorSol hN φ₂ ψ₂ (x + t • eLast hN1)) =
              (fun t : ℝ ↦ obliqueEquatorSol hN φ₁ ψ₁ (x + t • eLast hN1)) +
              (fun t : ℝ ↦ obliqueEquatorSol hN φ₂ ψ₂ (x + t • eLast hN1)) from rfl,
            deriv_add (hdiff1 x hx) (hdiff2 x hx), hg1_eq x hx, hg2_eq x hx]⟩
  have hpartial_add : Set.EqOn
      (partialLastClosedBall hN1
        (fun x ↦ obliqueEquatorSol hN φ₁ ψ₁ x + obliqueEquatorSol hN φ₂ ψ₂ x))
      (fun x ↦ partialLastClosedBall hN1 (obliqueEquatorSol hN φ₁ ψ₁) x +
        partialLastClosedBall hN1 (obliqueEquatorSol hN φ₂ ψ₂) x)
      (Metric.closedBall 0 1) :=
    eqOn_closedBall_of_ball one_pos (continuousOn_partialLastClosedBall hN1 hc_add)
      ((continuousOn_partialLastClosedBall hN1 hc1).add
        (continuousOn_partialLastClosedBall hN1 hc2))
      fun x hx ↦ by
        rw [partialLastClosedBall_of_mem_ball hN1 _ hx,
          partialLastClosedBall_of_mem_ball hN1 _ hx,
          partialLastClosedBall_of_mem_ball hN1 _ hx,
          show (fun t : ℝ ↦ obliqueEquatorSol hN φ₁ ψ₁ (x + t • eLast hN1) +
            obliqueEquatorSol hN φ₂ ψ₂ (x + t • eLast hN1)) =
            (fun t : ℝ ↦ obliqueEquatorSol hN φ₁ ψ₁ (x + t • eLast hN1)) +
            (fun t : ℝ ↦ obliqueEquatorSol hN φ₂ ψ₂ (x + t • eLast hN1)) from rfl,
          deriv_add (hdiff1 x hx) (hdiff2 x hx)]
  refine eqOn_obliqueEquatorSol_of_isObliqueEquatorSolution hN
    ((isObliqueEquatorSolution_def hN1 _ _ _).mpr ⟨hc_add, hcd1.add hcd2, fun x hx ↦ ?_,
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩)
  · rw [show (fun z ↦ obliqueEquatorSol hN φ₁ ψ₁ z + obliqueEquatorSol hN φ₂ ψ₂ z) =
        obliqueEquatorSol hN φ₁ ψ₁ + obliqueEquatorSol hN φ₂ ψ₂ from rfl,
      (hcd1.contDiffAt (isOpen_ball.mem_nhds hx)).laplacian_add
        (hcd2.contDiffAt (isOpen_ball.mem_nhds hx)), hlap1 x hx, hlap2 x hx, add_zero]
  · rw [hpartial_add (sphere_subset_closedBall hx)]
    dsimp only
    rw [hsph1 x hx, hsph2 x hx]
  · rw [heq1 x hx, heq2 x hx]

/-- Subtraction of `obliqueEquatorSol` on $\overline{B}$. -/
theorem obliqueEquatorSol_sub_eqOn (hN : 3 ≤ N)
    {φ₁ φ₂ ψ₁ ψ₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ₁ : ContinuousOn φ₁ (Metric.sphere 0 1)) (hφ₂ : ContinuousOn φ₂ (Metric.sphere 0 1))
    (hψ₁ : ContinuousOn ψ₁ (unitEquator (by omega)))
    (hψ₂ : ContinuousOn ψ₂ (unitEquator (by omega))) :
    Set.EqOn (fun x ↦ obliqueEquatorSol hN φ₁ ψ₁ x - obliqueEquatorSol hN φ₂ ψ₂ x)
      (obliqueEquatorSol hN (fun x ↦ φ₁ x - φ₂ x) (fun x ↦ ψ₁ x - ψ₂ x))
      (Metric.closedBall 0 1) := by
  have hN1 : 1 ≤ N := by omega
  have hsol1 := isObliqueEquatorSolution_obliqueEquatorSol hN hφ₁ hψ₁
  have hsol2 := isObliqueEquatorSolution_obliqueEquatorSol hN hφ₂ hψ₂
  obtain ⟨hc1, hcd1, hlap1, hsph1, heq1⟩ := (isObliqueEquatorSolution_def hN1 φ₁ ψ₁ _).mp hsol1
  obtain ⟨hc2, hcd2, hlap2, hsph2, heq2⟩ := (isObliqueEquatorSolution_def hN1 φ₂ ψ₂ _).mp hsol2
  obtain ⟨hcont1, hdiff1, g1, hg1_c, hg1_eq⟩ := (memC1LastClosedBall_def hN1 _).mp hc1
  obtain ⟨hcont2, hdiff2, g2, hg2_c, hg2_eq⟩ := (memC1LastClosedBall_def hN1 _).mp hc2
  have hc_sub : MemC1LastClosedBall hN1
      (fun x ↦ obliqueEquatorSol hN φ₁ ψ₁ x - obliqueEquatorSol hN φ₂ ψ₂ x) :=
    (memC1LastClosedBall_def hN1 _).mpr
      ⟨hcont1.sub hcont2, fun x hx ↦ (hdiff1 x hx).sub (hdiff2 x hx),
        fun x ↦ g1 x - g2 x, hg1_c.sub hg2_c, fun x hx ↦ by
          rw [show (fun t : ℝ ↦ obliqueEquatorSol hN φ₁ ψ₁ (x + t • eLast hN1) -
              obliqueEquatorSol hN φ₂ ψ₂ (x + t • eLast hN1)) =
              (fun t : ℝ ↦ obliqueEquatorSol hN φ₁ ψ₁ (x + t • eLast hN1)) -
              (fun t : ℝ ↦ obliqueEquatorSol hN φ₂ ψ₂ (x + t • eLast hN1)) from rfl,
            deriv_sub (hdiff1 x hx) (hdiff2 x hx), hg1_eq x hx, hg2_eq x hx]⟩
  have hpartial_sub : Set.EqOn
      (partialLastClosedBall hN1
        (fun x ↦ obliqueEquatorSol hN φ₁ ψ₁ x - obliqueEquatorSol hN φ₂ ψ₂ x))
      (fun x ↦ partialLastClosedBall hN1 (obliqueEquatorSol hN φ₁ ψ₁) x -
        partialLastClosedBall hN1 (obliqueEquatorSol hN φ₂ ψ₂) x)
      (Metric.closedBall 0 1) :=
    eqOn_closedBall_of_ball one_pos (continuousOn_partialLastClosedBall hN1 hc_sub)
      ((continuousOn_partialLastClosedBall hN1 hc1).sub
        (continuousOn_partialLastClosedBall hN1 hc2))
      fun x hx ↦ by
        rw [partialLastClosedBall_of_mem_ball hN1 _ hx,
          partialLastClosedBall_of_mem_ball hN1 _ hx,
          partialLastClosedBall_of_mem_ball hN1 _ hx,
          show (fun t : ℝ ↦ obliqueEquatorSol hN φ₁ ψ₁ (x + t • eLast hN1) -
            obliqueEquatorSol hN φ₂ ψ₂ (x + t • eLast hN1)) =
            (fun t : ℝ ↦ obliqueEquatorSol hN φ₁ ψ₁ (x + t • eLast hN1)) -
            (fun t : ℝ ↦ obliqueEquatorSol hN φ₂ ψ₂ (x + t • eLast hN1)) from rfl,
          deriv_sub (hdiff1 x hx) (hdiff2 x hx)]
  refine eqOn_obliqueEquatorSol_of_isObliqueEquatorSolution hN
    ((isObliqueEquatorSolution_def hN1 _ _ _).mpr ⟨hc_sub, hcd1.sub hcd2, fun x hx ↦ ?_,
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩)
  · rw [show (fun z ↦ obliqueEquatorSol hN φ₁ ψ₁ z - obliqueEquatorSol hN φ₂ ψ₂ z) =
        obliqueEquatorSol hN φ₁ ψ₁ - obliqueEquatorSol hN φ₂ ψ₂ from rfl,
      (hcd1.contDiffAt (isOpen_ball.mem_nhds hx)).laplacian_sub
        (hcd2.contDiffAt (isOpen_ball.mem_nhds hx)), hlap1 x hx, hlap2 x hx, sub_self]
  · rw [hpartial_sub (sphere_subset_closedBall hx)]
    dsimp only
    rw [hsph1 x hx, hsph2 x hx]
  · rw [heq1 x hx, heq2 x hx]

/-! ### Theorem 3.1: A Priori Estimates for the Linearized Oblique-Derivative Problem -/

/-- **Theorem 3.1**: for $N \ge 3$ and $\alpha \in (0, 1)$, there exists a
constant $C > 0$ depending only on $N$ and $\alpha$ such that whenever
$\varphi \in C^{1+\alpha}(\overline{B})$, $\psi \in C^{3/2+\alpha}(\overline{D})$, and $v$
solves the linearized oblique-derivative equator problem
`IsObliqueEquatorSolution _ φ (liftEquatorialFn ψ) v`, one has
$v \in C^{1+\alpha}(\overline{B})$, $\partial_{x_N} v \in C^{1+\alpha}(\overline{B})$,
$x_N D^2_{x'} v \in C^\alpha(\overline{B})$, and
$$
|v|_{1+\alpha,\overline{B}} + |\partial_{x_N} v|_{1+\alpha,\overline{B}}
  + |x_N D^2_{x'} v|_{\alpha,\overline{B}}
  \le C \bigl(|\varphi|_{1+\alpha,\overline{B}} + |\psi|_{3/2+\alpha,\overline{D}}\bigr).
$$ -/
theorem exists_obliqueEquator_apriori_estimate (hN : 3 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ {φ v : EuclideanSpace ℝ (Fin N) → ℝ}
      {ψ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ},
      MemCkHolderClosedBall 1 1 α φ →
      MemRealHolderClosedBall 1 (3 / 2 + α) ψ →
      IsObliqueEquatorSolution (by omega) φ (liftEquatorialFn ψ) v →
        MemCkHolderClosedBall 1 1 α v ∧
        MemCkHolderClosedBall 1 1 α (partialLastClosedBall (by omega) v) ∧
        (∀ i j : Fin (N - 1), MemCkHolderClosedBall 1 0 α (weightedEqHessExt (by omega) v i j)) ∧
        ckHolderNorm 1 1 α v +
          ckHolderNorm 1 1 α (partialLastClosedBall (by omega) v) +
          weightedEqHessHolderNorm (by omega) α v ≤
            C * (ckHolderNorm 1 1 α φ + realHolderNorm 1 (3 / 2 + α) ψ) := by
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  obtain ⟨Cw_p, hCw_p_pos, hW_est⟩ :=
    exists_verticalPrimitive_apriori_estimate (N := N) hN2 hα0 hα1
  obtain ⟨Cz1, hCz1_pos, hZ1_est⟩ := exists_equatorialDirichlet_Z1_le (N := N) hN hα0 hα1
  obtain ⟨Cz2, hCz2_pos, hZ2_est⟩ := exists_equatorialPoisson_Z2_le (N := N) hN2 hα0 hα1
  obtain ⟨Cdir, hCdir_pos, hdir_est⟩ :=
    exists_ckHolderNorm_one_ballDirichlet_le (N := N) hN2 hα0 hα1
  set C_tot : ℝ := max (Cw_p + Cz2 * Cdir) Cz1
  have hC_tot_pos : 0 < C_tot := lt_of_lt_of_le hCz1_pos (le_max_right _ _)
  refine ⟨C_tot, hC_tot_pos, fun {φ v ψ} hφ hψ hv ↦ ?_⟩
  have hφ_cont : ContinuousOn φ (Metric.sphere 0 1) :=
    ((memCkHolderClosedBall_def 1 1 α φ).mp hφ).2.2.1.continuousOn.mono sphere_subset_closedBall
  have hψ_contD : ContinuousOn ψ (Metric.closedBall 0 1) :=
    ((memCkHolderClosedBall_def 1 _ _ ψ).mp
      ((memRealHolderClosedBall_def 1 _ ψ).mp hψ).2).2.2.1.continuousOn
  have hψ_sph : ContinuousOn ψ (Metric.sphere 0 1) := hψ_contD.mono sphere_subset_closedBall
  -- Define canonical decomposition pieces $w, W, Z_1, Z_2$
  let w : Euc N → ℝ := ballPoissonExt φ
  let W : Euc N → ℝ := verticalPrimitive hN1 w
  let f : Euc (N - 1) → ℝ :=
    fun x' ↦ multiDeriv (Pi.single (lastIdx hN1) 1) w (equatorialJoin x' 0)
  let Z₂ : Euc (N - 1) → ℝ := equatorialGreenPotential hN f
  let Z₁ : Euc (N - 1) → ℝ := ballPoissonExt ψ
  have hw_sol : IsBallDirichletSolution φ w := isBallDirichletSolution_ballPoissonExt hφ_cont
  have hZ₁_sol : IsBallDirichletSolution ψ Z₁ := isBallDirichletSolution_ballPoissonExt hψ_sph
  -- Piece 1: $W$ a priori estimate and $w \in C^{1+\alpha}(\overline{B})$
  obtain ⟨hW_mem, hWp_mem, hW_hess, hW_bd⟩ := hW_est hφ hw_sol
  obtain ⟨hw_mem, hw_bd⟩ := hdir_est hφ hw_sol
  -- Piece 2: $Z_1$ a priori estimate
  obtain ⟨_, hLZ1_mem, hLZ1_hess, hLZ1_bd⟩ := hZ1_est hψ hZ₁_sol
  -- Piece 3: $Z_2$ a priori estimate
  have hf_cd : ContDiffOn ℝ 2 f (Metric.ball 0 1) :=
    (contDiffOn_equatorialNormalDeriv_of_isBallDirichletSolution hN1 hw_sol).of_le
      (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))
  obtain ⟨C_nd, hC_nd_pos, hbd_nd⟩ :=
    exists_abs_equatorialNormalDeriv_le_of_isBallDirichletSolution (N := N) hN2
  have hZ₂_sol_raw : IsEquatorialPoissonSolution f 0 Z₂ :=
    isEquatorialPoissonSolution_equatorialGreenPotential hN hf_cd
      (mul_nonneg hC_nd_pos.le (supNormOn_nonneg _ _)) (hbd_nd hw_sol)
  have hf_eq : Set.EqOn f (restrictEquatorialFn (partialLastClosedBall hN1 w))
      (Metric.ball 0 1) := fun x' hx' ↦ by
    have hjoin_b : equatorialJoin (N := N) x' 0 ∈ Metric.ball 0 1 := by
      rw [equatorialJoin_mem_ball_iff hN1 zero_lt_one]
      have hx1 : ‖x'‖ < 1 := mem_ball_zero_iff.mp hx'
      nlinarith [norm_nonneg x']
    have hw_diff : DifferentiableAt ℝ w (equatorialJoin x' 0) :=
      (((isBallDirichletSolution_def φ w).mp hw_sol).2.1.of_le one_le_two
        |>.differentiableOn one_ne_zero _ hjoin_b).differentiableAt (isOpen_ball.mem_nhds hjoin_b)
    dsimp only [f]
    rw [restrictEquatorialFn_apply, partialLastClosedBall_of_mem_ball hN1 w hjoin_b,
      deriv_add_smul_eLast_eq_fderiv hN1 hw_diff, eLast_def, ← multiDeriv_single]
  have hZ₂_sol : IsEquatorialPoissonSolution
      (restrictEquatorialFn (partialLastClosedBall hN1 w)) 0 Z₂ := by
    obtain ⟨hc, hcd, hlap, hsph⟩ := (isEquatorialPoissonSolution_def f 0 Z₂).mp hZ₂_sol_raw
    exact (isEquatorialPoissonSolution_def _ 0 Z₂).mpr
      ⟨hc, hcd, fun x' hx' ↦ (hlap x' hx').trans (hf_eq hx'), hsph⟩
  obtain ⟨_, hLZ2_mem, hLZ2_hess, hLZ2_bd⟩ := hZ2_est hw_mem hZ₂_sol
  -- Pointwise equality $v = W + (\mathrm{lift}\,Z_2 + \mathrm{lift}\,Z_1)$ on $\overline{B}$
  have hv_eq : Set.EqOn v
      (fun x ↦ W x + (liftEquatorialFn (N := N) Z₂ x + liftEquatorialFn (N := N) Z₁ x))
      (Metric.closedBall 0 1) := fun x hx ↦ by
    have h1 := eqOn_obliqueEquatorSol_of_isObliqueEquatorSolution hN hv hx
    rw [h1, obliqueEquatorSol_apply, liftEquatorialFn_apply, Pi.add_apply,
      show restrictEquatorialFn (liftEquatorialFn (N := N) ψ) = ψ from
        funext (restrictEquatorialFn_liftEquatorialFn ψ)]
    simp only [W, Z₂, Z₁, f, w, liftEquatorialFn_apply]
  -- Combine $C^{1+\alpha}(\overline{B})$ regularity and norm of $v$
  have hLZ_mem : MemCkHolderClosedBall 1 1 α
      (fun x ↦ liftEquatorialFn (N := N) Z₂ x + liftEquatorialFn (N := N) Z₁ x) :=
    memCkHolderClosedBall_add hLZ2_mem hLZ1_mem
  have hv_sum_mem : MemCkHolderClosedBall 1 1 α
      (fun x ↦ W x + (liftEquatorialFn (N := N) Z₂ x + liftEquatorialFn (N := N) Z₁ x)) :=
    memCkHolderClosedBall_add hW_mem hLZ_mem
  have hv_mem : MemCkHolderClosedBall 1 1 α v :=
    (memCkHolderClosedBall_congr hv_eq.symm).mp hv_sum_mem
  have hv_norm : ckHolderNorm 1 1 α v ≤
      ckHolderNorm 1 1 α W + ckHolderNorm 1 1 α (liftEquatorialFn (N := N) Z₂) +
        ckHolderNorm 1 1 α (liftEquatorialFn (N := N) Z₁) := by
    rw [ckHolderNorm_congr hv_eq]
    have h1 := ckHolderNorm_add_le hW_mem hLZ_mem
    have h2 := ckHolderNorm_add_le hLZ2_mem hLZ1_mem
    linarith
  -- Vertical derivative $\partial_{x_N} v = w = \partial_{x_N} W$ on $\overline{B}$
  have hvp_eq_w : Set.EqOn (partialLastClosedBall hN1 v) w (Metric.closedBall 0 1) :=
    partialLastClosedBall_eqOn_ballPoissonExt hN hv
  have hWp_eq_w : Set.EqOn (partialLastClosedBall hN1 W) w (Metric.closedBall 0 1) :=
    (memC1LastClosedBall_verticalPrimitive hN1
      ((isBallDirichletSolution_def φ w).mp hw_sol).1).2
  have hvp_eq_Wp : Set.EqOn (partialLastClosedBall hN1 v) (partialLastClosedBall hN1 W)
      (Metric.closedBall 0 1) := fun x hx ↦ (hvp_eq_w hx).trans (hWp_eq_w hx).symm
  have hvp_mem : MemCkHolderClosedBall 1 1 α (partialLastClosedBall hN1 v) :=
    (memCkHolderClosedBall_congr hvp_eq_Wp.symm).mp hWp_mem
  have hvp_norm : ckHolderNorm 1 1 α (partialLastClosedBall hN1 v) =
      ckHolderNorm 1 1 α (partialLastClosedBall hN1 W) :=
    ckHolderNorm_congr hvp_eq_Wp
  -- Combine weighted equatorial Hessians on $B$
  have hW_cd2 : ContDiffOn ℝ 2 W (Metric.ball 0 1) :=
    (contDiffOn_ball_verticalPrimitive_of_contDiffOn_top hN1
      (contDiffOn_ball_of_isBallDirichletSolution hN1 hw_sol)).of_le
        (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))
  have hLZ2_cd2 : ContDiffOn ℝ 2 (liftEquatorialFn (N := N) Z₂) (Metric.ball 0 1) :=
    (((isEquatorialPoissonSolution_def f 0 Z₂).mp hZ₂_sol_raw).2.1.comp
      ((equatorialProjCLM (N := N)).contDiff.contDiffOn) fun x hx ↦ by
        rw [equatorialProjCLM_apply, mem_ball_zero_iff]
        exact (norm_equatorialProj_le x).trans_lt (mem_ball_zero_iff.mp hx)).congr
      fun x _ ↦ by rw [liftEquatorialFn_apply, Function.comp_apply, equatorialProjCLM_apply]
  have hLZ1_cd2 : ContDiffOn ℝ 2 (liftEquatorialFn (N := N) Z₁) (Metric.ball 0 1) :=
    (((isBallDirichletSolution_def ψ Z₁).mp hZ₁_sol).2.1.comp
      ((equatorialProjCLM (N := N)).contDiff.contDiffOn) fun x hx ↦ by
        rw [equatorialProjCLM_apply, mem_ball_zero_iff]
        exact (norm_equatorialProj_le x).trans_lt (mem_ball_zero_iff.mp hx)).congr
      fun x _ ↦ by rw [liftEquatorialFn_apply, Function.comp_apply, equatorialProjCLM_apply]
  obtain ⟨hLZ_hess, hLZ_hess_le⟩ :=
    weightedEqHessHolderNorm_add_le hN1 hα0 hα1 hLZ2_cd2 hLZ1_cd2 hLZ2_hess hLZ1_hess
  obtain ⟨hv_sum_hess, hv_sum_hess_le⟩ :=
    weightedEqHessHolderNorm_add_le hN1 hα0 hα1 hW_cd2 (hLZ2_cd2.add hLZ1_cd2) hW_hess hLZ_hess
  have hv_hess : ∀ i j : Fin (N - 1), MemCkHolderClosedBall 1 0 α (weightedEqHessExt hN1 v i j) :=
    fun i j ↦ by
      rw [weightedEqHessExt_congr hN1 hv_eq i j]
      exact hv_sum_hess i j
  have hv_hess_le : weightedEqHessHolderNorm hN1 α v ≤
      weightedEqHessHolderNorm hN1 α W +
        weightedEqHessHolderNorm hN1 α (liftEquatorialFn (N := N) Z₂) +
        weightedEqHessHolderNorm hN1 α (liftEquatorialFn (N := N) Z₁) := by
    rw [weightedEqHessHolderNorm_congr hN1 α hv_eq]
    linarith
  -- Assemble the final linear bound
  refine ⟨hv_mem, hvp_mem, hv_hess, ?_⟩
  have hZ2_phi : ckHolderNorm 1 1 α (liftEquatorialFn (N := N) Z₂) +
      weightedEqHessHolderNorm hN1 α (liftEquatorialFn (N := N) Z₂) ≤
        Cz2 * Cdir * ckHolderNorm 1 1 α φ :=
    hLZ2_bd.trans ((mul_le_mul_of_nonneg_left hw_bd hCz2_pos.le).trans_eq (by ring))
  have hφ_nn : 0 ≤ ckHolderNorm 1 1 α φ := ckHolderNorm_nonneg 1 1 α φ
  have hψ_nn : 0 ≤ realHolderNorm 1 (3 / 2 + α) ψ := realHolderNorm_nonneg 1 (3 / 2 + α) ψ
  have hC1 : Cw_p + Cz2 * Cdir ≤ C_tot := le_max_left _ _
  have hC2 : Cz1 ≤ C_tot := le_max_right _ _
  calc ckHolderNorm 1 1 α v + ckHolderNorm 1 1 α (partialLastClosedBall hN1 v) +
        weightedEqHessHolderNorm hN1 α v
      ≤ (ckHolderNorm 1 1 α W + ckHolderNorm 1 1 α (partialLastClosedBall hN1 W) +
          weightedEqHessHolderNorm hN1 α W) +
        (ckHolderNorm 1 1 α (liftEquatorialFn (N := N) Z₂) +
          weightedEqHessHolderNorm hN1 α (liftEquatorialFn (N := N) Z₂)) +
        (ckHolderNorm 1 1 α (liftEquatorialFn (N := N) Z₁) +
          weightedEqHessHolderNorm hN1 α (liftEquatorialFn (N := N) Z₁)) := by
        linarith
    _ ≤ Cw_p * ckHolderNorm 1 1 α φ + Cz2 * Cdir * ckHolderNorm 1 1 α φ +
          Cz1 * realHolderNorm 1 (3 / 2 + α) ψ :=
        add_le_add (add_le_add hW_bd hZ2_phi) hLZ1_bd
    _ = (Cw_p + Cz2 * Cdir) * ckHolderNorm 1 1 α φ + Cz1 * realHolderNorm 1 (3 / 2 + α) ψ := by
        ring
    _ ≤ C_tot * ckHolderNorm 1 1 α φ + C_tot * realHolderNorm 1 (3 / 2 + α) ψ :=
        add_le_add (mul_le_mul_of_nonneg_right hC1 hφ_nn) (mul_le_mul_of_nonneg_right hC2 hψ_nn)
    _ = C_tot * (ckHolderNorm 1 1 α φ + realHolderNorm 1 (3 / 2 + α) ψ) := by ring

/-- **Theorem 3.1 directly for `obliqueEquatorSol`**: convenience form eliminating the separate
`IsObliqueEquatorSolution` hypothesis when working with the canonical solution operator
`obliqueEquatorSol hN φ (liftEquatorialFn ψ)`. -/
theorem exists_obliqueEquatorSol_apriori_estimate (hN : 3 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ {φ : EuclideanSpace ℝ (Fin N) → ℝ}
      {ψ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ},
      MemCkHolderClosedBall 1 1 α φ →
      MemRealHolderClosedBall 1 (3 / 2 + α) ψ →
        let v := obliqueEquatorSol hN φ (liftEquatorialFn ψ)
        MemCkHolderClosedBall 1 1 α v ∧
        MemCkHolderClosedBall 1 1 α (partialLastClosedBall (by omega) v) ∧
        (∀ i j : Fin (N - 1), MemCkHolderClosedBall 1 0 α (weightedEqHessExt (by omega) v i j)) ∧
        ckHolderNorm 1 1 α v +
          ckHolderNorm 1 1 α (partialLastClosedBall (by omega) v) +
          weightedEqHessHolderNorm (by omega) α v ≤
            C * (ckHolderNorm 1 1 α φ + realHolderNorm 1 (3 / 2 + α) ψ) := by
  obtain ⟨C, hC_pos, hEst⟩ := exists_obliqueEquator_apriori_estimate (N := N) hN hα0 hα1
  refine ⟨C, hC_pos, fun {φ ψ} hφ hψ ↦ ?_⟩
  have hφ_cont : ContinuousOn φ (Metric.sphere 0 1) :=
    ((memCkHolderClosedBall_def 1 1 α φ).mp hφ).2.2.1.continuousOn.mono sphere_subset_closedBall
  have hψ_cont : ContinuousOn (liftEquatorialFn (N := N) ψ) (unitEquator (by omega)) := by
    have hψ_c : ContinuousOn ψ (Metric.closedBall 0 1) :=
      ((memCkHolderClosedBall_def 1 _ _ ψ).mp
        ((memRealHolderClosedBall_def 1 _ ψ).mp hψ).2).2.2.1.continuousOn
    refine (hψ_c.comp (equatorialProjCLM (N := N)).continuous.continuousOn fun x hx ↦ ?_).congr
      fun x _ ↦ by rw [liftEquatorialFn_apply, Function.comp_apply, equatorialProjCLM_apply]
    rw [equatorialProjCLM_apply, mem_closedBall_zero_iff]
    exact (norm_equatorialProj_le x).trans
      (mem_sphere_zero_iff_norm.mp ((mem_unitEquator_iff (by omega)).mp hx).1).le
  exact hEst hφ hψ (isObliqueEquatorSolution_obliqueEquatorSol hN hφ_cont hψ_cont)

end Papers.arxiv_2212_00413
