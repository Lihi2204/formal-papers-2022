module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Kopteva, "Maximum principle for
   time-fractional parabolic equations with a reaction coefficient of arbitrary sign",
   arXiv:2202.10220, https://arxiv.org/abs/2202.10220. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10220.Extensions
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Mixed/Periodic Boundary Conditions and Variable-Order Extensions (`arXiv:2202.10220v2`)

This module completes Section 4.1 and Section 4.3 of Natalia Kopteva, *Maximum principle for
time-fractional parabolic equations with a reaction coefficient of arbitrary sign*
(`arXiv:2202.10220v2`):

1. **Section 4.1: Mixed Dirichlet--Robin and Periodic Boundary Conditions (`main.tex:709-741`)**:
   - `dirichletTraceSubmodule`: the Sobolev subspace $\{ \chi \in H^1(\Omega) \mid
     \mathrm{tr}_D\,\chi = 0 \text{ a.e. on } \Gamma_D \}$ and its positive-truncation closure
     `posPartAbove_mem_dirichletTraceSubmodule`,
   - `mixed_weak_maximum_principle`: the weak maximum principle for mixed boundary conditions with
     Dirichlet condition $u \le 0$ on $\Gamma_D$ ($u^+ \in V_D$, test functions $\chi \in V_D$) and
     Neumann/Robin condition $\mathcal{B} u + g u \le 0$ on $\Gamma_N$ with $g \ge 0$,
   - `periodicTraceSubmodule`: the periodic Sobolev subspace $\{ \chi \in H^1(\Omega) \mid
     \mathrm{tr}_L\,\chi = \mathrm{tr}_R\,\chi \text{ a.e.} \}$ and its truncation closure,
   - `periodic_weak_maximum_principle`: the weak maximum principle for periodic boundary conditions
     with $u(\cdot, t) \in V_{\mathrm{per}}$ and nonnegative test functions
     $\chi \in V_{\mathrm{per}}$.
2. **Section 4.3: Variable-Order Strong, First-Order, and Weak Extensions (`main.tex:766-794`)**:
   - `variableOrderDriftCaputo_strong_maximum_principle`: Theorem 2.3 for the Zheng--Wang
     variable-order drift-Caputo operator $\partial_t u + q(t) D_t^{\alpha(t)} u$,
   - `variableOrderMultitermGeneralTimeDeriv` and
     `not_isMaxOn_expRescale_of_variableOrderMultitermGeneralTimeDeriv_sub_mul_nonpos`: Lemma 2.1
     for variable-order multiterm operators allowing $\alpha_i(t) = 1$,
   - `variableOrder_multiterm_strong_maximum_principle_with_first_order`: Theorem 2.3 for
     variable-order multiterm problems with $0 < \alpha_{\min} \le \alpha_i(t) \le 1$ (including
     $\alpha_1(t) = 1$),
   - `variableOrder_multiterm_weak_maximum_principle`: Theorem 3.1 for weak solutions of
     variable-order multiterm fractional parabolic equations with
     $0 < \alpha_{\min} \le \alpha_i(t) < 1$.
3. **Non-Degenerate Joint Non-Vacuity & Counterexample Witnesses**:
   - `weak_mixed_periodic_variableOrder_nonvacuous` and
     `variableOrder_strong_firstOrder_nonvacuous`,
   - `exists_counterexample_variableOrder_multiterm_no_lower_bound`: PDE counterexample showing
     that without a uniform lower bound $\alpha_i(t) \ge \alpha_{\min} > 0$, the Section 4.3
     variable-order multiterm maximum principle fails even for $C^\infty$ solutions with
     $0 < \alpha_1(t) < 1$.

## Source correspondence

* Section 4.1 (`main.tex:709-741`)
* Section 4.3 (`main.tex:766-794`)
-/

public section

noncomputable section

namespace Papers.arxiv_2202_10220

open MeasureTheory Set Filter Topology TopologicalSpace RealInnerProductSpace TauCeti TauCeti.PDE
open scoped NNReal ENNReal

/-! ### 1. Section 4.1: Mixed Dirichlet--Robin and Periodic Boundary Conditions -/

private lemma posPart_smul_of_nonneg {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {r : ℝ} (hr : 0 ≤ r) (w : W1p mu Omega 2) :
    W1p.posPart (by norm_num) (r • w) = r • W1p.posPart (by norm_num) w := by
  refine W1p.ext_value (Lp.ext ?_)
  rw [← W1p.posPartAbove_zero, ← W1p.posPartAbove_zero]
  filter_upwards [W1p.value_posPartAbove_ae (by norm_num) (le_refl (0 : ℝ)) (r • w),
    W1p.value_smul_ae r (W1p.posPartAbove (by norm_num) (le_refl (0 : ℝ)) w),
    W1p.value_smul_ae r w,
    W1p.value_posPartAbove_ae (by norm_num) (le_refl (0 : ℝ)) w] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4, sub_zero, sub_zero,
    mul_max_of_nonneg _ _ hr, mul_zero]

/-- The Sobolev subspace $\{ \chi \in H^1(\Omega) \mid \mathrm{tr}_D\,\chi = 0 \text{ a.e. on }
\Gamma_D \}$ of functions vanishing on the Dirichlet part $\Gamma_D$ of the boundary
(`main.tex:740`). -/
def dirichletTraceSubmodule {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (mu_dir : Measure (EuclideanSpace ℝ (Fin d)))
    (trD : W1p mu Omega 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (htr_add : ∀ v₁ v₂ : W1p mu Omega 2, ∀ᵐ x ∂mu_dir, trD (v₁ + v₂) x = trD v₁ x + trD v₂ x)
    (htr_smul : ∀ (r : ℝ) (v : W1p mu Omega 2), ∀ᵐ x ∂mu_dir, trD (r • v) x = r * trD v x) :
    Submodule ℝ (W1p mu Omega 2) where
  carrier := {χ | ∀ᵐ x ∂mu_dir, trD χ x = 0}
  add_mem' {v₁ v₂} h₁ h₂ := by
    have h₁' : ∀ᵐ x ∂mu_dir, trD v₁ x = 0 := h₁
    have h₂' : ∀ᵐ x ∂mu_dir, trD v₂ x = 0 := h₂
    filter_upwards [htr_add v₁ v₂, h₁', h₂'] with x hadd hx1 hx2
    rw [hadd, hx1, hx2, add_zero]
  zero_mem' := by
    filter_upwards [htr_smul 0 0] with x hz
    simpa using hz
  smul_mem' r {v} hv := by
    have hv' : ∀ᵐ x ∂mu_dir, trD v x = 0 := hv
    filter_upwards [htr_smul r v, hv'] with x hsmul hvx
    rw [hsmul, hvx, mul_zero]

/-- Membership characterization for `dirichletTraceSubmodule`:
`χ ∈ dirichletTraceSubmodule ...` iff `trD χ x = 0` `mu_dir`-almost everywhere. -/
theorem mem_dirichletTraceSubmodule_iff {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (mu_dir : Measure (EuclideanSpace ℝ (Fin d)))
    (trD : W1p mu Omega 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (htr_add : ∀ v₁ v₂ : W1p mu Omega 2, ∀ᵐ x ∂mu_dir, trD (v₁ + v₂) x = trD v₁ x + trD v₂ x)
    (htr_smul : ∀ (r : ℝ) (v : W1p mu Omega 2), ∀ᵐ x ∂mu_dir, trD (r • v) x = r * trD v x)
    (χ : W1p mu Omega 2) :
    χ ∈ dirichletTraceSubmodule mu_dir trD htr_add htr_smul ↔ ∀ᵐ x ∂mu_dir, trD χ x = 0 :=
  Iff.rfl

/-- If $w^+ \in V_D$ (`dirichletTraceSubmodule`), i.e., $\mathrm{tr}_D\,w \le 0$ a.e. on
$\Gamma_D$, then for every $M' \ge 0$ the truncation $(w - M')^+$ also belongs to $V_D$. -/
theorem posPartAbove_mem_dirichletTraceSubmodule {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (mu_dir : Measure (EuclideanSpace ℝ (Fin d)))
    (trD : W1p mu Omega 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (htr_add : ∀ v₁ v₂ : W1p mu Omega 2, ∀ᵐ x ∂mu_dir, trD (v₁ + v₂) x = trD v₁ x + trD v₂ x)
    (htr_smul : ∀ (r : ℝ) (v : W1p mu Omega 2), ∀ᵐ x ∂mu_dir, trD (r • v) x = r * trD v x)
    (htr_posPartAbove : ∀ {M' : ℝ} (hM' : 0 ≤ M') (w : W1p mu Omega 2),
      ∀ᵐ x ∂mu_dir, trD (W1p.posPartAbove (by norm_num) hM' w) x = max (trD w x - M') 0)
    {w : W1p mu Omega 2}
    (hw : W1p.posPart (by norm_num) w ∈
      dirichletTraceSubmodule mu_dir trD htr_add htr_smul)
    {M' : ℝ} (hM' : 0 ≤ M') :
    W1p.posPartAbove (by norm_num) hM' w ∈
      dirichletTraceSubmodule mu_dir trD htr_add htr_smul := by
  have hw0 : ∀ᵐ x ∂mu_dir, trD (W1p.posPart (by norm_num) w) x = 0 := hw
  have htr0 : ∀ᵐ x ∂mu_dir,
      trD (W1p.posPartAbove (by norm_num) (le_refl (0 : ℝ)) w) x = max (trD w x - 0) 0 :=
    htr_posPartAbove (le_refl 0) w
  filter_upwards [hw0, htr0, htr_posPartAbove hM' w] with x hwx h0x hMx
  rw [W1p.posPartAbove_zero] at h0x
  have hle0 : trD w x ≤ 0 := by
    have hmax0 : max (trD w x - 0) 0 = 0 := h0x.symm.trans hwx
    linarith [le_max_left (trD w x - 0) 0]
  rw [hMx, max_eq_right (by linarith)]

/-- **Section 4.1 Weak Maximum Principle for Mixed Dirichlet--Robin Boundary Conditions**
(`main.tex:709-741`): extending Theorem 3.1 when $\partial\Omega$ is split into a Dirichlet part
$\Gamma_D$ (encoded by the test-function subspace $V_D \subseteq H^1(\Omega)$ of functions vanishing
on $\Gamma_D$, with $u(\cdot, t)^+ \in V_D$) and a Neumann/Robin part $\Gamma_N$ with boundary
measure $\mu_{\partial\Omega}$ and condition $\mathcal{B} u + g u \le 0$ ($g \ge 0$), understood in
the weak sense
$\langle (D_t^\alpha + \mathcal{L}(t) + c(\cdot, t)) u(\cdot, t), \chi \rangle
+ \int_{\Gamma_N} (\mathcal{B} u + g u)\chi \le 0$
for all nonnegative $\chi \in V_D$. -/
theorem mixed_weak_maximum_principle {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (mu.restrict Omega)]
    (mu_bdry : Measure (EuclideanSpace ℝ (Fin d)))
    (V_D : Submodule ℝ (W1p mu Omega 2))
    (hV_posPartAbove : ∀ {w : W1p mu Omega 2} {M' : ℝ} (hM' : 0 ≤ M'),
      W1p.posPart (by norm_num) w ∈ V_D → W1p.posPartAbove (by norm_num) hM' w ∈ V_D)
    {α T lam C_L : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hlam : 0 ≤ lam)
    {a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {c g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hL : ∀ t ∈ Ioc 0 T, IsEllipticDriftBounded mu Omega (fun x ↦ a x t) (fun x ↦ b x t) C_L)
    (hc_ge : ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂mu.restrict Omega, -lam ≤ c x t)
    (hg : ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂mu_bdry, 0 ≤ g x t)
    {u : ℝ → W1p mu Omega 2}
    {Bu : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {tr : W1p mu Omega 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (htr_smul : ∀ (r : ℝ) (w : W1p mu Omega 2),
      ∀ᵐ x ∂mu_bdry, tr (r • w) x = r * tr w x)
    (htr_posPartAbove : ∀ {M' : ℝ} (hM' : 0 ≤ M') (w : W1p mu Omega 2),
      ∀ᵐ x ∂mu_bdry,
        tr (W1p.posPartAbove (by norm_num) hM' w) x = max (tr w x - M') 0)
    (hBu_int : ∀ t ∈ Ioc 0 T, ∀ χ ∈ V_D,
      Integrable (fun x ↦ Bu t x * tr χ x) mu_bdry)
    (hgu_int : ∀ t ∈ Ioc 0 T, ∀ χ ∈ V_D,
      Integrable (fun x ↦ g x t * tr (u t) x * tr χ x) mu_bdry)
    (hu_init : ∀ᵐ x ∂mu.restrict Omega, W1p.value (u 0) x ≤ 0)
    (hu_dir : ∀ t ∈ Icc 0 T, W1p.posPart (by norm_num) (u t) ∈ V_D)
    (hu_memLp : ∀ t ∈ Icc 0 T, MemLp (W1p.value (u t)) ⊤ (mu.restrict Omega))
    (hu_cont : ∀ t₀ ∈ Icc 0 T, ∀ ε > 0, ∀ᶠ t in 𝓝[Icc 0 T] t₀,
      ∀ᵐ x ∂mu.restrict Omega, |W1p.value (u t) x - W1p.value (u t₀) x| ≤ ε)
    (hu_lip : ∀ ⦃ε t : ℝ⦄, 0 < ε → ε < t → t ≤ T →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ s₁ ∈ Icc ε t, ∀ s₂ ∈ Icc ε t,
        ∀ᵐ x ∂mu.restrict Omega, |W1p.value (u s₁) x - W1p.value (u s₂) x| ≤ L * |s₁ - s₂|)
    (hu_adm : ∀ χ ∈ V_D, IsCaputoAdmissible α T (spatialPairing u χ))
    (hc_int : ∀ t ∈ Ioc 0 T, ∀ χ ∈ V_D,
      Integrable (fun x ↦ c x t * W1p.value (u t) x * W1p.value χ x) (mu.restrict Omega))
    (hsub : ∀ t ∈ Ioc 0 T, ∀ χ ∈ V_D,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value χ x) →
        caputoTimeDeriv α (spatialPairing u χ) t +
          (weakEllipticPairing a b t (u t) χ - ∫ x, Bu t x * tr χ x ∂mu_bdry) +
          (∫ x in Omega, c x t * W1p.value (u t) x * W1p.value χ x ∂mu) +
          (∫ x, (Bu t x + g x t * tr (u t) x) * tr χ x ∂mu_bdry) ≤ 0) :
    ∀ t ∈ Icc 0 T,
      (∀ᵐ x ∂mu.restrict Omega, W1p.value (u t) x ≤ 0) ∧
      essSup (W1p.value (u t)) (mu.restrict Omega) ≤ 0 := by
  let μ : ℝ := lam ^ (1 / α)
  have hμ : 0 ≤ μ := Real.rpow_nonneg hlam (1 / α)
  have hμα : μ ^ α = lam := by
    dsimp [μ]; rw [← Real.rpow_mul hlam, one_div_mul_cancel hα0.ne', Real.rpow_one]
  refine variableOrder_weak_maximum_principle_core (ℓ := 1) (α := fun _ _ ↦ α)
    (q := fun _ _ ↦ 1) (C_L := C_L) (lam := lam) (μ := μ)
    (fun _ _ _ ↦ hα0) (fun _ _ _ ↦ hα1) hT hμ
    (fun _ _ _ ↦ zero_le_one) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp [hμα]) hu_init hu_memLp hu_cont hu_lip ?_
  intro t₀ ht₀_Ioc M hM_pos ε hε0 hεM2 hM' w χ hw_le
  set r := Real.exp (-μ * t₀)
  set χ₀ := W1p.posPartAbove (by norm_num) hM' w
  have hr_nonneg : 0 ≤ r := (Real.exp_pos (-μ * t₀)).le
  have hw_posPart_mem : W1p.posPart (by norm_num) w ∈ V_D := by
    dsimp [w]
    rw [posPart_smul_of_nonneg hr_nonneg]
    exact V_D.smul_mem r (hu_dir t₀ ⟨ht₀_Ioc.1.le, ht₀_Ioc.2⟩)
  have hχ₀_mem : χ₀ ∈ V_D := hV_posPartAbove hM' hw_posPart_mem
  have hχ_mem : χ ∈ V_D := by
    dsimp [χ]
    rw [normalizedPosPartAbove_def]
    exact V_D.smul_mem _ hχ₀_mem
  refine ⟨fun _ ↦ hu_adm χ hχ_mem, ?_⟩
  have hBw_int : Integrable (fun x ↦ (r * Bu t₀ x) * tr χ₀ x) mu_bdry := by
    simpa [mul_assoc] using (hBu_int t₀ ht₀_Ioc χ₀ hχ₀_mem).const_mul r
  have hgw_int : Integrable (fun x ↦ g x t₀ * tr w x * tr χ₀ x) mu_bdry :=
    ((hgu_int t₀ ht₀_Ioc χ₀ hχ₀_mem).const_mul r).congr
      ((htr_smul r (u t₀)).mono fun _ hx ↦ by dsimp only; rw [hx]; ring)
  have hL_ge := weakEllipticPairing_normalizedPosPartAbove_add_robin_boundary_ge
    mu_bdry hM' (sub_le_self M hε0.le) (hL t₀ ht₀_Ioc) hw_le
    htr_smul (htr_posPartAbove hM' w) hBw_int hgw_int (hg t₀ ht₀_Ioc)
  rw [show M - (M - ε) = ε by ring] at hL_ge
  have hpair_r : weakEllipticPairing a b t₀ w χ = r * weakEllipticPairing a b t₀ (u t₀) χ :=
    weakEllipticPairing_smul_left a b t₀ r (u t₀) χ
  have hbdry1_r :
      ∫ x, (r * Bu t₀ x) * tr χ x ∂mu_bdry = r * ∫ x, Bu t₀ x * tr χ x ∂mu_bdry := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hbdry2_r :
      ∫ x, (r * Bu t₀ x + g x t₀ * tr w x) * tr χ x ∂mu_bdry =
        r * ∫ x, (Bu t₀ x + g x t₀ * tr (u t₀) x) * tr χ x ∂mu_bdry := by
    rw [← integral_const_mul]
    exact integral_congr_ae ((htr_smul r (u t₀)).mono fun _ hx ↦ by dsimp only; rw [hx]; ring)
  change -C_L * ε ≤
    (weakEllipticPairing a b t₀ w χ - ∫ x, (r * Bu t₀ x) * tr χ x ∂mu_bdry) +
      ∫ x, (r * Bu t₀ x + g x t₀ * tr w x) * tr χ x ∂mu_bdry at hL_ge
  rw [hpair_r, hbdry1_r, hbdry2_r] at hL_ge
  have hL_u :
      -Real.exp (μ * t₀) * ε * C_L ≤
        (weakEllipticPairing a b t₀ (u t₀) χ - ∫ x, Bu t₀ x * tr χ x ∂mu_bdry) +
          ∫ x, (Bu t₀ x + g x t₀ * tr (u t₀) x) * tr χ x ∂mu_bdry := by
    have hmul := mul_le_mul_of_nonneg_left hL_ge (Real.exp_pos (μ * t₀)).le
    have hexp_id : Real.exp (μ * t₀) * r = 1 := by
      dsimp [r]; rw [← Real.exp_add, show μ * t₀ + -μ * t₀ = 0 by ring, Real.exp_zero]
    have hRHS :
        Real.exp (μ * t₀) *
          ((r * weakEllipticPairing a b t₀ (u t₀) χ - r * ∫ x, Bu t₀ x * tr χ x ∂mu_bdry) +
            r * ∫ x, (Bu t₀ x + g x t₀ * tr (u t₀) x) * tr χ x ∂mu_bdry) =
        (Real.exp (μ * t₀) * r) *
          ((weakEllipticPairing a b t₀ (u t₀) χ - ∫ x, Bu t₀ x * tr χ x ∂mu_bdry) +
            ∫ x, (Bu t₀ x + g x t₀ * tr (u t₀) x) * tr χ x ∂mu_bdry) := by ring
    rw [hRHS, hexp_id, one_mul] at hmul
    linarith
  have hreact :=
    integral_reaction_mul_normalizedPosPartAbove_exp_smul_ge hM'
      (hc_int t₀ ht₀_Ioc χ hχ_mem) (hc_ge t₀ ht₀_Ioc)
  have hsub_t₀ := hsub t₀ ht₀_Ioc χ hχ_mem (value_normalizedPosPartAbove_nonneg_ae hM' w)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, one_mul]
  linarith

/-- The periodic Sobolev subspace $\{ \chi \in H^1(\Omega) \mid \mathrm{tr}_L\,\chi =
\mathrm{tr}_R\,\chi \text{ a.e.} \}$ of functions with matching boundary traces across periodic
faces (`main.tex:740`). -/
def periodicTraceSubmodule {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (mu_face : Measure (EuclideanSpace ℝ (Fin d)))
    (trL trR : W1p mu Omega 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (htrL_add : ∀ v₁ v₂ : W1p mu Omega 2, ∀ᵐ x ∂mu_face, trL (v₁ + v₂) x = trL v₁ x + trL v₂ x)
    (htrR_add : ∀ v₁ v₂ : W1p mu Omega 2, ∀ᵐ x ∂mu_face, trR (v₁ + v₂) x = trR v₁ x + trR v₂ x)
    (htrL_smul : ∀ (r : ℝ) (v : W1p mu Omega 2), ∀ᵐ x ∂mu_face, trL (r • v) x = r * trL v x)
    (htrR_smul : ∀ (r : ℝ) (v : W1p mu Omega 2), ∀ᵐ x ∂mu_face, trR (r • v) x = r * trR v x) :
    Submodule ℝ (W1p mu Omega 2) where
  carrier := {χ | ∀ᵐ x ∂mu_face, trL χ x = trR χ x}
  add_mem' {v₁ v₂} h₁ h₂ := by
    have h₁' : ∀ᵐ x ∂mu_face, trL v₁ x = trR v₁ x := h₁
    have h₂' : ∀ᵐ x ∂mu_face, trL v₂ x = trR v₂ x := h₂
    filter_upwards [htrL_add v₁ v₂, htrR_add v₁ v₂, h₁', h₂'] with x hL hR hx1 hx2
    rw [hL, hR, hx1, hx2]
  zero_mem' := by
    filter_upwards [htrL_smul 0 0, htrR_smul 0 0] with x hL hR
    have hL0 : trL 0 x = 0 := by simpa using hL
    have hR0 : trR 0 x = 0 := by simpa using hR
    rw [hL0, hR0]
  smul_mem' r {v} hv := by
    have hv' : ∀ᵐ x ∂mu_face, trL v x = trR v x := hv
    filter_upwards [htrL_smul r v, htrR_smul r v, hv'] with x hL hR hvx
    rw [hL, hR, hvx]

/-- Membership characterization for `periodicTraceSubmodule`:
`χ ∈ periodicTraceSubmodule ...` iff `trL χ x = trR χ x` `mu_face`-almost everywhere. -/
theorem mem_periodicTraceSubmodule_iff {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (mu_face : Measure (EuclideanSpace ℝ (Fin d)))
    (trL trR : W1p mu Omega 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (htrL_add : ∀ v₁ v₂ : W1p mu Omega 2, ∀ᵐ x ∂mu_face, trL (v₁ + v₂) x = trL v₁ x + trL v₂ x)
    (htrR_add : ∀ v₁ v₂ : W1p mu Omega 2, ∀ᵐ x ∂mu_face, trR (v₁ + v₂) x = trR v₁ x + trR v₂ x)
    (htrL_smul : ∀ (r : ℝ) (v : W1p mu Omega 2), ∀ᵐ x ∂mu_face, trL (r • v) x = r * trL v x)
    (htrR_smul : ∀ (r : ℝ) (v : W1p mu Omega 2), ∀ᵐ x ∂mu_face, trR (r • v) x = r * trR v x)
    (χ : W1p mu Omega 2) :
    χ ∈ periodicTraceSubmodule mu_face trL trR htrL_add htrR_add htrL_smul htrR_smul ↔
      ∀ᵐ x ∂mu_face, trL χ x = trR χ x :=
  Iff.rfl

/-- If $w \in V_{\mathrm{per}}$ (`periodicTraceSubmodule`), then for every $M' \ge 0$ the
truncation $(w - M')^+$ also belongs to $V_{\mathrm{per}}$. -/
theorem posPartAbove_mem_periodicTraceSubmodule {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (mu_face : Measure (EuclideanSpace ℝ (Fin d)))
    (trL trR : W1p mu Omega 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (htrL_add : ∀ v₁ v₂ : W1p mu Omega 2, ∀ᵐ x ∂mu_face, trL (v₁ + v₂) x = trL v₁ x + trL v₂ x)
    (htrR_add : ∀ v₁ v₂ : W1p mu Omega 2, ∀ᵐ x ∂mu_face, trR (v₁ + v₂) x = trR v₁ x + trR v₂ x)
    (htrL_smul : ∀ (r : ℝ) (v : W1p mu Omega 2), ∀ᵐ x ∂mu_face, trL (r • v) x = r * trL v x)
    (htrR_smul : ∀ (r : ℝ) (v : W1p mu Omega 2), ∀ᵐ x ∂mu_face, trR (r • v) x = r * trR v x)
    (htrL_posPartAbove : ∀ {M' : ℝ} (hM' : 0 ≤ M') (w : W1p mu Omega 2),
      ∀ᵐ x ∂mu_face, trL (W1p.posPartAbove (by norm_num) hM' w) x = max (trL w x - M') 0)
    (htrR_posPartAbove : ∀ {M' : ℝ} (hM' : 0 ≤ M') (w : W1p mu Omega 2),
      ∀ᵐ x ∂mu_face, trR (W1p.posPartAbove (by norm_num) hM' w) x = max (trR w x - M') 0)
    {w : W1p mu Omega 2}
    (hw : w ∈ periodicTraceSubmodule mu_face trL trR htrL_add htrR_add htrL_smul htrR_smul)
    {M' : ℝ} (hM' : 0 ≤ M') :
    W1p.posPartAbove (by norm_num) hM' w ∈
      periodicTraceSubmodule mu_face trL trR htrL_add htrR_add htrL_smul htrR_smul := by
  have hw' : ∀ᵐ x ∂mu_face, trL w x = trR w x := hw
  filter_upwards [hw', htrL_posPartAbove hM' w, htrR_posPartAbove hM' w] with x hwx hLx hRx
  rw [hLx, hRx, hwx]

/-- **Section 4.1 Weak Maximum Principle for Periodic Boundary Conditions** (`main.tex:740`):
for a periodic Sobolev subspace $V_{\mathrm{per}} \subseteq H^1(\Omega)$ closed under positive
truncations $(w - M')^+$ ($M' \ge 0$), if $u(\cdot, t) \in V_{\mathrm{per}}$ (so boundary flux
integrals cancel across periodic faces) and
$\langle (D_t^\alpha + \mathcal{L}(t) + c(\cdot, t)) u(\cdot, t), \chi \rangle \le 0$ holds for all
nonnegative $\chi \in V_{\mathrm{per}}$, then $u(\cdot, t) \le 0$ a.e. on $\Omega$ for all
$t \in [0, T]$. -/
theorem periodic_weak_maximum_principle {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (mu.restrict Omega)]
    (V_per : Submodule ℝ (W1p mu Omega 2))
    (hV_posPartAbove : ∀ {w : W1p mu Omega 2} {M' : ℝ} (hM' : 0 ≤ M'),
      w ∈ V_per → W1p.posPartAbove (by norm_num) hM' w ∈ V_per)
    {α T lam C_L : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hlam : 0 ≤ lam)
    {a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hL : ∀ t ∈ Ioc 0 T, IsEllipticDriftBounded mu Omega (fun x ↦ a x t) (fun x ↦ b x t) C_L)
    (hc_ge : ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂mu.restrict Omega, -lam ≤ c x t)
    {u : ℝ → W1p mu Omega 2}
    (hu_init : ∀ᵐ x ∂mu.restrict Omega, W1p.value (u 0) x ≤ 0)
    (hu_per : ∀ t ∈ Icc 0 T, u t ∈ V_per)
    (hu_memLp : ∀ t ∈ Icc 0 T, MemLp (W1p.value (u t)) ⊤ (mu.restrict Omega))
    (hu_cont : ∀ t₀ ∈ Icc 0 T, ∀ ε > 0, ∀ᶠ t in 𝓝[Icc 0 T] t₀,
      ∀ᵐ x ∂mu.restrict Omega, |W1p.value (u t) x - W1p.value (u t₀) x| ≤ ε)
    (hu_lip : ∀ ⦃ε t : ℝ⦄, 0 < ε → ε < t → t ≤ T →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ s₁ ∈ Icc ε t, ∀ s₂ ∈ Icc ε t,
        ∀ᵐ x ∂mu.restrict Omega, |W1p.value (u s₁) x - W1p.value (u s₂) x| ≤ L * |s₁ - s₂|)
    (hu_adm : ∀ χ ∈ V_per, IsCaputoAdmissible α T (spatialPairing u χ))
    (hc_int : ∀ t ∈ Ioc 0 T, ∀ χ ∈ V_per,
      Integrable (fun x ↦ c x t * W1p.value (u t) x * W1p.value χ x) (mu.restrict Omega))
    (hsub : ∀ t ∈ Ioc 0 T, ∀ χ ∈ V_per,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value χ x) →
        caputoTimeDeriv α (spatialPairing u χ) t + weakEllipticPairing a b t (u t) χ +
          (∫ x in Omega, c x t * W1p.value (u t) x * W1p.value χ x ∂mu) ≤ 0) :
    ∀ t ∈ Icc 0 T,
      (∀ᵐ x ∂mu.restrict Omega, W1p.value (u t) x ≤ 0) ∧
      essSup (W1p.value (u t)) (mu.restrict Omega) ≤ 0 := by
  let μ : ℝ := lam ^ (1 / α)
  have hμ : 0 ≤ μ := Real.rpow_nonneg hlam (1 / α)
  have hμα : μ ^ α = lam := by
    dsimp [μ]; rw [← Real.rpow_mul hlam, one_div_mul_cancel hα0.ne', Real.rpow_one]
  refine variableOrder_weak_maximum_principle_core (ℓ := 1) (α := fun _ _ ↦ α)
    (q := fun _ _ ↦ 1) (C_L := C_L) (lam := lam) (μ := μ)
    (fun _ _ _ ↦ hα0) (fun _ _ _ ↦ hα1) hT hμ
    (fun _ _ _ ↦ zero_le_one) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp [hμα]) hu_init hu_memLp hu_cont hu_lip ?_
  intro t₀ ht₀_Ioc M hM_pos ε hε0 hεM2 hM' uHat₀ χ hw_le
  have hper_hat : uHat₀ ∈ V_per :=
    V_per.smul_mem (Real.exp (-μ * t₀)) (hu_per t₀ ⟨ht₀_Ioc.1.le, ht₀_Ioc.2⟩)
  have hχ_mem : χ ∈ V_per := by
    dsimp [χ]
    rw [normalizedPosPartAbove_def]
    exact V_per.smul_mem _ (hV_posPartAbove hM' hper_hat)
  have hχ_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value χ x :=
    value_normalizedPosPartAbove_nonneg_ae hM' uHat₀
  refine ⟨fun _ ↦ hu_adm χ hχ_mem, ?_⟩
  have hell := weakEllipticPairing_ge_neg_exp_mul_sub_of_normalizedPosPartAbove
    hM' (sub_le_self M hε0.le) (hL t₀ ht₀_Ioc) hw_le
  rw [show M - (M - ε) = ε by ring] at hell
  have hreact := integral_reaction_mul_normalizedPosPartAbove_exp_smul_ge
    hM' (hc_int t₀ ht₀_Ioc χ hχ_mem) (hc_ge t₀ ht₀_Ioc)
  have hsub_t₀ := hsub t₀ ht₀_Ioc χ hχ_mem hχ_nonneg
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, one_mul]
  linarith

/-! ### 2. Section 4.3: Variable-Order Strong, First-Order, and Weak Extensions -/

/-- **Strong Maximum Principle for the Zheng--Wang Variable-Order Drift-Caputo Operator**
(`main.tex:775-787`): for $D_t^{\bar\alpha(t)} u = \partial_t u + q(t) D_t^{\alpha(t)} u$ with
$0 < \alpha(t) < 1$ and $q(t) \ge 0$, any strong subsolution of
$(\partial_t + q(t) D_t^{\alpha(t)} + \mathcal{L}(t) + c(x, t)) u \le 0$ with $c \ge -\lambda$
and nonpositive initial and Dirichlet boundary data satisfies $u \le 0$ on
$\bar\Omega \times [0, T]$. -/
theorem variableOrderDriftCaputo_strong_maximum_principle {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {α q : ℝ → ℝ} {T lam : ℝ}
    (hα0 : ∀ t ∈ Ioc 0 T, 0 < α t) (hα1 : ∀ t ∈ Ioc 0 T, α t < 1)
    (hq : ∀ t ∈ Ioc 0 T, 0 ≤ q t) (_hT : 0 < T) (hlam : 0 ≤ lam)
    {a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hc : ∀ x ∈ Omega, ∀ t ∈ Ioc 0 T, -lam ≤ c x t)
    (ha_diff : ∀ t ∈ Ioc 0 T, ∀ x ∈ Omega, ∀ i j : Fin d,
      DifferentiableAt ℝ (fun y ↦ a y t i j) x)
    (ha_pos : ∀ t ∈ Ioc 0 T, ∀ x ∈ Omega, ∀ ξ : EuclideanSpace ℝ (Fin d),
      0 ≤ (a x t).toQuadraticForm' ξ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u)
      (closure (Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Icc 0 T))
    (hu_init : ∀ x ∈ Omega, u x 0 ≤ 0)
    (hu_bdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin d))),
      ∀ t ∈ Icc 0 T, u x t ≤ 0)
    (hu_c2 : ∀ t ∈ Ioc 0 T, ∀ x ∈ Omega, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ x ∈ Omega, ∀ t ∈ Ioc 0 T, IsCaputoAdmissible (α t) T (u x))
    (hu_diff_t : ∀ x ∈ Omega, ∀ t ∈ Ioc 0 T, DifferentiableAt ℝ (u x) t)
    (hsub : ∀ x ∈ Omega, ∀ t ∈ Ioc 0 T,
      variableOrderDriftCaputo α q (u x) t + strongEllipticOp a b t (fun y ↦ u y t) x +
        c x t * u x t ≤ 0) :
    ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin d))), ∀ t ∈ Icc 0 T, u x t ≤ 0 := by
  let μ : ℝ := lam + 1
  have hμ_nonneg : 0 ≤ μ := by dsimp [μ]; linarith
  exact strong_maximum_principle_core (μ := μ) hΩ_bdd hc ha_diff ha_pos
    hu_cont hu_init hu_bdry hu_c2 hsub fun xStar hx_in tStar ht_Ioc hcap_sub ↦ by
    have hlamμ : lam < μ + q tStar * μ ^ (α tStar) := by
      have hq_nonneg : 0 ≤ q tStar * μ ^ (α tStar) :=
        mul_nonneg (hq tStar ht_Ioc) (Real.rpow_nonneg hμ_nonneg _)
      dsimp [μ]
      linarith
    exact not_isMaxOn_expRescale_of_variableOrderDriftCaputo_sub_mul_nonpos
      ht_Ioc (hα0 tStar ht_Ioc) (hα1 tStar ht_Ioc) (hq tStar ht_Ioc)
      hμ_nonneg hlamμ (hu_time xStar hx_in tStar ht_Ioc)
      (hu_diff_t xStar hx_in tStar ht_Ioc) (hu_init xStar hx_in) hcap_sub

/-- The general variable-order multiterm time derivative operator
$\sum_{i=1}^\ell q_i(t) D_t^{\alpha_i(t)} v(t)$ allowing $\alpha_i(t) \in (0, 1]$ (including
$\alpha_1(t) = 1$, `main.tex:761-763, 791-793`). -/
def variableOrderMultitermGeneralTimeDeriv {ℓ : ℕ} (α q : Fin ℓ → ℝ → ℝ)
    (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin ℓ, q i t * singleOrFracTimeDeriv (α i t) v t

theorem variableOrderMultitermGeneralTimeDeriv_def {ℓ : ℕ} (α q : Fin ℓ → ℝ → ℝ)
    (v : ℝ → ℝ) (t : ℝ) :
    variableOrderMultitermGeneralTimeDeriv α q v t =
      ∑ i : Fin ℓ, q i t * singleOrFracTimeDeriv (α i t) v t := by
  rfl

theorem variableOrderMultitermGeneralTimeDeriv_eq_multitermGeneralTimeDeriv {ℓ : ℕ}
    (α q : Fin ℓ → ℝ → ℝ) (v : ℝ → ℝ) (t : ℝ) :
    variableOrderMultitermGeneralTimeDeriv α q v t =
      multitermGeneralTimeDeriv (fun i ↦ α i t) q v t := by
  rw [variableOrderMultitermGeneralTimeDeriv_def, multitermGeneralTimeDeriv_def]

/-- **Lemma 2.1 for Variable-Order Multiterm Operator with Leading First-Order Term**
(`main.tex:757-763, 791-793`): at time $t_0 \in (0, T]$, when $0 < \alpha_i(t_0) \le 1$
(allowing $\alpha_1(t_0) = 1$), $q_i(t_0) \ge 0$, $\mu \ge 0$,
$\lambda < \sum_i q_i(t_0) \mu^{\alpha_i(t_0)}$, $v(0) \le 0$, $v$ is Caputo-admissible for each
$\alpha_i(t_0) < 1$ and differentiable at $t_0$, and
`variableOrderMultitermGeneralTimeDeriv α q v t₀ - lam * v t₀ ≤ 0`, $\hat v(t) = e^{-\mu t} v(t)$
cannot attain a positive maximum on $[0, t_0]$ at $t = t_0$. -/
theorem not_isMaxOn_expRescale_of_variableOrderMultitermGeneralTimeDeriv_sub_mul_nonpos {ℓ : ℕ}
    {α q : Fin ℓ → ℝ → ℝ} {μ lam T : ℝ} {v : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioc 0 T)
    (hα0 : ∀ i : Fin ℓ, 0 < α i t₀) (hα1 : ∀ i : Fin ℓ, α i t₀ ≤ 1)
    (hq_nonneg : ∀ i : Fin ℓ, 0 ≤ q i t₀)
    (hμ : 0 ≤ μ) (hlamμ : lam < ∑ i : Fin ℓ, q i t₀ * μ ^ (α i t₀))
    (hv_adm : ∀ i : Fin ℓ, α i t₀ < 1 → IsCaputoAdmissible (α i t₀) T v)
    (hv_diff : DifferentiableAt ℝ v t₀) (hv0 : v 0 ≤ 0)
    (hsub : variableOrderMultitermGeneralTimeDeriv α q v t₀ - lam * v t₀ ≤ 0) :
    ¬ (0 < expRescale μ v t₀ ∧ ∀ s ∈ Icc 0 t₀, expRescale μ v s ≤ expRescale μ v t₀) := by
  rw [variableOrderMultitermGeneralTimeDeriv_eq_multitermGeneralTimeDeriv] at hsub
  exact not_isMaxOn_expRescale_of_multitermGeneralTimeDeriv_sub_mul_nonpos
    hα0 hα1 ht₀ hq_nonneg hμ hlamμ hv_adm hv_diff hv0 hsub

/-- **Variable-Order Multiterm Theorem 2.3 with First-Order Time Derivative ($\alpha_1(t) = 1$)**
(`main.tex:761-763, 791-793`): when $0 < \alpha_{\min} \le \alpha_i(t) \le 1$ (allowing
$\alpha_1(t) = 1$), $q_i(t) \ge 0$, $\sum_{i=1}^\ell q_i(t) \ge C_q > 0$, $c(x, t) \ge -\lambda$,
and $u(x, \cdot)$ is differentiable on $(0, T]$ for each $x \in \Omega$, any strong subsolution of
$\sum_{i=1}^\ell q_i(t) D_t^{\alpha_i(t)} u + \mathcal{L}(t) u + c(x, t) u \le 0$ with
nonpositive initial and Dirichlet boundary data satisfies $u \le 0$ on
$\bar\Omega \times [0, T]$. -/
theorem variableOrder_multiterm_strong_maximum_principle_with_first_order {d ℓ : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {α q : Fin ℓ → ℝ → ℝ} {α_min C_q T lam : ℝ}
    (hα_min : 0 < α_min)
    (hα_low : ∀ t ∈ Ioc 0 T, ∀ i : Fin ℓ, α_min ≤ α i t)
    (hα1 : ∀ t ∈ Ioc 0 T, ∀ i : Fin ℓ, α i t ≤ 1)
    (_hT : 0 < T) (hlam : 0 ≤ lam) (hCq_pos : 0 < C_q)
    (hq_nonneg : ∀ t ∈ Ioc 0 T, ∀ i : Fin ℓ, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, C_q ≤ ∑ i : Fin ℓ, q i t)
    {a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hc : ∀ x ∈ Omega, ∀ t ∈ Ioc 0 T, -lam ≤ c x t)
    (ha_diff : ∀ t ∈ Ioc 0 T, ∀ x ∈ Omega, ∀ i j : Fin d,
      DifferentiableAt ℝ (fun y ↦ a y t i j) x)
    (ha_pos : ∀ t ∈ Ioc 0 T, ∀ x ∈ Omega, ∀ ξ : EuclideanSpace ℝ (Fin d),
      0 ≤ (a x t).toQuadraticForm' ξ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u)
      (closure (Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Icc 0 T))
    (hu_init : ∀ x ∈ Omega, u x 0 ≤ 0)
    (hu_bdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin d))),
      ∀ t ∈ Icc 0 T, u x t ≤ 0)
    (hu_c2 : ∀ t ∈ Ioc 0 T, ∀ x ∈ Omega, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ x ∈ Omega, ∀ t ∈ Ioc 0 T, ∀ i : Fin ℓ,
      α i t < 1 → IsCaputoAdmissible (α i t) T (u x))
    (hu_diff_t : ∀ x ∈ Omega, ∀ t ∈ Ioc 0 T, DifferentiableAt ℝ (u x) t)
    (hsub : ∀ x ∈ Omega, ∀ t ∈ Ioc 0 T,
      variableOrderMultitermGeneralTimeDeriv α q (u x) t +
        strongEllipticOp a b t (fun y ↦ u y t) x + c x t * u x t ≤ 0) :
    ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin d))), ∀ t ∈ Icc 0 T, u x t ≤ 0 := by
  have hbase_nonneg : 0 ≤ C_q⁻¹ * lam := mul_nonneg (inv_nonneg.mpr hCq_pos.le) hlam
  let μ : ℝ := max 2 ((C_q⁻¹ * lam) ^ (1 / α_min) + 1)
  have hμ_ge_one : 1 ≤ μ := le_trans one_le_two (le_max_left _ _)
  have hμ_nonneg : 0 ≤ μ := zero_le_one.trans hμ_ge_one
  exact strong_maximum_principle_core (μ := μ) hΩ_bdd hc ha_diff ha_pos
    hu_cont hu_init hu_bdry hu_c2 hsub fun xStar hx_in tStar ht_Ioc hcap_sub ↦ by
    have hlam_lt : lam < ∑ i : Fin ℓ, q i tStar * μ ^ (α i tStar) := by
      have hterm : ∀ i : Fin ℓ, C_q⁻¹ * lam < μ ^ (α i tStar) := fun i ↦ by
        have hlt_base : (C_q⁻¹ * lam) ^ (1 / α_min) < μ :=
          lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
        have h1 : C_q⁻¹ * lam < μ ^ α_min := by
          have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hbase_nonneg _) hlt_base hα_min
          rwa [← Real.rpow_mul hbase_nonneg, one_div_mul_cancel hα_min.ne',
            Real.rpow_one] at hpow
        exact h1.trans_le (Real.rpow_le_rpow_of_exponent_le hμ_ge_one (hα_low tStar ht_Ioc i))
      have hex_pos : ∃ i ∈ (Finset.univ : Finset (Fin ℓ)), 0 < q i tStar := by
        by_contra hnot
        push Not at hnot
        have hzero : ∑ i : Fin ℓ, q i tStar = 0 :=
          Finset.sum_eq_zero fun i _ ↦
            le_antisymm (hnot i (Finset.mem_univ i)) (hq_nonneg tStar ht_Ioc i)
        linarith [hq_sum tStar ht_Ioc]
      obtain ⟨j, hj_mem, hj_pos⟩ := hex_pos
      have hsum_lt :
          ∑ i : Fin ℓ, q i tStar * (C_q⁻¹ * lam) < ∑ i : Fin ℓ, q i tStar * μ ^ (α i tStar) :=
        Finset.sum_lt_sum
          (fun i _ ↦ mul_le_mul_of_nonneg_left (hterm i).le (hq_nonneg tStar ht_Ioc i))
          ⟨j, hj_mem, mul_lt_mul_of_pos_left (hterm j) hj_pos⟩
      calc lam = C_q * (C_q⁻¹ * lam) := by
            rw [← mul_assoc, mul_inv_cancel₀ hCq_pos.ne', one_mul]
        _ ≤ (∑ i : Fin ℓ, q i tStar) * (C_q⁻¹ * lam) :=
            mul_le_mul_of_nonneg_right (hq_sum tStar ht_Ioc) hbase_nonneg
        _ = ∑ i : Fin ℓ, q i tStar * (C_q⁻¹ * lam) := Finset.sum_mul _ _ _
        _ < ∑ i : Fin ℓ, q i tStar * μ ^ (α i tStar) := hsum_lt
    exact not_isMaxOn_expRescale_of_variableOrderMultitermGeneralTimeDeriv_sub_mul_nonpos
      ht_Ioc (fun i ↦ hα_min.trans_le (hα_low tStar ht_Ioc i)) (hα1 tStar ht_Ioc)
      (hq_nonneg tStar ht_Ioc) hμ_nonneg hlam_lt
      (hu_time xStar hx_in tStar ht_Ioc) (hu_diff_t xStar hx_in tStar ht_Ioc)
      (hu_init xStar hx_in) hcap_sub

/-- **Variable-Order Multiterm Theorem 3.1** (maximum principle for weak solutions of
variable-order multiterm fractional parabolic equations, `main.tex:760, 791-793`):
for $0 < \alpha_{\min} \le \alpha_i(t) < 1$, $q_i(t) \ge 0$ with
$\sum_{i=1}^\ell q_i(t) \ge C_q > 0$, and $c(x, t) \ge -\lambda$ a.e. on $\Omega$, any weak
subsolution $u$ satisfying $u(\cdot, 0) \le 0$ a.e. in $\Omega$, $u(\cdot, t) \le 0$ on
$\partial\Omega$ (`IsWeakBoundaryNonpos (u t)`), and
$\langle (\sum_{i=1}^\ell q_i(t) D_t^{\alpha_i(t)} + \mathcal{L}(t) + c(\cdot, t)) u(\cdot, t),
\chi \rangle \le 0$ for all a.e.-nonnegative $\chi \in H^1_0(\Omega)$ satisfies
$u(\cdot, t) \le 0$ a.e. in $\Omega$ and $\mathrm{ess\,sup}_\Omega u(\cdot, t) \le 0$ for all
$t \in [0, T]$. -/
theorem variableOrder_multiterm_weak_maximum_principle {d ℓ : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (mu.restrict Omega)]
    {α q : Fin ℓ → ℝ → ℝ} {α_min C_q T lam C_L : ℝ}
    (hα_min : 0 < α_min)
    (hα_low : ∀ t ∈ Ioc 0 T, ∀ i : Fin ℓ, α_min ≤ α i t)
    (hα1 : ∀ t ∈ Ioc 0 T, ∀ i : Fin ℓ, α i t < 1)
    (hT : 0 < T) (hlam : 0 ≤ lam) (hCq_pos : 0 < C_q)
    (hq_nonneg : ∀ t ∈ Ioc 0 T, ∀ i : Fin ℓ, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, C_q ≤ ∑ i : Fin ℓ, q i t)
    {a : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {c : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hL : ∀ t ∈ Ioc 0 T, IsEllipticDriftBounded mu Omega (fun x ↦ a x t) (fun x ↦ b x t) C_L)
    (hc_ge : ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂mu.restrict Omega, -lam ≤ c x t)
    {u : ℝ → W1p mu Omega 2}
    (hu_init : ∀ᵐ x ∂mu.restrict Omega, W1p.value (u 0) x ≤ 0)
    (hu_bdry : ∀ t ∈ Icc 0 T, IsWeakBoundaryNonpos (u t))
    (hu_memLp : ∀ t ∈ Icc 0 T, MemLp (W1p.value (u t)) ⊤ (mu.restrict Omega))
    (hu_cont : ∀ t₀ ∈ Icc 0 T, ∀ ε > 0, ∀ᶠ t in 𝓝[Icc 0 T] t₀,
      ∀ᵐ x ∂mu.restrict Omega, |W1p.value (u t) x - W1p.value (u t₀) x| ≤ ε)
    (hu_lip : ∀ ⦃ε t : ℝ⦄, 0 < ε → ε < t → t ≤ T →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ s₁ ∈ Icc ε t, ∀ s₂ ∈ Icc ε t,
        ∀ᵐ x ∂mu.restrict Omega, |W1p.value (u s₁) x - W1p.value (u s₂) x| ≤ L * |s₁ - s₂|)
    (hu_adm : ∀ χ ∈ w1p0Submodule mu Omega 2, ∀ t ∈ Ioc 0 T, ∀ i : Fin ℓ,
      IsCaputoAdmissible (α i t) T (spatialPairing u χ))
    (hc_int : ∀ t ∈ Ioc 0 T, ∀ χ ∈ w1p0Submodule mu Omega 2,
      Integrable (fun x ↦ c x t * W1p.value (u t) x * W1p.value χ x) (mu.restrict Omega))
    (hsub : ∀ t ∈ Ioc 0 T, ∀ χ ∈ w1p0Submodule mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value χ x) →
        variableOrderMultitermCaputo α q (spatialPairing u χ) t +
          weakEllipticPairing a b t (u t) χ +
          (∫ x in Omega, c x t * W1p.value (u t) x * W1p.value χ x ∂mu) ≤ 0) :
    ∀ t ∈ Icc 0 T,
      (∀ᵐ x ∂mu.restrict Omega, W1p.value (u t) x ≤ 0) ∧
      essSup (W1p.value (u t)) (mu.restrict Omega) ≤ 0 := by
  have hbase_nonneg : 0 ≤ C_q⁻¹ * lam := mul_nonneg (inv_nonneg.mpr hCq_pos.le) hlam
  let μ : ℝ := max 1 ((C_q⁻¹ * lam) ^ (1 / α_min))
  have hμ_ge_one : 1 ≤ μ := le_max_left _ _
  have hμ_nonneg : 0 ≤ μ := zero_le_one.trans hμ_ge_one
  refine variableOrder_weak_maximum_principle_core (C_L := C_L) (lam := lam) (μ := μ)
    (fun t ht i ↦ hα_min.trans_le (hα_low t ht i)) hα1 hT hμ_nonneg hq_nonneg
    (fun t ht ↦ hCq_pos.trans_le (hq_sum t ht)) ?_ hu_init hu_memLp hu_cont hu_lip ?_
  · intro t ht
    have hterm : ∀ i : Fin ℓ, C_q⁻¹ * lam ≤ μ ^ (α i t) := fun i ↦ by
      have h1 : C_q⁻¹ * lam ≤ μ ^ α_min := by
        have hle : (C_q⁻¹ * lam) ^ (1 / α_min) ≤ μ := le_max_right _ _
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nonneg _) hle hα_min.le
        rwa [← Real.rpow_mul hbase_nonneg, one_div_mul_cancel hα_min.ne',
          Real.rpow_one] at hpow
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hμ_ge_one (hα_low t ht i))
    calc lam = C_q * (C_q⁻¹ * lam) := by
          rw [← mul_assoc, mul_inv_cancel₀ hCq_pos.ne', one_mul]
      _ ≤ (∑ i : Fin ℓ, q i t) * (C_q⁻¹ * lam) :=
          mul_le_mul_of_nonneg_right (hq_sum t ht) hbase_nonneg
      _ = ∑ i : Fin ℓ, q i t * (C_q⁻¹ * lam) := Finset.sum_mul _ _ _
      _ ≤ ∑ i : Fin ℓ, q i t * μ ^ (α i t) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hterm i) (hq_nonneg t ht i)
  · intro t₀ ht₀_Ioc M hM_pos ε hε0 hεM2 hM' uHat₀ χ hw_le
    have hbdry_hat : IsWeakBoundaryNonpos uHat₀ :=
      (hu_bdry t₀ ⟨ht₀_Ioc.1.le, ht₀_Ioc.2⟩).smul_of_nonneg (Real.exp_pos (-μ * t₀)).le
    have hχ_mem : χ ∈ w1p0Submodule mu Omega 2 :=
      hbdry_hat.normalizedPosPartAbove_mem_w1p0Submodule hM'
    have hχ_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value χ x :=
      value_normalizedPosPartAbove_nonneg_ae hM' uHat₀
    refine ⟨hu_adm χ hχ_mem t₀ ht₀_Ioc, ?_⟩
    have hell := weakEllipticPairing_ge_neg_exp_mul_sub_of_normalizedPosPartAbove
      hM' (sub_le_self M hε0.le) (hL t₀ ht₀_Ioc) hw_le
    rw [show M - (M - ε) = ε by ring] at hell
    have hreact := integral_reaction_mul_normalizedPosPartAbove_exp_smul_ge
      hM' (hc_int t₀ ht₀_Ioc χ hχ_mem) (hc_ge t₀ ht₀_Ioc)
    have hsub_t₀ := hsub t₀ ht₀_Ioc χ hχ_mem hχ_nonneg
    rw [variableOrderMultitermCaputo_def] at hsub_t₀
    linarith

/-! ### 3. Non-Degenerate Joint Non-Vacuity Witnesses -/

private def witnessBall2D : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

private lemma isFiniteMeasure_witnessBall2D :
    IsFiniteMeasure (volume.restrict (witnessBall2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩

private def witnessWeakU (t : ℝ) :
    W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) witnessBall2D 2 :=
  let _ := isFiniteMeasure_witnessBall2D
  W1p.const (-t)

private lemma witnessWeakU_value_ae (t : ℝ) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict witnessBall2D,
      W1p.value (witnessWeakU t) x = -t := by
  have := isFiniteMeasure_witnessBall2D
  have h1 :
      (W1p.value (witnessWeakU t) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict witnessBall2D]
        Function.const (EuclideanSpace ℝ (Fin 2)) (-t) := by
    dsimp [witnessWeakU]
    rw [W1p.value_const]
    exact MeasureTheory.Lp.coeFn_const (p := (2 : ENNReal))
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict witnessBall2D) (-t)
  filter_upwards [h1] with x hx
  exact hx

private lemma witnessWeakU_ne_zero {t : ℝ} (ht : t ≠ 0) : witnessWeakU t ≠ 0 := by
  intro h0
  have hae :
      ∀ᵐ _ ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict witnessBall2D,
        -t = (0 : ℝ) := by
    have hval : W1p.value (witnessWeakU t) = 0 := by rw [h0, ← W1p.valueL_apply, map_zero]
    filter_upwards [witnessWeakU_value_ae t, Lp.coeFn_zero ℝ 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict witnessBall2D)] with x hx hz
    rw [← hx, hval]; exact hz
  have hpos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 2))) witnessBall2D :=
    witnessBall2D.isOpen.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hne : -t ≠ 0 := neg_ne_zero.mpr ht
  have hnull := ae_iff.mp hae
  rw [show {a : EuclideanSpace ℝ (Fin 2) | ¬ (-t = (0 : ℝ))} = univ from
    eq_univ_of_forall fun _ ↦ hne, Measure.restrict_apply_univ] at hnull
  exact hpos.ne' hnull

private lemma witnessWeakU_posPart_zero {t : ℝ} (ht : 0 ≤ t) :
    W1p.posPart (by norm_num) (witnessWeakU t) = 0 := by
  rw [W1p.ext_iff]
  constructor
  · apply Lp.ext
    rw [show W1p.value (0 : W1p volume witnessBall2D 2) = 0 by
      rw [← W1p.valueL_apply, map_zero]]
    filter_upwards [W1p.value_posPartAbove_ae (by norm_num) (le_refl (0 : ℝ)) (witnessWeakU t),
      witnessWeakU_value_ae t,
      Lp.coeFn_zero ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict witnessBall2D)] with
      x hx hv hz
    rw [W1p.posPartAbove_zero] at hx
    rw [hx, hv, sub_zero, max_eq_right (by linarith)]
    exact hz.symm
  · apply Lp.ext
    rw [show W1p.gradient (0 : W1p volume witnessBall2D 2) = 0 by
      rw [← W1p.gradientL_apply, map_zero]]
    filter_upwards [W1p.gradient_posPart_ae (by norm_num) (witnessWeakU t),
      witnessWeakU_value_ae t,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict witnessBall2D)] with
      x hx hv hz
    rw [hx, Set.indicator_of_notMem]
    · exact hz.symm
    · simp [hv, ht]

private lemma witnessWeakU_spatialPairing
    (χ : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) witnessBall2D 2) (t : ℝ) :
    spatialPairing witnessWeakU χ t =
      (-(∫ x in witnessBall2D, W1p.value χ x ∂volume)) * t := by
  rw [spatialPairing_apply]
  have hcongr : (fun x ↦ W1p.value (witnessWeakU t) x * W1p.value χ x)
      =ᵐ[volume.restrict witnessBall2D] (fun x ↦ (-t) * W1p.value χ x) := by
    filter_upwards [witnessWeakU_value_ae t] with x hx
    rw [hx]
  rw [integral_congr_ae hcongr, integral_const_mul]
  ring

private lemma witnessWeakU_pairing_zero
    (a : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (b : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (χ : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) witnessBall2D 2) :
    weakEllipticPairing a b t (witnessWeakU t) χ = 0 := by
  have := isFiniteMeasure_witnessBall2D
  rw [weakEllipticPairing_def, energyFormH1_def]
  have hgrad : (W1p.gradient (witnessWeakU t) :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[volume.restrict witnessBall2D]
      fun _ ↦ 0 := by
    have hg0 : W1p.gradient (witnessWeakU t) = 0 := W1p.gradient_const (-t)
    rw [hg0]
    exact Lp.coeFn_zero _ _ _
  have hzero : (fun x ↦ energyIntegrand (a x t) (b x t) 0
      (jetField (witnessWeakU t) x) (jetField χ x)) =ᵐ[volume.restrict witnessBall2D]
      fun _ ↦ 0 := by
    filter_upwards [hgrad] with x hx
    simp [jetField_apply, hx, energyIntegrand_apply, matrixBilinearForm_apply,
      driftForm_apply, massForm_apply]
  simp only [Pi.zero_apply]
  rw [integral_congr_ae hzero, integral_zero]

private lemma witness_isEllipticDriftBounded :
    IsEllipticDriftBounded (volume : Measure (EuclideanSpace ℝ (Fin 2))) witnessBall2D
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)) (1 / 4) where
  c_nonneg := by norm_num
  memLp_energyIntegrand := by
    have := isFiniteMeasure_witnessBall2D
    exact memLp_const _
  ae_elliptic_drift := Eventually.of_forall fun _ ↦ ⟨1, zero_lt_one,
    fun ξ ↦ by
      simp only [Matrix.toQuadraticForm'_apply, one_mul, dotProduct, Matrix.one_mulVec,
        Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (ξ.ofLp 0), sq_nonneg (ξ.ofLp 1)],
    by
      have h1 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        simp
      rw [h1]; norm_num⟩

private lemma witness_deriv_const_mul_id (c s : ℝ) : deriv (fun r : ℝ ↦ c * r) s = c := by
  rw [deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]

private lemma witness_caputo_const_mul_id {α c t : ℝ} (hα1 : α < 1) (ht : 0 < t) :
    caputoTimeDeriv α (fun s : ℝ ↦ c * s) t = c * (t ^ (1 - α) / Real.Gamma (2 - α)) := by
  rw [caputoTimeDeriv_eq_setIntegral]
  simp_rw [witness_deriv_const_mul_id, mul_comm _ c]
  rw [integral_const_mul, ← caputoTimeDeriv_id hα1 ht, caputoTimeDeriv_eq_setIntegral]
  simp [deriv_id'']

private lemma witness_isCaputoAdmissible_const_mul_id {α T c : ℝ} (hα1 : α < 1) :
    IsCaputoAdmissible α T (fun s : ℝ ↦ c * s) := by
  have hadm := isCaputoAdmissible_id hα1 T
  refine ⟨continuousOn_const.mul hadm.continuousOn_Icc, ?_, ?_⟩
  · intro ε t _ _ _
    refine ⟨Real.nnabs c, fun s₁ _ s₂ _ ↦ ?_⟩
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.norm_eq_abs,
      ← mul_sub, abs_mul, ENNReal.ofReal_mul (abs_nonneg _), ← Real.coe_nnabs c,
      ENNReal.ofReal_coe_nnreal]
  · intro t ht
    rw [riemannLiouvilleIntegrable_iff]
    have hderiv : deriv (fun r : ℝ ↦ c * r) = fun _ ↦ c := funext (witness_deriv_const_mul_id c)
    rw [hderiv]
    have hi := hadm.riemannLiouvilleIntegrable ht
    rw [riemannLiouvilleIntegrable_iff] at hi
    change Integrable (fun s ↦ ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • c)
      (volume.restrict (Ioo 0 t))
    simpa [deriv_id'', smul_eq_mul] using hi.mul_const c

private lemma witness_gamma_le_two {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) : Real.Gamma x ≤ 2 := by
  rw [Real.Gamma_eq_integral (by linarith [hx.1])]
  have hint1 : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Ioi 0) := by
    simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num : (-1 : ℝ) < 0) 0
  have hint2 : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * s) (Ioi 0) := by
    have h := Real.GammaIntegral_convergent (s := 2) (by norm_num)
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using h
  have hle : ∫ s in Ioi (0 : ℝ), Real.exp (-s) * s ^ (x - 1) ≤
      ∫ s in Ioi (0 : ℝ), (Real.exp (-s) + Real.exp (-s) * s) := by
    apply setIntegral_mono_on (Real.GammaIntegral_convergent (by linarith [hx.1]))
      (hint1.add hint2) measurableSet_Ioi
    intro s hs
    have hs0 : 0 < s := hs
    have hr : s ^ (x - 1) ≤ 1 + s := by
      by_cases h1 : s ≤ 1
      · have : s ^ (x - 1) ≤ 1 := Real.rpow_le_one hs0.le h1 (by linarith [hx.1])
        linarith
      · have hgt : 1 < s := lt_of_not_ge h1
        have : s ^ (x - 1) ≤ s ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith [hx.2])
        rw [Real.rpow_one] at this
        linarith
    have hexp : 0 ≤ Real.exp (-s) := (Real.exp_pos (-s)).le
    have hmul : Real.exp (-s) * s ^ (x - 1) ≤ Real.exp (-s) * (1 + s) :=
      mul_le_mul_of_nonneg_left hr hexp
    dsimp only [Pi.add_apply]
    linarith
  have he1 : ∫ s in Ioi (0 : ℝ), Real.exp (-s) = 1 := by
    simpa using integral_exp_mul_Ioi (a := -1) (by norm_num : (-1 : ℝ) < 0) 0
  have he2 : ∫ s in Ioi (0 : ℝ), Real.exp (-s) * s = 1 := by
    have hG2 := Real.Gamma_eq_integral (s := 2) (by norm_num)
    rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
      Real.Gamma_one] at hG2
    simpa using hG2.symm
  rw [integral_add hint1 hint2, he1, he2] at hle
  linarith

private lemma witness_caputo_neg_id_add_react_le {α lam T t I : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : t ∈ Ioc 0 T) (hT : T ≤ 1 / 3)
    (hlam : lam ≤ 1 / 2) (hI : 0 ≤ I) :
    caputoTimeDeriv α (fun s ↦ -I * s) t + lam * t * I ≤ 0 := by
  rw [witness_caputo_const_mul_id hα1 ht.1]
  have hG_pos : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG_le : Real.Gamma (2 - α) ≤ 2 := witness_gamma_le_two ⟨by linarith, by linarith⟩
  have ht_rpow : t ≤ t ^ (1 - α) := by
    have : t ^ (1 : ℝ) ≤ t ^ (1 - α) :=
      Real.rpow_le_rpow_of_exponent_ge ht.1 (by linarith [ht.2, hT]) (by linarith)
    simpa using this
  have hfrac : (1 / 2 : ℝ) * t ≤ t ^ (1 - α) / Real.Gamma (2 - α) := by
    rw [le_div_iff₀ hG_pos]
    have hmul : (1 / 2 : ℝ) * t * Real.Gamma (2 - α) ≤ (1 / 2 : ℝ) * t * 2 :=
      mul_le_mul_of_nonneg_left hG_le (by linarith [ht.1])
    linarith
  have hneg : -I * (t ^ (1 - α) / Real.Gamma (2 - α)) ≤ -I * ((1 / 2 : ℝ) * t) :=
    mul_le_mul_of_nonpos_left hfrac (by linarith)
  have hlam_mul : lam * t * I ≤ (1 / 2 : ℝ) * t * I :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlam ht.1.le) hI
  linarith

private lemma witnessWeakU_memLp (t : ℝ) :
    MemLp (W1p.value (witnessWeakU t)) ⊤
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict witnessBall2D) := by
  have := isFiniteMeasure_witnessBall2D
  have h1 : MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ -t) ⊤
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict witnessBall2D) :=
    memLp_const (-t)
  exact h1.ae_eq (EventuallyEq.symm (witnessWeakU_value_ae t))

private lemma witnessWeakU_cont (t₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[Icc (0 : ℝ) (1 / 3)] t₀,
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict witnessBall2D,
        |W1p.value (witnessWeakU t) x - W1p.value (witnessWeakU t₀) x| ≤ ε := by
  have hnhds : Ioo (t₀ - ε) (t₀ + ε) ∈ 𝓝[Icc (0 : ℝ) (1 / 3)] t₀ :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hnhds] with t ht
  filter_upwards [witnessWeakU_value_ae t, witnessWeakU_value_ae t₀] with x hxt hxt₀
  rw [hxt, hxt₀, abs_le]
  constructor <;> linarith [ht.1, ht.2]

private lemma witnessWeakU_lip (s₁ s₂ : ℝ) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict witnessBall2D,
      |W1p.value (witnessWeakU s₁) x - W1p.value (witnessWeakU s₂) x| ≤ 1 * |s₁ - s₂| := by
  filter_upwards [witnessWeakU_value_ae s₁, witnessWeakU_value_ae s₂] with x hx1 hx2
  rw [hx1, hx2, one_mul, show -s₁ - -s₂ = -(s₁ - s₂) by ring, abs_neg]

/-- **Non-Vacuity Witness for Weak, Mixed, Periodic, and Variable-Order Weak Maximum
Principles**: on the open unit disk $B(0, 1) \subset \mathbb{R}^2$, the nonzero time-varying
function $u(t) = -t$ with $a = I_2$, nonzero drift $b = e_0$ ($C_{\mathcal{L}} = 1/4$), and
negative reaction $c = -1/4$ ($\lambda = 1/4$) jointly inhabits `weak_maximum_principle`,
`mixed_weak_maximum_principle` (with nontrivial `dirichletTraceSubmodule ≠ ⊤`, nonzero boundary
measure `mu_bdry`, and positive Robin weight `g = 1`), `periodic_weak_maximum_principle` (with
nontrivial `periodicTraceSubmodule ≠ ⊤`), and `variableOrder_multiterm_weak_maximum_principle`. -/
theorem weak_mixed_periodic_variableOrder_nonvacuous :
    ∃ (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
      (u : ℝ → W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) Omega 2),
      u (1 / 3) ≠ 0 ∧
      ∀ t ∈ Icc (0 : ℝ) (1 / 3),
        (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Omega,
          W1p.value (u t) x ≤ 0) ∧
        essSup (W1p.value (u t))
          ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Omega) ≤ 0 := by
  have := isFiniteMeasure_witnessBall2D
  let aM : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
  let bV : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ ↦ EuclideanSpace.single 0 1
  let cF : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ _ ↦ -1 / 4
  let B_D : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.ball (EuclideanSpace.single 0 (-1 / 2 : ℝ)) (1 / 4)
  let B_N : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.ball (EuclideanSpace.single 0 (1 / 2 : ℝ)) (1 / 4)
  have hBD_sub : B_D ⊆ witnessBall2D := fun x hx ↦ by
    have hnorm_c : ‖(EuclideanSpace.single 0 (-1 / 2 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 / 2 := by
      simp
    have hx' : dist x (EuclideanSpace.single 0 (-1 / 2 : ℝ)) < 1 / 4 := hx
    rw [dist_eq_norm] at hx'
    change dist x 0 < 1
    rw [dist_zero_right]
    calc ‖x‖ = ‖(x - EuclideanSpace.single 0 (-1 / 2 : ℝ)) +
          EuclideanSpace.single 0 (-1 / 2 : ℝ)‖ := by abel_nf
      _ ≤ ‖x - EuclideanSpace.single 0 (-1 / 2 : ℝ)‖ +
          ‖(EuclideanSpace.single 0 (-1 / 2 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ := norm_add_le _ _
      _ < 1 / 4 + 1 / 2 := by linarith
      _ < 1 := by norm_num
  have hBN_sub : B_N ⊆ witnessBall2D := fun x hx ↦ by
    have hnorm_c : ‖(EuclideanSpace.single 0 (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 / 2 := by
      simp
    have hx' : dist x (EuclideanSpace.single 0 (1 / 2 : ℝ)) < 1 / 4 := hx
    rw [dist_eq_norm] at hx'
    change dist x 0 < 1
    rw [dist_zero_right]
    calc ‖x‖ = ‖(x - EuclideanSpace.single 0 (1 / 2 : ℝ)) +
          EuclideanSpace.single 0 (1 / 2 : ℝ)‖ := by abel_nf
      _ ≤ ‖x - EuclideanSpace.single 0 (1 / 2 : ℝ)‖ +
          ‖(EuclideanSpace.single 0 (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ := norm_add_le _ _
      _ < 1 / 4 + 1 / 2 := by linarith
      _ < 1 := by norm_num
  let mu_dir : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict B_D
  let mu_bdry : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict B_N
  let tr : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) witnessBall2D 2 →
      EuclideanSpace ℝ (Fin 2) → ℝ := fun w x ↦ W1p.value w x
  have htr_dir_add : ∀ v₁ v₂, ∀ᵐ x ∂mu_dir, tr (v₁ + v₂) x = tr v₁ x + tr v₂ x :=
    fun v₁ v₂ ↦ ae_restrict_of_ae_restrict_of_subset hBD_sub (W1p.value_add_ae v₁ v₂)
  have htr_dir_smul : ∀ r v, ∀ᵐ x ∂mu_dir, tr (r • v) x = r * tr v x :=
    fun r v ↦ ae_restrict_of_ae_restrict_of_subset hBD_sub (W1p.value_smul_ae r v)
  have htr_dir_pos : ∀ {M' : ℝ} (hM' : 0 ≤ M') (w), ∀ᵐ x ∂mu_dir,
      tr (W1p.posPartAbove (by norm_num) hM' w) x = max (tr w x - M') 0 :=
    fun hM' w ↦ ae_restrict_of_ae_restrict_of_subset hBD_sub
      (W1p.value_posPartAbove_ae (by norm_num) hM' w)
  have htr_bdry_smul : ∀ r v, ∀ᵐ x ∂mu_bdry, tr (r • v) x = r * tr v x :=
    fun r v ↦ ae_restrict_of_ae_restrict_of_subset hBN_sub (W1p.value_smul_ae r v)
  have htr_bdry_pos : ∀ {M' : ℝ} (hM' : 0 ≤ M') (w), ∀ᵐ x ∂mu_bdry,
      tr (W1p.posPartAbove (by norm_num) hM' w) x = max (tr w x - M') 0 :=
    fun hM' w ↦ ae_restrict_of_ae_restrict_of_subset hBN_sub
      (W1p.value_posPartAbove_ae (by norm_num) hM' w)
  let V_D := dirichletTraceSubmodule mu_dir tr htr_dir_add htr_dir_smul
  have hVD_nontriv : V_D ≠ ⊤ := by
    intro htop
    have h1 : (W1p.const (1 : ℝ) : W1p volume witnessBall2D 2) ∈ V_D := by rw [htop]; trivial
    have htr1 : ∀ᵐ x ∂mu_dir, W1p.value (W1p.const (1 : ℝ) :
        W1p volume witnessBall2D 2) x = 0 := h1
    have hconst1 : ∀ᵐ x ∂mu_dir, W1p.value (W1p.const (1 : ℝ) :
        W1p volume witnessBall2D 2) x = 1 := by
      refine ae_restrict_of_ae_restrict_of_subset hBD_sub ?_
      rw [W1p.value_const]
      exact MeasureTheory.Lp.coeFn_const (p := (2 : ENNReal)) _ (1 : ℝ)
    have h01 : ∀ᵐ _ ∂mu_dir, (1 : ℝ) = 0 := by
      filter_upwards [hconst1, htr1] with x h1x h0x; linarith
    have hmu_pos : 0 < volume B_D := Metric.isOpen_ball.measure_pos volume
      ⟨EuclideanSpace.single 0 (-1 / 2 : ℝ), Metric.mem_ball_self (by norm_num)⟩
    have hnull := ae_iff.mp h01
    rw [show {x : EuclideanSpace ℝ (Fin 2) | ¬((1 : ℝ) = 0)} = univ from
      eq_univ_of_forall fun _ ↦ one_ne_zero, Measure.restrict_apply_univ] at hnull
    exact hmu_pos.ne' hnull
  have _hmixed := mixed_weak_maximum_principle
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) (Omega := witnessBall2D)
    mu_bdry V_D
    (fun hM' hw ↦ posPartAbove_mem_dirichletTraceSubmodule mu_dir tr htr_dir_add
      htr_dir_smul htr_dir_pos hw hM')
    (α := 1 / 2) (T := 1 / 3) (lam := 1 / 4) (C_L := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (a := aM) (b := bV) (c := cF) (g := fun _ _ ↦ 1)
    (fun _ _ ↦ witness_isEllipticDriftBounded)
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ by dsimp [cF]; norm_num)
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ zero_le_one)
    (u := witnessWeakU) (Bu := fun _ _ ↦ 0) (tr := tr)
    htr_bdry_smul htr_bdry_pos
    (fun _ _ _ _ ↦ by simp)
    (fun t _ χ _ ↦ by
      have hcongr : (fun x ↦ (1 : ℝ) * tr (witnessWeakU t) x * tr χ x) =ᵐ[mu_bdry]
          (fun x ↦ (-t) * W1p.value χ x) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hBN_sub
          (witnessWeakU_value_ae t)] with x hx
        dsimp [tr]
        rw [hx, one_mul]
      have hint_w : Integrable (fun x ↦ W1p.value χ x) mu_bdry :=
        ((Lp.memLp (W1p.value χ)).integrable (by norm_num)).mono_measure
          (Measure.restrict_mono hBN_sub le_rfl)
      exact (hint_w.const_mul (-t)).congr hcongr.symm)
    (by filter_upwards [witnessWeakU_value_ae 0] with x hx; rw [hx]; norm_num)
    (fun t ht ↦ by rw [witnessWeakU_posPart_zero ht.1]; exact V_D.zero_mem)
    (fun t _ ↦ witnessWeakU_memLp t)
    (fun t₀ _ _ hε ↦ witnessWeakU_cont t₀ hε)
    (fun _ _ _ _ _ ↦ ⟨1, zero_le_one, fun s₁ _ s₂ _ ↦ witnessWeakU_lip s₁ s₂⟩)
    (fun χ _ ↦ by
      rw [show spatialPairing witnessWeakU χ =
        fun s ↦ (-(∫ x in witnessBall2D, W1p.value χ x ∂volume)) * s from
          funext (witnessWeakU_spatialPairing χ)]
      exact witness_isCaputoAdmissible_const_mul_id (by norm_num))
    (fun t _ χ _ ↦ by
      have hcongr : (fun x ↦ cF x t * W1p.value (witnessWeakU t) x * W1p.value χ x)
          =ᵐ[volume.restrict witnessBall2D]
          (fun x ↦ ((-1 / 4 : ℝ) * (-t)) * W1p.value χ x) := by
        filter_upwards [witnessWeakU_value_ae t] with x hx
        dsimp [cF]
        rw [hx]
      exact (((Lp.memLp (W1p.value χ)).integrable (by norm_num)).const_mul _).congr
        hcongr.symm)
    (fun t ht χ _ hχ_nonneg ↦ by
      rw [witnessWeakU_pairing_zero,
        show (∫ x, (0 : ℝ) * tr χ x ∂mu_bdry) = 0 by simp, sub_zero, add_zero]
      have hI_nonneg : 0 ≤ ∫ x in witnessBall2D, W1p.value χ x ∂volume :=
        integral_nonneg_of_ae hχ_nonneg
      rw [show spatialPairing witnessWeakU χ =
        fun s ↦ (-(∫ x in witnessBall2D, W1p.value χ x ∂volume)) * s from
          funext (witnessWeakU_spatialPairing χ)]
      have hcap_react :
          caputoTimeDeriv (1 / 2)
              (fun s ↦ (-(∫ x in witnessBall2D, W1p.value χ x ∂volume)) * s) t +
            ∫ x in witnessBall2D, cF x t * W1p.value (witnessWeakU t) x *
              W1p.value χ x ∂volume ≤ 0 := by
        have hreact : (∫ x in witnessBall2D, cF x t * W1p.value (witnessWeakU t) x *
            W1p.value χ x ∂volume) =
            (1 / 4 : ℝ) * t * (∫ x in witnessBall2D, W1p.value χ x ∂volume) := by
          have hcongr : (fun x ↦ cF x t * W1p.value (witnessWeakU t) x * W1p.value χ x)
              =ᵐ[volume.restrict witnessBall2D]
              (fun x ↦ ((1 / 4 : ℝ) * t) * W1p.value χ x) := by
            filter_upwards [witnessWeakU_value_ae t] with x hx; dsimp [cF]; rw [hx]; ring
          rw [integral_congr_ae hcongr, integral_const_mul]
        rw [hreact]
        exact witness_caputo_neg_id_add_react_le (by norm_num) (by norm_num) ht le_rfl
          (by norm_num) hI_nonneg
      have hbdry_nonpos :
          ∫ x, ((0 : ℝ) + (1 : ℝ) * tr (witnessWeakU t) x) * tr χ x ∂mu_bdry ≤ 0 := by
        refine integral_nonpos_of_ae ?_
        have hχ_bdry : ∀ᵐ x ∂mu_bdry, 0 ≤ tr χ x :=
          ae_restrict_of_ae_restrict_of_subset hBN_sub hχ_nonneg
        have hu_bdry : ∀ᵐ x ∂mu_bdry, tr (witnessWeakU t) x = -t :=
          ae_restrict_of_ae_restrict_of_subset hBN_sub (witnessWeakU_value_ae t)
        filter_upwards [hχ_bdry, hu_bdry] with x hχx hux
        change ((0 : ℝ) + (1 : ℝ) * tr (witnessWeakU t) x) * tr χ x ≤ 0
        rw [zero_add, one_mul, hux]
        nlinarith [ht.1]
      linarith)
  have _hV_nontriv : V_D ≠ ⊤ := hVD_nontriv
  -- Periodic witness on `witnessBall2D` with reflection `x ↦ -x` on `B_D`
  let trL : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) witnessBall2D 2 →
      EuclideanSpace ℝ (Fin 2) → ℝ := fun w x ↦ W1p.value w x
  let trR : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) witnessBall2D 2 →
      EuclideanSpace ℝ (Fin 2) → ℝ := fun w x ↦ W1p.value w (-x)
  have hneg_pres : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x)
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict witnessBall2D)
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict witnessBall2D) := by
    have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x) volume volume :=
      Measure.measurePreserving_neg volume
    have hpre : (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x) ⁻¹' witnessBall2D = witnessBall2D := by
      ext x; simp [witnessBall2D]
    refine ⟨measurable_neg, ?_⟩
    conv_lhs => rw [← hpre]
    rw [← Measure.restrict_map measurable_neg witnessBall2D.isOpen.measurableSet, hmp.map_eq]
  have htrR_ae : ∀ {P : EuclideanSpace ℝ (Fin 2) → Prop},
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict witnessBall2D, P x) →
      ∀ᵐ x ∂mu_dir, P (-x) := fun hP ↦
    ae_restrict_of_ae_restrict_of_subset hBD_sub (hneg_pres.quasiMeasurePreserving.ae hP)
  have htrR_add : ∀ v₁ v₂, ∀ᵐ x ∂mu_dir, trR (v₁ + v₂) x = trR v₁ x + trR v₂ x :=
    fun v₁ v₂ ↦ htrR_ae (W1p.value_add_ae v₁ v₂)
  have htrR_smul : ∀ r v, ∀ᵐ x ∂mu_dir, trR (r • v) x = r * trR v x :=
    fun r v ↦ htrR_ae (W1p.value_smul_ae r v)
  have htrR_pos : ∀ {M' : ℝ} (hM' : 0 ≤ M') (w), ∀ᵐ x ∂mu_dir,
      trR (W1p.posPartAbove (by norm_num) hM' w) x = max (trR w x - M') 0 :=
    fun hM' w ↦ htrR_ae (W1p.value_posPartAbove_ae (by norm_num) hM' w)
  let V_per := periodicTraceSubmodule mu_dir trL trR htr_dir_add htrR_add htr_dir_smul htrR_smul
  have hVper_nontriv : V_per ≠ ⊤ := by
    intro htop
    let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    obtain ⟨v_lin, hv_lin, _⟩ :=
      W1p.exists_value_gradient_ae_eq_continuousLinearMap
        (mu := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) (Omega := witnessBall2D)
        (p := 2) Metric.isBounded_ball ℓ
    have hv_mem : v_lin ∈ V_per := by rw [htop]; trivial
    have hLR : ∀ᵐ x ∂mu_dir, W1p.value v_lin x = W1p.value v_lin (-x) := hv_mem
    have hL_val : ∀ᵐ x ∂mu_dir, W1p.value v_lin x = ℓ x :=
      ae_restrict_of_ae_restrict_of_subset hBD_sub hv_lin
    have hR_val : ∀ᵐ x ∂mu_dir, W1p.value v_lin (-x) = ℓ (-x) := htrR_ae hv_lin
    have hbad : ∀ᵐ x ∂mu_dir, ℓ x = ℓ (-x) := by
      filter_upwards [hLR, hL_val, hR_val] with x h1 h2 h3
      linarith
    have hne0 : ∀ x ∈ B_D, ℓ x ≠ ℓ (-x) := fun x hx heq ↦ by
      have hx' : dist x (EuclideanSpace.single (0 : Fin 2) (-1 / 2 : ℝ)) < 1 / 4 := hx
      rw [dist_eq_norm] at hx'
      have hcomp : |x 0 - (-1 / 2 : ℝ)| < 1 / 4 := by
        have hle : |x 0 - (-1 / 2 : ℝ)| ≤
            ‖x - EuclideanSpace.single (0 : Fin 2) (-1 / 2 : ℝ)‖ := by
          have hsq : |x 0 - (-1 / 2 : ℝ)| ^ 2 ≤
              ‖x - EuclideanSpace.single (0 : Fin 2) (-1 / 2 : ℝ)‖ ^ 2 := by
            calc |x 0 - (-1 / 2 : ℝ)| ^ 2
                ≤ |x 0 - (-1 / 2 : ℝ)| ^ 2 + |x 1| ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
              _ = ‖x - EuclideanSpace.single (0 : Fin 2) (-1 / 2 : ℝ)‖ ^ 2 := by
                  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
                  simp [Real.norm_eq_abs]
          exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
        linarith
      have hx0 : x 0 < -1 / 4 := by linarith [(abs_lt.mp hcomp).2]
      have heq0 : x 0 = -x 0 := by simpa [ℓ] using heq
      linarith
    have hnull : mu_dir B_D = 0 := by
      have hsub : B_D ⊆ {x | ¬ (ℓ x = ℓ (-x))} := fun x hx ↦ hne0 x hx
      exact measure_mono_null hsub (ae_iff.mp hbad)
    rw [Measure.restrict_apply_self] at hnull
    have hpos : 0 < volume B_D := Metric.isOpen_ball.measure_pos volume
      ⟨EuclideanSpace.single 0 (-1 / 2 : ℝ), Metric.mem_ball_self (by norm_num)⟩
    exact hpos.ne' hnull
  have _hper := periodic_weak_maximum_principle
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) (Omega := witnessBall2D)
    V_per
    (fun hM' hw ↦ posPartAbove_mem_periodicTraceSubmodule mu_dir trL trR htr_dir_add htrR_add
      htr_dir_smul htrR_smul htr_dir_pos htrR_pos hw hM')
    (α := 1 / 2) (T := 1 / 3) (lam := 1 / 4) (C_L := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (a := aM) (b := bV) (c := cF)
    (fun _ _ ↦ witness_isEllipticDriftBounded)
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ by dsimp [cF]; norm_num)
    (by filter_upwards [witnessWeakU_value_ae 0] with x hx; rw [hx]; norm_num)
    (fun t _ ↦ by
      change ∀ᵐ x ∂mu_dir, trL (witnessWeakU t) x = trR (witnessWeakU t) x
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hBD_sub (witnessWeakU_value_ae t),
        htrR_ae (witnessWeakU_value_ae t)] with x hL hR
      dsimp [trL, trR]
      rw [hL, hR])
    (fun t _ ↦ witnessWeakU_memLp t)
    (fun t₀ _ _ hε ↦ witnessWeakU_cont t₀ hε)
    (fun _ _ _ _ _ ↦ ⟨1, zero_le_one, fun s₁ _ s₂ _ ↦ witnessWeakU_lip s₁ s₂⟩)
    (fun χ _ ↦ by
      rw [show spatialPairing witnessWeakU χ =
        fun s ↦ (-(∫ x in witnessBall2D, W1p.value χ x ∂volume)) * s from
          funext (witnessWeakU_spatialPairing χ)]
      exact witness_isCaputoAdmissible_const_mul_id (by norm_num))
    (fun t _ χ _ ↦ by
      have hcongr : (fun x ↦ cF x t * W1p.value (witnessWeakU t) x * W1p.value χ x)
          =ᵐ[volume.restrict witnessBall2D]
          (fun x ↦ ((-1 / 4 : ℝ) * (-t)) * W1p.value χ x) := by
        filter_upwards [witnessWeakU_value_ae t] with x hx
        dsimp [cF]
        rw [hx]
      exact (((Lp.memLp (W1p.value χ)).integrable (by norm_num)).const_mul _).congr
        hcongr.symm)
    (fun t ht χ _ hχ_nonneg ↦ by
      rw [witnessWeakU_pairing_zero, add_zero]
      have hI_nonneg : 0 ≤ ∫ x in witnessBall2D, W1p.value χ x ∂volume :=
        integral_nonneg_of_ae hχ_nonneg
      rw [show spatialPairing witnessWeakU χ =
        fun s ↦ (-(∫ x in witnessBall2D, W1p.value χ x ∂volume)) * s from
          funext (witnessWeakU_spatialPairing χ)]
      have hreact : (∫ x in witnessBall2D, cF x t * W1p.value (witnessWeakU t) x *
          W1p.value χ x ∂volume) =
          (1 / 4 : ℝ) * t * (∫ x in witnessBall2D, W1p.value χ x ∂volume) := by
        have hcongr : (fun x ↦ cF x t * W1p.value (witnessWeakU t) x * W1p.value χ x)
            =ᵐ[volume.restrict witnessBall2D]
            (fun x ↦ ((1 / 4 : ℝ) * t) * W1p.value χ x) := by
          filter_upwards [witnessWeakU_value_ae t] with x hx; dsimp [cF]; rw [hx]; ring
        rw [integral_congr_ae hcongr, integral_const_mul]
      rw [hreact]
      exact witness_caputo_neg_id_add_react_le (by norm_num) (by norm_num) ht le_rfl
        (by norm_num) hI_nonneg)
  have _hVper_nontriv : V_per ≠ ⊤ := hVper_nontriv
  -- Variable-order multiterm weak witness
  let α : Fin 2 → ℝ → ℝ := ![fun t ↦ (1 + t) / 4, fun t ↦ (1 + t) / 3]
  let q : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun _ ↦ 1]
  refine ⟨witnessBall2D, witnessWeakU, witnessWeakU_ne_zero (by norm_num), ?_⟩
  exact variableOrder_multiterm_weak_maximum_principle
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) (Omega := witnessBall2D)
    (a := aM) (b := bV) (c := cF) (α := α) (q := q)
    (α_min := 1 / 4) (C_q := 2) (T := 1 / 3) (lam := 1 / 4) (C_L := 1 / 4)
    (by norm_num)
    (fun t ht i ↦ by fin_cases i <;> simp [α] <;> linarith [ht.1, ht.2])
    (fun t ht i ↦ by fin_cases i <;> simp [α] <;> linarith [ht.1, ht.2])
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ i ↦ by fin_cases i <;> simp [q])
    (fun _ _ ↦ by simp [q, Fin.sum_univ_two]; norm_num)
    (fun _ _ ↦ witness_isEllipticDriftBounded)
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ by dsimp [cF]; norm_num)
    (by filter_upwards [witnessWeakU_value_ae 0] with x hx; rw [hx]; norm_num)
    (fun t ht ↦ by
      rw [isWeakBoundaryNonpos_iff, witnessWeakU_posPart_zero ht.1]
      exact (w1p0Submodule _ _ _).zero_mem)
    (fun t _ ↦ witnessWeakU_memLp t)
    (fun t₀ _ _ hε ↦ witnessWeakU_cont t₀ hε)
    (fun _ _ _ _ _ ↦ ⟨1, zero_le_one, fun s₁ _ s₂ _ ↦ witnessWeakU_lip s₁ s₂⟩)
    (fun χ _ t ht i ↦ by
      rw [show spatialPairing witnessWeakU χ =
        fun s ↦ (-(∫ x in witnessBall2D, W1p.value χ x ∂volume)) * s from
          funext (witnessWeakU_spatialPairing χ)]
      have hα1 : α i t < 1 := by fin_cases i <;> simp [α] <;> linarith [ht.1, ht.2]
      exact witness_isCaputoAdmissible_const_mul_id hα1)
    (fun t _ χ _ ↦ by
      have hcongr : (fun x ↦ cF x t * W1p.value (witnessWeakU t) x * W1p.value χ x)
          =ᵐ[volume.restrict witnessBall2D]
          (fun x ↦ ((-1 / 4 : ℝ) * (-t)) * W1p.value χ x) := by
        filter_upwards [witnessWeakU_value_ae t] with x hx
        dsimp [cF]
        rw [hx]
      exact (((Lp.memLp (W1p.value χ)).integrable (by norm_num)).const_mul _).congr
        hcongr.symm)
    (fun t ht χ _ hχ_nonneg ↦ by
      rw [witnessWeakU_pairing_zero, add_zero]
      have hI_nonneg : 0 ≤ ∫ x in witnessBall2D, W1p.value χ x ∂volume :=
        integral_nonneg_of_ae hχ_nonneg
      rw [show spatialPairing witnessWeakU χ =
        fun s ↦ (-(∫ x in witnessBall2D, W1p.value χ x ∂volume)) * s from
          funext (witnessWeakU_spatialPairing χ)]
      have hterm : ∀ i : Fin 2,
          caputoTimeDeriv (α i t)
              (fun s ↦ (-(∫ x in witnessBall2D, W1p.value χ x ∂volume)) * s) t +
            (1 / 8 : ℝ) * t * (∫ x in witnessBall2D, W1p.value χ x ∂volume) ≤ 0 := fun i ↦
        witness_caputo_neg_id_add_react_le
          (by fin_cases i <;> simp [α] <;> linarith [ht.1, ht.2])
          (by fin_cases i <;> simp [α] <;> linarith [ht.1, ht.2])
          ht le_rfl (by norm_num) hI_nonneg
      have hreact : (∫ x in witnessBall2D, cF x t * W1p.value (witnessWeakU t) x *
          W1p.value χ x ∂volume) =
          (1 / 4 : ℝ) * t * (∫ x in witnessBall2D, W1p.value χ x ∂volume) := by
        have hcongr : (fun x ↦ cF x t * W1p.value (witnessWeakU t) x * W1p.value χ x)
            =ᵐ[volume.restrict witnessBall2D]
            (fun x ↦ ((1 / 4 : ℝ) * t) * W1p.value χ x) := by
          filter_upwards [witnessWeakU_value_ae t] with x hx; dsimp [cF]; rw [hx]; ring
        rw [integral_congr_ae hcongr, integral_const_mul]
      rw [variableOrderMultitermCaputo_def, Fin.sum_univ_two, hreact]
      simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      linarith [hterm 0, hterm 1])

/-- **Non-Vacuity Witness for Variable-Order Strong Maximum Principles (Drift-Caputo and
$\alpha_1(t) = 1$ First-Order Multiterm)**: on the open unit disk $B(0, 1) \subset \mathbb{R}^2$,
the nonzero function $u(x, t) = -t$ with $a = I_2$, nonzero drift $b = e_0$, and negative
reaction $c = -1/4$ ($\lambda = 1/4$) jointly satisfies all hypotheses of
`variableOrderDriftCaputo_strong_maximum_principle` and
`variableOrder_multiterm_strong_maximum_principle_with_first_order`. -/
theorem variableOrder_strong_firstOrder_nonvacuous :
    ∃ (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
      (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ),
      (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
      u 0 (1 / 3) < 0 ∧
      ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        ∀ t ∈ Icc (0 : ℝ) (1 / 3), u x t ≤ 0 := by
  let u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ t ↦ -t
  let aM : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
  let bV : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ ↦ EuclideanSpace.single 0 1
  let cF : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ _ ↦ -1 / 4
  have hL_zero : ∀ t, ∀ x, strongEllipticOp aM bV t (fun y ↦ u y t) x = 0 := fun t x ↦ by
    rw [strongEllipticOp_def]
    simp [u]
  have hu_cont : ContinuousOn (Function.uncurry u)
      (closure (witnessBall2D : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ Icc 0 (1 / 3)) :=
    (continuous_snd.neg).continuousOn
  have ha_diff : ∀ t ∈ Ioc (0 : ℝ) (1 / 3), ∀ x ∈ witnessBall2D, ∀ i j : Fin 2,
      DifferentiableAt ℝ (fun y ↦ aM y t i j) x :=
    fun _ _ _ _ _ _ ↦ differentiableAt_const _
  have ha_pos : ∀ t ∈ Ioc (0 : ℝ) (1 / 3), ∀ x ∈ witnessBall2D, ∀ ξ : EuclideanSpace ℝ (Fin 2),
      0 ≤ (aM x t).toQuadraticForm' ξ := fun _ _ _ _ ξ ↦ by
    simp only [aM, Matrix.toQuadraticForm'_apply, dotProduct, Matrix.one_mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (ξ.ofLp 0), sq_nonneg (ξ.ofLp 1)]
  have hu_c2 : ∀ t ∈ Ioc (0 : ℝ) (1 / 3), ∀ x ∈ witnessBall2D,
      ContDiffAt ℝ 2 (fun y ↦ u y t) x :=
    fun _ _ _ _ ↦ contDiffAt_const
  have hderiv_neg : ∀ t : ℝ, deriv (fun s : ℝ ↦ (-1 : ℝ) * s) t = -1 :=
    fun t ↦ witness_deriv_const_mul_id (-1) t
  have hcap_nonpos : ∀ (α : ℝ) (t : ℝ), 0 < α → α < 1 → t ∈ Ioc (0 : ℝ) (1 / 3) →
      caputoTimeDeriv α (fun s ↦ (-1 : ℝ) * s) t + (1 / 4 : ℝ) * t ≤ 0 := fun α t hα0 hα1 ht ↦ by
    simpa using witness_caputo_neg_id_add_react_le (lam := 1 / 4)
      hα0 hα1 ht le_rfl (by norm_num) zero_le_one
  have _hdrift := variableOrderDriftCaputo_strong_maximum_principle
    (Omega := witnessBall2D) Metric.isBounded_ball
    (α := fun t ↦ (1 + t) / 3) (q := fun _ ↦ 1) (T := 1 / 3) (lam := 1 / 4)
    (fun t ht ↦ by linarith [ht.1, ht.2]) (fun t ht ↦ by linarith [ht.1, ht.2])
    (fun _ _ ↦ zero_le_one) (by norm_num) (by norm_num)
    (a := aM) (b := bV) (c := cF)
    (fun _ _ _ _ ↦ by dsimp [cF]; norm_num) ha_diff ha_pos hu_cont
    (fun _ _ ↦ by simp [u]) (fun _ _ t ht ↦ by simp [u]; linarith [ht.1]) hu_c2
    (fun x _ t ht ↦ by
      have hu_eq : u x = fun s ↦ (-1 : ℝ) * s := by ext s; simp [u]
      rw [hu_eq]
      exact witness_isCaputoAdmissible_const_mul_id (by linarith [ht.1, ht.2]))
    (fun _ _ t _ ↦ differentiableAt_id.neg)
    (fun x _ t ht ↦ by
      have hu_eq : u x = fun s ↦ (-1 : ℝ) * s := by ext s; simp [u]
      rw [hL_zero, add_zero, variableOrderDriftCaputo_def, hu_eq, hderiv_neg, one_mul]
      have hcr : cF x t * ((-1 : ℝ) * t) = (1 / 4 : ℝ) * t := by dsimp [cF]; ring
      have hc0 := hcap_nonpos ((1 + t) / 3) t (by linarith [ht.1, ht.2])
        (by linarith [ht.1, ht.2]) ht
      linarith)
  refine ⟨witnessBall2D, u, ⟨0, Metric.mem_ball_self zero_lt_one⟩, by simp [u], ?_⟩
  let αm : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun t ↦ (1 + t) / 3]
  let qm : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun _ ↦ 1]
  exact variableOrder_multiterm_strong_maximum_principle_with_first_order
    (Omega := witnessBall2D) Metric.isBounded_ball
    (α := αm) (q := qm) (α_min := 1 / 3) (C_q := 2) (T := 1 / 3) (lam := 1 / 4)
    (by norm_num)
    (fun t ht i ↦ by fin_cases i <;> simp [αm] <;> linarith [ht.1, ht.2])
    (fun t ht i ↦ by fin_cases i <;> simp [αm]; linarith [ht.1, ht.2])
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ i ↦ by fin_cases i <;> simp [qm])
    (fun _ _ ↦ by simp [qm, Fin.sum_univ_two]; norm_num)
    (a := aM) (b := bV) (c := cF)
    (fun _ _ _ _ ↦ by dsimp [cF]; norm_num) ha_diff ha_pos hu_cont
    (fun _ _ ↦ by simp [u]) (fun _ _ t ht ↦ by simp [u]; linarith [ht.1]) hu_c2
    (fun x _ t ht i hlt ↦ by
      have hu_eq : u x = fun s ↦ (-1 : ℝ) * s := by ext s; simp [u]
      rw [hu_eq]
      exact witness_isCaputoAdmissible_const_mul_id hlt)
    (fun _ _ t _ ↦ differentiableAt_id.neg)
    (fun x _ t ht ↦ by
      have hu_eq : u x = fun s ↦ (-1 : ℝ) * s := by ext s; simp [u]
      rw [hL_zero, add_zero, variableOrderMultitermGeneralTimeDeriv_def, Fin.sum_univ_two, hu_eq]
      simp only [qm, αm, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
        singleOrFracTimeDeriv_one]
      rw [singleOrFracTimeDeriv_of_ne_one (by linarith [ht.1, ht.2]), hderiv_neg]
      have hcr : cF x t * ((-1 : ℝ) * t) = (1 / 4 : ℝ) * t := by dsimp [cF]; ring
      have hc0 := hcap_nonpos ((1 + t) / 3) t (by linarith [ht.1, ht.2])
        (by linarith [ht.1, ht.2]) ht
      linarith)

private lemma witness_strongEllipticOp_sin (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    strongEllipticOp (fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ _ ↦ 0) t
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ t * Real.sin (y 0)) x = t * Real.sin (x 0) := by
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hf1 : ∀ y : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ t * Real.sin (z 0)) y
        (EuclideanSpace.single 0 1) = t * Real.cos (y 0) := fun y ↦ by
    have hd := ((Real.hasDerivAt_sin (y 0)).const_mul t).comp_hasFDerivAt y p.hasFDerivAt
    have hfd := hd.fderiv
    change fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ t * Real.sin (z 0)) y = _ at hfd
    rw [hfd]; simp [p]
  have hf2 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ t * Real.cos (y 0)) x
      (EuclideanSpace.single 0 1) = -(t * Real.sin (x 0)) := by
    have hd := ((Real.hasDerivAt_cos (x 0)).const_mul t).comp_hasFDerivAt x p.hasFDerivAt
    have hfd := hd.fderiv
    change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ t * Real.cos (y 0)) x = _ at hfd
    rw [hfd]; simp [p, mul_neg]
  rw [strongEllipticOp_def]
  simp [hf1, hf2]

/-- **Section 4.3 Counterexample Without Uniform Lower Bound $\alpha_{\min} > 0$**
(`main.tex:791-793`): on $\Omega = (0, \pi) \subset \mathbb{R}$ and $[0, 1]$ with $q_1 \equiv 1$,
$a \equiv 1$, $b \equiv 0$, $c \equiv -5$ ($\lambda = 5$), $u(x, t) = t \sin x$ and
$\alpha_1(t) = \frac{1}{10(1 - \ln t)} \in (0, 1/10] \subset (0, 1)$ satisfy every hypothesis of
`variableOrder_multiterm_strong_maximum_principle` except `hα_min`/`hα_low` (since
$\inf_{t \in (0, 1]} \alpha_1(t) = 0$), yet $u(\pi/2, 1) = 1 > 0$. -/
theorem exists_counterexample_variableOrder_multiterm_no_lower_bound :
    ∃ (Omega : Opens (EuclideanSpace ℝ (Fin 1))) (α q : Fin 1 → ℝ → ℝ)
      (a : EuclideanSpace ℝ (Fin 1) → ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (b : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (c u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ),
      Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 1))) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ∀ i : Fin 1, 0 < α i t ∧ α i t < 1) ∧
      (∀ ε > 0, ∃ t ∈ Ioc (0 : ℝ) 1, α 0 t < ε) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ∀ i : Fin 1, 0 ≤ q i t) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, (1 : ℝ) ≤ ∑ i : Fin 1, q i t) ∧
      (∀ x ∈ Omega, ∀ t ∈ Ioc (0 : ℝ) 1, -(5 : ℝ) ≤ c x t) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Omega, ∀ i j : Fin 1,
        DifferentiableAt ℝ (fun y ↦ a y t i j) x) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Omega, ∀ ξ : EuclideanSpace ℝ (Fin 1),
        0 ≤ (a x t).toQuadraticForm' ξ) ∧
      ContinuousOn (Function.uncurry u)
        (closure (Omega : Set (EuclideanSpace ℝ (Fin 1))) ×ˢ Icc 0 1) ∧
      (∀ x ∈ Omega, u x 0 ≤ 0) ∧
      (∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin 1))), ∀ t ∈ Icc 0 1, u x t ≤ 0) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Omega, ContDiffAt ℝ 2 (fun y ↦ u y t) x) ∧
      (∀ x ∈ Omega, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ i : Fin 1, IsCaputoAdmissible (α i t) 1 (u x)) ∧
      (∀ x ∈ Omega, ∀ t ∈ Ioc (0 : ℝ) 1,
        variableOrderMultitermCaputo α q (u x) t + strongEllipticOp a b t (fun y ↦ u y t) x +
          c x t * u x t ≤ 0) ∧
      ∃ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin 1))), ∃ t ∈ Icc (0 : ℝ) 1, 0 < u x t := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (Real.pi / 2)
  let Omega : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball x₀ (Real.pi / 2), Metric.isOpen_ball⟩
  let α : Fin 1 → ℝ → ℝ := fun _ t ↦ 1 / (10 * (1 + |Real.log t|))
  let q : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
  let a : EuclideanSpace ℝ (Fin 1) → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
  let b : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let c : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun _ _ ↦ -5
  let u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x t ↦ t * Real.sin (x 0)
  have hdist_eq : ∀ x : EuclideanSpace ℝ (Fin 1), dist x x₀ = |x 0 - Real.pi / 2| := fun x ↦ by
    rw [dist_eq_norm, PiLp.norm_eq_of_L2]
    simp [x₀, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hα_bounds : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < α 0 t ∧ α 0 t ≤ 1 / 10 := fun t _ ↦
    ⟨one_div_pos.mpr (by positivity),
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [abs_nonneg (Real.log t)])⟩
  refine ⟨Omega, α, q, a, b, c, u, Metric.isBounded_ball,
    fun t ht _ ↦ ⟨(hα_bounds t ht).1, (hα_bounds t ht).2.trans_lt (by norm_num)⟩,
    fun ε hε ↦ ?_, fun _ _ _ ↦ zero_le_one, fun _ _ ↦ by simp [q], fun _ _ _ _ ↦ le_rfl,
    fun _ _ _ _ _ _ ↦ differentiableAt_const _,
    fun _ _ _ _ ξ ↦ by simp [a, Matrix.toQuadraticForm'_apply, dotProduct, mul_self_nonneg],
    (continuous_snd.mul (Real.continuous_sin.comp
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_fst))).continuousOn,
    fun _ _ ↦ by simp [u], fun x hx _ _ ↦ ?_,
    fun t _ _ _ ↦ (contDiff_const.mul (Real.contDiff_sin.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff)).contDiffAt,
    fun x _ t ht _ ↦ by
      rw [show u x = fun s ↦ Real.sin (x 0) * s by ext s; simp [u, mul_comm]]
      exact witness_isCaputoAdmissible_const_mul_id ((hα_bounds t ht).2.trans_lt (by norm_num)),
    fun x hx t ht ↦ ?_,
    ⟨x₀, subset_closure (Metric.mem_ball_self (by positivity)), 1, ⟨zero_le_one, le_rfl⟩,
      by simp [u, x₀]⟩⟩
  · refine ⟨Real.exp (-(1 / ε)),
      ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩, ?_⟩
    dsimp [α]; rw [Real.log_exp, abs_neg, abs_of_pos (one_div_pos.mpr hε)]
    simpa [one_div_one_div] using one_div_lt_one_div_of_lt (one_div_pos.mpr hε)
      (by linarith [one_div_pos.mpr hε] : 1 / ε < 10 * (1 + 1 / ε))
  · have hmem : dist x x₀ = Real.pi / 2 := Metric.frontier_ball_subset_sphere hx
    rw [hdist_eq, abs_eq (by positivity)] at hmem
    rcases hmem with h | h
    · simp [u, show x 0 = Real.pi by linarith]
    · simp [u, show x 0 = 0 by linarith]
  · have hx' : |x 0 - Real.pi / 2| < Real.pi / 2 := by simpa [Omega, hdist_eq] using hx
    have hsin : 0 < Real.sin (x 0) := Real.sin_pos_of_pos_of_lt_pi
      (by linarith [(abs_lt.mp hx').1]) (by linarith [(abs_lt.mp hx').2])
    have hα_pos := (hα_bounds t ht).1
    have hα_le := (hα_bounds t ht).2
    have hexp : (9 / 10 : ℝ) < Real.exp (-(1 / 10 : ℝ)) := by
      linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 10 : ℝ)) ≠ 0)]
    have hrpow : t ^ (-α 0 t) < 10 / 9 := by
      have harg : Real.log t * (-α 0 t) ≤ 1 / 10 := by
        have hlog : Real.log t ≤ 0 := Real.log_nonpos ht.1.le ht.2
        dsimp [α]
        rw [abs_of_nonpos hlog, mul_neg, mul_one_div, ← neg_div,
          div_le_iff₀ (by linarith)]
        nlinarith
      calc t ^ (-α 0 t) = Real.exp (Real.log t * (-α 0 t)) := Real.rpow_def_of_pos ht.1 _
        _ ≤ Real.exp (1 / 10) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (-(1 / 10 : ℝ)))⁻¹ := by rw [Real.exp_neg, inv_inv]
        _ < (9 / 10 : ℝ)⁻¹ := inv_strictAnti₀ (by positivity) hexp
        _ = 10 / 9 := by norm_num
    have hgam : (1 / 3 : ℝ) < Real.Gamma (2 - α 0 t) := by
      rw [Real.Gamma_eq_integral (by linarith)]
      have h1 : ∫ s in Ioi (1 : ℝ), Real.exp (-s) ≤
          ∫ s in Ioi (1 : ℝ), Real.exp (-s) * s ^ (2 - α 0 t - 1) :=
        setIntegral_mono_on (by simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 1)
          ((Real.GammaIntegral_convergent (by linarith)).mono_set (Ioi_subset_Ioi zero_le_one))
          measurableSet_Ioi fun s hs ↦ le_mul_of_one_le_right (Real.exp_pos _).le
            (Real.one_le_rpow (le_of_lt hs) (by linarith))
      have h2 : ∫ s in Ioi (1 : ℝ), Real.exp (-s) * s ^ (2 - α 0 t - 1) ≤
          ∫ s in Ioi (0 : ℝ), Real.exp (-s) * s ^ (2 - α 0 t - 1) :=
        setIntegral_mono_set (Real.GammaIntegral_convergent (by linarith))
          (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
            mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt hs) _))
          (Eventually.of_forall fun _ h ↦ Ioi_subset_Ioi zero_le_one h)
      have he : ∫ s in Ioi (1 : ℝ), Real.exp (-s) = Real.exp (-1) := by
        simpa using integral_exp_mul_Ioi (a := -1) (by norm_num : (-1 : ℝ) < 0) 1
      have h3 : (1 / 3 : ℝ) < Real.exp (-1) := by
        have hp := pow_lt_pow_left₀ hexp (by norm_num) (by norm_num : (10 : ℕ) ≠ 0)
        rw [← Real.exp_nat_mul] at hp
        norm_num at hp
        linarith
      linarith
    have hfrac : t ^ (-α 0 t) / Real.Gamma (2 - α 0 t) < 4 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have hcap : caputoTimeDeriv (α 0 t) (u x) t =
        u x t * (t ^ (-α 0 t) / Real.Gamma (2 - α 0 t)) := by
      rw [show u x = fun s ↦ Real.sin (x 0) * s by ext s; simp [u, mul_comm],
        witness_caputo_const_mul_id (by linarith) ht.1,
        show (1 - α 0 t : ℝ) = 1 + -α 0 t by ring, Real.rpow_add ht.1, Real.rpow_one]
      dsimp only [u]; ring
    rw [variableOrderMultitermCaputo_def, Fin.sum_univ_one]
    dsimp only [q, a, b, c, u]
    rw [one_mul, hcap, witness_strongEllipticOp_sin]
    have hu_pos : 0 < t * Real.sin (x 0) := mul_pos ht.1 hsin
    dsimp only [u]
    nlinarith

end Papers.arxiv_2202_10220
