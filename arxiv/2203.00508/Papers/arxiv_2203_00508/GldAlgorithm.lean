module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong Tian, Zhengchuan Chen, Min Wang,
   Yunjian Jia, Wanli Wen, "Reconfigurable Intelligent Surface-Aided Spectrum Sharing Coexisting
   with Multiple Primary Networks", arXiv:2203.00508 (v2), https://arxiv.org/abs/2203.00508.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_00508.AlternatingOptimization
public import Mathlib.Analysis.Convex.Intrinsic
public import PaperLib.Analysis.Complex.WirtingerGradient

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Gradient-Based Linearization with Domain (GLD) for P4

Formalizes Section III-B's perspective convexity, Fréchet and Wirtinger gradients,
majorization-minimization surrogates, relative-interior damping, and Algorithm 1 (GLD) from
Tian et al. (`arXiv:2203.00508v2`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Perspective convexity, P4 concavity, and relative interior of `p4Domain`**:
   `convexOn_normSq_div`, `concaveOn_p4Objective`, `convex_p4Domain`, empty ambient interior
   `p4Domain_ambient_interior_empty`, and nonempty intrinsic interior
   `nonempty_intrinsicInterior_p4Domain`.
2. **Fréchet/Wirtinger derivatives and GLD surrogates**: real Fréchet derivative `p4ObjFDeriv`
(`hasFDerivAt_p4Objective`),
   conjugate Wirtinger gradient `conjWirtingerGrad_p4Objective`, affine majorant
   `gldLinearizedObj` (`convexOn_gldLinearizedObj`, `gld_linearization_upper_bound`), erratum
   witness `gld_linearization_erratum_witness`, and extended-real domain-penalized surrogate
   `gldDomainObj` (`gldDomainObj_minimizer_iff`, `convex_epigraph_gldDomainObj`).
3. **Intrinsic-interior damping and Algorithm 1**: relative-interior segment
   preservation `gld_damped_mem_interior`, damped update `gldDampedUpdate`, single-step descent
   `gld_step_descent_and_interior`, iterative state machine `GldState`/`gldInit`/`gldStep`/`gldRun`,
   invariants `gldRun_intrinsicInterior` and `gldRun_monotone_descent`, Algorithm 1 erratum
   witness `gld_alg1_typos_erratum_witness`, and non-vacuity witness
   `exists_nondegenerate_ao_witness`.

## Main declarations

* `Papers.arxiv_2203_00508.convexOn_normSq_div`,
  `Papers.arxiv_2203_00508.concaveOn_p4Objective`, `Papers.arxiv_2203_00508.convex_p4Domain`,
  `Papers.arxiv_2203_00508.p4Domain_ambient_interior_empty`,
  `Papers.arxiv_2203_00508.nonempty_intrinsicInterior_p4Domain`
* `Papers.arxiv_2203_00508.p4ObjFDeriv`, `Papers.arxiv_2203_00508.hasFDerivAt_p4Objective`,
  `Papers.arxiv_2203_00508.conjWirtingerGrad_p4Objective`,
  `Papers.arxiv_2203_00508.gldLinearizedObj`,
  `Papers.arxiv_2203_00508.convexOn_gldLinearizedObj`,
  `Papers.arxiv_2203_00508.gld_linearization_upper_bound`,
  `Papers.arxiv_2203_00508.gld_linearization_erratum_witness`
* `Papers.arxiv_2203_00508.gldDomainObj`,
  `Papers.arxiv_2203_00508.gldDomainObj_minimizer_iff`,
  `Papers.arxiv_2203_00508.convexOn_gldLinearizedObj_p4Domain`,
  `Papers.arxiv_2203_00508.gldDomainObj_convex_combo_le`,
  `Papers.arxiv_2203_00508.convex_epigraph_gldDomainObj`
* `Papers.arxiv_2203_00508.gld_damped_mem_interior`,
  `Papers.arxiv_2203_00508.gldDampedUpdate`,
  `Papers.arxiv_2203_00508.gld_step_descent_and_interior`,
  `Papers.arxiv_2203_00508.GldState`, `Papers.arxiv_2203_00508.gldInit`,
  `Papers.arxiv_2203_00508.gldStep`, `Papers.arxiv_2203_00508.gldRun`,
  `Papers.arxiv_2203_00508.gldRun_intrinsicInterior`,
  `Papers.arxiv_2203_00508.gldRun_monotone_descent`,
  `Papers.arxiv_2203_00508.gld_alg1_typos_erratum_witness`,
  `Papers.arxiv_2203_00508.exists_nondegenerate_ao_witness`

## Source correspondence

* `RISSS_arx_tz.tex` lines 243–281: perspective convexity of `\|x\|^2 / t`, concavity of
  `q(\hat{\bm{\theta}}, t)`, convexity of `\mathcal{D}`, linearized majorant `\hat{q}`
  (, eq. 10), domain-penalized surrogate `\tilde{q}` (, eq. 11),
  gradient `\nabla q` (, eq. 12), and Algorithm 1 (,
  lines 266–281).

## Formalization Notes

* Equations  (10) and  (12) (`RISSS_arx_tz.tex` lines 246, 262)
  write `\hat{q}(\bm{\varpi}; \bm{\varpi}_k) = q(\bm{\varpi}_k) +`
  `\nabla q(\bm{\varpi}_k)^T(\bm{\varpi} - \bm{\varpi}_k)` with complex gradient block
  `-\hat{\bm{\theta}}^H(\hat{\mathbf{H}}_s\mathbf{v}_s\mathbf{v}_s^H\hat{\mathbf{H}}_s^H)/t`,
  omitting the factor `2` and real part `2 * Re(...)` of the real Fréchet derivative
  `p4ObjFDeriv`. Dropping `2 * Re(...)` violates majorization (`gld_linearization_erratum_witness`).
* Because `p4Domain` includes `\hat{\bm{\theta}}_{N+1} = 1`, its ambient topological interior in
  `\mathbb{C}^{N+1} \times \mathbb{R}` is always empty (`p4Domain_ambient_interior_empty`);
  interior preservation in Algorithm 1 (`RISSS_arx_tz.tex` lines 264, 273) holds in the relative
  interior `intrinsicInterior ℝ (p4Domain ...)`.
* Algorithm 1 (, `RISSS_arx_tz.tex` lines 270–276) writes
  `while \tau_k > \tau_{k-1}` (line 270) on a minimization loop (after `\tau_0 = q(\bm{\varpi}_0)`,
  `\tau_{-1} = -\infty` on line 269, and `\tau_k = \min_{\bm{\varpi}} \tilde{q}(\bm{\varpi};`
  `\bm{\varpi}_k)` on line 272) and
  `\bm{\varpi}_{k+1} \leftarrow \varepsilon \bar{\bm{\varpi}}_k + (1 - \varepsilon)\bm{\varpi}_k`
  (line 276) instead of
  `\varepsilon \bar{\bm{\varpi}}_{k+1} + (1 - \varepsilon)\bm{\varpi}_k`.
  On any step where the objective or linearized minimum decreases, `\tau_k > \tau_{k-1}` fails
  at `k = 1`, and damping with `\bar{\bm{\varpi}}_0 = \bm{\varpi}_0` stalls
  (`gld_alg1_typos_erratum_witness`).
-/

namespace Papers.arxiv_2203_00508

open scoped BigOperators Matrix ComplexOrder

public section

/-! ### 1. Perspective Convexity, P4 Concavity, and Relative Interior -/

/-- **Quadratic-over-linear perspective convexity**: on `{p : E × ℝ | 0 < p.2}`, the function
`(x, t) ↦ ‖x‖ ^ 2 / t` is jointly convex. -/
theorem convexOn_normSq_div {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ConvexOn ℝ {p : E × ℝ | 0 < p.2} (fun p ↦ ‖p.1‖ ^ 2 / p.2) := by
  have hpos_comb : ∀ {t₁ t₂ a b : ℝ}, 0 < t₁ → 0 < t₂ → 0 ≤ a → 0 ≤ b → a + b = 1 →
      0 < a * t₁ + b * t₂ := by
    intro t₁ t₂ a b ht₁ ht₂ ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab
      subst hab
      simpa using ht₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos ht₁) (mul_nonneg hb ht₂.le)
  refine ⟨fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ hpos_comb hp₁ hp₂ ha hb hab,
    fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  set x₁ : E := p₁.1
  set x₂ : E := p₂.1
  set t₁ : ℝ := p₁.2
  set t₂ : ℝ := p₂.2
  have ht₁ : 0 < t₁ := hp₁
  have ht₂ : 0 < t₂ := hp₂
  have ht_comb : 0 < a * t₁ + b * t₂ := hpos_comb ht₁ ht₂ ha hb hab
  have hid :
      (a * t₁ + b * t₂) * (a * (‖x₁‖ ^ 2 / t₁) + b * (‖x₂‖ ^ 2 / t₂)) -
          ‖a • x₁ + b • x₂‖ ^ 2 =
        (a * b / (t₁ * t₂)) * ‖t₂ • x₁ - t₁ • x₂‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, norm_smul, norm_smul,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, Real.norm_of_nonneg ht₁.le,
      Real.norm_of_nonneg ht₂.le]
    field_simp [ht₁.ne', ht₂.ne']
    ring
  have hrhs : 0 ≤ (a * b / (t₁ * t₂)) * ‖t₂ • x₁ - t₁ • x₂‖ ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg ha hb) (mul_pos ht₁ ht₂).le) (sq_nonneg _)
  have hnum : ‖a • x₁ + b • x₂‖ ^ 2 ≤
      (a * t₁ + b * t₂) * (a * (‖x₁‖ ^ 2 / t₁) + b * (‖x₂‖ ^ 2 / t₂)) := by
    linarith
  change ‖a • x₁ + b • x₂‖ ^ 2 / (a * t₁ + b * t₂) ≤
    a * (‖x₁‖ ^ 2 / t₁) + b * (‖x₂‖ ^ 2 / t₂)
  exact (div_le_iff₀ ht_comb).mpr (by simpa [mul_comm] using hnum)

/-- The objective `p4Objective` of P4 is jointly concave on `{p | 0 < p.2}`. -/
theorem concaveOn_p4Objective {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (v_s : EuclideanSpace ℂ (Fin M)) :
    ConcaveOn ℝ {p : EuclideanSpace ℂ (Fin (N + 1)) × ℝ | 0 < p.2} (p4Objective H_hat_s v_s) := by
  let L : EuclideanSpace ℂ (Fin (N + 1)) × ℝ →ₗ[ℝ] ℂ × ℝ :=
    { toFun := fun p ↦ (star p.1 ⬝ᵥ (H_hat_s *ᵥ v_s), p.2)
      map_add' := fun p₁ p₂ ↦ by
        ext1
        · simp only [Prod.fst_add, dotProduct, WithLp.ofLp_add, Pi.add_apply, Pi.star_apply,
            star_add, add_mul, Finset.sum_add_distrib]
        · rfl
      map_smul' := fun a p ↦ by
        ext1
        · simp only [Prod.smul_fst, dotProduct, WithLp.ofLp_smul, Pi.smul_apply, Pi.star_apply,
            Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal,
            RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        · rfl }
  have hcomp := (convexOn_normSq_div (E := ℂ).comp_linearMap L).neg
  have hset : (⇑L ⁻¹' {q : ℂ × ℝ | 0 < q.2}) =
      {p : EuclideanSpace ℂ (Fin (N + 1)) × ℝ | 0 < p.2} := rfl
  have hfun : (-(fun p ↦ ‖p.1‖ ^ 2 / p.2) ∘ ⇑L) = p4Objective H_hat_s v_s := by
    ext p
    simp [L]
  rwa [hset, hfun] at hcomp

/-- For any Hermitian positive semidefinite `\mathbf{\Phi}_{\mathrm{tot}}`, the P4 epigraph
domain `p4Domain` is convex. -/
theorem convex_p4Domain {J N M : ℕ}
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ)
    {Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hΦ : Φ_tot.PosSemidef)
    (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M)) :
    Convex ℝ (p4Domain H_hat_sj Φ_tot Γ_bar v_s) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [mem_p4Domain_iff] at hp₁ hp₂ ⊢
  refine ⟨convex_p0ThetaFeasibleSet H_hat_sj Γ_bar v_s hp₁.1 hp₂.1 ha hb hab, ?_, ?_⟩
  · change 0 < a * p₁.2 + b * p₂.2
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab
      subst hab
      simpa using hp₂.2.1
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hp₁.2.1) (mul_nonneg hb hp₂.2.1.le)
  · have hquad := (convexOn_hermitianQuadForm hΦ).2 (Set.mem_univ p₁.1) (Set.mem_univ p₂.1)
      ha hb hab
    simp only [smul_eq_mul] at hquad
    calc
      hermitianQuadForm Φ_tot (a • p₁.1 + b • p₂.1)
        ≤ a * hermitianQuadForm Φ_tot p₁.1 + b * hermitianQuadForm Φ_tot p₂.1 := hquad
      _ ≤ a * p₁.2 + b * p₂.2 := by
        gcongr
        · exact hp₁.2.2
        · exact hp₂.2.2

/-- Because `p4Domain` constrains `p.1 (Fin.last N) = 1`, its ambient topological interior in
`EuclideanSpace ℂ (Fin (N + 1)) × ℝ` is always empty; relative interior (`intrinsicInterior ℝ`)
is therefore the canonical interior notion for GLD. -/
theorem p4Domain_ambient_interior_empty {J N M : ℕ}
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M)) :
    interior (p4Domain H_hat_sj Φ_tot Γ_bar v_s) = ∅ := by
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hz
  obtain ⟨U, hU_sub, hU_open, hzU⟩ := mem_interior.mp hz
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU_open z hzU
  have hz_mem : z ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s := interior_subset hz
  have hz_last : z.1 (Fin.last N) = 1 := ((mem_p4Domain_iff _ _ _ _ _).mp hz_mem).1.2.2
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  let d : EuclideanSpace ℂ (Fin (N + 1)) :=
    WithLp.toLp 2 (Pi.single (Fin.last N) (δ : ℂ))
  let z' : EuclideanSpace ℂ (Fin (N + 1)) × ℝ := (z.1 + d, z.2)
  have hd_norm_sq : ‖d‖ ^ 2 = δ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ i : Fin (N + 1), ‖d i‖ ^ 2) = ‖d (Fin.last N)‖ ^ 2 := by
      refine Finset.sum_eq_single (Fin.last N) (fun i _ hi ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)
      simp [d, hi]
    rw [hsum]
    simp [d, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
  have hd_norm : ‖d‖ = δ := by
    nlinarith [norm_nonneg d, hδ_pos]
  have hdist : dist z' z < r := by
    rw [Prod.dist_eq]
    refine max_lt ?_ (by simp [z', hr_pos])
    have hsub : dist z'.1 z.1 = ‖d‖ := by
      simp [z', dist_eq_norm, add_sub_cancel_left]
    rw [hsub, hd_norm]
    exact half_lt_self hr_pos
  have hz'_mem : z' ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s := hU_sub (hr_ball hdist)
  have hz'_last : z'.1 (Fin.last N) = 1 := ((mem_p4Domain_iff _ _ _ _ _).mp hz'_mem).1.2.2
  have hz'_calc : z'.1 (Fin.last N) = 1 + (δ : ℂ) := by
    simp [z', d, hz_last]
  have hδ_zero : (δ : ℂ) = 0 := by
    linear_combination hz'_calc.symm.trans hz'_last
  exact hδ_pos.ne' (Complex.ofReal_eq_zero.mp hδ_zero)

/-- Whenever `p4Domain` is nonempty and `Φ_tot` is PSD, its intrinsic interior is nonempty. -/
theorem nonempty_intrinsicInterior_p4Domain {J N M : ℕ}
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ)
    {Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hΦ : Φ_tot.PosSemidef)
    (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (hne : (p4Domain H_hat_sj Φ_tot Γ_bar v_s).Nonempty) :
    (intrinsicInterior ℝ (p4Domain H_hat_sj Φ_tot Γ_bar v_s)).Nonempty :=
  hne.intrinsicInterior (convex_p4Domain H_hat_sj hΦ Γ_bar v_s)

/-! ### 2. Fréchet/Wirtinger Derivatives and GLD Majorization Surrogates -/

private theorem innerSL_restrictScalars_apply {N : ℕ}
    (u d : EuclideanSpace ℂ (Fin (N + 1))) :
    ((innerSL ℂ u).restrictScalars ℝ) d = star (star d ⬝ᵥ u) := by
  change inner ℂ u d = star (star d ⬝ᵥ u)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_sum,
    star_mul, star_star]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem dotProduct_smul_right {N : ℕ}
    (d : EuclideanSpace ℂ (Fin (N + 1))) (c : ℂ) (u : Fin (N + 1) → ℂ) :
    star d ⬝ᵥ (c • u) = c * (star d ⬝ᵥ u) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem star_mul_outer_dotProduct_re {N : ℕ}
    (u θ d : EuclideanSpace ℂ (Fin (N + 1))) :
    ((star θ ⬝ᵥ u) * star (star d ⬝ᵥ u)).re =
      (star θ ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ d)).re := by
  have h1 : star θ ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ d) =
      (star θ ⬝ᵥ u) * star (star d ⬝ᵥ u) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul, star_sum, star_mul, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h1]

/-- Real Fréchet derivative `Dq(\hat{\bm{\theta}}, t)` of `p4Objective`. -/
noncomputable def p4ObjFDeriv {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (z : EuclideanSpace ℂ (Fin (N + 1)) × ℝ) :
    (EuclideanSpace ℂ (Fin (N + 1)) × ℝ) →L[ℝ] ℝ :=
  (-(2 / z.2)) •
      ((Complex.reCLM.comp
        ((innerSL ℂ ((star (star z.1 ⬝ᵥ (H_hat_s *ᵥ v_s))) •
          WithLp.toLp 2 (H_hat_s *ᵥ v_s))).restrictScalars ℝ)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℂ (Fin (N + 1))) ℝ)) +
    (‖star z.1 ⬝ᵥ (H_hat_s *ᵥ v_s)‖ ^ 2 / z.2 ^ 2) •
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℂ (Fin (N + 1))) ℝ)

/-- Definitional unfolding of `p4ObjFDeriv`. -/
theorem p4ObjFDeriv_def {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (z : EuclideanSpace ℂ (Fin (N + 1)) × ℝ) :
    p4ObjFDeriv H_hat_s v_s z =
      (-(2 / z.2)) •
          ((Complex.reCLM.comp
            ((innerSL ℂ ((star (star z.1 ⬝ᵥ (H_hat_s *ᵥ v_s))) •
              WithLp.toLp 2 (H_hat_s *ᵥ v_s))).restrictScalars ℝ)).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℂ (Fin (N + 1))) ℝ)) +
        (‖star z.1 ⬝ᵥ (H_hat_s *ᵥ v_s)‖ ^ 2 / z.2 ^ 2) •
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℂ (Fin (N + 1))) ℝ) := by
  exact rfl

/-- Pointwise evaluation of `p4ObjFDeriv` matching :
`Dq(\hat{\bm{\theta}}, t)[\mathbf{d}, s] =
-2 \mathrm{Re}(\hat{\bm{\theta}}^H (\hat{\mathbf{H}}_s \mathbf{v}_s \mathbf{v}_s^H
\hat{\mathbf{H}}_s^H) \mathbf{d}) / t +
(\|\hat{\bm{\theta}}^H \hat{\mathbf{H}}_s \mathbf{v}_s\|^2 / t^2) s`. -/
@[simp]
theorem p4ObjFDeriv_apply {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (z d : EuclideanSpace ℂ (Fin (N + 1)) × ℝ) :
    p4ObjFDeriv H_hat_s v_s z d =
      -(2 * (star z.1 ⬝ᵥ (Matrix.vecMulVec (H_hat_s *ᵥ v_s)
        (star (H_hat_s *ᵥ v_s)) *ᵥ d.1)).re / z.2) +
        (‖star z.1 ⬝ᵥ (H_hat_s *ᵥ v_s)‖ ^ 2 / z.2 ^ 2) * d.2 := by
  rw [p4ObjFDeriv_def]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    Complex.reCLM_apply, innerSL_restrictScalars_apply, smul_eq_mul]
  change -(2 / z.2) *
      (star (star d.1 ⬝ᵥ ((star (star z.1 ⬝ᵥ (H_hat_s *ᵥ v_s))) • (H_hat_s *ᵥ v_s)))).re +
      (‖star z.1 ⬝ᵥ (H_hat_s *ᵥ v_s)‖ ^ 2 / z.2 ^ 2) * d.2 = _
  rw [dotProduct_smul_right, star_mul, star_star,
    ← star_mul_outer_dotProduct_re (WithLp.toLp 2 (H_hat_s *ᵥ v_s)) z.1 d.1]
  ring_nf

private theorem hasFDerivAt_normSq_channel {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (θ₀ : EuclideanSpace ℂ (Fin (N + 1))) :
    HasFDerivAt (fun θ : EuclideanSpace ℂ (Fin (N + 1)) ↦
        ‖star θ ⬝ᵥ (H_hat_s *ᵥ v_s)‖ ^ 2)
      ((2 : ℝ) • (Complex.reCLM.comp
        ((innerSL ℂ ((star (star θ₀ ⬝ᵥ (H_hat_s *ᵥ v_s))) •
          WithLp.toLp 2 (H_hat_s *ᵥ v_s))).restrictScalars ℝ))) θ₀ := by
  let u_vec : EuclideanSpace ℂ (Fin (N + 1)) := WithLp.toLp 2 (H_hat_s *ᵥ v_s)
  let L_conj : EuclideanSpace ℂ (Fin (N + 1)) →L[ℝ] ℂ :=
    (innerSL ℂ u_vec).restrictScalars ℝ
  let L : EuclideanSpace ℂ (Fin (N + 1)) →L[ℝ] ℂ :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp L_conj
  have hL_conj_eq : ∀ θ, L_conj θ = star (star θ ⬝ᵥ (H_hat_s *ᵥ v_s)) := fun θ ↦
    innerSL_restrictScalars_apply u_vec θ
  have hL_eq : ∀ θ, L θ = star θ ⬝ᵥ (H_hat_s *ᵥ v_s) := by
    intro θ
    change starRingEnd ℂ (L_conj θ) = star θ ⬝ᵥ (H_hat_s *ᵥ v_s)
    rw [hL_conj_eq, ← RCLike.star_def, star_star]
  have hprod : HasFDerivAt (fun θ ↦ L θ * L_conj θ)
      (L θ₀ • L_conj + L_conj θ₀ • L) θ₀ :=
    L.hasFDerivAt.mul L_conj.hasFDerivAt
  have hre : HasFDerivAt (fun θ : EuclideanSpace ℂ (Fin (N + 1)) ↦ Complex.reCLM (L θ * L_conj θ))
      (Complex.reCLM.comp (L θ₀ • L_conj + L_conj θ₀ • L)) θ₀ :=
    Complex.reCLM.hasFDerivAt.comp θ₀ hprod
  have hfun : (fun θ : EuclideanSpace ℂ (Fin (N + 1)) ↦ Complex.reCLM (L θ * L_conj θ)) =
      fun θ : EuclideanSpace ℂ (Fin (N + 1)) ↦ ‖star θ ⬝ᵥ (H_hat_s *ᵥ v_s)‖ ^ 2 := by
    ext θ
    simp only [Complex.reCLM_apply, hL_eq, hL_conj_eq, RCLike.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hfun] at hre
  refine hre.congr_fderiv ?_
  ext d
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, add_apply,
    smul_apply, Complex.reCLM_apply, innerSL_restrictScalars_apply,
    smul_eq_mul, map_add, two_mul]
  change (L θ₀ * L_conj d).re + (L_conj θ₀ * L d).re =
    (star (star d ⬝ᵥ ((star (star θ₀ ⬝ᵥ (H_hat_s *ᵥ v_s))) • (H_hat_s *ᵥ v_s)))).re +
      (star (star d ⬝ᵥ ((star (star θ₀ ⬝ᵥ (H_hat_s *ᵥ v_s))) • (H_hat_s *ᵥ v_s)))).re
  simp only [dotProduct_smul_right, star_mul, star_star, hL_eq, hL_conj_eq]
  have hconj_re : (star (star θ₀ ⬝ᵥ (H_hat_s *ᵥ v_s)) * (star d ⬝ᵥ (H_hat_s *ᵥ v_s))).re =
      ((star θ₀ ⬝ᵥ (H_hat_s *ᵥ v_s)) * star (star d ⬝ᵥ (H_hat_s *ᵥ v_s))).re := by
    rw [← Complex.conj_re]
    simp
  rw [hconj_re, mul_comm (star θ₀ ⬝ᵥ (H_hat_s *ᵥ v_s))]

/-- Exact real Fréchet differentiability of `p4Objective` at any `z = (\hat{\bm{\theta}}, t)` with
`t \neq 0`. -/
theorem hasFDerivAt_p4Objective {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (z : EuclideanSpace ℂ (Fin (N + 1)) × ℝ) (hz : z.2 ≠ 0) :
    HasFDerivAt (p4Objective H_hat_s v_s) (p4ObjFDeriv H_hat_s v_s z) z := by
  have hnum :
      HasFDerivAt (fun p : EuclideanSpace ℂ (Fin (N + 1)) × ℝ ↦
          ‖star p.1 ⬝ᵥ (H_hat_s *ᵥ v_s)‖ ^ 2)
        (((2 : ℝ) • (Complex.reCLM.comp
          ((innerSL ℂ ((star (star z.1 ⬝ᵥ (H_hat_s *ᵥ v_s))) •
            WithLp.toLp 2 (H_hat_s *ᵥ v_s))).restrictScalars ℝ))).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℂ (Fin (N + 1))) ℝ)) z :=
    HasFDerivAt.comp z (hasFDerivAt_normSq_channel H_hat_s v_s z.1)
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℂ (Fin (N + 1))) ℝ).hasFDerivAt
  have hden :
      HasFDerivAt (fun p : EuclideanSpace ℂ (Fin (N + 1)) × ℝ ↦ p.2)
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℂ (Fin (N + 1))) ℝ) z :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℂ (Fin (N + 1))) ℝ).hasFDerivAt
  have hinv :
      HasFDerivAt (fun p : EuclideanSpace ℂ (Fin (N + 1)) × ℝ ↦ (p.2)⁻¹)
        ((-(z.2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℂ (Fin (N + 1))) ℝ) z :=
    (hasDerivAt_inv hz).comp_hasFDerivAt z hden
  have hprod := (HasFDerivAt.fun_mul hnum hinv).neg
  have hfun :
      (fun p : EuclideanSpace ℂ (Fin (N + 1)) × ℝ ↦
        -(‖star p.1 ⬝ᵥ (H_hat_s *ᵥ v_s)‖ ^ 2 * (p.2)⁻¹)) = p4Objective H_hat_s v_s := by
    ext p
    simp [div_eq_mul_inv]
  rw [← hfun]
  refine hprod.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun d ↦ ?_
  simp only [p4ObjFDeriv_apply, neg_apply, add_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply,
    Complex.reCLM_apply, innerSL_restrictScalars_apply, smul_eq_mul]
  change -(‖star z.1 ⬝ᵥ (H_hat_s *ᵥ v_s)‖ ^ 2 * (-(z.2 ^ 2)⁻¹ * d.2) +
      (z.2)⁻¹ * (2 * (star (star d.1 ⬝ᵥ ((star (star z.1 ⬝ᵥ (H_hat_s *ᵥ v_s))) •
        (H_hat_s *ᵥ v_s)))).re)) = _
  rw [dotProduct_smul_right, star_mul, star_star,
    ← star_mul_outer_dotProduct_re (WithLp.toLp 2 (H_hat_s *ᵥ v_s)) z.1 d.1]
  field_simp [hz]
  ring

/-- Conjugate Wirtinger gradient `\nabla_{\hat{\bm{\theta}}^*} q(\hat{\bm{\theta}}, t)` of
`p4Objective` with respect to `\hat{\bm{\theta}}`, matching :
`\nabla_{\hat{\bm{\theta}}^*} q(\hat{\bm{\theta}}, t) =
-(\hat{\mathbf{H}}_s \mathbf{v}_s \mathbf{v}_s^H \hat{\mathbf{H}}_s^H) \hat{\bm{\theta}} / t`. -/
theorem conjWirtingerGrad_p4Objective {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (θ_hat : EuclideanSpace ℂ (Fin (N + 1))) (t : ℝ) :
    Complex.conjWirtingerGrad
        (fun θ : Fin (N + 1) → ℂ ↦ (p4Objective H_hat_s v_s (WithLp.toLp 2 θ, t) : ℂ))
        θ_hat.ofLp =
      (-(1 / (t : ℂ))) •
        (Matrix.vecMulVec (H_hat_s *ᵥ v_s) (star (H_hat_s *ᵥ v_s)) *ᵥ θ_hat.ofLp) := by
  let u : Fin (N + 1) → ℂ := H_hat_s *ᵥ v_s
  let M_sig : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    Matrix.vecMulVec u (star u)
  have hM_herm : M_sig.IsHermitian := by
    ext i j
    simp [M_sig, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hfun :
      (fun θ : Fin (N + 1) → ℂ ↦ (p4Objective H_hat_s v_s (WithLp.toLp 2 θ, t) : ℂ)) =
        (-(1 / (t : ℂ))) • (fun θ : Fin (N + 1) → ℂ ↦ ((star θ ⬝ᵥ M_sig *ᵥ θ).re : ℂ)) := by
    ext θ
    have hquad : (star θ ⬝ᵥ M_sig *ᵥ θ).re =
        ‖star (WithLp.toLp 2 θ) ⬝ᵥ u‖ ^ 2 := by
      have h1 : star θ ⬝ᵥ M_sig *ᵥ θ =
          (star (WithLp.toLp 2 θ) ⬝ᵥ u) *
            star (star (WithLp.toLp 2 θ) ⬝ᵥ u) := by
        simp only [M_sig, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
          Finset.mul_sum, Finset.sum_mul, star_sum, star_mul, star_star]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [h1, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp only [p4Objective_apply, Pi.smul_apply, smul_eq_mul, hquad, Complex.ofReal_neg,
      Complex.ofReal_div]
    ring
  rw [hfun, Complex.conjWirtingerGrad_const_smul (ι := Fin (N + 1)),
    Complex.conjWirtingerGrad_ofReal_re_dotProduct_mulVec (ι := Fin (N + 1)) hM_herm]

/-- First-order affine majorant
`\hat{q}(\bm{\varpi}; \mathbf{z}) = q(\mathbf{z}) + Dq(\mathbf{z})[\bm{\varpi} - \mathbf{z}]`
of `p4Objective` at `\mathbf{z}`. -/
noncomputable def gldLinearizedObj {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (z p : EuclideanSpace ℂ (Fin (N + 1)) × ℝ) : ℝ :=
  p4Objective H_hat_s v_s z + p4ObjFDeriv H_hat_s v_s z (p - z)

/-- Definitional unfolding of `gldLinearizedObj`. -/
theorem gldLinearizedObj_def {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (z p : EuclideanSpace ℂ (Fin (N + 1)) × ℝ) :
    gldLinearizedObj H_hat_s v_s z p =
      p4Objective H_hat_s v_s z + p4ObjFDeriv H_hat_s v_s z (p - z) := by
  exact rfl

/-- Pointwise evaluation of `gldLinearizedObj`. -/
@[simp]
theorem gldLinearizedObj_apply {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (z p : EuclideanSpace ℂ (Fin (N + 1)) × ℝ) :
    gldLinearizedObj H_hat_s v_s z p =
      p4Objective H_hat_s v_s z + p4ObjFDeriv H_hat_s v_s z (p - z) := by
  exact rfl

private theorem gldLinearizedObj_affine {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (z p₁ p₂ : EuclideanSpace ℂ (Fin (N + 1)) × ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    gldLinearizedObj H_hat_s v_s z (a • p₁ + b • p₂) =
      a * gldLinearizedObj H_hat_s v_s z p₁ + b * gldLinearizedObj H_hat_s v_s z p₂ := by
  have hdiff : (a • p₁ + b • p₂) - z = a • (p₁ - z) + b • (p₂ - z) := by
    calc
      (a • p₁ + b • p₂) - z = (a • p₁ + b • p₂) - (a + b) • z := by rw [hab, one_smul]
      _ = a • (p₁ - z) + b • (p₂ - z) := by
        rw [add_smul, smul_sub, smul_sub]
        abel
  simp only [gldLinearizedObj_def, hdiff, map_add, map_smul, smul_eq_mul]
  linear_combination -p4Objective H_hat_s v_s z * hab

/-- The linearized surrogate `gldLinearizedObj` is affine, hence convex on
`Set.univ`. -/
theorem convexOn_gldLinearizedObj {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (z : EuclideanSpace ℂ (Fin (N + 1)) × ℝ) :
    ConvexOn ℝ Set.univ (gldLinearizedObj H_hat_s v_s z) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul]
  exact (gldLinearizedObj_affine H_hat_s v_s z p₁ p₂ hab).le

/-- **Majorization property of GLD linearization**: for all `p, z` with
`0 < p.2` and `0 < z.2`, `p4Objective H_hat_s v_s p ≤ gldLinearizedObj H_hat_s v_s z p`. -/
theorem gld_linearization_upper_bound {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (v_s : EuclideanSpace ℂ (Fin M))
    {z p : EuclideanSpace ℂ (Fin (N + 1)) × ℝ}
    (hz : 0 < z.2) (hp : 0 < p.2) :
    p4Objective H_hat_s v_s p ≤ gldLinearizedObj H_hat_s v_s z p := by
  set u : EuclideanSpace ℂ (Fin (N + 1)) := WithLp.toLp 2 (H_hat_s *ᵥ v_s)
  set w₀ : ℂ := star z.1 ⬝ᵥ u
  set w₁ : ℂ := star p.1 ⬝ᵥ u
  set t₀ : ℝ := z.2
  set t₁ : ℝ := p.2
  have hdiff_inner : star (p - z).1 ⬝ᵥ u = w₁ - w₀ := by
    simp only [w₁, w₀, u, Prod.fst_sub, dotProduct, WithLp.ofLp_sub, Pi.sub_apply, Pi.star_apply,
      star_sub]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have houter : (star z.1 ⬝ᵥ (Matrix.vecMulVec (H_hat_s *ᵥ v_s)
      (star (H_hat_s *ᵥ v_s)) *ᵥ (p - z).1)).re =
      (w₀ * star (w₁ - w₀)).re := by
    rw [← star_mul_outer_dotProduct_re u z.1 (p - z).1, hdiff_inner]
  have hcross : (w₀ * star (w₁ - w₀)).re = (w₀ * star w₁).re - ‖w₀‖ ^ 2 := by
    rw [star_sub, mul_sub, Complex.sub_re, RCLike.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hnorm_diff : ‖(t₀ : ℂ) * w₁ - (t₁ : ℂ) * w₀‖ ^ 2 =
      t₀ ^ 2 * ‖w₁‖ ^ 2 - 2 * t₀ * t₁ * (w₀ * star w₁).re + t₁ ^ 2 * ‖w₀‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, sub_eq_add_neg, Complex.normSq_add, Complex.normSq_neg,
      Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    have hre_term : ((t₀ : ℂ) * w₁ * starRingEnd ℂ (-((t₁ : ℂ) * w₀))).re =
        -(t₀ * t₁ * (w₀ * star w₁).re) := by
      rw [map_neg, map_mul, Complex.conj_ofReal, ← RCLike.star_def]
      have hcomm : (t₀ : ℂ) * w₁ * -((t₁ : ℂ) * star w₀) =
          -(((t₀ * t₁ : ℝ) : ℂ) * (w₁ * star w₀)) := by
        push_cast
        ring
      have hconj_w : (w₁ * star w₀).re = (w₀ * star w₁).re := by
        rw [← Complex.conj_re]
        simp [mul_comm]
      rw [hcomm, Complex.neg_re, Complex.re_ofReal_mul, hconj_w]
    rw [hre_term]
    ring
  have hgap : gldLinearizedObj H_hat_s v_s z p - p4Objective H_hat_s v_s p =
      ‖(t₀ : ℂ) * w₁ - (t₁ : ℂ) * w₀‖ ^ 2 / (t₀ ^ 2 * t₁) := by
    simp only [gldLinearizedObj_apply, p4Objective_apply, p4ObjFDeriv_apply, Prod.snd_sub]
    change -(‖w₀‖ ^ 2 / t₀) +
        (-(2 * (star z.1 ⬝ᵥ (Matrix.vecMulVec (H_hat_s *ᵥ v_s)
          (star (H_hat_s *ᵥ v_s)) *ᵥ (p - z).1)).re / t₀) +
          (‖w₀‖ ^ 2 / t₀ ^ 2) * (t₁ - t₀)) -
        -(‖w₁‖ ^ 2 / t₁) =
      ‖(t₀ : ℂ) * w₁ - (t₁ : ℂ) * w₀‖ ^ 2 / (t₀ ^ 2 * t₁)
    rw [houter, hcross, hnorm_diff]
    field_simp [hz.ne', hp.ne']
    ring
  have hnonneg : 0 ≤ ‖(t₀ : ℂ) * w₁ - (t₁ : ℂ) * w₀‖ ^ 2 / (t₀ ^ 2 * t₁) :=
    div_nonneg (sq_nonneg _) (mul_pos (sq_pos_of_pos hz) hp).le
  linarith

/-- Counterexample witness showing why omitting the `2 * Re(...)` factor in the linearization
`\hat{q}` and gradient `\nabla q` violates majorization:
on a feasible `N = 1, M = 1, J = 1` instance with `Φ_tot.PosDef` and `v_s ≠ 0`, the literal
formula without factor `2` evaluates to `-1 / 4 < -1 / 8 = p4Objective H_hat_s v_s p`, whereas
`gldLinearizedObj` evaluates to `0 ≥ -1 / 8`. -/
theorem gld_linearization_erratum_witness :
    ∃ (H_hat_s : Matrix (Fin 2) (Fin 1) ℂ)
      (H_hat_sj : Fin 1 → Matrix (Fin 2) (Fin 1) ℂ)
      (Φ_tot : Matrix (Fin 2) (Fin 2) ℂ)
      (Γ_bar : Fin 1 → ℝ)
      (v_s : EuclideanSpace ℂ (Fin 1))
      (z p : EuclideanSpace ℂ (Fin 2) × ℝ),
      Φ_tot.PosDef ∧
      v_s ≠ 0 ∧
      z ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s ∧
      p ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s ∧
      let u := H_hat_s *ᵥ v_s
      let literalApprox :=
        p4Objective H_hat_s v_s z +
          (-(star z.1 ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ (p.1 - z.1))).re / z.2 +
            (‖star z.1 ⬝ᵥ u‖ ^ 2 / z.2 ^ 2) * (p.2 - z.2))
      literalApprox < p4Objective H_hat_s v_s p ∧
      p4Objective H_hat_s v_s p ≤ gldLinearizedObj H_hat_s v_s z p := by
  let H_hat_s : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
  let H_hat_sj : Fin 1 → Matrix (Fin 2) (Fin 1) ℂ := fun _ ↦ 0
  let Φ_tot : Matrix (Fin 2) (Fin 2) ℂ := 1
  let Γ_bar : Fin 1 → ℝ := fun _ ↦ 1
  let v_s : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
  let z : EuclideanSpace ℂ (Fin 2) × ℝ := (WithLp.toLp 2 ![1, 1], 2)
  let p : EuclideanSpace ℂ (Fin 2) × ℝ := (WithLp.toLp 2 ![1 / 2, 1], 2)
  have hv_ne : v_s ≠ 0 := fun h ↦ by
    simpa [v_s] using congrFun (congrArg WithLp.ofLp h) 0
  have hz_mem : z ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s := by
    rw [mem_p4Domain_iff]
    refine ⟨⟨fun _ ↦ by simp [H_hat_sj, Γ_bar, dotProduct],
      fun n ↦ by fin_cases n; simp [z], rfl⟩, by norm_num, ?_⟩
    simp [hermitianQuadForm_def, Φ_tot, z, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
  have hp_mem : p ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s := by
    rw [mem_p4Domain_iff]
    refine ⟨⟨fun _ ↦ by simp [H_hat_sj, Γ_bar, dotProduct],
      fun n ↦ by fin_cases n; norm_num [p], rfl⟩, by norm_num, ?_⟩
    simp [hermitianQuadForm_def, Φ_tot, p, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
  refine ⟨H_hat_s, H_hat_sj, Φ_tot, Γ_bar, v_s, z, p, Matrix.PosDef.one, hv_ne,
    hz_mem, hp_mem, ?_, gld_linearization_upper_bound H_hat_s v_s (by norm_num) (by norm_num)⟩
  dsimp only
  have hqz : p4Objective H_hat_s v_s z = -(1 / 2 : ℝ) := by
    simp [p4Objective_apply, H_hat_s, v_s, z, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hqp : p4Objective H_hat_s v_s p = -(1 / 8 : ℝ) := by
    simp [p4Objective_apply, H_hat_s, v_s, p, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
  have hgrad : (star z.1 ⬝ᵥ (Matrix.vecMulVec (H_hat_s *ᵥ v_s)
      (star (H_hat_s *ᵥ v_s)) *ᵥ (p.1 - z.1))).re = -(1 / 2 : ℝ) := by
    simp only [H_hat_s, v_s, z, p, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.sub_apply, Pi.star_apply]
    norm_num
  rw [hqz, hqp, hgrad]; norm_num

/-- Domain-penalized linearized surrogate `\tilde{q}(\bm{\varpi}; \mathbf{z})`: equals
`(gldLinearizedObj H_hat_s v_s z p : WithTop ℝ)` when
`p ∈ p4Domain` and `⊤` (`+\infty`) otherwise. -/
noncomputable def gldDomainObj {J N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (z p : EuclideanSpace ℂ (Fin (N + 1)) × ℝ) : WithTop ℝ := by
  classical
  exact if p ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s then
    (gldLinearizedObj H_hat_s v_s z p : WithTop ℝ)
  else
    ⊤

/-- Definitional unfolding of `gldDomainObj`. -/
theorem gldDomainObj_def {J N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (z : EuclideanSpace ℂ (Fin (N + 1)) × ℝ) :
    gldDomainObj H_hat_s H_hat_sj Φ_tot Γ_bar v_s z = fun p ↦ by
      classical
      exact if p ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s then
        (gldLinearizedObj H_hat_s v_s z p : WithTop ℝ)
      else
        ⊤ := by
  exact rfl

/-- Evaluation of `gldDomainObj` inside `p4Domain`. -/
@[simp]
theorem gldDomainObj_of_mem {J N M : ℕ}
    {H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ}
    {H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ}
    {Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    {Γ_bar : Fin J → ℝ} {v_s : EuclideanSpace ℂ (Fin M)}
    (z : EuclideanSpace ℂ (Fin (N + 1)) × ℝ)
    {p : EuclideanSpace ℂ (Fin (N + 1)) × ℝ}
    (hp : p ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s) :
    gldDomainObj H_hat_s H_hat_sj Φ_tot Γ_bar v_s z p =
      (gldLinearizedObj H_hat_s v_s z p : WithTop ℝ) := by
  classical
  rw [gldDomainObj_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hp h

/-- Evaluation of `gldDomainObj` outside `p4Domain`. -/
@[simp]
theorem gldDomainObj_of_not_mem {J N M : ℕ}
    {H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ}
    {H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ}
    {Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    {Γ_bar : Fin J → ℝ} {v_s : EuclideanSpace ℂ (Fin M)}
    (z : EuclideanSpace ℂ (Fin (N + 1)) × ℝ)
    {p : EuclideanSpace ℂ (Fin (N + 1)) × ℝ}
    (hp : p ∉ p4Domain H_hat_sj Φ_tot Γ_bar v_s) :
    gldDomainObj H_hat_s H_hat_sj Φ_tot Γ_bar v_s z p = ⊤ := by
  classical
  rw [gldDomainObj_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hp

/-- Global minimization of `gldDomainObj` over `Set.univ` agrees with minimization of
`gldLinearizedObj` over `p4Domain`. -/
theorem gldDomainObj_minimizer_iff {J N M : ℕ}
    {H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ}
    {H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ}
    {Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    {Γ_bar : Fin J → ℝ} {v_s : EuclideanSpace ℂ (Fin M)}
    (z : EuclideanSpace ℂ (Fin (N + 1)) × ℝ)
    {w : EuclideanSpace ℂ (Fin (N + 1)) × ℝ}
    (hw : w ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s) :
    (∀ p, gldDomainObj H_hat_s H_hat_sj Φ_tot Γ_bar v_s z w ≤
        gldDomainObj H_hat_s H_hat_sj Φ_tot Γ_bar v_s z p) ↔
      (∀ p ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s,
        gldLinearizedObj H_hat_s v_s z w ≤ gldLinearizedObj H_hat_s v_s z p) := by
  rw [gldDomainObj_of_mem z hw]
  constructor
  · intro h p hp
    have hle := h p
    rw [gldDomainObj_of_mem z hp] at hle
    exact WithTop.coe_le_coe.mp hle
  · intro h p
    by_cases hp : p ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s
    · rw [gldDomainObj_of_mem z hp]
      exact WithTop.coe_le_coe.mpr (h p hp)
    · rw [gldDomainObj_of_not_mem z hp]
      exact le_top

/-- Convexity of `gldLinearizedObj` restricted to `p4Domain`. -/
theorem convexOn_gldLinearizedObj_p4Domain {J N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ)
    {Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hΦ : Φ_tot.PosSemidef)
    (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (z : EuclideanSpace ℂ (Fin (N + 1)) × ℝ) :
    ConvexOn ℝ (p4Domain H_hat_sj Φ_tot Γ_bar v_s) (gldLinearizedObj H_hat_s v_s z) :=
  (convexOn_gldLinearizedObj H_hat_s v_s z).subset (Set.subset_univ _)
    (convex_p4Domain H_hat_sj hΦ Γ_bar v_s)

/-- Convex combination inequality for `gldDomainObj` on `p4Domain`. -/
theorem gldDomainObj_convex_combo_le {J N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ)
    {Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hΦ : Φ_tot.PosSemidef)
    (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (z : EuclideanSpace ℂ (Fin (N + 1)) × ℝ)
    {p₁ p₂ : EuclideanSpace ℂ (Fin (N + 1)) × ℝ}
    (hp₁ : p₁ ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s)
    (hp₂ : p₂ ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    gldDomainObj H_hat_s H_hat_sj Φ_tot Γ_bar v_s z (a • p₁ + b • p₂) ≤
      ((a * gldLinearizedObj H_hat_s v_s z p₁ +
        b * gldLinearizedObj H_hat_s v_s z p₂ : ℝ) : WithTop ℝ) := by
  have hmem : a • p₁ + b • p₂ ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s :=
    convex_p4Domain H_hat_sj hΦ Γ_bar v_s hp₁ hp₂ ha hb hab
  rw [gldDomainObj_of_mem z hmem]
  exact WithTop.coe_le_coe.mpr (gldLinearizedObj_affine H_hat_s v_s z p₁ p₂ hab).le

/-- Epigraph convexity of `gldDomainObj` on the whole space. -/
theorem convex_epigraph_gldDomainObj {J N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ)
    {Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hΦ : Φ_tot.PosSemidef)
    (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (z : EuclideanSpace ℂ (Fin (N + 1)) × ℝ) :
    Convex ℝ {q : (EuclideanSpace ℂ (Fin (N + 1)) × ℝ) × ℝ |
      gldDomainObj H_hat_s H_hat_sj Φ_tot Γ_bar v_s z q.1 ≤ (q.2 : WithTop ℝ)} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  change gldDomainObj H_hat_s H_hat_sj Φ_tot Γ_bar v_s z q₁.1 ≤ (q₁.2 : WithTop ℝ) at hq₁
  change gldDomainObj H_hat_s H_hat_sj Φ_tot Γ_bar v_s z q₂.1 ≤ (q₂.2 : WithTop ℝ) at hq₂
  have hmem₁ : q₁.1 ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s := by
    by_contra hnot
    rw [gldDomainObj_of_not_mem z hnot] at hq₁
    exact not_lt_of_ge hq₁ (WithTop.coe_lt_top q₁.2)
  have hmem₂ : q₂.1 ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s := by
    by_contra hnot
    rw [gldDomainObj_of_not_mem z hnot] at hq₂
    exact not_lt_of_ge hq₂ (WithTop.coe_lt_top q₂.2)
  rw [gldDomainObj_of_mem z hmem₁] at hq₁
  rw [gldDomainObj_of_mem z hmem₂] at hq₂
  have hle₁ : gldLinearizedObj H_hat_s v_s z q₁.1 ≤ q₁.2 := WithTop.coe_le_coe.mp hq₁
  have hle₂ : gldLinearizedObj H_hat_s v_s z q₂.1 ≤ q₂.2 := WithTop.coe_le_coe.mp hq₂
  have hcomb := gldDomainObj_convex_combo_le H_hat_s H_hat_sj hΦ Γ_bar v_s z hmem₁ hmem₂ ha hb hab
  have hrhs : a * gldLinearizedObj H_hat_s v_s z q₁.1 + b * gldLinearizedObj H_hat_s v_s z q₂.1 ≤
      a * q₁.2 + b * q₂.2 := by
    gcongr
  exact hcomb.trans (WithTop.coe_le_coe.mpr hrhs)

/-! ### 3. Intrinsic-Interior Damping and GLD Algorithm 1 -/

/-- **Relative-interior preservation under GLD damping**: for any convex set
`D`, point `z ∈ intrinsicInterior ℝ D`, point `w_bar ∈ D`, and `ε ∈ (0, 1)`, the damped convex
combination `ε • w_bar + (1 - ε) • z` remains in `intrinsicInterior ℝ D`. -/
theorem gld_damped_mem_interior {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {D : Set E} (hD : Convex ℝ D) {z w_bar : E}
    (hz : z ∈ intrinsicInterior ℝ D) (hw : w_bar ∈ D) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ε • w_bar + (1 - ε) • z ∈ intrinsicInterior ℝ D := by
  have hsub := hD.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
    hz (subset_intrinsicClosure hw)
  refine hsub ?_
  refine ⟨1 - ε, ε, sub_pos.mpr hε1, hε0, sub_add_cancel 1 ε, ?_⟩
  rw [add_comm]

/-- Damped iterate update in Algorithm 1: takes `w_bar` directly if
`w_bar ∈ intrinsicInterior ℝ D`, and otherwise damps toward `z` via `ε • w_bar + (1 - ε) • z`. -/
noncomputable def gldDampedUpdate {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (D : Set E) (ε : ℝ) (z w_bar : E) : E := by
  classical
  exact if w_bar ∈ intrinsicInterior ℝ D then w_bar else ε • w_bar + (1 - ε) • z

/-- Definitional unfolding of `gldDampedUpdate`. -/
theorem gldDampedUpdate_def {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (D : Set E) (ε : ℝ) (z w_bar : E) :
    gldDampedUpdate D ε z w_bar = by
      classical
      exact if w_bar ∈ intrinsicInterior ℝ D then w_bar else ε • w_bar + (1 - ε) • z := by
  exact rfl

/-- Evaluation of `gldDampedUpdate` when `w_bar ∈ intrinsicInterior ℝ D`. -/
theorem gldDampedUpdate_of_mem_intrinsicInterior {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {D : Set E} {w_bar : E} (hw : w_bar ∈ intrinsicInterior ℝ D)
    (ε : ℝ) (z : E) :
    gldDampedUpdate D ε z w_bar = w_bar := by
  classical
  rw [gldDampedUpdate_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hw h

/-- Evaluation of `gldDampedUpdate` when `w_bar ∉ intrinsicInterior ℝ D`. -/
theorem gldDampedUpdate_of_not_mem_intrinsicInterior {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {D : Set E} {w_bar : E} (hw : w_bar ∉ intrinsicInterior ℝ D)
    (ε : ℝ) (z : E) :
    gldDampedUpdate D ε z w_bar = ε • w_bar + (1 - ε) • z := by
  classical
  rw [gldDampedUpdate_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hw

/-- **Relative-interior preservation and monotone objective descent of GLD**:
starting from `z ∈ intrinsicInterior ℝ D`, if `w_bar ∈ D` minimizes `gldLinearizedObj` over `D`
and `ε ∈ (0, 1)`, then `z_next = gldDampedUpdate D ε z w_bar` lies in `intrinsicInterior ℝ D`
and satisfies `p4Objective H_hat_s v_s z_next ≤ p4Objective H_hat_s v_s z`. -/
theorem gld_step_descent_and_interior {J N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ)
    {Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hΦ : Φ_tot.PosSemidef)
    (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    {z w_bar : EuclideanSpace ℂ (Fin (N + 1)) × ℝ}
    (hz : z ∈ intrinsicInterior ℝ (p4Domain H_hat_sj Φ_tot Γ_bar v_s))
    (hw : w_bar ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s)
    (hopt : ∀ p ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s,
      gldLinearizedObj H_hat_s v_s z w_bar ≤ gldLinearizedObj H_hat_s v_s z p)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let D := p4Domain H_hat_sj Φ_tot Γ_bar v_s
    let z_next := gldDampedUpdate D ε z w_bar
    z_next ∈ intrinsicInterior ℝ D ∧
      p4Objective H_hat_s v_s z_next ≤ p4Objective H_hat_s v_s z := by
  intro D z_next
  have hD_conv : Convex ℝ D := convex_p4Domain H_hat_sj hΦ Γ_bar v_s
  have hz_mem : z ∈ D := intrinsicInterior_subset hz
  have hlin_zz : gldLinearizedObj H_hat_s v_s z z = p4Objective H_hat_s v_s z := by
    simp only [gldLinearizedObj_def, sub_self, map_zero, add_zero]
  have hlin_w_le : gldLinearizedObj H_hat_s v_s z w_bar ≤ p4Objective H_hat_s v_s z := by
    rw [← hlin_zz]
    exact hopt z hz_mem
  have hz_next_int : z_next ∈ intrinsicInterior ℝ D := by
    by_cases hw_int : w_bar ∈ intrinsicInterior ℝ D
    · rw [show z_next = w_bar from gldDampedUpdate_of_mem_intrinsicInterior hw_int ε z]
      exact hw_int
    · rw [show z_next = ε • w_bar + (1 - ε) • z from
        gldDampedUpdate_of_not_mem_intrinsicInterior hw_int ε z]
      exact gld_damped_mem_interior hD_conv hz hw hε0 hε1
  refine ⟨hz_next_int, ?_⟩
  have hz_next_mem : z_next ∈ D := intrinsicInterior_subset hz_next_int
  have hz_pos : 0 < z.2 := ((mem_p4Domain_iff _ _ _ _ _).mp hz_mem).2.1
  have hz_next_pos : 0 < z_next.2 := ((mem_p4Domain_iff _ _ _ _ _).mp hz_next_mem).2.1
  have hub : p4Objective H_hat_s v_s z_next ≤ gldLinearizedObj H_hat_s v_s z z_next :=
    gld_linearization_upper_bound H_hat_s v_s hz_pos hz_next_pos
  refine hub.trans ?_
  by_cases hw_int : w_bar ∈ intrinsicInterior ℝ D
  · rw [show z_next = w_bar from gldDampedUpdate_of_mem_intrinsicInterior hw_int ε z]
    exact hlin_w_le
  · rw [show z_next = ε • w_bar + (1 - ε) • z from
      gldDampedUpdate_of_not_mem_intrinsicInterior hw_int ε z]
    rw [gldLinearizedObj_affine H_hat_s v_s z w_bar z (add_sub_cancel ε 1), hlin_zz]
    have hε_mul : ε * gldLinearizedObj H_hat_s v_s z w_bar ≤ ε * p4Objective H_hat_s v_s z :=
      mul_le_mul_of_nonneg_left hlin_w_le hε0.le
    linarith

/-- State of the GLD Algorithm 1 iteration: current iterate
`\bm{\varpi}_k`, previous objective `\tau_{k-1} \in \mathbb{R} \cup \{-\infty\}`, current objective
`q(\bm{\varpi}_k)`, and iteration counter `k`. -/
@[ext]
structure GldState (N : ℕ) where
  /-- Current iterate `\bm{\varpi}_k = (\hat{\bm{\theta}}_k, t_k)`. -/
  iterate : EuclideanSpace ℂ (Fin (N + 1)) × ℝ
  /-- Previous objective bound `\tau_{k-1} \in \mathbb{R} \cup \{-\infty\}` (`\bot = -\infty`). -/
  prevObj : WithBot ℝ
  /-- Current objective value `q(\bm{\varpi}_k)`. -/
  currObj : ℝ
  /-- Iteration counter `k`. -/
  iter : ℕ

/-- Initial state of GLD Algorithm 1 with `\tau_{-1} = -\infty` (`\bot`) and
`\tau_0 = q(\bm{\varpi}_0)`. -/
noncomputable def gldInit {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (z₀ : EuclideanSpace ℂ (Fin (N + 1)) × ℝ) : GldState N where
  iterate := z₀
  prevObj := ⊥
  currObj := p4Objective H_hat_s v_s z₀
  iter := 0

/-- Definitional unfolding of `gldInit`. -/
theorem gldInit_def {N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (z₀ : EuclideanSpace ℂ (Fin (N + 1)) × ℝ) :
    gldInit H_hat_s v_s z₀ =
      { iterate := z₀, prevObj := ⊥, currObj := p4Objective H_hat_s v_s z₀, iter := 0 } := by
  exact rfl

/-- Single iteration of GLD Algorithm 1: continues while `k < \overline{K}`
and either at initialization (`prevObj = \bot`) or strict minimization progress
(`currObj < prevObj`) holds, updating `\bm{\varpi}_{k+1}` via `gldDampedUpdate`. -/
noncomputable def gldStep {J N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (ε : ℝ) (K_bar : ℕ)
    (w_bar : EuclideanSpace ℂ (Fin (N + 1)) × ℝ)
    (st : GldState N) : GldState N := by
  classical
  exact
    if st.iter < K_bar ∧ (st.prevObj = ⊥ ∨ (st.currObj : WithBot ℝ) < st.prevObj) then
      let D := p4Domain H_hat_sj Φ_tot Γ_bar v_s
      let z_next := gldDampedUpdate D ε st.iterate w_bar
      { iterate := z_next
        prevObj := (st.currObj : WithBot ℝ)
        currObj := p4Objective H_hat_s v_s z_next
        iter := st.iter + 1 }
    else
      st

/-- Definitional unfolding of `gldStep`. -/
theorem gldStep_def {J N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (ε : ℝ) (K_bar : ℕ)
    (w_bar : EuclideanSpace ℂ (Fin (N + 1)) × ℝ)
    (st : GldState N) :
    gldStep H_hat_s H_hat_sj Φ_tot Γ_bar v_s ε K_bar w_bar st = by
      classical
      exact
        if st.iter < K_bar ∧ (st.prevObj = ⊥ ∨ (st.currObj : WithBot ℝ) < st.prevObj) then
          let D := p4Domain H_hat_sj Φ_tot Γ_bar v_s
          let z_next := gldDampedUpdate D ε st.iterate w_bar
          { iterate := z_next
            prevObj := (st.currObj : WithBot ℝ)
            currObj := p4Objective H_hat_s v_s z_next
            iter := st.iter + 1 }
        else
          st := by
  exact rfl

/-- `k`-step trajectory of GLD Algorithm 1 driven by subproblem candidate
sequence `w_seq : ℕ → EuclideanSpace ℂ (Fin (N + 1)) × ℝ`. -/
noncomputable def gldRun {J N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (ε : ℝ) (K_bar : ℕ)
    (w_seq : ℕ → EuclideanSpace ℂ (Fin (N + 1)) × ℝ)
    (st₀ : GldState N) : ℕ → GldState N
  | 0 => st₀
  | k + 1 =>
    let st := gldRun H_hat_s H_hat_sj Φ_tot Γ_bar v_s ε K_bar w_seq st₀ k
    gldStep H_hat_s H_hat_sj Φ_tot Γ_bar v_s ε K_bar (w_seq k) st

@[simp]
theorem gldRun_zero {J N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (ε : ℝ) (K_bar : ℕ)
    (w_seq : ℕ → EuclideanSpace ℂ (Fin (N + 1)) × ℝ)
    (st₀ : GldState N) :
    gldRun H_hat_s H_hat_sj Φ_tot Γ_bar v_s ε K_bar w_seq st₀ 0 = st₀ := by
  exact rfl

@[simp]
theorem gldRun_succ {J N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    (ε : ℝ) (K_bar : ℕ)
    (w_seq : ℕ → EuclideanSpace ℂ (Fin (N + 1)) × ℝ)
    (st₀ : GldState N) (k : ℕ) :
    gldRun H_hat_s H_hat_sj Φ_tot Γ_bar v_s ε K_bar w_seq st₀ (k + 1) =
      gldStep H_hat_s H_hat_sj Φ_tot Γ_bar v_s ε K_bar (w_seq k)
        (gldRun H_hat_s H_hat_sj Φ_tot Γ_bar v_s ε K_bar w_seq st₀ k) := by
  exact rfl

/-- Relative-interior invariant of GLD Algorithm 1: starting from
`z₀ ∈ intrinsicInterior ℝ (p4Domain ...)`, if every `w_seq k ∈ p4Domain ...` and `ε ∈ (0, 1)`,
then every iterate along `gldRun` remains in `intrinsicInterior ℝ (p4Domain ...)`. -/
theorem gldRun_intrinsicInterior {J N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ)
    {Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hΦ : Φ_tot.PosSemidef)
    (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (K_bar : ℕ)
    (w_seq : ℕ → EuclideanSpace ℂ (Fin (N + 1)) × ℝ)
    (hw_feas : ∀ k, w_seq k ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s)
    {z₀ : EuclideanSpace ℂ (Fin (N + 1)) × ℝ}
    (hz₀ : z₀ ∈ intrinsicInterior ℝ (p4Domain H_hat_sj Φ_tot Γ_bar v_s)) (k : ℕ) :
    (gldRun H_hat_s H_hat_sj Φ_tot Γ_bar v_s ε K_bar w_seq
        (gldInit H_hat_s v_s z₀) k).iterate ∈
      intrinsicInterior ℝ (p4Domain H_hat_sj Φ_tot Γ_bar v_s) := by
  induction k with
  | zero => exact hz₀
  | succ k ih =>
    rw [gldRun_succ, gldStep_def]
    split_ifs with hcond
    · dsimp only
      by_cases hw_int : w_seq k ∈ intrinsicInterior ℝ (p4Domain H_hat_sj Φ_tot Γ_bar v_s)
      · rw [gldDampedUpdate_of_mem_intrinsicInterior hw_int ε _]
        exact hw_int
      · rw [gldDampedUpdate_of_not_mem_intrinsicInterior hw_int ε _]
        exact gld_damped_mem_interior (convex_p4Domain H_hat_sj hΦ Γ_bar v_s)
          ih (hw_feas k) hε0 hε1
    · exact ih

/-- Monotone descent of `p4Objective` along GLD Algorithm 1: starting from
`z₀ ∈ intrinsicInterior ℝ (p4Domain ...)`, if each `w_seq k ∈ p4Domain ...` minimizes
`gldLinearizedObj` at iterate `k` and `ε ∈ (0, 1)`, then `p4Objective` is monotonically
non-increasing along `gldRun`. -/
theorem gldRun_monotone_descent {J N M : ℕ}
    (H_hat_s : Matrix (Fin (N + 1)) (Fin M) ℂ)
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ)
    {Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hΦ : Φ_tot.PosSemidef)
    (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (K_bar : ℕ)
    (w_seq : ℕ → EuclideanSpace ℂ (Fin (N + 1)) × ℝ)
    (hw_feas : ∀ k, w_seq k ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s)
    {z₀ : EuclideanSpace ℂ (Fin (N + 1)) × ℝ}
    (hz₀ : z₀ ∈ intrinsicInterior ℝ (p4Domain H_hat_sj Φ_tot Γ_bar v_s))
    (hw_opt : ∀ k, ∀ p ∈ p4Domain H_hat_sj Φ_tot Γ_bar v_s,
      gldLinearizedObj H_hat_s v_s
        (gldRun H_hat_s H_hat_sj Φ_tot Γ_bar v_s ε K_bar w_seq
          (gldInit H_hat_s v_s z₀) k).iterate (w_seq k) ≤
      gldLinearizedObj H_hat_s v_s
        (gldRun H_hat_s H_hat_sj Φ_tot Γ_bar v_s ε K_bar w_seq
          (gldInit H_hat_s v_s z₀) k).iterate p)
    {k₁ k₂ : ℕ} (hkk : k₁ ≤ k₂) :
    p4Objective H_hat_s v_s
      (gldRun H_hat_s H_hat_sj Φ_tot Γ_bar v_s ε K_bar w_seq
        (gldInit H_hat_s v_s z₀) k₂).iterate ≤
    p4Objective H_hat_s v_s
      (gldRun H_hat_s H_hat_sj Φ_tot Γ_bar v_s ε K_bar w_seq
        (gldInit H_hat_s v_s z₀) k₁).iterate := by
  induction hkk with
  | refl => exact le_rfl
  | step hle ih =>
    refine le_trans ?_ ih
    rename_i k
    have hk_int := gldRun_intrinsicInterior H_hat_s H_hat_sj hΦ Γ_bar v_s hε0 hε1 K_bar w_seq
      hw_feas hz₀ k
    rw [gldRun_succ, gldStep_def]
    split_ifs with hcond
    · dsimp only
      exact (gld_step_descent_and_interior H_hat_s H_hat_sj hΦ Γ_bar v_s hk_int
        (hw_feas k) (hw_opt k) hε0 hε1).2
    · exact le_rfl

private theorem p4Domain_affineSpan_last {J N M : ℕ}
    (H_hat_sj : Fin J → Matrix (Fin (N + 1)) (Fin M) ℂ)
    (Φ_tot : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (Γ_bar : Fin J → ℝ)
    (v_s : EuclideanSpace ℂ (Fin M)) :
    ∀ y ∈ affineSpan ℝ (p4Domain H_hat_sj Φ_tot Γ_bar v_s), y.1 (Fin.last N) = 1 := by
  let S : AffineSubspace ℝ (EuclideanSpace ℂ (Fin (N + 1)) × ℝ) :=
    { carrier := {p | p.1 (Fin.last N) = 1}
      smul_vsub_vadd_mem' := fun c {p₁ p₂ p₃} hp₁ hp₂ hp₃ ↦ by
        change (c : ℂ) * (p₁.1 (Fin.last N) - p₂.1 (Fin.last N)) + p₃.1 (Fin.last N) = 1
        change p₁.1 (Fin.last N) = 1 at hp₁
        change p₂.1 (Fin.last N) = 1 at hp₂
        change p₃.1 (Fin.last N) = 1 at hp₃
        rw [hp₁, hp₂, hp₃]
        ring }
  have hD_sub : p4Domain H_hat_sj Φ_tot Γ_bar v_s ⊆ (S : Set _) := fun p hp ↦
    ((mem_p4Domain_iff _ _ _ _ _).mp hp).1.2.2
  exact fun y hy ↦ (affineSpan_le.mpr hD_sub) hy

private theorem ball_inter_affineSpan_subset_intrinsicInterior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {z : E} {r : ℝ} (hr : 0 < r) (hz : z ∈ D)
    (hball : ∀ y ∈ affineSpan ℝ D, y ∈ Metric.ball z r → y ∈ D) :
    z ∈ intrinsicInterior ℝ D := by
  let z₀ : affineSpan ℝ D := ⟨z, subset_affineSpan ℝ D hz⟩
  refine (mem_intrinsicInterior).2 ⟨z₀, ?_, rfl⟩
  refine mem_interior.mpr ⟨Metric.ball z₀ r, fun y hy ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hr⟩
  exact hball y.1 y.2 (by simpa [z₀, Subtype.dist_eq] using hy)

private theorem hermitianQuadForm_one_eq_sum_norm_sq {K : ℕ}
    (x : EuclideanSpace ℂ (Fin K)) :
    hermitianQuadForm (1 : Matrix (Fin K) (Fin K) ℂ) x = ∑ i : Fin K, ‖x i‖ ^ 2 := by
  simp only [hermitianQuadForm_def, dotProduct, Matrix.one_mulVec, Pi.star_apply,
    RCLike.star_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Counterexample witness for the pseudocode typos in Algorithm 1: on a
non-degenerate `J = 1, N = 1, M = 1` instance with `Φ_tot.PosDef`, `H_hat_s ≠ 0`, `v_s ≠ 0`,
and `z₀ ∈ intrinsicInterior ℝ D`, one damped step yields `z₁ ∈ intrinsicInterior ℝ D` with
strict objective decrease `q(z₁) < q(z₀)` and strict subproblem decrease `τ₁ < τ₀` while `z₁` is
still strictly suboptimal (`q(w_bar₁) < q(z₁)`), so the literal loop guard `τ_k > τ_{k-1}` is
false at `k = 1` and terminates prematurely, while the literal damping formula
`ε • z₀ + (1 - ε) • z₀` stalls at `z₀`. -/
theorem gld_alg1_typos_erratum_witness :
    ∃ (H_hat_s : Matrix (Fin 2) (Fin 1) ℂ)
      (H_hat_sj : Fin 1 → Matrix (Fin 2) (Fin 1) ℂ)
      (Φ_tot : Matrix (Fin 2) (Fin 2) ℂ)
      (Γ_bar : Fin 1 → ℝ)
      (v_s : EuclideanSpace ℂ (Fin 1))
      (z₀ w_bar₁ w_bar₂ : EuclideanSpace ℂ (Fin 2) × ℝ),
      let D := p4Domain H_hat_sj Φ_tot Γ_bar v_s
      let z₁ := gldDampedUpdate D (1 / 2) z₀ w_bar₁
      Φ_tot.PosDef ∧
      H_hat_s ≠ 0 ∧
      v_s ≠ 0 ∧
      z₀ ∈ intrinsicInterior ℝ D ∧
      w_bar₁ ∈ D ∧
      w_bar₂ ∈ D ∧
      (∀ p ∈ D, gldLinearizedObj H_hat_s v_s z₀ w_bar₁ ≤ gldLinearizedObj H_hat_s v_s z₀ p) ∧
      (∀ p ∈ D, gldLinearizedObj H_hat_s v_s z₁ w_bar₂ ≤ gldLinearizedObj H_hat_s v_s z₁ p) ∧
      z₁ ∈ intrinsicInterior ℝ D ∧
      p4Objective H_hat_s v_s z₁ < p4Objective H_hat_s v_s z₀ ∧
      gldLinearizedObj H_hat_s v_s z₁ w_bar₂ < gldLinearizedObj H_hat_s v_s z₀ w_bar₁ ∧
      p4Objective H_hat_s v_s w_bar₁ < p4Objective H_hat_s v_s z₁ ∧
      (1 / 2 : ℝ) • z₀ + (1 - 1 / 2 : ℝ) • z₀ = z₀ := by
  let H_hat_s : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
  let H_hat_sj : Fin 1 → Matrix (Fin 2) (Fin 1) ℂ := fun _ ↦ 0
  let Φ_tot : Matrix (Fin 2) (Fin 2) ℂ := 1
  let Γ_bar : Fin 1 → ℝ := fun _ ↦ 1
  let v_s : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
  let z₀ : EuclideanSpace ℂ (Fin 2) × ℝ := (WithLp.toLp 2 ![1 / 4, 1], 2)
  let w_bar₁ : EuclideanSpace ℂ (Fin 2) × ℝ := (WithLp.toLp 2 ![1, 1], 2)
  let D := p4Domain H_hat_sj Φ_tot Γ_bar v_s
  let z₁ := gldDampedUpdate D (1 / 2) z₀ w_bar₁
  have hH_ne : H_hat_s ≠ 0 := fun h ↦ by simpa [H_hat_s] using congrArg (· 0 0) h
  have hv_ne : v_s ≠ 0 := fun h ↦ by
    simpa [v_s] using congrFun (congrArg WithLp.ofLp h) 0
  have hquad_Fin2 : ∀ x : EuclideanSpace ℂ (Fin 2), x 1 = 1 →
      hermitianQuadForm Φ_tot x = ‖x 0‖ ^ 2 + 1 := fun x hx ↦ by
    rw [hermitianQuadForm_one_eq_sum_norm_sq, Fin.sum_univ_two, hx]; simp
  have hz₀_mem : z₀ ∈ D := by
    rw [mem_p4Domain_iff]
    refine ⟨⟨fun _ ↦ by simp [H_hat_sj, Γ_bar, dotProduct],
      fun n ↦ by fin_cases n; norm_num [z₀], rfl⟩, by norm_num, ?_⟩
    rw [hquad_Fin2 z₀.1 rfl]; norm_num [z₀]
  have hz₀_int : z₀ ∈ intrinsicInterior ℝ D := by
    refine ball_inter_affineSpan_subset_intrinsicInterior (r := 1 / 8) (by norm_num) hz₀_mem ?_
    intro y hy_span hy_ball
    rw [Metric.mem_ball, Prod.dist_eq] at hy_ball
    have hy0_diff : ‖y.1 0 - z₀.1 0‖ < 1 / 8 :=
      lt_of_le_of_lt (PiLp.norm_apply_le (y.1 - z₀.1) 0)
        (by simpa [dist_eq_norm] using (max_lt_iff.mp hy_ball).1)
    have hy0_norm : ‖y.1 0‖ ≤ 3 / 8 := by
      have hz0_norm : ‖z₀.1 0‖ = 1 / 4 := by simp [z₀]
      have htri : ‖y.1 0‖ ≤ ‖y.1 0 - z₀.1 0‖ + ‖z₀.1 0‖ := by
        simpa only [sub_add_cancel] using norm_add_le (y.1 0 - z₀.1 0) (z₀.1 0)
      linarith
    have hy2_gt : (15 / 8 : ℝ) < y.2 := by
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using (max_lt_iff.mp hy_ball).2)).1]
    have hy_last : y.1 (Fin.last 1) = 1 :=
      p4Domain_affineSpan_last H_hat_sj Φ_tot Γ_bar v_s y hy_span
    rw [mem_p4Domain_iff]
    refine ⟨⟨fun _ ↦ by simp [H_hat_sj, Γ_bar, dotProduct],
      fun n ↦ by fin_cases n; exact hy0_norm.trans (by norm_num), hy_last⟩, by linarith, ?_⟩
    rw [hquad_Fin2 y.1 hy_last]
    nlinarith [norm_nonneg (y.1 0)]
  have hw₁_mem : w_bar₁ ∈ D := by
    rw [mem_p4Domain_iff]
    refine ⟨⟨fun _ ↦ by simp [H_hat_sj, Γ_bar, dotProduct],
      fun n ↦ by fin_cases n; simp [w_bar₁], rfl⟩, by norm_num, ?_⟩
    rw [hquad_Fin2 w_bar₁.1 rfl]; norm_num [w_bar₁]
  have hnot_int : w_bar₁ ∉ intrinsicInterior ℝ D := by
    intro hw_int
    obtain ⟨w, hw_int', hweq⟩ := mem_intrinsicInterior.mp hw_int
    obtain ⟨U, hU_sub, hU_open, hwU⟩ := mem_interior.mp hw_int'
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU_open w hwU
    let δ : ℝ := min (r / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
    let y : EuclideanSpace ℂ (Fin 2) × ℝ := (WithLp.toLp 2 ![1 + (δ : ℂ), 1], 2)
    have hy_span : y ∈ affineSpan ℝ D := by
      let t : ℝ := -(4 / 3) * δ
      have hcomb : y = AffineMap.lineMap w_bar₁ z₀ t := by
        rw [AffineMap.lineMap_apply_module']
        ext i
        · fin_cases i
          · simp [y, w_bar₁, z₀, Complex.real_smul, t]; ring
          · simp [y, w_bar₁, z₀]
        · simp [y, w_bar₁, z₀, smul_eq_mul]
      rw [hcomb]
      exact AffineMap.lineMap_mem _ (subset_affineSpan ℝ D hw₁_mem) (subset_affineSpan ℝ D hz₀_mem)
    have hy_dist : dist (⟨y, hy_span⟩ : affineSpan ℝ D) w < r := by
      rw [Subtype.dist_eq, hweq, Prod.dist_eq]
      refine max_lt ?_ (by simp [y, w_bar₁, hr_pos])
      have hdiff_norm : ‖y.1 - w_bar₁.1‖ = δ := by
        rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [y, w_bar₁, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le, Real.sqrt_sq hδ_pos.le]
      rw [dist_eq_norm, hdiff_norm]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
    have hy0_le := ((mem_p4Domain_iff _ _ _ _ _).mp (hU_sub (hr_ball hy_dist))).1.2.1 0
    simp only [Fin.castSucc_zero] at hy0_le
    have hy0_val : ‖y.1 0‖ = 1 + δ := by
      have hy0_eq : y.1 0 = ((1 + δ : ℝ) : ℂ) := by simp [y]
      rw [hy0_eq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hz₁_eq : z₁ = (WithLp.toLp 2 ![((5 / 8 : ℝ) : ℂ), 1], 2) := by
    rw [show z₁ = (1 / 2 : ℝ) • w_bar₁ + (1 - 1 / 2 : ℝ) • z₀ from
      gldDampedUpdate_of_not_mem_intrinsicInterior hnot_int (1 / 2) z₀]
    ext i
    · fin_cases i
      · simp [w_bar₁, z₀, Complex.real_smul]; norm_num
      · simp [w_bar₁, z₀]
    · simp [w_bar₁, z₀, smul_eq_mul]; norm_num
  have hlin_eval : ∀ (x₀ : ℝ) (hx₀ : 0 < x₀) (q : EuclideanSpace ℂ (Fin 2) × ℝ),
      gldLinearizedObj H_hat_s v_s (WithLp.toLp 2 ![(x₀ : ℂ), 1], 2) q =
        -x₀ * (q.1 0).re + (x₀ ^ 2 / 4) * q.2 := fun x₀ hx₀ q ↦ by
    simp [gldLinearizedObj_apply, p4Objective_apply, p4ObjFDeriv_apply, H_hat_s, v_s,
      dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Fin.sum_univ_two,
      Complex.norm_real, Real.norm_of_nonneg hx₀.le]
    ring
  have hlin_min_helper : ∀ (x₀ : ℝ) (hx₀ : 0 < x₀) (hx₁ : x₀ ≤ 1),
      let z : EuclideanSpace ℂ (Fin 2) × ℝ := (WithLp.toLp 2 ![(x₀ : ℂ), 1], 2)
      ∀ p ∈ D, gldLinearizedObj H_hat_s v_s z w_bar₁ ≤ gldLinearizedObj H_hat_s v_s z p := by
    intro x₀ hx₀ hx₁ z p hp
    rw [mem_p4Domain_iff] at hp
    have hp0_le : (p.1 0).re ≤ 1 := (Complex.re_le_norm _).trans (hp.1.2.1 0)
    have hp0_ge : -1 ≤ (p.1 0).re :=
      (abs_le.mp ((Complex.abs_re_le_norm _).trans (hp.1.2.1 0))).1
    have hp_quad : (p.1 0).re ^ 2 + 1 ≤ p.2 := by
      have habs : |(p.1 0).re| ≤ ‖p.1 0‖ := Complex.abs_re_le_norm _
      have hre_sq : (p.1 0).re ^ 2 ≤ ‖p.1 0‖ ^ 2 := by
        nlinarith [abs_nonneg (p.1 0).re, norm_nonneg (p.1 0), sq_abs (p.1 0).re]
      linarith [hp.2.2, hquad_Fin2 p.1 hp.1.2.2]
    rw [hlin_eval x₀ hx₀ w_bar₁, hlin_eval x₀ hx₀ p]
    have hw_re : (w_bar₁.1 0).re = 1 := by simp [w_bar₁]
    have hw_snd : w_bar₁.2 = 2 := rfl
    rw [hw_re, hw_snd]
    have hprod_nonneg : 0 ≤ (x₀ / 4) * (1 - (p.1 0).re) * (4 - x₀ * (1 + (p.1 0).re)) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by nlinarith)
    nlinarith
  have hz₀_form : z₀ = (WithLp.toLp 2 ![((1 / 4 : ℝ) : ℂ), 1], 2) := by
    ext i
    · fin_cases i <;> simp [z₀]
    · rfl
  have hz₀_opt : ∀ p ∈ D, gldLinearizedObj H_hat_s v_s z₀ w_bar₁ ≤
      gldLinearizedObj H_hat_s v_s z₀ p := by
    rw [hz₀_form]; exact hlin_min_helper (1 / 4) (by norm_num) (by norm_num)
  have hz₁_opt : ∀ p ∈ D, gldLinearizedObj H_hat_s v_s z₁ w_bar₁ ≤
      gldLinearizedObj H_hat_s v_s z₁ p := by
    rw [hz₁_eq]; exact hlin_min_helper (5 / 8) (by norm_num) (by norm_num)
  have hz₁_int : z₁ ∈ intrinsicInterior ℝ D :=
    (gld_step_descent_and_interior H_hat_s H_hat_sj Matrix.PosDef.one.posSemidef Γ_bar v_s
      hz₀_int hw₁_mem hz₀_opt (by norm_num) (by norm_num)).1
  have hq_z0 : p4Objective H_hat_s v_s z₀ = -(1 / 32 : ℝ) := by
    simp [p4Objective_apply, H_hat_s, v_s, z₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num
  have hq_z1 : p4Objective H_hat_s v_s z₁ = -(25 / 128 : ℝ) := by
    rw [hz₁_eq]
    simp [p4Objective_apply, H_hat_s, v_s, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num
  have hq_w1 : p4Objective H_hat_s v_s w_bar₁ = -(1 / 2 : ℝ) := by
    simp [p4Objective_apply, H_hat_s, v_s, w_bar₁, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hlin_z0 : gldLinearizedObj H_hat_s v_s z₀ w_bar₁ = -(7 / 32 : ℝ) := by
    rw [hz₀_form, hlin_eval (1 / 4) (by norm_num) w_bar₁]; norm_num [w_bar₁]
  have hlin_z1 : gldLinearizedObj H_hat_s v_s z₁ w_bar₁ = -(55 / 128 : ℝ) := by
    rw [hz₁_eq, hlin_eval (5 / 8) (by norm_num) w_bar₁]; norm_num [w_bar₁]
  refine ⟨H_hat_s, H_hat_sj, Φ_tot, Γ_bar, v_s, z₀, w_bar₁, w_bar₁,
    Matrix.PosDef.one, hH_ne, hv_ne, hz₀_int, hw₁_mem, hw₁_mem,
    hz₀_opt, hz₁_opt, hz₁_int, by linarith, by linarith, by linarith, ?_⟩
  rw [← add_smul]; norm_num

/-- Non-degenerate joint `J = 2, N = 2, M = 2` feasibility and GLD-descent witness: proves
`Φ_tot.PosDef` (hence positivity of `hermitianQuadForm Φ_tot` on `p0ThetaFeasibleSet`),
nonzero `H_hat_s`, nonzero `H_hat_sj j`, nonzero `v_s ∈ p3BeamFeasibleSet`, nonemptiness of
`intrinsicInterior ℝ (p4Domain ...)` via `nonempty_intrinsicInterior_p4Domain`, explicit
relative-interior membership of `z`, global subproblem optimality of `w_bar`, and
`gld_step_descent_and_interior` on `(z, w_bar)`. -/
theorem exists_nondegenerate_ao_witness :
    ∃ (H_hat_s : Matrix (Fin 3) (Fin 2) ℂ)
      (H_hat_sj : Fin 2 → Matrix (Fin 3) (Fin 2) ℂ)
      (Φ_tot : Matrix (Fin 3) (Fin 3) ℂ)
      (Γ_bar : Fin 2 → ℝ) (P_max : ℝ)
      (v_s : EuclideanSpace ℂ (Fin 2))
      (z w_bar : EuclideanSpace ℂ (Fin 3) × ℝ),
      let D := p4Domain H_hat_sj Φ_tot Γ_bar v_s
      let z_next := gldDampedUpdate D (1 / 2) z w_bar
      Φ_tot.PosDef ∧
      (∀ θ ∈ p0ThetaFeasibleSet H_hat_sj Γ_bar v_s, 0 < hermitianQuadForm Φ_tot θ) ∧
      H_hat_s ≠ 0 ∧
      (∀ j, H_hat_sj j ≠ 0) ∧
      (∀ j, 0 < Γ_bar j) ∧
      0 < P_max ∧
      v_s ≠ 0 ∧
      v_s ∈ p3BeamFeasibleSet H_hat_s H_hat_sj Γ_bar P_max z.1 ∧
      (intrinsicInterior ℝ D).Nonempty ∧
      z ∈ intrinsicInterior ℝ D ∧
      w_bar ∈ D ∧
      (∀ p ∈ D, gldLinearizedObj H_hat_s v_s z w_bar ≤ gldLinearizedObj H_hat_s v_s z p) ∧
      z_next ∈ intrinsicInterior ℝ D ∧
      p4Objective H_hat_s v_s z_next ≤ p4Objective H_hat_s v_s z := by
  let H_hat_s : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  let H_hat_sj : Fin 2 → Matrix (Fin 3) (Fin 2) ℂ :=
    ![Matrix.of ![![0, 1 / 2], ![0, 0], ![0, 0]], Matrix.of ![![0, 0], ![1 / 2, 0], ![0, 0]]]
  let Φ_tot : Matrix (Fin 3) (Fin 3) ℂ := 1
  let Γ_bar : Fin 2 → ℝ := ![1, 1]
  let P_max : ℝ := 4
  let v_s : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let z : EuclideanSpace ℂ (Fin 3) × ℝ := (WithLp.toLp 2 ![1 / 4, 1 / 4, 1], 4)
  let w_bar : EuclideanSpace ℂ (Fin 3) × ℝ := (WithLp.toLp 2 ![1, 1, 1], 3)
  let D := p4Domain H_hat_sj Φ_tot Γ_bar v_s
  have hΦ : Φ_tot.PosDef := Matrix.PosDef.one
  have hquad_Fin3 : ∀ x : EuclideanSpace ℂ (Fin 3), x 2 = 1 →
      hermitianQuadForm Φ_tot x = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + 1 := fun x hx ↦ by
    rw [hermitianQuadForm_one_eq_sum_norm_sq, Fin.sum_univ_three, hx]; simp
  have hden_pos : ∀ θ ∈ p0ThetaFeasibleSet H_hat_sj Γ_bar v_s,
      0 < hermitianQuadForm Φ_tot θ := fun θ hθ ↦ by
    rw [hquad_Fin3 θ hθ.2.2]; positivity
  have hH_ne : H_hat_s ≠ 0 := fun h ↦ by simpa [H_hat_s] using congrArg (· 0 0) h
  have hHsj_ne : ∀ j, H_hat_sj j ≠ 0 := fun j h ↦ by
    fin_cases j
    · simpa [H_hat_sj] using congrArg (· 0 1) h
    · simpa [H_hat_sj] using congrArg (· 1 0) h
  have hv_ne : v_s ≠ 0 := fun h ↦ by
    simpa [v_s] using congrFun (congrArg WithLp.ofLp h) 0
  have hΓ_pos : ∀ j, 0 < Γ_bar j := fun j ↦ by fin_cases j <;> simp [Γ_bar]
  have hint_j : ∀ (j : Fin 2) (θ : EuclideanSpace ℂ (Fin 3)),
      ‖star θ ⬝ᵥ (H_hat_sj j *ᵥ v_s)‖ ^ 2 =
        if j = 0 then (1 / 4 : ℝ) * ‖θ 0‖ ^ 2 else (1 / 4 : ℝ) * ‖θ 1‖ ^ 2 := by
    intro j θ
    fin_cases j
    · have hdot : star θ ⬝ᵥ (H_hat_sj 0 *ᵥ v_s) = (1 / 2 : ℂ) * star (θ 0) := by
        simp [H_hat_sj, v_s, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two]
        ring
      simp only [Fin.zero_eta, ↓reduceIte, hdot, norm_mul, mul_pow, norm_star]
      norm_num
    · have hdot : star θ ⬝ᵥ (H_hat_sj 1 *ᵥ v_s) = (1 / 2 : ℂ) * star (θ 1) := by
        simp [H_hat_sj, v_s, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two]
        ring
      simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, hdot, norm_mul, mul_pow, norm_star]
      norm_num
  have hz_mem : z ∈ D := by
    rw [mem_p4Domain_iff]
    refine ⟨⟨fun j ↦ ?_, fun n ↦ by fin_cases n <;> norm_num [z], rfl⟩, by norm_num, ?_⟩
    · rw [hint_j]; fin_cases j <;> norm_num [z, Γ_bar]
    · rw [hquad_Fin3 z.1 rfl]; norm_num [z]
  have hz_int : z ∈ intrinsicInterior ℝ D := by
    refine ball_inter_affineSpan_subset_intrinsicInterior (r := 1 / 8) (by norm_num) hz_mem ?_
    intro y hy_span hy_ball
    rw [Metric.mem_ball, Prod.dist_eq] at hy_ball
    have hy_fst : dist y.1 z.1 < 1 / 8 := (max_lt_iff.mp hy_ball).1
    have hyi_norm : ∀ i : Fin 2, ‖y.1 (Fin.castSucc i)‖ ≤ 3 / 8 := fun i ↦ by
      have hy_diff : ‖y.1 (Fin.castSucc i) - z.1 (Fin.castSucc i)‖ < 1 / 8 :=
        lt_of_le_of_lt (PiLp.norm_apply_le (y.1 - z.1) _) (by simpa [dist_eq_norm] using hy_fst)
      have hz_norm : ‖z.1 (Fin.castSucc i)‖ = 1 / 4 := by fin_cases i <;> simp [z]
      have htri : ‖y.1 (Fin.castSucc i)‖ ≤
          ‖y.1 (Fin.castSucc i) - z.1 (Fin.castSucc i)‖ + ‖z.1 (Fin.castSucc i)‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (y.1 (Fin.castSucc i) - z.1 (Fin.castSucc i)) (z.1 (Fin.castSucc i))
      linarith
    have hy2_gt : (31 / 8 : ℝ) < y.2 := by
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using (max_lt_iff.mp hy_ball).2)).1]
    have hy_last : y.1 (Fin.last 2) = 1 :=
      p4Domain_affineSpan_last H_hat_sj Φ_tot Γ_bar v_s y hy_span
    have hsq0 : ‖y.1 0‖ ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by
      have h0 : ‖y.1 0‖ ≤ 3 / 8 := hyi_norm 0
      nlinarith [norm_nonneg (y.1 0)]
    have hsq1 : ‖y.1 1‖ ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by
      have h1 : ‖y.1 1‖ ≤ 3 / 8 := hyi_norm 1
      nlinarith [norm_nonneg (y.1 1)]
    rw [mem_p4Domain_iff]
    refine ⟨⟨fun j ↦ ?_, fun n ↦ (hyi_norm n).trans (by norm_num), hy_last⟩, by linarith, ?_⟩
    · rw [hint_j]; fin_cases j <;> simp [Γ_bar] <;> linarith
    · rw [hquad_Fin3 y.1 hy_last]; linarith
  have hD_int_ne : (intrinsicInterior ℝ D).Nonempty :=
    nonempty_intrinsicInterior_p4Domain H_hat_sj hΦ.posSemidef Γ_bar v_s ⟨z, hz_mem⟩
  have hv_mem3 : v_s ∈ p3BeamFeasibleSet H_hat_s H_hat_sj Γ_bar P_max z.1 := by
    rw [mem_p3BeamFeasibleSet_iff, mem_p0BeamFeasibleSet_iff]
    refine ⟨⟨fun j ↦ ?_, ?_⟩, ?_⟩
    · rw [hint_j]; fin_cases j <;> norm_num [z, Γ_bar]
    · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [v_s, P_max]
    · simp [H_hat_s, v_s, z, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two]
  have hw_mem : w_bar ∈ D := by
    rw [mem_p4Domain_iff]
    refine ⟨⟨fun j ↦ ?_, fun n ↦ by fin_cases n <;> simp [w_bar], rfl⟩, by norm_num, ?_⟩
    · rw [hint_j]; fin_cases j <;> norm_num [w_bar, Γ_bar]
    · rw [hquad_Fin3 w_bar.1 rfl]; norm_num [w_bar]
  have hw_opt : ∀ p ∈ D, gldLinearizedObj H_hat_s v_s z w_bar ≤
      gldLinearizedObj H_hat_s v_s z p := by
    have hlin_eval : ∀ q : EuclideanSpace ℂ (Fin 3) × ℝ,
        gldLinearizedObj H_hat_s v_s z q =
          -(1 / 4 : ℝ) * ((q.1 0).re + (q.1 1).re) + (1 / 64 : ℝ) * q.2 := fun q ↦ by
      rw [gldLinearizedObj_apply, p4Objective_apply, p4ObjFDeriv_apply]
      have h1 : star z.1 ⬝ᵥ (H_hat_s *ᵥ v_s) = (1 / 2 : ℂ) := by
        simp [z, H_hat_s, v_s, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two,
          map_ofNat]
        norm_num
      have h2 : (star z.1 ⬝ᵥ
          (Matrix.vecMulVec (H_hat_s *ᵥ v_s) (star (H_hat_s *ᵥ v_s)) *ᵥ (q - z).1)).re =
          (1 / 2 : ℝ) * ((q.1 0).re + (q.1 1).re - 1 / 2) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Fin.sum_univ_three,
          Fin.sum_univ_two, H_hat_s, v_s, z, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Prod.fst_sub, WithLp.ofLp_sub, Pi.sub_apply, Pi.star_apply,
          RCLike.star_def, map_one, mul_one, add_zero, zero_add]
        simp only [Complex.add_re, Complex.sub_re, Complex.mul_re]
        norm_num
        ring
      rw [h1, h2]; norm_num; ring
    intro p hp
    rw [mem_p4Domain_iff] at hp
    have hre_sq : ∀ w : ℂ, w.re ^ 2 ≤ ‖w‖ ^ 2 := fun w ↦ by
      have habs := Complex.abs_re_le_norm w
      nlinarith [abs_nonneg w.re, norm_nonneg w, sq_abs w.re]
    have hp0_le : (p.1 0).re ≤ 1 := (Complex.re_le_norm _).trans (hp.1.2.1 0)
    have hp1_le : (p.1 1).re ≤ 1 := (Complex.re_le_norm _).trans (hp.1.2.1 1)
    have hp_quad : (p.1 0).re ^ 2 + (p.1 1).re ^ 2 + 1 ≤ p.2 := by
      linarith [hp.2.2, hquad_Fin3 p.1 hp.1.2.2, hre_sq (p.1 0), hre_sq (p.1 1)]
    rw [hlin_eval w_bar, hlin_eval p]
    have hw_eval : -(1 / 4 : ℝ) * ((w_bar.1 0).re + (w_bar.1 1).re) + (1 / 64 : ℝ) * w_bar.2 =
        -(29 / 64 : ℝ) := by norm_num [w_bar]
    rw [hw_eval]
    have ht0 : 0 ≤ (1 - (p.1 0).re) * (15 - (p.1 0).re) :=
      mul_nonneg (by linarith) (by linarith)
    have ht1 : 0 ≤ (1 - (p.1 1).re) * (15 - (p.1 1).re) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hstep := gld_step_descent_and_interior H_hat_s H_hat_sj hΦ.posSemidef Γ_bar v_s
    hz_int hw_mem hw_opt (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨H_hat_s, H_hat_sj, Φ_tot, Γ_bar, P_max, v_s, z, w_bar,
    hΦ, hden_pos, hH_ne, hHsj_ne, hΓ_pos, by norm_num, hv_ne, hv_mem3,
    hD_int_ne, hz_int, hw_mem, hw_opt, hstep.1, hstep.2⟩

end

end Papers.arxiv_2203_00508
