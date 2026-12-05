module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Zamparo, Massimiliano Semeraro,
   "Large deviations for quadratic functionals of stable Gauss–Markov chains and entropy
   production", arXiv:2204.08059, https://arxiv.org/abs/2204.08059, DOI:
   https://doi.org/10.1063/5.0096315. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08059.TrajectoryGaussian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Finite-Horizon Trajectory Gaussian Laws, Quadratic Functionals, and MGFs

This module establishes the finite-horizon multivariate Gaussian law of a centered Gauss–Markov
chain, mutual absolute continuity of direct and time-reversed path laws, the quadratic
entropy-production identity, stationary-symmetric reversibility, and the block-matrix
representation and exact moment/cumulant generating functions of quasi-Toeplitz quadratic
functionals under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_08059.flatTraj`,
  `Papers.arxiv_2204_08059.flatTrajEquiv`,
  `Papers.arxiv_2204_08059.hasLaw_flatTraj`
- `Papers.arxiv_2204_08059.forwardTrajLaw_ac_reverseTrajLaw`,
  `Papers.arxiv_2204_08059.reverseTrajLaw_ac_forwardTrajLaw`,
  `Papers.arxiv_2204_08059.lem_quad`,
  `Papers.arxiv_2204_08059.entropyProductionRateEReal_ae_eq`,
  `Papers.arxiv_2204_08059.map_entropyProductionRate_eq`,
  `Papers.arxiv_2204_08059.forwardTrajLaw_eq_reverseTrajLaw_of_isSymm_stationaryCov`,
  `Papers.arxiv_2204_08059.entropyProductionRate_ae_eq_zero_of_isSymm_stationaryCov`
- `Papers.arxiv_2204_08059.isSymm_quadMatrix`,
  `Papers.arxiv_2204_08059.quadraticFunctional_add_two_eq_inner`,
  `Papers.arxiv_2204_08059.integrable_exp_quadraticFunctional_iff`,
  `Papers.arxiv_2204_08059.lem_gauss_int`

## Source correspondence

- `main.tex` (`arXiv:2204.08059`):
  - Section 1 (, lines 98–117, 217–240, 536–539) and Appendix A
    (, lines 1958–1986): `flatTraj`, `flatTrajEquiv`, `hasLaw_flatTraj`,
    `forwardTrajLaw_ac_reverseTrajLaw`, `reverseTrajLaw_ac_forwardTrajLaw`, `lem_quad`,
    `entropyProductionRateEReal_ae_eq`, `map_entropyProductionRate_eq`,
    `forwardTrajLaw_eq_reverseTrajLaw_of_isSymm_stationaryCov`,
    `entropyProductionRate_ae_eq_zero_of_isSymm_stationaryCov`.
  - Section 2.2 (, , lines 1080–1130): `isSymm_quadMatrix`,
    `quadraticFunctional_add_two_eq_inner`, `integrable_exp_quadraticFunctional_iff`,
    `lem_gauss_int`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_08059

open Filter Topology MeasureTheory ProbabilityTheory Complex Matrix TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace ComplexOrder MatrixOrder

/-! ### 1. Flattened Finite-Horizon Trajectory and Multivariate Gaussian Law -/

section FlatTrajectoryLaw

/-- Flattened `N`-step trajectory vector `(X_0(ω), ..., X_{N-1}(ω)) ∈ ℝ^{N d}` of a `d`-dimensional
stochastic process `X`. -/
def flatTraj {d : ℕ} {Ω : Type*} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (N : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin N × Fin d) :=
  WithLp.toLp 2 fun p ↦ (X p.1.1 ω).ofLp p.2

theorem flatTraj_def {d : ℕ} {Ω : Type*} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    flatTraj X N = fun ω ↦ WithLp.toLp 2 fun p ↦ (X p.1.1 ω).ofLp p.2 := by rfl

@[simp]
theorem flatTraj_apply {d : ℕ} {Ω : Type*} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (N : ℕ)
    (ω : Ω) (p : Fin N × Fin d) :
    (flatTraj X N ω).ofLp p = (X p.1.1 ω).ofLp p.2 := by rfl

/-- Continuous linear equivalence identifying finite-horizon path tuples
`Fin N → EuclideanSpace ℝ (Fin d)` with flattened vectors in `EuclideanSpace ℝ (Fin N × Fin d)`. -/
def flatTrajEquiv (d N : ℕ) :
    (Fin N → EuclideanSpace ℝ (Fin d)) ≃L[ℝ] EuclideanSpace ℝ (Fin N × Fin d) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2 fun p ↦ (x p.1).ofLp p.2
      invFun := fun y i ↦ WithLp.toLp 2 fun a ↦ y.ofLp (i, a)
      left_inv := fun x ↦ by ext i a; rfl
      right_inv := fun y ↦ by ext ⟨i, a⟩; rfl
      map_add' := fun x y ↦ by ext ⟨i, a⟩; rfl
      map_smul' := fun c x ↦ by ext ⟨i, a⟩; rfl }

@[simp]
theorem flatTrajEquiv_apply (d N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (p : Fin N × Fin d) :
    (flatTrajEquiv d N x).ofLp p = (x p.1).ofLp p.2 := by rfl

@[simp]
theorem flatTrajEquiv_symm_apply (d N : ℕ) (y : EuclideanSpace ℝ (Fin N × Fin d))
    (i : Fin N) (a : Fin d) :
    (flatTrajEquiv d N |>.symm y i).ofLp a = y.ofLp (i, a) := by rfl

@[simp]
theorem flatTrajEquiv_forwardTraj {d : ℕ} {Ω : Type*}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (N : ℕ) (ω : Ω) :
    flatTrajEquiv d N (forwardTraj X N ω) = flatTraj X N ω := by
  ext ⟨i, a⟩; simp

@[simp]
theorem flatTrajEquiv_symm_flatTraj {d : ℕ} {Ω : Type*}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (N : ℕ) (ω : Ω) :
    (flatTrajEquiv d N).symm (flatTraj X N ω) = forwardTraj X N ω := by
  ext i a; simp

/-- Measurability of the flattened trajectory `flatTraj X N` when all coordinates `X n` are
measurable. -/
theorem measurable_flatTraj {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ n : ℕ, Measurable (X n)) (N : ℕ) :
    Measurable (flatTraj X N) := by
  have hfwd : Measurable (forwardTraj X N) :=
    Measurable.of_eval fun i ↦ by simpa [forwardTraj_apply] using hX i.1
  have heq : flatTraj X N = (flatTrajEquiv d N) ∘ forwardTraj X N := by
    funext ω; exact (flatTrajEquiv_forwardTraj X N ω).symm
  rw [heq]
  exact (flatTrajEquiv d N).continuous.measurable.comp hfwd

private def flatInnov {d : ℕ} {Ω : Type*}
    (X₀ : Ω → EuclideanSpace ℝ (Fin d)) (G : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (N : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin N × Fin d) :=
  WithLp.toLp 2 fun p ↦ if p.1.1 = 0 then (X₀ ω).ofLp p.2 else (G (p.1.1 - 1) ω).ofLp p.2

private theorem measurable_flatInnov {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)} {G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀ : Measurable X₀) (hG : ∀ n, Measurable (G n)) (N : ℕ) :
    Measurable (flatInnov X₀ G N) := by
  let ec := (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable
  refine (EuclideanSpace.equiv (Fin N × Fin d) ℝ).symm.continuous.measurable.comp ?_
  refine Measurable.of_eval fun p ↦ ?_
  by_cases hp : p.1.1 = 0
  · simp only [hp, ↓reduceIte]; exact (measurable_pi_apply p.2).comp (ec.comp hX₀)
  · simp only [hp, ↓reduceIte]; exact (measurable_pi_apply p.2).comp (ec.comp (hG (p.1.1 - 1)))

private theorem state_eq_sum_innov {d : ℕ} {Ω : Type*} {S : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hrec : ∀ (n : ℕ) (ω : Ω), X (n + 1) ω = S.toEuclideanLin (X n ω) + G n ω)
    (n : ℕ) (ω : Ω) :
    X n ω = (S ^ n).toEuclideanLin (X 0 ω) +
      ∑ k ∈ Finset.range n, (S ^ (n - 1 - k)).toEuclideanLin (G k ω) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [hrec n ω, ih, map_add, map_sum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self,
      pow_zero]
    have hpow0 : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (G n ω) = G n ω := by simp
    have hpowX : S.toEuclideanLin ((S ^ n).toEuclideanLin (X 0 ω)) =
        (S ^ (n + 1)).toEuclideanLin (X 0 ω) := by
      rw [pow_succ', ← LinearMap.comp_apply, ← Matrix.toLpLin_mul]
    have hsum : (∑ x ∈ Finset.range n,
          S.toEuclideanLin ((S ^ (n - 1 - x)).toEuclideanLin (G x ω))) =
        ∑ x ∈ Finset.range n, (S ^ (n - x)).toEuclideanLin (G x ω) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt : k < n := Finset.mem_range.mp hk
      have hsub : n - k = (n - 1 - k) + 1 := by omega
      rw [hsub, pow_succ', ← LinearMap.comp_apply, ← Matrix.toLpLin_mul]
    rw [hpowX, hsum, hpow0, add_assoc]

private theorem flatTraj_eq_trajPropMatrix_flatInnov {d : ℕ} {Ω : Type*}
    {S : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hrec : ∀ (n : ℕ) (ω : Ω), X (n + 1) ω = S.toEuclideanLin (X n ω) + G n ω)
    (N : ℕ) (ω : Ω) :
    flatTraj X N ω = (trajPropMatrix S N).toEuclideanLin (flatInnov (X 0) G N ω) := by
  ext ⟨i, a⟩
  rw [flatTraj_apply, state_eq_sum_innov hrec i.1 ω]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    trajPropMatrix_apply, flatInnov, WithLp.ofLp_add, WithLp.ofLp_sum, Pi.add_apply,
    Finset.sum_apply]
  have hsplit : (∑ j : Fin N, ∑ b : Fin d,
      (if j.1 ≤ i.1 then (S ^ (i.1 - j.1)) a b else 0) *
        (if j.1 = 0 then (X 0 ω).ofLp b else (G (j.1 - 1) ω).ofLp b)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 ≤ i.1),
        ∑ b : Fin d, (S ^ (i.1 - j.1)) a b *
          (if j.1 = 0 then (X 0 ω).ofLp b else (G (j.1 - 1) ω).ofLp b) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j.1 ≤ i.1 <;> simp [hji]
  rw [hsplit]
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le i.1) i.2
  have hi0_mem : (⟨0, hNpos⟩ : Fin N) ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 ≤ i.1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le i.1⟩
  rw [← Finset.add_sum_erase _ _ hi0_mem]
  congr 1
  · refine Finset.sum_bij (fun k hk ↦ (⟨k + 1, by
        have := Finset.mem_range.mp hk; omega⟩ : Fin N)) ?_ ?_ ?_ ?_
    · intro k hk
      have hklt : k < i.1 := Finset.mem_range.mp hk
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
      intro h; exact Nat.succ_ne_zero k (congrArg Fin.val h)
    · intro k₁ _ k₂ _ heq
      have hv := congrArg Fin.val heq
      dsimp at hv
      omega
    · intro j hj
      rcases Finset.mem_erase.mp hj with ⟨hne, hfilt⟩
      have hle : j.1 ≤ i.1 := (Finset.mem_filter.mp hfilt).2
      have hjpos : 0 < j.1 := Nat.pos_of_ne_zero fun hz ↦ hne (Fin.ext hz)
      exact ⟨j.1 - 1, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
    · intro k hk
      have hklt : k < i.1 := Finset.mem_range.mp hk
      have hsub : i.1 - (k + 1) = i.1 - 1 - k := by omega
      simp [hsub]

private theorem hasLaw_flatInnov {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosSemidef)
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)} {G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀_meas : Measurable X₀) (hG_meas : ∀ n, Measurable (G n))
    (hX₀_law : HasLaw X₀ (multivariateGaussian 0 S₀) P)
    (hG_law : ∀ n, HasLaw (G n) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hG_indep : iIndepFun G P)
    (hXG_indep : IndepFun X₀ (fun ω n ↦ G n ω) P) (N : ℕ) :
    HasLaw (flatInnov X₀ G N) (multivariateGaussian 0 (trajInnovCov S₀ N)) P := by
  let hmeas := measurable_flatInnov hX₀_meas hG_meas N
  refine ⟨hmeas.aemeasurable, ?_⟩
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_multivariateGaussian (posSemidef_trajInnovCov hS₀ N) t, charFun_apply,
    integral_map hmeas.aemeasurable (by fun_prop)]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have ht0 : t.ofLp ⬝ᵥ trajInnovCov S₀ 0 *ᵥ t.ofLp = 0 := by simp [dotProduct]
    have hin0 : ∀ ω, inner ℝ (flatInnov X₀ G 0 ω) t = 0 := fun ω ↦ by simp [PiLp.inner_apply]
    rw [ht0]; simp [hin0]
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hNpos.ne'
    let t₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun a ↦ t.ofLp (0, a)
    let tG : Fin M → EuclideanSpace ℝ (Fin d) :=
      fun m ↦ WithLp.toLp 2 fun a ↦ t.ofLp (m.succ, a)
    have hinner : ∀ ω : Ω, inner ℝ (flatInnov X₀ G (M + 1) ω) t =
        inner ℝ (X₀ ω) t₀ + ∑ m : Fin M, inner ℝ (G m.1 ω) (tG m) := by
      intro ω
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
      rw [Fin.sum_univ_succ]
      congr 1
    let Gm : Ω → Fin M → EuclideanSpace ℝ (Fin d) := fun ω m ↦ G m.1 ω
    have hGm_meas : Measurable Gm := Measurable.of_eval fun m ↦ hG_meas m.1
    have hXGm : IndepFun X₀ Gm P := by
      have hproj : Measurable (fun (y : ℕ → EuclideanSpace ℝ (Fin d)) (m : Fin M) ↦ y m.1) :=
        Measurable.of_eval fun m ↦ measurable_pi_apply m.1
      exact hXG_indep.comp measurable_id hproj
    have hGm_indep : iIndepFun (fun m : Fin M ↦ G m.1) P :=
      hG_indep.precomp (fun m₁ m₂ h ↦ Fin.ext h)
    have hGm_map : P.map Gm =
        Measure.pi (fun _ : Fin M ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      have hpi := (iIndepFun_iff_map_fun_eq_pi_map (f := fun m : Fin M ↦ G m.1)
        (fun m ↦ (hG_meas m.1).aemeasurable)).mp hGm_indep
      change P.map Gm = Measure.pi fun m : Fin M ↦ P.map (G m.1) at hpi
      rw [hpi]
      congr 1; funext m; exact (hG_law m.1).map_eq
    have hprod_map : P.map (fun ω ↦ (X₀ ω, Gm ω)) =
        (multivariateGaussian 0 S₀).prod
          (Measure.pi fun _ : Fin M ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hX₀_meas.aemeasurable hGm_meas.aemeasurable).mp
        hXGm, hX₀_law.map_eq, hGm_map]
    let f₁ : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ Complex.exp (↑(inner ℝ x t₀) * Complex.I)
    let f₂ : (Fin M → EuclideanSpace ℝ (Fin d)) → ℂ :=
      fun y ↦ Complex.exp (↑(∑ m : Fin M, inner ℝ (y m) (tG m)) * Complex.I)
    have hint_eq : (∫ ω, Complex.exp (↑(inner ℝ (flatInnov X₀ G (M + 1) ω) t) * Complex.I) ∂P) =
        ∫ z, f₁ z.1 * f₂ z.2 ∂P.map (fun ω ↦ (X₀ ω, Gm ω)) := by
      rw [integral_map (hX₀_meas.prodMk hGm_meas).aemeasurable (by fun_prop)]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp [f₁, f₂, Gm]
      rw [hinner ω, Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [hint_eq, hprod_map, integral_prod_mul f₁ f₂]
    have hf₁ : (∫ x, f₁ x ∂multivariateGaussian 0 S₀) =
        Complex.exp (-↑(t₀.ofLp ⬝ᵥ S₀ *ᵥ t₀.ofLp) / 2) := by
      have hc := charFun_multivariateGaussian (μ := 0) hS₀ t₀
      rw [charFun_apply] at hc
      simpa [f₁, neg_div] using hc
    have hf₂ : (∫ y, f₂ y ∂Measure.pi fun _ : Fin M ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) =
        ∏ m : Fin M, Complex.exp (-↑(‖tG m‖ ^ 2) / 2) := by
      let μm : Fin M → Measure (EuclideanSpace ℝ (Fin d)) :=
        fun _ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
      have hcf := charFun_pi (μ := μm) (WithLp.toLp 2 tG)
      rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)] at hcf
      have hlhs : (∫ x, Complex.exp
            (↑(inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 tG)) * Complex.I) ∂Measure.pi μm) =
          ∫ y, f₂ y ∂Measure.pi μm := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        simp [PiLp.inner_apply, f₂]
      rw [← hlhs, hcf]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      simpa [μm] using charFun_stdGaussian (tG m)
    rw [hf₁, hf₂, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    have hquad : t.ofLp ⬝ᵥ trajInnovCov S₀ (M + 1) *ᵥ t.ofLp =
        t₀.ofLp ⬝ᵥ S₀ *ᵥ t₀.ofLp + ∑ m : Fin M, ‖tG m‖ ^ 2 := by
      have h := inner_trajInnovCov_toEuclideanLin S₀ (M + 1) t
      rw [Fin.sum_univ_succ, ite_eq_left (Fin.val_zero (M + 1))] at h
      have h1 : inner ℝ t ((trajInnovCov S₀ (M + 1)).toEuclideanLin t) =
          t.ofLp ⬝ᵥ trajInnovCov S₀ (M + 1) *ᵥ t.ofLp := by
        simp only [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, RCLike.inner_apply,
          conj_trivial]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have h2 : inner ℝ t₀ (S₀.toEuclideanLin t₀) = t₀.ofLp ⬝ᵥ S₀ *ᵥ t₀.ofLp := by
        simp only [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, RCLike.inner_apply,
          conj_trivial]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [← h1, h, h2]
      congr 1
    rw [hquad]
    push_cast
    have hsum_div : (∑ x : Fin M, -(↑‖tG x‖ ^ 2 : ℂ) / 2) =
        -(∑ x : Fin M, (↑‖tG x‖ ^ 2 : ℂ)) / 2 := by
      rw [← Finset.sum_div, Finset.sum_neg_distrib]
    rw [hsum_div]
    ring

/-- For any centered Gauss–Markov chain `X` with positive-semidefinite initial covariance `S₀`, the
flattened `N`-step trajectory `flatTraj X N` has centered multivariate Gaussian law with covariance
`trajectoryCovGen S S₀ N`. -/
theorem hasLaw_flatTraj {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS₀ : S₀.PosSemidef) (N : ℕ) :
    HasLaw (flatTraj X N) (multivariateGaussian 0 (trajectoryCovGen S S₀ N)) P := by
  obtain ⟨G, hG_meas, hG_law, hG_indep, hXG_indep, hrec⟩ := hchain.exists_innovation
  have hZ := hasLaw_flatInnov hS₀ (hchain.measurable_X 0) hG_meas hchain.hasLaw_zero
    hG_law hG_indep hXG_indep N
  have hmeas_prop : Measurable (fun z : EuclideanSpace ℝ (Fin N × Fin d) ↦
      (trajPropMatrix S N).toEuclideanLin z + 0) :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (trajPropMatrix S N)).continuous.add
      continuous_const).measurable
  refine ⟨(measurable_flatTraj hchain.measurable_X N).aemeasurable, ?_⟩
  have hfun : flatTraj X N = (fun z ↦ (trajPropMatrix S N).toEuclideanLin z + 0) ∘
      flatInnov (X 0) G N := by
    funext ω
    simp [flatTraj_eq_trajPropMatrix_flatInnov hrec N ω]
  rw [hfun, ← Measure.map_map hmeas_prop (measurable_flatInnov (hchain.measurable_X 0) hG_meas N),
    hZ.map_eq, map_affine_multivariateGaussian 0 (posSemidef_trajInnovCov hS₀ N)
      (trajPropMatrix S N) 0]
  simp [trajectoryCovGen_def]

end FlatTrajectoryLaw

/-! ### 2. Path-Law Mutual Absolute Continuity, Quadratic Entropy Production, and Reversibility -/

section PathLawsAndEntropyProduction

private def flatRevEquiv (d N : ℕ) :
    EuclideanSpace ℝ (Fin N × Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N × Fin d) where
  toFun z := WithLp.toLp 2 fun p ↦ z.ofLp (Fin.rev p.1, p.2)
  invFun z := WithLp.toLp 2 fun p ↦ z.ofLp (Fin.rev p.1, p.2)
  left_inv z := by ext ⟨i, a⟩; simp
  right_inv z := by ext ⟨i, a⟩; simp
  map_add' x y := by ext ⟨i, a⟩; rfl
  map_smul' c x := by ext ⟨i, a⟩; rfl
  norm_map' z := by
    have hsq : ‖(WithLp.toLp 2 fun p : Fin N × Fin d ↦
        z.ofLp (Fin.rev p.1, p.2) : EuclideanSpace ℝ (Fin N × Fin d))‖ ^ 2 = ‖z‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      exact Equiv.sum_comp Fin.revPerm (fun i ↦ ∑ b : Fin d, ‖z.ofLp (i, b)‖ ^ 2)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem flatTrajEquiv_symm_flatRevEquiv_flatTraj {d : ℕ} {Ω : Type*}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (N : ℕ) (ω : Ω) :
    (flatTrajEquiv d N).symm (flatRevEquiv d N (flatTraj X N ω)) = reverseTraj X N ω := by
  ext i a; simp [flatRevEquiv]

private theorem flatRevEquiv_flatTrajEquiv {d N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    flatRevEquiv d N (flatTrajEquiv d N x) = flatTrajEquiv d N (fun i ↦ x (Fin.rev i)) := by
  ext ⟨i, a⟩; rfl

private def flatRefMeasure (d N : ℕ) : Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
  (volume : Measure (EuclideanSpace ℝ (Fin N × Fin d))).map (flatTrajEquiv d N).symm

private theorem forwardTrajLaw_eq_withDensity {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS₀ : S₀.PosDef) (N : ℕ) :
    forwardTrajLaw X P N =
      (flatRefMeasure d N).withDensity
        (fun x ↦ multivariateGaussianPDF 0 (trajectoryCovGen S S₀ N) (flatTrajEquiv d N x)) := by
  let e : EuclideanSpace ℝ (Fin N × Fin d) ≃ᵐ (Fin N → EuclideanSpace ℝ (Fin d)) :=
    (flatTrajEquiv d N).symm.toHomeomorph.toMeasurableEquiv
  have hlaw := hasLaw_flatTraj hchain hS₀.posSemidef N
  have hf : forwardTraj X N = e ∘ flatTraj X N := by
    funext ω; exact (flatTrajEquiv_symm_flatTraj X N ω).symm
  rw [forwardTrajLaw_def, hf, ← Measure.map_map e.measurable
    (measurable_flatTraj hchain.measurable_X N), hlaw.map_eq,
    multivariateGaussian_eq_withDensity (posDef_trajectoryCovGen S hS₀ N) 0,
    e.map_withDensity]
  rfl

private theorem reverseTrajLaw_eq_withDensity {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS₀ : S₀.PosDef) (N : ℕ) :
    reverseTrajLaw X P N =
      (flatRefMeasure d N).withDensity
        (fun x ↦ multivariateGaussianPDF 0 (trajectoryCovGen S S₀ N)
          (flatRevEquiv d N (flatTrajEquiv d N x))) := by
  let e : EuclideanSpace ℝ (Fin N × Fin d) ≃ᵐ (Fin N → EuclideanSpace ℝ (Fin d)) :=
    (flatTrajEquiv d N).symm.toHomeomorph.toMeasurableEquiv
  let r : EuclideanSpace ℝ (Fin N × Fin d) ≃ᵐ EuclideanSpace ℝ (Fin N × Fin d) :=
    (flatRevEquiv d N).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hr_vol : (volume : Measure (EuclideanSpace ℝ (Fin N × Fin d))).map r = volume :=
    (flatRevEquiv d N).measurePreserving.map_eq
  have hlaw := hasLaw_flatTraj hchain hS₀.posSemidef N
  have hrev_fun : reverseTraj X N = e ∘ r ∘ flatTraj X N := by
    funext ω; exact (flatTrajEquiv_symm_flatRevEquiv_flatTraj X N ω).symm
  rw [reverseTrajLaw_def, hrev_fun,
    ← Measure.map_map e.measurable (r.measurable.comp (measurable_flatTraj hchain.measurable_X N)),
    ← Measure.map_map r.measurable (measurable_flatTraj hchain.measurable_X N),
    hlaw.map_eq, multivariateGaussian_eq_withDensity (posDef_trajectoryCovGen S hS₀ N) 0,
    r.map_withDensity, hr_vol, e.map_withDensity]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  have hr_symm : ∀ z, r.symm z = flatRevEquiv d N z := fun _ ↦ rfl
  simp [e, hr_symm]

/-- Direct and time-reversed finite-horizon path laws of a centered Gauss–Markov chain with
positive-definite initial covariance `S₀` satisfy `μ_N^+ ≪ μ_N^-`. -/
theorem forwardTrajLaw_ac_reverseTrajLaw {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS₀ : S₀.PosDef) (N : ℕ) :
    forwardTrajLaw X P N ≪ reverseTrajLaw X P N := by
  have hdet : 0 < (trajectoryCovGen S S₀ N).det := (posDef_trajectoryCovGen S hS₀ N).det_pos
  let f : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦
    multivariateGaussianPDFReal 0 (trajectoryCovGen S S₀ N) (flatTrajEquiv d N x)
  let g : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦
    multivariateGaussianPDFReal 0 (trajectoryCovGen S S₀ N)
      (flatRevEquiv d N (flatTrajEquiv d N x))
  have hf_meas : Measurable f :=
    (measurable_multivariateGaussianPDFReal 0 (trajectoryCovGen S S₀ N)).comp
      (flatTrajEquiv d N).continuous.measurable
  have hg_meas : Measurable g :=
    (measurable_multivariateGaussianPDFReal 0 (trajectoryCovGen S S₀ N)).comp
      ((flatRevEquiv d N).continuous.measurable.comp (flatTrajEquiv d N).continuous.measurable)
  have hg_pos : ∀ x, 0 < g x := fun x ↦ multivariateGaussianPDFReal_pos hdet 0 _
  rw [forwardTrajLaw_eq_withDensity hchain hS₀ N, reverseTrajLaw_eq_withDensity hchain hS₀ N]
  have h1 : (flatRefMeasure d N).withDensity
      (fun x ↦ multivariateGaussianPDF 0 (trajectoryCovGen S S₀ N) (flatTrajEquiv d N x)) ≪
      flatRefMeasure d N := withDensity_absolutelyContinuous _ _
  have h2 : flatRefMeasure d N ≪ (flatRefMeasure d N).withDensity
      (fun x ↦ ENNReal.ofReal (g x)) :=
    absolutelyContinuous_withDensity_ofReal hg_meas.aemeasurable (.of_forall hg_pos)
  simpa only [multivariateGaussianPDF_def, g] using h1.trans h2

/-- Reverse absolute continuity `μ_N^- ≪ μ_N^+` for a centered Gauss–Markov chain with
positive-definite initial covariance `S₀`. -/
theorem reverseTrajLaw_ac_forwardTrajLaw {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS₀ : S₀.PosDef) (N : ℕ) :
    reverseTrajLaw X P N ≪ forwardTrajLaw X P N := by
  have hdet : 0 < (trajectoryCovGen S S₀ N).det := (posDef_trajectoryCovGen S hS₀ N).det_pos
  let f : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦
    multivariateGaussianPDFReal 0 (trajectoryCovGen S S₀ N) (flatTrajEquiv d N x)
  have hf_meas : Measurable f :=
    (measurable_multivariateGaussianPDFReal 0 (trajectoryCovGen S S₀ N)).comp
      (flatTrajEquiv d N).continuous.measurable
  have hf_pos : ∀ x, 0 < f x := fun x ↦ multivariateGaussianPDFReal_pos hdet 0 _
  rw [forwardTrajLaw_eq_withDensity hchain hS₀ N, reverseTrajLaw_eq_withDensity hchain hS₀ N]
  have h1 : (flatRefMeasure d N).withDensity
      (fun x ↦ multivariateGaussianPDF 0 (trajectoryCovGen S S₀ N)
        (flatRevEquiv d N (flatTrajEquiv d N x))) ≪
      flatRefMeasure d N := withDensity_absolutelyContinuous _ _
  have h2 : flatRefMeasure d N ≪ (flatRefMeasure d N).withDensity
      (fun x ↦ ENNReal.ofReal (f x)) :=
    absolutelyContinuous_withDensity_ofReal hf_meas.aemeasurable (.of_forall hf_pos)
  simpa only [multivariateGaussianPDF_def, f] using h1.trans h2

private theorem trajDiffMatrix_slice_succ {d N : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin N × Fin d)) (k : Fin (N - 1)) :
    (WithLp.toLp 2 fun a ↦ ((trajDiffMatrix S N).toEuclideanLin v).ofLp
      (⟨k.1 + 1, by omega⟩, a) : EuclideanSpace ℝ (Fin d)) =
      (WithLp.toLp 2 fun a ↦ v.ofLp (⟨k.1 + 1, by omega⟩, a)) -
        S.toEuclideanLin (WithLp.toLp 2 fun a ↦ v.ofLp (⟨k.1, by omega⟩, a)) := by
  let i₁ : Fin N := ⟨k.1 + 1, by omega⟩
  let i₀ : Fin N := ⟨k.1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
  ext a
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    WithLp.ofLp_sub, Pi.sub_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ i₀⟩)]
  have hrest : (∑ j ∈ (Finset.univ.erase i₁).erase i₀,
      ∑ b : Fin d, trajDiffMatrix S N (i₁, a) (j, b) * v.ofLp (j, b)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    have hj0 : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    have hj1 : j ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have h1 : i₁.1 ≠ j.1 := fun h ↦ hj1 (Fin.ext h.symm)
    have h0 : ¬ j.1 + 1 = i₁.1 := fun h ↦ hj0 (Fin.ext (by dsimp [i₀, i₁] at h ⊢; omega))
    simp only [trajDiffMatrix_apply, h1, h0, ↓reduceIte, zero_mul]
  rw [hrest, add_zero]
  have ht1 : (∑ b : Fin d, trajDiffMatrix S N (i₁, a) (i₁, b) * v.ofLp (i₁, b)) =
      v.ofLp (i₁, a) := by
    rw [Finset.sum_eq_single a]
    · simp [trajDiffMatrix_apply]
    · intro b _ hba; simp [trajDiffMatrix_apply, hba.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have ht0 : (∑ b : Fin d, trajDiffMatrix S N (i₁, a) (i₀, b) * v.ofLp (i₀, b)) =
      - ∑ b : Fin d, S a b * v.ofLp (i₀, b) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have h1 : i₁.1 ≠ i₀.1 := by dsimp [i₀, i₁]; omega
    have h0 : i₀.1 + 1 = i₁.1 := rfl
    simp only [trajDiffMatrix_apply, h1, h0, ↓reduceIte, neg_mul]
  rw [ht1, ht0, sub_eq_add_neg]

private theorem inner_inv_trajectoryCovGen_eq_sum {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) {N : ℕ} (hN : 1 ≤ N)
    (v : EuclideanSpace ℝ (Fin N × Fin d)) :
    inner ℝ v ((trajectoryCovGen S S₀ N)⁻¹.toEuclideanLin v) =
      inner ℝ (WithLp.toLp 2 fun a ↦ v.ofLp (⟨0, hN⟩, a))
        (S₀⁻¹.toEuclideanLin (WithLp.toLp 2 fun a ↦ v.ofLp (⟨0, hN⟩, a))) +
      ∑ k : Fin (N - 1),
        ‖(WithLp.toLp 2 fun a ↦ v.ofLp (⟨k.1 + 1, by omega⟩, a) : EuclideanSpace ℝ (Fin d)) -
          S.toEuclideanLin (WithLp.toLp 2 fun a ↦ v.ofLp (⟨k.1, by omega⟩, a))‖ ^ 2 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  let ζ := (trajDiffMatrix S (M + 1)).toEuclideanLin v
  have hfac : inner ℝ v ((trajectoryCovGen S S₀ (M + 1))⁻¹.toEuclideanLin v) =
      inner ℝ ζ ((trajInnovCov S₀⁻¹ (M + 1)).toEuclideanLin ζ) := by
    have h := Matrix.inner_toEuclideanLin_toEuclideanLin (trajDiffMatrix S (M + 1))
      (trajInnovCov S₀⁻¹ (M + 1)) v
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← inv_trajectoryCovGen_eq S hS₀ (M + 1)] at h
    exact h.symm
  rw [hfac, inner_trajInnovCov_toEuclideanLin, Fin.sum_univ_succ,
    ite_eq_left (Fin.val_zero (M + 1))]
  congr 1
  · have h0 : (WithLp.toLp 2 fun a ↦ ζ.ofLp (0, a) : EuclideanSpace ℝ (Fin d)) =
        WithLp.toLp 2 fun a ↦ v.ofLp (0, a) := by
      ext a
      simp only [ζ, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single a]
        · simp [trajDiffMatrix_apply]
        · intro b _ hba; simp [trajDiffMatrix_apply, hba.symm]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro j _ hj0
        have h0j : (0 : ℕ) ≠ j.1 := fun h ↦ hj0 (Fin.ext h.symm)
        have hsucc : ¬ j.1 + 1 = 0 := by omega
        exact Finset.sum_eq_zero fun b _ ↦ by
          simp only [trajDiffMatrix_apply, Fin.val_zero, h0j, hsucc, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h0]; rfl
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm0 : (m.succ : ℕ) ≠ 0 := by simp
    rw [ite_eq_right hm0]
    have hm : (WithLp.toLp 2 fun a ↦ ζ.ofLp (m.succ, a) : EuclideanSpace ℝ (Fin d)) =
        (WithLp.toLp 2 fun a ↦ v.ofLp (⟨m.1 + 1, by omega⟩, a)) -
          S.toEuclideanLin (WithLp.toLp 2 fun a ↦ v.ofLp (⟨m.1, by omega⟩, a)) :=
      trajDiffMatrix_slice_succ S v m
    rw [hm]

private theorem inner_transpose_toEuclideanLin {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x (Aᵀ.toEuclideanLin y) = inner ℝ (A.toEuclideanLin x) y := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, conj_trivial, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private theorem log_div_pdf_eq_quadratic {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) {N : ℕ} (hN : 1 ≤ N)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    Real.log (multivariateGaussianPDFReal 0 (trajectoryCovGen S S₀ N) (flatTrajEquiv d N x) /
        multivariateGaussianPDFReal 0 (trajectoryCovGen S S₀ N)
          (flatRevEquiv d N (flatTrajEquiv d N x))) =
      (1 / 2 : ℝ) * inner ℝ (x ⟨0, hN⟩) ((eprLeft S S₀).toEuclideanLin (x ⟨0, hN⟩)) +
        (1 / 2 : ℝ) * inner ℝ (x ⟨N - 1, by omega⟩)
          ((eprRight S S₀).toEuclideanLin (x ⟨N - 1, by omega⟩)) +
        ∑ k : Fin (N - 1), inner ℝ (x ⟨k.1 + 1, by omega⟩)
          ((eprCross S).toEuclideanLin (x ⟨k.1, by omega⟩)) := by
  let covN := trajectoryCovGen S S₀ N
  have hdet : 0 < covN.det := (posDef_trajectoryCovGen S hS₀ N).det_pos
  let y := flatTrajEquiv d N x
  let yr := flatRevEquiv d N y
  have hdiv : multivariateGaussianPDFReal 0 covN y / multivariateGaussianPDFReal 0 covN yr =
      Real.exp ((inner ℝ yr (covN⁻¹.toEuclideanLin yr) -
        inner ℝ y (covN⁻¹.toEuclideanLin y)) / 2) := by
    rw [multivariateGaussianPDFReal_def]
    dsimp only
    simp only [sub_zero]
    set c : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin N × Fin d) : ℝ) / 2) *
      covN.det ^ (-(1 : ℝ) / 2)
    have hc_pos : 0 < c := by positivity
    rw [mul_div_mul_left _ _ hc_pos.ne', ← Real.exp_sub]
    congr 1; ring
  rw [hdiv, Real.log_exp]
  have hy := inner_inv_trajectoryCovGen_eq_sum S hS₀ hN y
  have hyr := inner_inv_trajectoryCovGen_eq_sum S hS₀ hN yr
  have hy0 : (WithLp.toLp 2 fun a ↦ y.ofLp (⟨0, hN⟩, a) : EuclideanSpace ℝ (Fin d)) =
      x ⟨0, hN⟩ := by ext a; rfl
  have hyr0 : (WithLp.toLp 2 fun a ↦ yr.ofLp (⟨0, hN⟩, a) : EuclideanSpace ℝ (Fin d)) =
      x ⟨N - 1, by omega⟩ := by
    have hidx : Fin.rev (⟨0, hN⟩ : Fin N) = ⟨N - 1, by omega⟩ := by
      apply Fin.ext; simp [Fin.val_rev]
    ext a
    change (x (Fin.rev ⟨0, hN⟩)).ofLp a = (x ⟨N - 1, by omega⟩).ofLp a
    rw [hidx]
  have hsum_rev : (∑ k : Fin (N - 1),
      ‖(WithLp.toLp 2 fun a ↦ yr.ofLp (⟨k.1 + 1, by omega⟩, a) : EuclideanSpace ℝ (Fin d)) -
        S.toEuclideanLin (WithLp.toLp 2 fun a ↦ yr.ofLp (⟨k.1, by omega⟩, a))‖ ^ 2) =
      ∑ k : Fin (N - 1),
        ‖x ⟨k.1, by omega⟩ - S.toEuclideanLin (x ⟨k.1 + 1, by omega⟩)‖ ^ 2 := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Fin.revPerm_apply]
    have hk1_idx : Fin.rev (⟨(Fin.rev k).1 + 1, by omega⟩ : Fin N) = ⟨k.1, by omega⟩ := by
      apply Fin.ext; simp [Fin.val_rev]; omega
    have hk0_idx : Fin.rev (⟨(Fin.rev k).1, by omega⟩ : Fin N) = ⟨k.1 + 1, by omega⟩ := by
      apply Fin.ext; simp [Fin.val_rev]; omega
    have hk1 : (WithLp.toLp 2 fun a ↦ yr.ofLp (⟨(Fin.rev k).1 + 1, by omega⟩, a) :
        EuclideanSpace ℝ (Fin d)) = x ⟨k.1, by omega⟩ := by
      ext a
      change (x (Fin.rev ⟨(Fin.rev k).1 + 1, by omega⟩)).ofLp a = (x ⟨k.1, by omega⟩).ofLp a
      rw [hk1_idx]
    have hk0 : (WithLp.toLp 2 fun a ↦ yr.ofLp (⟨(Fin.rev k).1, by omega⟩, a) :
        EuclideanSpace ℝ (Fin d)) = x ⟨k.1 + 1, by omega⟩ := by
      ext a
      change (x (Fin.rev ⟨(Fin.rev k).1, by omega⟩)).ofLp a = (x ⟨k.1 + 1, by omega⟩).ofLp a
      rw [hk0_idx]
    rw [hk1, hk0]
  have hsum_fwd : (∑ k : Fin (N - 1),
      ‖(WithLp.toLp 2 fun a ↦ y.ofLp (⟨k.1 + 1, by omega⟩, a) : EuclideanSpace ℝ (Fin d)) -
        S.toEuclideanLin (WithLp.toLp 2 fun a ↦ y.ofLp (⟨k.1, by omega⟩, a))‖ ^ 2) =
      ∑ k : Fin (N - 1),
        ‖x ⟨k.1 + 1, by omega⟩ - S.toEuclideanLin (x ⟨k.1, by omega⟩)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : (WithLp.toLp 2 fun a ↦ y.ofLp (⟨k.1 + 1, by omega⟩, a) :
        EuclideanSpace ℝ (Fin d)) = x ⟨k.1 + 1, by omega⟩ := by ext a; rfl
    have hk0 : (WithLp.toLp 2 fun a ↦ y.ofLp (⟨k.1, by omega⟩, a) :
        EuclideanSpace ℝ (Fin d)) = x ⟨k.1, by omega⟩ := by ext a; rfl
    rw [hk1, hk0]
  rw [hy, hyr, hy0, hyr0, hsum_rev, hsum_fwd]
  have hstep_diff : ∀ k : Fin (N - 1),
      ‖x ⟨k.1, by omega⟩ - S.toEuclideanLin (x ⟨k.1 + 1, by omega⟩)‖ ^ 2 -
        ‖x ⟨k.1 + 1, by omega⟩ - S.toEuclideanLin (x ⟨k.1, by omega⟩)‖ ^ 2 =
      (‖x ⟨k.1, by omega⟩‖ ^ 2 - ‖x ⟨k.1 + 1, by omega⟩‖ ^ 2) +
        (inner ℝ (x ⟨k.1 + 1, by omega⟩) ((Sᵀ * S).toEuclideanLin (x ⟨k.1 + 1, by omega⟩)) -
          inner ℝ (x ⟨k.1, by omega⟩) ((Sᵀ * S).toEuclideanLin (x ⟨k.1, by omega⟩))) +
        2 * inner ℝ (x ⟨k.1 + 1, by omega⟩) ((eprCross S).toEuclideanLin (x ⟨k.1, by omega⟩)) := by
    intro k
    set u := x ⟨k.1, by omega⟩
    set v := x ⟨k.1 + 1, by omega⟩
    rw [norm_sub_sq_real, norm_sub_sq_real]
    have hSu : ‖S.toEuclideanLin u‖ ^ 2 = inner ℝ u ((Sᵀ * S).toEuclideanLin u) := by
      rw [← real_inner_self_eq_norm_sq, ← inner_transpose_toEuclideanLin, ← LinearMap.comp_apply,
        ← Matrix.toLpLin_mul]
    have hSv : ‖S.toEuclideanLin v‖ ^ 2 = inner ℝ v ((Sᵀ * S).toEuclideanLin v) := by
      rw [← real_inner_self_eq_norm_sq, ← inner_transpose_toEuclideanLin, ← LinearMap.comp_apply,
        ← Matrix.toLpLin_mul]
    have hcross : inner ℝ u (S.toEuclideanLin v) = inner ℝ v (Sᵀ.toEuclideanLin u) := by
      rw [inner_transpose_toEuclideanLin, real_inner_comm]
    have hepr : inner ℝ v ((eprCross S).toEuclideanLin u) =
        inner ℝ v (S.toEuclideanLin u) - inner ℝ v (Sᵀ.toEuclideanLin u) := by
      rw [eprCross_def, map_sub, LinearMap.sub_apply, inner_sub_right]
    rw [hSu, hSv, hcross, hepr]
    ring
  have hsum_sub : (∑ k : Fin (N - 1),
        ‖x ⟨k.1, by omega⟩ - S.toEuclideanLin (x ⟨k.1 + 1, by omega⟩)‖ ^ 2) -
      (∑ k : Fin (N - 1),
        ‖x ⟨k.1 + 1, by omega⟩ - S.toEuclideanLin (x ⟨k.1, by omega⟩)‖ ^ 2) =
      (‖x ⟨0, hN⟩‖ ^ 2 - ‖x ⟨N - 1, by omega⟩‖ ^ 2) +
        (inner ℝ (x ⟨N - 1, by omega⟩) ((Sᵀ * S).toEuclideanLin (x ⟨N - 1, by omega⟩)) -
          inner ℝ (x ⟨0, hN⟩) ((Sᵀ * S).toEuclideanLin (x ⟨0, hN⟩))) +
        2 * ∑ k : Fin (N - 1),
          inner ℝ (x ⟨k.1 + 1, by omega⟩) ((eprCross S).toEuclideanLin (x ⟨k.1, by omega⟩)) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hstep_diff]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h0pos : 0 < N := hN
    have hN1 : N - 1 < N := by omega
    have htel1 : (∑ k : Fin (N - 1),
        (‖x ⟨k.1, by omega⟩‖ ^ 2 - ‖x ⟨k.1 + 1, by omega⟩‖ ^ 2)) =
        ‖x ⟨0, hN⟩‖ ^ 2 - ‖x ⟨N - 1, by omega⟩‖ ^ 2 := by
      let f : ℕ → ℝ := fun n ↦ if hn : n < N then ‖x ⟨n, hn⟩‖ ^ 2 else 0
      have hf : (∑ k : Fin (N - 1), (‖x ⟨k.1, by omega⟩‖ ^ 2 - ‖x ⟨k.1 + 1, by omega⟩‖ ^ 2)) =
          ∑ k ∈ Finset.range (N - 1), (f k - f (k + 1)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk0 : k.1 < N := by omega
        have hk1 : k.1 + 1 < N := by omega
        simp only [f, hk0, hk1, ↓reduceDIte]
      rw [hf, Finset.sum_range_sub']
      simp only [f, h0pos, hN1, ↓reduceDIte]
    have htel2 : (∑ k : Fin (N - 1),
        (inner ℝ (x ⟨k.1 + 1, by omega⟩) ((Sᵀ * S).toEuclideanLin (x ⟨k.1 + 1, by omega⟩)) -
          inner ℝ (x ⟨k.1, by omega⟩) ((Sᵀ * S).toEuclideanLin (x ⟨k.1, by omega⟩)))) =
        inner ℝ (x ⟨N - 1, by omega⟩) ((Sᵀ * S).toEuclideanLin (x ⟨N - 1, by omega⟩)) -
          inner ℝ (x ⟨0, hN⟩) ((Sᵀ * S).toEuclideanLin (x ⟨0, hN⟩)) := by
      let g : ℕ → ℝ := fun n ↦ if hn : n < N then
        inner ℝ (x ⟨n, hn⟩) ((Sᵀ * S).toEuclideanLin (x ⟨n, hn⟩)) else 0
      have hg : (∑ k : Fin (N - 1),
          (inner ℝ (x ⟨k.1 + 1, by omega⟩) ((Sᵀ * S).toEuclideanLin (x ⟨k.1 + 1, by omega⟩)) -
            inner ℝ (x ⟨k.1, by omega⟩) ((Sᵀ * S).toEuclideanLin (x ⟨k.1, by omega⟩)))) =
          ∑ k ∈ Finset.range (N - 1), (g (k + 1) - g k) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk0 : k.1 < N := by omega
        have hk1 : k.1 + 1 < N := by omega
        simp only [g, hk0, hk1, ↓reduceDIte]
      rw [hg, Finset.sum_range_sub]
      simp only [g, h0pos, hN1, ↓reduceDIte]
    rw [htel1, htel2]
  have hexpr : ∀ u : EuclideanSpace ℝ (Fin d),
      inner ℝ u ((eprLeft S S₀).toEuclideanLin u) =
        ‖u‖ ^ 2 - inner ℝ u (S₀⁻¹.toEuclideanLin u) - inner ℝ u ((Sᵀ * S).toEuclideanLin u) := by
    intro u
    rw [eprLeft_def, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
      inner_sub_right, inner_sub_right, Matrix.toLpLin_one, LinearMap.id_apply,
      real_inner_self_eq_norm_sq]
  have hexprR : ∀ u : EuclideanSpace ℝ (Fin d),
      inner ℝ u ((eprRight S S₀).toEuclideanLin u) =
        inner ℝ u (S₀⁻¹.toEuclideanLin u) + inner ℝ u ((Sᵀ * S).toEuclideanLin u) - ‖u‖ ^ 2 := by
    intro u
    rw [eprRight_def, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
      inner_sub_right, inner_add_right, Matrix.toLpLin_one, LinearMap.id_apply,
      real_inner_self_eq_norm_sq]
  rw [hexpr, hexprR]
  linarith [hsum_sub]

/-- Extended-real quadratic entropy-production identity: for any centered Gauss–Markov chain `X`
with positive-definite initial covariance `S₀` and any horizon `N ≥ 1`,
`entropyProductionRateEReal X P N` agrees `P`-almost surely with `(W_N / N : EReal)`. -/
theorem entropyProductionRateEReal_ae_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS₀ : S₀.PosDef) {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ ω ∂P, entropyProductionRateEReal X P N ω =
      (((quadraticFunctional (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) X N ω /
        (N : ℝ)) : ℝ) : EReal) := by
  have hac : forwardTrajLaw X P N ≪ reverseTrajLaw X P N :=
    forwardTrajLaw_ac_reverseTrajLaw hchain hS₀ N
  have hrev_ac : reverseTrajLaw X P N ≪ forwardTrajLaw X P N :=
    reverseTrajLaw_ac_forwardTrajLaw hchain hS₀ N
  have hdet : 0 < (trajectoryCovGen S S₀ N).det := (posDef_trajectoryCovGen S hS₀ N).det_pos
  let f : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦
    multivariateGaussianPDFReal 0 (trajectoryCovGen S S₀ N) (flatTrajEquiv d N x)
  let g : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦
    multivariateGaussianPDFReal 0 (trajectoryCovGen S S₀ N)
      (flatRevEquiv d N (flatTrajEquiv d N x))
  have hf_meas : Measurable f :=
    (measurable_multivariateGaussianPDFReal 0 (trajectoryCovGen S S₀ N)).comp
      (flatTrajEquiv d N).continuous.measurable
  have hg_meas : Measurable g :=
    (measurable_multivariateGaussianPDFReal 0 (trajectoryCovGen S S₀ N)).comp
      ((flatRevEquiv d N).continuous.measurable.comp (flatTrajEquiv d N).continuous.measurable)
  have hf_pos : ∀ x, 0 < f x := fun x ↦ multivariateGaussianPDFReal_pos hdet 0 _
  have hg_pos : ∀ x, 0 < g x := fun x ↦ multivariateGaussianPDFReal_pos hdet 0 _
  let ratio : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x / g x)
  have hratio_meas : Measurable ratio := (hf_meas.div hg_meas).ennreal_ofReal
  have hμ_eq : forwardTrajLaw X P N = (reverseTrajLaw X P N).withDensity ratio := by
    rw [forwardTrajLaw_eq_withDensity hchain hS₀ N, reverseTrajLaw_eq_withDensity hchain hS₀ N]
    simp only [multivariateGaussianPDF_def]
    change (flatRefMeasure d N).withDensity (fun x ↦ ENNReal.ofReal (f x)) =
      ((flatRefMeasure d N).withDensity (fun x ↦ ENNReal.ofReal (g x))).withDensity ratio
    rw [← withDensity_mul _ hg_meas.ennreal_ofReal hratio_meas]
    refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
    simp only [Pi.mul_apply, ratio]
    rw [← ENNReal.ofReal_mul (hg_pos x).le, mul_div_cancel₀ _ (hg_pos x).ne']
  have hrev_meas : Measurable (reverseTraj X N) :=
    Measurable.of_eval fun i ↦ by simpa [reverseTraj_apply] using hchain.measurable_X (Fin.rev i).1
  have : IsProbabilityMeasure (reverseTrajLaw X P N) := by
    rw [reverseTrajLaw_def]
    exact Measure.isProbabilityMeasure_map_iff hrev_meas.aemeasurable |>.mpr inferInstance
  have hrn_rev : (forwardTrajLaw X P N).rnDeriv (reverseTrajLaw X P N) =ᵐ[reverseTrajLaw X P N]
      ratio := by
    rw [hμ_eq]
    exact Measure.rnDeriv_withDensity (reverseTrajLaw X P N) hratio_meas
  have hrn_fwd : (forwardTrajLaw X P N).rnDeriv (reverseTrajLaw X P N) =ᵐ[forwardTrajLaw X P N]
      ratio := hac.ae_le hrn_rev
  have hfwd_meas : Measurable (forwardTraj X N) :=
    Measurable.of_eval fun i ↦ by simpa [forwardTraj_apply] using hchain.measurable_X i.1
  have hrn_map : ∀ᵐ y ∂P.map (forwardTraj X N),
      (forwardTrajLaw X P N).rnDeriv (reverseTrajLaw X P N) y = ratio y := by
    rwa [← forwardTrajLaw_def]
  have hrn_P : ∀ᵐ ω ∂P,
      (forwardTrajLaw X P N).rnDeriv (reverseTrajLaw X P N) (forwardTraj X N ω) =
        ratio (forwardTraj X N ω) :=
    ae_of_ae_map hfwd_meas.aemeasurable hrn_map
  filter_upwards [hrn_P] with ω hω
  rw [entropyProductionRateEReal_of_ac hac, hω]
  have hdiv_pos : 0 < f (forwardTraj X N ω) / g (forwardTraj X N ω) :=
    div_pos (hf_pos _) (hg_pos _)
  rw [ENNReal.log_ofReal, ite_eq_right (not_le.mpr hdiv_pos), ← EReal.coe_mul]
  congr 1
  have hlog := log_div_pdf_eq_quadratic S hS₀ hN (forwardTraj X N ω)
  change Real.log (f (forwardTraj X N ω) / g (forwardTraj X N ω)) = _ at hlog
  rw [hlog, quadraticFunctional_apply]
  have hU0 : (∑ k : Fin (N - 2), inner ℝ (X (k.1 + 1) ω)
      ((0 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (X (k.1 + 1) ω))) = 0 := by
    simp
  rw [hU0, mul_zero, add_zero]
  simp only [forwardTraj_apply, div_eq_inv_mul]

/-- Quadratic entropy-production identity: for any `d`-dimensional centered Gauss–Markov chain `X`
with drift matrix `S` and positive-definite initial covariance `S₀`, the entropy production
`N e_N` up to horizon `N ≥ 1` equals the quasi-Toeplitz quadratic functional `W_N` with parameters
`L = I - S₀⁻¹ - Sᵀ S`, `U = 0`, `R = S₀⁻¹ + Sᵀ S - I`, and `V = S - Sᵀ` almost surely. -/
theorem lem_quad {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS₀ : S₀.PosDef) {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ ω ∂P, (N : ℝ) * entropyProductionRate X P N ω =
      quadraticFunctional (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) X N ω := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  filter_upwards [entropyProductionRateEReal_ae_eq hchain hS₀ hN] with ω hω
  rw [entropyProductionRate_apply, hω, EReal.toReal_coe, mul_div_cancel₀ _ hN_ne]

/-- Equality of pushforward laws `P.map (entropyProductionRate X P N)` and `P.map (W_N / N)` on all
measurable sets for any horizon `N ≥ 1`. -/
theorem map_entropyProductionRate_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS₀ : S₀.PosDef) {N : ℕ} (hN : 1 ≤ N) :
    P.map (entropyProductionRate X P N) =
      P.map (fun ω ↦
        quadraticFunctional (eprLeft S S₀) 0 (eprRight S S₀) (eprCross S) X N ω / (N : ℝ)) := by
  refine Measure.map_congr ?_
  filter_upwards [entropyProductionRateEReal_ae_eq hchain hS₀ hN] with ω hω
  rw [entropyProductionRate_apply, hω, EReal.toReal_coe]

/-- Reversibility in the stationary symmetric regime: if `S` is stable and symmetric and
`S₀ = stationaryCov S`, then `forwardTrajLaw X P N = reverseTrajLaw X P N` for every horizon
`N ≥ 1`. -/
theorem forwardTrajLaw_eq_reverseTrajLaw_of_isSymm_stationaryCov {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS : IsStableDrift S) (hSymm : S.IsSymm)
    (hStat : S₀ = stationaryCov S) {N : ℕ} (hN : 1 ≤ N) :
    forwardTrajLaw X P N = reverseTrajLaw X P N := by
  subst hStat
  have hS₀ : (stationaryCov S).PosDef := posDef_stationaryCov hS
  have hdet : 0 < (trajectoryCovGen S (stationaryCov S) N).det :=
    (posDef_trajectoryCovGen S hS₀ N).det_pos
  have hinv : (stationaryCov S)⁻¹ = 1 - S ^ 2 := by
    have hu_det : IsUnit (1 - S ^ 2).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_sq_of_isStableDrift hS hSymm)
    rw [stationaryCov_eq_inv_one_sub_sq hS hSymm,
      Matrix.nonsing_inv_nonsing_inv (1 - S ^ 2) hu_det]
  have heprL : eprLeft S (stationaryCov S) = 0 := by
    rw [eprLeft_def, hinv, hSymm.eq, sq]; noncomm_ring
  have heprR : eprRight S (stationaryCov S) = 0 := by
    rw [eprRight_def, hinv, hSymm.eq, sq]; noncomm_ring
  have heprV : eprCross S = 0 := by
    rw [eprCross_def, hSymm.eq, sub_self]
  rw [forwardTrajLaw_eq_withDensity hchain hS₀ N, reverseTrajLaw_eq_withDensity hchain hS₀ N]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  have hlog := log_div_pdf_eq_quadratic S hS₀ hN x
  rw [heprL, heprR, heprV] at hlog
  simp only [map_zero, LinearMap.zero_apply, inner_zero_right, mul_zero, add_zero,
    Finset.sum_const_zero] at hlog
  have hf_pos : 0 < multivariateGaussianPDFReal 0
      (trajectoryCovGen S (stationaryCov S) N) (flatTrajEquiv d N x) :=
    multivariateGaussianPDFReal_pos hdet 0 _
  have hg_pos : 0 < multivariateGaussianPDFReal 0
      (trajectoryCovGen S (stationaryCov S) N) (flatRevEquiv d N (flatTrajEquiv d N x)) :=
    multivariateGaussianPDFReal_pos hdet 0 _
  have hdiv_eq_one : multivariateGaussianPDFReal 0
        (trajectoryCovGen S (stationaryCov S) N) (flatTrajEquiv d N x) /
      multivariateGaussianPDFReal 0
        (trajectoryCovGen S (stationaryCov S) N) (flatRevEquiv d N (flatTrajEquiv d N x)) = 1 := by
    have hexp := congrArg Real.exp hlog
    rwa [Real.exp_log (div_pos hf_pos hg_pos), Real.exp_zero] at hexp
  have heq_real : multivariateGaussianPDFReal 0
      (trajectoryCovGen S (stationaryCov S) N) (flatTrajEquiv d N x) =
      multivariateGaussianPDFReal 0
        (trajectoryCovGen S (stationaryCov S) N) (flatRevEquiv d N (flatTrajEquiv d N x)) :=
    (div_eq_one_iff_eq hg_pos.ne').mp hdiv_eq_one
  simp only [multivariateGaussianPDF_def, heq_real]

/-- Almost-sure vanishing of the entropy production rate `e_N = 0` in the stationary symmetric
regime. -/
theorem entropyProductionRate_ae_eq_zero_of_isSymm_stationaryCov {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {S S₀ : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS : IsStableDrift S) (hSymm : S.IsSymm)
    (hStat : S₀ = stationaryCov S) {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ ω ∂P, entropyProductionRate X P N ω = 0 := by
  have heq := forwardTrajLaw_eq_reverseTrajLaw_of_isSymm_stationaryCov hchain hS hSymm hStat hN
  have hfwd_meas : Measurable (forwardTraj X N) :=
    Measurable.of_eval fun i ↦ by simpa [forwardTraj_apply] using hchain.measurable_X i.1
  have : IsProbabilityMeasure (forwardTrajLaw X P N) := by
    rw [forwardTrajLaw_def]
    exact Measure.isProbabilityMeasure_map_iff hfwd_meas.aemeasurable |>.mpr inferInstance
  have hrn : (forwardTrajLaw X P N).rnDeriv (forwardTrajLaw X P N) =ᵐ[forwardTrajLaw X P N] 1 :=
    Measure.rnDeriv_self _
  have hrn_map : ∀ᵐ y ∂P.map (forwardTraj X N),
      (forwardTrajLaw X P N).rnDeriv (forwardTrajLaw X P N) y = 1 := by
    rwa [← forwardTrajLaw_def]
  have hrn_P : ∀ᵐ ω ∂P,
      (forwardTrajLaw X P N).rnDeriv (forwardTrajLaw X P N) (forwardTraj X N ω) = 1 :=
    ae_of_ae_map hfwd_meas.aemeasurable hrn_map
  filter_upwards [hrn_P] with ω hω
  rw [entropyProductionRate_apply, entropyProductionRateEReal_of_ac (by rw [heq]), ← heq, hω,
    ENNReal.log_one, mul_zero, EReal.toReal_zero]

end PathLawsAndEntropyProduction

/-! ### 3. Block-Matrix Representation of `W_{N+2}` and Exact Gaussian Integral -/

section QuadraticMatrixAndGaussInt

/-- Symmetry of the block-tridiagonal quadratic-form matrix `quadMatrix L U R V N` when `L`, `U`,
and `R` are symmetric. -/
theorem isSymm_quadMatrix {d : ℕ} {L U R : Matrix (Fin d) (Fin d) ℝ}
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) (V : Matrix (Fin d) (Fin d) ℝ) (N : ℕ) :
    (quadMatrix L U R V N).IsSymm := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.transpose_apply, quadMatrix_apply]
  by_cases hij : i.1 = j.1
  · by_cases hi0 : i.1 = 0
    · have hj0 : j.1 = 0 := hij ▸ hi0
      simp only [hi0, hj0, and_self, ↓reduceIte]
      simpa [Matrix.transpose_apply] using congrFun (congrFun hL a) b
    · by_cases hiN : i.1 = N + 1
      · have hjN : j.1 = N + 1 := hij ▸ hiN
        have hN0 : N + 1 ≠ 0 := Nat.succ_ne_zero N
        simp only [hiN, hjN, hN0, and_self, ↓reduceIte]
        simpa [Matrix.transpose_apply] using congrFun (congrFun hR a) b
      · have hj0 : j.1 ≠ 0 := hij ▸ hi0
        have hjN : j.1 ≠ N + 1 := hij ▸ hiN
        simp only [hj0, hjN, hij, false_and, ↓reduceIte]
        simpa [Matrix.transpose_apply] using congrFun (congrFun hU a) b
  · have hji : j.1 ≠ i.1 := Ne.symm hij
    have h00 : ¬ (j.1 = 0 ∧ i.1 = 0) := fun ⟨h1, h2⟩ ↦ hij (h2.trans h1.symm)
    have h00' : ¬ (i.1 = 0 ∧ j.1 = 0) := fun ⟨h1, h2⟩ ↦ hij (h1.trans h2.symm)
    have hNN : ¬ (j.1 = N + 1 ∧ i.1 = N + 1) := fun ⟨h1, h2⟩ ↦ hij (h2.trans h1.symm)
    have hNN' : ¬ (i.1 = N + 1 ∧ j.1 = N + 1) := fun ⟨h1, h2⟩ ↦ hij (h1.trans h2.symm)
    simp only [h00, h00', hNN, hNN', hij, hji, ↓reduceIte]
    by_cases h1 : j.1 + 1 = i.1
    · have h2 : ¬ i.1 + 1 = j.1 := by omega
      simp only [h1, h2, ↓reduceIte]
    · by_cases h2 : i.1 + 1 = j.1
      · simp only [h1, h2, ↓reduceIte]
      · simp only [h1, h2, ↓reduceIte]

private theorem sum_sum_block_eq_inner {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    (∑ a : Fin d, ∑ b : Fin d, u.ofLp a * (A a b * v.ofLp b)) =
      inner ℝ u (A.toEuclideanLin v) := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, conj_trivial, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Representation `W_{N+2} = (1/2)⟨X, M_N X⟩` of the quasi-Toeplitz quadratic functional in terms
of `quadMatrix L U R V N` and the flattened trajectory `flatTraj X (N + 2)`. -/
theorem quadraticFunctional_add_two_eq_inner {d : ℕ} {Ω : Type*}
    (L U R V : Matrix (Fin d) (Fin d) ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (N : ℕ) (ω : Ω) :
    quadraticFunctional L U R V X (N + 2) ω =
      (1 / 2 : ℝ) *
        inner ℝ (flatTraj X (N + 2) ω)
          ((quadMatrix L U R V N).toEuclideanLin (flatTraj X (N + 2) ω)) := by
  let x : Fin (N + 2) → EuclideanSpace ℝ (Fin d) := fun i ↦ X i.1 ω
  have hinner : inner ℝ (flatTraj X (N + 2) ω)
        ((quadMatrix L U R V N).toEuclideanLin (flatTraj X (N + 2) ω)) =
      ∑ i : Fin (N + 2), ∑ j : Fin (N + 2),
        (if i.1 = 0 ∧ j.1 = 0 then inner ℝ (x i) (L.toEuclideanLin (x j))
         else if i.1 = N + 1 ∧ j.1 = N + 1 then inner ℝ (x i) (R.toEuclideanLin (x j))
         else if i.1 = j.1 then inner ℝ (x i) (U.toEuclideanLin (x j))
         else if i.1 + 1 = j.1 then inner ℝ (x i) (Vᵀ.toEuclideanLin (x j))
         else if j.1 + 1 = i.1 then inner ℝ (x i) (V.toEuclideanLin (x j))
         else 0) := by
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
    have hcomm : ∀ i : Fin (N + 2),
        (∑ a : Fin d, ( ∑ j : Fin (N + 2), ∑ b : Fin d,
            quadMatrix L U R V N (i, a) (j, b) * (flatTraj X (N + 2) ω).ofLp (j, b)) *
          (flatTraj X (N + 2) ω).ofLp (i, a)) =
        ∑ j : Fin (N + 2), ∑ a : Fin d, ∑ b : Fin d,
          (x i).ofLp a * (quadMatrix L U R V N (i, a) (j, b) * (x j).ofLp b) := by
      intro i
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [flatTraj_apply, x]; ring
    simp_rw [hcomm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : i.1 = 0 ∧ j.1 = 0
    · rw [ite_eq_left h1]
      simp_rw [quadMatrix_apply, ite_eq_left h1]
      exact sum_sum_block_eq_inner L (x i) (x j)
    · rw [ite_eq_right h1]
      by_cases h2 : i.1 = N + 1 ∧ j.1 = N + 1
      · rw [ite_eq_left h2]
        simp_rw [quadMatrix_apply, ite_eq_right h1, ite_eq_left h2]
        exact sum_sum_block_eq_inner R (x i) (x j)
      · rw [ite_eq_right h2]
        by_cases h3 : i.1 = j.1
        · rw [ite_eq_left h3]
          simp_rw [quadMatrix_apply, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
          exact sum_sum_block_eq_inner U (x i) (x j)
        · rw [ite_eq_right h3]
          by_cases h4 : i.1 + 1 = j.1
          · rw [ite_eq_left h4]
            simp_rw [quadMatrix_apply, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
              ite_eq_left h4]
            exact sum_sum_block_eq_inner Vᵀ (x i) (x j)
          · rw [ite_eq_right h4]
            by_cases h5 : j.1 + 1 = i.1
            · rw [ite_eq_left h5]
              simp_rw [quadMatrix_apply, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
                ite_eq_right h4, ite_eq_left h5]
              exact sum_sum_block_eq_inner V (x i) (x j)
            · rw [ite_eq_right h5]
              simp_rw [quadMatrix_apply, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
                ite_eq_right h4, ite_eq_right h5, zero_mul, mul_zero, Finset.sum_const_zero]
  have hsplit_j : ∀ i : Fin (N + 2),
      (∑ j : Fin (N + 2),
        (if i.1 = 0 ∧ j.1 = 0 then inner ℝ (x i) (L.toEuclideanLin (x j))
         else if i.1 = N + 1 ∧ j.1 = N + 1 then inner ℝ (x i) (R.toEuclideanLin (x j))
         else if i.1 = j.1 then inner ℝ (x i) (U.toEuclideanLin (x j))
         else if i.1 + 1 = j.1 then inner ℝ (x i) (Vᵀ.toEuclideanLin (x j))
         else if j.1 + 1 = i.1 then inner ℝ (x i) (V.toEuclideanLin (x j))
         else 0)) =
      (if i.1 = 0 then inner ℝ (x i) (L.toEuclideanLin (x i))
       else if i.1 = N + 1 then inner ℝ (x i) (R.toEuclideanLin (x i))
       else inner ℝ (x i) (U.toEuclideanLin (x i))) +
      (∑ j : Fin (N + 2), if i.1 + 1 = j.1 then inner ℝ (x i) (Vᵀ.toEuclideanLin (x j)) else 0) +
      (∑ j : Fin (N + 2), if j.1 + 1 = i.1 then inner ℝ (x i) (V.toEuclideanLin (x j)) else 0) := by
    intro i
    have hpoint : ∀ j : Fin (N + 2),
        (if i.1 = 0 ∧ j.1 = 0 then inner ℝ (x i) (L.toEuclideanLin (x j))
         else if i.1 = N + 1 ∧ j.1 = N + 1 then inner ℝ (x i) (R.toEuclideanLin (x j))
         else if i.1 = j.1 then inner ℝ (x i) (U.toEuclideanLin (x j))
         else if i.1 + 1 = j.1 then inner ℝ (x i) (Vᵀ.toEuclideanLin (x j))
         else if j.1 + 1 = i.1 then inner ℝ (x i) (V.toEuclideanLin (x j))
         else 0) =
        (if j = i then
          (if i.1 = 0 then inner ℝ (x i) (L.toEuclideanLin (x i))
           else if i.1 = N + 1 then inner ℝ (x i) (R.toEuclideanLin (x i))
           else inner ℝ (x i) (U.toEuclideanLin (x i))) else 0) +
        (if i.1 + 1 = j.1 then inner ℝ (x i) (Vᵀ.toEuclideanLin (x j)) else 0) +
        (if j.1 + 1 = i.1 then inner ℝ (x i) (V.toEuclideanLin (x j)) else 0) := by
      intro j
      by_cases hji : j = i
      · subst hji
        have hne1 : ¬ j.1 + 1 = j.1 := by omega
        rw [ite_eq_left (rfl : j = j)]
        simp only [hne1, ↓reduceIte, add_zero]
        by_cases hj0 : j.1 = 0
        · rw [ite_eq_left ⟨hj0, hj0⟩, ite_eq_left hj0]
        · rw [ite_eq_right (fun h : j.1 = 0 ∧ j.1 = 0 ↦ hj0 h.1), ite_eq_right hj0]
          by_cases hjN : j.1 = N + 1
          · rw [ite_eq_left ⟨hjN, hjN⟩, ite_eq_left hjN]
          · rw [ite_eq_right (fun h : j.1 = N + 1 ∧ j.1 = N + 1 ↦ hjN h.1), ite_eq_right hjN]
      · have hij : i.1 ≠ j.1 := fun h ↦ hji (Fin.ext h.symm)
        have h00 : ¬ (i.1 = 0 ∧ j.1 = 0) := fun ⟨h1, h2⟩ ↦ hij (h1.trans h2.symm)
        have hNN : ¬ (i.1 = N + 1 ∧ j.1 = N + 1) := fun ⟨h1, h2⟩ ↦ hij (h1.trans h2.symm)
        rw [ite_eq_right hji, ite_eq_right h00, ite_eq_right hNN, ite_eq_right hij, zero_add]
        by_cases h4 : i.1 + 1 = j.1
        · have h5 : ¬ j.1 + 1 = i.1 := by omega
          rw [ite_eq_left h4, ite_eq_left h4, ite_eq_right h5, add_zero]
        · rw [ite_eq_right h4, ite_eq_right h4, zero_add]
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  rw [hinner]
  simp_rw [hsplit_j]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hdiag : (∑ i : Fin (N + 2),
        if i.1 = 0 then inner ℝ (x i) (L.toEuclideanLin (x i))
        else if i.1 = N + 1 then inner ℝ (x i) (R.toEuclideanLin (x i))
        else inner ℝ (x i) (U.toEuclideanLin (x i))) =
      inner ℝ (X 0 ω) (L.toEuclideanLin (X 0 ω)) +
        (∑ k : Fin N, inner ℝ (X (k.1 + 1) ω) (U.toEuclideanLin (X (k.1 + 1) ω))) +
        inner ℝ (X (N + 1) ω) (R.toEuclideanLin (X (N + 1) ω)) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : (0 : Fin (N + 2)).1 = 0 := rfl
    have hlast : ((Fin.last N).succ : Fin (N + 2)).1 = N + 1 := rfl
    have hlast_ne0 : ((Fin.last N).succ : Fin (N + 2)).1 ≠ 0 := Nat.succ_ne_zero N
    rw [ite_eq_left h0, ite_eq_right hlast_ne0, ite_eq_left hlast]
    have hmid : (∑ k : Fin N,
        if (k.castSucc.succ : Fin (N + 2)).1 = 0 then
          inner ℝ (x k.castSucc.succ) (L.toEuclideanLin (x k.castSucc.succ))
        else if (k.castSucc.succ : Fin (N + 2)).1 = N + 1 then
          inner ℝ (x k.castSucc.succ) (R.toEuclideanLin (x k.castSucc.succ))
        else inner ℝ (x k.castSucc.succ) (U.toEuclideanLin (x k.castSucc.succ))) =
        ∑ k : Fin N, inner ℝ (X (k.1 + 1) ω) (U.toEuclideanLin (X (k.1 + 1) ω)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk0 : (k.castSucc.succ : Fin (N + 2)).1 ≠ 0 := Nat.succ_ne_zero _
      have hkN : (k.castSucc.succ : Fin (N + 2)).1 ≠ N + 1 := by
        change k.1 + 1 ≠ N + 1; omega
      rw [ite_eq_right hk0, ite_eq_right hkN]
      simp only [x, Fin.val_succ, Fin.val_castSucc]
    rw [hmid]
    dsimp [x]
    ring
  have hsub : (∑ i : Fin (N + 2), ∑ j : Fin (N + 2),
        if j.1 + 1 = i.1 then inner ℝ (x i) (V.toEuclideanLin (x j)) else 0) =
      ∑ k : Fin (N + 1), inner ℝ (X (k.1 + 1) ω) (V.toEuclideanLin (X k.1 ω)) := by
    rw [Fin.sum_univ_succ]
    have h0 : (∑ j : Fin (N + 2),
        if j.1 + 1 = (0 : Fin (N + 2)).1 then inner ℝ (x 0) (V.toEuclideanLin (x j)) else 0) =
        0 := by simp
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k.castSucc]
    · have hk_eq : (k.castSucc : Fin (N + 2)).1 + 1 = (k.succ : Fin (N + 2)).1 := rfl
      rw [ite_eq_left hk_eq]
      simp only [x, Fin.val_succ, Fin.val_castSucc]
    · intro j _ hjk
      have hne : j.1 + 1 ≠ (k.succ : Fin (N + 2)).1 := by
        intro h; apply hjk; apply Fin.ext
        change j.1 = k.1
        change j.1 + 1 = k.1 + 1 at h
        omega
      rw [ite_eq_right hne]
    · intro hk; exact absurd (Finset.mem_univ _) hk
  have hsup : (∑ i : Fin (N + 2), ∑ j : Fin (N + 2),
        if i.1 + 1 = j.1 then inner ℝ (x i) (Vᵀ.toEuclideanLin (x j)) else 0) =
      ∑ k : Fin (N + 1), inner ℝ (X (k.1 + 1) ω) (V.toEuclideanLin (X k.1 ω)) := by
    rw [Finset.sum_comm]
    have hswap : ∀ j i : Fin (N + 2),
        (if i.1 + 1 = j.1 then inner ℝ (x i) (Vᵀ.toEuclideanLin (x j)) else 0) =
        (if i.1 + 1 = j.1 then inner ℝ (x j) (V.toEuclideanLin (x i)) else 0) := by
      intro j i
      by_cases h : i.1 + 1 = j.1
      · simp only [h, ↓reduceIte, inner_transpose_toEuclideanLin, real_inner_comm]
      · simp only [h, ↓reduceIte]
    simp_rw [hswap]
    exact hsub
  rw [hdiag, hsup, hsub, quadraticFunctional_apply]
  have hsub2 : N + 2 - 2 = N := rfl
  have hsub1 : N + 2 - 1 = N + 1 := rfl
  rw [hsub2, hsub1]
  ring

/-- Exponential integrability criterion for `W_{N+2}`: `exp(λ W_{N+2})` is `P`-integrable if and
only if `Σ_N⁻¹ - λ M_N` is positive definite. -/
theorem integrable_exp_quadraticFunctional_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) (N : ℕ) (lam : ℝ) :
    Integrable (fun ω ↦ Real.exp (lam * quadraticFunctional L U R V X (N + 2) ω)) P ↔
      (invTrajectoryCov S S₀ N - lam • quadMatrix L U R V N).PosDef := by
  let covN := trajectoryCovGen S S₀ (N + 2)
  let M_N := quadMatrix L U R V N
  have hcov_pos : covN.PosDef := posDef_trajectoryCovGen S hS₀ (N + 2)
  have hM_herm : M_N.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_quadMatrix hL hU hR V N)
  have hlaw := hasLaw_flatTraj hchain hS₀.posSemidef (N + 2)
  let q : EuclideanSpace ℝ (Fin (N + 2) × Fin d) → ℝ := fun z ↦ inner ℝ z (M_N.toEuclideanLin z)
  have hq_meas : Measurable (fun z ↦ Real.exp ((lam / 2) * q z)) := by
    have hcont : Continuous q :=
      continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) M_N).continuous
    exact (Real.continuous_exp.comp (continuous_const.mul hcont)).measurable
  have hfun : (fun ω ↦ Real.exp (lam * quadraticFunctional L U R V X (N + 2) ω)) =
      (fun z ↦ Real.exp ((lam / 2) * q z)) ∘ flatTraj X (N + 2) := by
    funext ω
    dsimp [q, M_N]
    rw [quadraticFunctional_add_two_eq_inner]
    congr 1; ring
  have hint_map : Integrable (fun ω ↦ Real.exp (lam * quadraticFunctional L U R V X (N + 2) ω)) P ↔
      Integrable (fun z ↦ Real.exp ((lam / 2) * q z)) (multivariateGaussian 0 covN) := by
    rw [hfun, ← hlaw.map_eq, integrable_map_measure hq_meas.aestronglyMeasurable
      (measurable_flatTraj hchain.measurable_X (N + 2)).aemeasurable]
  rw [hint_map]
  have hmem := mem_integrableExpSet_inner_toEuclideanLin_multivariateGaussian_iff covN hM_herm
    (lam / 2)
  rw [integrableExpSet, Set.mem_ofPred_eq] at hmem
  have htwo : 2 * (lam / 2) = lam := by ring
  rw [htwo] at hmem
  have hpos_iff := hcov_pos.posDef_inv_sub_smul_iff M_N lam
  have hinv_eq : covN⁻¹ = invTrajectoryCov S S₀ N := inv_trajectoryCovGen_add_two S hS₀ N
  rw [hinv_eq] at hpos_iff
  exact hmem.trans hpos_iff.symm

/-- Exact cumulant generating function formula for `W_{N+2}` in `EReal`, covering both the
positive-definite regime `Σ_N⁻¹ - λ M_N ≻ 0` and the divergence regime `+∞` when
`Σ_N⁻¹ - λ M_N` is not positive definite. -/
theorem lem_gauss_int {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) (N : ℕ) (lam : ℝ) :
    ENNReal.log
        (∫⁻ ω, ENNReal.ofReal (Real.exp (lam * quadraticFunctional L U R V X (N + 2) ω)) ∂P) =
      by
        classical
        exact if (invTrajectoryCov S S₀ N - lam • quadMatrix L U R V N).PosDef then
          ((- (1 / 2 : ℝ) * Real.log S₀.det -
            (1 / 2 : ℝ) *
              Real.log (invTrajectoryCov S S₀ N - lam • quadMatrix L U R V N).det : ℝ) :
            EReal)
        else ⊤ := by
  classical
  let covN := trajectoryCovGen S S₀ (N + 2)
  let M_N := quadMatrix L U R V N
  let f : Ω → ℝ := fun ω ↦ Real.exp (lam * quadraticFunctional L U R V X (N + 2) ω)
  have hf_meas : Measurable f := by
    have hq_cont : Continuous (fun z : EuclideanSpace ℝ (Fin (N + 2) × Fin d) ↦
        (1 / 2 : ℝ) * inner ℝ z (M_N.toEuclideanLin z)) :=
      continuous_const.mul (continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) M_N).continuous)
    have hW_meas : Measurable (quadraticFunctional L U R V X (N + 2)) := by
      have heq : quadraticFunctional L U R V X (N + 2) =
          (fun z ↦ (1 / 2 : ℝ) * inner ℝ z (M_N.toEuclideanLin z)) ∘ flatTraj X (N + 2) := by
        funext ω; exact quadraticFunctional_add_two_eq_inner L U R V X N ω
      rw [heq]
      exact hq_cont.measurable.comp (measurable_flatTraj hchain.measurable_X (N + 2))
    exact Real.continuous_exp.measurable.comp (measurable_const.mul hW_meas)
  have hf_pos : ∀ ω, 0 < f ω := fun ω ↦ Real.exp_pos _
  by_cases hpos : (invTrajectoryCov S S₀ N - lam • M_N).PosDef
  · simp only [M_N, hpos, ↓reduceIte]
    have hint : Integrable f P :=
      (integrable_exp_quadraticFunctional_iff hchain hS₀ hL hU hR N lam).mpr hpos
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun ω ↦ (hf_pos ω).le)]
    have hf_nonneg : 0 ≤ f := fun ω ↦ (hf_pos ω).le
    have hint_pos : 0 < ∫ ω, f ω ∂P :=
      integral_pos_iff_support_of_nonneg hf_nonneg hint |>.mpr (by
        have hsupp : Function.support f = Set.univ :=
          Set.eq_univ_of_forall fun ω ↦ (hf_pos ω).ne'
        rw [hsupp]; simp)
    rw [ENNReal.log_ofReal, ite_eq_right (not_le.mpr hint_pos)]
    congr 1
    have hcov_pos : covN.PosDef := posDef_trajectoryCovGen S hS₀ (N + 2)
    have hM_herm : M_N.IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (isSymm_quadMatrix hL hU hR V N)
    have hlaw := hasLaw_flatTraj hchain hS₀.posSemidef (N + 2)
    have h1pos : (1 - (2 * (lam / 2)) • (CFC.sqrt covN * M_N * CFC.sqrt covN)).PosDef := by
      have htwo : 2 * (lam / 2) = lam := by ring
      rw [htwo, ← hcov_pos.posDef_inv_sub_smul_iff M_N lam, inv_trajectoryCovGen_add_two S hS₀ N]
      exact hpos
    have hmgf := mgf_inner_toEuclideanLin_multivariateGaussian_sqrt covN hM_herm h1pos
    have hint_eq : (∫ ω, f ω ∂P) =
        mgf (fun z ↦ inner ℝ z (M_N.toEuclideanLin z)) (multivariateGaussian 0 covN) (lam / 2) := by
      rw [mgf, ← hlaw.map_eq, integral_map
        (measurable_flatTraj hchain.measurable_X (N + 2)).aemeasurable (by
          have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin (N + 2) × Fin d) ↦
              Real.exp ((lam / 2) * inner ℝ z (M_N.toEuclideanLin z))) :=
            Real.continuous_exp.comp (continuous_const.mul
              (continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) M_N).continuous))
          exact hcont.aestronglyMeasurable)]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp [f, M_N]
      rw [quadraticFunctional_add_two_eq_inner]
      congr 1; ring
    rw [hint_eq, hmgf]
    have htwo : 2 * (lam / 2) = lam := by ring
    rw [htwo]
    have h1det_pos : 0 < (1 - lam • (CFC.sqrt covN * M_N * CFC.sqrt covN)).det := by
      rw [htwo] at h1pos; exact h1pos.det_pos
    rw [Real.log_rpow h1det_pos]
    have hconj := hcov_pos.inv_sub_smul_eq_conjugate M_N lam
    rw [inv_trajectoryCovGen_add_two S hS₀ N] at hconj
    have hN2 : 1 ≤ N + 2 := by omega
    have hsqrt_det : (CFC.sqrt covN).det = Real.sqrt S₀.det := by
      rw [hcov_pos.posSemidef.det_sqrt, det_trajectoryCovGen S S₀ hN2, RCLike.sqrt_real]
    have hS₀_det_pos : 0 < S₀.det := hS₀.det_pos
    have hdet_rel : (invTrajectoryCov S S₀ N - lam • M_N).det =
        (S₀.det)⁻¹ * (1 - lam • (CFC.sqrt covN * M_N * CFC.sqrt covN)).det := by
      rw [hconj, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, hsqrt_det,
        Ring.inverse_eq_inv']
      have hsq : (Real.sqrt S₀.det)⁻¹ *
            (1 - lam • (CFC.sqrt covN * M_N * CFC.sqrt covN)).det * (Real.sqrt S₀.det)⁻¹ =
          (Real.sqrt S₀.det * Real.sqrt S₀.det)⁻¹ *
            (1 - lam • (CFC.sqrt covN * M_N * CFC.sqrt covN)).det := by ring
      rw [hsq, Real.mul_self_sqrt hS₀_det_pos.le]
    have hlog_Q : Real.log (invTrajectoryCov S S₀ N - lam • M_N).det =
        - Real.log S₀.det + Real.log (1 - lam • (CFC.sqrt covN * M_N * CFC.sqrt covN)).det := by
      rw [hdet_rel, Real.log_mul (inv_ne_zero hS₀_det_pos.ne') h1det_pos.ne', Real.log_inv]
    linarith [hlog_Q]
  · simp only [M_N, hpos, ↓reduceIte]
    have hnot_int : ¬ Integrable f P := fun hi ↦
      hpos ((integrable_exp_quadraticFunctional_iff hchain hS₀ hL hU hR N lam).mp hi)
    have htop : (∫⁻ ω, ENNReal.ofReal (f ω) ∂P) = ⊤ := by
      by_contra hlt
      apply hnot_int
      refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun ω ↦ (hf_pos ω).le)]
      exact lt_top_iff_ne_top.mpr hlt
    rw [htop, ENNReal.log_top]

end QuadraticMatrixAndGaussInt

end Papers.arxiv_2204_08059
