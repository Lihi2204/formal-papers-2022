module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Hall, Sean B. Andersson, Christos G.
   Cassandras, "Optimal Persistent Monitoring of Mobile Targets in One Dimension",
   arXiv:2210.01294, https://arxiv.org/abs/2210.01294. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2210_01294.ParamSensitivity
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Simplex Projected Steepest Descent Direction and Section V Witness

Formalizes the quadratic projected steepest-descent direction subproblem (`\label{min:LP}`,
Eqs. (24)–(25)) from Section V (`\label{sec:ipa}`) of `arXiv:2210.01294v1`, together with an
unconditional non-degenerate joint-hypothesis witness exercising the steepest-descent direction,
hybrid boundary jump, uncertainty sensitivity ODE, and closed-loop PI Volterra sensitivity.

## Main declarations
- `Papers.«arxiv-2210.01294».EuclideanSimplex`: probability simplex `Optimization.stdSimplex`.
- `Papers.«arxiv-2210.01294».SimplexPerturbationSet`: feasible tangent directions preserving the
  probability simplex `EuclideanSimplex M`.
- `Papers.«arxiv-2210.01294».add_smul_mem_simplex`: step invariance on `[0, 1]`.
- `Papers.«arxiv-2210.01294».existsUnique_simplexSteepestDescent`: existence, uniqueness, simplex
  invariance, and variational descent inequality `inner ℝ g p⋆ ≥ ‖p⋆‖^2` for `\label{min:LP}`.
- `Papers.«arxiv-2210.01294».sensitivityIPA_witness`: non-degenerate witness for steepest simplex
  descent, hybrid state boundary jump, uncertainty sensitivity ODE, and PI Volterra sensitivity.

## Source correspondence
- `sec:ipa`, quadratic program `\label{min:LP}` (`sections/optimization.tex:63-71`).
-/

public section

namespace Papers.arxiv_2210_01294

open MeasureTheory Set Filter Topology

private lemma continuous_finset_sum_aux {X : Type*} [TopologicalSpace X] {ι : Type*}
    (S : Finset ι) (f : ι → X → ℝ) (hf : ∀ j ∈ S, Continuous (f j)) :
    Continuous (fun x ↦ ∑ j ∈ S, f j x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a S ha ih =>
    have hadd : Continuous (fun x ↦ f a x + ∑ j ∈ S, f j x) :=
      (hf a (Finset.mem_insert_self a S)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    exact hadd.congr fun x ↦ (Finset.sum_insert (f := fun j ↦ f j x) ha).symm

/-! ### 1. Simplex Projected Steepest Descent Direction (`\label{min:LP}`, Eqs. (24)–(25)) -/

/-- Probability simplex in `EuclideanSpace ℝ (Fin M)`, identified with
`Optimization.stdSimplex (Fin M)`. -/
abbrev EuclideanSimplex (M : ℕ) : Set (EuclideanSpace ℝ (Fin M)) :=
  Optimization.stdSimplex (Fin M)

/-- Feasible perturbation set `SimplexPerturbationSet M α` for the quadratic direction-finding
subproblem (`\label{min:LP}`): perturbations `p` keeping `α + p ∈ [0, 1]^M` with `∑_m p_m = 0`. -/
def SimplexPerturbationSet (M : ℕ) (α : EuclideanSpace ℝ (Fin M)) :
    Set (EuclideanSpace ℝ (Fin M)) :=
  { p | ∀ m, 0 ≤ α m + p m ∧ α m + p m ≤ 1 ∧ ∑ r, p r = 0 }

lemma zero_mem_simplexPerturbationSet {M : ℕ} {α : EuclideanSpace ℝ (Fin M)}
    (hα : α ∈ EuclideanSimplex M) :
    (0 : EuclideanSpace ℝ (Fin M)) ∈ SimplexPerturbationSet M α := by
  intro m
  simp only [PiLp.zero_apply, add_zero, Finset.sum_const_zero, and_true]
  refine ⟨hα.1 m, ?_⟩
  rw [← hα.2]
  exact Finset.single_le_sum (fun r _ ↦ hα.1 r) (Finset.mem_univ m)

theorem simplexPerturbationSet_nonempty {M : ℕ} {α : EuclideanSpace ℝ (Fin M)}
    (hα : α ∈ EuclideanSimplex M) : (SimplexPerturbationSet M α).Nonempty :=
  ⟨0, zero_mem_simplexPerturbationSet hα⟩

theorem simplexPerturbationSet_isClosed (M : ℕ) (α : EuclideanSpace ℝ (Fin M)) :
    IsClosed (SimplexPerturbationSet M α) := by
  have heq : SimplexPerturbationSet M α =
      (⋂ m : Fin M, { p : EuclideanSpace ℝ (Fin M) | 0 ≤ α m + p m }) ∩
      (⋂ m : Fin M, { p : EuclideanSpace ℝ (Fin M) | α m + p m ≤ 1 }) ∩
      { p : EuclideanSpace ℝ (Fin M) | ∑ r, p r = 0 } := by
    ext p
    simp only [SimplexPerturbationSet, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨⟨fun m ↦ (h m).1, fun m ↦ (h m).2.1⟩, ?_⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ m ↦ ⟨h1 m, h2 m, h3⟩⟩
    rcases isEmpty_or_nonempty (Fin M) with hemp | ⟨⟨m₀⟩⟩
    · exact Finset.sum_eq_zero fun r _ ↦ hemp.elim r
    · exact (h m₀).2.2
  rw [heq]
  refine ((isClosed_iInter fun m ↦ ?_).inter (isClosed_iInter fun m ↦ ?_)).inter ?_
  · exact isClosed_le continuous_const (continuous_const.add (EuclideanSpace.proj m).continuous)
  · exact isClosed_le (continuous_const.add (EuclideanSpace.proj m).continuous) continuous_const
  · exact isClosed_eq
      (continuous_finset_sum_aux Finset.univ _ fun r _ ↦ (EuclideanSpace.proj r).continuous)
      continuous_const

theorem simplexPerturbationSet_convex (M : ℕ) (α : EuclideanSpace ℝ (Fin M)) :
    Convex ℝ (SimplexPerturbationSet M α) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab m
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (hp₁ m).1
    have h2 := (hp₂ m).1
    calc 0 ≤ a * (α m + p₁ m) + b * (α m + p₂ m) := by positivity
      _ = (a + b) * α m + (a * p₁ m + b * p₂ m) := by ring
      _ = α m + (a * p₁ m + b * p₂ m) := by rw [hab, one_mul]
  · have h1 := (hp₁ m).2.1
    have h2 := (hp₂ m).2.1
    calc α m + (a * p₁ m + b * p₂ m)
        = (a + b) * α m + (a * p₁ m + b * p₂ m) := by rw [hab, one_mul]
      _ = a * (α m + p₁ m) + b * (α m + p₂ m) := by ring
      _ ≤ a * 1 + b * 1 := by nlinarith
      _ = 1 := by linarith
  · have hs1 : ∑ r, p₁ r = 0 := (hp₁ m).2.2
    have hs2 : ∑ r, p₂ r = 0 := (hp₂ m).2.2
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs1, hs2, mul_zero, add_zero]

/-- Moving along any feasible direction `p ∈ SimplexPerturbationSet M α` with step size
`ρ ∈ [0, 1]` preserves membership in the probability simplex `EuclideanSimplex M`. -/
theorem add_smul_mem_simplex {M : ℕ} {α p : EuclideanSpace ℝ (Fin M)}
    (hα : α ∈ EuclideanSimplex M) (hp : p ∈ SimplexPerturbationSet M α)
    {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    α + ρ • p ∈ EuclideanSimplex M := by
  refine ⟨fun m ↦ ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
    have h2 : 0 ≤ α m := hα.1 m
    have h3 : 0 ≤ α m + p m := (hp m).1
    have h4 : 0 ≤ ρ := hρ.1
    calc 0 ≤ (1 - ρ) * α m + ρ * (α m + p m) := by positivity
      _ = α m + ρ * p m := by ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    rcases isEmpty_or_nonempty (Fin M) with hemp | ⟨⟨m₀⟩⟩
    · have h0 : (∑ m : Fin M, α m) = 0 := Finset.sum_eq_zero fun m _ ↦ hemp.elim m
      exfalso; linarith [hα.2]
    · rw [hα.2, (hp m₀).2.2, mul_zero, add_zero]

/-- Existence, uniqueness, simplex invariance, and variational descent inequality for the
projected steepest-descent direction (`\label{min:LP}`, Eqs. (24)–(25)):
1. There exists a unique global minimizer `p⋆ ∈ SimplexPerturbationSet M α` of `‖g - p‖^2`.
2. `α + ρ • p⋆ ∈ EuclideanSimplex M` for all `ρ ∈ [0, 1]`.
3. `inner ℝ g p⋆ ≥ ‖p⋆‖^2` (strict descent `inner ℝ g p⋆ > 0` whenever `p⋆ ≠ 0`). -/
theorem existsUnique_simplexSteepestDescent {M : ℕ} {α : EuclideanSpace ℝ (Fin M)}
    (hα : α ∈ EuclideanSimplex M) (g : EuclideanSpace ℝ (Fin M)) :
    ∃! p_star ∈ SimplexPerturbationSet M α,
      (∀ p ∈ SimplexPerturbationSet M α, ‖g - p_star‖ ^ 2 ≤ ‖g - p‖ ^ 2) ∧
      (∀ ρ ∈ Icc (0 : ℝ) 1, α + ρ • p_star ∈ EuclideanSimplex M) ∧
      ‖p_star‖ ^ 2 ≤ inner ℝ g p_star := by
  let K := SimplexPerturbationSet M α
  have hne : K.Nonempty := simplexPerturbationSet_nonempty hα
  have hcl : IsClosed K := simplexPerturbationSet_isClosed M α
  have hcv : Convex ℝ K := simplexPerturbationSet_convex M α
  obtain ⟨p_star, hp_mem, hp_inf⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hcv g
  have hbdd : BddBelow (Set.range fun w : K ↦ ‖g - w.1‖) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  have hp_min : ∀ p ∈ K, ‖g - p_star‖ ^ 2 ≤ ‖g - p‖ ^ 2 := by
    intro p hp
    have hle : ‖g - p_star‖ ≤ ‖g - p‖ := by rw [hp_inf]; exact ciInf_le hbdd ⟨p, hp⟩
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hp_var : ‖p_star‖ ^ 2 ≤ inner ℝ g p_star := by
    have hobtuse : inner ℝ (g - p_star) (0 - p_star) ≤ 0 :=
      (norm_eq_iInf_iff_real_inner_le_zero hcv hp_mem).mp hp_inf 0
        (zero_mem_simplexPerturbationSet hα)
    rw [zero_sub, inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq] at hobtuse
    linarith
  refine ⟨p_star, ⟨hp_mem, hp_min, fun ρ hρ ↦ add_smul_mem_simplex hα hp_mem hρ, hp_var⟩, ?_⟩
  rintro q ⟨hq_mem, hq_min, hq_sim, hq_var⟩
  have hq_le : ‖g - q‖ ≤ ‖g - p_star‖ := by
    have hsq := hq_min p_star hp_mem
    nlinarith [norm_nonneg (g - q), norm_nonneg (g - p_star)]
  have hp_le : ‖g - p_star‖ ≤ ‖g - q‖ := by
    have hsq := hp_min q hq_mem
    nlinarith [norm_nonneg (g - q), norm_nonneg (g - p_star)]
  have hq_inf : ‖g - q‖ = ⨅ w : K, ‖g - w.1‖ :=
    le_antisymm (hq_le.trans hp_inf.le) (hp_inf.ge.trans hp_le)
  have h1 : inner ℝ (g - q) (p_star - q) ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hcv hq_mem).mp hq_inf p_star hp_mem
  have h2 : inner ℝ (g - p_star) (q - p_star) ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hcv hp_mem).mp hp_inf q hq_mem
  rw [show p_star - q = -(q - p_star) by abel, inner_neg_right] at h1
  have hself : inner ℝ (q - p_star) (q - p_star) ≤ 0 := by
    have hsub : inner ℝ ((g - p_star) - (g - q)) (q - p_star) =
        inner ℝ (g - p_star) (q - p_star) - inner ℝ (g - q) (q - p_star) :=
      inner_sub_left (g - p_star) (g - q) (q - p_star)
    rw [show (g - p_star) - (g - q) = q - p_star by abel] at hsub
    linarith
  exact sub_eq_zero.mp (real_inner_self_nonpos.mp hself)

/-! ### 2. Unconditional Joint-Hypothesis Witness for Section V -/

private lemma witness_pi_inner_integral (σ : ℝ) :
    (∫ u in (0 : ℝ)..σ, ((1 - u) * Real.exp (-u))) = σ * Real.exp (-σ) := by
  let F : ℝ → ℝ := fun u ↦ u * Real.exp (-u)
  have hF_deriv : ∀ u ∈ uIcc (0 : ℝ) σ, HasDerivAt F ((1 - u) * Real.exp (-u)) u := by
    intro u _
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    refine ((hasDerivAt_id' u).mul hexp).congr_deriv ?_
    ring
  have hint_cont : Continuous (fun u : ℝ ↦ (1 - u) * Real.exp (-u)) :=
    (continuous_const.sub continuous_id).mul (Real.continuous_exp.comp continuous_neg)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hint_cont.intervalIntegrable 0 σ)
  dsimp [F] at hftc
  simp only [zero_mul, sub_zero] at hftc
  exact hftc

/-- Unconditional non-degenerate joint-hypothesis witness for Section V:
1. On the 2-target simplex (`α = (1/3, 2/3)`) with cost gradient `g = (1, -1)`, the projected
   steepest-descent direction `p⋆` from `existsUnique_simplexSteepestDescent` is non-zero and
   achieves strict descent `inner ℝ g p⋆ > 0`.
2. At a moving event `τ(θ) = θ` (`dτ = 1`) separating modes with velocities `f_left = 1` and
   `f_right = -1` and left sensitivity `dx_left = 0`, `ipa_state_boundary_jump` yields the
   non-zero post-event state sensitivity `dx_right = 2`.
3. Active-sensing uncertainty sensitivity ODE (`ipa_uncertainty_ode`) on a concrete moving agent
   trajectory `s_j(θ, σ) = 1/2 + θ` with `ϑ(σ) = 2` on `[0, 1] × [-1/4, 1/4]` (`r = 2`), yielding
   non-zero `d/dt (∂ R / ∂ θ) = -1/2`.
4. Closed-loop PI Volterra sensitivity (`ipa_practical_pi_mode_deriv`) on
   `s(θ, σ) = θ (1 - (1 - σ) e^{-σ})` at `θ₀ = 1/4`, `t = 1`, yielding
   `HasDerivAt (fun σ ↦ ds (1/4) σ) (Real.exp (-1)) 1`. -/
theorem sensitivityIPA_witness :
    let α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 3, 2 / 3]
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    (α ∈ EuclideanSimplex 2 ∧
      ∃ p_star, p_star ∈ SimplexPerturbationSet 2 α ∧ p_star ≠ 0 ∧ 0 < inner ℝ g p_star) ∧
    (∃ (x_left x_right : ℝ → ℝ → ℝ) (τ : ℝ → ℝ) (dx_right : ℝ),
      DifferentiableAt ℝ (Function.uncurry fun t θ ↦ x_left θ t) (τ 0, 0) ∧
      DifferentiableAt ℝ (Function.uncurry fun t θ ↦ x_right θ t) (τ 0, 0) ∧
      HasDerivAt (fun t ↦ x_left 0 t) 1 (τ 0) ∧
      HasDerivAt (fun θ ↦ x_left θ (τ 0)) 0 0 ∧
      HasDerivAt (fun t ↦ x_right 0 t) (-1) (τ 0) ∧
      HasDerivAt (fun θ ↦ x_right θ (τ 0)) dx_right 0 ∧
      HasDerivAt τ 1 0 ∧
      (∀ᶠ θ in 𝓝 (0 : ℝ), x_left θ (τ θ) = x_right θ (τ θ)) ∧
      dx_right = 2) ∧
    (∃ dR : ℝ → ℝ, HasDerivAt dR (-(1 / 2 : ℝ)) (1 / 2)) ∧
    (∃ ds : ℝ → ℝ → ℝ, HasDerivAt (fun σ ↦ ds (1 / 4) σ) (Real.exp (-1)) 1) := by
  dsimp only
  set α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 3, 2 / 3]
  set g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hα : α ∈ EuclideanSimplex 2 := by
    refine ⟨fun m ↦ ?_, ?_⟩
    · fin_cases m <;> simp [α]; norm_num
    · simp [α, Fin.sum_univ_two]
      norm_num
  refine ⟨⟨hα, ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨p_star, ⟨hp_mem, hp_min, _, hp_var⟩, _⟩ := existsUnique_simplexSteepestDescent hα g
    set q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 3, -(1 / 3)]
    have hq : q ∈ SimplexPerturbationSet 2 α := by
      intro m
      fin_cases m <;> simp [α, q, Fin.sum_univ_two] <;> norm_num
    have hq_norm : ‖g - q‖ ^ 2 = 8 / 9 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp [g, q]
      norm_num
    have hg_norm : ‖g‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp [g]
      norm_num
    have hp_ne : p_star ≠ 0 := by
      intro hp0
      have hle := hp_min q hq
      rw [hp0, sub_zero, hg_norm, hq_norm] at hle
      norm_num at hle
    have hp_pos : 0 < inner ℝ g p_star :=
      lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hp_ne) 2) hp_var
    exact ⟨p_star, hp_mem, hp_ne, hp_pos⟩
  · refine ⟨fun _ t ↦ t, fun θ t ↦ 2 * θ - t, fun θ ↦ θ, 2, ?_⟩
    have hx_left_diff :
        DifferentiableAt ℝ (Function.uncurry fun (t : ℝ) (θ : ℝ) ↦ (fun (_ : ℝ) (t : ℝ) ↦ t) θ t)
          (0, 0) :=
      differentiable_fst (0, 0)
    have hx_right_diff :
        DifferentiableAt ℝ (Function.uncurry fun (t : ℝ) (θ : ℝ) ↦ (fun θ t ↦ 2 * θ - t) θ t)
          (0, 0) :=
      ((differentiable_snd.const_mul (2 : ℝ)).sub differentiable_fst) (0, 0)
    have hf_left : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id (0 : ℝ)
    have hdx_left : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 0 := hasDerivAt_const (0 : ℝ) (0 : ℝ)
    have hf_right : HasDerivAt (fun t : ℝ ↦ 2 * (0 : ℝ) - t) (-1) 0 :=
      ((hasDerivAt_const (0 : ℝ) (2 * (0 : ℝ))).fun_sub (hasDerivAt_id (0 : ℝ))).congr_deriv
        (by ring)
    have hdx_right : HasDerivAt (fun θ : ℝ ↦ 2 * θ - (0 : ℝ)) 2 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).sub_const (0 : ℝ)).congr_deriv (by ring)
    have hτ : HasDerivAt (fun θ : ℝ ↦ θ) 1 0 := hasDerivAt_id (0 : ℝ)
    have hcont : ∀ᶠ θ in 𝓝 (0 : ℝ), θ = 2 * θ - θ :=
      Eventually.of_forall fun θ ↦ by ring
    have hjump := ipa_state_boundary_jump (τ := fun θ ↦ θ) hx_left_diff hx_right_diff
      hf_left hdx_left hf_right hdx_right hτ hcont
    exact ⟨hx_left_diff, hx_right_diff, hf_left, hdx_left, hf_right, hdx_right, hτ, hcont,
      by linarith⟩
  · let A : Fin 1 → ℝ := fun _ ↦ 1
    let B : Fin 1 → ℝ := fun _ ↦ 1
    let r : Fin 1 → ℝ := fun _ ↦ 2
    let ϑ : Fin 1 → ℝ → ℝ := fun _ _ ↦ 2
    let s : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1 / 2
    let s_j : ℝ → ℝ → ℝ := fun θ _ ↦ 1 / 2 + θ
    let ds_j : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let R_i : ℝ → ℝ → ℝ := fun θ τ ↦ 1 + (3 / 4 - θ / 2) * τ
    let dR_i : ℝ → ℝ := fun τ ↦ -(1 / 2 : ℝ) * τ
    have hact : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (-(1 / 4 : ℝ)) (1 / 4),
        0 < |ϑ 0 σ - s_j θ σ| ∧ |ϑ 0 σ - s_j θ σ| < r 0 := by
      intro σ _ θ hθ
      dsimp [ϑ, s_j, r]
      have hpos : 0 < 2 - (1 / 2 + θ) := by linarith [hθ.1, hθ.2]
      rw [abs_of_pos hpos]
      exact ⟨hpos, by linarith [hθ.1, hθ.2]⟩
    have hrate : ∀ θ ∈ Icc (-(1 / 4 : ℝ)) (1 / 4), ∀ σ ∈ Icc (0 : ℝ) 1,
        uncertaintyRate A B r ϑ
          (fun ℓ u ↦ Function.update (fun m ↦ s m u) 0 (s_j θ u) ℓ) 0 σ =
          3 / 4 - θ / 2 := by
      intro θ hθ σ _
      rw [uncertaintyRate_def, jointMonitoring_def, Fin.prod_univ_one]
      simp only [Function.update_self]
      rw [monitoringFun_def]
      dsimp [A, B, r, ϑ, s_j]
      have hpos : 0 < 2 - (1 / 2 + θ) := by linarith [hθ.1, hθ.2]
      have hnn : 0 ≤ 1 - (2 - (1 / 2 + θ)) / 2 := by linarith [hθ.1, hθ.2]
      rw [abs_of_pos hpos, max_eq_right hnn]
      ring
    have hR_deriv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun θ ↦ R_i θ τ) (dR_i τ) 0 := by
      intro τ _
      have hsub : HasDerivAt (fun θ : ℝ ↦ (3 / 4 : ℝ) - θ / 2) (-(1 / 2 : ℝ)) 0 :=
        ((hasDerivAt_const (0 : ℝ) (3 / 4 : ℝ)).fun_sub
          ((hasDerivAt_id' (0 : ℝ)).div_const (2 : ℝ))).congr_deriv (by ring)
      exact (hsub.mul_const τ).const_add 1
    have hR_eq : ∀ θ ∈ Icc ((0 : ℝ) - 1 / 4) (0 + 1 / 4), ∀ τ ∈ Icc (0 : ℝ) 1,
        R_i θ τ = R_i θ 0 + ∫ σ in (0 : ℝ)..τ,
          uncertaintyRate A B r ϑ
            (fun ℓ u ↦ Function.update (fun m ↦ s m u) 0 (s_j θ u) ℓ) 0 σ := by
      intro θ hθ τ hτ
      have hθ' : θ ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) := by rwa [zero_sub, zero_add] at hθ
      have hcongr : (∫ σ in (0 : ℝ)..τ,
          uncertaintyRate A B r ϑ
            (fun ℓ u ↦ Function.update (fun m ↦ s m u) 0 (s_j θ u) ℓ) 0 σ) =
          ∫ _ in (0 : ℝ)..τ, (3 / 4 - θ / 2) :=
        intervalIntegral.integral_congr fun σ hσ ↦
          hrate θ hθ' σ (uIcc_subset_Icc (left_mem_Icc.2 zero_le_one) hτ hσ)
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
      dsimp [R_i]
      ring
    have hact' : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc ((0 : ℝ) - 1 / 4) (0 + 1 / 4),
        0 < |ϑ 0 σ - s_j θ σ| ∧ |ϑ 0 σ - s_j θ σ| < r 0 :=
      fun σ hσ θ hθ ↦ hact σ hσ θ (by rwa [zero_sub, zero_add] at hθ)
    have hsj_deriv : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc ((0 : ℝ) - 1 / 4) (0 + 1 / 4),
        HasDerivAt (fun η ↦ s_j η σ) (ds_j θ σ) θ := fun _ _ θ _ ↦
      ((hasDerivAt_id θ).const_add (1 / 2 : ℝ)).congr_of_eventuallyEq
        (f := fun η : ℝ ↦ 1 / 2 + η) (Eventually.of_forall fun η ↦ by ring)
    have hode := ipa_uncertainty_ode A B (by norm_num : (0 : ℝ) < r 0) 0 ϑ s s_j ds_j
      R_i dR_i (t₀ := 0) (t₁ := 1) (δ := 1 / 4) (θ₀ := 0) (dR₀ := 0) (t := 1 / 2)
      (by norm_num) (by norm_num) (fun _ ↦ continuous_const) (fun _ ↦ continuous_const)
      (continuousOn_const.add continuousOn_snd) continuousOn_const
      hsj_deriv hact' (fun _ _ ↦ by simp [s_j, s])
      (by simpa [R_i] using hasDerivAt_const (0 : ℝ) (1 : ℝ))
      hR_deriv hR_eq
    refine ⟨dR_i, hode.congr_deriv ?_⟩
    have hsign : Real.sign (ϑ 0 (1 / 2) - s 0 (1 / 2)) = 1 :=
      Real.sign_of_pos (by dsimp [ϑ, s]; norm_num)
    have herase : (Finset.univ.erase (0 : Fin 1) : Finset (Fin 1)) = ∅ := by decide
    rw [herase, Finset.prod_empty, hsign]
    dsimp [B, r, ds_j]
    ring
  · let s : ℝ → ℝ → ℝ := fun θ σ ↦ θ * (1 - (1 - σ) * Real.exp (-σ))
    let ds : ℝ → ℝ → ℝ := fun _ σ ↦ 1 - (1 - σ) * Real.exp (-σ)
    have hphi_cont : Continuous (fun σ : ℝ ↦ 1 - (1 - σ) * Real.exp (-σ)) :=
      continuous_const.sub ((continuous_const.sub continuous_id).mul
        (Real.continuous_exp.comp continuous_neg))
    have hs_box : ContinuousOn (Function.uncurry fun σ θ ↦ s θ σ)
        (Icc (0 : ℝ) 2 ×ˢ Icc ((1 / 4 : ℝ) - 1 / 4) (1 / 4 + 1 / 4)) :=
      continuousOn_snd.mul (hphi_cont.continuousOn.comp continuousOn_fst fun _ h ↦ h.1)
    have hds_box : ContinuousOn (Function.uncurry fun σ θ ↦ ds θ σ)
        (Icc (0 : ℝ) 2 ×ˢ Icc ((1 / 4 : ℝ) - 1 / 4) (1 / 4 + 1 / 4)) :=
      hphi_cont.continuousOn.comp continuousOn_fst fun _ h ↦ h.1
    have houter := pi_ipa_volterra_counterexample.1
    have hpi := ipa_practical_pi_mode_deriv (M := 1) 2 1 0 2 0 2 1 (1 / 4) (1 / 4) 0 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ 0) (fun _ ↦ 1 / 4) (fun _ ↦ 1) (fun _ _ ↦ 1) s ds
      (fun _ ↦ continuous_const) hs_box hds_box
      (fun σ _ θ _ ↦ by
        simpa [s, ds] using (hasDerivAt_id θ).mul_const (1 - (1 - σ) * Real.exp (-σ)))
      (by simpa [s] using hasDerivAt_const (1 / 4 : ℝ) (0 : ℝ))
      (fun _ _ ↦ by norm_num) (hasDerivAt_const (1 / 4 : ℝ) (0 : ℝ))
      (fun θ _ σ _ ↦ by
        have h0 : s θ 0 = 0 := by dsimp [s]; simp
        rw [h0, zero_add]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
          mul_one]
        have hsum_eq : (1 / 4 : ℝ) + (θ - 1 / 4) = θ := by ring
        have hrew_int :
            (∫ u in (0 : ℝ)..σ,
              (2 * ((1 / 4 + (θ - 1 / 4)) - s θ u) +
                1 * ∫ v in (0 : ℝ)..u, ((1 / 4 + (θ - 1 / 4)) - s θ v))) =
              ∫ u in (0 : ℝ)..σ, (2 * (θ - s θ u) + ∫ v in (0 : ℝ)..u, (θ - s θ v)) := by
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          rw [hsum_eq, one_mul]
        rw [hrew_int]
        exact houter θ σ)
    refine ⟨ds, hpi.congr_deriv ?_⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      mul_one, sub_zero, mul_zero, intervalIntegral.integral_const, smul_eq_mul]
    have hds_int : (∫ σ in (0 : ℝ)..1, ds (1 / 4) σ) = 1 - Real.exp (-1) := by
      have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
      have h2 : IntervalIntegrable (fun σ : ℝ ↦ (1 - σ) * Real.exp (-σ)) volume 0 1 :=
        ((continuous_const.sub continuous_id).mul
          (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 1
      have hsub := intervalIntegral.integral_sub h1 h2
      have hint_exp : (∫ σ in (0 : ℝ)..1, (1 - σ) * Real.exp (-σ)) = Real.exp (-1) := by
        simpa using witness_pi_inner_integral 1
      dsimp [ds]
      rw [hsub, intervalIntegral.integral_const, smul_eq_mul, hint_exp]
      ring
    rw [hds_int]
    have hds1 : ds (1 / 4) 1 = 1 := by dsimp [ds]; ring
    rw [hds1]
    ring

end Papers.arxiv_2210_01294
