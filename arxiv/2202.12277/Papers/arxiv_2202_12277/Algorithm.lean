module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grand-Clément, Christian Kroer,
   "Solving Optimization Problems with Blackwell Approachability", arXiv:2202.12277,
   https://arxiv.org/abs/2202.12277, DOI: https://doi.org/10.1287/moor.2023.1376. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Optimization.Conic.PolarDistance

/-!
# Conic Blackwell Algorithm (CBA) and Conic Blackwell Algorithm Plus (CBA+)

This module formalizes the core algorithmic primitives, iterative trajectories, non-degeneracy
persistence, and single-step linear improvement inequalities for the Conic Blackwell Algorithm
(CBA) and Conic Blackwell Algorithm Plus (CBA+) of Julien Grand-Clément and Christian Kroer,
*Solving optimization problems with Blackwell approachability* (`arXiv:2202.12277`), working in
arbitrary complete real inner product spaces `E`:

1. **Instantaneous payoff vectors (`payoffVec`)**: the lifted Blackwell payoff
   `WithLp.toLp 2 (inner ℝ f x / κ, -f)`, squared-norm identity, and corrected `√2 * L` bound
   under `‖x‖ ≤ κ`, `‖f‖ ≤ L` (addressing the missing `√2` refuted in `Errata.lean`).
2. **Decision selection (`chooseDecision`, `chooseDecisionCBA`)**: perspective extraction from
   `ProperCone.liftedCone` with default `x₀`, feasibility in `X`, and Blackwell forcing
   orthogonality (`inner ℝ u (payoffVec κ f (chooseDecision κ x₀ u)) = 0` and CBA analogue).
3. **Payoff aggregation (`updatePayoffCBA`, `updatePayoffCBAp`) and recursive trajectories
   (`cbaAggregate`, `cbaDecision`, `cbapAggregate`, `cbapDecision`)**: `0`-indexed trajectories
   (`t = 0` is `t = 1` in the paper) using the repaired projected initialization for CBA+
   (`C.proj (ω 0 • payoffVec κ (loss 0 x₀) x₀)`, Erratum 3), cone monotonicity
   (`cbap_polar_coneLe_init`, `cbap_polar_coneLe_step`), and squared potential recursions
   (`cba_infDist_polar_sq_step`, `cbap_norm_sq_step`).
4. **Non-degeneracy persistence**: once `C.proj u ≠ 0` (CBA) or `u ≠ 0` (CBA+), all future
   iterates stay nonzero (`cba_proj_ne_zero_step`, `cbap_ne_zero_step`, inductive persistence).
5. **Single-step linear improvement inequalities**: exact descent bounds on
   `inner ℝ f xCurr - inner ℝ f xPrev` for CBA+ and CBA (guarded nonzero and unconditional
   `0 / 0 = 0` forms) plus `max |u.fst| ‖WithLp.toLp ⊤ (WithLp.ofLp u.snd)‖ = u.fst`.
6. **Concrete `[Nontrivial]` witnesses**: active witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.«arxiv-2202.12277».payoffVec`, `payoffVec_def`, `payoffVec_fst`, `payoffVec_snd`,
  `norm_payoffVec_sq`, `norm_payoffVec_le_sqrt_two_mul`.
- `Papers.«arxiv-2202.12277».chooseDecision`, `chooseDecision_def`, `chooseDecision_of_fst_eq_zero`,
  `chooseDecision_of_fst_ne_zero`, `chooseDecision_mem_of_mem_liftedCone`,
  `inner_payoffVec_chooseDecision_eq_zero`, `chooseDecisionCBA`, `chooseDecisionCBA_def`,
  `chooseDecisionCBA_apply`, `chooseDecisionCBA_mem`,
  `inner_proj_payoffVec_chooseDecisionCBA_eq_zero`.
- `Papers.«arxiv-2202.12277».updatePayoffCBA`, `updatePayoffCBA_def`, `updatePayoffCBA_apply`,
  `updatePayoffCBAp`, `updatePayoffCBAp_def`, `updatePayoffCBAp_apply`, `updatePayoffCBAp_mem`.
- `Papers.«arxiv-2202.12277».cbaAggregate`, `cbaAggregate_def`, `cbaAggregate_zero`,
  `cbaAggregate_succ`,
  `cbaDecision`, `cbaDecision_def`, `cbaDecision_zero`, `cbaDecision_succ`,
  `cbaAggregate_eq_sum`, `cbaDecision_mem`, `cbapAggregate`, `cbapAggregate_def`,
  `cbapAggregate_zero`, `cbapAggregate_succ`, `cbapDecision`, `cbapDecision_def`,
  `cbapDecision_zero`, `cbapDecision_succ`, `cbapAggregate_mem`, `cbapDecision_mem`.
- `Papers.«arxiv-2202.12277».cbap_polar_coneLe_init`, `cbap_polar_coneLe_step`,
  `cba_infDist_polar_sq_step`, `cbap_norm_sq_step`.
- `Papers.«arxiv-2202.12277».cba_proj_ne_zero_step`, `cbap_ne_zero_step`, `cba_proj_ne_zero_of_le`,
  `cbap_ne_zero_of_le`, `cbaAggregate_proj_ne_zero_of_le`, `cbapAggregate_ne_zero_of_le`.
- `Papers.«arxiv-2202.12277».cbap_step_eq_zero_imp`, `cbap_step_inner_improvement_of_ne_zero`,
  `cbap_step_inner_improvement`, `cba_step_proj_eq_zero_imp`,
  `cba_step_inner_improvement_of_ne_zero`, `cba_step_inner_improvement`,
  `supNorm_eq_fst_of_mem_liftedCone`.
- `Papers.«arxiv-2202.12277».fin2_cbap_chooseDecision_update_witness`,
  `fin2_cba_cbap_nondegenerate_step_witness`, `fin2_cbap_step_inner_improvement_witness`.

## Source correspondence

Anchored to `arXiv:2202.12277`:

- `\label{sec:cba-algorithm}`, `\label{alg:CBAp}` (`text/conic-blackwell-algorithm.tex:18-76`):
  `payoffVec`, `chooseDecision`, `chooseDecisionCBA`, `updatePayoffCBA`, `updatePayoffCBAp`,
  `cbaAggregate`, `cbaDecision`, `cbapAggregate`, `cbapDecision`.
- `\label{eq:blackwell-forcing}`, `\label{eq:proof-lin-avg-step-1}`, `\label{eq:v-u-C-polar}`,
  `\label{eq:norm-proj-smaller-than-norm}` (`text/conic-blackwell-algorithm.tex:134-218`):
  `inner_payoffVec_chooseDecision_eq_zero`, `inner_proj_payoffVec_chooseDecisionCBA_eq_zero`,
  `cbap_polar_coneLe_step`, `cba_infDist_polar_sq_step`, `cbap_norm_sq_step`.
- `\label{lem:non-degenerate-update}` (`text/appendices.tex:104-141`):
  `cba_proj_ne_zero_step`, `cbap_ne_zero_step`, `cba_proj_ne_zero_of_le`, `cbap_ne_zero_of_le`,
  `cbaAggregate_proj_ne_zero_of_le`, `cbapAggregate_ne_zero_of_le`.
- `\label{th:alternation-works-bilinear-case}`, `\label{app:proof-alternation-is-improving}`
  (`text/conic-blackwell-algorithm.tex:293-301`, `text/appendices.tex:144-201`):
  `cbap_step_inner_improvement_of_ne_zero`, `cbap_step_inner_improvement`,
  `cba_step_inner_improvement_of_ne_zero`, `cba_step_inner_improvement`,
  `supNorm_eq_fst_of_mem_liftedCone`.
-/

@[expose] public section

namespace ProperCone
export PaperLib.ProperCone (ConeLe)
end ProperCone

namespace Papers.arxiv_2202_12277

/-! ### 1. Instantaneous payoff vectors -/

section PayoffVec

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Instantaneous lifted Blackwell payoff vector `(⟨f, x⟩ / κ, -f)` in `WithLp 2 (ℝ × E)` for
scaling height `κ`, loss vector `f`, and decision `x`. -/
noncomputable def payoffVec (κ : ℝ) (f x : E) : WithLp 2 (ℝ × E) :=
  WithLp.toLp 2 (inner ℝ f x / κ, -f)

lemma payoffVec_def (κ : ℝ) (f x : E) :
    payoffVec κ f x = WithLp.toLp 2 (inner ℝ f x / κ, -f) := rfl

@[simp, grind =] lemma payoffVec_fst (κ : ℝ) (f x : E) :
    (payoffVec κ f x).fst = inner ℝ f x / κ := rfl

@[simp, grind =] lemma payoffVec_snd (κ : ℝ) (f x : E) :
    (payoffVec κ f x).snd = -f := rfl

/-- Exact squared Euclidean norm of `payoffVec κ f x`:
`‖payoffVec κ f x‖ ^ 2 = (inner ℝ f x / κ) ^ 2 + ‖f‖ ^ 2`. -/
theorem norm_payoffVec_sq (κ : ℝ) (f x : E) :
    ‖payoffVec κ f x‖ ^ 2 = (inner ℝ f x / κ) ^ 2 + ‖f‖ ^ 2 := by
  rw [payoffVec_def, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
    Real.norm_eq_abs, sq_abs, norm_neg]

/-- Corrected Euclidean norm bound for `payoffVec`: if `0 < κ`, `‖x‖ ≤ κ`, `‖f‖ ≤ L`, and `0 ≤ L`,
then `‖payoffVec κ f x‖ ≤ √2 * L`. -/
theorem norm_payoffVec_le_sqrt_two_mul {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    {f x : E} (hx : ‖x‖ ≤ κ) (hf : ‖f‖ ≤ L) :
    ‖payoffVec κ f x‖ ≤ √2 * L := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_payoffVec_sq, mul_pow, Real.sq_sqrt zero_le_two]
  have hdiv_abs : |inner ℝ f x / κ| ≤ L := by
    rw [abs_div, abs_of_pos hκ]
    exact (div_le_iff₀ hκ).mpr
      ((abs_real_inner_le_norm f x).trans (mul_le_mul hf hx (norm_nonneg x) hL))
  have hdiv_sq : (inner ℝ f x / κ) ^ 2 ≤ L ^ 2 := by
    rw [← sq_abs (inner ℝ f x / κ)]
    exact (sq_le_sq₀ (abs_nonneg _) hL).mpr hdiv_abs
  linarith [(sq_le_sq₀ (norm_nonneg f) hL).mpr hf]

end PayoffVec

/-! ### 2. Decision selection and Blackwell forcing -/

section ChooseDecision

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Perspective decision extractor `chooseDecision κ x₀ u` for CBA+: returns the default decision
`x₀` when `u.fst = 0`, and `(κ / u.fst) • u.snd` otherwise. -/
noncomputable def chooseDecision (κ : ℝ) (x₀ : E) (u : WithLp 2 (ℝ × E)) : E :=
  if u.fst = 0 then x₀ else (κ / u.fst) • u.snd

lemma chooseDecision_def (κ : ℝ) (x₀ : E) (u : WithLp 2 (ℝ × E)) :
    chooseDecision κ x₀ u = if u.fst = 0 then x₀ else (κ / u.fst) • u.snd := rfl

@[simp, grind =] lemma chooseDecision_of_fst_eq_zero {κ : ℝ} {x₀ : E} {u : WithLp 2 (ℝ × E)}
    (hu : u.fst = 0) : chooseDecision κ x₀ u = x₀ := by
  rw [chooseDecision_def, ite_eq_left_iff]; exact fun h ↦ absurd hu h

@[simp, grind =] lemma chooseDecision_of_fst_ne_zero {κ : ℝ} {x₀ : E} {u : WithLp 2 (ℝ × E)}
    (hu : u.fst ≠ 0) : chooseDecision κ x₀ u = (κ / u.fst) • u.snd := by
  rw [chooseDecision_def, ite_eq_right_iff]; exact fun h ↦ absurd h hu

/-- Every vector `u` in `ProperCone.liftedCone` maps via `chooseDecision κ x₀ u` to a feasible
decision in `X`, provided `x₀ ∈ X`. -/
theorem chooseDecision_mem_of_mem_liftedCone {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    {x₀ : E} (hx₀ : x₀ ∈ X) {u : WithLp 2 (ℝ × E)}
    (hu : u ∈ ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) :
    chooseDecision κ x₀ u ∈ X := by
  rcases ProperCone.mem_liftedCone_iff.mp hu with ⟨h₀, _⟩ | ⟨hpos, hX⟩
  · rwa [chooseDecision_of_fst_eq_zero h₀]
  · rwa [chooseDecision_of_fst_ne_zero hpos.ne']

/-- **Blackwell forcing for CBA+**: for every `u` in `ProperCone.liftedCone` and any loss vector
`f : E`, the chosen decision `chooseDecision κ x₀ u` makes `payoffVec κ f (chooseDecision κ x₀ u)`
orthogonal to `u`. -/
theorem inner_payoffVec_chooseDecision_eq_zero {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    (x₀ : E) {u : WithLp 2 (ℝ × E)}
    (hu : u ∈ ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) (f : E) :
    inner ℝ u (payoffVec κ f (chooseDecision κ x₀ u)) = 0 := by
  rw [WithLp.prod_inner_apply]
  change inner ℝ u.fst (payoffVec κ f (chooseDecision κ x₀ u)).fst +
      inner ℝ u.snd (payoffVec κ f (chooseDecision κ x₀ u)).snd = 0
  rw [payoffVec_fst, payoffVec_snd, RCLike.inner_apply, RCLike.conj_to_real, inner_neg_right]
  rcases ProperCone.mem_liftedCone_iff.mp hu with ⟨h₀, h₁⟩ | ⟨hpos, _⟩
  · simp [h₀, h₁]
  · rw [chooseDecision_of_fst_ne_zero hpos.ne', inner_smul_right, real_inner_comm u.snd f]
    field_simp [hκ.ne', hpos.ne']
    ring

variable [CompleteSpace E]

/-- Decision extractor `chooseDecisionCBA C κ x₀ u` for CBA, defined by projecting `u` onto the
proper cone `C` and applying `chooseDecision`. -/
noncomputable def chooseDecisionCBA (C : ProperCone ℝ (WithLp 2 (ℝ × E)))
    (κ : ℝ) (x₀ : E) (u : WithLp 2 (ℝ × E)) : E :=
  chooseDecision κ x₀ (C.proj u)

lemma chooseDecisionCBA_def (C : ProperCone ℝ (WithLp 2 (ℝ × E))) (κ : ℝ) (x₀ : E) :
    chooseDecisionCBA C κ x₀ = fun u ↦ chooseDecision κ x₀ (C.proj u) := rfl

@[simp, grind =] lemma chooseDecisionCBA_apply (C : ProperCone ℝ (WithLp 2 (ℝ × E)))
    (κ : ℝ) (x₀ : E) (u : WithLp 2 (ℝ × E)) :
    chooseDecisionCBA C κ x₀ u = chooseDecision κ x₀ (C.proj u) := rfl

/-- For `C = ProperCone.liftedCone ...` and `x₀ ∈ X`, `chooseDecisionCBA C κ x₀ u` always belongs
to `X`. -/
theorem chooseDecisionCBA_mem {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    {x₀ : E} (hx₀ : x₀ ∈ X) (u : WithLp 2 (ℝ × E)) :
    chooseDecisionCBA (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ x₀ u ∈ X :=
  chooseDecision_mem_of_mem_liftedCone hx₀
    ((ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd).proj_mem u)

/-- **Blackwell forcing for CBA**: for `C = ProperCone.liftedCone ...` and any `u`, `f`, the CBA
decision makes `payoffVec κ f (chooseDecisionCBA C κ x₀ u)` orthogonal to `C.proj u`. -/
theorem inner_proj_payoffVec_chooseDecisionCBA_eq_zero {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    (x₀ : E) (u : WithLp 2 (ℝ × E)) (f : E) :
    let C := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
    inner ℝ (C.proj u) (payoffVec κ f (chooseDecisionCBA C κ x₀ u)) = 0 :=
  inner_payoffVec_chooseDecision_eq_zero x₀
    ((ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd).proj_mem u) f

end ChooseDecision

/-! ### 3. Payoff updates and CBA / CBA+ trajectories -/

section UpdatesAndTrajectories

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unprojected payoff aggregation step of CBA: `u + ω • payoffVec κ f x`. -/
noncomputable def updatePayoffCBA (κ : ℝ) (u : WithLp 2 (ℝ × E)) (x f : E) (ω : ℝ) :
    WithLp 2 (ℝ × E) :=
  u + ω • payoffVec κ f x

lemma updatePayoffCBA_def (κ : ℝ) :
    updatePayoffCBA (E := E) κ = fun u x f ω ↦ u + ω • payoffVec κ f x := rfl

@[simp, grind =] lemma updatePayoffCBA_apply (κ : ℝ) (u : WithLp 2 (ℝ × E)) (x f : E) (ω : ℝ) :
    updatePayoffCBA κ u x f ω = u + ω • payoffVec κ f x := rfl

variable [CompleteSpace E]

/-- Projected payoff aggregation step of CBA+: `C.proj (u + ω • payoffVec κ f x)`. -/
noncomputable def updatePayoffCBAp (C : ProperCone ℝ (WithLp 2 (ℝ × E)))
    (κ : ℝ) (u : WithLp 2 (ℝ × E)) (x f : E) (ω : ℝ) : WithLp 2 (ℝ × E) :=
  C.proj (u + ω • payoffVec κ f x)

lemma updatePayoffCBAp_def (C : ProperCone ℝ (WithLp 2 (ℝ × E))) (κ : ℝ) :
    updatePayoffCBAp C κ = fun u x f ω ↦ C.proj (u + ω • payoffVec κ f x) := rfl

@[simp, grind =] lemma updatePayoffCBAp_apply (C : ProperCone ℝ (WithLp 2 (ℝ × E)))
    (κ : ℝ) (u : WithLp 2 (ℝ × E)) (x f : E) (ω : ℝ) :
    updatePayoffCBAp C κ u x f ω = C.proj (u + ω • payoffVec κ f x) := rfl

/-- Every CBA+ payoff update belongs to the cone `C`. -/
theorem updatePayoffCBAp_mem (C : ProperCone ℝ (WithLp 2 (ℝ × E)))
    (κ : ℝ) (u : WithLp 2 (ℝ × E)) (x f : E) (ω : ℝ) :
    updatePayoffCBAp C κ u x f ω ∈ C :=
  C.proj_mem _

/-- Recursive aggregate payoff trajectory `u_t` of CBA (`t = 0` corresponds to `t = 1` in the
paper) driven by a loss oracle `loss : ℕ → E → E` and payoff weights `ω : ℕ → ℝ`. -/
noncomputable def cbaAggregate (C : ProperCone ℝ (WithLp 2 (ℝ × E)))
    (κ : ℝ) (x₀ : E) (ω : ℕ → ℝ) (loss : ℕ → E → E) : ℕ → WithLp 2 (ℝ × E)
  | 0 => ω 0 • payoffVec κ (loss 0 x₀) x₀
  | t + 1 =>
    let u := cbaAggregate C κ x₀ ω loss t
    let x := chooseDecisionCBA C κ x₀ u
    updatePayoffCBA κ u x (loss (t + 1) x) (ω (t + 1))

/-- Recursive decision trajectory `x_t` of CBA (`t = 0` corresponds to `t = 1` in the paper). -/
noncomputable def cbaDecision (C : ProperCone ℝ (WithLp 2 (ℝ × E)))
    (κ : ℝ) (x₀ : E) (ω : ℕ → ℝ) (loss : ℕ → E → E) : ℕ → E
  | 0 => x₀
  | t + 1 => chooseDecisionCBA C κ x₀ (cbaAggregate C κ x₀ ω loss t)

lemma cbaAggregate_def (C : ProperCone ℝ (WithLp 2 (ℝ × E)))
    (κ : ℝ) (x₀ : E) (ω : ℕ → ℝ) (loss : ℕ → E → E) (t : ℕ) :
    cbaAggregate C κ x₀ ω loss t = match t with
      | 0 => ω 0 • payoffVec κ (loss 0 x₀) x₀
      | k + 1 =>
        let u := cbaAggregate C κ x₀ ω loss k
        let x := chooseDecisionCBA C κ x₀ u
        updatePayoffCBA κ u x (loss (k + 1) x) (ω (k + 1)) := by
  cases t <;> rfl

@[simp, grind =] lemma cbaAggregate_zero (C : ProperCone ℝ (WithLp 2 (ℝ × E)))
    (κ : ℝ) (x₀ : E) (ω : ℕ → ℝ) (loss : ℕ → E → E) :
    cbaAggregate C κ x₀ ω loss 0 = ω 0 • payoffVec κ (loss 0 x₀) x₀ := rfl

@[simp, grind =] lemma cbaAggregate_succ (C : ProperCone ℝ (WithLp 2 (ℝ × E)))
    (κ : ℝ) (x₀ : E) (ω : ℕ → ℝ) (loss : ℕ → E → E) (t : ℕ) :
    cbaAggregate C κ x₀ ω loss (t + 1) =
      updatePayoffCBA κ (cbaAggregate C κ x₀ ω loss t)
        (cbaDecision C κ x₀ ω loss (t + 1))
        (loss (t + 1) (cbaDecision C κ x₀ ω loss (t + 1))) (ω (t + 1)) := rfl

lemma cbaDecision_def (C : ProperCone ℝ (WithLp 2 (ℝ × E)))
    (κ : ℝ) (x₀ : E) (ω : ℕ → ℝ) (loss : ℕ → E → E) :
    cbaDecision C κ x₀ ω loss = fun t ↦ match t with
      | 0 => x₀
      | k + 1 => chooseDecisionCBA C κ x₀ (cbaAggregate C κ x₀ ω loss k) := rfl

@[simp, grind =] lemma cbaDecision_zero (C : ProperCone ℝ (WithLp 2 (ℝ × E)))
    (κ : ℝ) (x₀ : E) (ω : ℕ → ℝ) (loss : ℕ → E → E) :
    cbaDecision C κ x₀ ω loss 0 = x₀ := rfl

@[simp, grind =] lemma cbaDecision_succ (C : ProperCone ℝ (WithLp 2 (ℝ × E)))
    (κ : ℝ) (x₀ : E) (ω : ℕ → ℝ) (loss : ℕ → E → E) (t : ℕ) :
    cbaDecision C κ x₀ ω loss (t + 1) =
      chooseDecisionCBA C κ x₀ (cbaAggregate C κ x₀ ω loss t) := rfl

/-- Closed-form sum representation of the CBA aggregate payoff:
`cbaAggregate C κ x₀ ω loss t` equals
`∑ τ ∈ Finset.range (t + 1), ω τ • payoffVec κ (loss τ (x τ)) (x τ)`. -/
theorem cbaAggregate_eq_sum (C : ProperCone ℝ (WithLp 2 (ℝ × E)))
    (κ : ℝ) (x₀ : E) (ω : ℕ → ℝ) (loss : ℕ → E → E) (t : ℕ) :
    cbaAggregate C κ x₀ ω loss t =
      ∑ τ ∈ Finset.range (t + 1),
        ω τ • payoffVec κ (loss τ (cbaDecision C κ x₀ ω loss τ))
          (cbaDecision C κ x₀ ω loss τ) := by
  induction t with
  | zero => rw [cbaAggregate_zero, Finset.sum_range_one, cbaDecision_zero]
  | succ t ih => rw [cbaAggregate_succ, updatePayoffCBA_apply, ih, ← Finset.sum_range_succ]

/-- Every decision generated by `cbaDecision` for `C = ProperCone.liftedCone ...` belongs to `X`,
provided `x₀ ∈ X`. -/
theorem cbaDecision_mem {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    {x₀ : E} (hx₀ : x₀ ∈ X) (ω : ℕ → ℝ) (loss : ℕ → E → E) (t : ℕ) :
    cbaDecision (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ x₀ ω loss t ∈ X := by
  cases t with
  | zero => exact hx₀
  | succ t => exact chooseDecisionCBA_mem hx₀ _

/-- Recursive aggregate payoff trajectory `u_t` of CBA+ (`t = 0` corresponds to `t = 1` in the
paper) with the repaired projected initialization `u 0 = C.proj (ω 0 • payoffVec κ (loss 0 x₀) x₀)`
(addressing Erratum 3). -/
noncomputable def cbapAggregate (C : ProperCone ℝ (WithLp 2 (ℝ × E)))
    (κ : ℝ) (x₀ : E) (ω : ℕ → ℝ) (loss : ℕ → E → E) : ℕ → WithLp 2 (ℝ × E)
  | 0 => C.proj (ω 0 • payoffVec κ (loss 0 x₀) x₀)
  | t + 1 =>
    let u := cbapAggregate C κ x₀ ω loss t
    let x := chooseDecision κ x₀ u
    updatePayoffCBAp C κ u x (loss (t + 1) x) (ω (t + 1))

/-- Recursive decision trajectory `x_t` of CBA+ (`t = 0` corresponds to `t = 1` in the paper). -/
noncomputable def cbapDecision (C : ProperCone ℝ (WithLp 2 (ℝ × E)))
    (κ : ℝ) (x₀ : E) (ω : ℕ → ℝ) (loss : ℕ → E → E) : ℕ → E
  | 0 => x₀
  | t + 1 => chooseDecision κ x₀ (cbapAggregate C κ x₀ ω loss t)

lemma cbapAggregate_def (C : ProperCone ℝ (WithLp 2 (ℝ × E)))
    (κ : ℝ) (x₀ : E) (ω : ℕ → ℝ) (loss : ℕ → E → E) (t : ℕ) :
    cbapAggregate C κ x₀ ω loss t = match t with
      | 0 => C.proj (ω 0 • payoffVec κ (loss 0 x₀) x₀)
      | k + 1 =>
        let u := cbapAggregate C κ x₀ ω loss k
        let x := chooseDecision κ x₀ u
        updatePayoffCBAp C κ u x (loss (k + 1) x) (ω (k + 1)) := by
  cases t <;> rfl

@[simp, grind =] lemma cbapAggregate_zero (C : ProperCone ℝ (WithLp 2 (ℝ × E)))
    (κ : ℝ) (x₀ : E) (ω : ℕ → ℝ) (loss : ℕ → E → E) :
    cbapAggregate C κ x₀ ω loss 0 = C.proj (ω 0 • payoffVec κ (loss 0 x₀) x₀) := rfl

@[simp, grind =] lemma cbapAggregate_succ (C : ProperCone ℝ (WithLp 2 (ℝ × E)))
    (κ : ℝ) (x₀ : E) (ω : ℕ → ℝ) (loss : ℕ → E → E) (t : ℕ) :
    cbapAggregate C κ x₀ ω loss (t + 1) =
      updatePayoffCBAp C κ (cbapAggregate C κ x₀ ω loss t)
        (cbapDecision C κ x₀ ω loss (t + 1))
        (loss (t + 1) (cbapDecision C κ x₀ ω loss (t + 1))) (ω (t + 1)) := rfl

lemma cbapDecision_def (C : ProperCone ℝ (WithLp 2 (ℝ × E)))
    (κ : ℝ) (x₀ : E) (ω : ℕ → ℝ) (loss : ℕ → E → E) :
    cbapDecision C κ x₀ ω loss = fun t ↦ match t with
      | 0 => x₀
      | k + 1 => chooseDecision κ x₀ (cbapAggregate C κ x₀ ω loss k) := rfl

@[simp, grind =] lemma cbapDecision_zero (C : ProperCone ℝ (WithLp 2 (ℝ × E)))
    (κ : ℝ) (x₀ : E) (ω : ℕ → ℝ) (loss : ℕ → E → E) :
    cbapDecision C κ x₀ ω loss 0 = x₀ := rfl

@[simp, grind =] lemma cbapDecision_succ (C : ProperCone ℝ (WithLp 2 (ℝ × E)))
    (κ : ℝ) (x₀ : E) (ω : ℕ → ℝ) (loss : ℕ → E → E) (t : ℕ) :
    cbapDecision C κ x₀ ω loss (t + 1) =
      chooseDecision κ x₀ (cbapAggregate C κ x₀ ω loss t) := rfl

/-- Every CBA+ aggregate iterate belongs to the cone `C` (enabled for `t = 0` by the repaired
projected initialization). -/
theorem cbapAggregate_mem (C : ProperCone ℝ (WithLp 2 (ℝ × E)))
    (κ : ℝ) (x₀ : E) (ω : ℕ → ℝ) (loss : ℕ → E → E) (t : ℕ) :
    cbapAggregate C κ x₀ ω loss t ∈ C := by
  cases t with
  | zero => exact C.proj_mem _
  | succ t => exact updatePayoffCBAp_mem C κ _ _ _ _

/-- Every decision generated by `cbapDecision` for `C = ProperCone.liftedCone ...` belongs to `X`,
provided `x₀ ∈ X`. -/
theorem cbapDecision_mem {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    {x₀ : E} (hx₀ : x₀ ∈ X) (ω : ℕ → ℝ) (loss : ℕ → E → E) (t : ℕ) :
    cbapDecision (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ x₀ ω loss t ∈ X := by
  cases t with
  | zero => exact hx₀
  | succ t => exact chooseDecision_mem_of_mem_liftedCone hx₀ (cbapAggregate_mem _ κ x₀ ω loss t)

end UpdatesAndTrajectories

/-! ### 4. One-step cone order and potential bounds -/

section StepRecurrences

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Base-case polar cone comparison for CBA+ initialization:
`C.polar.ConeLe (C.proj (ω • v)) (ω • v)`. -/
theorem cbap_polar_coneLe_init (C : ProperCone ℝ (WithLp 2 (ℝ × E)))
    (v : WithLp 2 (ℝ × E)) (ω : ℝ) :
    C.polar.ConeLe (C.proj (ω • v)) (ω • v) :=
  C.sub_proj_mem_polar (ω • v)

/-- One-step polar cone comparison for CBA+:
`C.polar.ConeLe (C.proj (u + ω • v) - u) (ω • v)`. -/
theorem cbap_polar_coneLe_step (C : ProperCone ℝ (WithLp 2 (ℝ × E)))
    (u v : WithLp 2 (ℝ × E)) (ω : ℝ) :
    C.polar.ConeLe (C.proj (u + ω • v) - u) (ω • v) := by
  have h := C.sub_proj_mem_polar (u + ω • v)
  rwa [show (u + ω • v) - C.proj (u + ω • v) = ω • v - (C.proj (u + ω • v) - u) by abel] at h

/-- One-step squared polar-distance recursion for CBA: for `C = ProperCone.liftedCone ...` and
`u' = updatePayoffCBA κ u (chooseDecisionCBA C κ x₀ u) f ω`,
`Metric.infDist u' C.polar ^ 2 ≤ Metric.infDist u C.polar ^ 2 + ω ^ 2 * ‖payoffVec κ f x‖ ^ 2`. -/
theorem cba_infDist_polar_sq_step {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    (x₀ : E) (u : WithLp 2 (ℝ × E)) (f : E) (ω : ℝ) :
    let C := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
    let x := chooseDecisionCBA C κ x₀ u
    let u' := updatePayoffCBA κ u x f ω
    Metric.infDist u' (C.polar : Set _) ^ 2 ≤
      Metric.infDist u (C.polar : Set _) ^ 2 + ω ^ 2 * ‖payoffVec κ f x‖ ^ 2 := by
  intro C x u'
  have hsq_le : Metric.infDist u' (C.polar : Set _) ^ 2 ≤ ‖u' - C.polar.proj u‖ ^ 2 :=
    (sq_le_sq₀ Metric.infDist_nonneg (norm_nonneg _)).mpr <| by
      simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (C.polar.proj_mem u)
  have hsub : u' - C.polar.proj u = C.proj u + ω • payoffVec κ f x := by
    have hu_sub : C.proj u = u - C.polar.proj u := eq_sub_of_add_eq (C.add_polar_proj_eq_self u)
    change u + ω • payoffVec κ f x - C.polar.proj u = C.proj u + ω • payoffVec κ f x
    rw [hu_sub]; abel
  calc
    Metric.infDist u' (C.polar : Set _) ^ 2 ≤ ‖C.proj u + ω • payoffVec κ f x‖ ^ 2 :=
      hsub ▸ hsq_le
    _ = ‖C.proj u‖ ^ 2 + 2 * inner ℝ (C.proj u) (ω • payoffVec κ f x) +
          ‖ω • payoffVec κ f x‖ ^ 2 := norm_add_sq_real _ _
    _ = Metric.infDist u (C.polar : Set _) ^ 2 + ω ^ 2 * ‖payoffVec κ f x‖ ^ 2 := by
      rw [inner_smul_right, inner_proj_payoffVec_chooseDecisionCBA_eq_zero x₀ u f, mul_zero,
        mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        C.infDist_polar_eq_norm_proj u]

/-- One-step squared norm recursion for CBA+: for `C = ProperCone.liftedCone ...`, `u ∈ C`, and
`u' = updatePayoffCBAp C κ u (chooseDecision κ x₀ u) f ω`,
`‖u'‖ ^ 2 ≤ ‖u‖ ^ 2 + ω ^ 2 * ‖payoffVec κ f x‖ ^ 2`. -/
theorem cbap_norm_sq_step {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    (x₀ : E) {u : WithLp 2 (ℝ × E)}
    (hu : u ∈ ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) (f : E) (ω : ℝ) :
    let C := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
    let x := chooseDecision κ x₀ u
    let u' := updatePayoffCBAp C κ u x f ω
    ‖u'‖ ^ 2 ≤ ‖u‖ ^ 2 + ω ^ 2 * ‖payoffVec κ f x‖ ^ 2 := by
  intro C x u'
  calc
    ‖u'‖ ^ 2 ≤ ‖u + ω • payoffVec κ f x‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (C.norm_proj_le_norm _)
    _ = ‖u‖ ^ 2 + 2 * inner ℝ u (ω • payoffVec κ f x) + ‖ω • payoffVec κ f x‖ ^ 2 :=
      norm_add_sq_real _ _
    _ = ‖u‖ ^ 2 + ω ^ 2 * ‖payoffVec κ f x‖ ^ 2 := by
      rw [inner_smul_right, inner_payoffVec_chooseDecision_eq_zero x₀ hu f, mul_zero, mul_zero,
        add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

end StepRecurrences

/-! ### 5. Non-degeneracy persistence -/

section NonDegenerate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Single-step non-degeneracy preservation for CBA: if `C.proj u ≠ 0` for
`C = ProperCone.liftedCone ...`, then the CBA update `updatePayoffCBA κ u x f ω` with
`x = chooseDecisionCBA C κ x₀ u` also has nonzero projection onto `C`. -/
theorem cba_proj_ne_zero_step {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    (x₀ : E) {u : WithLp 2 (ℝ × E)}
    (hu : (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd).proj u ≠ 0)
    (f : E) (ω : ℝ) :
    let C := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
    C.proj (updatePayoffCBA κ u (chooseDecisionCBA C κ x₀ u) f ω) ≠ 0 := by
  intro C hzero
  have hle : inner ℝ (C.proj u) (updatePayoffCBA κ u (chooseDecisionCBA C κ x₀ u) f ω) ≤ 0 :=
    ProperCone.mem_polar_iff.mp (ProperCone.proj_eq_zero_iff.mp hzero) (C.proj u) (C.proj_mem u)
  have hinner_u : inner ℝ (C.proj u) u = ‖C.proj u‖ ^ 2 := by
    have hsum : inner ℝ (C.proj u) (C.proj u + C.polar.proj u) = ‖C.proj u‖ ^ 2 := by
      rw [inner_add_right, C.inner_proj_polar_proj u, add_zero, real_inner_self_eq_norm_sq]
    rwa [C.add_polar_proj_eq_self u] at hsum
  rw [updatePayoffCBA_apply, inner_add_right, inner_smul_right,
    inner_proj_payoffVec_chooseDecisionCBA_eq_zero x₀ u f, mul_zero, add_zero, hinner_u] at hle
  linarith [sq_pos_of_pos (norm_pos_iff.mpr hu)]

/-- Single-step non-degeneracy preservation for CBA+: if `u ∈ C` and `u ≠ 0` for
`C = ProperCone.liftedCone ...`, then the CBA+ update
`updatePayoffCBAp C κ u (chooseDecision κ x₀ u) f ω` is nonzero. -/
theorem cbap_ne_zero_step {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    (x₀ : E) {u : WithLp 2 (ℝ × E)}
    (hu_mem : u ∈ ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd)
    (hu_ne : u ≠ 0) (f : E) (ω : ℝ) :
    let C := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
    updatePayoffCBAp C κ u (chooseDecision κ x₀ u) f ω ≠ 0 := by
  intro C hzero
  have hle : inner ℝ u (u + ω • payoffVec κ f (chooseDecision κ x₀ u)) ≤ 0 :=
    ProperCone.mem_polar_iff.mp (ProperCone.proj_eq_zero_iff.mp hzero) u hu_mem
  rw [inner_add_right, inner_smul_right, inner_payoffVec_chooseDecision_eq_zero x₀ hu_mem f,
    mul_zero, add_zero, real_inner_self_eq_norm_sq] at hle
  linarith [sq_pos_of_pos (norm_pos_iff.mpr hu_ne)]

/-- Inductive non-degeneracy persistence for arbitrary CBA-step sequences: if `u` satisfies the CBA
update equation at every step and `C.proj (u t) ≠ 0`, then `C.proj (u t') ≠ 0` for all `t' ≥ t`. -/
theorem cba_proj_ne_zero_of_le {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    (x₀ : E) {u : ℕ → WithLp 2 (ℝ × E)} {f : ℕ → E} {ω : ℕ → ℝ}
    (hstep : ∀ k, u (k + 1) =
      updatePayoffCBA κ (u k)
        (chooseDecisionCBA (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ x₀ (u k))
        (f (k + 1)) (ω (k + 1)))
    {t t' : ℕ} (hle : t ≤ t')
    (ht : (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd).proj (u t) ≠ 0) :
    (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd).proj (u t') ≠ 0 := by
  induction t', hle using Nat.le_induction with
  | base => exact ht
  | succ k _ ih => rw [hstep k]; exact cba_proj_ne_zero_step x₀ ih (f (k + 1)) (ω (k + 1))

/-- Inductive non-degeneracy persistence for arbitrary CBA+-step sequences: if `u` stays in `C`,
satisfies the CBA+ update equation at every step, and `u t ≠ 0`, then `u t' ≠ 0` for `t' ≥ t`. -/
theorem cbap_ne_zero_of_le {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    (x₀ : E) {u : ℕ → WithLp 2 (ℝ × E)} {f : ℕ → E} {ω : ℕ → ℝ}
    (hmem : ∀ k, u k ∈ ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd)
    (hstep : ∀ k, u (k + 1) =
      updatePayoffCBAp (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ (u k)
        (chooseDecision κ x₀ (u k)) (f (k + 1)) (ω (k + 1)))
    {t t' : ℕ} (hle : t ≤ t') (ht : u t ≠ 0) :
    u t' ≠ 0 := by
  induction t', hle using Nat.le_induction with
  | base => exact ht
  | succ k _ ih => rw [hstep k]; exact cbap_ne_zero_step x₀ (hmem k) ih (f (k + 1)) (ω (k + 1))

/-- Inductive non-degeneracy persistence specialized to the recursive CBA trajectory
`cbaAggregate`. -/
theorem cbaAggregate_proj_ne_zero_of_le {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    (x₀ : E) (ω : ℕ → ℝ) (loss : ℕ → E → E) {t t' : ℕ} (hle : t ≤ t')
    (ht : (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd).proj
      (cbaAggregate (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ x₀ ω loss t) ≠ 0) :
    (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd).proj
      (cbaAggregate (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ x₀ ω loss t') ≠ 0 :=
  cba_proj_ne_zero_of_le x₀
    (f := fun k ↦ loss k
      (cbaDecision (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ x₀ ω loss k))
    (fun k ↦ cbaAggregate_succ _ κ x₀ ω loss k) hle ht

/-- Inductive non-degeneracy persistence specialized to the recursive CBA+ trajectory
`cbapAggregate`. -/
theorem cbapAggregate_ne_zero_of_le {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    (x₀ : E) (ω : ℕ → ℝ) (loss : ℕ → E → E) {t t' : ℕ} (hle : t ≤ t')
    (ht : cbapAggregate (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ x₀ ω loss t ≠ 0) :
    cbapAggregate (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ x₀ ω loss t' ≠ 0 :=
  cbap_ne_zero_of_le x₀
    (f := fun k ↦ loss k
      (cbapDecision (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ x₀ ω loss k))
    (cbapAggregate_mem _ κ x₀ ω loss)
    (fun k ↦ cbapAggregate_succ _ κ x₀ ω loss k) hle ht

end NonDegenerate

/-! ### 6. Single-step linear improvement inequalities -/

section LinearImprovement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma fst_pos_of_mem_liftedCone_ne_zero {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    {u : WithLp 2 (ℝ × E)}
    (hu : u ∈ ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) (hne : u ≠ 0) :
    0 < u.fst := by
  rcases ProperCone.mem_liftedCone_iff.mp hu with ⟨h₀, h₁⟩ | ⟨hpos, _⟩
  · have hzero : u = 0 := (WithLp.equiv 2 (ℝ × E)).injective (Prod.ext h₀ h₁)
    exact absurd hzero hne
  · exact hpos

private lemma inner_payoffVec_mem_liftedCone {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    (x₀ : E) {u : WithLp 2 (ℝ × E)}
    (hu : u ∈ ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd)
    (hne : u ≠ 0) (f xPrev : E) :
    inner ℝ (payoffVec κ f xPrev) u =
      (u.fst / κ) * (inner ℝ f xPrev - inner ℝ f (chooseDecision κ x₀ u)) := by
  have hpos : 0 < u.fst := fst_pos_of_mem_liftedCone_ne_zero hu hne
  rw [WithLp.prod_inner_apply]
  change inner ℝ (payoffVec κ f xPrev).fst u.fst + inner ℝ (payoffVec κ f xPrev).snd u.snd = _
  rw [payoffVec_fst, payoffVec_snd, RCLike.inner_apply, RCLike.conj_to_real, inner_neg_left,
    chooseDecision_of_fst_ne_zero hpos.ne', inner_smul_right]
  field_simp [hκ.ne', hpos.ne']
  ring

private lemma inner_improvement_of_norm_sq_le {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    (x₀ : E) {pPrev pCurr : WithLp 2 (ℝ × E)}
    (hpPrev : pPrev ∈ ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd)
    (hpCurr : pCurr ∈ ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd)
    (hpCurr_ne : pCurr ≠ 0) (f : E) {ω : ℝ} (hω : 0 < ω)
    (hnorm_le : ‖pCurr - pPrev‖ ^ 2 ≤
      inner ℝ (ω • payoffVec κ f (chooseDecision κ x₀ pPrev)) (pCurr - pPrev)) :
    0 < pCurr.fst ∧
      inner ℝ f (chooseDecision κ x₀ pCurr) - inner ℝ f (chooseDecision κ x₀ pPrev) ≤
        -(κ / (ω * pCurr.fst)) * ‖pCurr - pPrev‖ ^ 2 := by
  have hpos : 0 < pCurr.fst := fst_pos_of_mem_liftedCone_ne_zero hpCurr hpCurr_ne
  refine ⟨hpos, ?_⟩
  have horth : inner ℝ (payoffVec κ f (chooseDecision κ x₀ pPrev)) pPrev = 0 := by
    rw [real_inner_comm]; exact inner_payoffVec_chooseDecision_eq_zero x₀ hpPrev f
  rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right, horth, sub_zero,
    inner_payoffVec_mem_liftedCone x₀ hpCurr hpCurr_ne f _, ← mul_assoc] at hnorm_le
  have hdiv : ‖pCurr - pPrev‖ ^ 2 / (ω * (pCurr.fst / κ)) ≤
      inner ℝ f (chooseDecision κ x₀ pPrev) - inner ℝ f (chooseDecision κ x₀ pCurr) :=
    (div_le_iff₀' (by positivity)).mpr hnorm_le
  rw [show ‖pCurr - pPrev‖ ^ 2 / (ω * (pCurr.fst / κ)) =
      (κ / (ω * pCurr.fst)) * ‖pCurr - pPrev‖ ^ 2 by field_simp [hκ.ne', hω.ne', hpos.ne']] at hdiv
  linarith

variable [CompleteSpace E]

/-- Degenerate-step collapse for CBA+: if `uCurr = updatePayoffCBAp C κ uPrev xPrev f ω = 0` for
`uPrev ∈ C`, then `uPrev = 0` and `chooseDecision κ x₀ uCurr = chooseDecision κ x₀ uPrev`. -/
theorem cbap_step_eq_zero_imp {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    (x₀ : E) {uPrev : WithLp 2 (ℝ × E)}
    (huPrev : uPrev ∈ ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd)
    (f : E) (ω : ℝ)
    (hzero : updatePayoffCBAp (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ
      uPrev (chooseDecision κ x₀ uPrev) f ω = 0) :
    uPrev = 0 ∧
      chooseDecision κ x₀
          (updatePayoffCBAp (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ
            uPrev (chooseDecision κ x₀ uPrev) f ω) =
        chooseDecision κ x₀ uPrev := by
  have hprev0 : uPrev = 0 := by_contra fun hne ↦ cbap_ne_zero_step x₀ huPrev hne f ω hzero
  exact ⟨hprev0, by rw [hzero, hprev0]⟩

/-- Guarded single-step linear improvement inequality for CBA+: if `uPrev ∈ C`, `0 < ω`, and
`uCurr = updatePayoffCBAp C κ uPrev xPrev f ω ≠ 0`, then `0 < uCurr.fst` and
`inner ℝ f xCurr - inner ℝ f xPrev ≤ -(κ / (ω * uCurr.fst)) * ‖uCurr - uPrev‖ ^ 2`. -/
theorem cbap_step_inner_improvement_of_ne_zero {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    (x₀ : E) {uPrev : WithLp 2 (ℝ × E)}
    (huPrev : uPrev ∈ ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd)
    (f : E) {ω : ℝ} (hω : 0 < ω)
    (hCurr_ne : updatePayoffCBAp (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ
      uPrev (chooseDecision κ x₀ uPrev) f ω ≠ 0) :
    let C := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
    let xPrev := chooseDecision κ x₀ uPrev
    let uCurr := updatePayoffCBAp C κ uPrev xPrev f ω
    let xCurr := chooseDecision κ x₀ uCurr
    0 < uCurr.fst ∧
      inner ℝ f xCurr - inner ℝ f xPrev ≤ -(κ / (ω * uCurr.fst)) * ‖uCurr - uPrev‖ ^ 2 := by
  intro C xPrev uCurr xCurr
  have hvar : inner ℝ ((uPrev + ω • payoffVec κ f xPrev) - uCurr) (uPrev - uCurr) ≤ 0 :=
    C.inner_sub_proj_le_zero huPrev
  rw [show (uPrev + ω • payoffVec κ f xPrev) - uCurr = ω • payoffVec κ f xPrev - (uCurr - uPrev)
      by abel, show uPrev - uCurr = -(uCurr - uPrev) by abel,
    inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq] at hvar
  have hnorm_le : ‖uCurr - uPrev‖ ^ 2 ≤ inner ℝ (ω • payoffVec κ f xPrev) (uCurr - uPrev) := by
    linarith
  exact inner_improvement_of_norm_sq_le x₀ huPrev (C.proj_mem _) hCurr_ne f hω hnorm_le

/-- Unconditional single-step linear improvement inequality for CBA+ (matching the `0 / 0 = 0`
convention when `uCurr = 0`): for `uPrev ∈ C` and `0 < ω`,
`inner ℝ f xCurr - inner ℝ f xPrev ≤ -(κ / (ω * uCurr.fst)) * ‖uCurr - uPrev‖ ^ 2`. -/
theorem cbap_step_inner_improvement {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    (x₀ : E) {uPrev : WithLp 2 (ℝ × E)}
    (huPrev : uPrev ∈ ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd)
    (f : E) {ω : ℝ} (hω : 0 < ω) :
    let C := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
    let xPrev := chooseDecision κ x₀ uPrev
    let uCurr := updatePayoffCBAp C κ uPrev xPrev f ω
    let xCurr := chooseDecision κ x₀ uCurr
    inner ℝ f xCurr - inner ℝ f xPrev ≤ -(κ / (ω * uCurr.fst)) * ‖uCurr - uPrev‖ ^ 2 := by
  intro C xPrev uCurr xCurr
  by_cases hzero : uCurr = 0
  · obtain ⟨hprev0, _⟩ := cbap_step_eq_zero_imp x₀ huPrev f ω hzero
    simp only [xCurr, xPrev, hzero, hprev0, sub_self, norm_zero, sq, mul_zero, le_refl]
  · exact (cbap_step_inner_improvement_of_ne_zero x₀ huPrev f hω hzero).2

/-- Degenerate-step collapse for CBA: if `C.proj uCurr = 0` for
`uCurr = updatePayoffCBA κ uPrev (chooseDecisionCBA C κ x₀ uPrev) f ω`, then `C.proj uPrev = 0`
and `chooseDecisionCBA C κ x₀ uCurr = chooseDecisionCBA C κ x₀ uPrev`. -/
theorem cba_step_proj_eq_zero_imp {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    (x₀ : E) (uPrev : WithLp 2 (ℝ × E)) (f : E) (ω : ℝ)
    (hzero : (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd).proj
      (updatePayoffCBA κ uPrev
        (chooseDecisionCBA (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ x₀ uPrev)
        f ω) = 0) :
    let C := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
    C.proj uPrev = 0 ∧
      chooseDecisionCBA C κ x₀ (updatePayoffCBA κ uPrev (chooseDecisionCBA C κ x₀ uPrev) f ω) =
        chooseDecisionCBA C κ x₀ uPrev := by
  intro C
  have hprev0 : C.proj uPrev = 0 := by_contra fun hne ↦ cba_proj_ne_zero_step x₀ hne f ω hzero
  refine ⟨hprev0, ?_⟩
  change chooseDecision κ x₀
      (C.proj (updatePayoffCBA κ uPrev (chooseDecisionCBA C κ x₀ uPrev) f ω)) =
    chooseDecision κ x₀ (C.proj uPrev)
  rw [hzero, hprev0]

/-- Guarded single-step linear improvement inequality for CBA: if `0 < ω` and
`πCurr = C.proj uCurr ≠ 0` where
`uCurr = updatePayoffCBA κ uPrev (chooseDecisionCBA C κ x₀ uPrev) f ω`, then `0 < πCurr.fst` and
`inner ℝ f xCurr - inner ℝ f xPrev ≤ -(κ / (ω * πCurr.fst)) * ‖πCurr - C.proj uPrev‖ ^ 2`. -/
theorem cba_step_inner_improvement_of_ne_zero {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    (x₀ : E) (uPrev : WithLp 2 (ℝ × E)) (f : E) {ω : ℝ} (hω : 0 < ω)
    (hCurr_ne : (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd).proj
      (updatePayoffCBA κ uPrev
        (chooseDecisionCBA (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ x₀ uPrev)
        f ω) ≠ 0) :
    let C := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
    let πPrev := C.proj uPrev
    let xPrev := chooseDecisionCBA C κ x₀ uPrev
    let uCurr := updatePayoffCBA κ uPrev xPrev f ω
    let πCurr := C.proj uCurr
    let xCurr := chooseDecisionCBA C κ x₀ uCurr
    0 < πCurr.fst ∧
      inner ℝ f xCurr - inner ℝ f xPrev ≤ -(κ / (ω * πCurr.fst)) * ‖πCurr - πPrev‖ ^ 2 := by
  intro C πPrev xPrev uCurr πCurr xCurr
  have hvar : inner ℝ (uCurr - πCurr) (πPrev - πCurr) ≤ 0 :=
    C.inner_sub_proj_le_zero (C.proj_mem uPrev)
  have hdecomp : uCurr - πCurr =
      (C.polar.proj uPrev + ω • payoffVec κ f xPrev) - (πCurr - πPrev) := by
    change uPrev + ω • payoffVec κ f xPrev - πCurr =
      (C.polar.proj uPrev + ω • payoffVec κ f xPrev) - (πCurr - πPrev)
    conv_lhs => rw [← C.add_polar_proj_eq_self uPrev]
    abel
  rw [hdecomp, show πPrev - πCurr = -(πCurr - πPrev) by abel,
    inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq, inner_add_left] at hvar
  have hpol_le : inner ℝ (C.polar.proj uPrev) (πCurr - πPrev) ≤ 0 := by
    rw [inner_sub_right, show inner ℝ (C.polar.proj uPrev) πPrev = 0 by
        rw [real_inner_comm]; exact C.inner_proj_polar_proj uPrev,
      sub_zero, real_inner_comm]
    exact ProperCone.mem_polar_iff.mp (C.polar.proj_mem uPrev) πCurr (C.proj_mem _)
  have hnorm_le : ‖πCurr - πPrev‖ ^ 2 ≤ inner ℝ (ω • payoffVec κ f xPrev) (πCurr - πPrev) := by
    linarith
  exact inner_improvement_of_norm_sq_le x₀ (C.proj_mem uPrev) (C.proj_mem _) hCurr_ne f hω hnorm_le

/-- Unconditional single-step linear improvement inequality for CBA (matching the `0 / 0 = 0`
convention when `C.proj uCurr = 0`): for any `uPrev`, `f`, and `0 < ω`,
`inner ℝ f xCurr - inner ℝ f xPrev ≤ -(κ / (ω * πCurr.fst)) * ‖πCurr - πPrev‖ ^ 2`. -/
theorem cba_step_inner_improvement {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    (x₀ : E) (uPrev : WithLp 2 (ℝ × E)) (f : E) {ω : ℝ} (hω : 0 < ω) :
    let C := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
    let πPrev := C.proj uPrev
    let xPrev := chooseDecisionCBA C κ x₀ uPrev
    let uCurr := updatePayoffCBA κ uPrev xPrev f ω
    let πCurr := C.proj uCurr
    let xCurr := chooseDecisionCBA C κ x₀ uCurr
    inner ℝ f xCurr - inner ℝ f xPrev ≤ -(κ / (ω * πCurr.fst)) * ‖πCurr - πPrev‖ ^ 2 := by
  intro C πPrev xPrev uCurr πCurr xCurr
  by_cases hzero : πCurr = 0
  · obtain ⟨hprev0, hx_eq⟩ := cba_step_proj_eq_zero_imp x₀ uPrev f ω hzero
    change inner ℝ f (chooseDecisionCBA C κ x₀ uCurr) - inner ℝ f xPrev ≤
      -(κ / (ω * πCurr.fst)) * ‖πCurr - C.proj uPrev‖ ^ 2
    rw [hx_eq, hzero, hprev0, sub_self, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
  · exact (cba_step_inner_improvement_of_ne_zero x₀ uPrev f hω hzero).2

end LinearImprovement

section SupNorm

/-- On `EuclideanSpace ℝ ι`, if every point of `X` has Euclidean norm at most `κ`, then for every
`u` in `ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd`, the `ℓ_∞` norm
`max |u.fst| ‖WithLp.toLp ⊤ (WithLp.ofLp u.snd)‖` equals `u.fst`. -/
theorem supNorm_eq_fst_of_mem_liftedCone {ι : Type*} [Fintype ι] {κ : ℝ} {hκ : 0 < κ}
    {X : Set (EuclideanSpace ℝ ι)} {hX_conv : Convex ℝ X} {hX_closed : IsClosed X}
    {hX_bdd : Bornology.IsBounded X} (hκX : ∀ x ∈ X, ‖x‖ ≤ κ)
    {u : WithLp 2 (ℝ × EuclideanSpace ℝ ι)}
    (hu : u ∈ ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) :
    max |u.fst| ‖WithLp.toLp ⊤ (WithLp.ofLp u.snd)‖ = u.fst := by
  rw [abs_of_nonneg (ProperCone.fst_nonneg_of_mem_liftedCone hu), max_eq_left_iff]
  have hsnd_le : ‖u.snd‖ ≤ u.fst := by
    rcases ProperCone.mem_liftedCone_iff.mp hu with ⟨h₀, h₁⟩ | ⟨hpos, hX⟩
    · simp [h₀, h₁]
    · have hy : ‖(κ / u.fst) • u.snd‖ ≤ κ := hκX _ hX
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hκ.le hpos.le)] at hy
      have hmul := mul_le_mul_of_nonneg_left hy (div_nonneg hpos.le hκ.le)
      rwa [show (u.fst / κ) * ((κ / u.fst) * ‖u.snd‖) = ‖u.snd‖ by field_simp [hκ.ne', hpos.ne'],
        show (u.fst / κ) * κ = u.fst by field_simp [hκ.ne']] at hmul
  have htop_le : ‖WithLp.toLp ⊤ (WithLp.ofLp u.snd)‖ ≤ ‖u.snd‖ := by
    rw [PiLp.norm_eq_ciSup]
    rcases isEmpty_or_nonempty ι with _ | _
    · simp
    · exact ciSup_le fun i ↦ by simpa only [WithLp.ofLp_toLp] using PiLp.norm_apply_le u.snd i
  exact htop_le.trans hsnd_le

end SupNorm

/-! ### 7. Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma norm_fin2_e0 : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]

private lemma norm_fin2_e1 : ‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]

private lemma mem_unitBallConeFin2_u0 :
    WithLp.toLp 2 ((1 : ℝ), (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) ∈
      ProperCone.liftedCone 1 zero_lt_one (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        Metric.isClosed_closedBall Metric.isBounded_closedBall := by
  refine ProperCone.mem_liftedCone_iff.mpr (Or.inr ⟨zero_lt_one, ?_⟩)
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, div_one, one_smul, Metric.mem_closedBall,
    dist_zero_right, norm_fin2_e0, le_refl]

private lemma proj_unitBallConeFin2_e0_sub_e1 :
    (ProperCone.liftedCone 1 zero_lt_one (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        Metric.isClosed_closedBall Metric.isBounded_closedBall).proj
        (WithLp.toLp 2 ((1 : ℝ), (!₂[1, -1] : EuclideanSpace ℝ (Fin 2)))) =
      ((1 + √2) / 2) •
        WithLp.toLp 2 ((1 : ℝ), ((√2)⁻¹ • (!₂[1, -1] : EuclideanSpace ℝ (Fin 2)))) := by
  let C := ProperCone.liftedCone 1 zero_lt_one (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    Metric.isClosed_closedBall Metric.isBounded_closedBall
  let v : EuclideanSpace ℝ (Fin 2) := !₂[1, -1]
  have hv_norm : ‖v‖ = √2 := by
    rw [EuclideanSpace.norm_eq]
    simp only [v, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]; norm_num
  have hne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  let c : ℝ := (1 + √2) / 2
  let p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := c • WithLp.toLp 2 ((1 : ℝ), (√2)⁻¹ • v)
  change C.proj (WithLp.toLp 2 ((1 : ℝ), v)) = p
  symm; rw [ProperCone.eq_proj_iff]
  have hp_mem : p ∈ C := ProperCone.mem_liftedCone_kappa_smul (by positivity) <| by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), hv_norm, inv_mul_cancel₀ hne]
  have hres_fst : (WithLp.toLp 2 ((1 : ℝ), v) - p).fst = (1 - √2) / 2 := by
    simp only [p, c, WithLp.sub_fst, WithLp.toLp_fst, WithLp.smul_fst, smul_eq_mul, mul_one]; ring
  have hres_snd : (WithLp.toLp 2 ((1 : ℝ), v) - p).snd = ((√2 - 1) / (2 * √2)) • v := by
    simp only [p, c, WithLp.sub_snd, WithLp.toLp_snd, WithLp.smul_snd]
    rw [smul_smul, show v - ((1 + √2) / 2 * (√2)⁻¹) • v = (1 - (1 + √2) / 2 * (√2)⁻¹) • v by
      rw [sub_smul, one_smul], show 1 - (1 + √2) / 2 * (√2)⁻¹ = (√2 - 1) / (2 * √2) by
      field_simp [hne]; nlinarith [hsq2]]
  refine ⟨hp_mem, ?_, ?_⟩
  · rw [WithLp.prod_inner_apply]
    change inner ℝ (WithLp.toLp 2 ((1 : ℝ), v) - p).fst p.fst +
      inner ℝ (WithLp.toLp 2 ((1 : ℝ), v) - p).snd p.snd = 0
    rw [hres_fst, hres_snd, show p.fst = c by simp [p], show p.snd = (c * (√2)⁻¹) • v by
      simp [p, smul_smul], RCLike.inner_apply, RCLike.conj_to_real, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hv_norm,
      Real.sq_sqrt zero_le_two]
    dsimp [c]; field_simp [hne]; nlinarith [hsq2]
  · rw [ProperCone.mem_polar_liftedCone_iff]; intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [hres_fst, hres_snd, one_mul, inner_smul_right]
    have h1 : (1 : ℝ) ≤ √2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
    have hcs : inner ℝ x v ≤ √2 := (real_inner_le_norm x v).trans <| by
      rw [hv_norm]; simpa only [one_mul] using mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg 2)
    have hmul : (√2 - 1) / (2 * √2) * inner ℝ x v ≤ (√2 - 1) / 2 :=
      (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by field_simp [hne])
    linarith

private lemma fin2_u0_add_payoff :
    WithLp.toLp 2 ((1 : ℝ), (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) +
        (1 : ℝ) • payoffVec 1 (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) (!₂[1, 0]) =
      WithLp.toLp 2 ((1 : ℝ), (!₂[1, -1] : EuclideanSpace ℝ (Fin 2))) := by
  have hinner : inner ℝ (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) (!₂[1, 0]) = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
  apply (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin 2))).injective
  exact Prod.ext (by simp [hinner]) (by ext i; fin_cases i <;> simp)

/-- Concrete `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)` exercising `chooseDecision`,
`payoffVec`, and `updatePayoffCBAp` on the lifted cone of the closed unit ball: starting from
`u = (1, e₀)` with loss `f = e₁` and weight `ω = 1`, `chooseDecision` selects `e₀`, the payoff
vector is `(0, -e₁)` with norm `1 ≤ √2`, and the CBA+ update stays in the cone with nonzero first
coordinate `(1 + √2) / 2`. -/
theorem fin2_cbap_chooseDecision_update_witness :
    let C := ProperCone.liftedCone 1 zero_lt_one
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      Metric.isClosed_closedBall Metric.isBounded_closedBall
    let u₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (1, !₂[1, 0])
    let f : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let u₁ := updatePayoffCBAp C 1 u₀ (chooseDecision 1 x₀ u₀) f 1
    chooseDecision 1 x₀ u₀ = !₂[1, 0] ∧ u₁ ∈ C ∧ u₁.fst = (1 + √2) / 2 ∧
      ‖payoffVec 1 f (chooseDecision 1 x₀ u₀)‖ ≤ √2 * 1 := by
  intro C u₀ f x₀ u₁
  have hx : chooseDecision 1 x₀ u₀ = !₂[1, 0] := by
    rw [chooseDecision_of_fst_ne_zero (by simp [u₀])]; simp [u₀]
  have hu₁_eq : u₁ = ((1 + √2) / 2) •
      WithLp.toLp 2 ((1 : ℝ), ((√2)⁻¹ • (!₂[1, -1] : EuclideanSpace ℝ (Fin 2)))) := by
    dsimp [u₁]; rw [hx, fin2_u0_add_payoff, proj_unitBallConeFin2_e0_sub_e1]
  refine ⟨hx, updatePayoffCBAp_mem _ _ _ _ _ _, by rw [hu₁_eq]; simp, ?_⟩
  rw [hx]
  exact norm_payoffVec_le_sqrt_two_mul zero_lt_one zero_le_one
    (by rw [norm_fin2_e0]) (by rw [norm_fin2_e1])

/-- Concrete `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)` exercising both
`cba_proj_ne_zero_step` and `cbap_ne_zero_step` on the lifted cone of the closed unit ball. -/
theorem fin2_cba_cbap_nondegenerate_step_witness :
    let C := ProperCone.liftedCone 1 zero_lt_one
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      Metric.isClosed_closedBall Metric.isBounded_closedBall
    let u₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (1, !₂[1, 0])
    let f : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    C.proj (updatePayoffCBA 1 u₀ (chooseDecisionCBA C 1 x₀ u₀) f 1) ≠ 0 ∧
      updatePayoffCBAp C 1 u₀ (chooseDecision 1 x₀ u₀) f 1 ≠ 0 := by
  intro C u₀ f x₀
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    have hfst := congrArg (fun z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ z.fst) h0
    simp [u₀] at hfst
  have hproj_ne : C.proj u₀ ≠ 0 := by rwa [C.proj_of_mem mem_unitBallConeFin2_u0]
  exact ⟨cba_proj_ne_zero_step x₀ hproj_ne f 1,
    cbap_ne_zero_step x₀ mem_unitBallConeFin2_u0 hu₀_ne f 1⟩

/-- Concrete `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)` exercising
`cbap_step_inner_improvement` with a strictly negative linear improvement
`inner ℝ f xCurr - inner ℝ f xPrev = -1 / √2 < 0` and strictly positive iterate movement
`‖uCurr - uPrev‖ > 0`. -/
theorem fin2_cbap_step_inner_improvement_witness :
    let C := ProperCone.liftedCone 1 zero_lt_one
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      Metric.isClosed_closedBall Metric.isBounded_closedBall
    let uPrev : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (1, !₂[1, 0])
    let f : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let xPrev := chooseDecision 1 x₀ uPrev
    let uCurr := updatePayoffCBAp C 1 uPrev xPrev f 1
    let xCurr := chooseDecision 1 x₀ uCurr
    inner ℝ f xCurr - inner ℝ f xPrev ≤ -(1 / (1 * uCurr.fst)) * ‖uCurr - uPrev‖ ^ 2 ∧
      inner ℝ f xCurr - inner ℝ f xPrev < 0 ∧ 0 < ‖uCurr - uPrev‖ := by
  intro C uPrev f x₀ xPrev uCurr xCurr
  have hstep : inner ℝ f xCurr - inner ℝ f xPrev ≤ -(1 / (1 * uCurr.fst)) * ‖uCurr - uPrev‖ ^ 2 :=
    cbap_step_inner_improvement x₀ mem_unitBallConeFin2_u0 f zero_lt_one
  have hxPrev : xPrev = !₂[1, 0] := by
    dsimp [xPrev]; rw [chooseDecision_of_fst_ne_zero (by simp [uPrev])]; simp [uPrev]
  have hinner_prev : inner ℝ f xPrev = 0 := by
    rw [hxPrev, PiLp.inner_apply, Fin.sum_univ_two]; simp [f]
  have huCurr_eq : uCurr = ((1 + √2) / 2) •
      WithLp.toLp 2 ((1 : ℝ), ((√2)⁻¹ • (!₂[1, -1] : EuclideanSpace ℝ (Fin 2)))) := by
    dsimp [uCurr]; rw [hxPrev, fin2_u0_add_payoff, proj_unitBallConeFin2_e0_sub_e1]
  have huCurr_fst : uCurr.fst = (1 + √2) / 2 := by rw [huCurr_eq]; simp
  have hxCurr : xCurr = (√2)⁻¹ • (!₂[1, -1] : EuclideanSpace ℝ (Fin 2)) := by
    dsimp [xCurr]
    rw [chooseDecision_of_fst_ne_zero (by rw [huCurr_fst]; positivity), huCurr_fst, huCurr_eq]
    simp only [WithLp.smul_snd, WithLp.toLp_snd]
    rw [smul_smul, one_div_mul_cancel (by positivity : (1 + √2) / 2 ≠ 0), one_smul]
  have hinner_curr : inner ℝ f xCurr = -(√2)⁻¹ := by
    rw [hxCurr, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]; simp [f]
  have hne : uCurr ≠ uPrev := fun heq ↦ by
    have hfst := congrArg (fun z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ z.fst) heq
    rw [huCurr_fst] at hfst; simp only [uPrev, WithLp.toLp_fst] at hfst
    have hsq : (√2) ^ 2 = (1 : ℝ) ^ 2 := by rw [show √2 = 1 by linarith]
    rw [Real.sq_sqrt zero_le_two] at hsq; norm_num at hsq
  refine ⟨hstep, ?_, norm_pos_iff.mpr (sub_ne_zero.mpr hne)⟩
  rw [hinner_curr, hinner_prev, sub_zero]
  linarith [inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)]

end Witnesses

end Papers.arxiv_2202_12277
