module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Klöppelt, Julian Berberich, Frank
   Allgöwer, Matthias A. Müller, "A novel constraint tightening approach for robust data-driven
   predictive control", arXiv:2203.07055 (v1), https://arxiv.org/abs/2203.07055. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07055.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Compactness.Compact

/-!
# State-Feedback Data-Driven MPC Formulation and Prediction Error Bound

Formalizes the state-feedback optimal control problem, Willems' lemma
instantiation, quadratic cost coercivity and optimal solution existence,
and the open-loop prediction error bound from Section 2 and
Subsection 3.2 of Klöppelt, Berberich, Allgöwer, and Müller
(`arXiv:2203.07055v1`).

## Main declarations

- `DecisionSF`, `IsFeasibleSF`, `feasibleSetSF`, `stageCostSF`, `objectiveSF`,
  `optimalValueSF`, `IsOptimalSF`.
- `exists_pos_mul_sum_sq_le_dotProduct_mulVec`, `exists_optimal_sf`.
- `willems_lemma_paper`: Willems' fundamental lemma.
- `openLoopPredictedState`, `prediction_error_bound_sf`: open-loop prediction error bound.

## Source correspondence

Corresponds to `paper_ck.tex` (`arXiv:2203.07055v1`):
- : `willems_lemma_paper`.
-  (–): `DecisionSF`, `IsFeasibleSF`,
  `stageCostSF`, `objectiveSF`, `optimalValueSF`, `exists_optimal_sf`.
- , :
  `openLoopPredictedState`, `prediction_error_bound_sf`.
-/

@[expose] public section

namespace Papers.arxiv_2203_07055

open Matrix
open scoped NNReal

/-! ### 1. Willems' lemma -/

section WillemsPaper

/-- **Willems' fundamental lemma**: for a controllable discrete-time LTI
system `(A, B, C, D)` and an undisturbed trajectory `(u^d, x^d, ŷ^d)` on `{0, ..., N - 1}` whose
input `u^d` is persistently exciting of order `L + n` (`1 ≤ L`, `L + n ≤ N`), a sequence
`(ū, ȳ)` of length `L` is an LTI trajectory if and only if there exists `α ∈ ℝ^{N - L + 1}`
such that `H_L(u^d) α = ū` and `H_L(ŷ^d) α = ȳ`. -/
theorem willems_lemma_paper {K n m p : Type*} [Field K] [Fintype n] [Fintype m]
    [DecidableEq n]
    {A : Matrix n n K} {B : Matrix n m K} {C : Matrix p n K} {D : Matrix p m K}
    (hAB : Matrix.IsControllable A B) {x_d : ℕ → n → K} {u_d : ℕ → m → K}
    {yHat_d : ℕ → p → K} {L N : ℕ} (hL : 1 ≤ L) (hLN : L + Fintype.card n ≤ N)
    (htraj : Matrix.IsLtiTrajectory A B C D x_d u_d yHat_d N)
    (hpe : Matrix.IsColPersistentlyExciting u_d (L + Fintype.card n) (N + 1 - (L + Fintype.card n)))
    (uBar : Fin L × m → K) (yBar : Fin L × p → K) :
    (uBar, yBar) ∈ Matrix.seqLtiBehavior A B C D L ↔
      ∃ alpha : Fin (N + 1 - L) → K,
        Matrix.colBlockHankel u_d L (N + 1 - L) *ᵥ alpha = uBar ∧
        Matrix.colBlockHankel yHat_d L (N + 1 - L) *ᵥ alpha = yBar :=
  Matrix.seq_willems_fundamental_lemma hAB hL hLN htraj hpe uBar yBar

end WillemsPaper

/-! ### 2. State-feedback OCP and existence of minimizers -/

section StateFeedbackOCP

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Decision tuple `(α, σ, ν̄, x̄)` for the state-feedback OCP. -/
abbrev DecisionSF (n m : Type*) (L M : ℕ) :=
  (Fin M → ℝ) × (Fin (L + 1) → n → ℝ) × (Fin L → m → ℝ) × (Fin (L + 1) → n → ℝ)

/-- Stage cost `‖ν̄_k‖_R^2 + ‖x̄_k‖_Q^2` in . -/
def stageCostSF (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (nu : m → ℝ) (x : n → ℝ) : ℝ :=
  nu ⬝ᵥ (R *ᵥ nu) + x ⬝ᵥ (Q *ᵥ x)

/-- Definitional expansion of `stageCostSF`. -/
theorem stageCostSF_def (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (nu : m → ℝ) (x : n → ℝ) :
    stageCostSF Q R nu x = nu ⬝ᵥ (R *ᵥ nu) + x ⬝ᵥ (Q *ᵥ x) := rfl

/-- Total objective function `J_L(x_t; α, σ, ν̄, x̄)` in . -/
noncomputable def objectiveSF {L M : ℕ} (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (lamAlpha lamSigma wMax : ℝ) (z : DecisionSF n m L M) : ℝ :=
  (∑ k : Fin L, stageCostSF Q R (z.2.2.1 k) (z.2.2.2 k.castSucc)) +
    lamAlpha * wMax * (∑ j : Fin M, (z.1 j) ^ 2) +
    (lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (z.2.1 k i) ^ 2)

/-- Definitional expansion of `objectiveSF`. -/
theorem objectiveSF_def {L M : ℕ} (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (lamAlpha lamSigma wMax : ℝ) (z : DecisionSF n m L M) :
    objectiveSF Q R lamAlpha lamSigma wMax z =
      (∑ k : Fin L, stageCostSF Q R (z.2.2.1 k) (z.2.2.2 k.castSucc)) +
        lamAlpha * wMax * (∑ j : Fin M, (z.1 j) ^ 2) +
        (lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (z.2.1 k i) ^ 2) := rfl

/-- Feasibility predicate for the state-feedback OCP (–)
at measured state `x_t`. -/
def IsFeasibleSF (nu_d : ℕ → m → ℝ) (x_d : ℕ → n → ℝ) (K : Matrix m n ℝ)
    (N L : ℕ) (hdim : 0 < Fintype.card n) (rhoA dBar : ℕ → ℝ)
    (cPe Gamma xMax uMax kBar : ℝ) (x_t : n → ℝ)
    (z : DecisionSF n m L (N + 1 - L)) : Prop :=
  (∀ (k : Fin L) (r : m),
    (Matrix.colBlockHankel nu_d L (N + 1 - L) *ᵥ z.1) (k, r) = z.2.2.1 k r) ∧
  (∀ (k : Fin (L + 1)) (i : n),
    (Matrix.colBlockHankel x_d (L + 1) (N + 1 - L) *ᵥ z.1) (k, i) = z.2.2.2 k i + z.2.1 k i) ∧
  z.2.2.2 ⟨0, Nat.succ_pos L⟩ = x_t ∧
  z.2.2.2 ⟨L, Nat.lt_succ_self L⟩ = 0 ∧
  (∀ k : Fin L,
    ‖z.2.2.2 k.castSucc‖ +
      aU (Fintype.card n) N L hdim rhoA dBar cPe Gamma xMax k.1 *
        (∑ j : Fin L, ∑ r : m, |z.2.2.1 j r|) +
      aAlpha (Fintype.card n) N L hdim rhoA dBar cPe Gamma xMax k.1 *
        (∑ j : Fin (N + 1 - L), |z.1 j|) +
      aSigma (Fintype.card n) N L hdim rhoA dBar cPe Gamma xMax k.1 *
        ‖z.2.1‖ +
      aC (Fintype.card n) N L hdim rhoA dBar cPe Gamma xMax k.1 ≤ xMax) ∧
  (∀ k : Fin L,
    ‖z.2.2.1 k‖ +
      bU (Fintype.card n) N L hdim rhoA dBar cPe Gamma xMax kBar k.1 *
        (∑ j : Fin L, ∑ r : m, |z.2.2.1 j r|) +
      bAlpha (Fintype.card n) N L hdim rhoA dBar cPe Gamma xMax kBar k.1 *
        (∑ j : Fin (N + 1 - L), |z.1 j|) +
      bSigma (Fintype.card n) N L hdim rhoA dBar cPe Gamma xMax kBar k.1 *
        ‖z.2.1‖ +
      bC (Fintype.card n) N L hdim rhoA dBar cPe Gamma xMax kBar k.1 +
      ‖K *ᵥ z.2.2.2 k.castSucc‖ ≤ uMax)

/-- Feasible set of `DecisionSF` tuples at state `x_t`. -/
def feasibleSetSF (nu_d : ℕ → m → ℝ) (x_d : ℕ → n → ℝ) (K : Matrix m n ℝ)
    (N L : ℕ) (hdim : 0 < Fintype.card n) (rhoA dBar : ℕ → ℝ)
    (cPe Gamma xMax uMax kBar : ℝ) (x_t : n → ℝ) :
    Set (DecisionSF n m L (N + 1 - L)) :=
  {z | IsFeasibleSF nu_d x_d K N L hdim rhoA dBar cPe Gamma xMax uMax kBar x_t z}

/-- Optimal value `J_L^*(x_t)` of the state-feedback OCP. -/
noncomputable def optimalValueSF (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (lamAlpha lamSigma wMax : ℝ) (nu_d : ℕ → m → ℝ) (x_d : ℕ → n → ℝ)
    (K : Matrix m n ℝ) (N L : ℕ) (hdim : 0 < Fintype.card n) (rhoA dBar : ℕ → ℝ)
    (cPe Gamma xMax uMax kBar : ℝ) (x_t : n → ℝ) : ℝ :=
  sInf (objectiveSF Q R lamAlpha lamSigma wMax ''
    feasibleSetSF nu_d x_d K N L hdim rhoA dBar cPe Gamma xMax uMax kBar x_t)

/-- Definitional expansion of `optimalValueSF`. -/
theorem optimalValueSF_def (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (lamAlpha lamSigma wMax : ℝ) (nu_d : ℕ → m → ℝ) (x_d : ℕ → n → ℝ)
    (K : Matrix m n ℝ) (N L : ℕ) (hdim : 0 < Fintype.card n) (rhoA dBar : ℕ → ℝ)
    (cPe Gamma xMax uMax kBar : ℝ) (x_t : n → ℝ) :
    optimalValueSF Q R lamAlpha lamSigma wMax nu_d x_d K N L hdim rhoA dBar
        cPe Gamma xMax uMax kBar x_t =
      sInf (objectiveSF Q R lamAlpha lamSigma wMax ''
        feasibleSetSF nu_d x_d K N L hdim rhoA dBar cPe Gamma xMax uMax kBar x_t) := rfl

/-- Predicate stating that `zStar` is an optimal feasible solution to  at
`x_t`. -/
def IsOptimalSF (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (lamAlpha lamSigma wMax : ℝ) (nu_d : ℕ → m → ℝ) (x_d : ℕ → n → ℝ)
    (K : Matrix m n ℝ) (N L : ℕ) (hdim : 0 < Fintype.card n) (rhoA dBar : ℕ → ℝ)
    (cPe Gamma xMax uMax kBar : ℝ) (x_t : n → ℝ)
    (zStar : DecisionSF n m L (N + 1 - L)) : Prop :=
  IsFeasibleSF nu_d x_d K N L hdim rhoA dBar cPe Gamma xMax uMax kBar x_t zStar ∧
  objectiveSF Q R lamAlpha lamSigma wMax zStar =
    optimalValueSF Q R lamAlpha lamSigma wMax nu_d x_d K N L hdim rhoA dBar
      cPe Gamma xMax uMax kBar x_t

private lemma finsupp_quad_eq_dotProduct_mulVec {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (x : ι → ℝ) :
    (Finsupp.equivFunOnFinite.symm x).sum
      (fun i xi ↦ (Finsupp.equivFunOnFinite.symm x).sum fun j xj ↦ star xi * Q i j * xj) =
      x ⬝ᵥ (Q *ᵥ x) := by
  classical
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [star_trivial, Finsupp.equivFunOnFinite_symm_apply_apply]
  ring

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have h1 : Continuous (fun a ↦ f i a + ∑ j ∈ s, f j a) :=
      (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert hi] using h1

private lemma posSemidef_dotProduct_mulVec_nonneg {ι : Type*} [Fintype ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (x : ι → ℝ) :
    0 ≤ x ⬝ᵥ (Q *ᵥ x) := by
  classical
  have h := hQ.2 (Finsupp.equivFunOnFinite.symm x)
  rwa [finsupp_quad_eq_dotProduct_mulVec] at h

/-- Coercivity lower bound `c * ∑ i, (x i)^2 ≤ x ⬝ᵥ (Q *ᵥ x)` for any real positive definite
matrix `Q`. -/
theorem exists_pos_mul_sum_sq_le_dotProduct_mulVec {ι : Type*} [Fintype ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    ∃ c > 0, ∀ x : ι → ℝ, c * (∑ i : ι, (x i) ^ 2) ≤ x ⬝ᵥ (Q *ᵥ x) := by
  by_cases hι : Nonempty ι
  · classical
    let S : Set (ι → ℝ) := {x | ∑ i : ι, (x i) ^ 2 = 1}
    have hcont : Continuous (fun x : ι → ℝ ↦ ∑ i : ι, (x i) ^ 2) :=
      continuous_finset_sum' _ _ fun i _ ↦ (continuous_apply i).pow 2
    have hS_closed : IsClosed S := isClosed_eq hcont continuous_const
    have hS_bdd : Bornology.IsBounded S := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨1, fun x hx ↦ ?_⟩
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hsq : (x i) ^ 2 ≤ 1 := by
        calc
          (x i) ^ 2 ≤ ∑ j : ι, (x j) ^ 2 :=
            Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
          _ = 1 := hx
      rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
      exact hsq
    have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
    obtain ⟨i₀⟩ := hι
    let e₀ : ι → ℝ := fun i ↦ if i = i₀ then 1 else 0
    have he₀ : e₀ ∈ S := by simp [S, e₀]
    have hS_ne : S.Nonempty := ⟨e₀, he₀⟩
    have hquad_cont : Continuous (fun x : ι → ℝ ↦ x ⬝ᵥ (Q *ᵥ x)) := by
      simp only [dotProduct, mulVec]
      refine continuous_finset_sum' _ _ fun i _ ↦ (continuous_apply i).mul ?_
      exact continuous_finset_sum' _ _ fun j _ ↦ continuous_const.mul (continuous_apply j)
    obtain ⟨x₀, hx₀S, hx₀min⟩ := hS_comp.exists_isMinOn hS_ne hquad_cont.continuousOn
    have hx₀_ne : x₀ ≠ 0 := by
      intro hzero
      simp [S, hzero] at hx₀S
    have hx₀_supp_ne : Finsupp.equivFunOnFinite.symm x₀ ≠ 0 := by
      intro hzero
      apply hx₀_ne
      ext i
      simpa using DFunLike.congr_fun hzero i
    have hc_pos : 0 < x₀ ⬝ᵥ (Q *ᵥ x₀) := by
      have h := hQ.2 hx₀_supp_ne
      rwa [finsupp_quad_eq_dotProduct_mulVec] at h
    refine ⟨x₀ ⬝ᵥ (Q *ᵥ x₀), hc_pos, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hsum_pos : 0 < ∑ i : ι, (x i) ^ 2 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i))
      set r : ℝ := Real.sqrt (∑ i : ι, (x i) ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hsum_pos
      have hr_sq : r ^ 2 = ∑ i : ι, (x i) ^ 2 := Real.sq_sqrt hsum_pos.le
      let y : ι → ℝ := r⁻¹ • x
      have hyS : y ∈ S := by
        change ∑ i : ι, ((r⁻¹ • x) i) ^ 2 = 1
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← hr_sq]
        field_simp [hr_pos.ne']
      have hmin_y : x₀ ⬝ᵥ (Q *ᵥ x₀) ≤ y ⬝ᵥ (Q *ᵥ y) := hx₀min hyS
      have hy_quad : y ⬝ᵥ (Q *ᵥ y) = (r ^ 2)⁻¹ * (x ⬝ᵥ (Q *ᵥ x)) := by
        simp only [y, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [hy_quad, hr_sq] at hmin_y
      calc
        (x₀ ⬝ᵥ (Q *ᵥ x₀)) * (∑ i : ι, (x i) ^ 2)
            ≤ ((∑ i : ι, (x i) ^ 2)⁻¹ * (x ⬝ᵥ (Q *ᵥ x))) * (∑ i : ι, (x i) ^ 2) :=
          mul_le_mul_of_nonneg_right hmin_y hsum_pos.le
        _ = x ⬝ᵥ (Q *ᵥ x) := by field_simp [hsum_pos.ne']
  · rw [not_nonempty_iff] at hι
    refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    simp [Finset.univ_eq_empty]

lemma objectiveSF_nonneg {L M : ℕ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {lamAlpha lamSigma wMax : ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    (hla : 0 ≤ lamAlpha) (hls : 0 ≤ lamSigma) (hw : 0 < wMax)
    (z : DecisionSF n m L M) :
    0 ≤ objectiveSF Q R lamAlpha lamSigma wMax z := by
  unfold objectiveSF stageCostSF
  have h1 : 0 ≤ ∑ k : Fin L, (z.2.2.1 k ⬝ᵥ (R *ᵥ z.2.2.1 k) +
      z.2.2.2 k.castSucc ⬝ᵥ (Q *ᵥ z.2.2.2 k.castSucc)) :=
    Finset.sum_nonneg fun k _ ↦
      add_nonneg (posSemidef_dotProduct_mulVec_nonneg hR.posSemidef _)
        (posSemidef_dotProduct_mulVec_nonneg hQ.posSemidef _)
  have h2 : 0 ≤ lamAlpha * wMax * (∑ j : Fin M, (z.1 j) ^ 2) := by
    have : 0 ≤ ∑ j : Fin M, (z.1 j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    positivity
  have h3 : 0 ≤ (lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (z.2.1 k i) ^ 2) := by
    have : 0 ≤ ∑ k : Fin (L + 1), ∑ i : n, (z.2.1 k i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    positivity
  linarith

/-- Whenever the state-feedback OCP is feasible at `x_t` (with `Q ≻ 0`,
`R ≻ 0`, `λ_α > 0`, `λ_σ > 0`, `w_max > 0`), the infimum `J_L^*(x_t)` is attained by an optimal
feasible solution. -/
theorem exists_optimal_sf {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {lamAlpha lamSigma wMax : ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    (hla : 0 < lamAlpha) (hls : 0 < lamSigma) (hw : 0 < wMax)
    (nu_d : ℕ → m → ℝ) (x_d : ℕ → n → ℝ) (K : Matrix m n ℝ)
    (N L : ℕ) (hdim : 0 < Fintype.card n) (rhoA dBar : ℕ → ℝ)
    (cPe Gamma xMax uMax kBar : ℝ) (x_t : n → ℝ)
    (hfeas : (feasibleSetSF nu_d x_d K N L hdim rhoA dBar cPe Gamma xMax uMax kBar x_t).Nonempty) :
    ∃ zStar, IsOptimalSF Q R lamAlpha lamSigma wMax nu_d x_d K N L hdim rhoA dBar
      cPe Gamma xMax uMax kBar x_t zStar := by
  classical
  let F := feasibleSetSF nu_d x_d K N L hdim rhoA dBar cPe Gamma xMax uMax kBar x_t
  obtain ⟨z₀, hz₀⟩ := hfeas
  let M₀ : ℝ := objectiveSF Q R lamAlpha lamSigma wMax z₀
  let Kset : Set (DecisionSF n m L (N + 1 - L)) :=
    {z ∈ F | objectiveSF Q R lamAlpha lamSigma wMax z ≤ M₀}
  have hobj_cont : Continuous (objectiveSF Q R lamAlpha lamSigma wMax :
      DecisionSF n m L (N + 1 - L) → ℝ) := by
    unfold objectiveSF stageCostSF
    refine ((continuous_finset_sum' _ _ fun k _ ↦ ?_).add ?_).add ?_
    · have hnu : Continuous (fun z : DecisionSF n m L (N + 1 - L) ↦ z.2.2.1 k) :=
        (continuous_apply k).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
      have hx : Continuous (fun z : DecisionSF n m L (N + 1 - L) ↦ z.2.2.2 k.castSucc) :=
        (continuous_apply k.castSucc).comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))
      refine Continuous.add ?_ ?_
      · simp only [dotProduct, mulVec]
        refine continuous_finset_sum' _ _ fun r _ ↦ ((continuous_apply r).comp hnu).mul ?_
        exact continuous_finset_sum' _ _ fun s _ ↦
          continuous_const.mul ((continuous_apply s).comp hnu)
      · simp only [dotProduct, mulVec]
        refine continuous_finset_sum' _ _ fun i _ ↦ ((continuous_apply i).comp hx).mul ?_
        exact continuous_finset_sum' _ _ fun j _ ↦
          continuous_const.mul ((continuous_apply j).comp hx)
    · refine continuous_const.mul (continuous_finset_sum' _ _ fun j _ ↦ ?_)
      exact ((continuous_apply j).comp continuous_fst).pow 2
    · refine continuous_const.mul (continuous_finset_sum' _ _ fun k _ ↦
        continuous_finset_sum' _ _ fun i _ ↦ ?_)
      have hsig : Continuous (fun z : DecisionSF n m L (N + 1 - L) ↦ z.2.1 k) :=
        (continuous_apply k).comp (continuous_fst.comp continuous_snd)
      exact ((continuous_apply i).comp hsig).pow 2
  have hF_closed : IsClosed F := by
    have h1 : IsClosed {z : DecisionSF n m L (N + 1 - L) |
        ∀ (k : Fin L) (r : m),
          (Matrix.colBlockHankel nu_d L (N + 1 - L) *ᵥ z.1) (k, r) = z.2.2.1 k r} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun k ↦ isClosed_iInter fun r ↦ isClosed_eq ?_ ?_
      · simp only [mulVec, dotProduct]
        exact continuous_finset_sum' _ _ fun j _ ↦
          continuous_const.mul ((continuous_apply j).comp continuous_fst)
      · exact (continuous_apply r).comp ((continuous_apply k).comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))
    have h2 : IsClosed {z : DecisionSF n m L (N + 1 - L) |
        ∀ (k : Fin (L + 1)) (i : n),
          (Matrix.colBlockHankel x_d (L + 1) (N + 1 - L) *ᵥ z.1) (k, i) =
            z.2.2.2 k i + z.2.1 k i} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun k ↦ isClosed_iInter fun i ↦ isClosed_eq ?_ ?_
      · simp only [mulVec, dotProduct]
        exact continuous_finset_sum' _ _ fun j _ ↦
          continuous_const.mul ((continuous_apply j).comp continuous_fst)
      · have hx : Continuous (fun z : DecisionSF n m L (N + 1 - L) ↦ z.2.2.2 k) :=
          (continuous_apply k).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
        have hsig : Continuous (fun z : DecisionSF n m L (N + 1 - L) ↦ z.2.1 k) :=
          (continuous_apply k).comp (continuous_fst.comp continuous_snd)
        exact ((continuous_apply i).comp hx).add ((continuous_apply i).comp hsig)
    have h3 : IsClosed {z : DecisionSF n m L (N + 1 - L) | z.2.2.2 ⟨0, Nat.succ_pos L⟩ = x_t} :=
      isClosed_eq ((continuous_apply _).comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))) continuous_const
    have h4 : IsClosed {z : DecisionSF n m L (N + 1 - L) | z.2.2.2 ⟨L, Nat.lt_succ_self L⟩ = 0} :=
      isClosed_eq ((continuous_apply _).comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))) continuous_const
    have h5 : IsClosed {z : DecisionSF n m L (N + 1 - L) | ∀ k : Fin L,
        ‖z.2.2.2 k.castSucc‖ +
          aU (Fintype.card n) N L hdim rhoA dBar cPe Gamma xMax k.1 *
            (∑ j : Fin L, ∑ r : m, |z.2.2.1 j r|) +
          aAlpha (Fintype.card n) N L hdim rhoA dBar cPe Gamma xMax k.1 *
            (∑ j : Fin (N + 1 - L), |z.1 j|) +
          aSigma (Fintype.card n) N L hdim rhoA dBar cPe Gamma xMax k.1 *
            ‖z.2.1‖ +
          aC (Fintype.card n) N L hdim rhoA dBar cPe Gamma xMax k.1 ≤ xMax} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun k ↦ isClosed_le ?_ continuous_const
      refine ((((((continuous_apply k.castSucc).comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))).norm).add
        (continuous_const.mul (continuous_finset_sum' _ _ fun j _ ↦
          continuous_finset_sum' _ _ fun r _ ↦
            ((continuous_apply r).comp ((continuous_apply j).comp
              (continuous_fst.comp (continuous_snd.comp continuous_snd)))).abs))).add
        (continuous_const.mul (continuous_finset_sum' _ _ fun j _ ↦
          ((continuous_apply j).comp continuous_fst).abs))).add
        (continuous_const.mul (continuous_fst.comp continuous_snd).norm)).add continuous_const
    have h6 : IsClosed {z : DecisionSF n m L (N + 1 - L) | ∀ k : Fin L,
        ‖z.2.2.1 k‖ +
          bU (Fintype.card n) N L hdim rhoA dBar cPe Gamma xMax kBar k.1 *
            (∑ j : Fin L, ∑ r : m, |z.2.2.1 j r|) +
          bAlpha (Fintype.card n) N L hdim rhoA dBar cPe Gamma xMax kBar k.1 *
            (∑ j : Fin (N + 1 - L), |z.1 j|) +
          bSigma (Fintype.card n) N L hdim rhoA dBar cPe Gamma xMax kBar k.1 *
            ‖z.2.1‖ +
          bC (Fintype.card n) N L hdim rhoA dBar cPe Gamma xMax kBar k.1 +
          ‖K *ᵥ z.2.2.2 k.castSucc‖ ≤ uMax} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun k ↦ isClosed_le ?_ continuous_const
      have hKx : Continuous (fun z : DecisionSF n m L (N + 1 - L) ↦ K *ᵥ z.2.2.2 k.castSucc) :=
        continuous_pi fun r ↦ continuous_finset_sum' _ _ fun i _ ↦
          continuous_const.mul ((continuous_apply i).comp ((continuous_apply k.castSucc).comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd))))
      refine (((((((continuous_apply k).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).norm).add
        (continuous_const.mul (continuous_finset_sum' _ _ fun j _ ↦
          continuous_finset_sum' _ _ fun r _ ↦
            ((continuous_apply r).comp ((continuous_apply j).comp
              (continuous_fst.comp (continuous_snd.comp continuous_snd)))).abs))).add
        (continuous_const.mul (continuous_finset_sum' _ _ fun j _ ↦
          ((continuous_apply j).comp continuous_fst).abs))).add
        (continuous_const.mul (continuous_fst.comp continuous_snd).norm)).add
        continuous_const).add hKx.norm
    convert h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6)))) using 1
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, F, feasibleSetSF, IsFeasibleSF]
  have hK_closed : IsClosed Kset := hF_closed.inter (isClosed_le hobj_cont continuous_const)
  obtain ⟨cQ, hcQ, hQ_lb⟩ := exists_pos_mul_sum_sq_le_dotProduct_mulVec hQ
  obtain ⟨cR, hcR, hR_lb⟩ := exists_pos_mul_sum_sq_le_dotProduct_mulVec hR
  have hK_bdd : Bornology.IsBounded Kset := by
    rw [isBounded_iff_forall_norm_le]
    let B : ℝ := max 1 (max (Real.sqrt (M₀ / (lamAlpha * wMax)))
      (max (Real.sqrt (M₀ / (lamSigma / wMax)))
        (max (Real.sqrt (M₀ / cR)) (Real.sqrt (M₀ / cQ)))))
    refine ⟨B, fun z hz ↦ ?_⟩
    obtain ⟨hzF, hzM⟩ := hz
    have hM₀_nn : 0 ≤ M₀ := le_trans (objectiveSF_nonneg hQ hR hla.le hls.le hw z) hzM
    have hstage_nn : ∀ k : Fin L, 0 ≤ stageCostSF Q R (z.2.2.1 k) (z.2.2.2 k.castSucc) :=
      fun k ↦ add_nonneg (posSemidef_dotProduct_mulVec_nonneg hR.posSemidef _)
        (posSemidef_dotProduct_mulVec_nonneg hQ.posSemidef _)
    have hsum_stage_nn : 0 ≤ ∑ k : Fin L, stageCostSF Q R (z.2.2.1 k) (z.2.2.2 k.castSucc) :=
      Finset.sum_nonneg fun k _ ↦ hstage_nn k
    have ha_nn : 0 ≤ lamAlpha * wMax * (∑ j : Fin (N + 1 - L), (z.1 j) ^ 2) := by
      have : 0 ≤ ∑ j : Fin (N + 1 - L), (z.1 j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      positivity
    have hs_nn : 0 ≤ (lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (z.2.1 k i) ^ 2) := by
      have : 0 ≤ ∑ k : Fin (L + 1), ∑ i : n, (z.2.1 k i) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      positivity
    have hz1 : ‖z.1‖ ≤ B := by
      rw [pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
      intro j
      have hsq : (z.1 j) ^ 2 ≤ M₀ / (lamAlpha * wMax) := by
        have h1 : lamAlpha * wMax * (z.1 j) ^ 2 ≤ M₀ := by
          calc
            lamAlpha * wMax * (z.1 j) ^ 2
                ≤ lamAlpha * wMax * (∑ j' : Fin (N + 1 - L), (z.1 j') ^ 2) :=
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)) (by positivity)
            _ ≤ objectiveSF Q R lamAlpha lamSigma wMax z := by
              unfold objectiveSF
              linarith
            _ ≤ M₀ := hzM
        exact (le_div_iff₀' (mul_pos hla hw)).mpr h1
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact le_trans (Real.sqrt_le_sqrt hsq)
        (le_trans (le_max_left _ _) (le_max_right _ _))
    have hz2 : ‖z.2.1‖ ≤ B := by
      rw [pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
      intro k
      rw [pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
      intro i
      have hsq : (z.2.1 k i) ^ 2 ≤ M₀ / (lamSigma / wMax) := by
        have h1 : (lamSigma / wMax) * (z.2.1 k i) ^ 2 ≤ M₀ := by
          calc
            (lamSigma / wMax) * (z.2.1 k i) ^ 2
                ≤ (lamSigma / wMax) * (∑ k' : Fin (L + 1), ∑ i' : n, (z.2.1 k' i') ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hls.le hw.le)
              exact le_trans
                (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
                (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                  (Finset.mem_univ k))
            _ ≤ objectiveSF Q R lamAlpha lamSigma wMax z := by
              unfold objectiveSF
              linarith
            _ ≤ M₀ := hzM
        exact (le_div_iff₀' (div_pos hls hw)).mpr h1
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact le_trans (Real.sqrt_le_sqrt hsq)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hz3 : ‖z.2.2.1‖ ≤ B := by
      rw [pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
      intro k
      rw [pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
      intro r
      have hsq : (z.2.2.1 k r) ^ 2 ≤ M₀ / cR := by
        have h1 : cR * (z.2.2.1 k r) ^ 2 ≤ M₀ := by
          calc
            cR * (z.2.2.1 k r) ^ 2 ≤ cR * (∑ r' : m, (z.2.2.1 k r') ^ 2) :=
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)) hcR.le
            _ ≤ z.2.2.1 k ⬝ᵥ (R *ᵥ z.2.2.1 k) := hR_lb _
            _ ≤ stageCostSF Q R (z.2.2.1 k) (z.2.2.2 k.castSucc) :=
              le_add_of_nonneg_right (posSemidef_dotProduct_mulVec_nonneg hQ.posSemidef _)
            _ ≤ ∑ k' : Fin L, stageCostSF Q R (z.2.2.1 k') (z.2.2.2 k'.castSucc) :=
              Finset.single_le_sum (fun k' _ ↦ hstage_nn k') (Finset.mem_univ k)
            _ ≤ objectiveSF Q R lamAlpha lamSigma wMax z := by
              unfold objectiveSF
              linarith
            _ ≤ M₀ := hzM
        exact (le_div_iff₀' hcR).mpr h1
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact le_trans (Real.sqrt_le_sqrt hsq)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hz4 : ‖z.2.2.2‖ ≤ B := by
      rw [pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
      intro k
      by_cases hk : k.1 = L
      · have hkeq : k = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext hk
        rw [hkeq, hzF.2.2.2.1, norm_zero]
        exact le_trans zero_le_one (le_max_left _ _)
      · have hklt : k.1 < L := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2) hk
        let k' : Fin L := ⟨k.1, hklt⟩
        have hkeq : k = k'.castSucc := rfl
        rw [hkeq, pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
        intro i
        have hsq : (z.2.2.2 k'.castSucc i) ^ 2 ≤ M₀ / cQ := by
          have h1 : cQ * (z.2.2.2 k'.castSucc i) ^ 2 ≤ M₀ := by
            calc
              cQ * (z.2.2.2 k'.castSucc i) ^ 2
                  ≤ cQ * (∑ i' : n, (z.2.2.2 k'.castSucc i') ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)) hcQ.le
              _ ≤ z.2.2.2 k'.castSucc ⬝ᵥ (Q *ᵥ z.2.2.2 k'.castSucc) := hQ_lb _
              _ ≤ stageCostSF Q R (z.2.2.1 k') (z.2.2.2 k'.castSucc) :=
                le_add_of_nonneg_left (posSemidef_dotProduct_mulVec_nonneg hR.posSemidef _)
              _ ≤ ∑ k'' : Fin L, stageCostSF Q R (z.2.2.1 k'') (z.2.2.2 k''.castSucc) :=
                Finset.single_le_sum (fun k'' _ ↦ hstage_nn k'') (Finset.mem_univ k')
              _ ≤ objectiveSF Q R lamAlpha lamSigma wMax z := by
                unfold objectiveSF
                linarith
              _ ≤ M₀ := hzM
          exact (le_div_iff₀' hcQ).mpr h1
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact le_trans (Real.sqrt_le_sqrt hsq)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _))))
    exact max_le hz1 (max_le hz2 (max_le hz3 hz4))
  have hK_comp : IsCompact Kset := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hK_ne : Kset.Nonempty := ⟨z₀, hz₀, le_rfl⟩
  obtain ⟨zStar, hzStarK, hzStarMin⟩ := hK_comp.exists_isMinOn hK_ne hobj_cont.continuousOn
  refine ⟨zStar, hzStarK.1, ?_⟩
  have hbdd : BddBelow (objectiveSF Q R lamAlpha lamSigma wMax '' F) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact objectiveSF_nonneg hQ hR hla.le hls.le hw z
  have hne_im : (objectiveSF Q R lamAlpha lamSigma wMax '' F).Nonempty :=
    ⟨objectiveSF Q R lamAlpha lamSigma wMax z₀, z₀, hz₀, rfl⟩
  unfold optimalValueSF
  apply le_antisymm
  · refine le_csInf hne_im ?_
    rintro _ ⟨z, hzF, rfl⟩
    by_cases hzM : objectiveSF Q R lamAlpha lamSigma wMax z ≤ M₀
    · exact hzStarMin ⟨hzF, hzM⟩
    · exact le_trans hzStarK.2 (le_of_not_ge hzM)
  · exact csInf_le hbdd ⟨zStar, hzStarK.1, rfl⟩

end StateFeedbackOCP

/-! ### 3. Open-loop prediction error bound -/

section PredictionErrorSF

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]

/-- Undisturbed open-loop predicted state trajectory `x̂_{t+k}^*`. -/
def openLoopPredictedState (A_K : Matrix n n ℝ) (B : Matrix n m ℝ) (x_t : n → ℝ)
    (nu : ℕ → m → ℝ) (k : ℕ) : n → ℝ :=
  (A_K ^ k) *ᵥ x_t + ∑ i ∈ Finset.range k, (A_K ^ (k - 1 - i)) *ᵥ (B *ᵥ nu i)

theorem openLoopPredictedState_def (A_K : Matrix n n ℝ) (B : Matrix n m ℝ) (x_t : n → ℝ)
    (nu : ℕ → m → ℝ) (k : ℕ) :
    openLoopPredictedState A_K B x_t nu k =
      (A_K ^ k) *ᵥ x_t + ∑ i ∈ Finset.range k, (A_K ^ (k - 1 - i)) *ᵥ (B *ᵥ nu i) := rfl

@[simp, grind =]
lemma openLoopPredictedState_zero (A_K : Matrix n n ℝ) (B : Matrix n m ℝ) (x_t : n → ℝ)
    (nu : ℕ → m → ℝ) :
    openLoopPredictedState A_K B x_t nu 0 = x_t := by
  simp [openLoopPredictedState]

lemma openLoopPredictedState_succ (A_K : Matrix n n ℝ) (B : Matrix n m ℝ) (x_t : n → ℝ)
    (nu : ℕ → m → ℝ) (k : ℕ) :
    openLoopPredictedState A_K B x_t nu (k + 1) =
      A_K *ᵥ openLoopPredictedState A_K B x_t nu k + B *ᵥ nu k := by
  simp only [openLoopPredictedState, Finset.sum_range_succ, mulVec_add, mulVec_sum]
  have hlast : A_K ^ (k + 1 - 1 - k) *ᵥ (B *ᵥ nu k) = B *ᵥ nu k := by
    have : k + 1 - 1 - k = 0 := by omega
    rw [this, pow_zero, one_mulVec]
  have hsum :
      ∑ i ∈ Finset.range k, A_K ^ (k + 1 - 1 - i) *ᵥ (B *ᵥ nu i) =
      ∑ i ∈ Finset.range k, (A_K * A_K ^ (k - 1 - i)) *ᵥ (B *ᵥ nu i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    have hexp : k + 1 - 1 - i = (k - 1 - i) + 1 := by omega
    rw [hexp, pow_succ']
  rw [hlast, hsum, pow_succ']
  simp_rw [← mulVec_mulVec]
  abel_nf

lemma openLoopPredictedState_eq_controlTrajectory (A_K : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x_t : n → ℝ) (nu : ℕ → m → ℝ) (k : ℕ) :
    openLoopPredictedState A_K B x_t nu k = Matrix.controlTrajectory A_K B x_t nu k := by
  induction k with
  | zero => simp
  | succ k ih => rw [openLoopPredictedState_succ, ih, Matrix.controlTrajectory_succ]

lemma norm_cumulatedDisturbance_le_of_le {A_K : Matrix n n ℝ} {wMax : ℝ} {dBar : ℕ → ℝ}
    (hd : IsDisturbanceBound A_K wMax dBar) (hwMax : 0 ≤ wMax)
    {w : ℕ → n → ℝ} {t s : ℕ} (hts : t ≤ s)
    (hw : ∀ i < t, inDisturbanceBox wMax (w i)) :
    ‖cumulatedDisturbance A_K w t‖ ≤ dBar s := by
  refine le_trans (norm_cumulatedDisturbance_le (isDisturbanceBound_canonical A_K wMax) hw) ?_
  refine le_trans ?_ (hd s)
  rw [canonicalDisturbanceBound_def]
  have hrev1 : ∑ i ∈ Finset.range t, Matrix.maxRowL1Norm (A_K ^ (t - 1 - i)) * wMax =
      ∑ j ∈ Finset.range t, Matrix.maxRowL1Norm (A_K ^ j) * wMax := by
    refine Finset.sum_bij (fun i _ ↦ t - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi
      have := Finset.mem_range.mp hi
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ h
      have := Finset.mem_range.mp hi₁
      have := Finset.mem_range.mp hi₂
      omega
    · intro j hj
      have := Finset.mem_range.mp hj
      exact ⟨t - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _
      rfl
  have hrev2 : ∑ i ∈ Finset.range s, Matrix.maxRowL1Norm (A_K ^ (s - 1 - i)) * wMax =
      ∑ j ∈ Finset.range s, Matrix.maxRowL1Norm (A_K ^ j) * wMax := by
    refine Finset.sum_bij (fun i _ ↦ s - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi
      have := Finset.mem_range.mp hi
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ h
      have := Finset.mem_range.mp hi₁
      have := Finset.mem_range.mp hi₂
      omega
    · intro j hj
      have := Finset.mem_range.mp hj
      exact ⟨s - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _
      rfl
  rw [hrev1, hrev2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hts)
    fun _ _ _ ↦ mul_nonneg (Matrix.maxRowL1Norm_nonneg _) hwMax

/-- **Prediction error bound**:
if `(α*, σ*, ν̄*, x̄*)` is feasible for the state-feedback OCP at time `t`,
then for every `k ∈ {0, ..., L}`,
`‖x̂_{t+k}^* - x̄_k^*(t)‖_∞ ≤ c_{α,k} ‖α*(t)‖₁ + c_{σ,k} ‖σ*(t)‖_∞`. -/
theorem prediction_error_bound_sf {A_K : Matrix n n ℝ} {B : Matrix n m ℝ}
    {x_d w_d : ℕ → n → ℝ} {nu_d : ℕ → m → ℝ} {K : Matrix m n ℝ}
    {N L : ℕ} (hLN : L ≤ N) (hdim : 0 < Fintype.card n)
    {wMax : ℝ} (hwMax : 0 ≤ wMax)
    (htraj_d : IsDisturbedStateTrajectory A_K B x_d nu_d w_d N)
    (hw_d : ∀ i < N, inDisturbanceBox wMax (w_d i))
    {rhoA dBar : ℕ → ℝ} (hrho : IsPowerBound A_K rhoA)
    (hd : IsDisturbanceBound A_K wMax dBar)
    {cPe Gamma xMax uMax kBar : ℝ} {x_t : n → ℝ}
    {zStar : DecisionSF n m L (N + 1 - L)}
    (hfeas : IsFeasibleSF nu_d x_d K N L hdim rhoA dBar cPe Gamma xMax uMax kBar x_t zStar)
    (k : Fin (L + 1)) :
    ‖openLoopPredictedState A_K B x_t
        (fun i ↦ if h : i < L then zStar.2.2.1 ⟨i, h⟩ else 0) k.1 - zStar.2.2.2 k‖ ≤
      cAlpha rhoA dBar N L k.1 * (∑ j : Fin (N + 1 - L), |zStar.1 j|) +
      cSigma rhoA k.1 * ((Finset.univ.sup fun r : Fin (L + 1) ↦ ‖zStar.2.1 r‖₊ : ℝ≥0) : ℝ) := by
  let xHat_d := undisturbedState A_K x_d w_d
  let d_d := cumulatedDisturbance A_K w_d
  let nuExt : ℕ → m → ℝ := fun i ↦ if h : i < L then zStar.2.2.1 ⟨i, h⟩ else 0
  let xHatStar := openLoopPredictedState A_K B x_t nuExt
  let xH : ℕ → n → ℝ := fun r ↦ ∑ j : Fin (N + 1 - L), zStar.1 j • xHat_d (j.1 + r)
  have hxH_succ : ∀ r < L, xH (r + 1) = A_K *ᵥ xH r + B *ᵥ nuExt r := by
    intro r hr
    have hnu_hankel : nuExt r = ∑ j : Fin (N + 1 - L), zStar.1 j • nu_d (j.1 + r) := by
      ext s
      have h1 := hfeas.1 ⟨r, hr⟩ s
      simp only [nuExt, hr, ↓reduceDIte]
      rw [← h1]
      simp [Matrix.colBlockHankel_mulVec_apply, smul_eq_mul, mul_comm, Nat.add_comm]
    simp only [xH, hnu_hankel, mulVec_sum, mulVec_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjr : j.1 + r < N := by omega
    have hstep := undisturbedState_succ_of_isDisturbed htraj_d hjr
    have hexp : j.1 + (r + 1) = j.1 + r + 1 := by omega
    dsimp only [xHat_d]
    rw [hexp, hstep, smul_add]
  have hdiff_pow : ∀ r ≤ L, xHatStar r - xH r = (A_K ^ r) *ᵥ (xHatStar 0 - xH 0) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      dsimp only [xHatStar]
      rw [openLoopPredictedState_succ, hxH_succ r (by omega), add_sub_add_right_eq_sub,
        pow_succ', ← mulVec_mulVec, ← mulVec_sub, ih (by omega)]
  have hxH0 : xH 0 =
      x_t + zStar.2.1 ⟨0, Nat.succ_pos L⟩ - ∑ j : Fin (N + 1 - L), zStar.1 j • d_d j.1 := by
    ext i
    have h1 := hfeas.2.1 ⟨0, Nat.succ_pos L⟩ i
    rw [hfeas.2.2.1] at h1
    have hsum_d :
        (∑ j : Fin (N + 1 - L), zStar.1 j • x_d j.1) i =
        (∑ j : Fin (N + 1 - L), zStar.1 j • xHat_d j.1) i +
        (∑ j : Fin (N + 1 - L), zStar.1 j • d_d j.1) i := by
      simp only [xHat_d, d_d, undisturbedState_def, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hbh : (Matrix.colBlockHankel x_d (L + 1) (N + 1 - L) *ᵥ zStar.1)
        (⟨0, Nat.succ_pos L⟩, i) = (∑ j : Fin (N + 1 - L), zStar.1 j • x_d j.1) i := by
      simp [Matrix.colBlockHankel_mulVec_apply, smul_eq_mul, mul_comm]
    rw [hbh, hsum_d] at h1
    simp only [xH, add_zero, Pi.add_apply, Pi.sub_apply] at h1 ⊢
    linarith
  have hxHk : xH k.1 - zStar.2.2.2 k =
      zStar.2.1 k - ∑ j : Fin (N + 1 - L), zStar.1 j • d_d (j.1 + k.1) := by
    ext i
    have h1 := hfeas.2.1 k i
    have hsum_d :
        (∑ j : Fin (N + 1 - L), zStar.1 j • x_d (j.1 + k.1)) i =
        (∑ j : Fin (N + 1 - L), zStar.1 j • xHat_d (j.1 + k.1)) i +
        (∑ j : Fin (N + 1 - L), zStar.1 j • d_d (j.1 + k.1)) i := by
      simp only [xHat_d, d_d, undisturbedState_def, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hbh : (Matrix.colBlockHankel x_d (L + 1) (N + 1 - L) *ᵥ zStar.1) (k, i) =
        (∑ j : Fin (N + 1 - L), zStar.1 j • x_d (j.1 + k.1)) i := by
      simp [Matrix.colBlockHankel_mulVec_apply, smul_eq_mul, mul_comm, Nat.add_comm]
    rw [hbh, hsum_d] at h1
    simp only [xH, Pi.sub_apply] at h1 ⊢
    linarith
  have hdecomp : xHatStar k.1 - zStar.2.2.2 k =
      (A_K ^ k.1) *ᵥ ((∑ j : Fin (N + 1 - L), zStar.1 j • d_d j.1) -
        zStar.2.1 ⟨0, Nat.succ_pos L⟩) +
      (zStar.2.1 k - ∑ j : Fin (N + 1 - L), zStar.1 j • d_d (j.1 + k.1)) := by
    have h1 := hdiff_pow k.1 (Nat.lt_succ_iff.mp k.2)
    have h0 : xHatStar 0 = x_t := openLoopPredictedState_zero A_K B x_t nuExt
    rw [h0, hxH0] at h1
    have h2 : x_t - (x_t + zStar.2.1 ⟨0, Nat.succ_pos L⟩ -
        ∑ j : Fin (N + 1 - L), zStar.1 j • d_d j.1) =
        (∑ j : Fin (N + 1 - L), zStar.1 j • d_d j.1) - zStar.2.1 ⟨0, Nat.succ_pos L⟩ := by
      abel
    rw [h2] at h1
    calc
      xHatStar k.1 - zStar.2.2.2 k = (xHatStar k.1 - xH k.1) + (xH k.1 - zStar.2.2.2 k) := by abel
      _ = _ := by rw [h1, hxHk]
  have hd0_bound : ‖∑ j : Fin (N + 1 - L), zStar.1 j • d_d j.1‖ ≤
      dBar (N - L) * (∑ j : Fin (N + 1 - L), |zStar.1 j|) := by
    refine le_trans (norm_sum_le _ _) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact norm_cumulatedDisturbance_le_of_le hd hwMax (by omega) fun i hi ↦ hw_d i (by omega)
  have hdk_bound : ‖∑ j : Fin (N + 1 - L), zStar.1 j • d_d (j.1 + k.1)‖ ≤
      dBar (N - L + k.1) * (∑ j : Fin (N + 1 - L), |zStar.1 j|) := by
    refine le_trans (norm_sum_le _ _) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hle : j.1 + k.1 ≤ N - L + k.1 := by omega
    exact norm_cumulatedDisturbance_le_of_le hd hwMax hle fun i hi ↦ hw_d i (by omega)
  let sigmaSupNN : ℝ≥0 := Finset.univ.sup fun r : Fin (L + 1) ↦ ‖zStar.2.1 r‖₊
  let sigmaSup : ℝ := (sigmaSupNN : ℝ)
  have hsig0 : ‖zStar.2.1 ⟨0, Nat.succ_pos L⟩‖ ≤ sigmaSup :=
    NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun r : Fin (L + 1) ↦ ‖zStar.2.1 r‖₊) (Finset.mem_univ _))
  have hsigk : ‖zStar.2.1 k‖ ≤ sigmaSup :=
    NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun r : Fin (L + 1) ↦ ‖zStar.2.1 r‖₊) (Finset.mem_univ k))
  have hterm1 :
      ‖(A_K ^ k.1) *ᵥ ((∑ j : Fin (N + 1 - L), zStar.1 j • d_d j.1) -
        zStar.2.1 ⟨0, Nat.succ_pos L⟩)‖ ≤
      rhoA k.1 * (dBar (N - L) * (∑ j : Fin (N + 1 - L), |zStar.1 j|) + sigmaSup) := by
    refine le_trans (Matrix.norm_mulVec_le_maxRowL1Norm_mul _ _) ?_
    refine mul_le_mul (hrho k.1) ?_ (norm_nonneg _) (hrho.nonneg k.1)
    exact le_trans (norm_sub_le _ _) (add_le_add hd0_bound hsig0)
  have hterm2 :
      ‖zStar.2.1 k - ∑ j : Fin (N + 1 - L), zStar.1 j • d_d (j.1 + k.1)‖ ≤
      sigmaSup + dBar (N - L + k.1) * (∑ j : Fin (N + 1 - L), |zStar.1 j|) :=
    le_trans (norm_sub_le _ _) (add_le_add hsigk hdk_bound)
  calc
    ‖xHatStar k.1 - zStar.2.2.2 k‖
        ≤ ‖(A_K ^ k.1) *ᵥ ((∑ j : Fin (N + 1 - L), zStar.1 j • d_d j.1) -
            zStar.2.1 ⟨0, Nat.succ_pos L⟩)‖ +
          ‖zStar.2.1 k - ∑ j : Fin (N + 1 - L), zStar.1 j • d_d (j.1 + k.1)‖ := by
      rw [hdecomp]
      exact norm_add_le _ _
    _ ≤ rhoA k.1 * (dBar (N - L) * (∑ j : Fin (N + 1 - L), |zStar.1 j|) + sigmaSup) +
          (sigmaSup + dBar (N - L + k.1) * (∑ j : Fin (N + 1 - L), |zStar.1 j|)) :=
      add_le_add hterm1 hterm2
    _ = cAlpha rhoA dBar N L k.1 * (∑ j : Fin (N + 1 - L), |zStar.1 j|) +
          cSigma rhoA k.1 * sigmaSup := by
      rw [cAlpha_def, cSigma_def]
      ring

end PredictionErrorSF

end Papers.arxiv_2203_07055
