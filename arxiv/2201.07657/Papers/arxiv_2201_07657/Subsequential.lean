module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Thi Khanh Hien, Dimitri Papadimitriou,
   "Multiblock ADMM for nonsmooth nonconvex optimization with nonlinear coupling constraints",
   arXiv:2201.07657, https://arxiv.org/abs/2201.07657. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07657.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Multiblock ADMM: Sufficient Decrease, Combined Recursion, and Lyapunov Descent

Sufficient decrease properties across primal blocks, combined augmented Lagrangian recursion,
Lyapunov descent, and convergence of successive iterate differences from Le Thi Khanh Hien and
Dimitri Papadimitriou, *Multiblock ADMM for nonsmooth nonconvex optimization with nonlinear
coupling constraints* (`arXiv:2201.07657`, Section 3.1). Subsequential convergence to a critical
point and boundedness of iterates are formalized in
`Papers.arxiv_2201_07657.ClusterAndBoundedness`.

## Main declarations

- `Papers.arxiv_2201_07657.ySurrogate_grad_eq_zero`,
  `Papers.arxiv_2201_07657.y_update_normal_eq`: first-order optimality condition (17) and normal
  equation (20) (`eq:omegabound`) for the `y`-subproblem.
- `Papers.arxiv_2201_07657.prop_nsdp_sufficient_xi`,
  `Papers.arxiv_2201_07657.prop_nsdp_sufficient_y`: Proposition 1(i)–(ii)
  (`prop:nsdp-sufficient-xi`, (`NSDP`), (`nsdp_y`)).
- `Papers.arxiv_2201_07657.prop_recursive1`: Proposition 2 (`prop:recursive1`, (`nsdp-L`),
  (`ieq5`)).
- `Papers.arxiv_2201_07657.lyapunovAugLag`,
  `Papers.arxiv_2201_07657.prop_delta_converge`: Proposition 3(A)–(C) (`prop:delta_converge`,
  (`recursive-2`), (`main_recursive`), (`eq:nu`)).

## Source correspondence

- `mADMM.tex`: (17) (`eq:y_update`), (20) (`eq:omegabound`),
  Proposition 1 (`prop:nsdp-sufficient-xi`), Proposition 2 (`prop:recursive1`), and Proposition 3
  (`prop:delta_converge`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Theorem 2 and Lemma 1.
-/

public section

namespace Papers.arxiv_2201_07657

open Filter Topology InnerProductSpace

section

variable {m : ℕ} {E : Fin m → Type*} {Y W : Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  {P : Problem m E Y W} {β L_h σ_B ν μ_B δTilde : ℝ}
  {u : ∀ i : Fin m, E i → PiLp 2 E × Y × W → ℝ}
  {η : Fin m → PiLp 2 E × Y × W → ℝ → ℝ}
  {D : ∀ i : Fin m, E i → E i → ℝ}
  {underlineEta : Fin m → ℝ}
  {x : ℕ → PiLp 2 E} {y : ℕ → Y} {ω : ℕ → W}

/-! ### Private Algebraic and Analytical Helpers -/

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

private lemma ereal_finset_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.2 ⟨hf a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

private lemma tendsto_finset_sum_nhds {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α} {a : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma le_of_sq_le_sq_of_nonneg {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) :
    a ≤ b := by
  by_contra hlt
  push Not at hlt
  nlinarith [mul_nonneg (sub_pos.2 hlt).le (by linarith : 0 ≤ a + b)]

private lemma summable_of_Icc_succ_le {f : ℕ → ℝ} (hf : ∀ k : ℕ, 0 ≤ f k) {B : ℝ}
    (hB : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, f k ≤ B) :
    Summable f := by
  refine summable_of_sum_range_le (c := f 0 + max B 0) hf fun n ↦ ?_
  cases n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; have := hf 0; positivity
  | succ n =>
    rw [Finset.sum_range_succ']
    have hIcc : ∑ k ∈ Finset.Icc 1 n, f k ≤ max B 0 := by
      by_cases hn : n = 0
      · subst hn
        simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]
        positivity
      · exact (hB n (Nat.one_le_iff_ne_zero.mpr hn)).trans (le_max_left B 0)
    have hfin_eq : ∑ k ∈ Finset.range n, f (k + 1) = ∑ k ∈ Finset.Icc 1 n, f k := by
      have hIcc_eq : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := rfl
      rw [hIcc_eq, Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by ring_nf
    rw [hfin_eq]; linarith

private lemma tendsto_norm_zero_of_sq_tendsto_zero {F : Type*} [SeminormedAddCommGroup F]
    {s : ℕ → F} (hs : Tendsto (fun k ↦ ‖s k‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖s k‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hs ⊢; intro ε hε
  obtain ⟨N, hN⟩ := hs (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  have h1 := hN k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]; nlinarith [norm_nonneg (s k)]

private lemma tendsto_norm_zero_of_summable_sq {F : Type*} [SeminormedAddCommGroup F]
    {s : ℕ → F} (hs : Summable (fun k ↦ ‖s k‖ ^ 2)) : Tendsto (fun k ↦ ‖s k‖) atTop (𝓝 0) :=
  tendsto_norm_zero_of_sq_tendsto_zero hs.tendsto_atTop_zero

omit [∀ i, CompleteSpace (E i)] [CompleteSpace Y] [CompleteSpace W] in
private lemma augLag_eq_coe_of_fin (P : Problem m E Y W) (β : ℝ) (x : PiLp 2 E) (y : Y) (ω : W)
    (hbot : ∀ i : Fin m, P.g i (x.ofLp i) ≠ ⊥) (htop : ∀ i : Fin m, P.g i (x.ofLp i) ≠ ⊤) :
    P.augLag β x y ω =
      ((P.smoothLag β x y ω + ∑ i : Fin m, (P.g i (x.ofLp i)).toReal : ℝ) : EReal) := by
  rw [Problem.augLag_def, Problem.sepG_def, EReal.coe_add, ereal_coe_finset_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ (EReal.coe_toReal (htop i) (hbot i)).symm

private lemma augLag_eq_coe_of_one_le (hA : StandingAssumptions P L_h σ_B ν)
    (T : MADMMTrajectory P β L_h u x y ω) {k : ℕ} (hk : 1 ≤ k) :
    P.augLag β (x k) (y k) (ω k) =
      ((P.smoothLag β (x k) (y k) (ω k) +
        ∑ i : Fin m, (P.g i ((x k).ofLp i)).toReal : ℝ) : EReal) :=
  augLag_eq_coe_of_fin P β (x k) (y k) (ω k)
    (fun i ↦ hA.g_ne_bot i ((x k).ofLp i)) (fun i ↦ T.x_dom k i hk)

omit [∀ i, CompleteSpace (E i)] [CompleteSpace Y] [CompleteSpace W] in
private lemma augLag_eq_top_of_exists_top (P : Problem m E Y W) (β : ℝ) (x : PiLp 2 E) (y : Y)
    (ω : W) (hbot : ∀ i : Fin m, P.g i (x.ofLp i) ≠ ⊥) {j : Fin m} (hj : P.g j (x.ofLp j) = ⊤) :
    P.augLag β x y ω = ⊤ := by
  rw [Problem.augLag_def, Problem.sepG_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj,
    EReal.top_add_of_ne_bot (ereal_finset_sum_ne_bot _ fun i _ ↦ hbot i), EReal.coe_add_top]

private lemma h_descent_bound (hA : StandingAssumptions P L_h σ_B ν) (y₁ y₂ : Y) :
    P.h y₁ ≤ P.h y₂ + ⟪gradient P.h y₂, y₁ - y₂⟫_ℝ + L_h / 2 * ‖y₁ - y₂‖ ^ 2 := by
  have hderiv : ∀ z ∈ (Set.univ : Set Y),
      HasFDerivWithinAt P.h (innerSL ℝ (gradient P.h z)) Set.univ z := fun z _ ↦
    (hA.h_diff z).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
  have hlip : ∀ u ∈ (Set.univ : Set Y), ∀ v ∈ (Set.univ : Set Y),
      ‖innerSL ℝ (gradient P.h u) - innerSL ℝ (gradient P.h v)‖ ≤ L_h * ‖u - v‖ := by
    intro u _ v _
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hA.L_h_pos.le (norm_nonneg _)) fun w ↦ ?_
    have hsub : (innerSL ℝ (gradient P.h u) - innerSL ℝ (gradient P.h v)) w =
        ⟪gradient P.h u - gradient P.h v, w⟫_ℝ := by
      simp only [sub_apply, innerSL_apply_apply, inner_sub_left]
    rw [hsub, Real.norm_eq_abs]
    calc |⟪gradient P.h u - gradient P.h v, w⟫_ℝ|
        ≤ ‖gradient P.h u - gradient P.h v‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ ≤ (L_h * ‖u - v‖) * ‖w‖ := mul_le_mul_of_nonneg_right (hA.h_grad_lip u v) (norm_nonneg w)
  simpa only [innerSL_apply_apply] using
    le_add_fderiv_add_div_two convex_univ hderiv hlip (Set.mem_univ y₁) (Set.mem_univ y₂)

omit [∀ i, CompleteSpace (E i)] in
private lemma hasFDerivAt_ySurrogate (P : Problem m E Y W) (β L_h : ℝ)
    (xTilde : PiLp 2 E) (yTilde : Y) (ωTilde : W) (y' : Y) :
    HasFDerivAt (fun z : Y ↦ ySurrogate P β L_h z xTilde yTilde ωTilde)
      (innerSL ℝ (gradient P.h yTilde + L_h • (y' - yTilde) +
        P.B.adjoint (ωTilde + β • (P.φ xTilde + P.B y')))) y' := by
  have hsub : HasFDerivAt (fun z : Y ↦ z - yTilde) (ContinuousLinearMap.id ℝ Y) y' :=
    (hasFDerivAt_id y').sub_const yTilde
  have hr : HasFDerivAt (fun z : Y ↦ P.φ xTilde + P.B z) P.B y' := by
    convert (hasFDerivAt_const (P.φ xTilde) y').add P.B.hasFDerivAt using 1; ext z; simp
  have hsum : HasFDerivAt (fun z : Y ↦ ySurrogate P β L_h z xTilde yTilde ωTilde)
      (((0 + (innerSL ℝ (gradient P.h yTilde)).comp (ContinuousLinearMap.id ℝ Y)) +
        L_h • ((innerSL ℝ (y' - yTilde)).comp (ContinuousLinearMap.id ℝ Y))) +
        ((0 + (innerSL ℝ ωTilde).comp P.B) +
          β • ((innerSL ℝ (P.φ xTilde + P.B y')).comp P.B))) y' := by
    convert (((hasFDerivAt_const (P.h yTilde) y').add
        ((innerSL ℝ (gradient P.h yTilde)).hasFDerivAt.comp y' hsub)).add
        (((hasFDerivAt_half_norm_sq (y' - yTilde)).comp y' hsub).const_smul L_h)).add
      (((hasFDerivAt_const (P.f xTilde) y').add
        ((innerSL ℝ ωTilde).hasFDerivAt.comp y' hr)).add
        (((hasFDerivAt_half_norm_sq (P.φ xTilde + P.B y')).comp y' hr).const_smul β)) using 1
    ext z; simp only [ySurrogate_def, Problem.coupledSmoothLag_def, Pi.add_apply, Pi.smul_apply,
      Function.comp_apply, smul_eq_mul, innerSL_apply_apply]; ring
  convert hsum using 1
  ext v; simp only [add_apply, zero_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_id', id_eq, smul_apply, innerSL_apply_apply, smul_eq_mul,
    inner_add_left, inner_smul_left, RCLike.conj_to_real,
    ContinuousLinearMap.adjoint_inner_left]; ring

/-! ### `y`-Subproblem Optimality Conditions (Eqs. (17) and (20)) -/

/-- First-order optimality condition (17) (`eq:y_update`) for the `y`-update:
`∇h(y^k) + L_h (y^{k+1} - y^k) + B^* ω^{k+1} = 0`. -/
theorem ySurrogate_grad_eq_zero (T : MADMMTrajectory P β L_h u x y ω) (k : ℕ) :
    gradient P.h (y k) + L_h • (y (k + 1) - y k) + P.B.adjoint (ω (k + 1)) = 0 := by
  have hmin : IsLocalMin (fun z : Y ↦ ySurrogate P β L_h z (x (k + 1)) (y k) (ω k))
      (y (k + 1)) := Filter.Eventually.of_forall (T.y_update k)
  have hfderiv := hmin.hasFDerivAt_eq_zero
    (hasFDerivAt_ySurrogate P β L_h (x (k + 1)) (y k) (ω k) (y (k + 1)))
  rw [← T.ω_update k] at hfderiv
  set g := gradient P.h (y k) + L_h • (y (k + 1) - y k) + P.B.adjoint (ω (k + 1))
  have hinner : ⟪g, g⟫_ℝ = 0 := by
    have h0 := congrArg (fun f : Y →L[ℝ] ℝ ↦ f g) hfderiv
    simpa only [innerSL_apply_apply, zero_apply] using h0
  exact inner_self_eq_zero.mp hinner

/-- Closed-form normal equation (17) / (20) (`eq:omegabound`) for the `y`-update:
`(β B^* B + L_h I) y^{k+1} = L_h y^k - ∇h(y^k) - B^*(ω^k + β φ(x^{k+1}))`. -/
theorem y_update_normal_eq (T : MADMMTrajectory P β L_h u x y ω) (k : ℕ) :
    (β • (P.B.adjoint ∘L P.B) + L_h • ContinuousLinearMap.id ℝ Y) (y (k + 1)) =
      L_h • y k - gradient P.h (y k) - P.B.adjoint (ω k + β • P.φ (x (k + 1))) := by
  have h0 := ySurrogate_grad_eq_zero T k
  rw [T.ω_update k, smul_add, ← add_assoc, map_add, map_smul, smul_sub] at h0
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_id', id_eq]
  rw [← sub_eq_zero]; convert h0 using 1; module

/-! ### Proposition 1: Block Sufficient Decrease Properties -/

/-- Proposition 1(i) (`prop:nsdp-sufficient-xi`, eq. (`NSDP`)): sufficient decrease of the
augmented Lagrangian across cyclic update of block `i` under either Condition 2 (`ConditionC1`)
or Condition 3 (`ConditionC2`). -/
theorem prop_nsdp_sufficient_xi
    (hA : StandingAssumptions P L_h σ_B ν)
    (T : MADMMTrajectory P β L_h u x y ω)
    (i : Fin m)
    (hCond : ConditionC1 P β i (u i) (η i) (D i) ∨
      ConditionC2 P β i (u i) (η i) (D i))
    (k : ℕ) :
    P.augLag β (cyclicPoint (x k) (x (k + 1)) ((i : ℕ) + 1)) (y k) (ω k) +
      ((η i (cyclicPoint (x k) (x (k + 1)) (i : ℕ), y k, ω k) β *
        D i ((x (k + 1)).ofLp i) ((x k).ofLp i) : ℝ) : EReal) ≤
    P.augLag β (cyclicPoint (x k) (x (k + 1)) (i : ℕ)) (y k) (ω k) := by
  set xPrev := cyclicPoint (x k) (x (k + 1)) (i : ℕ)
  set xNext := cyclicPoint (x k) (x (k + 1)) ((i : ℕ) + 1)
  set z : PiLp 2 E × Y × W := (xPrev, y k, ω k)
  set xiPlus : E i := (x (k + 1)).ofLp i
  set xiCur : E i := (x k).ofLp i
  have hxNext_eq : blockUpdate xPrev i xiPlus = xNext :=
    blockUpdate_cyclicPoint (x k) (x (k + 1)) i
  have hz_i : z.1.ofLp i = xiCur := cyclicPoint_ofLp_at (x k) (x (k + 1)) i
  have hsurj_self : u i xiCur z = P.smoothLag β xPrev (y k) (ω k) := by
    have h := (T.is_surrogate i).self_eq z; rwa [hz_i] at h
  have hsurj_maj : P.smoothLag β xNext (y k) (ω k) ≤ u i xiPlus z := by
    have h := (T.is_surrogate i).majorizes xiPlus z; dsimp only at h; rwa [hxNext_eq] at h
  have hxiPlus_ne_bot : P.g i xiPlus ≠ ⊥ := hA.g_ne_bot i xiPlus
  have hxiPlus_ne_top : P.g i xiPlus ≠ ⊤ := T.x_dom (k + 1) i (Nat.le_add_left 1 k)
  have hxiCur_ne_bot : P.g i xiCur ≠ ⊥ := hA.g_ne_bot i xiCur
  by_cases hxiCur_top : P.g i xiCur = ⊤
  · rw [augLag_eq_top_of_exists_top P β xPrev (y k) (ω k)
      (fun r ↦ hA.g_ne_bot r (xPrev.ofLp r)) (by rwa [hz_i])]
    exact le_top
  · have hblock_ineq :
        (P.smoothLag β xNext (y k) (ω k) : EReal) +
          ((η i z β * D i xiPlus xiCur : ℝ) : EReal) + P.g i xiPlus ≤
        (P.smoothLag β xPrev (y k) (ω k) : EReal) + P.g i xiCur := by
      rcases hCond with hC1 | hC2
      · have herr := hC1.error_ge xiPlus z; rw [blockApproxError_def, hz_i, hxNext_eq] at herr
        have hmin := T.x_update k i xiCur; rw [hsurj_self] at hmin
        exact (add_le_add_left (EReal.coe_le_coe_iff.2 (by linarith)) (P.g i xiPlus)).trans hmin
      · set t : E i → EReal := fun w ↦ (u i w z : EReal) + P.g i w
        have h0_sub : (0 : E i →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff t xiPlus :=
          VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin
            (by
              dsimp only [t]
              rw [← EReal.coe_toReal hxiPlus_ne_top hxiPlus_ne_bot, ← EReal.coe_add]
              exact EReal.coe_ne_bot _)
            (by
              dsimp only [t]
              rw [← EReal.coe_toReal hxiPlus_ne_top hxiPlus_ne_bot, ← EReal.coe_add]
              exact EReal.coe_ne_top _)
            (Filter.Eventually.of_forall (T.x_update k i))
        have hsc := hC2.strong_subgrad xiCur xiPlus z 0 h0_sub
        simp only [zero_apply, add_zero, hsurj_self] at hsc
        exact (add_le_add_left (EReal.coe_le_coe_iff.2 (by linarith)) (P.g i xiPlus)).trans hsc
    by_cases hother_top : ∃ j ∈ Finset.univ.erase i, P.g j (xPrev.ofLp j) = ⊤
    · obtain ⟨j, hj_mem, hj_top⟩ := hother_top
      have hj_next : xNext.ofLp j = xPrev.ofLp j := by
        rw [← hxNext_eq]; exact blockUpdate_ofLp_ne xPrev (Finset.mem_erase.1 hj_mem).1 xiPlus
      rw [augLag_eq_top_of_exists_top P β xNext (y k) (ω k)
          (fun r ↦ hA.g_ne_bot r (xNext.ofLp r)) (by rwa [hj_next]),
        augLag_eq_top_of_exists_top P β xPrev (y k) (ω k)
          (fun r ↦ hA.g_ne_bot r (xPrev.ofLp r)) hj_top, EReal.top_add_coe]
    · push Not at hother_top
      have hnext_fin : ∀ r : Fin m, P.g r (xNext.ofLp r) ≠ ⊤ := by
        intro r; by_cases hri : r = i
        · subst hri; rw [← hxNext_eq, blockUpdate_ofLp_same]; exact hxiPlus_ne_top
        · rw [← hxNext_eq, blockUpdate_ofLp_ne xPrev hri xiPlus]
          exact hother_top r (Finset.mem_erase.2 ⟨hri, Finset.mem_univ r⟩)
      have hprev_fin : ∀ r : Fin m, P.g r (xPrev.ofLp r) ≠ ⊤ := by
        intro r; by_cases hri : r = i
        · subst hri; rwa [hz_i]
        · exact hother_top r (Finset.mem_erase.2 ⟨hri, Finset.mem_univ r⟩)
      rw [augLag_eq_coe_of_fin P β xNext (y k) (ω k) (fun r ↦ hA.g_ne_bot r _) hnext_fin,
        augLag_eq_coe_of_fin P β xPrev (y k) (ω k) (fun r ↦ hA.g_ne_bot r _) hprev_fin,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      rw [← EReal.coe_add, ← EReal.coe_toReal hxiPlus_ne_top hxiPlus_ne_bot,
        ← EReal.coe_toReal hxiCur_top hxiCur_ne_bot, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hblock_ineq
      have hsum_eq :
          (∑ r : Fin m, (P.g r (xNext.ofLp r)).toReal) - (P.g i xiPlus).toReal =
          (∑ r : Fin m, (P.g r (xPrev.ofLp r)).toReal) - (P.g i xiCur).toReal := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          show xNext.ofLp i = xiPlus by
            rw [← hxNext_eq]; exact blockUpdate_ofLp_same xPrev i xiPlus,
          hz_i]
        have herase : ∑ r ∈ Finset.univ.erase i, (P.g r (xNext.ofLp r)).toReal =
            ∑ r ∈ Finset.univ.erase i, (P.g r (xPrev.ofLp r)).toReal :=
          Finset.sum_congr rfl fun r hr ↦ by
            rw [← hxNext_eq, blockUpdate_ofLp_ne xPrev (Finset.mem_erase.1 hr).1 xiPlus]
        rw [herase]; ring
      linarith

/-- Proposition 1(ii) (`prop:nsdp-sufficient-xi`, eq. (`nsdp_y`)): sufficient decrease of the
augmented Lagrangian across the `y`-update with modulus `δ = L_h + β μ_B`. -/
theorem prop_nsdp_sufficient_y
    (hA : StandingAssumptions P L_h σ_B ν)
    (T : MADMMTrajectory P β L_h u x y ω)
    (hB_norm : ∀ v : Y, μ_B * ‖v‖ ^ 2 ≤ ‖P.B v‖ ^ 2)
    (k : ℕ) :
    P.augLag β (x (k + 1)) (y (k + 1)) (ω k) +
      (((L_h + β * μ_B) / 2 * ‖y (k + 1) - y k‖ ^ 2 : ℝ) : EReal) ≤
    P.augLag β (x (k + 1)) (y k) (ω k) := by
  have hdesc := h_descent_bound hA (y (k + 1)) (y k)
  have hlag_le_surj : P.smoothLag β (x (k + 1)) (y (k + 1)) (ω k) ≤
      ySurrogate P β L_h (y (k + 1)) (x (k + 1)) (y k) (ω k) := by
    rw [P.smoothLag_eq_h_add_coupledSmoothLag, ySurrogate_def]; linarith
  have hsurj_self : ySurrogate P β L_h (y k) (x (k + 1)) (y k) (ω k) =
      P.smoothLag β (x (k + 1)) (y k) (ω k) := by
    rw [ySurrogate_def, P.smoothLag_eq_h_add_coupledSmoothLag]; simp
  set d : Y := y k - y (k + 1)
  set r : W := P.φ (x (k + 1)) + P.B (y (k + 1))
  have hr_prev : P.φ (x (k + 1)) + P.B (y k) = r + P.B d := by
    dsimp only [r, d]; rw [map_sub]; abel
  have hgrad0 : ⟪gradient P.h (y k) + L_h • (y (k + 1) - y k) +
      P.B.adjoint (ω k + β • r), d⟫_ℝ = 0 := by
    have hg := ySurrogate_grad_eq_zero T k; rw [T.ω_update k] at hg; rw [hg, inner_zero_left]
  have hd_norm : ‖d‖ ^ 2 = ‖y (k + 1) - y k‖ ^ 2 := norm_sub_rev (y k) (y (k + 1)) ▸ rfl
  have hd_neg : y (k + 1) - y k = -d := by simp [d]
  have hsurj_diff : ySurrogate P β L_h (y k) (x (k + 1)) (y k) (ω k) -
      ySurrogate P β L_h (y (k + 1)) (x (k + 1)) (y k) (ω k) =
      (L_h / 2) * ‖d‖ ^ 2 + (β / 2) * ‖P.B d‖ ^ 2 := by
    rw [ySurrogate_def, ySurrogate_def, P.coupledSmoothLag_def, P.coupledSmoothLag_def,
      hr_prev, sub_self, inner_zero_right, add_zero, norm_zero, sq, mul_zero, mul_zero,
      add_zero, hd_neg, norm_neg, inner_add_right, inner_neg_right, norm_add_sq_real]
    have hlin : ⟪gradient P.h (y k) + L_h • (-d) + P.B.adjoint (ω k + β • r), d⟫_ℝ = 0 := by
      simpa only [hd_neg] using hgrad0
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_neg_left,
      real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left, inner_add_left,
      inner_smul_left] at hlin
    simp only [conj_trivial] at hlin
    linarith
  have hB_bound : ((L_h + β * μ_B) / 2) * ‖y (k + 1) - y k‖ ^ 2 ≤
      (L_h / 2) * ‖d‖ ^ 2 + (β / 2) * ‖P.B d‖ ^ 2 := by
    rw [← hd_norm]
    have hmul : (β / 2) * (μ_B * ‖d‖ ^ 2) ≤ (β / 2) * ‖P.B d‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (hB_norm d) (by linarith [T.β_pos])
    linarith
  have hreal : P.smoothLag β (x (k + 1)) (y (k + 1)) (ω k) +
      (L_h + β * μ_B) / 2 * ‖y (k + 1) - y k‖ ^ 2 ≤
      P.smoothLag β (x (k + 1)) (y k) (ω k) := by linarith
  rw [P.augLag_def, P.augLag_def, add_right_comm, ← EReal.coe_add]
  exact add_le_add_left (EReal.coe_le_coe_iff.2 hreal) (P.sepG (x (k + 1)))

/-! ### Proposition 2: Combined Lagrangian Descent and Dual Difference Bound -/

/-- First part of Proposition 2 (`prop:recursive1`, eq. (`nsdp-L`)): combined one-step descent of
the augmented Lagrangian in `(x, y, ω)`. -/
theorem prop_recursive1_lag
    (hA : StandingAssumptions P L_h σ_B ν)
    (T : MADMMTrajectory P β L_h u x y ω)
    (hCond : ∀ i : Fin m, ConditionC1 P β i (u i) (η i) (D i) ∨
      ConditionC2 P β i (u i) (η i) (D i))
    (hB_norm : ∀ v : Y, μ_B * ‖v‖ ^ 2 ≤ ‖P.B v‖ ^ 2)
    (k : ℕ) :
    P.augLag β (x (k + 1)) (y (k + 1)) (ω (k + 1)) +
      ((∑ i : Fin m, η i (cyclicPoint (x k) (x (k + 1)) (i : ℕ), y k, ω k) β *
          D i ((x (k + 1)).ofLp i) ((x k).ofLp i) +
        (L_h + β * μ_B) / 2 * ‖y (k + 1) - y k‖ ^ 2 : ℝ) : EReal) ≤
    P.augLag β (x k) (y k) (ω k) +
      (((1 / (β * σ_B)) * ‖P.B.adjoint (ω (k + 1) - ω k)‖ ^ 2 : ℝ) : EReal) := by
  have h_sweep : ∀ r ≤ m,
      P.augLag β (cyclicPoint (x k) (x (k + 1)) r) (y k) (ω k) +
        ((∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < r),
          η i (cyclicPoint (x k) (x (k + 1)) (i : ℕ), y k, ω k) β *
            D i ((x (k + 1)).ofLp i) ((x k).ofLp i) : ℝ) : EReal) ≤
      P.augLag β (x k) (y k) (ω k) := by
    intro r hr; induction r with
    | zero => simp
    | succ r ih =>
      have hr_lt : r < m := Nat.lt_of_succ_le hr
      let idx : Fin m := ⟨r, hr_lt⟩
      have hfilter : Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < r + 1) =
          insert idx (Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < r)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, idx]; omega
      rw [hfilter, Finset.sum_insert (by simp [idx]), EReal.coe_add, ← add_assoc]
      exact (add_le_add_left (prop_nsdp_sufficient_xi hA T idx (hCond idx) k) _).trans
        (ih hr_lt.le)
  have hx_full := h_sweep m le_rfl
  rw [cyclicPoint_of_le (x k) (x (k + 1)) le_rfl,
    show Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < m) = Finset.univ by ext i; simp] at hx_full
  have hxy : P.augLag β (x (k + 1)) (y (k + 1)) (ω k) +
      ((∑ i : Fin m, η i (cyclicPoint (x k) (x (k + 1)) (i : ℕ), y k, ω k) β *
          D i ((x (k + 1)).ofLp i) ((x k).ofLp i) +
        (L_h + β * μ_B) / 2 * ‖y (k + 1) - y k‖ ^ 2 : ℝ) : EReal) ≤
      P.augLag β (x k) (y k) (ω k) := by
    rw [EReal.coe_add, ← add_assoc, add_right_comm (P.augLag _ _ _ _)]
    exact (add_le_add_left (prop_nsdp_sufficient_y hA T hB_norm k) _).trans hx_full
  have hβ0 : β ≠ 0 := T.β_pos.ne'
  have hσ0 : σ_B ≠ 0 := hA.σ_B_pos.ne'
  have hres_eq : P.φ (x (k + 1)) + P.B (y (k + 1)) = (1 / β) • (ω (k + 1) - ω k) := by
    rw [T.ω_update k, add_sub_cancel_left, smul_smul, one_div_mul_cancel hβ0, one_smul]
  have hω_real : P.smoothLag β (x (k + 1)) (y (k + 1)) (ω (k + 1)) ≤
      P.smoothLag β (x (k + 1)) (y (k + 1)) (ω k) +
        (1 / (β * σ_B)) * ‖P.B.adjoint (ω (k + 1) - ω k)‖ ^ 2 := by
    have hdiff : P.smoothLag β (x (k + 1)) (y (k + 1)) (ω (k + 1)) -
        P.smoothLag β (x (k + 1)) (y (k + 1)) (ω k) = (1 / β) * ‖ω (k + 1) - ω k‖ ^ 2 := by
      rw [Problem.smoothLag_def, Problem.smoothLag_def, hres_eq, inner_smul_right,
        inner_smul_right]
      have hsub := congrArg (fun t : ℝ ↦ (1 / β) * t)
        (show ⟪ω (k + 1), ω (k + 1) - ω k⟫_ℝ - ⟪ω k, ω (k + 1) - ω k⟫_ℝ =
          ‖ω (k + 1) - ω k‖ ^ 2 by rw [← inner_sub_left, real_inner_self_eq_norm_sq])
      linarith
    have hpos : 0 < β * σ_B := mul_pos T.β_pos hA.σ_B_pos
    have hmul := mul_le_mul_of_nonneg_left (hA.B_adjoint_bound (ω (k + 1) - ω k))
      (show (0 : ℝ) ≤ 1 / (β * σ_B) by positivity)
    have hcancel : (1 / (β * σ_B)) * (σ_B * ‖ω (k + 1) - ω k‖ ^ 2) =
        (1 / β) * ‖ω (k + 1) - ω k‖ ^ 2 := by field_simp [hβ0, hσ0]
    linarith
  have hω_step : P.augLag β (x (k + 1)) (y (k + 1)) (ω (k + 1)) ≤
      P.augLag β (x (k + 1)) (y (k + 1)) (ω k) +
        (((1 / (β * σ_B)) * ‖P.B.adjoint (ω (k + 1) - ω k)‖ ^ 2 : ℝ) : EReal) := by
    rw [Problem.augLag_def, Problem.augLag_def, add_right_comm, ← EReal.coe_add]
    exact add_le_add_left (EReal.coe_le_coe_iff.2 hω_real) (P.sepG (x (k + 1)))
  calc P.augLag β (x (k + 1)) (y (k + 1)) (ω (k + 1)) + _
      ≤ (P.augLag β (x (k + 1)) (y (k + 1)) (ω k) +
          (((1 / (β * σ_B)) * ‖P.B.adjoint (ω (k + 1) - ω k)‖ ^ 2 : ℝ) : EReal)) + _ :=
        add_le_add_left hω_step _
    _ = (P.augLag β (x (k + 1)) (y (k + 1)) (ω k) + _) +
        (((1 / (β * σ_B)) * ‖P.B.adjoint (ω (k + 1) - ω k)‖ ^ 2 : ℝ) : EReal) := by ac_rfl
    _ ≤ P.augLag β (x k) (y k) (ω k) +
        (((1 / (β * σ_B)) * ‖P.B.adjoint (ω (k + 1) - ω k)‖ ^ 2 : ℝ) : EReal) :=
        add_le_add_left hxy _

/-- Second part of Proposition 2 (`prop:recursive1`, eq. (`ieq5`)): dual difference bound for
`1 ≤ k` with `δHat = 2 * L_h`. -/
theorem prop_recursive1_dual
    (hA : StandingAssumptions P L_h σ_B ν)
    (T : MADMMTrajectory P β L_h u x y ω)
    {k : ℕ} (hk : 1 ≤ k) :
    let δHat := 2 * L_h
    ‖P.B.adjoint (ω (k + 1) - ω k)‖ ^ 2 ≤
      3 * ((L_h ^ 2 + δHat ^ 2) * ‖y (k + 1) - y k‖ ^ 2 +
        δHat ^ 2 * ‖y k - y (k - 1)‖ ^ 2) := by
  dsimp only
  have hg_curr := ySurrogate_grad_eq_zero T k
  have hg_prev := ySurrogate_grad_eq_zero T (k - 1)
  rw [Nat.sub_add_cancel hk] at hg_prev
  have hadj_diff : P.B.adjoint (ω (k + 1) - ω k) =
      (gradient P.h (y (k - 1)) - gradient P.h (y k)) -
        L_h • (y (k + 1) - y k) + L_h • (y k - y (k - 1)) := by
    rw [map_sub]
    have h1 : P.B.adjoint (ω (k + 1)) = -gradient P.h (y k) - L_h • (y (k + 1) - y k) := by
      rw [← sub_eq_zero]; convert hg_curr using 1; abel
    have h2 : P.B.adjoint (ω k) = -gradient P.h (y (k - 1)) - L_h • (y k - y (k - 1)) := by
      rw [← sub_eq_zero]; convert hg_prev using 1; abel
    rw [h1, h2]; abel
  have hnorm_le : ‖P.B.adjoint (ω (k + 1) - ω k)‖ ≤
      L_h * ‖y (k + 1) - y k‖ + (2 * L_h) * ‖y (k + 1) - y k‖ +
        (2 * L_h) * ‖y k - y (k - 1)‖ := by
    rw [hadj_diff]
    calc ‖(gradient P.h (y (k - 1)) - gradient P.h (y k)) -
          L_h • (y (k + 1) - y k) + L_h • (y k - y (k - 1))‖
        ≤ ‖(gradient P.h (y (k - 1)) - gradient P.h (y k)) -
            L_h • (y (k + 1) - y k)‖ + ‖L_h • (y k - y (k - 1))‖ := norm_add_le _ _
      _ ≤ ‖gradient P.h (y (k - 1)) - gradient P.h (y k)‖ +
            ‖L_h • (y (k + 1) - y k)‖ + ‖L_h • (y k - y (k - 1))‖ :=
          add_le_add_left (norm_sub_le _ _) _
      _ ≤ L_h * ‖y (k - 1) - y k‖ + L_h * ‖y (k + 1) - y k‖ + L_h * ‖y k - y (k - 1)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hA.L_h_pos.le]
          exact add_le_add_left (add_le_add_left (hA.h_grad_lip (y (k - 1)) (y k)) _) _
      _ = L_h * ‖y (k + 1) - y k‖ + (2 * L_h) * ‖y k - y (k - 1)‖ := by
          rw [norm_sub_rev (y (k - 1)) (y k)]; ring
      _ ≤ L_h * ‖y (k + 1) - y k‖ + (2 * L_h) * ‖y (k + 1) - y k‖ +
            (2 * L_h) * ‖y k - y (k - 1)‖ := by
          have hnn := mul_nonneg (show 0 ≤ 2 * L_h by linarith [hA.L_h_pos])
            (norm_nonneg (y (k + 1) - y k))
          linarith
  set a := L_h * ‖y (k + 1) - y k‖
  set b := (2 * L_h) * ‖y (k + 1) - y k‖
  set c := (2 * L_h) * ‖y k - y (k - 1)‖
  have hsq1 : ‖P.B.adjoint (ω (k + 1) - ω k)‖ ^ 2 ≤ (a + b + c) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hsq2 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  calc ‖P.B.adjoint (ω (k + 1) - ω k)‖ ^ 2
      ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := hsq1.trans hsq2
    _ = 3 * ((L_h ^ 2 + (2 * L_h) ^ 2) * ‖y (k + 1) - y k‖ ^ 2 +
          (2 * L_h) ^ 2 * ‖y k - y (k - 1)‖ ^ 2) := by dsimp only [a, b, c]; ring

/-- Proposition 2 (`prop:recursive1`, eqs. (`nsdp-L`) and (`ieq5`)): combined Lagrangian descent
inequality and dual difference bound for `1 ≤ k` with `δHat = 2 * L_h`. -/
theorem prop_recursive1
    (hA : StandingAssumptions P L_h σ_B ν) (T : MADMMTrajectory P β L_h u x y ω)
    (hCond : ∀ i : Fin m, ConditionC1 P β i (u i) (η i) (D i) ∨
      ConditionC2 P β i (u i) (η i) (D i))
    (hB_norm : ∀ v : Y, μ_B * ‖v‖ ^ 2 ≤ ‖P.B v‖ ^ 2) {k : ℕ} (hk : 1 ≤ k) :
    let δHat := 2 * L_h
    (P.augLag β (x (k + 1)) (y (k + 1)) (ω (k + 1)) +
      ((∑ i : Fin m, η i (cyclicPoint (x k) (x (k + 1)) (i : ℕ), y k, ω k) β *
          D i ((x (k + 1)).ofLp i) ((x k).ofLp i) +
        (L_h + β * μ_B) / 2 * ‖y (k + 1) - y k‖ ^ 2 : ℝ) : EReal) ≤
      P.augLag β (x k) (y k) (ω k) +
        (((1 / (β * σ_B)) * ‖P.B.adjoint (ω (k + 1) - ω k)‖ ^ 2 : ℝ) : EReal)) ∧
    ‖P.B.adjoint (ω (k + 1) - ω k)‖ ^ 2 ≤
      3 * ((L_h ^ 2 + δHat ^ 2) * ‖y (k + 1) - y k‖ ^ 2 + δHat ^ 2 * ‖y k - y (k - 1)‖ ^ 2) :=
  ⟨prop_recursive1_lag hA T hCond hB_norm k, prop_recursive1_dual hA T hk⟩

/-! ### Proposition 3: Lyapunov Descent and Convergence of Iterate Differences -/

/-- Lyapunov augmented Lagrangian sequence
`L̂^k := L_β(x^k, y^k, ω^k) + (3 δ̃ δ̂² / (β σ_B)) ‖y^k - y^{k-1}‖²` (`mADMM.tex:592`,
`eq:nu`), with `δ̂ = 2 L_h`. -/
@[expose] noncomputable def lyapunovAugLag (P : Problem m E Y W) (β L_h σ_B δTilde : ℝ)
    (x : ℕ → PiLp 2 E) (y : ℕ → Y) (ω : ℕ → W) (k : ℕ) : EReal :=
  P.augLag β (x k) (y k) (ω k) +
    ((3 * δTilde * (2 * L_h) ^ 2 / (β * σ_B) * ‖y k - y (k - 1)‖ ^ 2 : ℝ) : EReal)

omit [∀ i, CompleteSpace (E i)] [CompleteSpace Y] [CompleteSpace W] in
/-- Definitional unfolding of `lyapunovAugLag`. -/
theorem lyapunovAugLag_def (P : Problem m E Y W) (β L_h σ_B δTilde : ℝ)
    (x : ℕ → PiLp 2 E) (y : ℕ → Y) (ω : ℕ → W) (k : ℕ) :
    lyapunovAugLag P β L_h σ_B δTilde x y ω k = P.augLag β (x k) (y k) (ω k) +
      ((3 * δTilde * (2 * L_h) ^ 2 / (β * σ_B) * ‖y k - y (k - 1)‖ ^ 2 : ℝ) : EReal) := rfl

private lemma lyapunovAugLag_eq_coe_of_one_le
    (hA : StandingAssumptions P L_h σ_B ν)
    (T : MADMMTrajectory P β L_h u x y ω) {k : ℕ} (hk : 1 ≤ k) :
    lyapunovAugLag P β L_h σ_B δTilde x y ω k =
      ((P.smoothLag β (x k) (y k) (ω k) +
        ∑ i : Fin m, (P.g i ((x k).ofLp i)).toReal +
        3 * δTilde * (2 * L_h) ^ 2 / (β * σ_B) * ‖y k - y (k - 1)‖ ^ 2 : ℝ) : EReal) := by
  rw [lyapunovAugLag_def, augLag_eq_coe_of_one_le hA T hk, ← EReal.coe_add]

private lemma lyapunov_one_step_real (hA : StandingAssumptions P L_h σ_B ν)
    (T : MADMMTrajectory P β L_h u x y ω)
    (hParam : ParamCondition P β L_h σ_B μ_B δTilde u η D underlineEta x y ω)
    {k : ℕ} (hk : 1 ≤ k) :
    (lyapunovAugLag P β L_h σ_B δTilde x y ω (k + 1)).toReal +
      ∑ i : Fin m, η i (cyclicPoint (x k) (x (k + 1)) (i : ℕ), y k, ω k) β *
        D i ((x (k + 1)).ofLp i) ((x k).ofLp i) ≤
    P.smoothLag β (x k) (y k) (ω k) + ∑ i : Fin m, (P.g i ((x k).ofLp i)).toReal +
      3 * (2 * L_h) ^ 2 / (β * σ_B) * ‖y k - y (k - 1)‖ ^ 2 := by
  have hlag := prop_recursive1_lag hA T hParam.block_cond hParam.B_norm_sq_ge k
  have hdual := prop_recursive1_dual hA T hk; dsimp only at hdual
  rw [augLag_eq_coe_of_one_le hA T (Nat.le_add_left 1 k), augLag_eq_coe_of_one_le hA T hk,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hlag
  have hβσ_pos : 0 < β * σ_B := mul_pos T.β_pos hA.σ_B_pos
  have hσ_ne : σ_B ≠ 0 := hA.σ_B_pos.ne'
  have hβ_ne : β ≠ 0 := T.β_pos.ne'
  have hdual_scaled : (1 / (β * σ_B)) * ‖P.B.adjoint (ω (k + 1) - ω k)‖ ^ 2 ≤
      3 / (β * σ_B) * (L_h ^ 2 + (2 * L_h) ^ 2) * ‖y (k + 1) - y k‖ ^ 2 +
        3 * (2 * L_h) ^ 2 / (β * σ_B) * ‖y k - y (k - 1)‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hdual (by positivity : (0 : ℝ) ≤ 1 / (β * σ_B))
    have hrhs : (1 / (β * σ_B)) * (3 * ((L_h ^ 2 + (2 * L_h) ^ 2) * ‖y (k + 1) - y k‖ ^ 2 +
        (2 * L_h) ^ 2 * ‖y k - y (k - 1)‖ ^ 2)) =
        3 / (β * σ_B) * (L_h ^ 2 + (2 * L_h) ^ 2) * ‖y (k + 1) - y k‖ ^ 2 +
          3 * (2 * L_h) ^ 2 / (β * σ_B) * ‖y k - y (k - 1)‖ ^ 2 := by ring
    linarith
  have hpen : 3 / (β * σ_B) * (L_h ^ 2 + (2 * L_h) ^ 2) +
      3 * δTilde * (2 * L_h) ^ 2 / (β * σ_B) ≤ (L_h + β * μ_B) / 2 := by
    have hdiv := div_le_div_of_nonneg_right ((div_le_iff₀ hA.σ_B_pos).1 hParam.penalty_bound)
      (show (0 : ℝ) ≤ 2 * (β * σ_B) by positivity)
    have hlhs : (6 * L_h ^ 2 * (5 + 4 * δTilde)) / (2 * (β * σ_B)) =
        3 / (β * σ_B) * (L_h ^ 2 + (2 * L_h) ^ 2) +
          3 * δTilde * (2 * L_h) ^ 2 / (β * σ_B) := by field_simp [hβ_ne, hσ_ne]; ring
    have hrhs : (β * (L_h + β * μ_B) * σ_B) / (2 * (β * σ_B)) = (L_h + β * μ_B) / 2 := by
      field_simp [hβ_ne, hσ_ne]
    linarith
  have hy_term := mul_le_mul_of_nonneg_right hpen (sq_nonneg ‖y (k + 1) - y k‖)
  rw [lyapunovAugLag_eq_coe_of_one_le hA T (Nat.le_add_left 1 k), EReal.toReal_coe]
  simp only [Nat.add_sub_cancel]; linarith

omit [∀ i, CompleteSpace (E i)] [CompleteSpace Y] [CompleteSpace W] in
private lemma D_nonneg_of_param
    (hParam : ParamCondition P β L_h σ_B μ_B δTilde u η D underlineEta x y ω)
    (i : Fin m) (a b : E i) : 0 ≤ D i a b := by
  rcases hParam.block_cond i with hC1 | hC2
  · exact hC1.kernel_ok.nonneg a b
  · exact hC2.kernel_ok.nonneg a b

omit [∀ i, CompleteSpace (E i)] [CompleteSpace Y] [CompleteSpace W] in
private lemma D_tendsto_zero_of_param
    (hParam : ParamCondition P β L_h σ_B μ_B δTilde u η D underlineEta x y ω) (i : Fin m)
    (hD : Tendsto (fun k ↦ D i ((x (k + 1)).ofLp i) ((x k).ofLp i)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖(x (k + 1)).ofLp i - (x k).ofLp i‖) atTop (𝓝 0) := by
  rcases hParam.block_cond i with hC1 | hC2
  · exact hC1.kernel_ok.tendsto_zero _ _ hD
  · exact hC2.kernel_ok.tendsto_zero _ _ hD

private lemma lyapunovAugLag_toReal_antitone (hA : StandingAssumptions P L_h σ_B ν)
    (T : MADMMTrajectory P β L_h u x y ω)
    (hParam : ParamCondition P β L_h σ_B μ_B δTilde u η D underlineEta x y ω)
    {k : ℕ} (hk : 1 ≤ k) :
    (lyapunovAugLag P β L_h σ_B δTilde x y ω (k + 1)).toReal ≤
      (lyapunovAugLag P β L_h σ_B δTilde x y ω k).toReal := by
  have h1 := lyapunov_one_step_real hA T hParam hk
  rw [lyapunovAugLag_eq_coe_of_one_le hA T hk, EReal.toReal_coe]
  have hβσ : 0 < β * σ_B := mul_pos T.β_pos hA.σ_B_pos
  have hδ1 : 0 ≤ δTilde - 1 := by linarith [hParam.δTilde_gt_one]
  have hsum_nn : 0 ≤ ∑ i : Fin m, η i (cyclicPoint (x k) (x (k + 1)) (i : ℕ), y k, ω k) β *
      D i ((x (k + 1)).ofLp i) ((x k).ofLp i) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg ((hParam.underlineEta_pos i).le.trans (hParam.η_ge k i))
        (D_nonneg_of_param hParam i _ _)
  have hy_nn : 0 ≤ 3 * (δTilde - 1) * (2 * L_h) ^ 2 / (β * σ_B) * ‖y k - y (k - 1)‖ ^ 2 := by
    positivity
  have hring : 3 * (2 * L_h) ^ 2 / (β * σ_B) * ‖y k - y (k - 1)‖ ^ 2 +
      3 * (δTilde - 1) * (2 * L_h) ^ 2 / (β * σ_B) * ‖y k - y (k - 1)‖ ^ 2 =
      3 * δTilde * (2 * L_h) ^ 2 / (β * σ_B) * ‖y k - y (k - 1)‖ ^ 2 := by ring
  linarith

/-- Proposition 3 (`prop:delta_converge`, eqs. (`recursive-2`), (`main_recursive`), (`eq:nu`)):
Lyapunov descent for `1 ≤ k`, telescoping bound for `1 ≤ K`, uniform lower bound `L̂^k ≥ ν`
for `1 ≤ k`, square-summability of `‖Δy^{k+1}‖` and `‖B^* Δω^{k+1}‖`, and convergence of
`‖Δx^{k+1}‖`, `‖Δy^{k+1}‖`, and `‖Δω^{k+1}‖` to `0`. -/
theorem prop_delta_converge
    (hA : StandingAssumptions P L_h σ_B ν)
    (T : MADMMTrajectory P β L_h u x y ω)
    (hParam : ParamCondition P β L_h σ_B μ_B δTilde u η D underlineEta x y ω) :
    let δHat := 2 * L_h
    (∀ k : ℕ, 1 ≤ k →
      lyapunovAugLag P β L_h σ_B δTilde x y ω (k + 1) +
        ((∑ i : Fin m, η i (cyclicPoint (x k) (x (k + 1)) (i : ℕ), y k, ω k) β *
            D i ((x (k + 1)).ofLp i) ((x k).ofLp i) : ℝ) : EReal) ≤
      P.augLag β (x k) (y k) (ω k) +
        ((3 * δHat ^ 2 / (β * σ_B) * ‖y k - y (k - 1)‖ ^ 2 : ℝ) : EReal)) ∧
    (∀ K : ℕ, 1 ≤ K →
      lyapunovAugLag P β L_h σ_B δTilde x y ω (K + 1) +
        ((∑ k ∈ Finset.Icc 1 K, ∑ i : Fin m,
            underlineEta i * D i ((x (k + 1)).ofLp i) ((x k).ofLp i) +
          3 * (δTilde - 1) * δHat ^ 2 / (β * σ_B) *
            ∑ k ∈ Finset.Icc 1 (K - 1), ‖y (k + 1) - y k‖ ^ 2 : ℝ) : EReal) ≤
      P.augLag β (x 1) (y 1) (ω 1) +
        ((3 * δHat ^ 2 / (β * σ_B) * ‖y 1 - y 0‖ ^ 2 : ℝ) : EReal)) ∧
    (∀ k : ℕ, 1 ≤ k → (ν : EReal) ≤ lyapunovAugLag P β L_h σ_B δTilde x y ω k) ∧
    Summable (fun k ↦ ‖y (k + 1) - y k‖ ^ 2) ∧
    Summable (fun k ↦ ‖P.B.adjoint (ω (k + 1) - ω k)‖ ^ 2) ∧
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖y (k + 1) - y k‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖ω (k + 1) - ω k‖) atTop (𝓝 0) := by
  dsimp only
  have hβσ_pos : 0 < β * σ_B := mul_pos T.β_pos hA.σ_B_pos
  have hδHat_pos : 0 < (2 * L_h) ^ 2 := by positivity [hA.L_h_pos]
  have hA_part : ∀ k : ℕ, 1 ≤ k →
      lyapunovAugLag P β L_h σ_B δTilde x y ω (k + 1) +
        ((∑ i : Fin m, η i (cyclicPoint (x k) (x (k + 1)) (i : ℕ), y k, ω k) β *
            D i ((x (k + 1)).ofLp i) ((x k).ofLp i) : ℝ) : EReal) ≤
      P.augLag β (x k) (y k) (ω k) +
        ((3 * (2 * L_h) ^ 2 / (β * σ_B) * ‖y k - y (k - 1)‖ ^ 2 : ℝ) : EReal) := by
    intro k hk
    rw [lyapunovAugLag_eq_coe_of_one_le hA T (Nat.le_add_left 1 k),
      augLag_eq_coe_of_one_le hA T hk, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hstep := lyapunov_one_step_real hA T hParam hk
    rw [lyapunovAugLag_eq_coe_of_one_le hA T (Nat.le_add_left 1 k), EReal.toReal_coe] at hstep
    exact hstep
  have hstep_underline : ∀ k : ℕ, 1 ≤ k →
      (lyapunovAugLag P β L_h σ_B δTilde x y ω (k + 1)).toReal +
        ∑ i : Fin m, underlineEta i * D i ((x (k + 1)).ofLp i) ((x k).ofLp i) +
        3 * (δTilde - 1) * (2 * L_h) ^ 2 / (β * σ_B) * ‖y k - y (k - 1)‖ ^ 2 ≤
      (lyapunovAugLag P β L_h σ_B δTilde x y ω k).toReal := by
    intro k hk
    have h1 := lyapunov_one_step_real hA T hParam hk
    have heta : ∑ i : Fin m, underlineEta i * D i ((x (k + 1)).ofLp i) ((x k).ofLp i) ≤
        ∑ i : Fin m, η i (cyclicPoint (x k) (x (k + 1)) (i : ℕ), y k, ω k) β *
          D i ((x (k + 1)).ofLp i) ((x k).ofLp i) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hParam.η_ge k i)
        (D_nonneg_of_param hParam i _ _)
    have hring : 3 * (2 * L_h) ^ 2 / (β * σ_B) * ‖y k - y (k - 1)‖ ^ 2 +
        3 * (δTilde - 1) * (2 * L_h) ^ 2 / (β * σ_B) * ‖y k - y (k - 1)‖ ^ 2 =
        3 * δTilde * (2 * L_h) ^ 2 / (β * σ_B) * ‖y k - y (k - 1)‖ ^ 2 := by ring
    rw [lyapunovAugLag_eq_coe_of_one_le hA T hk, EReal.toReal_coe]; linarith
  have hB_real : ∀ K : ℕ, 1 ≤ K →
      (lyapunovAugLag P β L_h σ_B δTilde x y ω (K + 1)).toReal +
        ∑ k ∈ Finset.Icc 1 K, ∑ i : Fin m,
          underlineEta i * D i ((x (k + 1)).ofLp i) ((x k).ofLp i) +
        3 * (δTilde - 1) * (2 * L_h) ^ 2 / (β * σ_B) *
          ∑ k ∈ Finset.Icc 1 (K - 1), ‖y (k + 1) - y k‖ ^ 2 ≤
      P.smoothLag β (x 1) (y 1) (ω 1) + ∑ i : Fin m, (P.g i ((x 1).ofLp i)).toReal +
        3 * (2 * L_h) ^ 2 / (β * σ_B) * ‖y 1 - y 0‖ ^ 2 := by
    intro K hK; induction K, hK using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
        Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, mul_zero, add_zero]
      have h1 := lyapunov_one_step_real hA T hParam le_rfl
      have heta : ∑ i : Fin m, underlineEta i * D i ((x 2).ofLp i) ((x 1).ofLp i) ≤
          ∑ i : Fin m, η i (cyclicPoint (x 1) (x 2) (i : ℕ), y 1, ω 1) β *
            D i ((x 2).ofLp i) ((x 1).ofLp i) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hParam.η_ge 1 i)
          (D_nonneg_of_param hParam i _ _)
      linarith
    | succ K hK ih =>
      have hstep := hstep_underline (K + 1) (Nat.le_add_left 1 K)
      simp only [Nat.add_sub_cancel] at hstep ⊢
      have hIcc1 : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc2 : Finset.Icc 1 K = insert K (Finset.Icc 1 (K - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot2 : K ∉ Finset.Icc 1 (K - 1) := by simp only [Finset.mem_Icc]; omega
      have hs1 : ∑ k ∈ Finset.Icc 1 (K + 1), ∑ i : Fin m,
          underlineEta i * D i ((x (k + 1)).ofLp i) ((x k).ofLp i) =
          (∑ i : Fin m, underlineEta i * D i ((x (K + 1 + 1)).ofLp i) ((x (K + 1)).ofLp i)) +
          ∑ k ∈ Finset.Icc 1 K, ∑ i : Fin m,
            underlineEta i * D i ((x (k + 1)).ofLp i) ((x k).ofLp i) := by
        rw [hIcc1, Finset.sum_insert (by simp)]
      have hs2 : ∑ k ∈ Finset.Icc 1 K, ‖y (k + 1) - y k‖ ^ 2 =
          ‖y (K + 1) - y K‖ ^ 2 + ∑ k ∈ Finset.Icc 1 (K - 1), ‖y (k + 1) - y k‖ ^ 2 := by
        rw [hIcc2, Finset.sum_insert hnot2]
      rw [hs1, hs2]; linarith
  have hB_part : ∀ K : ℕ, 1 ≤ K →
      lyapunovAugLag P β L_h σ_B δTilde x y ω (K + 1) +
        ((∑ k ∈ Finset.Icc 1 K, ∑ i : Fin m,
            underlineEta i * D i ((x (k + 1)).ofLp i) ((x k).ofLp i) +
          3 * (δTilde - 1) * (2 * L_h) ^ 2 / (β * σ_B) *
            ∑ k ∈ Finset.Icc 1 (K - 1), ‖y (k + 1) - y k‖ ^ 2 : ℝ) : EReal) ≤
      P.augLag β (x 1) (y 1) (ω 1) +
        ((3 * (2 * L_h) ^ 2 / (β * σ_B) * ‖y 1 - y 0‖ ^ 2 : ℝ) : EReal) := by
    intro K hK
    rw [lyapunovAugLag_eq_coe_of_one_le hA T (Nat.le_add_left 1 K),
      augLag_eq_coe_of_one_le hA T le_rfl, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    have h := hB_real K hK
    rw [lyapunovAugLag_eq_coe_of_one_le hA T (Nat.le_add_left 1 K), EReal.toReal_coe] at h
    linarith
  have hnu_real : ∀ k : ℕ, 1 ≤ k → ν ≤ (lyapunovAugLag P β L_h σ_B δTilde x y ω k).toReal := by
    intro k₁ hk₁; by_contra hlt; push Not at hlt
    set ℓ : ℕ → ℝ := fun k ↦ (lyapunovAugLag P β L_h σ_B δTilde x y ω k).toReal
    have hℓ_le_k₁ : ∀ k : ℕ, k₁ ≤ k → ℓ k ≤ ℓ k₁ := by
      intro k hk; induction k, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih => exact (lyapunovAugLag_toReal_antitone hA T hParam (hk₁.trans hk)).trans ih
    have hstep_ω : ∀ k : ℕ, 1 ≤ k →
        (1 / (2 * β)) * (‖ω k‖ ^ 2 - ‖ω (k - 1)‖ ^ 2) ≤ ℓ k - ν := by
      intro k hk
      have hk_succ : k - 1 + 1 = k := Nat.sub_add_cancel hk
      have hω_eq : P.φ (x k) + P.B (y k) = (1 / β) • (ω k - ω (k - 1)) := by
        have h := T.ω_update (k - 1); rw [hk_succ] at h
        rw [h, add_sub_cancel_left, smul_smul, one_div_mul_cancel T.β_pos.ne', one_smul]
      have hinner_id : (1 / (2 * β)) * (‖ω k‖ ^ 2 - ‖ω (k - 1)‖ ^ 2) ≤
          ⟪ω k, P.φ (x k) + P.B (y k)⟫_ℝ := by
        have hnorm_id : ‖ω (k - 1)‖ ^ 2 =
            ‖ω k‖ ^ 2 - 2 * ⟪ω k, ω k - ω (k - 1)⟫_ℝ + ‖ω k - ω (k - 1)‖ ^ 2 := by
          simpa only [sub_sub_cancel] using norm_sub_sq_real (ω k) (ω k - ω (k - 1))
        rw [hω_eq, inner_smul_right, hnorm_id]
        have hβ_pos : 0 < β := T.β_pos
        have hmul := mul_le_mul_of_nonneg_left
          (show 2 * ⟪ω k, ω k - ω (k - 1)⟫_ℝ - ‖ω k - ω (k - 1)‖ ^ 2 ≤
            2 * ⟪ω k, ω k - ω (k - 1)⟫_ℝ by linarith [sq_nonneg ‖ω k - ω (k - 1)‖])
          (show (0 : ℝ) ≤ 1 / (2 * β) by positivity)
        have hsimp : (1 / (2 * β)) * (2 * ⟪ω k, ω k - ω (k - 1)⟫_ℝ) =
            (1 / β) * ⟪ω k, ω k - ω (k - 1)⟫_ℝ := by field_simp [T.β_pos.ne']
        linarith
      have hlow := hA.lower_bound (x k) (y k)
      rw [Problem.objectiveF_def, Problem.sepG_def,
        show ∑ i : Fin m, P.g i ((x k).ofLp i) =
          ((∑ i : Fin m, (P.g i ((x k).ofLp i)).toReal : ℝ) : EReal) by
          rw [ereal_coe_finset_sum]; exact Finset.sum_congr rfl fun i _ ↦
            (EReal.coe_toReal (T.x_dom k i hk) (hA.g_ne_bot i _)).symm,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hlow
      have hℓ_eq : ℓ k = P.smoothLag β (x k) (y k) (ω k) +
          ∑ i : Fin m, (P.g i ((x k).ofLp i)).toReal +
          3 * δTilde * (2 * L_h) ^ 2 / (β * σ_B) * ‖y k - y (k - 1)‖ ^ 2 := by
        dsimp only [ℓ]; rw [lyapunovAugLag_eq_coe_of_one_le hA T hk, EReal.toReal_coe]
      rw [hℓ_eq, Problem.smoothLag_def]
      have hquad_nn : 0 ≤ (β / 2) * ‖P.φ (x k) + P.B (y k)‖ ^ 2 := by have := T.β_pos; positivity
      have hy_nn : 0 ≤ 3 * δTilde * (2 * L_h) ^ 2 / (β * σ_B) * ‖y k - y (k - 1)‖ ^ 2 := by
        have := hParam.δTilde_gt_one; positivity
      linarith
    have htele : ∀ K : ℕ, 1 ≤ K →
        ∑ k ∈ Finset.Icc 1 K, (1 / (2 * β)) * (‖ω k‖ ^ 2 - ‖ω (k - 1)‖ ^ 2) =
        (1 / (2 * β)) * (‖ω K‖ ^ 2 - ‖ω 0‖ ^ 2) := by
      intro K hK; induction K, hK using Nat.le_induction with
      | base => simp
      | succ K hK ih =>
        have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih]; simp only [Nat.add_sub_cancel]; ring
    set gap := ν - ℓ k₁
    have hgap_pos : 0 < gap := sub_pos.mpr hlt
    set S₁ := ∑ k ∈ Finset.Icc 1 k₁, (ℓ k - ν)
    obtain ⟨N, hN⟩ := exists_nat_gt ((S₁ + (1 / (2 * β)) * ‖ω 0‖ ^ 2) / gap)
    set K := k₁ + N
    have hsum_split : ∑ k ∈ Finset.Icc 1 K, (ℓ k - ν) =
        S₁ + ∑ k ∈ Finset.Icc (k₁ + 1) K, (ℓ k - ν) := by
      have hdisj : Disjoint (Finset.Icc 1 k₁) (Finset.Icc (k₁ + 1) K) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_Icc] at hj1 hj2; omega
      have hunion : Finset.Icc 1 K = Finset.Icc 1 k₁ ∪ Finset.Icc (k₁ + 1) K := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      rw [hunion, Finset.sum_union hdisj]
    have htail_le : ∑ k ∈ Finset.Icc (k₁ + 1) K, (ℓ k - ν) ≤ (N : ℝ) * (ℓ k₁ - ν) := by
      calc ∑ k ∈ Finset.Icc (k₁ + 1) K, (ℓ k - ν)
          ≤ ∑ _k ∈ Finset.Icc (k₁ + 1) K, (ℓ k₁ - ν) :=
            Finset.sum_le_sum fun k hk ↦ by
              have hk' : k₁ ≤ k := by simp only [Finset.mem_Icc] at hk; omega
              linarith [hℓ_le_k₁ k hk']
        _ = (N : ℝ) * (ℓ k₁ - ν) := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
            congr 1; exact Nat.cast_inj.2 (by omega)
    have hlow_sum : -(1 / (2 * β)) * ‖ω 0‖ ^ 2 ≤ ∑ k ∈ Finset.Icc 1 K, (ℓ k - ν) := by
      have h1 : (1 / (2 * β)) * (‖ω K‖ ^ 2 - ‖ω 0‖ ^ 2) ≤ ∑ k ∈ Finset.Icc 1 K, (ℓ k - ν) := by
        rw [← htele K (hk₁.trans (Nat.le_add_right k₁ N))]
        exact Finset.sum_le_sum fun k hk ↦ hstep_ω k (Finset.mem_Icc.1 hk).1
      have hβ_pos : 0 < β := T.β_pos
      have hnn : 0 ≤ (1 / (2 * β)) * ‖ω K‖ ^ 2 := by positivity
      linarith
    have hN_mul : S₁ + (1 / (2 * β)) * ‖ω 0‖ ^ 2 < (N : ℝ) * gap := (div_lt_iff₀ hgap_pos).1 hN
    dsimp only [gap] at hN_mul; linarith
  have hC1_part : ∀ k : ℕ, 1 ≤ k → (ν : EReal) ≤ lyapunovAugLag P β L_h σ_B δTilde x y ω k := by
    intro k hk
    rw [lyapunovAugLag_eq_coe_of_one_le hA T hk, EReal.coe_le_coe_iff]
    have h := hnu_real k hk; rw [lyapunovAugLag_eq_coe_of_one_le hA T hk, EReal.toReal_coe] at h
    exact h
  set C₀ := P.smoothLag β (x 1) (y 1) (ω 1) + ∑ i : Fin m, (P.g i ((x 1).ofLp i)).toReal +
    3 * (2 * L_h) ^ 2 / (β * σ_B) * ‖y 1 - y 0‖ ^ 2 - ν
  have hB_bound_real : ∀ K : ℕ, 1 ≤ K →
      ∑ k ∈ Finset.Icc 1 K, ∑ i : Fin m,
        underlineEta i * D i ((x (k + 1)).ofLp i) ((x k).ofLp i) +
      3 * (δTilde - 1) * (2 * L_h) ^ 2 / (β * σ_B) *
        ∑ k ∈ Finset.Icc 1 (K - 1), ‖y (k + 1) - y k‖ ^ 2 ≤ C₀ := by
    intro K hK; have hb := hB_real K hK; have hnu := hnu_real (K + 1) (Nat.le_add_left 1 K)
    dsimp only [C₀]; linarith
  set cy := 3 * (δTilde - 1) * (2 * L_h) ^ 2 / (β * σ_B)
  have hcy_pos : 0 < cy := by
    have hδ1 : 0 < δTilde - 1 := sub_pos.mpr hParam.δTilde_gt_one; positivity
  have hsum_y_sq : Summable (fun k ↦ ‖y (k + 1) - y k‖ ^ 2) := by
    refine summable_of_Icc_succ_le (fun _ ↦ sq_nonneg _) (B := C₀ / cy) fun n hn ↦ ?_
    have hb := hB_bound_real (n + 1) (Nat.le_add_left 1 n); simp only [Nat.add_sub_cancel] at hb
    have hD_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 (n + 1), ∑ i : Fin m,
        underlineEta i * D i ((x (k + 1)).ofLp i) ((x k).ofLp i) :=
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hParam.underlineEta_pos i).le (D_nonneg_of_param hParam i _ _)
    exact (le_div_iff₀' hcy_pos).2 (by linarith)
  have hsum_adj_sq : Summable (fun k ↦ ‖P.B.adjoint (ω (k + 1) - ω k)‖ ^ 2) := by
    have hshift := (summable_nat_add_iff 1).2 hsum_y_sq
    refine (summable_nat_add_iff 1).1 (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      ((hshift.mul_left (3 * (L_h ^ 2 + (2 * L_h) ^ 2))).add
        (hsum_y_sq.mul_left (3 * (2 * L_h) ^ 2))))
    have hd := prop_recursive1_dual hA T (Nat.le_add_left 1 k)
    dsimp only at hd; simp only [Nat.add_sub_cancel] at hd; linarith
  have hsum_ω_sq : Summable (fun k ↦ ‖ω (k + 1) - ω k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun k ↦ (le_div_iff₀' hA.σ_B_pos).2 (hA.B_adjoint_bound (ω (k + 1) - ω k)))
      (hsum_adj_sq.div_const σ_B)
  have hx_block_tendsto : ∀ i : Fin m,
      Tendsto (fun k ↦ ‖(x (k + 1)).ofLp i - (x k).ofLp i‖) atTop (𝓝 0) := by
    intro i
    have hsum_D : Summable (fun k ↦ D i ((x (k + 1)).ofLp i) ((x k).ofLp i)) := by
      refine summable_of_Icc_succ_le (fun k ↦ D_nonneg_of_param hParam i _ _)
        (B := C₀ / underlineEta i) fun n hn ↦ ?_
      have hb := hB_bound_real n hn
      have hy_nn : 0 ≤ cy * ∑ k ∈ Finset.Icc 1 (n - 1), ‖y (k + 1) - y k‖ ^ 2 :=
        mul_nonneg hcy_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hsingle : ∑ k ∈ Finset.Icc 1 n,
          underlineEta i * D i ((x (k + 1)).ofLp i) ((x k).ofLp i) ≤
          ∑ k ∈ Finset.Icc 1 n, ∑ j : Fin m,
            underlineEta j * D j ((x (k + 1)).ofLp j) ((x k).ofLp j) :=
        Finset.sum_le_sum fun k _ ↦ Finset.single_le_sum
          (fun j _ ↦ mul_nonneg (hParam.underlineEta_pos j).le (D_nonneg_of_param hParam j _ _))
          (Finset.mem_univ i)
      rw [← Finset.mul_sum] at hsingle
      exact (le_div_iff₀' (hParam.underlineEta_pos i)).2 (by linarith)
    exact D_tendsto_zero_of_param hParam i hsum_D.tendsto_atTop_zero
  have hx_tendsto : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
    refine tendsto_norm_zero_of_sq_tendsto_zero ?_
    have hpi : (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) =
        fun k ↦ ∑ i : Fin m, ‖(x (k + 1)).ofLp i - (x k).ofLp i‖ ^ 2 := by
      ext k; simp only [PiLp.norm_sq_eq_of_L2, WithLp.ofLp_sub, Pi.sub_apply]
    rw [hpi]; simpa using tendsto_finset_sum_nhds Finset.univ fun i _ ↦ (hx_block_tendsto i).pow 2
  exact ⟨hA_part, hB_part, hC1_part, hsum_y_sq, hsum_adj_sq, hx_tendsto,
    tendsto_norm_zero_of_summable_sq hsum_y_sq, tendsto_norm_zero_of_summable_sq hsum_ω_sq⟩

end

end Papers.arxiv_2201_07657

end
