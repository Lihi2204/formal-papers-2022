module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Allen Alexander,
   "Formal differential variables and an abstract chain rule", arXiv:2211.04578,
   https://arxiv.org/abs/2211.04578, ACMS Conference Proceedings 2022.
   Original paper copyright (c) 2022 Samuel Allen Alexander, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated, repaired where necessary, and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2211_04578.ChainRule

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statement Discrepancies and Compiling Counterexamples

This module establishes compiling counterexamples on the genuine syntax and term carriers of
`Papers.arxiv_2211_04578` for the five compiled-source discrepancies in Samuel Allen Alexander,
*Formal differential variables and an abstract chain rule* (`arXiv:2211.04578`).

## Main declarations

- `Papers.arxiv_2211_04578.var_unique_readability_counterexample`,
  `Papers.arxiv_2211_04578.no_model_unique_readability_all_vars`: refutation of unguarded unique
  readability for arbitrary variables (`Definition 5.1`, `faa.tex:369-372`).
- `Papers.arxiv_2211_04578.Term.counterexampleFn`,
  `Papers.arxiv_2211_04578.Term.technicallemma_counterexample`: refutation of Lemma 5.19
  (`\label{technicallemma}`, `faa.tex:778-794`) without Fréchet differentiability of $f$.
- `Papers.arxiv_2211_04578.Term.coolcorollary_counterexample`,
  `Term.mainthm_counterexample`: refutation of Theorem 6.5, Corollary 6.6, Corollary 6.8, and
  Corollary 6.9 under literal subterm everywhere-total-differentiability
  (Definition 6.4, `StronglyDiffLiteral`).
- `Papers.arxiv_2211_04578.Term.mainthm_proof_fv_counterexample`: refutation of the proof step
  expanding $\mathbf{d}T_j$ over $\mathrm{FV}(\phi(T_1)) \cup \cdots \cup \mathrm{FV}(\phi(T_m))$
  (`faa.tex:988, 1024-1028`).
- `Papers.arxiv_2211_04578.Term.faa_remainder_typo_counterexample`: refutation of the Section 3
  remainder expression $g^{(|B|)}(x)\,d^{|B|}x + o$ (`faa.tex:293`) at $|B| = 2$.
-/

public section

namespace Papers.arxiv_2211_04578

/-- Counterexample to unguarded unique readability quantified over all variables:
taking $n = 0$, $m = 1$, $v = dx_0$, and $w = x_0$ gives $d^0 v = d^1 w$ with $0 \ne 1$. -/
theorem var_unique_readability_counterexample :
    ∃ (n m : ℕ) (v w : Var), Var.dPow n v = Var.dPow m w ∧ ¬ (n = m ∧ v = w) :=
  ⟨0, 1, .diff (.precalc 0), .precalc 0, rfl, by rintro ⟨h, _⟩; exact Nat.zero_ne_one h⟩

/-- No nonempty variable universe `(V, x₀, d)` closed under $d$ can satisfy unique readability
quantified over *all* variables $v, w \in V$ (as opposed to precalculus variables). -/
theorem no_model_unique_readability_all_vars (V : Type*) (x₀ : V) (d : V → V) :
    ¬ ∀ (n m : ℕ) (v w : V), d^[n] v = d^[m] w → n = m ∧ v = w := by
  intro h
  have h01 := h 0 1 (d x₀) x₀ rfl
  exact Nat.zero_ne_one h01.1

namespace Term

/-- Classical multivariable calculus counterexample
$f(y_0, y_1) = \frac{2 y_0^2 y_1}{y_0^2 + y_1^2}$ (with $f(0, 0) = 0$): all partial derivatives
exist everywhere on $\mathbb{R}^2$, and $f(t, t) = t$ is smooth along the diagonal, yet $f$ is not
Fréchet differentiable at $(0, 0)$. -/
noncomputable def counterexampleFn (y : Fin 2 → ℝ) : ℝ :=
  if y 0 = 0 ∧ y 1 = 0 then 0 else 2 * (y 0) ^ 2 * y 1 / ((y 0) ^ 2 + (y 1) ^ 2)

@[simp]
lemma counterexampleFn_zero : counterexampleFn ![0, 0] = 0 := by
  simp [counterexampleFn]

lemma counterexampleFn_diag (t : ℝ) : counterexampleFn ![t, t] = t := by
  by_cases ht : t = 0
  · subst ht
    simp [counterexampleFn]
  · have hden : t ^ 2 + t ^ 2 ≠ 0 := by positivity
    simp only [counterexampleFn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ht, and_self, ↓reduceIte]
    field_simp [hden]
    ring

lemma counterexampleFn_axis_fst (t : ℝ) : counterexampleFn ![t, 0] = 0 := by
  by_cases ht : t = 0
  · subst ht
    simp [counterexampleFn]
  · simp [counterexampleFn, ht]

lemma counterexampleFn_axis_snd (t : ℝ) : counterexampleFn ![0, t] = 0 := by
  by_cases ht : t = 0
  · subst ht
    simp [counterexampleFn]
  · simp [counterexampleFn, ht]

lemma counterexampleFn_slice_zero_fst (y : Fin 2 → ℝ) (hy : y 1 = 0) :
    (fun t : ℝ ↦ counterexampleFn (Function.update y 0 t)) = fun _ ↦ 0 := by
  ext t
  have heq : Function.update y 0 t = ![t, 0] := by
    ext k
    fin_cases k <;> simp [hy]
  rw [heq, counterexampleFn_axis_fst]

lemma counterexampleFn_slice_zero_snd (y : Fin 2 → ℝ) (hy : y 0 = 0) :
    (fun t : ℝ ↦ counterexampleFn (Function.update y 1 t)) = fun _ ↦ 0 := by
  ext t
  have heq : Function.update y 1 t = ![0, t] := by
    ext k
    fin_cases k <;> simp [hy]
  rw [heq, counterexampleFn_axis_snd]

lemma counterexampleFn_slice_nonzero_fst (y : Fin 2 → ℝ) (hy : y 1 ≠ 0) :
    (fun t : ℝ ↦ counterexampleFn (Function.update y 0 t)) =
      fun t ↦ 2 * t ^ 2 * y 1 / (t ^ 2 + (y 1) ^ 2) := by
  ext t
  simp [counterexampleFn, hy]

lemma counterexampleFn_slice_nonzero_snd (y : Fin 2 → ℝ) (hy : y 0 ≠ 0) :
    (fun t : ℝ ↦ counterexampleFn (Function.update y 1 t)) =
      fun t ↦ 2 * (y 0) ^ 2 * t / ((y 0) ^ 2 + t ^ 2) := by
  ext t
  simp [counterexampleFn, hy]

/-- Every coordinate slice of `counterexampleFn` is everywhere differentiable, so both
classical partial derivatives $D_0 f$ and $D_1 f$ exist at every point of $\mathbb{R}^2$. -/
theorem counterexampleFn_everywhere_partial (y : Fin 2 → ℝ) (j : Fin 2) :
    DifferentiableAt ℝ (fun t : ℝ ↦ counterexampleFn (Function.update y j t)) (y j) := by
  fin_cases j
  · change DifferentiableAt ℝ (fun t : ℝ ↦ counterexampleFn (Function.update y 0 t)) (y 0)
    by_cases hy : y 1 = 0
    · rw [counterexampleFn_slice_zero_fst y hy]
      exact differentiableAt_const 0
    · rw [counterexampleFn_slice_nonzero_fst y hy]
      have hnum : DifferentiableAt ℝ (fun t : ℝ ↦ 2 * t ^ 2 * y 1) (y 0) :=
        ((differentiableAt_const 2).mul (differentiableAt_id.pow 2)).mul_const (y 1)
      have hden : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ 2 + (y 1) ^ 2) (y 0) :=
        (differentiableAt_id.pow 2).add_const _
      have hne : (y 0) ^ 2 + (y 1) ^ 2 ≠ 0 := by positivity
      exact hnum.div hden hne
  · change DifferentiableAt ℝ (fun t : ℝ ↦ counterexampleFn (Function.update y 1 t)) (y 1)
    by_cases hy : y 0 = 0
    · rw [counterexampleFn_slice_zero_snd y hy]
      exact differentiableAt_const 0
    · rw [counterexampleFn_slice_nonzero_snd y hy]
      have hnum : DifferentiableAt ℝ (fun t : ℝ ↦ 2 * (y 0) ^ 2 * t) (y 1) :=
        differentiableAt_id.const_mul _
      have hden : DifferentiableAt ℝ (fun t : ℝ ↦ (y 0) ^ 2 + t ^ 2) (y 1) :=
        (differentiableAt_id.pow 2).const_add _
      have hne : (y 0) ^ 2 + (y 1) ^ 2 ≠ 0 := by positivity
      exact hnum.div hden hne

@[simp]
lemma partialCoord_counterexampleFn_zero (j : Fin 2) :
    partialCoord counterexampleFn j ![0, 0] = 0 := by
  fin_cases j
  · change partialCoord counterexampleFn 0 ![0, 0] = 0
    rw [partialCoord_def, counterexampleFn_slice_zero_fst _ rfl]
    simp
  · change partialCoord counterexampleFn 1 ![0, 0] = 0
    rw [partialCoord_def, counterexampleFn_slice_zero_snd _ rfl]
    simp

/-- Counterexample showing that the multivariable chain rule for terms fails without Fréchet
differentiability of $f$: even when $T_1, T_2, \overline{f}(T_1, T_2)$ are all everywhere totally
differentiable and $f$ has both classical partial derivatives everywhere on $\mathbb{R}^2$, the
chain-rule identity fails at $(0, 0)$ for `counterexampleFn`. -/
theorem technicallemma_counterexample :
    let x0 : Term := .var (.precalc 0)
    let Ts : Fin 2 → Term := ![x0, x0]
    let T : Term := Term.app 2 Nat.zero_lt_two counterexampleFn Ts
    let vs : List Var := [.precalc 0, .precalc 1]
    vs.Nodup ∧ (∀ j : Fin 2, ∀ v ∈ (Ts j).fv, v ∈ vs) ∧
      (∀ j : Fin 2, (Ts j).EverywhereTotalDiff) ∧ T.EverywhereTotalDiff ∧
      (∀ y : Fin 2 → ℝ, ∀ j : Fin 2,
        DifferentiableAt ℝ (fun t ↦ counterexampleFn (Function.update y j t)) (y j)) ∧
      ¬ (T.partialDeriv vs[0] ≡ₜ
        Term.sum 2 fun j ↦
          Term.mul (Term.app 2 Nat.zero_lt_two (partialCoord counterexampleFn j) Ts)
            ((Ts j).partialDeriv vs[0])) := by
  intro x0 Ts T vs
  have hnd : vs.Nodup := by
    have hne : Var.precalc 0 ≠ Var.precalc 1 := by simp
    simp [vs, hne]
  have hsub : ∀ j : Fin 2, ∀ v ∈ (Ts j).fv, v ∈ vs := by
    intro j v hv
    fin_cases j <;> simp_all [Ts, x0, vs]
  have hTs : ∀ j : Fin 2, (Ts j).EverywhereTotalDiff := by
    intro j
    fin_cases j <;> exact everywhereTotalDiff_var _
  have hTeq : T ≡ₜ x0 := by
    intro s
    have harg : (fun i : Fin 2 ↦ (Ts i).eval s) = ![s (.precalc 0), s (.precalc 0)] := by
      ext i
      fin_cases i <;> simp [Ts, x0]
    simp only [T, eval_app, harg, x0, eval_var]
    exact counterexampleFn_diag (s (.precalc 0))
  have hT_etd : T.EverywhereTotalDiff :=
    (everywhereTotalDiff_congr hTeq).mpr (everywhereTotalDiff_var (.precalc 0))
  refine ⟨hnd, hsub, hTs, hT_etd, counterexampleFn_everywhere_partial, ?_⟩
  intro heq
  have h0 := heq (fun _ ↦ 0)
  have hLHS : (T.partialDeriv vs[0]).eval (fun _ ↦ 0) = 1 := by
    rw [SemanticEquiv.partialDeriv_congr hTeq vs[0] (fun _ ↦ 0)]
    change (x0.partialDeriv (.precalc 0)).eval (fun _ ↦ 0) = 1
    rw [partialDeriv_var_self (.precalc 0) (fun _ ↦ 0), eval_const]
  have hRHS : (Term.sum 2 fun j ↦
      Term.mul (Term.app 2 Nat.zero_lt_two (partialCoord counterexampleFn j) Ts)
        ((Ts j).partialDeriv vs[0])).eval (fun _ ↦ 0) = 0 := by
    simp only [eval_sum, eval_mul, eval_app, Fin.sum_univ_two]
    have harg : (fun i : Fin 2 ↦ (Ts i).eval (fun _ ↦ 0)) = ![0, 0] := by
      ext i
      fin_cases i <;> simp [Ts, x0]
    rw [harg, partialCoord_counterexampleFn_zero 0, partialCoord_counterexampleFn_zero 1]
    ring
  rw [hLHS, hRHS] at h0
  exact one_ne_zero h0

/-- Counterexample showing that the abstract chain rule fails under `StronglyDiffLiteral` (subterm
everywhere-total-differentiability without Fréchet differentiability): taking
$T = \overline{f}(x_0, x_1)$ with `counterexampleFn`, $v = x_1$, and $U = x_0$, every subterm of
$T$ and $\mathbf{d}^k U$ is everywhere totally differentiable, yet
$\mathbf{d}(T[x_1|x_0]) \not\equiv (\mathbf{d}T)[x_1|x_0]$. -/
theorem coolcorollary_counterexample :
    let x0 : Term := .var (.precalc 0)
    let x1 : Term := .var (.precalc 1)
    let T : Term := Term.app 2 Nat.zero_lt_two counterexampleFn ![x0, x1]
    (.precalc 1 : Var).isPrecalc ∧
      (∀ k : ℕ, (x0.iteratedTotalDiff k).StronglyDiffLiteral) ∧
      T.StronglyDiffLiteral ∧
      ¬ ((T.diffSubst (.precalc 1) x0).totalDiff ≡ₜ T.totalDiff.diffSubst (.precalc 1) x0) := by
  intro x0 x1 T
  have hU_lit : ∀ k : ℕ, (x0.iteratedTotalDiff k).StronglyDiffLiteral :=
    fun k ↦ ((isSmoothTerm_var (.precalc 0)).iteratedTotalDiff k).2.stronglyDiffLiteral
  have hT_etd : T.EverywhereTotalDiff := by
    intro w s
    by_cases hw0 : w = .precalc 0
    · subst hw0
      have harg : (fun x : ℝ ↦ T.eval (Function.update s (.precalc 0) x)) =
          fun x ↦ counterexampleFn (Function.update ![s (.precalc 0), s (.precalc 1)] 0 x) := by
        ext x
        have h10 : Var.precalc 1 ≠ Var.precalc 0 := by simp
        have heq : (fun i : Fin 2 ↦ (![x0, x1] i).eval (Function.update s (.precalc 0) x)) =
            Function.update ![s (.precalc 0), s (.precalc 1)] 0 x := by
          ext i
          fin_cases i <;> simp [x0, x1, h10]
        simp only [T, eval_app, heq]
      rw [harg]
      exact counterexampleFn_everywhere_partial ![s (.precalc 0), s (.precalc 1)] 0
    · by_cases hw1 : w = .precalc 1
      · subst hw1
        have harg : (fun x : ℝ ↦ T.eval (Function.update s (.precalc 1) x)) =
            fun x ↦ counterexampleFn (Function.update ![s (.precalc 0), s (.precalc 1)] 1 x) := by
          ext x
          have h01 : Var.precalc 0 ≠ Var.precalc 1 := by simp
          have heq : (fun i : Fin 2 ↦ (![x0, x1] i).eval (Function.update s (.precalc 1) x)) =
              Function.update ![s (.precalc 0), s (.precalc 1)] 1 x := by
            ext i
            fin_cases i <;> simp [x0, x1, h01]
          simp only [T, eval_app, heq]
        rw [harg]
        exact counterexampleFn_everywhere_partial ![s (.precalc 0), s (.precalc 1)] 1
      · refine everywhereDiffWrt_of_not_mem_fv ?_ s
        intro hmem
        simp only [T, fv_app, Finset.mem_biUnion, Finset.mem_univ, true_and] at hmem
        obtain ⟨i, hi⟩ := hmem
        fin_cases i
        · exact hw0 (by simpa [x0] using hi)
        · exact hw1 (by simpa [x1] using hi)
  have hT_lit : T.StronglyDiffLiteral := by
    intro U hU
    dsimp only [T] at hU
    rw [mem_subterms_app_iff] at hU
    rcases hU with rfl | ⟨i, hi⟩
    · exact hT_etd
    · fin_cases i
      · change U ∈ x0.subterms at hi
        rw [subterms_var, List.mem_singleton] at hi
        rw [hi]
        exact everywhereTotalDiff_var _
      · change U ∈ x1.subterms at hi
        rw [subterms_var, List.mem_singleton] at hi
        rw [hi]
        exact everywhereTotalDiff_var _
  refine ⟨Var.isPrecalc_precalc 1, hU_lit, hT_lit, ?_⟩
  intro heq
  let s : Assignment := fun w ↦ if w = .diff (.precalc 0) then 1 else 0
  have h0 := heq s
  have hsub_eq : T.diffSubst (.precalc 1) x0 ≡ₜ x0 := by
    intro t
    have hmap0 : diffSubstMap (.precalc 1) x0 (.precalc 0) = x0 :=
      diffSubstMap_of_ne x0 fun k hk ↦
        Nat.zero_ne_one (Var.dPow_precalc_inj (n := 0) (m := k) (i := 0) (j := 1) hk).2
    have harg : (fun i : Fin 2 ↦ ((![x0, x1] i).diffSubst (.precalc 1) x0).eval t) =
        ![t (.precalc 0), t (.precalc 0)] := by
      ext i
      fin_cases i
      · simp [x0, hmap0]
      · dsimp
        simp [x1, Var.isPrecalc_precalc 1, x0]
    simp only [T, diffSubst_app, eval_app, harg, x0, eval_var]
    exact counterexampleFn_diag (t (.precalc 0))
  have hLHS : ((T.diffSubst (.precalc 1) x0).totalDiff).eval s = 1 := by
    rw [SemanticEquiv.totalDiff_congr hsub_eq s, totalDiff_var (.precalc 0) s]
    simp [s]
  have hRHS : (T.totalDiff.diffSubst (.precalc 1) x0).eval s = 0 := by
    rw [diffSubst_def, eval_subst, eval_totalDiff]
    let t := substAssignment (diffSubstMap (.precalc 1) x0) s
    have ht0 : t (.precalc 0) = 0 := by
      have hmap0 : diffSubstMap (.precalc 1) x0 (.precalc 0) = x0 :=
        diffSubstMap_of_ne x0 fun k hk ↦
          Nat.zero_ne_one (Var.dPow_precalc_inj (n := 0) (m := k) (i := 0) (j := 1) hk).2
      simp [t, hmap0, x0, s]
    have ht1 : t (.precalc 1) = 0 := by
      simp [t, x0, s]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hfv : T.fv = {.precalc 0, .precalc 1} := by
      ext w
      simp [T, x0, x1]
    rw [hfv, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · have hslice : (fun x : ℝ ↦ T.eval (Function.update t (.precalc 0) x)) =
          fun _ ↦ 0 := by
        ext x
        have harg : (fun i : Fin 2 ↦ (![x0, x1] i).eval (Function.update t (.precalc 0) x)) =
            ![x, 0] := by
          ext i
          fin_cases i
          · simp [x0]
          · dsimp
            simp [x1, ht1]
        simp only [T, eval_app, harg, counterexampleFn_axis_fst]
      have hpd : (T.partialDeriv (.precalc 0)).eval t = 0 := by
        rw [eval_partialDeriv, partialDerivVal_def, hslice]
        simp
      change (T.partialDeriv (.precalc 0)).eval t * t (Var.precalc 0).diff = 0
      rw [hpd, zero_mul]
    · have hslice : (fun x : ℝ ↦ T.eval (Function.update t (.precalc 1) x)) =
          fun _ ↦ 0 := by
        ext x
        have harg : (fun i : Fin 2 ↦ (![x0, x1] i).eval (Function.update t (.precalc 1) x)) =
            ![0, x] := by
          ext i
          fin_cases i
          · dsimp
            simp [x0, ht0]
          · simp [x1]
        simp only [T, eval_app, harg, counterexampleFn_axis_snd]
      have hpd : (T.partialDeriv (.precalc 1)).eval t = 0 := by
        rw [eval_partialDeriv, partialDerivVal_def, hslice]
        simp
      change (T.partialDeriv (.precalc 1)).eval t * t (Var.precalc 1).diff = 0
      rw [hpd, zero_mul]
  rw [hLHS, hRHS] at h0
  exact one_ne_zero h0

/-- Counterexample showing that the general abstract chain rule fails under `StronglyDiffLiteral`
without Fréchet differentiability of subterm operators. -/
theorem mainthm_counterexample :
    ∃ (φ₀ : Var → Term) (T : Term),
      (∀ v : Var, (φ₀ v).StronglyDiffLiteral) ∧ RespectsDiff φ₀ ∧ T.StronglyDiffLiteral ∧
      ¬ ((T.subst φ₀).totalDiff ≡ₜ T.totalDiff.subst φ₀) := by
  obtain ⟨hv, hU_lit, hT_lit, hne⟩ := coolcorollary_counterexample
  refine ⟨diffSubstMap (.precalc 1) (.var (.precalc 0)), _, ?_,
    respectsDiff_diffSubstMap hv _, hT_lit, ?_⟩
  · intro w
    by_cases hw : ∃ k : ℕ, w = Var.dPow k (.precalc 1)
    · obtain ⟨k, rfl⟩ := hw
      rw [diffSubstMap_dPow hv _ k]
      exact hU_lit k
    · rw [diffSubstMap_of_ne _ (fun k hk ↦ hw ⟨k, hk⟩)]
      exact (stronglyDiff_var w).stronglyDiffLiteral
  · simpa only [diffSubst_def] using hne

/-- Counterexample showing that $\mathrm{FV}(T_j)$ need not be contained in
$\bigcup_k \mathrm{FV}(\phi(T_k))$: when $T_1 = x_0$ and $\phi_0(v) = \overline{0}$,
$\mathrm{FV}(\phi(T_1)) = \emptyset$, whereas $\mathbf{d}T_1 \not\equiv \overline{0}$. -/
theorem mainthm_proof_fv_counterexample :
    let φ₀ : Var → Term := fun _ ↦ .const 0
    let T₁ : Term := .var (.precalc 0)
    (∀ v, (φ₀ v).StronglyDiff) ∧ RespectsDiff φ₀ ∧ T₁.StronglyDiff ∧
      (T₁.subst φ₀).fv = ∅ ∧ ¬ (T₁.totalDiff ≡ₜ .const 0) := by
  intro φ₀ T₁
  refine ⟨fun _ ↦ stronglyDiff_const 0, fun v ↦ ?_, stronglyDiff_var _, by simp [T₁, φ₀], ?_⟩
  · simp [φ₀, totalDiff_const, SemanticEquiv.refl]
  · intro heq
    have h0 := heq (fun w ↦ if w = .diff (.precalc 0) then 1 else 0)
    rw [totalDiff_var (.precalc 0) _] at h0
    simp at h0

/-- Counterexample comparing $g^{(|B|)}(x)\,d^{|B|}x$ against $g^{(|B|)}(x)\,(dx)^{|B|}$ for
$|B| = 2$ and $g(x) = x^2$: $\mathbf{d}^2(g(x)) - g''(x)\,d^2 x$ has $(dx)^2$-coefficient
$2 \ne 0$, whereas $\mathbf{d}^2(g(x)) - g''(x)\,(dx)^2$ vanishes when higher-order differentials
$d^j x$ ($j \ge 2$) vanish. -/
theorem faa_remainder_typo_counterexample :
    let x0 : Var := .precalc 0
    let g : ℝ → ℝ := fun x ↦ x ^ 2
    let lhs : Term := (app1 g (.var x0)).iteratedTotalDiff 2
    let literalMain : Term := mul (app1 (iteratedDeriv 2 g) (.var x0)) (.var (Var.dPow 2 x0))
    let repairedMain : Term :=
      mul (app1 (iteratedDeriv 2 g) (.var x0)) (mul (.var x0.diff) (.var x0.diff))
    let s : Assignment := fun w ↦ if w = x0.diff then 1 else 0
    lhs.eval s - literalMain.eval s = 2 ∧ lhs.eval s - repairedMain.eval s = 0 := by
  intro x0 g lhs literalMain repairedMain s
  have hg1 : ∀ s' : Assignment, DifferentiableAt ℝ g ((Term.var x0).eval s') :=
    fun _ ↦ differentiableAt_id.pow 2
  have hg_deriv : deriv g = fun x : ℝ ↦ 2 * x := by
    ext x
    have hd : HasDerivAt g (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    exact hd.deriv
  have hg_deriv2 : iteratedDeriv 2 g = fun _ : ℝ ↦ 2 := by
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one, hg_deriv]
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id' x).const_mul 2
    exact hd.deriv
  have h1 : (app1 g (.var x0)).totalDiff ≡ₜ
      mul (app1 (fun x : ℝ ↦ 2 * x) (.var x0)) (.var x0.diff) := by
    have ha := totalDiff_app1 hg1 (everywhereTotalDiff_var x0)
    rw [hg_deriv] at ha
    exact ha.trans (SemanticEquiv.mul_congr (.refl _) (totalDiff_var x0))
  have h2 : lhs ≡ₜ add (mul (mul (.const 2) (.var x0.diff)) (.var x0.diff))
      (mul (app1 (fun x : ℝ ↦ 2 * x) (.var x0)) (.var x0.diff.diff)) := by
    have hc := SemanticEquiv.totalDiff_congr h1
    have het1 : (app1 (fun x : ℝ ↦ 2 * x) (.var x0)).EverywhereTotalDiff :=
      ((isSmoothTerm_app1 ((contDiff_const).mul contDiff_id)
        (isSmoothTerm_var x0)).stronglyDiff).everywhereTotalDiff
    have hm := totalDiff_mul het1 (everywhereTotalDiff_var x0.diff)
    have hf2 : ∀ s' : Assignment, DifferentiableAt ℝ (fun x : ℝ ↦ 2 * x) ((Term.var x0).eval s') :=
      fun _ ↦ differentiableAt_id.const_mul 2
    have ha2 := totalDiff_app1 hf2 (everywhereTotalDiff_var x0)
    have hd2 : deriv (fun x : ℝ ↦ 2 * x) = fun _ ↦ 2 := by
      ext x
      simp
    rw [hd2] at ha2
    have hstep1 :
        (app1 (fun x : ℝ ↦ 2 * x) (.var x0)).totalDiff ≡ₜ mul (.const 2) (.var x0.diff) := by
      intro t
      rw [ha2 t, eval_mul, totalDiff_var x0 t]
      simp
    dsimp only [lhs]
    rw [iteratedTotalDiff_succ, iteratedTotalDiff_one]
    refine hc.trans (hm.trans (SemanticEquiv.add_congr ?_ ?_))
    · exact SemanticEquiv.mul_congr hstep1 (.refl _)
    · exact SemanticEquiv.mul_congr (.refl _) (totalDiff_var x0.diff)
  have hlhs_s : lhs.eval s = 2 := by
    rw [h2 s]
    simp [s, x0]
  have hlit_s : literalMain.eval s = 0 := by
    simp [literalMain, s]
  have hrep_s : repairedMain.eval s = 2 := by
    simp [repairedMain, hg_deriv2, s]
  constructor <;> linarith

end Term

end Papers.arxiv_2211_04578
