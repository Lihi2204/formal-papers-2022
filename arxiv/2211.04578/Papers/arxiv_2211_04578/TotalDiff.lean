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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2211_04578.Derivatives

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.Ring

/-!
# Total Differentials and the Multivariable Chain Rule for Terms

This module formalizes total differentials, iterated total differentials, and the multivariable
chain rule for terms from Subsection 5.1 of Samuel Allen Alexander, *Formal differential variables
and an abstract chain rule* (`arXiv:2211.04578`, `faa.tex:721-882`).

## Main declarations

- `Papers.arxiv_2211_04578.Term.EverywhereTotalDiff`,
  `Papers.arxiv_2211_04578.Term.totalDiff`,
  `Papers.arxiv_2211_04578.Term.iteratedTotalDiff`,
  `Papers.arxiv_2211_04578.Term.IteratedTotalDiffDefined`,
  `Papers.arxiv_2211_04578.Term.totalDiff_equiv_sum_of_fv_subset`: total differentials
  $\mathbf{d}T$, iterated differentials $\mathbf{d}^n T$, congruence/algebra laws, and
  expansion over any variable list containing $\mathrm{FV}(T)$.
- `Papers.arxiv_2211_04578.Term.partialCoord`,
  `Papers.arxiv_2211_04578.Term.partialDeriv_app_equiv_wrt`,
  `Papers.arxiv_2211_04578.Term.partialDeriv_app_equiv`: repaired multivariable chain rule for
  terms (`\label{technicallemma}`, requiring Fréchet differentiability of $f$ at evaluation points
  $(T_1^s, \dots, T_n^s)$).
-/

public section

namespace Papers.arxiv_2211_04578

namespace Term

/-- A term $T$ is everywhere totally differentiable if it is everywhere-differentiable with
respect to every variable. -/
@[expose] def EverywhereTotalDiff (T : Term) : Prop :=
  ∀ w : Var, T.EverywhereDiffWrt w

lemma everywhereTotalDiff_def (T : Term) :
    T.EverywhereTotalDiff ↔ ∀ w : Var, T.EverywhereDiffWrt w :=
  Iff.rfl

/-- Semantic equivalence preserves `EverywhereTotalDiff`. -/
theorem everywhereTotalDiff_congr {T U : Term} (h : T ≡ₜ U) :
    T.EverywhereTotalDiff ↔ U.EverywhereTotalDiff :=
  forall_congr' fun w ↦ everywhereDiffWrt_congr h w

/-- Every variable is everywhere totally differentiable. -/
theorem everywhereTotalDiff_var (v : Var) : (var v).EverywhereTotalDiff :=
  fun w ↦ everywhereDiffWrt_var v w

/-- Every constant symbol is everywhere totally differentiable. -/
theorem everywhereTotalDiff_const (r : ℝ) : (const r).EverywhereTotalDiff :=
  fun w ↦ everywhereDiffWrt_const r w

private lemma sum_fin_getElem {α : Type*} (L : List α) (g : α → ℝ) :
    (∑ i : Fin L.length, g L[i]) = (L.map g).sum := by
  rw [← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by simp) fun i h₁ h₂ ↦ by simp

/-- Total differential $\mathbf{d}T = \sum_{i=1}^n \frac{\partial T}{\partial v_i} dv_i$ where
$(v_1, \dots, v_n) = \mathrm{OFV}(T)$ (and $\overline{0}$ when $\mathrm{FV}(T) = \emptyset$). -/
noncomputable def totalDiff (T : Term) : Term :=
  Term.sum T.ofv.length fun i ↦ Term.mul (T.partialDeriv T.ofv[i]) (.var T.ofv[i].diff)

lemma totalDiff_def (T : Term) :
    T.totalDiff =
      Term.sum T.ofv.length fun i ↦ Term.mul (T.partialDeriv T.ofv[i]) (.var T.ofv[i].diff) := by
  rw [totalDiff]

lemma totalDiff_of_fv_empty {T : Term} (h : T.fv = ∅) : T.totalDiff = .const 0 := by
  simp [totalDiff, (ofv_eq_nil_iff T).mpr h, sum_def]

/-- Evaluation of $\mathbf{d}T$ as a sum over `T.fv`. -/
@[simp]
theorem eval_totalDiff (T : Term) (s : Assignment) :
    T.totalDiff.eval s = ∑ v ∈ T.fv, (T.partialDeriv v).eval s * s v.diff := by
  simp only [totalDiff, eval_sum, eval_mul, eval_var]
  rw [sum_fin_getElem T.ofv (fun v ↦ (T.partialDeriv v).eval s * s v.diff)]
  rw [← List.sum_toFinset _ (ofv_nodup T), ofv_def, Finset.sort_toFinset]

/-- Total differentiation preserves semantic equivalence. -/
theorem SemanticEquiv.totalDiff_congr {T U : Term} (h : T ≡ₜ U) :
    T.totalDiff ≡ₜ U.totalDiff := by
  intro s
  let S : Finset Var := T.fv ∪ U.fv
  have hT : ∑ v ∈ T.fv, (T.partialDeriv v).eval s * s v.diff =
      ∑ v ∈ S, (T.partialDeriv v).eval s * s v.diff := by
    refine Finset.sum_subset Finset.subset_union_left fun v _ hvT ↦ ?_
    simp [partialDeriv_eq_zero_of_not_mem_fv hvT s]
  have hU : ∑ v ∈ U.fv, (U.partialDeriv v).eval s * s v.diff =
      ∑ v ∈ S, (U.partialDeriv v).eval s * s v.diff := by
    refine Finset.sum_subset Finset.subset_union_right fun v _ hvU ↦ ?_
    simp [partialDeriv_eq_zero_of_not_mem_fv hvU s]
  simp only [eval_totalDiff, hT, hU]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [SemanticEquiv.partialDeriv_congr h v s]

/-- Free variables of $\mathbf{d}T$ are contained in
$\mathrm{FV}(T) \cup \{dv \mid v \in \mathrm{FV}(T)\}$. -/
theorem fv_totalDiff_subset (T : Term) {w : Var} (hw : w ∈ T.totalDiff.fv) :
    w ∈ T.fv ∨ ∃ v ∈ T.fv, w = v.diff := by
  rw [totalDiff_def] at hw
  obtain ⟨i, hi⟩ := fv_sum_subset hw
  rw [fv_mul, fv_var, Finset.mem_union, Finset.mem_singleton] at hi
  rcases hi with hpd | rfl
  · left
    exact fv_partialDeriv_subset T T.ofv[i] hpd
  · right
    exact ⟨T.ofv[i], (mem_ofv_iff T _).mp (List.getElem_mem i.isLt), rfl⟩

/-- Expansion of $\mathbf{d}T$ over any duplicate-free list `vs` containing `T.fv` (generalizing
the everywhere-total-differentiable case via Lean's totalized slice derivative, while matching
the exact partial derivatives on all variables). -/
theorem totalDiff_equiv_sum_of_fv_subset (T : Term)
    {vs : List Var} (hnd : vs.Nodup) (hsub : ∀ v ∈ T.fv, v ∈ vs) :
    T.totalDiff ≡ₜ
      Term.sum vs.length fun i ↦ Term.mul (T.partialDeriv vs[i]) (.var vs[i].diff) := by
  intro s
  simp only [eval_totalDiff, eval_sum, eval_mul, eval_var]
  rw [sum_fin_getElem vs (fun v ↦ (T.partialDeriv v).eval s * s v.diff)]
  rw [← List.sum_toFinset _ hnd]
  refine Finset.sum_subset (fun v hv ↦ List.mem_toFinset.mpr (hsub v hv)) fun v _ hvT ↦ ?_
  simp [partialDeriv_eq_zero_of_not_mem_fv hvT s]

/-- Total differential of a constant symbol is $\overline{0}$. -/
theorem totalDiff_const (r : ℝ) : (const r).totalDiff = .const 0 :=
  totalDiff_of_fv_empty (by simp)

/-- Total differential of a variable $v$ is semantically equivalent to $dv$. -/
theorem totalDiff_var (v : Var) : (var v).totalDiff ≡ₜ .var v.diff := by
  intro s
  rw [eval_totalDiff, fv_var, Finset.sum_singleton, partialDeriv_var_self v s, eval_const]
  simp

/-- Iterated total differential $\mathbf{d}^k T$, with $\mathbf{d}^0 T = T$ and
$\mathbf{d}^{k+1} T = \mathbf{d}(\mathbf{d}^k T)$. -/
noncomputable def iteratedTotalDiff : ℕ → Term → Term
  | 0, T => T
  | k + 1, T => (iteratedTotalDiff k T).totalDiff

@[simp]
lemma iteratedTotalDiff_zero (T : Term) : iteratedTotalDiff 0 T = T := by
  simp [iteratedTotalDiff]

lemma iteratedTotalDiff_one (T : Term) : iteratedTotalDiff 1 T = T.totalDiff := by
  simp [iteratedTotalDiff]

@[simp]
lemma iteratedTotalDiff_succ (k : ℕ) (T : Term) :
    iteratedTotalDiff (k + 1) T = (iteratedTotalDiff k T).totalDiff := by
  simp [iteratedTotalDiff]

/-- Iterated total differentiation preserves semantic equivalence. -/
theorem SemanticEquiv.iteratedTotalDiff_congr (k : ℕ) {T U : Term} (h : T ≡ₜ U) :
    T.iteratedTotalDiff k ≡ₜ U.iteratedTotalDiff k := by
  induction k with
  | zero => simpa using h
  | succ k ih => simpa using ih.totalDiff_congr

/-- Condition that $\mathbf{d}^k T$ is well-defined under the paper's domain restriction:
$\mathbf{d}^\ell T$ is everywhere totally differentiable for every $\ell < k$. -/
@[expose] def IteratedTotalDiffDefined (k : ℕ) (T : Term) : Prop :=
  ∀ l < k, (T.iteratedTotalDiff l).EverywhereTotalDiff

lemma iteratedTotalDiffDefined_def (k : ℕ) (T : Term) :
    T.IteratedTotalDiffDefined k ↔ ∀ l < k, (T.iteratedTotalDiff l).EverywhereTotalDiff :=
  Iff.rfl

/-- Coordinate partial derivative $D_j f$ of a function $f : \mathbb{R}^n \to \mathbb{R}$ with
respect to its $j$-th argument. -/
noncomputable def partialCoord {n : ℕ} (f : (Fin n → ℝ) → ℝ) (j : Fin n)
    (y : Fin n → ℝ) : ℝ :=
  deriv (fun t ↦ f (Function.update y j t)) (y j)

lemma partialCoord_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) (j : Fin n) (y : Fin n → ℝ) :
    partialCoord f j y = deriv (fun t ↦ f (Function.update y j t)) (y j) := by
  rw [partialCoord]

/-- When $f : \mathbb{R}^n \to \mathbb{R}$ is Fréchet differentiable at $y$ with derivative $L$,
$D_j f(y) = L(e_j)$. -/
theorem partialCoord_eq_fderiv {n : ℕ} {f : (Fin n → ℝ) → ℝ} {L : (Fin n → ℝ) →L[ℝ] ℝ}
    {y : Fin n → ℝ} (hf : HasFDerivAt f L y) (j : Fin n) :
    partialCoord f j y = L (Pi.single j 1) := by
  have hupd : HasDerivAt (fun t : ℝ ↦ Function.update y j t) (Pi.single j 1) (y j) := by
    rw [hasDerivAt_pi]
    intro k
    by_cases hkj : k = j
    · subst hkj
      simpa using hasDerivAt_id' (y k)
    · simpa [Function.update_of_ne hkj, Pi.single_eq_of_ne hkj] using hasDerivAt_const (y j) (y k)
  have hf' : HasFDerivAt f L (Function.update y j (y j)) := by
    simpa [Function.update_eq_self] using hf
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (Function.update y j t)) (L (Pi.single j 1)) (y j) :=
    hf'.comp_hasDerivAt (y j) hupd
  rw [partialCoord_def]
  exact hcomp.deriv

/-- Multivariable chain rule for terms with respect to any variable $w$: if $f$ is Fréchet
differentiable at $(T_1^s, \dots, T_n^s)$ for every assignment $s$ and each $T_j$ is
everywhere-differentiable with respect to $w$, then $\overline{f}(\vec{T})$ is
everywhere-differentiable with respect to $w$ and
$\frac{\partial \overline{f}(\vec{T})}{\partial w} \equiv
\sum_{j=1}^n \overline{D_j f}(\vec{T}) \frac{\partial T_j}{\partial w}$. -/
theorem partialDeriv_app_equiv_wrt {n : ℕ} (hn : 0 < n) (f : (Fin n → ℝ) → ℝ)
    (Ts : Fin n → Term) (w : Var)
    (hTs : ∀ j : Fin n, (Ts j).EverywhereDiffWrt w)
    (hf : ∀ s : Assignment, DifferentiableAt ℝ f (fun j ↦ (Ts j).eval s)) :
    (Term.app n hn f Ts).EverywhereDiffWrt w ∧
      (Term.app n hn f Ts).partialDeriv w ≡ₜ
        Term.sum n fun j ↦
          Term.mul (Term.app n hn (partialCoord f j) Ts) ((Ts j).partialDeriv w) := by
  have hev : ∀ s : Assignment,
      HasDerivAt (fun x ↦ (Term.app n hn f Ts).eval (Function.update s w x))
        (∑ j : Fin n,
          partialCoord f j (fun k ↦ (Ts k).eval s) * ((Ts j).partialDeriv w).eval s)
        (s w) := by
    intro s
    obtain ⟨L, hL⟩ := hf s
    have hG : HasDerivAt (fun x j ↦ (Ts j).eval (Function.update s w x))
        (fun j ↦ ((Ts j).partialDeriv w).eval s) (s w) := by
      rw [hasDerivAt_pi]
      intro j
      rw [eval_partialDeriv, partialDerivVal_def]
      exact (hTs j s).hasDerivAt
    have hL' : HasFDerivAt f L (fun j ↦ (Ts j).eval (Function.update s w (s w))) := by
      simpa [Function.update_eq_self] using hL
    have hcomp : HasDerivAt (fun x ↦ f (fun j ↦ (Ts j).eval (Function.update s w x)))
        (L (fun j ↦ ((Ts j).partialDeriv w).eval s)) (s w) :=
      hL'.comp_hasDerivAt (s w) hG
    have hsum : (fun j : Fin n ↦ ((Ts j).partialDeriv w).eval s) =
        ∑ j : Fin n, ((Ts j).partialDeriv w).eval s • Pi.single j (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    have hLsum : L (fun j ↦ ((Ts j).partialDeriv w).eval s) =
        ∑ j : Fin n, partialCoord f j (fun k ↦ (Ts k).eval s) * ((Ts j).partialDeriv w).eval s := by
      conv_lhs => rw [hsum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, partialCoord_eq_fderiv hL j, _root_.mul_comm]
    rw [hLsum] at hcomp
    simpa only [eval_app] using hcomp
  refine ⟨fun s ↦ (hev s).differentiableAt, fun s ↦ ?_⟩
  rw [eval_partialDeriv, partialDerivVal_def, (hev s).deriv]
  simp [eval_sum, eval_mul, eval_app]

/-- Fréchet differentiability of $f$ at evaluation tuples plus `EverywhereTotalDiff` of the
argument terms implies `EverywhereTotalDiff` of $\overline{f}(\vec{T})$. -/
theorem everywhereTotalDiff_app {n : ℕ} (hn : 0 < n) (f : (Fin n → ℝ) → ℝ)
    (Ts : Fin n → Term) (hTs : ∀ j : Fin n, (Ts j).EverywhereTotalDiff)
    (hf : ∀ s : Assignment, DifferentiableAt ℝ f (fun j ↦ (Ts j).eval s)) :
    (Term.app n hn f Ts).EverywhereTotalDiff :=
  fun w ↦ (partialDeriv_app_equiv_wrt hn f Ts w (fun j ↦ hTs j w) hf).1

/-- Repaired multivariable chain rule for terms indexed by a variable list `vs`:
if $f$ is Fréchet differentiable at $(T_1^s, \dots, T_n^s)$ for every assignment $s$ and each $T_j$
is everywhere totally differentiable, then for every index $i$ in `vs`,
$\frac{\partial \overline{f}(\vec{T})}{\partial v_i} \equiv
\sum_{j=1}^n \overline{D_j f}(\vec{T}) \frac{\partial T_j}{\partial v_i}$. -/
theorem partialDeriv_app_equiv {n : ℕ} (hn : 0 < n) (f : (Fin n → ℝ) → ℝ)
    (Ts : Fin n → Term) (vs : List Var)
    (hTs : ∀ j : Fin n, (Ts j).EverywhereTotalDiff)
    (hf : ∀ s : Assignment, DifferentiableAt ℝ f (fun j ↦ (Ts j).eval s))
    (i : Fin vs.length) :
    (Term.app n hn f Ts).partialDeriv vs[i] ≡ₜ
      Term.sum n fun j ↦
        Term.mul (Term.app n hn (partialCoord f j) Ts) ((Ts j).partialDeriv vs[i]) :=
  (partialDeriv_app_equiv_wrt hn f Ts vs[i] (fun j ↦ hTs j vs[i]) hf).2

/-- Everywhere-total-differentiability is closed under term addition. -/
theorem everywhereTotalDiff_add {T₁ T₂ : Term}
    (h₁ : T₁.EverywhereTotalDiff) (h₂ : T₂.EverywhereTotalDiff) :
    (add T₁ T₂).EverywhereTotalDiff := by
  intro w s
  simpa only [eval_add] using (h₁ w s).fun_add (h₂ w s)

/-- Everywhere-total-differentiability is closed under term multiplication. -/
theorem everywhereTotalDiff_mul {T₁ T₂ : Term}
    (h₁ : T₁.EverywhereTotalDiff) (h₂ : T₂.EverywhereTotalDiff) :
    (mul T₁ T₂).EverywhereTotalDiff := by
  intro w s
  simpa only [eval_mul] using (h₁ w s).fun_mul (h₂ w s)

/-- Total differential of a sum is semantically equivalent to the sum of total differentials. -/
theorem totalDiff_add {T₁ T₂ : Term}
    (h₁ : T₁.EverywhereTotalDiff) (h₂ : T₂.EverywhereTotalDiff) :
    (add T₁ T₂).totalDiff ≡ₜ add T₁.totalDiff T₂.totalDiff := by
  intro s
  let S : Finset Var := T₁.fv ∪ T₂.fv
  have hS12 : (add T₁ T₂).fv = S := fv_add T₁ T₂
  have hsum1 : ∑ v ∈ T₁.fv, (T₁.partialDeriv v).eval s * s v.diff =
      ∑ v ∈ S, (T₁.partialDeriv v).eval s * s v.diff := by
    refine Finset.sum_subset Finset.subset_union_left fun v _ hv ↦ ?_
    simp [partialDeriv_eq_zero_of_not_mem_fv hv s]
  have hsum2 : ∑ v ∈ T₂.fv, (T₂.partialDeriv v).eval s * s v.diff =
      ∑ v ∈ S, (T₂.partialDeriv v).eval s * s v.diff := by
    refine Finset.sum_subset Finset.subset_union_right fun v _ hv ↦ ?_
    simp [partialDeriv_eq_zero_of_not_mem_fv hv s]
  simp only [eval_add, eval_totalDiff, hS12, hsum1, hsum2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [partialDeriv_add (h₁ v) (h₂ v) s, eval_add, _root_.add_mul]

/-- Leibniz product rule for total differentials:
$\mathbf{d}(T_1 T_2) \equiv (\mathbf{d}T_1) T_2 + T_1 (\mathbf{d}T_2)$. -/
theorem totalDiff_mul {T₁ T₂ : Term}
    (h₁ : T₁.EverywhereTotalDiff) (h₂ : T₂.EverywhereTotalDiff) :
    (mul T₁ T₂).totalDiff ≡ₜ add (mul T₁.totalDiff T₂) (mul T₁ T₂.totalDiff) := by
  intro s
  let S : Finset Var := T₁.fv ∪ T₂.fv
  have hS12 : (mul T₁ T₂).fv = S := fv_mul T₁ T₂
  have hsum1 : ∑ v ∈ T₁.fv, (T₁.partialDeriv v).eval s * s v.diff =
      ∑ v ∈ S, (T₁.partialDeriv v).eval s * s v.diff := by
    refine Finset.sum_subset Finset.subset_union_left fun v _ hv ↦ ?_
    simp [partialDeriv_eq_zero_of_not_mem_fv hv s]
  have hsum2 : ∑ v ∈ T₂.fv, (T₂.partialDeriv v).eval s * s v.diff =
      ∑ v ∈ S, (T₂.partialDeriv v).eval s * s v.diff := by
    refine Finset.sum_subset Finset.subset_union_right fun v _ hv ↦ ?_
    simp [partialDeriv_eq_zero_of_not_mem_fv hv s]
  simp only [eval_add, eval_mul, eval_totalDiff, hS12, hsum1, hsum2,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [partialDeriv_mul (h₁ v) (h₂ v) s, eval_add, eval_mul, eval_mul]
  ring

/-- Everywhere-total-differentiability is closed under finite list sums. -/
theorem everywhereTotalDiff_sumList {L : List Term}
    (hL : ∀ T ∈ L, T.EverywhereTotalDiff) : (sumList L).EverywhereTotalDiff := by
  induction L with
  | nil => simpa only [sumList_nil] using everywhereTotalDiff_const 0
  | cons t ts ih =>
    cases ts with
    | nil => simpa only [sumList_singleton] using hL t (by simp)
    | cons u us =>
      rw [sumList_cons_cons]
      exact everywhereTotalDiff_add (hL t (by simp))
        (ih fun s hs ↦ hL s (by simp [hs]))

/-- Total differential of a finite list sum is semantically equivalent to the list sum of
total differentials. -/
theorem totalDiff_sumList {L : List Term} (hL : ∀ T ∈ L, T.EverywhereTotalDiff) :
    (sumList L).totalDiff ≡ₜ sumList (L.map totalDiff) := by
  induction L with
  | nil => rw [sumList_nil, List.map_nil, sumList_nil, totalDiff_const]
  | cons t ts ih =>
    cases ts with
    | nil => rw [List.map_singleton, sumList_singleton, sumList_singleton]
    | cons u us =>
      have ht : t.EverywhereTotalDiff := hL t (by simp)
      have hts : (sumList (u :: us)).EverywhereTotalDiff :=
        everywhereTotalDiff_sumList fun s hs ↦ hL s (by simp [hs])
      have ih' := ih fun s hs ↦ hL s (by simp [hs])
      rw [sumList_cons_cons, List.map_cons, List.map_cons, sumList_cons_cons]
      exact (totalDiff_add ht hts).trans (SemanticEquiv.add_congr (.refl _) ih')

/-- Total differential of a finite indexed sum. -/
theorem totalDiff_sum {m : ℕ} {Ts : Fin m → Term}
    (hTs : ∀ i : Fin m, (Ts i).EverywhereTotalDiff) :
    (sum m Ts).totalDiff ≡ₜ sum m (fun i ↦ (Ts i).totalDiff) := by
  have hL : ∀ T ∈ List.ofFn Ts, T.EverywhereTotalDiff := by
    intro T hT
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hT
    exact hTs i
  rw [sum_def, sum_def]
  simpa [List.map_ofFn, Function.comp_def] using totalDiff_sumList hL

/-- Everywhere-total-differentiability is closed under finite list products. -/
theorem everywhereTotalDiff_prodList {L : List Term}
    (hL : ∀ T ∈ L, T.EverywhereTotalDiff) : (prodList L).EverywhereTotalDiff := by
  induction L with
  | nil => simpa only [prodList_nil] using everywhereTotalDiff_const 1
  | cons t ts ih =>
    cases ts with
    | nil => simpa only [prodList_singleton] using hL t (by simp)
    | cons u us =>
      rw [prodList_cons_cons]
      exact everywhereTotalDiff_mul (hL t (by simp))
        (ih fun s hs ↦ hL s (by simp [hs]))

/-- Chain rule for unary function applications: $\mathbf{d}(\overline{f}(T)) \equiv
\overline{f'}(T)\,\mathbf{d}T$. -/
theorem totalDiff_app1 {f : ℝ → ℝ} {T : Term}
    (hf : ∀ s : Assignment, DifferentiableAt ℝ f (T.eval s))
    (hT : T.EverywhereTotalDiff) :
    (app1 f T).totalDiff ≡ₜ mul (app1 (deriv f) T) T.totalDiff := by
  intro s
  have hfv : (app1 f T).fv = T.fv := fv_app1 f T
  simp only [eval_totalDiff, eval_mul, eval_app1, hfv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hdT : HasDerivAt (fun x ↦ T.eval (Function.update s v x))
      ((T.partialDeriv v).eval s) (s v) := by
    rw [eval_partialDeriv, partialDerivVal_def]
    exact (hT v s).hasDerivAt
  have hdf : HasDerivAt f (deriv f (T.eval s)) (T.eval (Function.update s v (s v))) := by
    simpa [Function.update_eq_self] using (hf s).hasDerivAt
  have hcomp : HasDerivAt (fun x ↦ (app1 f T).eval (Function.update s v x))
      (deriv f (T.eval s) * (T.partialDeriv v).eval s) (s v) := by
    rw [show (fun x ↦ (app1 f T).eval (Function.update s v x)) =
        fun x ↦ f (T.eval (Function.update s v x)) from funext fun x ↦ eval_app1 _ _ _]
    exact hdf.comp (s v) hdT
  rw [eval_partialDeriv, partialDerivVal_def, hcomp.deriv]
  ring

/-- Total differential of the product $x_1\,dx_2$:
$\mathbf{d}(x_1\,dx_2) \equiv dx_1\,dx_2 + x_1\,d^2 x_2$. -/
theorem example_totalDiff_x1_dx2 :
    let x1 : Term := .var (.precalc 1)
    let dx2 : Term := .var (.diff (.precalc 2))
    (mul x1 dx2).totalDiff ≡ₜ
      add (mul (.var (.diff (.precalc 1))) dx2) (mul x1 (.var (.diff (.diff (.precalc 2))))) := by
  intro x1 dx2
  exact (totalDiff_mul (everywhereTotalDiff_var _) (everywhereTotalDiff_var _)).trans
    (SemanticEquiv.add_congr (SemanticEquiv.mul_congr (totalDiff_var _) (.refl _))
      (SemanticEquiv.mul_congr (.refl _) (totalDiff_var _)))

end Term

end Papers.arxiv_2211_04578
