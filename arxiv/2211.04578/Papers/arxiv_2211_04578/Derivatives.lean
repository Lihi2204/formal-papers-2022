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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2211_04578.Syntax

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Formal Partial Derivatives of Differential Terms

This module formalizes slicewise differentiability and formal partial derivatives from
Subsection 5.1 of Samuel Allen Alexander, *Formal differential variables and an abstract chain rule*
(`arXiv:2211.04578`, `faa.tex:568-719`).

## Main declarations

- `Papers.arxiv_2211_04578.Term.EverywhereDiffWrt`,
  `Papers.arxiv_2211_04578.Term.everywhereDiffWrt_iff_tendsto`: everywhere-differentiability
  with respect to a variable, proved equivalent to convergence of difference-quotient limits.
- `Papers.arxiv_2211_04578.Term.partialDerivVal`,
  `Papers.arxiv_2211_04578.Term.wellDefinedness_ofv`,
  `Papers.arxiv_2211_04578.Term.partialDeriv`,
  `Papers.arxiv_2211_04578.Term.eval_partialDeriv`,
  `Term.tendsto_partialDeriv`: well-definedness of slice derivatives, formal partial derivative
  $\partial T / \partial w$, evaluation formula, examples, and sum/product rules.
-/

public section

namespace Papers.arxiv_2211_04578

open Filter
open scoped Topology

namespace Term

/-- A term $T$ is everywhere-differentiable with respect to variable $w$ if for every assignment
$s$, $x \mapsto T^{s(w|x)}$ is differentiable at $s(w)$ (equivalently, the difference quotient
converges as $h \to 0$). -/
@[expose] def EverywhereDiffWrt (T : Term) (w : Var) : Prop :=
  ∀ s : Assignment, DifferentiableAt ℝ (fun x ↦ T.eval (Function.update s w x)) (s w)

lemma everywhereDiffWrt_def (T : Term) (w : Var) :
    T.EverywhereDiffWrt w ↔
      ∀ s : Assignment, DifferentiableAt ℝ (fun x ↦ T.eval (Function.update s w x)) (s w) :=
  Iff.rfl

/-- Equivalence between `EverywhereDiffWrt` and the difference-quotient limit definition. -/
theorem everywhereDiffWrt_iff_tendsto (T : Term) (w : Var) :
    T.EverywhereDiffWrt w ↔
      ∀ s : Assignment, ∃ L : ℝ,
        Tendsto (fun h : ℝ ↦ (T.eval (Function.update s w (s w + h)) - T.eval s) / h)
          (𝓝[≠] 0) (𝓝 L) := by
  refine forall_congr' fun s ↦ ?_
  have hslope :
      (fun h : ℝ ↦ h⁻¹ • (T.eval (Function.update s w (s w + h)) -
        T.eval (Function.update s w (s w)))) =
        (fun h : ℝ ↦ (T.eval (Function.update s w (s w + h)) - T.eval s) / h) := by
    ext h
    rw [Function.update_eq_self, smul_eq_mul, inv_mul_eq_div]
  constructor
  · intro hs
    refine ⟨deriv (fun x ↦ T.eval (Function.update s w x)) (s w), ?_⟩
    have hL := hs.hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope_zero, hslope] at hL
    exact hL
  · rintro ⟨L, hL⟩
    have hd : HasDerivAt (fun x ↦ T.eval (Function.update s w x)) L (s w) := by
      rw [hasDerivAt_iff_tendsto_slope_zero, hslope]
      exact hL
    exact hd.differentiableAt

/-- Semantic equivalence preserves `EverywhereDiffWrt`. -/
theorem everywhereDiffWrt_congr {T U : Term} (h : T ≡ₜ U) (w : Var) :
    T.EverywhereDiffWrt w ↔ U.EverywhereDiffWrt w := by
  have heq : ∀ s : Assignment,
      (fun x ↦ T.eval (Function.update s w x)) = (fun x ↦ U.eval (Function.update s w x)) :=
    fun s ↦ funext fun x ↦ h (Function.update s w x)
  simp only [everywhereDiffWrt_def]
  exact forall_congr' fun s ↦ by rw [heq s]

/-- Any term is everywhere-differentiable with respect to variables not in its free variables. -/
theorem everywhereDiffWrt_of_not_mem_fv {T : Term} {w : Var} (hw : w ∉ T.fv) :
    T.EverywhereDiffWrt w := by
  intro s
  have hconst : (fun x ↦ T.eval (Function.update s w x)) = fun _ ↦ T.eval s :=
    funext fun x ↦ eval_update_of_not_mem_fv hw s x
  rw [hconst]
  exact differentiableAt_const (T.eval s)

/-- Variables are everywhere-differentiable with respect to every variable. -/
theorem everywhereDiffWrt_var (v w : Var) : (var v).EverywhereDiffWrt w := by
  intro s
  by_cases hvw : v = w
  · subst hvw
    simp only [eval_var, Function.update_self]
    exact differentiableAt_id
  · have hconst : (fun x ↦ (var v).eval (Function.update s w x)) = fun _ ↦ s v :=
      funext fun x ↦ by simp [Function.update_of_ne hvw]
    rw [hconst]
    exact differentiableAt_const (s v)

/-- Constant terms are everywhere-differentiable with respect to every variable. -/
theorem everywhereDiffWrt_const (r : ℝ) (w : Var) : (const r).EverywhereDiffWrt w := by
  intro s
  simp only [eval_const]
  exact differentiableAt_const r

/-- Value of the partial derivative of $T$ with respect to $w$ at assignment $s$ (takes the
totalized fallback value `0` if $T$ is not differentiable with respect to $w$ at $s$). -/
noncomputable def partialDerivVal (T : Term) (w : Var) (s : Assignment) : ℝ :=
  deriv (fun x ↦ T.eval (Function.update s w x)) (s w)

lemma partialDerivVal_def (T : Term) (w : Var) (s : Assignment) :
    partialDerivVal T w s = deriv (fun x ↦ T.eval (Function.update s w x)) (s w) := by
  rw [partialDerivVal]

/-- If two assignments agree on `T.fv`, they yield the same partial derivative value. -/
theorem partialDerivVal_eq_of_eqOn_fv (T : Term) (w : Var) {s₁ s₂ : Assignment}
    (h : ∀ v ∈ T.fv, s₁ v = s₂ v) : partialDerivVal T w s₁ = partialDerivVal T w s₂ := by
  by_cases hw : w ∈ T.fv
  · have hsw : s₁ w = s₂ w := h w hw
    have hfun : (fun x ↦ T.eval (Function.update s₁ w x)) =
        (fun x ↦ T.eval (Function.update s₂ w x)) := by
      ext x
      refine T.eval_eq_of_eqOn_fv fun v hv ↦ ?_
      by_cases hvw : v = w
      · subst hvw
        simp
      · simp [Function.update_of_ne hvw, h v hv]
    simp only [partialDerivVal_def, hfun, hsw]
  · have hc₁ : (fun x ↦ T.eval (Function.update s₁ w x)) = fun _ ↦ T.eval s₁ :=
      funext fun x ↦ eval_update_of_not_mem_fv hw s₁ x
    have hc₂ : (fun x ↦ T.eval (Function.update s₂ w x)) = fun _ ↦ T.eval s₂ :=
      funext fun x ↦ eval_update_of_not_mem_fv hw s₂ x
    simp [partialDerivVal_def, hc₁, hc₂]

/-- Well-definedness of the coordinate function defining $\partial T / \partial w$: the limit
depends only on the values assigned to `T.ofv`. -/
theorem wellDefinedness_ofv (T : Term) (w : Var) (hT : T.EverywhereDiffWrt w)
    (r : Fin T.ofv.length → ℝ) {s₁ s₂ : Assignment}
    (hs₁ : ∀ i : Fin T.ofv.length, s₁ T.ofv[i] = r i)
    (hs₂ : ∀ i : Fin T.ofv.length, s₂ T.ofv[i] = r i) :
    ∃ L : ℝ,
      Tendsto (fun h : ℝ ↦ (T.eval (Function.update s₁ w (s₁ w + h)) - T.eval s₁) / h)
        (𝓝[≠] 0) (𝓝 L) ∧
      Tendsto (fun h : ℝ ↦ (T.eval (Function.update s₂ w (s₂ w + h)) - T.eval s₂) / h)
        (𝓝[≠] 0) (𝓝 L) := by
  have h1 : HasDerivAt (fun x ↦ T.eval (Function.update s₁ w x)) (partialDerivVal T w s₁) (s₁ w) :=
    (hT s₁).hasDerivAt
  have h2 : HasDerivAt (fun x ↦ T.eval (Function.update s₂ w x)) (partialDerivVal T w s₂) (s₂ w) :=
    (hT s₂).hasDerivAt
  have heq : partialDerivVal T w s₁ = partialDerivVal T w s₂ := by
    refine partialDerivVal_eq_of_eqOn_fv T w fun v hv ↦ ?_
    have hv' : v ∈ T.ofv := (mem_ofv_iff T v).mpr hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv'
    exact (hs₁ ⟨i, hi⟩).trans (hs₂ ⟨i, hi⟩).symm
  refine ⟨partialDerivVal T w s₁, ?_, ?_⟩
  · rw [hasDerivAt_iff_tendsto_slope_zero] at h1
    simpa [Function.update_eq_self, smul_eq_mul, inv_mul_eq_div] using h1
  · rw [← heq, hasDerivAt_iff_tendsto_slope_zero] at h2
    simpa [Function.update_eq_self, smul_eq_mul, inv_mul_eq_div] using h2

/-- Canonical assignment extending a tuple `r : Fin vs.length → ℝ` by `0` off `vs`. -/
noncomputable def assignOfList (vs : List Var) (r : Fin vs.length → ℝ) : Assignment :=
  fun v ↦ if hv : v ∈ vs then r ⟨vs.idxOf v, List.idxOf_lt_length_of_mem hv⟩ else 0

@[simp]
lemma assignOfList_of_mem {vs : List Var} (r : Fin vs.length → ℝ) {v : Var} (hv : v ∈ vs) :
    assignOfList vs r v = r ⟨vs.idxOf v, List.idxOf_lt_length_of_mem hv⟩ := by
  simp [assignOfList, hv]

@[simp]
lemma assignOfList_of_notMem {vs : List Var} (r : Fin vs.length → ℝ) {v : Var} (hv : v ∉ vs) :
    assignOfList vs r v = 0 := by
  simp [assignOfList, hv]

lemma assignOfList_getElem {vs : List Var} (hnd : vs.Nodup) (r : Fin vs.length → ℝ)
    (i : Fin vs.length) : assignOfList vs r vs[i] = r i := by
  have hmem : vs[i.val] ∈ vs := List.getElem_mem i.isLt
  have hlt : vs.idxOf vs[i.val] < vs.length := List.idxOf_lt_length_of_mem hmem
  have hget : vs[vs.idxOf vs[i.val]] = vs[i.val] := List.getElem_idxOf hlt
  have hidx : vs.idxOf vs[i.val] = i.val := (hnd.getElem_inj_iff).mp hget
  simp [assignOfList, hmem, hidx]

/-- Formal partial derivative $\frac{\partial T}{\partial w}$ of a term $T$ with respect to $w$.
Returns `const 0` when $\mathrm{FV}(T) = \emptyset$, and otherwise $\overline{f}(v_1, \dots, v_n)$
for $(v_1, \dots, v_n) = \mathrm{OFV}(T)$ and the slice derivative function $f$. (Takes the
totalized fallback `deriv` value `0` when $T$ is not differentiable with respect to $w$.) -/
noncomputable def partialDeriv (T : Term) (w : Var) : Term :=
  if h : T.ofv = [] then .const 0
  else .app T.ofv.length (List.length_pos_iff_ne_nil.mpr h)
    (fun r ↦ partialDerivVal T w (assignOfList T.ofv r))
    (fun i ↦ .var T.ofv[i])

lemma partialDeriv_of_ofv_eq_nil {T : Term} (h : T.ofv = []) (w : Var) :
    T.partialDeriv w = .const 0 := by
  simp [partialDeriv, h]

lemma partialDeriv_of_ofv_ne_nil {T : Term} (h : T.ofv ≠ []) (w : Var) :
    T.partialDeriv w = .app T.ofv.length (List.length_pos_iff_ne_nil.mpr h)
      (fun r ↦ partialDerivVal T w (assignOfList T.ofv r))
      (fun i ↦ .var T.ofv[i]) := by
  simp [partialDeriv, h]

lemma partialDeriv_of_fv_empty {T : Term} (h : T.fv = ∅) (w : Var) :
    T.partialDeriv w = .const 0 := by
  simp [partialDeriv, (ofv_eq_nil_iff T).mpr h]

/-- Evaluation of $\frac{\partial T}{\partial w}$ at an assignment $t$ equals the slice derivative
of $T$ with respect to $w$ at $t$. -/
@[simp]
theorem eval_partialDeriv (T : Term) (w : Var) (t : Assignment) :
    (T.partialDeriv w).eval t = partialDerivVal T w t := by
  by_cases h : T.ofv = []
  · have hfv : T.fv = ∅ := (ofv_eq_nil_iff T).mp h
    have hw : w ∉ T.fv := by simp [hfv]
    have hc : (fun x ↦ T.eval (Function.update t w x)) = fun _ ↦ T.eval t :=
      funext fun x ↦ eval_update_of_not_mem_fv hw t x
    simp [partialDeriv, h, partialDerivVal_def, hc]
  · simp only [partialDeriv, h, ↓reduceDIte, eval_app, eval_var]
    refine partialDerivVal_eq_of_eqOn_fv T w fun v hv ↦ ?_
    have hv' : v ∈ T.ofv := (mem_ofv_iff T v).mpr hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv'
    exact assignOfList_getElem (ofv_nodup T) (fun j : Fin T.ofv.length ↦ t T.ofv[j]) ⟨i, hi⟩

/-- Limit evaluation lemma: when $T$ is everywhere-differentiable with respect to $w$,
$\left(\frac{\partial T}{\partial w}\right)^t = \lim_{h \to 0} \frac{T^{t(w|t(w)+h)} - T^t}{h}$. -/
theorem tendsto_partialDeriv {T : Term} {w : Var} (hT : T.EverywhereDiffWrt w)
    (t : Assignment) :
    Tendsto (fun h : ℝ ↦ (T.eval (Function.update t w (t w + h)) - T.eval t) / h)
      (𝓝[≠] 0) (𝓝 ((T.partialDeriv w).eval t)) := by
  rw [eval_partialDeriv]
  have hd : HasDerivAt (fun x ↦ T.eval (Function.update t w x)) (partialDerivVal T w t) (t w) :=
    (hT t).hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  simpa [Function.update_eq_self, smul_eq_mul, inv_mul_eq_div] using hd

/-- Free variables of $\partial T / \partial w$ are contained in $\mathrm{FV}(T)$. -/
theorem fv_partialDeriv_subset (T : Term) (w : Var) : (T.partialDeriv w).fv ⊆ T.fv := by
  by_cases h : T.ofv = []
  · simp [partialDeriv, h]
  · intro v hv
    simp only [partialDeriv, h, ↓reduceDIte, fv_app, fv_var, Finset.mem_biUnion,
      Finset.mem_univ, Finset.mem_singleton, true_and] at hv
    obtain ⟨i, rfl⟩ := hv
    exact (mem_ofv_iff T _).mp (List.getElem_mem i.isLt)

/-- If $w \notin \mathrm{FV}(T)$, then $\partial T / \partial w \equiv \overline{0}$. -/
theorem partialDeriv_eq_zero_of_not_mem_fv {T : Term} {w : Var} (hw : w ∉ T.fv) :
    T.partialDeriv w ≡ₜ .const 0 := by
  intro s
  have hc : (fun x ↦ T.eval (Function.update s w x)) = fun _ ↦ T.eval s :=
    funext fun x ↦ eval_update_of_not_mem_fv hw s x
  simp [eval_partialDeriv, partialDerivVal_def, hc]

/-- Partial differentiation preserves semantic equivalence. -/
theorem SemanticEquiv.partialDeriv_congr {T U : Term} (h : T ≡ₜ U) (w : Var) :
    T.partialDeriv w ≡ₜ U.partialDeriv w := by
  intro s
  have heq : (fun x ↦ T.eval (Function.update s w x)) =
      (fun x ↦ U.eval (Function.update s w x)) :=
    funext fun x ↦ h (Function.update s w x)
  simp [eval_partialDeriv, partialDerivVal_def, heq]

/-- $\partial v / \partial v \equiv \overline{1}$. -/
theorem partialDeriv_var_self (v : Var) : (var v).partialDeriv v ≡ₜ .const 1 := by
  intro s
  simp [eval_partialDeriv, partialDerivVal_def]

/-- $\partial v / \partial w \equiv \overline{0}$ when $v \ne w$. -/
theorem partialDeriv_var_ne {v w : Var} (hvw : v ≠ w) : (var v).partialDeriv w ≡ₜ .const 0 :=
  partialDeriv_eq_zero_of_not_mem_fv (by simp [Ne.symm hvw])

/-- $\partial \overline{r} / \partial w \equiv \overline{0}$. -/
theorem partialDeriv_const (r : ℝ) (w : Var) : (const r).partialDeriv w ≡ₜ .const 0 :=
  partialDeriv_eq_zero_of_not_mem_fv (by simp)

/-- Formal partial derivative of $x_0$ with respect to $x_0$:
$\partial x_0 / \partial x_0 \equiv 1$. -/
theorem example_partialDeriv_x0_x0 :
    (var (.precalc 0)).partialDeriv (.precalc 0) ≡ₜ .const 1 :=
  partialDeriv_var_self (.precalc 0)

/-- Formal partial derivative of $x_0$ with respect to $x_1$:
$\partial x_0 / \partial x_1 \equiv 0$. -/
theorem example_partialDeriv_x0_x1 :
    (var (.precalc 0)).partialDeriv (.precalc 1) ≡ₜ .const 0 :=
  partialDeriv_var_ne (by simp)

/-- Formal partial derivative of $x_0$ with respect to $dx_0$:
$\partial x_0 / \partial dx_0 \equiv 0$. -/
theorem example_partialDeriv_x0_dx0 :
    (var (.precalc 0)).partialDeriv (.diff (.precalc 0)) ≡ₜ .const 0 :=
  partialDeriv_var_ne (Var.diff_ne_precalc (.precalc 0) 0).symm

/-- Formal partial derivative computation:
$\partial (e^{x_1 x_2}\, dx_1) / \partial x_1 \equiv x_2 e^{x_1 x_2}\, dx_1$. -/
theorem example_partialDeriv_exp_mul :
    let x1 : Term := .var (.precalc 1)
    let x2 : Term := .var (.precalc 2)
    let dx1 : Term := .var (.diff (.precalc 1))
    (mul (app1 Real.exp (mul x1 x2)) dx1).partialDeriv (.precalc 1) ≡ₜ
      mul (mul x2 (app1 Real.exp (mul x1 x2))) dx1 := by
  intro x1 x2 dx1 s
  have h12 : Var.precalc 2 ≠ Var.precalc 1 := by simp
  have hd1 : Var.diff (.precalc 1) ≠ Var.precalc 1 := Var.diff_ne_precalc (.precalc 1) 1
  have hfun : (fun x : ℝ ↦
      (mul (app1 Real.exp (mul x1 x2)) dx1).eval (Function.update s (.precalc 1) x)) =
      (fun x : ℝ ↦ Real.exp (x * s (.precalc 2)) * s (.diff (.precalc 1))) := by
    ext x
    simp [x1, x2, dx1, h12, hd1]
  have hderiv : HasDerivAt (fun x : ℝ ↦ Real.exp (x * s (.precalc 2)) * s (.diff (.precalc 1)))
      (s (.precalc 2) * Real.exp (s (.precalc 1) * s (.precalc 2)) * s (.diff (.precalc 1)))
      (s (.precalc 1)) := by
    have hlin : HasDerivAt (fun x : ℝ ↦ x * s (.precalc 2)) (s (.precalc 2)) (s (.precalc 1)) := by
      simpa using (hasDerivAt_id (s (.precalc 1))).mul_const (s (.precalc 2))
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (x * s (.precalc 2)))
        (Real.exp (s (.precalc 1) * s (.precalc 2)) * s (.precalc 2)) (s (.precalc 1)) :=
      (Real.hasDerivAt_exp _).comp (s (.precalc 1)) hlin
    simpa [mul_comm, mul_left_comm, mul_assoc] using hexp.mul_const (s (.diff (.precalc 1)))
  rw [eval_partialDeriv, partialDerivVal_def, hfun, hderiv.deriv]
  simp [x1, x2, dx1]

/-- Linearity of `partialDeriv` over term addition. -/
theorem partialDeriv_add {T₁ T₂ : Term} {w : Var}
    (h₁ : T₁.EverywhereDiffWrt w) (h₂ : T₂.EverywhereDiffWrt w) :
    (add T₁ T₂).partialDeriv w ≡ₜ add (T₁.partialDeriv w) (T₂.partialDeriv w) := by
  intro s
  have hd1 : HasDerivAt (fun x ↦ T₁.eval (Function.update s w x))
      ((T₁.partialDeriv w).eval s) (s w) := by
    rw [eval_partialDeriv, partialDerivVal_def]
    exact (h₁ s).hasDerivAt
  have hd2 : HasDerivAt (fun x ↦ T₂.eval (Function.update s w x))
      ((T₂.partialDeriv w).eval s) (s w) := by
    rw [eval_partialDeriv, partialDerivVal_def]
    exact (h₂ s).hasDerivAt
  have hsum : HasDerivAt (fun x ↦ (add T₁ T₂).eval (Function.update s w x))
      ((T₁.partialDeriv w).eval s + (T₂.partialDeriv w).eval s) (s w) := by
    simpa only [eval_add] using hd1.fun_add hd2
  rw [eval_partialDeriv, partialDerivVal_def, hsum.deriv]
  simp

/-- Leibniz product rule for `partialDeriv`. -/
theorem partialDeriv_mul {T₁ T₂ : Term} {w : Var}
    (h₁ : T₁.EverywhereDiffWrt w) (h₂ : T₂.EverywhereDiffWrt w) :
    (mul T₁ T₂).partialDeriv w ≡ₜ
      add (mul (T₁.partialDeriv w) T₂) (mul T₁ (T₂.partialDeriv w)) := by
  intro s
  have hd1 : HasDerivAt (fun x ↦ T₁.eval (Function.update s w x))
      ((T₁.partialDeriv w).eval s) (s w) := by
    rw [eval_partialDeriv, partialDerivVal_def]
    exact (h₁ s).hasDerivAt
  have hd2 : HasDerivAt (fun x ↦ T₂.eval (Function.update s w x))
      ((T₂.partialDeriv w).eval s) (s w) := by
    rw [eval_partialDeriv, partialDerivVal_def]
    exact (h₂ s).hasDerivAt
  have hprod : HasDerivAt (fun x ↦ (mul T₁ T₂).eval (Function.update s w x))
      ((T₁.partialDeriv w).eval s * T₂.eval (Function.update s w (s w)) +
        T₁.eval (Function.update s w (s w)) * (T₂.partialDeriv w).eval s) (s w) := by
    simpa only [eval_mul] using hd1.fun_mul hd2
  rw [eval_partialDeriv, partialDerivVal_def, hprod.deriv]
  simp [Function.update_eq_self]

end Term

end Papers.arxiv_2211_04578
