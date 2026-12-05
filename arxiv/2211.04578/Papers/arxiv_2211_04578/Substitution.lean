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

public import Papers.arxiv_2211_04578.TotalDiff

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Term Substitutions and Strong Differentiability

This module formalizes term substitution extensions, the Substitution Lemma, differential-respecting
maps, and strong differentiability from Section 6 of Samuel Allen Alexander, *Formal differential
variables and an abstract chain rule* (`arXiv:2211.04578`, `faa.tex:884-965`).

## Main declarations

- `Papers.arxiv_2211_04578.Term.subst`, `Papers.arxiv_2211_04578.Term.substAssignment`,
  `Papers.arxiv_2211_04578.Term.eval_subst`,
  `Papers.arxiv_2211_04578.Term.SemanticEquiv.subst`: term substitution maps
  $\phi_0 : \mathscr{V} \to \mathscr{T}$ extended to terms $\phi$, the
  Substitution Lemma $\phi(T)^s = T^{\phi(s)}$, and preservation of
  semantic equivalence.
- `Papers.arxiv_2211_04578.Term.RespectsDiff`: condition $\phi_0(dv) \equiv \mathbf{d}\phi_0(v)$.
- `Papers.arxiv_2211_04578.Term.StronglyDiffLiteral`,
  `Papers.arxiv_2211_04578.Term.StronglyDiff`,
  `Papers.arxiv_2211_04578.Term.StronglyDiff.everywhereTotalDiff`,
  `Papers.arxiv_2211_04578.Term.absSqTerm_witness`: literal subterm
  everywhere-total-differentiability, repaired Fréchet-differentiable strong differentiability,
  closure properties, and the $|x_0|^2$ witness separating everywhere total differentiability from
  strong differentiability.
-/

public section

namespace Papers.arxiv_2211_04578

namespace Term

/-- Extension $\phi : \mathscr{T} \to \mathscr{T}$ of a variable-to-term substitution map
$\phi_0 : \mathscr{V} \to \mathscr{T}$ to all differential terms. -/
def subst (φ₀ : Var → Term) : Term → Term
  | .var v => φ₀ v
  | .const r => .const r
  | .app n hn f args => .app n hn f fun i ↦ subst φ₀ (args i)

@[simp]
lemma subst_var (φ₀ : Var → Term) (v : Var) : (var v).subst φ₀ = φ₀ v := by
  simp [subst]

@[simp]
lemma subst_const (φ₀ : Var → Term) (r : ℝ) : (const r).subst φ₀ = const r := by
  simp [subst]

@[simp]
lemma subst_app (φ₀ : Var → Term) (n : ℕ) (hn : 0 < n) (f : (Fin n → ℝ) → ℝ)
    (args : Fin n → Term) :
    (app n hn f args).subst φ₀ = app n hn f (fun i ↦ (args i).subst φ₀) := by
  simp [subst]

@[simp]
lemma subst_app1 (φ₀ : Var → Term) (f : ℝ → ℝ) (t : Term) :
    (app1 f t).subst φ₀ = app1 f (t.subst φ₀) := by
  rw [app1_def, app1_def, subst_app]

@[simp]
lemma subst_app2 (φ₀ : Var → Term) (f : ℝ → ℝ → ℝ) (t₁ t₂ : Term) :
    (app2 f t₁ t₂).subst φ₀ = app2 f (t₁.subst φ₀) (t₂.subst φ₀) := by
  rw [app2_def, app2_def, subst_app]
  congr 1
  ext i
  fin_cases i <;> rfl

@[simp]
lemma subst_add (φ₀ : Var → Term) (t₁ t₂ : Term) :
    (add t₁ t₂).subst φ₀ = add (t₁.subst φ₀) (t₂.subst φ₀) := by
  rw [add_def, add_def, subst_app]
  congr 1
  ext i
  fin_cases i <;> rfl

@[simp]
lemma subst_mul (φ₀ : Var → Term) (t₁ t₂ : Term) :
    (mul t₁ t₂).subst φ₀ = mul (t₁.subst φ₀) (t₂.subst φ₀) := by
  rw [mul_def, mul_def, subst_app]
  congr 1
  ext i
  fin_cases i <;> rfl

@[simp]
lemma subst_sumList (φ₀ : Var → Term) (L : List Term) :
    (sumList L).subst φ₀ = sumList (L.map (subst φ₀)) := by
  induction L with
  | nil => simp
  | cons t ts ih =>
    cases ts with
    | nil => simp
    | cons u us =>
      rw [sumList_cons_cons, subst_add, ih]
      simp

@[simp]
lemma subst_sum (φ₀ : Var → Term) (m : ℕ) (Ts : Fin m → Term) :
    (sum m Ts).subst φ₀ = sum m (fun i ↦ (Ts i).subst φ₀) := by
  simp [sum_def, List.map_ofFn, Function.comp_def]

@[simp]
lemma subst_prodList (φ₀ : Var → Term) (L : List Term) :
    (prodList L).subst φ₀ = prodList (L.map (subst φ₀)) := by
  induction L with
  | nil => simp
  | cons t ts ih =>
    cases ts with
    | nil => simp
    | cons u us =>
      rw [prodList_cons_cons, subst_mul, ih]
      simp

@[simp]
lemma subst_prod (φ₀ : Var → Term) (m : ℕ) (Ts : Fin m → Term) :
    (prod m Ts).subst φ₀ = prod m (fun i ↦ (Ts i).subst φ₀) := by
  simp [prod_def, List.map_ofFn, Function.comp_def]

/-- Pullback assignment $\phi(s)$ defined by $\phi(s)(v) = \phi_0(v)^s$. -/
noncomputable def substAssignment (φ₀ : Var → Term) (s : Assignment) : Assignment :=
  fun v ↦ (φ₀ v).eval s

@[simp]
lemma substAssignment_apply (φ₀ : Var → Term) (s : Assignment) (v : Var) :
    substAssignment φ₀ s v = (φ₀ v).eval s := by
  rw [substAssignment]

/-- The Substitution Lemma: $\phi(T)^s = T^{\phi(s)}$ for every term $T$ and assignment $s$. -/
@[simp]
theorem eval_subst (φ₀ : Var → Term) (T : Term) (s : Assignment) :
    (T.subst φ₀).eval s = T.eval (substAssignment φ₀ s) := by
  induction T with
  | var v => simp
  | const r => simp
  | app n hn f args ih =>
    simp only [subst_app, eval_app]
    congr 1
    ext i
    exact ih i

/-- Semantic equivalence is preserved by term substitution. -/
theorem SemanticEquiv.subst (φ₀ : Var → Term) {T U : Term} (h : T ≡ₜ U) :
    T.subst φ₀ ≡ₜ U.subst φ₀ := by
  intro s
  simp only [eval_subst]
  exact h (substAssignment φ₀ s)

/-- Condition that a substitution map $\phi_0 : \mathscr{V} \to \mathscr{T}$ respects $d$:
$\phi_0(dv) \equiv \mathbf{d}\phi_0(v)$ for every variable $v$. -/
@[expose] def RespectsDiff (φ₀ : Var → Term) : Prop :=
  ∀ v : Var, φ₀ v.diff ≡ₜ (φ₀ v).totalDiff

lemma respectsDiff_def (φ₀ : Var → Term) :
    RespectsDiff φ₀ ↔ ∀ v : Var, φ₀ v.diff ≡ₜ (φ₀ v).totalDiff :=
  Iff.rfl

/-- Literal definition of strong differentiability from the paper: every subterm of $T$ is
everywhere totally differentiable. -/
@[expose] def StronglyDiffLiteral (T : Term) : Prop :=
  ∀ U ∈ T.subterms, U.EverywhereTotalDiff

lemma stronglyDiffLiteral_def (T : Term) :
    T.StronglyDiffLiteral ↔ ∀ U ∈ T.subterms, U.EverywhereTotalDiff :=
  Iff.rfl

/-- Repaired strong differentiability: $T$ is built from variables, constants, and $n$-ary function
applications whose underlying maps $f : \mathbb{R}^n \to \mathbb{R}$ are Fréchet differentiable
at every evaluation point $(U_1^s, \dots, U_n^s)$. -/
def StronglyDiff : Term → Prop
  | .var _ => True
  | .const _ => True
  | .app _ _ f args =>
    (∀ i, StronglyDiff (args i)) ∧
      (∀ s : Assignment, DifferentiableAt ℝ f (fun i ↦ (args i).eval s))

@[simp]
lemma stronglyDiff_var (v : Var) : (var v).StronglyDiff := by
  simp [StronglyDiff]

@[simp]
lemma stronglyDiff_const (r : ℝ) : (const r).StronglyDiff := by
  simp [StronglyDiff]

lemma stronglyDiff_app_iff {n : ℕ} {hn : 0 < n} {f : (Fin n → ℝ) → ℝ} {args : Fin n → Term} :
    (app n hn f args).StronglyDiff ↔
      (∀ i, (args i).StronglyDiff) ∧
        (∀ s : Assignment, DifferentiableAt ℝ f (fun i ↦ (args i).eval s)) := by
  rw [StronglyDiff]

/-- Subterm characterization of `StronglyDiff`. -/
theorem stronglyDiff_iff_subterms (T : Term) :
    T.StronglyDiff ↔
      ∀ U ∈ T.subterms, match U with
        | .var _ => True
        | .const _ => True
        | .app _ _ f args => ∀ s : Assignment, DifferentiableAt ℝ f (fun i ↦ (args i).eval s) := by
  induction T with
  | var v => simp
  | const r => simp
  | app n hn f args ih =>
    rw [stronglyDiff_app_iff]
    constructor
    · rintro ⟨hargs, hf⟩ U hU
      rw [mem_subterms_app_iff] at hU
      rcases hU with rfl | ⟨i, hi⟩
      · exact hf
      · exact (ih i).mp (hargs i) U hi
    · intro h
      refine ⟨fun i ↦ (ih i).mpr fun U hU ↦ h U (mem_subterms_app_of_mem hU),
        h _ (self_mem_subterms _)⟩

/-- Every strongly differentiable term is everywhere totally differentiable. -/
theorem StronglyDiff.everywhereTotalDiff {T : Term} (h : T.StronglyDiff) :
    T.EverywhereTotalDiff := by
  induction T with
  | var v => exact everywhereTotalDiff_var v
  | const r => exact everywhereTotalDiff_const r
  | app n hn f args ih =>
    rw [stronglyDiff_app_iff] at h
    exact everywhereTotalDiff_app hn f args (fun i ↦ ih i (h.1 i)) h.2

/-- Repaired strong differentiability implies the paper's literal subterm condition. -/
theorem StronglyDiff.stronglyDiffLiteral {T : Term} (h : T.StronglyDiff) :
    T.StronglyDiffLiteral := by
  intro U hU
  have hsub := (stronglyDiff_iff_subterms T).mp h
  have hU_strong : U.StronglyDiff := by
    rw [stronglyDiff_iff_subterms]
    intro V hV
    exact hsub V (subterms_trans hV hU)
  exact hU_strong.everywhereTotalDiff

/-- Strong differentiability for unary function applications. -/
theorem stronglyDiff_app1 {f : ℝ → ℝ} {T : Term}
    (hf : ∀ s : Assignment, DifferentiableAt ℝ f (T.eval s)) (hT : T.StronglyDiff) :
    (app1 f T).StronglyDiff := by
  rw [app1_def, stronglyDiff_app_iff]
  refine ⟨fun _ ↦ hT, fun s ↦ ?_⟩
  have hproj : DifferentiableAt ℝ (fun x : Fin 1 → ℝ ↦ x 0) (fun _ ↦ T.eval s) :=
    differentiableAt_apply 0 _
  exact (hf s).comp (fun _ : Fin 1 ↦ T.eval s) hproj

/-- Strong differentiability for binary function applications. -/
theorem stronglyDiff_app2 {f : ℝ → ℝ → ℝ} {T₁ T₂ : Term}
    (hf : ∀ s : Assignment,
      DifferentiableAt ℝ (fun p : Fin 2 → ℝ ↦ f (p 0) (p 1)) ![T₁.eval s, T₂.eval s])
    (h₁ : T₁.StronglyDiff) (h₂ : T₂.StronglyDiff) :
    (app2 f T₁ T₂).StronglyDiff := by
  rw [app2_def, stronglyDiff_app_iff]
  refine ⟨fun i ↦ by fin_cases i <;> assumption, fun s ↦ ?_⟩
  have heq : (fun i : Fin 2 ↦ (![T₁, T₂] i).eval s) = ![T₁.eval s, T₂.eval s] := by
    ext i
    fin_cases i <;> rfl
  rw [heq]
  exact hf s

/-- Strong differentiability is closed under term addition. -/
theorem stronglyDiff_add {T₁ T₂ : Term} (h₁ : T₁.StronglyDiff) (h₂ : T₂.StronglyDiff) :
    (add T₁ T₂).StronglyDiff := by
  rw [add_def, stronglyDiff_app_iff]
  refine ⟨fun i ↦ by fin_cases i <;> assumption, fun s ↦ ?_⟩
  rw [addFn_def]
  exact (differentiableAt_apply 0 _).add (differentiableAt_apply 1 _)

/-- Strong differentiability is closed under term multiplication. -/
theorem stronglyDiff_mul {T₁ T₂ : Term} (h₁ : T₁.StronglyDiff) (h₂ : T₂.StronglyDiff) :
    (mul T₁ T₂).StronglyDiff := by
  rw [mul_def, stronglyDiff_app_iff]
  refine ⟨fun i ↦ by fin_cases i <;> assumption, fun s ↦ ?_⟩
  rw [mulFn_def]
  exact (differentiableAt_apply 0 _).mul (differentiableAt_apply 1 _)

/-- Strong differentiability is closed under finite list sums. -/
theorem stronglyDiff_sumList {L : List Term} (hL : ∀ T ∈ L, T.StronglyDiff) :
    (sumList L).StronglyDiff := by
  induction L with
  | nil => simpa only [sumList_nil] using stronglyDiff_const 0
  | cons t ts ih =>
    cases ts with
    | nil => simpa only [sumList_singleton] using hL t (by simp)
    | cons u us =>
      rw [sumList_cons_cons]
      exact stronglyDiff_add (hL t (by simp)) (ih fun s hs ↦ hL s (by simp [hs]))

/-- Strong differentiability is closed under finite indexed sums. -/
theorem stronglyDiff_sum {m : ℕ} {Ts : Fin m → Term} (hTs : ∀ i, (Ts i).StronglyDiff) :
    (sum m Ts).StronglyDiff := by
  rw [sum_def]
  refine stronglyDiff_sumList fun T hT ↦ ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hT
  exact hTs i

/-- Strong differentiability is closed under finite list products. -/
theorem stronglyDiff_prodList {L : List Term} (hL : ∀ T ∈ L, T.StronglyDiff) :
    (prodList L).StronglyDiff := by
  induction L with
  | nil => simpa only [prodList_nil] using stronglyDiff_const 1
  | cons t ts ih =>
    cases ts with
    | nil => simpa only [prodList_singleton] using hL t (by simp)
    | cons u us =>
      rw [prodList_cons_cons]
      exact stronglyDiff_mul (hL t (by simp)) (ih fun s hs ↦ hL s (by simp [hs]))

/-- Strong differentiability is closed under finite indexed products. -/
theorem stronglyDiff_prod {m : ℕ} {Ts : Fin m → Term} (hTs : ∀ i, (Ts i).StronglyDiff) :
    (prod m Ts).StronglyDiff := by
  rw [prod_def]
  refine stronglyDiff_prodList fun T hT ↦ ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hT
  exact hTs i

/-- Strong differentiability is preserved under substitutions taking strongly differentiable
values. -/
theorem StronglyDiff.subst {φ₀ : Var → Term} (hphi : ∀ v : Var, (φ₀ v).StronglyDiff)
    {T : Term} (hT : T.StronglyDiff) : (T.subst φ₀).StronglyDiff := by
  induction T with
  | var v => simpa only [subst_var] using hphi v
  | const r => simp
  | app n hn f args ih =>
    rw [stronglyDiff_app_iff] at hT
    rw [subst_app, stronglyDiff_app_iff]
    refine ⟨fun i ↦ ih i (hT.1 i), fun s ↦ ?_⟩
    have heq : (fun i : Fin n ↦ ((args i).subst φ₀).eval s) =
        (fun i : Fin n ↦ (args i).eval (substAssignment φ₀ s)) := by
      ext i
      exact eval_subst φ₀ (args i) s
    rw [heq]
    exact hT.2 (substAssignment φ₀ s)

/-- Separating witness: the term $|x_0|^2$ is everywhere totally differentiable, even though
its subterm $|x_0|$ is not everywhere differentiable at $0$, so $|x_0|^2$ is neither literally
nor strongly differentiable. -/
theorem absSqTerm_witness :
    let absT : Term := app1 abs (.var (.precalc 0))
    let sqAbsT : Term := app1 (fun z ↦ z ^ 2) absT
    sqAbsT.EverywhereTotalDiff ∧ ¬ absT.EverywhereDiffWrt (.precalc 0) ∧
      ¬ sqAbsT.StronglyDiffLiteral ∧ ¬ sqAbsT.StronglyDiff := by
  intro absT sqAbsT
  have hsq : sqAbsT.EverywhereTotalDiff := by
    intro w s
    by_cases hw : w = .precalc 0
    · subst hw
      have hf : (fun x : ℝ ↦ sqAbsT.eval (Function.update s (.precalc 0) x)) = fun x ↦ x ^ 2 := by
        ext x
        simp [sqAbsT, absT]
      rw [hf]
      exact differentiableAt_id.pow 2
    · exact everywhereDiffWrt_of_not_mem_fv (by simp [sqAbsT, absT, hw]) s
  have hnot_abs : ¬ absT.EverywhereDiffWrt (.precalc 0) := by
    intro h
    have h0 := h (fun _ ↦ 0)
    have hf : (fun x : ℝ ↦ absT.eval (Function.update (fun _ ↦ 0) (.precalc 0) x)) = abs := by
      ext x
      simp [absT]
    rw [hf] at h0
    exact not_differentiableAt_abs_zero (by simpa using h0)
  have hnot_lit : ¬ sqAbsT.StronglyDiffLiteral := by
    intro h
    have hmem : absT ∈ sqAbsT.subterms := by
      dsimp only [sqAbsT]
      rw [app1_def]
      exact mem_subterms_app_of_mem (i := (0 : Fin 1)) (self_mem_subterms absT)
    exact hnot_abs (h absT hmem (.precalc 0))
  have hnot_str : ¬ sqAbsT.StronglyDiff := fun h ↦ hnot_lit h.stronglyDiffLiteral
  exact ⟨hsq, hnot_abs, hnot_lit, hnot_str⟩

end Term

end Papers.arxiv_2211_04578
