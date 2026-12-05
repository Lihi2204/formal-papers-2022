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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2211_04578.Substitution

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-!
# The Abstract Chain Rule and Smooth Differential Terms

This module formalizes the General Abstract Chain Rule, differential-respecting variable
substitution $T[v|U]$, the Abstract Chain Rule and its iterated forms, and smooth term closure from
Section 6 of Samuel Allen Alexander, *Formal differential variables and an abstract chain rule*
(`arXiv:2211.04578`, `faa.tex:966-1120`).

## Main declarations

- `Papers.arxiv_2211_04578.Term.general_abstract_chain_rule`,
  `Papers.arxiv_2211_04578.Term.iterated_general_abstract_chain_rule`: General Abstract Chain Rule
  $\mathbf{d}\phi(T) \equiv \phi(\mathbf{d}T)$ and its iterated form.
- `Papers.arxiv_2211_04578.Term.diffSubstMap`, `Papers.arxiv_2211_04578.Term.diffSubst`,
  `Papers.arxiv_2211_04578.Term.abstract_chain_rule`,
  `Papers.arxiv_2211_04578.Term.iterated_abstract_chain_rule`: differential-respecting
  substitution $T[v|U]$, Abstract Chain Rule
  $\mathbf{d}(T[v|U]) \equiv (\mathbf{d}T)[v|U]$, and iterated Abstract
  Chain Rule $\mathbf{d}^k(T[v|U]) \equiv (\mathbf{d}^k T)[v|U]$.
- `Papers.arxiv_2211_04578.Term.IsSmoothTerm`: predicate that all function symbols in $T$ are
  smooth (`ContDiff ℝ ⊤`), preserved under `partialDeriv`, `totalDiff`, and `iteratedTotalDiff`.
-/

public section

namespace Papers.arxiv_2211_04578

namespace Term

/-- General Abstract Chain Rule: if $\phi_0(v)$ is strongly differentiable for every variable
$v$, $\phi_0$ respects $d$, and $T$ is strongly differentiable, then
$\mathbf{d}\phi(T) \equiv \phi(\mathbf{d}T)$. -/
theorem general_abstract_chain_rule {φ₀ : Var → Term}
    (hphiDiff : ∀ v : Var, (φ₀ v).StronglyDiff) (hphiResp : RespectsDiff φ₀)
    {T : Term} (hT : T.StronglyDiff) :
    (T.subst φ₀).totalDiff ≡ₜ T.totalDiff.subst φ₀ := by
  induction T with
  | var v =>
    rw [subst_var]
    have h2 := (totalDiff_var v).subst φ₀
    rw [subst_var] at h2
    exact (hphiResp v).symm.trans h2.symm
  | const r =>
    simp [totalDiff_const, SemanticEquiv.refl]
  | app m hm f Ts ih =>
    rw [stronglyDiff_app_iff] at hT
    have hφ_sub : ∀ j : Fin m, (Ts j).StronglyDiff := hT.1
    have hf : ∀ s : Assignment, DifferentiableAt ℝ f (fun j ↦ (Ts j).eval s) := hT.2
    have hTs_etd : ∀ j : Fin m, (Ts j).EverywhereTotalDiff :=
      fun j ↦ (hφ_sub j).everywhereTotalDiff
    have hφTs_etd : ∀ j : Fin m, ((Ts j).subst φ₀).EverywhereTotalDiff :=
      fun j ↦ ((hφ_sub j).subst hphiDiff).everywhereTotalDiff
    have hf_subst : ∀ s : Assignment,
        DifferentiableAt ℝ f (fun j ↦ ((Ts j).subst φ₀).eval s) := by
      intro s
      have heq : (fun j : Fin m ↦ ((Ts j).subst φ₀).eval s) =
          (fun j : Fin m ↦ (Ts j).eval (substAssignment φ₀ s)) := by
        ext j
        exact eval_subst φ₀ (Ts j) s
      rw [heq]
      exact hf (substAssignment φ₀ s)
    let appφ : Term := Term.app m hm f fun j ↦ (Ts j).subst φ₀
    let appT : Term := Term.app m hm f Ts
    have hφ_lhs : appφ.totalDiff ≡ₜ
        Term.sum m fun j ↦
          Term.mul (Term.app m hm (partialCoord f j) fun k ↦ (Ts k).subst φ₀)
            ((Ts j).subst φ₀).totalDiff := by
      let vs := appφ.ofv
      have hvs_nd : vs.Nodup := ofv_nodup appφ
      have hvs_sub : ∀ j : Fin m, ∀ v ∈ ((Ts j).subst φ₀).fv, v ∈ vs := by
        intro j v hv
        rw [mem_ofv_iff, fv_app]
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hv⟩
      have h1 : appφ.totalDiff ≡ₜ
          Term.sum vs.length fun i ↦ Term.mul (appφ.partialDeriv vs[i]) (.var vs[i].diff) :=
        totalDiff_equiv_sum_of_fv_subset appφ hvs_nd (fun _ hv ↦ (mem_ofv_iff _ _).mpr hv)
      have h2 : (Term.sum vs.length fun i ↦ Term.mul (appφ.partialDeriv vs[i]) (.var vs[i].diff)) ≡ₜ
          Term.sum vs.length fun i ↦
            Term.mul
              (Term.sum m fun j ↦
                Term.mul (Term.app m hm (partialCoord f j) fun k ↦ (Ts k).subst φ₀)
                  (((Ts j).subst φ₀).partialDeriv vs[i]))
              (.var vs[i].diff) := by
        refine SemanticEquiv.sum_congr fun i ↦ SemanticEquiv.mul_congr ?_ (.refl _)
        exact partialDeriv_app_equiv hm f (fun k ↦ (Ts k).subst φ₀) vs hφTs_etd hf_subst i
      have h3 : (Term.sum vs.length fun i ↦
            Term.mul
              (Term.sum m fun j ↦
                Term.mul (Term.app m hm (partialCoord f j) fun k ↦ (Ts k).subst φ₀)
                  (((Ts j).subst φ₀).partialDeriv vs[i]))
              (.var vs[i].diff)) ≡ₜ
          Term.sum m fun j ↦
            Term.mul (Term.app m hm (partialCoord f j) fun k ↦ (Ts k).subst φ₀)
              (Term.sum vs.length fun i ↦
                Term.mul (((Ts j).subst φ₀).partialDeriv vs[i]) (.var vs[i].diff)) := by
        intro s
        simp only [eval_sum, eval_mul, eval_var, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have h4 : (Term.sum m fun j ↦
            Term.mul (Term.app m hm (partialCoord f j) fun k ↦ (Ts k).subst φ₀)
              (Term.sum vs.length fun i ↦
                Term.mul (((Ts j).subst φ₀).partialDeriv vs[i]) (.var vs[i].diff))) ≡ₜ
          Term.sum m fun j ↦
            Term.mul (Term.app m hm (partialCoord f j) fun k ↦ (Ts k).subst φ₀)
              ((Ts j).subst φ₀).totalDiff := by
        refine SemanticEquiv.sum_congr fun j ↦ SemanticEquiv.mul_congr (.refl _) ?_
        exact (totalDiff_equiv_sum_of_fv_subset ((Ts j).subst φ₀) hvs_nd (hvs_sub j)).symm
      exact h1.trans (h2.trans (h3.trans h4))
    have hφ_mid :
        (Term.sum m fun j ↦
          Term.mul (Term.app m hm (partialCoord f j) fun k ↦ (Ts k).subst φ₀)
            ((Ts j).subst φ₀).totalDiff) ≡ₜ
        (Term.sum m fun j ↦
          Term.mul (Term.app m hm (partialCoord f j) Ts) (Ts j).totalDiff).subst φ₀ := by
      rw [subst_sum]
      refine SemanticEquiv.sum_congr fun j ↦ ?_
      rw [subst_mul, subst_app]
      exact SemanticEquiv.mul_congr (.refl _) (ih j (hφ_sub j))
    have hT_rhs : appT.totalDiff ≡ₜ
        Term.sum m fun j ↦
          Term.mul (Term.app m hm (partialCoord f j) Ts) (Ts j).totalDiff := by
      let ws := appT.ofv
      have hws_nd : ws.Nodup := ofv_nodup appT
      have hws_sub : ∀ j : Fin m, ∀ v ∈ (Ts j).fv, v ∈ ws := by
        intro j v hv
        rw [mem_ofv_iff, fv_app]
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hv⟩
      have h1 : appT.totalDiff ≡ₜ
          Term.sum ws.length fun i ↦ Term.mul (appT.partialDeriv ws[i]) (.var ws[i].diff) :=
        totalDiff_equiv_sum_of_fv_subset appT hws_nd (fun _ hv ↦ (mem_ofv_iff _ _).mpr hv)
      have h2 : (Term.sum ws.length fun i ↦ Term.mul (appT.partialDeriv ws[i]) (.var ws[i].diff)) ≡ₜ
          Term.sum ws.length fun i ↦
            Term.mul
              (Term.sum m fun j ↦
                Term.mul (Term.app m hm (partialCoord f j) Ts) ((Ts j).partialDeriv ws[i]))
              (.var ws[i].diff) := by
        refine SemanticEquiv.sum_congr fun i ↦ SemanticEquiv.mul_congr ?_ (.refl _)
        exact partialDeriv_app_equiv hm f Ts ws hTs_etd hf i
      have h3 : (Term.sum ws.length fun i ↦
            Term.mul
              (Term.sum m fun j ↦
                Term.mul (Term.app m hm (partialCoord f j) Ts) ((Ts j).partialDeriv ws[i]))
              (.var ws[i].diff)) ≡ₜ
          Term.sum m fun j ↦
            Term.mul (Term.app m hm (partialCoord f j) Ts)
              (Term.sum ws.length fun i ↦
                Term.mul ((Ts j).partialDeriv ws[i]) (.var ws[i].diff)) := by
        intro s
        simp only [eval_sum, eval_mul, eval_var, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have h4 : (Term.sum m fun j ↦
            Term.mul (Term.app m hm (partialCoord f j) Ts)
              (Term.sum ws.length fun i ↦
                Term.mul ((Ts j).partialDeriv ws[i]) (.var ws[i].diff))) ≡ₜ
          Term.sum m fun j ↦
            Term.mul (Term.app m hm (partialCoord f j) Ts) (Ts j).totalDiff := by
        refine SemanticEquiv.sum_congr fun j ↦ SemanticEquiv.mul_congr (.refl _) ?_
        exact (totalDiff_equiv_sum_of_fv_subset (Ts j) hws_nd (hws_sub j)).symm
      exact h1.trans (h2.trans (h3.trans h4))
    rw [subst_app]
    exact hφ_lhs.trans (hφ_mid.trans (hT_rhs.symm.subst φ₀))

/-- Iterated General Abstract Chain Rule (including `k = 0`): if $\mathbf{d}^\ell T$ is strongly
differentiable for all $\ell < k$, then $\mathbf{d}^k \phi(T) \equiv \phi(\mathbf{d}^k T)$ and
every $\mathbf{d}^\ell \phi(T)$ ($\ell < k$) is everywhere totally differentiable. -/
theorem iterated_general_abstract_chain_rule_aux {φ₀ : Var → Term}
    (hphiDiff : ∀ v : Var, (φ₀ v).StronglyDiff) (hphiResp : RespectsDiff φ₀)
    {T : Term} (k : ℕ) (hT : ∀ l < k, (T.iteratedTotalDiff l).StronglyDiff) :
    (T.subst φ₀).IteratedTotalDiffDefined k ∧
      (T.subst φ₀).iteratedTotalDiff k ≡ₜ (T.iteratedTotalDiff k).subst φ₀ := by
  induction k with
  | zero =>
    refine ⟨fun _ hl ↦ absurd hl (Nat.not_lt_zero _), ?_⟩
    simpa only [iteratedTotalDiff_zero] using SemanticEquiv.refl _
  | succ k ih =>
    have hTk : ∀ l < k, (T.iteratedTotalDiff l).StronglyDiff :=
      fun l hl ↦ hT l (Nat.lt_succ_of_lt hl)
    obtain ⟨hdef_k, heq_k⟩ := ih hTk
    have hstrong_k : (T.iteratedTotalDiff k).StronglyDiff := hT k (Nat.lt_succ_self k)
    have hstep := general_abstract_chain_rule hphiDiff hphiResp hstrong_k
    have hcongr := SemanticEquiv.totalDiff_congr heq_k
    have hdef_succ : (T.subst φ₀).IteratedTotalDiffDefined (k + 1) := by
      intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt | rfl
      · exact hdef_k l hlt
      · rw [everywhereTotalDiff_congr heq_k]
        exact (hstrong_k.subst hphiDiff).everywhereTotalDiff
    refine ⟨hdef_succ, ?_⟩
    simpa only [iteratedTotalDiff_succ] using hcongr.trans hstep

/-- Iterated General Abstract Chain Rule: for all $k \in \mathbb{N}$ (covering $k = 0$ as well as
$k > 0$), if $\mathbf{d}^\ell T$ is strongly differentiable for all $\ell < k$, then
$\mathbf{d}^k \phi(T) \equiv \phi(\mathbf{d}^k T)$. -/
theorem iterated_general_abstract_chain_rule {φ₀ : Var → Term}
    (hphiDiff : ∀ v : Var, (φ₀ v).StronglyDiff) (hphiResp : RespectsDiff φ₀)
    {T : Term} {k : ℕ}
    (hT : ∀ l < k, (T.iteratedTotalDiff l).StronglyDiff) :
    (T.subst φ₀).iteratedTotalDiff k ≡ₜ (T.iteratedTotalDiff k).subst φ₀ :=
  (iterated_general_abstract_chain_rule_aux hphiDiff hphiResp k hT).2

/-- Substitution map $\phi_0$ defining $T[v|U]$:
maps $v \mapsto U$, $d^k v \mapsto \mathbf{d}^k U$ for $k > 0$, and every other variable $w$ to
$w$. -/
noncomputable def diffSubstMap (v : Var) (U : Term) (w : Var) : Term :=
  by
    classical
    exact if h : ∃ k : ℕ, w = Var.dPow k v then U.iteratedTotalDiff (Nat.find h) else .var w

@[simp]
lemma diffSubstMap_dPow {v : Var} (hv : v.isPrecalc) (U : Term) (k : ℕ) :
    diffSubstMap v U (Var.dPow k v) = U.iteratedTotalDiff k := by
  classical
  have hex : ∃ m : ℕ, Var.dPow k v = Var.dPow m v := ⟨k, rfl⟩
  simp only [diffSubstMap, hex, ↓reduceDIte]
  have hspec : Var.dPow k v = Var.dPow (Nat.find hex) v := Nat.find_spec hex
  have hk := (Var.unique_readability_precalc hv hv hspec).1
  exact congrArg (U.iteratedTotalDiff ·) hk.symm

@[simp]
lemma diffSubstMap_self {v : Var} (hv : v.isPrecalc) (U : Term) :
    diffSubstMap v U v = U := by
  simpa using diffSubstMap_dPow hv U 0

lemma diffSubstMap_of_ne {v : Var} (U : Term) {w : Var} (hw : ∀ k : ℕ, w ≠ Var.dPow k v) :
    diffSubstMap v U w = .var w := by
  classical
  have hnot : ¬ ∃ k : ℕ, w = Var.dPow k v := by
    rintro ⟨k, hk⟩
    exact hw k hk
  simp [diffSubstMap, hnot]

/-- Variable substitution respecting differentials, written $T[v|U]$. -/
noncomputable def diffSubst (T : Term) (v : Var) (U : Term) : Term :=
  T.subst (diffSubstMap v U)

lemma diffSubst_def (T : Term) (v : Var) (U : Term) :
    T.diffSubst v U = T.subst (diffSubstMap v U) := by
  rw [diffSubst]

@[simp]
lemma diffSubst_var (w v : Var) (U : Term) :
    (var w).diffSubst v U = diffSubstMap v U w := by
  simp [diffSubst]

@[simp]
lemma diffSubst_const (r : ℝ) (v : Var) (U : Term) :
    (const r).diffSubst v U = .const r := by
  simp [diffSubst]

@[simp]
lemma diffSubst_app (n : ℕ) (hn : 0 < n) (f : (Fin n → ℝ) → ℝ) (args : Fin n → Term)
    (v : Var) (U : Term) :
    (app n hn f args).diffSubst v U = app n hn f (fun i ↦ (args i).diffSubst v U) := by
  simp [diffSubst]

@[simp]
lemma diffSubst_app1 (f : ℝ → ℝ) (t : Term) (v : Var) (U : Term) :
    (app1 f t).diffSubst v U = app1 f (t.diffSubst v U) := by
  simp [diffSubst]

@[simp]
lemma diffSubst_add (t₁ t₂ : Term) (v : Var) (U : Term) :
    (add t₁ t₂).diffSubst v U = add (t₁.diffSubst v U) (t₂.diffSubst v U) := by
  simp [diffSubst]

@[simp]
lemma diffSubst_mul (t₁ t₂ : Term) (v : Var) (U : Term) :
    (mul t₁ t₂).diffSubst v U = mul (t₁.diffSubst v U) (t₂.diffSubst v U) := by
  simp [diffSubst]

theorem SemanticEquiv.diffSubst {T₁ T₂ : Term} (h : T₁ ≡ₜ T₂) (v : Var) (U : Term) :
    T₁.diffSubst v U ≡ₜ T₂.diffSubst v U := by
  rw [diffSubst_def, diffSubst_def]
  exact SemanticEquiv.subst _ h

/-- For any precalculus variable $v$ and term $U$, `diffSubstMap v U` respects $d$. -/
theorem respectsDiff_diffSubstMap {v : Var} (hv : v.isPrecalc) (U : Term) :
    RespectsDiff (diffSubstMap v U) := by
  intro w
  by_cases hw : ∃ k : ℕ, w = Var.dPow k v
  · obtain ⟨k, rfl⟩ := hw
    have hsucc : (Var.dPow k v).diff = Var.dPow (k + 1) v := rfl
    rw [hsucc, diffSubstMap_dPow hv U (k + 1), diffSubstMap_dPow hv U k, iteratedTotalDiff_succ]
  · have hnot : ∀ k : ℕ, w ≠ Var.dPow k v := fun k hk ↦ hw ⟨k, hk⟩
    have hnot_diff : ∀ k : ℕ, w.diff ≠ Var.dPow k v := by
      intro k hk
      cases k with
      | zero =>
        rw [Var.dPow_zero] at hk
        rw [Var.isPrecalc_def] at hv
        rcases hv with ⟨n, rfl⟩
        exact Var.diff_ne_precalc w n hk
      | succ k =>
        exact hnot k (Var.diff_injective hk)
    rw [diffSubstMap_of_ne U hnot_diff, diffSubstMap_of_ne U hnot]
    exact (totalDiff_var w).symm

/-- If $\mathbf{d}^k U$ is strongly differentiable for every $k \in \mathbb{N}$, then every image
`diffSubstMap v U w` is strongly differentiable. -/
theorem stronglyDiff_diffSubstMap {v : Var} (hv : v.isPrecalc) {U : Term}
    (hU : ∀ k : ℕ, (U.iteratedTotalDiff k).StronglyDiff) (w : Var) :
    (diffSubstMap v U w).StronglyDiff := by
  by_cases hw : ∃ k : ℕ, w = Var.dPow k v
  · obtain ⟨k, rfl⟩ := hw
    rw [diffSubstMap_dPow hv U k]
    exact hU k
  · rw [diffSubstMap_of_ne U (fun k hk ↦ hw ⟨k, hk⟩)]
    exact stronglyDiff_var w

/-- Abstract Chain Rule: if $v$ is a precalculus variable, $\mathbf{d}^k U$ is strongly
differentiable for all $k$, and $T$ is strongly differentiable, then
$\mathbf{d}(T[v|U]) \equiv (\mathbf{d}T)[v|U]$. -/
theorem abstract_chain_rule {v : Var} (hv : v.isPrecalc) {U : Term}
    (hU : ∀ k : ℕ, (U.iteratedTotalDiff k).StronglyDiff) {T : Term} (hT : T.StronglyDiff) :
    (T.diffSubst v U).totalDiff ≡ₜ T.totalDiff.diffSubst v U := by
  rw [diffSubst_def, diffSubst_def]
  exact general_abstract_chain_rule (stronglyDiff_diffSubstMap hv hU)
    (respectsDiff_diffSubstMap hv U) hT

/-- Iterated Abstract Chain Rule: for all $k \in \mathbb{N}$ (covering $k = 0$ as well as
$k > 0$), if $\mathbf{d}^\ell T$ is strongly differentiable for all $\ell < k$, then
$\mathbf{d}^k(T[v|U]) \equiv (\mathbf{d}^k T)[v|U]$. -/
theorem iterated_abstract_chain_rule {v : Var} (hv : v.isPrecalc) {U : Term}
    (hU : ∀ k : ℕ, (U.iteratedTotalDiff k).StronglyDiff) {T : Term} {k : ℕ}
    (hT : ∀ l < k, (T.iteratedTotalDiff l).StronglyDiff) :
    (T.diffSubst v U).iteratedTotalDiff k ≡ₜ (T.iteratedTotalDiff k).diffSubst v U := by
  rw [diffSubst_def, diffSubst_def]
  exact iterated_general_abstract_chain_rule (stronglyDiff_diffSubstMap hv hU)
    (respectsDiff_diffSubstMap hv U) hT

/-- Predicate stating that all function symbols appearing in $T$ are everywhere $C^\infty$
(`ContDiff ℝ ⊤`). -/
def IsSmoothTerm : Term → Prop
  | .var _ => True
  | .const _ => True
  | .app _ _ f args => (∀ i, IsSmoothTerm (args i)) ∧ ContDiff ℝ ⊤ f

@[simp]
lemma isSmoothTerm_var (v : Var) : (var v).IsSmoothTerm := by
  simp [IsSmoothTerm]

@[simp]
lemma isSmoothTerm_const (r : ℝ) : (const r).IsSmoothTerm := by
  simp [IsSmoothTerm]

lemma isSmoothTerm_app_iff {n : ℕ} {hn : 0 < n} {f : (Fin n → ℝ) → ℝ} {args : Fin n → Term} :
    (app n hn f args).IsSmoothTerm ↔ (∀ i, (args i).IsSmoothTerm) ∧ ContDiff ℝ ⊤ f := by
  rw [IsSmoothTerm]

/-- Every smooth term is strongly differentiable. -/
theorem IsSmoothTerm.stronglyDiff {T : Term} (h : T.IsSmoothTerm) : T.StronglyDiff := by
  induction T with
  | var v => exact stronglyDiff_var v
  | const r => exact stronglyDiff_const r
  | app n hn f args ih =>
    rw [isSmoothTerm_app_iff] at h
    rw [stronglyDiff_app_iff]
    exact ⟨fun i ↦ ih i (h.1 i), fun s ↦ (h.2.differentiable (by simp)).differentiableAt⟩

/-- Smoothness of unary function applications. -/
theorem isSmoothTerm_app1 {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) {T : Term} (hT : T.IsSmoothTerm) :
    (app1 f T).IsSmoothTerm := by
  rw [app1_def, isSmoothTerm_app_iff]
  refine ⟨fun _ ↦ hT, ?_⟩
  exact hf.comp (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0)

/-- Smoothness of term addition. -/
theorem isSmoothTerm_add {T₁ T₂ : Term} (h₁ : T₁.IsSmoothTerm) (h₂ : T₂.IsSmoothTerm) :
    (add T₁ T₂).IsSmoothTerm := by
  rw [add_def, isSmoothTerm_app_iff]
  refine ⟨fun i ↦ by fin_cases i <;> assumption, ?_⟩
  rw [addFn_def]
  exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).add (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)

/-- Smoothness of term multiplication. -/
theorem isSmoothTerm_mul {T₁ T₂ : Term} (h₁ : T₁.IsSmoothTerm) (h₂ : T₂.IsSmoothTerm) :
    (mul T₁ T₂).IsSmoothTerm := by
  rw [mul_def, isSmoothTerm_app_iff]
  refine ⟨fun i ↦ by fin_cases i <;> assumption, ?_⟩
  rw [mulFn_def]
  exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).mul (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)

/-- Smoothness of finite list sums. -/
theorem isSmoothTerm_sumList {L : List Term} (hL : ∀ T ∈ L, T.IsSmoothTerm) :
    (sumList L).IsSmoothTerm := by
  induction L with
  | nil => simpa only [sumList_nil] using isSmoothTerm_const 0
  | cons t ts ih =>
    cases ts with
    | nil => simpa only [sumList_singleton] using hL t (by simp)
    | cons u us =>
      rw [sumList_cons_cons]
      exact isSmoothTerm_add (hL t (by simp)) (ih fun s hs ↦ hL s (by simp [hs]))

/-- Smoothness of finite indexed sums. -/
theorem isSmoothTerm_sum {m : ℕ} {Ts : Fin m → Term} (hTs : ∀ i, (Ts i).IsSmoothTerm) :
    (sum m Ts).IsSmoothTerm := by
  rw [sum_def]
  refine isSmoothTerm_sumList fun T hT ↦ ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hT
  exact hTs i

/-- Smooth evaluation of any smooth term along any smooth assignment family. -/
theorem IsSmoothTerm.contDiff_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Term} (hT : T.IsSmoothTerm) {φ : E → Assignment}
    (hφ : ∀ v : Var, ContDiff ℝ ⊤ (fun y ↦ φ y v)) :
    ContDiff ℝ ⊤ (fun y ↦ T.eval (φ y)) := by
  induction T with
  | var v => simpa only [eval_var] using hφ v
  | const r => simpa only [eval_const] using contDiff_const
  | app n hn f args ih =>
    rw [isSmoothTerm_app_iff] at hT
    simp only [eval_app]
    exact hT.2.comp (contDiff_pi.mpr fun i ↦ ih i (hT.1 i))

/-- Formal partial derivatives preserve smoothness (`IsSmoothTerm`). -/
theorem IsSmoothTerm.partialDeriv {T : Term} (hT : T.IsSmoothTerm) (w : Var) :
    (T.partialDeriv w).IsSmoothTerm := by
  by_cases h : T.ofv = []
  · simp [partialDeriv_of_ofv_eq_nil h]
  · simp only [partialDeriv_of_ofv_ne_nil h, isSmoothTerm_app_iff]
    refine ⟨fun _ ↦ isSmoothTerm_var _, ?_⟩
    let F : (Fin T.ofv.length → ℝ) × ℝ → ℝ :=
      fun p ↦ T.eval (Function.update (assignOfList T.ofv p.1) w p.2)
    have hF : ContDiff ℝ ⊤ F := by
      refine hT.contDiff_eval fun v ↦ ?_
      by_cases hvw : v = w
      · subst hvw
        simpa using contDiff_snd
      · by_cases hvmem : v ∈ T.ofv
        · have heq : (fun p : (Fin T.ofv.length → ℝ) × ℝ ↦
              Function.update (assignOfList T.ofv p.1) w p.2 v) =
              fun p ↦ p.1 ⟨T.ofv.idxOf v, List.idxOf_lt_length_of_mem hvmem⟩ := by
            ext p
            simp [Function.update_of_ne hvw, hvmem]
          rw [heq]
          exact (contDiff_apply ℝ (fun _ : Fin T.ofv.length ↦ ℝ) _).comp contDiff_fst
        · have heq : (fun p : (Fin T.ofv.length → ℝ) × ℝ ↦
              Function.update (assignOfList T.ofv p.1) w p.2 v) = fun _ ↦ 0 := by
            ext p
            simp [Function.update_of_ne hvw, hvmem]
          rw [heq]
          exact contDiff_const
    have hg : ContDiff ℝ ⊤ (fun r : Fin T.ofv.length → ℝ ↦ assignOfList T.ofv r w) := by
      by_cases hwmem : w ∈ T.ofv
      · have heq : (fun r : Fin T.ofv.length → ℝ ↦ assignOfList T.ofv r w) =
            fun r ↦ r ⟨T.ofv.idxOf w, List.idxOf_lt_length_of_mem hwmem⟩ := by
          ext r
          simp [hwmem]
        rw [heq]
        exact contDiff_apply ℝ (fun _ : Fin T.ofv.length ↦ ℝ) _
      · have heq : (fun r : Fin T.ofv.length → ℝ ↦ assignOfList T.ofv r w) = fun _ ↦ 0 := by
          ext r
          simp [hwmem]
        rw [heq]
        exact contDiff_const
    have hder : ContDiff ℝ ⊤ (fun r : Fin T.ofv.length → ℝ ↦
        fderiv ℝ (fun t ↦ F (r, t)) (assignOfList T.ofv r w) 1) :=
      ContDiff.fderiv_apply (f := fun r t ↦ F (r, t)) hF hg contDiff_const le_top
    have heq_der : (fun r : Fin T.ofv.length → ℝ ↦
        partialDerivVal T w (assignOfList T.ofv r)) =
        (fun r : Fin T.ofv.length → ℝ ↦
          fderiv ℝ (fun t ↦ F (r, t)) (assignOfList T.ofv r w) 1) := by
      ext r
      have hdiff : DifferentiableAt ℝ (fun t ↦ F (r, t)) (assignOfList T.ofv r w) :=
        hT.stronglyDiff.everywhereTotalDiff w (assignOfList T.ofv r)
      have hfderiv : fderiv ℝ (fun t ↦ F (r, t)) (assignOfList T.ofv r w) 1 =
          deriv (fun t ↦ F (r, t)) (assignOfList T.ofv r w) := by
        have hd := hdiff.hasDerivAt.hasFDerivAt
        rw [hd.fderiv]
        simp
      rw [partialDerivVal_def]
      exact hfderiv.symm
    rw [heq_der]
    exact hder

/-- Total differentiation preserves smoothness (`IsSmoothTerm`). -/
theorem IsSmoothTerm.totalDiff {T : Term} (hT : T.IsSmoothTerm) : T.totalDiff.IsSmoothTerm := by
  rw [totalDiff_def]
  exact isSmoothTerm_sum fun i ↦ isSmoothTerm_mul (hT.partialDeriv T.ofv[i]) (isSmoothTerm_var _)

/-- Iterated total differentials of any smooth term are smooth and hence strongly differentiable
at every order $k \in \mathbb{N}$. -/
theorem IsSmoothTerm.iteratedTotalDiff {T : Term} (hT : T.IsSmoothTerm) (k : ℕ) :
    (T.iteratedTotalDiff k).IsSmoothTerm ∧ (T.iteratedTotalDiff k).StronglyDiff := by
  induction k with
  | zero =>
    rw [iteratedTotalDiff_zero]
    exact ⟨hT, hT.stronglyDiff⟩
  | succ k ih =>
    rw [iteratedTotalDiff_succ]
    exact ⟨ih.1.totalDiff, ih.1.totalDiff.stronglyDiff⟩

end Term

end Papers.arxiv_2211_04578
