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
public import Papers.arxiv_2211_04578.FinpartitionSucc

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring

/-!
# Faà di Bruno's Formula via Iterated Differentials

This module formalizes Section 3 of Samuel Allen Alexander, *Formal differential variables and an
abstract chain rule* (`arXiv:2211.04578`, `faa.tex:239-297`).

## Main declarations

- `Papers.arxiv_2211_04578.Term.faaTerm`, `Papers.arxiv_2211_04578.Term.faaSum`: the
  combinatorial partition term $I(\pi) = f^{(|\pi|)}(x) \prod_{B \in \pi} d^{|B|} x$ and the sum
  $\sum_{\pi \in \Pi_n} I(\pi)$ over `Finpartition (Finset.univ : Finset (Fin n))`.
- `Papers.arxiv_2211_04578.Term.iteratedTotalDiff_app1_eq_sum_finpartition`: inductive identity
  $\mathbf{d}^n(f(x)) \equiv \sum_{\pi \in \Pi_n} I(\pi)$ for $n$-times continuously
  differentiable $f : \mathbb{R} \to \mathbb{R}$.
- `Papers.arxiv_2211_04578.Term.faaRemainder`,
  `Papers.arxiv_2211_04578.Term.iteratedTotalDiff_app1_eq_main_add_remainder`,
  `Papers.arxiv_2211_04578.Term.eval_faaRemainder_eq_zero`: repaired Section 3 decomposition
  $\mathbf{d}^m(g(x)) \equiv g^{(m)}(x)\,(dx)^m + o$ where the higher-order remainder $o$
  vanishes whenever all $d^j x$ ($j \ge 2$) evaluate to $0$.
- `Papers.arxiv_2211_04578.Term.faaDiBruno_via_abstractChainRule`,
  `Papers.arxiv_2211_04578.Term.faaDiBruno_finpartition`: combinatorial Faà di Bruno formula
  $(f \circ g)^{(n)}(x) = \sum_{\pi \in \Pi_n} f^{(|\pi|)}(g(x)) \prod_{B \in \pi} g^{(|B|)}(x)$,
  proved both via the Iterated Abstract Chain Rule (`iterated_abstract_chain_rule`) and at sharp
  finite $C^n$ regularity.
-/

public section

namespace Papers.arxiv_2211_04578

namespace Term

private lemma finset_univ_finpartition_zero_eq
    (π : Finpartition (Finset.univ : Finset (Fin 0))) :
    π = (Finpartition.empty (Finset (Fin 0))).copy Finset.univ_eq_empty.symm := by
  ext B
  have hparts : π.parts = ∅ := Finpartition.parts_eq_empty_iff.mpr Finset.univ_eq_empty
  simp [hparts]

private lemma sum_finpartition_zero (g : Finpartition (Finset.univ : Finset (Fin 0)) → ℝ) :
    (∑ π : Finpartition (Finset.univ : Finset (Fin 0)), g π) =
      g ((Finpartition.empty (Finset (Fin 0))).copy Finset.univ_eq_empty.symm) := by
  have huniv :
      (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 0)))) =
        {(Finpartition.empty (Finset (Fin 0))).copy Finset.univ_eq_empty.symm} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    exact ⟨Finset.mem_univ _, fun π _ ↦ finset_univ_finpartition_zero_eq π⟩
  rw [huniv, Finset.sum_singleton]

/-- Partition summand $I(\pi) = f^{(|\pi|)}(x) \prod_{B \in \pi} d^{|B|} x$. -/
noncomputable def faaTerm (f : ℝ → ℝ) (v : Var) {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) : Term :=
  Term.mul (Term.app1 (iteratedDeriv π.parts.card f) (.var v))
    (Term.prodList (π.parts.toList.map fun B ↦ .var (Var.dPow B.card v)))

lemma faaTerm_def (f : ℝ → ℝ) (v : Var) {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    faaTerm f v π =
      Term.mul (Term.app1 (iteratedDeriv π.parts.card f) (.var v))
        (Term.prodList (π.parts.toList.map fun B ↦ .var (Var.dPow B.card v))) := by
  rw [faaTerm]

@[simp]
theorem eval_faaTerm (f : ℝ → ℝ) (v : Var) {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (s : Assignment) :
    (faaTerm f v π).eval s =
      iteratedDeriv π.parts.card f (s v) * ∏ B ∈ π.parts, s (Var.dPow B.card v) := by
  simp only [faaTerm_def, eval_mul, eval_app1, eval_var, eval_prodList, List.map_map,
    Function.comp_def]
  congr 1
  rw [← List.prod_toFinset _ π.parts.nodup_toList, Finset.toList_toFinset]

/-- Sum of partition terms $\sum_{\pi \in \Pi_n} I(\pi)$. -/
noncomputable def faaSum (f : ℝ → ℝ) (v : Var) (n : ℕ) : Term :=
  Term.sumList ((Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).toList.map
    (faaTerm f v))

lemma faaSum_def (f : ℝ → ℝ) (v : Var) (n : ℕ) :
    faaSum f v n =
      Term.sumList
        ((Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).toList.map
          (faaTerm f v)) := by
  rw [faaSum]

@[simp]
theorem eval_faaSum (f : ℝ → ℝ) (v : Var) (n : ℕ) (s : Assignment) :
    (faaSum f v n).eval s =
      ∑ π : Finpartition (Finset.univ : Finset (Fin n)), (faaTerm f v π).eval s := by
  simp only [faaSum_def, eval_sumList, List.map_map, Function.comp_def]
  rw [← List.sum_toFinset _ Finset.univ.nodup_toList, Finset.toList_toFinset]

private lemma everywhereTotalDiff_faaTerm {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f)
    (v : Var) (Q : Finpartition (Finset.univ : Finset (Fin n))) :
    (faaTerm f v Q).EverywhereTotalDiff := by
  rw [faaTerm_def]
  refine everywhereTotalDiff_mul ?_ ?_
  · intro w s
    have hcard : Q.parts.card ≤ n := by
      simpa using Q.card_parts_le_card
    have hd : Differentiable ℝ (iteratedDeriv Q.parts.card f) :=
      hf.differentiable_iteratedDeriv Q.parts.card (by exact_mod_cast Nat.lt_succ_of_le hcard)
    rw [app1_def]
    exact (partialDeriv_app_equiv_wrt Nat.zero_lt_one (fun r ↦ iteratedDeriv Q.parts.card f (r 0))
      (fun _ ↦ .var v) w (fun _ ↦ everywhereDiffWrt_var v w)
      (fun t ↦ hd.differentiableAt.comp _ (differentiableAt_apply 0 _))).1 s
  · refine everywhereTotalDiff_prodList fun T hT ↦ ?_
    obtain ⟨B, _, rfl⟩ := List.mem_map.mp hT
    exact everywhereTotalDiff_var _

private lemma eval_totalDiff_faaTerm {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f)
    (v : Var) (Q : Finpartition (Finset.univ : Finset (Fin n))) (s : Assignment) :
    (faaTerm f v Q).totalDiff.eval s =
      (faaTerm f v (insertZeroSingleton Q)).eval s +
        ∑ B : Q.parts, (faaTerm f v (insertZeroInto Q B.1 B.2)).eval s := by
  have hcard : Q.parts.card ≤ n := by
    simpa using Q.card_parts_le_card
  have hdiff : Differentiable ℝ (iteratedDeriv Q.parts.card f) :=
    hf.differentiable_iteratedDeriv Q.parts.card (by exact_mod_cast Nat.lt_succ_of_le hcard)
  have hleft_etd : (app1 (iteratedDeriv Q.parts.card f) (.var v)).EverywhereTotalDiff := by
    intro w t
    rw [app1_def]
    exact (partialDeriv_app_equiv_wrt Nat.zero_lt_one
      (fun r ↦ iteratedDeriv Q.parts.card f (r 0)) (fun _ ↦ .var v) w
      (fun _ ↦ everywhereDiffWrt_var v w)
      (fun u ↦ hdiff.differentiableAt.comp _ (differentiableAt_apply 0 _))).1 t
  have hright_etd :
      (prodList (Q.parts.toList.map fun B ↦ .var (Var.dPow B.card v))).EverywhereTotalDiff := by
    refine everywhereTotalDiff_prodList fun T hT ↦ ?_
    obtain ⟨B, _, rfl⟩ := List.mem_map.mp hT
    exact everywhereTotalDiff_var _
  have hmul := totalDiff_mul hleft_etd hright_etd s
  rw [faaTerm_def]
  rw [hmul, eval_add, eval_mul, eval_mul,
    totalDiff_app1 (fun t ↦ hdiff.differentiableAt) (everywhereTotalDiff_var v) s,
    eval_mul, eval_app1, totalDiff_var v s, eval_var,
    eval_prodList, List.map_map, Function.comp_def,
    eval_totalDiff_prodList_finset Q.parts (fun B ↦ .var (Var.dPow B.card v))
      (fun _ _ ↦ everywhereTotalDiff_var _) s,
    eval_app1, eval_var]
  simp only [eval_var]
  have hprod : (Q.parts.toList.map (fun B ↦ s (Var.dPow B.card v))).prod =
      ∏ B ∈ Q.parts, s (Var.dPow B.card v) := by
    rw [← List.prod_toFinset _ Q.parts.nodup_toList, Finset.toList_toFinset]
  have hderiv : deriv (iteratedDeriv Q.parts.card f) (s v) =
      iteratedDeriv (Q.parts.card + 1) f (s v) := by
    rw [iteratedDeriv_succ]
  rw [hprod, hderiv]
  have hterm1 : (faaTerm f v (insertZeroSingleton Q)).eval s =
      iteratedDeriv (Q.parts.card + 1) f (s v) * s v.diff *
        ∏ B ∈ Q.parts, s (Var.dPow B.card v) := by
    rw [eval_faaTerm, card_insertZeroSingleton,
      prod_insertZeroSingleton Q (fun k ↦ s (Var.dPow k v))]
    simp only [Var.dPow_succ, Var.dPow_zero]
    ring
  have hsum_terms : (∑ B : Q.parts, (faaTerm f v (insertZeroInto Q B.1 B.2)).eval s) =
      iteratedDeriv Q.parts.card f (s v) *
        ∑ B ∈ Q.parts,
          (Term.var (Var.dPow B.card v)).totalDiff.eval s *
            ∏ C ∈ Q.parts.erase B, s (Var.dPow C.card v) := by
    rw [Finset.mul_sum, ← Finset.sum_coe_sort Q.parts]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [eval_faaTerm, card_insertZeroInto Q B.1 B.2,
      prod_insertZeroInto Q B.1 B.2 (fun k ↦ s (Var.dPow k v)),
      totalDiff_var (Var.dPow B.1.card v) s, eval_var]
    have hdiff_pow : (Var.dPow B.1.card v).diff = Var.dPow (B.1.card + 1) v := rfl
    rw [hdiff_pow]
  rw [hterm1, hsum_terms]

/-- Inductive Faà di Bruno term identity: for any `n : ℕ` and `ContDiff ℝ n f`,
$\mathbf{d}^n(f(v)) \equiv \sum_{\pi \in \Pi_n} I(\pi)$. -/
theorem iteratedTotalDiff_app1_eq_sum_finpartition (n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ n f)
    (v : Var) :
    (app1 f (.var v)).iteratedTotalDiff n ≡ₜ faaSum f v n := by
  induction n with
  | zero =>
    intro s
    rw [iteratedTotalDiff_zero, eval_app1, eval_var, eval_faaSum, sum_finpartition_zero,
      eval_faaTerm]
    have hemp : ((Finpartition.empty (Finset (Fin 0))).copy Finset.univ_eq_empty.symm).parts = ∅ :=
      Finpartition.parts_eq_empty_iff.mpr Finset.univ_eq_empty
    rw [hemp, Finset.card_empty, Finset.prod_empty, mul_one, iteratedDeriv_zero]
  | succ n ih =>
    have hfn : ContDiff ℝ n f := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have hstep := SemanticEquiv.totalDiff_congr (ih hfn)
    rw [iteratedTotalDiff_succ]
    refine hstep.trans fun s ↦ ?_
    rw [faaSum_def]
    have hL : ∀ T ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).toList.map
        (faaTerm f v), T.EverywhereTotalDiff := by
      intro T hT
      obtain ⟨Q, _, rfl⟩ := List.mem_map.mp hT
      exact everywhereTotalDiff_faaTerm hf v Q
    rw [totalDiff_sumList hL s, eval_sumList, List.map_map, List.map_map]
    simp only [Function.comp_def]
    rw [← List.sum_toFinset _ Finset.univ.nodup_toList, Finset.toList_toFinset]
    have hsum_eq :
        (∑ Q : Finpartition (Finset.univ : Finset (Fin n)), (faaTerm f v Q).totalDiff.eval s) =
        ∑ Q : Finpartition (Finset.univ : Finset (Fin n)),
          ((faaTerm f v (insertZeroSingleton Q)).eval s +
            ∑ B : Q.parts, (faaTerm f v (insertZeroInto Q B.1 B.2)).eval s) :=
      Finset.sum_congr rfl fun Q _ ↦ eval_totalDiff_faaTerm hf v Q s
    rw [hsum_eq]
    have hequiv :
        (∑ Q : Finpartition (Finset.univ : Finset (Fin n)),
          ((faaTerm f v (insertZeroSingleton Q)).eval s +
            ∑ B : Q.parts, (faaTerm f v (insertZeroInto Q B.1 B.2)).eval s)) =
        ∑ x : (Q : Finpartition (Finset.univ : Finset (Fin n))) × Option Q.parts,
          (faaTerm f v (finpartitionSuccEquiv n x)).eval s := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      rw [Fintype.sum_option]
      simp only [finpartitionSuccEquiv_none, finpartitionSuccEquiv_some]
    rw [hequiv, eval_faaSum]
    exact Fintype.sum_equiv (finpartitionSuccEquiv n) _ _ fun _ ↦ rfl

/-- Higher-order remainder term $o$ in $\mathbf{d}^m(g(x)) \equiv g^{(m)}(x)\,(dx)^m + o$:
sum of $I(\pi)$ over all partitions $\pi \ne \bot$ of `Fin m`. -/
noncomputable def faaRemainder (g : ℝ → ℝ) (v : Var) (m : ℕ) : Term :=
  Term.sumList
    (((Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).erase ⊥).toList.map
      (faaTerm g v))

lemma faaRemainder_def (g : ℝ → ℝ) (v : Var) (m : ℕ) :
    faaRemainder g v m =
      Term.sumList
        (((Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).erase ⊥).toList.map
          (faaTerm g v)) := by
  rw [faaRemainder]

@[simp]
theorem eval_faaRemainder (g : ℝ → ℝ) (v : Var) (m : ℕ) (s : Assignment) :
    (faaRemainder g v m).eval s =
      ∑ π ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).erase ⊥,
        (faaTerm g v π).eval s := by
  simp only [faaRemainder_def, eval_sumList, List.map_map, Function.comp_def]
  rw [← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]

private lemma eval_faaTerm_bot (g : ℝ → ℝ) (v : Var) (m : ℕ) (s : Assignment) :
    (faaTerm g v (⊥ : Finpartition (Finset.univ : Finset (Fin m)))).eval s =
      iteratedDeriv m g (s v) * (s v.diff) ^ m := by
  rw [eval_faaTerm, Finpartition.card_bot, Finset.card_fin, Finpartition.parts_bot,
    Finset.prod_map]
  simp [Var.dPow_succ, Var.dPow_zero]

private lemma exists_card_ge_two_of_ne_bot {m : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin m))} (hπ : π ≠ ⊥) :
    ∃ B ∈ π.parts, 2 ≤ B.card := by
  by_contra h
  push Not at h
  apply hπ
  ext B
  rw [Finpartition.mem_bot_iff]
  constructor
  · intro hB
    have hne : B.Nonempty := π.nonempty_of_mem_parts hB
    have hle1 : B.card ≤ 1 := Nat.lt_succ_iff.mp (h B hB)
    have hcard1 : B.card = 1 := le_antisymm hle1 hne.card_pos
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1
    exact ⟨a, Finset.mem_univ a, rfl⟩
  · rintro ⟨a, _, rfl⟩
    obtain ⟨B, hB, haB⟩ := π.exists_mem (Finset.mem_univ a)
    have hne : B.Nonempty := π.nonempty_of_mem_parts hB
    have hle1 : B.card ≤ 1 := Nat.lt_succ_iff.mp (h B hB)
    have hcard1 : B.card = 1 := le_antisymm hle1 hne.card_pos
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hcard1
    have hba : a = b := Finset.mem_singleton.mp haB
    subst hba
    exact hB

/-- Repaired remainder decomposition: $\mathbf{d}^m(g(x)) \equiv g^{(m)}(x)\,(dx)^m + o$. -/
theorem iteratedTotalDiff_app1_eq_main_add_remainder (m : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ m g)
    (v : Var) :
    (app1 g (.var v)).iteratedTotalDiff m ≡ₜ
      Term.add (Term.mul (Term.app1 (iteratedDeriv m g) (.var v)) (Term.prod m fun _ ↦ .var v.diff))
        (faaRemainder g v m) := by
  refine (iteratedTotalDiff_app1_eq_sum_finpartition m hg v).trans fun s ↦ ?_
  rw [eval_faaSum, eval_add, eval_mul, eval_app1, eval_var, eval_prod, eval_faaRemainder]
  simp only [eval_var, Finset.prod_const, Finset.card_fin]
  rw [← eval_faaTerm_bot g v m s, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⊥)]

/-- The higher-order remainder $o$ evaluates to $0$ whenever every $d^j x$ ($j \ge 2$) evaluates
to $0$. -/
theorem eval_faaRemainder_eq_zero (g : ℝ → ℝ) (v : Var) (m : ℕ) {s : Assignment}
    (hs : ∀ j : ℕ, 2 ≤ j → s (Var.dPow j v) = 0) :
    (faaRemainder g v m).eval s = 0 := by
  rw [eval_faaRemainder]
  refine Finset.sum_eq_zero fun π hπ ↦ ?_
  obtain ⟨B, hB, hcard⟩ := exists_card_ge_two_of_ne_bot (Finset.mem_erase.mp hπ).1
  rw [eval_faaTerm]
  have hzero : (∏ C ∈ π.parts, s (Var.dPow C.card v)) = 0 :=
    Finset.prod_eq_zero hB (hs B.card hcard)
  rw [hzero, mul_zero]

/-- Evaluating $\mathbf{d}^m(g(v))$ when $s(d^j v) = 0$ for all $j \ge 2$ gives
$g^{(m)}(s(v)) \cdot s(dv)^m$. -/
theorem eval_iteratedTotalDiff_app1_of_higher_diff_zero (m : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ m g)
    (v : Var) {s : Assignment} (hs : ∀ j : ℕ, 2 ≤ j → s (Var.dPow j v) = 0) :
    ((app1 g (.var v)).iteratedTotalDiff m).eval s = iteratedDeriv m g (s v) * (s v.diff) ^ m := by
  rw [iteratedTotalDiff_app1_eq_main_add_remainder m hg v s, eval_add, eval_mul, eval_app1,
    eval_var, eval_prod]
  simp only [eval_var, Finset.prod_const, Finset.card_fin]
  rw [eval_faaRemainder_eq_zero g v m hs, add_zero]

private noncomputable def unitAssign (v : Var) (x : ℝ) : Assignment :=
  fun w ↦ if w = v then x else if w = v.diff then 1 else 0

private lemma unitAssign_self (v : Var) (x : ℝ) : unitAssign v x v = x := by
  simp [unitAssign]

private lemma unitAssign_diff (v : Var) (x : ℝ) : unitAssign v x v.diff = 1 := by
  have hne : v.diff ≠ v := fun h ↦ by
    have := congrArg Var.order h
    simp at this
  simp [unitAssign, hne]

private lemma unitAssign_dPow_ge_two (v : Var) (x : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    unitAssign v x (Var.dPow j v) = 0 := by
  have hne1 : Var.dPow j v ≠ v := fun h ↦ by
    have := congrArg Var.order h
    simp only [Var.order_dPow] at this
    omega
  have hne2 : Var.dPow j v ≠ v.diff := fun h ↦ by
    have := congrArg Var.order h
    simp only [Var.order_dPow, Var.order_diff] at this
    omega
  simp [unitAssign, hne1, hne2]

/-- Combinatorial Faà di Bruno formula proved directly from the Iterated Abstract Chain Rule
(`iterated_abstract_chain_rule`) for smooth functions `ContDiff ℝ ⊤`. -/
theorem faaDiBruno_via_abstractChainRule (n : ℕ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) (x : ℝ) :
    iteratedDeriv n (f ∘ g) x =
      ∑ π : Finpartition (Finset.univ : Finset (Fin n)),
        iteratedDeriv π.parts.card f (g x) * ∏ B ∈ π.parts, iteratedDeriv B.card g x := by
  let v : Var := .precalc 0
  have hv : v.isPrecalc := Var.isPrecalc_precalc 0
  let T : Term := app1 f (.var v)
  let U : Term := app1 g (.var v)
  have hT_smooth : T.IsSmoothTerm := isSmoothTerm_app1 hf (isSmoothTerm_var v)
  have hU_smooth : U.IsSmoothTerm := isSmoothTerm_app1 hg (isSmoothTerm_var v)
  have hT : ∀ l < n, (T.iteratedTotalDiff l).StronglyDiff :=
    fun l _ ↦ (hT_smooth.iteratedTotalDiff l).2
  have hU : ∀ k : ℕ, (U.iteratedTotalDiff k).StronglyDiff :=
    fun k ↦ (hU_smooth.iteratedTotalDiff k).2
  let s : Assignment := unitAssign v x
  have hs_self : s v = x := unitAssign_self v x
  have hs_diff : s v.diff = 1 := unitAssign_diff v x
  have hs_hi : ∀ j : ℕ, 2 ≤ j → s (Var.dPow j v) = 0 := fun j hj ↦ unitAssign_dPow_ge_two v x hj
  have hcomp_eq : T.diffSubst v U ≡ₜ app1 (f ∘ g) (.var v) := by
    intro t
    simp [T, U, hv]
  have hLHS : ((T.diffSubst v U).iteratedTotalDiff n).eval s = iteratedDeriv n (f ∘ g) x := by
    rw [SemanticEquiv.iteratedTotalDiff_congr n hcomp_eq s,
      eval_iteratedTotalDiff_app1_of_higher_diff_zero n ((hf.comp hg).of_le le_top) v hs_hi,
      hs_self, hs_diff, one_pow, mul_one]
  cases n with
  | zero =>
    rw [sum_finpartition_zero]
    simp
  | succ m =>
    have hchain := iterated_abstract_chain_rule hv hU hT
    have hTsum := iteratedTotalDiff_app1_eq_sum_finpartition (m + 1) (hf.of_le le_top) v
    have hRHS_eq : ((T.diffSubst v U).iteratedTotalDiff (m + 1)).eval s =
        ((faaSum f v (m + 1)).diffSubst v U).eval s := by
      rw [hchain s, SemanticEquiv.diffSubst hTsum v U s]
    rw [← hLHS, hRHS_eq, faaSum_def, diffSubst_def, subst_sumList, List.map_map, eval_sumList,
      List.map_map]
    simp only [Function.comp_def]
    rw [← List.sum_toFinset _ Finset.univ.nodup_toList, Finset.toList_toFinset]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [faaTerm_def, subst_mul, eval_mul, subst_app1, subst_var, diffSubstMap_self hv U,
      eval_app1, show U.eval s = g x by simp [U, hs_self],
      subst_prodList, List.map_map, eval_prodList, List.map_map]
    simp only [Function.comp_def]
    rw [← List.prod_toFinset _ π.parts.nodup_toList, Finset.toList_toFinset]
    congr 1
    refine Finset.prod_congr rfl fun B _ ↦ ?_
    rw [subst_var, diffSubstMap_dPow hv U B.card,
      eval_iteratedTotalDiff_app1_of_higher_diff_zero B.card (hg.of_le le_top) v hs_hi,
      hs_self, hs_diff, one_pow, mul_one]

/-- Combinatorial Faà di Bruno formula at sharp finite $C^n$ regularity:
for any $n \in \mathbb{N}$ and $C^n$ functions $f, g : \mathbb{R} \to \mathbb{R}$,
$(f \circ g)^{(n)}(x) = \sum_{\pi \in \Pi_n} f^{(|\pi|)}(g(x)) \prod_{B \in \pi} g^{(|B|)}(x)$. -/
theorem faaDiBruno_finpartition (n : ℕ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (x : ℝ) :
    iteratedDeriv n (f ∘ g) x =
      ∑ π : Finpartition (Finset.univ : Finset (Fin n)),
        iteratedDeriv π.parts.card f (g x) * ∏ B ∈ π.parts, iteratedDeriv B.card g x := by
  suffices h : ∀ m : ℕ, m ≤ n → ∀ y : ℝ,
      iteratedDeriv m (f ∘ g) y =
        ∑ π : Finpartition (Finset.univ : Finset (Fin m)),
          iteratedDeriv π.parts.card f (g y) * ∏ B ∈ π.parts, iteratedDeriv B.card g y from
    h n le_rfl x
  intro m hm
  induction m with
  | zero =>
    intro y
    rw [sum_finpartition_zero]
    simp
  | succ m ih =>
    intro y
    have hmn : m ≤ n := Nat.le_of_succ_le hm
    have hfun : iteratedDeriv m (f ∘ g) = fun t ↦
        ∑ Q : Finpartition (Finset.univ : Finset (Fin m)),
          iteratedDeriv Q.parts.card f (g t) * ∏ B ∈ Q.parts, iteratedDeriv B.card g t :=
      funext (ih hmn)
    rw [iteratedDeriv_succ, hfun]
    have h1n : 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ m) hm)
    have hg1 : ContDiff ℝ (1 : ℕ) g := hg.of_le (by exact_mod_cast h1n)
    have hdg : DifferentiableAt ℝ g y := (hg1.differentiable (by simp)).differentiableAt
    have hderiv_each : ∀ Q : Finpartition (Finset.univ : Finset (Fin m)),
        HasDerivAt
          (fun t ↦ iteratedDeriv Q.parts.card f (g t) * ∏ B ∈ Q.parts, iteratedDeriv B.card g t)
          (iteratedDeriv (Q.parts.card + 1) f (g y) * deriv g y *
              ∏ B ∈ Q.parts, iteratedDeriv B.card g y +
            iteratedDeriv Q.parts.card f (g y) *
              ∑ B ∈ Q.parts, iteratedDeriv (B.card + 1) g y *
                ∏ C ∈ Q.parts.erase B, iteratedDeriv C.card g y)
          y := by
      intro Q
      have hcard_le : Q.parts.card ≤ m := by simpa using Q.card_parts_le_card
      have hfQ : DifferentiableAt ℝ (iteratedDeriv Q.parts.card f) (g y) :=
        (hf.differentiable_iteratedDeriv Q.parts.card
          (by exact_mod_cast Nat.lt_of_le_of_lt hcard_le hm)).differentiableAt
      have hcomp : HasDerivAt (fun t ↦ iteratedDeriv Q.parts.card f (g t))
          (iteratedDeriv (Q.parts.card + 1) f (g y) * deriv g y) y := by
        rw [iteratedDeriv_succ]
        exact (hfQ.hasDerivAt).comp y hdg.hasDerivAt
      have hprod_deriv : ∀ S : Finset (Finset (Fin m)),
          (∀ B ∈ S, B.card ≤ m) →
          HasDerivAt (fun t ↦ ∏ B ∈ S, iteratedDeriv B.card g t)
            (∑ B ∈ S, iteratedDeriv (B.card + 1) g y *
              ∏ C ∈ S.erase B, iteratedDeriv C.card g y) y := by
        intro S
        classical
        induction S using Finset.induction_on with
        | empty =>
          intro _
          simpa using hasDerivAt_const y (1 : ℝ)
        | insert a S ha ihS =>
          intro hS
          have hlt : a.card < n := Nat.lt_of_le_of_lt (hS a (Finset.mem_insert_self _ _)) hm
          have hga : HasDerivAt (fun t ↦ iteratedDeriv a.card g t)
              (iteratedDeriv (a.card + 1) g y) y := by
            rw [iteratedDeriv_succ]
            exact (hg.differentiable_iteratedDeriv a.card (by exact_mod_cast hlt)).differentiableAt
              |>.hasDerivAt
          have hS' := ihS fun B hB ↦ hS B (Finset.mem_insert_of_mem hB)
          have hmul := hga.mul hS'
          have heq_fun : (fun t ↦ ∏ B ∈ insert a S, iteratedDeriv B.card g t) =
              fun t ↦ iteratedDeriv a.card g t * ∏ B ∈ S, iteratedDeriv B.card g t := by
            ext t
            rw [Finset.prod_insert ha]
          rw [heq_fun]
          refine hmul.congr_deriv ?_
          rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun B hB ↦ ?_
          have hBa : B ≠ a := fun h ↦ ha (h ▸ hB)
          rw [Finset.erase_insert_of_ne hBa.symm,
            Finset.prod_insert fun hmem ↦ ha (Finset.mem_of_mem_erase hmem)]
          ring
      have hS_le : ∀ B ∈ Q.parts, B.card ≤ m := fun B hB ↦ by
        have hsub : B ⊆ Finset.univ := Q.le hB
        simpa using Finset.card_le_card hsub
      exact (hcomp.mul (hprod_deriv Q.parts hS_le))
    have hsum_deriv : HasDerivAt
        (fun t ↦ ∑ Q : Finpartition (Finset.univ : Finset (Fin m)),
          iteratedDeriv Q.parts.card f (g t) * ∏ B ∈ Q.parts, iteratedDeriv B.card g t)
        (∑ Q : Finpartition (Finset.univ : Finset (Fin m)),
          (iteratedDeriv (Q.parts.card + 1) f (g y) * deriv g y *
              ∏ B ∈ Q.parts, iteratedDeriv B.card g y +
            iteratedDeriv Q.parts.card f (g y) *
              ∑ B ∈ Q.parts, iteratedDeriv (B.card + 1) g y *
                ∏ C ∈ Q.parts.erase B, iteratedDeriv C.card g y))
        y := by
      simpa using HasDerivAt.fun_sum fun Q _ ↦ hderiv_each Q
    rw [hsum_deriv.deriv]
    have hmatch :
        (∑ Q : Finpartition (Finset.univ : Finset (Fin m)),
          (iteratedDeriv (Q.parts.card + 1) f (g y) * deriv g y *
              ∏ B ∈ Q.parts, iteratedDeriv B.card g y +
            iteratedDeriv Q.parts.card f (g y) *
              ∑ B ∈ Q.parts, iteratedDeriv (B.card + 1) g y *
                ∏ C ∈ Q.parts.erase B, iteratedDeriv C.card g y)) =
        ∑ x : (Q : Finpartition (Finset.univ : Finset (Fin m))) × Option Q.parts,
          iteratedDeriv (finpartitionSuccEquiv m x).parts.card f (g y) *
            ∏ B ∈ (finpartitionSuccEquiv m x).parts, iteratedDeriv B.card g y := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      rw [Fintype.sum_option]
      congr 1
      · simp only [finpartitionSuccEquiv_none, card_insertZeroSingleton,
          prod_insertZeroSingleton Q (fun k ↦ iteratedDeriv k g y), iteratedDeriv_one]
        ring
      · rw [Finset.mul_sum, ← Finset.sum_coe_sort Q.parts]
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        simp only [finpartitionSuccEquiv_some, card_insertZeroInto Q B.1 B.2,
          prod_insertZeroInto Q B.1 B.2 (fun k ↦ iteratedDeriv k g y)]
    rw [hmatch]
    exact Fintype.sum_equiv (finpartitionSuccEquiv m) _ _ fun _ ↦ rfl

end Term

end Papers.arxiv_2211_04578
