module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Pritchard, Mark C. Wilson,
   "Asymptotic welfare performance of Boston assignment algorithms", arXiv:2205.15418 (v1),
   https://arxiv.org/abs/2205.15418. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Auxiliary Urn and Geometric Convolution Distributions for Adaptive Boston

This module formalizes the auxiliary without-replacement urn distribution
$q(s; n_1, \dots, n_r)$, the geometric convolution distribution $u(s; p_1, \dots, p_r)$, the
specialized preference-rank weights $u_{rs} = u(s; 1, e^{-1}, \dots, e^{1-r})$, their
three-term recurrence, unit normalization, and limit theorem needed for the Adaptive Boston
rank distribution in Pritchard and Wilson (`arXiv:2205.15418v1`, Section 4).

## Main declarations

* `Papers.arxiv_2205_15418.urnTransition`, `urnProb`: the stage-transition factor and
  without-replacement urn distribution $q(s; n_1, \dots, n_r)$ together with its binomial
  expression (`urnTransition_eq_choose_div`) and recurrence (`urnProb_recurrence`).
* `Papers.arxiv_2205_15418.geomConvProb`: the geometric convolution distribution
  $u(s; p_1, \dots, p_r)$ with its discrete convolution formula
  (`geomConvProb_ofFn_eq_sum_antidiagonalTuple`), three-term recurrence
  (`geomConvProb_three_term_recurrence`), and convergence from `urnProb`
  (`tendsto_urnProb_geomConvProb`, `tendsto_urnProb_geomConvProb_of_lt_one`).
* `Papers.arxiv_2205_15418.adaptiveU`: the specialized weights
  $u_{rs} = u(s; 1, e^{-1}, \dots, e^{1-r})$, their three-term recurrence
  (`adaptiveU_recurrence`), unit total mass (`hasSum_adaptiveU`, `tsum_adaptiveU`), and
  bivariate generating function $F(x, y)$ (`adaptiveUGF`, `adaptiveUGF_functional_eq`,
  `adaptiveUGF_one_right`).

## Source correspondence

* `arxiv.tex`, Lemmas 4.4, 4.5, 4.6, 4.8, and Remark 4.9: `urnProb`,
  `urnTransition_eq_choose_div`, `geomConvProb`,
  `geomConvProb_ofFn_eq_sum_antidiagonalTuple`, `tendsto_urnProb_geomConvProb`,
  `geomConvProb_three_term_recurrence`, `adaptiveU`, `adaptiveU_recurrence`, `hasSum_adaptiveU`,
  `tsum_adaptiveU`, `adaptiveUGF`, `adaptiveUGF_functional_eq`, `adaptiveUGF_one_right`.

## Formalization Notes

* Lemma 4.5 (, `arxiv.tex:839`): the printed recurrence repeats
  $u(t; p_1, \dots, p_r)$ on the right-hand side instead of $u(t; p_1, \dots, p_{r-1})$;
  `geomConvProb_recurrence` uses `ps.dropLast` (counterexample in `ErrataCounterexamples.lean`).
* Remark 4.9 (, `arxiv.tex:908`): the printed bivariate generating function
  identity writes $F(x, y)(1 - y) = x y + F(x/e, y)(x - e)$, omitting a factor $y$ in the
  second term; `adaptiveUGF_functional_eq` proves the repaired identity
  $F(x, y)(1 - y) = x y + y(x - e) F(x/e, y)$ (counterexample in `ErrataCounterexamples.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2205_15418

open Filter Topology
open scoped BigOperators

private theorem tendsto_sum_finset {α : Type*} {s : Finset α} {f : α → ℕ → ℝ} {g : α → ℝ}
    (h : ∀ a ∈ s, Tendsto (f a) atTop (nhds (g a))) :
    Tendsto (fun k ↦ ∑ a ∈ s, f a k) atTop (nhds (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

private theorem tendsto_prod_finset {α : Type*} {s : Finset α} {f : α → ℕ → ℝ} {g : α → ℝ}
    (h : ∀ a ∈ s, Tendsto (f a) atTop (nhds (g a))) :
    Tendsto (fun k ↦ ∏ a ∈ s, f a k) atTop (nhds (∏ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-- The stage-transition probability factor in the urn recurrence: given `n₁` initial balls,
`nᵣ` good balls at the final stage, and `t` balls drawn in the first `r - 1` stages, the
probability that the final stage brings the total number of drawn balls to `s`. -/
noncomputable def urnTransition (n₁ nᵣ t s : ℕ) : ℝ :=
  ((nᵣ : ℝ) / ((n₁ : ℝ) - (s : ℝ) + 1)) *
    ∏ i ∈ Finset.range (s - t - 1), (1 - (nᵣ : ℝ) / ((n₁ : ℝ) - (t : ℝ) - (i : ℝ)))

/-- The auxiliary urn probability distribution $q(s; n_1, \dots, n_r)$ for the total number $s$
of balls drawn without replacement across $r$ stages with parameters `ns = [n₁, ..., nᵣ]`. -/
noncomputable def urnProb (ns : List ℕ) (s : ℕ) : ℝ :=
  match ns with
  | [] => 0
  | [_] => if s = 1 then 1 else 0
  | n₁ :: n₂ :: rest =>
    let nᵣ := (n₁ :: n₂ :: rest).getLastD 0
    if s < (n₁ :: n₂ :: rest).length ∨ n₁ - nᵣ + 1 < s then 0
    else
      ∑ t ∈ Finset.Ico ((n₁ :: n₂ :: rest).length - 1) s,
        urnProb (n₁ :: n₂ :: rest).dropLast t * urnTransition n₁ nᵣ t s
termination_by ns.length

/-- For the empty list of stage parameters, `urnProb [] s = 0`. -/
@[simp] theorem urnProb_nil (s : ℕ) : urnProb [] s = 0 := by simp [urnProb]

/-- For a single stage `[n₁]`, `urnProb [n₁] s = if s = 1 then 1 else 0`. -/
@[simp] theorem urnProb_singleton (n₁ s : ℕ) : urnProb [n₁] s = if s = 1 then 1 else 0 := by
  simp [urnProb]

/-- For a single stage `[n₁]` and $s = 1$, $q(1; n_1) = 1$. -/
theorem urnProb_singleton_one (n₁ : ℕ) : urnProb [n₁] 1 = 1 := by simp

/-- For a single stage `[n₁]` and $s > 1$, $q(s; n_1) = 0$. -/
theorem urnProb_singleton_of_gt_one (n₁ : ℕ) {s : ℕ} (hs : 1 < s) : urnProb [n₁] s = 0 := by
  simp [ne_of_gt hs]

private theorem getLastD_eq_getLast {α : Type*} (l : List α) (d : α) (hne : l ≠ []) :
    l.getLastD d = l.getLast hne := by
  cases l with
  | nil => contradiction
  | cons _ _ => rfl

/-- If $s < r$ where $r = \mathrm{ns.length}$, then $q(s; n_1, \dots, n_r) = 0$. -/
theorem urnProb_eq_zero_of_lt_length {ns : List ℕ} {s : ℕ} (hs : s < ns.length) :
    urnProb ns s = 0 := by
  match ns with
  | [] => simp
  | [n₁] =>
    simp only [List.length_singleton] at hs
    have hne1 : s ≠ 1 := by omega
    simp [hne1]
  | n₁ :: n₂ :: rest => rw [urnProb, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hs) h]

/-- If $s > n_1 - n_r + 1$, then $q(s; n_1, \dots, n_r) = 0$. -/
theorem urnProb_eq_zero_of_gt {ns : List ℕ} (hne : ns ≠ []) {s : ℕ}
    (hs : ns.head hne - ns.getLast hne + 1 < s) : urnProb ns s = 0 := by
  match ns with
  | [n₁] =>
    simp only [List.head_cons, List.getLast_singleton, Nat.sub_self, zero_add] at hs
    exact urnProb_singleton_of_gt_one n₁ hs
  | n₁ :: n₂ :: rest =>
    rw [urnProb, getLastD_eq_getLast _ 0 hne]
    simp only [List.head_cons] at hs
    exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hs) h

/-- Recurrence relation for the auxiliary urn distribution $q(s; n_1, \dots, n_r)$ when $r \ge 2$
and $r \le s \le n_1 - n_r + 1$. -/
theorem urnProb_recurrence {ns : List ℕ} (h2 : 2 ≤ ns.length) {s : ℕ}
    (hs_ge : ns.length ≤ s) (hs_le : s ≤ ns.headD 0 - ns.getLastD 0 + 1) :
    urnProb ns s =
      ∑ t ∈ Finset.Ico (ns.length - 1) s,
        urnProb ns.dropLast t * urnTransition (ns.headD 0) (ns.getLastD 0) t s := by
  match ns with
  | [] => contradiction
  | [_] => simp at h2
  | n₁ :: n₂ :: rest =>
    conv_lhs => rw [urnProb]
    have hnot : ¬ (s < (n₁ :: n₂ :: rest).length ∨
        n₁ - (n₁ :: n₂ :: rest).getLastD 0 + 1 < s) := by
      simp only [List.headD_cons] at hs_le; omega
    simp only [List.headD_cons]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

private theorem urnTransition_aux {m nᵣ : ℕ} (hnr : 1 ≤ nᵣ) (hm : nᵣ - 1 ≤ m) (k : ℕ) :
    ((nᵣ : ℝ) / ((m : ℝ) + 1)) *
        (∏ i ∈ Finset.range k, (1 - (nᵣ : ℝ) / ((m + k + 1 - i : ℕ) : ℝ))) =
      (Nat.choose m (nᵣ - 1) : ℝ) / (Nat.choose (m + k + 1) nᵣ : ℝ) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, mul_one, add_zero]
    have hchoose : (m + 1) * m.choose (nᵣ - 1) = (m + 1).choose nᵣ * nᵣ := by
      have h := Nat.add_one_mul_choose_eq m (nᵣ - 1)
      have h1 : nᵣ - 1 + 1 = nᵣ := by omega
      rwa [h1] at h
    have hpos : 0 < (m + 1).choose nᵣ := Nat.choose_pos (by omega)
    have hcast : ((m : ℝ) + 1) * (m.choose (nᵣ - 1) : ℝ) =
        ((m + 1).choose nᵣ : ℝ) * (nᵣ : ℝ) := by exact_mod_cast hchoose
    rw [div_eq_div_iff (by positivity) (by exact_mod_cast hpos.ne')]; linarith
  | succ k ih =>
    rw [Finset.prod_range_succ']
    have hshift : (∏ i ∈ Finset.range k, (1 - (nᵣ : ℝ) / ((m + (k + 1) + 1 - (i + 1) : ℕ) : ℝ))) =
        ∏ i ∈ Finset.range k, (1 - (nᵣ : ℝ) / ((m + k + 1 - i : ℕ) : ℝ)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have : m + (k + 1) + 1 - (i + 1) = m + k + 1 - i := by omega
      rw [this]
    rw [hshift, ← mul_assoc, ih]
    set N := m + k + 1
    have hN : nᵣ ≤ N := by omega
    have h0 : m + (k + 1) + 1 - 0 = N + 1 := by omega
    have h1 : m + (k + 1) + 1 = N + 1 := by omega
    rw [h0, h1]
    have hchoose : N.choose nᵣ * (N + 1) = (N + 1).choose nᵣ * (N + 1 - nᵣ) :=
      Nat.choose_mul_succ_eq N nᵣ
    have hposN : 0 < N.choose nᵣ := Nat.choose_pos hN
    have hposN1 : 0 < (N + 1).choose nᵣ := Nat.choose_pos (by omega)
    have hcast : (N.choose nᵣ : ℝ) * ((N : ℝ) + 1) =
        ((N + 1).choose nᵣ : ℝ) * ((N : ℝ) + 1 - (nᵣ : ℝ)) := by
      have hsub : ((N + 1 - nᵣ : ℕ) : ℝ) = (N : ℝ) + 1 - (nᵣ : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hc : ((N.choose nᵣ * (N + 1) : ℕ) : ℝ) =
          (((N + 1).choose nᵣ * (N + 1 - nᵣ) : ℕ) : ℝ) := by exact_mod_cast hchoose
      push_cast at hc; rw [hsub] at hc; exact hc
    have hCN_ne : (N.choose nᵣ : ℝ) ≠ 0 := by exact_mod_cast hposN.ne'
    have hCN1_ne : ((N + 1).choose nᵣ : ℝ) ≠ 0 := by exact_mod_cast hposN1.ne'
    have hN1_cast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; rfl
    rw [hN1_cast, one_sub_div (by positivity), div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hCN_ne (by positivity)) hCN1_ne]
    nlinarith

/-- Binomial-coefficient form of the urn stage-transition probability:
for $1 \le n_r$, $t < s$, and $s + n_r \le n_1 + 1$,
$$\frac{n_r}{n_1 - s + 1} \prod_{i=0}^{s-t-2} \left(1 - \frac{n_r}{n_1 - t - i}\right)
  = \frac{\binom{n_1 - s}{n_r - 1}}{\binom{n_1 - t}{n_r}}.$$ -/
theorem urnTransition_eq_choose_div {n₁ nᵣ t s : ℕ}
    (hnr : 1 ≤ nᵣ) (hts : t < s) (hsn : s + nᵣ ≤ n₁ + 1) :
    urnTransition n₁ nᵣ t s =
      (Nat.choose (n₁ - s) (nᵣ - 1) : ℝ) / (Nat.choose (n₁ - t) nᵣ : ℝ) := by
  unfold urnTransition
  set m := n₁ - s; set k := s - t - 1
  have hm : nᵣ - 1 ≤ m := by omega
  have hmk : n₁ - t = m + k + 1 := by omega
  have h1 : (n₁ : ℝ) - (s : ℝ) + 1 = (m : ℝ) + 1 := by
    change (n₁ : ℝ) - (s : ℝ) + 1 = ((n₁ - s : ℕ) : ℝ) + 1; rw [Nat.cast_sub (by omega)]
  have hprod : (∏ i ∈ Finset.range k, (1 - (nᵣ : ℝ) / ((n₁ : ℝ) - (t : ℝ) - (i : ℝ)))) =
      ∏ i ∈ Finset.range k, (1 - (nᵣ : ℝ) / ((m + k + 1 - i : ℕ) : ℝ)) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have heq : m + k + 1 - i = n₁ - t - i := by omega
    rw [heq, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  rw [h1, hprod, hmk]; exact urnTransition_aux hnr hm k

/-- The geometric convolution distribution $u(s; p_1, \dots, p_r) = P(r + \sum_{i=1}^r G_i = s)$
for independent geometric random variables $G_i$ with parameters `ps = [p₁, ..., pᵣ]`. -/
noncomputable def geomConvProb (ps : List ℝ) (s : ℕ) : ℝ :=
  match ps with
  | [] => 0
  | [p] => if 1 ≤ s then p * (1 - p) ^ (s - 1) else 0
  | p₁ :: p₂ :: rest =>
    let pᵣ := (p₁ :: p₂ :: rest).getLastD 0
    if s < (p₁ :: p₂ :: rest).length then 0
    else
      ∑ t ∈ Finset.Ico ((p₁ :: p₂ :: rest).length - 1) s,
        geomConvProb (p₁ :: p₂ :: rest).dropLast t * pᵣ * (1 - pᵣ) ^ (s - t - 1)
termination_by ps.length

/-- For the empty parameter list, `geomConvProb [] s = 0`. -/
@[simp] theorem geomConvProb_nil (s : ℕ) : geomConvProb [] s = 0 := by simp [geomConvProb]

/-- For a single geometric parameter `[p]` and $s \ge 1$, $u(s; p) = p (1 - p)^{s-1}$. -/
theorem geomConvProb_singleton {p : ℝ} {s : ℕ} (hs : 1 ≤ s) :
    geomConvProb [p] s = p * (1 - p) ^ (s - 1) := by simp [geomConvProb, hs]

/-- If $s < r$ where $r = \mathrm{ps.length}$, then $u(s; p_1, \dots, p_r) = 0$. -/
theorem geomConvProb_eq_zero_of_lt_length {ps : List ℝ} {s : ℕ} (hs : s < ps.length) :
    geomConvProb ps s = 0 := by
  match ps with
  | [] => simp
  | [p] =>
    simp only [List.length_singleton] at hs
    have : ¬ (1 ≤ s) := by omega
    simp [geomConvProb, this]
  | p₁ :: p₂ :: rest => rw [geomConvProb, ite_eq_left_iff.mpr fun h ↦ absurd hs h]

/-- Convolution recurrence for $u(s; p_1, \dots, p_r)$ when $r \ge 2$ and $s \ge r$. -/
theorem geomConvProb_recurrence {ps : List ℝ} (h2 : 2 ≤ ps.length) {s : ℕ}
    (hs : ps.length ≤ s) :
    geomConvProb ps s =
      ∑ t ∈ Finset.Ico (ps.length - 1) s,
        geomConvProb ps.dropLast t * ps.getLastD 0 * (1 - ps.getLastD 0) ^ (s - t - 1) := by
  match ps with
  | [] => contradiction
  | [_] => simp at h2
  | p₁ :: p₂ :: rest =>
    conv_lhs => rw [geomConvProb]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- If all parameters $p_i \in [0, 1]$, then $u(s; p_1, \dots, p_r) \ge 0$. -/
theorem geomConvProb_nonneg {ps : List ℝ} (hps : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) (s : ℕ) :
    0 ≤ geomConvProb ps s := by
  match ps with
  | [] => simp
  | [p] =>
    rw [geomConvProb]; split_ifs with hs
    · have hp := hps p (List.mem_singleton.mpr rfl)
      exact mul_nonneg hp.1 (pow_nonneg (by linarith) _)
    · exact le_rfl
  | p₁ :: p₂ :: rest =>
    rw [geomConvProb]; split_ifs with hs
    · exact le_rfl
    · apply Finset.sum_nonneg; intro t _
      have hne : p₁ :: p₂ :: rest ≠ [] := List.cons_ne_nil _ _
      have hpr := hps ((p₁ :: p₂ :: rest).getLastD 0)
        ((getLastD_eq_getLast (p₁ :: p₂ :: rest) 0 hne) ▸ List.getLast_mem hne)
      have hdrop : ∀ p ∈ (p₁ :: p₂ :: rest).dropLast, 0 ≤ p ∧ p ≤ 1 :=
        fun p hp ↦ hps p (List.dropLast_subset _ hp)
      exact mul_nonneg (mul_nonneg (geomConvProb_nonneg hdrop t) hpr.1) (pow_nonneg (by linarith) _)
termination_by ps.length

private theorem ofFn_dropLast {α : Type*} {k : ℕ} (f : Fin (k + 1) → α) :
    (List.ofFn f).dropLast = List.ofFn (f ∘ Fin.castSucc) := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  rw [List.getElem_dropLast, List.getElem_ofFn, List.getElem_ofFn]; rfl

private theorem ofFn_getLastD {α : Type*} {k : ℕ} (f : Fin (k + 1) → α) (d : α) :
    (List.ofFn f).getLastD d = f (Fin.last k) := by
  have hne : List.ofFn f ≠ [] := List.ne_nil_of_length_pos (by simp)
  rw [getLastD_eq_getLast _ d hne, List.getLast_eq_getElem, List.getElem_ofFn]
  congr 1; ext; simp [Fin.last]

private theorem ofFn_headD {α : Type*} {k : ℕ} (f : Fin (k + 1) → α) (d : α) :
    (List.ofFn f).headD d = f ⟨0, by omega⟩ := by
  rw [List.ofFn_succ]; rfl

/-- Explicit discrete convolution formula for `geomConvProb`: for $1 \le r \le s$,
$$u(s; p_1, \dots, p_r) = \sum_{\substack{g : \mathrm{Fin}\,r \to \mathbb{N} \\ \sum_i g_i = s - r}}
  \prod_{i=1}^r p_i (1 - p_i)^{g_i}.$$ -/
theorem geomConvProb_ofFn_eq_sum_antidiagonalTuple {r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s)
    (ps : Fin r → ℝ) :
    geomConvProb (List.ofFn ps) s =
      ∑ g ∈ Finset.Nat.antidiagonalTuple r (s - r),
        ∏ i : Fin r, ps i * (1 - ps i) ^ (g i) := by
  induction r, hr using Nat.le_induction generalizing s with
  | base =>
    rw [List.ofFn_succ, List.ofFn_zero, geomConvProb_singleton hrs,
      Finset.Nat.antidiagonalTuple_one, Finset.sum_singleton, Fin.prod_univ_one]; simp
  | succ k hk ih =>
    rw [geomConvProb_recurrence (by simp; omega) (by simp; omega), List.length_ofFn,
      ofFn_dropLast, ofFn_getLastD, Nat.add_sub_cancel]
    have hsum :
        (∑ t ∈ Finset.Ico k s,
          geomConvProb (List.ofFn (ps ∘ Fin.castSucc)) t *
            ps (Fin.last k) * (1 - ps (Fin.last k)) ^ (s - t - 1)) =
        ∑ x ∈ (Finset.Ico k s).sigma (fun t ↦ Finset.Nat.antidiagonalTuple k (t - k)),
          (∏ i : Fin k, ps (Fin.castSucc i) * (1 - ps (Fin.castSucc i)) ^ (x.2 i)) *
            (ps (Fin.last k) * (1 - ps (Fin.last k)) ^ (s - x.1 - 1)) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_Ico] at ht; rw [ih ht.1, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ ↦ ?_; dsimp [Function.comp_apply]; ring
    rw [hsum]
    refine Finset.sum_bij (fun x _ ↦ Fin.snoc x.2 (s - x.1 - 1)) ?_ ?_ ?_ ?_
    · rintro ⟨t, g⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.Nat.mem_antidiagonalTuple] at hx ⊢
      rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, hx.2]; omega
    · rintro ⟨t₁, g₁⟩ hx₁ ⟨t₂, g₂⟩ hx₂ h
      simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.Nat.mem_antidiagonalTuple] at hx₁ hx₂
      have hg : g₁ = g₂ := by ext i; simpa [Fin.snoc_castSucc] using congr_fun h (Fin.castSucc i)
      have ht : t₁ = t₂ := by
        have hlast := congr_fun h (Fin.last k); simp only [Fin.snoc_last] at hlast; omega
      cases hx₁; cases hx₂; simp only [Sigma.mk.inj_iff] at *; exact ⟨ht, heq_of_eq hg⟩
    · intro g hg
      rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_castSucc] at hg
      set t := k + ∑ i : Fin k, g (Fin.castSucc i)
      refine ⟨⟨t, g ∘ Fin.castSucc⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.Nat.mem_antidiagonalTuple]
        exact ⟨⟨by omega, by omega⟩, by dsimp [t]; omega⟩
      · ext i; induction i using Fin.lastCases with
        | last => simp only [Fin.snoc_last]; omega
        | cast j => simp [Fin.snoc_castSucc]
    · rintro ⟨t, g⟩ _; rw [Fin.prod_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Convergence of the stage-transition factor `urnTransition` to the geometric probability
$p_r (1 - p_r)^{s - t - 1}$ as $n_1 \to \infty$ and $n_r / n_1 \to p_r$. -/
theorem tendsto_urnTransition {t s : ℕ} {pᵣ : ℝ} {n₁ nᵣ : ℕ → ℕ}
    (hn1 : Tendsto (fun k ↦ (n₁ k : ℝ)) atTop atTop)
    (hratio : Tendsto (fun k ↦ (nᵣ k : ℝ) / (n₁ k : ℝ)) atTop (nhds pᵣ)) :
    Tendsto (fun k ↦ urnTransition (n₁ k) (nᵣ k) t s) atTop
      (nhds (pᵣ * (1 - pᵣ) ^ (s - t - 1))) := by
  unfold urnTransition
  have hinv : Tendsto (fun k ↦ ((n₁ k : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hn1
  have hfirst : Tendsto (fun k ↦ (nᵣ k : ℝ) / ((n₁ k : ℝ) - (s : ℝ) + 1)) atTop (nhds pᵣ) := by
    have hdenom : Tendsto (fun k ↦ 1 - ((s : ℝ) - 1) * ((n₁ k : ℝ))⁻¹) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (hinv.const_mul ((s : ℝ) - 1))
    have hdiv := hratio.div hdenom one_ne_zero; rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hn1.eventually_gt_atTop 0] with k hk
    have hne : (n₁ k : ℝ) ≠ 0 := ne_of_gt hk; dsimp
    have : (n₁ k : ℝ) * (1 - ((s : ℝ) - 1) * (n₁ k : ℝ)⁻¹) = (n₁ k : ℝ) - (s : ℝ) + 1 := by
      field_simp; ring
    rw [← this, div_mul_eq_div_div]
  have hprod : Tendsto
      (fun k ↦ ∏ i ∈ Finset.range (s - t - 1),
        (1 - (nᵣ k : ℝ) / ((n₁ k : ℝ) - (t : ℝ) - (i : ℝ))))
      atTop (nhds ((1 - pᵣ) ^ (s - t - 1))) := by
    have hconst : (1 - pᵣ) ^ (s - t - 1) =
        ∏ _i ∈ Finset.range (s - t - 1), (1 - pᵣ) := by simp
    rw [hconst]
    refine tendsto_prod_finset fun i _ ↦ ?_
    have hdenom : Tendsto (fun k ↦ 1 - ((t : ℝ) + (i : ℝ)) * ((n₁ k : ℝ))⁻¹) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (hinv.const_mul ((t : ℝ) + (i : ℝ)))
    have hdiv := hratio.div hdenom one_ne_zero; rw [div_one] at hdiv
    refine (tendsto_const_nhds.sub hdiv).congr' ?_
    filter_upwards [hn1.eventually_gt_atTop 0] with k hk
    have hne : (n₁ k : ℝ) ≠ 0 := ne_of_gt hk; dsimp; congr 1
    have : (n₁ k : ℝ) * (1 - ((t : ℝ) + (i : ℝ)) * (n₁ k : ℝ)⁻¹) =
        (n₁ k : ℝ) - (t : ℝ) - (i : ℝ) := by field_simp; ring
    rw [← this, div_mul_eq_div_div]
  exact hfirst.mul hprod

/-- As $n_1, \dots, n_r \to \infty$ with $n_i / n_1 \to p_i$ (and $p_1 = 1$), the
without-replacement urn distribution $q(s; n_1, \dots, n_r)$ converges to the geometric
convolution distribution $u(s; p_1, \dots, p_r)$. -/
theorem tendsto_urnProb_geomConvProb {r : ℕ} (hr : 1 ≤ r) (s : ℕ)
    (ps : Fin r → ℝ) (ns : ℕ → Fin r → ℕ)
    (hp0 : ps ⟨0, by omega⟩ = 1)
    (hn1 : Tendsto (fun k ↦ (ns k ⟨0, by omega⟩ : ℝ)) atTop atTop)
    (hbound : ∀ i : Fin r, i ≠ ⟨0, by omega⟩ →
      ∀ᶠ k in atTop, s + ns k i ≤ ns k ⟨0, by omega⟩ + 1)
    (hratio : ∀ i : Fin r,
      Tendsto (fun k ↦ (ns k i : ℝ) / (ns k ⟨0, by omega⟩ : ℝ)) atTop (nhds (ps i))) :
    Tendsto (fun k ↦ urnProb (List.ofFn (ns k)) s) atTop
      (nhds (geomConvProb (List.ofFn ps) s)) := by
  induction r, hr using Nat.le_induction generalizing s with
  | base =>
    simp only [List.ofFn_succ, List.ofFn_zero, urnProb_singleton]
    rcases lt_or_ge s 1 with hs | hs
    · have hs0 : s = 0 := by omega
      subst hs0; simp [geomConvProb]
    · have hp0' : ps 0 = 1 := hp0
      rw [geomConvProb_singleton hs, hp0']
      rcases eq_or_lt_of_le hs with rfl | hs2
      · simp
      · have hne : s ≠ 1 := ne_of_gt hs2
        have hpow : (0 : ℝ) ^ (s - 1) = 0 := zero_pow (by omega)
        simp [hne, hpow]
  | succ m hm ih =>
    rcases lt_or_ge s (m + 1) with hs | hs
    · have h1 : ∀ k, urnProb (List.ofFn (ns k)) s = 0 :=
        fun k ↦ urnProb_eq_zero_of_lt_length (by simp [hs])
      have h2 : geomConvProb (List.ofFn ps) s = 0 :=
        geomConvProb_eq_zero_of_lt_length (by simp [hs])
      simp_rw [h1, h2]; exact tendsto_const_nhds
    · rw [geomConvProb_recurrence (by simp; omega) (by simp; omega), List.length_ofFn,
        ofFn_dropLast, ofFn_getLastD, Nat.add_sub_cancel]
      have hsum : Tendsto
          (fun k ↦ ∑ t ∈ Finset.Ico m s,
            urnProb (List.ofFn (ns k ∘ Fin.castSucc)) t *
              urnTransition (ns k ⟨0, by omega⟩) (ns k (Fin.last m)) t s)
          atTop
          (nhds (∑ t ∈ Finset.Ico m s,
            geomConvProb (List.ofFn (ps ∘ Fin.castSucc)) t *
              ps (Fin.last m) * (1 - ps (Fin.last m)) ^ (s - t - 1))) := by
        refine tendsto_sum_finset fun t ht ↦ ?_
        rw [Finset.mem_Ico] at ht
        have hp0' : (ps ∘ Fin.castSucc) ⟨0, by omega⟩ = 1 := hp0
        have hn1' : Tendsto (fun k ↦ ((ns k ∘ Fin.castSucc) ⟨0, by omega⟩ : ℝ)) atTop atTop := hn1
        have hb' : ∀ i : Fin m, i ≠ ⟨0, by omega⟩ →
            ∀ᶠ k in atTop,
              t + (ns k ∘ Fin.castSucc) i ≤ (ns k ∘ Fin.castSucc) ⟨0, by omega⟩ + 1 := by
          intro i hi
          have hne : Fin.castSucc i ≠ ⟨0, by omega⟩ :=
            fun h ↦ hi (Fin.ext (by simpa using congr_arg Fin.val h))
          exact (hbound (Fin.castSucc i) hne).mono fun k hk ↦ by
            have := ht.2; dsimp at hk ⊢; omega
        have hih := ih t (ps ∘ Fin.castSucc) (fun k ↦ ns k ∘ Fin.castSucc) hp0' hn1' hb'
          (fun i ↦ hratio (Fin.castSucc i))
        have htrans := tendsto_urnTransition hn1 (hratio (Fin.last m)) (t := t) (s := s)
        simpa [mul_assoc] using hih.mul htrans
      refine hsum.congr' ?_
      have hlast_ne : (Fin.last m : Fin (m + 1)) ≠ ⟨0, by omega⟩ := by
        intro h; have : m = 0 := congr_arg Fin.val h; omega
      filter_upwards [hbound (Fin.last m) hlast_ne] with k hk
      rw [urnProb_recurrence (by simp; omega) (by simp; omega)
        (by rw [ofFn_headD, ofFn_getLastD]; omega),
        List.length_ofFn, ofFn_dropLast, ofFn_headD, ofFn_getLastD, Nat.add_sub_cancel]

/-- Convenient form of `tendsto_urnProb_geomConvProb` when $p_i < 1$ for all $i \ge 1$: the upper
support condition $s + n_i \le n_1 + 1$ holds automatically for large $k$. -/
theorem tendsto_urnProb_geomConvProb_of_lt_one {r : ℕ} (hr : 1 ≤ r) (s : ℕ)
    (ps : Fin r → ℝ) (ns : ℕ → Fin r → ℕ)
    (hp0 : ps ⟨0, by omega⟩ = 1)
    (hplt : ∀ i : Fin r, i ≠ ⟨0, by omega⟩ → ps i < 1)
    (hn1 : Tendsto (fun k ↦ (ns k ⟨0, by omega⟩ : ℝ)) atTop atTop)
    (hratio : ∀ i : Fin r,
      Tendsto (fun k ↦ (ns k i : ℝ) / (ns k ⟨0, by omega⟩ : ℝ)) atTop (nhds (ps i))) :
    Tendsto (fun k ↦ urnProb (List.ofFn (ns k)) s) atTop
      (nhds (geomConvProb (List.ofFn ps) s)) := by
  refine tendsto_urnProb_geomConvProb hr s ps ns hp0 hn1 (fun i hi ↦ ?_) hratio
  have h1 : Tendsto (fun k ↦ 1 - (ns k i : ℝ) / (ns k ⟨0, by omega⟩ : ℝ)) atTop
      (nhds (1 - ps i)) := tendsto_const_nhds.sub (hratio i)
  have hlt : (1 - ps i) / 2 < 1 - ps i := by linarith [hplt i hi]
  filter_upwards [h1.eventually (lt_mem_nhds hlt),
    hn1.eventually_gt_atTop ((2 * (s : ℝ)) / (1 - ps i))] with k hk1 hk2
  have hn1_pos : (0 : ℝ) < (ns k ⟨0, by omega⟩ : ℝ) :=
    lt_of_le_of_lt (div_nonneg (by positivity) (by linarith [hplt i hi])) hk2
  have hmul1 : (1 - ps i) / 2 * (ns k ⟨0, by omega⟩ : ℝ) <
      (ns k ⟨0, by omega⟩ : ℝ) - (ns k i : ℝ) := by
    have := mul_lt_mul_of_pos_right hk1 hn1_pos
    have hdiv : (1 - (ns k i : ℝ) / (ns k ⟨0, by omega⟩ : ℝ)) * (ns k ⟨0, by omega⟩ : ℝ) =
        (ns k ⟨0, by omega⟩ : ℝ) - (ns k i : ℝ) := by field_simp
    linarith
  have hmul2 : (s : ℝ) < (1 - ps i) / 2 * (ns k ⟨0, by omega⟩ : ℝ) := by
    rw [div_lt_iff₀ (by linarith [hplt i hi])] at hk2; linarith
  have hreal : (s : ℝ) + (ns k i : ℝ) < (ns k ⟨0, by omega⟩ : ℝ) + 1 := by linarith
  exact_mod_cast le_of_lt hreal

/-- Three-term recurrence for the geometric convolution distribution: for
$r = \mathrm{ps.length} \ge 2$ and $s \ge r$,
$u(s; p_1, \dots, p_r) = p_r u(s - 1; p_1, \dots, p_{r-1}) +
(1 - p_r) u(s - 1; p_1, \dots, p_r)$. -/
theorem geomConvProb_three_term_recurrence {ps : List ℝ} (h2 : 2 ≤ ps.length) {s : ℕ}
    (hs : ps.length ≤ s) :
    geomConvProb ps s =
      ps.getLastD 0 * geomConvProb ps.dropLast (s - 1) +
        (1 - ps.getLastD 0) * geomConvProb ps (s - 1) := by
  rw [geomConvProb_recurrence h2 hs]
  set pᵣ := ps.getLastD 0
  rcases eq_or_lt_of_le hs with rfl | hlt
  · have hIco : Finset.Ico (ps.length - 1) ps.length = {ps.length - 1} := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    have h0 : ps.length - (ps.length - 1) - 1 = 0 := by omega
    rw [hIco, Finset.sum_singleton, h0, pow_zero, mul_one,
      geomConvProb_eq_zero_of_lt_length (by omega : ps.length - 1 < ps.length), mul_zero, add_zero,
      mul_comm]
  · obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    have hm : ps.length ≤ m := by omega
    rw [Finset.sum_Ico_succ_top (by omega : ps.length - 1 ≤ m)]
    have h0 : m + 1 - m - 1 = 0 := by omega
    rw [Nat.add_sub_cancel, h0, pow_zero, mul_one, geomConvProb_recurrence h2 hm]
    change (∑ x ∈ Finset.Ico (ps.length - 1) m,
        geomConvProb ps.dropLast x * pᵣ * (1 - pᵣ) ^ (m + 1 - x - 1)) +
      geomConvProb ps.dropLast m * pᵣ =
      pᵣ * geomConvProb ps.dropLast m +
        (1 - pᵣ) * ∑ t ∈ Finset.Ico (ps.length - 1) m,
          geomConvProb ps.dropLast t * pᵣ * (1 - pᵣ) ^ (m - t - 1)
    rw [Finset.mul_sum]
    have hsum :
        (∑ x ∈ Finset.Ico (ps.length - 1) m,
          geomConvProb ps.dropLast x * pᵣ * (1 - pᵣ) ^ (m + 1 - x - 1)) =
        ∑ x ∈ Finset.Ico (ps.length - 1) m,
          (1 - pᵣ) * (geomConvProb ps.dropLast x * pᵣ * (1 - pᵣ) ^ (m - x - 1)) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_Ico] at hx
      have hexp : m + 1 - x - 1 = (m - x - 1) + 1 := by omega
      rw [hexp, pow_succ]; ring
    rw [hsum]; ring

/-- The Adaptive Boston preference-rank weights
$u_{rs} = u(s; 1, e^{-1}, \dots, e^{1-r})$ for $r \ge 1$ (with $u_{0,s} = 0$). -/
noncomputable def adaptiveU (r s : ℕ) : ℝ :=
  if r = 0 then 0
  else geomConvProb (List.ofFn (fun i : Fin r ↦ Real.exp (-(i : ℝ)))) s

/-- For $r = 0$, `adaptiveU 0 s = 0`. -/
@[simp] theorem adaptiveU_zero_left (s : ℕ) : adaptiveU 0 s = 0 := rfl

/-- Initial value $u_{1,1} = 1$. -/
@[simp] theorem adaptiveU_one_one : adaptiveU 1 1 = 1 := by simp [adaptiveU, geomConvProb]

/-- For $s > 1$, $u_{1,s} = 0$. -/
@[simp] theorem adaptiveU_one_of_gt {s : ℕ} (hs : 1 < s) : adaptiveU 1 s = 0 := by
  have h1 : 1 ≤ s := by omega
  have hpow : (0 : ℝ) ^ (s - 1) = 0 := zero_pow (by omega)
  simp [adaptiveU, geomConvProb_singleton h1, hpow]

/-- For $s < r$, $u_{rs} = 0$. -/
@[simp] theorem adaptiveU_of_lt {r s : ℕ} (h : s < r) : adaptiveU r s = 0 := by
  rcases eq_or_ne r 0 with rfl | hr
  · omega
  · simp only [adaptiveU, hr, ↓reduceIte]
    exact geomConvProb_eq_zero_of_lt_length (by simp [h])

/-- Every weight $u_{rs}$ is nonnegative. -/
theorem adaptiveU_nonneg (r s : ℕ) : 0 ≤ adaptiveU r s := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · simp only [adaptiveU, hr, ↓reduceIte]
    apply geomConvProb_nonneg
    intro p hp; rw [List.mem_ofFn] at hp; obtain ⟨i, rfl⟩ := hp
    exact ⟨le_of_lt (Real.exp_pos _), Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))⟩

/-- Three-term recurrence for $u_{rs}$ when $2 \le r \le s$:
$u_{rs} = e^{1-r} u_{r-1, s-1} + (1 - e^{1-r}) u_{r, s-1}$. -/
theorem adaptiveU_recurrence {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) :
    adaptiveU r s =
      Real.exp (1 - (r : ℝ)) * adaptiveU (r - 1) (s - 1) +
        (1 - Real.exp (1 - (r : ℝ))) * adaptiveU r (s - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hne1 : k + 1 ≠ 0 := by omega
  have hne0 : k ≠ 0 := by omega
  simp only [adaptiveU, hne1, hne0, ↓reduceIte]
  rw [geomConvProb_three_term_recurrence (by simp; omega) (by simp; omega),
    ofFn_dropLast, ofFn_getLastD]
  have hcast : ((fun i : Fin (k + 1) ↦ Real.exp (-(i : ℝ))) ∘ Fin.castSucc) =
      fun i : Fin k ↦ Real.exp (-(i : ℝ)) := by ext i; simp
  have hlast : Real.exp (-((Fin.last k : Fin (k + 1)) : ℝ)) = Real.exp (1 - ((k + 1 : ℕ) : ℝ)) := by
    congr 1; simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]; ring
  rw [hcast, hlast]

private theorem adaptiveU_partial_sum_rec {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    Real.exp (1 - (r : ℝ)) * (∑ k ∈ Finset.range (n + 1), adaptiveU r (r + k)) +
        (1 - Real.exp (1 - (r : ℝ))) * adaptiveU r (r + n) =
      Real.exp (1 - (r : ℝ)) * ∑ k ∈ Finset.range (n + 1), adaptiveU (r - 1) (r - 1 + k) := by
  set p := Real.exp (1 - (r : ℝ))
  induction n with
  | zero =>
    rw [zero_add, Finset.sum_range_one, Finset.sum_range_one, add_zero, add_zero]
    have hrec := adaptiveU_recurrence hr le_rfl
    have hlt : adaptiveU r (r - 1) = 0 := adaptiveU_of_lt (by omega)
    rw [hlt, mul_zero, add_zero] at hrec; dsimp [p]; linarith
  | succ m ih =>
    rw [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ (m + 1), mul_add, mul_add]
    have hrec := adaptiveU_recurrence hr (by omega : r ≤ r + (m + 1))
    have hsub1 : r + (m + 1) - 1 = r - 1 + (m + 1) := by omega
    have hsub2 : r - 1 + (m + 1) = r + m := by omega
    rw [hsub1] at hrec
    have hrec' : adaptiveU r (r + (m + 1)) =
        p * adaptiveU (r - 1) (r - 1 + (m + 1)) + (1 - p) * adaptiveU r (r + m) := by
      dsimp [p]; rw [← hsub2]; exact hrec
    linarith

/-- For every round $r \ge 1$, the preference-rank weights $u_{r, r+k}$ sum to $1$:
$\sum_{k=0}^\infty u_{r, r+k} = 1$. -/
theorem hasSum_adaptiveU_shift {r : ℕ} (hr : 1 ≤ r) :
    HasSum (fun k : ℕ ↦ adaptiveU r (r + k)) 1 := by
  induction r, hr using Nat.le_induction with
  | base =>
    have heq : (fun k : ℕ ↦ adaptiveU 1 (1 + k)) = fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0 := by
      ext k; rcases eq_or_ne k 0 with rfl | hk
      · simp
      · simp [hk, adaptiveU_one_of_gt (by omega : 1 < 1 + k)]
    rw [heq]; exact hasSum_ite_eq 0 1
  | succ m hm ih =>
    have hr2 : 2 ≤ m + 1 := by omega
    set p := Real.exp (1 - ((m + 1 : ℕ) : ℝ))
    have hp_pos : 0 < p := Real.exp_pos _
    have hp_le : p ≤ 1 := by
      dsimp [p]; apply Real.exp_le_one_iff.mpr
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
      linarith
    have hih_tendsto : Tendsto
        (fun n : ℕ ↦ ∑ k ∈ Finset.range n, adaptiveU m (m + k)) atTop (nhds 1) :=
      (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ adaptiveU_nonneg m (m + k)) 1).mp ih
    have hsum_le : ∀ n : ℕ, (∑ k ∈ Finset.range n, adaptiveU (m + 1) (m + 1 + k)) ≤ 1 := by
      intro n; rcases eq_or_ne n 0 with rfl | hn
      · simp
      · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
        have hrec := adaptiveU_partial_sum_rec hr2 j; simp only [Nat.add_sub_cancel] at hrec
        have hrem : 0 ≤ (1 - p) * adaptiveU (m + 1) (m + 1 + j) :=
          mul_nonneg (by linarith) (adaptiveU_nonneg _ _)
        have hle_m := sum_le_hasSum (Finset.range (j + 1)) (fun k _ ↦ adaptiveU_nonneg m (m + k)) ih
        have : p * (∑ k ∈ Finset.range (j + 1), adaptiveU (m + 1) (m + 1 + k)) ≤ p * 1 := by
          nlinarith
        exact le_of_mul_le_mul_left (by simpa using this) hp_pos
    have hsummable : Summable (fun k : ℕ ↦ adaptiveU (m + 1) (m + 1 + k)) :=
      summable_of_sum_range_le (fun k ↦ adaptiveU_nonneg _ _) hsum_le
    have hterm_zero : Tendsto (fun j : ℕ ↦ adaptiveU (m + 1) (m + 1 + j)) atTop (nhds 0) :=
      hsummable.tendsto_atTop_zero
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ adaptiveU_nonneg _ _),
      ← tendsto_add_atTop_iff_nat 1]
    have hcomb : Tendsto
        (fun j : ℕ ↦ (p * (∑ k ∈ Finset.range (j + 1), adaptiveU m (m + k)) -
          (1 - p) * adaptiveU (m + 1) (m + 1 + j)) / p)
        atTop (nhds ((p * 1 - (1 - p) * 0) / p)) :=
      (((hih_tendsto.comp (tendsto_add_atTop_nat 1)).const_mul p).sub
        (hterm_zero.const_mul (1 - p))).div_const p
    have htarget : (p * 1 - (1 - p) * 0) / p = 1 := by
      rw [mul_one, mul_zero, sub_zero, div_self (ne_of_gt hp_pos)]
    rw [htarget] at hcomb
    refine hcomb.congr fun j ↦ ?_
    have hrec := adaptiveU_partial_sum_rec hr2 j; simp only [Nat.add_sub_cancel] at hrec
    have h1 : p * (∑ k ∈ Finset.range (j + 1), adaptiveU m (m + k)) -
        (1 - p) * adaptiveU (m + 1) (m + 1 + j) =
        p * (∑ k ∈ Finset.range (j + 1), adaptiveU (m + 1) (m + 1 + k)) := by linarith
    rw [h1, mul_div_cancel_left₀ _ (ne_of_gt hp_pos)]

/-- For every round $r \ge 1$, the full series $\sum_{s=1}^\infty u_{rs} = 1$. -/
theorem hasSum_adaptiveU {r : ℕ} (hr : 1 ≤ r) :
    HasSum (fun s : ℕ ↦ adaptiveU r (s + 1)) 1 := by
  rw [← hasSum_nat_add_iff' (r - 1)]
  have hzero : (∑ i ∈ Finset.range (r - 1), adaptiveU r (i + 1)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; exact adaptiveU_of_lt (by omega)
  rw [hzero, sub_zero]
  refine (hasSum_adaptiveU_shift hr).congr_fun fun k ↦ ?_; congr 1; omega

/-- For every round $r \ge 1$, `(∑' s : ℕ, adaptiveU r (s + 1)) = 1`. -/
theorem tsum_adaptiveU {r : ℕ} (hr : 1 ≤ r) :
    (∑' s : ℕ, adaptiveU r (s + 1)) = 1 :=
  (hasSum_adaptiveU hr).tsum_eq

/-! ### Bivariate generating function for $u_{rs}$ (Remark 4.9, `rem:sum_urs`) -/

/-- Bivariate generating function $F(x, y) = \sum_{r=1}^\infty \sum_{s=1}^\infty u_{rs} x^r y^s$
for the Adaptive Boston rank-distribution weights `adaptiveU r s`. -/
noncomputable def adaptiveUGF (x y : ℝ) : ℝ :=
  ∑' r : ℕ, ∑' s : ℕ, adaptiveU (r + 1) (s + 1) * x ^ (r + 1) * y ^ (s + 1)

private lemma abs_adaptiveUGF_term_le (r s : ℕ) (x : ℝ) {y : ℝ} (hy : |y| ≤ 1) :
    ‖adaptiveU (r + 1) (s + 1) * x ^ (r + 1) * y ^ (s + 1)‖ ≤
      |x| ^ (r + 1) * adaptiveU (r + 1) (s + 1) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow,
    abs_of_nonneg (adaptiveU_nonneg (r + 1) (s + 1))]
  have hy_pow : |y| ^ (s + 1) ≤ 1 := pow_le_one₀ (abs_nonneg y) hy
  calc
    adaptiveU (r + 1) (s + 1) * |x| ^ (r + 1) * |y| ^ (s + 1)
        ≤ adaptiveU (r + 1) (s + 1) * |x| ^ (r + 1) * 1 := by
          gcongr; exact mul_nonneg (adaptiveU_nonneg _ _) (pow_nonneg (abs_nonneg x) _)
    _ = |x| ^ (r + 1) * adaptiveU (r + 1) (s + 1) := by ring

/-- For every row $r \ge 1$ and $|y| \le 1$, the $s$-series defining row $r$ of `adaptiveUGF` is
absolutely summable. -/
theorem summable_adaptiveUGF_row (r : ℕ) (x : ℝ) {y : ℝ} (hy : |y| ≤ 1) :
    Summable (fun s : ℕ ↦ adaptiveU (r + 1) (s + 1) * x ^ (r + 1) * y ^ (s + 1)) :=
  Summable.of_norm_bounded
    ((hasSum_adaptiveU (by omega : 1 ≤ r + 1)).summable.mul_left (|x| ^ (r + 1)))
    (fun s ↦ abs_adaptiveUGF_term_le r s x hy)

private lemma tsum_norm_adaptiveUGF_row_le (r : ℕ) (x : ℝ) {y : ℝ} (hy : |y| ≤ 1) :
    ∑' s : ℕ, ‖adaptiveU (r + 1) (s + 1) * x ^ (r + 1) * y ^ (s + 1)‖ ≤ |x| ^ (r + 1) := by
  have h_le : ∑' s : ℕ, ‖adaptiveU (r + 1) (s + 1) * x ^ (r + 1) * y ^ (s + 1)‖ ≤
      ∑' s : ℕ, |x| ^ (r + 1) * adaptiveU (r + 1) (s + 1) :=
    Summable.tsum_le_tsum (fun s ↦ abs_adaptiveUGF_term_le r s x hy)
      (summable_adaptiveUGF_row r x hy).norm
      ((hasSum_adaptiveU (by omega : 1 ≤ r + 1)).summable.mul_left _)
  refine h_le.trans_eq ?_
  rw [tsum_mul_left, tsum_adaptiveU (by omega : 1 ≤ r + 1), mul_one]

private lemma summable_geom_shift {x : ℝ} (hx : |x| < 1) :
    Summable (fun r : ℕ ↦ |x| ^ (r + 1)) := by
  have h := (summable_geometric_of_lt_one (abs_nonneg x) hx).mul_left |x|
  refine h.congr fun r ↦ ?_; rw [pow_succ']

/-- For $|x| < 1$ and $|y| \le 1$, the outer $r$-series of row sums in `adaptiveUGF` converges
absolutely. -/
theorem summable_adaptiveUGF_outer {x y : ℝ} (hx : |x| < 1) (hy : |y| ≤ 1) :
    Summable (fun r : ℕ ↦
      ∑' s : ℕ, adaptiveU (r + 1) (s + 1) * x ^ (r + 1) * y ^ (s + 1)) :=
  Summable.of_norm_bounded (summable_geom_shift hx) fun r ↦
    (norm_tsum_le_tsum_norm (summable_adaptiveUGF_row r x hy).norm).trans
      (tsum_norm_adaptiveUGF_row_le r x hy)

/-- For $|x| < 1$ and $|y| \le 1$, the double series over `ℕ × ℕ` is summable and converges to
`adaptiveUGF x y`. -/
theorem hasSum_adaptiveUGF_prod {x y : ℝ} (hx : |x| < 1) (hy : |y| ≤ 1) :
    HasSum (fun p : ℕ × ℕ ↦ adaptiveU (p.1 + 1) (p.2 + 1) * x ^ (p.1 + 1) * y ^ (p.2 + 1))
      (adaptiveUGF x y) := by
  have h_abs_summ : Summable
      (fun p : ℕ × ℕ ↦ ‖adaptiveU (p.1 + 1) (p.2 + 1) * x ^ (p.1 + 1) * y ^ (p.2 + 1)‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun r ↦ (summable_adaptiveUGF_row r x hy).norm, ?_⟩
    exact Summable.of_nonneg_of_le (fun r ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      (fun r ↦ tsum_norm_adaptiveUGF_row_le r x hy) (summable_geom_shift hx)
  have h_summ : Summable
      (fun p : ℕ × ℕ ↦ adaptiveU (p.1 + 1) (p.2 + 1) * x ^ (p.1 + 1) * y ^ (p.2 + 1)) :=
    Summable.of_norm h_abs_summ
  rw [adaptiveUGF, ← h_summ.tsum_prod' (fun r ↦ summable_adaptiveUGF_row r x hy)]
  exact h_summ.hasSum

private lemma adaptiveU_recurrence_all (r s : ℕ) :
    adaptiveU (r + 2) (s + 2) =
      Real.exp (1 - ((r + 2 : ℕ) : ℝ)) * adaptiveU (r + 1) (s + 1) +
        (1 - Real.exp (1 - ((r + 2 : ℕ) : ℝ))) * adaptiveU (r + 2) (s + 1) := by
  by_cases hrs : r + 2 ≤ s + 2
  · simpa using adaptiveU_recurrence (by omega : 2 ≤ r + 2) hrs
  · have hs_lt : s + 2 < r + 2 := by omega
    rw [adaptiveU_of_lt hs_lt, adaptiveU_of_lt (by omega : s + 1 < r + 1),
      adaptiveU_of_lt (by omega : s + 1 < r + 2)]
    ring

private lemma adaptiveUGF_row_zero (x y : ℝ) :
    (∑' s : ℕ, adaptiveU 1 (s + 1) * x ^ 1 * y ^ (s + 1)) = x * y := by
  have h_fn : (fun s : ℕ ↦ adaptiveU 1 (s + 1) * x ^ 1 * y ^ (s + 1)) =
      fun s ↦ if s = 0 then x * y else 0 := by
    ext s; rcases eq_or_ne s 0 with rfl | hs
    · simp
    · simp [hs, adaptiveU_one_of_gt (by omega : 1 < s + 1)]
  rw [h_fn, tsum_ite_eq]

private lemma adaptiveUGF_row_succ (r : ℕ) (x : ℝ) {y : ℝ} (hy : |y| ≤ 1) :
    (∑' s : ℕ, adaptiveU (r + 2) (s + 1) * x ^ (r + 2) * y ^ (s + 1)) =
      (x * y) *
          (∑' s : ℕ, adaptiveU (r + 1) (s + 1) * (x / Real.exp 1) ^ (r + 1) * y ^ (s + 1)) +
        y * (∑' s : ℕ, adaptiveU (r + 2) (s + 1) * x ^ (r + 2) * y ^ (s + 1)) -
        (Real.exp 1 * y) *
          (∑' s : ℕ, adaptiveU (r + 2) (s + 1) * (x / Real.exp 1) ^ (r + 2) * y ^ (s + 1)) := by
  have hs1 : Summable (fun s : ℕ ↦ adaptiveU (r + 2) (s + 1) * x ^ (r + 2) * y ^ (s + 1)) :=
    summable_adaptiveUGF_row (r + 1) x hy
  have h_lhs_split :
      (∑' s : ℕ, adaptiveU (r + 2) (s + 1) * x ^ (r + 2) * y ^ (s + 1)) =
        ∑' s : ℕ, adaptiveU (r + 2) (s + 2) * x ^ (r + 2) * y ^ (s + 2) := by
    rw [hs1.tsum_eq_zero_add, adaptiveU_of_lt (by omega : 1 < r + 2), zero_mul, zero_mul,
      zero_add]
  have he1 : Summable (fun s : ℕ ↦
      (x * y) * (adaptiveU (r + 1) (s + 1) * (x / Real.exp 1) ^ (r + 1) * y ^ (s + 1))) :=
    (summable_adaptiveUGF_row r (x / Real.exp 1) hy).mul_left (x * y)
  have he2 : Summable (fun s : ℕ ↦
      y * (adaptiveU (r + 2) (s + 1) * x ^ (r + 2) * y ^ (s + 1))) :=
    (summable_adaptiveUGF_row (r + 1) x hy).mul_left y
  have he3 : Summable (fun s : ℕ ↦
      (Real.exp 1 * y) *
        (adaptiveU (r + 2) (s + 1) * (x / Real.exp 1) ^ (r + 2) * y ^ (s + 1))) :=
    (summable_adaptiveUGF_row (r + 1) (x / Real.exp 1) hy).mul_left (Real.exp 1 * y)
  have h_term : ∀ s : ℕ,
      adaptiveU (r + 2) (s + 2) * x ^ (r + 2) * y ^ (s + 2) =
        (x * y) * (adaptiveU (r + 1) (s + 1) * (x / Real.exp 1) ^ (r + 1) * y ^ (s + 1)) +
          y * (adaptiveU (r + 2) (s + 1) * x ^ (r + 2) * y ^ (s + 1)) -
          (Real.exp 1 * y) *
            (adaptiveU (r + 2) (s + 1) * (x / Real.exp 1) ^ (r + 2) * y ^ (s + 1)) := by
    intro s
    have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hexp_split :
        Real.exp (1 - ((r + 2 : ℕ) : ℝ)) = Real.exp 1 * (Real.exp 1)⁻¹ ^ (r + 2) := by
      have h_split : 1 - ((r + 2 : ℕ) : ℝ) = 1 + (-(((r + 2 : ℕ) : ℝ) * 1)) := by
        push_cast; ring
      rw [h_split, Real.exp_add, Real.exp_neg, Real.exp_nat_mul, inv_pow]
    rw [adaptiveU_recurrence_all r s, hexp_split, div_eq_mul_inv, mul_pow, mul_pow,
      pow_succ y (s + 1), pow_succ x (r + 1), pow_succ (Real.exp 1)⁻¹ (r + 1)]
    field_simp [he_ne]
    ring
  conv_lhs =>
    rw [h_lhs_split, tsum_congr h_term, (he1.add he2).tsum_sub he3, he1.tsum_add he2,
      tsum_mul_left, tsum_mul_left, tsum_mul_left]

/-- Repaired bivariate generating function equation for Remark 4.9 (,
`arxiv.tex:908`): for $|x| < 1$ and $|y| \le 1$,
$$F(x, y)(1 - y) = x y + y (x - e) F(x / e, y).$$
(The source prints $F(x/e, y)(x - e)$ without the factor $y$.) -/
theorem adaptiveUGF_functional_eq {x y : ℝ} (hx : |x| < 1) (hy : |y| ≤ 1) :
    adaptiveUGF x y * (1 - y) = x * y + y * (x - Real.exp 1) * adaptiveUGF (x / Real.exp 1) y := by
  have hx_div : |x / Real.exp 1| < 1 := by
    rw [abs_div, abs_of_pos (Real.exp_pos 1), div_lt_one (Real.exp_pos 1)]
    exact hx.trans (by linarith [Real.exp_one_gt_d9])
  have ho := summable_adaptiveUGF_outer hx hy
  have ho_div := summable_adaptiveUGF_outer hx_div hy
  have ho' : Summable (fun r : ℕ ↦
      ∑' s : ℕ, adaptiveU (r + 2) (s + 1) * x ^ (r + 2) * y ^ (s + 1)) :=
    (summable_nat_add_iff 1).mpr ho
  have ho_div' : Summable (fun r : ℕ ↦
      ∑' s : ℕ, adaptiveU (r + 2) (s + 1) * (x / Real.exp 1) ^ (r + 2) * y ^ (s + 1)) :=
    (summable_nat_add_iff 1).mpr ho_div
  have h1 : Summable (fun r : ℕ ↦
      (x * y) *
        (∑' s : ℕ, adaptiveU (r + 1) (s + 1) * (x / Real.exp 1) ^ (r + 1) * y ^ (s + 1))) :=
    ho_div.mul_left (x * y)
  have h2 : Summable (fun r : ℕ ↦
      y * (∑' s : ℕ, adaptiveU (r + 2) (s + 1) * x ^ (r + 2) * y ^ (s + 1))) :=
    ho'.mul_left y
  have h3 : Summable (fun r : ℕ ↦
      (Real.exp 1 * y) *
        (∑' s : ℕ, adaptiveU (r + 2) (s + 1) * (x / Real.exp 1) ^ (r + 2) * y ^ (s + 1))) :=
    ho_div'.mul_left (Real.exp 1 * y)
  have h_sum_rows :
      (∑' r : ℕ, ∑' s : ℕ, adaptiveU (r + 2) (s + 1) * x ^ (r + 2) * y ^ (s + 1)) =
        (x * y) * adaptiveUGF (x / Real.exp 1) y +
          y * (∑' r : ℕ, ∑' s : ℕ, adaptiveU (r + 2) (s + 1) * x ^ (r + 2) * y ^ (s + 1)) -
          (Real.exp 1 * y) * (∑' r : ℕ, ∑' s : ℕ,
            adaptiveU (r + 2) (s + 1) * (x / Real.exp 1) ^ (r + 2) * y ^ (s + 1)) := by
    conv_lhs =>
      rw [tsum_congr (fun r ↦ adaptiveUGF_row_succ r x hy), (h1.add h2).tsum_sub h3,
        h1.tsum_add h2, tsum_mul_left, tsum_mul_left, tsum_mul_left]
    rfl
  have h_split : adaptiveUGF x y = x * y +
      ∑' r : ℕ, ∑' s : ℕ, adaptiveU (r + 2) (s + 1) * x ^ (r + 2) * y ^ (s + 1) := by
    change (∑' r : ℕ, ∑' s : ℕ, adaptiveU (r + 1) (s + 1) * x ^ (r + 1) * y ^ (s + 1)) =
      x * y + ∑' r : ℕ, ∑' s : ℕ, adaptiveU (r + 2) (s + 1) * x ^ (r + 2) * y ^ (s + 1)
    rw [ho.tsum_eq_zero_add, adaptiveUGF_row_zero]
  have h_split_div : adaptiveUGF (x / Real.exp 1) y = (x / Real.exp 1) * y +
      ∑' r : ℕ, ∑' s : ℕ,
        adaptiveU (r + 2) (s + 1) * (x / Real.exp 1) ^ (r + 2) * y ^ (s + 1) := by
    change (∑' r : ℕ, ∑' s : ℕ,
        adaptiveU (r + 1) (s + 1) * (x / Real.exp 1) ^ (r + 1) * y ^ (s + 1)) =
      (x / Real.exp 1) * y + ∑' r : ℕ, ∑' s : ℕ,
        adaptiveU (r + 2) (s + 1) * (x / Real.exp 1) ^ (r + 2) * y ^ (s + 1)
    rw [ho_div.tsum_eq_zero_add, adaptiveUGF_row_zero]
  have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have h_div_cancel : (Real.exp 1 * y) * ((x / Real.exp 1) * y) = x * y ^ 2 := by
    field_simp [he_ne]
  have h_elim :
      adaptiveUGF x y - x * y =
        x * y * adaptiveUGF (x / Real.exp 1) y + y * (adaptiveUGF x y - x * y) -
          (Real.exp 1 * y) * (adaptiveUGF (x / Real.exp 1) y - (x / Real.exp 1) * y) := by
    set A := ∑' r : ℕ, ∑' s : ℕ, adaptiveU (r + 2) (s + 1) * x ^ (r + 2) * y ^ (s + 1)
    set B := ∑' r : ℕ, ∑' s : ℕ,
      adaptiveU (r + 2) (s + 1) * (x / Real.exp 1) ^ (r + 2) * y ^ (s + 1)
    have hA : A = adaptiveUGF x y - x * y := by linarith [h_split]
    have hB : B = adaptiveUGF (x / Real.exp 1) y - (x / Real.exp 1) * y := by linarith [h_split_div]
    rw [← hA, ← hB]
    exact h_sum_rows
  linear_combination h_elim + h_div_cancel

/-- Substituting $y = 1$ into `adaptiveUGF x y` yields $x / (1 - x)$ for $|x| < 1$
(`Remark 4.9`, `rem:sum_urs`). -/
theorem adaptiveUGF_one_right {x : ℝ} (hx : |x| < 1) :
    adaptiveUGF x 1 = x / (1 - x) := by
  have h_row : ∀ r : ℕ,
      (∑' s : ℕ, adaptiveU (r + 1) (s + 1) * x ^ (r + 1) * (1 : ℝ) ^ (s + 1)) = x ^ (r + 1) := by
    intro r
    simp_rw [one_pow, mul_one, mul_comm (adaptiveU (r + 1) _) (x ^ (r + 1)), tsum_mul_left,
      tsum_adaptiveU (by omega : 1 ≤ r + 1), mul_one]
  rw [adaptiveUGF]
  simp_rw [h_row, pow_succ', tsum_mul_left, tsum_geometric_of_abs_lt_one hx]
  ring

/-- Consequence of substituting $y = 1$ in the functional equation `adaptiveUGF_functional_eq`:
$F(x / e, 1) = x / (e - x)$ for $|x| < 1$. -/
theorem adaptiveUGF_div_exp_one_right {x : ℝ} (hx : |x| < 1) :
    adaptiveUGF (x / Real.exp 1) 1 = x / (Real.exp 1 - x) := by
  have h := adaptiveUGF_functional_eq hx (by norm_num : |(1 : ℝ)| ≤ 1)
  have hne : Real.exp 1 - x ≠ 0 := by
    have : x < 1 := (abs_lt.mp hx).2
    linarith [Real.exp_one_gt_d9]
  rw [sub_self, mul_zero, mul_one, one_mul] at h
  rw [eq_div_iff hne]
  linarith

/-- Strict positivity of `adaptiveUGF x y` for $0 < x < 1$ and $0 < y \le 1$. -/
theorem adaptiveUGF_pos {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    0 < adaptiveUGF x y := by
  have hx : |x| < 1 := abs_lt.mpr ⟨by linarith, hx1⟩
  have hy : |y| ≤ 1 := abs_le.mpr ⟨by linarith, hy1⟩
  have h_row_nonneg : ∀ r : ℕ,
      0 ≤ ∑' s : ℕ, adaptiveU (r + 1) (s + 1) * x ^ (r + 1) * y ^ (s + 1) := fun r ↦
    tsum_nonneg fun s ↦ mul_nonneg (mul_nonneg (adaptiveU_nonneg _ _) (pow_nonneg hx0.le _))
      (pow_nonneg hy0.le _)
  rw [adaptiveUGF, (summable_adaptiveUGF_outer hx hy).tsum_eq_zero_add, adaptiveUGF_row_zero]
  have h_tail : 0 ≤ ∑' r : ℕ, ∑' s : ℕ,
      adaptiveU (r + 1 + 1) (s + 1) * x ^ (r + 1 + 1) * y ^ (s + 1) :=
    tsum_nonneg fun r ↦ h_row_nonneg (r + 1)
  linarith [mul_pos hx0 hy0]

end Papers.arxiv_2205_15418
