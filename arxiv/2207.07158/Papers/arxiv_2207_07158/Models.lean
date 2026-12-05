module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghuvansh R. Saxena, Noah Singer, Madhu
   Sudan, Santhoshini Velusamy, "Streaming complexity of CSPs with randomly ordered
   constraints", arXiv:2207.07158, https://arxiv.org/abs/2207.07158, DOI:
   https://doi.org/10.1137/1.9781611977554.ch156. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Computability.Streaming.MultiPass
public import Papers.arxiv_2207_07158.StreamingModel

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.List.OfFn
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Basic

/-!
# The `Max-CSP(ℱ)` Problem, Minimax `ρ_min(ℱ)`, and One-Wise Independence

This module formalizes Section 1.1.2 (`\label{sec:model:maxcsp}`, `files/01-prelims.tex:75–119`)
of Saxena, Singer, Sudan, and Velusamy, *"Streaming complexity of CSPs with randomly ordered
constraints"* (`arXiv:2207.07158`), under standard Lean axioms:

- Partial-permutation-matrix constraints `KHyperedge k n`, `cspValAt`, `cspVal`, `rhoMin`, and the
  complete proof of **Lemma 1.3** (`\label{lemma:rho}`, `rhoMin_eq_minimax`).
- Promise decision problem `aprxPartial`, **Definition 1.4** (`\label{def:ar}`,
  `IsApproxResistant`), one-wise uniform distributions `IsOneWiseUniform`, strong and weak
  one-wise independence (`SupportsOneWise`, `WeaklySupportsOneWise`), and the constant-one
  formalization-note witness `trivial_allTrue_zero_space_counterexample`.
-/

public section
noncomputable section

namespace Papers.arxiv_2207_07158

open scoped Cslib.Probability.PMF

open scoped BigOperators Cslib.Probability.PMF ENNReal NNReal

/-! ### Section 1.2: The `Max-CSP(ℱ)` Problem -/

section MaxCSP

/-- A `k`-ary Boolean constraint predicate `f : ℤ_q^k → {0, 1}` (`files/01-prelims.tex:78`). -/
abbrev CSPPred (q k : ℕ) : Type := (Fin k → ZMod q) → Bool

/-- A `k`-hyperedge / partial permutation matrix in `{0, 1}^{k × n}` selecting `k` distinct
variables out of `n` (`files/01-prelims.tex:82, 202`). -/
abbrev KHyperedge (k n : ℕ) : Type := Fin k ↪ Fin n

/-- Partial-permutation-matrix action `M x ∈ ℤ_q^k` selecting coordinates `(x (M j))_{j : Fin k}`
(`files/01-prelims.tex:82, 88`). -/
@[expose]
def applyVars {q k n : ℕ} (M : KHyperedge k n) (x : Fin n → ZMod q) : Fin k → ZMod q :=
  fun j ↦ x (M j)

@[simp] lemma applyVars_apply {q k n : ℕ} (M : KHyperedge k n) (x : Fin n → ZMod q) (j : Fin k) :
    applyVars M x j = x (M j) := by rfl

/-- A single constraint `(f, M)` of `Max-CSP_n(ℱ)` (`files/01-prelims.tex:80`). -/
abbrev CSPConstraint (q k n : ℕ) (ℱ : Set (CSPPred q k)) : Type :=
  ↥ℱ × KHyperedge k n

/-- An instance `Ψ` of `Max-CSP_n(ℱ)` as a finite sequence of constraints
(`files/01-prelims.tex:80`). -/
abbrev CSPInstance (q k n : ℕ) (ℱ : Set (CSPPred q k)) : Type :=
  List (CSPConstraint q k n ℱ)

/-- Fraction `val_Ψ(x)` of constraints in `Ψ` satisfied by assignment `x : Fin n → ZMod q`
(`\label{eq:val-x}`, `files/01-prelims.tex:88`), equal to `1` on the empty constraint list. -/
def cspValAt {q k n : ℕ} {ℱ : Set (CSPPred q k)}
    (Ψ : CSPInstance q k n ℱ) (x : Fin n → ZMod q) : ℝ :=
  if Ψ.isEmpty then 1
  else ((Ψ.countP fun C ↦ C.1.1 (applyVars C.2 x)) : ℝ) / (Ψ.length : ℝ)

@[simp] lemma cspValAt_nil {q k n : ℕ} {ℱ : Set (CSPPred q k)} (x : Fin n → ZMod q) :
    cspValAt ([] : CSPInstance q k n ℱ) x = 1 := by rfl

lemma cspValAt_eq_countP_div {q k n : ℕ} {ℱ : Set (CSPPred q k)} {Ψ : CSPInstance q k n ℱ}
    (hΨ : Ψ ≠ []) (x : Fin n → ZMod q) :
    cspValAt Ψ x = ((Ψ.countP fun C ↦ C.1.1 (applyVars C.2 x)) : ℝ) / (Ψ.length : ℝ) := by
  simp [cspValAt, List.isEmpty_eq_false_iff.mpr hΨ]

/-- Formula for `cspValAt` on any nonempty instance `Ψ` as an average over constraints. -/
lemma cspValAt_of_ne_nil {q k n : ℕ} {ℱ : Set (CSPPred q k)}
    {Ψ : CSPInstance q k n ℱ} (hΨ : Ψ ≠ []) (x : Fin n → ZMod q) :
    cspValAt Ψ x =
      ((∑ i : Fin Ψ.length, if Ψ[i].1.1 (applyVars Ψ[i].2 x) then (1 : ℝ) else 0)) /
        (Ψ.length : ℝ) := by
  have hempty : Ψ.isEmpty = false := List.isEmpty_eq_false_iff.mpr hΨ
  simp only [cspValAt, hempty, Bool.false_eq_true, ↓reduceIte]
  congr 1
  clear hΨ hempty
  induction Ψ with
  | nil => simp
  | cons c tl ih =>
    rw [List.countP_cons, Nat.cast_add, ih]
    conv_rhs =>
      change ∑ i : Fin (tl.length + 1),
        if (c :: tl)[i].1.1 (applyVars (c :: tl)[i].2 x) = true then (1 : ℝ) else 0
      rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ]
    by_cases hb : c.1.1 (applyVars c.2 x) = true <;> simp [hb, add_comm]

/-- Permuting the constraints of `Ψ` leaves `cspValAt Ψ x` unchanged. -/
@[simp]
lemma cspValAt_permuteList {q k n : ℕ} {ℱ : Set (CSPPred q k)}
    (Ψ : CSPInstance q k n ℱ) (π : Equiv.Perm (Fin Ψ.length)) (x : Fin n → ZMod q) :
    cspValAt (permuteList Ψ π) x = cspValAt Ψ x := by
  by_cases hΨ : Ψ = []
  · subst hΨ; simp [permuteList_eq_ofFn, cspValAt]
  · have hΨ' : permuteList Ψ π ≠ [] := by
      intro h; apply hΨ; exact List.length_eq_zero_iff.mp (by simpa using congrArg List.length h)
    rw [cspValAt_of_ne_nil hΨ', cspValAt_of_ne_nil hΨ]
    have hlen_r : ((permuteList Ψ π).length : ℝ) = (Ψ.length : ℝ) :=
      congrArg Nat.cast (length_permuteList Ψ π)
    have hnum_eq :
        (∑ i : Fin (permuteList Ψ π).length,
          if (permuteList Ψ π)[i].1.1 (applyVars (permuteList Ψ π)[i].2 x) then (1 : ℝ) else 0) =
        (∑ i : Fin Ψ.length, if Ψ[i].1.1 (applyVars Ψ[i].2 x) then (1 : ℝ) else 0) := by
      let e : Fin (permuteList Ψ π).length ≃ Fin Ψ.length :=
        (finCongr (length_permuteList Ψ π)).trans π
      refine Fintype.sum_equiv e _ _ fun i ↦ ?_
      simp only [Fin.getElem_fin, getElem_permuteList, e]; rfl
    rw [hnum_eq, hlen_r]

/-- Every assignment value `cspValAt Ψ x` lies in `[0, 1]`. -/
lemma cspValAt_mem_Icc {q k n : ℕ} {ℱ : Set (CSPPred q k)}
    (Ψ : CSPInstance q k n ℱ) (x : Fin n → ZMod q) :
    cspValAt Ψ x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hΨ : Ψ.isEmpty
  · simp [cspValAt, hΨ]
  · simp only [cspValAt, hΨ, Bool.false_eq_true, ↓reduceIte]
    have hpos : (0 : ℝ) < Ψ.length :=
      Nat.cast_pos.mpr (List.length_pos_iff.mpr (List.isEmpty_eq_false_iff.mp
        (Bool.eq_false_iff.mpr hΨ)))
    refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).mpr ?_⟩
    exact_mod_cast List.countP_le_length

/-- Maximum fraction `val_Ψ = max_{x ∈ ℤ_q^n} val_Ψ(x)` of satisfiable constraints in `Ψ`
(`\label{eq:val}`, `files/01-prelims.tex:93`). -/
def cspVal {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (Ψ : CSPInstance q k n ℱ) : ℝ :=
  (Finset.univ.image (cspValAt Ψ)).max' (Finset.image_nonempty.mpr Finset.univ_nonempty)

/-- Every assignment achieves value at most `cspVal Ψ`. -/
lemma cspValAt_le_cspVal {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)}
    (Ψ : CSPInstance q k n ℱ) (x : Fin n → ZMod q) :
    cspValAt Ψ x ≤ cspVal Ψ :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))

/-- Some assignment `x : Fin n → ZMod q` attains `cspVal Ψ`. -/
lemma exists_cspValAt_eq_cspVal {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)}
    (Ψ : CSPInstance q k n ℱ) :
    ∃ x : Fin n → ZMod q, cspValAt Ψ x = cspVal Ψ := by
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (Finset.max'_mem (Finset.univ.image (cspValAt Ψ)) _)
  exact ⟨x, hx⟩

/-- Upper-bounding `cspVal Ψ` reduces to upper-bounding `cspValAt Ψ x` for every `x`. -/
lemma cspVal_le_iff {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)}
    (Ψ : CSPInstance q k n ℱ) (c : ℝ) :
    cspVal Ψ ≤ c ↔ ∀ x : Fin n → ZMod q, cspValAt Ψ x ≤ c := by
  simp [cspVal, Finset.max'_le_iff]

/-- The optimal value `cspVal Ψ` lies in `[0, 1]`. -/
lemma cspVal_mem_Icc {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)}
    (Ψ : CSPInstance q k n ℱ) :
    cspVal Ψ ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨x, hx⟩ := exists_cspValAt_eq_cspVal Ψ
  rw [← hx]
  exact cspValAt_mem_Icc Ψ x

/-- Permuting a CSP instance preserves its optimal value `cspVal`. -/
@[simp]
lemma cspVal_permuteList {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)}
    (Ψ : CSPInstance q k n ℱ) (π : Equiv.Perm (Fin Ψ.length)) :
    cspVal (permuteList Ψ π) = cspVal Ψ := by
  apply le_antisymm
  · rw [cspVal_le_iff]; intro x; rw [cspValAt_permuteList]; exact cspValAt_le_cspVal Ψ x
  · rw [cspVal_le_iff]; intro x; rw [← cspValAt_permuteList Ψ π x]; exact cspValAt_le_cspVal _ x

/-- Set of optimal values of all nonempty `Max-CSP_n(ℱ)` instances over all `n ≥ k`. -/
def cspValSet {q k : ℕ} [NeZero q] (ℱ : Set (CSPPred q k)) : Set ℝ :=
  { v : ℝ | ∃ (n : ℕ) (_ : k ≤ n) (Ψ : CSPInstance q k n ℱ), Ψ ≠ [] ∧ v = cspVal Ψ }

/-- Infimum value `ρ_min(ℱ) = inf_{n, Ψ} val_Ψ` over all nonempty `Max-CSP_n(ℱ)` instances
(`\label{eq:rho}`, `files/01-prelims.tex:99`). -/
def rhoMin {q k : ℕ} [NeZero q] (ℱ : Set (CSPPred q k)) : ℝ :=
  sInf (cspValSet ℱ)

/-- For nonempty `ℱ`, `cspValSet ℱ` is nonempty and bounded below by `0`. -/
lemma cspValSet_nonempty_and_bddBelow {q k : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)}
    (hℱ : ℱ.Nonempty) :
    (cspValSet ℱ).Nonempty ∧ BddBelow (cspValSet ℱ) := by
  obtain ⟨f, hf⟩ := hℱ
  refine ⟨⟨cspVal [((⟨f, hf⟩ : ↥ℱ), Function.Embedding.refl (Fin k))],
    k, le_rfl, [((⟨f, hf⟩ : ↥ℱ), Function.Embedding.refl (Fin k))],
    List.cons_ne_nil _ _, rfl⟩,
    ⟨0, fun v ⟨_, _, Ψ, _, hv⟩ ↦ hv ▸ (cspVal_mem_Icc Ψ).1⟩⟩

/-- For nonempty `ℱ`, `rhoMin ℱ ∈ [0, 1]` and `rhoMin ℱ ≤ cspVal Ψ` for every nonempty `Ψ`. -/
lemma rhoMin_le_cspVal {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hn : k ≤ n)
    {Ψ : CSPInstance q k n ℱ} (hΨ : Ψ ≠ []) :
    rhoMin ℱ ≤ cspVal Ψ :=
  csInf_le ⟨0, fun _ ⟨_, _, Ψ', _, hv⟩ ↦ hv ▸ (cspVal_mem_Icc Ψ').1⟩ ⟨n, hn, Ψ, hΨ, rfl⟩

/-- For nonempty `ℱ`, `rhoMin ℱ` lies in `[0, 1]`. -/
lemma rhoMin_mem_Icc {q k : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hℱ : ℱ.Nonempty) :
    rhoMin ℱ ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨⟨v, hv_mem⟩, hbdd⟩ := cspValSet_nonempty_and_bddBelow hℱ
  refine ⟨le_csInf ⟨v, hv_mem⟩ fun _ ⟨_, _, Ψ', _, hw⟩ ↦ hw ▸ (cspVal_mem_Icc Ψ').1, ?_⟩
  have hle := csInf_le hbdd hv_mem
  obtain ⟨_, _, Ψ, _, rfl⟩ := hv_mem
  exact hle.trans (cspVal_mem_Icc Ψ).2

/-- Expected satisfaction probability `𝔼_{f ~ D, a ~ (D')^k}[f(a)]` under a predicate distribution
`D` and product assignment marginal `D'` (`files/01-prelims.tex:106`). -/
private def finSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

private lemma isCompact_finSimplex (ι : Type*) [Fintype ι] : IsCompact (finSimplex ι) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : ι ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_ ?_
  · have hcl1 : IsClosed {w : ι → ℝ | ∀ i, 0 ≤ w i} := by
      simpa only [Set.ofPred_forall] using isClosed_iInter fun i ↦ isClosed_le continuous_const
        (continuous_apply i)
    exact hcl1.inter
      (isClosed_eq (by fun_prop) continuous_const)
  · exact fun w hw i _ ↦ ⟨hw.1 i,
      (Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)).trans_eq hw.2⟩

/-- Bilinear simplex payoff `∑_{f ∈ ℱ} w_f ∑_{a ∈ ℤ_q^k} (∏_j u_{a_j}) 1_{f(a)}` extending
`cspProdExpect` to real weight vectors on the simplex. -/
def cspSimplexPayoff {q k : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)}
    (w : ↥ℱ → ℝ) (u : ZMod q → ℝ) : ℝ := by
  classical
  exact ∑ f : ↥ℱ, w f * ∑ a : Fin k → ZMod q, (∏ j : Fin k, u (a j)) * (if f.1 a then 1 else 0)

private lemma cspSimplexPayoff_eq_sum {q k : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} [Fintype ↥ℱ]
    (w : ↥ℱ → ℝ) (u : ZMod q → ℝ) :
    cspSimplexPayoff w u =
      ∑ f : ↥ℱ, w f * ∑ a : Fin k → ZMod q, (∏ j : Fin k, u (a j)) * (if f.1 a then 1 else 0) := by
  unfold cspSimplexPayoff; convert rfl

/-- PMF specialization of `𝔼_{f ~ D, a ~ (D')^k}[f(a)]` (`files/01-prelims.tex:106`). -/
def cspProdExpect {q k : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)}
    (D : PMF ↥ℱ) (D' : PMF (ZMod q)) : ℝ :=
  cspSimplexPayoff (fun f ↦ (D f).toReal) (fun a ↦ (D' a).toReal)

private lemma pmf_of_stdSimplex {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : w ∈ finSimplex ι) :
    ∃ D : PMF ι, ∀ i : ι, (D i).toReal = w i := by
  refine ⟨PMF.ofFintype (fun i ↦ ENNReal.ofReal (w i)) ?_,
    fun i ↦ ENNReal.toReal_ofReal (hw.1 i)⟩
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw.1 i, hw.2, ENNReal.ofReal_one]

private lemma toReal_mem_stdSimplex {ι : Type*} [Fintype ι] (D : PMF ι) :
    (fun i ↦ (D i).toReal) ∈ finSimplex ι := by
  refine ⟨fun i ↦ ENNReal.toReal_nonneg, ?_⟩
  have h := congrArg ENNReal.toReal D.tsum_coe
  rwa [tsum_fintype, ENNReal.toReal_sum fun i _ ↦ D.apply_ne_top i, ENNReal.toReal_one] at h

/-- Number of non-injective tuples `g : Fin k → Fin n` is at most `k ^ 2 * n ^ (k - 1)` for
`1 ≤ n`, so the collision probability under uniform `Fin k → Fin n` is at most `k ^ 2 / n`. -/
lemma collision_prob_le {k n : ℕ} (hn : 0 < n) :
    ((Finset.univ.filter fun g : Fin k → Fin n ↦ ¬ Function.Injective g).card : ℝ) /
        ((n : ℝ) ^ k) ≤ (k : ℝ) ^ 2 / (n : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hempty : (Finset.univ.filter fun g : Fin 0 → Fin n ↦ ¬ Function.Injective g) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun _ _ h ↦ h fun i ↦ Fin.elim0 i
    rw [hempty]; simp
  have hsub : (Finset.univ.filter fun g : Fin k → Fin n ↦ ¬ Function.Injective g) ⊆
      (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2).biUnion
        (fun p ↦ Finset.univ.filter fun g : Fin k → Fin n ↦ g p.1 = g p.2) := by
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.Injective, not_forall] at hg
    obtain ⟨i, j, hij, hne⟩ := hg
    exact Finset.mem_biUnion.mpr ⟨(i, j), by simp [hne], by simp [hij]⟩
  have hpair_card : ∀ p : Fin k × Fin k, p.1 ≠ p.2 →
      (Finset.univ.filter fun g : Fin k → Fin n ↦ g p.1 = g p.2).card = n ^ (k - 1) := by
    rintro ⟨i, j⟩ hij
    let e : {g : Fin k → Fin n // g i = g j} ≃ ({r : Fin k // r ≠ j} → Fin n) :=
      { toFun := fun g r ↦ g.1 r.1
        invFun := fun h ↦ ⟨fun r ↦ if hr : r = j then h ⟨i, hij⟩ else h ⟨r, hr⟩, by
          simp [hij]⟩
        left_inv := fun g ↦ Subtype.ext (funext fun r ↦ by
          by_cases hr : r = j
          · subst hr; simp only [↓reduceDIte]; exact g.2
          · simp [hr])
        right_inv := fun h ↦ funext fun r ↦ by simp [r.2] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
    congr 1
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hcard_le :
      (Finset.univ.filter fun g : Fin k → Fin n ↦ ¬ Function.Injective g).card ≤
        k ^ 2 * n ^ (k - 1) := by
    calc (Finset.univ.filter fun g : Fin k → Fin n ↦ ¬ Function.Injective g).card
        ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 ≠ p.2),
            (Finset.univ.filter fun g : Fin k → Fin n ↦ g p.1 = g p.2).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ = (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2).card * n ^ (k - 1) := by
          rw [Finset.sum_congr rfl fun p hp ↦ hpair_card p (Finset.mem_filter.mp hp).2,
            Finset.sum_const, smul_eq_mul]
      _ ≤ k ^ 2 * n ^ (k - 1) := by
          refine Nat.mul_le_mul_right _ ?_
          calc (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2).card
              ≤ (Finset.univ : Finset (Fin k × Fin k)).card := Finset.card_filter_le _ _
            _ = k ^ 2 := by simp [sq]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  calc ((Finset.univ.filter fun g : Fin k → Fin n ↦ ¬ Function.Injective g).card : ℝ) /
          ((n : ℝ) ^ k)
      ≤ ((k : ℝ) ^ 2 * (n : ℝ) ^ (k - 1)) / ((n : ℝ) ^ (k - 1) * (n : ℝ)) := by
        rw [← hpow]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
    _ = (k : ℝ) ^ 2 / (n : ℝ) := by
        rw [mul_comm ((k : ℝ) ^ 2), mul_div_mul_left _ _ (pow_ne_zero _ hn_pos.ne')]

/-- Total variation distance between the uniform partial-permutation distribution
`Cslib.Probability.PMF.uniformOfFintype (Fin k ↪ Fin n)` (viewed inside `Fin k → Fin n`) and the
  uniform tuple
distribution `Cslib.Probability.PMF.uniformOfFintype (Fin k → Fin n)` is at most `k ^ 2 / n` (`k ≤
  n, 1 ≤ n`). -/
lemma tv_uniform_emb_le {k n : ℕ} (hkn : k ≤ n) (hn : 0 < n) :
    have : Nonempty (Fin k ↪ Fin n) := ⟨Fin.castLEEmb hkn⟩
    have : Nonempty (Fin k → Fin n) := ⟨fun j ↦ Fin.castLE hkn j⟩
    dist ((Cslib.Probability.PMF.uniformOfFintype (Fin k ↪ Fin n)).map (fun M j ↦ M j))
        (Cslib.Probability.PMF.uniformOfFintype (Fin k → Fin n)) ≤ (k : ℝ) ^ 2 / (n : ℝ) := by
  classical
  let : Nonempty (Fin k ↪ Fin n) := ⟨Fin.castLEEmb hkn⟩
  let : Nonempty (Fin k → Fin n) := ⟨fun j ↦ Fin.castLE hkn j⟩
  let P := (Cslib.Probability.PMF.uniformOfFintype (Fin k ↪ Fin n)).map (fun M : Fin k ↪ Fin n ↦
    (M : Fin k → Fin n))
  let Q := Cslib.Probability.PMF.uniformOfFintype (Fin k → Fin n)
  let S : Finset (Fin k → Fin n) := Finset.univ.filter Function.Injective
  have hS_card : S.card = Fintype.card (Fin k ↪ Fin n) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun g ↦ ⟨g.1, g.2⟩
        invFun := fun M ↦ ⟨M, M.injective⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hS_pos : (0 : ℝ) < S.card := by rw [hS_card]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hN_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hn) k
  have hS_le : (S.card : ℝ) ≤ (n : ℝ) ^ k := by
    have h := Finset.card_filter_le (Finset.univ : Finset (Fin k → Fin n)) Function.Injective
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
    exact_mod_cast h
  have hP_val : ∀ g : Fin k → Fin n, (P g).toReal = if g ∈ S then (S.card : ℝ)⁻¹ else 0 :=
    fun g ↦ by
    simp only [P, PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.uniformOfFintype_apply,
      ← hS_card]
    by_cases hg : g ∈ S
    · have hinj : Function.Injective g := (Finset.mem_filter.mp hg).2
      rw [Finset.sum_eq_single ⟨g, hinj⟩]
      · simp [hg]
      · intro M _ hM
        have hne : g ≠ (M : Fin k → Fin n) :=
          fun hEq ↦ hM (Function.Embedding.ext (congrFun hEq.symm))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hni : ¬ Function.Injective g :=
      fun hi ↦ hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      have hz : (∑ M : Fin k ↪ Fin n,
          if g = (M : Fin k → Fin n) then (S.card : ℝ≥0∞)⁻¹ else 0) = 0 :=
        Finset.sum_eq_zero fun M _ ↦ by
          split_ifs with hEq
          · exact absurd (hEq ▸ M.injective) hni
          · rfl
      simp [hg, hz]
  have hQ_val : ∀ g : Fin k → Fin n, (Q g).toReal = ((n : ℝ) ^ k)⁻¹ := fun g ↦ by
    simp [Q, Cslib.Probability.PMF.uniformOfFintype_apply]
  change dist P Q ≤ _
  rw [Cslib.Probability.PMF.dist_eq]
  have hsum : (∑ g : Fin k → Fin n, |(P g).toReal - (Q g).toReal|) =
      2 * (1 - (S.card : ℝ) / (n : ℝ) ^ k) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
    have h1 : ∑ g ∈ Finset.univ.filter (· ∈ S), |(P g).toReal - (Q g).toReal| =
        1 - (S.card : ℝ) / (n : ℝ) ^ k := by
      have hge : ((n : ℝ) ^ k)⁻¹ ≤ (S.card : ℝ)⁻¹ := inv_anti₀ hS_pos hS_le
      have hcongr : ∀ g ∈ Finset.univ.filter (· ∈ S),
          |(P g).toReal - (Q g).toReal| = (S.card : ℝ)⁻¹ - ((n : ℝ) ^ k)⁻¹ := fun g hg ↦ by
        have hgS : g ∈ S := (Finset.mem_filter.mp hg).2
        rw [hP_val g, ite_eq_left hgS, hQ_val g, abs_of_nonneg (sub_nonneg.mpr hge)]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
        show Finset.univ.filter (· ∈ S) = S by ext g; simp, nsmul_eq_mul, mul_sub,
        mul_inv_cancel₀ hS_pos.ne', div_eq_mul_inv]
    have h2 : ∑ g ∈ Finset.univ.filter (· ∉ S), |(P g).toReal - (Q g).toReal| =
        1 - (S.card : ℝ) / (n : ℝ) ^ k := by
      have hcongr : ∀ g ∈ Finset.univ.filter (· ∉ S),
          |(P g).toReal - (Q g).toReal| = ((n : ℝ) ^ k)⁻¹ := fun g hg ↦ by
        have hgS : g ∉ S := (Finset.mem_filter.mp hg).2
        rw [hP_val g, ite_eq_right hgS, hQ_val g, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      have hcard_c : ((Finset.univ.filter (· ∉ S)).card : ℝ) = (n : ℝ) ^ k - (S.card : ℝ) := by
        have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := (· ∈ S))
        rw [show Finset.univ.filter (· ∈ S) = S by ext g; simp, Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hadd
        have hreal : (S.card : ℝ) + ((Finset.univ.filter (· ∉ S)).card : ℝ) = (n : ℝ) ^ k := by
          exact_mod_cast hadd
        linarith
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hcard_c, sub_mul,
        mul_inv_cancel₀ hN_pos.ne', div_eq_mul_inv]
    rw [h1, h2]; ring
  rw [hsum, mul_div_cancel_left₀ _ two_ne_zero]
  have hcomp : 1 - (S.card : ℝ) / (n : ℝ) ^ k =
      ((Finset.univ.filter fun g : Fin k → Fin n ↦ ¬ Function.Injective g).card : ℝ) /
        (n : ℝ) ^ k := by
    have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := (Function.Injective : (Fin k → Fin n) → Prop))
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hadd
    have hreal : (S.card : ℝ) +
        ((Finset.univ.filter fun g : Fin k → Fin n ↦ ¬ Function.Injective g).card : ℝ) =
        (n : ℝ) ^ k := by exact_mod_cast hadd
    field_simp [hN_pos.ne']
    linarith
  rw [hcomp]
  exact collision_prob_le hn

/-- Event-probability difference under any `[0, 1]`-valued test is bounded by total variation
distance `dist P Q`. -/
lemma expect_sub_le_dist {Ω : Type*} [Fintype Ω] (P Q : PMF Ω) (g : Ω → ℝ)
    (hg : ∀ ω, g ω ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ ω, (P ω).toReal * g ω) - ∑ ω, (Q ω).toReal * g ω| ≤ dist P Q := by
  have hshift : (∑ ω, (P ω).toReal * g ω) - (∑ ω, (Q ω).toReal * g ω) =
      (∑ ω, (P ω).toReal * (g ω - 1 / 2)) - (∑ ω, (Q ω).toReal * (g ω - 1 / 2)) := by
    have hP : ∑ ω, (P ω).toReal = 1 := (toReal_mem_stdSimplex P).2
    have hQ : ∑ ω, (Q ω).toReal = 1 := (toReal_mem_stdSimplex Q).2
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP, hQ]
    ring
  rw [hshift, Cslib.Probability.PMF.dist_eq, ← Finset.sum_sub_distrib]
  calc |∑ ω, ((P ω).toReal * (g ω - 1 / 2) - (Q ω).toReal * (g ω - 1 / 2))|
      ≤ ∑ ω, |((P ω).toReal - (Q ω).toReal) * (g ω - 1 / 2)| := by
        simpa [sub_mul] using Finset.abs_sum_le_sum_abs
          (fun ω ↦ (P ω).toReal * (g ω - 1 / 2) - (Q ω).toReal * (g ω - 1 / 2)) Finset.univ
    _ ≤ ∑ ω, |(P ω).toReal - (Q ω).toReal| * (1 / 2) := by
        refine Finset.sum_le_sum fun ω _ ↦ ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) (abs_nonneg _)
        have := hg ω; constructor <;> linarith [this.1, this.2]
    _ = (∑ ω, |(P ω).toReal - (Q ω).toReal|) / 2 := by
        rw [← Finset.sum_mul]; ring

private lemma prod_expect_injective {q k n : ℕ} [NeZero q] (u : ZMod q → ℝ)
    (hu : u ∈ finSimplex (ZMod q)) (f : CSPPred q k) (M : KHyperedge k n) :
    ∑ x : Fin n → ZMod q, (∏ i : Fin n, u (x i)) * (if f (applyVars M x) then (1 : ℝ) else 0) =
      ∑ a : Fin k → ZMod q, (∏ j : Fin k, u (a j)) * (if f a then 1 else 0) := by
  classical
  let S : Finset (Fin n) := Finset.univ.map M
  let eCoord : (Fin k → ZMod q) × ({i : Fin n // i ∉ S} → ZMod q) ≃ (Fin n → ZMod q) :=
    { toFun := fun ⟨a, b⟩ i ↦
        if hi : i ∈ S then
          a (Classical.choose (Finset.mem_map.mp hi))
        else b ⟨i, hi⟩
      invFun := fun x ↦ (fun j ↦ x (M j), fun r ↦ x r.1)
      left_inv := fun ⟨a, b⟩ ↦ by
        ext j
        · have hj : M j ∈ S := Finset.mem_map_of_mem M (Finset.mem_univ j)
          have hch : Classical.choose (Finset.mem_map.mp hj) = j :=
            M.injective (Classical.choose_spec (Finset.mem_map.mp hj)).2
          simp only [hj, ↓reduceDIte, hch]
        · simp only [j.2, ↓reduceDIte]
      right_inv := fun x ↦ funext fun i ↦ by
        by_cases hi : i ∈ S
        · have hspec := (Classical.choose_spec (Finset.mem_map.mp hi)).2
          simp only [hi, ↓reduceDIte]; exact congrArg x hspec
        · simp only [hi, ↓reduceDIte] }
  rw [← Fintype.sum_equiv eCoord _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have happ : ∀ b, applyVars M (eCoord (a, b)) = a := fun b ↦ funext fun j ↦ by
    have hj : M j ∈ S := Finset.mem_map_of_mem M (Finset.mem_univ j)
    have hch : Classical.choose (Finset.mem_map.mp hj) = j :=
      M.injective (Classical.choose_spec (Finset.mem_map.mp hj)).2
    simp only [applyVars, eCoord, Equiv.coe_fn_mk, hj, ↓reduceDIte, hch]
  have hprod : ∀ b, ∏ i : Fin n, u (eCoord (a, b) i) =
      (∏ j : Fin k, u (a j)) * ∏ r : {i : Fin n // i ∉ S}, u (b r) := fun b ↦ by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
    congr 1
    · rw [show Finset.univ.filter (· ∈ S) = S by ext i; simp, Finset.prod_map]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      change u (applyVars M (eCoord (a, b)) j) = u (a j)
      rw [happ b]
    · rw [← Finset.prod_attach (Finset.univ.filter (· ∉ S)) (fun i ↦ u (eCoord (a, b) i))]
      refine Fintype.prod_equiv
        { toFun := fun r ↦ ⟨r.1, (Finset.mem_filter.mp r.2).2⟩
          invFun := fun r ↦ ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl } _ _ fun r ↦ ?_
      have hr : r.1 ∉ S := (Finset.mem_filter.mp r.2).2
      simp [eCoord, hr]
  simp_rw [happ, hprod]
  have hrest : (∑ b : {i : Fin n // i ∉ S} → ZMod q, ∏ r, u (b r)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : {i : Fin n // i ∉ S}) (c : ZMod q) ↦ u c)]
    simp [hu.2]
  have hpull : ∀ b : {i : Fin n // i ∉ S} → ZMod q,
      ((∏ j : Fin k, u (a j)) * ∏ r, u (b r)) * (if f a then (1 : ℝ) else 0) =
        ((∏ j : Fin k, u (a j)) * (if f a then 1 else 0)) * ∏ r, u (b r) := fun _ ↦ by ring
  simp_rw [hpull, ← Finset.mul_sum, hrest, mul_one]

private lemma simplex_max_exists {q k : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (w : ↥ℱ → ℝ) :
    ∃ u ∈ finSimplex (ZMod q), ∀ u' ∈ finSimplex (ZMod q),
      cspSimplexPayoff w u' ≤ cspSimplexPayoff w u := by
  have hcomp : IsCompact (finSimplex (ZMod q)) := isCompact_finSimplex (ZMod q)
  have hne : (finSimplex (ZMod q)).Nonempty :=
    ⟨fun _ ↦ (q : ℝ)⁻¹, fun _ ↦ by positivity, by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne q))]⟩
  have hcont : Continuous (cspSimplexPayoff w) := by
    classical unfold cspSimplexPayoff; fun_prop
  exact hcomp.exists_isMaxOn hne hcont.continuousOn

private lemma simplex_sup_continuous {q k : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} :
    Continuous (fun w : ↥ℱ → ℝ ↦ sSup (cspSimplexPayoff w '' finSimplex (ZMod q))) := by
  classical
  rw [Metric.continuous_iff]
  intro w ε hε
  refine ⟨ε / (Fintype.card ↥ℱ + 1 : ℝ), by positivity, fun w' hww' ↦ ?_⟩
  have hne : (finSimplex (ZMod q)).Nonempty :=
    ⟨fun _ ↦ (q : ℝ)⁻¹, fun _ ↦ by positivity, by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne q))]⟩
  have hpt : ∀ u ∈ finSimplex (ZMod q),
      |cspSimplexPayoff w' u - cspSimplexPayoff w u| ≤
        (Fintype.card ↥ℱ : ℝ) * dist w' w := fun u hu ↦ by
    have hsub_eq : cspSimplexPayoff w' u - cspSimplexPayoff w u =
        ∑ f : ↥ℱ, (w' f - w f) *
          ∑ a : Fin k → ZMod q, (∏ j, u (a j)) * (if f.1 a then 1 else 0) := by
      simp only [cspSimplexPayoff_eq_sum, ← Finset.sum_sub_distrib, sub_mul]
    rw [hsub_eq]
    calc |∑ f : ↥ℱ, (w' f - w f) *
            ∑ a : Fin k → ZMod q, (∏ j, u (a j)) * (if f.1 a then 1 else 0)|
        ≤ ∑ f : ↥ℱ, |w' f - w f| *
            |∑ a : Fin k → ZMod q, (∏ j, u (a j)) * (if f.1 a then 1 else 0)| := by
          refine (Finset.abs_sum_le_sum_abs _ Finset.univ).trans_eq ?_
          exact Finset.sum_congr rfl fun f _ ↦ abs_mul _ _
      _ ≤ ∑ _f : ↥ℱ, dist w' w * 1 := by
          refine Finset.sum_le_sum fun f _ ↦ mul_le_mul (dist_le_pi_dist w' w f) ?_
            (abs_nonneg _) dist_nonneg
          rw [abs_of_nonneg (Finset.sum_nonneg fun a _ ↦ mul_nonneg
            (Finset.prod_nonneg fun j _ ↦ hu.1 _) (by split_ifs <;> norm_num))]
          calc ∑ a : Fin k → ZMod q, (∏ j, u (a j)) * (if f.1 a then (1 : ℝ) else 0)
              ≤ ∑ a : Fin k → ZMod q, ∏ j, u (a j) :=
                Finset.sum_le_sum fun a _ ↦ mul_le_of_le_one_right
                  (Finset.prod_nonneg fun j _ ↦ hu.1 _) (by split_ifs <;> norm_num)
            _ = 1 := by
                rw [← Fintype.prod_sum (fun (_ : Fin k) (c : ZMod q) ↦ u c)]
                simp [hu.2]
      _ = (Fintype.card ↥ℱ : ℝ) * dist w' w := by simp
  obtain ⟨u₁, hu₁, hmax₁⟩ := simplex_max_exists w
  obtain ⟨u₂, hu₂, hmax₂⟩ := simplex_max_exists w'
  have hsup₁ : sSup (cspSimplexPayoff w '' finSimplex (ZMod q)) = cspSimplexPayoff w u₁ :=
    le_antisymm (csSup_le (hne.image _) (by rintro _ ⟨u, hu, rfl⟩; exact hmax₁ u hu))
      (le_csSup (IsCompact.bddAbove
        ((isCompact_finSimplex _).image (by classical unfold cspSimplexPayoff; fun_prop)))
        ⟨u₁, hu₁, rfl⟩)
  have hsup₂ : sSup (cspSimplexPayoff w' '' finSimplex (ZMod q)) = cspSimplexPayoff w' u₂ :=
    le_antisymm (csSup_le (hne.image _) (by rintro _ ⟨u, hu, rfl⟩; exact hmax₂ u hu))
      (le_csSup (IsCompact.bddAbove
        ((isCompact_finSimplex _).image (by classical unfold cspSimplexPayoff; fun_prop)))
        ⟨u₂, hu₂, rfl⟩)
  rw [Real.dist_eq, hsup₂, hsup₁, abs_lt]
  have hb₁ := (abs_le.mp (hpt u₁ hu₁)).1
  have hb₂ := (abs_le.mp (hpt u₂ hu₂)).2
  have hbound : (Fintype.card ↥ℱ : ℝ) * dist w' w < ε := by
    have hfrac : (Fintype.card ↥ℱ : ℝ) * (ε / (Fintype.card ↥ℱ + 1 : ℝ)) < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      linarith
    rcases Nat.eq_zero_or_pos (Fintype.card ↥ℱ) with hc | hc
    · simp [hc, hε]
    · exact (mul_lt_mul_of_pos_left hww' (Nat.cast_pos.mpr hc)).trans hfrac
  have hm₁ := hmax₁ u₂ hu₂
  have hm₂ := hmax₂ u₁ hu₁
  constructor <;> linarith

private lemma sSup_cspProdExpect_eq {q k : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (D : PMF ↥ℱ) :
    sSup (Set.range (cspProdExpect D)) =
      sSup (cspSimplexPayoff (fun f ↦ (D f).toReal) '' finSimplex (ZMod q)) := by
  congr 1
  ext v
  simp only [Set.mem_range, Set.mem_image, cspProdExpect]
  refine ⟨fun ⟨D', hD'⟩ ↦ ⟨fun a ↦ (D' a).toReal, toReal_mem_stdSimplex D', hD'⟩,
    fun ⟨u, hu, huv⟩ ↦ ?_⟩
  obtain ⟨D', hD'⟩ := pmf_of_stdSimplex u hu
  exact ⟨D', by simpa [funext hD'] using huv⟩

private lemma exists_nat_weights_approx {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (hw : w ∈ finSimplex ι) {η : ℝ} (hη : 0 < η) :
    ∃ (c : ι → ℕ), 0 < ∑ i, c i ∧
      ∀ i, |(c i : ℝ) / (∑ j, c j : ℝ) - w i| ≤ η := by
  let d := Fintype.card ι
  have hd_pos : 0 < d := Fintype.card_pos
  obtain ⟨M, hM⟩ := exists_nat_gt ((d : ℝ) / η)
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by
    simp [h0] at hM; linarith [div_pos (Nat.cast_pos.mpr hd_pos) hη]
  have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  let base : ι → ℕ := fun i ↦ ⌊(M : ℝ) * w i⌋₊
  have hbase_le : ∀ i, (base i : ℝ) ≤ (M : ℝ) * w i := fun i ↦
    Nat.floor_le (mul_nonneg hM_real.le (hw.1 i))
  have hbase_gt : ∀ i, (M : ℝ) * w i - 1 < (base i : ℝ) := fun i ↦
    Nat.sub_one_lt_floor _
  have hsum_le : ∑ i, base i ≤ M := by
    have h : (∑ i, (base i : ℝ)) ≤ M := by
      calc ∑ i, (base i : ℝ) ≤ ∑ i, (M : ℝ) * w i := Finset.sum_le_sum fun i _ ↦ hbase_le i
        _ = (M : ℝ) * ∑ i, w i := (Finset.mul_sum _ _ _).symm
        _ = M := by rw [hw.2, mul_one]
    exact_mod_cast h
  let rem : ℕ := M - ∑ i, base i
  have hrem_le : (rem : ℝ) ≤ d := by
    have hlt : (M : ℝ) - d < ∑ i, (base i : ℝ) := by
      have h1 : ∑ i : ι, ((M : ℝ) * w i - 1) < ∑ i, (base i : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hbase_gt i
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hw.2, mul_one, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul] at h1
      simpa [d] using h1
    have hrem_eq : (rem : ℝ) = (M : ℝ) - ∑ i, (base i : ℝ) := by
      rw [Nat.cast_sub hsum_le, Nat.cast_sum]
    linarith
  let i₀ : ι := Classical.arbitrary ι
  classical
  let c : ι → ℕ := fun i ↦ base i + if i = i₀ then rem else 0
  have hsum_c : ∑ i, c i = M := by
    simp only [c, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Nat.add_sub_of_le hsum_le
  refine ⟨c, hsum_c.symm ▸ hM_pos, fun i ↦ ?_⟩
  have hsum_cast : (∑ j, c j : ℝ) = M := by exact_mod_cast hsum_c
  rw [hsum_cast]
  have hci_lo : (M : ℝ) * w i - 1 ≤ (c i : ℝ) := by
    have hb := (hbase_gt i).le
    have hge : (base i : ℝ) ≤ (c i : ℝ) := by exact_mod_cast Nat.le_add_right (base i) _
    linarith
  have hci_hi : (c i : ℝ) ≤ (M : ℝ) * w i + d := by
    have hb := hbase_le i
    by_cases hi : i = i₀
    · subst hi; simp only [c, ↓reduceIte, Nat.cast_add]; linarith [hb, hrem_le]
    · simp only [c, hi, ↓reduceIte, add_zero]; linarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
  have hdM : (d : ℝ) / (M : ℝ) ≤ η := by
    rw [div_le_iff₀ hM_real]
    have h := (div_lt_iff₀ hη).mp hM
    linarith [mul_comm η (M : ℝ)]
  refine (abs_le.mpr ⟨?_, ?_⟩).trans hdM
  · have : -(d : ℝ) ≤ (c i : ℝ) - (M : ℝ) * w i := by linarith
    rw [div_sub' hM_real.ne', neg_le_iff_add_nonneg, ← add_div]
    exact div_nonneg (by linarith) hM_real.le
  · rw [div_sub' hM_real.ne']; exact div_le_div_of_nonneg_right (by linarith) hM_real.le

/-- **Lemma 1.3** (`\label{lemma:rho}`, `files/01-prelims.tex:102–108`; Chou, Golovnev, Sudan, and
Velusamy, FOCS 2021, Proposition 2.12): for any nonempty family `ℱ` of predicates
`ℤ_q^k → {0, 1}`, `ρ_min(ℱ) = min_{D ∈ Δ(ℱ)} max_{D' ∈ Δ(ℤ_q)} 𝔼_{f ~ D, a ~ (D')^k}[f(a)]`, with
both the outer minimum over `D` and every inner maximum over `D'` attained. -/
theorem rhoMin_eq_minimax {q k : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hℱ : ℱ.Nonempty) :
    (∀ D : PMF ↥ℱ, ∃ D' : PMF (ZMod q),
      cspProdExpect D D' = sSup (Set.range (cspProdExpect D)) ∧
      ∀ D'' : PMF (ZMod q), cspProdExpect D D'' ≤ cspProdExpect D D') ∧
    (∃ D : PMF ↥ℱ,
      rhoMin ℱ = sSup (Set.range (cspProdExpect D)) ∧
      ∀ D₁ : PMF ↥ℱ, sSup (Set.range (cspProdExpect D)) ≤ sSup (Set.range (cspProdExpect D₁))) := by
  classical
  have : Nonempty ↥ℱ := hℱ.to_subtype
  -- Part 1: every inner supremum over `D' : PMF (ZMod q)` is attained.
  have hinner : ∀ D : PMF ↥ℱ, ∃ D' : PMF (ZMod q),
      cspProdExpect D D' = sSup (Set.range (cspProdExpect D)) ∧
      ∀ D'' : PMF (ZMod q), cspProdExpect D D'' ≤ cspProdExpect D D' := fun D ↦ by
    obtain ⟨u, hu, hmax⟩ := simplex_max_exists (fun f ↦ (D f).toReal)
    obtain ⟨D', hD'⟩ := pmf_of_stdSimplex u hu
    have hle : ∀ D'' : PMF (ZMod q), cspProdExpect D D'' ≤ cspProdExpect D D' := fun D'' ↦ by
      simpa only [cspProdExpect, funext hD'] using hmax _ (toReal_mem_stdSimplex D'')
    refine ⟨D', le_antisymm ?_ ?_, hle⟩
    · exact le_csSup ⟨cspProdExpect D D', by rintro _ ⟨D'', rfl⟩; exact hle D''⟩ ⟨D', rfl⟩
    · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨D'', rfl⟩; exact hle D'')
  -- Part 2: attain outer minimum `w*` on compact `finSimplex ↥ℱ`.
  let G : (↥ℱ → ℝ) → ℝ := fun w ↦ sSup (cspSimplexPayoff w '' finSimplex (ZMod q))
  obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_finSimplex ↥ℱ).exists_isMinOn
    ⟨fun _ ↦ (Fintype.card ↥ℱ : ℝ)⁻¹, fun _ ↦ by positivity, by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]⟩
    simplex_sup_continuous.continuousOn
  obtain ⟨D₀, hD₀⟩ := pmf_of_stdSimplex w₀ hw₀
  have hD₀_eq : sSup (Set.range (cspProdExpect D₀)) = G w₀ := by
    rw [sSup_cspProdExpect_eq, funext hD₀]
  have hD₀_min : ∀ D₁ : PMF ↥ℱ,
      sSup (Set.range (cspProdExpect D₀)) ≤ sSup (Set.range (cspProdExpect D₁)) := fun D₁ ↦ by
    rw [hD₀_eq, sSup_cspProdExpect_eq]
    exact hmin (toReal_mem_stdSimplex D₁)
  -- Part 3: prove `G w₀ ≤ rhoMin ℱ` via i.i.d. product assignments `x ~ (D')^n`.
  have hlower : G w₀ ≤ rhoMin ℱ := by
    obtain ⟨hne, _⟩ := cspValSet_nonempty_and_bddBelow hℱ
    refine le_csInf hne ?_
    rintro _ ⟨n, _, Ψ, hΨ, rfl⟩
    have hm_pos : (0 : ℝ) < Ψ.length := Nat.cast_pos.mpr (List.length_pos_iff.mpr hΨ)
    let wΨ : ↥ℱ → ℝ := fun f ↦
      ((Finset.univ.filter fun i : Fin Ψ.length ↦ Ψ[i].1 = f).card : ℝ) / (Ψ.length : ℝ)
    have hwΨ : wΨ ∈ finSimplex ↥ℱ := by
      refine ⟨fun _ ↦ div_nonneg (Nat.cast_nonneg _) hm_pos.le, ?_⟩
      rw [← Finset.sum_div, div_eq_one_iff_eq hm_pos.ne']
      have hcard : (∑ f : ↥ℱ,
          (Finset.univ.filter fun i : Fin Ψ.length ↦ Ψ[i].1 = f).card) = Ψ.length := by
        simpa using (Finset.card_eq_sum_card_fiberwise
          (s := (Finset.univ : Finset (Fin Ψ.length))) (t := Finset.univ)
          (f := fun i : Fin Ψ.length ↦ Ψ[i].1) (fun _ _ ↦ Finset.mem_univ _)).symm
      exact_mod_cast hcard
    obtain ⟨u, hu, hmax_u⟩ := simplex_max_exists wΨ
    have hGwΨ : G wΨ = cspSimplexPayoff wΨ u := by
      have hne_u : (finSimplex (ZMod q)).Nonempty := ⟨u, hu⟩
      exact le_antisymm (csSup_le (hne_u.image _) (by rintro _ ⟨u', hu', rfl⟩; exact hmax_u u' hu'))
        (le_csSup (IsCompact.bddAbove ((isCompact_finSimplex _).image
          (by rw [funext (cspSimplexPayoff_eq_sum wΨ)]; fun_prop))) ⟨u, hu, rfl⟩)
    have hexp : ∑ x : Fin n → ZMod q, (∏ j, u (x j)) * cspValAt Ψ x = cspSimplexPayoff wΨ u := by
      simp_rw [cspValAt_of_ne_nil hΨ, ← mul_div_assoc, Finset.mul_sum]
      rw [← Finset.sum_div, Finset.sum_comm]
      simp_rw [prod_expect_injective u hu]
      rw [cspSimplexPayoff_eq_sum]
      simp_rw [wΨ, div_mul_eq_mul_div, ← Finset.sum_div]
      congr 1
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin Ψ.length))) (t := Finset.univ)
        (g := fun i : Fin Ψ.length ↦ Ψ[i].1)
        (f := fun i : Fin Ψ.length ↦
          ∑ a : Fin k → ZMod q, (∏ j, u (a j)) * (if Ψ[i].1.1 a then (1 : ℝ) else 0))
        (fun _ _ ↦ Finset.mem_univ _)
      rw [← hfib]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin Ψ.length ↦ Ψ[i].1 = f),
          (∑ a : Fin k → ZMod q, (∏ j, u (a j)) * (if Ψ[i].1.1 a then (1 : ℝ) else 0)) =
          (∑ a : Fin k → ZMod q, (∏ j, u (a j)) * (if f.1 a then 1 else 0)) := fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hsum_u : ∑ x : Fin n → ZMod q, ∏ j, u (x j) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) (c : ZMod q) ↦ u c)]; simp [hu.2]
    calc G w₀ ≤ G wΨ := hmin hwΨ
      _ = ∑ x : Fin n → ZMod q, (∏ j, u (x j)) * cspValAt Ψ x := by rw [hGwΨ, hexp]
      _ ≤ ∑ x : Fin n → ZMod q, (∏ j, u (x j)) * cspVal Ψ :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (cspValAt_le_cspVal Ψ x)
            (Finset.prod_nonneg fun j _ ↦ hu.1 _)
      _ = cspVal Ψ := by rw [← Finset.sum_mul, hsum_u, one_mul]
  -- Part 4: prove `rhoMin ℱ ≤ G w₀` via complete weighted instances on large `n`.
  have hupper : rhoMin ℱ ≤ G w₀ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let η : ℝ := (ε / 2) / (Fintype.card ↥ℱ + 1 : ℝ)
    obtain ⟨c, hc_pos, hc_approx⟩ := exists_nat_weights_approx w₀ hw₀ (show 0 < η by positivity)
    let Csum : ℕ := ∑ f, c f
    let wc : ↥ℱ → ℝ := fun f ↦ (c f : ℝ) / (Csum : ℝ)
    obtain ⟨N, hN⟩ := exists_nat_gt ((k : ℝ) ^ 2 / (ε / 2))
    let n : ℕ := max (max k 1) N
    have hkn : k ≤ n := le_trans (le_max_left k 1) (le_max_left _ N)
    have hn_pos : 0 < n := lt_of_lt_of_le Nat.one_pos
      (le_trans (le_max_right k 1) (le_max_left _ N))
    have hk2n : (k : ℝ) ^ 2 / (n : ℝ) ≤ ε / 2 := by
      have hNn : (N : ℝ) ≤ n := by exact_mod_cast le_max_right (max k 1) N
      have hN_lt : (k : ℝ) ^ 2 / (ε / 2) < n := lt_of_lt_of_le hN hNn
      rw [div_le_iff₀ (Nat.cast_pos.mpr hn_pos)]
      have h := (div_lt_iff₀ (half_pos hε)).mp hN_lt
      linarith [mul_comm (ε / 2) (n : ℝ)]
    let allEmb : List (KHyperedge k n) := (Finset.univ : Finset (KHyperedge k n)).toList
    have hallEmb_pos : 0 < allEmb.length := by
      rw [Finset.length_toList, Finset.card_univ]
      have : Nonempty (KHyperedge k n) := ⟨Fin.castLEEmb hkn⟩
      exact Fintype.card_pos
    let Ψ : CSPInstance q k n ℱ :=
      (Finset.univ : Finset ↥ℱ).toList.flatMap fun f ↦
        (List.replicate (c f) (allEmb.map fun M ↦ (f, M))).flatten
    have hlen_Ψ : Ψ.length = Csum * Fintype.card (KHyperedge k n) := by
      have hall_len : allEmb.length = Fintype.card (KHyperedge k n) := by
        simp [allEmb]
      have hfn : ∀ f : ↥ℱ,
          ((List.replicate (c f) (allEmb.map fun M ↦ (f, M))).flatten).length =
            c f * Fintype.card (KHyperedge k n) := fun f ↦ by
        simp [hall_len]
      rw [show Ψ.length = ((Finset.univ : Finset ↥ℱ).toList.map
          (fun f ↦ c f * Fintype.card (KHyperedge k n))).sum by
        simp only [Ψ, List.length_flatMap, hfn]]
      rw [Finset.sum_map_toList, ← Finset.sum_mul]
    have hΨ_ne : Ψ ≠ [] := List.length_pos_iff.mp (by
      rw [hlen_Ψ]; exact Nat.mul_pos hc_pos (by simpa [allEmb] using hallEmb_pos))
    have hcount_Ψ : ∀ x : Fin n → ZMod q,
        (Ψ.countP fun C ↦ C.1.1 (applyVars C.2 x)) =
          ∑ f : ↥ℱ, c f * ∑ M : KHyperedge k n, if f.1 (applyVars M x) then 1 else 0 := fun x ↦ by
      have hblock : ∀ f : ↥ℱ,
          ((allEmb.map fun M ↦ (f, M)).countP fun C : CSPConstraint q k n ℱ ↦
            C.1.1 (applyVars C.2 x)) =
          ∑ M : KHyperedge k n, if f.1 (applyVars M x) then 1 else 0 := fun f ↦ by
        rw [List.countP_map]
        have hsum_list : ∀ l : List (KHyperedge k n),
            (l.countP fun M ↦ f.1 (applyVars M x)) =
              (l.map fun M ↦ if f.1 (applyVars M x) then 1 else 0).sum := fun l ↦ by
          induction l with
          | nil => simp
          | cons a tl ih => simp [List.countP_cons, ih]; cases f.1 (applyVars a x) <;> omega
        simp only [Function.comp_def]; rw [hsum_list]; dsimp only [allEmb]; rw
          [Finset.sum_map_toList]
      have hfn : ∀ f : ↥ℱ,
          ((List.replicate (c f) (allEmb.map fun M ↦ (f, M))).flatten).countP
            (fun C : CSPConstraint q k n ℱ ↦ C.1.1 (applyVars C.2 x)) =
          c f * ∑ M : KHyperedge k n, if f.1 (applyVars M x) then 1 else 0 := fun f ↦ by
        rw [List.countP_flatten, List.map_replicate, hblock f, List.sum_replicate, smul_eq_mul]
      rw [show (Ψ.countP fun C ↦ C.1.1 (applyVars C.2 x)) =
          ((Finset.univ : Finset ↥ℱ).toList.map
            (fun f ↦ c f * ∑ M : KHyperedge k n, if f.1 (applyVars M x) then 1 else 0)).sum by
        rw [List.countP_flatMap]; congr 1; exact List.map_congr_left fun f _ ↦ hfn f]
      rw [Finset.sum_map_toList]
    have hval_le : cspVal Ψ ≤ G w₀ + ε := by
      rw [cspVal_le_iff]
      intro x
      have : Nonempty (KHyperedge k n) := ⟨Fin.castLEEmb hkn⟩
      have : Nonempty (Fin k → Fin n) := ⟨fun j ↦ Fin.castLE hkn j⟩
      let emp : ZMod q → ℝ := fun a ↦
        ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) / (n : ℝ)
      have hemp : emp ∈ finSimplex (ZMod q) := by
        have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
        refine ⟨fun _ ↦ div_nonneg (Nat.cast_nonneg _) hnr.le, ?_⟩
        rw [← Finset.sum_div, div_eq_one_iff_eq hnr.ne']
        have hcard : (∑ a : ZMod q, (Finset.univ.filter fun i : Fin n ↦ x i = a).card) = n := by
          simpa using (Finset.card_eq_sum_card_fiberwise
            (s := (Finset.univ : Finset (Fin n))) (t := Finset.univ)
            (f := x) (fun _ _ ↦ Finset.mem_univ _)).symm
        exact_mod_cast hcard
      have hrow_eq : ∀ f : CSPPred q k,
          (∑ g : Fin k → Fin n, ((n : ℝ) ^ k)⁻¹ * (if f (fun j ↦ x (g j)) then (1 : ℝ) else 0)) =
            ∑ a : Fin k → ZMod q, (∏ j, emp (a j)) * (if f a then 1 else 0) := fun f ↦ by
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Fin k → Fin n))) (t := Finset.univ)
          (g := fun g : Fin k → Fin n ↦ (fun j ↦ x (g j)))
          (f := fun g : Fin k → Fin n ↦
            ((n : ℝ) ^ k)⁻¹ * (if f (fun j ↦ x (g j)) then (1 : ℝ) else 0))
          (fun _ _ ↦ Finset.mem_univ _)
        rw [← hfib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hcongr : ∀ g ∈ Finset.univ.filter (fun g : Fin k → Fin n ↦ (fun j ↦ x (g j)) = a),
            ((n : ℝ) ^ k)⁻¹ * (if f (fun j ↦ x (g j)) then (1 : ℝ) else 0) =
            ((n : ℝ) ^ k)⁻¹ * (if f a then 1 else 0) := fun g hg ↦ by
          rw [(Finset.mem_filter.mp hg).2]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        congr 1
        have hpi : (Finset.univ.filter fun g : Fin k → Fin n ↦ (fun j ↦ x (g j)) = a) =
            Fintype.piFinset (fun j : Fin k ↦ Finset.univ.filter fun i : Fin n ↦ x i = a j) := by
          ext g; simp [Fintype.mem_piFinset, funext_iff]
        rw [hpi, Fintype.card_piFinset, Nat.cast_prod]
        simp only [emp, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, inv_pow]
      have hper_f : ∀ f : ↥ℱ,
          ((∑ M : KHyperedge k n, if f.1 (applyVars M x) then (1 : ℝ) else 0) /
            (Fintype.card (KHyperedge k n) : ℝ)) ≤
          (∑ a : Fin k → ZMod q, (∏ j, emp (a j)) * (if f.1 a then 1 else 0)) + ε / 2 := fun f ↦ by
        let P := (Cslib.Probability.PMF.uniformOfFintype (KHyperedge k n)).map (fun M : KHyperedge
          k n ↦ (M : Fin k →
          Fin n))
        let Q := Cslib.Probability.PMF.uniformOfFintype (Fin k → Fin n)
        let test : (Fin k → Fin n) → ℝ := fun g ↦ if f.1 (fun j ↦ x (g j)) then 1 else 0
        have hdiff := (abs_le.mp (expect_sub_le_dist P Q test
          (fun g ↦ by dsimp [test]; split_ifs <;> norm_num))).2
        have hP_sum : ∑ g : Fin k → Fin n, (P g).toReal * test g =
            (∑ M : KHyperedge k n, if f.1 (applyVars M x) then (1 : ℝ) else 0) /
              (Fintype.card (KHyperedge k n) : ℝ) := by
          have hP_val : ∀ g : Fin k → Fin n, (P g).toReal =
              ∑ M : KHyperedge k n,
                (if g = (M : Fin k → Fin n) then
                  ((Fintype.card (KHyperedge k n) : ℝ≥0∞)⁻¹) else 0).toReal := fun g ↦ by
            simp only [P, PMF.map_apply, tsum_fintype,
              Cslib.Probability.PMF.uniformOfFintype_apply]
            exact ENNReal.toReal_sum fun M _ ↦ by
              split_ifs <;> simp [hkn]
          simp_rw [hP_val, Finset.sum_mul]
          rw [Finset.sum_comm]
          simp only [div_eq_mul_inv]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun M _ ↦ ?_
          rw [Finset.sum_eq_single (M : Fin k → Fin n)]
          · simp only [↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast, test, mul_comm]; rfl
          · intro g _ hg; simp [hg]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hQ_sum : ∑ g : Fin k → Fin n, (Q g).toReal * test g =
            ∑ a : Fin k → ZMod q, (∏ j, emp (a j)) * (if f.1 a then 1 else 0) := by
          rw [← hrow_eq f.1]
          refine Finset.sum_congr rfl fun g _ ↦ by simp [Q,
            Cslib.Probability.PMF.uniformOfFintype_apply, test]
        have htv := (tv_uniform_emb_le hkn hn_pos).trans hk2n
        linarith
      have hval_x : cspValAt Ψ x ≤ cspSimplexPayoff wc emp + ε / 2 := by
        have hempty : Ψ.isEmpty = false := List.isEmpty_eq_false_iff.mpr hΨ_ne
        simp only [cspValAt, hempty, Bool.false_eq_true, ↓reduceIte, hcount_Ψ, hlen_Ψ]
        push_cast
        have hC_pos : (0 : ℝ) < Csum := Nat.cast_pos.mpr hc_pos
        have hrw : (∑ f : ↥ℱ, (c f : ℝ) *
              ∑ M : KHyperedge k n, if f.1 (applyVars M x) then (1 : ℝ) else 0) /
            ((Csum : ℝ) * (Fintype.card (KHyperedge k n) : ℝ)) =
            ∑ f : ↥ℱ, wc f * ((∑ M : KHyperedge k n, if f.1 (applyVars M x) then (1 : ℝ) else 0) /
              (Fintype.card (KHyperedge k n) : ℝ)) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun f _ ↦ by dsimp only [wc]; ring
        rw [hrw]
        have hsum_wc : ∑ f : ↥ℱ, wc f = 1 := by
          simp only [wc, ← Finset.sum_div]
          rw [show (∑ x : ↥ℱ, (c x : ℝ)) = (Csum : ℝ) by simp [Csum]]
          exact div_self hC_pos.ne'
        calc ∑ f : ↥ℱ, wc f *
                ((∑ M : KHyperedge k n, if f.1 (applyVars M x) then (1 : ℝ) else 0) /
                  (Fintype.card (KHyperedge k n) : ℝ))
            ≤ ∑ f : ↥ℱ, wc f *
                ((∑ a : Fin k → ZMod q, (∏ j, emp (a j)) * (if f.1 a then 1 else 0)) + ε / 2) :=
              Finset.sum_le_sum fun f _ ↦ mul_le_mul_of_nonneg_left (hper_f f)
                (div_nonneg (Nat.cast_nonneg _) hC_pos.le)
          _ = cspSimplexPayoff wc emp + ε / 2 := by
              rw [cspSimplexPayoff_eq_sum]
              simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_wc, one_mul]
      have hwc_w0 : cspSimplexPayoff wc emp ≤ cspSimplexPayoff w₀ emp + ε / 2 := by
        have hsub : cspSimplexPayoff wc emp - cspSimplexPayoff w₀ emp ≤
            ∑ f : ↥ℱ, |wc f - w₀ f| := by
          simp only [cspSimplexPayoff_eq_sum, ← Finset.sum_sub_distrib, ← sub_mul]
          refine Finset.sum_le_sum fun f _ ↦ ?_
          have h01 : 0 ≤ ∑ a : Fin k → ZMod q, (∏ j, emp (a j)) * (if f.1 a then (1 : ℝ) else 0) ∧
              (∑ a : Fin k → ZMod q, (∏ j, emp (a j)) * (if f.1 a then (1 : ℝ) else 0)) ≤ 1 := by
            refine ⟨Finset.sum_nonneg fun a _ ↦ mul_nonneg
              (Finset.prod_nonneg fun j _ ↦ hemp.1 _) (by split_ifs <;> norm_num), ?_⟩
            calc ∑ a : Fin k → ZMod q, (∏ j, emp (a j)) * (if f.1 a then (1 : ℝ) else 0)
                ≤ ∑ a : Fin k → ZMod q, ∏ j, emp (a j) :=
                  Finset.sum_le_sum fun a _ ↦ mul_le_of_le_one_right
                    (Finset.prod_nonneg fun j _ ↦ hemp.1 _) (by split_ifs <;> norm_num)
              _ = 1 := by
                  rw [← Fintype.prod_sum (fun (_ : Fin k) (r : ZMod q) ↦ emp r)]; simp [hemp.2]
          calc (wc f - w₀ f) * ∑ a, (∏ j, emp (a j)) * (if f.1 a then (1 : ℝ) else 0)
              ≤ |wc f - w₀ f| * 1 := mul_le_mul (le_abs_self _) h01.2 h01.1 (abs_nonneg _)
            _ = |wc f - w₀ f| := mul_one _
        have hsum_err : ∑ f : ↥ℱ, |wc f - w₀ f| ≤ ε / 2 := by
          calc ∑ f : ↥ℱ, |wc f - w₀ f| ≤ ∑ _f : ↥ℱ, η :=
                Finset.sum_le_sum fun f _ ↦ by simpa only [wc, Csum, Nat.cast_sum] using hc_approx f
            _ = (Fintype.card ↥ℱ : ℝ) * ((ε / 2) / (Fintype.card ↥ℱ + 1 : ℝ)) := by simp [η]
            _ ≤ ε / 2 := by
                rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
                linarith
        linarith
      have hle_G : cspSimplexPayoff w₀ emp ≤ G w₀ :=
        le_csSup (IsCompact.bddAbove ((isCompact_finSimplex _).image
          (by rw [funext (cspSimplexPayoff_eq_sum w₀)]; fun_prop))) ⟨emp, hemp, rfl⟩
      linarith
    exact (rhoMin_le_cspVal hkn hΨ_ne).trans hval_le
  exact ⟨hinner, D₀, (le_antisymm hupper hlower).trans hD₀_eq.symm, hD₀_min⟩

/-- Promise decision problem `aprx_{ℱ, n, ε}` returning `some true` when `val_Ψ = 1`, `some false`
when `val_Ψ ≤ ρ_min(ℱ) + ε` (with `val_Ψ < 1`), and `none` otherwise
(`files/01-prelims.tex:110`). -/
def aprxPartial {q k n : ℕ} [NeZero q] (ℱ : Set (CSPPred q k)) (ε : ℝ)
    (Ψ : CSPInstance q k n ℱ) : Option Bool := by
  classical
  exact if cspVal Ψ = 1 then some true
    else if cspVal Ψ ≤ rhoMin ℱ + ε then some false
    else none

/-- When `cspVal Ψ = 1`, `aprxPartial ℱ ε Ψ = some true`. -/
lemma aprxPartial_eq_true {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} {ε : ℝ}
    {Ψ : CSPInstance q k n ℱ} (h : cspVal Ψ = 1) :
    aprxPartial ℱ ε Ψ = some true := by
  simp [aprxPartial, h]

/-- When `ρ_min(ℱ) + ε < 1` and `cspVal Ψ ≤ ρ_min(ℱ) + ε`, `aprxPartial ℱ ε Ψ = some false`. -/
lemma aprxPartial_eq_false {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} {ε : ℝ}
    (hε : rhoMin ℱ + ε < 1) {Ψ : CSPInstance q k n ℱ} (h : cspVal Ψ ≤ rhoMin ℱ + ε) :
    aprxPartial ℱ ε Ψ = some false := by
  have hne : cspVal Ψ ≠ 1 := (lt_of_le_of_lt h hε).ne
  simp [aprxPartial, hne, h]

/-- **Definition 1.4** (`\label{def:ar}`, `files/01-prelims.tex:111–114`): `Max-CSP(ℱ)` is
approximation resistant to `o(s)` space in the random-order streaming model if for every
`ε ∈ (0, 1 - ρ_min(ℱ))` and `p > 1 / 2`, there exist `τ > 0` and `n₀` such that for all `n ≥ n₀`,
every randomized streaming algorithm computing `aprx_{ℱ, n, ε}` in random order with probability
`p` uses at least `τ * s n` bits of space. -/
def IsApproxResistant {q k : ℕ} [NeZero q] (ℱ : Set (CSPPred q k)) (s : ℕ → ℝ) : Prop :=
  ∀ ε ∈ Set.Ioo (0 : ℝ) (1 - rhoMin ℱ), ∀ p > (1 / 2 : ℝ),
    ∃ τ > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ 𝒜 : RandStreamAlg (CSPConstraint q k n ℱ) Bool,
        ComputesInRandomOrder 𝒜 (aprxPartial ℱ ε) p →
          τ * s n ≤ (𝒜.space : ℝ)

lemma cspProdExpect_eq_sum {q k : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} [Fintype ↥ℱ] (D : PMF ↥ℱ)
    (D' : PMF (ZMod q)) :
    cspProdExpect D D' = ∑ f : ↥ℱ, (D f).toReal *
      ∑ a : Fin k → ZMod q, (∏ j : Fin k, (D' (a j)).toReal) * (if f.1 a then 1 else 0) := by
  unfold cspProdExpect cspSimplexPayoff
  convert rfl

lemma aprxPartial_eq_some_cases {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} {ε : ℝ}
    {Ψ : CSPInstance q k n ℱ} {b : Bool} (h : aprxPartial ℱ ε Ψ = some b) :
    (b = true ∧ cspVal Ψ = 1) ∨ (b = false ∧ cspVal Ψ ≤ rhoMin ℱ + ε) := by
  unfold aprxPartial at h
  split_ifs at h with h1 h0
  · injection h with h; exact Or.inl ⟨h.symm, h1⟩
  · injection h with h; exact Or.inr ⟨h.symm, h0⟩

lemma not_isApproxResistant_iff {q k : ℕ} [NeZero q] (ℱ : Set (CSPPred q k)) (s : ℕ → ℝ) :
    ¬ IsApproxResistant ℱ s ↔
      ∃ ε ∈ Set.Ioo (0 : ℝ) (1 - rhoMin ℱ), ∃ p > (1 / 2 : ℝ),
        ∀ τ > (0 : ℝ), ∀ n₀ : ℕ, ∃ n ≥ n₀,
          ∃ 𝒜 : RandStreamAlg (CSPConstraint q k n ℱ) Bool,
            ComputesInRandomOrder 𝒜 (aprxPartial ℱ ε) p ∧ (𝒜.space : ℝ) < τ * s n := by
  unfold IsApproxResistant; push Not; rfl

/-- A distribution `D` on `ℤ_q^k` belongs to `Δ_unif(ℤ_q^k)` if every single-coordinate marginal is
uniform on `ℤ_q` (`files/01-prelims.tex:8`). -/
@[expose] def IsOneWiseUniform {q k : ℕ} (D : PMF (Fin k → ZMod q)) : Prop :=
  ∀ (j : Fin k) (a : ZMod q), (D.map (fun b ↦ b j)) a = (q : ℝ≥0∞)⁻¹

/-- Subtype of distributions `Δ_unif(ℤ_q^k)` with uniform single-coordinate marginals. -/
abbrev OneWiseUnifPMF (q k : ℕ) : Type :=
  { D : PMF (Fin k → ZMod q) // IsOneWiseUniform D }

/-- The uniform distribution on `Fin k → ZMod q` belongs to `Δ_unif(ℤ_q^k)`. -/
lemma isOneWiseUniform_uniform (q k : ℕ) [NeZero q] :
    IsOneWiseUniform (Cslib.Probability.PMF.uniformOfFintype (Fin k → ZMod q)) := by
  classical
  intro j a
  rw [PMF.map_apply, tsum_fintype]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
    ZMod.card,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun b : Fin k → ZMod q ↦ a = b j).card = q ^ (k - 1) := by
    let e : {b : Fin k → ZMod q // a = b j} ≃ ({r : Fin k // r ≠ j} → ZMod q) :=
      { toFun := fun b r ↦ b.1 r.1
        invFun := fun h ↦ ⟨fun r ↦ if hr : r = j then a else h ⟨r, hr⟩, by simp⟩
        left_inv := fun b ↦ Subtype.ext (funext fun r ↦ by
          by_cases hr : r = j
          · subst hr; simpa using b.2
          · simp [hr])
        right_inv := fun h ↦ funext fun r ↦ by simp [r.2] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, ZMod.card,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hk : 1 ≤ k := Fin.pos j
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hqT : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  rw [hcard, Nat.cast_pow, Nat.cast_pow,
    show (q : ℝ≥0∞) ^ k = (q : ℝ≥0∞) ^ (k - 1) * (q : ℝ≥0∞) by
      rw [← pow_succ, Nat.sub_add_cancel hk],
    ENNReal.mul_inv (Or.inl (pow_ne_zero _ hq0)) (Or.inl (ENNReal.pow_ne_top hqT)),
    ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ hq0) (ENNReal.pow_ne_top hqT), one_mul]

/-- A predicate `f : ℤ_q^k → {0, 1}` supports one-wise independence if some `D ∈ Δ_unif(ℤ_q^k)` is
supported on `f⁻¹(1)` (`main.tex:146`, `files/01-prelims.tex:116`). -/
@[expose] def PredSupportsOneWise {q k : ℕ} (f : CSPPred q k) : Prop :=
  ∃ D : PMF (Fin k → ZMod q), IsOneWiseUniform D ∧ ∀ a ∈ D.support, f a = true

/-- A family `ℱ` (strongly) supports one-wise independence if every `f ∈ ℱ` supports one-wise
independence (`files/01-prelims.tex:116`). -/
@[expose] def SupportsOneWise {q k : ℕ} (ℱ : Set (CSPPred q k)) : Prop :=
  ∀ f ∈ ℱ, PredSupportsOneWise f

/-- A family `ℱ` weakly supports one-wise independence if some nonempty subfamily `ℱ' ⊆ ℱ` strongly
supports one-wise independence and satisfies `ρ_min(ℱ') = ρ_min(ℱ)`
(`main.tex:146`, `files/01-prelims.tex:116`). -/
@[expose] def WeaklySupportsOneWise {q k : ℕ} [NeZero q] (ℱ : Set (CSPPred q k)) : Prop :=
  ∃ ℱ' ⊆ ℱ, ℱ'.Nonempty ∧ SupportsOneWise ℱ' ∧ rhoMin ℱ' = rhoMin ℱ

/-- Every family weakly supporting one-wise independence satisfies `ρ_min(ℱ) ≥ q^{-k} > 0`, and if
`ρ_min(ℱ) < 1` then automatically `2 ≤ q` and `2 ≤ k`. -/
lemma weaklySupportsOneWise_bounds {q k : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)}
    (hW : WeaklySupportsOneWise ℱ) :
    ((q : ℝ) ^ k)⁻¹ ≤ rhoMin ℱ ∧ (rhoMin ℱ < 1 → 2 ≤ q ∧ 2 ≤ k) := by
  classical
  obtain ⟨ℱ', _, hℱ'ne, hsupp, hrho⟩ := hW
  rw [← hrho]
  obtain ⟨_, D₀, hD₀_eq, _⟩ := rhoMin_eq_minimax hℱ'ne
  have hpos_all : ∀ f : ↥ℱ', ∃ a : Fin k → ZMod q, f.1 a = true := fun f ↦ by
    obtain ⟨Df, _, hDf⟩ := hsupp f.1 f.2
    obtain ⟨a, ha⟩ := Df.support_nonempty
    exact ⟨a, hDf a ha⟩
  have hge : ((q : ℝ) ^ k)⁻¹ ≤ rhoMin ℱ' := by
    let D' : PMF (ZMod q) := Cslib.Probability.PMF.uniformOfFintype (ZMod q)
    have hle_sup : cspProdExpect D₀ D' ≤ rhoMin ℱ' := by
      rw [hD₀_eq]
      obtain ⟨Dmax, hmax_eq, hmax⟩ := (rhoMin_eq_minimax hℱ'ne).1 D₀
      rw [← hmax_eq]; exact hmax D'
    refine le_trans ?_ hle_sup
    have hper : ∀ f : ↥ℱ',
        ((q : ℝ) ^ k)⁻¹ ≤
          ∑ a : Fin k → ZMod q, (∏ j, (D' (a j)).toReal) * (if f.1 a then 1 else 0) := fun f ↦ by
      obtain ⟨a₀, ha₀⟩ := hpos_all f
      have hD'_eq : ∀ c : ZMod q, (D' c).toReal = (q : ℝ)⁻¹ := fun c ↦ by
        simp [D', Cslib.Probability.PMF.uniformOfFintype_apply, ZMod.card]
      simp_rw [hD'_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
      have hterm : ((q : ℝ) ^ k)⁻¹ =
          ((q : ℝ) ^ k)⁻¹ * (if f.1 a₀ = true then (1 : ℝ) else 0) := by
        rw [ite_eq_left ha₀, mul_one]
      conv_lhs => rw [hterm]
      exact Finset.single_le_sum
        (f := fun a : Fin k → ZMod q ↦ ((q : ℝ) ^ k)⁻¹ * (if f.1 a = true then (1 : ℝ) else 0))
        (fun a _ ↦ mul_nonneg (by positivity) (by cases f.1 a <;> norm_num))
        (Finset.mem_univ a₀)
    calc ((q : ℝ) ^ k)⁻¹
        = (∑ f : ↥ℱ', (D₀ f).toReal) * ((q : ℝ) ^ k)⁻¹ := by
          rw [(toReal_mem_stdSimplex D₀).2, one_mul]
      _ = ∑ f : ↥ℱ', (D₀ f).toReal * ((q : ℝ) ^ k)⁻¹ := Finset.sum_mul _ _ _
      _ ≤ cspProdExpect D₀ D' := by
          rw [cspProdExpect_eq_sum]
          exact Finset.sum_le_sum fun f _ ↦ mul_le_mul_of_nonneg_left (hper f) ENNReal.toReal_nonneg
  refine ⟨hge, fun hlt1 ↦ ?_⟩
  have hall_one_contra : (∀ f : ↥ℱ', ∀ a : Fin k → ZMod q, f.1 a = true) → False := fun hall ↦ by
    let D' : PMF (ZMod q) := Cslib.Probability.PMF.uniformOfFintype (ZMod q)
    obtain ⟨Dmax, hmax_eq, hmax⟩ := (rhoMin_eq_minimax hℱ'ne).1 D₀
    have h1 : cspProdExpect D₀ D' = 1 := by
      rw [cspProdExpect_eq_sum]; simp only [hall, ↓reduceIte, mul_one]
      have hu := toReal_mem_stdSimplex D'
      have hprod : (∑ a : Fin k → ZMod q, ∏ j, (D' (a j)).toReal) = 1 := by
        rw [← Fintype.prod_sum (fun (_ : Fin k) (c : ZMod q) ↦ (D' c).toReal)]; simp [hu.2]
      simp_rw [hprod, mul_one]; exact (toReal_mem_stdSimplex D₀).2
    linarith [h1 ▸ hmax D', hD₀_eq.trans hmax_eq.symm]
  have hq2 : 2 ≤ q := by
    by_contra hq
    have hq1 : q = 1 := by have := NeZero.pos q; omega
    subst hq1
    apply hall_one_contra; intro f a
    obtain ⟨a₀, ha₀⟩ := hpos_all f
    rwa [Subsingleton.elim a a₀]
  have hk2 : 2 ≤ k := by
    by_contra hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · apply hall_one_contra; intro f a
      obtain ⟨a₀, ha₀⟩ := hpos_all f
      rwa [Subsingleton.elim a a₀]
    · apply hall_one_contra; intro f a
      obtain ⟨Df, hDf_unif, hDf_supp⟩ := hsupp f.1 f.2
      have hmap := hDf_unif 0 (a 0)
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single a] at hmap
      · simp only [↓reduceIte] at hmap
        refine hDf_supp a ((PMF.mem_support_iff Df a).mpr ?_)
        rw [hmap]
        exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top q)
      · intro b _ hba
        have hne : a 0 ≠ b 0 := fun h0 ↦ hba (funext fun j ↦ by rw [Fin.eq_zero j]; exact h0.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ a) h
  exact ⟨hq2, hk2⟩

/-- Formalization-note witness for Theorem 1.4 (`\label{thm:main-lb}`, `main.tex:148–150`): the
degenerate all-ones predicate family `ℱ = {fun _ ↦ true}` on `ℤ_2^2` strongly (and hence weakly)
supports one-wise independence with `ρ_min(ℱ) = 1`, yet a `0`-bit deterministic constant streaming
algorithm outputs the exact optimal value `1 = cspVal Ψ` on every instance `Ψ`. -/
theorem trivial_allTrue_zero_space_counterexample :
    let f₁ : CSPPred 2 2 := fun _ ↦ true
    let ℱ : Set (CSPPred 2 2) := {f₁}
    WeaklySupportsOneWise ℱ ∧ rhoMin ℱ = 1 ∧
      ∀ n : ℕ, ∃ A : DetStreamAlg (CSPConstraint 2 2 n ℱ) ℝ,
        A.space = 0 ∧ ∀ Ψ : CSPInstance 2 2 n ℱ, A.eval Ψ = cspVal Ψ := by
  intro f₁ ℱ
  have hsupp : SupportsOneWise ℱ := by
    intro f hf; rw [Set.mem_singleton_iff.mp hf]
    exact ⟨Cslib.Probability.PMF.uniformOfFintype _, isOneWiseUniform_uniform 2 2, fun _ _ ↦ rfl⟩
  have hval1 : ∀ (n : ℕ) (Ψ : CSPInstance 2 2 n ℱ), cspVal Ψ = 1 := fun n Ψ ↦ by
    have hat : ∀ x : Fin n → ZMod 2, cspValAt Ψ x = 1 := fun x ↦ by
      by_cases hΨ : Ψ = []
      · subst hΨ; simp [cspValAt]
      · rw [cspValAt_of_ne_nil hΨ]
        have h1 : ∀ i : Fin Ψ.length, Ψ[i].1.1 (applyVars Ψ[i].2 x) = true := fun i ↦ by
          have hf := Set.mem_singleton_iff.mp Ψ[i].1.2
          rw [hf]
        have hne : (Ψ.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_iff.mpr hΨ).ne'
        simp_rw [h1]; simp [div_self hne]
    exact le_antisymm (cspVal_mem_Icc Ψ).2 ((hat 0).symm.trans_le (cspValAt_le_cspVal Ψ 0))
  have hrho : rhoMin ℱ = 1 := by
    refine le_antisymm (rhoMin_mem_Icc (Set.singleton_nonempty f₁)).2 ?_
    exact le_csInf (cspValSet_nonempty_and_bddBelow (Set.singleton_nonempty f₁)).1
      fun v ⟨n, _, Ψ, _, hv⟩ ↦ by rw [hv, hval1 n Ψ]
  exact ⟨⟨ℱ, Set.Subset.rfl, Set.singleton_nonempty f₁, hsupp, rfl⟩, hrho,
    fun n ↦ ⟨⟨0, fun _ s ↦ s, fun _ ↦ 1⟩, rfl,
      fun Ψ ↦ by rw [DetStreamAlg.eval_eq_out, hval1 n Ψ]⟩⟩

end MaxCSP

end Papers.arxiv_2207_07158
