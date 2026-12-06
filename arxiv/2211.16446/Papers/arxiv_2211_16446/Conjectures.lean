module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhora Nikoghosyan, "A Note on Large Cycles
   in Graphs Around Conjectures of Bondy and Jung", arXiv:2211.16446,
   https://arxiv.org/abs/2211.16446. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.BondyJungConjectures
public import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDomination
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Tactic.Linarith

/-!
# Conjectures 1–10, Base Cases, Counterexamples, and Repaired Dual Forms

This module formalizes all ten conjectures of Zhora Nikoghosyan,
*A Note on Large Cycles in Graphs Around Conjectures of Bondy and Jung* (`arXiv:2211.16446v1`),
under standard Lean axioms:

1. **Conjectures 1–6 and Section 1 base cases `(a)`, `(d)`, `(h)`, `(k)`**:
   - Paper-numbered aliases `Conjecture1`–`Conjecture6` to the canonical `PaperLib` predicates
     `SimpleGraph.BondySigmaPathConjecture`, `SimpleGraph.ReverseBondySigmaPathConjecture`,
     `SimpleGraph.BondyDeltaPathConjecture`, `SimpleGraph.JungDeltaPathConjecture`,
     `SimpleGraph.BondySigmaCycleConjecture`, and `SimpleGraph.ReverseBondySigmaCycleConjecture`,
     together with their implication hierarchy and unconditional $\lambda = 1$ cases `(a)`, `(d)`,
     `(h)`, `(k)` (Dirac 1952 and Ore 1960).
2. **Verbatim Section 3 Conjectures 7–10 and Genuine Counterexamples**:
   - `VerbatimConjecture7`–`VerbatimConjecture10` (Section 3, lines 207–221), together with two
     independent families of genuine counterexamples proved under standard Lean axioms:
     * **Boundary omission (`λ > δ`)**: `completeGraph (Fin 2)` ($K_2$) at
       $\lambda = 2 > \delta = 1$ refutes verbatim Conjectures 7 and 9;
       `completeGraph (Fin 3)` ($K_3$) at $\lambda = 3 > \delta = 2$ refutes verbatim
       Conjectures 8 and 10.
     * **Non-duality of degree-sum indices (`1 ≤ λ ≤ δ` and finite `σ`)**: even with
       $1 \le \lambda \le \delta$ restored and $\sigma_{\lambda + 1} < \infty$ (resp.
       $\sigma_\lambda < \infty$), `splitCutGraph11` on `Fin 11` (single cut-vertex $\{0\}$
       joining $K_7 - E(K_3)$ and $K_3$, with $\kappa = 1$, $\delta = 3$, $\lambda = 3$, finite
       $\sigma_4 = 18 \ge 11 + 6 = 17$, and
       $\overline{p} \ge \overline{c} \ge 3 > 2 = \lambda - 1 > 0$) refutes
       Conjectures 7 and 9, and `fourCliquesOverK2` on `Fin 17` (universal $K_2$ joined to three
       $K_4$'s and one $K_3$, with $\kappa = 2$, $\delta = 4$, $\lambda = 4$, finite
       $\sigma_4 = 19$, longest cycle $c = 10 < 19 - 8 = 11$, and
       $\overline{p} \ge \overline{c} \ge 4 \ge \lambda - 1 \ge \min\{3, 1\}$) refutes
       Conjectures 8 and 10.
3. **Sharp Dual-Index Repairs of Conjectures 7–10**:
   - `RepairedConjecture7`–`RepairedConjecture10`, replacing $\lambda$ in the degree-sum condition
     by the effective connectivity parameter $\mu = \min\{\lambda, \delta - \lambda + 1\}$ (for
     Conjectures 7 and 9) or $\mu = \min\{\lambda, \delta - \lambda + 2\}$ (for Conjectures 8 and
     10) with $1 \le \lambda \le \delta$, and proving that they are unconditionally implied by
     Conjectures 5, 6, 1, and 2 via Section 4 duality and Dirac's theorem.
-/

public section

namespace Papers.arxiv_2211_16446

open SimpleGraph

/-! ### 1. Section 1: Conjectures 1–6 and unconditional `λ = 1` base cases `(a),(d),(h),(k)` -/

section Section1Conjectures

/-- **Conjecture 1** (Bondy 1980, $(\sigma, \overline{p})$-version). -/
abbrev Conjecture1 : Prop := SimpleGraph.BondySigmaPathConjecture

/-- **Conjecture 2** (reverse $(\sigma, \overline{p})$-version). -/
abbrev Conjecture2 : Prop := SimpleGraph.ReverseBondySigmaPathConjecture

/-- **Conjecture 3** (Bondy 1980, $(\delta, \overline{p})$-version). -/
abbrev Conjecture3 : Prop := SimpleGraph.BondyDeltaPathConjecture

/-- **Conjecture 4** (Jung 2001, reverse $(\delta, \overline{p})$-version). -/
abbrev Conjecture4 : Prop := SimpleGraph.JungDeltaPathConjecture

/-- **Conjecture 5** ($(\sigma, \overline{c})$-version). -/
abbrev Conjecture5 : Prop := SimpleGraph.BondySigmaCycleConjecture

/-- **Conjecture 6** (reverse $(\sigma, \overline{c})$-version). -/
abbrev Conjecture6 : Prop := SimpleGraph.ReverseBondySigmaCycleConjecture

/-- Conjecture 1 implies both Conjecture 3 and Conjecture 5. -/
theorem conjecture1_implies_3_and_5 (h1 : Conjecture1) : Conjecture3 ∧ Conjecture5 :=
  ⟨bondyDeltaPathConjecture_of_bondySigmaPathConjecture h1,
    bondySigmaCycleConjecture_of_bondySigmaPathConjecture h1⟩

/-- Conjecture 2 implies both Conjecture 4 and Conjecture 6. -/
theorem conjecture2_implies_4_and_6 (h2 : Conjecture2) : Conjecture4 ∧ Conjecture6 :=
  ⟨jungDeltaPathConjecture_of_reverseBondySigmaPathConjecture h2,
    reverseBondySigmaCycleConjecture_of_reverseBondySigmaPathConjecture h2⟩

universe u

/-- **Section 1, `(a)`** (Dirac 1952, $\lambda = 1$ case of Conjecture 3): $\kappa \ge 1$ and
$\delta \ge n / 2$ imply $\overline{p} = 0$. -/
theorem section1_item_a_dirac
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.IsVertexConnected 1)
    (hδ : (Fintype.card V : ℝ) / 2 ≤ (G.minDegree : ℝ))
    {C : G.ExtCycle} (hC : C.IsLongest) :
    (G.induce C.vertsᶜ).longestPathOrder = 0 := by
  have hδ1 : 1 ≤ G.minDegree := PaperLib.SimpleGraph.IsVertexConnected.le_minDegree le_rfl hconn
  have hδ' : ((Fintype.card V : ℝ) + 2) / (((1 : ℕ) : ℝ) + 1) + ((1 : ℕ) : ℝ) - 2 ≤
      (G.minDegree : ℝ) := by
    norm_num
    linarith
  exact longestPathOrder_delete_eq_zero_of_dirac_one hδ1 hconn hδ' hC

/-- **Section 1, `(d)`** (Dirac 1952, $\lambda = 1$ case of Conjecture 4): $\kappa \ge 1$ implies
$c \ge \delta + 1$. -/
theorem section1_item_d_dirac
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.IsVertexConnected 1)
    {C : G.ExtCycle} (hC : C.IsLongest) :
    G.minDegree + 1 ≤ C.order := by
  have hδ1 : 1 ≤ G.minDegree := PaperLib.SimpleGraph.IsVertexConnected.le_minDegree le_rfl hconn
  have h := PaperLib.SimpleGraph.ExtCycle.IsLongest.minDegree_add_one_le_order_of_one hδ1 hC
  omega

/-- **Section 1, `(h)`** (Ore 1960, $\lambda = 1$ case of Conjecture 1): $\kappa \ge 1$ and
$\sigma_2 \ge n$ imply $\overline{p} = 0$. -/
theorem section1_item_h_ore
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.IsVertexConnected 1)
    (hσ : (Fintype.card V : ℕ∞) ≤ G.indepDegreeSum 2)
    {C : G.ExtCycle} (hC : C.IsLongest) :
    (G.induce C.vertsᶜ).longestPathOrder = 0 :=
  longestPathOrder_delete_eq_zero_of_indepDegreeSum_two_ge
    (PaperLib.SimpleGraph.IsVertexConnected.le_minDegree le_rfl hconn) hconn hσ hC

/-- **Section 1, `(k)`** (Dirac 1952, $\lambda = 1$ case of Conjecture 2): $\kappa \ge 1$ implies
$\sigma_1 = \delta$ and $c \ge \sigma_1 + 1$. -/
theorem section1_item_k_dirac
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.IsVertexConnected 1)
    {C : G.ExtCycle} (hC : C.IsLongest) :
    ∃ s : ℕ, G.indepDegreeSum 1 = (s : ℕ∞) ∧ s + 1 ≤ C.order := by
  have hδ1 : 1 ≤ G.minDegree := PaperLib.SimpleGraph.IsVertexConnected.le_minDegree le_rfl hconn
  obtain ⟨s, hs, hord⟩ := indepDegreeSum_one_sub_le_order hδ1 hC
  exact ⟨s, hs, by omega⟩

end Section1Conjectures

/-! ### 2. Verbatim Section 3 Conjectures 7–10 -/

section VerbatimConjectures7To10

/-- **Conjecture 7 (verbatim, Section 3)**: $(\sigma, \overline{c})$-version,
$(\overline{c}, \kappa)$-improvement as written in `arXiv:2211.16446v1` (lines 207–209, without
$1 \le \lambda \le \delta$ and with un-dualized $\sigma_{\lambda + 1}$). -/
def VerbatimConjecture7 : Prop :=
  ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
    1 ≤ lam →
    G.IsVertexConnected ((min lam (G.minDegree - lam + 1) : ℕ) : ℕ∞) →
    ((n + lam * (lam - 1) : ℕ) : ℕ∞) ≤ G.indepDegreeSum (lam + 1) →
    ∀ C : G.ExtCycle, C.IsLongest →
      (G.induce C.vertsᶜ).extCircumference ≤ min (lam - 1) (G.minDegree - lam)

/-- Definitional expansion of `VerbatimConjecture7`. -/
theorem verbatimConjecture7_def :
    VerbatimConjecture7 =
      (∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam →
        G.IsVertexConnected ((min lam (G.minDegree - lam + 1) : ℕ) : ℕ∞) →
        ((n + lam * (lam - 1) : ℕ) : ℕ∞) ≤ G.indepDegreeSum (lam + 1) →
        ∀ C : G.ExtCycle, C.IsLongest →
          (G.induce C.vertsᶜ).extCircumference ≤ min (lam - 1) (G.minDegree - lam)) := by rfl

/-- Logical characterization of `VerbatimConjecture7`. -/
@[simp]
theorem verbatimConjecture7_iff :
    VerbatimConjecture7 ↔
      ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam →
        G.IsVertexConnected ((min lam (G.minDegree - lam + 1) : ℕ) : ℕ∞) →
        ((n + lam * (lam - 1) : ℕ) : ℕ∞) ≤ G.indepDegreeSum (lam + 1) →
        ∀ C : G.ExtCycle, C.IsLongest →
          (G.induce C.vertsᶜ).extCircumference ≤ min (lam - 1) (G.minDegree - lam) := by rfl

/-- **Conjecture 8 (verbatim, Section 3)**: reverse $(\sigma, \overline{c})$-version,
$(\overline{c}, \kappa)$-improvement as written in `arXiv:2211.16446v1` (lines 211–213). -/
def VerbatimConjecture8 : Prop :=
  ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
    1 ≤ lam →
    G.IsVertexConnected ((min lam (G.minDegree - lam + 2) : ℕ) : ℕ∞) →
    ∀ C : G.ExtCycle, C.IsLongest →
    min (lam - 1) (G.minDegree - lam + 1) ≤ (G.induce C.vertsᶜ).extCircumference →
    ∃ s : ℕ, G.indepDegreeSum lam = (s : ℕ∞) ∧
      (s : ℤ) - (lam : ℤ) * ((lam : ℤ) - 2) ≤ (C.order : ℤ)

/-- Definitional expansion of `VerbatimConjecture8`. -/
theorem verbatimConjecture8_def :
    VerbatimConjecture8 =
      (∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam →
        G.IsVertexConnected ((min lam (G.minDegree - lam + 2) : ℕ) : ℕ∞) →
        ∀ C : G.ExtCycle, C.IsLongest →
        min (lam - 1) (G.minDegree - lam + 1) ≤ (G.induce C.vertsᶜ).extCircumference →
        ∃ s : ℕ, G.indepDegreeSum lam = (s : ℕ∞) ∧
          (s : ℤ) - (lam : ℤ) * ((lam : ℤ) - 2) ≤ (C.order : ℤ)) := by rfl

/-- Logical characterization of `VerbatimConjecture8`. -/
@[simp]
theorem verbatimConjecture8_iff :
    VerbatimConjecture8 ↔
      ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam →
        G.IsVertexConnected ((min lam (G.minDegree - lam + 2) : ℕ) : ℕ∞) →
        ∀ C : G.ExtCycle, C.IsLongest →
        min (lam - 1) (G.minDegree - lam + 1) ≤ (G.induce C.vertsᶜ).extCircumference →
        ∃ s : ℕ, G.indepDegreeSum lam = (s : ℕ∞) ∧
          (s : ℤ) - (lam : ℤ) * ((lam : ℤ) - 2) ≤ (C.order : ℤ) := by rfl

/-- **Conjecture 9 (verbatim, Section 3)**: $(\sigma, \overline{p})$-version,
$(\overline{p}, \kappa)$-improvement as written in `arXiv:2211.16446v1` (lines 215–217). -/
def VerbatimConjecture9 : Prop :=
  ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
    1 ≤ lam →
    G.IsVertexConnected ((min lam (G.minDegree - lam + 1) : ℕ) : ℕ∞) →
    ((n + lam * (lam - 1) : ℕ) : ℕ∞) ≤ G.indepDegreeSum (lam + 1) →
    ∀ C : G.ExtCycle, C.IsLongest →
      (G.induce C.vertsᶜ).longestPathOrder ≤ min (lam - 1) (G.minDegree - lam)

/-- Definitional expansion of `VerbatimConjecture9`. -/
theorem verbatimConjecture9_def :
    VerbatimConjecture9 =
      (∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam →
        G.IsVertexConnected ((min lam (G.minDegree - lam + 1) : ℕ) : ℕ∞) →
        ((n + lam * (lam - 1) : ℕ) : ℕ∞) ≤ G.indepDegreeSum (lam + 1) →
        ∀ C : G.ExtCycle, C.IsLongest →
          (G.induce C.vertsᶜ).longestPathOrder ≤ min (lam - 1) (G.minDegree - lam)) := by rfl

/-- Logical characterization of `VerbatimConjecture9`. -/
@[simp]
theorem verbatimConjecture9_iff :
    VerbatimConjecture9 ↔
      ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam →
        G.IsVertexConnected ((min lam (G.minDegree - lam + 1) : ℕ) : ℕ∞) →
        ((n + lam * (lam - 1) : ℕ) : ℕ∞) ≤ G.indepDegreeSum (lam + 1) →
        ∀ C : G.ExtCycle, C.IsLongest →
          (G.induce C.vertsᶜ).longestPathOrder ≤ min (lam - 1) (G.minDegree - lam) := by rfl

/-- **Conjecture 10 (verbatim, Section 3)**: reverse $(\sigma, \overline{p})$-version,
$(\overline{p}, \kappa)$-improvement as written in `arXiv:2211.16446v1` (lines 219–221). -/
def VerbatimConjecture10 : Prop :=
  ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
    1 ≤ lam →
    G.IsVertexConnected ((min lam (G.minDegree - lam + 2) : ℕ) : ℕ∞) →
    ∀ C : G.ExtCycle, C.IsLongest →
    min (lam - 1) (G.minDegree - lam + 1) ≤ (G.induce C.vertsᶜ).longestPathOrder →
    ∃ s : ℕ, G.indepDegreeSum lam = (s : ℕ∞) ∧
      (s : ℤ) - (lam : ℤ) * ((lam : ℤ) - 2) ≤ (C.order : ℤ)

/-- Definitional expansion of `VerbatimConjecture10`. -/
theorem verbatimConjecture10_def :
    VerbatimConjecture10 =
      (∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam →
        G.IsVertexConnected ((min lam (G.minDegree - lam + 2) : ℕ) : ℕ∞) →
        ∀ C : G.ExtCycle, C.IsLongest →
        min (lam - 1) (G.minDegree - lam + 1) ≤ (G.induce C.vertsᶜ).longestPathOrder →
        ∃ s : ℕ, G.indepDegreeSum lam = (s : ℕ∞) ∧
          (s : ℤ) - (lam : ℤ) * ((lam : ℤ) - 2) ≤ (C.order : ℤ)) := by rfl

/-- Logical characterization of `VerbatimConjecture10`. -/
@[simp]
theorem verbatimConjecture10_iff :
    VerbatimConjecture10 ↔
      ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam →
        G.IsVertexConnected ((min lam (G.minDegree - lam + 2) : ℕ) : ℕ∞) →
        ∀ C : G.ExtCycle, C.IsLongest →
        min (lam - 1) (G.minDegree - lam + 1) ≤ (G.induce C.vertsᶜ).longestPathOrder →
        ∃ s : ℕ, G.indepDegreeSum lam = (s : ℕ∞) ∧
          (s : ℤ) - (lam : ℤ) * ((lam : ℤ) - 2) ≤ (C.order : ℤ) := by rfl

end VerbatimConjectures7To10

/-! ### 3. Counterexamples to Conjectures 7–10 (Boundary `λ > δ` and Non-Duality `1 ≤ λ ≤ δ`) -/

section Counterexamples

/-- `Fin 11` counterexample to Conjectures 7 and 9 (with $1 \le \lambda \le \delta$ and finite
$\sigma_{\lambda + 1}$): single cut-vertex `0` joined to a split block $B_1 = \{1, \dots, 7\}$
($\{1, 2, 3\}$ independent, $\{4, 5, 6, 7\}$ a clique completely joined to $\{1, 2, 3\}$) and a
triangle $B_2 = \{8, 9, 10\} = K_3$. -/
def splitCutGraph11 : SimpleGraph (Fin 11) where
  Adj u v := u ≠ v ∧
    (u.val = 0 ∨ v.val = 0 ∨
      (1 ≤ u.val ∧ u.val ≤ 7 ∧ 1 ≤ v.val ∧ v.val ≤ 7 ∧ (4 ≤ u.val ∨ 4 ≤ v.val)) ∨
      (8 ≤ u.val ∧ 8 ≤ v.val))
  symm.symm _ _ h := ⟨h.1.symm, by
    rcases h.2 with h0 | h0 | ⟨a, b, c, d, e⟩ | ⟨a, b⟩
    · exact .inr (.inl h0)
    · exact .inl h0
    · exact .inr (.inr (.inl ⟨c, d, a, b, e.symm⟩))
    · exact .inr (.inr (.inr ⟨b, a⟩))⟩
  loopless.irrefl _ h := h.1 rfl

/-- Decidable adjacency instance for `splitCutGraph11`. -/
scoped instance instDecidableRelSplitCutGraph11 : DecidableRel splitCutGraph11.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧
    (u.val = 0 ∨ v.val = 0 ∨
      (1 ≤ u.val ∧ u.val ≤ 7 ∧ 1 ≤ v.val ∧ v.val ≤ 7 ∧ (4 ≤ u.val ∨ 4 ≤ v.val)) ∨
      (8 ≤ u.val ∧ 8 ≤ v.val))))

private lemma splitCutGraph11_minDegree : splitCutGraph11.minDegree = 3 := by
  have hle : 3 ≤ splitCutGraph11.minDegree := by decide
  have hdeg8 : splitCutGraph11.degree 8 = 3 := by decide
  exact le_antisymm (hdeg8 ▸ splitCutGraph11.minDegree_le_degree 8) hle

private lemma splitCutGraph11_isVertexConnected_one :
    splitCutGraph11.IsVertexConnected 1 := by
  rw [isVertexConnected_iff]
  refine ⟨?_, fun {s} hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_num
  · have hemp : s = ∅ := Set.encard_eq_zero.mp (Order.lt_one_iff.mp hs)
    subst hemp
    have h0_mem : (0 : Fin 11) ∈ (∅ᶜ : Set (Fin 11)) := Set.mem_compl (Set.notMem_empty 0)
    have hreach0 : ∀ (x : ↑(∅ᶜ : Set (Fin 11))),
        (splitCutGraph11.induce ∅ᶜ).Reachable x ⟨0, h0_mem⟩ := by
      rintro ⟨x, hx⟩
      by_cases hx0 : x = 0
      · subst hx0; exact .refl _
      · have hadj : (splitCutGraph11.induce ∅ᶜ).Adj ⟨x, hx⟩ ⟨0, h0_mem⟩ :=
          induce_adj.mpr ⟨hx0, .inr (.inl rfl)⟩
        exact hadj.reachable
    exact fun x y ↦ (hreach0 x).trans (hreach0 y).symm

private lemma splitCutGraph11_indepDegreeSum_four :
    splitCutGraph11.indepDegreeSum 4 = 18 := by
  have hI₀ : splitCutGraph11.IsNIndepSet 4 ({1, 2, 3, 8} : Finset (Fin 11)) := by
    refine ⟨fun x hx y hy hxy hadj ↦ ?_, by decide⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl <;>
      revert hxy hadj <;> decide
  refine le_antisymm ?_ ?_
  · have hsum : (∑ v ∈ ({1, 2, 3, 8} : Finset (Fin 11)), splitCutGraph11.degree v) = 18 := by
      decide
    simpa [hsum] using splitCutGraph11.indepDegreeSum_le_of_isNIndepSet hI₀
  · rw [indepDegreeSum_def]
    refine le_iInf₂ fun I hI ↦ Nat.cast_le.mpr ?_
    have h0_not : (0 : Fin 11) ∉ I := fun h0 ↦ by
      have hcard : I.card = 4 := hI.card_eq
      have hsub : (I.erase 0).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem h0, hcard]; omega)
      obtain ⟨v, hv⟩ := hsub
      have hvI : v ∈ I := Finset.mem_of_mem_erase hv
      have hv0 : v ≠ 0 := Finset.ne_of_mem_erase hv
      exact hI.isIndepSet hvI h0 hv0 ⟨hv0, .inr (.inl rfl)⟩
    let B₁ : Finset (Fin 11) := {1, 2, 3, 4, 5, 6, 7}
    let B₂ : Finset (Fin 11) := {8, 9, 10}
    have hmem_B1 : ∀ z : Fin 11, z ∈ B₁ → 1 ≤ z.val ∧ z.val ≤ 7 := by decide
    have hmem_B2 : ∀ z : Fin 11, z ∈ B₂ → 8 ≤ z.val := by decide
    have hsub_union : I ⊆ B₁ ∪ B₂ := fun x hx ↦ by
      have hx0 : x ≠ 0 := fun h ↦ h0_not (h ▸ hx)
      revert hx0
      fin_cases x <;> decide
    have hdisj : Disjoint B₁ B₂ := by decide
    have hI_eq : I = I ∩ B₁ ∪ I ∩ B₂ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hx
        rcases Finset.mem_union.mp (hsub_union hx) with h1 | h2
        · exact .inl ⟨hx, h1⟩
        · exact .inr ⟨hx, h2⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hdisj_I : Disjoint (I ∩ B₁) (I ∩ B₂) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hcard_I2 : (I ∩ B₂).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
      by_contra hxy
      have hxI := (Finset.mem_inter.mp hx).1
      have hyI := (Finset.mem_inter.mp hy).1
      have hxB := hmem_B2 x (Finset.mem_inter.mp hx).2
      have hyB := hmem_B2 y (Finset.mem_inter.mp hy).2
      exact hI.isIndepSet hxI hyI hxy ⟨hxy, .inr (.inr (.inr ⟨hxB, hyB⟩))⟩
    have hcard_sum : (I ∩ B₁).card + (I ∩ B₂).card = 4 := by
      rw [← Finset.card_union_of_disjoint hdisj_I, ← hI_eq, hI.card_eq]
    have hcard_I1_ge : 3 ≤ (I ∩ B₁).card := by omega
    have hI1_sub : I ∩ B₁ ⊆ ({1, 2, 3} : Finset (Fin 11)) := fun x hx ↦ by
      have hxI := (Finset.mem_inter.mp hx).1
      have hxB := hmem_B1 x (Finset.mem_inter.mp hx).2
      by_contra hx_not
      have hx4 : 4 ≤ x.val := by
        revert hx_not
        have hx17 := hxB
        revert hx17
        fin_cases x <;> decide
      have hne_other : ((I ∩ B₁).erase x).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hx]; omega)
      obtain ⟨y, hy⟩ := hne_other
      have hy_inter := Finset.mem_of_mem_erase hy
      have hyx : y ≠ x := Finset.ne_of_mem_erase hy
      have hyI := (Finset.mem_inter.mp hy_inter).1
      have hyB := hmem_B1 y (Finset.mem_inter.mp hy_inter).2
      exact hI.isIndepSet hxI hyI hyx.symm
        ⟨hyx.symm, .inr (.inr (.inl ⟨hxB.1, hxB.2, hyB.1, hyB.2, .inl hx4⟩))⟩
    have hcard_I1_le : (I ∩ B₁).card ≤ 3 :=
      (Finset.card_le_card hI1_sub).trans (by decide)
    have hcard_I1_eq : (I ∩ B₁).card = 3 := by omega
    have hI1_eq : I ∩ B₁ = {1, 2, 3} :=
      Finset.eq_of_subset_of_card_le hI1_sub (by rw [hcard_I1_eq]; decide)
    have hcard_I2_eq : (I ∩ B₂).card = 1 := by omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard_I2_eq
    have hwB : w ∈ B₂ := (Finset.mem_inter.mp (hw ▸ Finset.mem_singleton_self w)).2
    have hdeg_B2 : ∀ z : Fin 11, z ∈ B₂ → 3 ≤ splitCutGraph11.degree z := by decide
    have hdeg_w : 3 ≤ splitCutGraph11.degree w := hdeg_B2 w hwB
    have hdeg_123 : ∑ v ∈ ({1, 2, 3} : Finset (Fin 11)), splitCutGraph11.degree v = 15 := by
      decide
    have hsum_eq : ∑ v ∈ I, splitCutGraph11.degree v = 15 + splitCutGraph11.degree w := by
      rw [hI_eq, Finset.sum_union hdisj_I, hI1_eq, hw, Finset.sum_singleton, hdeg_123]
    rw [hsum_eq]
    exact Nat.add_le_add_left hdeg_w 15

private lemma splitCutGraph11_walk_mem_zero {a b : Fin 11} (w : splitCutGraph11.Walk a b)
    (ha : 1 ≤ a.val ∧ a.val ≤ 7) (hb : 8 ≤ b.val) : (0 : Fin 11) ∈ w.support := by
  induction w with
  | nil => omega
  | @cons x y _ hxy w' ih =>
    by_cases hy0 : y = 0
    · subst hy0
      exact List.mem_cons_of_mem _ w'.start_mem_support
    · have hy_le : 1 ≤ y.val ∧ y.val ≤ 7 := by
        have hy_val0 : y.val ≠ 0 := Fin.val_ne_of_ne hy0
        rcases hxy.2 with hx0 | hy0' | ⟨_, _, hy1, hy7, _⟩ | ⟨hx8, _⟩
        · omega
        · omega
        · exact ⟨hy1, hy7⟩
        · omega
      exact List.mem_cons_of_mem _ (ih hy_le hb)

private lemma splitCutGraph11_cycle_not_both {u : Fin 11} {c : splitCutGraph11.Walk u u}
    (hc : c.IsCycle) :
    ¬ ((∃ x ∈ c.support, 1 ≤ x.val ∧ x.val ≤ 7) ∧ (∃ y ∈ c.support, 8 ≤ y.val)) := by
  rintro ⟨⟨x, hx_mem, hx17⟩, ⟨y, hy_mem, hy8⟩⟩
  have hconn2 := hc.isVertexConnected_two_toSubgraph
  have hs_lt : ({z : c.toSubgraph.verts | z.1 = 0} : Set c.toSubgraph.verts).encard < 2 := by
    have hsub : ({z : c.toSubgraph.verts | z.1 = 0} : Set c.toSubgraph.verts).Subsingleton :=
      fun _ hz _ hw ↦ Subtype.ext (hz.trans hw.symm)
    exact (Set.encard_le_one_iff_subsingleton.mpr hsub).trans_lt (by norm_num)
  have hpre := (isVertexConnected_iff.mp hconn2).2 hs_lt
  have hx0 : x ≠ 0 := by intro h; subst h; omega
  have hy0 : y ≠ 0 := by intro h; subst h; omega
  obtain ⟨p⟩ := hpre ⟨⟨x, c.mem_verts_toSubgraph.mpr hx_mem⟩, by simp [hx0]⟩
    ⟨⟨y, c.mem_verts_toSubgraph.mpr hy_mem⟩, by simp [hy0]⟩
  let q : splitCutGraph11.Walk x y := (p.map (Embedding.induce _).toHom).map c.toSubgraph.hom
  have h0_mem := splitCutGraph11_walk_mem_zero q hx17 hy8
  change (0 : Fin 11) ∈ ((p.map (Embedding.induce _).toHom).map c.toSubgraph.hom).support at h0_mem
  rw [Walk.support_map, Walk.support_map, List.mem_map] at h0_mem
  obtain ⟨z, hz, hzx⟩ := h0_mem
  rw [List.mem_map] at hz
  obtain ⟨w, _, rfl⟩ := hz
  exact w.2 hzx

private lemma splitCutGraph11_has_cycle_eight : splitCutGraph11.HasExtCycleOfLength 8 := by
  rw [splitCutGraph11.hasExtCycleOfLength_iff]
  let cyc : splitCutGraph11.Walk 0 0 :=
    Walk.cons (v := (1 : Fin 11)) (by decide)
      (Walk.cons (v := (4 : Fin 11)) (by decide)
        (Walk.cons (v := (2 : Fin 11)) (by decide)
          (Walk.cons (v := (5 : Fin 11)) (by decide)
            (Walk.cons (v := (3 : Fin 11)) (by decide)
              (Walk.cons (v := (6 : Fin 11)) (by decide)
                (Walk.cons (v := (7 : Fin 11)) (by decide)
                  (Walk.cons (v := (0 : Fin 11)) (by decide) .nil)))))))
  have hcyc : cyc.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    exact ⟨by simp [Walk.isPath_def], by decide⟩
  exact ⟨.cycle cyc hcyc, by rw [ExtCycle.order_cycle]; rfl⟩

private lemma splitCutGraph11_delete_extCircumference_ge_three
    {C : splitCutGraph11.ExtCycle} (hC : C.IsLongest) :
    3 ≤ (splitCutGraph11.induce C.vertsᶜ).extCircumference := by
  have h8 : 8 ≤ C.order :=
    (C.isLongest_iff.mp hC) ▸ splitCutGraph11_has_cycle_eight.le_extCircumference
  cases C with
  | vertex _ => simp at h8
  | edge _ => simp at h8
  | cycle c hc =>
    -- Since C has order ≥ 8 > 4 = |{0, 8, 9, 10}|, C must visit {1..7}, hence misses {8, 9, 10}.
    have hex17 : ∃ x ∈ c.support, 1 ≤ x.val ∧ x.val ≤ 7 := by
      by_contra! hnone
      have hsub : (ExtCycle.cycle c hc).verts ⊆ ({0, 8, 9, 10} : Finset (Fin 11)) := fun z hz ↦ by
        rw [ExtCycle.verts_cycle, c.mem_verts_toSubgraph] at hz
        by_cases hz1 : 1 ≤ z.val
        · have hz8 : 8 ≤ z.val := by
            by_contra hz7
            exact absurd (hnone z hz hz1) (by omega)
          fin_cases z <;> simp_all
        · fin_cases z <;> simp_all
      have hnc := (ExtCycle.cycle c hc).order_eq_ncard_verts
      have hle4 : (ExtCycle.cycle c hc).verts.ncard ≤ 4 :=
        (Set.ncard_le_ncard hsub).trans (by simp)
      omega
    have hno8 : ∀ y ∈ (ExtCycle.cycle c hc).verts, ¬ (8 ≤ y.val) := fun y hy hy8 ↦ by
      rw [ExtCycle.verts_cycle, c.mem_verts_toSubgraph] at hy
      exact splitCutGraph11_cycle_not_both hc ⟨hex17, ⟨y, hy, hy8⟩⟩
    have hv8 : (8 : Fin 11) ∈ (ExtCycle.cycle c hc).vertsᶜ := fun h ↦ hno8 8 h (by decide)
    have hv9 : (9 : Fin 11) ∈ (ExtCycle.cycle c hc).vertsᶜ := fun h ↦ hno8 9 h (by decide)
    have hv10 : (10 : Fin 11) ∈ (ExtCycle.cycle c hc).vertsᶜ := fun h ↦ hno8 10 h (by decide)
    have a89 : splitCutGraph11.Adj 8 9 := by decide
    have a910 : splitCutGraph11.Adj 9 10 := by decide
    have a108 : splitCutGraph11.Adj 10 8 := by decide
    let e89 : (splitCutGraph11.induce (ExtCycle.cycle c hc).vertsᶜ).Adj ⟨8, hv8⟩ ⟨9, hv9⟩ :=
      induce_adj.mpr a89
    let e910 : (splitCutGraph11.induce (ExtCycle.cycle c hc).vertsᶜ).Adj ⟨9, hv9⟩ ⟨10, hv10⟩ :=
      induce_adj.mpr a910
    let e108 : (splitCutGraph11.induce (ExtCycle.cycle c hc).vertsᶜ).Adj ⟨10, hv10⟩ ⟨8, hv8⟩ :=
      induce_adj.mpr a108
    let tri : (splitCutGraph11.induce (ExtCycle.cycle c hc).vertsᶜ).Walk ⟨8, hv8⟩ ⟨8, hv8⟩ :=
      Walk.cons e89 (Walk.cons e910 (Walk.cons e108 .nil))
    have htri : tri.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      exact ⟨by simp [Walk.isPath_def], by simp⟩
    exact HasExtCycleOfLength.le_extCircumference
      (((splitCutGraph11.induce (ExtCycle.cycle c hc).vertsᶜ).hasExtCycleOfLength_iff 3).mpr
        ⟨.cycle tri htri, by rw [ExtCycle.order_cycle]; rfl⟩)

/-- **Genuine counterexample to Conjecture 7 (even with `1 ≤ λ ≤ δ` and finite `σ_{λ+1}`)**:
`splitCutGraph11` on `Fin 11` at $\lambda = 3$ satisfies $1 \le \lambda \le \delta = 3$,
$\kappa \ge 1 = \min\{3, 3 - 3 + 1\}$, and finite $\sigma_4 = 18 \ge 11 + 3 \cdot 2 = 17$, yet
every longest extended cycle $C$ leaves $K_3$ in $G - C$, so $\overline{c} \ge 3 > \lambda - 1 \ge
\min\{\lambda - 1, \delta - \lambda\}$. -/
theorem refutation_conjecture7_even_guarded :
    ∃ (G : SimpleGraph (Fin 11)) (_ : DecidableRel G.Adj) (C : G.ExtCycle),
      1 ≤ (3 : ℕ) ∧
      3 ≤ G.minDegree ∧
      G.IsVertexConnected ((min 3 (G.minDegree - 3 + 1) : ℕ) : ℕ∞) ∧
      G.indepDegreeSum (3 + 1) ≠ ⊤ ∧
      ((11 + 3 * (3 - 1) : ℕ) : ℕ∞) ≤ G.indepDegreeSum (3 + 1) ∧
      C.IsLongest ∧
      ¬ ((G.induce C.vertsᶜ).extCircumference ≤ 3 - 1) ∧
      ¬ ((G.induce C.vertsᶜ).extCircumference ≤ min (3 - 1) (G.minDegree - 3)) := by
  obtain ⟨C, hC⟩ := splitCutGraph11.exists_extCycle_isLongest
  have h3 := splitCutGraph11_delete_extCircumference_ge_three hC
  refine ⟨splitCutGraph11, inferInstance, C, by omega, ?_, ?_, ?_, ?_, hC, by omega, ?_⟩
  · rw [splitCutGraph11_minDegree]
  · rw [splitCutGraph11_minDegree]
    exact splitCutGraph11_isVertexConnected_one
  · rw [splitCutGraph11_indepDegreeSum_four]
    exact ENat.natCast_ne_top 18
  · rw [splitCutGraph11_indepDegreeSum_four]
    norm_num
  · rw [splitCutGraph11_minDegree]
    omega

/-- Verbatim **Conjecture 7** is false. -/
theorem not_verbatimConjecture7 : ¬ VerbatimConjecture7 := by
  intro hConj
  obtain ⟨G, _, C, h1, _, hconn, _, hσ, hC, _, hnot⟩ := refutation_conjecture7_even_guarded
  exact hnot ((verbatimConjecture7_iff.mp hConj) G h1 hconn hσ C hC)

/-- **Genuine counterexample to Conjecture 9 (even with `1 ≤ λ ≤ δ` and finite `σ_{λ+1}`)**:
since $\overline{c} \le \overline{p}$, `splitCutGraph11` at $\lambda = 3$ satisfies
$\overline{p} \ge 3 > \lambda - 1 \ge \min\{\lambda - 1, \delta - \lambda\}$. -/
theorem refutation_conjecture9_even_guarded :
    ∃ (G : SimpleGraph (Fin 11)) (_ : DecidableRel G.Adj) (C : G.ExtCycle),
      1 ≤ (3 : ℕ) ∧
      3 ≤ G.minDegree ∧
      G.IsVertexConnected ((min 3 (G.minDegree - 3 + 1) : ℕ) : ℕ∞) ∧
      G.indepDegreeSum (3 + 1) ≠ ⊤ ∧
      ((11 + 3 * (3 - 1) : ℕ) : ℕ∞) ≤ G.indepDegreeSum (3 + 1) ∧
      C.IsLongest ∧
      ¬ ((G.induce C.vertsᶜ).longestPathOrder ≤ 3 - 1) ∧
      ¬ ((G.induce C.vertsᶜ).longestPathOrder ≤ min (3 - 1) (G.minDegree - 3)) := by
  obtain ⟨G, inst, C, h1, hδ, hconn, hfin, hσ, hC, hc1, hc2⟩ := refutation_conjecture7_even_guarded
  have hcp := (G.induce C.vertsᶜ).extCircumference_le_longestPathOrder
  exact ⟨G, inst, C, h1, hδ, hconn, hfin, hσ, hC, by omega, by omega⟩

/-- Verbatim **Conjecture 9** is false. -/
theorem not_verbatimConjecture9 : ¬ VerbatimConjecture9 := by
  intro hConj
  obtain ⟨G, _, C, h1, _, hconn, _, hσ, hC, _, hnot⟩ := refutation_conjecture9_even_guarded
  exact hnot ((verbatimConjecture9_iff.mp hConj) G h1 hconn hσ C hC)

/-- `Fin 17` counterexample to Conjectures 8 and 10 (with $1 \le \lambda \le \delta$ and finite
$\sigma_\lambda$): universal $K_2 = \{0, 1\}$ joined to three disjoint copies of $K_4$
(`{2..5}`, `{6..9}`, `{10..13}`) and one copy of $K_3$ (`{14..16}`). -/
def fourCliquesOverK2 : SimpleGraph (Fin 17) where
  Adj u v := u ≠ v ∧ (u.val < 2 ∨ v.val < 2 ∨ (u.val - 2) / 4 = (v.val - 2) / 4)
  symm.symm _ _ h := ⟨h.1.symm, by rcases h.2 with h1 | h2 | h3 <;> tauto⟩
  loopless.irrefl _ h := h.1 rfl

/-- Decidable adjacency instance for `fourCliquesOverK2`. -/
scoped instance instDecidableRelFourCliquesOverK2 : DecidableRel fourCliquesOverK2.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ (u.val < 2 ∨ v.val < 2 ∨ (u.val - 2) / 4 = (v.val - 2) / 4)))

private lemma fourCliquesOverK2_minDegree : fourCliquesOverK2.minDegree = 4 := by
  have hle : 4 ≤ fourCliquesOverK2.minDegree := by decide
  have hdeg14 : fourCliquesOverK2.degree 14 = 4 := by decide
  exact le_antisymm (hdeg14 ▸ fourCliquesOverK2.minDegree_le_degree 14) hle

private lemma fourCliquesOverK2_isVertexConnected_two :
    fourCliquesOverK2.IsVertexConnected 2 := by
  rw [isVertexConnected_iff]
  refine ⟨?_, fun {s} hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_num
  · have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp (ENat.lt_two_iff.mp hs)
    have ⟨hub, hhub_lt, hhub_not⟩ : ∃ u : Fin 17, u.val < 2 ∧ u ∉ s := by
      by_cases h0 : (0 : Fin 17) ∉ s
      · exact ⟨0, by decide, h0⟩
      · push Not at h0
        exact ⟨1, by decide, fun h1 ↦ absurd (hsub h0 h1) (by decide)⟩
    have hreach : ∀ (x : ↑(sᶜ : Set (Fin 17))),
        (fourCliquesOverK2.induce sᶜ).Reachable x ⟨hub, hhub_not⟩ := by
      rintro ⟨x, hx⟩
      by_cases hxh : x = hub
      · subst hxh; exact .refl _
      · have hadj : (fourCliquesOverK2.induce sᶜ).Adj ⟨x, hx⟩ ⟨hub, hhub_not⟩ :=
          induce_adj.mpr ⟨hxh, Or.inr (Or.inl hhub_lt)⟩
        exact hadj.reachable
    exact fun x y ↦ (hreach x).trans (hreach y).symm

private lemma fourCliquesOverK2_indepDegreeSum_four :
    fourCliquesOverK2.indepDegreeSum 4 = 19 := by
  have hI₀ : fourCliquesOverK2.IsNIndepSet 4 ({2, 6, 10, 14} : Finset (Fin 17)) := by
    refine ⟨fun x hx y hy hxy hadj ↦ ?_, by decide⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl <;>
      revert hxy hadj <;> decide
  refine le_antisymm ?_ ?_
  · have hsum : (∑ v ∈ ({2, 6, 10, 14} : Finset (Fin 17)), fourCliquesOverK2.degree v) = 19 := by
      decide
    simpa [hsum] using fourCliquesOverK2.indepDegreeSum_le_of_isNIndepSet hI₀
  · rw [indepDegreeSum_def]
    refine le_iInf₂ fun I hI ↦ Nat.cast_le.mpr ?_
    have hcard : I.card = 4 := hI.card_eq
    have hno_hub : ∀ u ∈ I, 2 ≤ u.val := fun u hu ↦ by
      by_contra hlt
      have hne_other : (I.erase u).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hu, hcard]; omega)
      obtain ⟨v, hv⟩ := hne_other
      have hvI : v ∈ I := Finset.mem_of_mem_erase hv
      have hvu : v ≠ u := Finset.ne_of_mem_erase hv
      exact hI.isIndepSet hu hvI hvu.symm ⟨hvu.symm, .inl (by omega)⟩
    let blk : Fin 17 → ℕ := fun u ↦ (u.val - 2) / 4
    have hinj : Set.InjOn blk (I : Set (Fin 17)) := fun x hx y hy hblk ↦ by
      by_contra hxy
      exact hI.isIndepSet hx hy hxy ⟨hxy, .inr (.inr hblk)⟩
    have himg_sub : I.image blk ⊆ ({0, 1, 2, 3} : Finset ℕ) := fun b hb ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      have hx2 := hno_hub x hx
      have hx_lt := x.isLt
      simp only [blk, Finset.mem_insert, Finset.mem_singleton]
      omega
    have himg_card : (I.image blk).card = 4 := by
      rw [Finset.card_image_of_injOn hinj, hcard]
    have himg_eq : I.image blk = {0, 1, 2, 3} :=
      Finset.eq_of_subset_of_card_le himg_sub (by rw [himg_card]; decide)
    have hdeg_all : ∀ x : Fin 17, 2 ≤ x.val →
        (if (x.val - 2) / 4 = 3 then 4 else 5) ≤ fourCliquesOverK2.degree x := by decide
    have hdeg_blk : ∀ x ∈ I, (if blk x = 3 then 4 else 5) ≤ fourCliquesOverK2.degree x :=
      fun x hx ↦ hdeg_all x (hno_hub x hx)
    calc
      19 = ∑ b ∈ ({0, 1, 2, 3} : Finset ℕ), (if b = 3 then 4 else 5) := by decide
      _ = ∑ b ∈ I.image blk, (if b = 3 then 4 else 5) := by rw [himg_eq]
      _ = ∑ x ∈ I, (if blk x = 3 then 4 else 5) := Finset.sum_image hinj
      _ ≤ ∑ x ∈ I, fourCliquesOverK2.degree x := Finset.sum_le_sum hdeg_blk

private lemma fourCliquesOverK2_walk_block_eq {a b : Fin 17} (w : fourCliquesOverK2.Walk a b)
    (hw : ∀ z ∈ w.support, 2 ≤ z.val) :
    ∀ z ∈ w.support, (z.val - 2) / 4 = (a.val - 2) / 4 := by
  induction w with
  | nil =>
    intro z hz
    rw [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    rfl
  | @cons x y _ hxy w' ih =>
    have hx2 : 2 ≤ x.val := hw x List.mem_cons_self
    have hy2 : 2 ≤ y.val := hw y (List.mem_cons_of_mem _ w'.start_mem_support)
    have hxy_blk : (x.val - 2) / 4 = (y.val - 2) / 4 := by
      rcases hxy.2 with hx1 | hy1 | hblk
      · omega
      · omega
      · exact hblk
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · rfl
    · exact (ih (fun u hu ↦ hw u (List.mem_cons_of_mem _ hu)) z hz').trans hxy_blk.symm

private lemma fourCliquesOverK2_cycle_two_blocks {u : Fin 17} {c : fourCliquesOverK2.Walk u u}
    (hc : c.IsCycle) :
    ∃ k₁ k₂ : ℕ, ∀ z ∈ c.support, 2 ≤ z.val →
      (z.val - 2) / 4 = k₁ ∨ (z.val - 2) / 4 = k₂ := by
  by_cases h0 : (0 : Fin 17) ∈ c.support
  · by_cases h1 : (1 : Fin 17) ∈ c.support
    · let c0 := c.rotate 0 h0
      have hc0 : c0.IsCycle := hc.rotate h0
      have h1_c0 : (1 : Fin 17) ∈ c0.support := (c.mem_support_rotate_iff 0 h0).mpr h1
      have h1_tail : (1 : Fin 17) ∈ c0.tail.support := by
        have hsupp : c0.support = 0 :: c0.tail.support :=
          (c0.cons_support_tail hc0.not_nil).symm
        rw [hsupp, List.mem_cons] at h1_c0
        exact h1_c0.resolve_left (by decide)
      let p := c0.tail.takeUntil 1 h1_tail
      let q := c0.tail.dropUntil 1 h1_tail
      have hpq : p.append q = c0.tail := c0.tail.take_spec h1_tail
      have htail_path : c0.tail.IsPath := hc0.isPath_tail
      have hp_path : p.IsPath := htail_path.takeUntil h1_tail
      have hq_path : q.IsPath := htail_path.dropUntil h1_tail
      have hp_no0 : (0 : Fin 17) ∉ p.support := by
        intro h0p
        have hnd := htail_path.support_nodup
        have hsupp_pq : c0.tail.support = p.support ++ q.support.tail := by
          rw [← hpq, Walk.support_append]
        have h0q : (0 : Fin 17) ∈ q.support.tail := by
          have hq_nn : ¬ q.Nil := Walk.not_nil_iff_lt_length.mpr (by
            by_contra hlen
            have hq0 : q.length = 0 := by omega
            exact absurd (Walk.eq_of_length_eq_zero hq0) (by decide))
          exact q.end_mem_tail_support hq_nn
        rw [hsupp_pq, List.nodup_append'] at hnd
        exact hnd.2.2 h0p h0q
      have hp_block : ∃ k₁ : ℕ, ∀ z ∈ p.support, 2 ≤ z.val → (z.val - 2) / 4 = k₁ := by
        by_cases hlen : p.length = 0
        · refine ⟨0, fun z hz hz2 ↦ ?_⟩
          have hnil : p.Nil := Walk.length_eq_zero_iff.mp hlen
          have hsupp0 : p.support = [c0.snd] := Walk.nil_iff_support_eq.mp hnil
          have hc0_eq : c0.snd = 1 := Walk.eq_of_length_eq_zero hlen
          rw [hsupp0, hc0_eq, List.mem_singleton] at hz
          subst hz
          omega
        · have hp_nn : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
          let p' := p.dropLast
          have hp'_supp : ∀ z ∈ p'.support, 2 ≤ z.val := fun z hz ↦ by
            have hz_p : z ∈ p.support := by
              rw [← p.support_dropLast_concat hp_nn]
              exact List.mem_append_left _ hz
            have hz0 : z.val ≠ 0 := Fin.val_ne_of_ne (fun h : z = 0 ↦ hp_no0 (h ▸ hz_p))
            have hz1 : z.val ≠ 1 := Fin.val_ne_of_ne (fun h : z = 1 ↦ by
              have hnd := hp_path.support_nodup
              rw [← p.support_dropLast_concat hp_nn, List.nodup_append'] at hnd
              exact hnd.2.2 hz (by simp [h]))
            omega
          refine ⟨(c0.snd.val - 2) / 4, fun z hz hz2 ↦ ?_⟩
          have hsupp : p.support = p'.support ++ [1] := (p.support_dropLast_concat hp_nn).symm
          rw [hsupp, List.mem_append, List.mem_singleton] at hz
          rcases hz with hz' | rfl
          · exact fourCliquesOverK2_walk_block_eq p' hp'_supp z hz'
          · omega
      have hq_block : ∃ k₂ : ℕ, ∀ z ∈ q.support, 2 ≤ z.val → (z.val - 2) / 4 = k₂ := by
        have hq_nn : ¬ q.Nil := Walk.not_nil_iff_lt_length.mpr (by
          by_contra hlen
          have hq0 : q.length = 0 := by omega
          exact absurd (Walk.eq_of_length_eq_zero hq0) (by decide))
        by_cases hlen1 : q.length ≤ 1
        · refine ⟨0, fun z hz hz2 ↦ ?_⟩
          have hqt_len : q.tail.length = 0 := by rw [Walk.length_tail]; omega
          have hqt_nil : q.tail.Nil := Walk.length_eq_zero_iff.mp hqt_len
          have hq_snd : q.snd = 0 := Walk.eq_of_length_eq_zero hqt_len
          have h10 : q.support = [1, 0] := by
            rw [← q.cons_support_tail hq_nn, Walk.nil_iff_support_eq.mp hqt_nil, hq_snd]
          rw [h10, List.mem_cons, List.mem_singleton] at hz
          rcases hz with rfl | rfl <;> omega
        · have hqt_nn : ¬ q.tail.Nil := by
            rw [Walk.not_nil_iff_lt_length, Walk.length_tail]; omega
          let q' := q.tail.dropLast
          have hq'_supp : ∀ z ∈ q'.support, 2 ≤ z.val := fun z hz ↦ by
            have hz_qt : z ∈ q.tail.support := by
              rw [← q.tail.support_dropLast_concat hqt_nn]
              exact List.mem_append_left _ hz
            have hz1 : z.val ≠ 1 := Fin.val_ne_of_ne (fun h : z = 1 ↦ by
              have hnd := hq_path.support_nodup
              rw [← q.cons_support_tail hq_nn, List.nodup_cons] at hnd
              exact hnd.1 (h ▸ hz_qt))
            have hz0 : z.val ≠ 0 := Fin.val_ne_of_ne (fun h : z = 0 ↦ by
              have hnd := hq_path.tail.support_nodup
              rw [← q.tail.support_dropLast_concat hqt_nn, List.nodup_append'] at hnd
              exact hnd.2.2 hz (by simp [h]))
            omega
          refine ⟨(q.snd.val - 2) / 4, fun z hz hz2 ↦ ?_⟩
          have hsupp : q.support = 1 :: (q'.support ++ [0]) := by
            rw [← q.cons_support_tail hq_nn, ← q.tail.support_dropLast_concat hqt_nn]
          rw [hsupp, List.mem_cons, List.mem_append, List.mem_singleton] at hz
          rcases hz with rfl | hz' | rfl
          · omega
          · exact fourCliquesOverK2_walk_block_eq q' hq'_supp z hz'
          · omega
      obtain ⟨k₁, hk₁⟩ := hp_block
      obtain ⟨k₂, hk₂⟩ := hq_block
      refine ⟨k₁, k₂, fun z hz hz2 ↦ ?_⟩
      have hzc0 : z ∈ c0.support := (c.mem_support_rotate_iff 0 h0).mpr hz
      have hsupp : c0.support = 0 :: c0.tail.support :=
        (c0.cons_support_tail hc0.not_nil).symm
      rw [hsupp, List.mem_cons] at hzc0
      rcases hzc0 with rfl | hz_tail
      · omega
      · rw [← hpq, Walk.support_append, List.mem_append] at hz_tail
        rcases hz_tail with hzp | hzq
        · exact .inl (hk₁ z hzp hz2)
        · exact .inr (hk₂ z (List.mem_of_mem_tail hzq) hz2)
    · have hconn2 := hc.isVertexConnected_two_toSubgraph
      have hs_lt : ({x : c.toSubgraph.verts | x.1 = 0} : Set c.toSubgraph.verts).encard < 2 := by
        have hsub : ({x : c.toSubgraph.verts | x.1 = 0} : Set c.toSubgraph.verts).Subsingleton :=
          fun _ hx _ hy ↦ Subtype.ext (hx.trans hy.symm)
        exact (Set.encard_le_one_iff_subsingleton.mpr hsub).trans_lt (by norm_num)
      have hpre := (isVertexConnected_iff.mp hconn2).2 hs_lt
      by_cases hne : ∃ a ∈ c.support, 2 ≤ a.val
      · obtain ⟨a, ha_mem, ha2⟩ := hne
        refine ⟨(a.val - 2) / 4, (a.val - 2) / 4, fun z hz hz2 ↦ .inl ?_⟩
        have hza : z ≠ 0 := by intro h; subst h; omega
        have ha0 : a ≠ 0 := by intro h; subst h; omega
        obtain ⟨p⟩ := hpre ⟨⟨z, c.mem_verts_toSubgraph.mpr hz⟩, by simp [hza]⟩
          ⟨⟨a, c.mem_verts_toSubgraph.mpr ha_mem⟩, by simp [ha0]⟩
        let q : fourCliquesOverK2.Walk z a :=
          (p.map (Embedding.induce _).toHom).map c.toSubgraph.hom
        have hq2 : ∀ w ∈ q.support, 2 ≤ w.val := fun w hw ↦ by
          change w ∈ ((p.map (Embedding.induce _).toHom).map c.toSubgraph.hom).support at hw
          rw [Walk.support_map, Walk.support_map, List.mem_map] at hw
          obtain ⟨y, hy, rfl⟩ := hw
          rw [List.mem_map] at hy
          obtain ⟨x, _, rfl⟩ := hy
          have hw_c : x.1.1 ∈ c.support := c.mem_verts_toSubgraph.mp x.1.2
          have hw0 : x.1.1.val ≠ 0 := Fin.val_ne_of_ne x.2
          have hw1 : x.1.1.val ≠ 1 := Fin.val_ne_of_ne (fun h1' : x.1.1 = 1 ↦ h1 (h1' ▸ hw_c))
          change 2 ≤ x.1.1.val
          omega
        exact (fourCliquesOverK2_walk_block_eq q hq2 a q.end_mem_support).symm
      · push Not at hne
        exact ⟨0, 0, fun z hz hz2 ↦ absurd (hne z hz) (by omega)⟩
  · have hconn2 := hc.isVertexConnected_two_toSubgraph
    have hs_lt : ({x : c.toSubgraph.verts | x.1 = 1} : Set c.toSubgraph.verts).encard < 2 := by
      have hsub : ({x : c.toSubgraph.verts | x.1 = 1} : Set c.toSubgraph.verts).Subsingleton :=
        fun _ hx _ hy ↦ Subtype.ext (hx.trans hy.symm)
      exact (Set.encard_le_one_iff_subsingleton.mpr hsub).trans_lt (by norm_num)
    have hpre := (isVertexConnected_iff.mp hconn2).2 hs_lt
    by_cases hne : ∃ a ∈ c.support, 2 ≤ a.val
    · obtain ⟨a, ha_mem, ha2⟩ := hne
      refine ⟨(a.val - 2) / 4, (a.val - 2) / 4, fun z hz hz2 ↦ .inl ?_⟩
      have hz1 : z ≠ 1 := by intro h; subst h; omega
      have ha1 : a ≠ 1 := by intro h; subst h; omega
      obtain ⟨p⟩ := hpre ⟨⟨z, c.mem_verts_toSubgraph.mpr hz⟩, by simp [hz1]⟩
        ⟨⟨a, c.mem_verts_toSubgraph.mpr ha_mem⟩, by simp [ha1]⟩
      let q : fourCliquesOverK2.Walk z a :=
        (p.map (Embedding.induce _).toHom).map c.toSubgraph.hom
      have hq2 : ∀ w ∈ q.support, 2 ≤ w.val := fun w hw ↦ by
        change w ∈ ((p.map (Embedding.induce _).toHom).map c.toSubgraph.hom).support at hw
        rw [Walk.support_map, Walk.support_map, List.mem_map] at hw
        obtain ⟨y, hy, rfl⟩ := hw
        rw [List.mem_map] at hy
        obtain ⟨x, _, rfl⟩ := hy
        have hw_c : x.1.1 ∈ c.support := c.mem_verts_toSubgraph.mp x.1.2
        have hw1 : x.1.1.val ≠ 1 := Fin.val_ne_of_ne x.2
        have hw0 : x.1.1.val ≠ 0 := Fin.val_ne_of_ne (fun h0' : x.1.1 = 0 ↦ h0 (h0' ▸ hw_c))
        change 2 ≤ x.1.1.val
        omega
      exact (fourCliquesOverK2_walk_block_eq q hq2 a q.end_mem_support).symm
    · push Not at hne
      exact ⟨0, 0, fun z hz hz2 ↦ absurd (hne z hz) (by omega)⟩

private lemma fourCliquesOverK2_longest_properties
    {C : fourCliquesOverK2.ExtCycle} (hC : C.IsLongest) :
    C.order ≤ 10 ∧ 4 ≤ (fourCliquesOverK2.induce C.vertsᶜ).extCircumference := by
  have h10_ex : fourCliquesOverK2.HasExtCycleOfLength 10 := by
    rw [fourCliquesOverK2.hasExtCycleOfLength_iff]
    let cyc10 : fourCliquesOverK2.Walk 0 0 :=
      Walk.cons (v := (2 : Fin 17)) (by decide)
        (Walk.cons (v := (3 : Fin 17)) (by decide)
          (Walk.cons (v := (4 : Fin 17)) (by decide)
            (Walk.cons (v := (5 : Fin 17)) (by decide)
              (Walk.cons (v := (1 : Fin 17)) (by decide)
                (Walk.cons (v := (6 : Fin 17)) (by decide)
                  (Walk.cons (v := (7 : Fin 17)) (by decide)
                    (Walk.cons (v := (8 : Fin 17)) (by decide)
                      (Walk.cons (v := (9 : Fin 17)) (by decide)
                        (Walk.cons (v := (0 : Fin 17)) (by decide) .nil)))))))))
    have hcyc10 : cyc10.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      exact ⟨by simp [Walk.isPath_def], by decide⟩
    exact ⟨.cycle cyc10 hcyc10, by rw [ExtCycle.order_cycle]; rfl⟩
  have h10_le : 10 ≤ C.order := (C.isLongest_iff.mp hC) ▸ h10_ex.le_extCircumference
  cases C with
  | vertex _ => simp at h10_le
  | edge _ => simp at h10_le
  | cycle c hc =>
    obtain ⟨k₁, k₂, hk⟩ := fourCliquesOverK2_cycle_two_blocks hc
    have hblk_card : ∀ b : ℕ, (Finset.univ.filter fun z : Fin 17 ↦
        2 ≤ z.val ∧ (z.val - 2) / 4 = b).card ≤ 4 := fun b ↦ by
      by_cases hb : b < 4
      · interval_cases b <;> decide
      · have hemp : (Finset.univ.filter fun z : Fin 17 ↦
            2 ≤ z.val ∧ (z.val - 2) / 4 = b) = ∅ := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro hz2 hzb
          have hz_lt := z.isLt
          omega
        rw [hemp]; simp
    let U : Finset (Fin 17) := ({0, 1} : Finset (Fin 17)) ∪
      (Finset.univ.filter fun z : Fin 17 ↦ 2 ≤ z.val ∧ (z.val - 2) / 4 = k₁) ∪
      (Finset.univ.filter fun z : Fin 17 ↦ 2 ≤ z.val ∧ (z.val - 2) / 4 = k₂)
    have hsub_verts : (ExtCycle.cycle c hc).verts ⊆ (U : Set (Fin 17)) := by
      intro z hz
      rw [ExtCycle.verts_cycle, c.mem_verts_toSubgraph] at hz
      simp only [U, Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hz2 : 2 ≤ z.val
      · rcases hk z hz hz2 with h1 | h2
        · exact .inl (.inr ⟨hz2, h1⟩)
        · exact .inr ⟨hz2, h2⟩
      · have hz_lt : z.val < 2 := by omega
        have h01 : z = 0 ∨ z = 1 := by
          by_cases hz0 : z.val = 0
          · exact .inl (Fin.ext hz0)
          · exact .inr (Fin.ext (by omega))
        exact .inl (.inl h01)
    have hord_le : (ExtCycle.cycle c hc).order ≤ 10 := by
      rw [(ExtCycle.cycle c hc).order_eq_ncard_verts]
      have hcard_u : U.card ≤ 10 := by
        dsimp only [U]
        have hc1 := hblk_card k₁
        have hc2 := hblk_card k₂
        have hc01 : ({0, 1} : Finset (Fin 17)).card = 2 := by decide
        have hu1 := Finset.card_union_le
          (({0, 1} : Finset (Fin 17)) ∪
            (Finset.univ.filter fun z : Fin 17 ↦ 2 ≤ z.val ∧ (z.val - 2) / 4 = k₁))
          (Finset.univ.filter fun z : Fin 17 ↦ 2 ≤ z.val ∧ (z.val - 2) / 4 = k₂)
        have hu2 := Finset.card_union_le ({0, 1} : Finset (Fin 17))
          (Finset.univ.filter fun z : Fin 17 ↦ 2 ≤ z.val ∧ (z.val - 2) / 4 = k₁)
        omega
      refine (Set.ncard_le_ncard hsub_verts).trans ?_
      rwa [Set.ncard_coe_finset]
    have hex_blk : ∃ m : ℕ, m ∈ ({0, 1, 2} : Finset ℕ) ∧ m ≠ k₁ ∧ m ≠ k₂ := by
      by_contra! hnone
      have hsub : ({0, 1, 2} : Finset ℕ) ⊆ {k₁, k₂} := fun m hm ↦ by
        rcases eq_or_ne m k₁ with rfl | hne1
        · simp
        · simp [hnone m hm hne1]
      have hcard := Finset.card_le_card hsub
      have hcard1 : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
      have hcard2 : ({k₁, k₂} : Finset ℕ).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨m, hm, hm1, hm2⟩ := hex_blk
    have hm_lt : m < 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> omega
    let v0 : Fin 17 := ⟨4 * m + 2, by omega⟩
    let v1 : Fin 17 := ⟨4 * m + 3, by omega⟩
    let v2 : Fin 17 := ⟨4 * m + 4, by omega⟩
    let v3 : Fin 17 := ⟨4 * m + 5, by omega⟩
    have hnot : ∀ (j : ℕ) (hj : j < 4),
        (⟨4 * m + 2 + j, by omega⟩ : Fin 17) ∈ (ExtCycle.cycle c hc).vertsᶜ := by
      intro j hj hmem
      rw [ExtCycle.verts_cycle, c.mem_verts_toSubgraph] at hmem
      have hblk_eq : ((⟨4 * m + 2 + j, by omega⟩ : Fin 17).val - 2) / 4 = m := by
        dsimp; omega
      rcases hk ⟨4 * m + 2 + j, by omega⟩ hmem (by dsimp; omega) with h1 | h2 <;> omega
    have hv0 : v0 ∈ (ExtCycle.cycle c hc).vertsᶜ := hnot 0 (by omega)
    have hv1 : v1 ∈ (ExtCycle.cycle c hc).vertsᶜ := hnot 1 (by omega)
    have hv2 : v2 ∈ (ExtCycle.cycle c hc).vertsᶜ := hnot 2 (by omega)
    have hv3 : v3 ∈ (ExtCycle.cycle c hc).vertsᶜ := hnot 3 (by omega)
    have hne01 : v0 ≠ v1 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [v0, v1] at hv; omega
    have hne02 : v0 ≠ v2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [v0, v2] at hv; omega
    have hne03 : v0 ≠ v3 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [v0, v3] at hv; omega
    have hne12 : v1 ≠ v2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [v1, v2] at hv; omega
    have hne13 : v1 ≠ v3 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [v1, v3] at hv; omega
    have hne23 : v2 ≠ v3 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [v2, v3] at hv; omega
    have hadj01 : fourCliquesOverK2.Adj v0 v1 := ⟨hne01, .inr (.inr (by dsimp [v0, v1]; omega))⟩
    have hadj12 : fourCliquesOverK2.Adj v1 v2 := ⟨hne12, .inr (.inr (by dsimp [v1, v2]; omega))⟩
    have hadj23 : fourCliquesOverK2.Adj v2 v3 := ⟨hne23, .inr (.inr (by dsimp [v2, v3]; omega))⟩
    have hadj30 : fourCliquesOverK2.Adj v3 v0 :=
      ⟨hne03.symm, .inr (.inr (by dsimp [v3, v0]; omega))⟩
    let e01 : (fourCliquesOverK2.induce (ExtCycle.cycle c hc).vertsᶜ).Adj ⟨v0, hv0⟩ ⟨v1, hv1⟩ :=
      induce_adj.mpr hadj01
    let e12 : (fourCliquesOverK2.induce (ExtCycle.cycle c hc).vertsᶜ).Adj ⟨v1, hv1⟩ ⟨v2, hv2⟩ :=
      induce_adj.mpr hadj12
    let e23 : (fourCliquesOverK2.induce (ExtCycle.cycle c hc).vertsᶜ).Adj ⟨v2, hv2⟩ ⟨v3, hv3⟩ :=
      induce_adj.mpr hadj23
    let e30 : (fourCliquesOverK2.induce (ExtCycle.cycle c hc).vertsᶜ).Adj ⟨v3, hv3⟩ ⟨v0, hv0⟩ :=
      induce_adj.mpr hadj30
    let c4 : (fourCliquesOverK2.induce (ExtCycle.cycle c hc).vertsᶜ).Walk ⟨v0, hv0⟩ ⟨v0, hv0⟩ :=
      Walk.cons e01 (Walk.cons e12 (Walk.cons e23 (Walk.cons e30 .nil)))
    have hc4 : c4.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨?_, ?_⟩
      · simp [Walk.isPath_def]
        tauto
      · simp
        tauto
    refine ⟨hord_le, HasExtCycleOfLength.le_extCircumference
      (((fourCliquesOverK2.induce (ExtCycle.cycle c hc).vertsᶜ).hasExtCycleOfLength_iff 4).mpr
        ⟨.cycle c4 hc4, by rw [ExtCycle.order_cycle]; rfl⟩)⟩

/-- **Genuine counterexample to Conjecture 8 (even with `1 ≤ λ ≤ δ` and finite `σ_λ`)**:
`fourCliquesOverK2` on `Fin 17` at $\lambda = 4$ satisfies $1 \le \lambda \le \delta = 4$,
$\kappa \ge 2 = \min\{4, 4 - 4 + 2\}$, finite $\sigma_4 = 19$, and for every longest extended
cycle $C$, $\overline{c} \ge 4 \ge \lambda - 1 \ge \min\{\lambda - 1, \delta - \lambda + 1\}$,
yet $C.\text{order} \le 10 < 19 - 4(4 - 2) = 11$. -/
theorem refutation_conjecture8_even_guarded :
    ∃ (G : SimpleGraph (Fin 17)) (_ : DecidableRel G.Adj) (C : G.ExtCycle),
      1 ≤ (4 : ℕ) ∧
      4 ≤ G.minDegree ∧
      G.IsVertexConnected ((min 4 (G.minDegree - 4 + 2) : ℕ) : ℕ∞) ∧
      C.IsLongest ∧
      4 - 1 ≤ (G.induce C.vertsᶜ).extCircumference ∧
      min (4 - 1) (G.minDegree - 4 + 1) ≤ (G.induce C.vertsᶜ).extCircumference ∧
      G.indepDegreeSum 4 = (19 : ℕ∞) ∧
      ¬ (∃ s : ℕ, G.indepDegreeSum 4 = (s : ℕ∞) ∧
          (s : ℤ) - (4 : ℤ) * ((4 : ℤ) - 2) ≤ (C.order : ℤ)) := by
  obtain ⟨C, hC⟩ := fourCliquesOverK2.exists_extCycle_isLongest
  obtain ⟨hord, hcbar⟩ := fourCliquesOverK2_longest_properties hC
  refine ⟨fourCliquesOverK2, inferInstance, C, by omega, ?_, ?_, hC, by omega, ?_,
    fourCliquesOverK2_indepDegreeSum_four, ?_⟩
  · rw [fourCliquesOverK2_minDegree]
  · rw [fourCliquesOverK2_minDegree]
    exact fourCliquesOverK2_isVertexConnected_two
  · rw [fourCliquesOverK2_minDegree]
    omega
  · rintro ⟨s, hs, hle⟩
    rw [fourCliquesOverK2_indepDegreeSum_four] at hs
    have hs19 : s = 19 := ENat.natCast_inj.mp hs.symm
    subst hs19
    omega

/-- Verbatim **Conjecture 8** is false. -/
theorem not_verbatimConjecture8 : ¬ VerbatimConjecture8 := by
  intro hConj
  obtain ⟨G, _, C, h1, _, hconn, hC, _, hcbar, _, hnot⟩ := refutation_conjecture8_even_guarded
  exact hnot ((verbatimConjecture8_iff.mp hConj) G h1 hconn C hC hcbar)

/-- **Genuine counterexample to Conjecture 10 (even with `1 ≤ λ ≤ δ` and finite `σ_λ`)**:
since $\overline{c} \le \overline{p}$, `fourCliquesOverK2` at $\lambda = 4$ also satisfies
$\overline{p} \ge 4 \ge \lambda - 1 \ge \min\{\lambda - 1, \delta - \lambda + 1\}$ while
$C.\text{order} \le 10 < \sigma_4 - 4(4 - 2) = 11$. -/
theorem refutation_conjecture10_even_guarded :
    ∃ (G : SimpleGraph (Fin 17)) (_ : DecidableRel G.Adj) (C : G.ExtCycle),
      1 ≤ (4 : ℕ) ∧
      4 ≤ G.minDegree ∧
      G.IsVertexConnected ((min 4 (G.minDegree - 4 + 2) : ℕ) : ℕ∞) ∧
      C.IsLongest ∧
      4 - 1 ≤ (G.induce C.vertsᶜ).longestPathOrder ∧
      min (4 - 1) (G.minDegree - 4 + 1) ≤ (G.induce C.vertsᶜ).longestPathOrder ∧
      G.indepDegreeSum 4 = (19 : ℕ∞) ∧
      ¬ (∃ s : ℕ, G.indepDegreeSum 4 = (s : ℕ∞) ∧
          (s : ℤ) - (4 : ℤ) * ((4 : ℤ) - 2) ≤ (C.order : ℤ)) := by
  obtain ⟨G, inst, C, h1, hδ, hconn, hC, hc1, hc2, hσ, hnot⟩ := refutation_conjecture8_even_guarded
  have hcp := (G.induce C.vertsᶜ).extCircumference_le_longestPathOrder
  exact ⟨G, inst, C, h1, hδ, hconn, hC, hc1.trans hcp, hc2.trans hcp, hσ, hnot⟩

/-- Verbatim **Conjecture 10** is false. -/
theorem not_verbatimConjecture10 : ¬ VerbatimConjecture10 := by
  intro hConj
  obtain ⟨G, _, C, h1, _, hconn, hC, _, hpbar, _, hnot⟩ := refutation_conjecture10_even_guarded
  exact hnot ((verbatimConjecture10_iff.mp hConj) G h1 hconn C hC hpbar)

/-- **Boundary (`λ > δ`) refutation of integer-interpreted Conjectures 7 and 9 on $K_2$**: on
`completeGraph (Fin 2)` ($n = 2$, $\delta = 1$, $\kappa = 1$) at $\lambda = 2 > \delta = 1$,
$\sigma_3 = \top \ge 2 + 2 \cdot 1$, yet $\delta - \lambda = -1$ in $\mathbb{Z}$ whereas
$\overline{c} = \overline{p} = 0$. -/
theorem boundary_refutation_lambda_gt_delta_7_and_9 :
    let G := completeGraph (Fin 2)
    1 ≤ (2 : ℕ) ∧
      G.minDegree < 2 ∧
      G.IsVertexConnected 1 ∧
      ((2 + 2 * (2 - 1) : ℕ) : ℕ∞) ≤ G.indepDegreeSum (2 + 1) ∧
      ∃ C : G.ExtCycle, C.IsLongest ∧
        ¬ (((G.induce C.vertsᶜ).extCircumference : ℤ) ≤
            min ((2 : ℤ) - 1) ((G.minDegree : ℤ) - 2)) := by
  intro G
  have hδ : G.minDegree = 1 := by
    have hle : 1 ≤ G.minDegree := by decide
    have hdeg0 : G.degree 0 = 1 := by decide
    exact le_antisymm (hdeg0 ▸ G.minDegree_le_degree 0) hle
  have hconn : G.IsVertexConnected 1 := by
    rw [isVertexConnected_top_iff, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_num
  have hσ : G.indepDegreeSum 3 = ⊤ := by
    apply G.indepDegreeSum_eq_top_of_indepNum_lt
    have halp : G.indepNum ≤ 2 := by
      obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
      have hcard := S.card_le_univ
      rw [Fintype.card_fin, hS.card_eq] at hcard
      exact hcard
    omega
  obtain ⟨C, hC⟩ := G.exists_extCycle_isLongest
  refine ⟨by omega, by omega, hconn, by rw [hσ]; exact le_top, C, hC, ?_⟩
  rw [hδ]
  omega

/-- **Boundary (`λ > δ`) refutation of integer-interpreted Conjectures 8 and 10 on $K_3$**: on
`completeGraph (Fin 3)` ($n = 3$, $\delta = 2$, $\kappa = 2$) at $\lambda = 3 > \delta = 2$,
$G$ is $\min\{3, 2 - 3 + 2\} = 1$-connected and $\overline{p} = \overline{c} = 0 \ge
\min\{2, 0\} = 0$ in $\mathbb{Z}$, yet $\sigma_3 = \top$ is infinite. -/
theorem boundary_refutation_lambda_gt_delta_8_and_10 :
    let G := completeGraph (Fin 3)
    1 ≤ (3 : ℕ) ∧
      G.minDegree < 3 ∧
      G.IsVertexConnected 1 ∧
      ∃ C : G.ExtCycle, C.IsLongest ∧
        min ((3 : ℤ) - 1) ((G.minDegree : ℤ) - 3 + 1) ≤
          ((G.induce C.vertsᶜ).extCircumference : ℤ) ∧
        min ((3 : ℤ) - 1) ((G.minDegree : ℤ) - 3 + 1) ≤
          ((G.induce C.vertsᶜ).longestPathOrder : ℤ) ∧
        ¬ ∃ s : ℕ, G.indepDegreeSum 3 = (s : ℕ∞) ∧
          (s : ℤ) - (3 : ℤ) * ((3 : ℤ) - 2) ≤ (C.order : ℤ) := by
  intro G
  have hδ : G.minDegree = 2 := by
    have hle : 2 ≤ G.minDegree := by decide
    have hdeg0 : G.degree 0 = 2 := by decide
    exact le_antisymm (hdeg0 ▸ G.minDegree_le_degree 0) hle
  have hconn : G.IsVertexConnected 1 := by
    have h2 : G.IsVertexConnected 2 := by
      rw [isVertexConnected_top_iff, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      norm_num
    rw [isVertexConnected_iff] at h2 ⊢
    refine ⟨?_, fun {s} hs ↦ h2.2 (hs.trans (by norm_num))⟩
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_num
  have hσ : G.indepDegreeSum 3 = ⊤ := by
    apply G.indepDegreeSum_eq_top_of_indepNum_lt
    have hcard_le : ∀ S : Finset (Fin 3), G.IsIndepSet (S : Set (Fin 3)) → S.card ≤ 1 := by
      intro S hS
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      by_contra hab
      exact hS ha hb hab hab
    obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
    have h1 := hcard_le S hS.isIndepSet
    rw [hS.card_eq] at h1
    omega
  obtain ⟨C, hC⟩ := G.exists_extCycle_isLongest
  refine ⟨by omega, by omega, hconn, C, hC, ?_, ?_, ?_⟩
  · rw [hδ]; omega
  · rw [hδ]; omega
  · rintro ⟨s, hs, _⟩
    rw [hσ] at hs
    exact ENat.top_ne_natCast s hs

end Counterexamples

/-! ### 4. Sharp Dual-Index Repairs of Conjectures 7–10 -/

section RepairedConjectures7To10

/-- **Repaired Conjecture 7**: $(\sigma, \overline{c})$-version with $1 \le \lambda \le \delta$
and the dualized effective connectivity parameter $\mu = \min\{\lambda, \delta - \lambda + 1\}$ in
$\sigma_{\mu + 1} \ge n + \mu(\mu - 1)$ (specializing in the minimum-degree case to
$\delta \ge \frac{n + 2}{\mu + 1} + \mu - 2 \iff
\delta \ge \frac{n + 2}{\lambda + 1} + \lambda - 2$, recovering Theorem 7). -/
def RepairedConjecture7 : Prop :=
  ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
    1 ≤ lam → lam ≤ G.minDegree →
    G.IsVertexConnected ((min lam (G.minDegree - lam + 1) : ℕ) : ℕ∞) →
    ((n + min lam (G.minDegree - lam + 1) * (min lam (G.minDegree - lam + 1) - 1) : ℕ) : ℕ∞) ≤
      G.indepDegreeSum (min lam (G.minDegree - lam + 1) + 1) →
    ∀ C : G.ExtCycle, C.IsLongest →
      (G.induce C.vertsᶜ).extCircumference ≤ min (lam - 1) (G.minDegree - lam)

/-- Definitional expansion of `RepairedConjecture7`. -/
theorem repairedConjecture7_def :
    RepairedConjecture7 =
      (∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam → lam ≤ G.minDegree →
        G.IsVertexConnected ((min lam (G.minDegree - lam + 1) : ℕ) : ℕ∞) →
        ((n + min lam (G.minDegree - lam + 1) *
            (min lam (G.minDegree - lam + 1) - 1) : ℕ) : ℕ∞) ≤
          G.indepDegreeSum (min lam (G.minDegree - lam + 1) + 1) →
        ∀ C : G.ExtCycle, C.IsLongest →
          (G.induce C.vertsᶜ).extCircumference ≤ min (lam - 1) (G.minDegree - lam)) := by rfl

/-- Logical characterization of `RepairedConjecture7`. -/
@[simp]
theorem repairedConjecture7_iff :
    RepairedConjecture7 ↔
      ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam → lam ≤ G.minDegree →
        G.IsVertexConnected ((min lam (G.minDegree - lam + 1) : ℕ) : ℕ∞) →
        ((n + min lam (G.minDegree - lam + 1) *
            (min lam (G.minDegree - lam + 1) - 1) : ℕ) : ℕ∞) ≤
          G.indepDegreeSum (min lam (G.minDegree - lam + 1) + 1) →
        ∀ C : G.ExtCycle, C.IsLongest →
          (G.induce C.vertsᶜ).extCircumference ≤ min (lam - 1) (G.minDegree - lam) := by rfl

/-- **Repaired Conjecture 8**: reverse $(\sigma, \overline{c})$-version with
$1 \le \lambda \le \delta$ and the dualized parameter $\mu = \min\{\lambda, \delta - \lambda + 2\}$
in $\sigma_\mu - \mu(\mu - 2)$ (recovering Theorem 8 via
$\mu(\delta - \mu + 2) = \lambda(\delta - \lambda + 2)$). -/
def RepairedConjecture8 : Prop :=
  ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
    1 ≤ lam → lam ≤ G.minDegree →
    G.IsVertexConnected ((min lam (G.minDegree - lam + 2) : ℕ) : ℕ∞) →
    ∀ C : G.ExtCycle, C.IsLongest →
    min (lam - 1) (G.minDegree - lam + 1) ≤ (G.induce C.vertsᶜ).extCircumference →
    ∃ s : ℕ, G.indepDegreeSum (min lam (G.minDegree - lam + 2)) = (s : ℕ∞) ∧
      (s : ℤ) - (min lam (G.minDegree - lam + 2) : ℤ) *
        ((min lam (G.minDegree - lam + 2) : ℤ) - 2) ≤ (C.order : ℤ)

/-- Definitional expansion of `RepairedConjecture8`. -/
theorem repairedConjecture8_def :
    RepairedConjecture8 =
      (∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam → lam ≤ G.minDegree →
        G.IsVertexConnected ((min lam (G.minDegree - lam + 2) : ℕ) : ℕ∞) →
        ∀ C : G.ExtCycle, C.IsLongest →
        min (lam - 1) (G.minDegree - lam + 1) ≤ (G.induce C.vertsᶜ).extCircumference →
        ∃ s : ℕ, G.indepDegreeSum (min lam (G.minDegree - lam + 2)) = (s : ℕ∞) ∧
          (s : ℤ) - (min lam (G.minDegree - lam + 2) : ℤ) *
            ((min lam (G.minDegree - lam + 2) : ℤ) - 2) ≤ (C.order : ℤ)) := by rfl

/-- Logical characterization of `RepairedConjecture8`. -/
@[simp]
theorem repairedConjecture8_iff :
    RepairedConjecture8 ↔
      ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam → lam ≤ G.minDegree →
        G.IsVertexConnected ((min lam (G.minDegree - lam + 2) : ℕ) : ℕ∞) →
        ∀ C : G.ExtCycle, C.IsLongest →
        min (lam - 1) (G.minDegree - lam + 1) ≤ (G.induce C.vertsᶜ).extCircumference →
        ∃ s : ℕ, G.indepDegreeSum (min lam (G.minDegree - lam + 2)) = (s : ℕ∞) ∧
          (s : ℤ) - (min lam (G.minDegree - lam + 2) : ℤ) *
            ((min lam (G.minDegree - lam + 2) : ℤ) - 2) ≤ (C.order : ℤ) := by rfl

/-- **Repaired Conjecture 9**: $(\sigma, \overline{p})$-version with $1 \le \lambda \le \delta$
and $\mu = \min\{\lambda, \delta - \lambda + 1\}$. -/
def RepairedConjecture9 : Prop :=
  ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
    1 ≤ lam → lam ≤ G.minDegree →
    G.IsVertexConnected ((min lam (G.minDegree - lam + 1) : ℕ) : ℕ∞) →
    ((n + min lam (G.minDegree - lam + 1) * (min lam (G.minDegree - lam + 1) - 1) : ℕ) : ℕ∞) ≤
      G.indepDegreeSum (min lam (G.minDegree - lam + 1) + 1) →
    ∀ C : G.ExtCycle, C.IsLongest →
      (G.induce C.vertsᶜ).longestPathOrder ≤ min (lam - 1) (G.minDegree - lam)

/-- Definitional expansion of `RepairedConjecture9`. -/
theorem repairedConjecture9_def :
    RepairedConjecture9 =
      (∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam → lam ≤ G.minDegree →
        G.IsVertexConnected ((min lam (G.minDegree - lam + 1) : ℕ) : ℕ∞) →
        ((n + min lam (G.minDegree - lam + 1) *
            (min lam (G.minDegree - lam + 1) - 1) : ℕ) : ℕ∞) ≤
          G.indepDegreeSum (min lam (G.minDegree - lam + 1) + 1) →
        ∀ C : G.ExtCycle, C.IsLongest →
          (G.induce C.vertsᶜ).longestPathOrder ≤ min (lam - 1) (G.minDegree - lam)) := by rfl

/-- Logical characterization of `RepairedConjecture9`. -/
@[simp]
theorem repairedConjecture9_iff :
    RepairedConjecture9 ↔
      ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam → lam ≤ G.minDegree →
        G.IsVertexConnected ((min lam (G.minDegree - lam + 1) : ℕ) : ℕ∞) →
        ((n + min lam (G.minDegree - lam + 1) *
            (min lam (G.minDegree - lam + 1) - 1) : ℕ) : ℕ∞) ≤
          G.indepDegreeSum (min lam (G.minDegree - lam + 1) + 1) →
        ∀ C : G.ExtCycle, C.IsLongest →
          (G.induce C.vertsᶜ).longestPathOrder ≤ min (lam - 1) (G.minDegree - lam) := by rfl

/-- **Repaired Conjecture 10**: reverse $(\sigma, \overline{p})$-version with
$1 \le \lambda \le \delta$ and $\mu = \min\{\lambda, \delta - \lambda + 2\}$. -/
def RepairedConjecture10 : Prop :=
  ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
    1 ≤ lam → lam ≤ G.minDegree →
    G.IsVertexConnected ((min lam (G.minDegree - lam + 2) : ℕ) : ℕ∞) →
    ∀ C : G.ExtCycle, C.IsLongest →
    min (lam - 1) (G.minDegree - lam + 1) ≤ (G.induce C.vertsᶜ).longestPathOrder →
    ∃ s : ℕ, G.indepDegreeSum (min lam (G.minDegree - lam + 2)) = (s : ℕ∞) ∧
      (s : ℤ) - (min lam (G.minDegree - lam + 2) : ℤ) *
        ((min lam (G.minDegree - lam + 2) : ℤ) - 2) ≤ (C.order : ℤ)

/-- Definitional expansion of `RepairedConjecture10`. -/
theorem repairedConjecture10_def :
    RepairedConjecture10 =
      (∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam → lam ≤ G.minDegree →
        G.IsVertexConnected ((min lam (G.minDegree - lam + 2) : ℕ) : ℕ∞) →
        ∀ C : G.ExtCycle, C.IsLongest →
        min (lam - 1) (G.minDegree - lam + 1) ≤ (G.induce C.vertsᶜ).longestPathOrder →
        ∃ s : ℕ, G.indepDegreeSum (min lam (G.minDegree - lam + 2)) = (s : ℕ∞) ∧
          (s : ℤ) - (min lam (G.minDegree - lam + 2) : ℤ) *
            ((min lam (G.minDegree - lam + 2) : ℤ) - 2) ≤ (C.order : ℤ)) := by rfl

/-- Logical characterization of `RepairedConjecture10`. -/
@[simp]
theorem repairedConjecture10_iff :
    RepairedConjecture10 ↔
      ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {lam : ℕ},
        1 ≤ lam → lam ≤ G.minDegree →
        G.IsVertexConnected ((min lam (G.minDegree - lam + 2) : ℕ) : ℕ∞) →
        ∀ C : G.ExtCycle, C.IsLongest →
        min (lam - 1) (G.minDegree - lam + 1) ≤ (G.induce C.vertsᶜ).longestPathOrder →
        ∃ s : ℕ, G.indepDegreeSum (min lam (G.minDegree - lam + 2)) = (s : ℕ∞) ∧
          (s : ℤ) - (min lam (G.minDegree - lam + 2) : ℤ) *
            ((min lam (G.minDegree - lam + 2) : ℤ) - 2) ≤ (C.order : ℤ) := by rfl

/-- **Conjecture 5 implies Repaired Conjecture 7** (under standard Lean axioms): applying
Conjecture 5 at $\mu = \min\{\lambda, \delta - \lambda + 1\}$ yields
$\overline{c} \le \mu - 1 = \min\{\lambda - 1, \delta - \lambda\}$. -/
theorem repairedConjecture7_of_conjecture5 (h5 : Conjecture5) : RepairedConjecture7 := by
  rw [repairedConjecture7_iff]
  intro n G _ lam hlam1 hlamδ hconn hσ C hC
  set mu := min lam (G.minDegree - lam + 1)
  have hmu1 : 1 ≤ mu := by omega
  have hmuδ : mu ≤ G.minDegree := (Nat.min_le_left _ _).trans hlamδ
  have h5_mu := (bondySigmaCycleConjecture_iff.mp h5) G hmu1 hmuδ hconn hσ C hC
  have hmu_sub : mu - 1 = min (lam - 1) (G.minDegree - lam) := by omega
  rwa [hmu_sub] at h5_mu

/-- **Conjecture 6 implies Repaired Conjecture 8** (under standard Lean axioms): at $\lambda = 1$,
$\mu = 1$ holds unconditionally by Dirac's theorem (`indepDegreeSum_one_sub_le_order`); for
$\lambda \ge 2$, $\mu - 1 = \min\{\lambda - 1, \delta - \lambda + 1\}$, so Conjecture 6 at $\mu$
yields the exact conclusion. -/
theorem repairedConjecture8_of_conjecture6 (h6 : Conjecture6) : RepairedConjecture8 := by
  rw [repairedConjecture8_iff]
  intro n G _ lam hlam1 hlamδ hconn C hC hcbar
  rcases eq_or_lt_of_le hlam1 with rfl | hlam2
  · have hmu_eq : min 1 (G.minDegree - 1 + 2) = 1 := by omega
    have hmu_eqZ :
        min (1 : ℤ) ((G.minDegree : ℤ) - 1 + 2) = 1 := by omega
    rw [hmu_eq, Nat.cast_one, hmu_eqZ]
    obtain ⟨s, hs, hord⟩ := indepDegreeSum_one_sub_le_order hlamδ hC
    exact ⟨s, hs, by omega⟩
  · set mu := min lam (G.minDegree - lam + 2)
    have hmu1 : 1 ≤ mu := by omega
    have hmuδ : mu ≤ G.minDegree := (Nat.min_le_left _ _).trans hlamδ
    have hmu_sub : mu - 1 = min (lam - 1) (G.minDegree - lam + 1) := by omega
    have hmuZ :
        (mu : ℤ) = min (lam : ℤ) ((G.minDegree : ℤ) - (lam : ℤ) + 2) := by
      dsimp [mu]; omega
    obtain ⟨s, hs, hle⟩ :=
      (reverseBondySigmaCycleConjecture_iff.mp h6) G hmu1 hmuδ hconn C hC (hmu_sub ▸ hcbar)
    exact ⟨s, hs, hmuZ ▸ hle⟩

/-- **Conjecture 1 implies Repaired Conjecture 9** (under standard Lean axioms). -/
theorem repairedConjecture9_of_conjecture1 (h1 : Conjecture1) : RepairedConjecture9 := by
  rw [repairedConjecture9_iff]
  intro n G _ lam hlam1 hlamδ hconn hσ C hC
  set mu := min lam (G.minDegree - lam + 1)
  have hmu1 : 1 ≤ mu := by omega
  have hmuδ : mu ≤ G.minDegree := (Nat.min_le_left _ _).trans hlamδ
  have h1_mu := (bondySigmaPathConjecture_iff.mp h1) G hmu1 hmuδ hconn hσ C hC
  have hmu_sub : mu - 1 = min (lam - 1) (G.minDegree - lam) := by omega
  rwa [hmu_sub] at h1_mu

/-- **Conjecture 2 implies Repaired Conjecture 10** (under standard Lean axioms). -/
theorem repairedConjecture10_of_conjecture2 (h2 : Conjecture2) : RepairedConjecture10 := by
  rw [repairedConjecture10_iff]
  intro n G _ lam hlam1 hlamδ hconn C hC hpbar
  rcases eq_or_lt_of_le hlam1 with rfl | hlam2
  · have hmu_eq : min 1 (G.minDegree - 1 + 2) = 1 := by omega
    have hmu_eqZ :
        min (1 : ℤ) ((G.minDegree : ℤ) - 1 + 2) = 1 := by omega
    rw [hmu_eq, Nat.cast_one, hmu_eqZ]
    obtain ⟨s, hs, hord⟩ := indepDegreeSum_one_sub_le_order hlamδ hC
    exact ⟨s, hs, by omega⟩
  · set mu := min lam (G.minDegree - lam + 2)
    have hmu1 : 1 ≤ mu := by omega
    have hmuδ : mu ≤ G.minDegree := (Nat.min_le_left _ _).trans hlamδ
    have hmu_sub : mu - 1 = min (lam - 1) (G.minDegree - lam + 1) := by omega
    have hmuZ :
        (mu : ℤ) = min (lam : ℤ) ((G.minDegree : ℤ) - (lam : ℤ) + 2) := by
      dsimp [mu]; omega
    obtain ⟨s, hs, hle⟩ :=
      (reverseBondySigmaPathConjecture_iff.mp h2) G hmu1 hmuδ hconn C hC (hmu_sub ▸ hpbar)
    exact ⟨s, hs, hmuZ ▸ hle⟩

/-- Repaired Conjecture 9 implies Repaired Conjecture 7, and Repaired Conjecture 10 implies
Repaired Conjecture 8. -/
theorem repairedConjecture9_10_imply_7_8 :
    (RepairedConjecture9 → RepairedConjecture7) ∧
      (RepairedConjecture10 → RepairedConjecture8) := by
  refine ⟨fun h9 ↦ ?_, fun h10 ↦ ?_⟩
  · rw [repairedConjecture7_iff]
    intro n G _ lam hlam1 hlamδ hconn hσ C hC
    exact (G.induce C.vertsᶜ).extCircumference_le_longestPathOrder.trans
      ((repairedConjecture9_iff.mp h9) G hlam1 hlamδ hconn hσ C hC)
  · rw [repairedConjecture8_iff]
    intro n G _ lam hlam1 hlamδ hconn C hC hcbar
    exact (repairedConjecture10_iff.mp h10) G hlam1 hlamδ hconn C hC
      (hcbar.trans (G.induce C.vertsᶜ).extCircumference_le_longestPathOrder)

end RepairedConjectures7To10

end Papers.arxiv_2211_16446
