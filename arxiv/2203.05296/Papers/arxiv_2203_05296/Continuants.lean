module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Duverney, Iekata Shiokawa, "A new
   proof of a theorem of Tietze", arXiv:2203.05296, https://arxiv.org/abs/2203.05296. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.ContinuedFractions.Determinant
import Mathlib.Algebra.ContinuedFractions.Euler
import Mathlib.Algebra.ContinuedFractions.TerminatedStable
import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed

/-!
# Semi-Regular Continued Fractions, Continuants, and Denominator Divergence

Formalizes the foundational definitions, recurrence and determinant identities, negative continued
fraction convergence, Offer's denominator lower bounds, and divergence of continuant denominators
to infinity for infinite semi-regular continued fractions from Duverney and Shiokawa,
*A new proof of a theorem of Tietze* (`arXiv:2203.05296`).

## Main declarations

* `Papers.arxiv_2203_05296.ofSeq`: constructs an infinite `GenContFract ℝ` from head term `b₀`
  and `1`-indexed partial numerator/denominator sequences `a, b : ℕ → ℝ`.
* `Papers.arxiv_2203_05296.partNumSeq`, `Papers.arxiv_2203_05296.partDenSeq`: `0`-indexed
  sequence accessors `a_{n+1}` and `b_{n+1}` for partial numerators and denominators of
  `g : GenContFract ℝ`.
* `Papers.arxiv_2203_05296.IsTietze`: semi-regularity predicate requiring non-termination,
  `a_{n+1} ∈ {-1, 1}`, `1 ≤ b_{n+1}`, and `1 ≤ b_{n+1} + a_{n+2}` for all `n : ℕ`.
* `Papers.arxiv_2203_05296.nums_succ_eq`, `Papers.arxiv_2203_05296.dens_succ_eq`,
  `Papers.arxiv_2203_05296.nums_mul_dens_sub_eq`,
  `Papers.arxiv_2203_05296.convs_eq_sum_partNum_prod`: continuant recurrences, determinant
  identity, and telescoping Euler sum formula.
* `Papers.arxiv_2203_05296.dens_ge_succ_of_partNum_eq_neg_one`,
  `Papers.arxiv_2203_05296.tendsto_convs_of_partNum_eq_neg_one`: linear denominator growth
  `n + 1 ≤ qₙ` and convergence in the all-`-1` negative continued fraction special case.
* `Papers.arxiv_2203_05296.one_le_dens`,
  `Papers.arxiv_2203_05296.one_le_dens_add_partNum_mul_contsAux_b`: Offer's lower bounds
  `1 ≤ qₙ` and `1 ≤ qₙ + a_{n+1} q_{n-1}`.
* `Papers.arxiv_2203_05296.dens_add_partNum_mul_le_dens_of_lt`,
  `Papers.arxiv_2203_05296.tendsto_dens_atTop`: monotonic comparison `qₘ + a_{m+1} q_{m-1} ≤ qₙ`
  and divergence `qₙ → ∞`.

## Source correspondence

From `main.tex` (`arXiv:2203.05296`):

* Equations `(\ref{Int1})`, `(\ref{Int2})`: `ofSeq`, `IsTietze`.
* Equations `(\ref{Int5})`, `(\ref{Int7})`, `(\ref{Int8})`: `nums_succ_eq`, `dens_succ_eq`,
  `nums_mul_dens_sub_eq`, `convs_eq_sum_partNum_prod`.
* `\label{LemNCF}`: `dens_ge_succ_of_partNum_eq_neg_one`,
  `tendsto_convs_of_partNum_eq_neg_one`.
* `\label{Lem1}` and equations `(\ref{Offer})`, `(\ref{A1})`, `(\ref{A2})`:
  `dens_add_partNum_mul_mono`, `dens_add_partNum_mul_le_dens_succ`, `one_le_dens`,
  `one_le_dens_add_partNum_mul_contsAux_b`.
* `\label{LemInf}` and equation `(\ref{A3})`: `dens_add_partNum_mul_le_dens_of_lt`,
  `tendsto_dens_atTop`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_05296

open Filter GenContFract Topology

/-! ### Construction and Tietze Semi-Regularity Predicate -/

/-- Constructs an infinite generalized continued fraction in `GenContFract ℝ` with head term
`b₀` and `(n + 1)`-st partial numerator `a (n + 1)` and partial denominator `b (n + 1)`. -/
def ofSeq (b₀ : ℝ) (a b : ℕ → ℝ) : GenContFract ℝ :=
  ⟨b₀, Stream'.Seq.ofStream fun n ↦ ⟨a (n + 1), b (n + 1)⟩⟩

/-- Defining formula for `ofSeq`. -/
theorem ofSeq_def (b₀ : ℝ) (a b : ℕ → ℝ) :
    ofSeq b₀ a b = ⟨b₀, Stream'.Seq.ofStream fun n ↦ ⟨a (n + 1), b (n + 1)⟩⟩ :=
  rfl

/-- The head term of `ofSeq b₀ a b` is `b₀`. -/
@[simp, grind =]
theorem ofSeq_h (b₀ : ℝ) (a b : ℕ → ℝ) : (ofSeq b₀ a b).h = b₀ :=
  rfl

/-- The `n`-th partial pair of `ofSeq b₀ a b` is `some ⟨a (n + 1), b (n + 1)⟩`. -/
@[simp, grind =]
theorem ofSeq_s_get? (b₀ : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    (ofSeq b₀ a b).s.get? n = some ⟨a (n + 1), b (n + 1)⟩ :=
  rfl

/-- `ofSeq b₀ a b` never terminates. -/
@[simp]
theorem not_terminatedAt_ofSeq (b₀ : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    ¬(ofSeq b₀ a b).TerminatedAt n := by
  rw [GenContFract.terminatedAt_iff_s_none, ofSeq_s_get?]
  simp

/-- The `(n + 1)`-st partial numerator of `g : GenContFract ℝ` (defaulting to `0` if terminated). -/
def partNumSeq (g : GenContFract ℝ) (n : ℕ) : ℝ :=
  (g.partNums.get? n).getD 0

/-- Defining formula for `partNumSeq`. -/
theorem partNumSeq_def (g : GenContFract ℝ) (n : ℕ) :
    partNumSeq g n = (g.partNums.get? n).getD 0 :=
  rfl

/-- The `(n + 1)`-st partial denominator of `g : GenContFract ℝ` (defaulting to `0` if
terminated). -/
def partDenSeq (g : GenContFract ℝ) (n : ℕ) : ℝ :=
  (g.partDens.get? n).getD 0

/-- Defining formula for `partDenSeq`. -/
theorem partDenSeq_def (g : GenContFract ℝ) (n : ℕ) :
    partDenSeq g n = (g.partDens.get? n).getD 0 :=
  rfl

/-- If `g.s.get? n = some gp`, then `partNumSeq g n = gp.a`. -/
theorem partNumSeq_of_get? {g : GenContFract ℝ} {n : ℕ} {gp : Pair ℝ}
    (h : g.s.get? n = some gp) : partNumSeq g n = gp.a := by
  rw [partNumSeq_def, partNum_eq_s_a h, Option.getD_some]

/-- If `g.s.get? n = some gp`, then `partDenSeq g n = gp.b`. -/
theorem partDenSeq_of_get? {g : GenContFract ℝ} {n : ℕ} {gp : Pair ℝ}
    (h : g.s.get? n = some gp) : partDenSeq g n = gp.b := by
  rw [partDenSeq_def, partDen_eq_s_b h, Option.getD_some]

/-- `partNumSeq` of `ofSeq b₀ a b` at `n` is `a (n + 1)`. -/
@[simp, grind =]
theorem partNumSeq_ofSeq (b₀ : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    partNumSeq (ofSeq b₀ a b) n = a (n + 1) :=
  partNumSeq_of_get? (ofSeq_s_get? b₀ a b n)

/-- `partDenSeq` of `ofSeq b₀ a b` at `n` is `b (n + 1)`. -/
@[simp, grind =]
theorem partDenSeq_ofSeq (b₀ : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    partDenSeq (ofSeq b₀ a b) n = b (n + 1) :=
  partDenSeq_of_get? (ofSeq_s_get? b₀ a b n)

/-- Predicate characterizing infinite generalized continued fractions `g : GenContFract ℝ`
satisfying Tietze's semi-regularity conditions: `g` never terminates, and every pair `(aₙ, bₙ)`
(`n ≥ 1`) satisfies `aₙ ∈ {-1, 1}`, `1 ≤ bₙ`, and `1 ≤ bₙ + aₙ₊₁`. -/
def IsTietze (g : GenContFract ℝ) : Prop :=
  (∀ n : ℕ, ¬g.TerminatedAt n) ∧
    (∀ (n : ℕ) (gp : Pair ℝ), g.s.get? n = some gp → (gp.a = -1 ∨ gp.a = 1) ∧ 1 ≤ gp.b) ∧
    ∀ (n : ℕ) (gp gp' : Pair ℝ),
      g.s.get? n = some gp → g.s.get? (n + 1) = some gp' → 1 ≤ gp.b + gp'.a

/-- Explicit defining equivalence for `IsTietze`. -/
theorem isTietze_def (g : GenContFract ℝ) :
    IsTietze g ↔
      (∀ n : ℕ, ¬g.TerminatedAt n) ∧
        (∀ (n : ℕ) (gp : Pair ℝ), g.s.get? n = some gp → (gp.a = -1 ∨ gp.a = 1) ∧ 1 ≤ gp.b) ∧
        ∀ (n : ℕ) (gp gp' : Pair ℝ),
          g.s.get? n = some gp → g.s.get? (n + 1) = some gp' → 1 ≤ gp.b + gp'.a :=
  Iff.rfl

/-- Sequence-indexed characterization of `IsTietze (ofSeq b₀ a b)`. -/
@[simp, grind =]
theorem isTietze_ofSeq_iff (b₀ : ℝ) (a b : ℕ → ℝ) :
    IsTietze (ofSeq b₀ a b) ↔
      (∀ n, 1 ≤ n → a n = -1 ∨ a n = 1) ∧
        (∀ n, 1 ≤ n → 1 ≤ b n) ∧
        (∀ n, 1 ≤ n → 1 ≤ b n + a (n + 1)) := by
  refine ⟨fun ⟨_, h1, h2⟩ ↦ ?_, fun ⟨ha, hb, hab⟩ ↦ ?_⟩
  · refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact (h1 k _ (ofSeq_s_get? b₀ a b k)).1
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact (h1 k _ (ofSeq_s_get? b₀ a b k)).2
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact h2 k _ _ (ofSeq_s_get? b₀ a b k) (ofSeq_s_get? b₀ a b (k + 1))
  · refine ⟨not_terminatedAt_ofSeq b₀ a b, fun n gp hgp ↦ ?_, fun n gp gp' hgp hgp' ↦ ?_⟩
    · rw [ofSeq_s_get?, Option.some.injEq] at hgp
      subst hgp
      exact ⟨ha (n + 1) (by omega), hb (n + 1) (by omega)⟩
    · rw [ofSeq_s_get?, Option.some.injEq] at hgp hgp'
      subst hgp hgp'
      exact hab (n + 1) (by omega)

/-- Extracting the active partial pair of an infinite `IsTietze` continued fraction. -/
theorem IsTietze.exists_s_get? {g : GenContFract ℝ} (hg : IsTietze g) (n : ℕ) :
    ∃ gp : Pair ℝ, g.s.get? n = some gp :=
  Option.ne_none_iff_exists'.mp (hg.1 n)

/-- Under `IsTietze g`, every `partNumSeq g n` equals `-1` or `1`. -/
theorem IsTietze.partNumSeq_eq_neg_one_or_one {g : GenContFract ℝ} (hg : IsTietze g) (n : ℕ) :
    partNumSeq g n = -1 ∨ partNumSeq g n = 1 := by
  obtain ⟨gp, hgp⟩ := hg.exists_s_get? n
  rw [partNumSeq_of_get? hgp]
  exact (hg.2.1 n gp hgp).1

/-- Under `IsTietze g`, `|partNumSeq g n| = 1` for every `n : ℕ`. -/
@[simp, grind =]
theorem IsTietze.abs_partNumSeq {g : GenContFract ℝ} (hg : IsTietze g) (n : ℕ) :
    |partNumSeq g n| = 1 := by
  rcases hg.partNumSeq_eq_neg_one_or_one n with h | h <;> simp [h]

/-- Under `IsTietze g`, `1 ≤ partDenSeq g n` for every `n : ℕ`. -/
theorem IsTietze.one_le_partDenSeq {g : GenContFract ℝ} (hg : IsTietze g) (n : ℕ) :
    1 ≤ partDenSeq g n := by
  obtain ⟨gp, hgp⟩ := hg.exists_s_get? n
  rw [partDenSeq_of_get? hgp]
  exact (hg.2.1 n gp hgp).2

/-- Under `IsTietze g`, `1 ≤ partDenSeq g n + partNumSeq g (n + 1)` for every `n : ℕ`. -/
theorem IsTietze.one_le_partDenSeq_add_partNumSeq {g : GenContFract ℝ} (hg : IsTietze g) (n : ℕ) :
    1 ≤ partDenSeq g n + partNumSeq g (n + 1) := by
  obtain ⟨gp, hgp⟩ := hg.exists_s_get? n
  obtain ⟨gp', hgp'⟩ := hg.exists_s_get? (n + 1)
  rw [partDenSeq_of_get? hgp, partNumSeq_of_get? hgp']
  exact hg.2.2 n gp gp' hgp hgp'

/-! ### Continuant Recurrences, Determinant Formula, and Telescoping Series -/

/-- Unified numerator recurrence `p_{n+1} = b_{n+1} p_n + a_{n+1} p_{n-1}` valid for all `n ≥ 0`
(where `(g.contsAux 0).a = p_{-1} = 1`). -/
theorem nums_succ_eq {g : GenContFract ℝ} {n : ℕ} (hn : ¬g.TerminatedAt n) :
    g.nums (n + 1) = partDenSeq g n * g.nums n + partNumSeq g n * (g.contsAux n).a := by
  obtain ⟨gp, hgp⟩ := Option.ne_none_iff_exists'.mp hn
  rw [partDenSeq_of_get? hgp, partNumSeq_of_get? hgp, num_eq_conts_a,
    nth_cont_eq_succ_nth_contAux]
  have hrec := contsAux_recurrence hgp (rfl : g.contsAux n = g.contsAux n)
    (rfl : g.contsAux (n + 1) = g.contsAux (n + 1))
  rw [hrec]
  rfl

/-- Unified denominator recurrence `q_{n+1} = b_{n+1} q_n + a_{n+1} q_{n-1}` valid for all `n ≥ 0`
(where `(g.contsAux 0).b = q_{-1} = 0`). -/
theorem dens_succ_eq {g : GenContFract ℝ} {n : ℕ} (hn : ¬g.TerminatedAt n) :
    g.dens (n + 1) = partDenSeq g n * g.dens n + partNumSeq g n * (g.contsAux n).b := by
  obtain ⟨gp, hgp⟩ := Option.ne_none_iff_exists'.mp hn
  rw [partDenSeq_of_get? hgp, partNumSeq_of_get? hgp, den_eq_conts_b,
    nth_cont_eq_succ_nth_contAux]
  have hrec := contsAux_recurrence hgp (rfl : g.contsAux n = g.contsAux n)
    (rfl : g.contsAux (n + 1) = g.contsAux (n + 1))
  rw [hrec]
  rfl

/-- Determinant identity `p_{n+1} q_n - p_n q_{n+1} = (-1)^n a_1 ⋯ a_{n+1}` for all `n : ℕ`
(equivalently `p_m q_{m-1} - p_{m-1} q_m = (-1)^{m-1} a_1 ⋯ a_m` for `m = n + 1 ≥ 1`). -/
theorem nums_mul_dens_sub_eq (g : GenContFract ℝ) (n : ℕ) :
    g.nums (n + 1) * g.dens n - g.nums n * g.dens (n + 1) =
      (-1 : ℝ) ^ n * ∏ k ∈ Finset.range (n + 1), partNumSeq g k := by
  have hdet := GenContFract.determinant (g := g) (n := n)
  have hprod : (∏ i ∈ Finset.range (n + 1), -(g.partNums.get? i).getD 0) =
      (-1 : ℝ) ^ (n + 1) * ∏ i ∈ Finset.range (n + 1), partNumSeq g i := by
    simp only [← partNumSeq_def, Finset.prod_neg, Finset.card_range]
  rw [hprod, pow_succ] at hdet
  linarith

/-- Unified determinant identity `p_n q_{n-1} - p_{n-1} q_n` valid for all `n ≥ 0`, with
`|(g.contsAux n).a * g.dens n - g.nums n * (g.contsAux n).b| = 1` under `IsTietze g`. -/
theorem abs_contsAux_a_mul_dens_sub_eq_one {g : GenContFract ℝ} (hg : IsTietze g) (n : ℕ) :
    |(g.contsAux n).a * g.dens n - g.nums n * (g.contsAux n).b| = 1 := by
  cases n with
  | zero => simp
  | succ k =>
    have hdet := nums_mul_dens_sub_eq g k
    have hswap : (g.contsAux (k + 1)).a * g.dens (k + 1) - g.nums (k + 1) * (g.contsAux (k + 1)).b =
        -(g.nums (k + 1) * g.dens k - g.nums k * g.dens (k + 1)) := by
      simp only [← nth_cont_eq_succ_nth_contAux, ← num_eq_conts_a, ← den_eq_conts_b]
      ring
    rw [hswap, hdet, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Finset.abs_prod]
    simp [hg.abs_partNumSeq]

/-- Telescoping Euler sum formula
`p_n / q_n = b₀ + ∑_{k=0}^{n-1} (-1)^k a_1⋯a_{k+1} / (q_k q_{k+1})`
whenever all denominator continuants `q₀, …, qₙ` are nonzero. -/
theorem convs_eq_sum_partNum_prod {g : GenContFract ℝ} {n : ℕ} (hB : ∀ m ≤ n, g.dens m ≠ 0) :
    g.convs n = g.h + ∑ k ∈ Finset.range n,
      ((-1 : ℝ) ^ k * ∏ i ∈ Finset.range (k + 1), partNumSeq g i) /
        (g.dens k * g.dens (k + 1)) := by
  rw [GenContFract.convs_eq_sum_of_forall_le hB, add_left_cancel_iff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hprod : (∏ j ∈ Finset.range (k + 1), -(g.partNums.get? j).getD 0) =
      (-1 : ℝ) ^ (k + 1) * ∏ j ∈ Finset.range (k + 1), partNumSeq g j := by
    simp only [← partNumSeq_def, Finset.prod_neg, Finset.card_range]
  rw [hprod, pow_succ]
  congr 1
  ring

/-! ### Negative Continued Fraction Special Case (`aₙ = -1`) -/

/-- When `g` satisfies `IsTietze g` and `aₙ = -1` for all `n ≥ 1`, consecutive denominator
differences satisfy `1 ≤ q_{n+1} - qₙ` and hence `(n + 1 : ℝ) ≤ qₙ` for all `n : ℕ`. -/
theorem dens_ge_succ_of_partNum_eq_neg_one {g : GenContFract ℝ} (hg : IsTietze g)
    (ha : ∀ n, partNumSeq g n = -1) (n : ℕ) :
    1 ≤ g.dens (n + 1) - g.dens n ∧ (n + 1 : ℝ) ≤ g.dens n := by
  induction n with
  | zero =>
    have hb1 : 2 ≤ partDenSeq g 0 := by
      have h1 := hg.one_le_partDenSeq_add_partNumSeq 0
      rw [ha 1] at h1
      linarith
    have hq1 : g.dens 1 = partDenSeq g 0 := by
      rw [dens_succ_eq (hg.1 0), zeroth_den_eq_one, mul_one]
      simp
    refine ⟨?_, by simp⟩
    rw [hq1, zeroth_den_eq_one]
    linarith
  | succ k ih =>
    have hb : 2 ≤ partDenSeq g (k + 1) := by
      have h1 := hg.one_le_partDenSeq_add_partNumSeq (k + 1)
      rw [ha (k + 2)] at h1
      linarith
    have hrec : g.dens (k + 2) = partDenSeq g (k + 1) * g.dens (k + 1) - g.dens k := by
      rw [dens_succ_eq (hg.1 (k + 1)), ha (k + 1), ← nth_cont_eq_succ_nth_contAux,
        ← den_eq_conts_b]
      ring
    have hq_succ_nonneg : 0 ≤ g.dens (k + 1) := by
      have : (k + 1 : ℝ) ≤ g.dens k := ih.2
      linarith [ih.1]
    have hdiff : 1 ≤ g.dens (k + 2) - g.dens (k + 1) := by
      calc 1
        _ ≤ g.dens (k + 1) - g.dens k := ih.1
        _ ≤ (partDenSeq g (k + 1) - 1) * g.dens (k + 1) - g.dens k := by
            nlinarith
        _ = g.dens (k + 2) - g.dens (k + 1) := by rw [hrec]; ring
    have hge : ((k + 1 : ℕ) + 1 : ℝ) ≤ g.dens (k + 1) := by
      push_cast
      linarith [ih.1, ih.2]
    exact ⟨hdiff, hge⟩

/-- Convergence of the convergents `g.convs` in the special case where `IsTietze g` holds and
every partial numerator equals `-1`. -/
theorem tendsto_convs_of_partNum_eq_neg_one {g : GenContFract ℝ} (hg : IsTietze g)
    (ha : ∀ n, partNumSeq g n = -1) :
    ∃ L : ℝ, Tendsto g.convs atTop (nhds L) := by
  have hdens_pos : ∀ n : ℕ, 0 < g.dens n := fun n ↦ by
    have h := (dens_ge_succ_of_partNum_eq_neg_one hg ha n).2
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    linarith
  let term : ℕ → ℝ := fun k ↦
    ((-1 : ℝ) ^ k * ∏ i ∈ Finset.range (k + 1), partNumSeq g i) /
      (g.dens k * g.dens (k + 1))
  have hconvs : ∀ n : ℕ, g.convs n = g.h + ∑ k ∈ Finset.range n, term k :=
    fun n ↦ convs_eq_sum_partNum_prod (fun m _ ↦ (hdens_pos m).ne')
  have hterm_norm : ∀ k : ℕ, ‖term k‖ ≤ 1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ) := fun k ↦ by
    have hk1 : (k + 1 : ℝ) ≤ g.dens k := (dens_ge_succ_of_partNum_eq_neg_one hg ha k).2
    have hk2 : (k + 2 : ℝ) ≤ g.dens (k + 1) := by
      have h := (dens_ge_succ_of_partNum_eq_neg_one hg ha (k + 1)).2
      push_cast at h
      linarith
    have hnum_abs : |(-1 : ℝ) ^ k * ∏ i ∈ Finset.range (k + 1), partNumSeq g i| = 1 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Finset.abs_prod]
      simp [ha]
    rw [Real.norm_eq_abs, abs_div, hnum_abs, abs_of_pos (mul_pos (hdens_pos k) (hdens_pos (k + 1)))]
    calc 1 / (g.dens k * g.dens (k + 1))
      _ ≤ 1 / ((k + 1 : ℝ) * (k + 2)) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul hk1 hk2 (by positivity) (hdens_pos k).le)
      _ = 1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ) := by
          field_simp
          ring
  have hsum_range_le : ∀ n : ℕ, ∑ k ∈ Finset.range n, ‖term k‖ ≤ 1 := fun n ↦ by
    have htel := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) n
    have htel' : ∑ k ∈ Finset.range n, (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) =
        1 - 1 / (n + 1 : ℝ) := by
      simp only [Nat.cast_zero, zero_add, div_one, Nat.cast_add, Nat.cast_one] at htel
      convert htel using 2
      ring
    calc ∑ k ∈ Finset.range n, ‖term k‖
      _ ≤ ∑ k ∈ Finset.range n, (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ hterm_norm k
      _ = 1 - 1 / (n + 1 : ℝ) := htel'
      _ ≤ 1 := by
          have : 0 ≤ 1 / (n + 1 : ℝ) := by positivity
          linarith
  have hsumm : Summable term :=
    (summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hsum_range_le).of_norm
  refine ⟨g.h + ∑' k, term k, ?_⟩
  have hfun : g.convs = fun n ↦ g.h + ∑ k ∈ Finset.range n, term k := funext hconvs
  exact hfun ▸ tendsto_const_nhds.add hsumm.hasSum.tendsto_sum_nat

/-! ### Offer's Denominator Lower Bounds (`1 ≤ qₙ` and `1 ≤ qₙ + aₙ₊₁ qₙ₋₁`) -/

private lemma offer_bounds_aux {g : GenContFract ℝ} (hg : IsTietze g) (n : ℕ) :
    1 ≤ g.dens n ∧ 1 ≤ g.dens n + partNumSeq g n * (g.contsAux n).b := by
  induction n with
  | zero =>
    simp
  | succ k ih =>
    have hq_pos : 1 ≤ g.dens (k + 1) := by
      have hb : 1 ≤ partDenSeq g k := hg.one_le_partDenSeq k
      calc 1
        _ ≤ g.dens k + partNumSeq g k * (g.contsAux k).b := ih.2
        _ ≤ partDenSeq g k * g.dens k + partNumSeq g k * (g.contsAux k).b := by
            nlinarith [ih.1]
        _ = g.dens (k + 1) := (dens_succ_eq (hg.1 k)).symm
    have hoffer_succ : 1 ≤ g.dens (k + 1) + partNumSeq g (k + 1) * (g.contsAux (k + 1)).b := by
      have hba : 1 ≤ partDenSeq g k + partNumSeq g (k + 1) :=
        hg.one_le_partDenSeq_add_partNumSeq k
      calc 1
        _ ≤ g.dens k + partNumSeq g k * (g.contsAux k).b := ih.2
        _ ≤ (partDenSeq g k + partNumSeq g (k + 1)) * g.dens k +
              partNumSeq g k * (g.contsAux k).b := by
            nlinarith [ih.1]
        _ = (partDenSeq g k * g.dens k + partNumSeq g k * (g.contsAux k).b) +
              partNumSeq g (k + 1) * g.dens k := by ring
        _ = g.dens (k + 1) + partNumSeq g (k + 1) * (g.contsAux (k + 1)).b := by
            rw [dens_succ_eq (hg.1 k), ← nth_cont_eq_succ_nth_contAux, ← den_eq_conts_b]
    exact ⟨hq_pos, hoffer_succ⟩

/-- Under `IsTietze g`, every denominator continuant satisfies `1 ≤ g.dens n`. -/
theorem one_le_dens {g : GenContFract ℝ} (hg : IsTietze g) (n : ℕ) : 1 ≤ g.dens n :=
  (offer_bounds_aux hg n).1

/-- Under `IsTietze g`, `g.dens n` is nonzero for every `n : ℕ`. -/
theorem dens_ne_zero {g : GenContFract ℝ} (hg : IsTietze g) (n : ℕ) : g.dens n ≠ 0 :=
  (zero_lt_one.trans_le (one_le_dens hg n)).ne'

/-- Under `IsTietze g`, Offer's auxiliary quantity `qₙ + a_{n+1} q_{n-1}` is at least `1` for
every `n : ℕ`. -/
theorem one_le_dens_add_partNum_mul_contsAux_b {g : GenContFract ℝ} (hg : IsTietze g) (n : ℕ) :
    1 ≤ g.dens n + partNumSeq g n * (g.contsAux n).b :=
  (offer_bounds_aux hg n).2

/-- Step monotonicity of Offer's quantity:
`qₙ + a_{n+1} q_{n-1} ≤ q_{n+1} + a_{n+2} qₙ`. -/
theorem dens_add_partNum_mul_mono_step {g : GenContFract ℝ} (hg : IsTietze g) (n : ℕ) :
    g.dens n + partNumSeq g n * (g.contsAux n).b ≤
      g.dens (n + 1) + partNumSeq g (n + 1) * (g.contsAux (n + 1)).b := by
  have hba : 1 ≤ partDenSeq g n + partNumSeq g (n + 1) := hg.one_le_partDenSeq_add_partNumSeq n
  have hqn : 1 ≤ g.dens n := one_le_dens hg n
  calc g.dens n + partNumSeq g n * (g.contsAux n).b
    _ ≤ (partDenSeq g n + partNumSeq g (n + 1)) * g.dens n + partNumSeq g n * (g.contsAux n).b := by
        nlinarith
    _ = (partDenSeq g n * g.dens n + partNumSeq g n * (g.contsAux n).b) +
          partNumSeq g (n + 1) * g.dens n := by ring
    _ = g.dens (n + 1) + partNumSeq g (n + 1) * (g.contsAux (n + 1)).b := by
        rw [dens_succ_eq (hg.1 n), ← nth_cont_eq_succ_nth_contAux, ← den_eq_conts_b]

/-- Monotonicity of Offer's quantity `n ↦ qₙ + a_{n+1} q_{n-1}`. -/
theorem dens_add_partNum_mul_mono {g : GenContFract ℝ} (hg : IsTietze g) :
    Monotone fun n ↦ g.dens n + partNumSeq g n * (g.contsAux n).b :=
  monotone_nat_of_le_succ (dens_add_partNum_mul_mono_step hg)

/-- Direct lower bound `qₙ + a_{n+1} q_{n-1} ≤ q_{n+1}`. -/
theorem dens_add_partNum_mul_le_dens_succ {g : GenContFract ℝ} (hg : IsTietze g) (n : ℕ) :
    g.dens n + partNumSeq g n * (g.contsAux n).b ≤ g.dens (n + 1) := by
  have hb : 1 ≤ partDenSeq g n := hg.one_le_partDenSeq n
  have hqn : 1 ≤ g.dens n := one_le_dens hg n
  calc g.dens n + partNumSeq g n * (g.contsAux n).b
    _ ≤ partDenSeq g n * g.dens n + partNumSeq g n * (g.contsAux n).b := by nlinarith
    _ = g.dens (n + 1) := (dens_succ_eq (hg.1 n)).symm

/-! ### Divergence of Denominators `qₙ → ∞` -/

/-- Comparison inequality `1 ≤ qₘ + a_{m+1} q_{m-1} ≤ qₙ` for all `m < n`. -/
theorem dens_add_partNum_mul_le_dens_of_lt {g : GenContFract ℝ} (hg : IsTietze g) {m n : ℕ}
    (hmn : m < n) :
    1 ≤ g.dens m + partNumSeq g m * (g.contsAux m).b ∧
      g.dens m + partNumSeq g m * (g.contsAux m).b ≤ g.dens n := by
  refine ⟨one_le_dens_add_partNum_mul_contsAux_b hg m, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hmk : m ≤ k := by omega
  exact (dens_add_partNum_mul_mono hg hmk).trans (dens_add_partNum_mul_le_dens_succ hg k)

private lemma exists_strictMono_mem_Icc_of_not_tendsto {f : ℕ → ℝ} {A : ℝ}
    (hf1 : ∀ n, 1 ≤ f n) (hnot : ∀ N, ∃ n ≥ N, f n ≤ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, f (φ k) ∈ Set.Icc 1 (max A 1) := by
  have hmem : ∀ N, ∃ n ≥ N, f n ∈ Set.Icc 1 (max A 1) := fun N ↦ by
    obtain ⟨n, hn, hle⟩ := hnot N
    exact ⟨n, hn, hf1 n, hle.trans (le_max_left A 1)⟩
  choose next hnext_ge hnext_mem using hmem
  let φ : ℕ → ℕ := Nat.rec (next 0) fun _ prev ↦ next (prev + 1)
  have hmono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    have : φ k + 1 ≤ next (φ k + 1) := hnext_ge (φ k + 1)
    change φ k < next (φ k + 1)
    omega
  refine ⟨φ, hmono, fun k ↦ ?_⟩
  cases k with
  | zero => exact hnext_mem 0
  | succ m => exact hnext_mem (φ m + 1)

private lemma exists_subseq_tendsto_of_bdd {f : ℕ → ℝ} {a b : ℝ} {φ : ℕ → ℕ}
    (hmem : ∀ k, f (φ k) ∈ Set.Icc a b) :
    ∃ (B : ℝ) (α : ℕ → ℕ), StrictMono α ∧ B ∈ Set.Icc a b ∧
      Tendsto (f ∘ φ ∘ α) atTop (nhds B) := by
  obtain ⟨B, hB, α, hα, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  exact ⟨B, α, hα, hB, hlim⟩

/-- Under `IsTietze g`, the denominator continuants diverge to `+∞` as `n → ∞`. -/
theorem tendsto_dens_atTop {g : GenContFract ℝ} (hg : IsTietze g) :
    Tendsto g.dens atTop atTop := by
  by_contra hnot
  have hnot' : ¬∀ A : ℝ, ∃ N : ℕ, ∀ n ≥ N, A ≤ g.dens n :=
    mt (tendsto_atTop_atTop (f := fun n ↦ g.dens n)).mpr hnot
  push Not at hnot'
  obtain ⟨A, hA⟩ := hnot'
  let S : Set ℝ := {B : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (g.dens ∘ φ) atTop (nhds B)}
  have hS_ne : S.Nonempty := by
    obtain ⟨φ, hφ, hmem⟩ :=
      exists_strictMono_mem_Icc_of_not_tendsto (one_le_dens hg) fun N ↦ by
        obtain ⟨n, hn, hlt⟩ := hA N
        exact ⟨n, hn, hlt.le⟩
    obtain ⟨B, α, hα, _, hlim⟩ := exists_subseq_tendsto_of_bdd hmem
    exact ⟨B, φ ∘ α, hφ.comp hα, hlim⟩
  have hS_bdd_one : ∀ B ∈ S, 1 ≤ B := fun B ⟨φ, _, hlim⟩ ↦
    ge_of_tendsto hlim (Eventually.of_forall fun k ↦ one_le_dens hg (φ k))
  have hS_bdd : BddBelow S := ⟨1, hS_bdd_one⟩
  let C : ℝ := sInf S
  have hC_ge : 1 ≤ C := le_csInf hS_ne hS_bdd_one
  have hC_mem : C ∈ S := by
    have happrox : ∀ k : ℕ, ∃ n ≥ k, g.dens n < C + 1 / (k + 1 : ℝ) := fun k ↦ by
      have hpos : (0 : ℝ) < 1 / (2 * (k + 1 : ℝ)) := by positivity
      obtain ⟨B, ⟨φ, hφ, hlim⟩, hBC⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : C < C + _)
      rw [Metric.tendsto_atTop] at hlim
      obtain ⟨M, hM⟩ := hlim (1 / (2 * (k + 1 : ℝ))) hpos
      let m := max M k
      have hm : M ≤ m := le_max_left M k
      have hkm : k ≤ φ m := (le_max_right M k).trans (hφ.id_le m)
      have hdist := Real.dist_eq (g.dens (φ m)) B ▸ hM m hm
      have h1 : g.dens (φ m) < B + 1 / (2 * (k + 1 : ℝ)) := by linarith [(abs_lt.mp hdist).2]
      have h2 : 1 / (2 * (k + 1 : ℝ)) + 1 / (2 * (k + 1 : ℝ)) = 1 / (k + 1 : ℝ) := by
        field_simp
        ring
      exact ⟨φ m, hkm, by linarith⟩
    choose idx hidx_ge hidx_lt using happrox
    let θ : ℕ → ℕ := Nat.rec (idx 0) fun k prev ↦ idx (max (prev + 1) (k + 1))
    have hθ_mono : StrictMono θ := strictMono_nat_of_lt_succ fun k ↦ by
      have hge := hidx_ge (max (θ k + 1) (k + 1))
      change θ k < idx (max (θ k + 1) (k + 1))
      omega
    have hθ_lt : ∀ k : ℕ, g.dens (θ k) < C + 1 / (k + 1 : ℝ) := fun k ↦ by
      cases k with
      | zero =>
        change g.dens (idx 0) < C + 1 / ((0 : ℕ) + 1 : ℝ)
        simpa using hidx_lt 0
      | succ m =>
        have hlt := hidx_lt (max (θ m + 1) (m + 1))
        have h1 : ((m + 1 : ℕ) + 1 : ℝ) ≤ ((max (θ m + 1) (m + 1) : ℕ) + 1 : ℝ) := by
          exact_mod_cast Nat.succ_le_succ (le_max_right (θ m + 1) (m + 1))
        have h2 : 1 / ((max (θ m + 1) (m + 1) : ℕ) + 1 : ℝ) ≤ 1 / ((m + 1 : ℕ) + 1 : ℝ) :=
          one_div_le_one_div_of_le (by positivity) h1
        change g.dens (idx (max (θ m + 1) (m + 1))) < C + 1 / ((m + 1 : ℕ) + 1 : ℝ)
        linarith
    have hθ_bdd : ∀ k, g.dens (θ k) ∈ Set.Icc 1 (C + 1) := fun k ↦ by
      refine ⟨one_le_dens hg (θ k), ?_⟩
      have hle1 : 1 / (k + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith [hθ_lt k]
    obtain ⟨B, α, hα, _, hlim⟩ := exists_subseq_tendsto_of_bdd hθ_bdd
    have hB_mem : B ∈ S := ⟨θ ∘ α, hθ_mono.comp hα, hlim⟩
    have hC_le_B : C ≤ B := csInf_le hS_bdd hB_mem
    have h_inv_tend : Tendsto (fun k : ℕ ↦ C + 1 / ((α k : ℝ) + 1)) atTop (nhds C) := by
      have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.add (hinv.comp hα.tendsto_atTop)
    have hB_le_C : B ≤ C := le_of_tendsto_of_tendsto' hlim h_inv_tend fun k ↦ (hθ_lt (α k)).le
    exact le_antisymm hC_le_B hB_le_C ▸ hB_mem
  obtain ⟨φ, hφ, hφ_lim⟩ := hC_mem
  rw [Metric.tendsto_atTop] at hφ_lim
  obtain ⟨K₀, hK₀⟩ := hφ_lim (1 / 3) (by norm_num)
  have hle_prev : ∀ k ≥ max K₀ 1, g.dens (φ k - 1) ≤ C - 2 / 3 := fun k hk ↦ by
    have hk0 : K₀ ≤ k := (le_max_left K₀ 1).trans hk
    have hk1 : 1 ≤ k := (le_max_right K₀ 1).trans hk
    have hφk_pos : 1 ≤ φ k := hk1.trans (hφ.id_le k)
    have hdist_k : |g.dens (φ k) - C| < 1 / 3 := Real.dist_eq (g.dens (φ k)) C ▸ hK₀ k hk0
    have hdist_k1 : |g.dens (φ (k + 1)) - C| < 1 / 3 :=
      Real.dist_eq (g.dens (φ (k + 1))) C ▸ hK₀ (k + 1) (by omega)
    have hlow_k : C - 1 / 3 ≤ g.dens (φ k) := by linarith [(abs_lt.mp hdist_k).1]
    have hup_k : g.dens (φ k) ≤ C + 1 / 3 := by linarith [(abs_lt.mp hdist_k).2]
    have hup_k1 : g.dens (φ (k + 1)) ≤ C + 1 / 3 := by linarith [(abs_lt.mp hdist_k1).2]
    have ha3 := dens_add_partNum_mul_le_dens_of_lt hg (hφ (lt_add_one k))
    have hcb : (g.contsAux (φ k)).b = g.dens (φ k - 1) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : φ k ≠ 0)
      rw [hm, Nat.succ_sub_one, ← nth_cont_eq_succ_nth_contAux, ← den_eq_conts_b]
    rw [hcb] at ha3
    have hprod_le : partNumSeq g (φ k) * g.dens (φ k - 1) ≤ 2 / 3 := by linarith [ha3.2]
    have ha_neg : partNumSeq g (φ k) = -1 := by
      rcases hg.partNumSeq_eq_neg_one_or_one (φ k) with hneg | hpos
      · exact hneg
      · exfalso
        have hq_ge : 1 ≤ g.dens (φ k - 1) := one_le_dens hg (φ k - 1)
        rw [hpos, one_mul] at hprod_le
        linarith
    rw [ha_neg, neg_one_mul] at ha3
    linarith [ha3.1]
  let M₀ := max K₀ 1
  let ψ : ℕ → ℕ := fun k ↦ φ (k + M₀) - 1
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦ by
    have h1 : 1 ≤ φ (k + M₀) := (le_trans (le_max_right K₀ 1) (Nat.le_add_left M₀ k)).trans
      (hφ.id_le (k + M₀))
    have hlt : φ (k + M₀) < φ (k + 1 + M₀) := hφ (by omega)
    change φ (k + M₀) - 1 < φ (k + 1 + M₀) - 1
    omega
  have hψ_mem : ∀ k, g.dens (ψ k) ∈ Set.Icc 1 (C - 2 / 3) := fun k ↦
    ⟨one_le_dens hg (ψ k), hle_prev (k + M₀) (Nat.le_add_left M₀ k)⟩
  obtain ⟨C', α, hα, hC'_mem, hC'_lim⟩ := exists_subseq_tendsto_of_bdd hψ_mem
  have hC'_in_S : C' ∈ S := ⟨ψ ∘ α, hψ_mono.comp hα, hC'_lim⟩
  have hC_le_C' : C ≤ C' := csInf_le hS_bdd hC'_in_S
  linarith [hC'_mem.2]

end Papers.arxiv_2203_05296
