module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Hallman, Ilse C. F. Ipsen,
   "Precision-aware deterministic and probabilistic error bounds for floating point summation",
   arXiv:2203.15928v3, https://arxiv.org/abs/2203.15928, DOI:
   https://doi.org/10.1007/s00211-023-01370-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15928.CompensatedAlpha
public import Papers.arxiv_2203_15928.CompensatedDeterministic
public import Papers.arxiv_2203_15928.MartingaleBounds
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Forward-Error Bounds for Compensated Sequential Summation

Formalizes under standard Lean axioms (`Compensated.tex:169-336`, `arXiv:2203.15928v3`):
chronological `compActiveRoundoffSeq`, predictability, `isSeqMartingale_comp{SDDot,ForwardError}`,
Lemma 4.4 (`measureReal_forall_compChildError_le*`), Theorem 4.5
(`measureReal_abs_compForwardError_le_childBound`, counterexample
`exists_counterexample_compProbErr_signed_sn` to `(s_n + S_n)^2`), Theorem 4.7
(`measureReal_abs_compForwardError_le_gamma_{partialSums,chain}`,
`exists_isBigO_measureReal_abs_compForwardError_le_sum_abs`), and non-vacuity.

Errata: `Compensated.tex:232` writes `(s_n + S_n)^2` for `(|s_n| + S_n)^2` (refuted);
 omits `u * (1 + u) ^ 2 < 1` needed by `compAlpha`.
-/

public section
noncomputable section
open Filter Finset MeasureTheory Set
open scoped Topology ProbabilityTheory
namespace Papers.arxiv_2203_15928

private lemma abs_mul_le' {a b A v : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ v) (hA : 0 ≤ A) :
    |a * b| ≤ v * A := by rw [abs_mul, mul_comm v]; exact mul_le_mul ha hb (abs_nonneg _) hA
private lemma abs_add_mul_le (a : ℝ) {b c B v : ℝ} (hb : |b| ≤ B) (hc : |c| ≤ v) (hB : 0 ≤ B) :
    |(a + b) * c| ≤ v * (|a| + B) :=
  abs_mul_le' ((abs_add_le a b).trans (add_le_add le_rfl hb)) hc (add_nonneg (abs_nonneg a) hB)
private lemma roundoffWeightedPartialSum_eq_sum {Ω : Type*} {m : ℕ} (d A : Fin m → Ω → ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) (ω : Ω) :
    roundoffWeightedPartialSum d A k ω = ∑ i : Fin m with i.1 + 1 < k, A i ω * d i ω := by
  induction k with | zero => omega | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [roundoffWeightedPartialSum_one, filter_false_of_mem fun _ _ ↦ by omega, sum_empty]
    · rw [show (univ.filter fun i : Fin m ↦ i.1 + 1 < j + 1) = insert ⟨j - 1, by omega⟩
          (univ.filter fun i : Fin m ↦ i.1 + 1 < j) by ext ⟨v, _⟩; simp [Fin.ext_iff]; omega,
        sum_insert (by simp; omega), ← ih hj (by omega)]
      linarith [roundoffWeightedPartialSum_succ_sub d A hj (by omega : j - 1 < m) ω]
private def comp4Branch {n : ℕ} (_hn : 2 ≤ n) {α : Type*} (f0 f1 f2 f3 : Fin n → α)
    (t : Fin (4 * n - 7)) : α :=
  let i : Fin n := ⟨(t.1 + 1) / 4 + 1, by omega⟩; let r := (t.1 + 1) % 4
  if r = 0 then f0 i else if r = 1 then f1 i else if r = 2 then f2 i else f3 i
private lemma comp4Branch_eq {n : ℕ} (hn : 2 ≤ n) {α : Type*} (f0 f1 f2 f3 : Fin n → α)
    (t : Fin (4 * n - 7)) (i : Fin n) (hi : (t.1 + 1) / 4 + 1 = i.1) :
    comp4Branch hn f0 f1 f2 f3 t = if (t.1 + 1) % 4 = 0 then f0 i else if (t.1 + 1) % 4 = 1
      then f1 i else if (t.1 + 1) % 4 = 2 then f2 i else f3 i := by
  dsimp only [comp4Branch]; rw [show (⟨(t.1 + 1) / 4 + 1, by omega⟩ : Fin n) = i from Fin.ext hi]
private lemma sum_comp4Branch_lt {n : ℕ} (hn : 2 ≤ n) (f0 f1 f2 f3 : Fin n → ℝ) (k : Fin n) :
    (∑ t : Fin (4 * n - 7) with t.1 < 4 * (k.1 - 1), comp4Branch hn f0 f1 f2 f3 t) =
      ∑ j : Fin n with 2 ≤ j.1 ∧ j.1 ≤ k.1, if _ : 2 ≤ j.1 then
        f1 ⟨j.1 - 1, by omega⟩ + f2 ⟨j.1 - 1, by omega⟩ +
          f3 ⟨j.1 - 1, by omega⟩ + f0 j else 0 := by
  let b (j : Fin n) := univ.filter fun t : Fin (4 * n - 7) ↦
    4 * (j.1 - 2) ≤ t.1 ∧ t.1 < 4 * (j.1 - 1)
  have := k.2; rw [show (univ.filter fun t : Fin (4 * n - 7) ↦ t.1 < 4 * (k.1 - 1)) =
      (univ.filter fun j : Fin n ↦ 2 ≤ j.1 ∧ j.1 ≤ k.1).biUnion b by
      ext ⟨v, _⟩; simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, b]
      exact ⟨fun _ ↦ ⟨⟨v / 4 + 2, by omega⟩, by dsimp; omega⟩, fun ⟨_, h⟩ ↦ by omega⟩,
    sum_biUnion fun _ _ _ _ h ↦ disjoint_left.mpr fun _ h1 h2 ↦ h <| Fin.ext <| by
      simp only [b, mem_filter] at h1 h2; omega]
  refine sum_congr rfl fun j hj ↦ ?_; have hj2 := (mem_filter.mp hj).2.1; have := j.2
  rw [show b j = {⟨4 * (j.1 - 2), by omega⟩, ⟨4 * (j.1 - 2) + 1, by omega⟩,
    ⟨4 * (j.1 - 2) + 2, by omega⟩, ⟨4 * (j.1 - 2) + 3, by omega⟩} by
      ext ⟨v, _⟩; simp [b, Fin.ext_iff]; omega,
    sum_insert (by simp [Fin.ext_iff]), sum_insert (by simp [Fin.ext_iff]),
    sum_insert (by simp [Fin.ext_iff]), sum_singleton]
  have h := comp4Branch_eq hn f0 f1 f2 f3
  rw [h ⟨4 * (j.1 - 2), by omega⟩ ⟨j.1 - 1, by omega⟩ (by dsimp; omega),
    h ⟨4 * (j.1 - 2) + 1, by omega⟩ ⟨j.1 - 1, by omega⟩ (by dsimp; omega),
    h ⟨4 * (j.1 - 2) + 2, by omega⟩ ⟨j.1 - 1, by omega⟩ (by dsimp; omega),
    h ⟨4 * (j.1 - 2) + 3, by omega⟩ j (by dsimp; omega)]
  simp only [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.one_mod,
    show (1 + 1) % 4 = 2 by decide, show (2 + 1) % 4 = 3 by decide,
    show (3 + 1) % 4 = 0 by decide, hj2, ↓reduceDIte, ↓reduceIte,
    show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
    show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
  ring

/-! ### 1. Chronological roundoff sequence, predictability, and sequence martingales -/

/-- Chronological sequence of active rounding errors
$(\sigma_2, \delta_2, \beta_2, \eta_3, \sigma_3, \delta_3, \beta_3, \dots, \eta_n, \sigma_n)$. -/
def compActiveRoundoffSeq {Ω : Type*} {n : ℕ} (hn : 2 ≤ n) (r : Ω → CompRoundoff n) :
    Fin (4 * n - 7) → Ω → ℝ :=
  fun t ω ↦ comp4Branch hn (r ω).eta (r ω).sigma (r ω).delta (r ω).beta t

theorem compActiveRoundoffSeq_def {Ω : Type*} {n : ℕ} (hn : 2 ≤ n) (r : Ω → CompRoundoff n) :
    compActiveRoundoffSeq hn r = fun t ω ↦
      let i : Fin n := ⟨(t.val + 1) / 4 + 1, by omega⟩; let rem := (t.val + 1) % 4
      if rem = 0 then (r ω).eta i else if rem = 1 then (r ω).sigma i
      else if rem = 2 then (r ω).delta i else (r ω).beta i := by rfl

@[simp, grind =] theorem compActiveRoundoffSeq_eta {Ω : Type*} {n : ℕ} (hn : 2 ≤ n)
    (r : Ω → CompRoundoff n) (i : Fin n) (hi : 2 ≤ i.val) (ω : Ω) :
    compActiveRoundoffSeq hn r ⟨4 * (i.val - 1) - 1, by have := i.isLt; omega⟩ ω =
      (r ω).eta i :=
  (comp4Branch_eq hn _ _ _ _ _ i (by dsimp; omega)).trans (by simp [Nat.add_mod]; omega)

@[simp, grind =] theorem compActiveRoundoffSeq_sigma {Ω : Type*} {n : ℕ} (hn : 2 ≤ n)
    (r : Ω → CompRoundoff n) (i : Fin n) (hi : 1 ≤ i.val) (ω : Ω) :
    compActiveRoundoffSeq hn r ⟨4 * (i.val - 1), by have := i.isLt; omega⟩ ω = (r ω).sigma i :=
  (comp4Branch_eq hn _ _ _ _ _ i (by dsimp; omega)).trans (by simp [Nat.add_mod])

@[simp, grind =] theorem compActiveRoundoffSeq_delta {Ω : Type*} {n : ℕ} (hn : 2 ≤ n)
    (r : Ω → CompRoundoff n) (i : Fin n) (hi1 : 1 ≤ i.val) (hi2 : i.val + 1 < n) (ω : Ω) :
    compActiveRoundoffSeq hn r ⟨4 * (i.val - 1) + 1, by omega⟩ ω = (r ω).delta i :=
  (comp4Branch_eq hn _ _ _ _ _ i (by dsimp; omega)).trans (by simp [Nat.add_mod])

@[simp, grind =] theorem compActiveRoundoffSeq_beta {Ω : Type*} {n : ℕ} (hn : 2 ≤ n)
    (r : Ω → CompRoundoff n) (i : Fin n) (hi1 : 1 ≤ i.val) (hi2 : i.val + 1 < n) (ω : Ω) :
    compActiveRoundoffSeq hn r ⟨4 * (i.val - 1) + 2, by omega⟩ ω = (r ω).beta i :=
  (comp4Branch_eq hn _ _ _ _ _ i (by dsimp; omega)).trans (by simp [Nat.add_mod])

section FiltrationMeasurability
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 2 ≤ n)
private lemma sm_mono {m : ℕ} {d : Fin m → Ω → ℝ} {hd : ∀ t, StronglyMeasurable (d t)} {a b : ℕ}
    {f : Ω → ℝ} (hf : StronglyMeasurable[roundoffFiltration d hd a] f) (h : a ≤ b := by omega) :
    StronglyMeasurable[roundoffFiltration d hd b] f := hf.mono ((roundoffFiltration d hd).mono h)
private lemma sm_add_mul {m : ℕ} {d : Fin m → Ω → ℝ} {hd : ∀ t, StronglyMeasurable (d t)}
    {k l p : ℕ} {a : ℝ} {f g : Ω → ℝ} (hf : StronglyMeasurable[roundoffFiltration d hd k] f)
    (hg : StronglyMeasurable[roundoffFiltration d hd l] g) (hk : k ≤ p := by omega)
    (hl : l ≤ p := by omega) :
    StronglyMeasurable[roundoffFiltration d hd p] (fun ω ↦ (a + f ω) * g ω) :=
  (stronglyMeasurable_const.add (sm_mono hf hk)).mul (sm_mono hg hl)
private lemma smAct {r : Ω → CompRoundoff n}
    (hd : ∀ t, StronglyMeasurable (compActiveRoundoffSeq hn r t)) {f : Ω → ℝ} {idx l : ℕ}
    (hidx : idx < 4 * n - 7) (hl : idx < l)
    (hf : ∀ ω, compActiveRoundoffSeq hn r ⟨idx, hidx⟩ ω = f ω) :
    StronglyMeasurable[roundoffFiltration (compActiveRoundoffSeq hn r) hd l] f :=
  (funext fun ω ↦ (hf ω).symm) ▸ stronglyMeasurable_roundoffFiltration_of_lt hd hl

/-- Active $\eta_i$ (`2 ≤ i.val`) is strongly measurable at level `4 * (i.val - 1)`. -/
theorem stronglyMeasurable_compActive_eta {r : Ω → CompRoundoff n}
    (hd : ∀ t : Fin (4 * n - 7), StronglyMeasurable (compActiveRoundoffSeq hn r t))
    (i : Fin n) (hi : 2 ≤ i.val) : StronglyMeasurable[roundoffFiltration
      (compActiveRoundoffSeq hn r) hd (4 * (i.val - 1))] (fun ω ↦ (r ω).eta i) :=
  smAct hn hd (by have := i.isLt; omega) (by omega) (compActiveRoundoffSeq_eta hn r i hi)

/-- Active $\sigma_i$ (`1 ≤ i.val`) is strongly measurable at level `4 * (i.val - 1) + 1`. -/
theorem stronglyMeasurable_compActive_sigma {r : Ω → CompRoundoff n}
    (hd : ∀ t : Fin (4 * n - 7), StronglyMeasurable (compActiveRoundoffSeq hn r t))
    (i : Fin n) (hi : 1 ≤ i.val) : StronglyMeasurable[roundoffFiltration
      (compActiveRoundoffSeq hn r) hd (4 * (i.val - 1) + 1)] (fun ω ↦ (r ω).sigma i) :=
  smAct hn hd (by have := i.isLt; omega) (by omega) (compActiveRoundoffSeq_sigma hn r i hi)

/-- Active $\delta_i$ (`1 ≤ i.val`, `i.val + 1 < n`) is measurable at `4 * (i.val - 1) + 2`. -/
theorem stronglyMeasurable_compActive_delta {r : Ω → CompRoundoff n}
    (hd : ∀ t : Fin (4 * n - 7), StronglyMeasurable (compActiveRoundoffSeq hn r t))
    (i : Fin n) (hi1 : 1 ≤ i.val) (hi2 : i.val + 1 < n) : StronglyMeasurable[roundoffFiltration
      (compActiveRoundoffSeq hn r) hd (4 * (i.val - 1) + 2)] (fun ω ↦ (r ω).delta i) :=
  smAct hn hd (by omega) (by omega) (compActiveRoundoffSeq_delta hn r i hi1 hi2)

/-- Active $\beta_i$ (`1 ≤ i.val`, `i.val + 1 < n`) is measurable at `4 * (i.val - 1) + 3`. -/
theorem stronglyMeasurable_compActive_beta {r : Ω → CompRoundoff n}
    (hd : ∀ t : Fin (4 * n - 7), StronglyMeasurable (compActiveRoundoffSeq hn r t))
    (i : Fin n) (hi1 : 1 ≤ i.val) (hi2 : i.val + 1 < n) : StronglyMeasurable[roundoffFiltration
      (compActiveRoundoffSeq hn r) hd (4 * (i.val - 1) + 3)] (fun ω ↦ (r ω).beta i) :=
  smAct hn hd (by omega) (by omega) (compActiveRoundoffSeq_beta hn r i hi1 hi2)

private lemma stronglyMeasurable_compChildErrors_aux (x : Fin n → ℝ) {r : Ω → CompRoundoff n}
    (hd : ∀ t, StronglyMeasurable (compActiveRoundoffSeq hn r t)) :
    ∀ m, 1 ≤ m → ∀ (hmn : m < n),
      let F := roundoffFiltration (compActiveRoundoffSeq hn r) hd; let i : Fin n := ⟨m, hmn⟩
      StronglyMeasurable[F (4 * (m - 1) - 1)] (fun ω ↦ compYDDot x (r ω) i) ∧
      StronglyMeasurable[F (4 * (m - 1))] (fun ω ↦ compSDDot x (r ω) i) ∧
      StronglyMeasurable[F (4 * (m - 1) + 1)] (fun ω ↦ compZDDot x (r ω) i) ∧
      (m + 1 < n → StronglyMeasurable[F (4 * (m - 1) + 2)] (fun ω ↦ compCDDot x (r ω) i))
  | 0, h, _ => by omega
  | 1, _, h1n =>
    let F := roundoffFiltration (compActiveRoundoffSeq hn r) hd; let i₁ : Fin n := ⟨1, h1n⟩
    have hi₁ : i₁.1 = 1 := rfl; have hσ := stronglyMeasurable_compActive_sigma hn hd i₁ rfl.le
    have hz : StronglyMeasurable[F 1] _ :=
      (funext fun ω ↦ compZDDot_one x (r ω) h1n) ▸ stronglyMeasurable_const.mul hσ
    ⟨(funext fun ω ↦ compYDDot_one x (r ω) h1n) ▸ stronglyMeasurable_const,
     (funext fun ω ↦ compSDDot_one x (r ω) h1n) ▸ stronglyMeasurable_const, hz, fun h12 ↦
      (funext fun ω ↦ compCDDot_one x (r ω) h1n) ▸ (sm_add_mul hz
        (stronglyMeasurable_compActive_delta hn hd i₁ rfl.le h12)).add
        (stronglyMeasurable_const.mul (sm_mono hσ))⟩
  | m + 2, _, hmn =>
    let F := roundoffFiltration (compActiveRoundoffSeq hn r) hd
    let i : Fin n := ⟨m + 2, hmn⟩; let p : Fin n := ⟨m + 1, Nat.lt_of_succ_lt hmn⟩
    have hi : i.1 = m + 2 := rfl; have hp : p.1 = m + 1 := rfl
    have ih := stronglyMeasurable_compChildErrors_aux x hd (m + 1) (by omega) p.2
    have hη := stronglyMeasurable_compActive_eta hn hd i (by omega)
    have hσ := stronglyMeasurable_compActive_sigma hn hd i (by omega)
    have hβp := stronglyMeasurable_compActive_beta hn hd p (by omega) hmn
    have hy : StronglyMeasurable[F (4 * (m + 1) - 1)] _ := (funext fun ω ↦ compYDDot_rec x
      (r ω) i (by omega)) ▸ (sm_mono (ih.2.2.2 hmn)).neg.mul
      (stronglyMeasurable_const.add (sm_mono hβp))
    have hs : StronglyMeasurable[F (4 * (m + 1))] _ := (funext fun ω ↦ compSDDot_step x (r ω)
      i (by omega)) ▸ (sm_mono ih.2.1).add (((sm_add_mul hy hη).sub ((sm_mono (ih.2.2.2
      hmn)).mul (sm_mono hβp))).sub (sm_add_mul ih.2.2.1
      (stronglyMeasurable_compActive_delta hn hd p (by omega) hmn)))
    have hz : StronglyMeasurable[F (4 * (m + 1) + 1)] _ := (funext fun ω ↦ compZDDot_rec x
      (r ω) i (by omega)) ▸ ((sm_add_mul hs hσ).add (sm_add_mul hy hη)).add (sm_mono hy)
    ⟨hy, hs, hz, fun hlt ↦ (funext fun ω ↦ compCDDot_rec x (r ω) i (by omega)) ▸
      (sm_add_mul hz (stronglyMeasurable_compActive_delta hn hd i (by omega) hlt)).add
      (sm_add_mul hs hσ)⟩

/-- Predictability of $\ddot{y}_k$ before $\eta_k$ (`1 ≤ i.val`). -/
theorem stronglyMeasurable_compYDDot (x : Fin n → ℝ) {r : Ω → CompRoundoff n}
    (hd : ∀ t : Fin (4 * n - 7), StronglyMeasurable (compActiveRoundoffSeq hn r t))
    (i : Fin n) (hi : 1 ≤ i.val) : StronglyMeasurable[roundoffFiltration
      (compActiveRoundoffSeq hn r) hd (4 * (i.val - 1) - 1)] (fun ω ↦ compYDDot x (r ω) i) :=
  (stronglyMeasurable_compChildErrors_aux hn x hd i.1 hi i.isLt).1

/-- Predictability of $\ddot{s}_k$ before $\sigma_k$ (`1 ≤ i.val`). -/
theorem stronglyMeasurable_compSDDot (x : Fin n → ℝ) {r : Ω → CompRoundoff n}
    (hd : ∀ t : Fin (4 * n - 7), StronglyMeasurable (compActiveRoundoffSeq hn r t))
    (i : Fin n) (hi : 1 ≤ i.val) : StronglyMeasurable[roundoffFiltration
      (compActiveRoundoffSeq hn r) hd (4 * (i.val - 1))] (fun ω ↦ compSDDot x (r ω) i) :=
  (stronglyMeasurable_compChildErrors_aux hn x hd i.1 hi i.isLt).2.1

/-- Predictability of $\ddot{z}_k$ before $\delta_k$ (`1 ≤ i.val`). -/
theorem stronglyMeasurable_compZDDot (x : Fin n → ℝ) {r : Ω → CompRoundoff n}
    (hd : ∀ t : Fin (4 * n - 7), StronglyMeasurable (compActiveRoundoffSeq hn r t))
    (i : Fin n) (hi : 1 ≤ i.val) : StronglyMeasurable[roundoffFiltration
      (compActiveRoundoffSeq hn r) hd (4 * (i.val - 1) + 1)] (fun ω ↦ compZDDot x (r ω) i) :=
  (stronglyMeasurable_compChildErrors_aux hn x hd i.1 hi i.isLt).2.2.1

/-- Predictability of $\ddot{c}_k$ before $\beta_k$ (`1 ≤ i.val`, `i.val + 1 < n`). -/
theorem stronglyMeasurable_compCDDot (x : Fin n → ℝ) {r : Ω → CompRoundoff n}
    (hd : ∀ t : Fin (4 * n - 7), StronglyMeasurable (compActiveRoundoffSeq hn r t))
    (i : Fin n) (hi1 : 1 ≤ i.val) (hi2 : i.val + 1 < n) : StronglyMeasurable[roundoffFiltration
      (compActiveRoundoffSeq hn r) hd (4 * (i.val - 1) + 2)] (fun ω ↦ compCDDot x (r ω) i) :=
  (stronglyMeasurable_compChildErrors_aux hn x hd i.1 hi1 i.isLt).2.2.2 hi2

end FiltrationMeasurability

/-- Predictable coefficients along `compActiveRoundoffSeq` realizing $\ddot{s}_k$. -/
def compSDDotCoeff {Ω : Type*} {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    (r : Ω → CompRoundoff n) : Fin (4 * n - 7) → Ω → ℝ := fun t ω ↦
  comp4Branch hn (fun i ↦ x i + compYDDot x (r ω) i) (fun _ ↦ 0)
    (fun i ↦ -(x i + compZDDot x (r ω) i)) (fun i ↦ -compCDDot x (r ω) i) t

theorem compSDDotCoeff_def {Ω : Type*} {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    (r : Ω → CompRoundoff n) :
    compSDDotCoeff hn x r = fun t ω ↦
      let i : Fin n := ⟨(t.val + 1) / 4 + 1, by omega⟩; let rem := (t.val + 1) % 4
      if rem = 0 then x i + compYDDot x (r ω) i else if rem = 1 then 0
      else if rem = 2 then -(x i + compZDDot x (r ω) i) else -compCDDot x (r ω) i := by rfl

/-- Predictable coefficients along `compActiveRoundoffSeq` realizing the forward error $e_n$. -/
def compForwardErrorCoeff {Ω : Type*} {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    (r : Ω → CompRoundoff n) : Fin (4 * n - 7) → Ω → ℝ := fun t ω ↦
  if t.val = 4 * (n - 2) then
    compPrefixSum x ⟨n - 1, by omega⟩ + compSDDot x (r ω) ⟨n - 1, by omega⟩
  else compSDDotCoeff hn x r t ω

theorem compForwardErrorCoeff_def {Ω : Type*} {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    (r : Ω → CompRoundoff n) :
    compForwardErrorCoeff hn x r = fun t ω ↦
      if t.val = 4 * (n - 2) then
        compPrefixSum x ⟨n - 1, by omega⟩ + compSDDot x (r ω) ⟨n - 1, by omega⟩
      else compSDDotCoeff hn x r t ω := by rfl

private lemma abs_compSDDotCoeff_le {Ω : Type*} {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    (r : Ω → CompRoundoff n) (t : Fin (4 * n - 7)) (ω : Ω) (Y Z C : Fin n → ℝ)
    (hY : |compYDDot x (r ω) ⟨(t.1 + 1) / 4 + 1, by omega⟩| ≤ Y ⟨(t.1 + 1) / 4 + 1, by omega⟩)
    (hZ : (t.1 + 1) % 4 = 2 →
      |compZDDot x (r ω) ⟨(t.1 + 1) / 4 + 1, by omega⟩| ≤ Z ⟨(t.1 + 1) / 4 + 1, by omega⟩)
    (hC : (t.1 + 1) % 4 = 3 →
      |compCDDot x (r ω) ⟨(t.1 + 1) / 4 + 1, by omega⟩| ≤ C ⟨(t.1 + 1) / 4 + 1, by omega⟩) :
    |compSDDotCoeff hn x r t ω| ≤
      comp4Branch hn (fun i ↦ |x i| + Y i) (fun _ ↦ 0) (fun i ↦ |x i| + Z i) C t := by
  rw [compSDDotCoeff_def]; dsimp only [comp4Branch]; split_ifs with _ _ h2
  exacts [(abs_add_le _ _).trans (add_le_add le_rfl hY), by rw [abs_zero],
    by rw [abs_neg]; exact (abs_add_le _ _).trans (add_le_add le_rfl (hZ h2)),
    by rw [abs_neg]; exact hC (by omega)]
private lemma stronglyMeasurable_compSDDotCoeff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 2 ≤ n) (x : Fin n → ℝ) {r : Ω → CompRoundoff n}
    (hd : ∀ t, StronglyMeasurable (compActiveRoundoffSeq hn r t)) (t : Fin (4 * n - 7)) :
    StronglyMeasurable[roundoffFiltration (compActiveRoundoffSeq hn r) hd t.1]
      (compSDDotCoeff hn x r t) := by
  let i : Fin n := ⟨(t.1 + 1) / 4 + 1, by omega⟩; have hi : i.1 = (t.1 + 1) / 4 + 1 := rfl
  rw [congrFun (compSDDotCoeff_def hn x r) t]; dsimp only; split_ifs
  exacts [stronglyMeasurable_const.add (sm_mono (stronglyMeasurable_compYDDot hn x hd i
    (by omega))), stronglyMeasurable_const, (stronglyMeasurable_const.add (sm_mono
    (stronglyMeasurable_compZDDot hn x hd i (by omega)))).neg,
    (sm_mono (stronglyMeasurable_compCDDot hn x hd i (by omega) (by omega))).neg]
private lemma stronglyMeasurable_compForwardErrorCoeff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 2 ≤ n) (x : Fin n → ℝ) {r : Ω → CompRoundoff n}
    (hd : ∀ t, StronglyMeasurable (compActiveRoundoffSeq hn r t)) (t : Fin (4 * n - 7)) :
    StronglyMeasurable[roundoffFiltration (compActiveRoundoffSeq hn r) hd t.1]
      (compForwardErrorCoeff hn x r t) := by
  rw [congrFun (compForwardErrorCoeff_def hn x r) t]; split_ifs with ht
  · exact ht ▸ stronglyMeasurable_const.add (sm_mono (stronglyMeasurable_compSDDot hn x hd
      ⟨n - 1, by omega⟩ (by dsimp; omega)) (by dsimp; omega))
  · exact stronglyMeasurable_compSDDotCoeff hn x hd t

/-- At step `4 * (k.val - 1) + 1` (`1 ≤ k.val`), `roundoffWeightedPartialSum` of
`compSDDotCoeff` equals $\ddot{s}_k$. -/
theorem roundoffWeightedPartialSum_compSDDotCoeff_eq {Ω : Type*} {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → ℝ) (r : Ω → CompRoundoff n) (k : Fin n) (hk : 1 ≤ k.val) (ω : Ω) :
    roundoffWeightedPartialSum (compActiveRoundoffSeq hn r) (compSDDotCoeff hn x r)
        (4 * (k.val - 1) + 1) ω = compSDDot x (r ω) k := by
  rw [roundoffWeightedPartialSum_eq_sum _ _ (by omega) (by have := k.2; omega)]
  by_cases hk1 : k.1 = 1
  · rw [filter_false_of_mem (fun _ _ ↦ by omega), sum_empty,
      show k = ⟨1, by omega⟩ from Fin.ext hk1, compSDDot_one]
  · rw [show (univ.filter fun t : Fin (4 * n - 7) ↦ t.1 + 1 < 4 * (k.1 - 1) + 1) =
        univ.filter fun t : Fin (4 * n - 7) ↦ t.1 < 4 * (k.1 - 1) by ext t; simp,
      sum_congr rfl fun t _ ↦ show compSDDotCoeff hn x r t ω * compActiveRoundoffSeq hn r t ω =
        comp4Branch hn (fun i ↦ (x i + compYDDot x (r ω) i) * (r ω).eta i) (fun _ ↦ 0)
          (fun i ↦ -(x i + compZDDot x (r ω) i) * (r ω).delta i)
          (fun i ↦ -compCDDot x (r ω) i * (r ω).beta i) t by
          dsimp [compSDDotCoeff, compActiveRoundoffSeq, comp4Branch]; split_ifs <;> ring,
      sum_comp4Branch_lt, compSDDot_rec x (r ω) k (by omega)]
    refine sum_congr rfl fun j hj ↦ ?_; have hj2 : 2 ≤ j.1 := (mem_filter.mp hj).2.1
    simp only [hj2, ↓reduceDIte]; ring

/-- At step `4 * n - 6`, `roundoffWeightedPartialSum` of `compForwardErrorCoeff` equals $e_n$. -/
theorem roundoffWeightedPartialSum_compForwardErrorCoeff_eq {Ω : Type*} {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → ℝ) (r : Ω → CompRoundoff n) (ω : Ω) :
    roundoffWeightedPartialSum (compActiveRoundoffSeq hn r) (compForwardErrorCoeff hn x r)
        (4 * n - 6) ω = compForwardError x (r ω) := by
  let last : Fin n := ⟨n - 1, by omega⟩; let tlast : Fin (4 * n - 7) := ⟨4 * (n - 2), by omega⟩
  have hlast : 1 ≤ last.1 := by dsimp [last]; omega
  rw [roundoffWeightedPartialSum_eq_sum _ _ (by omega) (by omega), filter_true_of_mem
      (s := Finset.univ) (fun t _ ↦ by have := t.2; omega), ← add_sum_erase _ _ (mem_univ tlast),
    show (∑ t ∈ univ.erase tlast,
        compForwardErrorCoeff hn x r t ω * compActiveRoundoffSeq hn r t ω) =
        roundoffWeightedPartialSum (compActiveRoundoffSeq hn r) (compSDDotCoeff hn x r)
          (4 * (last.1 - 1) + 1) ω by
      rw [roundoffWeightedPartialSum_eq_sum _ _ (by omega) (by omega)]
      refine sum_congr (by ext t; have := t.2; simp [tlast, last, Fin.ext_iff]; omega) fun t ht ↦
        ?_
      have hne : t.1 ≠ 4 * (n - 2) := by simp only [mem_filter] at ht; dsimp [last] at ht; omega
      simp [compForwardErrorCoeff_def, hne],
    roundoffWeightedPartialSum_compSDDotCoeff_eq hn x r last hlast ω,
    show compForwardErrorCoeff hn x r tlast ω = compPrefixSum x last + compSDDot x (r ω) last by
      simp [compForwardErrorCoeff_def, tlast, last],
    show tlast = ⟨4 * (last.1 - 1), by dsimp [last]; omega⟩ from
      Fin.ext (by dsimp [last, tlast]; omega), compActiveRoundoffSeq_sigma hn r last hlast,
    compForwardError_eq_compSDot_last x (r ω) (by omega), compSDot_eq x (r ω) last hlast]

private lemma compActive_abs_all {Ω : Type*} {n : ℕ} (hn : 2 ≤ n) (r : Ω → CompRoundoff n)
    (ω : Ω) {v : ℝ} (h : ∀ t : Fin (4 * n - 7), |compActiveRoundoffSeq hn r t ω| ≤ v) :
    (∀ i : Fin n, 2 ≤ i.1 → |(r ω).eta i| ≤ v) ∧ (∀ i : Fin n, 1 ≤ i.1 → |(r ω).sigma i| ≤ v) ∧
    (∀ i : Fin n, 1 ≤ i.1 → i.1 + 1 < n → |(r ω).delta i| ≤ v) ∧
    (∀ i : Fin n, 1 ≤ i.1 → i.1 + 1 < n → |(r ω).beta i| ≤ v) :=
  ⟨fun i hi ↦ (compActiveRoundoffSeq_eta hn r i hi ω).symm ▸ h _, fun i hi ↦
    (compActiveRoundoffSeq_sigma hn r i hi ω).symm ▸ h _, fun i h1 h2 ↦
    (compActiveRoundoffSeq_delta hn r i h1 h2 ω).symm ▸ h _, fun i h1 h2 ↦
    (compActiveRoundoffSeq_beta hn r i h1 h2 ω).symm ▸ h _⟩
private lemma compChildErrors_one_bounds {n : ℕ} (x : Fin n → ℝ) (r₀ : CompRoundoff n)
    {v : ℝ} (h1n : 1 < n) (hσ : |r₀.sigma ⟨1, h1n⟩| ≤ v)
    (hδ : 1 + 1 < n → |r₀.delta ⟨1, h1n⟩| ≤ v) : let i₁ : Fin n := ⟨1, h1n⟩
    let z₁ := v * |compPrefixSum x i₁|
    |compYDDot x r₀ i₁| ≤ 0 ∧ |compSDDot x r₀ i₁| ≤ 0 ∧ |compZDDot x r₀ i₁| ≤ z₁ ∧
    (1 + 1 < n → |compCDDot x r₀ i₁| ≤ v * (|x i₁| + z₁) + z₁) := by
  intro i₁ z₁; have hv := (abs_nonneg _).trans hσ
  have hz := (compZDDot_one x r₀ h1n).symm ▸ abs_mul_le' le_rfl hσ (abs_nonneg _)
  exact ⟨by rw [compYDDot_one, abs_zero], by rw [compSDDot_one, abs_zero], hz, fun h12 ↦
    (compCDDot_one x r₀ h1n).symm ▸ (abs_add_le _ _).trans (add_le_add (abs_add_mul_le (x i₁)
      hz (hδ h12) (by positivity)) (abs_mul_le' le_rfl hσ (abs_nonneg _)))⟩
private lemma compChildErrors_step_bounds {n : ℕ} (x : Fin n → ℝ) (r₀ : CompRoundoff n)
    {v C Z S : ℝ} (hC : 0 ≤ C) (hZ : 0 ≤ Z) (i : Fin n) (hi : 2 ≤ i.1)
    (hp : |compCDDot x r₀ ⟨i.1 - 1, by omega⟩| ≤ C ∧ |compZDDot x r₀ ⟨i.1 - 1, by omega⟩| ≤ Z ∧
      |compSDDot x r₀ ⟨i.1 - 1, by omega⟩| ≤ S) (hl : |r₀.eta i| ≤ v ∧ |r₀.sigma i| ≤ v ∧
      |r₀.beta ⟨i.1 - 1, by omega⟩| ≤ v ∧ |r₀.delta ⟨i.1 - 1, by omega⟩| ≤ v) :
    let Yi := C * (1 + v)
    |compYDDot x r₀ i| ≤ Yi ∧ |compSDDot x r₀ i| ≤ S + v * (|x i| + Yi) + v * C +
      v * (|x ⟨i.1 - 1, by omega⟩| + Z) ∧ ∀ {Si : ℝ}, 0 ≤ Si → |compSDDot x r₀ i| ≤ Si →
      let Zi := v * (|compPrefixSum x i| + Si) + v * (|x i| + Yi) + Yi
      |compZDDot x r₀ i| ≤ Zi ∧ (|r₀.delta i| ≤ v →
        |compCDDot x r₀ i| ≤ v * (|x i| + Zi) + v * (|compPrefixSum x i| + Si)) := by
  intro Yi; rcases hp with ⟨hCD, hZD, hSD⟩; rcases hl with ⟨hη, hσ, hβp, hδp⟩
  have hv := (abs_nonneg _).trans hη; have hY : 0 ≤ Yi := by positivity
  have hy : |compYDDot x r₀ i| ≤ Yi := (compYDDot_rec x r₀ i hi).symm ▸ by
    rw [neg_mul, abs_neg, abs_mul]
    exact mul_le_mul hCD ((abs_add_le 1 _).trans (by rw [abs_one]; linarith)) (abs_nonneg _) hC
  refine ⟨hy, (compSDDot_step x r₀ i hi).symm ▸ ((abs_add_le _ _).trans (add_le_add hSD
    ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_mul_le (x i) hy
    hη hY) (abs_mul_le' hCD hβp hC))) (abs_add_mul_le (x _) hZD hδp hZ))))).trans_eq (by ring),
    fun {Si} hS hsi ↦ ?_⟩
  have hz := (compZDDot_rec x r₀ i hi).symm ▸ (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (abs_add_mul_le (compPrefixSum x i) hsi hσ hS)
      (abs_add_mul_le (x i) hy hη hY))) hy)
  exact ⟨hz, fun hδi ↦ (compCDDot_rec x r₀ i hi).symm ▸ (abs_add_le _ _).trans (add_le_add
    (abs_add_mul_le (x i) hz hδi (by positivity))
    (abs_add_mul_le (compPrefixSum x i) hsi hσ hS))⟩
private def compUnifBound (M v : ℝ) (m : ℕ) : ℝ := (10 * (1 + v) ^ 4) ^ m * (v * M)
private lemma compUnifBound_spec {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) {v : ℝ} (hv : 0 ≤ v)
    {Ω : Type*} (r : Ω → CompRoundoff n) (ω : Ω)
    (ha : ∀ t, |compActiveRoundoffSeq hn r t ω| ≤ v) :
    ∀ m, 1 ≤ m → ∀ (hmn : m < n), let B := compUnifBound (∑ j, |x j|) v m; 0 ≤ B ∧
      |compYDDot x (r ω) ⟨m, hmn⟩| ≤ B ∧ |compSDDot x (r ω) ⟨m, hmn⟩| ≤ B ∧
      |compZDDot x (r ω) ⟨m, hmn⟩| ≤ B ∧ (m + 1 < n → |compCDDot x (r ω) ⟨m, hmn⟩| ≤ B)
  | 0, h, _ => by omega
  | 1, _, h1n => by
    set M := ∑ j, |x j|; let i₁ : Fin n := ⟨1, h1n⟩
    let ⟨_, hσ, hδ, _⟩ := compActive_abs_all hn r ω ha
    rcases compChildErrors_one_bounds x (r ω) h1n (hσ i₁ rfl.le) (hδ i₁ rfl.le) with
      ⟨hy, hs, hz, hc⟩
    have hM : 0 ≤ M := sum_nonneg fun _ _ ↦ abs_nonneg _
    have hx : v * |x i₁| ≤ v * M := mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun j ↦ |x j|) (fun _ _ ↦ abs_nonneg _) (mem_univ i₁)) hv
    have hs1 : v * |compPrefixSum x i₁| ≤ v * M :=
      mul_le_mul_of_nonneg_left (abs_compPrefixSum_le_sum_abs x i₁) hv
    have hle : (2 + v) * (v * M) ≤ compUnifBound M v 1 := by
      dsimp [compUnifBound]; rw [pow_one]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg v, sq_nonneg (1 + v)])
        (by positivity)
    have hB : 0 ≤ compUnifBound M v 1 := by dsimp [compUnifBound]; positivity
    exact ⟨hB, hy.trans hB, hs.trans hB, hz.trans (by nlinarith [mul_nonneg hv hM]),
      fun h12 ↦ (hc h12).trans (by nlinarith [mul_nonneg hv hM])⟩
  | m + 2, _, hmn => by
    set M := ∑ j, |x j|; let i : Fin n := ⟨m + 2, hmn⟩; let p : Fin n := ⟨m + 1, by omega⟩
    have hi : i.1 = m + 2 := rfl; have hp : p.1 = m + 1 := rfl
    rcases compUnifBound_spec hn x hv r ω ha (m + 1) (by omega) p.2 with ⟨hb, _, ihs, ihz, ihc⟩
    rcases compActive_abs_all hn r ω ha with ⟨hη, hσ, hδ, hβ⟩
    rcases compChildErrors_step_bounds x (r ω) hb hb i (by omega) ⟨ihc hmn, ihz, ihs⟩
      ⟨hη i (by omega), hσ i (by omega), hβ p (by omega) hmn, hδ p (by omega) hmn⟩ with
      ⟨hy, hs, hzc⟩
    have hp' : (⟨i.1 - 1, by omega⟩ : Fin n) = p := rfl; rw [hp'] at hs
    have hM : 0 ≤ M := sum_nonneg fun _ _ ↦ abs_nonneg _; have hsq := sq_nonneg v
    have h1v := sq_nonneg (1 + v); set b := compUnifBound M v (m + 1)
    have hx' q : v * |x q| ≤ v * M := mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun j ↦ |x j|) (fun _ _ ↦ abs_nonneg _) (mem_univ q)) hv
    have hsM' : v * |compPrefixSum x i| ≤ v * M :=
      mul_le_mul_of_nonneg_left (abs_compPrefixSum_le_sum_abs x i) hv
    have hvb : v * M ≤ b := le_mul_of_one_le_left (mul_nonneg hv hM) (one_le_pow₀ (by nlinarith))
    have hS : |compSDDot x (r ω) i| ≤ 3 * (1 + v) ^ 2 * b := by
      have := hx' i; have := hx' p; nlinarith [mul_nonneg hv hb]
    rcases hzc (by positivity) hS with ⟨hz, hc⟩
    have hm {c : ℝ} (hcK : c ≤ 10 * (1 + v) ^ 4) : c * b ≤ compUnifBound M v (m + 2) :=
      (mul_le_mul_of_nonneg_right hcK hb).trans_eq (by dsimp [compUnifBound, b]; ring)
    refine ⟨by dsimp [compUnifBound]; positivity, (hy.trans_eq (mul_comm _ _)).trans
      (hm (by nlinarith)), hS.trans (hm (by nlinarith)), hz.trans (le_trans (by
      have := hx' i; nlinarith [mul_nonneg hv hb, mul_nonneg h1v hb]) (hm (c := 5 * (1 + v) ^ 3)
      (by nlinarith))), fun hl ↦ (hc (hδ i (by omega) hl)).trans (le_trans (by
      have := hx' i; nlinarith [mul_nonneg hv hb, mul_nonneg h1v hb]) (hm (c := 10 * (1 + v) ^ 4)
      (by nlinarith)))⟩
private lemma ae_abs_compActive_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 2 ≤ n) {r : Ω → CompRoundoff n} {u : ℝ}
    (hr : IsMeanIndepRoundoffSeq P (compActiveRoundoffSeq hn r) u) :
    ∀ᵐ ω ∂P, ∀ t : Fin (4 * n - 7), |compActiveRoundoffSeq hn r t ω| ≤ max u 0 :=
  Filter.eventually_all.mpr fun t ↦ (hr.abs_le t).mono fun _ hω ↦ hω.trans (le_max_left u 0)
private lemma ae_abs_compSDDotCoeff_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) {r : Ω → CompRoundoff n} {u : ℝ}
    (hr : IsMeanIndepRoundoffSeq P (compActiveRoundoffSeq hn r) u) :
    ∃ C : Fin (4 * n - 7) → ℝ, ∀ t, ∀ᵐ ω ∂P, |compSDDotCoeff hn x r t ω| ≤ C t := by
  let B (i : Fin n) := compUnifBound (∑ j, |x j|) (max u 0) i.1
  refine ⟨fun t ↦ |x ⟨(t.1 + 1) / 4 + 1, by omega⟩| + B ⟨(t.1 + 1) / 4 + 1, by omega⟩,
    fun t ↦ (ae_abs_compActive_le hn hr).mono fun ω hω ↦ ?_⟩
  have hbd := compUnifBound_spec hn x (le_max_right u 0) r ω hω ((t.1 + 1) / 4 + 1)
    (by omega) (by omega)
  refine (abs_compSDDotCoeff_le hn x r t ω B B B hbd.2.1 (fun _ ↦ hbd.2.2.2.1)
    (fun h3 ↦ hbd.2.2.2.2 (by omega))).trans ?_
  dsimp only [comp4Branch]; split_ifs
  exacts [le_rfl, add_nonneg (abs_nonneg _) hbd.1, le_rfl,
    le_add_of_nonneg_of_le (abs_nonneg _) le_rfl]

/-- **Martingale property for $\ddot{s}_k$** (`2 ≤ k.val`): partial sums of `compSDDotCoeff`
form a 1-indexed sequence martingale of length `4 * (k.val - 1) + 1`. -/
theorem isSeqMartingale_compSDDot {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) {r : Ω → CompRoundoff n} {u : ℝ}
    (hr : IsMeanIndepRoundoffSeq P (compActiveRoundoffSeq hn r) u) (k : Fin n) (hk : 2 ≤ k.val) :
    IsSeqMartingale P (roundoffSeqInput (compActiveRoundoffSeq hn r))
      (roundoffWeightedPartialSum (compActiveRoundoffSeq hn r) (compSDDotCoeff hn x r))
      (4 * (k.val - 1) + 1) := by
  obtain ⟨C, hC⟩ := ae_abs_compSDDotCoeff_bdd hn x hr
  obtain ⟨hX, hadp, hint, hce⟩ := (isSeqMartingale_iff _ _ _ _).mp
    (hr.toMixed.isSeqMartingale_weightedPartialSum
      (stronglyMeasurable_compSDDotCoeff hn x hr.stronglyMeasurable) hC)
  have hle : 4 * (k.1 - 1) + 1 ≤ (4 * n - 7) + 1 := by have := k.2; omega
  exact (isSeqMartingale_iff _ _ _ _).mpr ⟨hX, fun _ h1 hj ↦ hadp _ h1 (hj.trans hle),
    fun _ h1 hj ↦ hint _ h1 (hj.trans hle), fun _ h1 hj ↦ hce _ h1 (hj.trans hle)⟩

/-- **Martingale property for $e_n$**: partial sums of `compForwardErrorCoeff` form a
1-indexed sequence martingale of length `4 * n - 6` ending at `compForwardError x (r ·)`. -/
theorem isSeqMartingale_compForwardError {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) {r : Ω → CompRoundoff n} {u : ℝ}
    (hr : IsMeanIndepRoundoffSeq P (compActiveRoundoffSeq hn r) u) :
    IsSeqMartingale P (roundoffSeqInput (compActiveRoundoffSeq hn r))
      (roundoffWeightedPartialSum (compActiveRoundoffSeq hn r) (compForwardErrorCoeff hn x r))
      (4 * n - 6) := by
  obtain ⟨C_s, hC_s⟩ := ae_abs_compSDDotCoeff_bdd hn x hr; let last : Fin n := ⟨n - 1, by omega⟩
  refine (show (4 * n - 7) + 1 = 4 * n - 6 by omega) ▸
    hr.toMixed.isSeqMartingale_weightedPartialSum (stronglyMeasurable_compForwardErrorCoeff hn x
      hr.stronglyMeasurable) (C := fun t ↦ if t.1 = 4 * (n - 2) then
      |compPrefixSum x last| + compUnifBound (∑ j, |x j|) (max u 0) (n - 1) else C_s t) fun t ↦ ?_
  by_cases ht : t.1 = 4 * (n - 2)
  · exact (ae_abs_compActive_le hn hr).mono fun ω hω ↦ by
      have hbd := compUnifBound_spec hn x (le_max_right u 0) r ω hω (n - 1) (by omega) last.2
      simpa [compForwardErrorCoeff_def, ht] using (abs_add_le _ _).trans (add_le_add le_rfl
        hbd.2.2.1)
  · exact (hC_s t).mono fun ω hω ↦ by simpa [compForwardErrorCoeff_def, ht] using hω

/-! ### 2. Simultaneous child-error concentration (Lemma 4.4) -/

private lemma abs_compSDDot_one_le {n : ℕ} (x : Fin n → ℝ) (r₀ : CompRoundoff n) (u η : ℝ)
    {i : Fin n} (hi : i.1 = 1) : |compSDDot x r₀ i| ≤ compSBound x u η i := by
  rw [show i = ⟨1, by omega⟩ from Fin.ext hi, compSDDot_one, compSBound_one, abs_zero]
private lemma compChildErrors_le_bounds_of_prefix {Ω : Type*} {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → ℝ) {u η : ℝ} (hu : 0 ≤ u) (r : Ω → CompRoundoff n) (ω : Ω)
    (hact : ∀ t : Fin (4 * n - 7), |compActiveRoundoffSeq hn r t ω| ≤ u) :
    ∀ m, 1 ≤ m → ∀ (hmn : m < n),
      (∀ j : Fin n, 2 ≤ j.1 → j.1 < m → |compSDDot x (r ω) j| ≤ compSBound x u η j) →
      |compYDDot x (r ω) ⟨m, hmn⟩| ≤ compYBound x u η ⟨m, hmn⟩ ∧
      (|compSDDot x (r ω) ⟨m, hmn⟩| ≤ compSBound x u η ⟨m, hmn⟩ →
        |compZDDot x (r ω) ⟨m, hmn⟩| ≤ compZBound x u η ⟨m, hmn⟩ ∧
        (m + 1 < n → |compCDDot x (r ω) ⟨m, hmn⟩| ≤ compCBound x u η ⟨m, hmn⟩))
  | 0, h, _, _ => by omega
  | 1, _, h1n, _ => let ⟨_, hσ, hδ, _⟩ := compActive_abs_all hn r ω hact
    let h := compChildErrors_one_bounds x (r ω) h1n (hσ ⟨1, h1n⟩ rfl.le) (hδ ⟨1, h1n⟩ rfl.le)
    ⟨compYBound_one x u η h1n ▸ h.1, fun _ ↦ ⟨compZBound_one x u η h1n ▸ h.2.2.1, fun h12 ↦
      compCBound_one x u η h1n ▸ compZBound_one x u η h1n ▸ h.2.2.2 h12⟩⟩
  | m + 2, _, hmn, hprev => by
    let i : Fin n := ⟨m + 2, hmn⟩; let p : Fin n := ⟨m + 1, Nat.lt_of_succ_lt hmn⟩
    have hi : i.1 = m + 2 := rfl; have hp : p.1 = m + 1 := rfl
    have hps := if h1 : p.1 = 1 then abs_compSDDot_one_le x (r ω) u η h1
      else hprev p (by omega) (by omega)
    have ih := (compChildErrors_le_bounds_of_prefix hn x hu r ω hact (m + 1) (by omega) p.2
      fun j hj1 hj2 ↦ hprev j hj1 (by omega)).2 hps
    let ⟨hη, hσ, hδ, hβ⟩ := compActive_abs_all hn r ω hact
    rcases compChildErrors_step_bounds x (r ω) (compCBound_nonneg x hu η p)
      (compZBound_nonneg x hu η p) i (by omega) ⟨ih.2 hmn, ih.1, hps⟩ ⟨hη i (by omega),
      hσ i (by omega), hβ p (by omega) hmn, hδ p (by omega) hmn⟩ with ⟨hy, _, hzc⟩
    rw [show p = ⟨i.1 - 1, by omega⟩ from rfl, ← compYBound_rec x u η i (by omega)] at hy hzc
    exact ⟨hy, fun hsi ↦ let ⟨hz, hc⟩ := hzc (compSBound_nonneg x hu η i) hsi
      ⟨compZBound_rec x u η i (by omega) ▸ hz, fun hl ↦ (compZBound_rec x u η i (by omega) ▸
        hc (hδ i (by omega) hl)).trans_eq (compCBound_rec x u η i (by omega)).symm⟩⟩
private def compSDDotBound {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (u η : ℝ) (k : Fin n)
    (t : Fin (4 * n - 7)) : ℝ :=
  if t.1 < 4 * (k.1 - 1) then comp4Branch hn (fun i ↦ |x i| + compYBound x u η i)
    (fun _ ↦ 0) (fun i ↦ |x i| + compZBound x u η i) (compCBound x u η) t else 0
private lemma compSDDotBound_nonneg {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (η : ℝ) (k : Fin n) (t : Fin (4 * n - 7)) : 0 ≤ compSDDotBound hn x u η k t := by
  dsimp only [compSDDotBound, comp4Branch]; split_ifs
  exacts [add_nonneg (abs_nonneg _) (compYBound_nonneg x hu η _), le_rfl,
    add_nonneg (abs_nonneg _) (compZBound_nonneg x hu η _), compCBound_nonneg x hu η _, le_rfl]
private lemma sum_compSDDotBound_sq {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (u η : ℝ) (k : Fin n) :
    (∑ t : Fin (4 * n - 7), compSDDotBound hn x u η k t ^ 2) =
      ∑ j : Fin n with 2 ≤ j.1 ∧ j.1 ≤ k.1, compRBound x u η j ^ 2 := by
  rw [show (∑ t : Fin (4 * n - 7), compSDDotBound hn x u η k t ^ 2) =
      ∑ t : Fin (4 * n - 7) with t.1 < 4 * (k.1 - 1), comp4Branch hn
        (fun i ↦ (|x i| + compYBound x u η i) ^ 2) (fun _ ↦ 0)
        (fun i ↦ (|x i| + compZBound x u η i) ^ 2) (fun i ↦ compCBound x u η i ^ 2) t by
    rw [sum_filter]; refine sum_congr rfl fun t _ ↦ ?_
    dsimp [compSDDotBound, comp4Branch]; split_ifs <;> ring, sum_comp4Branch_lt]
  refine sum_congr rfl fun j hj ↦ ?_; have hj2 := (mem_filter.mp hj).2.1
  simp only [hj2, ↓reduceDIte, compRBound_sq_of_two_le x u η j hj2]; ring

/-- **Simultaneous child-error bound (Lemma 4.4, active variables through $\sigma_n$)**: under
`IsMeanIndepRoundoffSeq P (compActiveRoundoffSeq hn r) u` (`0 ≤ u`, `0 < η < 1`), all bounds
$|\ddot{y}_k| \le Y_k$, $|\ddot{s}_k| \le S_k$, $|\ddot{z}_k| \le Z_k$ ($2 \le k \le n$) and
$|\ddot{c}_k| \le C_k$ ($2 \le k \le n - 1$) hold simultaneously with probability `≥ 1 - η`. -/
theorem measureReal_forall_compChildError_le_of_lt_last
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) {r : Ω → CompRoundoff n} {u η : ℝ}
    (hu : 0 ≤ u) (hη0 : 0 < η) (hη1 : η < 1)
    (hr : IsMeanIndepRoundoffSeq P (compActiveRoundoffSeq hn r) u) :
    1 - η ≤ P.real {ω | ∀ i : Fin n, 1 ≤ i.val →
      |compYDDot x (r ω) i| ≤ compYBound x u η i ∧
      |compSDDot x (r ω) i| ≤ compSBound x u η i ∧
      |compZDDot x (r ω) i| ≤ compZBound x u η i ∧
      (i.val + 1 < n → |compCDDot x (r ω) i| ≤ compCBound x u η i)} := by
  let d := compActiveRoundoffSeq hn r; let hd := hr.stronglyMeasurable
  let F := roundoffFiltration d hd; let AE := {ω | ∀ t : Fin (4 * n - 7), |d t ω| ≤ u}
  let G := {ω | ∀ i : Fin n, 1 ≤ i.1 → |compYDDot x (r ω) i| ≤ compYBound x u η i ∧
    |compSDDot x (r ω) i| ≤ compSBound x u η i ∧ |compZDDot x (r ω) i| ≤ compZBound x u η i ∧
    (i.1 + 1 < n → |compCDDot x (r ω) i| ≤ compCBound x u η i)}
  have hAE0 : P.real AEᶜ = 0 := by rw [measureReal_def, Set.compl_ofPred,
    ae_iff.mp (Filter.eventually_all.mpr hr.abs_le), ENNReal.toReal_zero]
  let ms {f : Ω → ℝ} {l : ℕ} (h : StronglyMeasurable[F l] f) (b : ℝ) :=
    measurableSet_le (h.mono (F.le _)).norm.measurable (measurable_const (a := b))
  have hG_meas : MeasurableSet G := by
    simp only [G, Set.ofPred_forall, Set.ofPred_and]; exact .iInter fun i ↦ .iInter fun hi ↦
      (ms (stronglyMeasurable_compYDDot hn x hd i hi) _).inter <|
        (ms (stronglyMeasurable_compSDDot hn x hd i hi) _).inter <|
        (ms (stronglyMeasurable_compZDDot hn x hd i hi) _).inter <|
        .iInter fun h2 ↦ ms (stronglyMeasurable_compCDDot hn x hd i hi h2) _
  let S_step := univ.filter fun k : Fin n ↦ 2 ≤ k.1
  let B (k : Fin n) := {ω | ω ∈ AE ∧ (∀ j : Fin n, 2 ≤ j.1 → j.1 < k.1 →
    |compSDDot x (r ω) j| ≤ compSBound x u η j) ∧ compSBound x u η k < |compSDDot x (r ω) k|}
  have hGc : Gᶜ ⊆ AEᶜ ∪ ⋃ k ∈ S_step, B k := fun ω hω ↦ by
    by_cases hae : ω ∈ AE; swap; · exact Or.inl hae
    let bad := univ.filter fun k : Fin n ↦ 2 ≤ k.1 ∧ compSBound x u η k < |compSDDot x (r ω) k|
    by_cases hne : bad.Nonempty
    · have hk₀ := (mem_filter.mp (min'_mem bad hne)).2
      exact Or.inr <| mem_biUnion (mem_filter.mpr ⟨mem_univ _, hk₀.1⟩) ⟨hae, fun j hj1 hjlt ↦
        not_lt.mp fun hlt ↦ not_le_of_gt hjlt (min'_le bad j (mem_filter.mpr
          ⟨mem_univ _, hj1, hlt⟩)), hk₀.2⟩
    · have hno j (hj : 2 ≤ j.1) := not_lt.mp fun hgt ↦
        hne ⟨j, mem_filter.mpr ⟨mem_univ _, hj, hgt⟩⟩
      refine absurd (fun i hi ↦ ?_) hω
      have hsi := if h1 : i.1 = 1 then abs_compSDDot_one_le x (r ω) u η h1 else hno i (by omega)
      have hpf := compChildErrors_le_bounds_of_prefix hn x hu r ω hae i.1 hi i.2
        fun j hj _ ↦ hno j hj
      exact ⟨hpf.1, hsi, hpf.2 hsi⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); let δ' := η / n
  have hδ0 : 0 < δ' := div_pos hη0 hn_pos
  have hB : ∀ k ∈ S_step, P.real (B k) ≤ δ' := fun k hk ↦ by
    have := (mem_filter.mp hk).2; let A (t : Fin (4 * n - 7)) (ω : Ω) :=
      if t.1 < 4 * (k.1 - 1) then compSDDotCoeff hn x r t ω else 0
    refine (measureReal_mono ?_).trans (hr.measureReal_good_inter_abs_sum_gt_le hu (A := A)
      (fun t ↦ by
        dsimp only [A]; split_ifs
        exacts [stronglyMeasurable_compSDDotCoeff hn x hd t, stronglyMeasurable_const])
      (compSDDotBound_nonneg hn x hu η k) hδ0
      ((div_le_self hη0.le (Nat.one_le_cast.mpr (by omega))).trans_lt hη1))
    rintro ω ⟨hae, hprev, hgt⟩; refine ⟨fun t ↦ ?_, ?_⟩
    · dsimp only [A, compSDDotBound]; split_ifs with hlt
      · let i : Fin n := ⟨(t.1 + 1) / 4 + 1, by omega⟩
        have hi : i.1 = (t.1 + 1) / 4 + 1 := rfl
        have hbd := compChildErrors_le_bounds_of_prefix hn x hu r ω hae i.1 (by omega) i.2
          fun j hj1 hjl ↦ hprev j hj1 (by omega)
        have hsi : (t.1 + 1) % 4 ≠ 0 → |compSDDot x (r ω) i| ≤ compSBound x u η i := fun _ ↦
          if h1 : i.1 = 1 then abs_compSDDot_one_le x (r ω) u η h1
          else hprev i (by omega) (by omega)
        exact abs_compSDDotCoeff_le hn x r t ω _ _ _ hbd.1 (fun _ ↦ (hbd.2 (hsi (by omega))).1)
          (fun _ ↦ (hbd.2 (hsi (by omega))).2 (by have := k.2; omega))
      · rw [abs_zero]
    · rwa [show (∑ t, A t ω * d t ω) = compSDDot x (r ω) k by
          rw [← roundoffWeightedPartialSum_compSDDotCoeff_eq hn x r k (by omega) ω,
            roundoffWeightedPartialSum_eq_sum _ _ (by omega) (by have := k.2; omega), sum_filter]
          exact sum_congr rfl fun t _ ↦ by
            dsimp only [A]; split_ifs <;> first | rfl | omega | rw [zero_mul],
        show u * Real.sqrt (∑ t, compSDDotBound hn x u η k t ^ 2) * azumaFactor δ' =
          compSBound x u η k by
          rw [sum_compSDDotBound_sq, compSBound_eq_sqrt_sum_compRBound_sq, azumaFactor_def,
            lambdaParam_def, show (2 : ℝ) / δ' = 2 * n / η by dsimp [δ']; field_simp [hn_pos.ne']]
          ring]
  have hGc_le : P.real Gᶜ ≤ η := (measureReal_mono hGc (measure_ne_top P _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add hAE0.le
      (measureReal_biUnion_finset_le _ _)).trans (by
        rw [zero_add]; refine (sum_le_sum hB).trans ?_; rw [sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_univ S_step).trans_eq
          (Fintype.card_fin n))) hδ0.le).trans_eq (mul_div_cancel₀ η hn_pos.ne'))))
  change 1 - η ≤ P.real G; linarith [probReal_compl_eq_one_sub (μ := P) hG_meas]

/-- **Simultaneous child-error bound (Lemma 4.4, full range $2 \le k \le n$)**: adding
`|(r ω).delta ⟨n - 1, _⟩| ≤ u` a.s., all four bounds $|\ddot{y}_k| \le Y_k$, $|\ddot{s}_k| \le
S_k$, $|\ddot{z}_k| \le Z_k$, $|\ddot{c}_k| \le C_k$ hold simultaneously for $2 \le k \le n$
with probability at least `1 - η`. -/
theorem measureReal_forall_compChildError_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) {r : Ω → CompRoundoff n} {u η : ℝ}
    (hu : 0 ≤ u) (hη0 : 0 < η) (hη1 : η < 1)
    (hr : IsMeanIndepRoundoffSeq P (compActiveRoundoffSeq hn r) u)
    (hδ_last : ∀ᵐ ω ∂P, |(r ω).delta ⟨n - 1, by omega⟩| ≤ u) :
    1 - η ≤ P.real {ω | ∀ i : Fin n, 1 ≤ i.val →
      |compYDDot x (r ω) i| ≤ compYBound x u η i ∧
      |compSDDot x (r ω) i| ≤ compSBound x u η i ∧
      |compZDDot x (r ω) i| ≤ compZBound x u η i ∧
      |compCDDot x (r ω) i| ≤ compCBound x u η i} := by
  let last : Fin n := ⟨n - 1, by omega⟩
  have hσ : ∀ᵐ ω ∂P, |(r ω).sigma last| ≤ u := (hr.abs_le ⟨4 * (last.1 - 1), by
    dsimp [last]; omega⟩).mono fun ω hω ↦ (compActiveRoundoffSeq_sigma hn r last
      (by dsimp [last]; omega) ω) ▸ hω
  let G := {ω | ∀ i : Fin n, 1 ≤ i.1 → |compYDDot x (r ω) i| ≤ compYBound x u η i ∧
    |compSDDot x (r ω) i| ≤ compSBound x u η i ∧ |compZDDot x (r ω) i| ≤ compZBound x u η i ∧
    |compCDDot x (r ω) i| ≤ compCBound x u η i}
  let AE_last := {ω | |(r ω).sigma last| ≤ u ∧ |(r ω).delta last| ≤ u}
  have hnull : P.real AE_lastᶜ = 0 := by
    rw [measureReal_def, Set.compl_ofPred, ae_iff.mp (hσ.and hδ_last), ENNReal.toReal_zero]
  refine (measureReal_forall_compChildError_le_of_lt_last hn x hu hη0 hη1 hr).trans
    ((measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans
      ((measureReal_union_le G AE_lastᶜ).trans_eq (by rw [hnull, add_zero])))
  by_cases hl : ω ∈ AE_last; swap; · exact Or.inr hl
  refine Or.inl fun i hi ↦ ?_; rcases hω i hi with ⟨hy, hs, hz, hclt⟩
  refine ⟨hy, hs, hz, ?_⟩; by_cases hi2 : i.1 + 1 < n; · exact hclt hi2
  obtain rfl : i = last := Fin.ext (by dsimp [last]; omega)
  rw [compCDDot_eq_of_one_le x (r ω) last hi, compCBound_eq_of_one_le x u η last hi]
  exact (abs_add_le _ _).trans (add_le_add (abs_add_mul_le (x last) hz hl.2
    (compZBound_nonneg x hu η last)) (abs_add_mul_le (compPrefixSum x last) hs hl.1
    (compSBound_nonneg x hu η last)))

/-! ### 3. Child-error probabilistic forward-error bound (Theorem 4.5) and counterexample -/

/-- **Theorem 4.5 (, repaired with `|s_n|`)**: under
`IsMeanIndepRoundoffSeq P (compActiveRoundoffSeq hn r) u` (`2 ≤ n`, `0 ≤ u`, `0 < η < 1`,
`0 < δ < 1 - η`), with probability at least `1 - (δ + η)`,
$|e_n| \le u\sqrt{2\ln(2/\delta)}\sqrt{(|s_n| + S_n)^2 + \sum_{j=3}^n R_j^2}$. -/
theorem measureReal_abs_compForwardError_le_childBound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) {r : Ω → CompRoundoff n} {u η δ : ℝ}
    (hu : 0 ≤ u) (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 - η)
    (hr : IsMeanIndepRoundoffSeq P (compActiveRoundoffSeq hn r) u) :
    1 - (δ + η) ≤ P.real {ω | |compForwardError x (r ω)| ≤
      u * azumaFactor δ * Real.sqrt
        ((|compPrefixSum x ⟨n - 1, by omega⟩| + compSBound x u η ⟨n - 1, by omega⟩) ^ 2 +
          ∑ j : Fin n with 2 ≤ j.val, compRBound x u η j ^ 2)} := by
  let d := compActiveRoundoffSeq hn r; let last : Fin n := ⟨n - 1, by omega⟩
  let A := compForwardErrorCoeff hn x r; let tlast : Fin (4 * n - 7) := ⟨4 * (n - 2), by omega⟩
  let C (t : Fin (4 * n - 7)) : ℝ := if t.1 = 4 * (n - 2) then
    |compPrefixSum x last| + compSBound x u η last else compSDDotBound hn x u η last t
  have hC_nn t : 0 ≤ C t := by
    dsimp only [C]; split_ifs
    exacts [add_nonneg (abs_nonneg _) (compSBound_nonneg x hu η last),
      compSDDotBound_nonneg hn x hu η last t]
  have hgood : 1 - η ≤ P.real {ω | ∀ t, |A t ω| ≤ C t} :=
    (measureReal_forall_compChildError_le_of_lt_last hn x hu hη0 hη1 hr).trans
      (measureReal_mono fun ω hω t ↦ by
        dsimp only [A, C]; rw [compForwardErrorCoeff_def]; dsimp only; split_ifs with ht
        · exact (abs_add_le _ _).trans (add_le_add le_rfl (hω last (by dsimp [last]; omega)).2.1)
        · let i : Fin n := ⟨(t.1 + 1) / 4 + 1, by omega⟩; have hb := hω i (by dsimp [i]; omega)
          dsimp only [compSDDotBound]; rw [ite_eq_left (by dsimp [last]; omega)]
          exact abs_compSDDotCoeff_le hn x r t ω _ _ _ hb.1 (fun _ ↦ hb.2.2.1)
            (fun h3 ↦ hb.2.2.2 (by dsimp [i] at h3 ⊢; omega)))
  have hsum_C : (∑ t, C t ^ 2) = (|compPrefixSum x last| + compSBound x u η last) ^ 2 +
      ∑ j : Fin n with 2 ≤ j.1, compRBound x u η j ^ 2 := by
    have h0 : compSDDotBound hn x u η last tlast = 0 := ite_eq_right (by dsimp [tlast, last]; omega)
    have hsub : (∑ t ∈ univ.erase tlast, C t ^ 2) =
        ∑ t ∈ univ.erase tlast, compSDDotBound hn x u η last t ^ 2 := sum_congr rfl fun t ht ↦ by
      simp [C, Fin.val_ne_of_ne (by simpa [tlast] using ne_of_mem_erase ht)]
    rw [← add_sum_erase _ _ (mem_univ tlast), show C tlast = |compPrefixSum x last| +
        compSBound x u η last by simp [C, tlast], hsub, ← zero_add (∑ t ∈ univ.erase tlast, _),
      ← zero_pow two_ne_zero, ← h0, add_sum_erase univ
        (fun t ↦ compSDDotBound hn x u η last t ^ 2) (mem_univ tlast), sum_compSDDotBound_sq]
    congr 2; ext j; simp only [mem_filter, Finset.mem_univ, true_and]
    exact and_iff_left (Nat.le_sub_one_of_lt j.2)
  refine (hr.measureReal_abs_sum_le_of_good hu (stronglyMeasurable_compForwardErrorCoeff hn x
    hr.stronglyMeasurable) hC_nn hδ0 (by linarith) hgood).trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢; rw [← roundoffWeightedPartialSum_top d A ω,
    ← show 4 * n - 6 = (4 * n - 7) + 1 by omega,
    roundoffWeightedPartialSum_compForwardErrorCoeff_eq, hsum_C] at hω
  exact hω.trans_eq (by ring)

private abbrev fairB : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
private def radVal (u : ℝ) (b : Bool) : ℝ := if b then u else -u
private def radRoundoff {n : ℕ} (hn : 2 ≤ n) (u : ℝ) (ω : Fin (4 * n - 7) → Bool) :
    CompRoundoff n :=
  let d t := radVal u (ω t)
  { eta := fun i ↦ if _ : 2 ≤ i.1 then d ⟨4 * (i.1 - 1) - 1, by omega⟩ else 0
    sigma := fun i ↦ if _ : 1 ≤ i.1 then d ⟨4 * (i.1 - 1), by omega⟩ else 0
    delta := fun i ↦ if _ : 1 ≤ i.1 ∧ i.1 + 1 < n then d ⟨4 * (i.1 - 1) + 1, by omega⟩ else 0
    beta := fun i ↦ if _ : 1 ≤ i.1 ∧ i.1 + 1 < n then d ⟨4 * (i.1 - 1) + 2, by omega⟩ else 0 }
private lemma radRoundoff_spec {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : 0 ≤ u) :
    let P : Measure (Fin (4 * n - 7) → Bool) := Measure.pi fun _ ↦ fairB
    let r := radRoundoff hn u
    compActiveRoundoffSeq hn r = (fun t ω ↦ if ω t then u else -u) ∧
    IsMeanIndepRoundoffSeq P (compActiveRoundoffSeq hn r) u ∧
    ∀ ω, (r ω).BoundedBy u ∧ (r ω).eta ⟨1, by omega⟩ = 0 ∧ (r ω).delta ⟨n - 1, by omega⟩ = 0 := by
  intro P r; let g := radVal u
  have heq : compActiveRoundoffSeq hn r = fun t ω ↦ g (ω t) := by
    ext t ω; rw [compActiveRoundoffSeq_def]; dsimp only [r, radRoundoff]; have := t.2
    split_ifs <;> first | exact congrArg (g ∘ ω) (Fin.ext (by dsimp; omega)) | omega
  refine ⟨heq, heq ▸ IsMeanIndepRoundoffSeq.of_iIndepFun (fun t ↦ ((measurable_of_countable g).comp
    (measurable_pi_apply t)).stronglyMeasurable) (fun t ↦ ae_of_all _ fun ω ↦ by
    cases ω t <;> simp [g, radVal, abs_of_nonneg hu]) (ProbabilityTheory.iIndepFun_pi fun _ ↦
    (measurable_of_countable g).aemeasurable) fun t ↦ by
      rw [integral_comp_eval (μ := fun _ ↦ fairB) (i := t)
        (measurable_of_countable g).stronglyMeasurable.aestronglyMeasurable,
        fairB, ProbabilityTheory.integral_bernoulliMeasure]; simp [g, radVal]; ring,
    fun ω ↦ ⟨(CompRoundoff.boundedBy_iff (r ω) u).mpr fun i ↦ by
      dsimp [r, radRoundoff, radVal]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> simp [abs_of_nonneg hu, hu],
      rfl, by dsimp only [r, radRoundoff]; exact dite_eq_right_iff.mpr fun h ↦ by omega⟩⟩

/-- **Counterexample to the signed `(s_n + S_n)^2` phrasing in Theorem 4.5**
(`Compensated.tex:232`): on `n = 3`, `x = ![-1, 0, 0]`, `u = 1 / 16` (`0 < u < 1`), on
`Fin 5 → Bool` with `η_2 = 0` and `r.BoundedBy u` everywhere, there exist `η ∈ (0, 1)` and
`δ ∈ (0, 1 - η)` such that `(s_n + S_n)^2 = 0` and `P.real {...} = 0 < 1 - (δ + η)`. -/
theorem exists_counterexample_compProbErr_signed_sn :
    let n := 3; let x : Fin 3 → ℝ := ![-1, 0, 0]; let u : ℝ := 1 / 16
    ∃ (P : Measure (Fin (4 * n - 7) → Bool)) (_ : IsProbabilityMeasure P)
      (r : (Fin (4 * n - 7) → Bool) → CompRoundoff n) (η δ : ℝ),
      (0 < u ∧ u < 1) ∧ 0 < η ∧ η < 1 ∧ 0 < δ ∧ δ < 1 - η ∧
      (∀ ω, (r ω).BoundedBy u ∧ (r ω).eta ⟨1, by decide⟩ = 0) ∧
      IsMeanIndepRoundoffSeq P (compActiveRoundoffSeq (by decide : 2 ≤ n) r) u ∧
      P.real {ω | |compForwardError x (r ω)| ≤
        u * azumaFactor δ * Real.sqrt
          ((compPrefixSum x ⟨n - 1, by decide⟩ + compSBound x u η ⟨n - 1, by decide⟩) ^ 2 +
            ∑ j : Fin n with 2 ≤ j.val, compRBound x u η j ^ 2)} < 1 - (δ + η) := by
  intro n x u; let hn3 : 2 ≤ 3 := Nat.le_succ 2; let r := radRoundoff hn3 u
  obtain ⟨_, hr_seq, hbd_r⟩ := radRoundoff_spec hn3 (u := u) (by norm_num [u])
  let d : Fin 5 → (Fin 5 → Bool) → ℝ := fun t ω ↦ radVal u (ω t)
  let i1 : Fin 3 := ⟨1, by decide⟩; let i2 : Fin 3 := ⟨2, by decide⟩
  let R2 : ℝ := 223041 / 16777216; let η : ℝ := 6 * Real.exp (-(128 / R2)); let δ : ℝ := 1 / 2
  have hs1 : compPrefixSum x i1 = -1 := by
    rw [compPrefixSum_succ _ _ (by decide), show (⟨i1.1 - 1, by omega⟩ : Fin 3) = ⟨0, by decide⟩
      from rfl, compPrefixSum_zero]; simp [x, i1]
  have hs2 : compPrefixSum x i2 = -1 :=
    (compPrefixSum_last x (by decide)).trans (by simp [x, Fin.sum_univ_three])
  have hset3 : (univ.filter fun j : Fin 3 ↦ 2 ≤ j.1) = {i2} := by ext j; fin_cases j <;> simp [i2]
  have hsum2 : (univ.filter fun j : Fin 3 ↦ 2 ≤ j.1 ∧ j.1 ≤ 2) = {i2} := by
    ext j; fin_cases j <;> simp [i2]
  have hR_val : (∑ j : Fin 3 with 2 ≤ j.1, compRBound x u η j ^ 2) = R2 := by
    rw [hset3, sum_singleton, compRBound_sq_of_two_le x u η i2 (by decide),
      show (⟨i2.1 - 1, by omega⟩ : Fin 3) = i1 from rfl, compYBound_rec x u η i2 (by decide),
      show (⟨i2.1 - 1, by omega⟩ : Fin 3) = i1 from rfl, compCBound_one x u η (by decide),
      compZBound_one x u η (by decide), hs1]; simp only [x, i1, i2]; dsimp [R2]; norm_num [u]
  have hη_half : η < 1 / 2 := by
    have := Real.add_one_le_exp (128 / R2); have : (8192 : ℝ) ≤ 128 / R2 := by dsimp [R2]; norm_num
    dsimp [η]; rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]; linarith
  have hS_eq : compSBound x u η i2 = 1 := by
    rw [compSBound_eq_sqrt_sum_compRBound_sq, hsum2, sum_singleton,
      show compRBound x u η i2 ^ 2 = R2 by simpa [hset3] using hR_val, lambdaParam_def,
      show 2 * ((3 : ℕ) : ℝ) / η = Real.exp (128 / R2) by
        dsimp [η]; rw [Real.exp_neg]; field_simp; norm_num, Real.log_exp, mul_right_comm,
      ← Real.sqrt_mul (by dsimp [R2]; norm_num),
      show 2 * (128 / R2) * R2 = 16 ^ 2 by dsimp [R2]; ring, Real.sqrt_sq (by norm_num)]
    norm_num [u]
  have hRHS_lt : u * azumaFactor δ * Real.sqrt
      ((compPrefixSum x i2 + compSBound x u η i2) ^ 2 + R2) < 1 / 64 := by
    rw [hs2, hS_eq, neg_add_cancel, sq, mul_zero, zero_add]
    have haz_lt : azumaFactor δ < 2 := by
      rw [azumaFactor_def, show 2 / δ = 4 by dsimp [δ]; norm_num, Real.sqrt_lt' (by norm_num)]
      have : Real.log 4 < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.add_one_lt_exp one_ne_zero])
      linarith
    nlinarith [(Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 8)).mpr (show R2 < (1 / 8) ^ 2 by
      dsimp [R2]; norm_num), azumaFactor_nonneg δ, Real.sqrt_nonneg R2, show u = 1 / 16 from rfl]
  refine ⟨_, inferInstance, r, η, δ, ⟨by norm_num [u], by norm_num [u]⟩, by dsimp [η]; positivity,
    by linarith, by norm_num [δ], by dsimp [δ]; linarith, fun ω ↦ ⟨(hbd_r ω).1, (hbd_r ω).2.1⟩,
    hr_seq, ?_⟩; dsimp only [n]
  rw [show {ω : Fin 5 → Bool | |compForwardError x (r ω)| ≤ u * azumaFactor δ * Real.sqrt
      ((compPrefixSum x i2 + compSBound x u η i2) ^ 2 +
        ∑ j : Fin 3 with 2 ≤ j.1, compRBound x u η j ^ 2)} = ∅ from
    Set.eq_empty_iff_forall_notMem.mpr fun ω hle ↦ by
      dsimp only [Set.mem_ofPred_eq] at hle; rw [hR_val] at hle
      have hlt : |compForwardError x (r ω)| < 1 / 64 := hle.trans_lt hRHS_lt
      let rest := d 0 ω * ((1 + d 1 ω) * (1 + d 2 ω) * (1 + d 3 ω) - 1) * (1 + d 4 ω)
      have hfe : compForwardError x (r ω) = -d 4 ω + rest := by
        have hp : (⟨i2.1 - 1, by omega⟩ : Fin 3) = i1 := rfl
        rw [compForwardError_eq_compSDot_last x (r ω) (by decide), compSDot_eq x (r ω) i2
          (by decide), compSDDot_rec x (r ω) i2 (by decide), hsum2, sum_singleton, hp,
          compYDDot_rec x (r ω) i2 (by decide), hp, compCDDot_one x (r ω) (by decide),
          compZDDot_one x (r ω) (by decide), hs1, hs2]
        dsimp only [r, radRoundoff, d, rest]; simp [x, i1, i2]; ring
      have hb t : |d t ω| = 1 / 16 := by dsimp [d, radVal, u]; cases ω t <;> norm_num
      have hp' : |(1 + d 1 ω) * (1 + d 2 ω) * (1 + d 3 ω) - 1| ≤ 1 / 4 := by
        by_cases h1 : ω 1 <;> by_cases h2 : ω 2 <;> by_cases h3 : ω 3 <;>
          simp [d, radVal, u, h1, h2, h3] <;> norm_num
      have ht : |rest| ≤ 1 / 32 := by
        have h4 := abs_le.mp (hb 4).le; have h123 := abs_nonneg
          ((1 + d 1 ω) * (1 + d 2 ω) * (1 + d 3 ω) - 1)
        dsimp only [rest]; rw [abs_mul, abs_mul, hb 0]
        nlinarith [(abs_le.mpr ⟨by linarith, by linarith⟩ : |1 + d 4 ω| ≤ 2)]
      have hsub := (abs_sub_abs_le_abs_add (-d 4 ω) rest).trans_lt (hfe ▸ hlt)
      linarith [hb 4, abs_neg (d 4 ω), abs_le.mp ht], measureReal_empty]
  dsimp [δ]; linarith

/-! ### 4. All-orders partial-sum and $\ell_1$ probabilistic bounds (Theorem 4.7) -/

/-- **Theorem 4.7 (partial-sum $\ell_2$ form, )**: under `0 ≤ u`,
`u * (1 + u) ^ 2 < 1`, `0 < η < 1`, `0 < δ < 1 - η`, and `IsMeanIndepRoundoffSeq`,
$|e_n| \le u \sqrt{2\ln(2/\delta)} \bigl(|s_n| + \gamma(\sqrt{2} + \alpha u)\|\mathbf{x}_{2:n}\|_2
+ \gamma \alpha u \|\mathbf{s}_{2:n}\|_2\bigr)$ holds with probability at least `1 - (δ + η)`. -/
theorem measureReal_abs_compForwardError_le_gamma_partialSums
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) {r : Ω → CompRoundoff n} {u η δ : ℝ}
    (hu : 0 ≤ u) (hu_beta : u * (1 + u) ^ 2 < 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 - η)
    (hr : IsMeanIndepRoundoffSeq P (compActiveRoundoffSeq hn r) u) :
    1 - (δ + η) ≤ P.real {ω | |compForwardError x (r ω)| ≤
      u * azumaFactor δ * (|∑ i : Fin n, x i| +
        compGamma n u η * (Real.sqrt 2 + compAlpha u * u) *
          Real.sqrt (∑ k : Fin n with 1 ≤ k.val, x k ^ 2) +
        compGamma n u η * compAlpha u * u *
          Real.sqrt (∑ k : Fin n with 1 ≤ k.val, compPrefixSum x k ^ 2))} := by
  refine (measureReal_abs_compForwardError_le_childBound hn x hu hη0 hη1 hδ0 hδ1 hr).trans
    (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢; rw [← compPrefixSum_last x (by omega)]
  exact hω.trans (mul_le_mul_of_nonneg_left (comp_probErr_rhs_le_gamma_bound hn x hu hu_beta η)
    (mul_nonneg hu (azumaFactor_nonneg δ)))

/-- **Theorem 4.7 (two-stage chain)**: pairs the partial-sum $\ell_2$ bound with the
$\ell_1 + \mathcal{O}(u^3)$ upper bound uniformly over `(P, r)` and `0 ≤ u`, `u(1+u)^2 < 1`. -/
theorem measureReal_abs_compForwardError_le_gamma_chain
    {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) {η δ : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 - η) :
    ∃ rem : ℝ → ℝ, (rem =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 3) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {r : Ω → CompRoundoff n} {u : ℝ}, 0 ≤ u → u * (1 + u) ^ 2 < 1 →
        IsMeanIndepRoundoffSeq P (compActiveRoundoffSeq hn r) u →
        1 - (δ + η) ≤ P.real {ω |
          |compForwardError x (r ω)| ≤
            u * azumaFactor δ * (|∑ i : Fin n, x i| +
              compGamma n u η * (Real.sqrt 2 + compAlpha u * u) *
                Real.sqrt (∑ k : Fin n with 1 ≤ k.val, x k ^ 2) +
              compGamma n u η * compAlpha u * u *
                Real.sqrt (∑ k : Fin n with 1 ≤ k.val, compPrefixSum x k ^ 2)) ∧
          u * azumaFactor δ * (|∑ i : Fin n, x i| +
              compGamma n u η * (Real.sqrt 2 + compAlpha u * u) *
                Real.sqrt (∑ k : Fin n with 1 ≤ k.val, x k ^ 2) +
              compGamma n u η * compAlpha u * u *
                Real.sqrt (∑ k : Fin n with 1 ≤ k.val, compPrefixSum x k ^ 2)) ≤
            u * azumaFactor δ * (1 + Real.sqrt 2 + Real.sqrt 6 * (Real.sqrt (n : ℝ) + 1) * u) *
              (∑ k : Fin n, |x k|) + rem u} := by
  obtain ⟨rem, hremO, hrem_le⟩ := exists_isBigO_comp_gamma_bound_le_sum_abs hn x η δ
  refine ⟨rem, hremO, fun {_ _ _ _ _ u} hu hu_beta hr ↦ ?_⟩
  have hdet := hrem_le u hu hu_beta; rw [compPrefixSum_last x (by omega)] at hdet
  exact (measureReal_abs_compForwardError_le_gamma_partialSums hn x hu hu_beta hη0 hη1 hδ0 hδ1
    hr).trans (measureReal_mono fun ω hω ↦ ⟨hω, hdet⟩)

/-- **Theorem 4.7 (asymptotic $\ell_1$ form, )**: there exists
`rem =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 3` independent of `(P, r, u)` such that for all `0 ≤ u`
with `u * (1 + u) ^ 2 < 1` and all mean-independent roundoff sequences, with probability at
least `1 - (δ + η)`,
$|e_n| \le u\sqrt{2\ln(2/\delta)}(1 + \sqrt{2} + \sqrt{6}(\sqrt{n} + 1)u)\sum_{k=1}^n |x_k|
+ \mathrm{rem}(u)$. -/
theorem exists_isBigO_measureReal_abs_compForwardError_le_sum_abs
    {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) {η δ : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 - η) :
    ∃ rem : ℝ → ℝ, (rem =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 3) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {r : Ω → CompRoundoff n} {u : ℝ}, 0 ≤ u → u * (1 + u) ^ 2 < 1 →
        IsMeanIndepRoundoffSeq P (compActiveRoundoffSeq hn r) u →
        1 - (δ + η) ≤ P.real {ω | |compForwardError x (r ω)| ≤
          u * azumaFactor δ * (1 + Real.sqrt 2 + Real.sqrt 6 * (Real.sqrt (n : ℝ) + 1) * u) *
            (∑ k : Fin n, |x k|) + rem u} := by
  obtain ⟨rem, hremO, hc⟩ := measureReal_abs_compForwardError_le_gamma_chain hn x hη0 hη1 hδ0 hδ1
  exact ⟨rem, hremO, fun hu hb hr ↦
    (hc hu hb hr).trans (measureReal_mono fun _ h ↦ h.1.trans h.2)⟩

/-! ### 5. Intended-domain non-vacuity -/

/-- **Intended-domain non-vacuity**: on `n = 4`, `x = ![1, 2, -1, 3]`, `u = 1 / 16`, `η = 1 / 8`,
`δ = 1 / 4`, the Rademacher space `Fin (4 * 4 - 7) → Bool` jointly realizes a non-constant
`IsMeanIndepRoundoffSeq` satisfying `hδ_last`, `0 < 1 - (δ + η)`, `u * (1 + u) ^ 2 < 1`, and
the conclusions of Lemma 4.4, Theorem 4.5, and Theorem 4.7 simultaneously. -/
theorem exists_compensated_probabilistic_bounds :
    let n := 4; let x : Fin 4 → ℝ := ![1, 2, -1, 3]
    let u : ℝ := 1 / 16; let η : ℝ := 1 / 8; let δ : ℝ := 1 / 4
    0 < 1 - (δ + η) ∧ u * (1 + u) ^ 2 < 1 ∧ 0 < ∑ k : Fin 4, |x k| ∧
    ∃ (P : Measure (Fin (4 * n - 7) → Bool)) (_ : IsProbabilityMeasure P)
      (r : (Fin (4 * n - 7) → Bool) → CompRoundoff n),
      IsMeanIndepRoundoffSeq P (compActiveRoundoffSeq (by decide : 2 ≤ n) r) u ∧
      (∀ᵐ ω ∂P, |(r ω).delta ⟨n - 1, by decide⟩| ≤ u) ∧
      (∃ ω₁ ω₂ : Fin (4 * n - 7) → Bool,
        compActiveRoundoffSeq (by decide : 2 ≤ n) r ⟨0, by decide⟩ ω₁ ≠
          compActiveRoundoffSeq (by decide : 2 ≤ n) r ⟨0, by decide⟩ ω₂) ∧
      (1 - η ≤ P.real {ω | ∀ i : Fin n, 1 ≤ i.val →
        |compYDDot x (r ω) i| ≤ compYBound x u η i ∧
        |compSDDot x (r ω) i| ≤ compSBound x u η i ∧
        |compZDDot x (r ω) i| ≤ compZBound x u η i ∧
        |compCDDot x (r ω) i| ≤ compCBound x u η i}) ∧
      (1 - (δ + η) ≤ P.real {ω | |compForwardError x (r ω)| ≤
        u * azumaFactor δ * Real.sqrt
          ((|compPrefixSum x ⟨n - 1, by decide⟩| + compSBound x u η ⟨n - 1, by decide⟩) ^ 2 +
            ∑ j : Fin n with 2 ≤ j.val, compRBound x u η j ^ 2)}) ∧
      (1 - (δ + η) ≤ P.real {ω | |compForwardError x (r ω)| ≤
        u * azumaFactor δ * (|∑ i : Fin n, x i| +
          compGamma n u η * (Real.sqrt 2 + compAlpha u * u) *
            Real.sqrt (∑ k : Fin n with 1 ≤ k.val, x k ^ 2) +
          compGamma n u η * compAlpha u * u *
            Real.sqrt (∑ k : Fin n with 1 ≤ k.val, compPrefixSum x k ^ 2))}) := by
  intro n x u η δ; let P : Measure (Fin 9 → Bool) := Measure.pi fun _ ↦ fairB
  let r := radRoundoff (by decide : 2 ≤ 4) u
  obtain ⟨heq, hs, hbd⟩ := radRoundoff_spec (by decide : 2 ≤ 4) (u := u) (by norm_num [u])
  have hδ : ∀ᵐ ω ∂P, |(r ω).delta ⟨3, by decide⟩| ≤ u :=
    ae_of_all _ fun ω ↦ by rw [(hbd ω).2.2, abs_zero]; norm_num [u]
  refine ⟨by norm_num [δ, η], by norm_num [u], by simp [x, Fin.sum_univ_four]; norm_num, P,
    inferInstance, r, hs, hδ, ⟨fun _ ↦ true, fun _ ↦ false, by rw [heq]; norm_num [u]⟩,
    measureReal_forall_compChildError_le (by decide) x (by norm_num [u]) (by norm_num [η])
      (by norm_num [η]) hs hδ, measureReal_abs_compForwardError_le_childBound (by decide) x
      (by norm_num [u]) (by norm_num [η]) (by norm_num [η]) (by norm_num [δ]) (by norm_num [δ, η])
      hs, measureReal_abs_compForwardError_le_gamma_partialSums (by decide) x (by norm_num [u])
      (by norm_num [u]) (by norm_num [η]) (by norm_num [η]) (by norm_num [δ]) (by norm_num [δ, η])
      hs⟩

end Papers.arxiv_2203_15928
end
