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

public import Papers.arxiv_2203_05296.Continuants

import Mathlib.Algebra.ContinuedFractions.TerminatedStable
import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Seq.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.Real

/-!
# Tail Bounds, Mobius Convergent Formula, and Tietze's Convergence Theorem

Formalizes the finite tail continued fractions `x_{n,k}`, their sign and unit-interval bounds,
the tail Mobius identity and equivalence of recursive (`convs`) and direct (`convs'`) convergents,
the Cauchy remainder estimate, and the complete proof of Tietze's convergence theorem for infinite
semi-regular continued fractions from Duverney and Shiokawa, *A new proof of a theorem of Tietze*
(`arXiv:2203.05296`).

## Main declarations

* `Papers.arxiv_2203_05296.tailFrac`: the finite tail continued fraction
  `x_{n,k} = a_{n+1} / (b_{n+1} + a_{n+2} / (b_{n+2} + ⋯ + a_{n+k} / b_{n+k}))`.
* `Papers.arxiv_2203_05296.one_le_partDenSeq_add_tailFrac`,
  `Papers.arxiv_2203_05296.tailFrac_pos_and_le_one`,
  `Papers.arxiv_2203_05296.neg_one_le_tailFrac_and_neg`,
  `Papers.arxiv_2203_05296.abs_tailFrac_le_one`: sharp unit-interval and sign bounds on `x_{n,k}`.
* `Papers.arxiv_2203_05296.one_le_dens_add_tailFrac_mul_contsAux_b`,
  `Papers.arxiv_2203_05296.convs_add_eq_mobius_tailFrac`,
  `Papers.arxiv_2203_05296.convs_eq_convs'`: strict positivity of the perturbed denominator,
  the tail Mobius relation for `p_{n+k} / q_{n+k}`, and `convs n = convs' n`.
* `Papers.arxiv_2203_05296.abs_convs_add_sub_convs_le`: the convergent distance estimate
  `|p_{n+k} / q_{n+k} - p_n / q_n| ≤ 1 / (q_n * |q_n + x_{n,k} q_{n-1}|)`.
* `Papers.arxiv_2203_05296.tietze_theorem`, `Papers.arxiv_2203_05296.tietze_theorem_seq`:
  Tietze's convergence theorem for both `g.convs` and `g.convs'`.
* `Papers.arxiv_2203_05296.alternating_semiregular_witness`,
  `Papers.arxiv_2203_05296.negative_cf_witness`,
  `Papers.arxiv_2203_05296.semiregular_boundary_counterexample`: non-monotone semi-regular,
  negative continued fraction, and boundary sharpness witnesses.

## Source correspondence

From `main.tex` (`arXiv:2203.05296`):

* Equation `(\ref{x-n-k-0})` and `\label{Lem-x-n,k}` (`(\ref{x-n-k})`, `(\ref{x-n-k-1})`,
  `(\ref{x-n-k-2})`, `(\ref{x-n-k-3})`): `tailFrac`, `tailFrac_succ`,
  `one_le_partDenSeq_add_tailFrac`, `tailFrac_pos_and_le_one`, `neg_one_le_tailFrac_and_neg`,
  `abs_tailFrac_le_one`.
* `\label{LemYes}` (`(\ref{FormYes})`) and equation `(\ref{Int6})`:
  `one_le_dens_add_tailFrac_mul_contsAux_b`, `convs_add_eq_mobius_tailFrac`, `convs_eq_convs'`.
* Equation `(\ref{FormYoup})`: `abs_convs_add_sub_convs_le`.
* `\label{LemNCF}` (full well-definedness and convergence for `convs'`):
  `tendsto_convs_and_convs'_of_partNum_eq_neg_one`.
* `\label{TietzeTh}` (main theorem): `tietze_theorem`, `tietze_theorem_seq`.
* Non-monotone denominator remark (`(a_{n+1}, b_{n+1}) = (-1, 1)`):
  `alternating_semiregular_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_05296

open Filter GenContFract Topology

/-! ### Finite Tail Continued Fractions `x_{n,k}` and Interval Bounds -/

/-- The finite tail continued fraction
`x_{n,k} = a_{n+1} / (b_{n+1} + a_{n+2} / (b_{n+2} + ⋯ + a_{n+k} / b_{n+k}))`. -/
noncomputable def tailFrac (g : GenContFract ℝ) (n k : ℕ) : ℝ :=
  GenContFract.convs'Aux (g.s.drop n) k

/-- Defining formula for `tailFrac`. -/
theorem tailFrac_def (g : GenContFract ℝ) (n k : ℕ) :
    tailFrac g n k = GenContFract.convs'Aux (g.s.drop n) k :=
  rfl

/-- At `k = 0`, `tailFrac g n 0 = 0`. -/
@[simp, grind =]
theorem tailFrac_zero (g : GenContFract ℝ) (n : ℕ) : tailFrac g n 0 = 0 :=
  rfl

/-- Recursive identity `x_{n, k+1} = a_{n+1} / (b_{n+1} + x_{n+1, k})` whenever `g` has not
terminated at `n`. -/
theorem tailFrac_succ {g : GenContFract ℝ} {n : ℕ} (hn : ¬g.TerminatedAt n) (k : ℕ) :
    tailFrac g n (k + 1) = partNumSeq g n / (partDenSeq g n + tailFrac g (n + 1) k) := by
  obtain ⟨gp, hgp⟩ := Option.ne_none_iff_exists'.mp hn
  have hhead : (g.s.drop n).head = some gp := by
    rw [Stream'.Seq.head_dropn, hgp]
  have htail : (g.s.drop n).tail = g.s.drop (n + 1) := rfl
  rw [tailFrac_def, convs'Aux_succ_some hhead, htail, partNumSeq_of_get? hgp,
    partDenSeq_of_get? hgp, tailFrac_def]

/-- Base identity `x_{n, 1} = a_{n+1} / b_{n+1}` whenever `g` has not terminated at `n`. -/
theorem tailFrac_one {g : GenContFract ℝ} {n : ℕ} (hn : ¬g.TerminatedAt n) :
    tailFrac g n 1 = partNumSeq g n / partDenSeq g n := by
  rw [tailFrac_succ hn 0, tailFrac_zero, add_zero]

/-- Direct convergent relation `g.convs' k = b₀ + x_{0, k}`. -/
theorem convs'_eq_h_add_tailFrac (g : GenContFract ℝ) (k : ℕ) :
    g.convs' k = g.h + tailFrac g 0 k :=
  rfl

private lemma tailFrac_bounds_aux {g : GenContFract ℝ} (hg : IsTietze g) :
    ∀ m n : ℕ,
      (partNumSeq g n = 1 → 0 < tailFrac g n (m + 1) ∧ tailFrac g n (m + 1) ≤ 1) ∧
      (partNumSeq g n = -1 → -1 ≤ tailFrac g n (m + 1) ∧ tailFrac g n (m + 1) < 0) := by
  intro m
  induction m with
  | zero =>
    intro n
    have hb : 1 ≤ partDenSeq g n := hg.one_le_partDenSeq n
    rw [tailFrac_one (hg.1 n)]
    constructor
    · intro ha
      rw [ha]
      exact ⟨by positivity, div_le_one_of_le₀ hb (by positivity)⟩
    · intro ha
      rw [ha, neg_div]
      refine ⟨?_, neg_neg_iff_pos.mpr (by positivity)⟩
      linarith [div_le_one_of_le₀ hb (by positivity : 0 ≤ partDenSeq g n)]
  | succ k ih =>
    intro n
    have hb : 1 ≤ partDenSeq g n := hg.one_le_partDenSeq n
    have hden_ge : 1 ≤ partDenSeq g n + tailFrac g (n + 1) (k + 1) := by
      have ih_succ := ih (n + 1)
      by_cases hb2 : 2 ≤ partDenSeq g n
      · have hneg1 : -1 ≤ tailFrac g (n + 1) (k + 1) := by
          rcases hg.partNumSeq_eq_neg_one_or_one (n + 1) with ha | ha
          · exact (ih_succ.2 ha).1
          · linarith [(ih_succ.1 ha).1]
        linarith
      · have hba := hg.one_le_partDenSeq_add_partNumSeq n
        have ha1 : partNumSeq g (n + 1) = 1 := by
          rcases hg.partNumSeq_eq_neg_one_or_one (n + 1) with ha | ha
          · exfalso; linarith
          · exact ha
        have hpos : 0 < tailFrac g (n + 1) (k + 1) := (ih_succ.1 ha1).1
        linarith
    rw [tailFrac_succ (hg.1 n) (k + 1)]
    constructor
    · intro ha
      rw [ha]
      exact ⟨by positivity, div_le_one_of_le₀ hden_ge (by positivity)⟩
    · intro ha
      rw [ha, neg_div]
      refine ⟨?_, neg_neg_iff_pos.mpr (by positivity)⟩
      have hden_nonneg : 0 ≤ partDenSeq g n + tailFrac g (n + 1) (k + 1) := by positivity
      linarith [div_le_one_of_le₀ hden_ge hden_nonneg]

/-- Under `IsTietze g`, `1 ≤ b_{n+1} + x_{n+1, k}` for every `n : ℕ` and `k ≥ 1`. -/
theorem one_le_partDenSeq_add_tailFrac {g : GenContFract ℝ} (hg : IsTietze g) (n k : ℕ)
    (hk : 1 ≤ k) : 1 ≤ partDenSeq g n + tailFrac g (n + 1) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  by_cases hb2 : 2 ≤ partDenSeq g n
  · have hneg1 : -1 ≤ tailFrac g (n + 1) (m + 1) := by
      rcases hg.partNumSeq_eq_neg_one_or_one (n + 1) with ha | ha
      · exact ((tailFrac_bounds_aux hg m (n + 1)).2 ha).1
      · linarith [((tailFrac_bounds_aux hg m (n + 1)).1 ha).1]
    linarith
  · have hba := hg.one_le_partDenSeq_add_partNumSeq n
    have ha1 : partNumSeq g (n + 1) = 1 := by
      rcases hg.partNumSeq_eq_neg_one_or_one (n + 1) with ha | ha
      · exfalso; linarith
      · exact ha
    have hpos : 0 < tailFrac g (n + 1) (m + 1) :=
      ((tailFrac_bounds_aux hg m (n + 1)).1 ha1).1
    linarith [hg.one_le_partDenSeq n]

/-- Under `IsTietze g`, if `a_{n+1} = 1` and `k ≥ 1`, then `0 < x_{n,k} ≤ 1`. -/
theorem tailFrac_pos_and_le_one {g : GenContFract ℝ} (hg : IsTietze g) {n k : ℕ} (hk : 1 ≤ k)
    (ha : partNumSeq g n = 1) : 0 < tailFrac g n k ∧ tailFrac g n k ≤ 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact (tailFrac_bounds_aux hg m n).1 ha

/-- Under `IsTietze g`, if `a_{n+1} = -1` and `k ≥ 1`, then `-1 ≤ x_{n,k} < 0`. -/
theorem neg_one_le_tailFrac_and_neg {g : GenContFract ℝ} (hg : IsTietze g) {n k : ℕ} (hk : 1 ≤ k)
    (ha : partNumSeq g n = -1) : -1 ≤ tailFrac g n k ∧ tailFrac g n k < 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact (tailFrac_bounds_aux hg m n).2 ha

/-- Under `IsTietze g`, `|x_{n,k}| ≤ 1` for all `n : ℕ` and `k ≥ 1`. -/
theorem abs_tailFrac_le_one {g : GenContFract ℝ} (hg : IsTietze g) {n k : ℕ} (hk : 1 ≤ k) :
    |tailFrac g n k| ≤ 1 := by
  rcases hg.partNumSeq_eq_neg_one_or_one n with ha | ha
  · have hb := neg_one_le_tailFrac_and_neg hg hk ha
    exact abs_le.mpr ⟨hb.1, by linarith [hb.2]⟩
  · have hb := tailFrac_pos_and_le_one hg hk ha
    exact abs_le.mpr ⟨by linarith [hb.1], hb.2⟩

/-- Under `IsTietze g`, `x_{n,k} ≠ 0` for all `n : ℕ` and `k ≥ 1`. -/
theorem tailFrac_ne_zero {g : GenContFract ℝ} (hg : IsTietze g) {n k : ℕ} (hk : 1 ≤ k) :
    tailFrac g n k ≠ 0 := by
  rcases hg.partNumSeq_eq_neg_one_or_one n with ha | ha
  · exact (neg_one_le_tailFrac_and_neg hg hk ha).2.ne
  · exact (tailFrac_pos_and_le_one hg hk ha).1.ne'

/-! ### Tail Mobius Formula, Convergent Equivalence, and Distance Bound -/

/-- Under `IsTietze g`, the perturbed denominator `q_n + x_{n,k} q_{n-1}` is at least `1` for
all `n : ℕ` and `k ≥ 1`. -/
theorem one_le_dens_add_tailFrac_mul_contsAux_b {g : GenContFract ℝ} (hg : IsTietze g) (n k : ℕ)
    (hk : 1 ≤ k) : 1 ≤ g.dens n + tailFrac g n k * (g.contsAux n).b := by
  cases n with
  | zero => simp
  | succ m =>
    have hqm : 0 ≤ (g.contsAux (m + 1)).b := by
      rw [← nth_cont_eq_succ_nth_contAux, ← den_eq_conts_b]
      linarith [one_le_dens hg m]
    rcases hg.partNumSeq_eq_neg_one_or_one (m + 1) with ha | ha
    · have hx := (neg_one_le_tailFrac_and_neg hg hk ha).1
      have hmul : partNumSeq g (m + 1) * (g.contsAux (m + 1)).b ≤
          tailFrac g (m + 1) k * (g.contsAux (m + 1)).b := by
        rw [ha]
        exact mul_le_mul_of_nonneg_right hx hqm
      linarith [one_le_dens_add_partNum_mul_contsAux_b hg (m + 1)]
    · have hx := (tailFrac_pos_and_le_one hg hk ha).1
      have hmul : 0 ≤ tailFrac g (m + 1) k * (g.contsAux (m + 1)).b := mul_nonneg hx.le hqm
      linarith [one_le_dens hg (m + 1)]

/-- Tail Mobius identity `p_{n+k} / q_{n+k} = (p_n + x_{n,k} p_{n-1}) / (q_n + x_{n,k} q_{n-1})`
valid for all `n : ℕ` and `k ≥ 1` under `IsTietze g`. -/
theorem convs_add_eq_mobius_tailFrac {g : GenContFract ℝ} (hg : IsTietze g) (n k : ℕ)
    (hk : 1 ≤ k) :
    g.convs (n + k) =
      (g.nums n + tailFrac g n k * (g.contsAux n).a) /
        (g.dens n + tailFrac g n k * (g.contsAux n).b) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m generalizing n with
  | zero =>
    rw [tailFrac_one (hg.1 n)]
    have hb_ne : partDenSeq g n ≠ 0 := (zero_lt_one.trans_le (hg.one_le_partDenSeq n)).ne'
    have hq1_ne : g.dens (n + 1) ≠ 0 := dens_ne_zero hg (n + 1)
    rw [conv_eq_num_div_den]
    have hden_ne : g.dens n + partNumSeq g n / partDenSeq g n * (g.contsAux n).b ≠ 0 := by
      have h := one_le_dens_add_tailFrac_mul_contsAux_b hg n 1 le_rfl
      rw [tailFrac_one (hg.1 n)] at h
      linarith
    rw [eq_comm, div_eq_div_iff hden_ne hq1_ne, nums_succ_eq (hg.1 n), dens_succ_eq (hg.1 n)]
    field_simp
  | succ r ih =>
    have hbx_ge : 1 ≤ partDenSeq g n + tailFrac g (n + 1) (r + 1) :=
      one_le_partDenSeq_add_tailFrac hg n (r + 1) (by omega)
    have hbx_ne : partDenSeq g n + tailFrac g (n + 1) (r + 1) ≠ 0 := by linarith
    have hden_lhs_ne : g.dens n + tailFrac g n (r + 1 + 1) * (g.contsAux n).b ≠ 0 := by
      have h := one_le_dens_add_tailFrac_mul_contsAux_b hg n (r + 1 + 1) (by omega)
      linarith
    have hden_rhs_ne :
        g.dens (n + 1) + tailFrac g (n + 1) (r + 1) * (g.contsAux (n + 1)).b ≠ 0 := by
      have h := one_le_dens_add_tailFrac_mul_contsAux_b hg (n + 1) (r + 1) (by omega)
      linarith
    rw [show n + (r + 1 + 1) = (n + 1) + (r + 1) by omega, ih (n + 1) (by omega)]
    rw [eq_comm, div_eq_div_iff hden_lhs_ne hden_rhs_ne]
    rw [tailFrac_succ (hg.1 n) (r + 1), nums_succ_eq (hg.1 n), dens_succ_eq (hg.1 n),
      ← nth_cont_eq_succ_nth_contAux, ← num_eq_conts_a, ← den_eq_conts_b]
    field_simp
    ring

/-- Equivalence of recursive convergents (`g.convs n = p_n / q_n`) and direct nested fraction
evaluation (`g.convs' n = b₀ + a₁ / (b₁ + ⋯ + aₙ / bₙ)`) for every `n : ℕ` under `IsTietze g`. -/
theorem convs_eq_convs' {g : GenContFract ℝ} (hg : IsTietze g) (n : ℕ) :
    g.convs n = g.convs' n := by
  cases n with
  | zero => simp
  | succ k =>
    have h := convs_add_eq_mobius_tailFrac hg 0 (k + 1) (by omega)
    simpa [convs'_eq_h_add_tailFrac] using h

/-- Full negative continued fraction lemma: when `g` satisfies `IsTietze g` and `aₙ = -1` for
all `n ≥ 1`, both `g.convs` and `g.convs'` converge to a common limit. -/
theorem tendsto_convs_and_convs'_of_partNum_eq_neg_one {g : GenContFract ℝ} (hg : IsTietze g)
    (ha : ∀ n, partNumSeq g n = -1) :
    ∃ L : ℝ, Tendsto g.convs atTop (nhds L) ∧ Tendsto g.convs' atTop (nhds L) := by
  obtain ⟨L, hL⟩ := tendsto_convs_of_partNum_eq_neg_one hg ha
  have hcongr : g.convs = g.convs' := funext (convs_eq_convs' hg)
  exact ⟨L, hL, hcongr ▸ hL⟩

/-- Convergent difference bound
`|p_{n+k} / q_{n+k} - p_n / q_n| ≤ 1 / (q_n * |q_n + x_{n,k} q_{n-1}|)`
for all `n : ℕ` and `k ≥ 1` under `IsTietze g`. -/
theorem abs_convs_add_sub_convs_le {g : GenContFract ℝ} (hg : IsTietze g) (n k : ℕ)
    (hk : 1 ≤ k) :
    |g.convs (n + k) - g.convs n| ≤
      1 / (g.dens n * |g.dens n + tailFrac g n k * (g.contsAux n).b|) := by
  have hD_pos : 0 < g.dens n + tailFrac g n k * (g.contsAux n).b :=
    zero_lt_one.trans_le (one_le_dens_add_tailFrac_mul_contsAux_b hg n k hk)
  have hD_ne : g.dens n + tailFrac g n k * (g.contsAux n).b ≠ 0 := hD_pos.ne'
  have hQ_pos : 0 < g.dens n := zero_lt_one.trans_le (one_le_dens hg n)
  have hQ_ne : g.dens n ≠ 0 := hQ_pos.ne'
  have hdiff : g.convs (n + k) - g.convs n =
      tailFrac g n k * ((g.contsAux n).a * g.dens n - g.nums n * (g.contsAux n).b) /
        (g.dens n * (g.dens n + tailFrac g n k * (g.contsAux n).b)) := by
    rw [convs_add_eq_mobius_tailFrac hg n k hk, conv_eq_num_div_den]
    field_simp
    ring
  rw [hdiff, abs_div, abs_mul, abs_contsAux_a_mul_dens_sub_eq_one hg n, mul_one, abs_mul,
    abs_of_pos hQ_pos]
  have hden_pos : 0 < g.dens n * |g.dens n + tailFrac g n k * (g.contsAux n).b| :=
    mul_pos hQ_pos (abs_pos.mpr hD_ne)
  exact div_le_div_of_nonneg_right (abs_tailFrac_le_one hg hk) hden_pos.le

/-! ### Tietze's Convergence Theorem -/

private lemma convs'Aux_congr {K : Type*} [DivisionRing K] {s₁ s₂ : Stream'.Seq (Pair K)}
    (k : ℕ) (h : ∀ j < k, s₁.get? j = s₂.get? j) :
    GenContFract.convs'Aux s₁ k = GenContFract.convs'Aux s₂ k := by
  induction k generalizing s₁ s₂ with
  | zero => rfl
  | succ m ih =>
    have h0 : s₁.head = s₂.head := h 0 (Nat.zero_lt_succ m)
    rcases hs2 : s₂.head with _ | gp
    · have hs1 : s₁.head = none := h0.trans hs2
      rw [convs'Aux_succ_none hs1, convs'Aux_succ_none hs2]
    · have hs1 : s₁.head = some gp := h0.trans hs2
      rw [convs'Aux_succ_some hs1, convs'Aux_succ_some hs2]
      congr 2
      apply ih
      intro j hj
      rw [Stream'.Seq.get?_tail, Stream'.Seq.get?_tail]
      exact h (j + 1) (Nat.succ_lt_succ hj)

private lemma tietze_eventually_neg_one {g : GenContFract ℝ} (hg : IsTietze g) (M : ℕ)
    (hM : ∀ m ≥ M, partNumSeq g m = -1) :
    ∃ L : ℝ, Tendsto g.convs atTop (nhds L) := by
  let gTail : GenContFract ℝ :=
    ofSeq 0 (fun j ↦ partNumSeq g (M + j - 1)) (fun j ↦ partDenSeq g (M + j - 1))
  have hgTail : IsTietze gTail := by
    rw [isTietze_ofSeq_iff]
    refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
    · simpa [show M + n - 1 = M + (n - 1) by omega] using
        hg.partNumSeq_eq_neg_one_or_one (M + (n - 1))
    · simpa [show M + n - 1 = M + (n - 1) by omega] using
        hg.one_le_partDenSeq (M + (n - 1))
    · simpa [show M + n - 1 = M + (n - 1) by omega,
        show M + (n + 1) - 1 = M + (n - 1) + 1 by omega] using
        hg.one_le_partDenSeq_add_partNumSeq (M + (n - 1))
  have hTail_neg : ∀ n : ℕ, partNumSeq gTail n = -1 := fun n ↦ by
    rw [partNumSeq_ofSeq]
    exact hM (M + (n + 1) - 1) (by omega)
  obtain ⟨L₀, _, hL₀⟩ := tendsto_convs_and_convs'_of_partNum_eq_neg_one hgTail hTail_neg
  have htail_eq : ∀ k : ℕ, tailFrac g M (k + 1) = gTail.convs' (k + 1) := fun k ↦ by
    rw [convs'_eq_h_add_tailFrac, ofSeq_h, zero_add, tailFrac_def, tailFrac_def]
    apply convs'Aux_congr
    intro j _
    obtain ⟨gp, hgp⟩ := hg.exists_s_get? (M + j)
    have hdrop : (g.s.drop M).get? j = g.s.get? (M + j) := by
      have := Stream'.Seq.head_dropn g.s (M + j)
      rw [Stream'.Seq.dropn_add] at this
      exact (Stream'.Seq.head_dropn (g.s.drop M) j).symm.trans this
    rw [hdrop, hgp, Stream'.Seq.drop_zero]
    dsimp only [gTail]
    rw [ofSeq_s_get?]
    have heq_idx : M + (j + 1) - 1 = M + j := by omega
    simp only [heq_idx, partNumSeq_of_get? hgp, partDenSeq_of_get? hgp]
  have hlim_tail : Tendsto (fun k ↦ tailFrac g M (k + 1)) atTop (nhds L₀) := by
    have hfun : (fun k ↦ tailFrac g M (k + 1)) = fun k ↦ gTail.convs' (k + 1) := funext htail_eq
    rw [hfun]
    exact hL₀.comp (tendsto_add_atTop_nat 1)
  have hL₀_ge : -1 ≤ L₀ :=
    ge_of_tendsto hlim_tail (Eventually.of_forall fun k ↦
      (neg_one_le_tailFrac_and_neg hg (by omega : 1 ≤ k + 1) (hM M le_rfl)).1)
  have hden_lim_ne : g.dens M + L₀ * (g.contsAux M).b ≠ 0 := by
    have hge : 1 ≤ g.dens M + L₀ * (g.contsAux M).b := by
      cases M with
      | zero => simp
      | succ r =>
        have hqr : 0 ≤ (g.contsAux (r + 1)).b := by
          rw [← nth_cont_eq_succ_nth_contAux, ← den_eq_conts_b]
          linarith [one_le_dens hg r]
        have hmul : partNumSeq g (r + 1) * (g.contsAux (r + 1)).b ≤
            L₀ * (g.contsAux (r + 1)).b := by
          rw [hM (r + 1) le_rfl]
          exact mul_le_mul_of_nonneg_right hL₀_ge hqr
        linarith [one_le_dens_add_partNum_mul_contsAux_b hg (r + 1)]
    linarith
  let L : ℝ := (g.nums M + L₀ * (g.contsAux M).a) / (g.dens M + L₀ * (g.contsAux M).b)
  have hlim_shift : Tendsto (fun k ↦ g.convs (M + (k + 1))) atTop (nhds L) := by
    have hfun : (fun k ↦ g.convs (M + (k + 1))) =
        fun k ↦ (g.nums M + tailFrac g M (k + 1) * (g.contsAux M).a) /
          (g.dens M + tailFrac g M (k + 1) * (g.contsAux M).b) := funext fun k ↦
      convs_add_eq_mobius_tailFrac hg M (k + 1) (by omega)
    rw [hfun]
    refine Tendsto.div (tendsto_const_nhds.add (hlim_tail.mul tendsto_const_nhds))
      (tendsto_const_nhds.add (hlim_tail.mul tendsto_const_nhds)) hden_lim_ne
  refine ⟨L, (tendsto_add_atTop_iff_nat (M + 1)).mp ?_⟩
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlim_shift

/-- **Tietze's Theorem**: every infinite semi-regular continued fraction `g : GenContFract ℝ`
satisfying `aₙ ∈ {-1, 1}`, `1 ≤ bₙ`, and `1 ≤ bₙ + aₙ₊₁` (`n ≥ 1`) converges: both the
recursive convergents `g.convs` and the direct nested fractions `g.convs'` converge to the
same real limit. -/
theorem tietze_theorem {g : GenContFract ℝ} (hg : IsTietze g) :
    ∃ L : ℝ, Tendsto g.convs atTop (nhds L) ∧ Tendsto g.convs' atTop (nhds L) := by
  suffices hconv : ∃ L : ℝ, Tendsto g.convs atTop (nhds L) by
    obtain ⟨L, hL⟩ := hconv
    have hcongr : g.convs = g.convs' := funext (convs_eq_convs' hg)
    exact ⟨L, hL, hcongr ▸ hL⟩
  by_cases hinf : ∀ N : ℕ, ∃ m ≥ N, partNumSeq g m = 1
  · classical
    obtain ⟨m₀, hm₀⟩ := hinf 0
    let m : ℕ → ℕ := fun n ↦
      if hne : ((Finset.range n).filter (fun j ↦ partNumSeq g j = 1)).Nonempty then
        ((Finset.range n).filter (fun j ↦ partNumSeq g j = 1)).max' hne
      else 0
    have hm_spec : ∀ n ≥ m₀ + 1, m n < n ∧ partNumSeq g (m n) = 1 := fun n hn ↦ by
      have hne : ((Finset.range n).filter (fun j ↦ partNumSeq g j = 1)).Nonempty :=
        ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm₀.2⟩⟩
      have hm_eq : m n = ((Finset.range n).filter (fun j ↦ partNumSeq g j = 1)).max' hne := by
        simp [m, hne]
      have hmem := Finset.mem_filter.mp (hm_eq ▸ Finset.max'_mem _ hne)
      exact ⟨Finset.mem_range.mp hmem.1, hmem.2⟩
    have hm_tend : Tendsto m atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      obtain ⟨m', hm'_ge, hm'_eq⟩ := hinf M
      refine ⟨max (m₀ + 1) (m' + 1), fun n hn ↦ ?_⟩
      have hne : ((Finset.range n).filter (fun j ↦ partNumSeq g j = 1)).Nonempty :=
        ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm₀.2⟩⟩
      have hm_eq : m n = ((Finset.range n).filter (fun j ↦ partNumSeq g j = 1)).max' hne := by
        simp [m, hne]
      have hm'_mem : m' ∈ (Finset.range n).filter (fun j ↦ partNumSeq g j = 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm'_eq⟩
      exact hm'_ge.trans (hm_eq ▸ Finset.le_max' _ m' hm'_mem)
    have hbound : ∀ n ≥ m₀ + 1, ∀ k ≥ 1,
        |g.convs (n + k) - g.convs n| ≤ 2 / (g.dens (m n)) ^ 2 := fun n hn k hk ↦ by
      obtain ⟨hm_lt, hm_one⟩ := hm_spec n hn
      set r := m n
      have h1 : 1 ≤ n + k - r := by omega
      have h2 : 1 ≤ n - r := by omega
      have heq1 : r + (n + k - r) = n + k := by omega
      have heq2 : r + (n - r) = n := by omega
      have hb1 := abs_convs_add_sub_convs_le hg r (n + k - r) h1
      have hb2 := abs_convs_add_sub_convs_le hg r (n - r) h2
      rw [heq1] at hb1
      rw [heq2] at hb2
      have hqr_pos : 0 < g.dens r := zero_lt_one.trans_le (one_le_dens hg r)
      have hcb_nonneg : 0 ≤ (g.contsAux r).b := by
        cases r with
        | zero => simp
        | succ r' =>
          rw [← nth_cont_eq_succ_nth_contAux, ← den_eq_conts_b]
          linarith [one_le_dens hg r']
      have hx1_pos : 0 < tailFrac g r (n + k - r) :=
        (tailFrac_pos_and_le_one hg h1 hm_one).1
      have hx2_pos : 0 < tailFrac g r (n - r) :=
        (tailFrac_pos_and_le_one hg h2 hm_one).1
      have hd1_ge : g.dens r ≤ |g.dens r + tailFrac g r (n + k - r) * (g.contsAux r).b| := by
        have hpos : 0 < g.dens r + tailFrac g r (n + k - r) * (g.contsAux r).b := by positivity
        rw [abs_of_pos hpos]
        linarith [mul_nonneg hx1_pos.le hcb_nonneg]
      have hd2_ge : g.dens r ≤ |g.dens r + tailFrac g r (n - r) * (g.contsAux r).b| := by
        have hpos : 0 < g.dens r + tailFrac g r (n - r) * (g.contsAux r).b := by positivity
        rw [abs_of_pos hpos]
        linarith [mul_nonneg hx2_pos.le hcb_nonneg]
      have hle1 : 1 / (g.dens r * |g.dens r + tailFrac g r (n + k - r) * (g.contsAux r).b|) ≤
          1 / (g.dens r) ^ 2 := by
        rw [sq]
        exact one_div_le_one_div_of_le (mul_pos hqr_pos hqr_pos)
          (mul_le_mul_of_nonneg_left hd1_ge hqr_pos.le)
      have hle2 : 1 / (g.dens r * |g.dens r + tailFrac g r (n - r) * (g.contsAux r).b|) ≤
          1 / (g.dens r) ^ 2 := by
        rw [sq]
        exact one_div_le_one_div_of_le (mul_pos hqr_pos hqr_pos)
          (mul_le_mul_of_nonneg_left hd2_ge hqr_pos.le)
      calc |g.convs (n + k) - g.convs n|
        _ = |(g.convs (n + k) - g.convs r) - (g.convs n - g.convs r)| := by ring_nf
        _ ≤ |g.convs (n + k) - g.convs r| + |g.convs n - g.convs r| := abs_sub _ _
        _ ≤ 1 / (g.dens r) ^ 2 + 1 / (g.dens r) ^ 2 := add_le_add (hb1.trans hle1) (hb2.trans hle2)
        _ = 2 / (g.dens r) ^ 2 := by ring
    have hq_tend : Tendsto (fun n ↦ g.dens (m n)) atTop atTop :=
      (tendsto_dens_atTop hg).comp hm_tend
    have hsq_tend : Tendsto (fun n ↦ (g.dens (m n)) ^ 2) atTop atTop := by
      simpa [sq] using Filter.Tendsto.atTop_mul_atTop₀ hq_tend hq_tend
    have herr_tend : Tendsto (fun n ↦ 2 / (g.dens (m n)) ^ 2) atTop (nhds 0) :=
      Filter.Tendsto.const_div_atTop hsq_tend 2
    have hcauchy : CauchySeq (fun n ↦ g.convs n) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      rw [Metric.tendsto_atTop] at herr_tend
      obtain ⟨N₀, hN₀⟩ := herr_tend ε hε
      refine ⟨max (m₀ + 1) N₀, fun p hp q hq ↦ ?_⟩
      rcases lt_trichotomy p q with hpq | rfl | hqp
      · have hdist : dist (2 / (g.dens (m p)) ^ 2) 0 < ε :=
          hN₀ p (le_trans (le_max_right _ _) hp)
        rw [Real.dist_eq] at hdist
        have hpos_err : 0 ≤ 2 / (g.dens (m p)) ^ 2 := by positivity
        have herr_lt : 2 / (g.dens (m p)) ^ 2 < ε := by
          rw [sub_zero, abs_of_nonneg hpos_err] at hdist
          exact hdist
        have hb := hbound p (le_trans (le_max_left _ _) hp) (q - p) (by omega)
        rw [show p + (q - p) = q by omega] at hb
        rw [Real.dist_eq, abs_sub_comm]
        exact hb.trans_lt herr_lt
      · simpa using hε
      · have hdist : dist (2 / (g.dens (m q)) ^ 2) 0 < ε :=
          hN₀ q (le_trans (le_max_right _ _) hq)
        rw [Real.dist_eq] at hdist
        have hpos_err : 0 ≤ 2 / (g.dens (m q)) ^ 2 := by positivity
        have herr_lt : 2 / (g.dens (m q)) ^ 2 < ε := by
          rw [sub_zero, abs_of_nonneg hpos_err] at hdist
          exact hdist
        have hb := hbound q (le_trans (le_max_left _ _) hq) (p - q) (by omega)
        rw [show q + (p - q) = p by omega] at hb
        rw [Real.dist_eq]
        exact hb.trans_lt herr_lt
    exact cauchySeq_tendsto_of_complete hcauchy
  · push Not at hinf
    obtain ⟨N, hN⟩ := hinf
    refine tietze_eventually_neg_one hg N fun m hm ↦ ?_
    rcases hg.partNumSeq_eq_neg_one_or_one m with hneg | hpos
    · exact hneg
    · exact absurd hpos (hN m hm)

/-- Sequence-indexed formulation of Tietze's Theorem for `b₀ : ℝ` and `a, b : ℕ → ℝ`
satisfying `a n ∈ {-1, 1}`, `1 ≤ b n`, and `1 ≤ b n + a (n + 1)` for all `n ≥ 1`. -/
theorem tietze_theorem_seq (b₀ : ℝ) (a b : ℕ → ℝ)
    (ha : ∀ n, 1 ≤ n → a n = -1 ∨ a n = 1)
    (hb : ∀ n, 1 ≤ n → 1 ≤ b n)
    (hab : ∀ n, 1 ≤ n → 1 ≤ b n + a (n + 1)) :
    ∃ L : ℝ,
      Tendsto (ofSeq b₀ a b).convs atTop (nhds L) ∧
      Tendsto (ofSeq b₀ a b).convs' atTop (nhds L) :=
  tietze_theorem ((isTietze_ofSeq_iff b₀ a b).mpr ⟨ha, hb, hab⟩)

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Alternating semi-regular continued fraction witness with `(a_{2k+1}, b_{2k+1}) = (1, 2)` and
`(a_{2k+2}, b_{2k+2}) = (-1, 1)`: this satisfies `IsTietze`, exhibits non-monotone denominators
`q₂ = 1 < 2 = q₁` when `(a₂, b₂) = (-1, 1)`, and converges by Tietze's theorem. -/
theorem alternating_semiregular_witness :
    let a : ℕ → ℝ := fun n ↦ if Odd n then 1 else -1
    let b : ℕ → ℝ := fun n ↦ if Odd n then 2 else 1
    let g := ofSeq 0 a b
    IsTietze g ∧ g.dens 2 < g.dens 1 ∧
      ∃ L : ℝ, Tendsto g.convs atTop (nhds L) ∧ Tendsto g.convs' atTop (nhds L) := by
  intro a b g
  have hg : IsTietze g := by
    rw [isTietze_ofSeq_iff]
    refine ⟨fun n _ ↦ ?_, fun n _ ↦ ?_, fun n _ ↦ ?_⟩
    · by_cases h : Odd n <;> simp [a, h]
    · by_cases h : Odd n <;> simp [b, h]
    · by_cases h : Odd n
      · have hne : ¬Odd (n + 1) := by simpa [Nat.odd_add_one] using h
        simp [a, b, h, hne]
        norm_num
      · have he : Odd (n + 1) := by simpa [Nat.odd_add_one] using h
        simp [a, b, h, he]
  have hq1 : g.dens 1 = 2 := by
    rw [dens_succ_eq (hg.1 0)]
    simp [g, a, b]
  have hq2 : g.dens 2 = 1 := by
    rw [dens_succ_eq (hg.1 1), ← nth_cont_eq_succ_nth_contAux, ← den_eq_conts_b, hq1,
      zeroth_den_eq_one]
    have hodd2 : ¬Odd 2 := by decide
    simp [g, a, b, hodd2]
    norm_num
  exact ⟨hg, by linarith, tietze_theorem hg⟩

/-- Negative continued fraction witness (`aₙ = -1, bₙ = 2` for `n ≥ 1`) satisfying `IsTietze`,
linear denominator growth `(n + 1 : ℝ) ≤ qₙ`, and convergence. -/
theorem negative_cf_witness :
    let g := ofSeq 0 (fun _ ↦ -1) (fun _ ↦ 2)
    IsTietze g ∧ (∀ n : ℕ, (n + 1 : ℝ) ≤ g.dens n) ∧
      ∃ L : ℝ, Tendsto g.convs atTop (nhds L) ∧ Tendsto g.convs' atTop (nhds L) := by
  intro g
  have hg : IsTietze g := by
    rw [isTietze_ofSeq_iff]
    exact ⟨fun _ _ ↦ Or.inl rfl, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num⟩
  have hneg : ∀ n, partNumSeq g n = -1 := fun n ↦ by simp [g]
  exact ⟨hg, fun n ↦ (dens_ge_succ_of_partNum_eq_neg_one hg hneg n).2,
    tendsto_convs_and_convs'_of_partNum_eq_neg_one hg hneg⟩

/-- Boundary sharpness witness: dropping `1 ≤ b₁ + a₂` (taking `a₁ = 1, b₁ = 1, a₂ = -1, b₂ = 1`)
produces a vanishing denominator `q₂ = 0`. -/
theorem semiregular_boundary_counterexample :
    let a : ℕ → ℝ := fun n ↦ if n = 1 then 1 else -1
    let b : ℕ → ℝ := fun _ ↦ 1
    let g := ofSeq 0 a b
    ¬IsTietze g ∧ g.dens 2 = 0 := by
  intro a b g
  have hnot : ¬IsTietze g := by
    rw [isTietze_ofSeq_iff]
    intro ⟨_, _, hab⟩
    have h1 := hab 1 le_rfl
    simp [a, b] at h1
    linarith
  have hq1 : g.dens 1 = 1 := by
    rw [dens_succ_eq (not_terminatedAt_ofSeq 0 a b 0)]
    simp [a, b]
  have hq2 : g.dens 2 = 0 := by
    rw [dens_succ_eq (not_terminatedAt_ofSeq 0 a b 1), ← nth_cont_eq_succ_nth_contAux,
      ← den_eq_conts_b, hq1, zeroth_den_eq_one]
    simp [a, b]
  exact ⟨hnot, hq2⟩

end Papers.arxiv_2203_05296
