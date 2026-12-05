module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, Hachem Hichri, "Periodic
   expansion of one by Salem numbers", arXiv:2206.06675, https://arxiv.org/abs/2206.06675, DOI:
   https://doi.org/10.1017/etds.2022.66. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06675.Basic

/-!
# Shifted-Addition Periodicity Criteria (Lemmas `\ref{Str1}` and `\ref{Str2}`)

This module formalizes Section 3's shifted-addition periodicity criteria from Akiyama and Hichri,
*Periodic expansion of one by Salem numbers* (`arXiv:2206.06675`):
1. The $(1, 2n+1)$-periodic candidate expansion word `shiftedAdditionWord` built from the central
   coefficients of a self-reciprocal integer polynomial.
2. Lemma `\ref{Str1}` (`lemma_str1`), proving exact minimal $(1, 2n+1)$-periodicity of
   $d_\beta(1)$ under the strict middle-coefficient bounds $u < g_i < v$.
3. Lemma `\ref{Str2}` (`lemma_str2`) and its general-degree extension `lemma_str2_any_deg`
   ($M \ge 2$), proving $(1, M + 1)$-eventual periodicity (minimal period $p \mid M + 1$) and the
   Parry property when $g_i = 1$ boundary cases occur.
4. A concrete quartic witness (`lemma_str2_minimal_period_counterexample`) showing that under
   Lemma `\ref{Str2}` the minimal period $p \mid 2n + 1$ can be strictly smaller ($p = 1 < 3$).

## Main declarations

* `Papers.«arxiv-2206.06675».shiftedAdditionWord`: $(1, 2n+1)$-periodic candidate word.
* `Papers.«arxiv-2206.06675».lemma_str1`, `Papers.«arxiv-2206.06675».lemma_str2`,
  `Papers.«arxiv-2206.06675».lemma_str2_any_deg`: Lemmas `\ref{Str1}` and `\ref{Str2}`
  (and arbitrary-degree extension $M \ge 2$).
* `Papers.«arxiv-2206.06675».lemma_str2_minimal_period_counterexample`: quartic polynomial
  $X^4 - 6 X^3 - 5 X^2 - 6 X + 1$ whose dominant root satisfies Lemma `\ref{Str2}` with $n = 1$
  yet has minimal $(1, 1)$-periodic $d_\beta(1) = 6(5)^\infty$.

## Source correspondence

* `SalemParryFRev.tex`: Section 3 (lines 237–375).

## Formalization notes

* In Lemma 4 (`SalemParryFRev.tex:339-366`), the conclusion states that $d_\beta(1)$ is
  $(1, 2n+1)$-periodic (where $(m, p)$-periodic is defined with minimal $m, p$ at line 90). In fact
  $d_\beta(1)$ has preperiod $1$ and period $2n+1$, so it is $(1, p)$-periodic for a divisor
  $p \mid 2n+1$; for $f(X) = X^4 - 6X^3 - 5X^2 - 6X + 1$ ($n = 1$), $d_\beta(1) = 6(5)^\infty$ is
  $(1, 1)$-periodic. See `lemma_str2_minimal_period_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2206_06675

open Filter Polynomial Set
open scoped BigOperators Topology

section ShiftedAdditionLemmas

/-- The $(1, 2n+1)$-periodic candidate word $c_1(c_2, \dots, c_{2n}, c_1 - 1, c_1 - 1)^\infty$
constructed in Lemmas `\ref{Str1}` and `\ref{Str2}` from $0$-indexed digits
$c : \mathrm{Fin}(2n+1) \to \mathbb{N}$ (where `c ⟨0, _⟩` is $c_1$, ..., `c ⟨2*n - 1, _⟩` is
$c_{2n}$). -/
def shiftedAdditionWord (n : ℕ) (c : Fin (2 * n + 1) → ℕ) : ℕ → ℕ
  | 0 => c ⟨0, by omega⟩
  | r + 1 =>
    let idx := r % (2 * n + 1)
    if h : idx + 1 < 2 * n then
      c ⟨idx + 1, by omega⟩
    else
      c ⟨0, by omega⟩ - 1

private def shiftedWordGen (M : ℕ) (c : Fin (M + 1) → ℕ) : ℕ → ℕ
  | 0 => c ⟨0, by omega⟩
  | r + 1 =>
    let idx := r % (M + 1)
    if h : idx + 1 < M then c ⟨idx + 1, by omega⟩ else c ⟨0, by omega⟩ - 1

private lemma shiftedWordGen_eq_shiftedAdditionWord (n : ℕ) (c : Fin (2 * n + 1) → ℕ) :
    shiftedWordGen (2 * n) c = shiftedAdditionWord n c := by
  funext k; cases k <;> rfl

private lemma shiftedWordGen_periodic {M : ℕ} (c : Fin (M + 1) → ℕ) :
    IsEventuallyPeriodicWith (shiftedWordGen M c) 1 (M + 1) := by
  refine ⟨by omega, fun k ↦ ?_⟩
  rw [show 1 + k + (M + 1) = (k + (M + 1)) + 1 by omega, show 1 + k = k + 1 by omega]
  simp [shiftedWordGen, Nat.add_mod_right]

/-- `shiftedAdditionWord` is eventually periodic with preperiod $1$ and period $2n+1$. -/
theorem isEventuallyPeriodicWith_shiftedAdditionWord (n : ℕ) (c : Fin (2 * n + 1) → ℕ) :
    IsEventuallyPeriodicWith (shiftedAdditionWord n c) 1 (2 * n + 1) :=
  shiftedWordGen_eq_shiftedAdditionWord n c ▸ shiftedWordGen_periodic c

private lemma shiftedWordGen_not_pure {M : ℕ} {c : Fin (M + 1) → ℕ}
    (hc0 : 2 ≤ c ⟨0, by omega⟩) :
    ∀ q, ¬ IsEventuallyPeriodicWith (shiftedWordGen M c) 0 q := by
  rintro q ⟨hq, hper⟩
  have hmul := IsEventuallyPeriodicWith.add_mul ⟨hq, hper⟩ 0 (M + 1)
  rw [zero_add, zero_add, Nat.mul_comm] at hmul
  have hpos : 0 < (M + 1) * q := Nat.mul_pos (by omega) hq
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hmod : r % (M + 1) = M := by
    have : (M + 1) * q = (M + 1) * (q - 1) + (M + 1) := by
      cases q with | zero => omega | succ q' => simp [Nat.mul_succ]
    have hr' : r = (M + 1) * (q - 1) + M := by omega
    rw [hr', Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hval : shiftedWordGen M c ((M + 1) * q) = c ⟨0, by omega⟩ - 1 := by
    rw [hr, shiftedWordGen, dite_eq_right_of_eq_false (eq_false (by omega))]
  rw [Nat.mul_comm, hval] at hmul
  simp only [shiftedWordGen] at hmul
  omega

/-- `shiftedAdditionWord` is not purely periodic when $c_1 \ge 2$. -/
theorem not_purelyPeriodic_shiftedAdditionWord {n : ℕ} {c : Fin (2 * n + 1) → ℕ}
    (hc0 : 2 ≤ c ⟨0, by omega⟩) :
    ∀ q, ¬ IsEventuallyPeriodicWith (shiftedAdditionWord n c) 0 q :=
  shiftedWordGen_eq_shiftedAdditionWord n c ▸ shiftedWordGen_not_pure hc0

private lemma str2_tsum_eq_one {M : ℕ} (hM : 2 ≤ M) {β : ℝ} (hβ1 : 1 < β)
    {c : Fin (M + 1) → ℕ}
    (hc_symm : ∀ i : Fin (M + 1), c ⟨M - i.1, by omega⟩ = c i)
    (hc0_ge2 : 2 ≤ c ⟨0, by omega⟩)
    (hpoly : β ^ (M + 2) + 1 - ∑ i : Fin (M + 1), (c i : ℝ) * β ^ (i.1 + 1) = 0) :
    (∑' k : ℕ, (shiftedWordGen M c k : ℝ) / β ^ (k + 1)) = 1 := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  let P := M + 1
  let B : ℝ := ∑ j ∈ Finset.range P, (shiftedWordGen M c (j + 1) : ℝ) / β ^ (j + 2)
  have hrecip : (∑ i : Fin (M + 1), (c i : ℝ) / β ^ (i.1 + 1)) = 1 + 1 / β ^ (M + 2) := by
    have hdiv := congrArg (· / β ^ (M + 2)) hpoly
    rw [zero_div, sub_div, add_div, div_self (pow_ne_zero _ hβ0.ne'), Finset.sum_div] at hdiv
    have hreidx : (∑ i : Fin (M + 1), (c i : ℝ) * β ^ (i.1 + 1) / β ^ (M + 2)) =
        ∑ i : Fin (M + 1), (c i : ℝ) / β ^ (i.1 + 1) := by
      let rev : Fin (M + 1) ≃ Fin (M + 1) :=
        { toFun := fun i ↦ ⟨M - i.1, by omega⟩, invFun := fun i ↦ ⟨M - i.1, by omega⟩,
          left_inv := fun i ↦ by ext; dsimp; omega, right_inv := fun i ↦ by ext; dsimp; omega }
      rw [← Equiv.sum_comp rev]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [rev, Equiv.coe_fn_mk, hc_symm]
      rw [show M + 2 = (M - i.1 + 1) + (i.1 + 1) by omega,
        pow_add, pow_add, pow_one, ← mul_assoc]
      field_simp [pow_ne_zero (M - i.1) hβ0.ne']; ring
    rw [hreidx] at hdiv; linarith
  have hB_expand : B =
      (∑ j ∈ Finset.range (M - 1),
        if hj : j + 1 < M + 1 then (c ⟨j + 1, hj⟩ : ℝ) / β ^ (j + 2) else 0) +
      ((c ⟨0, by omega⟩ : ℝ) - 1) / β ^ (M + 1) +
      ((c ⟨0, by omega⟩ : ℝ) - 1) / β ^ (M + 2) := by
    dsimp only [B]
    rw [show P = (M - 1) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    have hmod1 : ((M - 1) + 1) % (M + 1) = M := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hmod2 : (M - 1) % (M + 1) = M - 1 := Nat.mod_eq_of_lt (by omega)
    have hl1 : shiftedWordGen M c ((M - 1) + 1 + 1) = c ⟨0, by omega⟩ - 1 := by
      rw [shiftedWordGen, dite_eq_right_of_eq_false (eq_false (by omega))]
    have hl2 : shiftedWordGen M c ((M - 1) + 1) = c ⟨0, by omega⟩ - 1 := by
      rw [shiftedWordGen, dite_eq_right_of_eq_false (eq_false (by omega))]
    rw [hl1, hl2, Nat.cast_sub (by omega), Nat.cast_one,
      show (M - 1) + 2 = M + 1 by omega, show (M - 1) + 1 + 2 = M + 2 by omega]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < M - 1 := Finset.mem_range.mp hj
    have hj_mod : j % (M + 1) = j := Nat.mod_eq_of_lt (by omega)
    have hsw : shiftedWordGen M c (j + 1) = c ⟨j + 1, by omega⟩ := by
      rw [shiftedWordGen, dite_eq_left_of_eq_true (eq_true (by omega))]
      congr 1; ext; dsimp; omega
    rw [hsw, dite_eq_left_of_eq_true (eq_true (by omega))]
  have hrecip_split : (∑ i : Fin (M + 1), (c i : ℝ) / β ^ (i.1 + 1)) =
      (c ⟨0, by omega⟩ : ℝ) / β +
      (∑ j ∈ Finset.range (M - 1),
        if hj : j + 1 < M + 1 then (c ⟨j + 1, hj⟩ : ℝ) / β ^ (j + 2) else 0) +
      (c ⟨0, by omega⟩ : ℝ) / β ^ (M + 1) := by
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, zero_add, pow_one]
    let g_fin : Fin ((M - 1) + 1) → ℝ := fun k ↦ (c ⟨k.1 + 1, by omega⟩ : ℝ) / β ^ (k.1 + 2)
    have hcast_sum : (∑ i : Fin M, (c i.succ : ℝ) / β ^ (i.succ.1 + 1)) =
        ∑ k : Fin ((M - 1) + 1), g_fin k := by
      refine Fintype.sum_equiv (finCongr (by omega : M = (M - 1) + 1)) _ _ fun i ↦ ?_
      dsimp only [g_fin, finCongr, Equiv.coe_fn_mk]; congr 2
    rw [hcast_sum, Fin.sum_univ_castSucc, ← add_assoc]
    congr 1
    · congr 1
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < M - 1 := Finset.mem_range.mp hj
      simp only [g_fin, Fin.val_castSucc, dite_eq_left_of_eq_true (eq_true hj_lt),
        dite_eq_left_of_eq_true (eq_true (by omega : j + 1 < M + 1))]
    · dsimp only [g_fin]
      have hcs : c ⟨(Fin.last (M - 1)).1 + 1, by omega⟩ = c ⟨0, by omega⟩ := by
        have h1 : (⟨(Fin.last (M - 1)).1 + 1, by omega⟩ : Fin (M + 1)) =
            ⟨M - 0, by omega⟩ := by ext; dsimp; omega
        rw [h1]; exact hc_symm ⟨0, by omega⟩
      rw [hcs]; congr 2; dsimp; omega
  have hsub : ((c ⟨0, by omega⟩ : ℝ) - 1) / β ^ (M + 1) +
      ((c ⟨0, by omega⟩ : ℝ) - 1) / β ^ (M + 2) =
      (c ⟨0, by omega⟩ : ℝ) / β ^ (M + 1) - 1 / β ^ (M + 1) +
      (c ⟨0, by omega⟩ : ℝ) / β ^ (M + 2) - 1 / β ^ (M + 2) := by
    field_simp [pow_ne_zero (M + 1) hβ0.ne', pow_ne_zero (M + 2) hβ0.ne']; ring
  have hblock : (c ⟨0, by omega⟩ : ℝ) / β + B =
      1 - 1 / β ^ P + (c ⟨0, by omega⟩ : ℝ) / β ^ (P + 1) := by
    rw [hB_expand, show P = M + 1 from rfl]; linarith
  have hB_eq : B = (1 - (c ⟨0, by omega⟩ : ℝ) / β) * (1 - (1 / β) ^ P) := by
    have h1 : (c ⟨0, by omega⟩ : ℝ) / β ^ (P + 1) = ((c ⟨0, by omega⟩ : ℝ) / β) * (1 / β) ^ P := by
      rw [pow_succ', one_div_pow]; field_simp [hβ0.ne', pow_ne_zero P hβ0.ne']
    rw [one_div_pow] at h1 ⊢; linarith
  have hmax : ∃ B₀ : ℕ, ∀ k : ℕ, shiftedWordGen M c k ≤ B₀ := by
    refine ⟨Finset.univ.sup c, fun k ↦ ?_⟩
    cases k with
    | zero => exact Finset.le_sup (f := c) (Finset.mem_univ _)
    | succ r =>
      simp only [shiftedWordGen]; split_ifs
      · exact Finset.le_sup (f := c) (Finset.mem_univ _)
      · exact le_trans (Nat.sub_le _ _) (Finset.le_sup (f := c) (Finset.mem_univ _))
  obtain ⟨B₀, hB₀⟩ := hmax
  have hsumm : Summable (fun k : ℕ ↦ (shiftedWordGen M c k : ℝ) / β ^ (k + 1)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (((summable_geometric_of_lt_one (by positivity) ((div_lt_one hβ0).mpr hβ1)).comp_injective
        (add_left_injective 1)).mul_left (B₀ : ℝ))
    simp only [Function.comp_apply, one_div_pow]
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hB₀ k)) (by positivity)
  rw [hsumm.tsum_eq_zero_add]
  have h0 : (shiftedWordGen M c 0 : ℝ) / β ^ (0 + 1) = (c ⟨0, by omega⟩ : ℝ) / β := by
    simp [shiftedWordGen]
  rw [h0]
  have hper := shiftedWordGen_periodic c
  have hblock_q : ∀ q : ℕ,
      (∑ j ∈ Finset.range P,
        (shiftedWordGen M c (q * P + j + 1) : ℝ) / β ^ (q * P + j + 2)) =
      B * ((1 / β) ^ P) ^ q := by
    intro q; dsimp only [B]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hshift : shiftedWordGen M c (q * P + j + 1) = shiftedWordGen M c (j + 1) := by
      have := hper.add_mul j q
      rwa [show 1 + j + q * P = q * P + j + 1 by omega, show 1 + j = j + 1 by omega] at this
    rw [hshift, one_div_pow, one_div_pow, ← pow_mul,
      show q * P + j + 2 = (j + 2) + P * q by rw [Nat.mul_comm q P]; omega, pow_add]
    field_simp [pow_ne_zero _ hβ0.ne']
  have hsum_QP : ∀ Q : ℕ,
      (∑ k ∈ Finset.range (Q * P),
        (shiftedWordGen M c (k + 1) : ℝ) / β ^ (k + 2)) =
      ∑ q ∈ Finset.range Q, B * ((1 / β) ^ P) ^ q := by
    intro Q; induction Q with
    | zero => simp
    | succ Q ih =>
      rw [Nat.succ_mul Q P, Finset.sum_range_add, ih, hblock_q Q, Finset.sum_range_succ]
  have hlt1 : (1 / β) ^ P < 1 := pow_lt_one₀ (by positivity) ((div_lt_one hβ0).mpr hβ1) (by omega)
  have hval : B * (1 - (1 / β) ^ P)⁻¹ = 1 - (c ⟨0, by omega⟩ : ℝ) / β := by
    rw [hB_eq, mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hlt1.ne'), mul_one]
  have hlim_geom : Tendsto (fun Q : ℕ ↦ ∑ q ∈ Finset.range Q, B * ((1 / β) ^ P) ^ q)
      atTop (nhds (1 - (c ⟨0, by omega⟩ : ℝ) / β)) := by
    rw [← hval]
    exact ((hasSum_geometric_of_lt_one (by positivity) hlt1).mul_left B).tendsto_sum_nat
  have hsubseq := (((summable_nat_add_iff 1).mpr hsumm).hasSum.tendsto_sum_nat).comp
    (tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.mul_le_mul_right P hab)
      (fun b ↦ ⟨b, Nat.le_mul_of_pos_right b (by omega)⟩))
  dsimp only [Function.comp_def] at hsubseq
  simp_rw [hsum_QP] at hsubseq
  have htail_eq := tendsto_nhds_unique hsubseq hlim_geom
  linarith

/-- Weighted infinite series of `shiftedAdditionWord` equals $1$ when $c$ comes from a symmetric
polynomial vanishing at $\beta$. -/
theorem tsum_shiftedAdditionWord_eq_one {β : ℝ} (hβ : 1 < β) {n : ℕ} (hn : 1 ≤ n)
    {c : Fin (2 * n + 1) → ℕ}
    (hc_symm : ∀ i : Fin (2 * n + 1), c ⟨2 * n - i.1, by omega⟩ = c i)
    (hc0 : 2 ≤ c ⟨0, by omega⟩)
    (hpoly : β ^ (2 * n + 2) + 1 -
      ∑ i : Fin (2 * n + 1), (c i : ℝ) * β ^ (i.1 + 1) = 0) :
    (∑' k : ℕ, (shiftedAdditionWord n c k : ℝ) / β ^ (k + 1)) = 1 :=
  shiftedWordGen_eq_shiftedAdditionWord n c ▸
    str2_tsum_eq_one (by omega : 2 ≤ 2 * n) hβ hc_symm hc0 hpoly

private lemma shiftedWordGen_selfLex {M : ℕ} (hM : 2 ≤ M) {c : Fin (M + 1) → ℕ}
    (hc0 : 2 ≤ c ⟨0, by omega⟩)
    (hdom : ∀ i : Fin (M + 1), (hi1 : 1 ≤ i.1) → (hi2 : i.1 ≤ M - 1) →
      c i < c ⟨0, by omega⟩ ∨
        (c i = c ⟨0, by omega⟩ ∧ i.1 ≤ M - 2 ∧
          c ⟨i.1 + 1, by omega⟩ < c ⟨1, by omega⟩)) :
    ∀ m : ℕ, 1 ≤ m →
      LexLt (fun k ↦ shiftedWordGen M c (m + k)) (shiftedWordGen M c) := by
  intro m hm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let idx := r % (M + 1)
  have hidx_lt : idx < M + 1 := Nat.mod_lt r (by omega)
  by_cases hlt : idx + 1 < M
  · have hw0 : shiftedWordGen M c (r.succ + 0) = c ⟨idx + 1, by omega⟩ := by
      rw [show r.succ + 0 = r + 1 by omega, shiftedWordGen,
        dite_eq_left_of_eq_true (eq_true (by omega))]
    rcases hdom ⟨idx + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) with
        hstrict | ⟨heq, hle2, hnext⟩
    · refine ⟨0, fun j hj ↦ (Nat.not_lt_zero j hj).elim, ?_⟩
      dsimp only; rw [hw0, shiftedWordGen]; exact hstrict
    · dsimp only at hle2
      refine ⟨1, fun j hj ↦ ?_, ?_⟩
      · have hj0 : j = 0 := by omega
        subst hj0; dsimp only; rw [hw0, shiftedWordGen]; exact heq
      · have hmod1 : (r + 1) % (M + 1) = idx + 1 := by
          have hdiv := Nat.div_add_mod r (M + 1)
          rw [show r + 1 = (M + 1) * (r / (M + 1)) + (idx + 1) by dsimp only [idx]; omega,
            Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hw1 : shiftedWordGen M c (r.succ + 1) = c ⟨idx + 2, by omega⟩ := by
          rw [show r.succ + 1 = (r + 1) + 1 by omega, shiftedWordGen,
            dite_eq_left_of_eq_true (eq_true (by rw [hmod1]; omega))]
          simp only [hmod1]
        have hw1_base : shiftedWordGen M c 1 = c ⟨1, by omega⟩ := by
          have h0m : 0 % (M + 1) = 0 := Nat.zero_mod _
          rw [shiftedWordGen, dite_eq_left_of_eq_true (eq_true (by omega))]; simp only [h0m]
        dsimp only; rw [hw1, hw1_base]
        convert hnext using 2
  · refine ⟨0, fun j hj ↦ (Nat.not_lt_zero j hj).elim, ?_⟩
    have hw0 : shiftedWordGen M c (r.succ + 0) = c ⟨0, by omega⟩ - 1 := by
      rw [show r.succ + 0 = r + 1 by omega, shiftedWordGen,
        dite_eq_right_of_eq_false (eq_false (by omega))]
    dsimp only; rw [hw0, shiftedWordGen]; omega

/-- Lexicographic dominance of `shiftedAdditionWord` under the conditions of Lemma `\ref{Str2}`. -/
theorem shiftedAdditionWord_selfLex {n : ℕ} (hn : 1 ≤ n) {c : Fin (2 * n + 1) → ℕ}
    (hc0 : 2 ≤ c ⟨0, by omega⟩)
    (hdom : ∀ i : Fin (2 * n + 1), (hi1 : 1 ≤ i.1) → (hi2 : i.1 ≤ 2 * n - 1) →
      c i < c ⟨0, by omega⟩ ∨
        (c i = c ⟨0, by omega⟩ ∧ i.1 ≤ 2 * n - 2 ∧
          c ⟨i.1 + 1, by omega⟩ < c ⟨1, by omega⟩)) :
    ∀ m : ℕ, 1 ≤ m →
      LexLt (fun k ↦ shiftedAdditionWord n c (m + k)) (shiftedAdditionWord n c) :=
  shiftedWordGen_eq_shiftedAdditionWord n c ▸
    shiftedWordGen_selfLex (by omega : 2 ≤ 2 * n) hc0 hdom

private lemma coeff_finset_sum {ι R : Type*} [Semiring R] (s : Finset ι) (F : ι → R[X]) (m : ℕ) :
    (∑ i ∈ s, F i).coeff m = ∑ i ∈ s, (F i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha _ => simp [Finset.sum_insert ha]

private lemma eval_finset_sum_aux {ι R : Type*} [Semiring R] (s : Finset ι) (F : ι → R[X]) (x : R) :
    eval x (∑ i ∈ s, F i) = ∑ i ∈ s, eval x (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, eval_add, ih]

/-- Auxiliary self-reciprocity and digit extraction from a polynomial $f \in \mathbb{Z}[X]$
factoring as $(X - \beta)(X - \beta^{-1})(X^{M} + 1 + \sum_{i=1}^{M-1} g_i X^i)$ for $M \ge 2$. -/
private lemma extract_symmetric_coeffs {M : ℕ} (hM : 2 ≤ M) {f : ℤ[X]}
    (hf_mon : f.Monic) (hf_deg : f.natDegree = M + 2) (hf0 : f.coeff 0 = 1)
    {u v β : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1)
    (hβu : 2 / u < β)
    {g : ℕ → ℝ} (hg0 : g 0 = 1) (hgM : g M = 1)
    (hg_rng : ∀ i, 1 ≤ i → i ≤ M - 1 → (u < g i ∧ g i < v) ∨ g i = 1)
    (hfac : f.map (algebraMap ℤ ℝ) =
      (X - C β) * (X - C β⁻¹) *
        (X ^ M + 1 + ∑ i ∈ Finset.Icc 1 (M - 1), C (g i) * X ^ i)) :
    ∃ c : Fin (M + 1) → ℕ,
      (∀ i : Fin (M + 1), c ⟨M - i.1, by omega⟩ = c i) ∧
      (∀ i : Fin (M + 1),
        (c i : ℝ) = (β + β⁻¹) * g i.1 - (if i.1 = 0 then 0 else g (i.1 - 1)) -
          (if i.1 = M then 0 else g (i.1 + 1))) ∧
      (∀ i : Fin (M + 1), 1 ≤ c i) ∧
      2 ≤ c ⟨0, by omega⟩ ∧
      f.reverse = f ∧
      β ^ (M + 2) + 1 - ∑ i : Fin (M + 1), (c i : ℝ) * β ^ (i.1 + 1) = 0 := by
  have hβ2 : 2 < β := lt_trans ((lt_div_iff₀ hu).mpr (by linarith)) hβu
  have hβ0 : 0 < β := by linarith
  let G : ℝ[X] := ∑ j ∈ Finset.range (M + 1), C (g j) * X ^ j
  have hG_coeff : ∀ m : ℕ, G.coeff m = if m < M + 1 then g m else 0 := by
    intro m; dsimp only [G]; rw [coeff_finset_sum]; simp only [coeff_C_mul_X_pow]
    by_cases hm : m < M + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hm).elim), Finset.sum_eq_single m]
      · simp
      · intro j _ hj; exact ite_eq_right_iff.mpr fun h ↦ (hj h.symm).elim
      · intro hnot; exact (hnot (Finset.mem_range.mpr hm)).elim
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hm h).elim)]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_lt : j < M + 1 := Finset.mem_range.mp hj
      exact ite_eq_right_iff.mpr fun h ↦ by subst h; exact (hm hj_lt).elim
  have hG_eq : X ^ M + 1 + ∑ i ∈ Finset.Icc 1 (M - 1), C (g i) * X ^ i = G := by
    dsimp only [G]
    rw [show M + 1 = ((M - 1) + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ',
      hg0, map_one, pow_zero, mul_one, show (M - 1) + 1 = M by omega, hgM, map_one, one_mul]
    have hicc : Finset.Icc 1 (M - 1) = (Finset.range (M - 1)).image (fun x ↦ x + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨x, _, hxk⟩ ↦ by subst hxk; omega⟩
    rw [hicc, Finset.sum_image (fun a _ b _ h ↦ by omega)]; ring
  rw [hG_eq] at hfac
  have hquad : (X - C β) * (X - C β⁻¹) = X ^ 2 - C (β + β⁻¹) * X + 1 := by
    have h1 : (1 : ℝ[X]) = C (β * β⁻¹) := by rw [mul_inv_cancel₀ hβ0.ne', map_one]
    rw [h1, map_add, map_mul]; ring
  rw [hquad] at hfac
  let cInt : Fin (M + 1) → ℤ := fun i ↦ -(f.coeff (i.1 + 1))
  have hc_real : ∀ i : Fin (M + 1),
      (cInt i : ℝ) = (β + β⁻¹) * g i.1 - (if i.1 = 0 then 0 else g (i.1 - 1)) -
        (if i.1 = M then 0 else g (i.1 + 1)) := by
    intro i
    have hcoeff := congrArg (fun P : ℝ[X] ↦ P.coeff (i.1 + 1)) hfac
    rw [coeff_map, eq_intCast] at hcoeff
    have hrhs : ((X ^ 2 - C (β + β⁻¹) * X + 1) * G).coeff (i.1 + 1) =
        (if i.1 = 0 then 0 else g (i.1 - 1)) - (β + β⁻¹) * g i.1 +
          (if i.1 = M then 0 else g (i.1 + 1)) := by
      rw [add_mul, sub_mul, one_mul, coeff_add, coeff_sub, coeff_X_pow_mul', mul_assoc,
        coeff_C_mul, coeff_X_mul]
      by_cases h0 : i.1 = 0
      · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), hG_coeff, hG_coeff, h0, zero_add,
          ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
          ite_eq_right_iff.mpr (fun h ↦ by omega)]
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim),
          show i.1 + 1 - 2 = i.1 - 1 by omega, hG_coeff, hG_coeff, hG_coeff]
        by_cases hM_eq : i.1 = M
        · rw [hM_eq, ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim),
            ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
            ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
        · simp [h0, hM_eq, show i.1 - 1 < M + 1 by omega, show i.1 < M + 1 by omega,
            show i.1 + 1 < M + 1 by omega]
    dsimp only [cInt]; push_cast; linarith [hcoeff, hrhs]
  have hg_bounds_all : ∀ k, k ≤ M → 0 < g k ∧ g k ≤ 1 := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; rw [hg0]; norm_num
    · by_cases hkM : k = M
      · subst hkM; rw [hgM]; norm_num
      · rcases hg_rng k (by omega) (by omega) with ⟨hlo, hhi⟩ | heq
        · exact ⟨hu.trans hlo, (hhi.trans hv).le⟩
        · rw [heq]; norm_num
  have hg_symm : ∀ k, k ≤ M → g (M - k) = g k := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp [hg0, hgM]
      · by_cases hkM : k = M
        · subst hkM; simp [hg0, hgM]
        · have hk1 : k - 1 < M + 1 := by omega
          have hk2 : M - k + 1 < M + 1 := by omega
          have hdiff_int : (cInt ⟨k - 1, hk1⟩ : ℝ) - (cInt ⟨M - k + 1, hk2⟩ : ℝ) =
              g (M - k) - g k := by
            by_cases hk_eq1 : k = 1
            · subst hk_eq1
              have e1 : (⟨1 - 1, hk1⟩ : Fin (M + 1)) = ⟨0, by omega⟩ := by ext; simp
              have e2 : (⟨M - 1 + 1, hk2⟩ : Fin (M + 1)) = ⟨M, by omega⟩ := by ext; dsimp; omega
              rw [e1, e2]
              have q1 := hc_real ⟨0, by omega⟩; have q2 := hc_real ⟨M, by omega⟩
              simp only [↓reduceIte, show (0 : ℕ) ≠ M by omega, zero_add, hg0, hgM,
                show M ≠ 0 by omega] at q1 q2
              linarith
            · have q1 := hc_real ⟨k - 1, hk1⟩; have q2 := hc_real ⟨M - k + 1, hk2⟩
              dsimp only at q1 q2
              simp only [show k - 1 ≠ M by omega, show M - k + 1 ≠ M by omega,
                show k - 1 ≠ 0 by omega, show M - k + 1 ≠ 0 by omega, ↓reduceIte] at q1 q2
              have hprev : g (k - 1 - 1) = g (M - k + 1 + 1) := by
                rw [show k - 1 - 1 = k - 2 by omega, show M - k + 1 + 1 = M - (k - 2) by omega,
                  ih (k - 2) (by omega) (by omega)]
              have hmid : g (M - k + 1) = g (k - 1) := by
                rw [show M - k + 1 = M - (k - 1) by omega, ih (k - 1) (by omega) (by omega)]
              rw [q1, q2, hprev, hmid, show k - 1 + 1 = k by omega,
                show M - k + 1 - 1 = M - k by omega]; ring
          have hlt1 : |g (M - k) - g k| < 1 := by
            have b1 := hg_bounds_all (M - k) (by omega); have b2 := hg_bounds_all k hk
            rw [abs_lt]; constructor <;> linarith
          have hdiff_cast : ((cInt ⟨k - 1, hk1⟩ - cInt ⟨M - k + 1, hk2⟩ : ℤ) : ℝ) =
              g (M - k) - g k := by push_cast; exact hdiff_int
          rw [← hdiff_cast] at hlt1
          have hz0 : cInt ⟨k - 1, hk1⟩ - cInt ⟨M - k + 1, hk2⟩ = 0 := by
            by_contra hne
            have h1 : (1 : ℝ) ≤ ((|cInt ⟨k - 1, hk1⟩ - cInt ⟨M - k + 1, hk2⟩| : ℤ) : ℝ) := by
              exact_mod_cast Int.one_le_abs hne
            rw [Int.cast_abs] at h1; linarith
          have hz0_real : ((cInt ⟨k - 1, hk1⟩ - cInt ⟨M - k + 1, hk2⟩ : ℤ) : ℝ) = 0 := by
            exact_mod_cast hz0
          linarith
  have hc_symm_int : ∀ i : Fin (M + 1), cInt ⟨M - i.1, by omega⟩ = cInt i := by
    intro i
    suffices h : (cInt ⟨M - i.1, by omega⟩ : ℝ) = (cInt i : ℝ) by exact_mod_cast h
    rw [hc_real ⟨M - i.1, by omega⟩, hc_real i]; dsimp only
    have h1 := hg_symm i.1 (by omega)
    have h2 : (if M - i.1 = 0 then 0 else g (M - i.1 - 1)) =
        (if i.1 = M then 0 else g (i.1 + 1)) := by
      by_cases hiM : i.1 = M
      · rw [hiM, Nat.sub_self]; simp
      · simp only [show M - i.1 ≠ 0 by omega, hiM, ↓reduceIte]
        rw [show M - i.1 - 1 = M - (i.1 + 1) by omega, hg_symm (i.1 + 1) (by omega)]
    have h3 : (if M - i.1 = M then 0 else g (M - i.1 + 1)) =
        (if i.1 = 0 then 0 else g (i.1 - 1)) := by
      by_cases hi0 : i.1 = 0
      · rw [hi0, Nat.sub_zero]; simp
      · simp only [show M - i.1 ≠ M by omega, hi0, ↓reduceIte]
        rw [show M - i.1 + 1 = M - (i.1 - 1) by omega, hg_symm (i.1 - 1) (by omega)]
    rw [h1, h2, h3]; ring
  have hc_pos : ∀ i : Fin (M + 1), 1 ≤ cInt i := by
    intro i
    suffices h : (0 : ℝ) < (cInt i : ℝ) by
      have hgt : (0 : ℤ) < cInt i := by exact_mod_cast h
      omega
    rw [hc_real i]
    have hprev : (if i.1 = 0 then 0 else g (i.1 - 1)) ≤ 1 := by
      split_ifs
      · exact zero_le_one
      · exact (hg_bounds_all (i.1 - 1) (by omega)).2
    have hnext : (if i.1 = M then 0 else g (i.1 + 1)) ≤ 1 := by
      split_ifs
      · exact zero_le_one
      · exact (hg_bounds_all (i.1 + 1) (by omega)).2
    by_cases hi0 : i.1 = 0
    · simp only [hi0, hg0, ↓reduceIte, zero_add] at hnext ⊢; linarith [inv_pos.mpr hβ0]
    · by_cases hiM : i.1 = M
      · simp only [hiM, hgM, ↓reduceIte] at hprev ⊢; linarith [inv_pos.mpr hβ0]
      · rcases hg_rng i.1 (by omega) (by omega) with ⟨hlo, _⟩ | heq
        · have := (div_lt_iff₀ hu).mp hβu
          have hbinv := mul_pos (inv_pos.mpr hβ0) (hu.trans hlo)
          nlinarith
        · rw [heq]; linarith [inv_pos.mpr hβ0]
  have hc0_ge2 : 2 ≤ cInt ⟨0, by omega⟩ := by
    suffices h : (1 : ℝ) < (cInt ⟨0, by omega⟩ : ℝ) by
      have hgt : (1 : ℤ) < cInt ⟨0, by omega⟩ := by exact_mod_cast h
      omega
    rw [hc_real ⟨0, by omega⟩]
    simp only [hg0, ↓reduceIte, zero_add, show (0 : ℕ) ≠ M by omega]
    have hg1_le : g 1 ≤ 1 := (hg_bounds_all 1 (by omega)).2
    linarith [inv_pos.mpr hβ0]
  let c : Fin (M + 1) → ℕ := fun i ↦ (cInt i).toNat
  have hc_cast : ∀ i : Fin (M + 1), (c i : ℤ) = cInt i := fun i ↦
    Int.toNat_of_nonneg (by linarith [hc_pos i])
  have hf_rev : f.reverse = f := by
    ext k; rw [coeff_reverse]
    by_cases hk : k ≤ M + 2
    · rw [revAt_le (hf_deg ▸ hk), hf_deg]
      by_cases hk0 : k = 0
      · subst hk0; simp [hf0, ← hf_deg, hf_mon.coeff_natDegree]
      · by_cases hkM2 : k = M + 2
        · subst hkM2; simp [hf0, ← hf_deg, hf_mon.coeff_natDegree]
        · have hsym := hc_symm_int ⟨k - 1, by omega⟩
          dsimp only [cInt] at hsym
          rw [show M - (k - 1) + 1 = M + 2 - k by omega, show k - 1 + 1 = k by omega] at hsym
          omega
    · rw [revAt_eq_self_of_lt (hf_deg ▸ (not_le.mp hk)), coeff_eq_zero_of_natDegree_lt (by omega)]
  have hf_root_real : eval β (f.map (algebraMap ℤ ℝ)) = 0 := by
    rw [hfac]; simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C, eval_one]
    have hmul_inv : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ0.ne'
    have hquad0 : β ^ 2 - (β + β⁻¹) * β + 1 = 0 := by
      calc β ^ 2 - (β + β⁻¹) * β + 1 = 1 - β * β⁻¹ := by ring
        _ = 0 := by rw [hmul_inv, sub_self]
    rw [hquad0, zero_mul]
  have hf_eq_sum : f = X ^ (M + 2) + 1 -
      ∑ i : Fin (M + 1), C (c i : ℤ) * X ^ (i.1 + 1) := by
    ext k; rw [coeff_sub, coeff_add, coeff_X_pow, coeff_one, coeff_finset_sum]
    simp only [coeff_C_mul_X_pow]
    by_cases hk0 : k = 0
    · subst hk0; simp [hf0]
    · by_cases hkM2 : k = M + 2
      · subst hkM2
        have htop : f.coeff (M + 2) = 1 := by rw [← hf_deg]; exact hf_mon.coeff_natDegree
        have hz : (∑ x : Fin (M + 1), if M + 2 = x.1 + 1 then (c x : ℤ) else 0) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun h ↦ by have := x.2; omega
        rw [htop, hz]; simp
      · by_cases hlt : k < M + 2
        · have hi : k - 1 < M + 1 := by omega
          simp only [hk0, hkM2, ↓reduceIte]
          rw [Finset.sum_eq_single ⟨k - 1, hi⟩]
          · have heq : k = (⟨k - 1, hi⟩ : Fin (M + 1)).1 + 1 := by dsimp; omega
            rw [ite_eq_left_iff.mpr (fun h ↦ (h heq).elim), hc_cast]
            dsimp only [cInt]
            have hidx : (⟨k - 1, hi⟩ : Fin (M + 1)).1 + 1 = k := by dsimp; omega
            rw [hidx]; ring
          · intro j _ hj; exact ite_eq_right_iff.mpr fun h ↦ (hj (by ext; dsimp; omega)).elim
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          have hz : (∑ x : Fin (M + 1), if k = x.1 + 1 then (c x : ℤ) else 0) = 0 :=
            Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun h ↦ by have := x.2; omega
          rw [hz]; simp [hk0, hkM2]
  have hpoly : β ^ (M + 2) + 1 - ∑ i : Fin (M + 1), (c i : ℝ) * β ^ (i.1 + 1) = 0 := by
    have h1 := congrArg (eval β) (congrArg (Polynomial.map (algebraMap ℤ ℝ)) hf_eq_sum)
    rw [hf_root_real, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_sum, eval_sub, eval_add, eval_pow, eval_X, eval_one,
      eval_finset_sum_aux] at h1
    have hsum_eval : (∑ x : Fin (M + 1),
        eval β (Polynomial.map (algebraMap ℤ ℝ) (C (c x : ℤ) * X ^ (x.1 + 1)))) =
        ∑ i : Fin (M + 1), (c i : ℝ) * β ^ (i.1 + 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, eval_mul, eval_pow, eval_X]
    rw [hsum_eval] at h1
    exact h1.symm
  refine ⟨c, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, hf_rev, hpoly⟩
  · have := hc_symm_int i; rw [← hc_cast, ← hc_cast] at this; exact_mod_cast this
  · rw [show (c i : ℝ) = (cInt i : ℝ) by exact_mod_cast hc_cast i, hc_real]
  · have := hc_pos i; rw [← hc_cast] at this; exact_mod_cast this
  · rw [← hc_cast] at hc0_ge2; exact_mod_cast hc0_ge2

/-- **General-degree Lemma `\ref{Str2}`** (`SalemParryFRev.tex:339–366`) for any $M \ge 2$
(including odd $M$, i.e. even period $M + 1$, as needed in §4 and §5). -/
theorem lemma_str2_any_deg {M : ℕ} (hM : 2 ≤ M) {f : ℤ[X]}
    (hf_mon : f.Monic) (hf_deg : f.natDegree = M + 2) (hf0 : f.coeff 0 = 1)
    {u v β : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1)
    (hβu : 2 / u < β) (hβv : 1 / (1 - v) < β)
    {g : ℕ → ℝ} (hg0 : g 0 = 1) (hgM : g M = 1)
    (hg_cond : ∀ i, 1 ≤ i → i ≤ M - 1 →
      (u < g i ∧ g i < v) ∨
      (g i = 1 ∧ g 1 < g (i - 1) + g (i + 1)) ∨
      (g i = 1 ∧ g 1 = g (i - 1) + g (i + 1) ∧ u < g 1 - g (i + 1)))
    (hfac : f.map (algebraMap ℤ ℝ) =
      (X - C β) * (X - C β⁻¹) *
        (X ^ M + 1 + ∑ i ∈ Finset.Icc 1 (M - 1), C (g i) * X ^ i)) :
    f.reverse = f ∧
      IsEventuallyPeriodicWith (betaExpansionOneDigit β) 1 (M + 1) ∧
      (∃ p, p ∣ M + 1 ∧ 1 ≤ p ∧ IsMinimalPeriodic (betaExpansionOneDigit β) 1 p) ∧
      IsParryNumber β := by
  have hg_rng : ∀ i, 1 ≤ i → i ≤ M - 1 → (u < g i ∧ g i < v) ∨ g i = 1 := fun i hi1 hi2 ↦ by
    rcases hg_cond i hi1 hi2 with h1 | ⟨h2, _⟩ | ⟨h3, _⟩
    · exact Or.inl h1
    · exact Or.inr h2
    · exact Or.inr h3
  obtain ⟨c, hc_symm, hc_real, hc_pos, hc0, hf_rev, hpoly⟩ := extract_symmetric_coeffs hM
    hf_mon hf_deg hf0 hu huv hv hβu hg0 hgM hg_rng hfac
  have hβ2 : 2 < β := lt_trans ((lt_div_iff₀ hu).mpr (by linarith)) hβu
  have hβ1 : 1 < β := by linarith
  have hβ0 : 0 < β := by linarith
  have hg_bnds : ∀ k, k ≤ M → 0 < g k ∧ g k ≤ 1 := fun k hk ↦ by
    by_cases hk0 : k = 0
    · subst hk0; rw [hg0]; norm_num
    · by_cases hkM : k = M
      · subst hkM; rw [hgM]; norm_num
      · rcases hg_rng k (by omega) (by omega) with ⟨hlo, hhi⟩ | heq
        · exact ⟨hu.trans hlo, (hhi.trans hv).le⟩
        · rw [heq]; norm_num
  have htsum := str2_tsum_eq_one hM hβ1 hc_symm hc0 hpoly
  have hdom : ∀ i : Fin (M + 1), 1 ≤ i.1 → ∀ hi2 : i.1 ≤ M - 1,
      c i < c ⟨0, by omega⟩ ∨
        (c i = c ⟨0, by omega⟩ ∧ i.1 ≤ M - 2 ∧
          c ⟨i.1 + 1, by omega⟩ < c ⟨1, by omega⟩) := by
    intro i hi1 hi2
    have hci := hc_real i
    have hc0_eq := hc_real ⟨0, by omega⟩
    simp only [hg0, ↓reduceIte, zero_add, show (0 : ℕ) ≠ M by omega] at hc0_eq
    simp only [show i.1 ≠ 0 by omega, show i.1 ≠ M by omega, ↓reduceIte] at hci
    have hdiff1 : (c ⟨0, by omega⟩ : ℝ) - (c i : ℝ) =
        (β + β⁻¹) * (1 - g i.1) + g (i.1 - 1) + g (i.1 + 1) - g 1 := by
      have hlin : (β + β⁻¹) * (1 - g i.1) = (β + β⁻¹) * 1 - (β + β⁻¹) * g i.1 := by ring
      linarith
    have hg_prev_pos : 0 < g (i.1 - 1) := (hg_bnds (i.1 - 1) (by omega)).1
    have hg_next_pos : 0 < g (i.1 + 1) := (hg_bnds (i.1 + 1) (by omega)).1
    have hg1_le : g 1 ≤ 1 := (hg_bnds 1 (by omega)).2
    rcases hg_cond i.1 hi1 hi2 with ⟨_, hhi⟩ | ⟨hgi1, hgt1⟩ | ⟨hgi1, heq1, hgtu⟩
    · left
      suffices h : (c i : ℝ) < (c ⟨0, by omega⟩ : ℝ) by exact_mod_cast h
      have h1v : 1 < β * (1 - v) := (div_lt_iff₀ (sub_pos.mpr hv)).mp hβv
      have h1g : β * (1 - v) < β * (1 - g i.1) := mul_lt_mul_of_pos_left (by linarith) hβ0
      have hbinv : 0 < β⁻¹ * (1 - g i.1) := mul_pos (inv_pos.mpr hβ0) (by linarith)
      have hsp : (β + β⁻¹) * (1 - g i.1) = β * (1 - g i.1) + β⁻¹ * (1 - g i.1) := by ring
      linarith
    · left
      suffices h : (c i : ℝ) < (c ⟨0, by omega⟩ : ℝ) by exact_mod_cast h
      rw [hgi1] at hdiff1; linarith
    · right
      have heq_c : c i = c ⟨0, by omega⟩ := by
        suffices h : (c i : ℝ) = (c ⟨0, by omega⟩ : ℝ) by exact_mod_cast h
        rw [hgi1] at hdiff1; linarith
      have hle2 : i.1 ≤ M - 2 := by
        by_contra hnot
        have hi_succ : i.1 + 1 = M := by omega
        rw [hi_succ, hgM] at hgtu; linarith
      refine ⟨heq_c, hle2, ?_⟩
      suffices h : (c ⟨i.1 + 1, by omega⟩ : ℝ) < (c ⟨1, by omega⟩ : ℝ) by exact_mod_cast h
      have hc1 := hc_real ⟨1, by omega⟩
      have hci1 := hc_real ⟨i.1 + 1, by omega⟩
      simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, hg0,
        show (1 : ℕ) ≠ M by omega, show i.1 + 1 ≠ 0 by omega,
        show i.1 + 1 ≠ M by omega, Nat.add_sub_cancel] at hc1 hci1
      rw [hgi1] at hci1
      have hg2_le : g 2 ≤ 1 := (hg_bnds 2 (by omega)).2
      have hg_i2_pos : 0 < g (i.1 + 2) := (hg_bnds (i.1 + 2) (by omega)).1
      have h2lt : 2 < β * (g 1 - g (i.1 + 1)) := by
        have := (div_lt_iff₀ hu).mp hβu; nlinarith
      have hbinv : 0 < β⁻¹ * (g 1 - g (i.1 + 1)) := mul_pos (inv_pos.mpr hβ0) (hu.trans hgtu)
      have hdiff2 : (c ⟨1, by omega⟩ : ℝ) - (c ⟨i.1 + 1, by omega⟩ : ℝ) =
          (β + β⁻¹) * (g 1 - g (i.1 + 1)) - g 2 + g (i.1 + 2) := by
        have hlin2 : (β + β⁻¹) * (g 1 - g (i.1 + 1)) =
            (β + β⁻¹) * g 1 - (β + β⁻¹) * g (i.1 + 1) := by ring
        linarith
      nlinarith
  have hmax : ∃ B₀ : ℕ, ∀ k : ℕ, shiftedWordGen M c k ≤ B₀ := by
    refine ⟨Finset.univ.sup c, fun k ↦ ?_⟩
    cases k with
    | zero => exact Finset.le_sup (f := c) (Finset.mem_univ _)
    | succ r =>
      simp only [shiftedWordGen]; split_ifs
      · exact Finset.le_sup (f := c) (Finset.mem_univ _)
      · exact le_trans (Nat.sub_le _ _) (Finset.le_sup (f := c) (Finset.mem_univ _))
  have hnz : ∀ m : ℕ, ∃ k : ℕ, shiftedWordGen M c (m + k) ≠ 0 := by
    intro m; obtain ⟨q, hq⟩ := exists_nat_gt (m : ℝ)
    have hq_nat : m < q := Nat.cast_lt.mp hq
    have hq_le : q ≤ q * (M + 1) := Nat.le_mul_of_pos_right q (by omega)
    refine ⟨1 + q * (M + 1) - m, ?_⟩
    rw [show m + (1 + q * (M + 1) - m) = 1 + 0 + q * (M + 1) by omega,
      (shiftedWordGen_periodic c).add_mul 0 q, show 1 + 0 = 1 by omega]
    have hw1 : shiftedWordGen M c 1 = c ⟨1, by omega⟩ := by
      have h0m : 0 % (M + 1) = 0 := Nat.zero_mod _
      rw [shiftedWordGen, dite_eq_left_of_eq_true (eq_true (by omega))]; simp only [h0m]
    rw [hw1]
    have hc1_pos := hc_pos ⟨1, by omega⟩; omega
  have hword : betaExpansionOneDigit β = shiftedWordGen M c :=
    betaExpansionOneDigit_eq_of_selfLex hβ1 hmax hnz htsum (shiftedWordGen_selfLex hM hc0 hdom)
  have hper_w := shiftedWordGen_periodic c
  obtain ⟨p, hp_dvd, hp1, hmin_w⟩ :=
    isMinimalPeriodic_one_of_not_purely_periodic hper_w (shiftedWordGen_not_pure hc0)
  rw [← hword] at hper_w hmin_w
  exact ⟨hf_rev, hper_w, ⟨p, hp_dvd, hp1, hmin_w⟩, hβ1, 1, p, hmin_w⟩

/-- **Lemma `\ref{Str2}`** (`SalemParryFRev.tex:339-366`):
Let $0 < u < v < 1$ and $n \ge 1$. Suppose a monic polynomial $f(x) \in \mathbb{Z}[x]$ of degree
$2n + 2$ satisfies $f(0) = 1$, $\beta > \max\{2/u, 1/(1 - v)\}$, and
$f(x) = (x - \beta)(x - 1/\beta)(x^{2n} + 1 + \sum_{i=1}^{2n-1} g_i x^i)$ (with $g_0 = g_{2n} = 1$),
where for each $i \in \{1, \dots, 2n-1\}$ one of the following holds:
1. $u < g_i < v$,
2. $g_i = 1$ and $g_1 < g_{i-1} + g_{i+1}$, or
3. $g_i = 1$, $g_1 = g_{i-1} + g_{i+1}$, and $g_1 - g_{i+1} > u$.
Then $f(x)$ is self-reciprocal, $d_\beta(1)$ is eventually periodic with preperiod $1$ and period
$2n + 1$ (hence $(1, p)$-periodic for some divisor $p \mid 2n + 1$), and $\beta$ is a Parry
number. -/
theorem lemma_str2 {n : ℕ} (hn : 1 ≤ n) {f : ℤ[X]}
    (hf_mon : f.Monic) (hf_deg : f.natDegree = 2 * n + 2) (hf0 : f.coeff 0 = 1)
    {u v β : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1)
    (hβu : 2 / u < β) (hβv : 1 / (1 - v) < β)
    {g : ℕ → ℝ} (hg0 : g 0 = 1) (hg2n : g (2 * n) = 1)
    (hg_cond : ∀ i, 1 ≤ i → i ≤ 2 * n - 1 →
      (u < g i ∧ g i < v) ∨
      (g i = 1 ∧ g 1 < g (i - 1) + g (i + 1)) ∨
      (g i = 1 ∧ g 1 = g (i - 1) + g (i + 1) ∧ u < g 1 - g (i + 1)))
    (hfac : f.map (algebraMap ℤ ℝ) =
      (X - C β) * (X - C β⁻¹) *
        (X ^ (2 * n) + 1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), C (g i) * X ^ i)) :
    f.reverse = f ∧
      IsEventuallyPeriodicWith (betaExpansionOneDigit β) 1 (2 * n + 1) ∧
      (∃ p, p ∣ 2 * n + 1 ∧ 1 ≤ p ∧ IsMinimalPeriodic (betaExpansionOneDigit β) 1 p) ∧
      IsParryNumber β :=
  lemma_str2_any_deg (M := 2 * n) (by omega) hf_mon hf_deg hf0 hu huv hv hβu hβv hg0 hg2n
    hg_cond hfac

/-- **Lemma `\ref{Str1}`** (`SalemParryFRev.tex:237-251`):
Let $0 < u < v < 1$ and $n \ge 1$. If a monic polynomial $f(x) \in \mathbb{Z}[x]$ of degree
$2n + 2$ satisfies $f(0) = 1$, $\beta > \max\{2/u, 1/(1 - v)\}$, and
$f(x) = (x - \beta)(x - 1/\beta)(x^{2n} + 1 + \sum_{i=1}^{2n-1} g_i x^i)$ with $u < g_i < v$ for
all $i = 1, \dots, 2n - 1$, then $f(x)$ is self-reciprocal, $d_\beta(1)$ is minimal
$(1, 2n + 1)$-periodic, and $\beta$ is a Parry number. -/
theorem lemma_str1 {n : ℕ} (hn : 1 ≤ n) {f : ℤ[X]}
    (hf_mon : f.Monic) (hf_deg : f.natDegree = 2 * n + 2) (hf0 : f.coeff 0 = 1)
    {u v β : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1)
    (hβu : 2 / u < β) (hβv : 1 / (1 - v) < β)
    {g : ℕ → ℝ} (hg0 : g 0 = 1) (hg2n : g (2 * n) = 1)
    (hg_rng : ∀ i, 1 ≤ i → i ≤ 2 * n - 1 → u < g i ∧ g i < v)
    (hfac : f.map (algebraMap ℤ ℝ) =
      (X - C β) * (X - C β⁻¹) *
        (X ^ (2 * n) + 1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), C (g i) * X ^ i)) :
    f.reverse = f ∧
      IsEventuallyPeriodicWith (betaExpansionOneDigit β) 1 (2 * n + 1) ∧
      IsMinimalPeriodic (betaExpansionOneDigit β) 1 (2 * n + 1) ∧
      IsParryNumber β := by
  obtain ⟨c, hc_symm, hc_rec, hc_pos, hc0, hf_rev, hpoly⟩ :=
    extract_symmetric_coeffs (M := 2 * n) (by omega : 2 ≤ 2 * n) hf_mon hf_deg hf0
      hu huv hv hβu hg0 hg2n (fun i hi1 hi2 ↦ Or.inl (hg_rng i hi1 hi2)) hfac
  have hβ2 : 2 < β := lt_trans ((lt_div_iff₀ hu).mpr (by linarith)) hβu
  have hβ1 : 1 < β := by linarith
  have hβ0 : 0 < β := by linarith
  have hg_pos : ∀ k, k ≤ 2 * n → 0 < g k := fun k hk ↦ by
    by_cases hk0 : k = 0
    · subst hk0; rw [hg0]; exact zero_lt_one
    · by_cases hk2n : k = 2 * n
      · subst hk2n; rw [hg2n]; exact zero_lt_one
      · exact hu.trans (hg_rng k (by omega) (by omega)).1
  have hdom : ∀ i : Fin (2 * n + 1), (hi1 : 1 ≤ i.1) → (hi2 : i.1 ≤ 2 * n - 1) →
      c i < c ⟨0, by omega⟩ ∨
        (c i = c ⟨0, by omega⟩ ∧ i.1 ≤ 2 * n - 2 ∧
          c ⟨i.1 + 1, by omega⟩ < c ⟨1, by omega⟩) := by
    intro i hi1 hi2; left
    suffices h : (c i : ℝ) < (c ⟨0, by omega⟩ : ℝ) by exact_mod_cast h
    have hci := hc_rec i
    have hc0_eq := hc_rec ⟨0, by omega⟩
    simp only [hg0, ↓reduceIte, zero_add, show (0 : ℕ) ≠ 2 * n by omega] at hc0_eq
    simp only [show i.1 ≠ 0 by omega, show i.1 ≠ 2 * n by omega, ↓reduceIte] at hci
    have hg1_lt := (hg_rng 1 le_rfl (by omega)).2
    have hgi_lt := (hg_rng i.1 hi1 hi2).2
    have h1v : 1 < β * (1 - v) := (div_lt_iff₀ (sub_pos.mpr hv)).mp hβv
    have h1g : β * (1 - v) < β * (1 - g i.1) := mul_lt_mul_of_pos_left (by linarith) hβ0
    have hbinv : 0 < β⁻¹ * (1 - g i.1) := mul_pos (inv_pos.mpr hβ0) (by linarith)
    have hgp := hg_pos (i.1 - 1) (by omega)
    have hgn := hg_pos (i.1 + 1) (by omega)
    have hlin : (β + β⁻¹) * (1 - g i.1) = β * (1 - g i.1) + β⁻¹ * (1 - g i.1) := by ring
    nlinarith
  have hmax : ∃ M : ℕ, ∀ k : ℕ, shiftedAdditionWord n c k ≤ M := by
    refine ⟨Finset.univ.sup c, fun k ↦ ?_⟩
    cases k with
    | zero => exact Finset.le_sup (f := c) (Finset.mem_univ _)
    | succ r =>
      simp only [shiftedAdditionWord]; split_ifs
      · exact Finset.le_sup (f := c) (Finset.mem_univ _)
      · exact le_trans (Nat.sub_le _ _) (Finset.le_sup (f := c) (Finset.mem_univ _))
  have hnz : ∀ m : ℕ, ∃ k : ℕ, shiftedAdditionWord n c (m + k) ≠ 0 := by
    intro m; obtain ⟨q, hq⟩ := exists_nat_gt (m : ℝ)
    have hq_nat : m < q := Nat.cast_lt.mp hq
    have hq_le : q ≤ q * (2 * n + 1) := Nat.le_mul_of_pos_right q (by omega)
    refine ⟨1 + q * (2 * n + 1) - m, ?_⟩
    rw [show m + (1 + q * (2 * n + 1) - m) = 1 + 0 + q * (2 * n + 1) by omega,
      (isEventuallyPeriodicWith_shiftedAdditionWord n c).add_mul 0 q, show 1 + 0 = 1 by omega]
    have hw1 : shiftedAdditionWord n c 1 = c ⟨1, by omega⟩ := by
      have h0mod : 0 % (2 * n + 1) = 0 := Nat.zero_mod _
      rw [shiftedAdditionWord, dite_eq_left_of_eq_true (eq_true (by omega))]; simp only [h0mod]
    rw [hw1]
    have hc1_pos := hc_pos ⟨1, by omega⟩; omega
  have hword : betaExpansionOneDigit β = shiftedAdditionWord n c :=
    betaExpansionOneDigit_eq_of_selfLex hβ1 hmax hnz
      (tsum_shiftedAdditionWord_eq_one hβ1 hn hc_symm hc0 hpoly)
      (shiftedAdditionWord_selfLex hn hc0 hdom)
  have hper_w := isEventuallyPeriodicWith_shiftedAdditionWord n c
  obtain ⟨p, hp_dvd, hp1, hmin_p⟩ :=
    isMinimalPeriodic_one_of_not_purely_periodic hper_w (not_purelyPeriodic_shiftedAdditionWord hc0)
  have hp_eq : p = 2 * n + 1 := by
    by_contra hp_ne
    have hp_lt : p < 2 * n + 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hp_dvd) hp_ne
    have hw2n : shiftedAdditionWord n c (2 * n) = c ⟨0, by omega⟩ - 1 := by
      have hmod : (2 * n - 1) % (2 * n + 1) = 2 * n - 1 := Nat.mod_eq_of_lt (by omega)
      have hsub : shiftedAdditionWord n c ((2 * n - 1) + 1) = c ⟨0, by omega⟩ - 1 := by
        rw [shiftedAdditionWord, dite_eq_right_of_eq_false (eq_false (by rw [hmod]; omega))]
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ 2 * n)] using hsub
    by_cases hp_eq1 : p = 1
    · subst hp_eq1
      have hper1 := hmin_p.1.add_mul 0 (2 * n - 1)
      have hw1 : shiftedAdditionWord n c 1 = c ⟨1, by omega⟩ := by
        have h0mod : 0 % (2 * n + 1) = 0 := Nat.zero_mod _
        rw [shiftedAdditionWord, dite_eq_left_of_eq_true (eq_true (by rw [h0mod]; omega))]
        simp only [h0mod]
      rw [show 1 + 0 + (2 * n - 1) * 1 = 2 * n by omega, show 1 + 0 = 1 by omega,
        hw2n, hw1] at hper1
      have hdiff_eq : (c ⟨0, by omega⟩ : ℝ) - (c ⟨1, by omega⟩ : ℝ) = 1 := by
        have h1 : ((c ⟨1, by omega⟩ : ℤ) + 1 : ℝ) = ((c ⟨0, by omega⟩ : ℤ) : ℝ) := by
          exact_mod_cast (show (c ⟨1, by omega⟩ : ℤ) + 1 = c ⟨0, by omega⟩ by omega)
        push_cast at h1; linarith
      have hc0_eq := hc_rec ⟨0, by omega⟩
      have hc1_eq := hc_rec ⟨1, by omega⟩
      simp only [hg0, ↓reduceIte, zero_add, show (0 : ℕ) ≠ 2 * n by omega,
        Nat.one_ne_zero, Nat.sub_self, show (1 : ℕ) ≠ 2 * n by omega] at hc0_eq hc1_eq
      have hg1_lt := (hg_rng 1 le_rfl (by omega)).2
      have hg2_pos := hg_pos 2 (by omega)
      have h1v : 1 < β * (1 - v) := (div_lt_iff₀ (sub_pos.mpr hv)).mp hβv
      have h1g : β * (1 - v) < β * (1 - g 1) := mul_lt_mul_of_pos_left (by linarith) hβ0
      have hbinv : 0 < β⁻¹ * (1 - g 1) := mul_pos (inv_pos.mpr hβ0) (by linarith)
      have hdiff_gt : 1 < (c ⟨0, by omega⟩ : ℝ) - (c ⟨1, by omega⟩ : ℝ) := by
        have hlin : (β + β⁻¹) * (1 - g 1) = β * (1 - g 1) + β⁻¹ * (1 - g 1) := by ring
        linarith
      linarith
    · obtain ⟨q, hq⟩ := hp_dvd
      have hq3 : 3 ≤ q := by
        rcases eq_or_ne q 0 with rfl | hq0
        · simp at hq
        · rcases eq_or_ne q 1 with rfl | hq1
          · omega
          · rcases eq_or_ne q 2 with rfl | hq2
            · omega
            · omega
      have hp3 : 3 ≤ p := by
        rcases eq_or_ne p 2 with rfl | hp2
        · omega
        · omega
      have h3p : 3 * p ≤ 2 * n + 1 := by nlinarith
      have hn4 : 4 ≤ n := by omega
      let a := 2 * n - p
      have ha5 : 5 ≤ a := by dsimp only [a]; omega
      have ha_hi : a + 2 ≤ 2 * n - 1 := by dsimp only [a]; omega
      have hwa : shiftedAdditionWord n c a = c ⟨a, by omega⟩ := by
        have hmod : (a - 1) % (2 * n + 1) = a - 1 := Nat.mod_eq_of_lt (by omega)
        have hsub : shiftedAdditionWord n c ((a - 1) + 1) = c ⟨a, by omega⟩ := by
          rw [shiftedAdditionWord, dite_eq_left_of_eq_true (eq_true (by rw [hmod]; omega))]
          congr 1; ext; dsimp; omega
        simpa only [Nat.sub_add_cancel (by omega : 1 ≤ a)] using hsub
      have hwa1 : shiftedAdditionWord n c (a + 1) = c ⟨a + 1, by omega⟩ := by
        have hmod : a % (2 * n + 1) = a := Nat.mod_eq_of_lt (by omega)
        rw [shiftedAdditionWord, dite_eq_left_of_eq_true (eq_true (by rw [hmod]; omega))]
        congr 1; ext; dsimp; omega
      have hw2n1 : shiftedAdditionWord n c (2 * n + 1) = c ⟨0, by omega⟩ - 1 := by
        have hmod : (2 * n) % (2 * n + 1) = 2 * n := Nat.mod_eq_of_lt (by omega)
        rw [shiftedAdditionWord, dite_eq_right_of_eq_false (eq_false (by rw [hmod]; omega))]
      have hper_a := hmin_p.1.2 (a - 1)
      have hper_a1 := hmin_p.1.2 a
      rw [show 1 + (a - 1) + p = 2 * n by dsimp only [a]; omega,
        show 1 + (a - 1) = a by omega, hw2n, hwa] at hper_a
      rw [show 1 + a + p = 2 * n + 1 by dsimp only [a]; omega,
        show 1 + a = a + 1 by omega, hw2n1, hwa1] at hper_a1
      have hsum_eq : ((c ⟨0, by omega⟩ : ℝ) - (c ⟨a, by omega⟩ : ℝ)) +
          ((c ⟨0, by omega⟩ : ℝ) - (c ⟨a + 1, by omega⟩ : ℝ)) = 2 := by
        have h1 : ((c ⟨a, by omega⟩ : ℤ) + 1 : ℝ) = ((c ⟨0, by omega⟩ : ℤ) : ℝ) := by
          exact_mod_cast (show (c ⟨a, by omega⟩ : ℤ) + 1 = c ⟨0, by omega⟩ by omega)
        have h2 : ((c ⟨a + 1, by omega⟩ : ℤ) + 1 : ℝ) = ((c ⟨0, by omega⟩ : ℤ) : ℝ) := by
          exact_mod_cast (show (c ⟨a + 1, by omega⟩ : ℤ) + 1 = c ⟨0, by omega⟩ by omega)
        push_cast at h1 h2; linarith
      have hc0_eq := hc_rec ⟨0, by omega⟩
      have hca_eq := hc_rec ⟨a, by omega⟩
      have hca1_eq := hc_rec ⟨a + 1, by omega⟩
      simp only [hg0, ↓reduceIte, zero_add, show (0 : ℕ) ≠ 2 * n by omega,
        show a ≠ 0 by omega, show a ≠ 2 * n by omega,
        show a + 1 ≠ 0 by omega, show a + 1 ≠ 2 * n by omega, Nat.add_sub_cancel]
        at hc0_eq hca_eq hca1_eq
      have hsum_id : ((c ⟨0, by omega⟩ : ℝ) - (c ⟨a, by omega⟩ : ℝ)) +
          ((c ⟨0, by omega⟩ : ℝ) - (c ⟨a + 1, by omega⟩ : ℝ)) =
          (β + β⁻¹ - 1) * (1 - g a) + (β + β⁻¹ - 1) * (1 - g (a + 1)) +
            2 * (1 - g 1) + g (a - 1) + g (a + 2) := by
        linarith [hc0_eq, hca_eq, hca1_eq, show (β + β⁻¹ - 1) * (1 - g a) +
          (β + β⁻¹ - 1) * (1 - g (a + 1)) + 2 * (1 - g 1) + g (a - 1) + g (a + 2) =
          2 * ((β + β⁻¹) - g 1) - ((β + β⁻¹) * g a - g (a - 1) - g (a + 1)) -
            ((β + β⁻¹) * g (a + 1) - g a - g (a + 2)) by ring]
      have hbv1 : 1 < β * (1 - v) := (div_lt_iff₀ (sub_pos.mpr hv)).mp hβv
      have hbv2 : v < (β - 1) * (1 - v) := by linarith
      have hba : v < (β + β⁻¹ - 1) * (1 - g a) := by
        have hlt_ga := (hg_rng a (by omega) (by omega)).2
        have hpos_b : 0 < β - 1 := by linarith
        have hpos_inv : 0 < β⁻¹ := inv_pos.mpr hβ0
        nlinarith
      have hba1 : v < (β + β⁻¹ - 1) * (1 - g (a + 1)) := by
        have hlt_ga1 := (hg_rng (a + 1) (by omega) (by omega)).2
        have hpos_b : 0 < β - 1 := by linarith
        have hpos_inv : 0 < β⁻¹ := inv_pos.mpr hβ0
        nlinarith
      have hg1_lt := (hg_rng 1 le_rfl (by omega)).2
      have hgam1_gt := (hg_rng (a - 1) (by omega) (by omega)).1
      have hgap2_gt := (hg_rng (a + 2) (by omega) (by omega)).1
      linarith
  rw [hp_eq, ← hword] at hmin_p
  rw [← hword] at hper_w
  exact ⟨hf_rev, hper_w, hmin_p, hβ1, 1, 2 * n + 1, hmin_p⟩

/-- **Compiling erratum witness for Lemma `\ref{Str2}` (`SalemParryFRev.tex:339-366`)**:
The monic polynomial $f(X) = X^4 - 6 X^3 - 5 X^2 - 6 X + 1 = (X^2 - 7 X + 1)(X^2 + X + 1)$ ($n = 1$)
has dominant root $\beta = \frac{7 + 3\sqrt{5}}{2} > 6 > \max\{2/u, 1/(1 - v)\}$ for $u = 1/2$,
$v = 3/5$, and $\frac{f(X)}{(X - \beta)(X - \beta^{-1})} = X^2 + X + 1$ ($g_1 = 1 < 2 = g_0 + g_2$).
Every hypothesis of Lemma `\ref{Str2}` holds, yet $d_\beta(1) = 6(5)^\infty$ is $(1, 1)$-periodic
rather than minimal-period $(1, 3)$-periodic. -/
theorem lemma_str2_minimal_period_counterexample :
    let f : ℤ[X] := X ^ 4 - 6 * X ^ 3 - 5 * X ^ 2 - 6 * X + 1
    let β : ℝ := (7 + 3 * Real.sqrt 5) / 2
    let g : ℕ → ℝ := fun _ ↦ 1
    f.Monic ∧ f.natDegree = 2 * 1 + 2 ∧ f.coeff 0 = 1 ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 3 / 5 ∧ (3 / 5 : ℝ) < 1 ∧
      2 / (1 / 2 : ℝ) < β ∧ 1 / (1 - (3 / 5 : ℝ)) < β ∧
      (∀ i, 1 ≤ i → i ≤ 2 * 1 - 1 →
        ((1 / 2 : ℝ) < g i ∧ g i < 3 / 5) ∨
        (g i = 1 ∧ g 1 < g (i - 1) + g (i + 1)) ∨
        (g i = 1 ∧ g 1 = g (i - 1) + g (i + 1) ∧ (1 / 2 : ℝ) < g 1 - g (i + 1))) ∧
      f.map (algebraMap ℤ ℝ) =
        (X - C β) * (X - C β⁻¹) *
          (X ^ (2 * 1) + 1 + ∑ i ∈ Finset.Icc 1 (2 * 1 - 1), C (g i) * X ^ i) ∧
      IsMinimalPeriodic (betaExpansionOneDigit β) 1 1 ∧
      ¬ IsMinimalPeriodic (betaExpansionOneDigit β) 1 3 := by
  intro f β g
  have hs5_lo : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs5_hi : Real.sqrt 5 < (7 / 3 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hβ_gt : (6 : ℝ) < β := by dsimp [β]; linarith
  have hβ_lt : β < 7 := by dsimp [β]; linarith
  have hβ_pos : 0 < β := by linarith
  have hβ_quad : β ^ 2 - 7 * β + 1 = 0 := by
    dsimp [β]
    have : ((7 + 3 * Real.sqrt 5) / 2) ^ 2 - 7 * ((7 + 3 * Real.sqrt 5) / 2) + 1 =
        (9 * (Real.sqrt 5 ^ 2 - 5)) / 4 := by ring
    rw [this, hs5_sq]; ring
  have hβ_sum : β + β⁻¹ = 7 := by
    have hmul := congrArg (· * β⁻¹) hβ_quad
    simp only [zero_mul, add_mul, sub_mul, one_mul, sq, mul_assoc,
      mul_inv_cancel₀ hβ_pos.ne'] at hmul
    linarith
  have hf_mon : f.Monic := by dsimp [f]; monicity!
  have hf_deg : f.natDegree = 2 * 1 + 2 := by dsimp [f]; compute_degree!
  have hf0 : f.coeff 0 = 1 := by dsimp [f]; simp
  have hg_cond : ∀ i, 1 ≤ i → i ≤ 2 * 1 - 1 →
      ((1 / 2 : ℝ) < g i ∧ g i < 3 / 5) ∨
      (g i = 1 ∧ g 1 < g (i - 1) + g (i + 1)) ∨
      (g i = 1 ∧ g 1 = g (i - 1) + g (i + 1) ∧ (1 / 2 : ℝ) < g 1 - g (i + 1)) := by
    intro i _ _
    right; left
    simp [g]
  have hfac : f.map (algebraMap ℤ ℝ) =
      (X - C β) * (X - C β⁻¹) *
        (X ^ (2 * 1) + 1 + ∑ i ∈ Finset.Icc 1 (2 * 1 - 1), C (g i) * X ^ i) := by
    have hquad : (X - C β) * (X - C β⁻¹) = X ^ 2 - C 7 * X + 1 := by
      have h1 : (1 : ℝ[X]) = C (β * β⁻¹) := by rw [mul_inv_cancel₀ hβ_pos.ne', map_one]
      rw [h1, ← hβ_sum, map_add, map_mul]; ring
    rw [hquad]
    have hsum1 : (∑ i ∈ Finset.Icc 1 (2 * 1 - 1), C (g i) * X ^ i) = X := by
      have : 2 * 1 - 1 = 1 := rfl
      rw [this]; simp [g]
    rw [hsum1]
    dsimp [f]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one, Polynomial.C_ofNat]
    ring
  have hstr2 := lemma_str2 (n := 1) le_rfl hf_mon hf_deg hf0 (by norm_num) (by norm_num)
    (by norm_num) (by linarith) (by linarith) (by simp [g]) (by simp [g]) hg_cond hfac
  obtain ⟨_, h13, ⟨p, hp_dvd, hp1, hmin_p⟩, _⟩ := hstr2
  have hc0 : betaExpansionOneDigit β 0 = 6 := by
    rw [betaExpansionOneDigit_zero]
    have : Nat.ceil β = 7 := le_antisymm (Nat.ceil_le.mpr (by norm_num; linarith))
      (Nat.lt_ceil.mpr (by norm_num; linarith))
    omega
  have hc1 : betaExpansionOneDigit β 1 = 5 := by
    rw [betaExpansionOneDigit_def, Dynamics.upperBetaOrbit_succ, Dynamics.upperBetaOrbit_zero,
      Dynamics.upperBetaMap_apply, mul_one]
    have hceil0 : Nat.ceil β = 7 := le_antisymm (Nat.ceil_le.mpr (by norm_num; linarith))
      (Nat.lt_ceil.mpr (by norm_num; linarith))
    rw [hceil0]
    have horb1 : β - ((7 - 1 : ℕ) : ℝ) = β - 6 := by norm_num
    rw [horb1]
    have hprod : 5 < β * (β - 6) ∧ β * (β - 6) < 6 := by
      have heq : β * (β - 6) = β - 1 := by linarith [hβ_quad]
      rw [heq]; constructor <;> linarith
    have hceil1 : Nat.ceil (β * (β - 6)) = 6 := le_antisymm
      (Nat.ceil_le.mpr (by norm_num; linarith [hprod.2]))
      (Nat.lt_ceil.mpr (by norm_num; linarith [hprod.1]))
    rw [hceil1]
  have horb2 : Dynamics.upperBetaOrbit β 2 = β - 6 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, upperBetaOrbit_succ_eq_sub β 1, hc1,
      Dynamics.upperBetaOrbit_succ, Dynamics.upperBetaOrbit_zero, Dynamics.upperBetaMap_apply,
      mul_one]
    have hceil0 : Nat.ceil β = 7 := le_antisymm (Nat.ceil_le.mpr (by norm_num; linarith))
      (Nat.lt_ceil.mpr (by norm_num; linarith))
    rw [hceil0]
    have horb1 : β - ((7 - 1 : ℕ) : ℝ) = β - 6 := by norm_num
    rw [horb1]
    push_cast
    linarith [hβ_quad]
  have horb_const : ∀ k : ℕ, Dynamics.upperBetaOrbit β (k + 1) = β - 6 := by
    intro k
    induction k with
    | zero =>
      rw [zero_add, Dynamics.upperBetaOrbit_succ, Dynamics.upperBetaOrbit_zero,
        Dynamics.upperBetaMap_apply, mul_one]
      have hceil0 : Nat.ceil β = 7 := le_antisymm (Nat.ceil_le.mpr (by norm_num; linarith))
        (Nat.lt_ceil.mpr (by norm_num; linarith))
      rw [hceil0]; norm_num
    | succ k ih =>
      rw [Dynamics.upperBetaOrbit_succ, ih, Dynamics.upperBetaMap_apply]
      have hprod : 5 < β * (β - 6) ∧ β * (β - 6) < 6 := by
        have heq : β * (β - 6) = β - 1 := by linarith [hβ_quad]
        rw [heq]; constructor <;> linarith
      have hceil1 : Nat.ceil (β * (β - 6)) = 6 := le_antisymm
        (Nat.ceil_le.mpr (by norm_num; linarith [hprod.2]))
        (Nat.lt_ceil.mpr (by norm_num; linarith [hprod.1]))
      rw [hceil1]; norm_num; linarith [hβ_quad]
  have h11 : IsEventuallyPeriodicWith (betaExpansionOneDigit β) 1 1 := by
    refine ⟨le_rfl, fun k ↦ ?_⟩
    rw [betaExpansionOneDigit_def, betaExpansionOneDigit_def,
      show 1 + k + 1 = (k + 1) + 1 by omega, show 1 + k = k + 1 by omega,
      horb_const (k + 1), horb_const k]
  have hmin11 : IsMinimalPeriodic (betaExpansionOneDigit β) 1 1 := by
    refine ⟨h11, fun m' p' h' ↦ ?_, fun m' p' h' ↦ h'.1⟩
    by_contra hm0
    have hm_eq0 : m' = 0 := by omega
    subst hm_eq0
    have h01 := h'.of_le_preperiod h11 (Nat.zero_le 1)
    have heq := h01.2 0
    rw [zero_add, zero_add, hc0, hc1] at heq
    omega
  refine ⟨hf_mon, hf_deg, hf0, by norm_num, by norm_num, by norm_num, by linarith, by linarith,
    hg_cond, hfac, hmin11, fun h13_min ↦ ?_⟩
  have hle : 3 ≤ 1 := h13_min.2.2 1 1 h11
  omega

end ShiftedAdditionLemmas

end Papers.arxiv_2206_06675
