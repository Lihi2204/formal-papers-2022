module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Chern, Zhitai Li, Dennis Stanton,
   Ting Xue, Ae Ja Yee, "The Ariki--Koike algebras and Rogers--Ramanujan type partitions",
   arXiv:2209.07713, https://arxiv.org/abs/2209.07713, DOI:
   https://doi.org/10.1007/s10801-024-01340-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07713.HypergeometricLemmas
import PaperLib.Analysis.QCalculus.AnalyticBailey
import TauCeti.Data.Nat.Choose.Basic

/-!
# Decomposition, Symmetry, and Transformation Identities for $q$-Binomial Multisums

This module formalizes the $q$-binomial multisum operator $\mathfrak{S}_F$, its decomposition and
block-shift recurrences, the $a \leftrightarrow m - a$ symmetry theorem, and the even-length $2a$
multisum transformation from Section 5 of `arXiv:2209.07713` under standard Lean axioms.

## Main declarations

- `multisumS`, `multisumS_def`, `summable_norm_multisumS`, `multisumTail`, `multisumTail_def`,
  `exists_norm_multisumTail_le`, `multisumS_tail_split`: the auxiliary multisum operator
  $\mathfrak{S}_F(k_1, \dots, k_b)$, absolute convergence, and tail-splitting reduction.
- `qBinom_multisum_decomp`, `multisumS_decomp`: $q$-binomial multisum decomposition identities.
- `blockVec`, `blockVec_def`, `multisumS_const_step_one`, `multisumS_const_diff`,
  `multisumS_const_sum_eq`, `multisum_sum_shift_eq`: block-constant difference and sum shifts.
- `multisum_plus_one_symm`: $a \leftrightarrow m - a$ symmetry of single-shift multisums.
- `multisum_two_mul_transform`: middle $+1$ shift elimination in $2a$-fold $q$-binomial multisums.

## Source correspondence

- `main.tex` Section 5.1 (`lines 1295–1364`): `\label{th:sym-a}`,
  `\eqref{eq:sym-a}`, and `\eqref{eq:2a-general}`.
- `main.tex` Section 5.2 (`lines 1412–1499`):
  `\label{le:q-binomial-1-2}`, `\eqref{eq:q-binomial-1-2}`, and `\eqref{eq:pf-lem-q-binomial-1-2}`.
- `main.tex` Section 5.3 (`lines 1501–1725`): `\eqref{eq:S-sum-def}`,
  `\eqref{eq:S-1-2}`, and `\label{coro:b-1-important}`.
- `main.tex` Section 5.4 (`lines 1727–1825`): inductive proof of
  `\label{th:2a-general}` via `\eqref{eq:aux-ser-T}`, `\eqref{eq:LHS-Aux}`, `\eqref{eq:RHS-Aux}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_07713

open scoped BigOperators

/-! ### 1. Auxiliary multisum operator, absolute convergence, and tail-splitting -/

section Defs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Auxiliary $b$-fold $q$-binomial multisum $\mathfrak{S}_F(k_1, \dots, k_b)$ defined for $b \ge 1$
by $\sum_{N_1, \dots, N_b \ge 0} \frac{q^{\sum_{i=1}^b \binom{N_i + k_i}{2}} F(N_b)}{(q; q)_{N_1}}
\prod_{j=1}^{b-1} \begin{bmatrix} N_j \\ N_{j+1} \end{bmatrix}_q$. -/
noncomputable def multisumS {b : ℕ} (hb : 1 ≤ b) (q : 𝕜) (F : ℕ → 𝕜) (k : Fin b → ℕ) : 𝕜 :=
  ∑' N : Fin b → ℕ, q ^ (∑ i : Fin b, (N i + k i).choose 2) * F (N ⟨b - 1, by omega⟩) /
    TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
    ∏ j : Fin (b - 1), QAnalogue.qBinom q (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩)

/-- Definitional expansion of `multisumS`. -/
theorem multisumS_def {b : ℕ} (hb : 1 ≤ b) (q : 𝕜) (F : ℕ → 𝕜) (k : Fin b → ℕ) :
    multisumS hb q F k =
      ∑' N : Fin b → ℕ, q ^ (∑ i : Fin b, (N i + k i).choose 2) * F (N ⟨b - 1, by omega⟩) /
        TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
        ∏ j : Fin (b - 1), QAnalogue.qBinom q (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩) := by
  rfl

private lemma multisumS_congr {b₁ b₂ : ℕ} (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (h : b₁ = b₂)
    (q : 𝕜) (F : ℕ → 𝕜) {k₁ : Fin b₁ → ℕ} {k₂ : Fin b₂ → ℕ}
    (hk : ∀ idx (hidx : idx < b₁), k₁ ⟨idx, hidx⟩ = k₂ ⟨idx, by omega⟩) :
    multisumS hb₁ q F k₁ = multisumS hb₂ q F k₂ := by
  subst h; congr 1; ext i; exact hk i.1 i.2

/-- Tail series $F_{\mathrm{tail}}(n)$ summing over the final $d$ variables $M_0, \dots, M_{d-1}$
coupled to $n$ via $\begin{bmatrix} n \\ M_0 \end{bmatrix}_q$, equal to $F(n)$ when $d = 0$. -/
noncomputable def multisumTail (d : ℕ) (q : 𝕜) (F : ℕ → 𝕜) (k : Fin d → ℕ) (n : ℕ) : 𝕜 :=
  if hd : d = 0 then F n else ∑' M : Fin d → ℕ,
    q ^ (∑ j : Fin d, (M j + k j).choose 2) * F (M ⟨d - 1, by omega⟩) *
      QAnalogue.qBinom q n (M ⟨0, by omega⟩) *
      ∏ r : Fin (d - 1), QAnalogue.qBinom q (M ⟨r.1, by omega⟩) (M ⟨r.1 + 1, by omega⟩)

/-- Definitional expansion of `multisumTail`. -/
theorem multisumTail_def (d : ℕ) (q : 𝕜) (F : ℕ → 𝕜) (k : Fin d → ℕ) (n : ℕ) :
    multisumTail d q F k n = if hd : d = 0 then F n else ∑' M : Fin d → ℕ,
      q ^ (∑ j : Fin d, (M j + k j).choose 2) * F (M ⟨d - 1, by omega⟩) *
        QAnalogue.qBinom q n (M ⟨0, by omega⟩) *
        ∏ r : Fin (d - 1), QAnalogue.qBinom q (M ⟨r.1, by omega⟩) (M ⟨r.1 + 1, by omega⟩) := by
  rfl

private lemma chain_bound_of_prod_qBinom_ne_zero {b : ℕ} (hb : 1 ≤ b) (q : 𝕜)
    (δ : Fin (b - 1) → ℕ) {N : Fin b → ℕ} (hprod : (∏ j : Fin (b - 1),
      QAnalogue.qBinom q (N ⟨j.1, by omega⟩ + δ j) (N ⟨j.1 + 1, by omega⟩)) ≠ 0) :
    ∀ i : Fin b, N i ≤ N ⟨0, hb⟩ + ∑ j : Fin (b - 1), δ j := by
  have hstep : ∀ j : Fin (b - 1), N ⟨j.1 + 1, by omega⟩ ≤ N ⟨j.1, by omega⟩ + δ j := fun j ↦ by
    by_contra! hlt
    exact hprod (Finset.prod_eq_zero (Finset.mem_univ j) (QAnalogue.qBinom_eq_zero_of_lt q hlt))
  intro ⟨r, hr⟩; refine (?_ : N ⟨r, hr⟩ ≤ N ⟨0, hb⟩ +
      ∑ j ∈ Finset.univ.filter (fun j : Fin (b - 1) ↦ j.1 < r), δ j).trans
    (Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) _)
  induction r with
  | zero => simp [show (⟨0, hr⟩ : Fin b) = ⟨0, hb⟩ from rfl]
  | succ r ih =>
    have h1 := ih (by omega); have h2 := hstep ⟨r, by omega⟩
    rw [show Finset.univ.filter (fun j : Fin (b - 1) ↦ j.1 < r + 1) =
        insert (⟨r, by omega⟩ : Fin (b - 1)) (Finset.univ.filter fun j : Fin (b - 1) ↦ j.1 < r) by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega, Finset.sum_insert (by simp)]
    dsimp only at h2; omega

private lemma exists_pos_exp_bound {F : ℕ → 𝕜} (hF : ∃ C R : ℝ, ∀ n : ℕ, ‖F n‖ ≤ C * R ^ n) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ n : ℕ, ‖F n‖ ≤ C * R ^ n := by
  obtain ⟨C₀, R₀, hF₀⟩ := hF
  refine ⟨max |C₀| 1, max |R₀| 1, by positivity, le_max_right _ _, fun n ↦
    (hF₀ n).trans ((le_abs_self _).trans ((by rw [abs_mul, abs_pow] : _ = |C₀| * |R₀| ^ n).trans_le
      (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) n)
        (by positivity) (by positivity))))⟩

end Defs

/-- Block-constant parameter vector on `Fin (L + c)` whose first `L` entries equal `m + 1` on
`[lo, hi)` and `m` elsewhere on `[0, L)`, followed by the tail `uk : Fin c → ℕ`. -/
def blockVec (L m lo hi : ℕ) {c : ℕ} (uk : Fin c → ℕ) (idx : Fin (L + c)) : ℕ :=
  if h : idx.1 < L then if lo ≤ idx.1 ∧ idx.1 < hi then m + 1 else m else uk ⟨idx.1 - L, by omega⟩

/-- Definitional expansion of `blockVec`. -/
theorem blockVec_def (L m lo hi : ℕ) {c : ℕ} (uk : Fin c → ℕ) (idx : Fin (L + c)) :
    blockVec L m lo hi uk idx =
      if h : idx.1 < L then if lo ≤ idx.1 ∧ idx.1 < hi then m + 1 else m
      else uk ⟨idx.1 - L, by omega⟩ := by rfl

private lemma choose_two_succ_eq (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  have h : (n + 1).choose 2 = n.choose 1 + n.choose 2 := Nat.choose_succ_succ n 1
  rw [Nat.choose_one_right] at h; omega

private def finSumSplitEquiv {a b : ℕ} (hab : a ≤ b) : Fin a ⊕ Fin (b - a) ≃ Fin b where
  toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun j ↦ ⟨a + j.1, by omega⟩)
  invFun i := if h : i.1 < a then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - a, by omega⟩
  left_inv
    | .inl i => by simp [i.2]
    | .inr j => by simp [show ¬ (a + j.1 < a) by omega]
  right_inv i := by
    by_cases h : i.1 < a; exacts [by simp [h], by simp [h, show a + (i.1 - a) = i.1 by omega]]

private lemma sum_fin_split {M : Type*} [AddCommMonoid M] {a b : ℕ} (hab : a ≤ b) (f : Fin b → M) :
    (∑ i : Fin b, f i) =
      (∑ i : Fin a, f ⟨i.1, by omega⟩) + ∑ j : Fin (b - a), f ⟨a + j.1, by omega⟩ := by
  rw [← (finSumSplitEquiv hab).sum_comp, Fintype.sum_sum_type]; simp [finSumSplitEquiv]

private lemma prod_fin_split {M : Type*} [CommMonoid M] {a b : ℕ} (hab : a ≤ b) (f : Fin b → M) :
    (∏ i : Fin b, f i) =
      (∏ i : Fin a, f ⟨i.1, by omega⟩) * ∏ j : Fin (b - a), f ⟨a + j.1, by omega⟩ := by
  rw [← (finSumSplitEquiv hab).prod_comp, Fintype.prod_sum_type]; simp [finSumSplitEquiv]

private def splitFin {a b : ℕ} (hab : a ≤ b) : (Fin a → ℕ) × (Fin (b - a) → ℕ) ≃ (Fin b → ℕ) where
  toFun p i := if h : i.1 < a then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - a, by omega⟩
  invFun N := (fun i ↦ N ⟨i.1, by omega⟩, fun j ↦ N ⟨a + j.1, by omega⟩)
  left_inv p := Prod.ext (funext fun i ↦ by simp [i.2])
    (funext fun j ↦ by simp [show ¬ (a + j.1 < a) by omega])
  right_inv N := funext fun i ↦ by
    by_cases h : i.1 < a; exacts [by simp [h],
      by simp [h, show (⟨a + (i.1 - a), by omega⟩ : Fin b) = i from Fin.ext (by dsimp; omega)]]

private lemma splitFin_lt {a b : ℕ} (hab : a ≤ b) (N₁ : Fin a → ℕ) (N₂ : Fin (b - a) → ℕ)
    {i : Fin b} (hi : i.1 < a) : splitFin hab (N₁, N₂) i = N₁ ⟨i.1, hi⟩ := by simp [splitFin, hi]

private lemma splitFin_ge {a b : ℕ} (hab : a ≤ b) (N₁ : Fin a → ℕ) (N₂ : Fin (b - a) → ℕ)
    {i : Fin b} (hi : a ≤ i.1) : splitFin hab (N₁, N₂) i = N₂ ⟨i.1 - a, by omega⟩ := by
  simp [splitFin, show ¬ (i.1 < a) by omega]

private def shiftInterval {b : ℕ} (lo hi : ℕ) (M : Fin b → ℕ) (i : Fin b) : ℕ :=
  if lo ≤ i.1 ∧ i.1 < hi then M i + 1 else M i

private lemma shiftInterval_injective {b : ℕ} (lo hi : ℕ) :
    Function.Injective (shiftInterval (b := b) lo hi) := fun _ _ h ↦ funext fun i ↦ by
  have hi := congr_fun h i; dsimp only [shiftInterval] at hi; split_ifs at hi <;> omega

private lemma shiftInterval_range {b : ℕ} (lo hi : ℕ) {E : Type*} [AddCommMonoid E]
    {g : (Fin b → ℕ) → E}
    (hzero : ∀ N : Fin b → ℕ, (∃ i : Fin b, lo ≤ i.1 ∧ i.1 < hi ∧ N i = 0) → g N = 0) :
    ∀ N ∉ Set.range (shiftInterval (b := b) lo hi), g N = 0 := fun N hN ↦ hzero N <| by
  by_contra! hpos
  refine hN ⟨fun i ↦ if lo ≤ i.1 ∧ i.1 < hi then N i - 1 else N i, funext fun i ↦ ?_⟩
  dsimp only [shiftInterval]; split_ifs with hi; exacts [by have := hpos i hi.1 hi.2; omega, rfl]

private lemma summable_and_tsum_shiftInterval {b : ℕ} (lo hi : ℕ) {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] {h g : (Fin b → ℕ) → E} (hg : Summable g)
    (hzero : ∀ N : Fin b → ℕ, (∃ i : Fin b, lo ≤ i.1 ∧ i.1 < hi ∧ N i = 0) → h N = 0)
    (heq : ∀ M : Fin b → ℕ, h (shiftInterval lo hi M) = g M) :
    Summable h ∧ (∑' N : Fin b → ℕ, h N) = ∑' M : Fin b → ℕ, g M := by
  have hz := shiftInterval_range lo hi hzero
  exact ⟨((shiftInterval_injective lo hi).summable_iff hz).mp (hg.congr fun M ↦ (heq M).symm),
    ((shiftInterval_injective lo hi).tsum_eq fun N hN ↦
      by_contra fun hne ↦ hN (hz N hne)).symm.trans (tsum_congr heq)⟩

private lemma exists_lt_succ_of_lt (u : ℕ → ℕ) {lo top : ℕ} (hle : lo ≤ top)
    (hlt : u lo < u top) : ∃ s, lo ≤ s ∧ s < top ∧ u s < u (s + 1) := by
  induction top with
  | zero => obtain rfl : lo = 0 := (by omega); exact False.elim (Nat.lt_irrefl _ hlt)
  | succ top ih =>
    have hne : lo ≠ top + 1 := by rintro rfl; exact Nat.lt_irrefl _ hlt
    by_cases h : u top < u (top + 1)
    · exact ⟨top, by omega, Nat.lt_succ_self top, h⟩
    · obtain ⟨s, hs1, _, hs3⟩ := ih (by omega) (lt_of_lt_of_le hlt (Nat.le_of_not_lt h))
      exact ⟨s, hs1, by omega, hs3⟩

section AnalyticSummability

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

private lemma qPochhammer_self_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammer q q n ≠ 0 :=
  QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq) n

private lemma exists_norm_qBinom_le {q : 𝕜} (hq : ‖q‖ < 1) :
    ∃ B ≥ (1 : ℝ), (∀ n : ℕ, ‖(TauCeti.qPochhammer q q n)⁻¹‖ ≤ B) ∧
      ∀ u v : ℕ, ‖QAnalogue.qBinom q u v‖ ≤ B := by
  have hqq := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  let B₀ : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  have hB₀_inv : ∀ n : ℕ, ‖(TauCeti.qPochhammer q q n)⁻¹‖ ≤ B₀ :=
    fun n ↦ QCalculus.norm_inv_qPochhammer_le hq hqq n
  refine ⟨max 1 (max B₀ (Real.exp (‖q‖ / (1 - ‖q‖)) * B₀ ^ 2)), le_max_left _ _,
    fun n ↦ (hB₀_inv n).trans ((le_max_left _ _).trans (le_max_right _ _)), fun u v ↦ ?_⟩
  by_cases huv : v ≤ u
  · rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq huv, div_eq_mul_inv, mul_inv,
      norm_mul, norm_mul]
    refine (?_ : _ ≤ Real.exp (‖q‖ / (1 - ‖q‖)) * B₀ ^ 2).trans
      ((le_max_right _ _).trans (le_max_right _ _))
    rw [sq]; exact mul_le_mul (QCalculus.norm_qPochhammer_le_exp q hq u)
      (mul_le_mul (hB₀_inv v) (hB₀_inv (u - v)) (norm_nonneg _) ((norm_nonneg _).trans (hB₀_inv 0)))
      (by positivity) (Real.exp_nonneg _)
  · rw [QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_of_not_ge huv), norm_zero]
    exact zero_le_one.trans (le_max_left _ _)

private lemma summable_pow_mul_norm_pow_choose_two {q : 𝕜} (hq : ‖q‖ < 1) (R : ℝ) (hR : 0 ≤ R) :
    Summable fun m : ℕ ↦ R ^ m * ‖q‖ ^ m.choose 2 := by
  obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm 𝕜
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt R hx
  set z : 𝕜 := x ^ K
  have hz : R ≤ ‖z‖ := by rw [norm_pow]; exact hK.le
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    ((QCalculus.summable_norm_euler_qPochhammerInf hq z).mul_left (Real.exp (‖q‖ / (1 - ‖q‖))))
  have hne : ‖TauCeti.qPochhammer q q m‖ ≠ 0 := norm_ne_zero_iff.mpr (qPochhammer_self_ne_zero hq m)
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc R ^ m * ‖q‖ ^ m.choose 2
      ≤ ‖z‖ ^ m * ‖q‖ ^ m.choose 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR hz m) (pow_nonneg (norm_nonneg q) _)
    _ = ‖TauCeti.qPochhammer q q m‖ * (‖q‖ ^ m.choose 2 * ‖z‖ ^ m / ‖TauCeti.qPochhammer q q m‖) :=
        by field_simp [hne]
    _ ≤ Real.exp (‖q‖ / (1 - ‖q‖)) * (‖q‖ ^ m.choose 2 * ‖z‖ ^ m / ‖TauCeti.qPochhammer q q m‖) :=
        mul_le_mul_of_nonneg_right (QCalculus.norm_qPochhammer_le_exp q hq m) (by positivity)

private def chainEmbed {b : ℕ} (D : ℕ)
    (s : Σ m : ℕ, Fin (b - 1) → Fin (m + D + 1)) (i : Fin b) : ℕ :=
  if hi : i.1 = 0 then s.1 else (s.2 ⟨i.1 - 1, by omega⟩).1

private lemma chainEmbed_injective {b : ℕ} (hb : 1 ≤ b) (D : ℕ) :
    Function.Injective (chainEmbed (b := b) D) := by
  rintro ⟨m₁, r₁⟩ ⟨m₂, r₂⟩ h
  obtain rfl : m₁ = m₂ := by simpa [chainEmbed] using congr_fun h ⟨0, hb⟩
  exact Sigma.ext rfl (heq_of_eq (funext fun j ↦ Fin.ext
    (by simpa [chainEmbed, Nat.add_sub_cancel] using congr_fun h ⟨j.1 + 1, by omega⟩)))

private lemma summable_norm_of_chain_bound {b : ℕ} (hb : 1 ≤ b) (D : ℕ) {q : 𝕜} (hq : ‖q‖ < 1)
    {g : (Fin b → ℕ) → 𝕜}
    (hsupp : ∀ N : Fin b → ℕ, (∃ i : Fin b, N ⟨0, hb⟩ + D < N i) → g N = 0) {C R : ℝ} (hC : 0 ≤ C)
    (hR : 1 ≤ R) (hbound : ∀ N : Fin b → ℕ, (∀ i : Fin b, N i ≤ N ⟨0, hb⟩ + D) →
      ‖g N‖ ≤ C * R ^ (N ⟨0, hb⟩) * ‖q‖ ^ (N ⟨0, hb⟩).choose 2) :
    Summable fun N : Fin b → ℕ ↦ ‖g N‖ := by
  have hrange : ∀ N ∉ Set.range (chainEmbed (b := b) D), ‖g N‖ = 0 := fun N hN ↦ by
    rw [norm_eq_zero]; apply hsupp N; by_contra! hle
    refine hN ⟨⟨N ⟨0, hb⟩, fun j ↦ ⟨N ⟨j.1 + 1, by omega⟩, Nat.lt_succ_of_le (hle _)⟩⟩, ?_⟩
    ext i; by_cases hi : i.1 = 0
    · simp [chainEmbed, show i = ⟨0, hb⟩ from Fin.ext hi]
    · have hi' : (⟨i.1 - 1 + 1, by omega⟩ : Fin b) = i := Fin.ext (by dsimp; omega)
      simp [chainEmbed, hi, hi']
  rw [← (chainEmbed_injective hb D).summable_iff hrange]
  refine (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_pow_mul_norm_pow_choose_two hq (R * (2 : ℝ) ^ (b - 1)) (by positivity)).mul_left
      (C * ((D + 1 : ℝ) ^ (b - 1))))
  rw [tsum_fintype]
  have hterm : ∀ r : Fin (b - 1) → Fin (m + D + 1),
      ‖g (chainEmbed D ⟨m, r⟩)‖ ≤ C * R ^ m * ‖q‖ ^ m.choose 2 := fun r ↦ by
    have h0 : chainEmbed D ⟨m, r⟩ ⟨0, hb⟩ = m := by simp [chainEmbed]
    refine (hbound _ fun i ↦ ?_).trans_eq (by rw [h0])
    rw [h0]; by_cases hi : i.1 = 0; exacts [by simp [chainEmbed, hi],
      by simp only [chainEmbed, hi, ↓reduceDIte]; exact Nat.le_of_lt_succ (r ⟨i.1 - 1, by omega⟩).2]
  have hcard : ((m + D + 1 : ℕ) : ℝ) ≤ (D + 1 : ℝ) * (2 : ℝ) ^ m := by
    exact_mod_cast (by nlinarith : m + D + 1 ≤ (D + 1) * (m + 1)).trans
      (Nat.mul_le_mul_left (D + 1) Nat.lt_two_pow_self)
  calc (∑ r : Fin (b - 1) → Fin (m + D + 1), ‖g (chainEmbed D ⟨m, r⟩)‖)
      ≤ ((m + D + 1 : ℕ) : ℝ) ^ (b - 1) * (C * R ^ m * ‖q‖ ^ m.choose 2) :=
        (Finset.sum_le_sum fun r _ ↦ hterm r).trans_eq (by simp [Fintype.card_pi, Fintype.card_fin])
    _ ≤ ((D + 1 : ℝ) * (2 : ℝ) ^ m) ^ (b - 1) * (C * R ^ m * ‖q‖ ^ m.choose 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcard (b - 1)) (by positivity)
    _ = C * (D + 1 : ℝ) ^ (b - 1) * ((R * (2 : ℝ) ^ (b - 1)) ^ m * ‖q‖ ^ m.choose 2) := by
        rw [mul_pow, ← pow_mul, mul_comm m (b - 1), pow_mul, mul_pow]; ring

private lemma summable_norm_multisum_gen {b : ℕ} (hb : 1 ≤ b) {q : 𝕜} (hq : ‖q‖ < 1)
    {F : ℕ → 𝕜} (hF : ∃ C R : ℝ, ∀ n : ℕ, ‖F n‖ ≤ C * R ^ n) (δ : Fin (b - 1) → ℕ)
    {E : (Fin b → ℕ) → ℕ} (hE : ∀ N : Fin b → ℕ, (N ⟨0, hb⟩).choose 2 ≤ E N) :
    Summable fun N : Fin b → ℕ ↦ ‖q ^ (E N) * F (N ⟨b - 1, by omega⟩) /
      TauCeti.qPochhammer q q (N ⟨0, hb⟩) * ∏ j : Fin (b - 1),
        QAnalogue.qBinom q (N ⟨j.1, by omega⟩ + δ j) (N ⟨j.1 + 1, by omega⟩)‖ := by
  obtain ⟨C₁, R₁, hC₁, hR₁, hF₁⟩ := exists_pos_exp_bound hF
  obtain ⟨B, hB1, hB_inv, hB_bin⟩ := exists_norm_qBinom_le hq
  let D : ℕ := ∑ j : Fin (b - 1), δ j
  refine summable_norm_of_chain_bound hb D hq
    (fun N hN ↦ ?_) (show 0 ≤ C₁ * R₁ ^ D * B ^ b by positivity) hR₁ (fun N hN ↦ ?_)
  · by_cases hprod : (∏ j : Fin (b - 1),
        QAnalogue.qBinom q (N ⟨j.1, by omega⟩ + δ j) (N ⟨j.1 + 1, by omega⟩)) = 0
    · rw [hprod, mul_zero]
    · obtain ⟨i, hi⟩ := hN
      exact False.elim ((chain_bound_of_prod_qBinom_ne_zero hb q δ hprod i).not_gt hi)
  · have hFlast : ‖F (N ⟨b - 1, by omega⟩)‖ ≤ C₁ * R₁ ^ D * R₁ ^ (N ⟨0, hb⟩) :=
      (hF₁ _).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR₁ (hN ⟨b - 1, by omega⟩))
        hC₁).trans_eq (by rw [pow_add]; ring))
    have hqpow : ‖q ^ (E N)‖ ≤ ‖q‖ ^ (N ⟨0, hb⟩).choose 2 := by
      rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (hE N)
    have hprod_le : ‖∏ j : Fin (b - 1),
        QAnalogue.qBinom q (N ⟨j.1, by omega⟩ + δ j) (N ⟨j.1 + 1, by omega⟩)‖ ≤ B ^ (b - 1) := by
      rw [norm_prod]
      exact (by gcongr; exact hB_bin _ _ : _ ≤ ∏ _ : Fin (b - 1), B).trans_eq (by simp)
    have hBb : B ^ b = B * B ^ (b - 1) := by
      obtain _ | b := b; exacts [by omega, by simp [pow_succ']]
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul]
    exact (by gcongr; exact hB_inv _ : _ ≤ ‖q‖ ^ (N ⟨0, hb⟩).choose 2 *
      (C₁ * R₁ ^ D * R₁ ^ N ⟨0, hb⟩) * B * B ^ (b - 1)).trans_eq (by rw [hBb]; ring)

/-- Norm-summability of the `multisumS` summand when $\lVert q \rVert < 1$ and $F$ satisfies an
exponential growth bound. -/
theorem summable_norm_multisumS {b : ℕ} (hb : 1 ≤ b) {q : 𝕜} (hq : ‖q‖ < 1)
    {F : ℕ → 𝕜} (hF : ∃ C R : ℝ, ∀ n : ℕ, ‖F n‖ ≤ C * R ^ n) (k : Fin b → ℕ) :
    Summable fun N : Fin b → ℕ ↦ ‖q ^ (∑ i : Fin b, (N i + k i).choose 2) *
      F (N ⟨b - 1, by omega⟩) / TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
      ∏ j : Fin (b - 1), QAnalogue.qBinom q (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩)‖ := by
  simpa using summable_norm_multisum_gen hb hq hF (fun _ ↦ 0) fun N ↦
    (Nat.choose_mono 2 (Nat.le_add_right _ _)).trans
      (Finset.single_le_sum (f := fun i : Fin b ↦ (N i + k i).choose 2)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hb⟩ : Fin b)))

/-- Exponential growth preservation for `multisumTail` when $\lVert q \rVert < 1$. -/
theorem exists_norm_multisumTail_le (d : ℕ) {q : 𝕜} (hq : ‖q‖ < 1)
    {F : ℕ → 𝕜} (hF : ∃ C R : ℝ, ∀ n : ℕ, ‖F n‖ ≤ C * R ^ n) (k : Fin d → ℕ) :
    ∃ C₁ R₁ : ℝ, ∀ n : ℕ, ‖multisumTail d q F k n‖ ≤ C₁ * R₁ ^ n := by
  by_cases hd : d = 0
  · subst hd; obtain ⟨C, R, hCR⟩ := hF
    exact ⟨C, R, fun n ↦ by simpa [multisumTail_def] using hCR n⟩
  · obtain ⟨C₁, R₁, hC₁, hR₁, hF₁⟩ := exists_pos_exp_bound hF
    obtain ⟨B, hB1, _, hB_bin⟩ := exists_norm_qBinom_le hq
    refine ⟨C₁ * B ^ d, R₁ * (2 : ℝ) ^ d, fun n ↦ ?_⟩
    rw [multisumTail_def]; simp only [hd, ↓reduceDIte]
    let S : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d ↦ Finset.range (n + 1)
    rw [tsum_eq_sum (s := S) fun M hM ↦ by
      simp only [S, Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hM
      obtain ⟨j, hj⟩ := hM
      by_cases h0 : n < M ⟨0, by omega⟩
      · rw [QAnalogue.qBinom_eq_zero_of_lt q h0, mul_zero, zero_mul]
      · by_cases hprod : (∏ r : Fin (d - 1),
            QAnalogue.qBinom q (M ⟨r.1, by omega⟩) (M ⟨r.1 + 1, by omega⟩)) = 0
        · rw [hprod, mul_zero]
        · have hle := chain_bound_of_prod_qBinom_ne_zero (by omega : 1 ≤ d) q (fun _ ↦ 0)
            (by simpa using hprod) j
          simp only [Finset.sum_const_zero, add_zero] at hle; omega]
    have hterm : ∀ M ∈ S, ‖q ^ (∑ j : Fin d, (M j + k j).choose 2) * F (M ⟨d - 1, by omega⟩) *
        QAnalogue.qBinom q n (M ⟨0, by omega⟩) *
        ∏ r : Fin (d - 1), QAnalogue.qBinom q (M ⟨r.1, by omega⟩) (M ⟨r.1 + 1, by omega⟩)‖ ≤
        C₁ * B ^ d * R₁ ^ n := fun M hM ↦ by
      have hMn : ∀ j : Fin d, M j ≤ n := fun j ↦
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hM j))
      have hq1 : ‖q ^ (∑ j : Fin d, (M j + k j).choose 2)‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
      have hFM : ‖F (M ⟨d - 1, by omega⟩)‖ ≤ C₁ * R₁ ^ n :=
        (hF₁ _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR₁ (hMn _)) hC₁)
      have hbr : ‖∏ r : Fin (d - 1),
          QAnalogue.qBinom q (M ⟨r.1, by omega⟩) (M ⟨r.1 + 1, by omega⟩)‖ ≤ B ^ (d - 1) := by
        rw [norm_prod]
        exact (by gcongr; exact hB_bin _ _ : _ ≤ ∏ _ : Fin (d - 1), B).trans_eq (by simp)
      have hBd : B ^ d = B * B ^ (d - 1) := by
        obtain _ | d := d; exacts [by omega, by simp [pow_succ']]
      rw [norm_mul, norm_mul, norm_mul]
      exact (by gcongr; exact hB_bin _ _ : _ ≤ 1 * (C₁ * R₁ ^ n) * B * B ^ (d - 1)).trans_eq
        (by rw [hBd]; ring)
    have hcard : (S.card : ℝ) ≤ ((2 : ℝ) ^ d) ^ n := by
      rw [show S.card = (n + 1) ^ d by simp [S], ← pow_mul, mul_comm d n, pow_mul]
      exact_mod_cast Nat.pow_le_pow_left Nat.lt_two_pow_self d
    calc ‖∑ M ∈ S, _‖ ≤ (S.card : ℝ) * (C₁ * B ^ d * R₁ ^ n) :=
          (norm_sum_le S _).trans ((Finset.sum_le_sum hterm).trans_eq (by simp))
      _ ≤ ((2 : ℝ) ^ d) ^ n * (C₁ * B ^ d * R₁ ^ n) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C₁ * B ^ d * (R₁ * (2 : ℝ) ^ d) ^ n := by rw [mul_pow]; ring

private lemma splitFin_prod_qBinom {R : Type*} [CommRing R] {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (q : R) (δ : Fin (b - 1) → ℕ) (hδ : ∀ j : Fin (b - 1), a - 1 ≤ j.1 → δ j = 0)
    (N₁ : Fin a → ℕ) (N₂ : Fin (b - a) → ℕ) :
    (∏ j : Fin (b - 1), QAnalogue.qBinom q (splitFin hab.le (N₁, N₂) ⟨j.1, by omega⟩ + δ j)
        (splitFin hab.le (N₁, N₂) ⟨j.1 + 1, by omega⟩)) =
      (∏ j : Fin (a - 1),
        QAnalogue.qBinom q (N₁ ⟨j.1, by omega⟩ + δ ⟨j.1, by omega⟩) (N₁ ⟨j.1 + 1, by omega⟩)) *
      QAnalogue.qBinom q (N₁ ⟨a - 1, by omega⟩) (N₂ ⟨0, by omega⟩) *
      ∏ r : Fin (b - a - 1), QAnalogue.qBinom q (N₂ ⟨r.1, by omega⟩) (N₂ ⟨r.1 + 1, by omega⟩) := by
  rw [prod_fin_split (show a ≤ b - 1 by omega), prod_fin_split (show a - 1 ≤ a by omega)]
  congr 1
  · congr 1
    · exact Finset.prod_congr rfl fun j _ ↦ by
        rw [splitFin_lt hab.le N₁ N₂ (by dsimp; omega), splitFin_lt hab.le N₁ N₂ (by dsimp; omega)]
    · rw [Finset.prod_eq_single (⟨0, by omega⟩ : Fin (a - (a - 1)))]
      · rw [splitFin_lt hab.le N₁ N₂ (by dsimp; omega), splitFin_ge hab.le N₁ N₂ (by dsimp; omega),
          hδ _ (by dsimp; omega), add_zero]
        exact congrArg₂ (QAnalogue.qBinom q) rfl (congrArg N₂ (Fin.ext (by dsimp; omega)))
      · intro j _ hj; exact False.elim (hj (Fin.ext (by dsimp; omega)))
      · simp
  · rw [← (finCongr (by omega : b - 1 - a = b - a - 1)).prod_comp]
    refine Finset.prod_congr rfl fun j _ ↦ ?_; dsimp only [finCongr_apply, Fin.val_cast]
    rw [splitFin_ge hab.le N₁ N₂ (by dsimp; omega), splitFin_ge hab.le N₁ N₂ (by dsimp; omega),
      hδ _ (by dsimp; omega), add_zero]
    congr 1 <;> exact congrArg N₂ (Fin.ext (by dsimp; omega))

/-- Tail-splitting reduction for `multisumS`: for $1 \le a \le b$, $\mathfrak{S}_F(k_1, \dots, k_b)$
factors as $\mathfrak{S}_{F_{\mathrm{tail}}}(k_1, \dots, k_a)$ where $F_{\mathrm{tail}}$ sums over
the last $b - a$ variables. -/
theorem multisumS_tail_split {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) {q : 𝕜} (hq : ‖q‖ < 1)
    {F : ℕ → 𝕜} (hF : ∃ C R : ℝ, ∀ n : ℕ, ‖F n‖ ≤ C * R ^ n) (k : Fin b → ℕ) :
    multisumS (by omega : 1 ≤ b) q F k =
      multisumS ha q (multisumTail (b - a) q F (fun j ↦ k ⟨a + j.1, by omega⟩))
        (fun i ↦ k ⟨i.1, by omega⟩) := by
  by_cases hba : b - a = 0
  · obtain rfl : a = b := (by omega)
    rw [multisumS_def, multisumS_def]
    simp [multisumTail_def]
  · rw [multisumS_def, ← (splitFin hab).tsum_eq]
    have hnorm := (splitFin hab).summable_iff.mpr
      ((summable_norm_multisumS (by omega : 1 ≤ b) hq hF k).congr fun _ ↦ rfl)
    rw [Summable.tsum_prod' hnorm.of_norm (fun N₁ ↦ (hnorm.prod_factor N₁).of_norm), multisumS_def]
    refine tsum_congr fun N₁ ↦ ?_
    rw [multisumTail_def]; simp only [hba, ↓reduceDIte]
    rw [show ∀ T : 𝕜, q ^ (∑ i : Fin a, (N₁ i + k ⟨i.1, by omega⟩).choose 2) * T /
          TauCeti.qPochhammer q q (N₁ ⟨0, ha⟩) *
          (∏ j : Fin (a - 1), QAnalogue.qBinom q (N₁ ⟨j.1, by omega⟩) (N₁ ⟨j.1 + 1, by omega⟩)) =
        (q ^ (∑ i : Fin a, (N₁ i + k ⟨i.1, by omega⟩).choose 2) /
          TauCeti.qPochhammer q q (N₁ ⟨0, ha⟩) *
          ∏ j : Fin (a - 1), QAnalogue.qBinom q (N₁ ⟨j.1, by omega⟩) (N₁ ⟨j.1 + 1, by omega⟩)) * T
      from fun _ ↦ by ring, ← tsum_mul_left]
    refine tsum_congr fun N₂ ↦ ?_
    have hexp : (∑ i : Fin b, (splitFin hab (N₁, N₂) i + k i).choose 2) =
        (∑ i : Fin a, (N₁ i + k ⟨i.1, by omega⟩).choose 2) +
          ∑ j : Fin (b - a), (N₂ j + k ⟨a + j.1, by omega⟩).choose 2 := by
      rw [sum_fin_split hab]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by rw [splitFin_lt hab N₁ N₂ i.2])
        (Finset.sum_congr rfl fun j _ ↦ by rw [splitFin_ge hab N₁ N₂ (by dsimp; omega)]; simp)
    have hprod := splitFin_prod_qBinom ha (show a < b by omega) q (fun _ ↦ 0) (fun _ _ ↦ rfl) N₁ N₂
    simp only [add_zero] at hprod
    have hlast : splitFin hab (N₁, N₂) ⟨b - 1, by omega⟩ = N₂ ⟨b - a - 1, by omega⟩ :=
      (splitFin_ge hab N₁ N₂ (by dsimp; omega)).trans (congrArg N₂ (Fin.ext (by dsimp; omega)))
    rw [hexp, pow_add, splitFin_lt hab N₁ N₂ (show (⟨0, by omega⟩ : Fin b).1 < a by dsimp; omega),
      hlast, hprod]; ring

/-! ### 2. Decomposition formula for $q$-binomial multisums -/

private lemma qBinom_succ_pascal {R : Type*} [CommRing R] (q : R) (u v : ℕ) :
    QAnalogue.qBinom q (u + 1) v =
      QAnalogue.qBinom q u v + q ^ (u + 1 - v) * qBinomInt q (u : ℤ) ((v : ℤ) - 1) := by
  by_cases hvu : v ≤ u + 1
  · have h1 := qBinomInt_pascal_first q (show 1 ≤ ((u + 1 : ℕ) : ℤ) by omega) (v : ℤ)
    rwa [show ((u + 1 : ℕ) : ℤ) - 1 = (u : ℤ) by omega,
      show (((u + 1 : ℕ) : ℤ) - (v : ℤ)).toNat = u + 1 - v by omega,
      qBinomInt_natCast, qBinomInt_natCast] at h1
  · rw [QAnalogue.qBinom_eq_zero_of_lt q (by omega), QAnalogue.qBinom_eq_zero_of_lt q (by omega),
      qBinomInt_of_lt q (by omega)]; simp

private lemma qBinom_pow_decomp {R : Type*} [CommRing R] (q : R) (u v : ℕ) :
    q ^ v * QAnalogue.qBinom q u v = q ^ u * QAnalogue.qBinom q u v +
      q ^ v * ((1 - q ^ u) * qBinomInt q ((u : ℤ) - 1) (v : ℤ)) := by
  cases u with
  | zero => cases v <;> simp
  | succ u =>
    by_cases hvu : v ≤ u + 1
    · have h1 := qBinom_succ_pascal q u v
      have h2 := one_sub_pow_mul_qBinom q (u + 1) v
      rw [show ((u + 1 : ℕ) : ℤ) - 1 = (u : ℤ) by omega] at h2 ⊢; rw [qBinomInt_natCast]
      have hq : q ^ v * q ^ (u + 1 - v) = q ^ (u + 1) := by rw [← pow_add, Nat.add_sub_of_le hvu]
      linear_combination q ^ v * (1 - q ^ (u + 1)) * h1 - q ^ (u + 1) * h2 +
        (1 - q ^ (u + 1)) * qBinomInt q (u : ℤ) ((v : ℤ) - 1) * hq
    · rw [QAnalogue.qBinom_eq_zero_of_lt q (by omega), qBinomInt_of_lt q (by omega)]; simp

private lemma one_sub_pow_mul_prod_qBinom_succ {R : Type*} [CommRing R] (q : R) (r : ℕ)
    (v : ℕ → ℕ) :
    (1 - q ^ (v r + 1)) * (∏ s ∈ Finset.range r, QAnalogue.qBinom q (v s + 1) (v (s + 1) + 1)) =
      (1 - q ^ (v 0 + 1)) * ∏ s ∈ Finset.range r, QAnalogue.qBinom q (v s) (v (s + 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hstep := one_sub_pow_mul_qBinom_pred q (Nat.le_add_left 1 (v r))
      (Nat.le_add_left 1 (v (r + 1)))
    simp only [Nat.add_sub_cancel] at hstep
    linear_combination (∏ s ∈ Finset.range r, QAnalogue.qBinom q (v s + 1) (v (s + 1) + 1)) *
      hstep + QAnalogue.qBinom q (v r) (v (r + 1)) * ih

private lemma one_sub_pow_succ_div_qPochhammer_succ {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) :
    (1 - q ^ (n + 1)) / TauCeti.qPochhammer q q (n + 1) = 1 / TauCeti.qPochhammer q q n := by
  have h1 : TauCeti.qPochhammer q q (n + 1) = TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) := by
    rw [TauCeti.qPochhammer_succ, ← pow_succ']
  have hne := qPochhammer_self_ne_zero hq (n + 1); rw [h1] at hne ⊢
  field_simp [left_ne_zero_of_mul hne, right_ne_zero_of_mul hne]

/-- Decomposition identity for an $a$-fold $q$-binomial multisum ($a \ge 2$) when
$\lVert q \rVert < 1$ and $F$ satisfies an exponential growth bound. -/
theorem qBinom_multisum_decomp {a : ℕ} (ha : 2 ≤ a) {q : 𝕜} (hq : ‖q‖ < 1)
    {F : ℕ → 𝕜} (hF : ∃ C R : ℝ, ∀ n : ℕ, ‖F n‖ ≤ C * R ^ n) (k : Fin (a - 1) → ℕ) :
    (∑' N : Fin a → ℕ,
        q ^ ((∑ i : Fin (a - 2), (N ⟨i.1, by omega⟩ + k ⟨i.1, by omega⟩).choose 2) +
            (N ⟨a - 2, by omega⟩ + k ⟨a - 2, by omega⟩).choose 2 +
            (N ⟨a - 1, by omega⟩ + k ⟨a - 2, by omega⟩ + 1).choose 2) *
          F (N ⟨a - 1, by omega⟩) / TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
          ∏ j : Fin (a - 1), QAnalogue.qBinom q (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩)) =
      (∑' N : Fin a → ℕ,
        q ^ ((∑ i : Fin (a - 2), (N ⟨i.1, by omega⟩ + k ⟨i.1, by omega⟩).choose 2) +
            (N ⟨a - 2, by omega⟩ + k ⟨a - 2, by omega⟩ + 1).choose 2 +
            (N ⟨a - 1, by omega⟩ + k ⟨a - 2, by omega⟩).choose 2) *
          F (N ⟨a - 1, by omega⟩) / TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
          ∏ j : Fin (a - 1), QAnalogue.qBinom q (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩)) +
      (∑' N : Fin a → ℕ,
        q ^ ((∑ i : Fin (a - 2), (N ⟨i.1, by omega⟩ + k ⟨i.1, by omega⟩ + 1).choose 2) +
            (N ⟨a - 2, by omega⟩ + k ⟨a - 2, by omega⟩ + 1).choose 2 +
            (N ⟨a - 1, by omega⟩ + k ⟨a - 2, by omega⟩ + 1).choose 2) *
          F (N ⟨a - 1, by omega⟩) / TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
          ∏ j : Fin (a - 1), QAnalogue.qBinom q (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩)) := by
  let E (d₀ d₁ d₂ : ℕ) (N : Fin a → ℕ) : ℕ :=
    (∑ i : Fin (a - 2), (N ⟨i.1, by omega⟩ + k ⟨i.1, by omega⟩ + d₀).choose 2) +
      (N ⟨a - 2, by omega⟩ + k ⟨a - 2, by omega⟩ + d₁).choose 2 +
      (N ⟨a - 1, by omega⟩ + k ⟨a - 2, by omega⟩ + d₂).choose 2
  let EL := E 0 0 1; let ER1 := E 0 1 0; let ER2 := E 1 1 1
  let qb (M : Fin a → ℕ) (j : Fin (a - 2)) : 𝕜 :=
    QAnalogue.qBinom q (M ⟨j.1, by omega⟩) (M ⟨j.1 + 1, by omega⟩)
  let term (Ex : (Fin a → ℕ) → ℕ) (N : Fin a → ℕ) : 𝕜 := q ^ Ex N * F (N ⟨a - 1, by omega⟩) /
    TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
    ∏ j : Fin (a - 1), QAnalogue.qBinom q (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩)
  let h (N : Fin a → ℕ) : 𝕜 := q ^ EL N * F (N ⟨a - 1, by omega⟩) /
    TauCeti.qPochhammer q q (N ⟨0, by omega⟩) * (∏ j : Fin (a - 2), qb N j) *
    ((1 - q ^ (N ⟨a - 2, by omega⟩)) *
      qBinomInt q ((N ⟨a - 2, by omega⟩ : ℤ) - 1) (N ⟨a - 1, by omega⟩ : ℤ))
  have hprod_last (M : Fin a → ℕ) : (∏ j : Fin (a - 1),
        QAnalogue.qBinom q (M ⟨j.1, by omega⟩) (M ⟨j.1 + 1, by omega⟩)) =
      (∏ j : Fin (a - 2), qb M j) *
        QAnalogue.qBinom q (M ⟨a - 2, by omega⟩) (M ⟨a - 1, by omega⟩) := by
    rw [prod_fin_split (show a - 2 ≤ a - 1 by omega)]; congr 1
    exact Finset.prod_eq_single (⟨0, by omega⟩ : Fin (a - 1 - (a - 2)))
      (fun j _ hj ↦ False.elim (hj (Fin.ext (by dsimp; omega)))) (by simp) |>.trans
      (congrArg₂ (QAnalogue.qBinom q) rfl (congrArg M (Fin.ext (by dsimp; omega))))
  have hshift_eq : ∀ M : Fin a → ℕ, h (shiftInterval 0 (a - 1) M) = term ER2 M := fun M ↦ by
    set N := shiftInterval 0 (a - 1) M
    have hexp : EL N = ER2 M := by
      dsimp only [EL, ER2, E, N, shiftInterval]
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun i _ ↦ by simp [show i.1 < a - 1 by omega, Nat.add_right_comm])
        (by simp [show a - 2 < a - 1 by omega, Nat.add_right_comm])) (by simp)
    have hprod_pre : (∏ j : Fin (a - 2), qb N j) * (1 - q ^ (M ⟨a - 2, by omega⟩ + 1)) =
        (1 - q ^ (M ⟨0, by omega⟩ + 1)) * ∏ j : Fin (a - 2), qb M j := by
      let v : ℕ → ℕ := fun s ↦ if hs : s < a then M ⟨s, hs⟩ else 0
      have hv1 : (∏ j : Fin (a - 2), qb N j) =
          ∏ s ∈ Finset.range (a - 2), QAnalogue.qBinom q (v s + 1) (v (s + 1) + 1) := by
        rw [← Fin.prod_univ_eq_prod_range]; exact Finset.prod_congr rfl fun j _ ↦ by
          simp [qb, N, shiftInterval, v, show j.1 < a - 1 by omega, show j.1 + 1 < a - 1 by omega,
            show j.1 < a by omega, show j.1 + 1 < a by omega]
      have hv2 : (∏ s ∈ Finset.range (a - 2), QAnalogue.qBinom q (v s) (v (s + 1))) =
          ∏ j : Fin (a - 2), qb M j := by
        rw [← Fin.prod_univ_eq_prod_range]; exact Finset.prod_congr rfl fun j _ ↦ by
          simp [qb, v, show j.1 < a by omega, show j.1 + 1 < a by omega]
      rw [hv1, mul_comm, show M ⟨a - 2, by omega⟩ = v (a - 2) by simp [v, show a - 2 < a by omega],
        one_sub_pow_mul_prod_qBinom_succ, hv2,
        show v 0 = M ⟨0, by omega⟩ by simp [v, show 0 < a by omega]]
    dsimp only [h, term]; rw [hexp,
      show N ⟨0, by omega⟩ = M ⟨0, by omega⟩ + 1 by
        simp [N, shiftInterval, show 0 < a - 1 by omega],
      show N ⟨a - 2, by omega⟩ = M ⟨a - 2, by omega⟩ + 1 by
        simp [N, shiftInterval, show a - 2 < a - 1 by omega],
      show N ⟨a - 1, by omega⟩ = M ⟨a - 1, by omega⟩ by simp [N, shiftInterval],
      show (((M ⟨a - 2, by omega⟩ + 1 : ℕ) : ℤ) - 1) = (M ⟨a - 2, by omega⟩ : ℤ) by omega,
      qBinomInt_natCast, hprod_last M,
      show q ^ ER2 M * F (M ⟨a - 1, by omega⟩) / TauCeti.qPochhammer q q (M ⟨0, by omega⟩ + 1) *
            (∏ j : Fin (a - 2), qb N j) * ((1 - q ^ (M ⟨a - 2, by omega⟩ + 1)) *
              QAnalogue.qBinom q (M ⟨a - 2, by omega⟩) (M ⟨a - 1, by omega⟩)) =
          q ^ ER2 M * F (M ⟨a - 1, by omega⟩) * (((∏ j : Fin (a - 2), qb N j) *
            (1 - q ^ (M ⟨a - 2, by omega⟩ + 1))) / TauCeti.qPochhammer q q (M ⟨0, by omega⟩ + 1)) *
            QAnalogue.qBinom q (M ⟨a - 2, by omega⟩) (M ⟨a - 1, by omega⟩) by ring,
      hprod_pre, mul_div_right_comm, one_sub_pow_succ_div_qPochhammer_succ hq]; ring
  have hE0 : ∀ (N : Fin a → ℕ) (d : ℕ), (N ⟨0, by omega⟩).choose 2 ≤
      (∑ i : Fin (a - 2), (N ⟨i.1, by omega⟩ + k ⟨i.1, by omega⟩ + d).choose 2) +
        (N ⟨a - 2, by omega⟩ + k ⟨a - 2, by omega⟩ + 1).choose 2 := fun N d ↦ by
    by_cases ha2 : a = 2
    · subst ha2
      exact (Nat.choose_mono 2 (by omega : N ⟨0, by omega⟩ ≤
        N ⟨0, by omega⟩ + k ⟨0, by omega⟩ + 1)).trans (Nat.le_add_left _ _)
    · exact ((Nat.choose_mono 2 (by omega : N ⟨0, by omega⟩ ≤
        N ⟨0, by omega⟩ + k ⟨0, by omega⟩ + d)).trans (Finset.single_le_sum
          (f := fun i : Fin (a - 2) ↦ (N ⟨i.1, by omega⟩ + k ⟨i.1, by omega⟩ + d).choose 2)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin (a - 2))))).trans
        (Nat.le_add_right _ _)
  have hg1_sum : Summable (term ER1) :=
    (summable_norm_multisum_gen (by omega : 1 ≤ a) hq hF (fun _ ↦ 0) fun N ↦
      Nat.le_trans (by simpa only [Nat.add_zero] using hE0 N 0) (Nat.le_add_right _ _)).of_norm
  have hg2_sum : Summable (term ER2) :=
    (summable_norm_multisum_gen (by omega : 1 ≤ a) hq hF (fun _ ↦ 0) fun N ↦
      (hE0 N 1).trans (Nat.le_add_right _ _)).of_norm
  obtain ⟨hh_sum, hh_tsum⟩ := summable_and_tsum_shiftInterval 0 (a - 1) hg2_sum
    (fun N ⟨i, _, _, hi0⟩ ↦ by
      by_cases htop : N ⟨a - 2, by omega⟩ = 0
      · dsimp only [h]; rw [htop, pow_zero, sub_self, zero_mul, mul_zero]
      · obtain ⟨s, _, _, hslt⟩ := exists_lt_succ_of_lt
          (fun r ↦ if hr : r < a then N ⟨r, hr⟩ else 0)
          (show i.1 ≤ a - 2 by omega) (by simp [i.2, hi0, show a - 2 < a by omega]; omega)
        have hbin : qb N ⟨s, by omega⟩ = 0 := QAnalogue.qBinom_eq_zero_of_lt q
          (by simpa [show s < a by omega, show s + 1 < a by omega] using hslt)
        dsimp only [h]; rw [Finset.prod_eq_zero (Finset.mem_univ ⟨s, by omega⟩) hbin]; ring)
    hshift_eq
  change (∑' N, term EL N) = (∑' N, term ER1 N) + ∑' M, term ER2 M
  rw [← hh_tsum, ← hg1_sum.tsum_add hh_sum]; refine tsum_congr fun N ↦ ?_
  let Bexp : ℕ := (∑ i : Fin (a - 2), (N ⟨i.1, by omega⟩ + k ⟨i.1, by omega⟩).choose 2) +
    (N ⟨a - 2, by omega⟩ + k ⟨a - 2, by omega⟩).choose 2 +
    (N ⟨a - 1, by omega⟩ + k ⟨a - 2, by omega⟩).choose 2 + k ⟨a - 2, by omega⟩
  dsimp only [term, h]; rw [show EL N = Bexp + N ⟨a - 1, by omega⟩ by
      dsimp only [EL, E, Bexp]; simp only [Nat.add_zero]; rw [choose_two_succ_eq]; omega,
    show ER1 N = Bexp + N ⟨a - 2, by omega⟩ by
      dsimp only [ER1, E, Bexp]; simp only [Nat.add_zero]; rw [choose_two_succ_eq]; omega,
    pow_add q Bexp, pow_add q Bexp, hprod_last N]
  linear_combination (q ^ Bexp * F (N ⟨a - 1, by omega⟩) /
    TauCeti.qPochhammer q q (N ⟨0, by omega⟩) * ∏ j : Fin (a - 2), qb N j) *
    qBinom_pow_decomp q (N ⟨a - 2, by omega⟩) (N ⟨a - 1, by omega⟩)

/-- Decomposition identity for $\mathfrak{S}_F$ when $2 \le a \le b$, $\lVert q \rVert < 1$, and
$F$ satisfies an exponential growth bound. -/
theorem multisumS_decomp {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) {q : 𝕜} (hq : ‖q‖ < 1)
    {F : ℕ → 𝕜} (hF : ∃ C R : ℝ, ∀ n : ℕ, ‖F n‖ ≤ C * R ^ n) (k : Fin b → ℕ) :
    multisumS (by omega) q F
        (fun r ↦ if r.1 = a - 1 then k ⟨a - 2, by omega⟩ + 1 else k r) =
      multisumS (by omega) q F
        (fun r ↦ if r.1 = a - 2 then k ⟨a - 2, by omega⟩ + 1
          else if r.1 = a - 1 then k ⟨a - 2, by omega⟩ else k r) +
      multisumS (by omega) q F
        (fun r ↦ if r.1 < a - 1 then k r + 1
          else if r.1 = a - 1 then k ⟨a - 2, by omega⟩ + 1 else k r) := by
  let kTail : Fin (b - a) → ℕ := fun j ↦ k ⟨a + j.1, by omega⟩
  have hF_tail := exists_norm_multisumTail_le (b - a) hq hF kTail
  rw [multisumS_tail_split (by omega : 1 ≤ a) hab hq hF,
    multisumS_tail_split (by omega : 1 ≤ a) hab hq hF,
    multisumS_tail_split (by omega : 1 ≤ a) hab hq hF,
    show (fun j : Fin (b - a) ↦ if (⟨a + j.1, by omega⟩ : Fin b).1 = a - 1
      then k ⟨a - 2, by omega⟩ + 1 else k ⟨a + j.1, by omega⟩) = kTail from
      funext fun j ↦ by simp [kTail, show a + j.1 ≠ a - 1 by omega],
    show (fun j : Fin (b - a) ↦ if (⟨a + j.1, by omega⟩ : Fin b).1 = a - 2
      then k ⟨a - 2, by omega⟩ + 1 else if (⟨a + j.1, by omega⟩ : Fin b).1 = a - 1
      then k ⟨a - 2, by omega⟩ else k ⟨a + j.1, by omega⟩) = kTail from
      funext fun j ↦ by simp [kTail, show a + j.1 ≠ a - 2 by omega, show a + j.1 ≠ a - 1 by omega],
    show (fun j : Fin (b - a) ↦ if (⟨a + j.1, by omega⟩ : Fin b).1 < a - 1
      then k ⟨a + j.1, by omega⟩ + 1 else if (⟨a + j.1, by omega⟩ : Fin b).1 = a - 1
      then k ⟨a - 2, by omega⟩ + 1 else k ⟨a + j.1, by omega⟩) = kTail from
      funext fun j ↦ by
        simp [kTail, show ¬ (a + j.1 < a - 1) by omega, show a + j.1 ≠ a - 1 by omega],
    multisumS_def, multisumS_def, multisumS_def]
  have split_exp : ∀ (N : Fin a → ℕ) (f : Fin a → ℕ), (∑ i : Fin a, (N i + f i).choose 2) =
      (∑ i : Fin (a - 2), (N ⟨i.1, by omega⟩ + f ⟨i.1, by omega⟩).choose 2) +
        (N ⟨a - 2, by omega⟩ + f ⟨a - 2, by omega⟩).choose 2 +
        (N ⟨a - 1, by omega⟩ + f ⟨a - 1, by omega⟩).choose 2 := fun N f ↦ by
    rw [sum_fin_split (show a - 1 ≤ a by omega), sum_fin_split (show a - 2 ≤ a - 1 by omega)]
    have h1 : ∀ {m : ℕ} (hm : m = 1) (g : Fin m → ℕ), (∑ j : Fin m, g j) = g ⟨0, by omega⟩ := by
      rintro m rfl g; exact Fin.sum_univ_one g
    rw [h1 (m := a - 1 - (a - 2)) (by omega), h1 (m := a - (a - 1)) (by omega)]; rfl
  refine Eq.trans ?_
    ((qBinom_multisum_decomp ha hq hF_tail (fun i ↦ k ⟨i.1, by omega⟩)).trans ?_)
  · refine tsum_congr fun N ↦ congrArg (fun E ↦ q ^ E * _ / _ * _) (by
      rw [split_exp]; exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun i _ ↦ by simp [show i.1 ≠ a - 1 by omega])
        (by simp [show a - 2 ≠ a - 1 by omega])) (by simp [add_assoc]))
  · refine congrArg₂ (· + ·)
      (tsum_congr fun N ↦ congrArg (fun E ↦ q ^ E * _ / _ * _) (by
        rw [split_exp]; exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun i _ ↦ by
            simp [show i.1 ≠ a - 2 by omega, show i.1 ≠ a - 1 by omega])
          (by simp [add_assoc])) (by simp [show a - 1 ≠ a - 2 by omega])))
      (tsum_congr fun N ↦ congrArg (fun E ↦ q ^ E * _ / _ * _) (by
        rw [split_exp]; exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun i _ ↦ by simp [show i.1 < a - 1 by omega, add_assoc])
          (by simp [show a - 2 < a - 1 by omega, add_assoc])) (by simp [add_assoc])))

/-! ### 3. Block-constant shift recurrences for $\mathfrak{S}_F$ -/

omit [CompleteSpace 𝕜] in
private lemma multisumS_blockVec_eq {L₁ L₂ c : ℕ} (hL : L₁ = L₂) {hb₁ : 1 ≤ L₁ + c}
    {hb₂ : 1 ≤ L₂ + c} (q : 𝕜) (F : ℕ → 𝕜) {m₁ lo₁ hi₁ m₂ lo₂ hi₂ : ℕ} (uk : Fin c → ℕ)
    (hcond : ∀ x < L₁, (if lo₁ ≤ x ∧ x < hi₁ then m₁ + 1 else m₁) =
      if lo₂ ≤ x ∧ x < hi₂ then m₂ + 1 else m₂) :
    multisumS hb₁ q F (blockVec L₁ m₁ lo₁ hi₁ uk) =
      multisumS hb₂ q F (blockVec L₂ m₂ lo₂ hi₂ uk) := by
  subst hL; refine multisumS_congr hb₁ hb₂ rfl q F fun idx _ ↦ ?_
  dsimp only [blockVec]; by_cases h : idx < L₁
  · simp only [h, ↓reduceDIte]; exact hcond idx h
  · simp only [h, ↓reduceDIte]

omit [CompleteSpace 𝕜] in
private lemma multisumS_blockVec_tail {L₁ L d c : ℕ} (hL : L₁ = L + d) {hb₁ : 1 ≤ L₁ + c}
    {hb₂ : 1 ≤ L + (d + c)} (q : 𝕜) (F : ℕ → 𝕜) {m lo₁ hi₁ lo₂ hi₂ : ℕ} (hhi : hi₁ ≤ L)
    (uk : Fin c → ℕ) (hcond : ∀ x < L, (lo₁ ≤ x ∧ x < hi₁) ↔ (lo₂ ≤ x ∧ x < hi₂)) :
    multisumS hb₁ q F (blockVec L₁ m lo₁ hi₁ uk) =
      multisumS hb₂ q F (blockVec L m lo₂ hi₂ (blockVec d m 0 0 uk)) := by
  refine multisumS_congr hb₁ hb₂ (by omega) q F fun idx _ ↦ ?_
  dsimp only [blockVec]; by_cases h1 : idx < L
  · simp only [h1, show idx < L₁ by omega, ↓reduceDIte, hcond idx h1]
  · by_cases h2 : idx < L₁
    · simp only [h1, h2, show idx - L < d by omega, show ¬ (lo₁ ≤ idx ∧ idx < hi₁) by omega,
        show ¬ (0 ≤ idx - L ∧ idx - L < 0) by omega, ↓reduceDIte, ↓reduceIte]
    · simp only [h1, h2, show ¬ (idx - L < d) by omega, ↓reduceDIte]
      exact congrArg uk (Fin.ext (by dsimp; omega))

/-- Single-step block-constant difference identity for $\mathfrak{S}_F$ ($a \ge 1$). -/
theorem multisumS_const_step_one {a c : ℕ} (ha : 1 ≤ a) (m : ℕ) {q : 𝕜} (hq : ‖q‖ < 1)
    {F : ℕ → 𝕜} (hF : ∃ C R : ℝ, ∀ n : ℕ, ‖F n‖ ≤ C * R ^ n) (uk : Fin c → ℕ) :
    multisumS (by omega) q F (blockVec (a + 1) m a (a + 1) uk) -
        multisumS (by omega) q F (blockVec (a + 1) m (a - 1) a uk) =
      multisumS (by omega) q F (blockVec (a + 1) m 0 (a + 1) uk) := by
  have hdec := multisumS_decomp (a := a + 1) (b := a + 1 + c) (by omega) (by omega) hq hF
    (blockVec (a + 1) m a (a + 1) uk)
  refine sub_eq_of_eq_add' ((multisumS_congr (by omega) (by omega) rfl q F fun idx _ ↦ ?_).trans
    (hdec.trans (congrArg₂ (· + ·)
      (multisumS_congr (by omega) (by omega) rfl q F fun idx _ ↦ ?_)
      (multisumS_congr (by omega) (by omega) rfl q F fun idx _ ↦ ?_)))) <;>
    (dsimp [blockVec]; split_ifs <;> omega)

private lemma multisumS_telescope_block {p d c : ℕ} (hd : 1 ≤ d) (m : ℕ) {q : 𝕜} (hq : ‖q‖ < 1)
    {F : ℕ → 𝕜} (hF : ∃ C R : ℝ, ∀ n : ℕ, ‖F n‖ ≤ C * R ^ n) (uk : Fin c → ℕ) :
    multisumS (by omega) q F (blockVec (p + d + 1) m (p + 1) (p + d + 1) uk) -
        multisumS (by omega) q F (blockVec (p + d + 1) m p (p + d) uk) =
      multisumS (by omega) q F (blockVec (p + d + 1) (m + 1) 0 0 uk) +
        ∑ r ∈ Finset.range (d - 1),
          multisumS (by omega) q F (blockVec (p + d + 1) (m + 1) p (p + r + 1) uk) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  let u : ℕ → Fin (p + (d' + 1) + 1 + c) → ℕ := fun t idx ↦
    if h : idx.1 < p + (d' + 1) + 1 then if idx.1 < p ∨ idx.1 = p + t then m else m + 1
    else uk ⟨idx.1 - (p + (d' + 1) + 1), by omega⟩
  have hstep : ∀ t < d' + 1, multisumS (by omega) q F (u t) - multisumS (by omega) q F (u (t + 1)) =
      multisumS (by omega) q F (blockVec (p + (d' + 1) + 1) (m + 1) p (p + t) uk) := fun t ht ↦ by
    have hdec := multisumS_decomp (a := p + t + 2) (b := p + (d' + 1) + 1 + c) (by omega)
      (by omega) hq hF (u t)
    refine sub_eq_of_eq_add' ((multisumS_congr (by omega) (by omega) rfl q F fun _ _ ↦ ?_).trans
      (hdec.trans (congrArg₂ (· + ·)
        (multisumS_congr (by omega) (by omega) rfl q F fun _ _ ↦ ?_)
        (multisumS_congr (by omega) (by omega) rfl q F fun _ _ ↦ ?_)))) <;>
      (dsimp [u, blockVec]; split_ifs <;> omega)
  rw [show multisumS (by omega) q F
        (blockVec (p + (d' + 1) + 1) m (p + 1) (p + (d' + 1) + 1) uk) =
      multisumS (by omega) q F (u 0) from multisumS_congr (by omega) (by omega) rfl q F
        fun _ _ ↦ by dsimp [blockVec, u]; split_ifs <;> omega,
    show multisumS (by omega) q F (blockVec (p + (d' + 1) + 1) m p (p + (d' + 1)) uk) =
      multisumS (by omega) q F (u (d' + 1)) from multisumS_congr (by omega) (by omega) rfl q F
        fun _ _ ↦ by dsimp [blockVec, u]; split_ifs <;> omega,
    ← Finset.sum_range_sub' (fun t ↦ multisumS (by omega) q F (u t)) (d' + 1),
    Finset.sum_congr rfl fun t ht ↦ hstep t (Finset.mem_range.mp ht),
    Finset.sum_range_succ' _ d', Nat.add_sub_cancel, add_comm]
  exact congrArg₂ (· + ·) (multisumS_blockVec_eq rfl q F uk fun _ _ ↦ by split_ifs <;> omega)
    (Finset.sum_congr rfl fun _ _ ↦
      multisumS_blockVec_eq rfl q F uk fun _ _ ↦ by split_ifs <;> omega)

private lemma multisumS_const_diff_of_sum {b : ℕ} (hb : 1 ≤ b) {q : 𝕜} (hq : ‖q‖ < 1)
    {F : ℕ → 𝕜} (hF : ∃ C R : ℝ, ∀ n : ℕ, ‖F n‖ ≤ C * R ^ n)
    (ih : ∀ {c i : ℕ} (_ : 1 ≤ i) (_ : i ≤ b) (m : ℕ) (uk : Fin c → ℕ),
      (∑ r ∈ Finset.range i, multisumS (by omega) q F (blockVec (b + i) m b (b + r + 1) uk)) =
        ∑ s ∈ Finset.range (b + 1),
          multisumS (by omega) q F (blockVec (b + i) m (i - 1) (i + s) uk))
    {c j : ℕ} (hj1 : 2 ≤ j) (hj2 : j ≤ b + 1) (m : ℕ) (uk : Fin c → ℕ) :
    multisumS (by omega) q F (blockVec (b + 1 + j) m (b + 1) (b + 1 + j) uk) -
        multisumS (by omega) q F (blockVec (b + 1 + j) m b (b + j) uk) =
      multisumS (by omega) q F (blockVec (b + 1 + j) m (j - 1) (b + 1 + j) uk) -
        multisumS (by omega) q F (blockVec (b + 1 + j) m (j - 2) (b + j) uk) := by
  have hL := multisumS_telescope_block (p := b) (d := j) (by omega) m hq hF uk
  have hR := multisumS_telescope_block (p := j - 2) (d := b + 2) (by omega) m hq hF uk
  rw [show multisumS (by omega) q F (blockVec (b + 1 + j) m (b + 1) (b + 1 + j) uk) -
        multisumS (by omega) q F (blockVec (b + 1 + j) m b (b + j) uk) =
      multisumS (by omega) q F (blockVec (b + j + 1) m (b + 1) (b + j + 1) uk) -
        multisumS (by omega) q F (blockVec (b + j + 1) m b (b + j) uk) from
      congrArg₂ (· - ·) (multisumS_blockVec_eq (by omega) q F uk fun _ _ ↦ by split_ifs <;> omega)
        (multisumS_blockVec_eq (by omega) q F uk fun _ _ ↦ by split_ifs <;> omega),
    show multisumS (by omega) q F (blockVec (b + 1 + j) m (j - 1) (b + 1 + j) uk) -
        multisumS (by omega) q F (blockVec (b + 1 + j) m (j - 2) (b + j) uk) =
      multisumS (by omega) q F
          (blockVec (j - 2 + (b + 2) + 1) m (j - 2 + 1) (j - 2 + (b + 2) + 1) uk) -
        multisumS (by omega) q F (blockVec (j - 2 + (b + 2) + 1) m (j - 2) (j - 2 + (b + 2)) uk)
      from congrArg₂ (· - ·)
        (multisumS_blockVec_eq (by omega) q F uk fun _ _ ↦ by split_ifs <;> omega)
        (multisumS_blockVec_eq (by omega) q F uk fun _ _ ↦ by split_ifs <;> omega),
    hL, hR, show b + 2 - 1 = b + 1 by omega]
  refine congrArg₂ (· + ·)
    (multisumS_blockVec_eq (by omega) q F uk fun _ _ ↦ by split_ifs <;> omega)
    ((Finset.sum_congr rfl fun r hr ↦ by
      have := Finset.mem_range.mp hr
      exact multisumS_blockVec_tail (by omega) q F (by omega) uk fun _ _ ↦ by omega).trans
      ((ih (by omega) (by omega) (m + 1) (blockVec 2 (m + 1) 0 0 uk)).trans
        (Finset.sum_congr rfl fun s hs ↦ by
          have := Finset.mem_range.mp hs
          exact (multisumS_blockVec_tail (by omega) q F (by omega) uk fun _ _ ↦ by omega).symm)))

/-- Summation shift identity for $\mathfrak{S}_F$ on block-constant prefixes ($1 \le i \le a$). -/
theorem multisumS_const_sum_eq {a i c : ℕ} (hi1 : 1 ≤ i) (hia : i ≤ a) (m : ℕ)
    {q : 𝕜} (hq : ‖q‖ < 1) {F : ℕ → 𝕜} (hF : ∃ C R : ℝ, ∀ n : ℕ, ‖F n‖ ≤ C * R ^ n)
    (uk : Fin c → ℕ) :
    (∑ r ∈ Finset.range i, multisumS (by omega) q F (blockVec (a + i) m a (a + r + 1) uk)) =
      ∑ s ∈ Finset.range (a + 1),
        multisumS (by omega) q F (blockVec (a + i) m (i - 1) (i + s) uk) := by
  have ha : 1 ≤ a := hi1.trans hia
  induction a, ha using Nat.le_induction generalizing i c m with
  | base =>
    obtain rfl : i = 1 := by omega
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    exact (eq_add_of_sub_eq' (multisumS_const_step_one (a := 1) (Nat.le_refl 1) m hq hF uk)).trans
      (congrArg₂ (· + ·) (multisumS_blockVec_eq rfl q F uk fun _ _ ↦ by split_ifs <;> omega)
        (multisumS_blockVec_eq rfl q F uk fun _ _ ↦ by split_ifs <;> omega))
  | succ b hb ih =>
    have hmid : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ b + 1) {c' : ℕ} (uk' : Fin c' → ℕ),
        (∑ r ∈ Finset.range k,
            multisumS (by omega) q F (blockVec (b + 1 + k) m (b + 1) (b + 1 + r + 1) uk')) =
          (∑ r ∈ Finset.range k,
            multisumS (by omega) q F (blockVec (b + 1 + k) m b (b + r + 1) uk')) +
            multisumS (by omega) q F (blockVec (b + 1 + k) m (k - 1) (b + 1 + k) uk') := by
      intro k hk1; induction k, hk1 using Nat.le_induction with
      | base =>
        intro _ c' uk'; simp only [Finset.sum_range_one]
        exact (multisumS_blockVec_eq (by omega) q F uk' fun _ _ ↦ by split_ifs <;> omega).trans
          ((eq_add_of_sub_eq' (multisumS_const_step_one (a := b + 1) (by omega) m hq hF uk')).trans
            (congrArg₂ (· + ·)
              (multisumS_blockVec_eq (by omega) q F uk' fun _ _ ↦ by split_ifs <;> omega)
              (multisumS_blockVec_eq (by omega) q F uk' fun _ _ ↦ by split_ifs <;> omega)))
      | succ k hk ihk =>
        intro hk2 c' uk'
        have hdiff := multisumS_const_diff_of_sum hb hq hF
          (fun {c₀ i₀} h1 h2 m₀ uk₀ ↦ ih h1 h2 m₀ uk₀) (j := k + 1) (by omega) hk2 m uk'
        rw [Finset.sum_range_succ, Finset.sum_range_succ,
          show (∑ r ∈ Finset.range k,
              multisumS (by omega) q F (blockVec (b + 1 + (k + 1)) m (b + 1) (b + 1 + r + 1) uk')) =
            (∑ r ∈ Finset.range k,
              multisumS (by omega) q F (blockVec (b + 1 + (k + 1)) m b (b + r + 1) uk')) +
              multisumS (by omega) q F (blockVec (b + 1 + (k + 1)) m (k + 1 - 2) (b + (k + 1)) uk')
            from (Finset.sum_congr rfl fun r hr ↦ by
              have := Finset.mem_range.mp hr
              exact multisumS_blockVec_tail (by omega) q F (by omega) uk' fun _ _ ↦ by omega).trans
              ((ihk (by omega) (blockVec 1 m 0 0 uk')).trans (congrArg₂ (· + ·)
                (Finset.sum_congr rfl fun r hr ↦ by
                  have := Finset.mem_range.mp hr
                  exact (multisumS_blockVec_tail (by omega) q F (by omega) uk'
                    fun _ _ ↦ by omega).symm)
                ((multisumS_blockVec_tail (by omega) q F (by omega) uk' fun _ _ ↦ by omega).symm))),
          show multisumS (by omega) q F (blockVec (b + 1 + (k + 1)) m (b + 1) (b + 1 + k + 1) uk') =
            multisumS (by omega) q F (blockVec (b + 1 + (k + 1)) m (b + 1) (b + 1 + (k + 1)) uk')
            from multisumS_blockVec_eq rfl q F uk' fun _ _ ↦ by split_ifs <;> omega,
          show multisumS (by omega) q F (blockVec (b + 1 + (k + 1)) m b (b + k + 1) uk') =
            multisumS (by omega) q F (blockVec (b + 1 + (k + 1)) m b (b + (k + 1)) uk')
            from multisumS_blockVec_eq rfl q F uk' fun _ _ ↦ by split_ifs <;> omega]
        linear_combination hdiff
    rw [hmid i hi1 hia uk]; by_cases hib : i ≤ b
    · rw [show (∑ r ∈ Finset.range i,
            multisumS (by omega) q F (blockVec (b + 1 + i) m b (b + r + 1) uk)) =
          ∑ s ∈ Finset.range (b + 1),
            multisumS (by omega) q F (blockVec (b + 1 + i) m (i - 1) (i + s) uk) from
        (Finset.sum_congr rfl fun r hr ↦ by
          have := Finset.mem_range.mp hr
          exact multisumS_blockVec_tail (by omega) q F (by omega) uk fun _ _ ↦ by omega).trans
          ((ih hi1 hib m (blockVec 1 m 0 0 uk)).trans (Finset.sum_congr rfl fun s hs ↦ by
            have := Finset.mem_range.mp hs
            exact (multisumS_blockVec_tail (by omega) q F (by omega) uk fun _ _ ↦ by omega).symm))]
      conv_rhs => rw [Finset.sum_range_succ]
      exact congrArg₂ (· + ·) rfl
        (multisumS_blockVec_eq rfl q F uk fun _ _ ↦ by split_ifs <;> omega)
    · obtain rfl : i = b + 1 := (by omega); conv_rhs => rw [Finset.sum_range_succ]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ _ ↦
          multisumS_blockVec_eq rfl q F uk fun _ _ ↦ by split_ifs <;> omega)
        (multisumS_blockVec_eq rfl q F uk fun _ _ ↦ by split_ifs <;> omega)

/-- Difference identity for $\mathfrak{S}_F$ on block-constant prefixes ($2 \le i \le a$). -/
theorem multisumS_const_diff {a i c : ℕ} (hi1 : 2 ≤ i) (hia : i ≤ a) (m : ℕ)
    {q : 𝕜} (hq : ‖q‖ < 1) {F : ℕ → 𝕜} (hF : ∃ C R : ℝ, ∀ n : ℕ, ‖F n‖ ≤ C * R ^ n)
    (uk : Fin c → ℕ) :
    multisumS (by omega) q F (blockVec (a + i) m a (a + i) uk) -
        multisumS (by omega) q F (blockVec (a + i) m (a - 1) (a + i - 1) uk) =
      multisumS (by omega) q F (blockVec (a + i) m (i - 1) (a + i) uk) -
        multisumS (by omega) q F (blockVec (a + i) m (i - 2) (a + i - 1) uk) := by
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b + 1 := ⟨a - 1, by omega⟩
  have h := multisumS_const_diff_of_sum (b := b) (by omega) hq hF
    (fun {c₀ i₀} h1 h2 m₀ uk₀ ↦ multisumS_const_sum_eq h1 h2 m₀ hq hF uk₀) hi1 hia m uk
  exact (congrArg₂ (· - ·) rfl
    (multisumS_blockVec_eq rfl q F uk fun _ _ ↦ by split_ifs <;> omega)).trans
    (h.trans (congrArg₂ (· - ·) rfl
      (multisumS_blockVec_eq rfl q F uk fun _ _ ↦ by split_ifs <;> omega)))

omit [CompleteSpace 𝕜] in
private lemma multisumS_one_two_eq {b : ℕ} (hb : 1 ≤ b) (lo hi : ℕ) (q : 𝕜) (F : ℕ → 𝕜) :
    multisumS hb q F (fun idx : Fin b ↦ if lo ≤ idx.1 ∧ idx.1 < hi then 2 else 1) =
      ∑' N : Fin b → ℕ,
        q ^ ((∑ i : Fin b, (N i + 1).choose 2) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin b ↦ lo ≤ i.1 ∧ i.1 < hi), (N i + 1)) *
          F (N ⟨b - 1, by omega⟩) / TauCeti.qPochhammer q q (N ⟨0, hb⟩) *
          ∏ r : Fin (b - 1), QAnalogue.qBinom q (N ⟨r.1, by omega⟩) (N ⟨r.1 + 1, by omega⟩) := by
  rw [multisumS_def]; refine tsum_congr fun N ↦ congrArg (fun E ↦ q ^ E * _ / _ * _) ?_
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
  split_ifs; exacts [choose_two_succ_eq (N idx + 1), by simp]

/-- Even-length $2b$-variable linear-shift multisum equality ($b \ge 2$). -/
theorem multisum_sum_shift_eq {b : ℕ} (hb : 2 ≤ b) {q : 𝕜} (hq : ‖q‖ < 1)
    {F : ℕ → 𝕜} (hF : ∃ C R : ℝ, ∀ n : ℕ, ‖F n‖ ≤ C * R ^ n) :
    (∑ j ∈ Finset.Ico (b - 1) (2 * b - 2), ∑' N : Fin (2 * b) → ℕ,
        q ^ ((∑ i : Fin (2 * b), (N i + 1).choose 2) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * b) ↦ b - 1 ≤ i.1 ∧ i.1 ≤ j), (N i + 1)) *
          F (N ⟨2 * b - 1, by omega⟩) / TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
          ∏ r : Fin (2 * b - 1), QAnalogue.qBinom q (N ⟨r.1, by omega⟩) (N ⟨r.1 + 1, by omega⟩)) =
      ∑ j ∈ Finset.Ico (b - 2) (2 * b - 2), ∑' N : Fin (2 * b) → ℕ,
        q ^ ((∑ i : Fin (2 * b), (N i + 1).choose 2) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * b) ↦ b - 2 ≤ i.1 ∧ i.1 ≤ j), (N i + 1)) *
          F (N ⟨2 * b - 1, by omega⟩) / TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
          ∏ r : Fin (2 * b - 1),
            QAnalogue.qBinom q (N ⟨r.1, by omega⟩) (N ⟨r.1 + 1, by omega⟩) := by
  have hflt : ∀ (lo j : ℕ), Finset.univ.filter (fun i : Fin (2 * b) ↦ lo ≤ i.1 ∧ i.1 ≤ j) =
      Finset.univ.filter (fun i : Fin (2 * b) ↦ lo ≤ i.1 ∧ i.1 < j + 1) := fun lo j ↦ by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  simp_rw [hflt, ← multisumS_one_two_eq (show 1 ≤ 2 * b by omega)]
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
    show 2 * b - 2 - (b - 1) = b - 1 by omega, show 2 * b - 2 - (b - 2) = b - 1 + 1 by omega]
  refine (Finset.sum_congr rfl fun r hr ↦ multisumS_congr (by omega) (by omega) (by omega) q F
      fun _ _ ↦ by have := Finset.mem_range.mp hr; dsimp [blockVec]; split_ifs <;> omega).trans
    ((multisumS_const_sum_eq (a := b - 1) (i := b - 1) (by omega) (Nat.le_refl _) 1 hq hF
      (fun _ : Fin 2 ↦ 1)).trans (Finset.sum_congr rfl fun s hs ↦
      multisumS_congr (by omega) (by omega) (by omega) q F fun _ _ ↦ by
        have := Finset.mem_range.mp hs; dsimp [blockVec]; split_ifs <;> omega))

/-! ### 4. Peeling expansion and $a \leftrightarrow m - a$ symmetry -/

omit [CompleteSpace 𝕜] in
private lemma exists_exp_bound_succ {F : ℕ → 𝕜} (hF : ∃ C R : ℝ, ∀ n : ℕ, ‖F n‖ ≤ C * R ^ n) :
    ∃ C R : ℝ, ∀ n : ℕ, ‖F (n + 1)‖ ≤ C * R ^ n := by
  obtain ⟨C, R, _, _, hF₁⟩ := exists_pos_exp_bound hF
  exact ⟨C * R, R, fun n ↦ (hF₁ (n + 1)).trans_eq (by rw [pow_succ]; ring)⟩

omit [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] in
private lemma choose_two_zero_le_sum_succ {m : ℕ} (hm : 1 ≤ m) (N : Fin m → ℕ) :
    (N ⟨0, hm⟩).choose 2 ≤ ∑ i : Fin m, (N i + 1).choose 2 :=
  (Nat.choose_mono 2 (Nat.le_add_right _ 1)).trans
    (Finset.single_le_sum (f := fun i : Fin m ↦ (N i + 1).choose 2)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hm⟩ : Fin m)))

private lemma multisum_peel_plus_one {m a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ m - 1)
    {q : 𝕜} (hq : ‖q‖ < 1) {F : ℕ → 𝕜} (hF : ∃ C R : ℝ, ∀ n : ℕ, ‖F n‖ ≤ C * R ^ n) :
    (∑' N : Fin m → ℕ, q ^ (∑ i : Fin m, (N i + 1).choose 2) * F (N ⟨m - 1, by omega⟩) /
        TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
        ∏ j : Fin (m - 1), QAnalogue.qBinom q (N ⟨j.1, by omega⟩ + if j.1 + 1 = a then 1 else 0)
          (N ⟨j.1 + 1, by omega⟩)) =
      multisumS (by omega : 1 ≤ m) q F (fun _ ↦ 1) +
      (∑ r ∈ Finset.Ico (a - 1) (m - 2), multisumS (by omega : 1 ≤ m) q F
        (fun idx : Fin m ↦ if a - 1 ≤ idx.1 ∧ idx.1 < r + 1 then 2 else 1)) +
      multisumS (by omega : 1 ≤ m) q (fun n ↦ F (n + 1))
        (fun idx : Fin m ↦ if a - 1 ≤ idx.1 ∧ idx.1 < m - 1 then 2 else 1) := by
  let E (c : ℕ) (N : Fin m → ℕ) : ℕ := (∑ i : Fin m, (N i + 1).choose 2) +
    ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ a - 1 ≤ i.1 ∧ i.1 < c), (N i + 1)
  let qb0 (N : Fin m → ℕ) (j : Fin (m - 1)) : 𝕜 :=
    QAnalogue.qBinom q (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩)
  let qb (N : Fin m → ℕ) (c : ℕ) (j : Fin (m - 1)) : 𝕜 :=
    QAnalogue.qBinom q (N ⟨j.1, by omega⟩ + if j.1 = c then 1 else 0) (N ⟨j.1 + 1, by omega⟩)
  let P (c : ℕ) : 𝕜 := ∑' N : Fin m → ℕ,
    q ^ E c N * F (N ⟨m - 1, by omega⟩ + if c = m - 1 then 1 else 0) /
      TauCeti.qPochhammer q q (N ⟨0, by omega⟩) * ∏ j : Fin (m - 1), qb N c j
  have hP_bot : (∑' N : Fin m → ℕ, q ^ (∑ i : Fin m, (N i + 1).choose 2) *
        F (N ⟨m - 1, by omega⟩) / TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
        ∏ j : Fin (m - 1), QAnalogue.qBinom q (N ⟨j.1, by omega⟩ + if j.1 + 1 = a then 1 else 0)
          (N ⟨j.1 + 1, by omega⟩)) = P (a - 1) := tsum_congr fun N ↦ by
    have hE : E (a - 1) N = ∑ i : Fin m, (N i + 1).choose 2 := by
      dsimp only [E]; rw [Finset.filter_false_of_mem fun _ _ ↦ by omega, Finset.sum_empty, add_zero]
    have hpr : (∏ j : Fin (m - 1), QAnalogue.qBinom q
          (N ⟨j.1, by omega⟩ + if j.1 + 1 = a then 1 else 0) (N ⟨j.1 + 1, by omega⟩)) =
        ∏ j : Fin (m - 1), qb N (a - 1) j :=
      Finset.prod_congr rfl fun j _ ↦ by dsimp only [qb]; congr 2; split_ifs <;> omega
    rw [hE, hpr]; simp [show a - 1 ≠ m - 1 by omega]
  have hP_top : P (m - 1) = multisumS (by omega : 1 ≤ m) q (fun n ↦ F (n + 1))
      (fun idx : Fin m ↦ if a - 1 ≤ idx.1 ∧ idx.1 < m - 1 then 2 else 1) := by
    rw [multisumS_one_two_eq]; refine tsum_congr fun N ↦ ?_
    have hpr : (∏ j : Fin (m - 1), qb N (m - 1) j) = ∏ j : Fin (m - 1), qb0 N j :=
      Finset.prod_congr rfl fun j _ ↦ by simp [qb, qb0, show j.1 ≠ m - 1 by omega]
    simp only [↓reduceIte, hpr]; rfl
  have hP_step : ∀ c, a - 1 ≤ c → c < m - 1 → P c - P (c + 1) = multisumS (by omega : 1 ≤ m) q F
      (fun idx : Fin m ↦ if a - 1 ≤ idx.1 ∧ idx.1 < c then 2 else 1) := fun c hc1 hc2 ↦ by
    let j₀ : Fin (m - 1) := ⟨c, hc2⟩
    let g0 (N : Fin m → ℕ) : 𝕜 := q ^ E c N * F (N ⟨m - 1, by omega⟩) /
      TauCeti.qPochhammer q q (N ⟨0, by omega⟩) * ∏ j : Fin (m - 1), qb0 N j
    let gc1 (M : Fin m → ℕ) : 𝕜 :=
      q ^ E (c + 1) M * F (M ⟨m - 1, by omega⟩ + if c + 1 = m - 1 then 1 else 0) /
        TauCeti.qPochhammer q q (M ⟨0, by omega⟩) * ∏ j : Fin (m - 1), qb M (c + 1) j
    let h (N : Fin m → ℕ) : 𝕜 := q ^ E c N * F (N ⟨m - 1, by omega⟩) /
      TauCeti.qPochhammer q q (N ⟨0, by omega⟩) * (∏ j ∈ Finset.univ.erase j₀, qb0 N j) *
      (q ^ (N ⟨c, by omega⟩ + 1 - N ⟨c + 1, by omega⟩) *
        qBinomInt q (N ⟨c, by omega⟩ : ℤ) ((N ⟨c + 1, by omega⟩ : ℤ) - 1))
    have hshift : ∀ M : Fin m → ℕ, h (shiftInterval (c + 1) (c + 2) M) = gc1 M := fun M ↦ by
      set N := shiftInterval (c + 1) (c + 2) M
      have hNc1 : N ⟨c + 1, by omega⟩ = M ⟨c + 1, by omega⟩ + 1 := by simp [N, shiftInterval]
      have herase : (∏ j ∈ Finset.univ.erase j₀, qb0 N j) =
          ∏ j ∈ Finset.univ.erase j₀, qb M (c + 1) j := Finset.prod_congr rfl fun j hj ↦ by
        have hjc : j.1 ≠ c := fun heq ↦ (Finset.ne_of_mem_erase hj) (Fin.ext heq)
        dsimp only [qb0, qb]; congr 1 <;> (dsimp only [N, shiftInterval]; split_ifs <;> omega)
      have hprod_M : QAnalogue.qBinom q (M ⟨c, by omega⟩) (M ⟨c + 1, by omega⟩) *
            (∏ j ∈ Finset.univ.erase j₀, qb M (c + 1) j) = ∏ j : Fin (m - 1), qb M (c + 1) j := by
        rw [show QAnalogue.qBinom q (M ⟨c, by omega⟩) (M ⟨c + 1, by omega⟩) = qb M (c + 1) j₀ by
          simp [qb, j₀]]
        exact Finset.mul_prod_erase Finset.univ (qb M (c + 1)) (Finset.mem_univ j₀)
      dsimp only [h, gc1]; rw [show N ⟨0, by omega⟩ = M ⟨0, by omega⟩ by simp [N, shiftInterval],
        show N ⟨c, by omega⟩ = M ⟨c, by omega⟩ by simp [N, shiftInterval], hNc1,
        show N ⟨m - 1, by omega⟩ = M ⟨m - 1, by omega⟩ + if c + 1 = m - 1 then 1 else 0 by
          dsimp only [N, shiftInterval]; split_ifs <;> omega,
        herase, show (((M ⟨c + 1, by omega⟩ + 1 : ℕ) : ℤ) - 1) = (M ⟨c + 1, by omega⟩ : ℤ) by omega,
        qBinomInt_natCast]
      by_cases hle : M ⟨c + 1, by omega⟩ ≤ M ⟨c, by omega⟩
      · have hexp_sum : (∑ i : Fin m, (N i + 1).choose 2) =
            (∑ i : Fin m, (M i + 1).choose 2) + (M ⟨c + 1, by omega⟩ + 1) := by
          let i₁ : Fin m := ⟨c + 1, by omega⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
            ← Finset.add_sum_erase _ (fun i : Fin m ↦ (M i + 1).choose 2) (Finset.mem_univ i₁)]
          have hi₁ : (N i₁ + 1).choose 2 = (M i₁ + 1).choose 2 + (M ⟨c + 1, by omega⟩ + 1) := by
            change (N ⟨c + 1, by omega⟩ + 1).choose 2 = _; rw [hNc1, choose_two_succ_eq]
          have hrest : (∑ i ∈ Finset.univ.erase i₁, (N i + 1).choose 2) =
              ∑ i ∈ Finset.univ.erase i₁, (M i + 1).choose 2 := Finset.sum_congr rfl fun i hi ↦ by
            have hne : i.1 ≠ c + 1 := fun heq ↦ (Finset.ne_of_mem_erase hi) (Fin.ext heq)
            rw [show N i = M i by dsimp only [N, shiftInterval]; split_ifs <;> omega]
          rw [hi₁, hrest]; omega
        have hflt_N : (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ a - 1 ≤ i.1 ∧ i.1 < c),
              (N i + 1)) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ a - 1 ≤ i.1 ∧ i.1 < c), (M i + 1) :=
          Finset.sum_congr rfl fun i hi ↦ by
            have := (Finset.mem_filter.mp hi).2
            rw [show N i = M i by dsimp only [N, shiftInterval]; split_ifs <;> omega]
        have hexp_tot : E c N + (M ⟨c, by omega⟩ + 1 - (M ⟨c + 1, by omega⟩ + 1)) =
            E (c + 1) M := by
          dsimp only [E]; rw [hexp_sum, hflt_N, show Finset.univ.filter
              (fun i : Fin m ↦ a - 1 ≤ i.1 ∧ i.1 < c + 1) = insert (⟨c, by omega⟩ : Fin m)
                (Finset.univ.filter fun i : Fin m ↦ a - 1 ≤ i.1 ∧ i.1 < c) by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega, Finset.sum_insert (by simp)]; omega
        rw [show q ^ E c N * F (M ⟨m - 1, by omega⟩ + if c + 1 = m - 1 then 1 else 0) /
              TauCeti.qPochhammer q q (M ⟨0, by omega⟩) *
              (∏ j ∈ Finset.univ.erase j₀, qb M (c + 1) j) *
              (q ^ (M ⟨c, by omega⟩ + 1 - (M ⟨c + 1, by omega⟩ + 1)) *
                QAnalogue.qBinom q (M ⟨c, by omega⟩) (M ⟨c + 1, by omega⟩)) =
            (q ^ E c N * q ^ (M ⟨c, by omega⟩ + 1 - (M ⟨c + 1, by omega⟩ + 1))) *
              F (M ⟨m - 1, by omega⟩ + if c + 1 = m - 1 then 1 else 0) /
              TauCeti.qPochhammer q q (M ⟨0, by omega⟩) *
              (QAnalogue.qBinom q (M ⟨c, by omega⟩) (M ⟨c + 1, by omega⟩) *
                ∏ j ∈ Finset.univ.erase j₀, qb M (c + 1) j) by ring,
          ← pow_add, hexp_tot, hprod_M]
      · rw [← hprod_M, QAnalogue.qBinom_eq_zero_of_lt q (by omega)]; ring
    have hg0_sum : Summable g0 := (summable_norm_multisum_gen (by omega : 1 ≤ m) hq hF (fun _ ↦ 0)
      fun N ↦ (choose_two_zero_le_sum_succ _ N).trans (Nat.le_add_right _ _)).of_norm
    have hF_c1 : ∃ C R : ℝ, ∀ n : ℕ, ‖F (n + if c + 1 = m - 1 then 1 else 0)‖ ≤ C * R ^ n := by
      split_ifs; exacts [exists_exp_bound_succ hF, by simpa using hF]
    have hgc1_sum : Summable gc1 := (summable_norm_multisum_gen (by omega : 1 ≤ m) hq hF_c1
      (fun j ↦ if j.1 = c + 1 then 1 else 0) fun M ↦
        (choose_two_zero_le_sum_succ _ M).trans (Nat.le_add_right _ _)).of_norm
    obtain ⟨hh_sum, hh_tsum⟩ := summable_and_tsum_shiftInterval (c + 1) (c + 2) hgc1_sum
      (fun N ⟨i, _, _, hi0⟩ ↦ by
        have hic : N ⟨c + 1, by omega⟩ = 0 := by
          simpa [show i = ⟨c + 1, by omega⟩ from Fin.ext (by dsimp; omega)] using hi0
        dsimp only [h]; rw [hic]; simp) hshift
    refine sub_eq_of_eq_add ?_; dsimp only [P]; rw [multisumS_one_two_eq, ← hh_tsum]
    exact (tsum_congr fun N ↦ by
      have herase_N : (∏ j ∈ Finset.univ.erase j₀, qb N c j) =
          ∏ j ∈ Finset.univ.erase j₀, qb0 N j := Finset.prod_congr rfl fun j hj ↦ by
        simp [qb, qb0, show j.1 ≠ c from fun heq ↦ (Finset.ne_of_mem_erase hj) (Fin.ext heq)]
      have hsplit_P : (∏ j : Fin (m - 1), qb N c j) =
          QAnalogue.qBinom q (N ⟨c, by omega⟩ + 1) (N ⟨c + 1, by omega⟩) *
            ∏ j ∈ Finset.univ.erase j₀, qb0 N j := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), herase_N]; simp [qb, j₀]
      dsimp only [g0, h]; rw [show F (N ⟨m - 1, by omega⟩ + if c = m - 1 then 1 else 0) =
          F (N ⟨m - 1, by omega⟩) by simp [show c ≠ m - 1 by omega], hsplit_P, qBinom_succ_pascal,
        ← Finset.mul_prod_erase Finset.univ (qb0 N) (Finset.mem_univ j₀)]; ring).trans
      (hg0_sum.tsum_add hh_sum)
  have htel : P (a - 1) - P (m - 1) = ∑ c ∈ Finset.Ico (a - 1) (m - 1),
      multisumS (by omega : 1 ≤ m) q F
        (fun idx : Fin m ↦ if a - 1 ≤ idx.1 ∧ idx.1 < c then 2 else 1) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hsub := Finset.sum_range_sub' (fun t ↦ P (a - 1 + t)) (m - 1 - (a - 1))
    rw [Nat.add_zero, show a - 1 + (m - 1 - (a - 1)) = m - 1 by omega] at hsub
    rw [← hsub]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    have := Finset.mem_range.mp ht
    simpa [Nat.add_assoc] using hP_step (a - 1 + t) (by omega) (by omega)
  rw [hP_bot, eq_add_of_sub_eq htel, hP_top,
    Finset.sum_eq_sum_Ico_succ_bot (show a - 1 < m - 1 by omega)]
  congr 1; congr 1
  · exact multisumS_congr (by omega) (by omega) rfl q F fun _ _ ↦ by split_ifs <;> omega
  · rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
      show m - 1 - (a - 1 + 1) = m - 2 - (a - 1) by omega]
    exact Finset.sum_congr rfl fun _ _ ↦
      multisumS_congr (by omega) (by omega) rfl q F fun _ _ ↦ by split_ifs <;> omega

/-- Symmetry under $a \mapsto m - a$ for an $m$-fold $q$-binomial multisum with a single $+1$
shift ($1 \le a \le m - 1$, $\lVert q \rVert < 1$). -/
theorem multisum_plus_one_symm {m a : ℕ} (hm : 1 ≤ m) (ha1 : 1 ≤ a) (ha2 : a ≤ m - 1)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' N : Fin m → ℕ,
        q ^ (∑ i : Fin m, (N i + 1).choose 2) / TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
          ∏ j : Fin (m - 1),
            QAnalogue.qBinom q (N ⟨j.1, by omega⟩ + if j.1 + 1 = a then 1 else 0)
              (N ⟨j.1 + 1, by omega⟩)) =
      ∑' N : Fin m → ℕ,
        q ^ (∑ i : Fin m, (N i + 1).choose 2) / TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
          ∏ j : Fin (m - 1),
            QAnalogue.qBinom q (N ⟨j.1, by omega⟩ + if j.1 + 1 = m - a then 1 else 0)
              (N ⟨j.1 + 1, by omega⟩) := by
  let F1 : ℕ → 𝕜 := fun _ ↦ 1
  have hF1 : ∃ C R : ℝ, ∀ n : ℕ, ‖F1 n‖ ≤ C * R ^ n := ⟨1, 1, fun _ ↦ by simp [F1]⟩
  have hexpand : ∀ {b : ℕ}, 1 ≤ b → b ≤ m - 1 →
      (∑' N : Fin m → ℕ,
          q ^ (∑ i : Fin m, (N i + 1).choose 2) / TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
            ∏ j : Fin (m - 1),
              QAnalogue.qBinom q (N ⟨j.1, by omega⟩ + if j.1 + 1 = b then 1 else 0)
                (N ⟨j.1 + 1, by omega⟩)) =
        multisumS hm q F1 (fun _ ↦ 1) + ∑ r ∈ Finset.Ico (b - 1) (m - 1),
          multisumS hm q F1 (fun idx : Fin m ↦ if b - 1 ≤ idx.1 ∧ idx.1 < r + 1 then 2 else 1) :=
    fun hb1 hb2 ↦ (tsum_congr fun _ ↦ by simp [F1]).trans
      ((multisum_peel_plus_one (m := m) hb1 hb2 hq hF1).trans (by
        rw [add_assoc]; congr 1
        rw [show m - 1 = m - 2 + 1 by omega, Finset.sum_Ico_succ_top (by omega)]))
  have hwlog : ∀ {b : ℕ}, 1 ≤ b → b ≤ m - 1 → m - b < b →
      (∑ r ∈ Finset.Ico (b - 1) (m - 1),
          multisumS hm q F1 (fun idx : Fin m ↦ if b - 1 ≤ idx.1 ∧ idx.1 < r + 1 then 2 else 1)) =
        ∑ r ∈ Finset.Ico (m - b - 1) (m - 1), multisumS hm q F1
          (fun idx : Fin m ↦ if m - b - 1 ≤ idx.1 ∧ idx.1 < r + 1 then 2 else 1) := by
    intro b hb1 hb2 hlt
    rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
      show m - 1 - (b - 1) = m - b by omega, show m - 1 - (m - b - 1) = b - 1 + 1 by omega]
    exact (Finset.sum_congr rfl fun r hr ↦ multisumS_congr hm (by omega) (by omega) q F1
        fun _ _ ↦ by have := Finset.mem_range.mp hr; dsimp [blockVec]; split_ifs <;> omega).trans
      ((multisumS_const_sum_eq (a := b - 1) (i := m - b) (by omega) (by omega) 1 hq hF1
        (fun _ : Fin 1 ↦ 1)).trans (Finset.sum_congr rfl fun s hs ↦
        multisumS_congr (by omega) hm (by omega) q F1 fun _ _ ↦ by
          have := Finset.mem_range.mp hs; dsimp [blockVec]; split_ifs <;> omega))
  rw [hexpand ha1 ha2, hexpand (by omega) (by omega)]; congr 1
  rcases lt_trichotomy (m - a) a with hlt | heq | hgt; exacts [hwlog ha1 ha2 hlt, by rw [heq],
    by simpa [show m - (m - a) = a by omega] using
      (hwlog (b := m - a) (by omega) (by omega) (by omega)).symm]

/-! ### 5. Even-length $2a$ multisum transformation -/

omit [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] in
private lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] (a : ℕ) (f : Fin (2 * a) → M) :
    (∑ i : Fin (2 * a), f i) =
      ∑ r : Fin a, (f ⟨2 * r.1, by omega⟩ + f ⟨2 * r.1 + 1, by omega⟩) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_fin_split (show 2 * a ≤ 2 * (a + 1) by omega),
      ih (fun i ↦ f ⟨i.1, by omega⟩), Fin.sum_univ_castSucc]; congr 1
    rw [← (finCongr (by omega : 2 * (a + 1) - 2 * a = 2)).symm.sum_comp, Fin.sum_univ_two]
    simp [Fin.last]

omit [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] in
private lemma even_odd_choose_two_sum {a : ℕ} (N : Fin (2 * a) → ℕ) :
    (∑ i : Fin (2 * a), (N i + 1).choose 2) - ∑ r : Fin a, N ⟨2 * r.1 + 1, by omega⟩ =
      ∑ i : Fin (2 * a), (N i + if i.1 % 2 = 0 then 1 else 0).choose 2 := by
  suffices (∑ i : Fin (2 * a), (N i + if i.1 % 2 = 0 then 1 else 0).choose 2) +
      (∑ r : Fin a, N ⟨2 * r.1 + 1, by omega⟩) = ∑ i : Fin (2 * a), (N i + 1).choose 2 by omega
  rw [sum_fin_two_mul, sum_fin_two_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [show (2 * r.1) % 2 = 0 by omega, show (2 * r.1 + 1) % 2 ≠ 0 by omega,
    ↓reduceIte, add_zero]
  rw [choose_two_succ_eq (N ⟨2 * r.1 + 1, by omega⟩), add_assoc]

private lemma multisum_two_mul_base {q : 𝕜} (hq : ‖q‖ < 1)
    {F : ℕ → 𝕜} (hF : ∃ C R : ℝ, ∀ n : ℕ, ‖F n‖ ≤ C * R ^ n) :
    (∑' N : Fin 2 → ℕ, q ^ (∑ i : Fin 2, (N i + 1).choose 2) * F (N ⟨1, by omega⟩) /
        TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
        ∏ j : Fin 1, QAnalogue.qBinom q (N ⟨j.1, by omega⟩ + if j.1 + 1 = 1 then 1 else 0)
          (N ⟨j.1 + 1, by omega⟩)) =
      multisumS (by omega : 1 ≤ 2) q F (fun i : Fin 2 ↦ if i.1 % 2 = 0 then 1 else 0) := by
  have hp := multisum_peel_plus_one (m := 2) (a := 1) (Nat.le_refl 1) (Nat.le_refl 1) hq hF
  simp only [Nat.reduceSub, Finset.Ico_self, Finset.sum_empty, add_zero] at hp; rw [hp]; symm
  let k_eo : Fin 2 → ℕ := fun i ↦ if i.1 % 2 = 0 then 1 else 0
  let k_top : Fin 2 → ℕ := fun idx ↦ if 0 ≤ idx.1 ∧ idx.1 < 1 then 2 else 1
  let qb1 (N : Fin 2 → ℕ) : 𝕜 :=
    ∏ j : Fin 1, QAnalogue.qBinom q (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩)
  let g1 (N : Fin 2 → ℕ) := q ^ (∑ i, (N i + 1).choose 2) * F (N 1) /
    TauCeti.qPochhammer q q (N 0) * qb1 N
  let g2 (M : Fin 2 → ℕ) := q ^ (∑ i, (M i + k_top i).choose 2) * F (M 1 + 1) /
    TauCeti.qPochhammer q q (M 0) * qb1 M
  let h (N : Fin 2 → ℕ) := q ^ (∑ i, (N i + k_eo i).choose 2) * (1 - q ^ N 1) * F (N 1) /
    TauCeti.qPochhammer q q (N 0) * qb1 N
  have hg1_sum : Summable g1 := (summable_norm_multisumS (by omega) hq hF (fun _ ↦ 1)).of_norm
  have hg2_sum : Summable g2 :=
    (summable_norm_multisumS (by omega) hq (exists_exp_bound_succ hF) k_top).of_norm
  obtain ⟨hh_sum, hh_tsum⟩ := summable_and_tsum_shiftInterval 0 2 (h := h) hg2_sum
    (fun N ⟨i, _, _, hi0⟩ ↦ by
      dsimp only [h, qb1]; rw [Fin.prod_univ_one]
      by_cases h1 : N 1 = 0
      · change _ * (1 - q ^ N 1) * _ / _ * _ = 0; rw [h1]; simp
      · have h0 : N 0 = 0 := by fin_cases i <;> simp_all
        change _ * QAnalogue.qBinom q (N 0) (N 1) = 0
        rw [QAnalogue.qBinom_eq_zero_of_lt q (by omega), mul_zero])
    (fun M ↦ by
      dsimp only [h, g2, qb1]
      rw [Fin.prod_univ_one, Fin.prod_univ_one, Fin.sum_univ_two, Fin.sum_univ_two]
      have hbin := one_sub_pow_mul_qBinom_pred q (Nat.le_add_left 1 (M 0)) (Nat.le_add_left 1 (M 1))
      simp only [Nat.add_sub_cancel] at hbin
      change q ^ ((M 0 + 1 + 1).choose 2 + (M 1 + 1 + 0).choose 2) * (1 - q ^ (M 1 + 1)) *
          F (M 1 + 1) / TauCeti.qPochhammer q q (M 0 + 1) * QAnalogue.qBinom q (M 0 + 1) (M 1 + 1) =
        q ^ ((M 0 + 2).choose 2 + (M 1 + 1).choose 2) * F (M 1 + 1) /
          TauCeti.qPochhammer q q (M 0) * QAnalogue.qBinom q (M 0) (M 1)
      rw [show q ^ ((M 0 + 1 + 1).choose 2 + (M 1 + 1 + 0).choose 2) * (1 - q ^ (M 1 + 1)) *
            F (M 1 + 1) / TauCeti.qPochhammer q q (M 0 + 1) *
            QAnalogue.qBinom q (M 0 + 1) (M 1 + 1) =
          q ^ ((M 0 + 2).choose 2 + (M 1 + 1).choose 2) * F (M 1 + 1) *
            (((1 - q ^ (M 1 + 1)) * QAnalogue.qBinom q (M 0 + 1) (M 1 + 1)) /
              TauCeti.qPochhammer q q (M 0 + 1)) by ring,
        hbin, mul_div_right_comm, one_sub_pow_succ_div_qPochhammer_succ hq]; ring)
  rw [multisumS_def, multisumS_def, multisumS_def]; change (∑' N, _) = (∑' N, g1 N) + ∑' M, g2 M
  rw [← hh_tsum, ← hg1_sum.tsum_add hh_sum]; refine tsum_congr fun N ↦ ?_; dsimp only [g1, h]
  have hexp : (∑ i : Fin 2, (N i + 1).choose 2) = (∑ i, (N i + k_eo i).choose 2) + N 1 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; dsimp only [k_eo]
    simp only [Fin.isValue, Fin.val_zero, Nat.zero_mod, ↓reduceIte, Fin.val_one, Nat.one_mod,
      one_ne_zero, add_zero]; rw [choose_two_succ_eq (N 1), add_assoc]
  change q ^ (∑ i : Fin 2, (N i + k_eo i).choose 2) * F (N 1) /
      TauCeti.qPochhammer q q (N 0) * _ = _
  rw [hexp, pow_add]; ring

private lemma multisum_two_mul_step {b : ℕ} (hb : 2 ≤ b) {q : 𝕜} (hq : ‖q‖ < 1)
    (ih : ∀ {F' : ℕ → 𝕜}, (∃ C R : ℝ, ∀ n : ℕ, ‖F' n‖ ≤ C * R ^ n) →
      (∑' N : Fin (2 * (b - 1)) → ℕ, q ^ (∑ i, (N i + 1).choose 2) *
          F' (N ⟨2 * (b - 1) - 1, by omega⟩) / TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
          ∏ j : Fin (2 * (b - 1) - 1), QAnalogue.qBinom q
            (N ⟨j.1, by omega⟩ + if j.1 + 1 = b - 1 then 1 else 0) (N ⟨j.1 + 1, by omega⟩)) =
        multisumS (by omega : 1 ≤ 2 * (b - 1)) q F' (fun i ↦ if i.1 % 2 = 0 then 1 else 0))
    {F : ℕ → 𝕜} (hF : ∃ C R : ℝ, ∀ n : ℕ, ‖F n‖ ≤ C * R ^ n) :
    (∑' N : Fin (2 * b) → ℕ, q ^ (∑ i, (N i + 1).choose 2) * F (N ⟨2 * b - 1, by omega⟩) /
        TauCeti.qPochhammer q q (N ⟨0, by omega⟩) * ∏ j : Fin (2 * b - 1),
          QAnalogue.qBinom q (N ⟨j.1, by omega⟩ + if j.1 + 1 = b then 1 else 0)
            (N ⟨j.1 + 1, by omega⟩)) =
      multisumS (by omega : 1 ≤ 2 * b) q F (fun i ↦ if i.1 % 2 = 0 then 1 else 0) := by
  let qb0 (N : Fin (2 * b) → ℕ) (j : Fin (2 * b - 1)) : 𝕜 :=
    QAnalogue.qBinom q (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩)
  let qbAux (N : Fin (2 * b) → ℕ) (j : Fin (2 * b - 1)) : 𝕜 := QAnalogue.qBinom q
    (N ⟨j.1, by omega⟩ + if j.1 + 1 = b - 1 then 1 else 0) (N ⟨j.1 + 1, by omega⟩)
  let Eih (N : Fin (2 * b) → ℕ) : ℕ := (∑ i, (N i + 1).choose 2) - N ⟨2 * b - 1, by omega⟩
  let gAux (N : Fin (2 * b) → ℕ) : 𝕜 := q ^ (∑ i, (N i + 1).choose 2) *
    F (N ⟨2 * b - 1, by omega⟩) / TauCeti.qPochhammer q q (N ⟨0, by omega⟩) * ∏ j, qbAux N j
  let gIh (N : Fin (2 * b) → ℕ) : 𝕜 := q ^ Eih N * F (N ⟨2 * b - 1, by omega⟩) /
    TauCeti.qPochhammer q q (N ⟨0, by omega⟩) * ∏ j, qbAux N j
  let kTop (lo : ℕ) (idx : Fin (2 * b)) : ℕ := if lo ≤ idx.1 ∧ idx.1 < 2 * b - 1 then 2 else 1
  let gTop (lo : ℕ) (M : Fin (2 * b) → ℕ) : 𝕜 := q ^ (∑ i, (M i + kTop lo i).choose 2) *
    F (M ⟨2 * b - 1, by omega⟩ + 1) / TauCeti.qPochhammer q q (M ⟨0, by omega⟩) * ∏ j, qb0 M j
  have hLHS_sub : (∑' N : Fin (2 * b) → ℕ, q ^ (∑ i, (N i + 1).choose 2) *
        F (N ⟨2 * b - 1, by omega⟩) / TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
        ∏ j : Fin (2 * b - 1), QAnalogue.qBinom q
          (N ⟨j.1, by omega⟩ + if j.1 + 1 = b then 1 else 0) (N ⟨j.1 + 1, by omega⟩)) -
        (∑' N, gAux N) =
      multisumS (by omega) q (fun n ↦ F (n + 1)) (kTop (b - 1)) -
        multisumS (by omega) q (fun n ↦ F (n + 1)) (kTop (b - 2)) := by
    have hp1 := multisum_peel_plus_one (m := 2 * b) (a := b) (by omega) (by omega) hq hF
    have hp2 := multisum_peel_plus_one (m := 2 * b) (a := b - 1) (by omega) (by omega) hq hF
    have hflt : ∀ (lo r : ℕ), Finset.univ.filter (fun i : Fin (2 * b) ↦ lo ≤ i.1 ∧ i.1 < r + 1) =
        Finset.univ.filter (fun i : Fin (2 * b) ↦ lo ≤ i.1 ∧ i.1 ≤ r) := fun lo r ↦ by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hmid : (∑ r ∈ Finset.Ico (b - 1) (2 * b - 2), multisumS (by omega : 1 ≤ 2 * b) q F
          (fun idx ↦ if b - 1 ≤ idx.1 ∧ idx.1 < r + 1 then 2 else 1)) =
        ∑ r ∈ Finset.Ico (b - 1 - 1) (2 * b - 2), multisumS (by omega : 1 ≤ 2 * b) q F
          (fun idx ↦ if b - 1 - 1 ≤ idx.1 ∧ idx.1 < r + 1 then 2 else 1) := by
      rw [show b - 1 - 1 = b - 2 by omega]; simp_rw [multisumS_one_two_eq, hflt]
      exact multisum_sum_shift_eq hb hq hF
    rw [hp1]; dsimp only [gAux, qbAux]; rw [hp2, hmid]
    change _ + _ + multisumS (by omega) q (fun n ↦ F (n + 1)) (kTop (b - 1)) -
      (_ + _ + multisumS (by omega) q (fun n ↦ F (n + 1)) (kTop (b - 1 - 1))) = _
    rw [show b - 1 - 1 = b - 2 by omega]; ring
  have hEih : ∀ N : Fin (2 * b) → ℕ, (N ⟨0, by omega⟩).choose 2 ≤ Eih N ∧
      Eih N + N ⟨2 * b - 1, by omega⟩ = ∑ i : Fin (2 * b), (N i + 1).choose 2 := fun N ↦ by
    let i₀ : Fin (2 * b) := ⟨0, by omega⟩; let i₁ : Fin (2 * b) := ⟨2 * b - 1, by omega⟩
    have hsum := (Finset.add_sum_erase Finset.univ (fun i : Fin (2 * b) ↦ (N i + 1).choose 2)
      (Finset.mem_univ i₁)).symm
    have hi₁ : (N i₁ + 1).choose 2 = (N i₁).choose 2 + N i₁ := choose_two_succ_eq _
    have hi₀ : (N i₀).choose 2 ≤ ∑ i ∈ Finset.univ.erase i₁, (N i + 1).choose 2 :=
      (Nat.choose_mono 2 (Nat.le_add_right _ 1)).trans (Finset.single_le_sum
        (f := fun i : Fin (2 * b) ↦ (N i + 1).choose 2) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨fun h ↦ by have := Fin.ext_iff.mp h; dsimp [i₀, i₁] at this; omega,
          Finset.mem_univ _⟩))
    dsimp only [Eih, i₀, i₁] at hsum hi₁ hi₀ ⊢; omega
  have hRHS_ih : multisumS (by omega : 1 ≤ 2 * b) q F
      (fun i : Fin (2 * b) ↦ if i.1 % 2 = 0 then 1 else 0) = ∑' N, gIh N := by
    have hab : 2 * (b - 1) ≤ 2 * b := by omega
    rw [multisumS_tail_split (show 1 ≤ 2 * (b - 1) by omega) hab hq hF,
      ← ih (exists_norm_multisumTail_le _ hq hF _)]
    have hnorm := (splitFin hab).summable_iff.mpr
      ((summable_norm_multisum_gen (by omega : 1 ≤ 2 * b) hq hF
        (fun j ↦ if j.1 + 1 = b - 1 then 1 else 0) fun N ↦ (hEih N).1).congr fun _ ↦ rfl)
    symm; rw [← (splitFin hab).tsum_eq,
      Summable.tsum_prod' hnorm.of_norm (fun N₁ ↦ (hnorm.prod_factor N₁).of_norm)]
    refine tsum_congr fun N₁ ↦ ?_
    rw [multisumTail_def]; simp only [show 2 * b - 2 * (b - 1) ≠ 0 by omega, ↓reduceDIte]
    rw [show ∀ T : 𝕜, q ^ (∑ i : Fin (2 * (b - 1)), (N₁ i + 1).choose 2) * T /
          TauCeti.qPochhammer q q (N₁ ⟨0, by omega⟩) *
          (∏ j : Fin (2 * (b - 1) - 1), QAnalogue.qBinom q
            (N₁ ⟨j.1, by omega⟩ + if j.1 + 1 = b - 1 then 1 else 0) (N₁ ⟨j.1 + 1, by omega⟩)) =
        (q ^ (∑ i : Fin (2 * (b - 1)), (N₁ i + 1).choose 2) /
          TauCeti.qPochhammer q q (N₁ ⟨0, by omega⟩) *
          ∏ j : Fin (2 * (b - 1) - 1), QAnalogue.qBinom q
            (N₁ ⟨j.1, by omega⟩ + if j.1 + 1 = b - 1 then 1 else 0) (N₁ ⟨j.1 + 1, by omega⟩)) * T
      from fun _ ↦ by ring, ← tsum_mul_left]
    refine tsum_congr fun N₂ ↦ ?_
    have hlast : splitFin hab (N₁, N₂) ⟨2 * b - 1, by omega⟩ =
        N₂ ⟨2 * b - 2 * (b - 1) - 1, by omega⟩ :=
      (splitFin_ge hab N₁ N₂ (by dsimp; omega)).trans (congrArg N₂ (Fin.ext (by dsimp; omega)))
    have hexp : Eih (splitFin hab (N₁, N₂)) = (∑ i : Fin (2 * (b - 1)), (N₁ i + 1).choose 2) +
        ∑ j : Fin (2 * b - 2 * (b - 1)),
          (N₂ j + if (2 * (b - 1) + j.1) % 2 = 0 then 1 else 0).choose 2 := by
      dsimp only [Eih]; rw [sum_fin_split hab, hlast,
        show (∑ i : Fin (2 * (b - 1)), (splitFin hab (N₁, N₂) ⟨i.1, by omega⟩ + 1).choose 2) =
          ∑ i : Fin (2 * (b - 1)), (N₁ i + 1).choose 2 from
          Finset.sum_congr rfl fun i _ ↦ by rw [splitFin_lt hab N₁ N₂ i.2],
        show (∑ j : Fin (2 * b - 2 * (b - 1)),
            (splitFin hab (N₁, N₂) ⟨2 * (b - 1) + j.1, by omega⟩ + 1).choose 2) =
          ∑ j : Fin (2 * b - 2 * (b - 1)), (N₂ j + 1).choose 2 from
          Finset.sum_congr rfl fun j _ ↦ by rw [splitFin_ge hab N₁ N₂ (by dsimp; omega)]; simp]
      let e2 := finCongr (by omega : 2 * b - 2 * (b - 1) = 2)
      rw [← e2.symm.sum_comp, ← e2.symm.sum_comp, Fin.sum_univ_two, Fin.sum_univ_two]
      dsimp only [e2, finCongr_symm_apply, Fin.val_cast, Fin.isValue, Fin.val_zero, Fin.val_one,
        Nat.add_zero]
      have hidx : (⟨2 * b - 2 * (b - 1) - 1, by omega⟩ : Fin (2 * b - 2 * (b - 1))) =
          Fin.cast (by omega) (1 : Fin 2) := Fin.ext (by simp; omega)
      simp only [show (2 * (b - 1)) % 2 = 0 by omega, show (2 * (b - 1) + 1) % 2 ≠ 0 by omega,
        ↓reduceIte, add_zero, hidx]
      rw [choose_two_succ_eq (N₂ (Fin.cast (by omega) (1 : Fin 2)))]; omega
    have hprod := splitFin_prod_qBinom (show 1 ≤ 2 * (b - 1) by omega)
      (show 2 * (b - 1) < 2 * b by omega) q (fun j ↦ if j.1 + 1 = b - 1 then 1 else 0)
      (fun j hj ↦ by simp [show j.1 + 1 ≠ b - 1 by omega]) N₁ N₂
    rw [hexp, pow_add, splitFin_lt hab N₁ N₂ (show (⟨0, by omega⟩ : Fin (2 * b)).1 < 2 * (b - 1)
      by dsimp; omega), hlast, hprod]; ring
  have hRHS_sub : (∑' N, gIh N) - (∑' N, gAux N) =
      multisumS (by omega) q (fun n ↦ F (n + 1)) (kTop (b - 1)) -
        multisumS (by omega) q (fun n ↦ F (n + 1)) (kTop (b - 2)) := by
    have hgIh_sum : Summable gIh := (summable_norm_multisum_gen (by omega) hq hF _
      fun N ↦ (hEih N).1).of_norm
    have hgAux_sum : Summable gAux := (summable_norm_multisum_gen (by omega) hq hF _
      (choose_two_zero_le_sum_succ _)).of_norm
    have hgT1 : Summable (gTop (b - 1)) :=
      (summable_norm_multisumS (by omega) hq (exists_exp_bound_succ hF) _).of_norm
    have hgT2 : Summable (gTop (b - 2)) :=
      (summable_norm_multisumS (by omega) hq (exists_exp_bound_succ hF) _).of_norm
    obtain ⟨_, hh_tsum⟩ := summable_and_tsum_shiftInterval (b - 1) (2 * b)
      (h := fun N ↦ gIh N - gAux N) (hgT1.sub hgT2)
      (fun N ⟨i, _, _, hi0⟩ ↦ by
        by_cases htop : N ⟨2 * b - 1, by omega⟩ = 0
        · have heqE : Eih N = ∑ r : Fin (2 * b), (N r + 1).choose 2 := by
            have := (hEih N).2; omega
          dsimp only [gIh, gAux]; rw [heqE, sub_self]
        · obtain ⟨s, _, _, hslt⟩ := exists_lt_succ_of_lt
            (fun r ↦ if hr : r < 2 * b then N ⟨r, hr⟩ else 0) (show i.1 ≤ 2 * b - 1 by omega)
            (by simp [i.2, hi0, show 2 * b - 1 < 2 * b by omega]; omega)
          have hbin : qbAux N ⟨s, by omega⟩ = 0 := by
            dsimp only [qbAux]; simp only [show s + 1 ≠ b - 1 by omega, ↓reduceIte, add_zero]
            exact QAnalogue.qBinom_eq_zero_of_lt q
              (by simpa [show s < 2 * b by omega, show s + 1 < 2 * b by omega] using hslt)
          dsimp only [gIh, gAux]
          rw [Finset.prod_eq_zero (Finset.mem_univ ⟨s, by omega⟩) hbin]; ring)
      (fun M ↦ by
        set N := shiftInterval (b - 1) (2 * b) M
        have hNlast : N ⟨2 * b - 1, by omega⟩ = M ⟨2 * b - 1, by omega⟩ + 1 := by
          simp [N, shiftInterval, show b - 1 ≤ 2 * b - 1 by omega, show 2 * b - 1 < 2 * b by omega]
        have hdiff_N : gIh N - gAux N = q ^ Eih N * (1 - q ^ (M ⟨2 * b - 1, by omega⟩ + 1)) *
            F (M ⟨2 * b - 1, by omega⟩ + 1) / TauCeti.qPochhammer q q (M ⟨0, by omega⟩) *
            ∏ j : Fin (2 * b - 1), qbAux N j := by
          dsimp only [gIh, gAux]; rw [← (hEih N).2, pow_add,
            show N ⟨0, by omega⟩ = M ⟨0, by omega⟩ by
              simp [N, shiftInterval, show ¬ (b - 1 ≤ 0) by omega], hNlast]; ring
        have hprod_M : (1 - q ^ (M ⟨2 * b - 1, by omega⟩ + 1)) *
              (∏ j : Fin (2 * b - 1), qbAux N j) =
            (1 - q ^ (M ⟨b - 2, by omega⟩ + 1)) * ∏ j : Fin (2 * b - 1), qb0 M j := by
          rw [prod_fin_split (show b - 2 ≤ 2 * b - 1 by omega),
            prod_fin_split (show b - 2 ≤ 2 * b - 1 by omega)]
          have hpre : (∏ j : Fin (b - 2), qbAux N ⟨j.1, by omega⟩) =
              ∏ j : Fin (b - 2), qb0 M ⟨j.1, by omega⟩ := Finset.prod_congr rfl fun j _ ↦ by
            dsimp only [qbAux, qb0, N, shiftInterval]
            simp [show ¬ (b - 1 ≤ j.1) by omega, show ¬ (b - 1 ≤ j.1 + 1) by omega,
              show j.1 + 1 ≠ b - 1 by omega]
          let r0 := 2 * b - 1 - (b - 2)
          let v : ℕ → ℕ := fun s ↦ if hs : b - 2 + s < 2 * b then M ⟨b - 2 + s, hs⟩ else 0
          have hv : ∀ (s idx : ℕ) (hidx : idx < 2 * b), b - 2 + s = idx → v s = M ⟨idx, hidx⟩ := by
            rintro s _ hidx rfl; simp [v, hidx]
          have hsuf1 : (∏ k : Fin r0, qbAux N ⟨b - 2 + k.1, by omega⟩) =
              ∏ s ∈ Finset.range r0, QAnalogue.qBinom q (v s + 1) (v (s + 1) + 1) := by
            rw [← Fin.prod_univ_eq_prod_range]; refine Finset.prod_congr rfl fun k _ ↦ ?_
            rw [hv k.1 (b - 2 + k.1) (by omega) rfl,
              hv (k.1 + 1) (b - 2 + k.1 + 1) (by omega) (by omega)]
            dsimp only [qbAux]; congr 1 <;> (dsimp only [N, shiftInterval]; split_ifs <;> omega)
          have hsuf2 : (∏ s ∈ Finset.range r0, QAnalogue.qBinom q (v s) (v (s + 1))) =
              ∏ k : Fin r0, qb0 M ⟨b - 2 + k.1, by omega⟩ := by
            rw [← Fin.prod_univ_eq_prod_range]; exact Finset.prod_congr rfl fun k _ ↦ by
              rw [hv k.1 (b - 2 + k.1) (by omega) rfl,
                hv (k.1 + 1) (b - 2 + k.1 + 1) (by omega) (by omega)]
          rw [hpre, hsuf1, (hv r0 (2 * b - 1) (by omega) (by omega)).symm,
            show (1 - q ^ (v r0 + 1)) * ((∏ j : Fin (b - 2), qb0 M ⟨j.1, by omega⟩) *
                ∏ s ∈ Finset.range r0, QAnalogue.qBinom q (v s + 1) (v (s + 1) + 1)) =
              (∏ j : Fin (b - 2), qb0 M ⟨j.1, by omega⟩) * ((1 - q ^ (v r0 + 1)) *
                ∏ s ∈ Finset.range r0, QAnalogue.qBinom q (v s + 1) (v (s + 1) + 1)) by ring,
            one_sub_pow_mul_prod_qBinom_succ, hsuf2, hv 0 (b - 2) (by omega) (by omega)]; ring
        have hE1 : Eih N = ∑ i : Fin (2 * b), (M i + kTop (b - 1) i).choose 2 := by
          let i₁ : Fin (2 * b) := ⟨2 * b - 1, by omega⟩
          dsimp only [Eih]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
            ← Finset.add_sum_erase _ (fun i : Fin (2 * b) ↦ (M i + kTop (b - 1) i).choose 2)
              (Finset.mem_univ i₁),
            show (N i₁ + 1).choose 2 = (M i₁ + 1).choose 2 + (M i₁ + 1) by
              change (N ⟨2 * b - 1, by omega⟩ + 1).choose 2 = _; rw [hNlast, choose_two_succ_eq],
            hNlast, show (M i₁ + kTop (b - 1) i₁).choose 2 = (M i₁ + 1).choose 2 by simp [kTop, i₁],
            show (∑ i ∈ Finset.univ.erase i₁, (N i + 1).choose 2) =
                ∑ i ∈ Finset.univ.erase i₁, (M i + kTop (b - 1) i).choose 2 from
              Finset.sum_congr rfl fun i hi ↦ by
                have hne : i.1 ≠ 2 * b - 1 := fun h ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h)
                refine congrArg (fun x : ℕ ↦ x.choose 2) ?_
                dsimp only [N, shiftInterval, kTop]; split_ifs <;> omega]
          dsimp only [i₁]; omega
        have hE2 : Eih N + (M ⟨b - 2, by omega⟩ + 1) =
            ∑ i : Fin (2 * b), (M i + kTop (b - 2) i).choose 2 := by
          rw [hE1]; let i₂ : Fin (2 * b) := ⟨b - 2, by omega⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₂),
            ← Finset.add_sum_erase _ (fun i : Fin (2 * b) ↦ (M i + kTop (b - 2) i).choose 2)
              (Finset.mem_univ i₂),
            show (M i₂ + kTop (b - 1) i₂).choose 2 = (M i₂ + 1).choose 2 by
              simp [kTop, i₂, show ¬ (b - 1 ≤ b - 2) by omega],
            show (M i₂ + kTop (b - 2) i₂).choose 2 = (M i₂ + 1).choose 2 + (M i₂ + 1) by
              simp [kTop, i₂, show b - 2 < 2 * b - 1 by omega, ← choose_two_succ_eq],
            show (∑ i ∈ Finset.univ.erase i₂, (M i + kTop (b - 1) i).choose 2) =
                ∑ i ∈ Finset.univ.erase i₂, (M i + kTop (b - 2) i).choose 2 from
              Finset.sum_congr rfl fun i hi ↦ by
                have hne : i.1 ≠ b - 2 := fun h ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h)
                refine congrArg (fun x ↦ (M i + x).choose 2) ?_
                dsimp only [kTop]; split_ifs <;> omega]
          dsimp only [i₂]; omega
        rw [hdiff_N, show q ^ Eih N * (1 - q ^ (M ⟨2 * b - 1, by omega⟩ + 1)) *
              F (M ⟨2 * b - 1, by omega⟩ + 1) / TauCeti.qPochhammer q q (M ⟨0, by omega⟩) *
              (∏ j : Fin (2 * b - 1), qbAux N j) =
            q ^ Eih N * F (M ⟨2 * b - 1, by omega⟩ + 1) /
              TauCeti.qPochhammer q q (M ⟨0, by omega⟩) *
              ((1 - q ^ (M ⟨2 * b - 1, by omega⟩ + 1)) * ∏ j : Fin (2 * b - 1), qbAux N j) by ring,
          hprod_M]
        dsimp only [gTop]; rw [← hE1, ← hE2, pow_add]; ring)
    change (∑' N, gIh N) - (∑' N, gAux N) = _
    rw [← hgIh_sum.tsum_sub hgAux_sum, hh_tsum, hgT1.tsum_sub hgT2, multisumS_def, multisumS_def]
  rw [hRHS_ih]; linear_combination hLHS_sub - hRHS_sub

/-- Elimination of the middle $+1$ shift in a $2a$-fold $q$-binomial multisum ($a \ge 1$,
$\lVert q \rVert < 1$) for any exponentially bounded sequence $F$. -/
theorem multisum_two_mul_transform {a : ℕ} (ha : 1 ≤ a) {q : 𝕜} (hq : ‖q‖ < 1)
    {F : ℕ → 𝕜} (hF : ∃ C R : ℝ, ∀ n : ℕ, ‖F n‖ ≤ C * R ^ n) :
    (∑' N : Fin (2 * a) → ℕ,
        q ^ (∑ i : Fin (2 * a), (N i + 1).choose 2) * F (N ⟨2 * a - 1, by omega⟩) /
          TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
          ∏ j : Fin (2 * a - 1),
            QAnalogue.qBinom q (N ⟨j.1, by omega⟩ + if j.1 + 1 = a then 1 else 0)
              (N ⟨j.1 + 1, by omega⟩)) =
      ∑' N : Fin (2 * a) → ℕ,
        q ^ ((∑ i : Fin (2 * a), (N i + 1).choose 2) -
            ∑ r : Fin a, N ⟨2 * r.1 + 1, by omega⟩) * F (N ⟨2 * a - 1, by omega⟩) /
          TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
          ∏ j : Fin (2 * a - 1),
            QAnalogue.qBinom q (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩) := by
  suffices ∀ (c : ℕ) (hc : 1 ≤ c) {F' : ℕ → 𝕜}, (∃ C R : ℝ, ∀ n : ℕ, ‖F' n‖ ≤ C * R ^ n) →
      (∑' N : Fin (2 * c) → ℕ, q ^ (∑ i : Fin (2 * c), (N i + 1).choose 2) *
          F' (N ⟨2 * c - 1, by omega⟩) / TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
          ∏ j : Fin (2 * c - 1), QAnalogue.qBinom q
            (N ⟨j.1, by omega⟩ + if j.1 + 1 = c then 1 else 0) (N ⟨j.1 + 1, by omega⟩)) =
        multisumS (by omega : 1 ≤ 2 * c) q F'
          (fun i : Fin (2 * c) ↦ if i.1 % 2 = 0 then 1 else 0) by
    rw [this a ha hF, multisumS_def]; exact tsum_congr fun N ↦ by rw [even_odd_choose_two_sum]
  intro c hc; induction c, hc using Nat.le_induction with
  | base => exact fun hF' ↦ multisum_two_mul_base hq hF'
  | succ d _ ih =>
    exact fun hF' ↦ multisum_two_mul_step (b := d + 1) (by omega) hq (fun hF'' ↦ ih hF'') hF'

end AnalyticSummability

end Papers.arxiv_2209_07713
