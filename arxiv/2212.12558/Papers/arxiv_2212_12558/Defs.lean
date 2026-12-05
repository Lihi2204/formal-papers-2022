module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Daniel Bancal, Pavel Sekatski, "Simple
   Buehler-optimal confidence intervals on the average success probability of independent
   Bernoulli trials", arXiv:2212.12558v1, https://arxiv.org/abs/2212.12558v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Max

/-!
# Definitions for Buehler-Optimal Poisson-Binomial Confidence Intervals

Core functions and estimators from Bancal and Sekatski (2022), *Simple Buehler-optimal confidence
intervals on the average success probability of independent Bernoulli trials* (`arXiv:2212.12558`),
expressed directly in terms of `TauCeti.regularizedIncompleteBeta` and
`TauCeti.inverseRegularizedIncompleteBeta`.

## Main declarations

- `Papers.«arxiv-2212.12558».qElem` and `Papers.«arxiv-2212.12558».qMax`: the discrete
  family `Q_n(c, p, s)` and its maximum `Q_n(c, p)` over `0 ≤ s ≤ c` (`\label{eq:defQs}`,
  `\label{eq:defQ}`).
- `Papers.«arxiv-2212.12558».fBound`: the Hoeffding cumulative distribution bound `f_{\bar q}(d, n)`
  (`\label{eq:deff}`).
- `Papers.«arxiv-2212.12558».alphaDag` and `Papers.«arxiv-2212.12558».alphaStar`: the boundary
  confidence thresholds `\alpha^\dagger(d, n)` and `\alpha^*(k, n)` (`\label{def:alphaStar}`,
  `\label{eq:alpha_dag_c}`).
- `Papers.«arxiv-2212.12558».sElem` and `Papers.«arxiv-2212.12558».sMax`: the inverse family
  `S_n(c, \alpha, s)` and its maximum `S_n(c, \alpha)` (`\label{eq:defT}`).
- `Papers.«arxiv-2212.12558».fTilde` and `Papers.«arxiv-2212.12558».qHatF`: the extended inverse
  `\tilde f_\alpha(d, n)` and Buehler-optimal lower confidence bound `\hat q^f_\alpha(k, n)`
  (`\label{eq:defftilde}`).
- `Papers.«arxiv-2212.12558».gBound`, `Papers.«arxiv-2212.12558».gInv`,
  `Papers.«arxiv-2212.12558».gTildeInv`, and `Papers.«arxiv-2212.12558».qHatG`: the linearized
  bound `g_{\bar q}(d, n)`, its inverse `g^{-1}_\alpha(d, n)`, extended inverse
  `\tilde g^{-1}_\alpha(d, n)`, and explicit estimator `\hat q^g_\alpha(k, n)`
  (`\label{eq:qhatg}`, `\label{eq:defgg}`, `\label{eq:defgtilde}`).
- `Papers.«arxiv-2212.12558».qHatZero`, `Papers.«arxiv-2212.12558».qHatOne`, and
  `Papers.«arxiv-2212.12558».qHatH`: the Clopper–Pearson, shifted Clopper–Pearson, and Hoeffding
  (1963) comparison statistics `\hat q^0_\alpha`, `\hat q^1_\alpha`, and `\hat q^H`
  (`\label{eq:Hoeffding}`, `\label{eq:MunichBound}`).

## Source correspondence

From `main.tex` (`arXiv:2212.12558`):
- Section 1 (`\label{eq:Hoeffding}`, `\label{eq:qhatg}`, `\label{def:alphaStar}`): `qHatH`, `qHatG`,
  `alphaStar`.
- Section 2 (`\label{eq:deff}`, `\label{eq:defQs}`, `\label{eq:defQ}`, `\label{eq:alpha_dag_c}`,
  `\label{eq:defT}`, `\label{eq:defftilde}`): `fBound`, `qElem`, `qMax`, `alphaDag`, `sElem`,
  `sMax`, `fTilde`.
- Section 3: `qHatF`.
- Section 4 (`\label{eq:MunichBound}`): `qHatZero`, `qHatOne`.
- Section 5 (`\label{eq:defgg}`, `\label{eq:defgtilde}`): `gBound`, `gInv`, `gTildeInv`.

-/

public section

namespace Papers.arxiv_2212_12558

/-! ### Hoeffding cumulative bound and discrete maximization -/

/-- The single-parameter family `Q_n(c, p, s) = 1 - I_{(np - s)/(n - s)}(c - s + 1, n - c)`
entering Hoeffding's Poisson-binomial cumulative distribution bound (`\label{eq:defQs}`). -/
noncomputable def qElem (n : ℕ) (c s : ℤ) (p : ℝ) : ℝ :=
  1 - TauCeti.regularizedIncompleteBeta ((c : ℝ) - s + 1) ((n : ℝ) - c)
    (((n : ℝ) * p - s) / ((n : ℝ) - s))

/-- Definitional unfolding of `qElem`. -/
lemma qElem_def (n : ℕ) (c s : ℤ) (p : ℝ) :
    qElem n c s p =
      1 - TauCeti.regularizedIncompleteBeta ((c : ℝ) - s + 1) ((n : ℝ) - c)
        (((n : ℝ) * p - s) / ((n : ℝ) - s)) := by
  rw [qElem]

/-- `0 ≤ qElem n c s p` everywhere. -/
lemma qElem_nonneg (n : ℕ) (c s : ℤ) (p : ℝ) : 0 ≤ qElem n c s p := by
  rw [qElem_def]
  linarith [TauCeti.regularizedIncompleteBeta_le_one ((c : ℝ) - s + 1) ((n : ℝ) - c)
    (((n : ℝ) * p - s) / ((n : ℝ) - s))]

/-- `qElem n c s p ≤ 1` everywhere. -/
lemma qElem_le_one (n : ℕ) (c s : ℤ) (p : ℝ) : qElem n c s p ≤ 1 := by
  rw [qElem_def]
  linarith [TauCeti.regularizedIncompleteBeta_nonneg ((c : ℝ) - s + 1) ((n : ℝ) - c)
    (((n : ℝ) * p - s) / ((n : ℝ) - s))]

/-- At `s = 0` and `c = n - d - 1` with `0 ≤ d ≤ n - 1`, `Q_n(n - d - 1, 1 - q, 0)` equals
`I_q(d + 1, n - d)`. -/
@[simp]
lemma qElem_zero_sub_one {n : ℕ} {d : ℤ} (hd0 : 0 ≤ d) (hdn : d ≤ (n : ℤ) - 1) (q : ℝ) :
    qElem n ((n : ℤ) - d - 1) 0 (1 - q) =
      TauCeti.regularizedIncompleteBeta ((d : ℝ) + 1) ((n : ℝ) - d) q := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ (n : ℤ) by omega)
    linarith
  have ha : (0 : ℝ) < (d : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd0
    linarith
  have hb : (0 : ℝ) < (n : ℝ) - d := by
    have : (d : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hdn
    linarith
  have hcast : (((n : ℤ) - d - 1 : ℤ) : ℝ) = (n : ℝ) - d - 1 := by push_cast; ring
  have harg : (((n : ℝ) * (1 - q) - (0 : ℤ)) / ((n : ℝ) - (0 : ℤ))) = 1 - q := by
    push_cast
    field_simp [hn0]
    ring
  rw [qElem_def, hcast, harg]
  have h1 : (n : ℝ) - d - 1 - (0 : ℤ) + 1 = (n : ℝ) - d := by push_cast; ring
  have h2 : (n : ℝ) - ((n : ℝ) - d - 1) = (d : ℝ) + 1 := by ring
  rw [h1, h2, TauCeti.regularizedIncompleteBeta_symm ha hb q]

/-- The discrete maximum `Q_n(c, p) = max_{0 ≤ s ≤ c, s ∈ ℤ} Q_n(c, p, s)` (`\label{eq:defQ}`),
defaulting to `0` when `c < 0`. -/
noncomputable def qMax (n : ℕ) (c : ℤ) (p : ℝ) : ℝ :=
  if hc : 0 ≤ c then
    ((Finset.Icc (0 : ℤ) c).image (fun s ↦ qElem n c s p)).max'
      (Finset.image_nonempty.mpr (Finset.nonempty_Icc.mpr hc))
  else 0

/-- Definitional unfolding of `qMax` for `0 ≤ c`. -/
lemma qMax_def_of_nonneg (n : ℕ) {c : ℤ} (hc : 0 ≤ c) (p : ℝ) :
    qMax n c p =
      ((Finset.Icc (0 : ℤ) c).image (fun s ↦ qElem n c s p)).max'
        (Finset.image_nonempty.mpr (Finset.nonempty_Icc.mpr hc)) := by
  simp [qMax, hc]

/-- Every term `qElem n c s p` with `0 ≤ s ≤ c` is bounded above by `qMax n c p`. -/
lemma qElem_le_qMax (n : ℕ) {c s : ℤ} (hs0 : 0 ≤ s) (hsc : s ≤ c) (p : ℝ) :
    qElem n c s p ≤ qMax n c p := by
  have hc : 0 ≤ c := hs0.trans hsc
  rw [qMax_def_of_nonneg n hc p]
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨s, Finset.mem_Icc.mpr ⟨hs0, hsc⟩, rfl⟩

/-- `qMax n c p` is bounded above by `y` iff `qElem n c s p ≤ y` for all `0 ≤ s ≤ c`. -/
lemma qMax_le_iff (n : ℕ) {c : ℤ} (hc : 0 ≤ c) (p y : ℝ) :
    qMax n c p ≤ y ↔ ∀ s : ℤ, 0 ≤ s → s ≤ c → qElem n c s p ≤ y := by
  rw [qMax_def_of_nonneg n hc p, Finset.max'_le_iff]
  simp only [Finset.mem_image, Finset.mem_Icc, forall_exists_index, and_imp]
  constructor
  · intro h s hs0 hsc
    exact h _ s hs0 hsc rfl
  · intro h _ (s : ℤ) hs0 hsc rfl
    exact h s hs0 hsc

/-- For `0 ≤ c`, the maximum `qMax n c p` is attained at some integer `0 ≤ s ≤ c`. -/
lemma exists_qMax_eq (n : ℕ) {c : ℤ} (hc : 0 ≤ c) (p : ℝ) :
    ∃ s : ℤ, 0 ≤ s ∧ s ≤ c ∧ qMax n c p = qElem n c s p := by
  rw [qMax_def_of_nonneg n hc p]
  have hmem := Finset.max'_mem
    ((Finset.Icc (0 : ℤ) c).image (fun s ↦ qElem n c s p))
    (Finset.image_nonempty.mpr (Finset.nonempty_Icc.mpr hc))
  rcases Finset.mem_image.mp hmem with ⟨s, hs, hsq⟩
  rcases Finset.mem_Icc.mp hs with ⟨hs0, hsc⟩
  exact ⟨s, hs0, hsc, hsq.symm⟩

/-- `0 ≤ qMax n c p` everywhere. -/
lemma qMax_nonneg (n : ℕ) (c : ℤ) (p : ℝ) : 0 ≤ qMax n c p := by
  by_cases hc : 0 ≤ c
  · exact (qElem_nonneg n c 0 p).trans (qElem_le_qMax n le_rfl hc p)
  · simp [qMax, hc]

/-- `qMax n c p ≤ 1` everywhere. -/
lemma qMax_le_one (n : ℕ) (c : ℤ) (p : ℝ) : qMax n c p ≤ 1 := by
  by_cases hc : 0 ≤ c
  · rw [qMax_le_iff n hc]
    intro s _ _
    exact qElem_le_one n c s p
  · simp [qMax, hc]

/-- Hoeffding's upper bound `f_{\bar q}(d, n)` on the complementary Poisson-binomial cumulative
distribution (`\label{eq:deff}`). -/
noncomputable def fBound (q : ℝ) (d : ℤ) (n : ℕ) : ℝ :=
  if (d : ℝ) ≤ (n : ℝ) * q - 1 then 1
  else if (d : ℝ) < (n : ℝ) * q then qMax n ((n : ℤ) - d - 1) (1 - q)
  else TauCeti.regularizedIncompleteBeta ((d : ℝ) + 1) ((n : ℝ) - d) q

/-- Definitional unfolding of `fBound`. -/
lemma fBound_def (q : ℝ) (d : ℤ) (n : ℕ) :
    fBound q d n =
      if (d : ℝ) ≤ (n : ℝ) * q - 1 then 1
      else if (d : ℝ) < (n : ℝ) * q then qMax n ((n : ℤ) - d - 1) (1 - q)
      else TauCeti.regularizedIncompleteBeta ((d : ℝ) + 1) ((n : ℝ) - d) q := by
  rw [fBound]

/-- When `d ≤ n * q - 1`, `fBound q d n = 1`. -/
@[simp]
lemma fBound_of_le {q : ℝ} {d : ℤ} {n : ℕ} (h : (d : ℝ) ≤ (n : ℝ) * q - 1) :
    fBound q d n = 1 := by
  simp [fBound, h]

/-- When `n * q - 1 < d < n * q`, `fBound q d n = qMax n (n - d - 1) (1 - q)`. -/
lemma fBound_of_lt {q : ℝ} {d : ℤ} {n : ℕ} (h1 : (n : ℝ) * q - 1 < (d : ℝ))
    (h2 : (d : ℝ) < (n : ℝ) * q) :
    fBound q d n = qMax n ((n : ℤ) - d - 1) (1 - q) := by
  have h1' : ¬ ((d : ℝ) ≤ (n : ℝ) * q - 1) := not_le.mpr h1
  simp [fBound, h1', h2]

/-- At `d = -1` and `0 ≤ q`, `fBound q (-1) n = 1`. -/
@[simp]
lemma fBound_neg_one {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    fBound q (-1) n = 1 := by
  apply fBound_of_le
  have hnq : 0 ≤ (n : ℝ) * q := mul_nonneg (Nat.cast_nonneg n) hq
  push_cast
  linarith

/-- When `n * q ≤ d`, `fBound q d n = I_q(d + 1, n - d)`. -/
@[simp]
lemma fBound_of_ge {q : ℝ} {d : ℤ} {n : ℕ} (h : (n : ℝ) * q ≤ (d : ℝ)) :
    fBound q d n = TauCeti.regularizedIncompleteBeta ((d : ℝ) + 1) ((n : ℝ) - d) q := by
  have h1 : ¬ ((d : ℝ) ≤ (n : ℝ) * q - 1) := by linarith
  have h2 : ¬ ((d : ℝ) < (n : ℝ) * q) := not_lt.mpr h
  simp [fBound, h1, h2]

/-- At `d = n` and `q ≤ 1`, `fBound q n n = 0`. -/
@[simp]
lemma fBound_self {q : ℝ} (hq : q ≤ 1) (n : ℕ) :
    fBound q n n = 0 := by
  rw [fBound_of_ge (mul_le_of_le_one_right (Nat.cast_nonneg n) hq)]
  push_cast
  rw [sub_self]
  exact TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos_right le_rfl _ _

/-- `0 ≤ fBound q d n` everywhere. -/
lemma fBound_nonneg (q : ℝ) (d : ℤ) (n : ℕ) : 0 ≤ fBound q d n := by
  rw [fBound_def]
  split_ifs
  · exact zero_le_one
  · exact qMax_nonneg n ((n : ℤ) - d - 1) (1 - q)
  · exact TauCeti.regularizedIncompleteBeta_nonneg _ _ _

/-- `fBound q d n ≤ 1` everywhere. -/
lemma fBound_le_one (q : ℝ) (d : ℤ) (n : ℕ) : fBound q d n ≤ 1 := by
  rw [fBound_def]
  split_ifs
  · exact le_rfl
  · exact qMax_le_one n ((n : ℤ) - d - 1) (1 - q)
  · exact TauCeti.regularizedIncompleteBeta_le_one _ _ _

/-! ### Boundary thresholds, inverse family, and Buehler-optimal estimator -/

/-- The regime-switching threshold `\alpha^\dagger(d, n) = I_{d/n}(d + 1, n - d)` separating the
binomial and interior Poisson-binomial regimes. -/
noncomputable def alphaDag (d : ℤ) (n : ℕ) : ℝ :=
  TauCeti.regularizedIncompleteBeta ((d : ℝ) + 1) ((n : ℝ) - d) ((d : ℝ) / (n : ℝ))

/-- Definitional unfolding of `alphaDag`. -/
lemma alphaDag_def (d : ℤ) (n : ℕ) :
    alphaDag d n =
      TauCeti.regularizedIncompleteBeta ((d : ℝ) + 1) ((n : ℝ) - d) ((d : ℝ) / (n : ℝ)) := by
  rw [alphaDag]

/-- `0 ≤ alphaDag d n` everywhere. -/
lemma alphaDag_nonneg (d : ℤ) (n : ℕ) : 0 ≤ alphaDag d n :=
  TauCeti.regularizedIncompleteBeta_nonneg _ _ _

/-- For `1 ≤ n` and `0 ≤ d ≤ n - 1`, `alphaDag d n < 1`. -/
lemma alphaDag_lt_one {n : ℕ} (hn : 1 ≤ n) {d : ℤ} (hd0 : 0 ≤ d) (hdn : d ≤ (n : ℤ) - 1) :
    alphaDag d n < 1 := by
  have ha : (0 : ℝ) < (d : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd0
    linarith
  have hb : (0 : ℝ) < (n : ℝ) - d := by
    have : (d : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hdn
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx : (d : ℝ) / (n : ℝ) < 1 := by
    rw [div_lt_one hn_pos]
    have : (d : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hdn
    linarith
  rw [alphaDag_def, TauCeti.regularizedIncompleteBeta_lt_one_iff ha hb]
  exact hx

/-- For `1 ≤ n` and `0 ≤ d ≤ n - 1`, `0 < alphaDag d n ↔ 0 < d`. -/
lemma alphaDag_pos_iff {n : ℕ} (hn : 1 ≤ n) {d : ℤ} (hd0 : 0 ≤ d) (hdn : d ≤ (n : ℤ) - 1) :
    0 < alphaDag d n ↔ 0 < d := by
  have ha : (0 : ℝ) < (d : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd0
    linarith
  have hb : (0 : ℝ) < (n : ℝ) - d := by
    have : (d : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hdn
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [alphaDag_def, TauCeti.regularizedIncompleteBeta_pos_iff ha hb,
    div_pos_iff_of_pos_right hn_pos]
  exact Int.cast_pos

/-- At `d = 0`, `alphaDag 0 n = 0`. -/
@[simp]
lemma alphaDag_zero (n : ℕ) : alphaDag 0 n = 0 := by
  rw [alphaDag_def]
  simp only [Int.cast_zero, zero_add, sub_zero, zero_div]
  exact TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos one_ne_zero _ le_rfl

/-- Alternative form of `\alpha^\dagger` in terms of `c = n - d - 1` (`\label{eq:alpha_dag_c}`). -/
lemma alphaDag_sub_one_sub {n : ℕ} (hn : 1 ≤ n) {c : ℤ} (hc0 : 0 ≤ c) (hcn : c ≤ (n : ℤ) - 1) :
    alphaDag ((n : ℤ) - c - 1) n =
      1 - TauCeti.regularizedIncompleteBeta ((c : ℝ) + 1) ((n : ℝ) - c)
        (((c : ℝ) + 1) / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have ha : (0 : ℝ) < (c : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc0
    linarith
  have hb : (0 : ℝ) < (n : ℝ) - c := by
    have : (c : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hcn
    linarith
  rw [alphaDag_def]
  have h1 : (((n : ℤ) - c - 1 : ℤ) : ℝ) + 1 = (n : ℝ) - c := by push_cast; ring
  have h2 : (n : ℝ) - (((n : ℤ) - c - 1 : ℤ) : ℝ) = (c : ℝ) + 1 := by push_cast; ring
  have h3 : (((n : ℤ) - c - 1 : ℤ) : ℝ) / (n : ℝ) = 1 - ((c : ℝ) + 1) / (n : ℝ) := by
    push_cast
    field_simp [hn0]
    ring
  rw [h1, h2, h3, TauCeti.regularizedIncompleteBeta_symm hb ha, sub_sub_cancel]

/-- The sample-level threshold `\alpha^*(k, n) = I_{(k - 1)/n}(k, n - k + 1)`
(`\label{def:alphaStar}`). -/
noncomputable def alphaStar (k n : ℕ) : ℝ :=
  TauCeti.regularizedIncompleteBeta (k : ℝ) ((n : ℝ) - k + 1) (((k : ℝ) - 1) / (n : ℝ))

/-- Definitional unfolding of `alphaStar`. -/
lemma alphaStar_def (k n : ℕ) :
    alphaStar k n =
      TauCeti.regularizedIncompleteBeta (k : ℝ) ((n : ℝ) - k + 1) (((k : ℝ) - 1) / (n : ℝ)) := by
  rw [alphaStar]

/-- Identity `alphaStar k n = alphaDag (k - 1) n`. -/
lemma alphaStar_eq_alphaDag (k n : ℕ) :
    alphaStar k n = alphaDag ((k : ℤ) - 1) n := by
  rw [alphaStar_def, alphaDag_def]
  have hkcast : (((k : ℤ) - 1 : ℤ) : ℝ) = (k : ℝ) - 1 := by push_cast; ring
  rw [hkcast]
  congr 1 <;> ring

/-- `0 ≤ alphaStar k n` everywhere. -/
lemma alphaStar_nonneg (k n : ℕ) : 0 ≤ alphaStar k n := by
  rw [alphaStar_eq_alphaDag]
  exact alphaDag_nonneg _ _

/-- For `1 ≤ k ≤ n`, `alphaStar k n < 1`. -/
lemma alphaStar_lt_one {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : alphaStar k n < 1 := by
  rw [alphaStar_eq_alphaDag]
  exact alphaDag_lt_one (by omega) (by omega) (by omega)

/-- At `k = 1`, `alphaStar 1 n = 0`. -/
@[simp]
lemma alphaStar_one (n : ℕ) : alphaStar 1 n = 0 := by
  rw [alphaStar_eq_alphaDag]
  simp

/-- The single-parameter inverse family `S_n(c, \alpha, s)` (`\label{eq:defT}`), with endpoint
convention `I^{-1}_1(a, b) = 1` when `α ≤ 0`. -/
noncomputable def sElem (n : ℕ) (c s : ℤ) (α : ℝ) : ℝ :=
  ((s : ℝ) + ((n : ℝ) - s) *
    (if α ≤ 0 then 1
     else TauCeti.inverseRegularizedIncompleteBeta ((c : ℝ) - s + 1) ((n : ℝ) - c) (1 - α))) /
    (n : ℝ)

/-- Definitional unfolding of `sElem`. -/
lemma sElem_def (n : ℕ) (c s : ℤ) (α : ℝ) :
    sElem n c s α =
      ((s : ℝ) + ((n : ℝ) - s) *
        (if α ≤ 0 then 1
         else TauCeti.inverseRegularizedIncompleteBeta ((c : ℝ) - s + 1) ((n : ℝ) - c) (1 - α))) /
        (n : ℝ) := by
  rw [sElem]

/-- For `0 < α`, `sElem n c s α` uses `TauCeti.inverseRegularizedIncompleteBeta` directly. -/
lemma sElem_of_pos (n : ℕ) (c s : ℤ) {α : ℝ} (hα : 0 < α) :
    sElem n c s α =
      ((s : ℝ) + ((n : ℝ) - s) *
        TauCeti.inverseRegularizedIncompleteBeta ((c : ℝ) - s + 1) ((n : ℝ) - c) (1 - α)) /
        (n : ℝ) := by
  simp [sElem_def, not_le.mpr hα]

/-- For `1 ≤ n` and `α ≤ 0`, `sElem n c s α = 1`. -/
@[simp]
lemma sElem_of_nonpos {n : ℕ} (hn : 1 ≤ n) (c s : ℤ) {α : ℝ} (hα : α ≤ 0) :
    sElem n c s α = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [sElem_def, hα, hn0]

/-- For `1 ≤ n`, `sElem n c s 1 = s / n`. -/
@[simp]
lemma sElem_one (n : ℕ) (c s : ℤ) : sElem n c s 1 = (s : ℝ) / (n : ℝ) := by
  rw [sElem_of_pos n c s zero_lt_one, sub_self]
  rw [TauCeti.inverseRegularizedIncompleteBeta_eq_zero (by simp), mul_zero, add_zero]

/-- For `0 ≤ s ≤ c ≤ n - 1`, `0 ≤ sElem n c s α`. -/
lemma sElem_nonneg {n : ℕ} {c s : ℤ} (hs0 : 0 ≤ s) (hsc : s ≤ c) (hcn : c ≤ (n : ℤ) - 1)
    (α : ℝ) :
    0 ≤ sElem n c s α := by
  rw [sElem_def]
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hns : (0 : ℝ) ≤ (n : ℝ) - s := by
    have : (s : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hsc.trans hcn
    linarith
  have hs' : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs0
  have hterm : 0 ≤ (if α ≤ 0 then (1 : ℝ)
      else TauCeti.inverseRegularizedIncompleteBeta ((c : ℝ) - s + 1) ((n : ℝ) - c) (1 - α)) := by
    split_ifs with hα
    · exact zero_le_one
    · by_cases hvalid :
          0 < (c : ℝ) - s + 1 ∧ 0 < (n : ℝ) - c ∧ 0 < 1 - α ∧ 1 - α < 1
      · exact (TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo
          hvalid.1 hvalid.2.1 hvalid.2.2.1 hvalid.2.2.2).1.le
      · rw [TauCeti.inverseRegularizedIncompleteBeta_eq_zero hvalid]
  exact div_nonneg (add_nonneg hs' (mul_nonneg hns hterm)) hn0

/-- For `1 ≤ n` and `s ≤ n`, `sElem n c s α ≤ 1`. -/
lemma sElem_le_one {n : ℕ} (hn : 1 ≤ n) {c s : ℤ} (hsn : s ≤ n) (α : ℝ) :
    sElem n c s α ≤ 1 := by
  rw [sElem_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hns : (0 : ℝ) ≤ (n : ℝ) - s := by
    have : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsn
    linarith
  have hterm : (if α ≤ 0 then (1 : ℝ)
      else TauCeti.inverseRegularizedIncompleteBeta ((c : ℝ) - s + 1) ((n : ℝ) - c) (1 - α)) ≤
      1 := by
    split_ifs with hα
    · exact le_rfl
    · by_cases hvalid :
          0 < (c : ℝ) - s + 1 ∧ 0 < (n : ℝ) - c ∧ 0 < 1 - α ∧ 1 - α < 1
      · exact (TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo
          hvalid.1 hvalid.2.1 hvalid.2.2.1 hvalid.2.2.2).2.le
      · rw [TauCeti.inverseRegularizedIncompleteBeta_eq_zero hvalid]; exact zero_le_one
  rw [div_le_one hn_pos]
  nlinarith

/-- The discrete maximum `S_n(c, \alpha) = max_{0 ≤ s ≤ c, s ∈ ℤ} S_n(c, \alpha, s)`
(`\label{eq:defT}`), defaulting to `0` when `c < 0`. -/
noncomputable def sMax (n : ℕ) (c : ℤ) (α : ℝ) : ℝ :=
  if hc : 0 ≤ c then
    ((Finset.Icc (0 : ℤ) c).image (fun s ↦ sElem n c s α)).max'
      (Finset.image_nonempty.mpr (Finset.nonempty_Icc.mpr hc))
  else 0

/-- Definitional unfolding of `sMax` for `0 ≤ c`. -/
lemma sMax_def_of_nonneg (n : ℕ) {c : ℤ} (hc : 0 ≤ c) (α : ℝ) :
    sMax n c α =
      ((Finset.Icc (0 : ℤ) c).image (fun s ↦ sElem n c s α)).max'
        (Finset.image_nonempty.mpr (Finset.nonempty_Icc.mpr hc)) := by
  simp [sMax, hc]

/-- Every term `sElem n c s α` with `0 ≤ s ≤ c` is bounded above by `sMax n c α`. -/
lemma sElem_le_sMax (n : ℕ) {c s : ℤ} (hs0 : 0 ≤ s) (hsc : s ≤ c) (α : ℝ) :
    sElem n c s α ≤ sMax n c α := by
  have hc : 0 ≤ c := hs0.trans hsc
  rw [sMax_def_of_nonneg n hc α]
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨s, Finset.mem_Icc.mpr ⟨hs0, hsc⟩, rfl⟩

/-- `sMax n c α` is bounded above by `y` iff `sElem n c s α ≤ y` for all `0 ≤ s ≤ c`. -/
lemma sMax_le_iff (n : ℕ) {c : ℤ} (hc : 0 ≤ c) (α y : ℝ) :
    sMax n c α ≤ y ↔ ∀ s : ℤ, 0 ≤ s → s ≤ c → sElem n c s α ≤ y := by
  rw [sMax_def_of_nonneg n hc α, Finset.max'_le_iff]
  simp only [Finset.mem_image, Finset.mem_Icc, forall_exists_index, and_imp]
  constructor
  · intro h s hs0 hsc
    exact h _ s hs0 hsc rfl
  · intro h _ (s : ℤ) hs0 hsc rfl
    exact h s hs0 hsc

/-- For `0 ≤ c`, the maximum `sMax n c α` is attained at some integer `0 ≤ s ≤ c`. -/
lemma exists_sMax_eq (n : ℕ) {c : ℤ} (hc : 0 ≤ c) (α : ℝ) :
    ∃ s : ℤ, 0 ≤ s ∧ s ≤ c ∧ sMax n c α = sElem n c s α := by
  rw [sMax_def_of_nonneg n hc α]
  have hmem := Finset.max'_mem
    ((Finset.Icc (0 : ℤ) c).image (fun s ↦ sElem n c s α))
    (Finset.image_nonempty.mpr (Finset.nonempty_Icc.mpr hc))
  rcases Finset.mem_image.mp hmem with ⟨s, hs, hsq⟩
  rcases Finset.mem_Icc.mp hs with ⟨hs0, hsc⟩
  exact ⟨s, hs0, hsc, hsq.symm⟩

/-- For `0 ≤ c ≤ n - 1`, `0 ≤ sMax n c α`. -/
lemma sMax_nonneg {n : ℕ} {c : ℤ} (hc0 : 0 ≤ c) (hcn : c ≤ (n : ℤ) - 1) (α : ℝ) :
    0 ≤ sMax n c α :=
  (sElem_nonneg le_rfl hc0 hcn α).trans (sElem_le_sMax n le_rfl hc0 α)

/-- For `1 ≤ n` and `c ≤ n`, `sMax n c α ≤ 1`. -/
lemma sMax_le_one {n : ℕ} (hn : 1 ≤ n) {c : ℤ} (hcn : c ≤ (n : ℤ)) (α : ℝ) :
    sMax n c α ≤ 1 := by
  by_cases hc : 0 ≤ c
  · rw [sMax_le_iff n hc]
    intro s _ hsc
    exact sElem_le_one hn (hsc.trans hcn) α
  · simp [sMax, hc]

/-- For `1 ≤ n` and `0 ≤ c`, `sMax n c 0 = 1`. -/
@[simp]
lemma sMax_zero {n : ℕ} (hn : 1 ≤ n) {c : ℤ} (hc : 0 ≤ c) : sMax n c 0 = 1 := by
  apply le_antisymm
  · rw [sMax_le_iff n hc]
    intro s _ _
    rw [sElem_of_nonpos hn c s le_rfl]
  · simpa [sElem_of_nonpos hn c 0 le_rfl] using sElem_le_sMax n le_rfl hc 0

/-- For `0 ≤ c`, `sMax n c 1 = c / n`. -/
@[simp]
lemma sMax_one (n : ℕ) {c : ℤ} (hc : 0 ≤ c) : sMax n c 1 = (c : ℝ) / (n : ℝ) := by
  apply le_antisymm
  · rw [sMax_le_iff n hc]
    intro s _ hsc
    rw [sElem_one]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hsc) (Nat.cast_nonneg n)
  · simpa [sElem_one] using sElem_le_sMax n hc le_rfl 1

/-- The extended inverse function `\tilde f_\alpha(d, n)` (`\label{eq:defftilde}`). -/
noncomputable def fTilde (α : ℝ) (d : ℤ) (n : ℕ) : ℝ :=
  if d = -1 then 0
  else if 0 ≤ d then
    if alphaDag d n < α then 1 - sMax n ((n : ℤ) - d - 1) α
    else TauCeti.inverseRegularizedIncompleteBeta ((d : ℝ) + 1) ((n : ℝ) - d) α
  else 0

/-- Definitional unfolding of `fTilde`. -/
lemma fTilde_def (α : ℝ) (d : ℤ) (n : ℕ) :
    fTilde α d n =
      if d = -1 then 0
      else if 0 ≤ d then
        if alphaDag d n < α then 1 - sMax n ((n : ℤ) - d - 1) α
        else TauCeti.inverseRegularizedIncompleteBeta ((d : ℝ) + 1) ((n : ℝ) - d) α
      else 0 := by
  rw [fTilde]

/-- At `d = -1`, `fTilde α (-1) n = 0`. -/
@[simp]
lemma fTilde_neg_one (α : ℝ) (n : ℕ) : fTilde α (-1) n = 0 := by
  simp [fTilde]

/-- For `0 ≤ d` and `alphaDag d n < α`, `fTilde α d n = 1 - sMax n (n - d - 1) α`. -/
lemma fTilde_of_alphaDag_lt {α : ℝ} {d : ℤ} (hd : 0 ≤ d) {n : ℕ} (hα : alphaDag d n < α) :
    fTilde α d n = 1 - sMax n ((n : ℤ) - d - 1) α := by
  have hdne : d ≠ -1 := by omega
  simp [fTilde, hdne, hd, hα]

/-- For `0 ≤ d` and `α ≤ alphaDag d n`, `fTilde α d n = I⁻¹_α(d + 1, n - d)`. -/
lemma fTilde_of_le_alphaDag {α : ℝ} {d : ℤ} (hd : 0 ≤ d) {n : ℕ} (hα : α ≤ alphaDag d n) :
    fTilde α d n = TauCeti.inverseRegularizedIncompleteBeta ((d : ℝ) + 1) ((n : ℝ) - d) α := by
  have hdne : d ≠ -1 := by omega
  have hnot : ¬ alphaDag d n < α := not_lt.mpr hα
  simp [fTilde, hdne, hd, hnot]

/-- At `α = 0` and `-1 ≤ d`, `fTilde 0 d n = 0`. -/
@[simp]
lemma fTilde_zero (d : ℤ) (n : ℕ) : fTilde 0 d n = 0 := by
  rw [fTilde_def]
  split_ifs with hd1 hd0 hlt
  · rfl
  · exfalso; exact not_lt_of_ge (alphaDag_nonneg d n) hlt
  · exact TauCeti.inverseRegularizedIncompleteBeta_eq_zero (by simp)
  · rfl

/-- At `α = 1`, `1 ≤ n`, and `0 ≤ d ≤ n - 1`, `fTilde 1 d n = (d + 1) / n`. -/
@[simp]
lemma fTilde_one {n : ℕ} (hn : 1 ≤ n) {d : ℤ} (hd0 : 0 ≤ d) (hdn : d ≤ (n : ℤ) - 1) :
    fTilde 1 d n = ((d : ℝ) + 1) / (n : ℝ) := by
  rw [fTilde_of_alphaDag_lt hd0 (alphaDag_lt_one hn hd0 hdn), sMax_one n (by omega)]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hn0]
  ring

/-- `0 ≤ fTilde α d n` for `1 ≤ n`. -/
lemma fTilde_nonneg (α : ℝ) (d : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ fTilde α d n := by
  rw [fTilde_def]
  split_ifs with hd1 hd0 hlt
  · exact le_rfl
  · have hle := sMax_le_one hn (by omega : (n : ℤ) - d - 1 ≤ n) α
    linarith
  · by_cases hvalid :
        0 < (d : ℝ) + 1 ∧ 0 < (n : ℝ) - d ∧ 0 < α ∧ α < 1
    · exact (TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo
        hvalid.1 hvalid.2.1 hvalid.2.2.1 hvalid.2.2.2).1.le
    · rw [TauCeti.inverseRegularizedIncompleteBeta_eq_zero hvalid]
  · exact le_rfl

/-- `fTilde α d n ≤ 1` for `d ≤ n - 1`. -/
lemma fTilde_le_one (α : ℝ) {d : ℤ} {n : ℕ} (hdn : d ≤ (n : ℤ) - 1) :
    fTilde α d n ≤ 1 := by
  rw [fTilde_def]
  split_ifs with hd1 hd0 hlt
  · exact zero_le_one
  · have hnonneg := sMax_nonneg (n := n) (by omega : 0 ≤ (n : ℤ) - d - 1) (by omega) α
    linarith
  · by_cases hvalid :
        0 < (d : ℝ) + 1 ∧ 0 < (n : ℝ) - d ∧ 0 < α ∧ α < 1
    · exact (TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo
        hvalid.1 hvalid.2.1 hvalid.2.2.1 hvalid.2.2.2).2.le
    · rw [TauCeti.inverseRegularizedIncompleteBeta_eq_zero hvalid]; exact zero_le_one
  · exact zero_le_one

/-- The Buehler-optimal lower confidence bound `\hat q^f_\alpha(k, n) = \tilde f_\alpha(k - 1, n)`
on the average success probability of `n` independent Bernoulli trials with `k` successes. -/
noncomputable def qHatF (α : ℝ) (k n : ℕ) : ℝ :=
  fTilde α ((k : ℤ) - 1) n

/-- Definitional unfolding of `qHatF`. -/
lemma qHatF_def (α : ℝ) (k n : ℕ) :
    qHatF α k n = fTilde α ((k : ℤ) - 1) n := by
  rw [qHatF]

/-- At `k = 0` successes, `qHatF α 0 n = 0`. -/
@[simp]
lemma qHatF_zero (α : ℝ) (n : ℕ) : qHatF α 0 n = 0 := by
  simp [qHatF]

/-- At `α = 0`, `qHatF 0 k n = 0`. -/
@[simp]
lemma qHatF_zero_left (k n : ℕ) : qHatF 0 k n = 0 := by
  rw [qHatF_def, fTilde_zero]

/-- At `k + 1`, `qHatF α (k + 1) n = fTilde α k n`. -/
lemma qHatF_succ (α : ℝ) (k n : ℕ) : qHatF α (k + 1) n = fTilde α k n := by
  rw [qHatF_def]
  congr 1
  omega

/-- `0 ≤ qHatF α k n` for `1 ≤ n`. -/
lemma qHatF_nonneg (α : ℝ) {k n : ℕ} (hn : 1 ≤ n) : 0 ≤ qHatF α k n := by
  rw [qHatF_def]
  exact fTilde_nonneg α ((k : ℤ) - 1) hn

/-- `qHatF α k n ≤ 1` for `k ≤ n`. -/
lemma qHatF_le_one (α : ℝ) {k n : ℕ} (hkn : k ≤ n) : qHatF α k n ≤ 1 := by
  rw [qHatF_def]
  exact fTilde_le_one α (by omega)

/-! ### Linearized bound `g`, its inverse `\tilde g^{-1}`, and explicit estimator `\hat q^g` -/

/-- The linearized cumulative distribution bound `g_{\bar q}(d, n)` (Section 5). -/
noncomputable def gBound (q : ℝ) (d : ℤ) (n : ℕ) : ℝ :=
  if (d : ℝ) ≤ (n : ℝ) * q - 1 then 1
  else if (d : ℝ) < (n : ℝ) * q then 1 + (1 - alphaDag d n) * ((n : ℝ) * q - d - 1)
  else TauCeti.regularizedIncompleteBeta ((d : ℝ) + 1) ((n : ℝ) - d) q

/-- Definitional unfolding of `gBound`. -/
lemma gBound_def (q : ℝ) (d : ℤ) (n : ℕ) :
    gBound q d n =
      if (d : ℝ) ≤ (n : ℝ) * q - 1 then 1
      else if (d : ℝ) < (n : ℝ) * q then 1 + (1 - alphaDag d n) * ((n : ℝ) * q - d - 1)
      else TauCeti.regularizedIncompleteBeta ((d : ℝ) + 1) ((n : ℝ) - d) q := by
  rw [gBound]

/-- When `d ≤ n * q - 1`, `gBound q d n = 1`. -/
@[simp]
lemma gBound_of_le {q : ℝ} {d : ℤ} {n : ℕ} (h : (d : ℝ) ≤ (n : ℝ) * q - 1) :
    gBound q d n = 1 := by
  simp [gBound_def, h]

/-- When `n * q - 1 < d < n * q`, `gBound q d n = 1 + (1 - alphaDag d n) * (n * q - d - 1)`. -/
lemma gBound_of_lt {q : ℝ} {d : ℤ} {n : ℕ} (h1 : (n : ℝ) * q - 1 < (d : ℝ))
    (h2 : (d : ℝ) < (n : ℝ) * q) :
    gBound q d n = 1 + (1 - alphaDag d n) * ((n : ℝ) * q - d - 1) := by
  have h1' : ¬ ((d : ℝ) ≤ (n : ℝ) * q - 1) := not_le.mpr h1
  simp [gBound_def, h1', h2]

/-- When `n * q ≤ d`, `gBound q d n = I_q(d + 1, n - d)`. -/
@[simp]
lemma gBound_of_ge {q : ℝ} {d : ℤ} {n : ℕ} (h : (n : ℝ) * q ≤ (d : ℝ)) :
    gBound q d n = TauCeti.regularizedIncompleteBeta ((d : ℝ) + 1) ((n : ℝ) - d) q := by
  have h1 : ¬ ((d : ℝ) ≤ (n : ℝ) * q - 1) := by linarith
  have h2 : ¬ ((d : ℝ) < (n : ℝ) * q) := not_lt.mpr h
  simp [gBound_def, h1, h2]

/-- The inverse `g^{-1}_\alpha(d, n)` on `d ≥ 0` (`\label{eq:defgg}`). -/
noncomputable def gInv (α : ℝ) (d : ℤ) (n : ℕ) : ℝ :=
  if alphaDag d n < α then
    ((d : ℝ) + 1 - (1 - α) / (1 - alphaDag d n)) / (n : ℝ)
  else
    TauCeti.inverseRegularizedIncompleteBeta ((d : ℝ) + 1) ((n : ℝ) - d) α

/-- Definitional unfolding of `gInv`. -/
lemma gInv_def (α : ℝ) (d : ℤ) (n : ℕ) :
    gInv α d n =
      if alphaDag d n < α then
        ((d : ℝ) + 1 - (1 - α) / (1 - alphaDag d n)) / (n : ℝ)
      else
        TauCeti.inverseRegularizedIncompleteBeta ((d : ℝ) + 1) ((n : ℝ) - d) α := by
  rw [gInv]

/-- When `alphaDag d n < α`, `gInv α d n = (d + 1 - (1 - α) / (1 - alphaDag d n)) / n`. -/
lemma gInv_of_alphaDag_lt {α : ℝ} {d : ℤ} {n : ℕ} (h : alphaDag d n < α) :
    gInv α d n = ((d : ℝ) + 1 - (1 - α) / (1 - alphaDag d n)) / (n : ℝ) := by
  simp [gInv_def, h]

/-- When `α ≤ alphaDag d n`, `gInv α d n = I⁻¹_α(d + 1, n - d)`. -/
lemma gInv_of_le_alphaDag {α : ℝ} {d : ℤ} {n : ℕ} (h : α ≤ alphaDag d n) :
    gInv α d n = TauCeti.inverseRegularizedIncompleteBeta ((d : ℝ) + 1) ((n : ℝ) - d) α := by
  simp [gInv_def, not_lt.mpr h]

/-- The extended inverse `\tilde g^{-1}_\alpha(d, n)` including `d = -1`
(`\label{eq:defgtilde}`). -/
noncomputable def gTildeInv (α : ℝ) (d : ℤ) (n : ℕ) : ℝ :=
  if d = -1 then 0
  else if 0 ≤ d then gInv α d n
  else 0

/-- Definitional unfolding of `gTildeInv`. -/
lemma gTildeInv_def (α : ℝ) (d : ℤ) (n : ℕ) :
    gTildeInv α d n =
      if d = -1 then 0
      else if 0 ≤ d then gInv α d n
      else 0 := by
  rw [gTildeInv]

/-- At `d = -1`, `gTildeInv α (-1) n = 0`. -/
@[simp]
lemma gTildeInv_neg_one (α : ℝ) (n : ℕ) : gTildeInv α (-1) n = 0 := by
  simp [gTildeInv]

/-- For `0 ≤ d`, `gTildeInv α d n = gInv α d n`. -/
lemma gTildeInv_of_nonneg (α : ℝ) {d : ℤ} (hd : 0 ≤ d) (n : ℕ) :
    gTildeInv α d n = gInv α d n := by
  have hdne : d ≠ -1 := by omega
  simp [gTildeInv, hdne, hd]

/-- The simple explicit lower confidence bound `\hat q^g_\alpha(k, n)` (`\label{eq:qhatg}`). -/
noncomputable def qHatG (α : ℝ) (k n : ℕ) : ℝ :=
  if k = 0 then 0
  else if alphaStar k n ≤ α then
    (k : ℝ) / (n : ℝ) - (1 - α) / ((n : ℝ) * (1 - alphaStar k n))
  else
    TauCeti.inverseRegularizedIncompleteBeta (k : ℝ) ((n : ℝ) - k + 1) α

/-- Definitional unfolding of `qHatG`. -/
lemma qHatG_def (α : ℝ) (k n : ℕ) :
    qHatG α k n =
      if k = 0 then 0
      else if alphaStar k n ≤ α then
        (k : ℝ) / (n : ℝ) - (1 - α) / ((n : ℝ) * (1 - alphaStar k n))
      else
        TauCeti.inverseRegularizedIncompleteBeta (k : ℝ) ((n : ℝ) - k + 1) α := by
  rw [qHatG]

/-- At `k = 0`, `qHatG α 0 n = 0`. -/
@[simp]
lemma qHatG_zero (α : ℝ) (n : ℕ) : qHatG α 0 n = 0 := by
  simp [qHatG]

/-- For `1 ≤ k` and `alphaStar k n ≤ α`, `qHatG α k n` uses the linear branch. -/
lemma qHatG_of_pos_of_le {α : ℝ} {k n : ℕ} (hk : 1 ≤ k) (hα : alphaStar k n ≤ α) :
    qHatG α k n = (k : ℝ) / (n : ℝ) - (1 - α) / ((n : ℝ) * (1 - alphaStar k n)) := by
  have hkne : k ≠ 0 := by omega
  simp [qHatG_def, hkne, hα]

/-- For `1 ≤ k` and `α < alphaStar k n`, `qHatG α k n` uses the incomplete Beta inverse branch. -/
lemma qHatG_of_pos_of_lt {α : ℝ} {k n : ℕ} (hk : 1 ≤ k) (hα : α < alphaStar k n) :
    qHatG α k n = TauCeti.inverseRegularizedIncompleteBeta (k : ℝ) ((n : ℝ) - k + 1) α := by
  have hkne : k ≠ 0 := by omega
  simp [qHatG_def, hkne, not_le.mpr hα]

/-- At `k = 1` and `0 ≤ α` (`1 ≤ n`), `qHatG α 1 n = α / n`. -/
lemma qHatG_one_eq {α : ℝ} {n : ℕ} (hn : 1 ≤ n) (hα : 0 ≤ α) :
    qHatG α 1 n = α / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [qHatG_of_pos_of_le le_rfl (by simpa using hα), alphaStar_one, sub_zero, mul_one,
    Nat.cast_one]
  field_simp [hn0]
  ring

/-- Equivalence of the piecewise formula `\hat q^g_\alpha(k, n)` (`\label{eq:qhatg}`) and
`\tilde g^{-1}_\alpha(k - 1, n)` for `k ≤ n` (`1 ≤ n`). -/
lemma qHatG_eq_gTildeInv {α : ℝ} {k n : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    qHatG α k n = gTildeInv α ((k : ℤ) - 1) n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [qHatG, gTildeInv]
  · have hd0 : (0 : ℤ) ≤ (k : ℤ) - 1 := by omega
    have hstar : alphaStar k n = alphaDag ((k : ℤ) - 1) n := alphaStar_eq_alphaDag k n
    have hcast : (((k : ℤ) - 1 : ℤ) : ℝ) + 1 = (k : ℝ) := by push_cast; ring
    have hsub : (n : ℝ) - (((k : ℤ) - 1 : ℤ) : ℝ) = (n : ℝ) - k + 1 := by push_cast; ring
    have hn0 : (n : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    rw [qHatG_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.ne_of_gt hk)),
      gTildeInv_of_nonneg α hd0 n, gInv_def, ← hstar, hcast, hsub]
    by_cases hle : alphaStar k n ≤ α
    · by_cases hlt : alphaStar k n < α
      · simp only [hle, ↓reduceIte, hlt]
        field_simp [hn0]
      · have heq : α = alphaStar k n := le_antisymm (not_lt.mp hlt) hle
        simp only [hle, ↓reduceIte, hlt]
        subst heq
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hk2 | rfl
        · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
          have hb_pos : (0 : ℝ) < (n : ℝ) - k + 1 := by
            have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
            linarith
          have harg_pos : 0 < ((k : ℝ) - 1) / (n : ℝ) := by
            apply div_pos
            · have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
              linarith
            · positivity
          have harg_lt : ((k : ℝ) - 1) / (n : ℝ) < 1 := by
            rw [div_lt_one (by positivity)]
            have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
            linarith
          have hdag1 : alphaStar k n < 1 := by
            rw [alphaStar_def, TauCeti.regularizedIncompleteBeta_lt_one_iff hk_pos hb_pos]
            exact harg_lt
          have h1m : 1 - alphaStar k n ≠ 0 := sub_ne_zero.mpr hdag1.ne'
          have hinv : TauCeti.inverseRegularizedIncompleteBeta (k : ℝ) ((n : ℝ) - k + 1)
              (alphaStar k n) = ((k : ℝ) - 1) / (n : ℝ) := by
            rw [alphaStar_def]
            exact TauCeti.inverseRegularizedIncompleteBeta_regularizedIncompleteBeta
              hk_pos hb_pos harg_pos harg_lt
          rw [hinv]
          field_simp [hn0, h1m]
        · simp only [alphaStar_one, Nat.cast_one, sub_zero]
          have hinv0 : TauCeti.inverseRegularizedIncompleteBeta 1 ((n : ℝ) - 1 + 1) 0 = 0 :=
            TauCeti.inverseRegularizedIncompleteBeta_eq_zero (by norm_num)
          rw [hinv0]
          field_simp [hn0]
          ring
    · have hnot : ¬ alphaStar k n < α := fun h ↦ hle h.le
      simp [hle, hnot]

/-! ### Clopper–Pearson, shifted binomial, and Hoeffding (1963) comparison statistics -/

/-- The i.i.d. Clopper–Pearson lower confidence bound
`\hat q^0_\alpha(k, n) = I^{-1}_\alpha(k, n - k + 1)` (Section 4). -/
noncomputable def qHatZero (α : ℝ) (k n : ℕ) : ℝ :=
  TauCeti.inverseRegularizedIncompleteBeta (k : ℝ) ((n : ℝ) - k + 1) α

/-- Definitional unfolding of `qHatZero`. -/
lemma qHatZero_def (α : ℝ) (k n : ℕ) :
    qHatZero α k n =
      TauCeti.inverseRegularizedIncompleteBeta (k : ℝ) ((n : ℝ) - k + 1) α := by
  rw [qHatZero]

/-- At `k = 0`, `qHatZero α 0 n = 0`. -/
@[simp]
lemma qHatZero_zero (α : ℝ) (n : ℕ) : qHatZero α 0 n = 0 := by
  rw [qHatZero_def, TauCeti.inverseRegularizedIncompleteBeta_eq_zero (by simp)]

/-- The shifted binomial lower confidence bound `\hat q^1_\alpha(k, n)`
(`\label{eq:MunichBound}`). -/
noncomputable def qHatOne (α : ℝ) (k n : ℕ) : ℝ :=
  if k ≤ 1 then 0
  else TauCeti.inverseRegularizedIncompleteBeta ((k : ℝ) - 1) ((n : ℝ) - k + 2) α

/-- Definitional unfolding of `qHatOne`. -/
lemma qHatOne_def (α : ℝ) (k n : ℕ) :
    qHatOne α k n =
      if k ≤ 1 then 0
      else TauCeti.inverseRegularizedIncompleteBeta ((k : ℝ) - 1) ((n : ℝ) - k + 2) α := by
  rw [qHatOne]

/-- For `k ≤ 1`, `qHatOne α k n = 0`. -/
@[simp]
lemma qHatOne_of_le_one (α : ℝ) {k : ℕ} (hk : k ≤ 1) (n : ℕ) : qHatOne α k n = 0 := by
  simp [qHatOne_def, hk]

/-- For `2 ≤ k`, `qHatOne α k n = I^{-1}_α(k - 1, n - k + 2)`. -/
lemma qHatOne_of_two_le (α : ℝ) {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    qHatOne α k n =
      TauCeti.inverseRegularizedIncompleteBeta ((k : ℝ) - 1) ((n : ℝ) - k + 2) α := by
  have hnot : ¬ k ≤ 1 := by omega
  simp [qHatOne_def, hnot]

/-- Hoeffding's 1963 lower confidence bound
`\hat q^H_\alpha(k, n) = k/n - \sqrt{-\log(\alpha)/(2n)}` (`\label{eq:Hoeffding}`). -/
noncomputable def qHatH (α : ℝ) (k n : ℕ) : ℝ :=
  (k : ℝ) / (n : ℝ) - Real.sqrt (-Real.log α / (2 * (n : ℝ)))

/-- Definitional unfolding of `qHatH`. -/
lemma qHatH_def (α : ℝ) (k n : ℕ) :
    qHatH α k n = (k : ℝ) / (n : ℝ) - Real.sqrt (-Real.log α / (2 * (n : ℝ))) := by
  rw [qHatH]

end Papers.arxiv_2212_12558
