module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ron Ofir, Thomas Kriecherbauer, Lars Grüne, and Michael Margaliot, "On the gain of entrainment in
the n-dimensional ribosome flow model", arXiv:2210.10404, https://arxiv.org/abs/2210.10404
(J. R. Soc. Interface 20 (2023), DOI: 10.1098/rsif.2022.0763). Original paper copyright (c) 2023
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2210_10404.Moments
public import Papers.arxiv_2210_10404.Witnesses

/-!
# Main No-Gain-of-Entrainment Theorems and Strict Loss-of-Entrainment Corollaries

This module formalizes the main theorems on the absence of Gain of Entrainment (GOE) in the
$n$-dimensional Ribosome Flow Model (RFM) and their strict inequality corollaries for
non-degenerate periodic solutions:

1. **Structural conditions `(I)`–`(VI)`**: `Papers.«arxiv-2210.10404».SatisfiesRFMNoGOEConditionI`
   through `Papers.«arxiv-2210.10404».SatisfiesRFMNoGOEConditionVI`, together with their disjunction
   `Papers.«arxiv-2210.10404».SatisfiesRFMNoGOECondition` and the proportional-pair reductions
   `(IV) → (I)`, `(V) → (II)`, and `(VI) → (III)`.
2. **No Gain of Entrainment**: `Papers.«arxiv-2210.10404».rfm_no_goe_caseI` through
   `Papers.«arxiv-2210.10404».rfm_no_goe_caseVI` and the unified theorem
   `Papers.«arxiv-2210.10404».rfm_no_goe_of_main_conditions` proving $\eta_{0,1} \ge 0$,
   $R_P \le R_C$, and `¬ HasRFMGainOfEntrainment T u`.
3. **Strict Loss of Entrainment for Non-Degenerate Periodic Solutions**:
   `Papers.«arxiv-2210.10404».rfm_strict_loe_caseI` through
   `Papers.«arxiv-2210.10404».rfm_strict_loe_caseVI` and
   `Papers.«arxiv-2210.10404».rfm_strict_loe_of_main_conditions` proving $\eta_{0,1} > 0$ and
   $R_P < R_C$ whenever the unique $T$-periodic solution is non-degenerate.
4. **Concrete non-degenerate instantiations**: end-to-end instantiations on cosine-modulated
   boundary-driven RFMs (`Papers.«arxiv-2210.10404».rfmCosineRate`).

## Main declarations

- `Papers.«arxiv-2210.10404».SatisfiesRFMNoGOEConditionI`,
  `Papers.«arxiv-2210.10404».SatisfiesRFMNoGOEConditionII`,
  `Papers.«arxiv-2210.10404».SatisfiesRFMNoGOEConditionIII`,
  `Papers.«arxiv-2210.10404».SatisfiesRFMNoGOEConditionIV`,
  `Papers.«arxiv-2210.10404».SatisfiesRFMNoGOEConditionV`,
  `Papers.«arxiv-2210.10404».SatisfiesRFMNoGOEConditionVI`,
  `Papers.«arxiv-2210.10404».SatisfiesRFMNoGOECondition`.
- `Papers.«arxiv-2210.10404».satisfiesRFMNoGOEConditionI_of_IV`,
  `Papers.«arxiv-2210.10404».satisfiesRFMNoGOEConditionII_of_V`,
  `Papers.«arxiv-2210.10404».satisfiesRFMNoGOEConditionIII_of_VI`.
- `Papers.«arxiv-2210.10404».rfm_no_goe_caseI`, `Papers.«arxiv-2210.10404».rfm_no_goe_caseII`,
  `Papers.«arxiv-2210.10404».rfm_no_goe_caseIII`, `Papers.«arxiv-2210.10404».rfm_no_goe_caseIV`,
  `Papers.«arxiv-2210.10404».rfm_no_goe_caseV`, `Papers.«arxiv-2210.10404».rfm_no_goe_caseVI`,
  `Papers.«arxiv-2210.10404».rfm_no_goe_of_main_conditions`.
- `Papers.«arxiv-2210.10404».rfm_strict_loe_caseI`,
  `Papers.«arxiv-2210.10404».rfm_strict_loe_caseII`,
  `Papers.«arxiv-2210.10404».rfm_strict_loe_caseIII`,
  `Papers.«arxiv-2210.10404».rfm_strict_loe_caseIV`,
  `Papers.«arxiv-2210.10404».rfm_strict_loe_caseV`,
  `Papers.«arxiv-2210.10404».rfm_strict_loe_caseVI`,
  `Papers.«arxiv-2210.10404».rfm_strict_loe_of_main_conditions`.
- `Papers.«arxiv-2210.10404».rfmCosineRate_init_strict_loe`,
  `Papers.«arxiv-2210.10404».rfmCosineRate_exit_strict_loe`.

## Source correspondence

Source: `arXiv:2210.10404`, Section 3 (Main Results):
- Theorem 1 (`\label{thm:main}`, items `\label{item:nisodd}` through
  `\label{item:constrates_butu0}`): `Papers.«arxiv-2210.10404».SatisfiesRFMNoGOEConditionI`–`VI`,
  `Papers.«arxiv-2210.10404».SatisfiesRFMNoGOECondition`,
  `Papers.«arxiv-2210.10404».rfm_no_goe_caseI`–`VI`,
  `Papers.«arxiv-2210.10404».rfm_no_goe_of_main_conditions`.
- Corollary 6 (`\eqref{eq:ineqrp}`): `Papers.«arxiv-2210.10404».rfm_strict_loe_caseI`–`VI`,
  `Papers.«arxiv-2210.10404».rfm_strict_loe_of_main_conditions`.
-/

@[expose] public section

open Filter Function MeasureTheory Set

namespace Papers.arxiv_2210_10404

open ODE Dynamics

/-! ## Structural Conditions `(I)`–`(VI)` and Proportional-Pair Reductions -/

section Conditions

/-- **Condition `(I)`**: $n$ is odd and all internal transition rates are proportional in
adjacent pairs on $[0, T)$, i.e., for every odd $i \in \{1, 3, \dots, n - 2\}$ there exists
$\alpha_i > 0$ such that $u_i(t) = \alpha_i u_{i+1}(t)$ for all $t \in [0, T)$. -/
def SatisfiesRFMNoGOEConditionI {n : ℕ} (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) : Prop :=
  Odd n ∧ ∀ i : Fin (n + 1), Odd i.val → (h : i.val + 1 < n) →
    ∃ α > 0, ∀ t ∈ Ico 0 T, u i t = α * u ⟨i.val + 1, Nat.lt_succ_of_lt h⟩ t

/-- Defining equality for `Papers.«arxiv-2210.10404».SatisfiesRFMNoGOEConditionI`. -/
theorem satisfiesRFMNoGOEConditionI_def {n : ℕ} (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) :
    SatisfiesRFMNoGOEConditionI T u =
      (Odd n ∧ ∀ i : Fin (n + 1), Odd i.val → (h : i.val + 1 < n) →
        ∃ α > 0, ∀ t ∈ Ico 0 T, u i t = α * u ⟨i.val + 1, Nat.lt_succ_of_lt h⟩ t) := rfl

/-- Characterization of `Papers.«arxiv-2210.10404».SatisfiesRFMNoGOEConditionI`. -/
@[simp, grind =]
theorem satisfiesRFMNoGOEConditionI_iff {n : ℕ} {T : ℝ} {u : Fin (n + 1) → ℝ → ℝ} :
    SatisfiesRFMNoGOEConditionI T u ↔
      Odd n ∧ ∀ i : Fin (n + 1), Odd i.val → (h : i.val + 1 < n) →
        ∃ α > 0, ∀ t ∈ Ico 0 T, u i t = α * u ⟨i.val + 1, Nat.lt_succ_of_lt h⟩ t := Iff.rfl

/-- **Condition `(II)`**: $n$ is even and all even-indexed transition rates are proportional to
their successors on $[0, T)$, i.e., for every even $i \in \{0, 2, \dots, n - 2\}$ there exists
$\alpha_i > 0$ such that $u_i(t) = \alpha_i u_{i+1}(t)$ for all $t \in [0, T)$. -/
def SatisfiesRFMNoGOEConditionII {n : ℕ} (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) : Prop :=
  Even n ∧ ∀ i : Fin (n + 1), Even i.val → (h : i.val < n) →
    ∃ α > 0, ∀ t ∈ Ico 0 T, u i t = α * u ⟨i.val + 1, Nat.succ_lt_succ h⟩ t

/-- Defining equality for `Papers.«arxiv-2210.10404».SatisfiesRFMNoGOEConditionII`. -/
theorem satisfiesRFMNoGOEConditionII_def {n : ℕ} (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) :
    SatisfiesRFMNoGOEConditionII T u =
      (Even n ∧ ∀ i : Fin (n + 1), Even i.val → (h : i.val < n) →
        ∃ α > 0, ∀ t ∈ Ico 0 T, u i t = α * u ⟨i.val + 1, Nat.succ_lt_succ h⟩ t) := rfl

/-- Characterization of `Papers.«arxiv-2210.10404».SatisfiesRFMNoGOEConditionII`. -/
@[simp, grind =]
theorem satisfiesRFMNoGOEConditionII_iff {n : ℕ} {T : ℝ} {u : Fin (n + 1) → ℝ → ℝ} :
    SatisfiesRFMNoGOEConditionII T u ↔
      Even n ∧ ∀ i : Fin (n + 1), Even i.val → (h : i.val < n) →
        ∃ α > 0, ∀ t ∈ Ico 0 T, u i t = α * u ⟨i.val + 1, Nat.succ_lt_succ h⟩ t := Iff.rfl

/-- **Condition `(III)`**: $n$ is even and all odd-indexed transition rates are proportional to
their successors on $[0, T)$, i.e., for every odd $i \in \{1, 3, \dots, n - 1\}$ there exists
$\alpha_i > 0$ such that $u_i(t) = \alpha_i u_{i+1}(t)$ for all $t \in [0, T)$. -/
def SatisfiesRFMNoGOEConditionIII {n : ℕ} (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) : Prop :=
  Even n ∧ ∀ i : Fin (n + 1), Odd i.val → (h : i.val < n) →
    ∃ α > 0, ∀ t ∈ Ico 0 T, u i t = α * u ⟨i.val + 1, Nat.succ_lt_succ h⟩ t

/-- Defining equality for `Papers.«arxiv-2210.10404».SatisfiesRFMNoGOEConditionIII`. -/
theorem satisfiesRFMNoGOEConditionIII_def {n : ℕ} (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) :
    SatisfiesRFMNoGOEConditionIII T u =
      (Even n ∧ ∀ i : Fin (n + 1), Odd i.val → (h : i.val < n) →
        ∃ α > 0, ∀ t ∈ Ico 0 T, u i t = α * u ⟨i.val + 1, Nat.succ_lt_succ h⟩ t) := rfl

/-- Characterization of `Papers.«arxiv-2210.10404».SatisfiesRFMNoGOEConditionIII`. -/
@[simp, grind =]
theorem satisfiesRFMNoGOEConditionIII_iff {n : ℕ} {T : ℝ} {u : Fin (n + 1) → ℝ → ℝ} :
    SatisfiesRFMNoGOEConditionIII T u ↔
      Even n ∧ ∀ i : Fin (n + 1), Odd i.val → (h : i.val < n) →
        ∃ α > 0, ∀ t ∈ Ico 0 T, u i t = α * u ⟨i.val + 1, Nat.succ_lt_succ h⟩ t := Iff.rfl

/-- **Condition `(IV)`**: $n$ is odd and all internal transition rates $u_1, \dots, u_{n-1}$ are
constant on $[0, T)$ (equal to their period averages $\bar{u}_i$), while $u_0$ and $u_n$ may vary
periodically. -/
def SatisfiesRFMNoGOEConditionIV {n : ℕ} (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) : Prop :=
  Odd n ∧ ∀ i : Fin (n + 1), 0 < i.val → i.val < n → ∀ t ∈ Ico 0 T, u i t = rfmRateAverage T u i

/-- Defining equality for `Papers.«arxiv-2210.10404».SatisfiesRFMNoGOEConditionIV`. -/
theorem satisfiesRFMNoGOEConditionIV_def {n : ℕ} (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) :
    SatisfiesRFMNoGOEConditionIV T u =
      (Odd n ∧ ∀ i : Fin (n + 1), 0 < i.val → i.val < n →
        ∀ t ∈ Ico 0 T, u i t = rfmRateAverage T u i) := rfl

/-- Characterization of `Papers.«arxiv-2210.10404».SatisfiesRFMNoGOEConditionIV`. -/
@[simp, grind =]
theorem satisfiesRFMNoGOEConditionIV_iff {n : ℕ} {T : ℝ} {u : Fin (n + 1) → ℝ → ℝ} :
    SatisfiesRFMNoGOEConditionIV T u ↔
      Odd n ∧ ∀ i : Fin (n + 1), 0 < i.val → i.val < n →
        ∀ t ∈ Ico 0 T, u i t = rfmRateAverage T u i := Iff.rfl

/-- **Condition `(V)`**: $n$ is even and all transition rates $u_0, u_1, \dots, u_{n-1}$ except
the exit rate $u_n$ are constant on $[0, T)$ (equal to their period averages $\bar{u}_i$). -/
def SatisfiesRFMNoGOEConditionV {n : ℕ} (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) : Prop :=
  Even n ∧ ∀ i : Fin (n + 1), i.val < n → ∀ t ∈ Ico 0 T, u i t = rfmRateAverage T u i

/-- Defining equality for `Papers.«arxiv-2210.10404».SatisfiesRFMNoGOEConditionV`. -/
theorem satisfiesRFMNoGOEConditionV_def {n : ℕ} (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) :
    SatisfiesRFMNoGOEConditionV T u =
      (Even n ∧ ∀ i : Fin (n + 1), i.val < n → ∀ t ∈ Ico 0 T, u i t = rfmRateAverage T u i) := rfl

/-- Characterization of `Papers.«arxiv-2210.10404».SatisfiesRFMNoGOEConditionV`. -/
@[simp, grind =]
theorem satisfiesRFMNoGOEConditionV_iff {n : ℕ} {T : ℝ} {u : Fin (n + 1) → ℝ → ℝ} :
    SatisfiesRFMNoGOEConditionV T u ↔
      Even n ∧ ∀ i : Fin (n + 1), i.val < n → ∀ t ∈ Ico 0 T, u i t = rfmRateAverage T u i :=
  Iff.rfl

/-- **Condition `(VI)`**: $n$ is even and all transition rates $u_1, \dots, u_n$ except the
initiation rate $u_0$ are constant on $[0, T)$ (equal to their period averages $\bar{u}_i$). -/
def SatisfiesRFMNoGOEConditionVI {n : ℕ} (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) : Prop :=
  Even n ∧ ∀ i : Fin (n + 1), 0 < i.val → ∀ t ∈ Ico 0 T, u i t = rfmRateAverage T u i

/-- Defining equality for `Papers.«arxiv-2210.10404».SatisfiesRFMNoGOEConditionVI`. -/
theorem satisfiesRFMNoGOEConditionVI_def {n : ℕ} (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) :
    SatisfiesRFMNoGOEConditionVI T u =
      (Even n ∧ ∀ i : Fin (n + 1), 0 < i.val → ∀ t ∈ Ico 0 T, u i t = rfmRateAverage T u i) :=
  rfl

/-- Characterization of `Papers.«arxiv-2210.10404».SatisfiesRFMNoGOEConditionVI`. -/
@[simp, grind =]
theorem satisfiesRFMNoGOEConditionVI_iff {n : ℕ} {T : ℝ} {u : Fin (n + 1) → ℝ → ℝ} :
    SatisfiesRFMNoGOEConditionVI T u ↔
      Even n ∧ ∀ i : Fin (n + 1), 0 < i.val → ∀ t ∈ Ico 0 T, u i t = rfmRateAverage T u i :=
  Iff.rfl

/-- Disjunction of the six sufficient conditions `(I)`–`(VI)` guaranteeing no Gain of Entrainment
in the $n$-dimensional RFM. -/
def SatisfiesRFMNoGOECondition {n : ℕ} (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) : Prop :=
  SatisfiesRFMNoGOEConditionI T u ∨ SatisfiesRFMNoGOEConditionII T u ∨
    SatisfiesRFMNoGOEConditionIII T u ∨ SatisfiesRFMNoGOEConditionIV T u ∨
    SatisfiesRFMNoGOEConditionV T u ∨ SatisfiesRFMNoGOEConditionVI T u

/-- Defining equality for `Papers.«arxiv-2210.10404».SatisfiesRFMNoGOECondition`. -/
theorem satisfiesRFMNoGOECondition_def {n : ℕ} (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) :
    SatisfiesRFMNoGOECondition T u =
      (SatisfiesRFMNoGOEConditionI T u ∨ SatisfiesRFMNoGOEConditionII T u ∨
        SatisfiesRFMNoGOEConditionIII T u ∨ SatisfiesRFMNoGOEConditionIV T u ∨
        SatisfiesRFMNoGOEConditionV T u ∨ SatisfiesRFMNoGOEConditionVI T u) := rfl

/-- Characterization of `Papers.«arxiv-2210.10404».SatisfiesRFMNoGOECondition`. -/
@[simp, grind =]
theorem satisfiesRFMNoGOECondition_iff {n : ℕ} {T : ℝ} {u : Fin (n + 1) → ℝ → ℝ} :
    SatisfiesRFMNoGOECondition T u ↔
      SatisfiesRFMNoGOEConditionI T u ∨ SatisfiesRFMNoGOEConditionII T u ∨
        SatisfiesRFMNoGOEConditionIII T u ∨ SatisfiesRFMNoGOEConditionIV T u ∨
        SatisfiesRFMNoGOEConditionV T u ∨ SatisfiesRFMNoGOEConditionVI T u := Iff.rfl

/-- Condition `(IV)` implies Condition `(I)` with $\alpha_i = \bar{u}_i / \bar{u}_{i+1} > 0$. -/
theorem satisfiesRFMNoGOEConditionI_of_IV {n : ℕ} {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hIV : SatisfiesRFMNoGOEConditionIV T u) : SatisfiesRFMNoGOEConditionI T u := by
  refine ⟨hIV.1, fun i hi_odd hi_lt ↦ ?_⟩
  let j : Fin (n + 1) := ⟨i.val + 1, Nat.lt_succ_of_lt hi_lt⟩
  have hj_pos : 0 < rfmRateAverage T u j := rfmRateAverage_pos hT hu_pos hu_cont j
  have hi_avg : 0 < rfmRateAverage T u i := rfmRateAverage_pos hT hu_pos hu_cont i
  refine ⟨rfmRateAverage T u i / rfmRateAverage T u j, div_pos hi_avg hj_pos, fun t ht ↦ ?_⟩
  rw [hIV.2 i hi_odd.pos (Nat.lt_of_succ_lt hi_lt) t ht,
    hIV.2 j (Nat.succ_pos i.val) hi_lt t ht, div_mul_cancel₀ _ hj_pos.ne']

/-- Condition `(V)` implies Condition `(II)` with $\alpha_i = \bar{u}_i / \bar{u}_{i+1} > 0$. -/
theorem satisfiesRFMNoGOEConditionII_of_V {n : ℕ} {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hV : SatisfiesRFMNoGOEConditionV T u) : SatisfiesRFMNoGOEConditionII T u := by
  refine ⟨hV.1, fun i hi_even hi_lt ↦ ?_⟩
  let j : Fin (n + 1) := ⟨i.val + 1, Nat.succ_lt_succ hi_lt⟩
  have hj_lt : j.val < n := by
    obtain ⟨w, hw⟩ := hV.1
    obtain ⟨m, hm⟩ := hi_even
    dsimp only [j]
    omega
  have hj_pos : 0 < rfmRateAverage T u j := rfmRateAverage_pos hT hu_pos hu_cont j
  have hi_avg : 0 < rfmRateAverage T u i := rfmRateAverage_pos hT hu_pos hu_cont i
  refine ⟨rfmRateAverage T u i / rfmRateAverage T u j, div_pos hi_avg hj_pos, fun t ht ↦ ?_⟩
  rw [hV.2 i hi_lt t ht, hV.2 j hj_lt t ht, div_mul_cancel₀ _ hj_pos.ne']

/-- Condition `(VI)` implies Condition `(III)` with $\alpha_i = \bar{u}_i / \bar{u}_{i+1} > 0$. -/
theorem satisfiesRFMNoGOEConditionIII_of_VI {n : ℕ} {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hVI : SatisfiesRFMNoGOEConditionVI T u) : SatisfiesRFMNoGOEConditionIII T u := by
  refine ⟨hVI.1, fun i hi_odd hi_lt ↦ ?_⟩
  let j : Fin (n + 1) := ⟨i.val + 1, Nat.succ_lt_succ hi_lt⟩
  have hj_pos : 0 < rfmRateAverage T u j := rfmRateAverage_pos hT hu_pos hu_cont j
  have hi_avg : 0 < rfmRateAverage T u i := rfmRateAverage_pos hT hu_pos hu_cont i
  refine ⟨rfmRateAverage T u i / rfmRateAverage T u j, div_pos hi_avg hj_pos, fun t ht ↦ ?_⟩
  rw [hVI.2 i hi_odd.pos t ht, hVI.2 j (Nat.succ_pos i.val) t ht, div_mul_cancel₀ _ hj_pos.ne']

end Conditions

/-! ## Inductive Moment Trichotomies for Cases `(I)`, `(II)`, and `(III)` -/

section MomentTrichotomies

private lemma fin_one_eq_mk {n : ℕ} [NeZero n] :
    (1 : Fin (n + 1)) = ⟨1, Nat.succ_lt_succ (NeZero.pos n)⟩ :=
  Fin.ext (Nat.mod_eq_of_lt (Nat.succ_lt_succ (NeZero.pos n)))

private lemma caseI_odd_chain {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T)
    (hI : SatisfiesRFMNoGOEConditionI T u) :
    ∀ (m : ℕ) (hm : 2 * m + 1 < n),
      0 < rfmMoment2 T u 0 1 ∨
        (rfmMoment2 T u 0 1 = 0 ∧
          ∀ t, rfmShiftedPeriodicSol T u t ⟨0, NeZero.pos n⟩ = 0) ∨
        rfmMoment2 T u ⟨2 * m + 2, by omega⟩ (2 * m + 2) < 0 := by
  have huBar_pos : ∀ i, 0 < rfmRateAverage T u i := rfmRateAverage_pos hT hu_pos hu_cont
  intro m
  induction m with
  | zero =>
    intro hm
    have h1_lt : 1 < n := by omega
    let i1 : Fin (n + 1) := 1
    have hi1_val : i1.val = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ (NeZero.pos n))
    have hi_odd : Odd i1.val := ⟨0, hi1_val⟩
    have hstep0 : i1.val + 1 < n := by
      change 1 % (n + 1) + 1 < n
      rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ (NeZero.pos n))]
      obtain ⟨w, hw⟩ := hI.1
      omega
    obtain ⟨α, hα_pos, hα⟩ := hI.2 1 hi_odd hstep0
    have hmul : rfmMoment2 T u 1 2 = α * rfmMoment2 T u ⟨2, by omega⟩ 2 := by
      have h1 := rfmMoment2_eq_mul_of_eqOn_Ico hT hu_per hα 2
      have hidx : (⟨(1 : Fin (n + 1)).val + 1, Nat.lt_succ_of_lt hstep0⟩ : Fin (n + 1)) =
          ⟨2, by omega⟩ := Fin.ext (by dsimp only; rw [hi1_val])
      rw [hidx] at h1
      exact h1
    have hge := rfmMoment2_zero_one_ge_first hT hu_pos hu_cont hu_per
    by_cases h22 : rfmMoment2 T u ⟨2, by omega⟩ 2 < 0
    · exact Or.inr (Or.inr h22)
    · push Not at h22
      have h12_nn : 0 ≤ rfmMoment2 T u 1 2 := by rw [hmul]; exact mul_nonneg hα_pos.le h22
      have h01_nn : 0 ≤ rfmMoment2 T u 0 1 := le_trans (mul_nonneg h12_nn (sq_nonneg _)) hge
      rcases lt_or_eq_of_le h01_nn with hpos | heq
      · exact Or.inl hpos
      · refine Or.inr (Or.inl ⟨heq.symm, fun t ↦ ?_⟩)
        by_contra hne
        have hgt := rfmMoment2_zero_one_gt_first_of_exists_ne_zero hT hu_pos hu_cont hu_per ⟨t, hne⟩
        linarith [mul_nonneg h12_nn
          (sq_nonneg (rfmEquilibrium (rfmRateAverage T u) ⟨0, NeZero.pos n⟩))]
  | succ m ih =>
    intro hm
    rcases ih (by omega) with hpos | heq | hprev
    · exact Or.inl hpos
    · exact Or.inr (Or.inl heq)
    · obtain ⟨w, hw⟩ := hI.1
      let k : Fin n := ⟨2 * m + 2, by omega⟩
      have hk_val : k.val = 2 * m + 2 := rfl
      have hk_odd : Odd k.succ.val := ⟨m + 1, by simp only [Fin.val_succ, hk_val]; omega⟩
      have hk_step : k.succ.val + 1 < n := by simp only [Fin.val_succ, hk_val]; omega
      obtain ⟨α, hα_pos, hα⟩ := hI.2 k.succ hk_odd hk_step
      have hmul : rfmMoment2 T u k.succ (k.val + 2) =
          α * rfmMoment2 T u ⟨2 * (m + 1) + 2, by omega⟩ (2 * (m + 1) + 2) := by
        have h1 := rfmMoment2_eq_mul_of_eqOn_Ico hT hu_per hα (k.val + 2)
        have hidx : (⟨k.succ.val + 1, Nat.lt_succ_of_lt hk_step⟩ : Fin (n + 1)) =
            ⟨2 * (m + 1) + 2, by omega⟩ :=
          Fin.ext (by dsimp only [k]; simp only [Fin.val_succ]; omega)
        have hval : k.val + 2 = 2 * (m + 1) + 2 := by omega
        rw [hidx, hval] at h1
        exact h1
      have hge := rfmMoment2_zero_one_ge hT hu_pos hu_cont hu_per k
      have hek_lt : rfmEquilibrium (rfmRateAverage T u) k < 1 :=
        rfmEquilibrium_lt_one huBar_pos k
      have hprev' : rfmMoment2 T u k.castSucc k.val < 0 := by
        have hc : k.castSucc = ⟨2 * m + 2, by omega⟩ :=
          Fin.ext (by dsimp only [k]; simp only [Fin.val_castSucc])
        rw [hc, hk_val]
        exact hprev
      have hterm2_pos :
          0 < -(rfmMoment2 T u k.castSucc k.val *
            (1 - rfmEquilibrium (rfmRateAverage T u) k) ^ 2) :=
        neg_pos.mpr (mul_neg_of_neg_of_pos hprev' (sq_pos_of_pos (sub_pos.mpr hek_lt)))
      by_cases hnext : rfmMoment2 T u ⟨2 * (m + 1) + 2, by omega⟩ (2 * (m + 1) + 2) < 0
      · exact Or.inr (Or.inr hnext)
      · push Not at hnext
        have hterm1_nn :
            0 ≤ rfmMoment2 T u k.succ (k.val + 2) *
              (rfmEquilibrium (rfmRateAverage T u) k) ^ 2 := by
          rw [hmul]
          exact mul_nonneg (mul_nonneg hα_pos.le hnext) (sq_nonneg _)
        exact Or.inl (by linarith)

/-- Under Condition `(I)` (`0 < T`), either $\eta_{0,1} > 0$, or $\eta_{0,1} = 0$ and the first
shifted coordinate $z_1(t)$ vanishes identically. -/
theorem rfmMoment2_zero_one_pos_or_first_eq_zero_of_caseI {n : ℕ} [NeZero n]
    {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t)
    (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T)
    (hI : SatisfiesRFMNoGOEConditionI T u) :
    0 < rfmMoment2 T u 0 1 ∨
      (rfmMoment2 T u 0 1 = 0 ∧
        ∀ t, rfmShiftedPeriodicSol T u t ⟨0, NeZero.pos n⟩ = 0) := by
  by_cases hn1 : n = 1
  · subst hn1
    have h12 : rfmMoment2 T u 1 2 = 0 := rfmMoment2_of_gt T u 1 (by decide : 1 < 2)
    have hge := rfmMoment2_zero_one_ge_first hT hu_pos hu_cont hu_per
    rw [h12, zero_mul] at hge
    rcases lt_or_eq_of_le hge with hpos | heq
    · exact Or.inl hpos
    · refine Or.inr ⟨heq.symm, fun t ↦ ?_⟩
      by_contra hne
      have hgt := rfmMoment2_zero_one_gt_first_of_exists_ne_zero hT hu_pos hu_cont hu_per ⟨t, hne⟩
      rw [h12, zero_mul] at hgt
      linarith
  · obtain ⟨w, hw⟩ := hI.1
    have hw_pos : 1 ≤ w := by omega
    rcases caseI_odd_chain hT hu_pos hu_cont hu_per hI (w - 1) (by omega) with hpos | heq | hlast
    · exact Or.inl hpos
    · exact Or.inr heq
    · have hge := rfmMoment2_zero_one_ge_last hT hu_pos hu_cont hu_per
      have huBar_pos : ∀ i, 0 < rfmRateAverage T u i := rfmRateAverage_pos hT hu_pos hu_cont
      have heL_lt :
          rfmEquilibrium (rfmRateAverage T u) ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ < 1 :=
        rfmEquilibrium_lt_one huBar_pos _
      have hidx : (⟨2 * (w - 1) + 2, by omega⟩ : Fin (n + 1)) =
          ⟨n - 1, Nat.lt_succ_of_lt (Nat.sub_lt (NeZero.pos n) one_pos)⟩ :=
        Fin.ext (by dsimp only; omega)
      have hval : 2 * (w - 1) + 2 = n - 1 := by omega
      rw [hidx, hval] at hlast
      have hpos_rhs :
          0 < -(rfmMoment2 T u
              ⟨n - 1, Nat.lt_succ_of_lt (Nat.sub_lt (NeZero.pos n) one_pos)⟩ (n - 1) *
            (1 - rfmEquilibrium (rfmRateAverage T u)
              ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩) ^ 2) :=
        neg_pos.mpr (mul_neg_of_neg_of_pos hlast (sq_pos_of_pos (sub_pos.mpr heL_lt)))
      exact Or.inl (lt_of_lt_of_le hpos_rhs hge)

private lemma caseII_even_chain {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T)
    (hII : SatisfiesRFMNoGOEConditionII T u) :
    ∀ (r m : ℕ) (hm : 2 * m + 1 + 2 * r = n - 1),
      rfmMoment2 T u ⟨2 * m + 1, by omega⟩ (2 * m + 1) < 0 → 0 < rfmMoment2 T u 0 1 := by
  have huBar_pos : ∀ i, 0 < rfmRateAverage T u i := rfmRateAverage_pos hT hu_pos hu_cont
  intro r
  induction r with
  | zero =>
    intro m hm hneg
    have hge := rfmMoment2_zero_one_ge_last hT hu_pos hu_cont hu_per
    have heL_lt :
        rfmEquilibrium (rfmRateAverage T u) ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ < 1 :=
      rfmEquilibrium_lt_one huBar_pos _
    have hidx : (⟨2 * m + 1, by omega⟩ : Fin (n + 1)) =
        ⟨n - 1, Nat.lt_succ_of_lt (Nat.sub_lt (NeZero.pos n) one_pos)⟩ :=
      Fin.ext (by dsimp only; omega)
    have hval : 2 * m + 1 = n - 1 := by omega
    rw [hidx, hval] at hneg
    have hpos_rhs :
        0 < -(rfmMoment2 T u
            ⟨n - 1, Nat.lt_succ_of_lt (Nat.sub_lt (NeZero.pos n) one_pos)⟩ (n - 1) *
          (1 - rfmEquilibrium (rfmRateAverage T u)
            ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩) ^ 2) :=
      neg_pos.mpr (mul_neg_of_neg_of_pos hneg (sq_pos_of_pos (sub_pos.mpr heL_lt)))
    exact lt_of_lt_of_le hpos_rhs hge
  | succ r ih =>
    intro m hm hneg
    let k : Fin n := ⟨2 * m + 1, by omega⟩
    have hk_val : k.val = 2 * m + 1 := rfl
    have hk_even : Even k.succ.val := ⟨m + 1, by simp only [Fin.val_succ, hk_val]; omega⟩
    have hk_lt : k.succ.val < n := by simp only [Fin.val_succ, hk_val]; omega
    obtain ⟨α, hα_pos, hα⟩ := hII.2 k.succ hk_even hk_lt
    have hmul : rfmMoment2 T u k.succ (k.val + 2) =
        α * rfmMoment2 T u ⟨2 * (m + 1) + 1, by omega⟩ (2 * (m + 1) + 1) := by
      have h1 := rfmMoment2_eq_mul_of_eqOn_Ico hT hu_per hα (k.val + 2)
      have hidx : (⟨k.succ.val + 1, Nat.succ_lt_succ hk_lt⟩ : Fin (n + 1)) =
          ⟨2 * (m + 1) + 1, by omega⟩ :=
        Fin.ext (by dsimp only [k]; simp only [Fin.val_succ]; omega)
      have hval : k.val + 2 = 2 * (m + 1) + 1 := by omega
      rw [hidx, hval] at h1
      exact h1
    have hge := rfmMoment2_zero_one_ge hT hu_pos hu_cont hu_per k
    have hek_lt : rfmEquilibrium (rfmRateAverage T u) k < 1 := rfmEquilibrium_lt_one huBar_pos k
    have hneg' : rfmMoment2 T u k.castSucc k.val < 0 := by
      have hc : k.castSucc = ⟨2 * m + 1, by omega⟩ :=
        Fin.ext (by dsimp only [k]; simp only [Fin.val_castSucc])
      rw [hc, hk_val]
      exact hneg
    have hterm2_pos :
        0 < -(rfmMoment2 T u k.castSucc k.val * (1 - rfmEquilibrium (rfmRateAverage T u) k) ^ 2) :=
      neg_pos.mpr (mul_neg_of_neg_of_pos hneg' (sq_pos_of_pos (sub_pos.mpr hek_lt)))
    by_cases hnext : rfmMoment2 T u ⟨2 * (m + 1) + 1, by omega⟩ (2 * (m + 1) + 1) < 0
    · exact ih (m + 1) (by omega) hnext
    · push Not at hnext
      have hterm1_nn :
          0 ≤ rfmMoment2 T u k.succ (k.val + 2) *
            (rfmEquilibrium (rfmRateAverage T u) k) ^ 2 := by
        rw [hmul]
        exact mul_nonneg (mul_nonneg hα_pos.le hnext) (sq_nonneg _)
      linarith

/-- Under Condition `(II)` (`0 < T`), either $\eta_{0,1} > 0$, or $\eta_{0,1} = 0$ and the second
shifted coordinate $z_2(t)$ vanishes identically. -/
theorem rfmMoment2_zero_one_pos_or_second_eq_zero_of_caseII {n : ℕ} [NeZero n]
    {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t)
    (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T)
    (hII : SatisfiesRFMNoGOEConditionII T u) :
    0 < rfmMoment2 T u 0 1 ∨
      (rfmMoment2 T u 0 1 = 0 ∧
        ∀ t, rfmShiftedPeriodicSol T u t ⟨1, by
          obtain ⟨w, hw⟩ := hII.1
          have := NeZero.pos n
          omega⟩ = 0) := by
  have huBar_pos : ∀ i, 0 < rfmRateAverage T u i := rfmRateAverage_pos hT hu_pos hu_cont
  obtain ⟨w, hw⟩ := hII.1
  have hn_pos : 0 < n := NeZero.pos n
  have hw_pos : 1 ≤ w := by omega
  obtain ⟨α₀, hα₀_pos, hα₀⟩ := hII.2 0 ⟨0, rfl⟩ hn_pos
  have hmul0 : rfmMoment2 T u 0 1 = α₀ * rfmMoment2 T u 1 1 := by
    have h1 := rfmMoment2_eq_mul_of_eqOn_Ico hT hu_per hα₀ 1
    have hidx : (⟨(0 : Fin (n + 1)).val + 1, Nat.succ_lt_succ hn_pos⟩ : Fin (n + 1)) = 1 :=
      fin_one_eq_mk.symm
    rw [hidx] at h1
    exact h1
  rcases lt_trichotomy (rfmMoment2 T u 1 1) 0 with h11_neg | h11_zero | h11_pos
  · have h11_neg' : rfmMoment2 T u ⟨2 * 0 + 1, by omega⟩ (2 * 0 + 1) < 0 := by
      have hf : (⟨2 * 0 + 1, by omega⟩ : Fin (n + 1)) = 1 := fin_one_eq_mk.symm
      rw [hf]
      exact h11_neg
    exact Or.inl (caseII_even_chain hT hu_pos hu_cont hu_per hII (w - 1) 0 (by omega) h11_neg')
  · have h01_zero : rfmMoment2 T u 0 1 = 0 := by rw [hmul0, h11_zero, mul_zero]
    let k1 : Fin n := ⟨1, by omega⟩
    have hk1_val : k1.val = 1 := rfl
    have hk1_cc : k1.castSucc = (1 : Fin (n + 1)) := fin_one_eq_mk.symm
    have hge1 := rfmMoment2_zero_one_ge hT hu_pos hu_cont hu_per k1
    rw [h01_zero, hk1_cc, hk1_val, h11_zero, zero_mul, sub_zero] at hge1
    have he1_pos : 0 < rfmEquilibrium (rfmRateAverage T u) k1 := rfmEquilibrium_pos huBar_pos k1
    have h23_le : rfmMoment2 T u k1.succ (k1.val + 2) ≤ 0 :=
      nonpos_of_mul_nonpos_left hge1 (sq_pos_of_pos he1_pos)
    rcases lt_or_eq_of_le h23_le with h23_lt | h23_eq
    · exfalso
      have hn_gt2 : 2 < n := by
        by_contra hle
        have hn2 : n = 2 := by omega
        subst hn2
        have hgt : rfmMoment2 T u k1.succ (k1.val + 2) = 0 :=
          rfmMoment2_of_gt T u k1.succ (by simp only [hk1_val]; omega)
        linarith
      have hk1_even : Even k1.succ.val := ⟨1, by simp only [Fin.val_succ, hk1_val]⟩
      have hk1_lt : k1.succ.val < n := by simp only [Fin.val_succ, hk1_val]; omega
      obtain ⟨α₂, hα₂_pos, hα₂⟩ := hII.2 k1.succ hk1_even hk1_lt
      have hmul2 : rfmMoment2 T u k1.succ (k1.val + 2) =
          α₂ * rfmMoment2 T u ⟨3, by omega⟩ 3 := by
        have h1 := rfmMoment2_eq_mul_of_eqOn_Ico hT hu_per hα₂ (k1.val + 2)
        have hidx : (⟨k1.succ.val + 1, Nat.succ_lt_succ hk1_lt⟩ : Fin (n + 1)) =
            ⟨3, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_succ, hk1_val])
        have hval : k1.val + 2 = 3 := by omega
        rw [hidx, hval] at h1
        exact h1
      have h33_neg : rfmMoment2 T u ⟨3, by omega⟩ 3 < 0 := by
        rw [hmul2] at h23_lt
        exact ((mul_neg_iff.mp h23_lt).resolve_right (fun h ↦ lt_asymm hα₂_pos h.1)).2
      have h01_pos :=
        caseII_even_chain hT hu_pos hu_cont hu_per hII (w - 2) 1 (by omega) h33_neg
      linarith
    · refine Or.inr ⟨h01_zero, fun t ↦ ?_⟩
      by_contra hne
      have hgt :=
        rfmMoment2_zero_one_gt_of_exists_ne_zero hT hu_pos hu_cont hu_per (k := k1) ⟨t, hne⟩
      rw [h01_zero, hk1_cc, hk1_val, h11_zero, zero_mul, sub_zero, h23_eq, zero_mul] at hgt
      exact lt_irrefl 0 hgt
  · exact Or.inl (by rw [hmul0]; exact mul_pos hα₀_pos h11_pos)

private lemma caseIII_odd_down {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T)
    (hIII : SatisfiesRFMNoGOEConditionIII T u) :
    ∀ (r : ℕ) (hr : 2 * r + 1 < n),
      0 < rfmMoment2 T u ⟨2 * r + 1, by omega⟩ (2 * r + 2) → 0 < rfmMoment2 T u 0 1 := by
  have huBar_pos : ∀ i, 0 < rfmRateAverage T u i := rfmRateAverage_pos hT hu_pos hu_cont
  intro r
  induction r with
  | zero =>
    intro hr hpos
    have hpos0 : 0 < rfmMoment2 T u 1 2 := by
      have hf : (⟨2 * 0 + 1, by omega⟩ : Fin (n + 1)) = 1 := fin_one_eq_mk.symm
      rw [hf] at hpos
      exact hpos
    have hge := rfmMoment2_zero_one_ge_first hT hu_pos hu_cont hu_per
    have he0_pos : 0 < rfmEquilibrium (rfmRateAverage T u) ⟨0, NeZero.pos n⟩ :=
      rfmEquilibrium_pos huBar_pos ⟨0, NeZero.pos n⟩
    exact lt_of_lt_of_le (mul_pos hpos0 (sq_pos_of_pos he0_pos)) hge
  | succ r ih =>
    intro hr hpos
    let k : Fin n := ⟨2 * r + 2, by omega⟩
    have hk_val : k.val = 2 * r + 2 := rfl
    let iR : Fin (n + 1) := ⟨2 * r + 1, by omega⟩
    have hiR_val : iR.val = 2 * r + 1 := rfl
    have hiR_odd : Odd iR.val := ⟨r, rfl⟩
    have hiR_lt : iR.val < n := by dsimp only [iR]; omega
    obtain ⟨α, hα_pos, hα⟩ := hIII.2 iR hiR_odd hiR_lt
    have hmul : rfmMoment2 T u iR (2 * r + 2) = α * rfmMoment2 T u k.castSucc k.val := by
      have h1 := rfmMoment2_eq_mul_of_eqOn_Ico hT hu_per hα (2 * r + 2)
      have hidx : (⟨iR.val + 1, Nat.succ_lt_succ hiR_lt⟩ : Fin (n + 1)) = k.castSucc :=
        Fin.ext (by dsimp only [k]; simp only [Fin.val_castSucc, hiR_val])
      rw [hidx] at h1
      exact h1
    have hge := rfmMoment2_zero_one_ge hT hu_pos hu_cont hu_per k
    have hek_pos : 0 < rfmEquilibrium (rfmRateAverage T u) k := rfmEquilibrium_pos huBar_pos k
    have hpos' : 0 < rfmMoment2 T u k.succ (k.val + 2) := by
      have hs : k.succ = ⟨2 * (r + 1) + 1, by omega⟩ :=
        Fin.ext (by dsimp only [k]; simp only [Fin.val_succ]; omega)
      have hv : k.val + 2 = 2 * (r + 1) + 2 := by omega
      rw [hs, hv]
      exact hpos
    have hterm1_pos :
        0 < rfmMoment2 T u k.succ (k.val + 2) * (rfmEquilibrium (rfmRateAverage T u) k) ^ 2 :=
      mul_pos hpos' (sq_pos_of_pos hek_pos)
    by_cases hprev : 0 < rfmMoment2 T u iR (2 * r + 2)
    · exact ih (by omega) hprev
    · push Not at hprev
      rw [hmul] at hprev
      have hcc_le : rfmMoment2 T u k.castSucc k.val ≤ 0 :=
        nonpos_of_mul_nonpos_right hprev hα_pos
      have hterm2_nn :
          0 ≤ -(rfmMoment2 T u k.castSucc k.val *
            (1 - rfmEquilibrium (rfmRateAverage T u) k) ^ 2) :=
        neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hcc_le (sq_nonneg _))
      linarith

/-- Under Condition `(III)` (`0 < T`), either $\eta_{0,1} > 0$, or $\eta_{0,1} = 0$ and the
$(n - 1)$-th shifted coordinate $z_{n-1}(t)$ vanishes identically. -/
theorem rfmMoment2_zero_one_pos_or_penult_eq_zero_of_caseIII {n : ℕ} [NeZero n]
    {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t)
    (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T)
    (hIII : SatisfiesRFMNoGOEConditionIII T u) :
    0 < rfmMoment2 T u 0 1 ∨
      (rfmMoment2 T u 0 1 = 0 ∧
        ∀ t, rfmShiftedPeriodicSol T u t ⟨n - 2, by
          obtain ⟨w, hw⟩ := hIII.1
          have := NeZero.pos n
          omega⟩ = 0) := by
  have huBar_pos : ∀ i, 0 < rfmRateAverage T u i := rfmRateAverage_pos hT hu_pos hu_cont
  obtain ⟨w, hw⟩ := hIII.1
  have hn_pos : 0 < n := NeZero.pos n
  have hw_pos : 1 ≤ w := by omega
  let iL : Fin (n + 1) := ⟨n - 1, by omega⟩
  have hiL_val : iL.val = n - 1 := rfl
  have hiL_odd : Odd iL.val := ⟨w - 1, by omega⟩
  have hiL_lt : iL.val < n := by dsimp only [iL]; omega
  obtain ⟨αL, hαL_pos, hαL⟩ := hIII.2 iL hiL_odd hiL_lt
  have hmulL : rfmMoment2 T u iL n = αL * rfmMoment2 T u (Fin.last n) n := by
    have h1 := rfmMoment2_eq_mul_of_eqOn_Ico hT hu_per hαL n
    have hidx : (⟨iL.val + 1, Nat.succ_lt_succ hiL_lt⟩ : Fin (n + 1)) = Fin.last n :=
      Fin.ext (by simp only [Fin.val_last, hiL_val]; omega)
    rw [hidx] at h1
    exact h1
  have hcon := rfmMoment2_zero_one_eq_neg_last hT hu_pos hu_cont hu_per
  have hrel : rfmMoment2 T u iL n = -(αL * rfmMoment2 T u 0 1) := by rw [hmulL, hcon]; ring
  rcases lt_trichotomy (rfmMoment2 T u 0 1) 0 with h01_neg | h01_zero | h01_pos
  · exfalso
    have hiL_pos : 0 < rfmMoment2 T u ⟨2 * (w - 1) + 1, by omega⟩ (2 * (w - 1) + 2) := by
      have hidx : (⟨2 * (w - 1) + 1, by omega⟩ : Fin (n + 1)) = iL :=
        Fin.ext (by dsimp only [iL]; omega)
      have hval : 2 * (w - 1) + 2 = n := by omega
      rw [hidx, hval, hrel]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg hαL_pos h01_neg)
    have h01_gt := caseIII_odd_down hT hu_pos hu_cont hu_per hIII (w - 1) (by omega) hiL_pos
    linarith
  · let kP : Fin n := ⟨n - 2, by omega⟩
    have hkP_val : kP.val = n - 2 := rfl
    have hgeP := rfmMoment2_zero_one_ge hT hu_pos hu_cont hu_per kP
    have hiL_zero : rfmMoment2 T u kP.succ (kP.val + 2) = 0 := by
      have hidx : kP.succ = iL := Fin.ext (by simp only [Fin.val_succ, hkP_val, hiL_val]; omega)
      have hval : kP.val + 2 = n := by omega
      rw [hidx, hval, hrel, h01_zero, mul_zero, neg_zero]
    rw [h01_zero, hiL_zero, zero_mul, zero_sub, neg_nonpos] at hgeP
    have heP_lt : rfmEquilibrium (rfmRateAverage T u) kP < 1 := rfmEquilibrium_lt_one huBar_pos kP
    have hcc_nn : 0 ≤ rfmMoment2 T u kP.castSucc kP.val :=
      nonneg_of_mul_nonneg_left hgeP (sq_pos_of_pos (sub_pos.mpr heP_lt))
    rcases lt_or_eq_of_le hcc_nn with hcc_pos | hcc_eq
    · exfalso
      have hw_gt1 : 2 ≤ w := by
        by_contra hle
        have hn2 : n = 2 := by omega
        subst hn2
        have hzero : rfmMoment2 T u kP.castSucc kP.val = 0 := by
          have hc : kP.castSucc = 0 := Fin.ext rfl
          have hv : kP.val = 0 := rfl
          rw [hc, hv, rfmMoment2_zero_right]
        linarith
      let iP : Fin (n + 1) := ⟨n - 3, by omega⟩
      have hiP_val : iP.val = n - 3 := rfl
      have hiP_odd : Odd iP.val := ⟨w - 2, by dsimp only [iP]; omega⟩
      have hiP_lt : iP.val < n := by dsimp only [iP]; omega
      obtain ⟨αP, hαP_pos, hαP⟩ := hIII.2 iP hiP_odd hiP_lt
      have hmulP : rfmMoment2 T u iP (n - 2) = αP * rfmMoment2 T u kP.castSucc kP.val := by
        have h1 := rfmMoment2_eq_mul_of_eqOn_Ico hT hu_per hαP (n - 2)
        have hidx : (⟨iP.val + 1, Nat.succ_lt_succ hiP_lt⟩ : Fin (n + 1)) = kP.castSucc :=
          Fin.ext (by simp only [Fin.val_castSucc, hiP_val, hkP_val]; omega)
        have hval : n - 2 = kP.val := rfl
        rw [hidx, hval] at h1
        exact h1
      have hprev_pos : 0 < rfmMoment2 T u ⟨2 * (w - 2) + 1, by omega⟩ (2 * (w - 2) + 2) := by
        have hidx : (⟨2 * (w - 2) + 1, by omega⟩ : Fin (n + 1)) = iP :=
          Fin.ext (by dsimp only [iP]; omega)
        have hval : 2 * (w - 2) + 2 = n - 2 := by omega
        rw [hidx, hval, hmulP]
        exact mul_pos hαP_pos hcc_pos
      have h01_gt :=
        caseIII_odd_down hT hu_pos hu_cont hu_per hIII (w - 2) (by omega) hprev_pos
      linarith
    · refine Or.inr ⟨h01_zero, fun t ↦ ?_⟩
      by_contra hne
      have hgt :=
        rfmMoment2_zero_one_gt_of_exists_ne_zero hT hu_pos hu_cont hu_per (k := kP) ⟨t, hne⟩
      rw [h01_zero, hiL_zero, zero_mul, ← hcc_eq, zero_mul, sub_zero] at hgt
      exact lt_irrefl 0 hgt
  · exact Or.inl h01_pos

end MomentTrichotomies

/-! ## No Gain of Entrainment under Conditions `(I)`–`(VI)` -/

section MainTheorem

/-- **Case `(I)`**: if $n$ is odd and all internal transition rates are proportional in
pairs on $[0, T)$, then the $n$-dimensional RFM admits no Gain of Entrainment ($R_P \le R_C$). -/
theorem rfm_no_goe_caseI {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T)
    (hI : SatisfiesRFMNoGOEConditionI T u) : ¬ HasRFMGainOfEntrainment T u := by
  have h01 : 0 ≤ rfmMoment2 T u 0 1 := by
    rcases rfmMoment2_zero_one_pos_or_first_eq_zero_of_caseI hT hu_pos hu_cont hu_per hI with
      hpos | ⟨heq, _⟩
    · exact hpos.le
    · exact heq.ge
  exact not_hasRFMGainOfEntrainment_of_rfmMoment2_nonneg hT hu_pos hu_cont hu_per h01

/-- **Case `(II)`**: if $n$ is even and all even-indexed transition rates are
proportional to their successors on $[0, T)$, then the $n$-dimensional RFM admits no Gain of
Entrainment ($R_P \le R_C$). -/
theorem rfm_no_goe_caseII {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T)
    (hII : SatisfiesRFMNoGOEConditionII T u) : ¬ HasRFMGainOfEntrainment T u := by
  have h01 : 0 ≤ rfmMoment2 T u 0 1 := by
    rcases rfmMoment2_zero_one_pos_or_second_eq_zero_of_caseII hT hu_pos hu_cont hu_per hII with
      hpos | ⟨heq, _⟩
    · exact hpos.le
    · exact heq.ge
  exact not_hasRFMGainOfEntrainment_of_rfmMoment2_nonneg hT hu_pos hu_cont hu_per h01

/-- **Case `(III)`**: if $n$ is even and all odd-indexed transition rates are
proportional to their successors on $[0, T)$, then the $n$-dimensional RFM admits no Gain of
Entrainment ($R_P \le R_C$). -/
theorem rfm_no_goe_caseIII {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T)
    (hIII : SatisfiesRFMNoGOEConditionIII T u) : ¬ HasRFMGainOfEntrainment T u := by
  have h01 : 0 ≤ rfmMoment2 T u 0 1 := by
    rcases rfmMoment2_zero_one_pos_or_penult_eq_zero_of_caseIII hT hu_pos hu_cont hu_per hIII with
      hpos | ⟨heq, _⟩
    · exact hpos.le
    · exact heq.ge
  exact not_hasRFMGainOfEntrainment_of_rfmMoment2_nonneg hT hu_pos hu_cont hu_per h01

/-- **Case `(IV)`**: if $n$ is odd and all internal transition rates
$u_1, \dots, u_{n-1}$ are constant on $[0, T)$, then the $n$-dimensional RFM admits no Gain of
Entrainment ($R_P \le R_C$). -/
theorem rfm_no_goe_caseIV {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T)
    (hIV : SatisfiesRFMNoGOEConditionIV T u) : ¬ HasRFMGainOfEntrainment T u :=
  rfm_no_goe_caseI hT hu_pos hu_cont hu_per
    (satisfiesRFMNoGOEConditionI_of_IV hT hu_pos hu_cont hIV)

/-- **Case `(V)`**: if $n$ is even and all transition rates $u_0, \dots, u_{n-1}$
except the exit rate $u_n$ are constant on $[0, T)$, then the $n$-dimensional RFM admits no Gain
of Entrainment ($R_P \le R_C$). -/
theorem rfm_no_goe_caseV {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T)
    (hV : SatisfiesRFMNoGOEConditionV T u) : ¬ HasRFMGainOfEntrainment T u :=
  rfm_no_goe_caseII hT hu_pos hu_cont hu_per
    (satisfiesRFMNoGOEConditionII_of_V hT hu_pos hu_cont hV)

/-- **Case `(VI)`**: if $n$ is even and all transition rates $u_1, \dots, u_n$ except
the initiation rate $u_0$ are constant on $[0, T)$, then the $n$-dimensional RFM admits no Gain
of Entrainment ($R_P \le R_C$). -/
theorem rfm_no_goe_caseVI {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T)
    (hVI : SatisfiesRFMNoGOEConditionVI T u) : ¬ HasRFMGainOfEntrainment T u :=
  rfm_no_goe_caseIII hT hu_pos hu_cont hu_per
    (satisfiesRFMNoGOEConditionIII_of_VI hT hu_pos hu_cont hVI)

/-- **Main No-GOE Theorem**: for any $n \ge 1$, $T > 0$, and continuous, strictly
positive, jointly $T$-periodic transition rates $u_0, \dots, u_n$, if any of the six conditions
`(I)`–`(VI)` holds (`Papers.«arxiv-2210.10404».SatisfiesRFMNoGOECondition T u`), then the
$n$-dimensional RFM admits no Gain of Entrainment ($R_P \le R_C$). -/
theorem rfm_no_goe_of_main_conditions {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) (hcond : SatisfiesRFMNoGOECondition T u) :
    ¬ HasRFMGainOfEntrainment T u := by
  rcases hcond with hI | hII | hIII | hIV | hV | hVI
  · exact rfm_no_goe_caseI hT hu_pos hu_cont hu_per hI
  · exact rfm_no_goe_caseII hT hu_pos hu_cont hu_per hII
  · exact rfm_no_goe_caseIII hT hu_pos hu_cont hu_per hIII
  · exact rfm_no_goe_caseIV hT hu_pos hu_cont hu_per hIV
  · exact rfm_no_goe_caseV hT hu_pos hu_cont hu_per hV
  · exact rfm_no_goe_caseVI hT hu_pos hu_cont hu_per hVI

end MainTheorem

/-! ## Strict Loss of Entrainment ($R_P < R_C$) for Non-Degenerate Solutions -/

section StrictLossOfEntrainment

/-- **Strict loss of entrainment, Case `(I)`**: if Condition `(I)` holds and the unique
$T$-periodic solution is non-degenerate, then $R_P < R_C$. -/
theorem rfm_strict_loe_caseI {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T)
    (hI : SatisfiesRFMNoGOEConditionI T u)
    (hnondeg : IsRFMNonDegenerateSol (rfmPeriodicSol T u)) :
    rfmPeriodicProductionRate T u < rfmConstantProductionRate (rfmRateAverage T u) := by
  have h01 : 0 < rfmMoment2 T u 0 1 := by
    rcases rfmMoment2_zero_one_pos_or_first_eq_zero_of_caseI hT hu_pos hu_cont hu_per hI with
      hpos | ⟨_, hz⟩
    · exact hpos
    · exfalso
      obtain ⟨t, ht⟩ := hnondeg.exists_ne_of_const ⟨0, NeZero.pos n⟩
        (rfmEquilibrium (rfmRateAverage T u) ⟨0, NeZero.pos n⟩)
      exact ht (sub_eq_zero.mp (hz t))
  exact rfmPeriodicProductionRate_lt_of_rfmMoment2_pos hT hu_pos hu_cont hu_per h01

/-- **Strict loss of entrainment, Case `(II)`**: if Condition `(II)` holds and the unique
$T$-periodic solution is non-degenerate, then $R_P < R_C$. -/
theorem rfm_strict_loe_caseII {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T)
    (hII : SatisfiesRFMNoGOEConditionII T u)
    (hnondeg : IsRFMNonDegenerateSol (rfmPeriodicSol T u)) :
    rfmPeriodicProductionRate T u < rfmConstantProductionRate (rfmRateAverage T u) := by
  have h01 : 0 < rfmMoment2 T u 0 1 := by
    rcases rfmMoment2_zero_one_pos_or_second_eq_zero_of_caseII hT hu_pos hu_cont hu_per hII with
      hpos | ⟨_, hz⟩
    · exact hpos
    · exfalso
      let k1 : Fin n := ⟨1, by
        obtain ⟨w, hw⟩ := hII.1
        have := NeZero.pos n
        omega⟩
      obtain ⟨t, ht⟩ := hnondeg.exists_ne_of_const k1 (rfmEquilibrium (rfmRateAverage T u) k1)
      exact ht (sub_eq_zero.mp (hz t))
  exact rfmPeriodicProductionRate_lt_of_rfmMoment2_pos hT hu_pos hu_cont hu_per h01

/-- **Strict loss of entrainment, Case `(III)`**: if Condition `(III)` holds and the unique
$T$-periodic solution is non-degenerate, then $R_P < R_C$. -/
theorem rfm_strict_loe_caseIII {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T)
    (hIII : SatisfiesRFMNoGOEConditionIII T u)
    (hnondeg : IsRFMNonDegenerateSol (rfmPeriodicSol T u)) :
    rfmPeriodicProductionRate T u < rfmConstantProductionRate (rfmRateAverage T u) := by
  have h01 : 0 < rfmMoment2 T u 0 1 := by
    rcases rfmMoment2_zero_one_pos_or_penult_eq_zero_of_caseIII hT hu_pos hu_cont hu_per hIII with
      hpos | ⟨_, hz⟩
    · exact hpos
    · exfalso
      let kP : Fin n := ⟨n - 2, by
        obtain ⟨w, hw⟩ := hIII.1
        have := NeZero.pos n
        omega⟩
      obtain ⟨t, ht⟩ := hnondeg.exists_ne_of_const kP (rfmEquilibrium (rfmRateAverage T u) kP)
      exact ht (sub_eq_zero.mp (hz t))
  exact rfmPeriodicProductionRate_lt_of_rfmMoment2_pos hT hu_pos hu_cont hu_per h01

/-- **Strict loss of entrainment, Case `(IV)`**: if Condition `(IV)` holds and the unique
$T$-periodic solution is non-degenerate, then $R_P < R_C$. -/
theorem rfm_strict_loe_caseIV {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T)
    (hIV : SatisfiesRFMNoGOEConditionIV T u)
    (hnondeg : IsRFMNonDegenerateSol (rfmPeriodicSol T u)) :
    rfmPeriodicProductionRate T u < rfmConstantProductionRate (rfmRateAverage T u) :=
  rfm_strict_loe_caseI hT hu_pos hu_cont hu_per
    (satisfiesRFMNoGOEConditionI_of_IV hT hu_pos hu_cont hIV) hnondeg

/-- **Strict loss of entrainment, Case `(V)`**: if Condition `(V)` holds and the unique
$T$-periodic solution is non-degenerate, then $R_P < R_C$. -/
theorem rfm_strict_loe_caseV {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T)
    (hV : SatisfiesRFMNoGOEConditionV T u)
    (hnondeg : IsRFMNonDegenerateSol (rfmPeriodicSol T u)) :
    rfmPeriodicProductionRate T u < rfmConstantProductionRate (rfmRateAverage T u) :=
  rfm_strict_loe_caseII hT hu_pos hu_cont hu_per
    (satisfiesRFMNoGOEConditionII_of_V hT hu_pos hu_cont hV) hnondeg

/-- **Strict loss of entrainment, Case `(VI)`**: if Condition `(VI)` holds and the unique
$T$-periodic solution is non-degenerate, then $R_P < R_C$. -/
theorem rfm_strict_loe_caseVI {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T)
    (hVI : SatisfiesRFMNoGOEConditionVI T u)
    (hnondeg : IsRFMNonDegenerateSol (rfmPeriodicSol T u)) :
    rfmPeriodicProductionRate T u < rfmConstantProductionRate (rfmRateAverage T u) :=
  rfm_strict_loe_caseIII hT hu_pos hu_cont hu_per
    (satisfiesRFMNoGOEConditionIII_of_VI hT hu_pos hu_cont hVI) hnondeg

/-- **Strict Loss of Entrainment for Non-Degenerate Periodic Solutions**: if any of the six
conditions `(I)`–`(VI)` (`Papers.«arxiv-2210.10404».SatisfiesRFMNoGOECondition T u`) holds and the
unique $T$-periodic RFM solution is non-degenerate, then $R_P < R_C$ strictly. -/
theorem rfm_strict_loe_of_main_conditions {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) (hcond : SatisfiesRFMNoGOECondition T u)
    (hnondeg : IsRFMNonDegenerateSol (rfmPeriodicSol T u)) :
    rfmPeriodicProductionRate T u < rfmConstantProductionRate (rfmRateAverage T u) := by
  rcases hcond with hI | hII | hIII | hIV | hV | hVI
  · exact rfm_strict_loe_caseI hT hu_pos hu_cont hu_per hI hnondeg
  · exact rfm_strict_loe_caseII hT hu_pos hu_cont hu_per hII hnondeg
  · exact rfm_strict_loe_caseIII hT hu_pos hu_cont hu_per hIII hnondeg
  · exact rfm_strict_loe_caseIV hT hu_pos hu_cont hu_per hIV hnondeg
  · exact rfm_strict_loe_caseV hT hu_pos hu_cont hu_per hV hnondeg
  · exact rfm_strict_loe_caseVI hT hu_pos hu_cont hu_per hVI hnondeg

end StrictLossOfEntrainment

/-! ## Concrete Non-Degenerate Instantiations -/

section ConcreteInstantiations

/-- **Concrete strict loss of entrainment under cosine initiation modulation**: in any
$n$-dimensional RFM ($n \ge 1$) with cosine-modulated initiation rate
$u_0(t) = \bar{u}_0 + A \cos(2\pi t + \varphi)$ (`A ≠ 0`, `|A| < uBar0`) and strictly positive
constant remaining rates $c_1, \dots, c_n > 0$, the unique $1$-periodic solution is
non-degenerate and satisfies $R_P < R_C$ strictly (via Condition `(IV)` for odd $n$ and Condition
`(VI)` for even $n$). -/
theorem rfmCosineRate_init_strict_loe {n : ℕ} [NeZero n] {uBar0 A φ : ℝ} (hA_ne : A ≠ 0)
    (hA_lt : |A| < uBar0) {c : Fin n → ℝ} (hc_pos : ∀ k, 0 < c k) :
    let u : Fin (n + 1) → ℝ → ℝ := Fin.cons (rfmCosineRate uBar0 A φ) (fun k _ ↦ c k)
    rfmPeriodicProductionRate 1 u < rfmConstantProductionRate (rfmRateAverage 1 u) := by
  intro u
  have hu_pos : ∀ i t, 0 < u i t := fun i t ↦
    Fin.cases (rfmCosineRate_pos hA_lt t) (fun k ↦ hc_pos k) i
  have hu_cont : ∀ i, Continuous (u i) := fun i ↦
    Fin.cases (rfmCosineRate_continuous uBar0 A φ) (fun _ ↦ continuous_const) i
  have hu_per : ∀ i, Periodic (u i) 1 := fun i ↦
    Fin.cases (rfmCosineRate_periodic uBar0 A φ) (fun _ _ ↦ rfl) i
  have hnondeg : IsRFMNonDegenerateSol (rfmPeriodicSol 1 u) :=
    isRFMNonDegenerateSol_rfmCosineRate_zero hA_ne hA_lt hc_pos
  have htail_avg : ∀ i : Fin (n + 1), 0 < i.val → ∀ t ∈ Ico (0 : ℝ) 1,
      u i t = rfmRateAverage 1 u i := by
    intro i hi_pos _ _
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_val_ne hi_pos.ne')
    have hconst : u k.succ = fun _ ↦ c k := rfl
    rw [rfmRateAverage_def, hconst, Dynamics.periodAverage_const one_ne_zero]
  rcases Nat.even_or_odd n with heven | hodd
  · exact rfm_strict_loe_caseVI one_pos hu_pos hu_cont hu_per ⟨heven, htail_avg⟩ hnondeg
  · exact rfm_strict_loe_caseIV one_pos hu_pos hu_cont hu_per
      ⟨hodd, fun i hi_pos _ t ht ↦ htail_avg i hi_pos t ht⟩ hnondeg

/-- **Concrete strict loss of entrainment under cosine exit modulation**: in any
$n$-dimensional RFM ($n \ge 1$) with strictly positive constant rates $c_0, \dots, c_{n-1} > 0$
and cosine-modulated exit rate $u_n(t) = \bar{u}_n + A \cos(2\pi t + \varphi)$
(`A ≠ 0`, `|A| < uBarN`), the unique $1$-periodic solution is non-degenerate and satisfies
$R_P < R_C$ strictly (via Condition `(IV)` for odd $n$ and Condition `(V)` for even $n$). -/
theorem rfmCosineRate_exit_strict_loe {n : ℕ} [NeZero n] {c : Fin n → ℝ} (hc_pos : ∀ k, 0 < c k)
    {uBarN A φ : ℝ} (hA_ne : A ≠ 0) (hA_lt : |A| < uBarN) :
    let u : Fin (n + 1) → ℝ → ℝ := Fin.snoc (fun k _ ↦ c k) (rfmCosineRate uBarN A φ)
    rfmPeriodicProductionRate 1 u < rfmConstantProductionRate (rfmRateAverage 1 u) := by
  intro u
  have hu_pos : ∀ i t, 0 < u i t := fun i t ↦
    Fin.lastCases (by simpa only [u, Fin.snoc_last] using rfmCosineRate_pos hA_lt t)
      (fun k ↦ by simpa only [u, Fin.snoc_castSucc] using hc_pos k) i
  have hu_cont : ∀ i, Continuous (u i) := fun i ↦
    Fin.lastCases (by simpa only [u, Fin.snoc_last] using rfmCosineRate_continuous uBarN A φ)
      (fun _ ↦ by simpa only [u, Fin.snoc_castSucc] using continuous_const) i
  have hu_per : ∀ i, Periodic (u i) 1 := fun i ↦
    Fin.lastCases (by simpa only [u, Fin.snoc_last] using rfmCosineRate_periodic uBarN A φ)
      (fun _ _ ↦ by simp only [u, Fin.snoc_castSucc]) i
  have hnondeg : IsRFMNonDegenerateSol (rfmPeriodicSol 1 u) :=
    isRFMNonDegenerateSol_rfmCosineRate_last hc_pos hA_ne hA_lt
  have hinit_avg : ∀ i : Fin (n + 1), i.val < n → ∀ t ∈ Ico (0 : ℝ) 1,
      u i t = rfmRateAverage 1 u i := by
    intro i hi_lt _ _
    let k : Fin n := ⟨i.val, hi_lt⟩
    have hi_eq : i = k.castSucc := rfl
    have hconst : u k.castSucc = fun _ ↦ c k := funext fun _ ↦ by simp only [u, Fin.snoc_castSucc]
    rw [hi_eq, rfmRateAverage_def, hconst, Dynamics.periodAverage_const one_ne_zero]
  rcases Nat.even_or_odd n with heven | hodd
  · exact rfm_strict_loe_caseV one_pos hu_pos hu_cont hu_per ⟨heven, hinit_avg⟩ hnondeg
  · exact rfm_strict_loe_caseIV one_pos hu_pos hu_cont hu_per
      ⟨hodd, fun i _ hi_lt t ht ↦ hinit_avg i hi_lt t ht⟩ hnondeg

end ConcreteInstantiations

end Papers.arxiv_2210_10404
