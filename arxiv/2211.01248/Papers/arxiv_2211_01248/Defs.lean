module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Nagami Coregliano, Fernando Granha
   Jeronimo, Chris Jones, "Exact Completeness of LP Hierarchies for Linear Codes",
   arXiv:2211.01248 (v1), https://arxiv.org/abs/2211.01248. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import PaperLib.Order.MobiusInversion.Inversion
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Code Parameters, Configurations, and Subspace Poset Möbius Function

This module formalizes the coding-theoretic parameters, weight configurations, and subspace-poset
intervals and Möbius function used in Leonardo Nagami Coregliano, Fernando Granha Jeronimo, and
Chris Jones, *Exact Completeness of LP Hierarchies for Linear Codes* (`arXiv:2211.01248v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_01248.IsCodeWithMinDist`, `Papers.arxiv_2211_01248.HasMinDistAtLeast`,
  `Papers.arxiv_2211_01248.codeRate`: general and linear code minimum-distance predicates and
  code rate over a finite alphabet.
- `Papers.arxiv_2211_01248.maxCodeSize`, `Papers.arxiv_2211_01248.maxLinearCodeSize`,
  `Papers.arxiv_2211_01248.maxLinearCodeDim`, `Papers.arxiv_2211_01248.asymptoticRate`,
  `Papers.arxiv_2211_01248.asymptoticLinearRate`: extremal code sizes $A_q(n,d)$,
  $A_q^{\mathrm{Lin}}(n,d)$, maximum linear code dimension $k_0 = \log_q A_q^{\mathrm{Lin}}(n,d)$,
  and asymptotic rates $R_q(\delta)$ and $R_q^{\mathrm{Lin}}(\delta)$.
- `Papers.arxiv_2211_01248.wordWeightFn`, `Papers.arxiv_2211_01248.configurationSet`,
  `Papers.arxiv_2211_01248.forbiddenConfigurationSet`,
  `Papers.arxiv_2211_01248.firstCoordConfigurationSet`: $\ell$-tuple weight configurations
  $\mathsf{Config}$, $\mathsf{ForbConfig}$, and $\mathsf{Config}_1$.
- `Papers.arxiv_2211_01248.subspacesLe`, `Papers.arxiv_2211_01248.subspacesGe`,
  `Papers.arxiv_2211_01248.subspacesIcc`, `Papers.arxiv_2211_01248.subspaceMu`: subspace
  poset intervals and Möbius function $\mu(S, T)$ with its recurrence and orthogonality relations.

## Source correspondence

- `intro.tex` lines 3–65 & `prelim.tex` lines 3–55, 99–117 (`arXiv:2211.01248v1`): code
  parameters, minimum distance, $A_q(n,d)$, $A_q^{\mathrm{Lin}}(n,d)$, $R_q(\delta)$,
  $R_q^{\mathrm{Lin}}(\delta)$, and configuration sets.
- `kraw_completeness.tex` lines 85–86, 100–113, 276: subspace poset Möbius function $\mu(S, T)$,
  its recurrence and orthogonality identities, and $k_0 = \log_q A_q^{\mathrm{Lin}}(n,d)$.
-/

public section

namespace Papers.arxiv_2211_01248

open TauCeti

/-! ### 1. Codes, Minimum Distance, Rate, and Extremal Code Sizes -/

section CodeParameters

/-- A subset $C \subseteq \alpha^n$ is a code of minimum Hamming distance at least $d$ if $C$ is
non-empty and every pair of distinct codewords in $C$ has Hamming distance at least $d$. -/
def IsCodeWithMinDist {α : Type*} [DecidableEq α] {n : ℕ} (d : ℕ) (C : Set (Fin n → α)) : Prop :=
  C.Nonempty ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y

theorem isCodeWithMinDist_def {α : Type*} [DecidableEq α] {n : ℕ} (d : ℕ)
    (C : Set (Fin n → α)) :
    IsCodeWithMinDist d C =
      (C.Nonempty ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) := by rfl

@[simp]
theorem isCodeWithMinDist_iff {α : Type*} [DecidableEq α] {n d : ℕ} {C : Set (Fin n → α)} :
    IsCodeWithMinDist d C ↔ C.Nonempty ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y := by
  rfl

/-- Bridge to `Set.hammingMinDist` on nontrivial codes (`|C| ≥ 2`). -/
theorem isCodeWithMinDist_iff_le_hammingMinDist {α : Type*} [DecidableEq α] {n d : ℕ}
    {C : Set (Fin n → α)} (hC : C.Nontrivial) :
    IsCodeWithMinDist d C ↔ d ≤ C.hammingMinDist := by
  rw [isCodeWithMinDist_iff, Set.le_hammingMinDist_iff hC]
  exact ⟨And.right, fun h ↦ ⟨hC.nonempty, h⟩⟩

/-- A linear code $S \le F^n$ has minimum Hamming distance at least $d$ if every pair of distinct
codewords in $S$ has Hamming distance at least $d$. -/
def HasMinDistAtLeast {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (d : ℕ)
    (S : LinearCode F (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ hammingDist x y

theorem hasMinDistAtLeast_def {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (d : ℕ)
    (S : LinearCode F (Fin n)) :
    HasMinDistAtLeast d S = (∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ hammingDist x y) := by rfl

@[simp]
theorem hasMinDistAtLeast_iff {F : Type*} [Field F] [DecidableEq F] {n d : ℕ}
    {S : LinearCode F (Fin n)} :
    HasMinDistAtLeast d S ↔ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ hammingDist x y := by rfl

/-- A linear code $S \le F^n$ satisfies `HasMinDistAtLeast d S` iff its underlying set is a
non-empty code of minimum distance at least $d$. -/
theorem hasMinDistAtLeast_iff_isCodeWithMinDist {F : Type*} [Field F] [DecidableEq F] {n d : ℕ}
    (S : LinearCode F (Fin n)) :
    HasMinDistAtLeast d S ↔ IsCodeWithMinDist d (S : Set (Fin n → F)) :=
  ⟨fun h ↦ ⟨⟨0, S.zero_mem⟩, h⟩, fun h ↦ h.2⟩

/-- For a linear code $S \le F^n$, minimum pairwise Hamming distance $\ge d$ is equivalent to
every nonzero codeword in $S$ having Hamming weight at least $d$. -/
theorem hasMinDistAtLeast_iff_hammingNorm {F : Type*} [Field F] [DecidableEq F] {n d : ℕ}
    {S : LinearCode F (Fin n)} :
    HasMinDistAtLeast d S ↔ ∀ w ∈ S, w ≠ 0 → d ≤ hammingNorm w := by
  constructor
  · intro h w hw hw0
    simpa [hammingDist_zero_right] using h w hw 0 S.zero_mem hw0
  · intro h x hx y hy hxy
    have hd := h (y - x) (S.sub_mem hy hx) (sub_ne_zero.mpr hxy.symm)
    rwa [hammingDist_eq_hammingNorm, ← sub_eq_neg_add]

/-- Negating `HasMinDistAtLeast d S` yields the forbidden-weight condition
$\exists w \in S,\; 1 \le |w| < d$ appearing in the LP distance constraints. -/
theorem not_hasMinDistAtLeast_iff {F : Type*} [Field F] [DecidableEq F] {n d : ℕ}
    {S : LinearCode F (Fin n)} :
    ¬ HasMinDistAtLeast d S ↔ ∃ w ∈ S, 1 ≤ hammingNorm w ∧ hammingNorm w < d := by
  rw [hasMinDistAtLeast_iff_hammingNorm]
  push Not
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
  have hw0 : w ≠ 0 ↔ 1 ≤ hammingNorm w := by
    rw [ne_eq, ← hammingNorm_eq_zero, ← ne_eq]
    exact ⟨Nat.one_le_iff_ne_zero.mpr, fun h h0 ↦ by omega⟩
  rw [hw0]

/-- The zero subspace `{0}` vacuously has minimum distance at least $d$ for every $d$. -/
theorem hasMinDistAtLeast_bot {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (d : ℕ) :
    HasMinDistAtLeast d (⊥ : LinearCode F (Fin n)) := by
  intro x hx y hy hxy
  rw [Submodule.mem_bot] at hx hy
  exact absurd (hx.trans hy.symm) hxy

/-- Subspaces inherit minimum distance bounds. -/
theorem HasMinDistAtLeast.mono {F : Type*} [Field F] [DecidableEq F] {n d : ℕ}
    {S T : LinearCode F (Fin n)} (hT : HasMinDistAtLeast d T) (hST : S ≤ T) :
    HasMinDistAtLeast d S :=
  fun x hx y hy hxy ↦ hT x (hST hx) y (hST hy) hxy

/-- Bridge to `Set.hammingMinDist` on nonzero linear codes (`S ≠ ⊥`). -/
theorem hasMinDistAtLeast_iff_le_hammingMinDist {F : Type*} [Field F] [DecidableEq F] {n d : ℕ}
    {S : LinearCode F (Fin n)} (hS : S ≠ ⊥) :
    HasMinDistAtLeast d S ↔ d ≤ (S : Set (Fin n → F)).hammingMinDist := by
  rw [hasMinDistAtLeast_iff_hammingNorm]
  change (∀ w ∈ S.toAddSubgroup, w ≠ 0 → d ≤ hammingNorm w) ↔
    d ≤ (S.toAddSubgroup : Set (Fin n → F)).hammingMinDist
  refine (Set.le_hammingMinDist_iff_hammingNorm (E := S.toAddSubgroup) ?_).symm
  intro hbot
  apply hS
  ext x
  change x ∈ S.toAddSubgroup ↔ x ∈ (⊥ : LinearCode F (Fin n))
  rw [hbot]
  simp

/-- Cardinality of any linear code $S \le F^n$ over a finite field $F$ equals $|F|^{\dim_F S}$. -/
theorem natCard_linearCode {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (S : LinearCode F (Fin n)) :
    Nat.card S = Fintype.card F ^ Module.finrank F S := by
  rw [Module.natCard_eq_pow_finrank (K := F) (V := S), Nat.card_eq_fintype_card]

/-- Rate $r(C) = \log_{|F|}(|C|) / n$ of a code $C \subseteq F^n$. -/
noncomputable def codeRate (F : Type*) [Fintype F] {n : ℕ} (C : Set (Fin n → F)) : ℝ :=
  Real.logb (Fintype.card F) (Nat.card C) / n

theorem codeRate_def (F : Type*) [Fintype F] {n : ℕ} (C : Set (Fin n → F)) :
    codeRate F C = Real.logb (Fintype.card F) (Nat.card C) / n := by rfl

/-- For a linear code $S \le F^n$ over a finite field $F$, its rate is $\dim_F(S) / n$. -/
theorem codeRate_linearCode {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (S : LinearCode F (Fin n)) :
    codeRate F (S : Set (Fin n → F)) = (Module.finrank F S : ℝ) / n := by
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hcard : Nat.card (S : Set (Fin n → F)) = Fintype.card F ^ Module.finrank F S :=
    natCard_linearCode S
  rw [codeRate_def, hcard, Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hq, mul_one]

/-- Maximum size $A_q(n, d)$ of a code $C \subseteq \alpha^n$ of blocklength $n$ and minimum
Hamming distance at least $d$. -/
noncomputable def maxCodeSize (α : Type*) [DecidableEq α] (n d : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ C : Set (Fin n → α), IsCodeWithMinDist d C ∧ Nat.card C = m}

theorem maxCodeSize_def (α : Type*) [DecidableEq α] (n d : ℕ) :
    maxCodeSize α n d =
      sSup {m : ℕ | ∃ C : Set (Fin n → α), IsCodeWithMinDist d C ∧ Nat.card C = m} := by rfl

private theorem bddAbove_code_sizes (α : Type*) [Finite α] [DecidableEq α] (n d : ℕ) :
    BddAbove {m : ℕ | ∃ C : Set (Fin n → α), IsCodeWithMinDist d C ∧ Nat.card C = m} := by
  refine ⟨Nat.card (Fin n → α), ?_⟩
  rintro m ⟨C, -, rfl⟩
  simpa using Nat.card_mono (Set.toFinite (Set.univ : Set (Fin n → α))) (Set.subset_univ C)

/-- Every code $C \subseteq \alpha^n$ of minimum distance at least $d$ has size at most
`maxCodeSize α n d`. -/
theorem IsCodeWithMinDist.natCard_le_maxCodeSize {α : Type*} [Finite α] [DecidableEq α]
    {n d : ℕ} {C : Set (Fin n → α)} (hC : IsCodeWithMinDist d C) :
    Nat.card C ≤ maxCodeSize α n d :=
  le_csSup (bddAbove_code_sizes α n d) ⟨C, hC, rfl⟩

/-- Over a non-empty finite alphabet $\alpha$, there exists a code $C \subseteq \alpha^n$ of
minimum distance at least $d$ attaining `maxCodeSize α n d`. -/
theorem exists_code_card_eq_maxCodeSize (α : Type*) [Finite α] [Nonempty α] [DecidableEq α]
    (n d : ℕ) :
    ∃ C : Set (Fin n → α), IsCodeWithMinDist d C ∧ Nat.card C = maxCodeSize α n d := by
  classical
  let a₀ : α := Classical.arbitrary α
  have hne : {m : ℕ | ∃ C : Set (Fin n → α), IsCodeWithMinDist d C ∧ Nat.card C = m}.Nonempty :=
    ⟨1, {fun _ ↦ a₀}, ⟨⟨fun _ ↦ a₀, rfl⟩, fun x hx y hy hxy ↦ absurd (hx.trans hy.symm) hxy⟩,
      by simp⟩
  exact Nat.sSup_mem hne (bddAbove_code_sizes α n d)

/-- Maximum size $A_q^{\mathrm{Lin}}(n, d)$ of a linear code $S \le F^n$ of blocklength $n$ and
minimum Hamming distance at least $d$. -/
noncomputable def maxLinearCodeSize (F : Type*) [Field F] [DecidableEq F] (n d : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ S : LinearCode F (Fin n), HasMinDistAtLeast d S ∧ Nat.card S = m}

theorem maxLinearCodeSize_def (F : Type*) [Field F] [DecidableEq F] (n d : ℕ) :
    maxLinearCodeSize F n d =
      sSup {m : ℕ | ∃ S : LinearCode F (Fin n), HasMinDistAtLeast d S ∧ Nat.card S = m} := by rfl

/-- Maximum dimension $k_0$ of a linear code $S \le F^n$ of minimum Hamming distance at least
$d$. -/
noncomputable def maxLinearCodeDim (F : Type*) [Field F] [DecidableEq F] (n d : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : LinearCode F (Fin n), HasMinDistAtLeast d S ∧ Module.finrank F S = k}

theorem maxLinearCodeDim_def (F : Type*) [Field F] [DecidableEq F] (n d : ℕ) :
    maxLinearCodeDim F n d =
      sSup {k : ℕ | ∃ S : LinearCode F (Fin n),
        HasMinDistAtLeast d S ∧ Module.finrank F S = k} := by rfl

private theorem bddAbove_linearCode_dims (F : Type*) [Field F] [DecidableEq F] (n d : ℕ) :
    BddAbove
      {k : ℕ | ∃ S : LinearCode F (Fin n), HasMinDistAtLeast d S ∧ Module.finrank F S = k} := by
  refine ⟨n, ?_⟩
  rintro k ⟨S, -, rfl⟩
  simpa using Submodule.finrank_le S

private theorem bddAbove_linearCode_sizes (F : Type*) [Field F] [Finite F] [DecidableEq F]
    (n d : ℕ) :
    BddAbove
      {m : ℕ | ∃ S : LinearCode F (Fin n), HasMinDistAtLeast d S ∧ Nat.card S = m} := by
  let _ : Fintype F := Fintype.ofFinite F
  refine ⟨Fintype.card F ^ n, ?_⟩
  rintro m ⟨S, -, rfl⟩
  rw [natCard_linearCode]
  exact Nat.pow_le_pow_right Fintype.card_pos (by simpa using Submodule.finrank_le S)

/-- Every linear code $S \le F^n$ of minimum distance at least $d$ has dimension at most
$k_0 = \mathrm{maxLinearCodeDim}\, F\, n\, d$. -/
theorem HasMinDistAtLeast.finrank_le_maxLinearCodeDim {F : Type*} [Field F] [DecidableEq F]
    {n d : ℕ} {S : LinearCode F (Fin n)} (hS : HasMinDistAtLeast d S) :
    Module.finrank F S ≤ maxLinearCodeDim F n d :=
  le_csSup (bddAbove_linearCode_dims F n d) ⟨S, hS, rfl⟩

/-- Every linear code $S \le F^n$ of minimum distance at least $d$ has size at most
$A_q^{\mathrm{Lin}}(n,d) = \mathrm{maxLinearCodeSize}\, F\, n\, d$. -/
theorem HasMinDistAtLeast.natCard_le_maxLinearCodeSize {F : Type*} [Field F] [Finite F]
    [DecidableEq F] {n d : ℕ} {S : LinearCode F (Fin n)} (hS : HasMinDistAtLeast d S) :
    Nat.card S ≤ maxLinearCodeSize F n d :=
  le_csSup (bddAbove_linearCode_sizes F n d) ⟨S, hS, rfl⟩

/-- There exists a linear code $S \le F^n$ of minimum distance at least $d$ whose dimension
attains $k_0 = \mathrm{maxLinearCodeDim}\, F\, n\, d$. -/
theorem exists_linearCode_finrank_eq_maxLinearCodeDim (F : Type*) [Field F] [DecidableEq F]
    (n d : ℕ) :
    ∃ S : LinearCode F (Fin n),
      HasMinDistAtLeast d S ∧ Module.finrank F S = maxLinearCodeDim F n d := by
  have hne :
      {k : ℕ | ∃ S : LinearCode F (Fin n),
        HasMinDistAtLeast d S ∧ Module.finrank F S = k}.Nonempty :=
    ⟨0, ⊥, hasMinDistAtLeast_bot d, by simp⟩
  exact Nat.sSup_mem hne (bddAbove_linearCode_dims F n d)

/-- The maximum linear code dimension $k_0$ satisfies $k_0 \le n$. -/
theorem maxLinearCodeDim_le (F : Type*) [Field F] [DecidableEq F] (n d : ℕ) :
    maxLinearCodeDim F n d ≤ n := by
  obtain ⟨S, -, hdim⟩ := exists_linearCode_finrank_eq_maxLinearCodeDim F n d
  rw [← hdim]
  simpa using Submodule.finrank_le S

/-- Exact identity $A_q^{\mathrm{Lin}}(n, d) = |F|^{k_0}$ relating maximum linear code size to
maximum linear code dimension. -/
theorem maxLinearCodeSize_eq_pow_maxLinearCodeDim (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (n d : ℕ) :
    maxLinearCodeSize F n d = Fintype.card F ^ maxLinearCodeDim F n d := by
  apply le_antisymm
  · have hne :
        {m : ℕ | ∃ S : LinearCode F (Fin n),
          HasMinDistAtLeast d S ∧ Nat.card S = m}.Nonempty :=
      ⟨1, ⊥, hasMinDistAtLeast_bot d, by simp⟩
    obtain ⟨S, hS, hcard⟩ := Nat.sSup_mem hne (bddAbove_linearCode_sizes F n d)
    rw [maxLinearCodeSize_def, ← hcard, natCard_linearCode]
    exact Nat.pow_le_pow_right Fintype.card_pos hS.finrank_le_maxLinearCodeDim
  · obtain ⟨S, hS, hdim⟩ := exists_linearCode_finrank_eq_maxLinearCodeDim F n d
    rw [← hdim, ← natCard_linearCode]
    exact hS.natCard_le_maxLinearCodeSize

/-- Exact logarithmic identity $k_0 = \log_{|F|}(A_q^{\mathrm{Lin}}(n, d))$ relating maximum
linear code dimension and maximum linear code size. -/
theorem logb_maxLinearCodeSize_eq_maxLinearCodeDim (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (n d : ℕ) :
    Real.logb (Fintype.card F) (maxLinearCodeSize F n d) = maxLinearCodeDim F n d := by
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  rw [maxLinearCodeSize_eq_pow_maxLinearCodeDim, Nat.cast_pow, Real.logb_pow,
    Real.logb_self_eq_one hq, mul_one]

/-- Every $A_q^{\mathrm{Lin}}(n, d)$ is at least $1$ (witnessed by the zero code `{0}`). -/
theorem one_le_maxLinearCodeSize (F : Type*) [Field F] [Finite F] [DecidableEq F] (n d : ℕ) :
    1 ≤ maxLinearCodeSize F n d := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [maxLinearCodeSize_eq_pow_maxLinearCodeDim]
  exact Nat.one_le_pow _ _ Fintype.card_pos

/-- Linear code maximum size is bounded above by general code maximum size:
$A_q^{\mathrm{Lin}}(n, d) \le A_q(n, d)$. -/
theorem maxLinearCodeSize_le_maxCodeSize (F : Type*) [Field F] [Finite F] [DecidableEq F]
    (n d : ℕ) :
    maxLinearCodeSize F n d ≤ maxCodeSize F n d := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨S, hS, hdim⟩ := exists_linearCode_finrank_eq_maxLinearCodeDim F n d
  rw [maxLinearCodeSize_eq_pow_maxLinearCodeDim, ← hdim, ← natCard_linearCode]
  exact ((hasMinDistAtLeast_iff_isCodeWithMinDist S).mp hS).natCard_le_maxCodeSize

/-- Asymptotic rate of general codes:
$R_q(\delta) = \limsup_{n \to \infty} \frac{1}{n}\log_q A_q(n, \lfloor \delta n \rfloor)$. -/
noncomputable def asymptoticRate (α : Type*) [Fintype α] [DecidableEq α] (δ : ℝ) : ℝ :=
  Filter.limsup
    (fun n : ℕ ↦ Real.logb (Fintype.card α) (maxCodeSize α n ⌊δ * n⌋₊) / n) Filter.atTop

theorem asymptoticRate_def (α : Type*) [Fintype α] [DecidableEq α] (δ : ℝ) :
    asymptoticRate α δ =
      Filter.limsup
        (fun n : ℕ ↦ Real.logb (Fintype.card α) (maxCodeSize α n ⌊δ * n⌋₊) / n) Filter.atTop := by
  rfl

/-- Asymptotic rate of linear codes: $R_q^{\mathrm{Lin}}(\delta)$ defined as
$\limsup_{n \to \infty} \frac{1}{n}\log_q A_q^{\mathrm{Lin}}(n, \lfloor \delta n \rfloor)$. -/
noncomputable def asymptoticLinearRate (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (δ : ℝ) : ℝ :=
  Filter.limsup
    (fun n : ℕ ↦ Real.logb (Fintype.card F) (maxLinearCodeSize F n ⌊δ * n⌋₊) / n) Filter.atTop

theorem asymptoticLinearRate_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (δ : ℝ) :
    asymptoticLinearRate F δ =
      Filter.limsup
        (fun n : ℕ ↦ Real.logb (Fintype.card F) (maxLinearCodeSize F n ⌊δ * n⌋₊) / n)
        Filter.atTop := by rfl

/-- Configuration function of an $\ell$-tuple $x = (x_1, \dots, x_\ell) \in (F^n)^\ell$, mapping
$c \in F^\ell$ to the Hamming weight $|\sum_{j=1}^\ell c_j x_j|$. -/
def wordWeightFn {F : Type*} [Field F] [DecidableEq F] {n ℓ : ℕ}
    (x : Fin ℓ → Fin n → F) (c : Fin ℓ → F) : ℕ :=
  hammingNorm (∑ j : Fin ℓ, c j • x j)

theorem wordWeightFn_def {F : Type*} [Field F] [DecidableEq F] {n ℓ : ℕ}
    (x : Fin ℓ → Fin n → F) :
    wordWeightFn x = fun c ↦ hammingNorm (∑ j : Fin ℓ, c j • x j) := by rfl

@[simp]
theorem wordWeightFn_apply {F : Type*} [Field F] [DecidableEq F] {n ℓ : ℕ}
    (x : Fin ℓ → Fin n → F) (c : Fin ℓ → F) :
    wordWeightFn x c = hammingNorm (∑ j : Fin ℓ, c j • x j) := by rfl

/-- Set $\mathsf{Config}$ of functions $F^\ell \to \mathbb{N}$ arising as weight configurations of
some $\ell$-tuple of words in $(F^n)^\ell$. -/
def configurationSet (F : Type*) [Field F] [DecidableEq F] (n ℓ : ℕ) :
    Set ((Fin ℓ → F) → ℕ) :=
  Set.range (wordWeightFn (F := F) (n := n) (ℓ := ℓ))

theorem configurationSet_def (F : Type*) [Field F] [DecidableEq F] (n ℓ : ℕ) :
    configurationSet F n ℓ = Set.range (wordWeightFn (F := F) (n := n) (ℓ := ℓ)) := by rfl

@[simp]
theorem mem_configurationSet_iff {F : Type*} [Field F] [DecidableEq F] {n ℓ : ℕ}
    {g : (Fin ℓ → F) → ℕ} :
    g ∈ configurationSet F n ℓ ↔ ∃ x : Fin ℓ → Fin n → F, wordWeightFn x = g := by rfl

/-- Forbidden configuration set $\mathsf{ForbConfig}$: configurations $h \in \mathsf{Config}$
whose image meets $\{1, \dots, d - 1\}$. -/
def forbiddenConfigurationSet (F : Type*) [Field F] [DecidableEq F] (n d ℓ : ℕ) :
    Set ((Fin ℓ → F) → ℕ) :=
  {g ∈ configurationSet F n ℓ | ∃ c : Fin ℓ → F, 1 ≤ g c ∧ g c < d}

theorem forbiddenConfigurationSet_def (F : Type*) [Field F] [DecidableEq F] (n d ℓ : ℕ) :
    forbiddenConfigurationSet F n d ℓ =
      {g ∈ configurationSet F n ℓ | ∃ c : Fin ℓ → F, 1 ≤ g c ∧ g c < d} := by rfl

@[simp]
theorem mem_forbiddenConfigurationSet_iff {F : Type*} [Field F] [DecidableEq F] {n d ℓ : ℕ}
    {g : (Fin ℓ → F) → ℕ} :
    g ∈ forbiddenConfigurationSet F n d ℓ ↔
      g ∈ configurationSet F n ℓ ∧ ∃ c : Fin ℓ → F, 1 ≤ g c ∧ g c < d := by rfl

/-- First-coordinate configuration set $\mathsf{Config}_1$: configurations $g \in \mathsf{Config}$
with $c_1 \neq 0$ for every $c$ in $\mathrm{supp}(g)$. -/
def firstCoordConfigurationSet (F : Type*) [Field F] [DecidableEq F] (n ℓ : ℕ) :
    Set ((Fin ℓ → F) → ℕ) :=
  {g ∈ configurationSet F n ℓ | ∀ c : Fin ℓ → F, g c ≠ 0 → ∃ h : 0 < ℓ, c ⟨0, h⟩ ≠ 0}

theorem firstCoordConfigurationSet_def (F : Type*) [Field F] [DecidableEq F] (n ℓ : ℕ) :
    firstCoordConfigurationSet F n ℓ =
      {g ∈ configurationSet F n ℓ | ∀ c : Fin ℓ → F, g c ≠ 0 → ∃ h : 0 < ℓ, c ⟨0, h⟩ ≠ 0} := by
  rfl

@[simp]
theorem mem_firstCoordConfigurationSet_iff {F : Type*} [Field F] [DecidableEq F] {n ℓ : ℕ}
    {g : (Fin ℓ → F) → ℕ} :
    g ∈ firstCoordConfigurationSet F n ℓ ↔
      g ∈ configurationSet F n ℓ ∧ ∀ c : Fin ℓ → F, g c ≠ 0 → ∃ h : 0 < ℓ, c ⟨0, h⟩ ≠ 0 := by
  rfl

end CodeParameters

/-! ### 2. Subspace Poset Intervals and Möbius Function -/

section SubspacePoset

/-- Finite set of all subspaces $S \le U$ inside $F^n$. -/
noncomputable def subspacesLe {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (U : LinearCode F (Fin n)) : Finset (LinearCode F (Fin n)) := by
  classical exact Finset.univ.filter (· ≤ U)

@[simp]
theorem mem_subspacesLe {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {S U : LinearCode F (Fin n)} :
    S ∈ subspacesLe U ↔ S ≤ U := by
  classical simp [subspacesLe]

/-- Finite set of all subspaces $S \ge U$ inside $F^n$. -/
noncomputable def subspacesGe {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (U : LinearCode F (Fin n)) : Finset (LinearCode F (Fin n)) := by
  classical exact Finset.univ.filter (U ≤ ·)

@[simp]
theorem mem_subspacesGe {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {S U : LinearCode F (Fin n)} :
    S ∈ subspacesGe U ↔ U ≤ S := by
  classical simp [subspacesGe]

/-- Finite order interval $\{S \le F^n \mid T \le S \le U\}$ of subspaces. -/
noncomputable def subspacesIcc {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (T U : LinearCode F (Fin n)) : Finset (LinearCode F (Fin n)) := by
  classical exact Finset.univ.filter (fun S ↦ T ≤ S ∧ S ≤ U)

@[simp]
theorem mem_subspacesIcc {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {S T U : LinearCode F (Fin n)} :
    S ∈ subspacesIcc T U ↔ T ≤ S ∧ S ≤ U := by
  classical simp [subspacesIcc]

/-- Möbius function $\mu(S, T) \in \mathbb{R}$ of the poset of linear subspaces of $F^n$ under
inclusion. -/
noncomputable def subspaceMu {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (S T : LinearCode F (Fin n)) : ℝ := by
  classical
  let instLFO : LocallyFiniteOrder (LinearCode F (Fin n)) := Fintype.toLocallyFiniteOrder
  exact IncidenceAlgebra.mu ℝ S T

@[simp]
theorem subspaceMu_self {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (S : LinearCode F (Fin n)) :
    subspaceMu S S = 1 := by
  classical
  let instLFO : LocallyFiniteOrder (LinearCode F (Fin n)) := Fintype.toLocallyFiniteOrder
  exact IncidenceAlgebra.mu_self S

theorem subspaceMu_of_not_le {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {S T : LinearCode F (Fin n)} (h : ¬ S ≤ T) :
    subspaceMu S T = 0 := by
  classical
  let instLFO : LocallyFiniteOrder (LinearCode F (Fin n)) := Fintype.toLocallyFiniteOrder
  exact IncidenceAlgebra.apply_eq_zero_of_not_le h (IncidenceAlgebra.mu ℝ)

/-- Inductive recurrence $\mu(S, T) = -\sum_{S \le U < T} \mu(S, U)$ for $S < T$. -/
theorem subspaceMu_of_lt {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {S T : LinearCode F (Fin n)} (h : S < T) :
    subspaceMu S T =
      -∑ U ∈ (by classical exact (subspacesIcc S T).erase T), subspaceMu S U := by
  classical
  let instLFO : LocallyFiniteOrder (LinearCode F (Fin n)) := Fintype.toLocallyFiniteOrder
  have hIco : Finset.Ico S T = (subspacesIcc S T).erase T := by
    ext U
    simp only [Finset.mem_Ico, Finset.mem_erase, mem_subspacesIcc, lt_iff_le_and_ne]
    tauto
  change (IncidenceAlgebra.mu ℝ : IncidenceAlgebra ℝ (LinearCode F (Fin n))) S T = _
  rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne h.ne, ← hIco]
  rfl

/-- Left Möbius orthogonality $\sum_{S \le U \le T} \mu(S, U) = \mathbf{1}[S = T]$. -/
theorem sum_subspaceMu_Icc_left {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (S T : LinearCode F (Fin n)) :
    ∑ U ∈ subspacesIcc S T, subspaceMu S U = by classical exact if S = T then 1 else 0 := by
  classical
  let instLFO : LocallyFiniteOrder (LinearCode F (Fin n)) := Fintype.toLocallyFiniteOrder
  have hIcc : subspacesIcc S T = Finset.Icc S T := by
    ext U
    simp [Finset.mem_Icc]
  rw [hIcc]
  exact IncidenceAlgebra.sum_Icc_mu_right S T

/-- Right Möbius orthogonality $\sum_{S \le U \le T} \mu(U, T) = \mathbf{1}[S = T]$. -/
theorem sum_subspaceMu_Icc_right {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (S T : LinearCode F (Fin n)) :
    ∑ U ∈ subspacesIcc S T, subspaceMu U T = by classical exact if S = T then 1 else 0 := by
  classical
  let instLFO : LocallyFiniteOrder (LinearCode F (Fin n)) := Fintype.toLocallyFiniteOrder
  have hIcc : subspacesIcc S T = Finset.Icc S T := by
    ext U
    simp [Finset.mem_Icc]
  have hmul :=
    congr_fun
      (DFunLike.congr_fun
        (IncidenceAlgebra.zeta_mul_mu (𝕜 := ℝ) (α := LinearCode F (Fin n))) S) T
  rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply] at hmul
  rw [hIcc, ← hmul]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  rw [Finset.mem_Icc] at hU
  change subspaceMu U T = IncidenceAlgebra.zeta ℝ S U * subspaceMu U T
  rw [IncidenceAlgebra.zeta_of_le hU.1, one_mul]

end SubspacePoset

end Papers.arxiv_2211_01248
