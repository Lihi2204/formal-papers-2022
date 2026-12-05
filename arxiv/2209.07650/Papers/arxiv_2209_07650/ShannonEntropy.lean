module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eduarda T. C. Chagas, Alejandro C. Frery, Juliana Gambini, Magdalena M. Lucini, Heitor S. Ramos,
and Andrea A. Rey, "Statistical Properties of the Entropy from Ordinal Patterns",
arXiv:2209.07650 (v1), https://arxiv.org/abs/2209.07650v1. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.Tsallis
public import Papers.arxiv_2209_07650.OrdinalPatterns

/-!
# Shannon Entropy of Ordinal Pattern Distributions (`arXiv:2209.07650`, Section 3.1)

This module formalizes Section 3.1 of Chagas, Frery, Gambini, Lucini, Ramos, and Rey
(*"Statistical Properties of the Entropy from Ordinal Patterns"*, `arXiv:2209.07650v1`):

1. **Discrete Shannon entropy on probability simplices (`eq:EntropyMultinomial`)**: defines
   `simplexShannonEntropy` and `normalizedShannonEntropy`, establishes the sharp range
   `0 ≤ H(p) ≤ ln k`, and characterizes the boundary extrema (`H(p) = 0` iff `p` is a Dirac
   point mass, and `H(p) = ln k` iff `p` is uniform).
2. **Bandt–Pompe empirical ordinal pattern entropy**: defines `ordinalPatternEntropy` and
   `normalizedOrdinalPatternEntropy` on tie-free time series of embedding dimension `D ≥ 1` and
   establishes `0 ≤ H(p̂) ≤ ln(D!)` and `0 ≤ H(p̂) / ln(D!) ≤ 1`.
3. **Count-form identity (`eq:Hhatpell` = `eq:HhatNell`)**: proves
   `H(N / n) = ln n - n⁻¹ ∑ l, N_l ln N_l` for every `n : ℕ` and count vector `N : ι → ℕ` summing
   to `n`.

## Main declarations

- `Papers.arxiv_2209_07650.simplexShannonEntropy`,
  `Papers.arxiv_2209_07650.normalizedShannonEntropy`: natural-base and `[0, 1]`-normalized
  Shannon entropy of a finite probability simplex.
- `Papers.arxiv_2209_07650.simplexShannonEntropy_nonneg`,
  `Papers.arxiv_2209_07650.simplexShannonEntropy_le_log_card`,
  `Papers.arxiv_2209_07650.simplexShannonEntropy_eq_log_card_iff`,
  `Papers.arxiv_2209_07650.simplexShannonEntropy_eq_zero_iff`: sharp bounds and
  extremality characterizations for `simplexShannonEntropy`.
- `Papers.arxiv_2209_07650.ordinalPatternEntropy`,
  `Papers.arxiv_2209_07650.normalizedOrdinalPatternEntropy`,
  `Papers.arxiv_2209_07650.ordinalPatternEntropy_le_log_factorial`,
  `Papers.arxiv_2209_07650.ordinalPatternEntropy_eq_log_sub`: empirical Shannon
  entropy of Bandt–Pompe ordinal pattern histograms.
- `Papers.arxiv_2209_07650.finiteShannonEntropy_multinomialFreq_eq`: exact count-form
  identity `H(N / n) = ln n - n⁻¹ ∑ l, N_l ln N_l`.

## Source correspondence

- `main.tex` (`\label{Sec:EntropyProperties}`, lines 205–225):
  - Shannon entropy definition and bounds `\label{eq:EntropyMultinomial}` (lines 205–214):
    `simplexShannonEntropy`, `normalizedShannonEntropy`, `simplexShannonEntropy_nonneg`,
    `simplexShannonEntropy_le_log_card`, `simplexShannonEntropy_eq_zero_iff`,
    `simplexShannonEntropy_eq_log_card_iff`, `ordinalPatternEntropy`,
    `normalizedOrdinalPatternEntropy`.
  - Count-form identity `\label{eq:Hhatpell}`, `\label{eq:HhatNell}` (lines 219–225):
    `finiteShannonEntropy_multinomialFreq_eq`, `ordinalPatternEntropy_eq_log_sub`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Convexity InformationTheory
open scoped BigOperators NNReal

namespace Papers.arxiv_2209_07650

private lemma sum_coe_weights_eq_one_aux {ι : Type*} [Fintype ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) :
    ∑ l : ι, (p.weights l : ℝ) = 1 := by
  have h : (∑ l : ι, p.weights l) = 1 := by simp
  exact_mod_cast h

private lemma coe_weights_le_one_aux {ι : Type*}
    (p : Convexity.StdSimplex ℝ≥0 ι) (l : ι) :
    (p.weights l : ℝ) ≤ 1 := by
  exact_mod_cast p.weights_apply_le_one l

private lemma isProbDist_coe_weights {ι : Type*} [Fintype ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) :
    ProbabilityTheory.IsProbDist (fun l : ι ↦ (p.weights l : ℝ)) :=
  ⟨fun l ↦ (p.weights l).coe_nonneg, sum_coe_weights_eq_one_aux p⟩

section EntropyDefinitions

variable {ι : Type*}

/-- Natural-base Shannon entropy `H(p) = -∑ l, p_l ln p_l` of a finite probability simplex
`p : Convexity.StdSimplex ℝ≥0 ι` (`eq:EntropyMultinomial`). -/
def simplexShannonEntropy [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) : ℝ :=
  InformationTheory.finiteShannonEntropy (fun l ↦ (p.weights l : ℝ))

/-- Definitional unfolding of `simplexShannonEntropy`. -/
@[grind =]
lemma simplexShannonEntropy_def [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) :
    simplexShannonEntropy p =
      -∑ l : ι, (p.weights l : ℝ) * Real.log (p.weights l : ℝ) := rfl

/-- Nonnegativity of `simplexShannonEntropy`. -/
theorem simplexShannonEntropy_nonneg [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) :
    0 ≤ simplexShannonEntropy p :=
  InformationTheory.finiteShannonEntropy_nonneg (isProbDist_coe_weights p)

/-- Upper bound `simplexShannonEntropy p ≤ Real.log (Fintype.card ι)`. -/
theorem simplexShannonEntropy_le_log_card [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) :
    simplexShannonEntropy p ≤ Real.log (Fintype.card ι) :=
  InformationTheory.finiteShannonEntropy_le_log_card (isProbDist_coe_weights p)

/-- Characterization of maximum Shannon entropy: `H(p) = ln k` iff `p` is uniform. -/
theorem simplexShannonEntropy_eq_log_card_iff [Fintype ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) :
    simplexShannonEntropy p = Real.log (Fintype.card ι) ↔
      ∀ l : ι, (p.weights l : ℝ) = (Fintype.card ι : ℝ)⁻¹ :=
  InformationTheory.finiteShannonEntropy_eq_log_card_iff (isProbDist_coe_weights p)

/-- Characterization of minimum Shannon entropy: `H(p) = 0` iff `p` is a Dirac point mass
(`∃ l₀, p_{l₀} = 1`). -/
theorem simplexShannonEntropy_eq_zero_iff [Fintype ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) :
    simplexShannonEntropy p = 0 ↔ ∃ l₀ : ι, (p.weights l₀ : ℝ) = 1 := by
  classical
  have hterm : ∀ l : ι, 0 ≤ -((p.weights l : ℝ) * Real.log (p.weights l : ℝ)) := by
    intro l
    have h0 : 0 ≤ (p.weights l : ℝ) := (p.weights l).coe_nonneg
    have h1 : (p.weights l : ℝ) ≤ 1 := coe_weights_le_one_aux p l
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos h0 (Real.log_nonpos h0 h1))
  rw [simplexShannonEntropy_def, ← Finset.sum_neg_distrib,
    Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ hterm l)]
  constructor
  · intro h
    obtain ⟨l₀, hl₀⟩ : ∃ l₀ : ι, (p.weights l₀ : ℝ) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsum : ∑ l : ι, (p.weights l : ℝ) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ hall l
      linarith [sum_coe_weights_eq_one_aux p]
    refine ⟨l₀, ?_⟩
    have h0 := neg_eq_zero.mp (h l₀ (Finset.mem_univ l₀))
    rcases mul_eq_zero.mp h0 with hzero | hlog
    · exact (hl₀ hzero).elim
    · rcases (Real.log_eq_zero.mp hlog) with hzero | hone | hmone
      · exact (hl₀ hzero).elim
      · exact hone
      · linarith [(p.weights l₀).coe_nonneg]
  · rintro ⟨l₀, hl₀⟩ l _
    by_cases hl : l = l₀
    · subst hl
      simp [hl₀]
    · have hzero : (p.weights l : ℝ) = 0 := by
        have hsum1 : ∑ y : ι, (p.weights y : ℝ) = 1 := sum_coe_weights_eq_one_aux p
        have hpair : ({l₀, l} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair
          (fun y _ _ ↦ (p.weights y).coe_nonneg)
        rw [Finset.sum_pair (Ne.symm hl)] at hle
        linarith [(p.weights l).coe_nonneg]
      simp [hzero]

/-- Normalized Shannon entropy `H(p) / ln k` taking values in `[0, 1]`. -/
def normalizedShannonEntropy [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) : ℝ :=
  simplexShannonEntropy p / Real.log (Fintype.card ι)

/-- Definitional unfolding of `normalizedShannonEntropy`. -/
@[grind =]
lemma normalizedShannonEntropy_def [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) :
    normalizedShannonEntropy p =
      simplexShannonEntropy p / Real.log (Fintype.card ι) := rfl

/-- Nonnegativity of `normalizedShannonEntropy` when `1 < Fintype.card ι`. -/
theorem normalizedShannonEntropy_nonneg [Fintype ι] (hk : 1 < Fintype.card ι)
    (p : Convexity.StdSimplex ℝ≥0 ι) :
    0 ≤ normalizedShannonEntropy p := by
  rw [normalizedShannonEntropy_def]
  exact div_nonneg (simplexShannonEntropy_nonneg p)
    (Real.log_pos (by exact_mod_cast hk)).le

/-- Upper bound `normalizedShannonEntropy p ≤ 1` when `1 < Fintype.card ι`. -/
theorem normalizedShannonEntropy_le_one [Fintype ι] (hk : 1 < Fintype.card ι)
    (p : Convexity.StdSimplex ℝ≥0 ι) :
    normalizedShannonEntropy p ≤ 1 := by
  rw [normalizedShannonEntropy_def]
  have hlog_pos : 0 < Real.log (Fintype.card ι) :=
    Real.log_pos (by exact_mod_cast hk)
  exact (div_le_one hlog_pos).mpr (simplexShannonEntropy_le_log_card p)

/-- Empirical Shannon entropy `H(p̂)` of the Bandt–Pompe ordinal pattern histogram of a real-valued
time series `x : Fin (n + D - 1) → ℝ` with embedding dimension `D ≥ 1` and `n > 0` windows. -/
def ordinalPatternEntropy (D : ℕ) (hD : 1 ≤ D) (n : ℕ) (hn : 0 < n)
    (x : Fin (n + D - 1) → ℝ) : ℝ :=
  simplexShannonEntropy (ordinalPatternSimplex hn hD x)

/-- Definitional unfolding of `ordinalPatternEntropy`. -/
@[grind =]
lemma ordinalPatternEntropy_def (D : ℕ) (hD : 1 ≤ D) (n : ℕ) (hn : 0 < n)
    (x : Fin (n + D - 1) → ℝ) :
    ordinalPatternEntropy D hD n hn x =
      simplexShannonEntropy (ordinalPatternSimplex hn hD x) := rfl

/-- Nonnegativity of `ordinalPatternEntropy`. -/
theorem ordinalPatternEntropy_nonneg (D : ℕ) (hD : 1 ≤ D) (n : ℕ) (hn : 0 < n)
    (x : Fin (n + D - 1) → ℝ) :
    0 ≤ ordinalPatternEntropy D hD n hn x :=
  simplexShannonEntropy_nonneg _

/-- Upper bound `ordinalPatternEntropy D hD n hn x ≤ ln (D!)`. -/
theorem ordinalPatternEntropy_le_log_factorial (D : ℕ) (hD : 1 ≤ D) (n : ℕ) (hn : 0 < n)
    (x : Fin (n + D - 1) → ℝ) :
    ordinalPatternEntropy D hD n hn x ≤ Real.log (Nat.factorial D) := by
  rw [ordinalPatternEntropy_def]
  simpa [Fintype.card_perm, Fintype.card_fin] using
    simplexShannonEntropy_le_log_card (ordinalPatternSimplex hn hD x)

/-- Normalized empirical Shannon entropy `H(p̂) / ln (D!)` of the Bandt–Pompe ordinal pattern
histogram of a real time series `x : Fin (n + D - 1) → ℝ` with embedding dimension `D ≥ 2`. -/
def normalizedOrdinalPatternEntropy (D : ℕ) (hD : 2 ≤ D) (n : ℕ) (hn : 0 < n)
    (x : Fin (n + D - 1) → ℝ) : ℝ :=
  normalizedShannonEntropy (ordinalPatternSimplex hn (by omega : 1 ≤ D) x)

/-- Definitional unfolding of `normalizedOrdinalPatternEntropy`. -/
@[grind =]
lemma normalizedOrdinalPatternEntropy_def (D : ℕ) (hD : 2 ≤ D) (n : ℕ) (hn : 0 < n)
    (x : Fin (n + D - 1) → ℝ) :
    normalizedOrdinalPatternEntropy D hD n hn x =
      normalizedShannonEntropy (ordinalPatternSimplex hn (by omega : 1 ≤ D) x) := rfl

/-- Nonnegativity of `normalizedOrdinalPatternEntropy` for embedding dimension `D ≥ 2`. -/
theorem normalizedOrdinalPatternEntropy_nonneg (D : ℕ) (hD : 2 ≤ D) (n : ℕ) (hn : 0 < n)
    (x : Fin (n + D - 1) → ℝ) :
    0 ≤ normalizedOrdinalPatternEntropy D hD n hn x := by
  have hk : 1 < Fintype.card (Equiv.Perm (Fin D)) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact lt_of_lt_of_le (by decide : 1 < 2) (hD.trans (Nat.self_le_factorial D))
  exact normalizedShannonEntropy_nonneg hk _

/-- Upper bound `normalizedOrdinalPatternEntropy D hD n hn x ≤ 1` for `D ≥ 2`. -/
theorem normalizedOrdinalPatternEntropy_le_one (D : ℕ) (hD : 2 ≤ D) (n : ℕ) (hn : 0 < n)
    (x : Fin (n + D - 1) → ℝ) :
    normalizedOrdinalPatternEntropy D hD n hn x ≤ 1 := by
  have hk : 1 < Fintype.card (Equiv.Perm (Fin D)) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact lt_of_lt_of_le (by decide : 1 < 2) (hD.trans (Nat.self_le_factorial D))
  exact normalizedShannonEntropy_le_one hk _

/-- **Count-form identity for empirical Shannon entropy** (`eq:Hhatpell` = `eq:HhatNell`):
for every `n : ℕ` and count vector `N : ι → ℕ` summing to `n`,
`H(N / n) = ln n - n⁻¹ ∑ l, N_l ln N_l`. -/
theorem finiteShannonEntropy_multinomialFreq_eq [Fintype ι] {n : ℕ} {N : ι → ℕ}
    (hN : ∑ l : ι, N l = n) :
    InformationTheory.finiteShannonEntropy (multinomialFreq n N) =
      Real.log n - (n : ℝ)⁻¹ * ∑ l : ι, (N l : ℝ) * Real.log (N l : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : ∀ l : ι, N l = 0 :=
      fun l ↦ Finset.sum_eq_zero_iff.mp hN l (Finset.mem_univ l)
    simp [InformationTheory.finiteShannonEntropy_def, multinomialFreq_def, hzero]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hterm : ∀ l : ι,
        multinomialFreq n N l * Real.log (multinomialFreq n N l) =
          (n : ℝ)⁻¹ * ((N l : ℝ) * Real.log (N l : ℝ)) -
            (N l : ℝ) * ((n : ℝ)⁻¹ * Real.log (n : ℝ)) := by
      intro l
      rw [multinomialFreq_def]
      rcases Nat.eq_zero_or_pos (N l) with hl0 | hlpos
      · simp [hl0]
      · have hl_pos : (0 : ℝ) < N l := Nat.cast_pos.mpr hlpos
        rw [Real.log_div hl_pos.ne' hn_pos.ne']
        ring
    rw [InformationTheory.finiteShannonEntropy_def]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hsumR : (∑ l : ι, (N l : ℝ)) = n := by exact_mod_cast hN
    rw [hsumR]
    field_simp [hn_pos.ne']
    ring

/-- **Count-form identity for Bandt–Pompe empirical Shannon entropy** (`eq:HhatNell`):
`H(p̂) = ln n - n⁻¹ ∑ π, N_π ln N_π`. -/
theorem ordinalPatternEntropy_eq_log_sub (D : ℕ) (hD : 1 ≤ D) (n : ℕ) (hn : 0 < n)
    (x : Fin (n + D - 1) → ℝ) :
    ordinalPatternEntropy D hD n hn x =
      Real.log n - (n : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin D),
        (ordinalPatternCount hD x π : ℝ) * Real.log (ordinalPatternCount hD x π : ℝ) := by
  rw [ordinalPatternEntropy_def, simplexShannonEntropy_def]
  have h1 : (-∑ π : Equiv.Perm (Fin D),
      ((ordinalPatternSimplex hn hD x).weights π : ℝ) *
        Real.log ((ordinalPatternSimplex hn hD x).weights π : ℝ)) =
      InformationTheory.finiteShannonEntropy
        (multinomialFreq n (ordinalPatternCount hD x)) := by
    rw [InformationTheory.finiteShannonEntropy_def]
    simp [ordinalPatternHist_def, multinomialFreq_def]
  rw [h1]
  exact finiteShannonEntropy_multinomialFreq_eq (sum_ordinalPatternCount hD x)

end EntropyDefinitions

end Papers.arxiv_2209_07650

end
