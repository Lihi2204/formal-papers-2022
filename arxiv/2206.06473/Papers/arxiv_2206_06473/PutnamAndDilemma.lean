module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven Neth, "A Dilemma for Solomonoff
   Prediction", arXiv:2206.06473, https://arxiv.org/abs/2206.06473, DOI:
   https://doi.org/10.1017/psa.2022.72. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06473.ComputableDomination

import TauCeti.MeasureTheory.Measure.TotalVariation.Basic


/-!
# Putnam's Diagonal Argument, Incomputability, Polarization, and the Dilemma

This module formalizes Sections 4–7 of Sven Neth, *"A Dilemma for Solomonoff Prediction"*
(`arXiv:2206.06473v1`):

- **Putnam's diagonal construction and Theorem 3**: defines the effective diagonal sequence
  `putnamDiagonalSeq g` ($D_1 = 0$, $D_{n+1} = 1$ iff
  $g(E_n 1, 2^{|E_n|+4}) < g(E_n 0, 2^{|E_n|+4})$),
  proves `Computable (putnamDiagonalSeq g)` when `Computable₂ g`, establishes exponential decay
  along `putnamDiagonalSeq g` for any sub-additive word function approximated within $1/k$, and
  deduces Putnam's incompleteness theorem (`putnam_incompleteness_preMeasure` and
  `putnam_incompleteness_measure`): every computable probability measure on `ℕ → Bool` assigns
  probability zero to some computable sequence.
- **Incomputability of $\lambda_U$ and $\Lambda_U$ (Theorem 2)**: proves that for every universal
  monotone machine $U$, neither the Solomonoff semimeasure $\lambda_U$
  (`not_isComputableWordFn_solomonoffSemimeasure`) nor the normalized Solomonoff prior $\Lambda_U$
  (`not_isComputablePreMeasure_normalizedSolomonoffPrior`) is computable, and no computable
  pre-measure or probability measure assigns strictly positive probability to all computable
  sequences (`not_exists_computable_pos_all_computable`,
  `not_exists_computable_measure_pos_all_computable`).
- **Failure of mutual absolute continuity, polarization, and the dilemma (Sections 5–7)**:
  formalizes the Footnote 24 uniform-vs.-Dirac $0^\infty$ example (`putnamDiagonalSeq_fairCoin`,
  `dirac_zero_not_absolutelyContinuous_fairCoin`,
  `totalVariationDist_condEvidenceMeasure_dirac_fairCoin`), proves that for every open-minded
  computable pre-measure $p'$ there exists an open-minded computable pre-measure $p$ with
  $\neg(P \ll P')$ that assigns strictly positive probability to Nielsen–Stewart polarization
  ($d_{\mathrm{TV}}(P(\cdot \mid E_n), P'(\cdot \mid E_n)) \to 1$,
  `exists_openMinded_computable_polarization`) as well as mutually polarizing open-minded
  computable pre-measures (`exists_mutual_openMinded_computable_polarization`), proves that any
  nonempty mutually absolutely continuous family of computable pre-measures simultaneously rules
  out a common computable sequence (`exists_computable_null_of_family_ac`), and synthesizes both
  horns in `solomonoff_dilemma`.

## Main declarations

- `Papers.arxiv_2206_06473.putnamNextBit`, `Papers.arxiv_2206_06473.putnamPrefix`,
  `Papers.arxiv_2206_06473.putnamDiagonalSeq`,
  `Papers.arxiv_2206_06473.computable_putnamDiagonalSeq`,
  `Papers.arxiv_2206_06473.putnam_incompleteness_preMeasure`,
  `Papers.arxiv_2206_06473.putnam_incompleteness_measure`:
  effective Putnam diagonal sequence and Putnam's incompleteness theorem (Theorem 3).
- `Papers.arxiv_2206_06473.not_isComputableWordFn_solomonoffSemimeasure`,
  `Papers.arxiv_2206_06473.not_isComputablePreMeasure_normalizedSolomonoffPrior`,
  `Papers.arxiv_2206_06473.not_isComputableWordFn_normalizedSolomonoffPrior`,
  `Papers.arxiv_2206_06473.not_exists_computable_pos_all_computable`,
  `Papers.arxiv_2206_06473.not_exists_computable_measure_pos_all_computable`:
  incomputability of $\lambda_U$ and $\Lambda_U$ (Theorem 2) and impossibility of a computable
  universal pattern detector.
- `Papers.arxiv_2206_06473.putnamDiagonalSeq_fairCoin`,
  `Papers.arxiv_2206_06473.dirac_zero_not_absolutelyContinuous_fairCoin`,
  `Papers.arxiv_2206_06473.totalVariationDist_condEvidenceMeasure_dirac_fairCoin`,
  `Papers.arxiv_2206_06473.exists_openMinded_computable_polarization`,
  `Papers.arxiv_2206_06473.exists_mutual_openMinded_computable_polarization`,
  `Papers.arxiv_2206_06473.exists_computable_null_of_family_ac`,
  `Papers.arxiv_2206_06473.solomonoff_dilemma`:
  failure of absolute continuity, Nielsen–Stewart polarization of computable approximations, a
  priori exclusion under mutual absolute continuity, and the overarching dilemma.

## Source correspondence

- `solomonoff-dilemma-final.tex` (`arXiv:2206.06473v1`):
  - Section 4, Theorem 2 (`solomonoff-dilemma-final.tex:230-232`):
    `not_isComputableWordFn_solomonoffSemimeasure`,
    `not_isComputablePreMeasure_normalizedSolomonoffPrior`.
  - Section 5, Theorem 3 & Putnam diagonal construction (`solomonoff-dilemma-final.tex:260-277`):
    `putnamNextBit`, `putnamDiagonalSeq`, `computable_putnamDiagonalSeq`,
    `putnam_incompleteness_preMeasure`, `putnam_incompleteness_measure`.
  - Section 5, Footnote 24 (`solomonoff-dilemma-final.tex:286`):
    `putnamDiagonalSeq_fairCoin`, `dirac_zero_not_absolutelyContinuous_fairCoin`,
    `totalVariationDist_condEvidenceMeasure_dirac_fairCoin`.
  - Section 5, polarization & a priori exclusion (`solomonoff-dilemma-final.tex:288-298`):
    `exists_openMinded_computable_polarization`,
    `exists_mutual_openMinded_computable_polarization`,
    `exists_computable_null_of_family_ac`, `not_exists_computable_pos_all_computable`.
  - Sections 1, 5, 6, 7, Dilemma synthesis (`solomonoff-dilemma-final.tex:58-60, 251-299, 308-318`):
    `solomonoff_dilemma`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2206_06473

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### 1. Putnam's Diagonal Sequence and Theorem 3 -/

section PutnamDiagonal

/-- Next-bit choice in Putnam's diagonal construction from a rational word approximation `g`:
chooses `true` (`1`) iff `g(x1, 2^{|x|+4}) < g(x0, 2^{|x|+4})`, and `false` (`0`) otherwise. -/
@[expose] def putnamNextBit (g : List Bool → ℕ → ℚ) (x : List Bool) : Bool :=
  decide (g (x ++ [true]) (2 ^ (x.length + 4)) < g (x ++ [false]) (2 ^ (x.length + 4)))

/-- Definitional unfolding of `putnamNextBit`. -/
theorem putnamNextBit_def (g : List Bool → ℕ → ℚ) (x : List Bool) :
    putnamNextBit g x =
      decide (g (x ++ [true]) (2 ^ (x.length + 4)) < g (x ++ [false]) (2 ^ (x.length + 4))) :=
  rfl

/-- Finite prefixes `putnamPrefix g n` of length `n + 1` of Putnam's diagonal sequence, starting
from `[false]` ($D_1 = 0$) and extending by `putnamNextBit g`. -/
@[expose] def putnamPrefix (g : List Bool → ℕ → ℚ) : ℕ → List Bool
  | 0 => [false]
  | n + 1 => putnamPrefix g n ++ [putnamNextBit g (putnamPrefix g n)]

/-- **Putnam's diagonal sequence** $D \in \mathcal{B}^\infty$ for a rational approximation `g`
(Section 5, `solomonoff-dilemma-final.tex:265-273`): $D(0) = 0$ and
$D(n + 1) = \mathrm{putnamNextBit}\;g\;(D(0)\cdots D(n))$. -/
@[expose] def putnamDiagonalSeq (g : List Bool → ℕ → ℚ) : ℕ → Bool
  | 0 => false
  | n + 1 => putnamNextBit g (putnamPrefix g n)

/-- Length of `putnamPrefix g n` is `n + 1`. -/
@[simp]
theorem length_putnamPrefix (g : List Bool → ℕ → ℚ) (n : ℕ) :
    (putnamPrefix g n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [putnamPrefix, ih]

/-- The `(n + 1)`-bit prefix of `putnamDiagonalSeq g` equals `putnamPrefix g n`. -/
theorem prefixList_succ_putnamDiagonalSeq (g : List Bool → ℕ → ℚ) (n : ℕ) :
    ProbabilityTheory.prefixList (n + 1) (putnamDiagonalSeq g) = putnamPrefix g n := by
  induction n with
  | zero =>
    rw [ProbabilityTheory.prefixList_succ, ProbabilityTheory.prefixList_zero]
    rfl
  | succ n ih =>
    rw [ProbabilityTheory.prefixList_succ, ih]
    rfl

private lemma primrec_twoPowAddFour : Primrec (fun n : ℕ ↦ 2 ^ (n + 4)) :=
  (Primrec.nat_rec₁ 16 (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂).of_eq
    fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        change 2 * Nat.rec 16 (fun _ acc ↦ 2 * acc) n = 2 ^ (n + 1 + 4)
        rw [ih, show n + 1 + 4 = (n + 4) + 1 by omega, pow_succ' 2 (n + 4)]

private lemma computable_putnamNextBit {g : List Bool → ℕ → ℚ} (hg : Computable₂ g) :
    Computable (putnamNextBit g) := by
  have hk : Computable (fun x : List Bool ↦ 2 ^ (x.length + 4)) :=
    (primrec_twoPowAddFour.comp Primrec.list_length).to_comp
  have hx0 : Computable (fun x : List Bool ↦ x ++ [false]) :=
    (Primrec.list_append.comp Primrec.id (Primrec.const [false])).to_comp
  have hx1 : Computable (fun x : List Bool ↦ x ++ [true]) :=
    (Primrec.list_append.comp Primrec.id (Primrec.const [true])).to_comp
  have hg1 : Computable (fun x : List Bool ↦ g (x ++ [true]) (2 ^ (x.length + 4))) :=
    hg.comp hx1 hk
  have hg0 : Computable (fun x : List Bool ↦ g (x ++ [false]) (2 ^ (x.length + 4))) :=
    hg.comp hx0 hk
  have hdec := Computability.computablePred_rat_lt.decide.comp (hg1.pair hg0)
  exact hdec.of_eq fun x ↦ by simp [putnamNextBit]

private lemma computable_putnamPrefix {g : List Bool → ℕ → ℚ} (hg : Computable₂ g) :
    Computable (putnamPrefix g) := by
  have hstep : Computable₂ (fun (_ : ℕ) (p : ℕ × List Bool) ↦
      p.2 ++ [putnamNextBit g p.2]) :=
    Computable₂.mk <| Primrec.list_append.to_comp.comp (Computable.snd.comp Computable.snd)
      (Primrec.list_cons.to_comp.comp
        ((computable_putnamNextBit hg).comp (Computable.snd.comp Computable.snd))
        (Computable.const []))
  refine (Computable.nat_rec Computable.id (Computable.const [false]) hstep).of_eq fun n ↦ ?_
  dsimp only [id_eq]
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [putnamPrefix]
    rw [ih]

/-- If `g : List Bool → ℕ → ℚ` is computable, then Putnam's diagonal sequence
`putnamDiagonalSeq g : ℕ → Bool` is computable. -/
theorem computable_putnamDiagonalSeq {g : List Bool → ℕ → ℚ} (hg : Computable₂ g) :
    Computable (putnamDiagonalSeq g) := by
  have hsucc : Computable₂ (fun (_ : ℕ) (n : ℕ) ↦ putnamNextBit g (putnamPrefix g n)) :=
    Computable₂.mk <|
      ((computable_putnamNextBit hg).comp (computable_putnamPrefix hg)).comp Computable.snd
  refine (Computable.nat_casesOn Computable.id (Computable.const false) hsucc).of_eq
    fun n ↦ ?_
  cases n <;> rfl

private lemma putnamNextBit_subadditive_step {f : List Bool → ℝ}
    (hf_sub : ∀ x, f (x ++ [false]) + f (x ++ [true]) ≤ f x)
    {g : List Bool → ℕ → ℚ}
    (happ : ∀ (x : List Bool) (k : ℕ), 0 < k → |f x - (g x k : ℝ)| < 1 / (k : ℝ))
    (x : List Bool) :
    f (x ++ [putnamNextBit g x]) ≤ (1 / 2 : ℝ) * f x + (2 : ℝ)⁻¹ ^ (x.length + 4) := by
  let K : ℕ := 2 ^ (x.length + 4)
  have hK_pos : 0 < K := Nat.pos_of_ne_zero (by positivity)
  have hK_real : (1 : ℝ) / (K : ℝ) = (2 : ℝ)⁻¹ ^ (x.length + 4) := by
    dsimp only [K]
    rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
  have h0 := abs_lt.mp (happ (x ++ [false]) K hK_pos)
  have h1 := abs_lt.mp (happ (x ++ [true]) K hK_pos)
  rw [hK_real] at h0 h1
  have hsum := hf_sub x
  dsimp only [putnamNextBit]
  by_cases hlt : g (x ++ [true]) K < g (x ++ [false]) K
  · rw [decide_eq_true hlt]
    have hlt_real : (g (x ++ [true]) K : ℝ) < (g (x ++ [false]) K : ℝ) := by
      exact_mod_cast hlt
    linarith
  · rw [decide_eq_false hlt]
    have hle_real : (g (x ++ [false]) K : ℝ) ≤ (g (x ++ [true]) K : ℝ) := by
      exact_mod_cast not_lt.mp hlt
    linarith

private lemma putnamPrefix_subadditive_bound {f : List Bool → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_nil : f [] ≤ 1)
    (hf_sub : ∀ x, f (x ++ [false]) + f (x ++ [true]) ≤ f x)
    {g : List Bool → ℕ → ℚ}
    (happ : ∀ (x : List Bool) (k : ℕ), 0 < k → |f x - (g x k : ℝ)| < 1 / (k : ℝ))
    (m : ℕ) :
    f (putnamPrefix g m) ≤ (2 : ℝ)⁻¹ ^ m * (1 + (m : ℝ) / 16) := by
  induction m with
  | zero =>
    rw [putnamPrefix]
    have h0 : f ([] ++ [false]) ≤ f [] := by
      linarith [hf_sub [], hf_nonneg ([] ++ [true])]
    simpa using h0.trans hf_nil
  | succ m ih =>
    rw [putnamPrefix]
    have hstep := putnamNextBit_subadditive_step hf_sub happ (putnamPrefix g m)
    rw [length_putnamPrefix] at hstep
    have hpow1 : (2 : ℝ)⁻¹ ^ (m + 1 + 4) = (2 : ℝ)⁻¹ ^ (m + 1) * (1 / 16 : ℝ) := by
      rw [show m + 1 + 4 = (m + 1) + 4 by omega, pow_add]
      norm_num
    have hpow2 : (1 / 2 : ℝ) * ((2 : ℝ)⁻¹ ^ m * (1 + (m : ℝ) / 16)) =
        (2 : ℝ)⁻¹ ^ (m + 1) * (1 + (m : ℝ) / 16) := by
      rw [pow_succ']
      ring
    calc f (putnamPrefix g m ++ [putnamNextBit g (putnamPrefix g m)])
        ≤ (1 / 2 : ℝ) * f (putnamPrefix g m) + (2 : ℝ)⁻¹ ^ (m + 1 + 4) := hstep
      _ ≤ (1 / 2 : ℝ) * ((2 : ℝ)⁻¹ ^ m * (1 + (m : ℝ) / 16)) + (2 : ℝ)⁻¹ ^ (m + 1 + 4) := by
          linarith
      _ = (2 : ℝ)⁻¹ ^ (m + 1) * (1 + ((m + 1 : ℕ) : ℝ) / 16) := by
          rw [hpow1, hpow2]
          push_cast
          ring

/-- For any nonnegative sub-additive word function `f : List Bool → ℝ` with `f [] ≤ 1` and any
rational approximation `g` within `1 / k` (`k > 0`), `f` converges to `0` along the prefixes of
Putnam's diagonal sequence `putnamDiagonalSeq g`. -/
theorem putnam_diagonal_subadditive_tendsto_zero {f : List Bool → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_nil : f [] ≤ 1)
    (hf_sub : ∀ x, f (x ++ [false]) + f (x ++ [true]) ≤ f x)
    {g : List Bool → ℕ → ℚ}
    (happ : ∀ (x : List Bool) (k : ℕ), 0 < k → |f x - (g x k : ℝ)| < 1 / (k : ℝ)) :
    Filter.Tendsto (fun n : ℕ ↦ f (ProbabilityTheory.prefixList n (putnamDiagonalSeq g)))
      Filter.atTop (nhds 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hle : ∀ m : ℕ,
      f (ProbabilityTheory.prefixList (m + 1) (putnamDiagonalSeq g)) ≤ (3 / 4 : ℝ) ^ m := by
    intro m
    rw [prefixList_succ_putnamDiagonalSeq]
    have h1 : 1 + (m : ℝ) / 16 ≤ (3 / 2 : ℝ) ^ m := by
      have hlin : 1 + (m : ℝ) / 16 ≤ 1 + (m : ℝ) * (1 / 2 : ℝ) := by
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      have hbern : 1 + (m : ℝ) * (1 / 2 : ℝ) ≤ (1 + (1 / 2 : ℝ)) ^ m :=
        one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) m
      calc 1 + (m : ℝ) / 16
          ≤ 1 + (m : ℝ) * (1 / 2 : ℝ) := hlin
        _ ≤ (1 + (1 / 2 : ℝ)) ^ m := hbern
        _ = (3 / 2 : ℝ) ^ m := by norm_num
    calc f (putnamPrefix g m)
        ≤ (2 : ℝ)⁻¹ ^ m * (1 + (m : ℝ) / 16) :=
          putnamPrefix_subadditive_bound hf_nonneg hf_nil hf_sub happ m
      _ ≤ (2 : ℝ)⁻¹ ^ m * (3 / 2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((2 : ℝ)⁻¹ * (3 / 2 : ℝ)) ^ m := (mul_pow _ _ m).symm
      _ = (3 / 4 : ℝ) ^ m := by norm_num
  have ht0 : Tendsto (fun m : ℕ ↦ (3 / 4 : ℝ) ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0
    (fun m ↦ hf_nonneg _) hle

/-- **Putnam's Incompleteness Theorem (pre-measure form)**: for every computable pre-measure `p`,
there exists a computable infinite binary sequence `D : ℕ → Bool` to which `hp.toMeasure`
assigns probability zero. -/
theorem putnam_incompleteness_preMeasure {p : List Bool → ℝ}
    (hp : IsPreMeasure p) (hc : IsComputablePreMeasure p) :
    ∃ D : ℕ → Bool, Computable D ∧ hp.toMeasure {D} = 0 := by
  obtain ⟨g, hg, happ⟩ := hc
  let D := putnamDiagonalSeq g
  refine ⟨D, computable_putnamDiagonalSeq hg, ?_⟩
  have ht_cyl : Tendsto (fun n : ℕ ↦ hp.toMeasure.real (ProbabilityTheory.wordCylinder
      (ProbabilityTheory.prefixList n D))) atTop (nhds (hp.toMeasure.real {D})) :=
    tendsto_measureReal_wordCylinder_prefixList hp.toMeasure D
  have ht_p : Tendsto (fun n : ℕ ↦ p (ProbabilityTheory.prefixList n D)) atTop (nhds 0) :=
    putnam_diagonal_subadditive_tendsto_zero hp.nonneg (hp.nil.le)
      (fun x ↦ (hp.add_children x).ge) happ
  have ht_eq : (fun n : ℕ ↦ hp.toMeasure.real (ProbabilityTheory.wordCylinder
      (ProbabilityTheory.prefixList n D))) =
      fun n : ℕ ↦ p (ProbabilityTheory.prefixList n D) :=
    funext fun n ↦ hp.toMeasure_real_wordCylinder _
  rw [ht_eq] at ht_cyl
  have hreal0 : hp.toMeasure.real {D} = 0 := tendsto_nhds_unique ht_cyl ht_p
  rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at hreal0
  exact hreal0.resolve_right (measure_ne_top hp.toMeasure {D})

/-- **Putnam's Incompleteness Theorem (measure form)**: for every probability measure `P` on
`ℕ → Bool` with computable cylinder probabilities, there exists a computable infinite binary
sequence `D : ℕ → Bool` such that `P {D} = 0`. -/
theorem putnam_incompleteness_measure (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P]
    (hc : IsComputablePreMeasure (fun x : List Bool ↦ P.real (ProbabilityTheory.wordCylinder x))) :
    ∃ D : ℕ → Bool, Computable D ∧ P {D} = 0 := by
  have hp := isPreMeasure_measureReal P
  obtain ⟨D, hD, hzero⟩ := putnam_incompleteness_preMeasure hp hc
  have hP_eq : P = hp.toMeasure :=
    hp.eq_toMeasure_of_forall_measureReal_wordCylinder fun _ ↦ rfl
  exact ⟨D, hD, hP_eq ▸ hzero⟩

end PutnamDiagonal

/-! ### 2. Incomputability of Solomonoff Priors (Theorem 2) -/

section Incomputability

/-- **Incomputability of $\lambda_U$**: for every universal monotone machine `U`, the Solomonoff
semimeasure `solomonoffSemimeasure U` is not computable. -/
theorem not_isComputableWordFn_solomonoffSemimeasure
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsUniversalMonotoneMachine U) :
    ¬ IsComputableWordFn (solomonoffSemimeasure U) := by
  rintro ⟨g, hg, happ⟩
  let D := putnamDiagonalSeq g
  obtain ⟨c, hc_pos, hc_le⟩ :=
    solomonoffSemimeasure_pos_of_computable hU (computable_putnamDiagonalSeq hg)
  have ht0 : Tendsto (fun n : ℕ ↦ solomonoffSemimeasure U (ProbabilityTheory.prefixList n D))
      atTop (nhds 0) :=
    putnam_diagonal_subadditive_tendsto_zero (solomonoffSemimeasure_nonneg U)
      (solomonoffSemimeasure_le_one U []) (solomonoffSemimeasure_add_children_le hU.1) happ
  have hle0 : c ≤ 0 := ge_of_tendsto ht0 (Eventually.of_forall hc_le)
  linarith

/-- **Incomputability of the normalized Solomonoff prior $\Lambda_U$**: for every universal
monotone machine `U`, `normalizedSolomonoffPrior U` is not a computable pre-measure. -/
theorem not_isComputablePreMeasure_normalizedSolomonoffPrior
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsUniversalMonotoneMachine U) :
    ¬ IsComputablePreMeasure (normalizedSolomonoffPrior U) := by
  intro hc
  obtain ⟨D, hD, hzero⟩ :=
    putnam_incompleteness_preMeasure (isPreMeasure_normalizedSolomonoffPrior hU) hc
  exact (normalizedSolomonoffMeasure_singleton_pos_of_computable hU hD).ne' hzero

/-- Equivalent `IsComputableWordFn` form of `not_isComputablePreMeasure_normalizedSolomonoffPrior`.
-/
theorem not_isComputableWordFn_normalizedSolomonoffPrior
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsUniversalMonotoneMachine U) :
    ¬ IsComputableWordFn (normalizedSolomonoffPrior U) :=
  not_isComputablePreMeasure_normalizedSolomonoffPrior hU

/-- **No computable universal pattern detector**: there is no computable pre-measure `p` whose
induced probability measure assigns strictly positive probability to every computable infinite
binary sequence. -/
theorem not_exists_computable_pos_all_computable :
    ¬ ∃ (p : List Bool → ℝ) (hp : IsPreMeasure p),
      IsComputablePreMeasure p ∧ ∀ ω : ℕ → Bool, Computable ω → 0 < hp.toMeasure {ω} := by
  rintro ⟨p, hp, hc, hall⟩
  obtain ⟨D, hD, hzero⟩ := putnam_incompleteness_preMeasure hp hc
  exact (hall D hD).ne' hzero

/-- Measure-level form of `not_exists_computable_pos_all_computable`: no probability measure on
`ℕ → Bool` with computable cylinder probabilities assigns strictly positive probability to every
computable sequence. -/
theorem not_exists_computable_measure_pos_all_computable :
    ¬ ∃ (P : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure P),
      IsComputablePreMeasure (fun x : List Bool ↦ P.real (ProbabilityTheory.wordCylinder x)) ∧
        ∀ ω : ℕ → Bool, Computable ω → 0 < P {ω} := by
  rintro ⟨P, hprob, hc, hall⟩
  obtain ⟨D, hD, hzero⟩ := putnam_incompleteness_measure P hc
  exact (hall D hD).ne' hzero

end Incomputability

/-! ### 3. Failure of Absolute Continuity, Polarization, and the Dilemma -/

section PolarizationAndDilemma

/-- Exact dyadic rational evaluator `(x, k) ↦ (1 / 2) ^ |x|` for `fairCoinPreMeasure`. -/
@[expose] def fairCoinRatApprox (x : List Bool) (_ : ℕ) : ℚ :=
  (1 / 2 : ℚ) ^ x.length

/-- **Diagonal sequence for the uniform measure**: applying Putnam's diagonal construction to the
exact dyadic rational evaluator of `fairCoinPreMeasure` produces the all-zeros sequence
$s_0 = 0^\infty$. -/
theorem putnamDiagonalSeq_fairCoin :
    putnamDiagonalSeq fairCoinRatApprox = fun _ : ℕ ↦ false := by
  have hnext : ∀ x : List Bool, putnamNextBit fairCoinRatApprox x = false := by
    intro x
    dsimp only [putnamNextBit, fairCoinRatApprox]
    simp [List.length_append]
  have hpref : ∀ n : ℕ, putnamPrefix fairCoinRatApprox n = List.replicate (n + 1) false := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [putnamPrefix, ih, hnext, ← List.replicate_succ']
  ext n
  cases n with
  | zero => rfl
  | succ n =>
    rw [putnamDiagonalSeq, hnext]

/-- **Failure of absolute continuity for uniform vs. Dirac $0^\infty$**: the computable point mass
`Measure.dirac (fun _ ↦ false)` on $s_0 = 0^\infty$ is not absolutely continuous with respect to
`Computability.fairCoinMeasure`. -/
theorem dirac_zero_not_absolutelyContinuous_fairCoin :
    ¬ (Measure.dirac (fun _ : ℕ ↦ false) ≪ Computability.fairCoinMeasure) := by
  intro hac
  have hnull : Computability.fairCoinMeasure {fun _ : ℕ ↦ false} = 0 :=
    Computability.fairCoinMeasure_singleton (fun _ : ℕ ↦ false)
  have hdirac : Measure.dirac (fun _ : ℕ ↦ false) {fun _ : ℕ ↦ false} = 0 := hac hnull
  rw [Measure.dirac_apply' _ (measurableSet_singleton _)] at hdirac
  simp at hdirac

/-- **Persistent maximal disagreement for uniform vs. Dirac $0^\infty$**: along $s_0 = 0^\infty$
(which has `Measure.dirac s₀`-probability `1`), the posterior total variational distance between
`Measure.dirac s₀` and `Computability.fairCoinMeasure` equals `1` at every stage `n` and
therefore converges to `1` with `Measure.dirac s₀`-probability `1`. -/
theorem totalVariationDist_condEvidenceMeasure_dirac_fairCoin :
    let s₀ : ℕ → Bool := fun _ ↦ false
    (∀ n : ℕ,
      totalVariationDist (condEvidenceMeasure (Measure.dirac s₀) n s₀)
        (condEvidenceMeasure Computability.fairCoinMeasure n s₀) = 1) ∧
    Measure.dirac s₀ {ω : ℕ → Bool |
      Filter.Tendsto
        (fun n ↦ totalVariationDist (condEvidenceMeasure (Measure.dirac s₀) n ω)
          (condEvidenceMeasure Computability.fairCoinMeasure n ω))
        Filter.atTop (nhds 1)} = 1 := by
  intro s₀
  have hfair_pos : ∀ n : ℕ, 0 < Computability.fairCoinMeasure (evidenceCylinder n s₀) := by
    intro n
    rw [evidenceCylinder_def, wordCylinder_eq_piNat, Computability.fairCoinMeasure_wordCylinder]
    exact ENNReal.pow_pos (by norm_num) _
  have hdirac_cond : ∀ n : ℕ, condEvidenceMeasure (Measure.dirac s₀) n s₀ = Measure.dirac s₀ := by
    intro n
    ext S hS
    rw [condEvidenceMeasure_def,
      ProbabilityTheory.cond_apply (measurableSet_evidenceCylinder n s₀) (Measure.dirac s₀) S,
      Measure.dirac_apply' _ (measurableSet_evidenceCylinder n s₀),
      Set.indicator_of_mem (self_mem_evidenceCylinder n s₀), Pi.one_apply, inv_one, one_mul,
      Measure.dirac_apply' _ ((measurableSet_evidenceCylinder n s₀).inter hS),
      Measure.dirac_apply' _ hS]
    by_cases hs : s₀ ∈ S
    · simp [hs, self_mem_evidenceCylinder n s₀]
    · simp [hs]
  have htv_n : ∀ n : ℕ,
      totalVariationDist (condEvidenceMeasure (Measure.dirac s₀) n s₀)
        (condEvidenceMeasure Computability.fairCoinMeasure n s₀) = 1 := by
    intro n
    have hprob : IsProbabilityMeasure (condEvidenceMeasure Computability.fairCoinMeasure n s₀) :=
      ProbabilityTheory.cond_isProbabilityMeasure (hfair_pos n).ne'
    rw [hdirac_cond n, totalVariationDist_eq_half_tvDist, MeasureTheory.tvDist_dirac_left s₀]
    have h0 : (condEvidenceMeasure Computability.fairCoinMeasure n s₀).real {s₀} = 0 := by
      rw [condEvidenceMeasure_real_apply]
      have hsub : Computability.fairCoinMeasure.real (evidenceCylinder n s₀ ∩ {s₀}) = 0 := by
        rw [measureReal_def,
          measure_mono_null Set.inter_subset_right (Computability.fairCoinMeasure_singleton s₀),
          ENNReal.toReal_zero]
      rw [hsub, zero_div]
    rw [h0]
    norm_num
  refine ⟨htv_n, ?_⟩
  rw [Measure.dirac_apply' _
    (measurableSet_tendsto_totalVariationDist_condEvidenceMeasure _ _ 1)]
  have hmem : s₀ ∈ {ω : ℕ → Bool |
      Filter.Tendsto
        (fun n ↦ totalVariationDist (condEvidenceMeasure (Measure.dirac s₀) n ω)
          (condEvidenceMeasure Computability.fairCoinMeasure n ω))
        Filter.atTop (nhds 1)} := by
    simp only [Set.mem_ofPred_eq, htv_n]
    exact tendsto_const_nhds
  simp [hmem]

private lemma isOpenMinded_convexPreMeasure_right {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1)
    {p₁ p₂ : List Bool → ℝ} (hp₁ : IsPreMeasure p₁) (ho₂ : IsOpenMinded p₂) :
    IsOpenMinded (convexPreMeasure α p₁ p₂) := by
  intro x
  exact add_pos_of_nonneg_of_pos (mul_nonneg h0 (hp₁.nonneg x)) (mul_pos (sub_pos.mpr h1) (ho₂ x))

/-- **Polarization of computable approximations**: for every open-minded computable pre-measure
`p'` (with induced measure $P' = \mathrm{hp}'.\mathrm{toMeasure}$), there exists an **open-minded**
computable pre-measure `p` (with induced measure $P = \mathrm{hp}.\mathrm{toMeasure}$) such that
$\neg (P \ll P')$ and $P$ assigns strictly positive probability to the event that the posterior
total variational distance between $P$ and $P'$ converges to $1$. -/
theorem exists_openMinded_computable_polarization {p' : List Bool → ℝ}
    (hp' : IsPreMeasure p') (ho' : IsOpenMinded p') (hc' : IsComputablePreMeasure p') :
    ∃ (p : List Bool → ℝ) (hp : IsPreMeasure p),
      IsOpenMinded p ∧
      IsComputablePreMeasure p ∧
      ¬ (hp.toMeasure ≪ hp'.toMeasure) ∧
      0 < hp.toMeasure {ω : ℕ → Bool |
        Filter.Tendsto
          (fun n ↦ totalVariationDist (condEvidenceMeasure hp.toMeasure n ω)
            (condEvidenceMeasure hp'.toMeasure n ω))
          Filter.atTop (nhds 1)} := by
  obtain ⟨D', hD', hD'_zero⟩ := putnam_incompleteness_preMeasure hp' hc'
  let p : List Bool → ℝ :=
    convexPreMeasure ((1 / 2 : ℚ) : ℝ) (diracPreMeasure D') fairCoinPreMeasure
  have hp : IsPreMeasure p :=
    isPreMeasure_convexPreMeasure (by norm_num) (by norm_num)
      (isPreMeasure_diracPreMeasure D') isPreMeasure_fairCoinPreMeasure
  have ho : IsOpenMinded p :=
    isOpenMinded_convexPreMeasure_right (by norm_num) (by norm_num)
      (isPreMeasure_diracPreMeasure D') isOpenMinded_fairCoinPreMeasure
  have hc : IsComputablePreMeasure p :=
    isComputablePreMeasure_convexPreMeasure (by norm_num) (by norm_num)
      (isComputablePreMeasure_diracPreMeasure hD') isComputablePreMeasure_fairCoinPreMeasure
  have hnot_ac : ¬ (hp.toMeasure ≪ hp'.toMeasure) := by
    intro hac
    have h0 : hp.toMeasure {D'} = 0 := hac hD'_zero
    have hmeas : hp.toMeasure =
        ENNReal.ofReal ((1 / 2 : ℚ) : ℝ) • (isPreMeasure_diracPreMeasure D').toMeasure +
          ENNReal.ofReal (1 - ((1 / 2 : ℚ) : ℝ)) • isPreMeasure_fairCoinPreMeasure.toMeasure :=
      toMeasure_convexPreMeasure (by norm_num) (by norm_num)
        (isPreMeasure_diracPreMeasure D') isPreMeasure_fairCoinPreMeasure
    rw [hmeas, add_apply, smul_apply, smul_apply,
      toMeasure_diracPreMeasure, Measure.dirac_apply' _ (measurableSet_singleton D'),
      Set.indicator_of_mem (Set.mem_singleton D'), Pi.one_apply, smul_eq_mul, mul_one] at h0
    have hhalf_zero : ENNReal.ofReal ((1 / 2 : ℚ) : ℝ) = 0 :=
      (add_eq_zero.mp h0).1
    norm_num at hhalf_zero
  refine ⟨p, hp, ho, hc, hnot_ac, ?_⟩
  exact nielsen_stewart_polarization ((isOpenMindedMeasure_toMeasure_iff hp).mpr ho)
    ((isOpenMindedMeasure_toMeasure_iff hp').mpr ho') hnot_ac

/-- **Symmetric polarization of open-minded computable priors**: there exist two open-minded
computable pre-measures `p₁` and `p₂` whose induced measures `P₁` and `P₂` fail absolute
continuity in both directions (`¬ (P₁ ≪ P₂)` and `¬ (P₂ ≪ P₁)`) and each assign strictly
positive probability to polarizing toward total variational distance `1`. -/
theorem exists_mutual_openMinded_computable_polarization :
    ∃ (p₁ p₂ : List Bool → ℝ) (hp₁ : IsPreMeasure p₁) (hp₂ : IsPreMeasure p₂),
      IsOpenMinded p₁ ∧ IsComputablePreMeasure p₁ ∧
      IsOpenMinded p₂ ∧ IsComputablePreMeasure p₂ ∧
      ¬ (hp₁.toMeasure ≪ hp₂.toMeasure) ∧ ¬ (hp₂.toMeasure ≪ hp₁.toMeasure) ∧
      0 < hp₁.toMeasure {ω : ℕ → Bool |
        Filter.Tendsto
          (fun n ↦ totalVariationDist (condEvidenceMeasure hp₁.toMeasure n ω)
            (condEvidenceMeasure hp₂.toMeasure n ω))
          Filter.atTop (nhds 1)} ∧
      0 < hp₂.toMeasure {ω : ℕ → Bool |
        Filter.Tendsto
          (fun n ↦ totalVariationDist (condEvidenceMeasure hp₁.toMeasure n ω)
            (condEvidenceMeasure hp₂.toMeasure n ω))
          Filter.atTop (nhds 1)} := by
  let s₀ : ℕ → Bool := fun _ ↦ false
  let s₁ : ℕ → Bool := fun _ ↦ true
  have hs₀ : Computable s₀ := Computable.const false
  have hs₁ : Computable s₁ := Computable.const true
  let p₁ : List Bool → ℝ :=
    convexPreMeasure ((1 / 2 : ℚ) : ℝ) (diracPreMeasure s₀) fairCoinPreMeasure
  let p₂ : List Bool → ℝ :=
    convexPreMeasure ((1 / 2 : ℚ) : ℝ) (diracPreMeasure s₁) fairCoinPreMeasure
  have hp₁ : IsPreMeasure p₁ :=
    isPreMeasure_convexPreMeasure (by norm_num) (by norm_num)
      (isPreMeasure_diracPreMeasure s₀) isPreMeasure_fairCoinPreMeasure
  have hp₂ : IsPreMeasure p₂ :=
    isPreMeasure_convexPreMeasure (by norm_num) (by norm_num)
      (isPreMeasure_diracPreMeasure s₁) isPreMeasure_fairCoinPreMeasure
  have ho₁ : IsOpenMinded p₁ :=
    isOpenMinded_convexPreMeasure_right (by norm_num) (by norm_num)
      (isPreMeasure_diracPreMeasure s₀) isOpenMinded_fairCoinPreMeasure
  have ho₂ : IsOpenMinded p₂ :=
    isOpenMinded_convexPreMeasure_right (by norm_num) (by norm_num)
      (isPreMeasure_diracPreMeasure s₁) isOpenMinded_fairCoinPreMeasure
  have hc₁ : IsComputablePreMeasure p₁ :=
    isComputablePreMeasure_convexPreMeasure (by norm_num) (by norm_num)
      (isComputablePreMeasure_diracPreMeasure hs₀) isComputablePreMeasure_fairCoinPreMeasure
  have hc₂ : IsComputablePreMeasure p₂ :=
    isComputablePreMeasure_convexPreMeasure (by norm_num) (by norm_num)
      (isComputablePreMeasure_diracPreMeasure hs₁) isComputablePreMeasure_fairCoinPreMeasure
  have hmeas₁ : hp₁.toMeasure =
      ENNReal.ofReal ((1 / 2 : ℚ) : ℝ) • (isPreMeasure_diracPreMeasure s₀).toMeasure +
        ENNReal.ofReal (1 - ((1 / 2 : ℚ) : ℝ)) • isPreMeasure_fairCoinPreMeasure.toMeasure :=
    toMeasure_convexPreMeasure (by norm_num) (by norm_num)
      (isPreMeasure_diracPreMeasure s₀) isPreMeasure_fairCoinPreMeasure
  have hmeas₂ : hp₂.toMeasure =
      ENNReal.ofReal ((1 / 2 : ℚ) : ℝ) • (isPreMeasure_diracPreMeasure s₁).toMeasure +
        ENNReal.ofReal (1 - ((1 / 2 : ℚ) : ℝ)) • isPreMeasure_fairCoinPreMeasure.toMeasure :=
    toMeasure_convexPreMeasure (by norm_num) (by norm_num)
      (isPreMeasure_diracPreMeasure s₁) isPreMeasure_fairCoinPreMeasure
  have hne : s₀ ≠ s₁ := fun h ↦ by
    have h0 := congrFun h 0
    simp [s₀, s₁] at h0
  have h1_s₀ : 0 < hp₁.toMeasure {s₀} := by
    rw [hmeas₁, add_apply, smul_apply, toMeasure_diracPreMeasure,
      Measure.dirac_apply' _ (measurableSet_singleton s₀),
      Set.indicator_of_mem (Set.mem_singleton s₀), Pi.one_apply, smul_eq_mul, mul_one]
    exact add_pos_of_pos_of_nonneg (by norm_num) zero_le
  have h2_s₀ : hp₂.toMeasure {s₀} = 0 := by
    rw [hmeas₂, add_apply, smul_apply, smul_apply, toMeasure_diracPreMeasure,
      Measure.dirac_apply' _ (measurableSet_singleton s₀),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne.symm),
      toMeasure_fairCoinPreMeasure, Computability.fairCoinMeasure_singleton]
    simp
  have h2_s₁ : 0 < hp₂.toMeasure {s₁} := by
    rw [hmeas₂, add_apply, smul_apply, toMeasure_diracPreMeasure,
      Measure.dirac_apply' _ (measurableSet_singleton s₁),
      Set.indicator_of_mem (Set.mem_singleton s₁), Pi.one_apply, smul_eq_mul, mul_one]
    exact add_pos_of_pos_of_nonneg (by norm_num) zero_le
  have h1_s₁ : hp₁.toMeasure {s₁} = 0 := by
    rw [hmeas₁, add_apply, smul_apply, smul_apply, toMeasure_diracPreMeasure,
      Measure.dirac_apply' _ (measurableSet_singleton s₁),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne),
      toMeasure_fairCoinPreMeasure, Computability.fairCoinMeasure_singleton]
    simp
  have hnot12 : ¬ (hp₁.toMeasure ≪ hp₂.toMeasure) := fun hac ↦ h1_s₀.ne' (hac h2_s₀)
  have hnot21 : ¬ (hp₂.toMeasure ≪ hp₁.toMeasure) := fun hac ↦ h2_s₁.ne' (hac h1_s₁)
  have hpol1 := nielsen_stewart_polarization ((isOpenMindedMeasure_toMeasure_iff hp₁).mpr ho₁)
    ((isOpenMindedMeasure_toMeasure_iff hp₂).mpr ho₂) hnot12
  have hpol2 := nielsen_stewart_polarization ((isOpenMindedMeasure_toMeasure_iff hp₂).mpr ho₂)
    ((isOpenMindedMeasure_toMeasure_iff hp₁).mpr ho₁) hnot21
  have hsymm : {ω : ℕ → Bool |
      Filter.Tendsto
        (fun n ↦ totalVariationDist (condEvidenceMeasure hp₂.toMeasure n ω)
          (condEvidenceMeasure hp₁.toMeasure n ω))
        Filter.atTop (nhds 1)} =
      {ω : ℕ → Bool |
      Filter.Tendsto
        (fun n ↦ totalVariationDist (condEvidenceMeasure hp₁.toMeasure n ω)
          (condEvidenceMeasure hp₂.toMeasure n ω))
        Filter.atTop (nhds 1)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, totalVariationDist_comm]
  rw [hsymm] at hpol2
  exact ⟨p₁, p₂, hp₁, hp₂, ho₁, hc₁, ho₂, hc₂, hnot12, hnot21, hpol1, hpol2⟩

/-- **A priori exclusion under mutual absolute continuity**: any nonempty family
`p : ι → List Bool → ℝ` of computable pre-measures whose induced measures are mutually absolutely
continuous must simultaneously assign probability zero to a single common computable sequence
`D : ℕ → Bool`. -/
theorem exists_computable_null_of_family_ac {ι : Type*} [Nonempty ι]
    {p : ι → List Bool → ℝ} (hp : ∀ i, IsPreMeasure (p i))
    (hc : ∀ i, IsComputablePreMeasure (p i))
    (hac : ∀ i j, (hp i).toMeasure ≪ (hp j).toMeasure) :
    ∃ D : ℕ → Bool, Computable D ∧ ∀ i, (hp i).toMeasure {D} = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨D, hD, hzero⟩ := putnam_incompleteness_preMeasure (hp i₀) (hc i₀)
  exact ⟨D, hD, fun i ↦ hac i i₀ hzero⟩

/-- **A Dilemma for Solomonoff Prediction**:

1. **Exact Solomonoff priors** $\Lambda_U$ are universal pattern detectors (assigning positive mass
   to every computable sequence and merging $P$-a.s. on every open-minded computable process $P$),
   and any two normalized Solomonoff priors merge almost surely under cylinder domination / mutual
   absolute continuity, **but** neither $\lambda_U$ nor $\Lambda_U$ is computable.
2. **Computable probability-measure approximations** $p$ are effectively computable, **but** fail
   to assign positive mass to all computable sequences (every computable pre-measure assigns mass
   zero to a computable diagonal sequence $D$, and any mutually absolutely continuous family of
   computable pre-measures simultaneously rules out a common computable sequence), and distinct
   open-minded computable priors can fail absolute continuity and polarize with positive
   probability toward total variational distance $1$. -/
theorem solomonoff_dilemma :
    (∀ (U : List Bool → ℕ → Option (List Bool)) (hU : IsUniversalMonotoneMachine U),
      ¬ IsComputableWordFn (solomonoffSemimeasure U) ∧
      ¬ IsComputablePreMeasure (normalizedSolomonoffPrior U) ∧
      (∀ ω : ℕ → Bool, Computable ω → 0 < normalizedSolomonoffMeasure hU {ω}) ∧
      (∀ (p : List Bool → ℝ) (hp : IsPreMeasure p), IsOpenMinded p → IsComputablePreMeasure p →
        ∀ᵐ ω ∂hp.toMeasure, Filter.Tendsto
          (fun n ↦ totalVariationDist (condEvidenceMeasure hp.toMeasure n ω)
            (condEvidenceMeasure (normalizedSolomonoffMeasure hU) n ω))
          Filter.atTop (nhds 0))) ∧
    ((∀ (p : List Bool → ℝ) (hp : IsPreMeasure p), IsComputablePreMeasure p →
        ∃ D : ℕ → Bool, Computable D ∧ hp.toMeasure {D} = 0) ∧
      (∀ (p' : List Bool → ℝ) (hp' : IsPreMeasure p'),
        IsOpenMinded p' → IsComputablePreMeasure p' →
        ∃ (p : List Bool → ℝ) (hp : IsPreMeasure p),
          IsOpenMinded p ∧ IsComputablePreMeasure p ∧
          ¬ (hp.toMeasure ≪ hp'.toMeasure) ∧
          0 < hp.toMeasure {ω : ℕ → Bool |
            Filter.Tendsto
              (fun n ↦ totalVariationDist (condEvidenceMeasure hp.toMeasure n ω)
                (condEvidenceMeasure hp'.toMeasure n ω))
              Filter.atTop (nhds 1)}) ∧
      (∀ (ι : Type*) [Nonempty ι] (p : ι → List Bool → ℝ) (hp : ∀ i, IsPreMeasure (p i)),
        (∀ i, IsComputablePreMeasure (p i)) →
        (∀ i j, (hp i).toMeasure ≪ (hp j).toMeasure) →
        ∃ D : ℕ → Bool, Computable D ∧ ∀ i, (hp i).toMeasure {D} = 0)) :=
  ⟨fun _ hU ↦ ⟨not_isComputableWordFn_solomonoffSemimeasure hU,
      not_isComputablePreMeasure_normalizedSolomonoffPrior hU,
      fun _ hω ↦ normalizedSolomonoffMeasure_singleton_pos_of_computable hU hω,
      fun _ hp ho hc ↦ blackwell_dubin_merging_computable_normalizedSolomonoffMeasure hU hp ho hc⟩,
    ⟨fun _ hp hc ↦ putnam_incompleteness_preMeasure hp hc,
      fun _ hp' ho' hc' ↦ exists_openMinded_computable_polarization hp' ho' hc',
      fun _ _ _ hp hc hac ↦ exists_computable_null_of_family_ac hp hc hac⟩⟩

end PolarizationAndDilemma

end Papers.arxiv_2206_06473
